import ChallengeDeps
import Mathlib
import Submission.Defs.RasmussenObstruction.Part

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem r1_subbranch_prev_to_twist_spec (polys₁ polys₂ : List (List R3)) (scs : List ℕ) (q : ℕ)
    (i : Fin polys₁.length) (L₁ : List R3) (A B C : R3) (L₂ : List R3)
    (hCom : CommonTriRegular polys₁ polys₂ i L₁ A B C L₂)
    (hSync : TriCommonSync polys₁ polys₂ scs q i L₁ A B C L₂)
    (hBgDisj : ∀ c k, IsNonIncBgEdgeIdx polys₁ i L₁.length c k →
      Disjoint (polyEdgeSeg2D polys₁ c k) (triHull2D (projXY A, projXY B, projXY C)))
    (hPrevTwist : IsR1SubbranchPrev polys₁ i L₁.length A B C) :
    R1TwistCrossingSpec polys₁ polys₂ i L₁.length A B C :=
by
  
  have getD_eq_getElem_of_lt : ∀ {α : Type} (l : List α) (d : α) (n : ℕ) (h : n < l.length),
      l.getD n d = l[n]'h := by
    intro α l d n h
    simp [List.getD, List.getElem?_eq_getElem h]

  
  have r1_prev_ray_bary_profile :
      ∀ (a b c u_prev : ℝ × ℝ),
        det2D (b - a) (c - a) ≠ 0 →
        u_prev ∉ triHull2D (a, b, c) →
        (segment ℝ u_prev a ∩ openSegment ℝ b c).Nonempty →
        ∃ s_star ∈ Set.Ioo (0 : ℝ) 1, ∃ t_star ∈ Set.Ioo (0 : ℝ) 1,
          let p_star := (1 - s_star) • u_prev + s_star • a
          p_star = (1 - t_star) • b + t_star • c ∧
          p_star ∈ triHull2D (a, b, c) ∧
          det2D (a - u_prev) (c - b) ≠ 0 ∧
          (∀ s ∈ Set.Ioo (0 : ℝ) 1,
            (1 - s) • u_prev + s • a ∉ triHull2D (a, b, c) → s < s_star) ∧
          (∀ s ∈ Set.Ioo (0 : ℝ) 1, (1 - s) • u_prev + s • a ∉ segment ℝ a c) ∧
          (∀ s ∈ Set.Ioo (0 : ℝ) 1, (1 - s) • u_prev + s • a ∉ segment ℝ a b) ∧
          (∀ s ∈ Set.Ioo (0 : ℝ) 1, (1 - s) • a + s • b ∉ segment ℝ b c) := by
    intro a b c u_prev hD hUprevOut hCrossBC
    let α : ℝ × ℝ → ℝ := fun x => (triBary2D a b c x).1
    let β : ℝ × ℝ → ℝ := fun x => (triBary2D a b c x).2.1
    let γ : ℝ × ℝ → ℝ := fun x => (triBary2D a b c x).2.2
    have bary_sum : ∀ x : ℝ × ℝ, α x + β x + γ x = 1 := by
      intro x; dsimp [α, β, γ, triBary2D]; ring
    have bary_reconstruct : ∀ x : ℝ × ℝ, α x • a + β x • b + γ x • c = x := by
      intro x
      apply Prod.ext <;> {
        dsimp [α, β, γ, triBary2D]
        field_simp [hD]
        dsimp [det2D]
        ring
      }
    have bary_of_sum_one : ∀ (u v w : ℝ), u + v + w = 1 →
        triBary2D a b c (u • a + v • b + w • c) = (u, v, w) := by
      intro u v w huvw
      have hu : u = 1 - v - w := by linarith
      subst hu
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> {
        dsimp [triBary2D]
        field_simp [hD]
        dsimp [det2D]
        ring
      }
    have bary_affine : ∀ (x y : ℝ × ℝ) (u v : ℝ), u + v = 1 →
        α (u • x + v • y) = u * α x + v * α y ∧
        β (u • x + v • y) = u * β x + v * β y ∧
        γ (u • x + v • y) = u * γ x + v * γ y := by
      intro x y u v huv
      have hu : u = 1 - v := by linarith
      subst hu
      refine ⟨?_, ?_, ?_⟩ <;> {
        dsimp [α, β, γ, triBary2D, det2D]
        field_simp [hD]
        ring
      }
    have hbary_a : triBary2D a b c a = (1, 0, 0) := by
      simpa using bary_of_sum_one 1 0 0 (by ring)
    have hbary_b : triBary2D a b c b = (0, 1, 0) := by
      simpa using bary_of_sum_one 0 1 0 (by ring)
    have hbary_c : triBary2D a b c c = (0, 0, 1) := by
      simpa using bary_of_sum_one 0 0 1 (by ring)
    have mem_triHull_iff : ∀ x : ℝ × ℝ,
        x ∈ triHull2D (a, b, c) ↔ 0 ≤ α x ∧ 0 ≤ β x ∧ 0 ≤ γ x := by
      intro x
      constructor
      · intro hx
        let S : Set (ℝ × ℝ) := {z | 0 ≤ α z ∧ 0 ≤ β z ∧ 0 ≤ γ z}
        have h_sub : ({a, b, c} : Set (ℝ × ℝ)) ⊆ S := by
          intro z hz
          rcases hz with rfl | rfl | rfl
          · dsimp [S, α, β, γ]; rw [hbary_a]; norm_num
          · dsimp [S, α, β, γ]; rw [hbary_b]; norm_num
          · dsimp [S, α, β, γ]; rw [hbary_c]; norm_num
        have h_conv : Convex ℝ S := by
          intro z₁ hz₁ z₂ hz₂ u v hu hv huv
          obtain ⟨hα, hβ, hγ⟩ := bary_affine z₁ z₂ u v huv
          exact ⟨by rw [hα]; nlinarith [hz₁.1, hz₂.1],
                 by rw [hβ]; nlinarith [hz₁.2.1, hz₂.2.1],
                 by rw [hγ]; nlinarith [hz₁.2.2, hz₂.2.2]⟩
        exact convexHull_min h_sub h_conv hx
      · rintro ⟨hα0, hβ0, hγ0⟩
        have hsum := bary_sum x
        have ha_mem : a ∈ triHull2D (a, b, c) :=
          subset_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) (by simp)
        have hb_mem : b ∈ triHull2D (a, b, c) :=
          subset_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) (by simp)
        have hc_mem : c ∈ triHull2D (a, b, c) :=
          subset_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) (by simp)
        by_cases hbg : β x + γ x = 0
        · have hβz : β x = 0 := by linarith
          have hγz : γ x = 0 := by linarith
          have hα1 : α x = 1 := by linarith
          have hx_eq : x = a := by
            have hr := bary_reconstruct x
            rw [hα1, hβz, hγz] at hr
            simpa using hr.symm
          rw [hx_eq]
          exact ha_mem
        · have hbg_pos : 0 < 1 - α x := by
            have hne : 0 < β x + γ x := lt_of_le_of_ne (by linarith) (Ne.symm hbg)
            linarith
          have hbg_ne : 1 - α x ≠ 0 := ne_of_gt hbg_pos
          let θ : ℝ := γ x / (1 - α x)
          have hθ0 : 0 ≤ θ := div_nonneg hγ0 (le_of_lt hbg_pos)
          have h1θ : 1 - θ = β x / (1 - α x) := by
            dsimp [θ]; field_simp [hbg_ne]; linarith
          have h1θ0 : 0 ≤ 1 - θ := by
            rw [h1θ]; exact div_nonneg hβ0 (le_of_lt hbg_pos)
          let q₀ : ℝ × ℝ := (1 - θ) • b + θ • c
          have hq₀_mem : q₀ ∈ triHull2D (a, b, c) :=
            (convex_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ))) hb_mem hc_mem h1θ0 hθ0 (by ring)
          have hx_comb : α x • a + (1 - α x) • q₀ = x := by
            have hmul1 : (1 - α x) * (1 - θ) = β x := by
              rw [h1θ]; exact mul_div_cancel₀ (β x) hbg_ne
            have hmul2 : (1 - α x) * θ = γ x := by
              dsimp [θ]; exact mul_div_cancel₀ (γ x) hbg_ne
            calc α x • a + (1 - α x) • q₀
                = α x • a + ((1 - α x) * (1 - θ)) • b + ((1 - α x) * θ) • c := by
                    dsimp [q₀]; rw [smul_add, mul_smul, mul_smul, add_assoc]
              _ = α x • a + β x • b + γ x • c := by rw [hmul1, hmul2]
              _ = x := bary_reconstruct x
          rw [← hx_comb]
          exact (convex_convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)))
            ha_mem hq₀_mem hα0 (le_of_lt hbg_pos) (by ring)
    rcases hCrossBC with ⟨p₀, hp_seg, hp_open⟩
    rcases hp_seg with ⟨u_s, s_star, hu_s0, hs_0, hus_1, hp_eq1⟩
    rcases hp_open with ⟨u_t, t_star, hu_t0, ht_0, hut_1, hp_eq2⟩
    have hu_s : u_s = 1 - s_star := by linarith
    have hu_t : u_t = 1 - t_star := by linarith
    rw [hu_s] at hp_eq1
    rw [hu_t] at hp_eq2
    let p_star : ℝ × ℝ := (1 - s_star) • u_prev + s_star • a
    have hp_star_bc : p_star = (1 - t_star) • b + t_star • c := hp_eq1.trans hp_eq2.symm
    have hbary_p : triBary2D a b c p_star = (0, 1 - t_star, t_star) := by
      have h0 : p_star = (0 : ℝ) • a + (1 - t_star) • b + t_star • c := by
        simp [hp_star_bc]
      rw [h0]
      exact bary_of_sum_one 0 (1 - t_star) t_star (by ring)
    have hα_p : α p_star = 0 := by dsimp [α]; rw [hbary_p]
    have hβ_p : β p_star = 1 - t_star := by dsimp [β]; rw [hbary_p]
    have hγ_p : γ p_star = t_star := by dsimp [γ]; rw [hbary_p]
    have hp_in_hull : p_star ∈ triHull2D (a, b, c) :=
      (mem_triHull_iff p_star).mpr ⟨by linarith, by linarith, by linarith⟩
    have hs_pos : 0 < s_star := by
      rcases eq_or_lt_of_le hs_0 with rfl | hpos
      · exfalso
        apply hUprevOut
        simpa [p_star] using hp_in_hull
      · exact hpos
    have hs_lt1 : s_star < 1 := by
      have hs_le1 : s_star ≤ 1 := by linarith
      rcases eq_or_lt_of_le hs_le1 with rfl | hlt
      · exfalso
        have hp_eq_a : p_star = a := by simp [p_star]
        have hα_a : α a = 1 := by dsimp [α]; rw [hbary_a]
        rw [hp_eq_a, hα_a] at hα_p
        norm_num at hα_p
      · exact hlt
    have ht_lt1 : t_star < 1 := by linarith
    have h1s_pos : 0 < 1 - s_star := by linarith
    have hdet_cross : det2D (a - u_prev) (c - b) ≠ 0 := by
      have h1 := congrArg Prod.fst hp_star_bc
      have h2 := congrArg Prod.snd hp_star_bc
      dsimp [p_star] at h1 h2
      have hdet_id : (1 - s_star) * det2D (a - u_prev) (c - b) = -det2D (b - a) (c - a) := by
        dsimp [det2D]
        linear_combination -(c.2 - b.2) * h1 + (c.1 - b.1) * h2
      intro hzero
      rw [hzero, mul_zero] at hdet_id
      exact hD (by linarith)
    have h_aff_p := bary_affine u_prev a (1 - s_star) s_star (by ring)
    have hα_a1 : α a = 1 := by dsimp [α]; rw [hbary_a]
    have hβ_a0 : β a = 0 := by dsimp [β]; rw [hbary_a]
    have hγ_a0 : γ a = 0 := by dsimp [γ]; rw [hbary_a]
    have h_u_α : (1 - s_star) * α u_prev = -s_star := by
      have h := h_aff_p.1
      change α p_star = (1 - s_star) * α u_prev + s_star * α a at h
      rw [hα_p, hα_a1] at h
      linarith
    have h_u_β : (1 - s_star) * β u_prev = 1 - t_star := by
      have h := h_aff_p.2.1
      change β p_star = (1 - s_star) * β u_prev + s_star * β a at h
      rw [hβ_p, hβ_a0] at h
      linarith
    have h_u_γ : (1 - s_star) * γ u_prev = t_star := by
      have h := h_aff_p.2.2
      change γ p_star = (1 - s_star) * γ u_prev + s_star * γ a at h
      rw [hγ_p, hγ_a0] at h
      linarith
    have h_ray_profile : ∀ s : ℝ,
        let q_s := (1 - s) • u_prev + s • a
        (1 - s_star) * α q_s = s - s_star ∧
        (1 - s_star) * β q_s = (1 - s) * (1 - t_star) ∧
        (1 - s_star) * γ q_s = (1 - s) * t_star := by
      intro s
      obtain ⟨h1, h2, h3⟩ := bary_affine u_prev a (1 - s) s (by ring)
      rw [hα_a1] at h1
      rw [hβ_a0] at h2
      rw [hγ_a0] at h3
      refine ⟨?_, ?_, ?_⟩
      · linear_combination (1 - s_star) * h1 + (1 - s) * h_u_α
      · linear_combination (1 - s_star) * h2 + (1 - s) * h_u_β
      · linear_combination (1 - s_star) * h3 + (1 - s) * h_u_γ
    refine ⟨s_star, ⟨hs_pos, hs_lt1⟩, t_star, ⟨ht_0, ht_lt1⟩,
      hp_star_bc, hp_in_hull, hdet_cross, ?_, ?_, ?_, ?_⟩
    · intro s hs hq_out
      obtain ⟨hαs, hβs, hγs⟩ := h_ray_profile s
      have h1s : 0 < 1 - s := by linarith [hs.2]
      have hβ_pos : 0 < β ((1 - s) • u_prev + s • a) := by
        have hprod : 0 < (1 - s) * (1 - t_star) := mul_pos h1s (by linarith)
        nlinarith
      have hγ_pos : 0 < γ ((1 - s) • u_prev + s • a) := by
        have hprod : 0 < (1 - s) * t_star := mul_pos h1s ht_0
        nlinarith
      by_contra hnot_lt
      have hα_nonneg : 0 ≤ α ((1 - s) • u_prev + s • a) := by nlinarith
      exact hq_out ((mem_triHull_iff _).mpr ⟨hα_nonneg, le_of_lt hβ_pos, le_of_lt hγ_pos⟩)
    · intro s hs hmem_ac
      obtain ⟨_, hβs, _⟩ := h_ray_profile s
      have hβ_pos : 0 < β ((1 - s) • u_prev + s • a) := by
        have hprod : 0 < (1 - s) * (1 - t_star) := mul_pos (by linarith [hs.2]) (by linarith)
        nlinarith
      rcases hmem_ac with ⟨u, v, _, _, huv, heq⟩
      have hbary_ac : triBary2D a b c (u • a + v • c) = (u, 0, v) := by
        simpa using bary_of_sum_one u 0 v (by linarith)
      have hβ_zero : β ((1 - s) • u_prev + s • a) = 0 := by
        rw [← heq]; dsimp [β]; rw [hbary_ac]
      linarith
    · intro s hs hmem_ab
      obtain ⟨_, _, hγs⟩ := h_ray_profile s
      have hγ_pos : 0 < γ ((1 - s) • u_prev + s • a) := by
        have hprod : 0 < (1 - s) * t_star := mul_pos (by linarith [hs.2]) ht_0
        nlinarith
      rcases hmem_ab with ⟨u, v, _, _, huv, heq⟩
      have hbary_ab : triBary2D a b c (u • a + v • b) = (u, v, 0) := by
        simpa using bary_of_sum_one u v 0 (by linarith)
      have hγ_zero : γ ((1 - s) • u_prev + s • a) = 0 := by
        rw [← heq]; dsimp [γ]; rw [hbary_ab]
      linarith
    · intro s hs hmem_bc
      have hbary_w : triBary2D a b c ((1 - s) • a + s • b) = (1 - s, s, 0) := by
        simpa using bary_of_sum_one (1 - s) s 0 (by ring)
      have hα_pos : 0 < α ((1 - s) • a + s • b) := by
        dsimp [α]; rw [hbary_w]; linarith [hs.2]
      rcases hmem_bc with ⟨u, v, _, _, huv, heq⟩
      have hbary_bc : triBary2D a b c (u • b + v • c) = (0, u, v) := by
        simpa using bary_of_sum_one 0 u v (by linarith)
      have hα_zero : α ((1 - s) • a + s • b) = 0 := by
        rw [← heq]; dsimp [α]; rw [hbary_bc]
      linarith

  
  rcases hCom with ⟨hReg₁, hReg₂, hm, hdetXY, ⟨hlen, hOther, hP₁_eq, hP₂_eq⟩, _, _, _⟩
  rcases hPrevTwist with ⟨hNextSing, hUprevOut, hPrevCrossBC⟩
  have hCat₁ : RegularCrossingCatalog polys₁ := hSync.2.2.1
  have hCat₂ : RegularCrossingCatalog polys₂ := hSync.2.2.2.1
  have hShiftSync := hSync.2.2.2.2.2.2.2.2.1
  have hShiftSurj := hSync.2.2.2.2.2.2.2.2.2.1

  let m := L₁.length
  let a := projXY A
  let b := projXY B
  let c := projXY C
  let T2D := triHull2D (a, b, c)
  have hi₁ : i.val < polys₁.length := i.isLt
  have hi₂ : i.val < polys₂.length := hlen ▸ i.isLt
  let P₁ := polys₁.getD i.val []
  let P₂ := polys₂.getD i.val []
  have hP₁_get : P₁ = polys₁[i.val]'hi₁ := getD_eq_getElem_of_lt polys₁ [] i.val hi₁
  have hP₂_get : P₂ = polys₂[i.val]'hi₂ := getD_eq_getElem_of_lt polys₂ [] i.val hi₂
  have hP₁_form : P₁ = (L₁ ++ [A, C]) ++ L₂ := hP₁_get.trans hP₁_eq
  have hP₂_form : P₂ = (L₁ ++ [A, B, C]) ++ L₂ := hP₂_get.trans hP₂_eq
  have hP₁_len : P₁.length = m + 2 + L₂.length := by
    rw [hP₁_form]; simp [m]; omega
  have hP₂_len : P₂.length = m + 3 + L₂.length := by
    rw [hP₂_form]; simp [m]; omega

  let U_prev : R3 := (polys₁[i.val]'hi₁).getD (m - 1) 0
  let u_prev : ℝ × ℝ := projXY U_prev

  have hP₁_m_sub1 : P₁.getD (m - 1) 0 = U_prev := by
    dsimp [U_prev]; rw [hP₁_get]
  have hL₁_m_sub1 : U_prev = L₁[m - 1]'(by omega) := by
    dsimp [U_prev]
    have hlt_P₁ : m - 1 < (polys₁[i.val]'hi₁).length := by rw [← hP₁_get, hP₁_len]; omega
    rw [getD_eq_getElem_of_lt _ 0 (m - 1) hlt_P₁]
    simp only [hP₁_eq]
    rw [List.getElem_append_left (by simp; omega)]
    exact List.getElem_append_left (by omega)
  have hP₂_m_sub1 : P₂.getD (m - 1) 0 = U_prev := by
    rw [getD_eq_getElem_of_lt P₂ 0 (m - 1) (by rw [hP₂_len]; omega), hL₁_m_sub1]
    simp only [hP₂_form]
    rw [List.getElem_append_left (by simp; omega)]
    exact List.getElem_append_left (by omega)
  have hP₁_m : P₁.getD m 0 = A := by
    rw [getD_eq_getElem_of_lt P₁ 0 m (by rw [hP₁_len]; omega)]
    simp only [hP₁_form]
    rw [List.getElem_append_left (by simp [m])]
    rw [List.getElem_append_right (le_rfl : L₁.length ≤ m)]
    simp
  have hP₁_m1 : P₁.getD (m + 1) 0 = C := by
    rw [getD_eq_getElem_of_lt P₁ 0 (m + 1) (by rw [hP₁_len]; omega)]
    simp only [hP₁_form]
    rw [List.getElem_append_left (by simp [m])]
    rw [List.getElem_append_right (by omega : L₁.length ≤ m + 1)]
    have hsub : m + 1 - L₁.length = 1 := by omega
    simp [hsub]
  have hP₂_m : P₂.getD m 0 = A := by
    rw [getD_eq_getElem_of_lt P₂ 0 m (by rw [hP₂_len]; omega)]
    simp only [hP₂_form]
    rw [List.getElem_append_left (by simp [m])]
    rw [List.getElem_append_right (le_rfl : L₁.length ≤ m)]
    simp
  have hP₂_m1 : P₂.getD (m + 1) 0 = B := by
    rw [getD_eq_getElem_of_lt P₂ 0 (m + 1) (by rw [hP₂_len]; omega)]
    simp only [hP₂_form]
    rw [List.getElem_append_left (by simp [m])]
    rw [List.getElem_append_right (by omega : L₁.length ≤ m + 1)]
    have hsub : m + 1 - L₁.length = 1 := by omega
    simp [hsub]
  have hP₂_m2 : P₂.getD (m + 2) 0 = C := by
    rw [getD_eq_getElem_of_lt P₂ 0 (m + 2) (by rw [hP₂_len]; omega)]
    simp only [hP₂_form]
    rw [List.getElem_append_left (by simp [m])]
    rw [List.getElem_append_right (by omega : L₁.length ≤ m + 2)]
    have hsub : m + 2 - L₁.length = 2 := by omega
    simp [hsub]

  have hmod_P₁_prev : (m - 1 + 1) % P₁.length = m := by
    rw [show m - 1 + 1 = m by omega]
    exact Nat.mod_eq_of_lt (by rw [hP₁_len]; omega)
  have hmod_P₁_m : (m + 1) % P₁.length = m + 1 :=
    Nat.mod_eq_of_lt (by rw [hP₁_len]; omega)
  have hmod_P₂_prev : (m - 1 + 1) % P₂.length = m := by
    rw [show m - 1 + 1 = m by omega]
    exact Nat.mod_eq_of_lt (by rw [hP₂_len]; omega)
  have hmod_P₂_m : (m + 1) % P₂.length = m + 1 :=
    Nat.mod_eq_of_lt (by rw [hP₂_len]; omega)
  have hmod_P₂_m1 : (m + 1 + 1) % P₂.length = m + 2 :=
    Nat.mod_eq_of_lt (by rw [hP₂_len]; omega)

  have hSeg₁_prev : polyEdgeSeg2D polys₁ i.val (m - 1) = segment ℝ u_prev a := by
    dsimp [polyEdgeSeg2D]
    change segment ℝ (projXY (P₁.getD (m - 1) 0)) (projXY (P₁.getD ((m - 1 + 1) % P₁.length) 0)) = _
    rw [hP₁_m_sub1, hmod_P₁_prev, hP₁_m]
  have hSeg₁_m : polyEdgeSeg2D polys₁ i.val m = segment ℝ a c := by
    dsimp [polyEdgeSeg2D]
    change segment ℝ (projXY (P₁.getD m 0)) (projXY (P₁.getD ((m + 1) % P₁.length) 0)) = _
    rw [hP₁_m, hmod_P₁_m, hP₁_m1]

  
  have hNextIntOut : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      (1 - s) • projXY (P₁.getD (m + 1) 0) +
        s • projXY (P₁.getD ((m + 1 + 1) % P₁.length) 0) ∉ T2D := by
    intro s hs hx_t2d
    have hm1_lt_raw : m + 1 < (polys₁[i.val]'hi₁).length := by
      rw [← hP₁_get, hP₁_len]; omega
    have hnonvert := hReg₁.2.1 (polys₁[i.val]'hi₁) (List.getElem_mem hi₁) ⟨m + 1, hm1_lt_raw⟩
    dsimp at hnonvert
    let u_next := projXY (P₁.getD ((m + 1 + 1) % P₁.length) 0)
    have hu_ne_c : u_next ≠ c := by
      have h1 : P₁.getD ((m + 1 + 1) % P₁.length) 0 =
          (polys₁[i.val]'hi₁)[(m + 1 + 1) % (polys₁[i.val]'hi₁).length]'
            (Nat.mod_lt _ (Nat.zero_lt_of_lt hm1_lt_raw)) := by
        have hlt_mod : (m + 1 + 1) % P₁.length < P₁.length :=
          Nat.mod_lt _ (by rw [hP₁_len]; omega)
        rw [getD_eq_getElem_of_lt P₁ 0 _ hlt_mod]
        simp [hP₁_get]
      have h2 : (polys₁[i.val]'hi₁)[m + 1]'hm1_lt_raw = C := by
        rw [← getD_eq_getElem_of_lt _ 0 (m + 1) hm1_lt_raw, ← hP₁_get, hP₁_m1]
      dsimp [u_next, c]
      rw [h1, ← h2]
      exact hnonvert
    have hx_seg : (1 - s) • projXY (P₁.getD (m + 1) 0) + s • u_next ∈
        polyEdgeSeg2D polys₁ i.val (m + 1) :=
      ⟨1 - s, s, by linarith [hs.2], le_of_lt hs.1, by ring, rfl⟩
    have hx_inter : (1 - s) • projXY (P₁.getD (m + 1) 0) + s • u_next ∈
        polyEdgeSeg2D polys₁ i.val (m + 1) ∩ T2D := ⟨hx_seg, hx_t2d⟩
    rw [hNextSing, Set.mem_singleton_iff, hP₁_m1] at hx_inter
    change (1 - s) • c + s • u_next = c at hx_inter
    have hf1 := congrArg Prod.fst hx_inter
    have hf2 := congrArg Prod.snd hx_inter
    dsimp at hf1 hf2
    have hs_ne : s ≠ 0 := ne_of_gt hs.1
    have hdiff1 : s * (u_next.1 - c.1) = 0 := by linarith
    have hdiff2 : s * (u_next.2 - c.2) = 0 := by linarith
    have heq1 : u_next.1 = c.1 := sub_eq_zero.mp ((mul_eq_zero.mp hdiff1).resolve_left hs_ne)
    have heq2 : u_next.2 = c.2 := sub_eq_zero.mp ((mul_eq_zero.mp hdiff2).resolve_left hs_ne)
    exact hu_ne_c (Prod.ext heq1 heq2)

  have hCand₁ : ∀ c₀ < polys₁.length, ∀ k < (polys₁.getD c₀ []).length, ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      (1 - s) • projXY ((polys₁.getD c₀ []).getD k 0) +
        s • projXY ((polys₁.getD c₀ []).getD ((k + 1) % (polys₁.getD c₀ []).length) 0) ∈ T2D →
      c₀ = i.val ∧ (k = m - 1 ∨ k = m) := by
    intro c₀ hc₀ k hk s hs hx_t2d
    have hx_seg : (1 - s) • projXY ((polys₁.getD c₀ []).getD k 0) +
        s • projXY ((polys₁.getD c₀ []).getD ((k + 1) % (polys₁.getD c₀ []).length) 0) ∈
        polyEdgeSeg2D polys₁ c₀ k :=
      ⟨1 - s, s, by linarith [hs.2], le_of_lt hs.1, by ring, rfl⟩
    by_cases hc_eq : c₀ = i.val
    · subst hc_eq
      by_cases hk_prev : k = m - 1
      · exact ⟨rfl, Or.inl hk_prev⟩
      · by_cases hk_m : k = m
        · exact ⟨rfl, Or.inr hk_m⟩
        · by_cases hk_next : k = m + 1
          · subst hk_next
            exact False.elim (hNextIntOut s hs hx_t2d)
          · have hbg : IsNonIncBgEdgeIdx polys₁ i m i.val k :=
              ⟨hc₀, hk, fun h => hk_prev (Prod.mk.inj h).2,
               fun h => hk_m (Prod.mk.inj h).2,
               fun h => hk_next (Prod.mk.inj h).2⟩
            exact False.elim (Set.disjoint_left.mp (hBgDisj i.val k hbg) hx_seg hx_t2d)
    · have hbg : IsNonIncBgEdgeIdx polys₁ i m c₀ k :=
        ⟨hc₀, hk, fun h => hc_eq (Prod.mk.inj h).1,
         fun h => hc_eq (Prod.mk.inj h).1,
         fun h => hc_eq (Prod.mk.inj h).1⟩
      exact False.elim (Set.disjoint_left.mp (hBgDisj c₀ k hbg) hx_seg hx_t2d)

  have hCand₂ : ∀ c₀ < polys₂.length, ∀ k₂ < (polys₂.getD c₀ []).length, ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      (1 - s) • projXY ((polys₂.getD c₀ []).getD k₂ 0) +
        s • projXY ((polys₂.getD c₀ []).getD ((k₂ + 1) % (polys₂.getD c₀ []).length) 0) ∈ T2D →
      c₀ = i.val ∧ (k₂ = m - 1 ∨ k₂ = m ∨ k₂ = m + 1) := by
    intro c₀ hc₀ k₂ hk₂ s hs hx_t2d
    rcases hShiftSurj c₀ hc₀ k₂ hk₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨k₁, hk₁, hne_m, rfl⟩
    · exact ⟨rfl, Or.inr (Or.inl rfl)⟩
    · exact ⟨rfl, Or.inr (Or.inr rfl)⟩
    · have hc₀_1 : c₀ < polys₁.length := hlen.symm ▸ hc₀
      obtain ⟨_, hv1, hv2, _⟩ := hShiftSync c₀ hc₀_1 k₁ hk₁ hne_m
      rw [hv1, hv2] at hx_t2d
      obtain ⟨hc_eq, hk₁_cases⟩ := hCand₁ c₀ hc₀_1 k₁ hk₁ s hs hx_t2d
      subst hc_eq
      rcases hk₁_cases with rfl | rfl
      · have hsh : shiftTriEdge i.val m i.val (m - 1) = m - 1 := by
          dsimp [shiftTriEdge]
          exact ite_eq_right_iff.mpr (fun h => by omega)
        rw [hsh]
        exact ⟨rfl, Or.inl rfl⟩
      · exact False.elim (hne_m rfl)

  
  have opt_sound : ∀ (polys : List (List R3)) (cU kU cO kO : ℕ) (cr : RawPolyCrossing),
      edgePairCrossingOpt polys cU kU cO kO = some cr →
      (cU, kU) ≠ (cO, kO) ∧
      cr.sU ∈ Set.Ioo (0 : ℝ) 1 ∧
      cr.sO ∈ Set.Ioo (0 : ℝ) 1 ∧
      cr.pt = (1 - cr.sU) • projXY ((polys.getD cU []).getD kU 0) +
        cr.sU • projXY ((polys.getD cU []).getD ((kU + 1) % (polys.getD cU []).length) 0) ∧
      cr.pt = (1 - cr.sO) • projXY ((polys.getD cO []).getD kO 0) +
        cr.sO • projXY ((polys.getD cO []).getD ((kO + 1) % (polys.getD cO []).length) 0) := by
    intro polys cU kU cO kO cr hopt
    dsimp only [edgePairCrossingOpt] at hopt
    split_ifs at hopt with hdet0 hguard
    · have hdet_ne :
          ((projXY ((polys.getD cU []).getD ((kU + 1) % (polys.getD cU []).length) 0)).1 -
            (projXY ((polys.getD cU []).getD kU 0)).1) *
          ((projXY ((polys.getD cO []).getD ((kO + 1) % (polys.getD cO []).length) 0)).2 -
            (projXY ((polys.getD cO []).getD kO 0)).2) -
          ((projXY ((polys.getD cU []).getD ((kU + 1) % (polys.getD cU []).length) 0)).2 -
            (projXY ((polys.getD cU []).getD kU 0)).2) *
          ((projXY ((polys.getD cO []).getD ((kO + 1) % (polys.getD cO []).length) 0)).1 -
            (projXY ((polys.getD cO []).getD kO 0)).1) ≠ 0 := by
        intro hz
        exact hdet0 (@decide_eq_true _ (Classical.propDecidable _) hz)
      have hguard' := @of_decide_eq_true _ (Classical.propDecidable _) hguard
      injection hopt with hcr_eq
      subst hcr_eq
      rcases hguard' with ⟨hs0, hs1, ht0, ht1, _⟩
      refine ⟨?_, ⟨hs0, hs1⟩, ⟨ht0, ht1⟩, ?_, ?_⟩
      · rintro ⟨rfl, rfl⟩
        apply hdet_ne
        ring
      · apply Prod.ext <;> { dsimp; ring }
      · generalize projXY ((polys.getD cU []).getD kU 0) = a1 at hdet_ne ⊢
        generalize projXY ((polys.getD cU []).getD ((kU + 1) % (polys.getD cU []).length) 0) = a2 at hdet_ne ⊢
        generalize projXY ((polys.getD cO []).getD kO 0) = b1 at hdet_ne ⊢
        generalize projXY ((polys.getD cO []).getD ((kO + 1) % (polys.getD cO []).length) 0) = b2 at hdet_ne ⊢
        let det := (a2.1 - a1.1) * (b2.2 - b1.2) - (a2.2 - a1.2) * (b2.1 - b1.1)
        let num_s := (b1.1 - a1.1) * (b2.2 - b1.2) - (b1.2 - a1.2) * (b2.1 - b1.1)
        let num_t := (b1.1 - a1.1) * (a2.2 - a1.2) - (b1.2 - a1.2) * (a2.1 - a1.1)
        have hs_det : (num_s / det) * det = num_s := div_mul_cancel₀ num_s hdet_ne
        have ht_det : (num_t / det) * det = num_t := div_mul_cancel₀ num_t hdet_ne
        apply Prod.ext
        · dsimp
          change a1.1 + (num_s / det) * (a2.1 - a1.1) =
            (1 - num_t / det) * b1.1 + (num_t / det) * b2.1
          have hmul :
              (a1.1 + (num_s / det) * (a2.1 - a1.1) -
                ((1 - num_t / det) * b1.1 + (num_t / det) * b2.1)) * det = 0 := by
            dsimp [det, num_s, num_t] at hs_det ht_det ⊢
            linear_combination (a2.1 - a1.1) * hs_det - (b2.1 - b1.1) * ht_det
          exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hdet_ne)
        · dsimp
          change a1.2 + (num_s / det) * (a2.2 - a1.2) =
            (1 - num_t / det) * b1.2 + (num_t / det) * b2.2
          have hmul :
              (a1.2 + (num_s / det) * (a2.2 - a1.2) -
                ((1 - num_t / det) * b1.2 + (num_t / det) * b2.2)) * det = 0 := by
            dsimp [det, num_s, num_t] at hs_det ht_det ⊢
            linear_combination (a2.2 - a1.2) * hs_det - (b2.2 - b1.2) * ht_det
          exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hdet_ne)

  have plCurve_edge_eval : ∀ (P : List R3) (k : ℕ) (hk : k < P.length) (s : ℝ),
      s ∈ Set.Ioo (0 : ℝ) 1 →
      (k : ℝ) + s ∈ Set.Ico (0 : ℝ) (P.length : ℝ) ∧
      plCurve P ((k : ℝ) + s) =
        (1 - s) • P[k]'hk +
        s • P[(k + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk)) := by
    intro P k hk s hs
    have hn_ne : P.length ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt hk)
    have hn_pos : (0 : ℝ) < (P.length : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hk
    have hk_le : (k : ℝ) + 1 ≤ (P.length : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hk)
    have ht0 : (0 : ℝ) ≤ (k : ℝ) + s := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith [hs.1]
    have ht_lt : (k : ℝ) + s < (P.length : ℝ) := by linarith [hs.2]
    refine ⟨⟨ht0, ht_lt⟩, ?_⟩
    unfold plCurve
    simp only [hn_ne, ↓reduceDIte]
    have hfl_div : Int.floor (((k : ℝ) + s) / (P.length : ℝ)) = 0 := by
      rw [Int.floor_eq_iff]
      exact ⟨by simpa using div_nonneg ht0 (le_of_lt hn_pos),
             by simpa using (div_lt_one hn_pos).mpr ht_lt⟩
    have hfl_s : Int.floor ((k : ℝ) + s) = (k : ℤ) := by
      rw [Int.floor_eq_iff]
      exact ⟨by simp [le_of_lt hs.1], by simp [hs.2]⟩
    have hα : (k : ℝ) + s - (k : ℝ) = s := by ring
    have hmod_k : k % P.length = k := Nat.mod_eq_of_lt hk
    simp only [hfl_div, Int.cast_zero, mul_zero, sub_zero, hfl_s, Int.toNat_natCast, hα, hmod_k]

  have opt_eval_ordered : ∀ (polys : List (List R3)) (c₀ kA kB : ℕ) (sA sB : ℝ) (p_star : ℝ × ℝ),
      sA ∈ Set.Ioo (0 : ℝ) 1 →
      sB ∈ Set.Ioo (0 : ℝ) 1 →
      let P := polys.getD c₀ []
      let pA1 := P.getD kA 0
      let pA2 := P.getD ((kA + 1) % P.length) 0
      let pB1 := P.getD kB 0
      let pB2 := P.getD ((kB + 1) % P.length) 0
      p_star = (1 - sA) • projXY pA1 + sA • projXY pA2 →
      p_star = (1 - sB) • projXY pB1 + sB • projXY pB2 →
      det2D (projXY pA2 - projXY pA1) (projXY pB2 - projXY pB1) ≠ 0 →
      projZ pA1 + sA * (projZ pA2 - projZ pA1) < projZ pB1 + sB * (projZ pB2 - projZ pB1) →
      ∃ cr_new : RawPolyCrossing,
        edgePairCrossingOpt polys c₀ kA c₀ kB = some cr_new ∧
        edgePairCrossingOpt polys c₀ kB c₀ kA = none ∧
        cr_new.cU = c₀ ∧ cr_new.kU = kA ∧ cr_new.sU = sA ∧
        cr_new.cO = c₀ ∧ cr_new.kO = kB ∧ cr_new.sO = sB ∧
        cr_new.pt = p_star := by
    intro polys c₀ kA kB sA sB p_star hsA hsB P pA1 pA2 pB1 pB2 hpA hpB hdetAB hzAB
    let a1 := projXY pA1
    let a2 := projXY pA2
    let b1 := projXY pB1
    let b2 := projXY pB2
    have hxy1 : (1 - sA) * a1.1 + sA * a2.1 = (1 - sB) * b1.1 + sB * b2.1 :=
      congrArg Prod.fst (hpA.symm.trans hpB)
    have hxy2 : (1 - sA) * a1.2 + sA * a2.2 = (1 - sB) * b1.2 + sB * b2.2 :=
      congrArg Prod.snd (hpA.symm.trans hpB)
    let dx1 := a2.1 - a1.1
    let dy1 := a2.2 - a1.2
    let dx2 := b2.1 - b1.1
    let dy2 := b2.2 - b1.2
    let det := dx1 * dy2 - dy1 * dx2
    have hdet_ne : det ≠ 0 := hdetAB
    have hrx : b1.1 - a1.1 = sA * dx1 - sB * dx2 := by dsimp [dx1, dx2]; linarith
    have hry : b1.2 - a1.2 = sA * dy1 - sB * dy2 := by dsimp [dy1, dy2]; linarith
    have hs_val : ((b1.1 - a1.1) * dy2 - (b1.2 - a1.2) * dx2) / det = sA := by
      rw [hrx, hry]
      have hnum : (sA * dx1 - sB * dx2) * dy2 - (sA * dy1 - sB * dy2) * dx2 = sA * det := by
        dsimp [det]; ring
      rw [hnum, mul_div_cancel_right₀ sA hdet_ne]
    have ht_val : ((b1.1 - a1.1) * dy1 - (b1.2 - a1.2) * dx1) / det = sB := by
      rw [hrx, hry]
      have hnum : (sA * dx1 - sB * dx2) * dy1 - (sA * dy1 - sB * dy2) * dx1 = sB * det := by
        dsimp [det]; ring
      rw [hnum, mul_div_cancel_right₀ sB hdet_ne]
    have hpt_val : (a1.1 + sA * dx1, a1.2 + sA * dy1) = p_star := by
      rw [hpA]
      apply Prod.ext <;> { dsimp [a1, a2, dx1, dy1]; ring }
    
    have hdec_det_fwd : @decide (det = 0) (Classical.propDecidable _) = false :=
      @decide_eq_false _ (Classical.propDecidable _) hdet_ne
    have hguard_fwd :
        @decide
          (0 < ((b1.1 - a1.1) * dy2 - (b1.2 - a1.2) * dx2) / det ∧
           ((b1.1 - a1.1) * dy2 - (b1.2 - a1.2) * dx2) / det < 1 ∧
           0 < ((b1.1 - a1.1) * dy1 - (b1.2 - a1.2) * dx1) / det ∧
           ((b1.1 - a1.1) * dy1 - (b1.2 - a1.2) * dx1) / det < 1 ∧
           projZ pA1 + (((b1.1 - a1.1) * dy2 - (b1.2 - a1.2) * dx2) / det) * (projZ pA2 - projZ pA1) <
           projZ pB1 + (((b1.1 - a1.1) * dy1 - (b1.2 - a1.2) * dx1) / det) * (projZ pB2 - projZ pB1))
          (Classical.propDecidable _) = true := by
      apply @decide_eq_true _ (Classical.propDecidable _)
      rw [hs_val, ht_val]
      exact ⟨hsA.1, hsA.2, hsB.1, hsB.2, hzAB⟩
    
    let det_rev := dx2 * dy1 - dy2 * dx1
    have hdet_rev_ne : det_rev ≠ 0 := by
      have heq : det_rev = -det := by dsimp [det_rev, det]; ring
      rw [heq]; exact neg_ne_zero.mpr hdet_ne
    have hrx_rev : a1.1 - b1.1 = sB * dx2 - sA * dx1 := by linarith
    have hry_rev : a1.2 - b1.2 = sB * dy2 - sA * dy1 := by linarith
    have hs_rev : ((a1.1 - b1.1) * dy1 - (a1.2 - b1.2) * dx1) / det_rev = sB := by
      rw [hrx_rev, hry_rev]
      have hnum : (sB * dx2 - sA * dx1) * dy1 - (sB * dy2 - sA * dy1) * dx1 = sB * det_rev := by
        dsimp [det_rev]; ring
      rw [hnum, mul_div_cancel_right₀ sB hdet_rev_ne]
    have ht_rev : ((a1.1 - b1.1) * dy2 - (a1.2 - b1.2) * dx2) / det_rev = sA := by
      rw [hrx_rev, hry_rev]
      have hnum : (sB * dx2 - sA * dx1) * dy2 - (sB * dy2 - sA * dy1) * dx2 = sA * det_rev := by
        dsimp [det_rev]; ring
      rw [hnum, mul_div_cancel_right₀ sA hdet_rev_ne]
    have hdec_det_rev : @decide (det_rev = 0) (Classical.propDecidable _) = false :=
      @decide_eq_false _ (Classical.propDecidable _) hdet_rev_ne
    have hguard_rev :
        @decide
          (0 < ((a1.1 - b1.1) * dy1 - (a1.2 - b1.2) * dx1) / det_rev ∧
           ((a1.1 - b1.1) * dy1 - (a1.2 - b1.2) * dx1) / det_rev < 1 ∧
           0 < ((a1.1 - b1.1) * dy2 - (a1.2 - b1.2) * dx2) / det_rev ∧
           ((a1.1 - b1.1) * dy2 - (a1.2 - b1.2) * dx2) / det_rev < 1 ∧
           projZ pB1 + (((a1.1 - b1.1) * dy1 - (a1.2 - b1.2) * dx1) / det_rev) * (projZ pB2 - projZ pB1) <
           projZ pA1 + (((a1.1 - b1.1) * dy2 - (a1.2 - b1.2) * dx2) / det_rev) * (projZ pA2 - projZ pA1))
          (Classical.propDecidable _) = false := by
      apply @decide_eq_false _ (Classical.propDecidable _)
      rw [hs_rev, ht_rev]
      rintro ⟨_, _, _, _, hzBA⟩
      exact lt_asymm hzAB hzBA
    refine ⟨{
      cU := c₀, kU := kA,
      sU := ((b1.1 - a1.1) * dy2 - (b1.2 - a1.2) * dx2) / det,
      cO := c₀, kO := kB,
      sO := ((b1.1 - a1.1) * dy1 - (b1.2 - a1.2) * dx1) / det,
      pt := (a1.1 + (((b1.1 - a1.1) * dy2 - (b1.2 - a1.2) * dx2) / det) * dx1,
             a1.2 + (((b1.1 - a1.1) * dy2 - (b1.2 - a1.2) * dx2) / det) * dy1),
      du := (dx1, dy1),
      doVec := (dx2, dy2),
      isPos := @decide (0 < det_rev) (Classical.propDecidable _)
    }, ?_, ?_, rfl, rfl, hs_val, rfl, rfl, ht_val, ?_⟩
    · unfold edgePairCrossingOpt
      change (if @decide (det = 0) (Classical.propDecidable _) then none else _) = _
      rw [hdec_det_fwd]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hguard_fwd]
      rfl
    · unfold edgePairCrossingOpt
      change (if @decide (det_rev = 0) (Classical.propDecidable _) then none else _) = none
      rw [hdec_det_rev]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hguard_rev]
      rfl
    · dsimp only
      rw [hs_val]
      exact hpt_val

  
  have hdet_abc : det2D (b - a) (c - a) ≠ 0 := hdetXY
  rw [hSeg₁_prev] at hPrevCrossBC
  obtain ⟨s_star, hs_star, t_star, ht_star, hp_star_bc, hp_in_hull, hdet_cross,
    h_thresh, h_disj_ac, h_disj_ab, h_disj_bc⟩ :=
    r1_prev_ray_bary_profile a b c u_prev hdet_abc hUprevOut hPrevCrossBC
  let p_star : ℝ × ℝ := (1 - s_star) • u_prev + s_star • a

  have hNoCr₁ : ∀ cr₁ ∈ rawPolyCrossings polys₁, cr₁.pt ∉ T2D := by
    intro cr₁ hcr₁ hpt₁
    obtain ⟨hcU, hkU, hcO, hkO, _, _, _, _, _, hopt₁⟩ := hCat₁.2.1 cr₁ hcr₁
    obtain ⟨hne_ck, hsU_ioo, hsO_ioo, hpt_U, hpt_O⟩ :=
      opt_sound polys₁ cr₁.cU cr₁.kU cr₁.cO cr₁.kO cr₁ hopt₁
    obtain ⟨hcU_i, hkU_cases⟩ := hCand₁ cr₁.cU hcU cr₁.kU hkU cr₁.sU hsU_ioo (hpt_U ▸ hpt₁)
    obtain ⟨hcO_i, hkO_cases⟩ := hCand₁ cr₁.cO hcO cr₁.kO hkO cr₁.sO hsO_ioo (hpt_O ▸ hpt₁)
    have hk_ne : cr₁.kU ≠ cr₁.kO := fun hk_eq => hne_ck (Prod.ext (hcU_i.trans hcO_i.symm) hk_eq)
    rcases hkU_cases with hkU_eq | hkU_eq <;> rcases hkO_cases with hkO_eq | hkO_eq
    · exact hk_ne (hkU_eq.trans hkO_eq.symm)
    · have hpt_ray : cr₁.pt = (1 - cr₁.sU) • u_prev + cr₁.sU • a := by
        rw [hpt_U, hcU_i, hkU_eq]
        rw [show polys₁.getD i.val [] = P₁ from rfl, hP₁_m_sub1, hmod_P₁_prev, hP₁_m]
      have hpt_ac : cr₁.pt ∈ segment ℝ a c := by
        rw [hpt_O, hcO_i, hkO_eq]
        rw [show polys₁.getD i.val [] = P₁ from rfl, hP₁_m, hmod_P₁_m, hP₁_m1]
        exact ⟨1 - cr₁.sO, cr₁.sO, by linarith [hsO_ioo.2], le_of_lt hsO_ioo.1, by ring, rfl⟩
      rw [hpt_ray] at hpt_ac
      exact h_disj_ac cr₁.sU hsU_ioo hpt_ac
    · have hpt_ray : cr₁.pt = (1 - cr₁.sO) • u_prev + cr₁.sO • a := by
        rw [hpt_O, hcO_i, hkO_eq]
        rw [show polys₁.getD i.val [] = P₁ from rfl, hP₁_m_sub1, hmod_P₁_prev, hP₁_m]
      have hpt_ac : cr₁.pt ∈ segment ℝ a c := by
        rw [hpt_U, hcU_i, hkU_eq]
        rw [show polys₁.getD i.val [] = P₁ from rfl, hP₁_m, hmod_P₁_m, hP₁_m1]
        exact ⟨1 - cr₁.sU, cr₁.sU, by linarith [hsU_ioo.2], le_of_lt hsU_ioo.1, by ring, rfl⟩
      rw [hpt_ray] at hpt_ac
      exact h_disj_ac cr₁.sO hsO_ioo hpt_ac
    · exact hk_ne (hkU_eq.trans hkO_eq.symm)

  
  have hSimple₂ : IsSimplePoly (polys₂[i.val]'hi₂) :=
    hReg₂.1.2.1 (polys₂[i.val]'hi₂) (List.getElem_mem hi₂)
  have hm_sub1_lt₂ : m - 1 < (polys₂[i.val]'hi₂).length := by
    rw [← hP₂_get, hP₂_len]; omega
  have hm1_lt₂ : m + 1 < (polys₂[i.val]'hi₂).length := by
    rw [← hP₂_get, hP₂_len]; omega
  obtain ⟨ht₁_ico, hpl₁⟩ :=
    plCurve_edge_eval (polys₂[i.val]'hi₂) (m - 1) hm_sub1_lt₂ s_star hs_star
  obtain ⟨ht₂_ico, hpl₂⟩ :=
    plCurve_edge_eval (polys₂[i.val]'hi₂) (m + 1) hm1_lt₂ t_star ht_star
  have hv₂_prev1 : (polys₂[i.val]'hi₂)[m - 1]'hm_sub1_lt₂ = U_prev := by
    rw [← getD_eq_getElem_of_lt _ 0 (m - 1) hm_sub1_lt₂, ← hP₂_get, hP₂_m_sub1]
  have hv₂_prev2 :
      (polys₂[i.val]'hi₂)[(m - 1 + 1) % (polys₂[i.val]'hi₂).length]'
        (Nat.mod_lt _ (Nat.zero_lt_of_lt hm_sub1_lt₂)) = A := by
    have hlt_mod : (m - 1 + 1) % P₂.length < P₂.length :=
      Nat.mod_lt _ (by rw [hP₂_len]; omega)
    have heq_get : (polys₂[i.val]'hi₂)[(m - 1 + 1) % (polys₂[i.val]'hi₂).length]'
        (Nat.mod_lt _ (Nat.zero_lt_of_lt hm_sub1_lt₂)) = P₂.getD ((m - 1 + 1) % P₂.length) 0 := by
      rw [getD_eq_getElem_of_lt P₂ 0 _ hlt_mod]
      simp [hP₂_get]
    rw [heq_get, hmod_P₂_prev, hP₂_m]
  have hv₂_m1_1 : (polys₂[i.val]'hi₂)[m + 1]'hm1_lt₂ = B := by
    rw [← getD_eq_getElem_of_lt _ 0 (m + 1) hm1_lt₂, ← hP₂_get, hP₂_m1]
  have hv₂_m1_2 :
      (polys₂[i.val]'hi₂)[(m + 1 + 1) % (polys₂[i.val]'hi₂).length]'
        (Nat.mod_lt _ (Nat.zero_lt_of_lt hm1_lt₂)) = C := by
    have hlt_mod : (m + 1 + 1) % P₂.length < P₂.length :=
      Nat.mod_lt _ (by rw [hP₂_len]; omega)
    have heq_get : (polys₂[i.val]'hi₂)[(m + 1 + 1) % (polys₂[i.val]'hi₂).length]'
        (Nat.mod_lt _ (Nat.zero_lt_of_lt hm1_lt₂)) = P₂.getD ((m + 1 + 1) % P₂.length) 0 := by
      rw [getD_eq_getElem_of_lt P₂ 0 _ hlt_mod]
      simp [hP₂_get]
    rw [heq_get, hmod_P₂_m1, hP₂_m2]
  rw [hv₂_prev1, hv₂_prev2] at hpl₁
  rw [hv₂_m1_1, hv₂_m1_2] at hpl₂

  let τ₁ : ℝ := ((m - 1 : ℕ) : ℝ) + s_star
  let τ₂ : ℝ := ((m + 1 : ℕ) : ℝ) + t_star
  have hτ_lt : τ₁ < τ₂ := by
    have hcast : ((m - 1 : ℕ) : ℝ) + 1 ≤ ((m + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show (m - 1) + 1 ≤ m + 1 by omega)
    dsimp [τ₁, τ₂]
    linarith [hs_star.2, ht_star.1]
  have hX_ne : (1 - s_star) • U_prev + s_star • A ≠ (1 - t_star) • B + t_star • C := by
    intro hX_eq
    have hpl_eq : plCurve (polys₂[i.val]'hi₂) τ₁ = plCurve (polys₂[i.val]'hi₂) τ₂ := by
      dsimp [τ₁, τ₂]; rw [hpl₁, hpl₂, hX_eq]
    have hτ_eq := hSimple₂.2 τ₁ ht₁_ico τ₂ ht₂_ico hpl_eq
    linarith
  have hz_ne :
      projZ U_prev + s_star * (projZ A - projZ U_prev) ≠
      projZ B + t_star * (projZ C - projZ B) := by
    intro hz_eq
    apply hX_ne
    apply PiLp.ext
    intro j
    fin_cases j
    · have h0 := congrArg Prod.fst hp_star_bc
      dsimp [p_star, u_prev, a, b, c, projXY] at h0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact h0
    · have h1 := congrArg Prod.snd hp_star_bc
      dsimp [p_star, u_prev, a, b, c, projXY] at h1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact h1
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      change (1 - s_star) * projZ U_prev + s_star * projZ A =
        (1 - t_star) * projZ B + t_star * projZ C
      linarith

  
  have hSynth₂ :
      ∃ cr_new ∈ rawPolyCrossings polys₂,
        cr_new.pt = p_star ∧
        cr_new.cU = i.val ∧
        cr_new.cO = i.val ∧
        cr_new.kU ≠ cr_new.kO ∧
        ((cr_new.kU = m - 1 ∧ cr_new.sU = s_star ∧ cr_new.kO = m + 1 ∧ cr_new.sO = t_star) ∨
         (cr_new.kU = m + 1 ∧ cr_new.sU = t_star ∧ cr_new.kO = m - 1 ∧ cr_new.sO = s_star)) ∧
        ((edgePairCrossingOpt polys₂ i.val (m - 1) i.val (m + 1) = some cr_new ∧
          edgePairCrossingOpt polys₂ i.val (m + 1) i.val (m - 1) = none) ∨
         (edgePairCrossingOpt polys₂ i.val (m + 1) i.val (m - 1) = some cr_new ∧
          edgePairCrossingOpt polys₂ i.val (m - 1) i.val (m + 1) = none)) := by
    have hk_prev_lt : m - 1 < P₂.length := by rw [hP₂_len]; omega
    have hk_m1_lt : m + 1 < P₂.length := by rw [hP₂_len]; omega
    have hp_prev_eq :
        p_star = (1 - s_star) • projXY (P₂.getD (m - 1) 0) +
          s_star • projXY (P₂.getD ((m - 1 + 1) % P₂.length) 0) := by
      rw [hP₂_m_sub1, hmod_P₂_prev, hP₂_m]
    have hp_bc_eq :
        p_star = (1 - t_star) • projXY (P₂.getD (m + 1) 0) +
          t_star • projXY (P₂.getD ((m + 1 + 1) % P₂.length) 0) := by
      rw [hP₂_m1, hmod_P₂_m1, hP₂_m2]
      exact hp_star_bc
    have hdet_fwd :
        det2D (projXY (P₂.getD ((m - 1 + 1) % P₂.length) 0) - projXY (P₂.getD (m - 1) 0))
              (projXY (P₂.getD ((m + 1 + 1) % P₂.length) 0) - projXY (P₂.getD (m + 1) 0)) ≠ 0 := by
      rw [hP₂_m_sub1, hmod_P₂_prev, hP₂_m, hP₂_m1, hmod_P₂_m1, hP₂_m2]
      exact hdet_cross
    have hdet_rev :
        det2D (projXY (P₂.getD ((m + 1 + 1) % P₂.length) 0) - projXY (P₂.getD (m + 1) 0))
              (projXY (P₂.getD ((m - 1 + 1) % P₂.length) 0) - projXY (P₂.getD (m - 1) 0)) ≠ 0 := by
      intro h0
      apply hdet_fwd
      dsimp [det2D] at h0 ⊢
      linarith
    rcases lt_or_gt_of_ne hz_ne with hz_lt | hz_gt
    · have hz_fwd :
          projZ (P₂.getD (m - 1) 0) +
            s_star * (projZ (P₂.getD ((m - 1 + 1) % P₂.length) 0) - projZ (P₂.getD (m - 1) 0)) <
          projZ (P₂.getD (m + 1) 0) +
            t_star * (projZ (P₂.getD ((m + 1 + 1) % P₂.length) 0) - projZ (P₂.getD (m + 1) 0)) := by
        rw [hP₂_m_sub1, hmod_P₂_prev, hP₂_m, hP₂_m1, hmod_P₂_m1, hP₂_m2]
        exact hz_lt
      obtain ⟨cr_new, hopt12, hopt21, hcU, hkU, hsU, hcO, hkO, hsO, hpt⟩ :=
        opt_eval_ordered polys₂ i.val (m - 1) (m + 1) s_star t_star p_star
          hs_star ht_star hp_prev_eq hp_bc_eq hdet_fwd hz_fwd
      have hmem : cr_new ∈ rawPolyCrossings polys₂ :=
        hCat₂.2.2.1 i.val hi₂ (m - 1) hk_prev_lt i.val hi₂ (m + 1) hk_m1_lt cr_new hopt12
      exact ⟨cr_new, hmem, hpt, hcU, hcO, by omega,
        Or.inl ⟨hkU, hsU, hkO, hsO⟩, Or.inl ⟨hopt12, hopt21⟩⟩
    · have hz_bwd :
          projZ (P₂.getD (m + 1) 0) +
            t_star * (projZ (P₂.getD ((m + 1 + 1) % P₂.length) 0) - projZ (P₂.getD (m + 1) 0)) <
          projZ (P₂.getD (m - 1) 0) +
            s_star * (projZ (P₂.getD ((m - 1 + 1) % P₂.length) 0) - projZ (P₂.getD (m - 1) 0)) := by
        rw [hP₂_m_sub1, hmod_P₂_prev, hP₂_m, hP₂_m1, hmod_P₂_m1, hP₂_m2]
        exact hz_gt
      obtain ⟨cr_new, hopt21, hopt12, hcU, hkU, hsU, hcO, hkO, hsO, hpt⟩ :=
        opt_eval_ordered polys₂ i.val (m + 1) (m - 1) t_star s_star p_star
          ht_star hs_star hp_bc_eq hp_prev_eq hdet_rev hz_bwd
      have hmem : cr_new ∈ rawPolyCrossings polys₂ :=
        hCat₂.2.2.1 i.val hi₂ (m + 1) hk_m1_lt i.val hi₂ (m - 1) hk_prev_lt cr_new hopt21
      exact ⟨cr_new, hmem, hpt, hcU, hcO, by omega,
        Or.inr ⟨hkU, hsU, hkO, hsO⟩, Or.inr ⟨hopt21, hopt12⟩⟩

  obtain ⟨cr_new, hcr_new_mem, hcr_new_pt, hcr_new_cU, hcr_new_cO, hcr_new_kne,
    hcr_new_params, hcr_new_dich⟩ := hSynth₂

  refine ⟨hNoCr₁, cr_new, hcr_new_mem, hcr_new_pt ▸ hp_in_hull, ?_,
    hcr_new_cU, hcr_new_cO, hcr_new_kne, ?_⟩
  · 
    intro cr₂ hcr₂ hpt₂
    obtain ⟨hcU₂, hkU₂, hcO₂, hkO₂, _, _, _, _, _, hopt₂⟩ := hCat₂.2.1 cr₂ hcr₂
    obtain ⟨hne_ck₂, hsU₂, hsO₂, hpt₂_U, hpt₂_O⟩ :=
      opt_sound polys₂ cr₂.cU cr₂.kU cr₂.cO cr₂.kO cr₂ hopt₂
    obtain ⟨hcU₂_i, hkU₂_cases⟩ := hCand₂ cr₂.cU hcU₂ cr₂.kU hkU₂ cr₂.sU hsU₂ (hpt₂_U ▸ hpt₂)
    obtain ⟨hcO₂_i, hkO₂_cases⟩ := hCand₂ cr₂.cO hcO₂ cr₂.kO hkO₂ cr₂.sO hsO₂ (hpt₂_O ▸ hpt₂)
    have hk₂_ne : cr₂.kU ≠ cr₂.kO := fun h => hne_ck₂ (Prod.ext (hcU₂_i.trans hcO₂_i.symm) h)
    
    have h_not_m : ∀ (kA kB : ℕ) (sA sB : ℝ),
        sA ∈ Set.Ioo (0 : ℝ) 1 → sB ∈ Set.Ioo (0 : ℝ) 1 →
        (1 - sA) • projXY (P₂.getD kA 0) + sA • projXY (P₂.getD ((kA + 1) % P₂.length) 0) =
        (1 - sB) • projXY (P₂.getD kB 0) + sB • projXY (P₂.getD ((kB + 1) % P₂.length) 0) →
        kA = m → kB = m - 1 ∨ kB = m + 1 → False := by
      intro kA kB sA sB hsA hsB heq hkA hkB
      subst hkA
      rw [hP₂_m, hmod_P₂_m, hP₂_m1] at heq
      rcases hkB with rfl | rfl
      · rw [hP₂_m_sub1, hmod_P₂_prev, hP₂_m] at heq
        have hmem_ab : (1 - sB) • u_prev + sB • a ∈ segment ℝ a b :=
          ⟨1 - sA, sA, by linarith [hsA.2], le_of_lt hsA.1, by ring, heq⟩
        exact h_disj_ab sB hsB hmem_ab
      · rw [hP₂_m1, hmod_P₂_m1, hP₂_m2] at heq
        have hmem_bc : (1 - sA) • a + sA • b ∈ segment ℝ b c :=
          ⟨1 - sB, sB, by linarith [hsB.2], le_of_lt hsB.1, by ring, heq.symm⟩
        exact h_disj_bc sA hsA hmem_bc
    have hpt₂_eq_P₂ :
        (1 - cr₂.sU) • projXY (P₂.getD cr₂.kU 0) +
          cr₂.sU • projXY (P₂.getD ((cr₂.kU + 1) % P₂.length) 0) =
        (1 - cr₂.sO) • projXY (P₂.getD cr₂.kO 0) +
          cr₂.sO • projXY (P₂.getD ((cr₂.kO + 1) % P₂.length) 0) := by
      have h1 := hpt₂_U
      have h2 := hpt₂_O
      rw [hcU₂_i] at h1
      rw [hcO₂_i] at h2
      exact h1.symm.trans h2
    have hpair_cases :
        (cr₂.kU = m - 1 ∧ cr₂.kO = m + 1) ∨ (cr₂.kU = m + 1 ∧ cr₂.kO = m - 1) := by
      rcases hkU₂_cases with hU | hU | hU <;> rcases hkO₂_cases with hO | hO | hO
      · exact False.elim (hk₂_ne (hU.trans hO.symm))
      · exact False.elim (h_not_m cr₂.kO cr₂.kU cr₂.sO cr₂.sU hsO₂ hsU₂ hpt₂_eq_P₂.symm hO (Or.inl hU))
      · exact Or.inl ⟨hU, hO⟩
      · exact False.elim (h_not_m cr₂.kU cr₂.kO cr₂.sU cr₂.sO hsU₂ hsO₂ hpt₂_eq_P₂ hU (Or.inl hO))
      · exact False.elim (hk₂_ne (hU.trans hO.symm))
      · exact False.elim (h_not_m cr₂.kU cr₂.kO cr₂.sU cr₂.sO hsU₂ hsO₂ hpt₂_eq_P₂ hU (Or.inr hO))
      · exact Or.inr ⟨hU, hO⟩
      · exact False.elim (h_not_m cr₂.kO cr₂.kU cr₂.sO cr₂.sU hsO₂ hsU₂ hpt₂_eq_P₂.symm hO (Or.inr hU))
      · exact False.elim (hk₂_ne (hU.trans hO.symm))
    rw [hcU₂_i, hcO₂_i] at hopt₂
    rcases hpair_cases with ⟨hkU_eq, hkO_eq⟩ | ⟨hkU_eq, hkO_eq⟩
    · rw [hkU_eq, hkO_eq] at hopt₂
      rcases hcr_new_dich with ⟨h12, _⟩ | ⟨_, h12_none⟩
      · rw [h12] at hopt₂
        injection hopt₂ with heq
        exact heq.symm
      · rw [h12_none] at hopt₂
        cases hopt₂
    · rw [hkU_eq, hkO_eq] at hopt₂
      rcases hcr_new_dich with ⟨_, h21_none⟩ | ⟨h21, _⟩
      · rw [h21_none] at hopt₂
        cases hopt₂
      · rw [h21] at hopt₂
        injection hopt₂ with heq
        exact heq.symm
  · 
    dsimp only
    let tU : ℝ := (cr_new.kU : ℝ) + cr_new.sU
    let tO : ℝ := (cr_new.kO : ℝ) + cr_new.sO
    have hmin_eq : min tU tO = τ₁ := by
      rcases hcr_new_params with ⟨hkU, hsU, hkO, hsO⟩ | ⟨hkU, hsU, hkO, hsO⟩
      · have htU_eq : tU = τ₁ := by dsimp [tU, τ₁]; rw [hkU, hsU]
        have htO_eq : tO = τ₂ := by dsimp [tO, τ₂]; rw [hkO, hsO]
        rw [htU_eq, htO_eq]
        exact min_eq_left (le_of_lt hτ_lt)
      · have htU_eq : tU = τ₂ := by dsimp [tU, τ₂]; rw [hkU, hsU]
        have htO_eq : tO = τ₁ := by dsimp [tO, τ₁]; rw [hkO, hsO]
        rw [htU_eq, htO_eq]
        exact min_eq_right (le_of_lt hτ_lt)
    have hmax_eq : max tU tO = τ₂ := by
      rcases hcr_new_params with ⟨hkU, hsU, hkO, hsO⟩ | ⟨hkU, hsU, hkO, hsO⟩
      · have htU_eq : tU = τ₁ := by dsimp [tU, τ₁]; rw [hkU, hsU]
        have htO_eq : tO = τ₂ := by dsimp [tO, τ₂]; rw [hkO, hsO]
        rw [htU_eq, htO_eq]
        exact max_eq_right (le_of_lt hτ_lt)
      · have htU_eq : tU = τ₂ := by dsimp [tU, τ₂]; rw [hkU, hsU]
        have htO_eq : tO = τ₁ := by dsimp [tO, τ₁]; rw [hkO, hsO]
        rw [htU_eq, htO_eq]
        exact max_eq_left (le_of_lt hτ_lt)
    have ext_slot_bound : ∀ (pt : ℝ × ℝ) (k : ℕ) (s : ℝ),
        pt ∉ T2D →
        s ∈ Set.Ioo (0 : ℝ) 1 →
        pt = (1 - s) • projXY (P₁.getD k 0) + s • projXY (P₁.getD ((k + 1) % P₁.length) 0) →
        (k < m → (k : ℝ) + s < min tU tO) ∧
        (m < k → max tU tO < ((k + 1 : ℕ) : ℝ) + s) := by
      intro pt k s hpt_out hs hpt_eq
      rw [hmin_eq, hmax_eq]
      constructor
      · intro hk_lt_m
        by_cases hk_lt_prev : k < m - 1
        · have hcast : (k : ℝ) + 1 ≤ ((m - 1 : ℕ) : ℝ) := by
            exact_mod_cast (show k + 1 ≤ m - 1 by omega)
          dsimp [τ₁]
          linarith [hs.2, hs_star.1]
        · have hk_eq : k = m - 1 := by omega
          subst hk_eq
          rw [hP₁_m_sub1, hmod_P₁_prev, hP₁_m] at hpt_eq
          rw [hpt_eq] at hpt_out
          have hs_lt : s < s_star := h_thresh s hs hpt_out
          dsimp [τ₁]
          linarith
      · intro hm_lt_k
        have hcast : ((m + 1 : ℕ) : ℝ) + 1 ≤ ((k + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show (m + 1) + 1 ≤ k + 1 by omega)
        dsimp [τ₂]
        linarith [ht_star.2, hs.1]
    intro cr₁ hcr₁
    have hpt_out : cr₁.pt ∉ T2D := hNoCr₁ cr₁ hcr₁
    obtain ⟨_, _, _, _, _, _, _, _, _, hopt₁⟩ := hCat₁.2.1 cr₁ hcr₁
    obtain ⟨_, hsU_ioo, hsO_ioo, hpt_U, hpt_O⟩ :=
      opt_sound polys₁ cr₁.cU cr₁.kU cr₁.cO cr₁.kO cr₁ hopt₁
    refine ⟨?_, ?_⟩
    · intro hcU_eq
      rw [hcU_eq] at hpt_U
      exact ext_slot_bound cr₁.pt cr₁.kU cr₁.sU hpt_out hsU_ioo hpt_U
    · intro hcO_eq
      rw [hcO_eq] at hpt_O
      exact ext_slot_bound cr₁.pt cr₁.kO cr₁.sO hpt_out hsO_ioo hpt_O


theorem r1_subbranch_next_to_twist_spec (polys₁ polys₂ : List (List R3)) (scs : List ℕ) (q : ℕ)
    (i : Fin polys₁.length) (L₁ : List R3) (A B C : R3) (L₂ : List R3)
    (hCom : CommonTriRegular polys₁ polys₂ i L₁ A B C L₂)
    (hSync : TriCommonSync polys₁ polys₂ scs q i L₁ A B C L₂)
    (hBgDisj : ∀ c k, IsNonIncBgEdgeIdx polys₁ i L₁.length c k →
      Disjoint (polyEdgeSeg2D polys₁ c k) (triHull2D (projXY A, projXY B, projXY C)))
    (hNextTwist : IsR1SubbranchNext polys₁ i L₁.length A B C) :
    R1TwistCrossingSpec polys₁ polys₂ i L₁.length A B C :=
by
  let m : ℕ := L₁.length
  let a : ℝ × ℝ := projXY A
  let b : ℝ × ℝ := projXY B
  let c : ℝ × ℝ := projXY C
  let T2D : Set (ℝ × ℝ) := triHull2D (a, b, c)
  let D : ℝ := det2D (b - a) (c - a)
  let β : ℝ × ℝ → ℝ := fun x => det2D (x - a) (c - a) / D
  let γ : ℝ × ℝ → ℝ := fun x => det2D (b - a) (x - a) / D
  let α : ℝ × ℝ → ℝ := fun x => 1 - β x - γ x

  rcases hCom with ⟨hReg₁, hReg₂, hm, hDetXY, ⟨hlen, _, hP₁_eq, hP₂_eq⟩, _⟩
  rcases hSync with ⟨_, _, hCat₁, hCat₂, _, _, _, _, hShiftSync, hShiftSurj, _⟩
  rcases hCat₁ with ⟨_, hCat₁_mem, _, _, _⟩
  rcases hCat₂ with ⟨_, hCat₂_mem, hCat₂_complete, hCat₂_pt_inj, _⟩
  rcases hNextTwist with ⟨hPrevInt_raw, hu_next_out, hp_nonempty_raw⟩

  have hD : D ≠ 0 := hDetXY

  
  have hβ_a : β a = 0 := by simp [β, det2D]
  have hγ_a : γ a = 0 := by simp [γ, det2D]
  have hα_a : α a = 1 := by simp [α, hβ_a, hγ_a]
  have hβ_b : β b = 1 := div_self hD
  have hγ_b : γ b = 0 := by
    dsimp [γ, det2D]; ring
  have hα_b : α b = 0 := by simp [α, hβ_b, hγ_b]
  have hβ_c : β c = 0 := by
    dsimp [β, det2D]; ring
  have hγ_c : γ c = 1 := div_self hD
  have hα_c : α c = 0 := by simp [α, hβ_c, hγ_c]

  have hβ_aff : ∀ (x y : ℝ × ℝ) (u v : ℝ), u + v = 1 →
      β (u • x + v • y) = u * β x + v * β y := by
    intro x y u v huv
    have hv : v = 1 - u := by linarith
    rw [hv]
    dsimp [β, det2D]
    field_simp [hD]
    ring

  have hγ_aff : ∀ (x y : ℝ × ℝ) (u v : ℝ), u + v = 1 →
      γ (u • x + v • y) = u * γ x + v * γ y := by
    intro x y u v huv
    have hv : v = 1 - u := by linarith
    rw [hv]
    dsimp [γ, det2D]
    field_simp [hD]
    ring

  have hα_aff : ∀ (x y : ℝ × ℝ) (u v : ℝ), u + v = 1 →
      α (u • x + v • y) = u * α x + v * α y := by
    intro x y u v huv
    dsimp only [α]
    rw [hβ_aff x y u v huv, hγ_aff x y u v huv]
    have hv : v = 1 - u := by linarith
    rw [hv]
    ring

  have h_reconstruct : ∀ x : ℝ × ℝ, α x • a + β x • b + γ x • c = x := by
    intro x
    ext
    · change α x * a.1 + β x * b.1 + γ x * c.1 = x.1
      dsimp [α, β, γ]
      field_simp [hD]
      dsimp [D, det2D]
      ring
    · change α x * a.2 + β x * b.2 + γ x * c.2 = x.2
      dsimp [α, β, γ]
      field_simp [hD]
      dsimp [D, det2D]
      ring

  have hT2D_iff : ∀ x : ℝ × ℝ, x ∈ T2D ↔ 0 ≤ α x ∧ 0 ≤ β x ∧ 0 ≤ γ x := by
    let S : Set (ℝ × ℝ) := {x | 0 ≤ α x ∧ 0 ≤ β x ∧ 0 ≤ γ x}
    have hS_sub : T2D ⊆ S := by
      apply convexHull_min
      · intro x hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨by rw [hα_a]; norm_num, by rw [hβ_a], by rw [hγ_a]⟩
        · exact ⟨by rw [hα_b], by rw [hβ_b]; norm_num, by rw [hγ_b]⟩
        · exact ⟨by rw [hα_c], by rw [hβ_c], by rw [hγ_c]; norm_num⟩
      · intro x hx y hy u v hu hv huv
        refine ⟨?_, ?_, ?_⟩
        · rw [hα_aff x y u v huv]; exact add_nonneg (mul_nonneg hu hx.1) (mul_nonneg hv hy.1)
        · rw [hβ_aff x y u v huv]; exact add_nonneg (mul_nonneg hu hx.2.1) (mul_nonneg hv hy.2.1)
        · rw [hγ_aff x y u v huv]; exact add_nonneg (mul_nonneg hu hx.2.2) (mul_nonneg hv hy.2.2)
    intro x
    constructor
    · intro hx; exact hS_sub hx
    · rintro ⟨hαx, hβx, hγx⟩
      have ha_mem : a ∈ T2D := subset_convexHull ℝ {a, b, c} (by simp)
      have hb_mem : b ∈ T2D := subset_convexHull ℝ {a, b, c} (by simp)
      have hc_mem : c ∈ T2D := subset_convexHull ℝ {a, b, c} (by simp)
      have hconv : Convex ℝ T2D := convex_convexHull ℝ {a, b, c}
      let w := β x + γ x
      by_cases hw0 : w = 0
      · have hβ0 : β x = 0 := by dsimp [w] at hw0; linarith
        have hγ0 : γ x = 0 := by dsimp [w] at hw0; linarith
        have hα1 : α x = 1 := by dsimp [α]; linarith
        have hx_eq := h_reconstruct x
        rw [hα1, hβ0, hγ0, one_smul, zero_smul, zero_smul, add_zero, add_zero] at hx_eq
        rw [← hx_eq]
        exact ha_mem
      · have hw_pos : 0 < w := lt_of_le_of_ne (add_nonneg hβx hγx) (Ne.symm hw0)
        let u := β x / w
        let v := γ x / w
        have huv : u + v = 1 := by dsimp [u, v]; rw [← add_div]; exact div_self hw0
        have hq0_mem : u • b + v • c ∈ T2D :=
          hconv hb_mem hc_mem (div_nonneg hβx hw_pos.le) (div_nonneg hγx hw_pos.le) huv
        have hαw : α x + w = 1 := by dsimp [α, w]; ring
        have hx_mem : α x • a + w • (u • b + v • c) ∈ T2D :=
          hconv ha_mem hq0_mem hαx hw_pos.le hαw
        have h_comb : α x • a + w • (u • b + v • c) = x := by
          rw [smul_add, ← mul_smul, ← mul_smul,
            mul_div_cancel₀ (β x) hw0, mul_div_cancel₀ (γ x) hw0, ← add_assoc]
          exact h_reconstruct x
        rwa [h_comb] at hx_mem

  have h_side_ac : ∀ θ : ℝ, β ((1 - θ) • a + θ • c) = 0 := by
    intro θ
    rw [hβ_aff a c (1 - θ) θ (by ring), hβ_a, hβ_c]
    ring

  have h_side_ab : ∀ θ ∈ Set.Ioo (0 : ℝ) 1,
      0 < α ((1 - θ) • a + θ • b) ∧
      0 < β ((1 - θ) • a + θ • b) ∧
      γ ((1 - θ) • a + θ • b) = 0 := by
    intro θ ⟨hθ0, hθ1⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hα_aff a b (1 - θ) θ (by ring), hα_a, hα_b]; linarith
    · rw [hβ_aff a b (1 - θ) θ (by ring), hβ_a, hβ_b]; linarith
    · rw [hγ_aff a b (1 - θ) θ (by ring), hγ_a, hγ_b]; ring

  have h_side_bc : ∀ θ : ℝ, α ((1 - θ) • b + θ • c) = 0 := by
    intro θ
    rw [hα_aff b c (1 - θ) θ (by ring), hα_b, hα_c]
    ring

  
  have hi₂ : i.val < polys₂.length := hlen ▸ i.isLt
  let P₁ : List R3 := polys₁[i.val]'i.isLt
  let P₂ : List R3 := polys₂[i.val]'hi₂
  have hP₁_getD : polys₁.getD i.val [] = P₁ := List.getD_eq_getElem polys₁ [] i.isLt
  have hP₂_getD : polys₂.getD i.val [] = P₂ := List.getD_eq_getElem polys₂ [] hi₂
  have hP₁_len : P₁.length = m + 2 + L₂.length := by
    simp [P₁, hP₁_eq, m]; omega
  have hP₂_len : P₂.length = m + 3 + L₂.length := by
    simp [P₂, hP₂_eq, m]; omega

  have getD_append_zero : ∀ (xs ys : List R3) (x : R3),
      (xs ++ x :: ys).getD xs.length 0 = x := by
    intro xs ys x
    have hlt : xs.length < (xs ++ x :: ys).length := by simp
    rw [List.getD_eq_getElem (xs ++ x :: ys) 0 hlt,
        List.getElem_append_right (le_refl xs.length)]
    simp

  have hP₁_m : P₁.getD m 0 = A := by
    have hc : P₁ = L₁ ++ (A :: C :: L₂) := by simpa [P₁, List.append_assoc] using hP₁_eq
    rw [hc]
    exact getD_append_zero L₁ (C :: L₂) A

  have hP₁_m1 : P₁.getD (m + 1) 0 = C := by
    have hc : P₁ = (L₁ ++ [A]) ++ C :: L₂ := by simpa [P₁, List.append_assoc] using hP₁_eq
    have hlenA : (L₁ ++ [A]).length = m + 1 := by simp [m]
    rw [hc, ← hlenA]
    exact getD_append_zero (L₁ ++ [A]) L₂ C

  have hP₂_m : P₂.getD m 0 = A := by
    have hc : P₂ = L₁ ++ (A :: B :: C :: L₂) := by simpa [P₂, List.append_assoc] using hP₂_eq
    rw [hc]
    exact getD_append_zero L₁ (B :: C :: L₂) A

  have hP₂_m1 : P₂.getD (m + 1) 0 = B := by
    have hc : P₂ = (L₁ ++ [A]) ++ B :: C :: L₂ := by simpa [P₂, List.append_assoc] using hP₂_eq
    have hlenA : (L₁ ++ [A]).length = m + 1 := by simp [m]
    rw [hc, ← hlenA]
    exact getD_append_zero (L₁ ++ [A]) (C :: L₂) B

  have hP₂_m2 : P₂.getD (m + 2) 0 = C := by
    have hc : P₂ = (L₁ ++ [A, B]) ++ C :: L₂ := by simpa [P₂, List.append_assoc] using hP₂_eq
    have hlenAB : (L₁ ++ [A, B]).length = m + 2 := by simp [m]
    rw [hc, ← hlenAB]
    exact getD_append_zero (L₁ ++ [A, B]) L₂ C

  let u_prev : ℝ × ℝ := projXY (P₁.getD (m - 1) 0)
  let U_next : R3 := P₁.getD ((m + 2) % P₁.length) 0
  let u_next : ℝ × ℝ := projXY U_next

  have hm_prev_mod : (m - 1 + 1) % P₁.length = m := by
    rw [show m - 1 + 1 = m by omega]
    exact Nat.mod_eq_of_lt (by omega)
  have hm_mod_P₁ : (m + 1) % P₁.length = m + 1 := Nat.mod_eq_of_lt (by omega)
  have hm_mod_P₂ : (m + 1) % P₂.length = m + 1 := Nat.mod_eq_of_lt (by omega)
  have hm1_mod_P₂ : (m + 2) % P₂.length = m + 2 := Nat.mod_eq_of_lt (by omega)

  have hP₂_m3 : P₂.getD ((m + 3) % P₂.length) 0 = U_next := by
    have hne : (i.val, m + 1) ≠ (i.val, m) := by
      intro h; have := (Prod.mk.inj h).2; omega
    have hsh := hShiftSync i.val i.isLt (m + 1) (by rw [hP₁_getD]; omega) hne
    have hsh_eq : shiftTriEdge i.val m i.val (m + 1) = m + 2 := by
      simp [shiftTriEdge]
    have h2 := hsh.2.2.1
    rw [hsh_eq, hP₁_getD, hP₂_getD] at h2
    exact h2

  have hu_prev_ne : u_prev ≠ a := by
    have hnv := hReg₁.2.1 P₁ (List.getElem_mem i.isLt) ⟨m - 1, by omega⟩
    rw [← List.getD_eq_getElem P₁ 0 _, ← List.getD_eq_getElem P₁ 0 _] at hnv
    dsimp only at hnv
    rw [hm_prev_mod, hP₁_m] at hnv
    exact Ne.symm hnv

  have hSeg_prev : polyEdgeSeg2D polys₁ i.val (m - 1) = segment ℝ u_prev a := by
    dsimp [polyEdgeSeg2D]
    rw [hP₁_getD, hm_prev_mod, hP₁_m]

  have hSeg_next : polyEdgeSeg2D polys₁ i.val (m + 1) = segment ℝ c u_next := by
    dsimp [polyEdgeSeg2D]
    rw [hP₁_getD, hP₁_m1]

  have hPrev_excl : ∀ s ∈ Set.Ioo (0 : ℝ) 1, (1 - s) • u_prev + s • a ∉ T2D := by
    intro s ⟨hs0, hs1⟩ hmem
    let q := (1 - s) • u_prev + s • a
    have hq_seg : q ∈ segment ℝ u_prev a := by
      rw [segment_eq_image]
      exact ⟨s, ⟨hs0.le, hs1.le⟩, rfl⟩
    have hq_inter : q ∈ polyEdgeSeg2D polys₁ i.val (m - 1) ∩ T2D := by
      rw [hSeg_prev]
      exact ⟨hq_seg, hmem⟩
    rw [hPrevInt_raw] at hq_inter
    have hq_eq_a : q = a := hq_inter
    apply hu_prev_ne
    have h1 := congrArg Prod.fst hq_eq_a
    have h2 := congrArg Prod.snd hq_eq_a
    dsimp [q] at h1 h2
    have h1s : 1 - s ≠ 0 := by linarith
    have hx : u_prev.1 = a.1 := by
      have : (1 - s) * (u_prev.1 - a.1) = 0 := by linarith
      rcases mul_eq_zero.mp this with hc0 | hc1
      · exact False.elim (h1s hc0)
      · linarith
    have hy : u_prev.2 = a.2 := by
      have : (1 - s) * (u_prev.2 - a.2) = 0 := by linarith
      rcases mul_eq_zero.mp this with hc0 | hc1
      · exact False.elim (h1s hc0)
      · linarith
    exact Prod.ext hx hy

  
  rw [hSeg_next] at hp_nonempty_raw
  obtain ⟨pStar, hp_seg_next, hp_open_ab⟩ := hp_nonempty_raw
  rw [openSegment_eq_image] at hp_open_ab
  obtain ⟨tStar, ⟨htStar0, htStar1⟩, hp_ab⟩ := hp_open_ab
  rw [segment_eq_image] at hp_seg_next
  obtain ⟨sStar, ⟨hsStar0_le, hsStar1_le⟩, hp_next⟩ := hp_seg_next
  change (1 - tStar) • a + tStar • b = pStar at hp_ab
  change (1 - sStar) • c + sStar • u_next = pStar at hp_next

  have ⟨hα_pStar_pos, hβ_pStar_pos, hγ_pStar_zero⟩ :=
    h_side_ab tStar ⟨htStar0, htStar1⟩
  rw [hp_ab] at hα_pStar_pos hβ_pStar_pos hγ_pStar_zero
  have hpStar_mem : pStar ∈ T2D :=
    (hT2D_iff pStar).mpr ⟨hα_pStar_pos.le, hβ_pStar_pos.le, by rw [hγ_pStar_zero]⟩

  have hsStar0 : 0 < sStar := by
    rcases eq_or_lt_of_le hsStar0_le with rfl | hpos
    · simp at hp_next
      subst hp_next
      linarith [hγ_c, hγ_pStar_zero]
    · exact hpos

  have hsStar1 : sStar < 1 := by
    rcases eq_or_lt_of_le hsStar1_le with rfl | hlt
    · simp at hp_next
      subst hp_next
      exact False.elim (hu_next_out hpStar_mem)
    · exact hlt

  have hdet_twist : det2D (b - a) (u_next - c) ≠ 0 := by
    intro h0
    apply hD
    have h_eq : (1 - sStar) • c + sStar • u_next = (1 - tStar) • a + tStar • b :=
      hp_next.trans hp_ab.symm
    have h1 := congrArg Prod.fst h_eq
    have h2 := congrArg Prod.snd h_eq
    dsimp at h1 h2
    have hx : sStar * (u_next.1 - c.1) = -(c.1 - a.1) + tStar * (b.1 - a.1) := by linarith
    have hy : sStar * (u_next.2 - c.2) = -(c.2 - a.2) + tStar * (b.2 - a.2) := by linarith
    have hmul : sStar * det2D (b - a) (u_next - c) = -D := by
      dsimp [D, det2D]
      calc
        sStar * ((b.1 - a.1) * (u_next.2 - c.2) - (b.2 - a.2) * (u_next.1 - c.1))
          = (b.1 - a.1) * (sStar * (u_next.2 - c.2)) -
              (b.2 - a.2) * (sStar * (u_next.1 - c.1)) := by ring
        _ = (b.1 - a.1) * (-(c.2 - a.2) + tStar * (b.2 - a.2)) -
              (b.2 - a.2) * (-(c.1 - a.1) + tStar * (b.1 - a.1)) := by rw [hx, hy]
        _ = -((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)) := by ring
    rw [h0, mul_zero] at hmul
    linarith

  have hα_unext : α u_next = α pStar / sStar := by
    have h := hα_aff c u_next (1 - sStar) sStar (by ring)
    rw [hp_next, hα_c, mul_zero, zero_add] at h
    exact eq_div_of_mul_eq hsStar0.ne' (by linarith)

  have hβ_unext : β u_next = β pStar / sStar := by
    have h := hβ_aff c u_next (1 - sStar) sStar (by ring)
    rw [hp_next, hβ_c, mul_zero, zero_add] at h
    exact eq_div_of_mul_eq hsStar0.ne' (by linarith)

  have hγ_unext : γ u_next = (sStar - 1) / sStar := by
    have h := hγ_aff c u_next (1 - sStar) sStar (by ring)
    rw [hp_next, hγ_c, hγ_pStar_zero, mul_one] at h
    exact eq_div_of_mul_eq hsStar0.ne' (by linarith)

  have hNext_profile : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      let q := (1 - s) • c + s • u_next
      0 < α q ∧ 0 < β q ∧ (γ q = 0 ↔ s = sStar) ∧ (q ∉ T2D ↔ sStar < s) := by
    intro s ⟨hs0, hs1⟩
    let q := (1 - s) • c + s • u_next
    have hαq : 0 < α q := by
      have h : α q = (s / sStar) * α pStar := by
        dsimp [q]
        rw [hα_aff c u_next (1 - s) s (by ring), hα_c, hα_unext]
        ring
      rw [h]
      exact mul_pos (div_pos hs0 hsStar0) hα_pStar_pos
    have hβq : 0 < β q := by
      have h : β q = (s / sStar) * β pStar := by
        dsimp [q]
        rw [hβ_aff c u_next (1 - s) s (by ring), hβ_c, hβ_unext]
        ring
      rw [h]
      exact mul_pos (div_pos hs0 hsStar0) hβ_pStar_pos
    have hγq_eq : γ q = (sStar - s) / sStar := by
      dsimp [q]
      rw [hγ_aff c u_next (1 - s) s (by ring), hγ_c, hγ_unext]
      field_simp [hsStar0.ne']
      ring
    refine ⟨hαq, hβq, ?_, ?_⟩
    · rw [hγq_eq]
      constructor
      · intro h0
        have := (div_eq_zero_iff.mp h0).resolve_right hsStar0.ne'
        linarith
      · rintro rfl
        simp
    · rw [hT2D_iff]
      constructor
      · intro hnot
        by_contra hle
        have hle' : s ≤ sStar := le_of_not_gt hle
        apply hnot
        refine ⟨hαq.le, hβq.le, ?_⟩
        rw [hγq_eq]
        exact div_nonneg (by linarith) hsStar0.le
      · intro hlt ⟨_, _, hγ_nonneg⟩
        rw [hγq_eq] at hγ_nonneg
        have hneg : (sStar - s) / sStar < 0 := div_neg_of_neg_of_pos (by linarith) hsStar0
        linarith

  
  have cramer_pt_eq : ∀ (a1 a2 b1 b2 : ℝ × ℝ),
      ((a2.1 - a1.1) * (b2.2 - b1.2) - (a2.2 - a1.2) * (b2.1 - b1.1)) ≠ 0 →
      let dx1 := a2.1 - a1.1
      let dy1 := a2.2 - a1.2
      let dx2 := b2.1 - b1.1
      let dy2 := b2.2 - b1.2
      let det := dx1 * dy2 - dy1 * dx2
      let s := ((b1.1 - a1.1) * dy2 - (b1.2 - a1.2) * dx2) / det
      let t := ((b1.1 - a1.1) * dy1 - (b1.2 - a1.2) * dx1) / det
      (a1.1 + s * dx1, a1.2 + s * dy1) = (1 - t) • b1 + t • b2 := by
    intro a1 a2 b1 b2 hdet
    let dx1 := a2.1 - a1.1
    let dy1 := a2.2 - a1.2
    let dx2 := b2.1 - b1.1
    let dy2 := b2.2 - b1.2
    let det := dx1 * dy2 - dy1 * dx2
    have hdet' : det ≠ 0 := hdet
    let ns := (b1.1 - a1.1) * dy2 - (b1.2 - a1.2) * dx2
    let nt := (b1.1 - a1.1) * dy1 - (b1.2 - a1.2) * dx1
    have hsD : (ns / det) * det = ns := div_mul_cancel₀ ns hdet'
    have htD : (nt / det) * det = nt := div_mul_cancel₀ nt hdet'
    ext
    · change a1.1 + (ns / det) * dx1 = (1 - nt / det) * b1.1 + (nt / det) * b2.1
      apply mul_right_cancel₀ hdet'
      calc
        (a1.1 + (ns / det) * dx1) * det
          = a1.1 * det + ((ns / det) * det) * dx1 := by ring
        _ = a1.1 * det + ns * dx1 := by rw [hsD]
        _ = b1.1 * det + nt * (b2.1 - b1.1) := by dsimp [det, ns, nt, dx1, dy1, dx2, dy2]; ring
        _ = b1.1 * det + ((nt / det) * det) * (b2.1 - b1.1) := by rw [htD]
        _ = ((1 - nt / det) * b1.1 + (nt / det) * b2.1) * det := by ring
    · change a1.2 + (ns / det) * dy1 = (1 - nt / det) * b1.2 + (nt / det) * b2.2
      apply mul_right_cancel₀ hdet'
      calc
        (a1.2 + (ns / det) * dy1) * det
          = a1.2 * det + ((ns / det) * det) * dy1 := by ring
        _ = a1.2 * det + ns * dy1 := by rw [hsD]
        _ = b1.2 * det + nt * (b2.2 - b1.2) := by dsimp [det, ns, nt, dx1, dy1, dx2, dy2]; ring
        _ = b1.2 * det + ((nt / det) * det) * (b2.2 - b1.2) := by rw [htD]
        _ = ((1 - nt / det) * b1.2 + (nt / det) * b2.2) * det := by ring

  have hEdgeCross_fwd : ∀ (polys : List (List R3)) (cU kU cO kO : ℕ) (cr : RawPolyCrossing),
      edgePairCrossingOpt polys cU kU cO kO = some cr →
      let PU := polys.getD cU []
      let PO := polys.getD cO []
      let a1 := projXY (PU.getD kU 0)
      let a2 := projXY (PU.getD ((kU + 1) % PU.length) 0)
      let b1 := projXY (PO.getD kO 0)
      let b2 := projXY (PO.getD ((kO + 1) % PO.length) 0)
      (cU, kU) ≠ (cO, kO) ∧
      0 < cr.sU ∧ cr.sU < 1 ∧ 0 < cr.sO ∧ cr.sO < 1 ∧
      cr.pt = (1 - cr.sU) • a1 + cr.sU • a2 ∧
      cr.pt = (1 - cr.sO) • b1 + cr.sO • b2 := by
    intro polys cU kU cO kO cr hopt
    dsimp only
    unfold edgePairCrossingOpt at hopt
    dsimp only at hopt
    simp only [decide_eq_true_eq] at hopt
    split_ifs at hopt with hdet hcond
    rcases Option.some.inj hopt with rfl
    rcases hcond with ⟨hs0, hs1, ht0, ht1, _⟩
    refine ⟨?_, hs0, hs1, ht0, ht1, ?_, ?_⟩
    · rintro hpair
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      apply hdet
      ring
    · ext <;> (dsimp; ring)
    · exact cramer_pt_eq _ _ _ _ hdet

  have hEdgeCross_bwd : ∀ (cU kU cO kO : ℕ) (s₀ t₀ : ℝ),
      let PU := polys₂.getD cU []
      let PO := polys₂.getD cO []
      let p1 := PU.getD kU 0
      let p2 := PU.getD ((kU + 1) % PU.length) 0
      let q1 := PO.getD kO 0
      let q2 := PO.getD ((kO + 1) % PO.length) 0
      let a1 := projXY p1
      let a2 := projXY p2
      let b1 := projXY q1
      let b2 := projXY q2
      0 < s₀ → s₀ < 1 → 0 < t₀ → t₀ < 1 →
      (1 - s₀) • a1 + s₀ • a2 = (1 - t₀) • b1 + t₀ • b2 →
      det2D (a2 - a1) (b2 - b1) ≠ 0 →
      (1 - s₀) * projZ p1 + s₀ * projZ p2 < (1 - t₀) * projZ q1 + t₀ * projZ q2 →
      ∃ cr : RawPolyCrossing,
        edgePairCrossingOpt polys₂ cU kU cO kO = some cr ∧
        cr.cU = cU ∧ cr.kU = kU ∧ cr.sU = s₀ ∧
        cr.cO = cO ∧ cr.kO = kO ∧ cr.sO = t₀ ∧
        cr.pt = (1 - s₀) • a1 + s₀ • a2 := by
    intro cU kU cO kO s₀ t₀
    dsimp only
    intro hs0 hs1 ht0 ht1 hpt_eq hdet_ne hz_lt
    let PU := polys₂.getD cU []
    let PO := polys₂.getD cO []
    let p1 := PU.getD kU 0
    let p2 := PU.getD ((kU + 1) % PU.length) 0
    let q1 := PO.getD kO 0
    let q2 := PO.getD ((kO + 1) % PO.length) 0
    let a1 := projXY p1
    let a2 := projXY p2
    let b1 := projXY q1
    let b2 := projXY q2
    let dx1 := a2.1 - a1.1
    let dy1 := a2.2 - a1.2
    let dx2 := b2.1 - b1.1
    let dy2 := b2.2 - b1.2
    let det := dx1 * dy2 - dy1 * dx2
    have hdet' : det ≠ 0 := hdet_ne
    have h1 := congrArg Prod.fst hpt_eq
    have h2 := congrArg Prod.snd hpt_eq
    dsimp at h1 h2
    have hrx : b1.1 - a1.1 = s₀ * dx1 - t₀ * dx2 := by dsimp [dx1, dx2]; linarith
    have hry : b1.2 - a1.2 = s₀ * dy1 - t₀ * dy2 := by dsimp [dy1, dy2]; linarith
    have hs_eq : ((b1.1 - a1.1) * dy2 - (b1.2 - a1.2) * dx2) / det = s₀ := by
      rw [div_eq_iff hdet', hrx, hry]
      dsimp [det]
      ring
    have ht_eq : ((b1.1 - a1.1) * dy1 - (b1.2 - a1.2) * dx1) / det = t₀ := by
      rw [div_eq_iff hdet', hrx, hry]
      dsimp [det]
      ring
    have hcond_true :
        0 < ((b1.1 - a1.1) * dy2 - (b1.2 - a1.2) * dx2) / det ∧
        ((b1.1 - a1.1) * dy2 - (b1.2 - a1.2) * dx2) / det < 1 ∧
        0 < ((b1.1 - a1.1) * dy1 - (b1.2 - a1.2) * dx1) / det ∧
        ((b1.1 - a1.1) * dy1 - (b1.2 - a1.2) * dx1) / det < 1 ∧
        projZ p1 + (((b1.1 - a1.1) * dy2 - (b1.2 - a1.2) * dx2) / det) * (projZ p2 - projZ p1) <
          projZ q1 + (((b1.1 - a1.1) * dy1 - (b1.2 - a1.2) * dx1) / det) * (projZ q2 - projZ q1) := by
      rw [hs_eq, ht_eq]
      refine ⟨hs0, hs1, ht0, ht1, ?_⟩
      linarith
    unfold edgePairCrossingOpt
    dsimp only
    simp only [decide_eq_true_eq]
    split_ifs with h0
    · exact False.elim (hdet' h0)
    · refine ⟨_, rfl, rfl, rfl, hs_eq, rfl, rfl, ht_eq, ?_⟩
      ext
      · change a1.1 + (((b1.1 - a1.1) * dy2 - (b1.2 - a1.2) * dx2) / det) * dx1 =
          (1 - s₀) * a1.1 + s₀ * a2.1
        rw [hs_eq]
        dsimp [dx1]
        ring
      · change a1.2 + (((b1.1 - a1.1) * dy2 - (b1.2 - a1.2) * dx2) / det) * dy1 =
          (1 - s₀) * a1.2 + s₀ * a2.2
        rw [hs_eq]
        dsimp [dy1]
        ring

  
  have hplCurve_edge : ∀ (k : ℕ) (s : ℝ),
      k < P₂.length → 0 ≤ s → s < 1 →
      ((k : ℝ) + s) ∈ Set.Ico (0 : ℝ) (P₂.length : ℝ) ∧
      plCurve P₂ ((k : ℝ) + s) =
        (1 - s) • P₂.getD k 0 + s • P₂.getD ((k + 1) % P₂.length) 0 := by
    intro k s hk hs0 hs1
    let N₂ := P₂.length
    have hN₂_ne : N₂ ≠ 0 := by omega
    have hN₂_pos : 0 < (N₂ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN₂_ne
    have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hk1_le : (k : ℝ) + 1 ≤ (N₂ : ℝ) := by
      exact_mod_cast (show k + 1 ≤ N₂ by omega)
    let τ : ℝ := (k : ℝ) + s
    have hτ0 : 0 ≤ τ := by dsimp [τ]; linarith
    have hτN : τ < (N₂ : ℝ) := by dsimp [τ]; linarith
    refine ⟨⟨hτ0, hτN⟩, ?_⟩
    have hfl_div : Int.floor (τ / (N₂ : ℝ)) = 0 := by
      rw [Int.floor_eq_iff]
      exact ⟨by simpa using div_nonneg hτ0 hN₂_pos.le,
             by simpa using (div_lt_one hN₂_pos).mpr hτN⟩
    have hfl_τ : Int.floor τ = (k : ℤ) := by
      rw [Int.floor_eq_iff, Int.cast_natCast]
      exact ⟨by dsimp [τ]; linarith, by dsimp [τ]; linarith⟩
    unfold plCurve
    simp only [show ¬ P₂.length = 0 from hN₂_ne, ↓reduceDIte]
    change (let s_red : ℝ := τ - (N₂ : ℝ) * (Int.floor (τ / (N₂ : ℝ)) : ℝ)
            let k_idx : ℕ := (Int.floor s_red).toNat
            let α_fr : ℝ := s_red - (k_idx : ℝ)
            (1 - α_fr) • P₂[k_idx % N₂]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hN₂_ne)) +
              α_fr • P₂[(k_idx + 1) % N₂]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hN₂_ne))) = _
    have hs_red : τ - (N₂ : ℝ) * (Int.floor (τ / (N₂ : ℝ)) : ℝ) = τ := by
      rw [hfl_div]; simp
    simp only [hs_red, hfl_τ, Int.toNat_natCast]
    have hα_fr : τ - (k : ℝ) = s := by dsimp [τ]; ring
    have hk_mod : k % N₂ = k := Nat.mod_eq_of_lt hk
    rw [← List.getD_eq_getElem P₂ 0 _, ← List.getD_eq_getElem P₂ 0 _]
    rw [hα_fr, hk_mod]

  have hz_ne :
      (1 - tStar) * projZ A + tStar * projZ B ≠
        (1 - sStar) * projZ C + sStar * projZ U_next := by
    intro hz_eq
    have hSimple₂ : IsSimplePoly P₂ := hReg₂.1.2.1 P₂ (List.getElem_mem hi₂)
    obtain ⟨hτ1_mem, hτ1_eval⟩ := hplCurve_edge m tStar (by omega) htStar0.le htStar1
    obtain ⟨hτ2_mem, hτ2_eval⟩ := hplCurve_edge (m + 2) sStar (by omega) hsStar0.le hsStar1
    rw [hP₂_m, hm_mod_P₂, hP₂_m1] at hτ1_eval
    rw [hP₂_m2, show m + 2 + 1 = m + 3 by omega, hP₂_m3] at hτ2_eval
    have h3d_eq : (1 - tStar) • A + tStar • B = (1 - sStar) • C + sStar • U_next := by
      have h2d : (1 - tStar) • a + tStar • b = (1 - sStar) • c + sStar • u_next :=
        hp_ab.trans hp_next.symm
      have hx := congrArg Prod.fst h2d
      have hy := congrArg Prod.snd h2d
      dsimp [a, b, c, u_next, projXY] at hx hy
      dsimp [projZ] at hz_eq
      ext j
      fin_cases j
      · simpa using hx
      · simpa using hy
      · simpa using hz_eq
    have hcurve_eq : plCurve P₂ ((m : ℝ) + tStar) = plCurve P₂ (((m + 2 : ℕ) : ℝ) + sStar) := by
      rw [hτ1_eval, hτ2_eval, h3d_eq]
    have hparam_eq := hSimple₂.2 _ hτ1_mem _ hτ2_mem hcurve_eq
    have hcast : ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
    linarith

  
  have hHelperA : ∀ c₀ < polys₁.length, ∀ k₀ < (polys₁.getD c₀ []).length,
      ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      let P := polys₁.getD c₀ []
      let q_pt := (1 - s) • projXY (P.getD k₀ 0) + s • projXY (P.getD ((k₀ + 1) % P.length) 0)
      q_pt ∈ T2D →
      (c₀ = i.val ∧ k₀ = m ∧ β q_pt = 0) ∨
      (c₀ = i.val ∧ k₀ = m + 1 ∧ q_pt = (1 - s) • c + s • u_next ∧
        0 < α q_pt ∧ 0 < β q_pt ∧ (γ q_pt = 0 ↔ s = sStar)) := by
    intro c₀ hc₀ k₀ hk₀ s hs
    dsimp only
    intro hq_T2D
    let P := polys₁.getD c₀ []
    let q_pt := (1 - s) • projXY (P.getD k₀ 0) + s • projXY (P.getD ((k₀ + 1) % P.length) 0)
    by_cases h1 : (c₀, k₀) = (i.val, m - 1)
    · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
      have hq_eq : q_pt = (1 - s) • u_prev + s • a := by
        dsimp [q_pt, P]
        rw [hP₁_getD, hm_prev_mod, hP₁_m]
      change q_pt ∈ T2D at hq_T2D
      rw [hq_eq] at hq_T2D
      exact False.elim (hPrev_excl s hs hq_T2D)
    · by_cases h2 : (c₀, k₀) = (i.val, m)
      · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        left
        refine ⟨rfl, rfl, ?_⟩
        have hq_eq : q_pt = (1 - s) • a + s • c := by
          dsimp [q_pt, P]
          rw [hP₁_getD, hm_mod_P₁, hP₁_m, hP₁_m1]
        change β q_pt = 0
        rw [hq_eq]
        exact h_side_ac s
      · by_cases h3 : (c₀, k₀) = (i.val, m + 1)
        · rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
          right
          have hq_eq : q_pt = (1 - s) • c + s • u_next := by
            dsimp [q_pt, P]
            rw [hP₁_getD, hP₁_m1]
          obtain ⟨hαq, hβq, hγq, _⟩ := hNext_profile s hs
          change i.val = i.val ∧ m + 1 = m + 1 ∧ q_pt = (1 - s) • c + s • u_next ∧
            0 < α q_pt ∧ 0 < β q_pt ∧ (γ q_pt = 0 ↔ s = sStar)
          rw [hq_eq]
          exact ⟨rfl, rfl, rfl, hαq, hβq, hγq⟩
        · have hBg : IsNonIncBgEdgeIdx polys₁ i m c₀ k₀ := ⟨hc₀, hk₀, h1, h2, h3⟩
          have hdisj := hBgDisj c₀ k₀ hBg
          have hq_seg : q_pt ∈ polyEdgeSeg2D polys₁ c₀ k₀ := by
            dsimp [polyEdgeSeg2D, q_pt, P]
            rw [segment_eq_image]
            exact ⟨s, ⟨hs.1.le, hs.2.le⟩, rfl⟩
          exact False.elim (Set.disjoint_left.mp hdisj hq_seg hq_T2D)

  have hNoCr₁ : ∀ cr₁ ∈ rawPolyCrossings polys₁, cr₁.pt ∉ T2D := by
    intro cr₁ hmem hpt_in
    obtain ⟨hcU, hkU, hcO, hkO, _, _, _, _, _, hopt⟩ := hCat₁_mem cr₁ hmem
    obtain ⟨hne_edges, hsU0, hsU1, hsO0, hsO1, hptU, hptO⟩ :=
      hEdgeCross_fwd polys₁ cr₁.cU cr₁.kU cr₁.cO cr₁.kO cr₁ hopt
    have hAU := hHelperA cr₁.cU hcU cr₁.kU hkU cr₁.sU ⟨hsU0, hsU1⟩ (by rw [← hptU]; exact hpt_in)
    have hAO := hHelperA cr₁.cO hcO cr₁.kO hkO cr₁.sO ⟨hsO0, hsO1⟩ (by rw [← hptO]; exact hpt_in)
    rw [← hptU] at hAU
    rw [← hptO] at hAO
    rcases hAU with ⟨hcU_eq, hkU_eq, hβ0⟩ | ⟨hcU_eq, hkU_eq, _, _, hβ_pos, _⟩ <;>
    rcases hAO with ⟨hcO_eq, hkO_eq, hβ0'⟩ | ⟨hcO_eq, hkO_eq, _, _, hβ_pos', _⟩
    · exact hne_edges (Prod.ext (hcU_eq.trans hcO_eq.symm) (hkU_eq.trans hkO_eq.symm))
    · linarith
    · linarith
    · exact hne_edges (Prod.ext (hcU_eq.trans hcO_eq.symm) (hkU_eq.trans hkO_eq.symm))

  have hHelperB : ∀ c₀ < polys₂.length, ∀ k₂ < (polys₂.getD c₀ []).length,
      ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      let P := polys₂.getD c₀ []
      let q_pt := (1 - s) • projXY (P.getD k₂ 0) + s • projXY (P.getD ((k₂ + 1) % P.length) 0)
      q_pt ∈ T2D →
      (c₀ = i.val ∧ k₂ = m ∧ 0 < α q_pt ∧ γ q_pt = 0) ∨
      (c₀ = i.val ∧ k₂ = m + 1 ∧ α q_pt = 0) ∨
      (c₀ = i.val ∧ k₂ = m + 2 ∧ q_pt = (1 - s) • c + s • u_next ∧
        0 < α q_pt ∧ (γ q_pt = 0 ↔ s = sStar)) := by
    intro c₀ hc₀ k₂ hk₂ s hs
    dsimp only
    intro hq_T2D
    let P := polys₂.getD c₀ []
    let q_pt := (1 - s) • projXY (P.getD k₂ 0) + s • projXY (P.getD ((k₂ + 1) % P.length) 0)
    rcases hShiftSurj c₀ hc₀ k₂ hk₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨k₁, hk₁, hne_m, rfl⟩
    · left
      have hq_eq : q_pt = (1 - s) • a + s • b := by
        dsimp [q_pt, P, m]
        rw [hP₂_getD, hm_mod_P₂, hP₂_m, hP₂_m1]
      obtain ⟨hαq, _, hγq⟩ := h_side_ab s hs
      change i.val = i.val ∧ m = m ∧ 0 < α q_pt ∧ γ q_pt = 0
      rw [hq_eq]
      exact ⟨rfl, rfl, hαq, hγq⟩
    · right; left
      have hq_eq : q_pt = (1 - s) • b + s • c := by
        dsimp [q_pt, P, m]
        rw [hP₂_getD, hm1_mod_P₂, hP₂_m1, hP₂_m2]
      change i.val = i.val ∧ m + 1 = m + 1 ∧ α q_pt = 0
      rw [hq_eq]
      exact ⟨rfl, rfl, h_side_bc s⟩
    · right; right
      have hc₀_1 : c₀ < polys₁.length := hlen.symm ▸ hc₀
      obtain ⟨_, hend1, hend2, _⟩ := hShiftSync c₀ hc₀_1 k₁ hk₁ hne_m
      have hq_eq1 : q_pt =
          (1 - s) • projXY ((polys₁.getD c₀ []).getD k₁ 0) +
            s • projXY ((polys₁.getD c₀ []).getD ((k₁ + 1) % (polys₁.getD c₀ []).length) 0) := by
        dsimp [q_pt, P]
        rw [hend1, hend2]
      have hA_res := hHelperA c₀ hc₀_1 k₁ hk₁ s hs (by rw [← hq_eq1]; exact hq_T2D)
      rcases hA_res with ⟨hc_eq, hk_eq, _⟩ | ⟨hc_eq, hk_eq, hq_next, hαq, _, hγq⟩
      · exact False.elim (hne_m (Prod.ext hc_eq hk_eq))
      · rw [← hq_eq1] at hq_next hαq hγq
        change c₀ = i.val ∧ shiftTriEdge i.val m c₀ k₁ = m + 2 ∧
          q_pt = (1 - s) • c + s • u_next ∧ 0 < α q_pt ∧ (γ q_pt = 0 ↔ s = sStar)
        subst hc_eq
        subst hk_eq
        have hsh_eq : shiftTriEdge i.val m i.val (m + 1) = m + 2 := by simp [shiftTriEdge]
        exact ⟨rfl, hsh_eq, hq_next, hαq, hγq⟩

  
  have hCrNew_ex : ∃ cr_new ∈ rawPolyCrossings polys₂,
      cr_new.pt = pStar ∧
      cr_new.cU = i.val ∧
      cr_new.cO = i.val ∧
      cr_new.kU ≠ cr_new.kO ∧
      min ((cr_new.kU : ℝ) + cr_new.sU) ((cr_new.kO : ℝ) + cr_new.sO) = (m : ℝ) + tStar ∧
      max ((cr_new.kU : ℝ) + cr_new.sU) ((cr_new.kO : ℝ) + cr_new.sO) =
        ((m + 2 : ℕ) : ℝ) + sStar := by
    have hlt_params : (m : ℝ) + tStar < ((m + 2 : ℕ) : ℝ) + sStar := by
      have hcast : ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
      linarith
    have h2d_ab_next : (1 - tStar) • a + tStar • b = (1 - sStar) • c + sStar • u_next :=
      hp_ab.trans hp_next.symm
    have hm2_succ : m + 2 + 1 = m + 3 := by omega
    rcases lt_or_gt_of_ne hz_ne with hz_lt | hz_gt
    · obtain ⟨cr, hopt, hcU, hkU, hsU, hcO, hkO, hsO, hpt⟩ :=
        hEdgeCross_bwd i.val m i.val (m + 2) tStar sStar htStar0 htStar1 hsStar0 hsStar1
          (by rw [hP₂_getD, hm_mod_P₂, hP₂_m, hP₂_m1, hP₂_m2, hm2_succ, hP₂_m3]
              exact h2d_ab_next)
          (by rw [hP₂_getD, hm_mod_P₂, hP₂_m, hP₂_m1, hP₂_m2, hm2_succ, hP₂_m3]
              exact hdet_twist)
          (by rw [hP₂_getD, hm_mod_P₂, hP₂_m, hP₂_m1, hP₂_m2, hm2_succ, hP₂_m3]
              exact hz_lt)
      have hcr_mem : cr ∈ rawPolyCrossings polys₂ :=
        hCat₂_complete i.val hi₂ m (by rw [hP₂_getD]; omega)
          i.val hi₂ (m + 2) (by rw [hP₂_getD]; omega) cr hopt
      have hpt_eq : cr.pt = pStar := by
        rw [hP₂_getD, hm_mod_P₂, hP₂_m, hP₂_m1] at hpt
        exact hpt.trans hp_ab
      refine ⟨cr, hcr_mem, hpt_eq, hcU, hcO, by omega, ?_, ?_⟩
      · rw [hkU, hsU, hkO, hsO]; exact min_eq_left hlt_params.le
      · rw [hkU, hsU, hkO, hsO]; exact max_eq_right hlt_params.le
    · have hdet_rev : det2D (u_next - c) (b - a) ≠ 0 := by
        intro h0
        apply hdet_twist
        dsimp [det2D] at h0 ⊢
        linarith
      obtain ⟨cr, hopt, hcU, hkU, hsU, hcO, hkO, hsO, hpt⟩ :=
        hEdgeCross_bwd i.val (m + 2) i.val m sStar tStar hsStar0 hsStar1 htStar0 htStar1
          (by rw [hP₂_getD, hm_mod_P₂, hP₂_m, hP₂_m1, hP₂_m2, hm2_succ, hP₂_m3]
              exact h2d_ab_next.symm)
          (by rw [hP₂_getD, hm_mod_P₂, hP₂_m, hP₂_m1, hP₂_m2, hm2_succ, hP₂_m3]
              exact hdet_rev)
          (by rw [hP₂_getD, hm_mod_P₂, hP₂_m, hP₂_m1, hP₂_m2, hm2_succ, hP₂_m3]
              exact hz_gt)
      have hcr_mem : cr ∈ rawPolyCrossings polys₂ :=
        hCat₂_complete i.val hi₂ (m + 2) (by rw [hP₂_getD]; omega)
          i.val hi₂ m (by rw [hP₂_getD]; omega) cr hopt
      have hpt_eq : cr.pt = pStar := by
        rw [hP₂_getD, hP₂_m2, hm2_succ, hP₂_m3] at hpt
        exact hpt.trans hp_next
      refine ⟨cr, hcr_mem, hpt_eq, hcU, hcO, by omega, ?_, ?_⟩
      · rw [hkU, hsU, hkO, hsO]; exact min_eq_right hlt_params.le
      · rw [hkU, hsU, hkO, hsO]; exact max_eq_left hlt_params.le

  obtain ⟨cr_new, hcr_new_mem, hcr_new_pt, hcr_new_cU, hcr_new_cO, hcr_new_k_ne, hmin, hmax⟩ :=
    hCrNew_ex

  refine ⟨hNoCr₁, cr_new, hcr_new_mem, ?_, ?_, hcr_new_cU, hcr_new_cO, hcr_new_k_ne, ?_⟩
  · rw [hcr_new_pt]
    exact hpStar_mem
  · intro cr₂ hcr₂_mem hcr₂_in
    obtain ⟨hcU, hkU, hcO, hkO, _, _, _, _, _, hopt⟩ := hCat₂_mem cr₂ hcr₂_mem
    obtain ⟨hne_edges, hsU0, hsU1, hsO0, hsO1, hptU, hptO⟩ :=
      hEdgeCross_fwd polys₂ cr₂.cU cr₂.kU cr₂.cO cr₂.kO cr₂ hopt
    have hBU := hHelperB cr₂.cU hcU cr₂.kU hkU cr₂.sU ⟨hsU0, hsU1⟩ (by rw [← hptU]; exact hcr₂_in)
    have hBO := hHelperB cr₂.cO hcO cr₂.kO hkO cr₂.sO ⟨hsO0, hsO1⟩ (by rw [← hptO]; exact hcr₂_in)
    rw [← hptU] at hBU
    rw [← hptO] at hBO
    have hpt_eq_pStar : cr₂.pt = pStar := by
      rcases hBU with ⟨hcU_eq, hkU_eq, hαU, hγU0⟩ | ⟨hcU_eq, hkU_eq, hαU0⟩ |
                      ⟨hcU_eq, hkU_eq, hqU, hαU, hγU_iff⟩ <;>
      rcases hBO with ⟨hcO_eq, hkO_eq, hαO, hγO0⟩ | ⟨hcO_eq, hkO_eq, hαO0⟩ |
                      ⟨hcO_eq, hkO_eq, hqO, hαO, hγO_iff⟩
      · exact False.elim (hne_edges (Prod.ext (hcU_eq.trans hcO_eq.symm) (hkU_eq.trans hkO_eq.symm)))
      · linarith
      · have hsO_eq : cr₂.sO = sStar := hγO_iff.mp hγU0
        rw [hqO, hsO_eq, hp_next]
      · linarith
      · exact False.elim (hne_edges (Prod.ext (hcU_eq.trans hcO_eq.symm) (hkU_eq.trans hkO_eq.symm)))
      · linarith
      · have hsU_eq : cr₂.sU = sStar := hγU_iff.mp hγO0
        rw [hqU, hsU_eq, hp_next]
      · linarith
      · exact False.elim (hne_edges (Prod.ext (hcU_eq.trans hcO_eq.symm) (hkU_eq.trans hkO_eq.symm)))
    obtain ⟨n₁, hn₁, rfl⟩ := List.mem_iff_getElem.mp hcr₂_mem
    obtain ⟨n₂, hn₂, hget_new⟩ := List.mem_iff_getElem.mp hcr_new_mem
    have hfin_eq : (⟨n₁, hn₁⟩ : Fin (rawPolyCrossings polys₂).length) = ⟨n₂, hn₂⟩ := by
      apply hCat₂_pt_inj
      dsimp only
      rw [hpt_eq_pStar, hget_new, hcr_new_pt]
    have hn_eq : n₁ = n₂ := Fin.mk.inj hfin_eq
    subst hn_eq
    exact hget_new
  · dsimp only
    intro cr₁ hcr₁_mem
    have hpt_out : cr₁.pt ∉ T2D := hNoCr₁ cr₁ hcr₁_mem
    obtain ⟨_, _, _, _, _, _, _, _, _, hopt⟩ := hCat₁_mem cr₁ hcr₁_mem
    obtain ⟨_, hsU0, hsU1, hsO0, hsO1, hptU, hptO⟩ :=
      hEdgeCross_fwd polys₁ cr₁.cU cr₁.kU cr₁.cO cr₁.kO cr₁ hopt
    have h_strand_sep : ∀ (c₀ k : ℕ) (s : ℝ),
        0 < s → s < 1 →
        cr₁.pt = (1 - s) • projXY ((polys₁.getD c₀ []).getD k 0) +
          s • projXY ((polys₁.getD c₀ []).getD ((k + 1) % (polys₁.getD c₀ []).length) 0) →
        c₀ = i.val →
        (k < m → (k : ℝ) + s < (m : ℝ) + tStar) ∧
        (m < k → ((m + 2 : ℕ) : ℝ) + sStar < ((k + 1 : ℕ) : ℝ) + s) := by
      intro c₀ k s hs0 hs1 hpt_s hc₀_eq
      subst hc₀_eq
      constructor
      · intro hlt
        have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast (show k + 1 ≤ m by omega)
        have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        linarith
      · intro hgt
        by_cases hk_eq : k = m + 1
        · subst hk_eq
          have hpt_next : cr₁.pt = (1 - s) • c + s • u_next := by
            rw [hP₁_getD, hP₁_m1] at hpt_s
            exact hpt_s
          obtain ⟨_, _, _, h_out_iff⟩ := hNext_profile s ⟨hs0, hs1⟩
          rw [← hpt_next] at h_out_iff
          have hs_gt : sStar < s := h_out_iff.mp hpt_out
          linarith
        · have hk_ge : m + 3 ≤ k + 1 := by omega
          have hk_ge_r : ((m + 3 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hk_ge
          have hcast2 : ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
          have hcast3 : ((m + 3 : ℕ) : ℝ) = (m : ℝ) + 3 := by push_cast; ring
          linarith
    rw [hmin, hmax]
    exact ⟨h_strand_sep cr₁.cU cr₁.kU cr₁.sU hsU0 hsU1 hptU,
           h_strand_sep cr₁.cO cr₁.kO cr₁.sO hsO0 hsO1 hptO⟩


theorem r1_twist_spec_to_discrete_insert (polys₁ polys₂ : List (List R3)) (scs : List ℕ) (q : ℕ)
    (i : Fin polys₁.length) (L₁ : List R3) (A B C : R3) (L₂ : List R3)
    (hKit : CurlStabilizesValidSpec)
    (hSync : TriCommonSync polys₁ polys₂ scs q i L₁ A B C L₂)
    (hSurf : IsValidSurfLabeling polys₁ scs q)
    (hVal₁ : IsValidCheckerboardLink (extractCheckerboardLink polys₁ scs q))
    (hVal₂ : IsValidCheckerboardLink (extractCheckerboardLink polys₂ scs q))
    (hTwist : R1TwistCrossingSpec polys₁ polys₂ i L₁.length A B C) :
    IsDiscreteR1Insert
      (extractCheckerboardLink polys₁ scs q)
      (extractCheckerboardLink polys₂ scs q) :=
by
  let _ := hSurf
  rcases hKit with ⟨hPermRefl, _, _, hPermVal, _, _, hPortKit, _, hPermFree, hPermCr, _⟩
  rcases hSync with ⟨hlen_p, _, hCat₁_full, hCat₂_full, _, _, _, hGermEq, _, _, _, hExtFwd, hExtBwd⟩
  rcases hCat₁_full with ⟨hNd₁, hCrProps₁, _, hPtInj₁, hEvPw₁⟩
  have hCrProps₂ := hCat₂_full.2.1
  rcases hTwist with ⟨hOut₁, cr_new, hCrNew_mem, hCrNew_in, hCrNew_uniq,
    hCrNew_cU, hCrNew_cO, hCrNew_kNe, hCrNew_sep⟩

  let m := L₁.length
  let T2D := triHull2D (projXY A, projXY B, projXY C)
  let crs₁ := rawPolyCrossings polys₁
  let crs₂ := rawPolyCrossings polys₂
  let n := crs₁.length

  
  
  
  have h_getD : ∀ {α : Type} (xs : List α) (k : ℕ) (d : α) (hk : k < xs.length),
      xs.getD k d = xs[k]'hk := by
    intro α xs k d hk
    simp [List.getD, List.getElem?_eq_getElem hk]

  have h_find_unique : ∀ {α : Type} (xs : List α) (pred : α → Bool) (x₀ : α),
      x₀ ∈ xs → pred x₀ = true →
      (∀ y ∈ xs, pred y = true → y = x₀) →
      xs.find? pred = some x₀ := by
    intro α xs pred x₀ hx₀ hp₀ huniq
    have his : (xs.find? pred).isSome = true :=
      List.find?_isSome.mpr ⟨x₀, hx₀, hp₀⟩
    cases h : xs.find? pred with
    | none => simp [h] at his
    | some y =>
        exact congrArg some (huniq y (List.mem_of_find?_eq_some h) (List.find?_some h))

  have h_flatMap_comm : ∀ {α β γ : Type} (l₁ : List α) (l₂ : List β) (H : α → β → List γ),
      (l₁.flatMap (fun a => l₂.flatMap (fun b => H a b))).Perm
        (l₂.flatMap (fun b => l₁.flatMap (fun a => H a b))) := by
    intro α β γ l₁ l₂ H
    induction l₁ with
    | nil => simp
    | cons a tl ih =>
        simp only [List.flatMap_cons]
        exact (ih.append_left (l₂.flatMap (fun b => H a b))).trans
          (List.flatMap_append_perm l₂ (fun b => H a b)
            (fun b => tl.flatMap (fun a' => H a' b)))

  have h_ind_range : ∀ {γ : Type} (M_r c₀ : ℕ), c₀ < M_r → ∀ x : γ,
      (List.range M_r).flatMap (fun c => if c₀ == c then [x] else []) = [x] := by
    intro γ M_r
    induction M_r with
    | zero => intro c₀ hc₀; omega
    | succ M_r ih =>
        intro c₀ hc₀ x
        rw [List.range_succ, List.flatMap_append]
        by_cases heq : c₀ = M_r
        · subst heq
          have h_nil : (List.range c₀).flatMap (fun c => if c₀ == c then [x] else []) = [] := by
            rw [List.flatMap_eq_nil_iff]
            intro c hc
            rw [List.mem_range] at hc
            have hne : c₀ ≠ c := by omega
            simp [hne]
          rw [h_nil]
          simp
        · have hlt : c₀ < M_r := by omega
          rw [ih c₀ hlt x]
          simp [heq]

  have h_rot_perm : ∀ {α : Type} (xs : List α) (rot : ℕ),
      (xs.drop rot ++ xs.take rot).Perm xs := by
    intro α xs rot
    exact List.perm_append_comm.trans (by rw [List.take_append_drop])

  have h_rot_len : ∀ {α : Type} (xs : List α) (rot : ℕ),
      rot ≤ xs.length → (xs.drop rot ++ xs.take rot).length = xs.length := by
    intro α xs rot hrot
    simp only [List.length_append, List.length_drop, List.length_take]
    omega

  have h_rot_getElem : ∀ {α : Type} (xs : List α) (rot : ℕ) (hrot : rot ≤ xs.length)
      (idx : ℕ) (hidx : idx < xs.length),
      (xs.drop rot ++ xs.take rot)[idx]'(by rw [h_rot_len xs rot hrot]; exact hidx) =
        xs[(idx + rot) % xs.length]'(Nat.mod_lt _ (by omega)) := by
    intro α xs rot hrot idx hidx
    let M_x := xs.length
    by_cases hlt : idx < (xs.drop rot).length
    · rw [List.getElem_append_left hlt, List.getElem_drop]
      have hlt' : idx + rot < M_x := by simp [M_x] at hlt ⊢; omega
      have hmod : (idx + rot) % M_x = rot + idx := by rw [Nat.mod_eq_of_lt hlt', Nat.add_comm]
      congr 1
      exact hmod.symm
    · have hge : (xs.drop rot).length ≤ idx := Nat.le_of_not_lt hlt
      rw [List.getElem_append_right hge, List.getElem_take]
      have hd_len : (xs.drop rot).length = M_x - rot := List.length_drop
      have hsub_lt : idx - (M_x - rot) < M_x := by omega
      have hsum : idx + rot = (idx - (M_x - rot)) + M_x := by omega
      have hmod : (idx + rot) % M_x = idx - (M_x - rot) := by
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt]
      congr 1
      rw [hd_len, hmod]

  let evToPort : ℝ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun ev => (ev.2.1, ev.2.2.1, ev.2.2.2)
  let buildPairs : List (ℕ × ℕ × ℕ) → ℕ → List (ℕ × ℕ × ℕ) := fun ps s =>
    if ps.isEmpty then []
    else
      (List.range ps.length).map (fun idx =>
        let pOut := ps.getD idx (0, 0, 0)
        let pIn := ps.getD ((idx + 1) % ps.length) (0, 0, 0)
        (4 * pOut.1 + pOut.2.2, 4 * pIn.1 + pIn.2.1, s))

  have h_build_evs : ∀ (evs : List (ℝ × ℕ × ℕ × ℕ)) (s : ℕ),
      (if evs.isEmpty then []
       else
         (List.range evs.length).map (fun idx =>
           let evOut := evs.getD idx (0, 0, 0, 0)
           let evIn := evs.getD ((idx + 1) % evs.length) (0, 0, 0, 0)
           (4 * evOut.2.1 + evOut.2.2.2, 4 * evIn.2.1 + evIn.2.2.1, s))) =
      buildPairs (evs.map evToPort) s := by
    intro evs s
    cases evs with
    | nil => rfl
    | cons hd tl =>
        apply List.ext_getElem (by simp [buildPairs])
        intro idx h1 _
        have hidx : idx < (hd :: tl).length := by simpa using h1
        have hnxt : (idx + 1) % (hd :: tl).length < (hd :: tl).length :=
          Nat.mod_lt _ (by simp)
        have hm_ne : ((hd :: tl).map evToPort).isEmpty = false := by simp
        simp only [List.isEmpty_cons, hm_ne, Bool.false_eq_true, ↓reduceIte,
          List.getElem_map, List.getElem_range, buildPairs, List.length_map]
        rw [h_getD (hd :: tl) idx (0, 0, 0, 0) hidx,
            h_getD (hd :: tl) ((idx + 1) % (hd :: tl).length) (0, 0, 0, 0) hnxt,
            h_getD ((hd :: tl).map evToPort) idx (0, 0, 0) (by simpa using hidx),
            h_getD ((hd :: tl).map evToPort) ((idx + 1) % (hd :: tl).length) (0, 0, 0)
              (by simpa using hnxt)]
        simp only [List.getElem_map, evToPort]

  have h_build_out : ∀ (ps : List (ℕ × ℕ × ℕ)) (s : ℕ),
      (buildPairs ps s).map Prod.fst = ps.map (fun p => 4 * p.1 + p.2.2) := by
    intro ps s
    cases ps with
    | nil => rfl
    | cons hd tl =>
        apply List.ext_getElem (by simp [buildPairs])
        intro idx _ h2
        have hidx : idx < (hd :: tl).length := by simpa using h2
        simp only [buildPairs, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          List.map_map, List.getElem_map, List.getElem_range, Function.comp_apply]
        rw [h_getD (hd :: tl) idx (0, 0, 0) hidx]

  have h_build_in : ∀ (ps : List (ℕ × ℕ × ℕ)) (s : ℕ),
      ((buildPairs ps s).map (fun e => e.2.1)).Perm (ps.map (fun p => 4 * p.1 + p.2.1)) := by
    intro ps s
    have h_eq : (buildPairs ps s).map (fun e => e.2.1) =
        (ps.drop 1 ++ ps.take 1).map (fun p => 4 * p.1 + p.2.1) := by
      cases ps with
      | nil => rfl
      | cons hd tl =>
          have h1le : 1 ≤ (hd :: tl).length := by simp
          apply List.ext_getElem (by simp [buildPairs])
          intro idx h1 _
          have hidx : idx < (hd :: tl).length := by simpa [buildPairs] using h1
          have hnxt : (idx + 1) % (hd :: tl).length < (hd :: tl).length :=
            Nat.mod_lt _ (by simp)
          simp only [buildPairs, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
            List.getElem_map, List.getElem_range]
          rw [h_getD (hd :: tl) ((idx + 1) % (hd :: tl).length) (0, 0, 0) hnxt,
              h_rot_getElem (hd :: tl) 1 h1le idx hidx]
    rw [h_eq]
    exact (h_rot_perm ps 1).map _

  let genOut : ℕ → (ℕ → Bool) → List ℕ := fun k b =>
    (List.range k).flatMap (fun r => [4 * r + 2, 4 * r + (if b r then 1 else 3)])
  let genIn : ℕ → (ℕ → Bool) → List ℕ := fun k b =>
    (List.range k).flatMap (fun r => [4 * r + 0, 4 * r + (if b r then 3 else 1)])

  have h_genOut_props : ∀ (k : ℕ) (b : ℕ → Bool),
      (genOut k b).length = 2 * k ∧
      (∀ x ∈ genOut k b, x < 4 * k) ∧
      (genOut k b).Nodup := by
    intro k b
    induction k with
    | zero => simp [genOut]
    | succ k ih =>
        rcases ih with ⟨hlen, hlt, hnd⟩
        have h_eq : genOut (k + 1) b =
            genOut k b ++ [4 * k + 2, 4 * k + (if b k then 1 else 3)] := by
          simp [genOut, List.range_succ]
        rw [h_eq]
        refine ⟨by simp [hlen]; omega, ?_, ?_⟩
        · intro x hx
          rw [List.mem_append] at hx
          rcases hx with hx1 | hx2
          · have := hlt x hx1; omega
          · cases hbk : b k <;> simp [hbk] at hx2 <;> omega
        · rw [List.nodup_append]
          refine ⟨hnd, ?_, ?_⟩
          · cases hbk : b k <;> simp
          · intro x hx y hy
            have := hlt x hx
            cases hbk : b k <;> simp [hbk] at hy <;> omega

  have h_genIn_props : ∀ (k : ℕ) (b : ℕ → Bool),
      (genIn k b).length = 2 * k ∧
      (∀ x ∈ genIn k b, x < 4 * k) ∧
      (genIn k b).Nodup := by
    intro k b
    induction k with
    | zero => simp [genIn]
    | succ k ih =>
        rcases ih with ⟨hlen, hlt, hnd⟩
        have h_eq : genIn (k + 1) b =
            genIn k b ++ [4 * k + 0, 4 * k + (if b k then 3 else 1)] := by
          simp [genIn, List.range_succ]
        rw [h_eq]
        refine ⟨by simp [hlen]; omega, ?_, ?_⟩
        · intro x hx
          rw [List.mem_append] at hx
          rcases hx with hx1 | hx2
          · have := hlt x hx1; omega
          · cases hbk : b k <;> simp [hbk] at hx2 <;> omega
        · rw [List.nodup_append]
          refine ⟨hnd, ?_, ?_⟩
          · cases hbk : b k <;> simp
          · intro x hx y hy
            have := hlt x hx
            cases hbk : b k <;> simp [hbk] at hy <;> omega

  have h_gen_disj : ∀ (k : ℕ) (b : ℕ → Bool) (x : ℕ),
      x ∈ genOut k b → x ∈ genIn k b → False := by
    intro k b x hx1 hx2
    simp only [genOut, genIn, List.mem_flatMap, List.mem_range] at hx1 hx2
    rcases hx1 with ⟨r₁, _, hr₁⟩
    rcases hx2 with ⟨r₂, _, hr₂⟩
    have hr_eq : r₁ = r₂ := by
      cases hb1 : b r₁ <;> cases hb2 : b r₂ <;> simp [hb1, hb2] at hr₁ hr₂ <;> omega
    subst hr_eq
    cases hb1 : b r₁ <;> simp [hb1] at hr₁ hr₂ <;> omega

  have h_gen_cov : ∀ (k : ℕ) (b : ℕ → Bool) (p : ℕ),
      p < 4 * k → p ∈ genOut k b ∨ p ∈ genIn k b := by
    intro k b p hp
    let r := p / 4
    have hr_lt : r < k := by omega
    have hr_mem : r ∈ List.range k := List.mem_range.mpr hr_lt
    have hp_mod : p = 4 * r + 0 ∨ p = 4 * r + 1 ∨ p = 4 * r + 2 ∨ p = 4 * r + 3 := by omega
    cases hpos : b r
    · rcases hp_mod with h0 | h1 | h2 | h3
      · right; simp only [genIn, List.mem_flatMap]; exact ⟨r, hr_mem, by simp [hpos, h0]⟩
      · right; simp only [genIn, List.mem_flatMap]; exact ⟨r, hr_mem, by simp [hpos, h1]⟩
      · left; simp only [genOut, List.mem_flatMap]; exact ⟨r, hr_mem, by simp [hpos, h2]⟩
      · left; simp only [genOut, List.mem_flatMap]; exact ⟨r, hr_mem, by simp [hpos, h3]⟩
    · rcases hp_mod with h0 | h1 | h2 | h3
      · right; simp only [genIn, List.mem_flatMap]; exact ⟨r, hr_mem, by simp [hpos, h0]⟩
      · left; simp only [genOut, List.mem_flatMap]; exact ⟨r, hr_mem, by simp [hpos, h1]⟩
      · left; simp only [genOut, List.mem_flatMap]; exact ⟨r, hr_mem, by simp [hpos, h2]⟩
      · right; simp only [genIn, List.mem_flatMap]; exact ⟨r, hr_mem, by simp [hpos, h3]⟩

  have h_arcs_of_map : ∀ (k : ℕ) (pa : ℕ → ℕ) (posFn : ℕ → Bool),
      diagramAllArcsFlat ((List.range k).map (fun r =>
        (pa (4 * r), pa (4 * r + 1), pa (4 * r + 2), pa (4 * r + 3), posFn r))) =
      (List.range (4 * k)).map pa := by
    intro k pa posFn
    induction k with
    | zero => rfl
    | succ k ih =>
        have h4 : 4 * (k + 1) = 4 * k + 4 := by omega
        rw [List.range_succ, List.map_append, diagramAllArcsFlat, List.flatMap_append]
        change diagramAllArcsFlat _ ++ [pa (4 * k), pa (4 * k + 1), pa (4 * k + 2), pa (4 * k + 3)] = _
        rw [ih, h4, List.range_add, List.map_append, List.map_map]
        have h_tail : List.map (pa ∘ fun x => 4 * k + x) (List.range 4) =
            [pa (4 * k), pa (4 * k + 1), pa (4 * k + 2), pa (4 * k + 3)] := by
          change [pa (4 * k + 0), pa (4 * k + 1), pa (4 * k + 2), pa (4 * k + 3)] = _
          simp
        rw [h_tail]

  let dirArcsCan : List (List R3) → List RawPolyCrossing → List (ℕ × ℕ × ℕ) :=
    fun polys can =>
      (List.range polys.length).flatMap (fun c =>
        let evs := compCrossingEvents can c
        if evs.isEmpty then []
        else
          (List.range evs.length).map (fun idx =>
            let evOut := evs.getD idx (0, 0, 0, 0)
            let evIn := evs.getD ((idx + 1) % evs.length) (0, 0, 0, 0)
            (4 * evOut.2.1 + evOut.2.2.2, 4 * evIn.2.1 + evIn.2.2.1, scs.getD c 0)))

  let portArcCan : List (List R3) → List RawPolyCrossing → ℕ → ℕ :=
    fun polys can p =>
      let allDirArcs := dirArcsCan polys can
      match (List.range allDirArcs.length).find? (fun k =>
        let e := allDirArcs.getD k (0, 0, 0)
        (e.1 == p) || (e.2.1 == p)) with
      | some k => k + 1
      | none => 0

  have extract_can_spec : ∀ (polys : List (List R3)) (can : List RawPolyCrossing),
      (∀ cr ∈ can, cr.cU < polys.length ∧ cr.cO < polys.length) →
      IsValidCheckerboardLink (extractFromCanCrossings polys scs q can) →
      let n_c := can.length
      let L := extractFromCanCrossings polys scs q can
      L.crossings.length = n_c ∧
      L.numSecondComps = q ∧
      L.portSurfComp.length = 4 * n_c ∧
      (∀ r : Fin n_c,
        crossingIsPos (L.crossings.getD r.val (0, 0, 0, 0, true)) = (can[r.val]'r.isLt).isPos ∧
        ∀ j < 4,
          L.portSurfComp.getD (4 * r.val + j) 0 =
            scs.getD (if j % 2 = 0 then (can[r.val]'r.isLt).cU else (can[r.val]'r.isLt).cO) 0) ∧
      (∀ c < polys.length,
        let evs := compCrossingEvents can c
        ∀ idx : Fin evs.length,
          let evOut := evs[idx.val]'idx.isLt
          let evIn := evs[(idx.val + 1) % evs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt))
          evOut.2.1 < n_c ∧ evOut.2.2.2 < 4 ∧
          evIn.2.1 < n_c ∧ evIn.2.2.1 < 4 ∧
          refPortIn L.crossings (4 * evOut.2.1 + evOut.2.2.2) = false ∧
          refPortIn L.crossings (4 * evIn.2.1 + evIn.2.2.1) = true ∧
          sigmaArcFlat L.crossings (4 * evOut.2.1 + evOut.2.2.2) = 4 * evIn.2.1 + evIn.2.2.1) ∧
      (∀ p < 4 * n_c, refPortIn L.crossings p = false →
        ∃ c < polys.length,
          let evs := compCrossingEvents can c
          ∃ idx : Fin evs.length,
            p = 4 * (evs[idx.val]'idx.isLt).2.1 + (evs[idx.val]'idx.isLt).2.2.2) := by
    intro polys can hBnd hValL n_c L
    let arcs := dirArcsCan polys can
    let isPosAt : ℕ → Bool := fun r =>
      match can[r]? with | some cr => cr.isPos | none => true
    let rawPortItem : ℕ → ℕ → List (ℕ × ℕ × ℕ) := fun c r =>
      match can[r]? with
      | none => []
      | some cr =>
          (if cr.cU == c then [(r, 0, 2)] else []) ++
          (if cr.cO == c then
            [(r, if cr.isPos then 3 else 1, if cr.isPos then 1 else 3)]
           else [])
    have hL_cr_def : L.crossings = (List.range n_c).map (fun r' =>
        (portArcCan polys can (4 * r'),
         portArcCan polys can (4 * r' + 1),
         portArcCan polys can (4 * r' + 2),
         portArcCan polys can (4 * r' + 3),
         isPosAt r')) := rfl
    have hL_cr_len : L.crossings.length = n_c := by simp [hL_cr_def]
    have hL_psc_len : L.portSurfComp.length = 4 * n_c := by
      simp [L, extractFromCanCrossings, n_c]
    have hL_cr_isPos : ∀ (r : ℕ) (hr : r < L.crossings.length),
        crossingIsPos (L.crossings[r]'hr) = isPosAt r := by
      intro r hr
      simp only [hL_cr_def, List.getElem_map, List.getElem_range]
      rfl

    have h_evs_perm : ∀ c : ℕ,
        ((compCrossingEvents can c).map evToPort).Perm
          ((List.range n_c).flatMap (rawPortItem c)) := by
      intro c
      have h_ms := (List.mergeSort_perm
        ((List.range n_c).flatMap (fun r =>
          match can[r]? with
          | none => []
          | some cr =>
              (if cr.cU == c then [((cr.kU : ℝ) + cr.sU, r, 0, 2)] else []) ++
              (if cr.cO == c then
                [((cr.kO : ℝ) + cr.sO, r,
                  if cr.isPos then 3 else 1,
                  if cr.isPos then 1 else 3)]
               else [])))
        polyEventLe).map evToPort
      have h_map_eq :
          (((List.range n_c).flatMap (fun r =>
            match can[r]? with
            | none => []
            | some cr =>
                (if cr.cU == c then [((cr.kU : ℝ) + cr.sU, r, 0, 2)] else []) ++
                (if cr.cO == c then
                  [((cr.kO : ℝ) + cr.sO, r,
                    if cr.isPos then 3 else 1,
                    if cr.isPos then 1 else 3)]
                 else []))).map evToPort) =
          (List.range n_c).flatMap (rawPortItem c) := by
        rw [List.map_flatMap]
        apply List.flatMap_congr
        intro r _
        dsimp only [rawPortItem]
        cases can[r]? with
        | none => rfl
        | some cr => dsimp only; split_ifs <;> rfl
      rw [h_map_eq] at h_ms
      exact h_ms

    let targetPortEvs : List (ℕ × ℕ × ℕ) :=
      (List.range n_c).flatMap (fun r =>
        [(r, 0, 2), (r, if isPosAt r then 3 else 1, if isPosAt r then 1 else 3)])

    have h_all_ports_perm :
        ((List.range polys.length).flatMap (fun c =>
          (compCrossingEvents can c).map evToPort)).Perm targetPortEvs := by
      have hp1 :
          ((List.range polys.length).flatMap (fun c =>
            (compCrossingEvents can c).map evToPort)).Perm
          ((List.range polys.length).flatMap (fun c =>
            (List.range n_c).flatMap (rawPortItem c))) :=
        List.Perm.flatMap_left (List.range polys.length) (fun c _ => h_evs_perm c)
      have hp2 := h_flatMap_comm (List.range polys.length) (List.range n_c) rawPortItem
      have hp3 :
          ((List.range n_c).flatMap (fun r =>
            (List.range polys.length).flatMap (fun c => rawPortItem c r))).Perm
          targetPortEvs := by
        apply List.Perm.flatMap_left (List.range n_c)
        intro r hr_mem
        have hr : r < can.length := List.mem_range.mp hr_mem
        let cr := can[r]'hr
        obtain ⟨hcU, hcO⟩ := hBnd cr (List.getElem_mem hr)
        have hget : can[r]? = some cr := List.getElem?_eq_getElem hr
        have h_item : (fun c => rawPortItem c r) =
            (fun c =>
              (if cr.cU == c then [(r, 0, 2)] else []) ++
              (if cr.cO == c then
                [(r, if cr.isPos then 3 else 1, if cr.isPos then 1 else 3)]
               else [])) := by
          funext c
          simp [rawPortItem, hget]
        have h_pos : isPosAt r = cr.isPos := by simp [isPosAt, hget]
        rw [h_item, h_pos]
        have h_split := (List.flatMap_append_perm (List.range polys.length)
          (fun c => if cr.cU == c then [(r, 0, 2)] else [])
          (fun c => if cr.cO == c then
            [(r, if cr.isPos then 3 else 1, if cr.isPos then 1 else 3)] else [])).symm
        rw [h_ind_range polys.length cr.cU hcU (r, 0, 2),
            h_ind_range polys.length cr.cO hcO
              (r, if cr.isPos then 3 else 1, if cr.isPos then 1 else 3)] at h_split
        exact h_split
      exact hp1.trans (hp2.trans hp3)

    have h_arcs_eq : arcs =
        (List.range polys.length).flatMap (fun c =>
          buildPairs ((compCrossingEvents can c).map evToPort) (scs.getD c 0)) := by
      dsimp only [arcs, dirArcsCan]
      apply List.flatMap_congr
      intro c _
      exact h_build_evs (compCrossingEvents can c) (scs.getD c 0)

    have h_out_perm : (arcs.map Prod.fst).Perm (genOut n_c isPosAt) := by
      have h1 : arcs.map Prod.fst =
          ((List.range polys.length).flatMap (fun c =>
            (compCrossingEvents can c).map evToPort)).map (fun p => 4 * p.1 + p.2.2) := by
        rw [h_arcs_eq, List.map_flatMap, List.map_flatMap]
        apply List.flatMap_congr
        intro c _
        exact h_build_out _ _
      have h2 : targetPortEvs.map (fun p => 4 * p.1 + p.2.2) = genOut n_c isPosAt := by
        dsimp only [targetPortEvs, genOut]
        rw [List.map_flatMap]
        apply List.flatMap_congr
        intro r _
        rfl
      rw [h1, ← h2]
      exact h_all_ports_perm.map _

    have h_in_perm : (arcs.map (fun e => e.2.1)).Perm (genIn n_c isPosAt) := by
      have h1 : (arcs.map (fun e => e.2.1)).Perm
          (((List.range polys.length).flatMap (fun c =>
            (compCrossingEvents can c).map evToPort)).map (fun p => 4 * p.1 + p.2.1)) := by
        rw [h_arcs_eq, List.map_flatMap, List.map_flatMap]
        exact List.Perm.flatMap_left (List.range polys.length) (fun c _ => h_build_in _ _)
      have h2 : targetPortEvs.map (fun p => 4 * p.1 + p.2.1) = genIn n_c isPosAt := by
        dsimp only [targetPortEvs, genIn]
        rw [List.map_flatMap]
        apply List.flatMap_congr
        intro r _
        rfl
      rw [← h2]
      exact h1.trans (h_all_ports_perm.map _)

    obtain ⟨_, _, hout_nd⟩ := h_genOut_props n_c isPosAt
    obtain ⟨_, _, hin_nd⟩ := h_genIn_props n_c isPosAt
    have harcs_out_nd : (arcs.map Prod.fst).Nodup := h_out_perm.nodup_iff.mpr hout_nd
    have harcs_in_nd : (arcs.map (fun e => e.2.1)).Nodup := h_in_perm.nodup_iff.mpr hin_nd

    have h_disj_ports : ∀ x ∈ arcs.map Prod.fst, ∀ y ∈ arcs.map (fun e => e.2.1), x ≠ y := by
      intro x hx y hy hxy
      subst hxy
      exact h_gen_disj n_c isPosAt x (h_out_perm.mem_iff.mp hx) (h_in_perm.mem_iff.mp hy)

    have h_ex_port : ∀ p < 4 * n_c, ∃ k : Fin arcs.length,
        (arcs[k.val]'k.isLt).1 = p ∨ (arcs[k.val]'k.isLt).2.1 = p := by
      intro p hp
      rcases h_gen_cov n_c isPosAt p hp with h_o | h_i
      · have hm : p ∈ arcs.map Prod.fst := h_out_perm.mem_iff.mpr h_o
        rw [List.mem_iff_getElem] at hm
        rcases hm with ⟨idx, hidx, heq⟩
        have hidx' : idx < arcs.length := by simpa using hidx
        exact ⟨⟨idx, hidx'⟩, Or.inl (by simpa using heq)⟩
      · have hm : p ∈ arcs.map (fun e => e.2.1) := h_in_perm.mem_iff.mpr h_i
        rw [List.mem_iff_getElem] at hm
        rcases hm with ⟨idx, hidx, heq⟩
        have hidx' : idx < arcs.length := by simpa using hidx
        exact ⟨⟨idx, hidx'⟩, Or.inr (by simpa using heq)⟩

    have h_uniq_port : ∀ (p : ℕ) (k₁ k₂ : Fin arcs.length),
        ((arcs[k₁.val]'k₁.isLt).1 = p ∨ (arcs[k₁.val]'k₁.isLt).2.1 = p) →
        ((arcs[k₂.val]'k₂.isLt).1 = p ∨ (arcs[k₂.val]'k₂.isLt).2.1 = p) →
        k₁ = k₂ := by
      intro p k₁ k₂ h1 h2
      rcases h1 with h1o | h1i <;> rcases h2 with h2o | h2i
      · have h_eq : (arcs.map Prod.fst)[k₁.val]'(by simp [k₁.isLt]) =
            (arcs.map Prod.fst)[k₂.val]'(by simp [k₂.isLt]) := by
          simp [h1o, h2o]
        exact Fin.ext ((harcs_out_nd.getElem_inj_iff).mp h_eq)
      · exact (h_disj_ports p
          (by rw [← h1o]; exact List.mem_map_of_mem (List.getElem_mem k₁.isLt))
          p
          (by rw [← h2i]; exact List.mem_map_of_mem (List.getElem_mem k₂.isLt))
          rfl).elim
      · exact (h_disj_ports p
          (by rw [← h2o]; exact List.mem_map_of_mem (List.getElem_mem k₂.isLt))
          p
          (by rw [← h1i]; exact List.mem_map_of_mem (List.getElem_mem k₁.isLt))
          rfl).elim
      · have h_eq : (arcs.map (fun e => e.2.1))[k₁.val]'(by simp [k₁.isLt]) =
            (arcs.map (fun e => e.2.1))[k₂.val]'(by simp [k₂.isLt]) := by
          simp [h1i, h2i]
        exact Fin.ext ((harcs_in_nd.getElem_inj_iff).mp h_eq)

    have h_eval_port : ∀ (p : ℕ) (k : Fin arcs.length), p < 4 * n_c →
        ((arcs[k.val]'k.isLt).1 = p ∨ (arcs[k.val]'k.isLt).2.1 = p) →
        portArcCan polys can p = k.val + 1 ∧
        L.portSurfComp.getD p 0 = (arcs[k.val]'k.isLt).2.2 := by
      intro p k hp hk
      have h_pred_true : ∀ e : ℕ × ℕ × ℕ, (e.1 = p ∨ e.2.1 = p) ↔
          (((e.1 == p) || (e.2.1 == p)) = true) := by
        intro e; simp
      have h_find_idx :
          (List.range arcs.length).find? (fun idx =>
            let e := arcs.getD idx (0, 0, 0)
            (e.1 == p) || (e.2.1 == p)) = some k.val := by
        apply h_find_unique _ _ k.val (List.mem_range.mpr k.isLt)
        · dsimp only
          rw [h_getD arcs k.val (0, 0, 0) k.isLt]
          exact (h_pred_true _).mp hk
        · intro idx hidx hpr
          have hidx_lt : idx < arcs.length := List.mem_range.mp hidx
          dsimp only at hpr
          rw [h_getD arcs idx (0, 0, 0) hidx_lt] at hpr
          have hk' := h_uniq_port p ⟨idx, hidx_lt⟩ k ((h_pred_true _).mpr hpr) hk
          exact congrArg Fin.val hk'
      have h_find_elem :
          arcs.find? (fun e => (e.1 == p) || (e.2.1 == p)) =
            some (arcs[k.val]'k.isLt) := by
        apply h_find_unique _ _ (arcs[k.val]'k.isLt) (List.getElem_mem k.isLt)
          ((h_pred_true _).mp hk)
        intro e he hpr
        rw [List.mem_iff_getElem] at he
        rcases he with ⟨idx, hidx, rfl⟩
        have hk' := h_uniq_port p ⟨idx, hidx⟩ k ((h_pred_true _).mpr hpr) hk
        have hv : idx = k.val := congrArg Fin.val hk'
        subst hv
        rfl
      refine ⟨?_, ?_⟩
      · dsimp only [portArcCan]
        change (match (List.range arcs.length).find? (fun idx =>
            let e := arcs.getD idx (0, 0, 0)
            (e.1 == p) || (e.2.1 == p)) with
          | some idx => idx + 1 | none => 0) = k.val + 1
        rw [h_find_idx]
      · have h_psc_def : L.portSurfComp = (List.range (4 * n_c)).map (fun q_p =>
            match arcs.find? (fun e => (e.1 == q_p) || (e.2.1 == q_p)) with
            | some e => e.2.2 | none => 0) := rfl
        rw [h_psc_def, h_getD _ p 0 (by simp [hp])]
        simp only [List.getElem_map, List.getElem_range]
        rw [h_find_elem]

    have h_arcs_flat_get : ∀ p < 4 * n_c,
        (diagramAllArcsFlat L.crossings).getD p 0 = portArcCan polys can p := by
      intro p hp
      have h_flat := h_arcs_of_map n_c (portArcCan polys can) isPosAt
      rw [← hL_cr_def] at h_flat
      rw [h_flat, h_getD _ p 0 (by simp [hp])]
      simp

    have h_ref_gen : ∀ p < 4 * n_c,
        (refPortIn L.crossings p = false ↔ p ∈ genOut n_c isPosAt) ∧
        (refPortIn L.crossings p = true ↔ p ∈ genIn n_c isPosAt) := by
      intro p hp
      have hr_lt : p / 4 < n_c := by omega
      have hr_D : p / 4 < L.crossings.length := by rw [hL_cr_len]; exact hr_lt
      have href_val : refPortIn L.crossings p =
          match p % 4 with
          | 0 => true
          | 1 => !isPosAt (p / 4)
          | 2 => false
          | _ => isPosAt (p / 4) := by
        unfold refPortIn
        dsimp only
        rw [dif_pos hr_D, hL_cr_isPos (p / 4) hr_D]
        rcases (show p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 by omega) with
          hm | hm | hm | hm <;> simp [hm]
      have h_mem_out : p ∈ genOut n_c isPosAt ↔
          (p % 4 = 2 ∨ p % 4 = (if isPosAt (p / 4) then 1 else 3)) := by
        simp only [genOut, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro ⟨r', _, hr'⟩
          cases hb : isPosAt r'
          · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hr'
            have hrr : r' = p / 4 := by omega
            subst hrr
            simp only [hb, Bool.false_eq_true, ↓reduceIte]
            omega
          · simp only [hb, ↓reduceIte] at hr'
            have hrr : r' = p / 4 := by omega
            subst hrr
            simp only [hb, ↓reduceIte]
            omega
        · intro hj_or
          refine ⟨p / 4, hr_lt, ?_⟩
          rcases hj_or with hj2 | hj13
          · left; omega
          · right; omega
      have h_mem_in : p ∈ genIn n_c isPosAt ↔
          (p % 4 = 0 ∨ p % 4 = (if isPosAt (p / 4) then 3 else 1)) := by
        simp only [genIn, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro ⟨r', _, hr'⟩
          cases hb : isPosAt r'
          · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hr'
            have hrr : r' = p / 4 := by omega
            subst hrr
            simp only [hb, Bool.false_eq_true, ↓reduceIte]
            omega
          · simp only [hb, ↓reduceIte] at hr'
            have hrr : r' = p / 4 := by omega
            subst hrr
            simp only [hb, ↓reduceIte]
            omega
        · intro hj_or
          refine ⟨p / 4, hr_lt, ?_⟩
          rcases hj_or with hj0 | hj31
          · left; omega
          · right; omega
      rw [href_val, h_mem_out, h_mem_in]
      rcases (show p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 by omega) with hm | hm | hm | hm <;>
        rw [hm] <;> cases isPosAt (p / 4) <;> decide

    have h_ev_struct : ∀ (c : ℕ) (ev : ℝ × ℕ × ℕ × ℕ),
        ev ∈ compCrossingEvents can c →
        ∃ hr : ev.2.1 < n_c,
          ev.2.2.1 < 4 ∧ ev.2.2.2 < 4 ∧
          4 * ev.2.1 + ev.2.2.2 ∈ genOut n_c isPosAt ∧
          4 * ev.2.1 + ev.2.2.1 ∈ genIn n_c isPosAt ∧
          c = (if ev.2.2.1 % 2 = 0 then (can[ev.2.1]'hr).cU else (can[ev.2.1]'hr).cO) ∧
          c = (if ev.2.2.2 % 2 = 0 then (can[ev.2.1]'hr).cU else (can[ev.2.1]'hr).cO) := by
      intro c ev hev
      have hmem := (List.mergeSort_perm _ polyEventLe).mem_iff.mp hev
      simp only [List.mem_flatMap, List.mem_range] at hmem
      rcases hmem with ⟨r, hr, hr_ev⟩
      have hget : can[r]? = some (can[r]'hr) := List.getElem?_eq_getElem hr
      have hpos_r : isPosAt r = (can[r]'hr).isPos := by simp [isPosAt, hget]
      rw [hget] at hr_ev
      dsimp only at hr_ev
      rw [List.mem_append] at hr_ev
      rcases hr_ev with hU | hO
      · by_cases hcU : ((can[r]'hr).cU == c) = true
        · simp only [hcU, ↓reduceIte, List.mem_singleton] at hU
          have hcU_eq : (can[r]'hr).cU = c := beq_iff_eq.mp hcU
          subst hU
          refine ⟨hr, by simp, by simp, ?_, ?_, by simp [hcU_eq], by simp [hcU_eq]⟩
          · simp only [genOut, List.mem_flatMap, List.mem_range]
            exact ⟨r, hr, by simp⟩
          · simp only [genIn, List.mem_flatMap, List.mem_range]
            exact ⟨r, hr, by simp⟩
        · simp [hcU] at hU
      · by_cases hcO : ((can[r]'hr).cO == c) = true
        · simp only [hcO, ↓reduceIte, List.mem_singleton] at hO
          have hcO_eq : (can[r]'hr).cO = c := beq_iff_eq.mp hcO
          subst hO
          cases hb : (can[r]'hr).isPos
          · refine ⟨hr, by simp [hb], by simp [hb], ?_, ?_, by simp [hb, hcO_eq], by simp [hb, hcO_eq]⟩
            · simp only [genOut, List.mem_flatMap, List.mem_range]
              exact ⟨r, hr, by simp [hpos_r, hb]⟩
            · simp only [genIn, List.mem_flatMap, List.mem_range]
              exact ⟨r, hr, by simp [hpos_r, hb]⟩
          · refine ⟨hr, by simp [hb], by simp [hb], ?_, ?_, by simp [hb, hcO_eq], by simp [hb, hcO_eq]⟩
            · simp only [genOut, List.mem_flatMap, List.mem_range]
              exact ⟨r, hr, by simp [hpos_r, hb]⟩
            · simp only [genIn, List.mem_flatMap, List.mem_range]
              exact ⟨r, hr, by simp [hpos_r, hb]⟩
        · simp [hcO] at hO

    refine ⟨hL_cr_len, rfl, hL_psc_len, ?_, ?_, ?_⟩
    · intro r
      refine ⟨?_, ?_⟩
      · have hr_D : r.val < L.crossings.length := by rw [hL_cr_len]; exact r.isLt
        rw [h_getD L.crossings r.val _ hr_D, hL_cr_isPos r.val hr_D]
        simp [isPosAt, List.getElem?_eq_getElem r.isLt]
      · intro j hj
        let p := 4 * r.val + j
        have hp : p < 4 * n_c := by have := r.isLt; dsimp [p]; omega
        obtain ⟨k, hk_match⟩ := h_ex_port p hp
        obtain ⟨_, hpsc_p⟩ := h_eval_port p k hp hk_match
        rw [hpsc_p]
        have hk_mem : arcs[k.val]'k.isLt ∈ arcs := List.getElem_mem k.isLt
        dsimp only [arcs, dirArcsCan] at hk_mem
        simp only [List.mem_flatMap, List.mem_range] at hk_mem
        rcases hk_mem with ⟨c, _, hc_arc⟩
        let evs := compCrossingEvents can c
        by_cases hemp : evs.isEmpty = true
        · simp [evs, hemp] at hc_arc
        · simp only [Bool.not_eq_true] at hemp
          have hevs_pos : 0 < evs.length := by
            cases h_ev : evs with
            | nil => simp [h_ev] at hemp
            | cons _ _ => simp
          simp only [show (compCrossingEvents can c).isEmpty = false from hemp,
            Bool.false_eq_true, ↓reduceIte, List.mem_map, List.mem_range] at hc_arc
          rcases hc_arc with ⟨idx, hidx, h_eq_arc⟩
          have hnxt : (idx + 1) % evs.length < evs.length := Nat.mod_lt _ hevs_pos
          rw [h_getD evs idx (0, 0, 0, 0) hidx,
              h_getD evs ((idx + 1) % evs.length) (0, 0, 0, 0) hnxt] at h_eq_arc
          let evOut := evs[idx]'hidx
          let evIn := evs[(idx + 1) % evs.length]'hnxt
          have h_fst : (arcs[k.val]'k.isLt).1 = 4 * evOut.2.1 + evOut.2.2.2 := by
            rw [← h_eq_arc]
          have h_snd1 : (arcs[k.val]'k.isLt).2.1 = 4 * evIn.2.1 + evIn.2.2.1 := by
            rw [← h_eq_arc]
          have h_snd2 : (arcs[k.val]'k.isLt).2.2 = scs.getD c 0 := by
            rw [← h_eq_arc]
          rw [h_snd2]
          rcases hk_match with h_o | h_i
          · rw [h_fst] at h_o
            obtain ⟨hr_o, _, hj_o, _, _, _, hc_eq⟩ := h_ev_struct c evOut (List.getElem_mem hidx)
            have hr_eq : evOut.2.1 = r.val := by dsimp [p] at h_o; omega
            have hj_eq : evOut.2.2.2 = j := by dsimp [p] at h_o; omega
            have hc_final : c = if j % 2 = 0 then (can[r.val]'r.isLt).cU else (can[r.val]'r.isLt).cO := by
              simpa [hr_eq, hj_eq] using hc_eq
            rw [hc_final]
          · rw [h_snd1] at h_i
            obtain ⟨hr_i, hj_i, _, _, _, hc_eq, _⟩ := h_ev_struct c evIn (List.getElem_mem hnxt)
            have hr_eq : evIn.2.1 = r.val := by dsimp [p] at h_i; omega
            have hj_eq : evIn.2.2.1 = j := by dsimp [p] at h_i; omega
            have hc_final : c = if j % 2 = 0 then (can[r.val]'r.isLt).cU else (can[r.val]'r.isLt).cO := by
              simpa [hr_eq, hj_eq] using hc_eq
            rw [hc_final]
    · intro c hc evs idx
      have hevs_pos : 0 < evs.length := Nat.zero_lt_of_lt idx.isLt
      have hnxt : (idx.val + 1) % evs.length < evs.length := Nat.mod_lt _ hevs_pos
      let evOut := evs[idx.val]'idx.isLt
      let evIn := evs[(idx.val + 1) % evs.length]'hnxt
      obtain ⟨hr_out, _, hj_out, hp_out_gen, _, _, _⟩ :=
        h_ev_struct c evOut (List.getElem_mem idx.isLt)
      obtain ⟨hr_in, hj_in, _, _, hp_in_gen, _, _⟩ :=
        h_ev_struct c evIn (List.getElem_mem hnxt)
      let p_out := 4 * evOut.2.1 + evOut.2.2.2
      let p_in := 4 * evIn.2.1 + evIn.2.2.1
      have hp_out_lt : p_out < 4 * n_c := by dsimp [p_out]; omega
      have hp_in_lt : p_in < 4 * n_c := by dsimp [p_in]; omega
      have href_out : refPortIn L.crossings p_out = false :=
        (h_ref_gen p_out hp_out_lt).1.mpr hp_out_gen
      have href_in : refPortIn L.crossings p_in = true :=
        (h_ref_gen p_in hp_in_lt).2.mpr hp_in_gen
      have hp_ne : p_in ≠ p_out := by
        intro heq; rw [heq, href_out] at href_in; exact Bool.false_ne_true href_in
      have hemp : evs.isEmpty = false := by
        cases h_ev : evs with
        | nil => rw [h_ev] at hevs_pos; simp at hevs_pos
        | cons _ _ => rfl
      have h_arc_mem : (p_out, p_in, scs.getD c 0) ∈ arcs := by
        dsimp only [arcs, dirArcsCan]
        rw [List.mem_flatMap]
        refine ⟨c, List.mem_range.mpr hc, ?_⟩
        simp only [show (compCrossingEvents can c).isEmpty = false from hemp,
          Bool.false_eq_true, ↓reduceIte, List.mem_map, List.mem_range]
        refine ⟨idx.val, idx.isLt, ?_⟩
        rw [h_getD evs idx.val (0, 0, 0, 0) idx.isLt,
            h_getD evs ((idx.val + 1) % evs.length) (0, 0, 0, 0) hnxt]
      obtain ⟨k_idx, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp h_arc_mem
      let k : Fin arcs.length := ⟨k_idx, hk_lt⟩
      have hk_out : (arcs[k.val]'k.isLt).1 = p_out := by simp [k, hk_eq]
      have hk_in : (arcs[k.val]'k.isLt).2.1 = p_in := by simp [k, hk_eq]
      have hpa_out := (h_eval_port p_out k hp_out_lt (Or.inl hk_out)).1
      have hpa_in := (h_eval_port p_in k hp_in_lt (Or.inr hk_in)).1
      have h_lbl_eq : (diagramAllArcsFlat L.crossings).getD p_in 0 =
          (diagramAllArcsFlat L.crossings).getD p_out 0 := by
        rw [h_arcs_flat_get p_in hp_in_lt, h_arcs_flat_get p_out hp_out_lt, hpa_in, hpa_out]
      have h1le_D : 1 ≤ L.crossings.length := by rw [hL_cr_len]; omega
      obtain ⟨_, _, hPK_uniq, _⟩ := hPortKit L hValL h1le_D
      have hsig_eq : sigmaArcFlat L.crossings p_out = p_in :=
        ((hPK_uniq p_out p_in (by rw [hL_cr_len]; exact hp_out_lt)
          (by rw [hL_cr_len]; exact hp_in_lt) hp_ne).mp h_lbl_eq).symm
      exact ⟨hr_out, hj_out, hr_in, hj_in, href_out, href_in, hsig_eq⟩
    · intro p hp href
      have hp_gen : p ∈ genOut n_c isPosAt := (h_ref_gen p hp).1.mp href
      have hp_fst : p ∈ arcs.map Prod.fst := h_out_perm.mem_iff.mpr hp_gen
      rw [List.mem_map] at hp_fst
      rcases hp_fst with ⟨e, he_mem, rfl⟩
      dsimp only [arcs, dirArcsCan] at he_mem
      simp only [List.mem_flatMap, List.mem_range] at he_mem
      rcases he_mem with ⟨c, hc, hc_arc⟩
      let evs := compCrossingEvents can c
      by_cases hemp : evs.isEmpty = true
      · simp [evs, hemp] at hc_arc
      · simp only [Bool.not_eq_true] at hemp
        simp only [show (compCrossingEvents can c).isEmpty = false from hemp,
          Bool.false_eq_true, ↓reduceIte, List.mem_map, List.mem_range] at hc_arc
        rcases hc_arc with ⟨idx, hidx, h_eq_e⟩
        rw [h_getD evs idx (0, 0, 0, 0) hidx] at h_eq_e
        exact ⟨c, hc, ⟨idx, hidx⟩, by rw [← h_eq_e]⟩

  
  
  
  have h_pw_map_on : ∀ (xs : List (ℝ × ℕ × ℕ × ℕ)) (f : (ℝ × ℕ × ℕ × ℕ) → (ℝ × ℕ × ℕ × ℕ)),
      List.Pairwise (fun a b => a.1 < b.1) xs →
      (∀ a ∈ xs, ∀ b ∈ xs, a.1 < b.1 → (f a).1 < (f b).1) →
      List.Pairwise (fun a b => a.1 < b.1) (xs.map f) := by
    intro xs f hpw hmono
    induction xs with
    | nil => simp
    | cons x tl ih =>
        rw [List.pairwise_cons] at hpw
        simp only [List.map_cons, List.pairwise_cons, List.mem_map]
        refine ⟨?_, ih hpw.2 (fun a ha b hb =>
          hmono a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))⟩
        rintro _ ⟨y, hy, rfl⟩
        exact hmono x List.mem_cons_self y (List.mem_cons_of_mem x hy) (hpw.1 y hy)

  have h_pel_iff : ∀ a b : ℝ × ℕ × ℕ × ℕ,
      polyEventLe a b = true ↔
        (a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ a.2.2.1 ≤ b.2.2.1)))) := by
    intro a b
    unfold polyEventLe
    by_cases h1 : a.1 ≠ b.1
    · have hd1 : @decide (a.1 ≠ b.1) (Classical.propDecidable _) = true :=
        @decide_eq_true _ (Classical.propDecidable _) h1
      rw [if_pos hd1]
      simp only [decide_eq_true_eq]
      constructor
      · intro hle; exact Or.inl (lt_of_le_of_ne hle h1)
      · rintro (hlt | ⟨heq, _⟩)
        · exact le_of_lt hlt
        · exact (h1 heq).elim
    · push_neg at h1
      have hd1 : ¬ (@decide (a.1 ≠ b.1) (Classical.propDecidable _) = true) := by
        simp [h1]
      rw [if_neg hd1]
      by_cases h2 : a.2.1 ≠ b.2.1
      · have hb2 : (a.2.1 != b.2.1) = true := bne_iff_ne.mpr h2
        rw [if_pos hb2]
        simp only [decide_eq_true_eq, h1, lt_irrefl, false_or, true_and]
        omega
      · push_neg at h2
        have hb2 : ¬ ((a.2.1 != b.2.1) = true) := by simp [h2]
        rw [if_neg hb2]
        simp only [decide_eq_true_eq, h1, h2, lt_irrefl, false_or, true_and]

  have h_pel_trans : ∀ a b c : ℝ × ℕ × ℕ × ℕ,
      polyEventLe a b = true → polyEventLe b c = true → polyEventLe a c = true := by
    intro a b c hab hbc
    rw [h_pel_iff] at hab hbc ⊢
    rcases hab with h1 | ⟨he1, h2 | ⟨he2, h3⟩⟩ <;>
      rcases hbc with g1 | ⟨ge1, g2 | ⟨ge2, g3⟩⟩
    · exact Or.inl (lt_trans h1 g1)
    · exact Or.inl (lt_of_lt_of_eq h1 ge1)
    · exact Or.inl (lt_of_lt_of_eq h1 ge1)
    · exact Or.inl (lt_of_eq_of_lt he1 g1)
    · exact Or.inr ⟨he1.trans ge1, Or.inl (lt_trans h2 g2)⟩
    · exact Or.inr ⟨he1.trans ge1, Or.inl (by omega)⟩
    · exact Or.inl (lt_of_eq_of_lt he1 g1)
    · exact Or.inr ⟨he1.trans ge1, Or.inl (by omega)⟩
    · exact Or.inr ⟨he1.trans ge1, Or.inr ⟨he2.trans ge2, by omega⟩⟩

  have h_pel_total : ∀ a b : ℝ × ℕ × ℕ × ℕ,
      (polyEventLe a b || polyEventLe b a) = true := by
    intro a b
    rw [Bool.or_eq_true, h_pel_iff, h_pel_iff]
    rcases lt_trichotomy a.1 b.1 with h1 | h1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases lt_trichotomy a.2.1 b.2.1 with h2 | h2 | h2
      · exact Or.inl (Or.inr ⟨h1, Or.inl h2⟩)
      · rcases le_total a.2.2.1 b.2.2.1 with h3 | h3
        · exact Or.inl (Or.inr ⟨h1, Or.inr ⟨h2, h3⟩⟩)
        · exact Or.inr (Or.inr ⟨h1.symm, Or.inr ⟨h2.symm, h3⟩⟩)
      · exact Or.inr (Or.inr ⟨h1.symm, Or.inl h2⟩)
    · exact Or.inr (Or.inl h1)

  have nodup_fst_of_pw_lt : ∀ {β : Type} (xs : List (ℝ × β)),
      List.Pairwise (fun a b => a.1 < b.1) xs →
      (xs.map Prod.fst).Nodup := by
    intro β xs hlt
    induction xs with
    | nil => simp
    | cons x tl ih =>
        rw [List.pairwise_cons] at hlt
        simp only [List.map_cons, List.nodup_cons, List.mem_map]
        refine ⟨?_, ih hlt.2⟩
        rintro ⟨y, hy, heq⟩
        exact absurd heq (ne_of_gt (hlt.1 y hy))

  have pw_lt_of_le_nodup : ∀ {β : Type} (xs : List (ℝ × β)),
      List.Pairwise (fun a b => a.1 ≤ b.1) xs →
      (xs.map Prod.fst).Nodup →
      List.Pairwise (fun a b => a.1 < b.1) xs := by
    intro β xs hle hnd
    induction xs with
    | nil => exact List.Pairwise.nil
    | cons x tl ih =>
        rw [List.pairwise_cons] at hle ⊢
        simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
        refine ⟨?_, ih hle.2 hnd.2⟩
        intro y hy
        have hne : x.1 ≠ y.1 := fun heq => hnd.1 ⟨y, hy, heq.symm⟩
        exact lt_of_le_of_ne (hle.1 y hy) hne

  have perm_eq_of_strict_fst : ∀ {β : Type} (l₁ l₂ : List (ℝ × β)),
      l₁.Perm l₂ →
      List.Pairwise (fun a b => a.1 < b.1) l₁ →
      List.Pairwise (fun a b => a.1 < b.1) l₂ →
      l₁ = l₂ := by
    intro β l₁
    induction l₁ with
    | nil =>
        intro l₂ hp _ _
        exact hp.nil_eq
    | cons x xs ih =>
        intro l₂ hp hpw₁ hpw₂
        cases l₂ with
        | nil =>
            have hlen := hp.length_eq
            simp at hlen
        | cons y ys =>
            rw [List.pairwise_cons] at hpw₁ hpw₂
            by_cases hxy : x = y
            · subst hxy
              exact congrArg (x :: ·) (ih ys hp.cons_inv hpw₁.2 hpw₂.2)
            · have hx_mem : x ∈ y :: ys := hp.mem_iff.mp List.mem_cons_self
              have hy_mem : y ∈ x :: xs := hp.symm.mem_iff.mp List.mem_cons_self
              have hx_ys : x ∈ ys := (List.mem_cons.mp hx_mem).resolve_left hxy
              have hy_xs : y ∈ xs := (List.mem_cons.mp hy_mem).resolve_left (Ne.symm hxy)
              have hlt1 : y.1 < x.1 := hpw₂.1 x hx_ys
              have hlt2 : x.1 < y.1 := hpw₁.1 y hy_xs
              linarith

  have h_ms_eq_of_perm_pw : ∀ (crs_a : List RawPolyCrossing) (c : ℕ) (rhs : List (ℝ × ℕ × ℕ × ℕ)),
      (compCrossingEvents crs_a c).Perm rhs →
      List.Pairwise (fun a b => a.1 < b.1) rhs →
      compCrossingEvents crs_a c = rhs := by
    intro crs_a c rhs hp hrhs_pw
    have h_le_pw : List.Pairwise (fun a b => a.1 ≤ b.1) (compCrossingEvents crs_a c) := by
      have hpw_ms := List.pairwise_mergeSort h_pel_trans h_pel_total
        ((List.range crs_a.length).flatMap (fun r =>
          match crs_a[r]? with
          | none => []
          | some cr =>
              (if cr.cU == c then [((cr.kU : ℝ) + cr.sU, r, 0, 2)] else []) ++
              (if cr.cO == c then
                [((cr.kO : ℝ) + cr.sO, r,
                  if cr.isPos then 3 else 1,
                  if cr.isPos then 1 else 3)]
               else [])))
      refine hpw_ms.imp ?_
      intro a b hab
      rcases (h_pel_iff a b).mp hab with hlt | ⟨heq, _⟩
      · exact le_of_lt hlt
      · exact le_of_eq heq
    have h_fst_nd : ((compCrossingEvents crs_a c).map Prod.fst).Nodup :=
      (hp.map Prod.fst).nodup_iff.mpr (nodup_fst_of_pw_lt rhs hrhs_pw)
    exact perm_eq_of_strict_fst _ _ hp (pw_lt_of_le_nodup _ h_le_pw h_fst_nd) hrhs_pw

  let shiftCr : RawPolyCrossing → RawPolyCrossing := fun cr =>
    { cr with kU := shiftTriEdge i.val m cr.cU cr.kU,
              kO := shiftTriEdge i.val m cr.cO cr.kO }
  let can₂ : List RawPolyCrossing := crs₁.map shiftCr ++ [cr_new]

  have h_map_nd : (crs₁.map shiftCr).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro a b hab
    have ha : a.val < crs₁.length := by simpa using a.isLt
    have hb : b.val < crs₁.length := by simpa using b.isLt
    have hpt : (crs₁[a.val]'ha).pt = (crs₁[b.val]'hb).pt := by
      have h := congrArg RawPolyCrossing.pt hab
      simpa [shiftCr] using h
    have hfin := hPtInj₁ ⟨a.val, ha⟩ ⟨b.val, hb⟩ hpt
    have hv : a.val = b.val := congrArg (Fin.val : Fin crs₁.length → ℕ) hfin
    exact Fin.ext hv

  have hCan₂_nd : can₂.Nodup := by
    rw [List.nodup_append]
    refine ⟨h_map_nd, List.nodup_singleton cr_new, ?_⟩
    intro x hx y hy hxy
    have hy_eq : y = cr_new := List.mem_singleton.mp hy
    rw [List.mem_map] at hx
    rcases hx with ⟨cr₁, hcr₁, hsh⟩
    have hx_eq : x = cr_new := hxy.trans hy_eq
    rw [hx_eq] at hsh
    have hpt : cr_new.pt = cr₁.pt := by
      have h := congrArg RawPolyCrossing.pt hsh
      simpa [shiftCr] using h.symm
    exact hOut₁ cr₁ hcr₁ (hpt ▸ hCrNew_in)

  have hCan₂_mem : ∀ cr, cr ∈ can₂ ↔ cr ∈ crs₂ := by
    intro cr
    dsimp only [can₂]
    rw [List.mem_append, List.mem_map, List.mem_singleton]
    constructor
    · rintro (⟨cr₁, hcr₁, rfl⟩ | rfl)
      · exact (hExtFwd cr₁ hcr₁ (hOut₁ cr₁ hcr₁)).2.2.1
      · exact hCrNew_mem
    · intro hcr₂
      by_cases hpt : cr.pt ∈ T2D
      · exact Or.inr (hCrNew_uniq cr hcr₂ hpt)
      · obtain ⟨cr₁, hcr₁, _, h_eq⟩ := hExtBwd cr hcr₂ hpt
        exact Or.inl ⟨cr₁, hcr₁, h_eq.symm⟩

  let L_s := extractCheckerboardLink polys₁ scs q
  let L_b := extractCheckerboardLink polys₂ scs q
  let M_b := extractFromCanCrossings polys₂ scs q can₂

  
  have hPerm_Mb_and_val : IsValidCheckerboardLink M_b ∧ DiagramPermEquiv L_b M_b := by
    have hPerm_can₂_crs₂ : can₂.Perm crs₂ :=
      (List.perm_ext_iff_of_nodup hCan₂_nd hCat₂_full.1).mpr hCan₂_mem
    have hcrs₂_len : crs₂.length = can₂.length := hPerm_can₂_crs₂.length_eq.symm
    have h_ex_crs₂ : ∀ r : Fin can₂.length,
        ∃ k : ℕ, ∃ hk : k < crs₂.length, crs₂[k]'hk = can₂[r.val]'r.isLt :=
      fun r => List.mem_iff_getElem.mp (hPerm_can₂_crs₂.mem_iff.mp (List.getElem_mem r.isLt))
    let f_σ : Fin can₂.length → Fin can₂.length := fun r =>
      ⟨Classical.choose (h_ex_crs₂ r),
       Nat.lt_of_lt_of_eq (Classical.choose_spec (h_ex_crs₂ r)).1 hcrs₂_len⟩
    have hf_σ_spec : ∀ r : Fin can₂.length,
        crs₂[(f_σ r).val]'(Nat.lt_of_lt_of_eq (f_σ r).isLt hcrs₂_len.symm) =
          can₂[r.val]'r.isLt :=
      fun r => (Classical.choose_spec (h_ex_crs₂ r)).2
    have hf_σ_inj : Function.Injective f_σ := by
      intro r₁ r₂ heq
      have h1 := hf_σ_spec r₁
      have h2 := hf_σ_spec r₂
      have hv : (f_σ r₁).val = (f_σ r₂).val := congrArg Fin.val heq
      have hfin_crs :
          (⟨(f_σ r₁).val, Nat.lt_of_lt_of_eq (f_σ r₁).isLt hcrs₂_len.symm⟩ : Fin crs₂.length) =
          ⟨(f_σ r₂).val, Nat.lt_of_lt_of_eq (f_σ r₂).isLt hcrs₂_len.symm⟩ := Fin.ext hv
      have hcrs_eq :
          crs₂[(f_σ r₁).val]'(Nat.lt_of_lt_of_eq (f_σ r₁).isLt hcrs₂_len.symm) =
          crs₂[(f_σ r₂).val]'(Nat.lt_of_lt_of_eq (f_σ r₂).isLt hcrs₂_len.symm) :=
        congrArg (fun k : Fin crs₂.length => crs₂[k.val]'k.isLt) hfin_crs
      have hcan_eq : can₂[r₁.val]'r₁.isLt = can₂[r₂.val]'r₂.isLt :=
        h1.symm.trans (hcrs_eq.trans h2)
      exact Fin.ext ((hCan₂_nd.getElem_inj_iff).mp hcan_eq)
    let σ₀ : Equiv.Perm (Fin can₂.length) :=
      Equiv.ofBijective f_σ (Finite.injective_iff_bijective.mp hf_σ_inj)
    have hσ₀_spec : ∀ r : Fin can₂.length,
        crs₂[(σ₀ r).val]'(Nat.lt_of_lt_of_eq (σ₀ r).isLt hcrs₂_len.symm) =
          can₂[r.val]'r.isLt :=
      fun r => hf_σ_spec r
    have hσ₀_symm_spec : ∀ r : Fin can₂.length,
        can₂[(σ₀.symm r).val]'(σ₀.symm r).isLt =
          crs₂[r.val]'(Nat.lt_of_lt_of_eq r.isLt hcrs₂_len.symm) := by
      intro r
      have h := hσ₀_spec (σ₀.symm r)
      have hap : σ₀ (σ₀.symm r) = r := σ₀.apply_symm_apply r
      have hval : (σ₀ (σ₀.symm r)).val = r.val := congrArg Fin.val hap
      have hfin_crs :
          (⟨(σ₀ (σ₀.symm r)).val, Nat.lt_of_lt_of_eq (σ₀ (σ₀.symm r)).isLt hcrs₂_len.symm⟩ : Fin crs₂.length) =
          ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hcrs₂_len.symm⟩ := Fin.ext hval
      have hcrs_eq :
          crs₂[(σ₀ (σ₀.symm r)).val]'(Nat.lt_of_lt_of_eq (σ₀ (σ₀.symm r)).isLt hcrs₂_len.symm) =
          crs₂[r.val]'(Nat.lt_of_lt_of_eq r.isLt hcrs₂_len.symm) :=
        congrArg (fun k : Fin crs₂.length => crs₂[k.val]'k.isLt) hfin_crs
      exact h.symm.trans hcrs_eq

    let idxMap : List ℕ :=
      (List.range can₂.length).map (fun r => if hr : r < can₂.length then (σ₀.symm ⟨r, hr⟩).val else r)
    have h_idxMap_nd : idxMap.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro a b hab
      have ha : a.val < can₂.length := by simpa [idxMap] using a.isLt
      have hb : b.val < can₂.length := by simpa [idxMap] using b.isLt
      have hval : (σ₀.symm ⟨a.val, ha⟩).val = (σ₀.symm ⟨b.val, hb⟩).val := by
        simpa [idxMap, ha, hb] using hab
      have hfin := σ₀.symm.injective (Fin.ext hval)
      have hv : a.val = b.val := congrArg (Fin.val : Fin can₂.length → ℕ) hfin
      exact Fin.ext hv
    have h_range_perm_idx : (List.range can₂.length).Perm idxMap := by
      rw [List.perm_ext_iff_of_nodup List.nodup_range h_idxMap_nd]
      intro k
      rw [List.mem_range]
      dsimp only [idxMap]
      simp only [List.mem_map, List.mem_range]
      constructor
      · intro hk
        refine ⟨(σ₀ ⟨k, hk⟩).val, (σ₀ ⟨k, hk⟩).isLt, ?_⟩
        simp [(σ₀ ⟨k, hk⟩).isLt]
      · rintro ⟨r, hr, rfl⟩
        simpa [hr] using (σ₀.symm ⟨r, hr⟩).isLt

    have h_perm_flatMap : ∀ {α β : Type} {l₁ l₂ : List α} (f : α → List β),
        l₁.Perm l₂ → (l₁.flatMap f).Perm (l₂.flatMap f) := by
      intro α β l₁ l₂ f hp
      induction hp with
      | nil => exact List.Perm.nil
      | cons x _ ih => exact ih.append_left (f x)
      | swap x y l =>
          simp only [List.flatMap_cons]
          rw [← List.append_assoc, ← List.append_assoc]
          exact List.perm_append_comm.append_right (l.flatMap f)
      | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

    let reidxEv : (ℝ × ℕ × ℕ × ℕ) → (ℝ × ℕ × ℕ × ℕ) := fun ev =>
      (ev.1,
       if hr : ev.2.1 < can₂.length then (σ₀.symm ⟨ev.2.1, hr⟩).val else ev.2.1,
       ev.2.2.1,
       ev.2.2.2)

    have h_ev_perm_all : ∀ c : ℕ,
        (compCrossingEvents can₂ c).Perm ((compCrossingEvents crs₂ c).map reidxEv) := by
      intro c
      let emitAt := fun (xs : List RawPolyCrossing) (r : ℕ) =>
        match xs[r]? with
        | none => ([] : List (ℝ × ℕ × ℕ × ℕ))
        | some cr =>
            (if cr.cU == c then [((cr.kU : ℝ) + cr.sU, r, 0, 2)] else []) ++
            (if cr.cO == c then
              [((cr.kO : ℝ) + cr.sO, r,
                if cr.isPos then 3 else 1,
                if cr.isPos then 1 else 3)]
             else [])
      have hp1 : (compCrossingEvents can₂ c).Perm ((List.range can₂.length).flatMap (emitAt can₂)) :=
        List.mergeSort_perm _ polyEventLe
      have hp2 : ((List.range can₂.length).flatMap (emitAt can₂)).Perm
          (idxMap.flatMap (emitAt can₂)) :=
        h_perm_flatMap (emitAt can₂) h_range_perm_idx
      have h_idx_eq : idxMap.flatMap (emitAt can₂) =
          ((List.range crs₂.length).flatMap (emitAt crs₂)).map reidxEv := by
        dsimp only [idxMap]
        rw [List.flatMap_map, List.map_flatMap, hcrs₂_len]
        apply List.flatMap_congr
        intro r hr_mem
        have hr : r < can₂.length := List.mem_range.mp hr_mem
        have hr₂ : r < crs₂.length := Nat.lt_of_lt_of_eq hr hcrs₂_len.symm
        simp only [hr, ↓reduceDIte]
        have hcan_get : can₂[(σ₀.symm ⟨r, hr⟩).val]? = some (crs₂[r]'hr₂) := by
          rw [List.getElem?_eq_getElem (σ₀.symm ⟨r, hr⟩).isLt, hσ₀_symm_spec ⟨r, hr⟩]
        have hcrs_get : crs₂[r]? = some (crs₂[r]'hr₂) := List.getElem?_eq_getElem hr₂
        dsimp only [emitAt]
        rw [hcan_get, hcrs_get]
        dsimp only
        rw [List.map_append]
        apply congrArg₂ (· ++ ·)
        · cases hU : (crs₂[r]'hr₂).cU == c <;> simp [reidxEv, hr]
        · cases hO : (crs₂[r]'hr₂).cO == c <;> simp [reidxEv, hr]
      have hp3 : (((List.range crs₂.length).flatMap (emitAt crs₂)).map reidxEv).Perm
          ((compCrossingEvents crs₂ c).map reidxEv) :=
        ((List.mergeSort_perm _ polyEventLe).symm).map reidxEv
      rw [h_idx_eq] at hp2
      exact hp1.trans (hp2.trans hp3)

    have h_ev_eq_lt : ∀ c < polys₂.length,
        compCrossingEvents can₂ c = (compCrossingEvents crs₂ c).map reidxEv := by
      intro c hc
      have hpw_crs₂ := hCat₂_full.2.2.2.2 c hc
      have hpw_rhs : List.Pairwise (fun a b => a.1 < b.1) ((compCrossingEvents crs₂ c).map reidxEv) :=
        h_pw_map_on _ reidxEv hpw_crs₂ (fun _ _ _ _ hab => hab)
      exact h_ms_eq_of_perm_pw can₂ c _ (h_ev_perm_all c) hpw_rhs

    have h_fc_can_eq :
        (List.range polys₂.length).filter (fun c => (compCrossingEvents can₂ c).isEmpty) =
        (List.range polys₂.length).filter (fun c => (compCrossingEvents crs₂ c).isEmpty) := by
      apply List.filter_congr
      intro c hc_mem
      rw [h_ev_eq_lt c (List.mem_range.mp hc_mem)]
      cases compCrossingEvents crs₂ c <;> rfl

    let β : ℕ → ℕ := fun p =>
      if h : p / 4 < can₂.length then 4 * (σ₀ ⟨p / 4, h⟩).val + p % 4 else p
    let β_inv : ℕ → ℕ := fun p =>
      if h : p / 4 < can₂.length then 4 * (σ₀.symm ⟨p / 4, h⟩).val + p % 4 else p

    have hβ_left : ∀ x : ℕ, β (β_inv x) = x := by
      intro x
      by_cases hx : x / 4 < can₂.length
      · have hbi : β_inv x = 4 * (σ₀.symm ⟨x / 4, hx⟩).val + x % 4 := by simp [β_inv, hx]
        have hdiv : (β_inv x) / 4 = (σ₀.symm ⟨x / 4, hx⟩).val := by rw [hbi]; omega
        have hmod : (β_inv x) % 4 = x % 4 := by rw [hbi]; omega
        have hlt2 : (β_inv x) / 4 < can₂.length := by rw [hdiv]; exact (σ₀.symm ⟨x / 4, hx⟩).isLt
        dsimp only [β]
        rw [dif_pos hlt2]
        have hfin : (⟨(β_inv x) / 4, hlt2⟩ : Fin can₂.length) = σ₀.symm ⟨x / 4, hx⟩ :=
          Fin.ext hdiv
        rw [hfin, σ₀.apply_symm_apply, hmod]
        dsimp only
        omega
      · have hbi : β_inv x = x := by simp [β_inv, hx]
        rw [hbi]
        simp [β, hx]

    have hβ_beq : ∀ x p : ℕ, (β_inv x == p) = (x == β p) := by
      intro x p
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq]
      constructor
      · intro h; rw [← h, hβ_left]
      · rintro rfl
        by_cases hp : p / 4 < can₂.length
        · have hbp : β p = 4 * (σ₀ ⟨p / 4, hp⟩).val + p % 4 := by simp [β, hp]
          have hdiv : (β p) / 4 = (σ₀ ⟨p / 4, hp⟩).val := by rw [hbp]; omega
          have hmod : (β p) % 4 = p % 4 := by rw [hbp]; omega
          have hlt2 : (β p) / 4 < can₂.length := by rw [hdiv]; exact (σ₀ ⟨p / 4, hp⟩).isLt
          dsimp only [β_inv]
          rw [dif_pos hlt2]
          have hfin : (⟨(β p) / 4, hlt2⟩ : Fin can₂.length) = σ₀ ⟨p / 4, hp⟩ :=
            Fin.ext hdiv
          rw [hfin, σ₀.symm_apply_apply, hmod]
          dsimp only
          omega
        · have hbp : β p = p := by simp [β, hp]
          rw [hbp]
          simp [β_inv, hp]

    have h_ev₂_bnds : ∀ (c : ℕ) (ev : ℝ × ℕ × ℕ × ℕ),
        ev ∈ compCrossingEvents crs₂ c →
        ev.2.1 < can₂.length ∧ ev.2.2.1 < 4 ∧ ev.2.2.2 < 4 := by
      intro c ev hev
      have hmem := (List.mergeSort_perm _ polyEventLe).mem_iff.mp hev
      simp only [List.mem_flatMap, List.mem_range] at hmem
      rcases hmem with ⟨r, hr, hr_ev⟩
      have hr_can : r < can₂.length := hcrs₂_len ▸ hr
      rw [List.getElem?_eq_getElem hr] at hr_ev
      dsimp only at hr_ev
      rw [List.mem_append] at hr_ev
      rcases hr_ev with hU | hO
      · by_cases hcU : ((crs₂[r]'hr).cU == c) = true
        · simp [hcU] at hU; subst hU; exact ⟨hr_can, by simp, by simp⟩
        · simp [hcU] at hU
      · by_cases hcO : ((crs₂[r]'hr).cO == c) = true
        · cases hb : (crs₂[r]'hr).isPos <;> simp [hcO, hb] at hO <;>
            (subst hO; exact ⟨hr_can, by simp, by simp⟩)
        · simp [hcO] at hO

    have h_dirArcs_map :
        dirArcsCan polys₂ can₂ =
          (dirArcsCan polys₂ crs₂).map (fun e => (β_inv e.1, β_inv e.2.1, e.2.2)) := by
      dsimp only [dirArcsCan]
      rw [List.map_flatMap]
      apply List.flatMap_congr
      intro c hc_mem
      have hc : c < polys₂.length := List.mem_range.mp hc_mem
      rw [h_ev_eq_lt c hc]
      let evs := compCrossingEvents crs₂ c
      by_cases hemp : evs.isEmpty = true
      · have hemp2 : (evs.map reidxEv).isEmpty = true := by
          cases h_ev : evs with
          | nil => rfl
          | cons _ _ => simp [h_ev] at hemp
        simp [evs, hemp, hemp2]
      · simp only [Bool.not_eq_true] at hemp
        have hevs_pos : 0 < evs.length := by
          cases h_ev : evs with
          | nil => simp [h_ev] at hemp
          | cons _ _ => simp
        have hemp2 : (evs.map reidxEv).isEmpty = false := by
          cases h_ev : evs with
          | nil => simp [h_ev] at hemp
          | cons _ _ => rfl
        simp only [show (compCrossingEvents crs₂ c).isEmpty = false from hemp,
          show ((compCrossingEvents crs₂ c).map reidxEv).isEmpty = false from hemp2,
          Bool.false_eq_true, ↓reduceIte, List.length_map, List.map_map]
        apply List.ext_getElem (by simp)
        intro idx h1 _
        have hidx : idx < evs.length := by simpa [evs] using h1
        have hnxt : (idx + 1) % evs.length < evs.length := Nat.mod_lt _ hevs_pos
        simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
        rw [h_getD (evs.map reidxEv) idx (0, 0, 0, 0) (by simpa using hidx),
            h_getD (evs.map reidxEv) ((idx + 1) % evs.length) (0, 0, 0, 0) (by simpa using hnxt),
            h_getD evs idx (0, 0, 0, 0) hidx,
            h_getD evs ((idx + 1) % evs.length) (0, 0, 0, 0) hnxt]
        simp only [List.getElem_map]
        obtain ⟨ho1, _, ho3⟩ := h_ev₂_bnds c (evs[idx]'hidx) (List.getElem_mem hidx)
        obtain ⟨hi1, hi2, _⟩ := h_ev₂_bnds c (evs[(idx + 1) % evs.length]'hnxt)
          (List.getElem_mem hnxt)
        have hb_out : β_inv (4 * (evs[idx]'hidx).2.1 + (evs[idx]'hidx).2.2.2) =
            4 * (reidxEv (evs[idx]'hidx)).2.1 + (reidxEv (evs[idx]'hidx)).2.2.2 := by
          dsimp only [β_inv, reidxEv]
          have hd : (4 * (evs[idx]'hidx).2.1 + (evs[idx]'hidx).2.2.2) / 4 = (evs[idx]'hidx).2.1 := by omega
          have hm : (4 * (evs[idx]'hidx).2.1 + (evs[idx]'hidx).2.2.2) % 4 = (evs[idx]'hidx).2.2.2 := by omega
          have hlt_d : (4 * (evs[idx]'hidx).2.1 + (evs[idx]'hidx).2.2.2) / 4 < can₂.length := by omega
          rw [dif_pos hlt_d, dif_pos ho1, hm]
          have hf : (⟨(4 * (evs[idx]'hidx).2.1 + (evs[idx]'hidx).2.2.2) / 4, hlt_d⟩ : Fin can₂.length) =
              ⟨(evs[idx]'hidx).2.1, ho1⟩ := Fin.ext hd
          rw [hf]
        have hb_in : β_inv (4 * (evs[(idx + 1) % evs.length]'hnxt).2.1 +
              (evs[(idx + 1) % evs.length]'hnxt).2.2.1) =
            4 * (reidxEv (evs[(idx + 1) % evs.length]'hnxt)).2.1 +
              (reidxEv (evs[(idx + 1) % evs.length]'hnxt)).2.2.1 := by
          dsimp only [β_inv, reidxEv]
          have hd : (4 * (evs[(idx + 1) % evs.length]'hnxt).2.1 +
              (evs[(idx + 1) % evs.length]'hnxt).2.2.1) / 4 =
              (evs[(idx + 1) % evs.length]'hnxt).2.1 := by omega
          have hm : (4 * (evs[(idx + 1) % evs.length]'hnxt).2.1 +
              (evs[(idx + 1) % evs.length]'hnxt).2.2.1) % 4 =
              (evs[(idx + 1) % evs.length]'hnxt).2.2.1 := by omega
          have hlt_d : (4 * (evs[(idx + 1) % evs.length]'hnxt).2.1 +
              (evs[(idx + 1) % evs.length]'hnxt).2.2.1) / 4 < can₂.length := by omega
          rw [dif_pos hlt_d, dif_pos hi1, hm]
          have hf : (⟨(4 * (evs[(idx + 1) % evs.length]'hnxt).2.1 +
              (evs[(idx + 1) % evs.length]'hnxt).2.2.1) / 4, hlt_d⟩ : Fin can₂.length) =
              ⟨(evs[(idx + 1) % evs.length]'hnxt).2.1, hi1⟩ := Fin.ext hd
          rw [hf]
        rw [hb_out, hb_in]

    have h_pa_eq : ∀ p : ℕ, portArcCan polys₂ can₂ p = portArcCan polys₂ crs₂ (β p) := by
      intro p
      dsimp only [portArcCan]
      have h_find :
          (List.range (dirArcsCan polys₂ can₂).length).find? (fun k =>
            let e := (dirArcsCan polys₂ can₂).getD k (0, 0, 0)
            (e.1 == p) || (e.2.1 == p)) =
          (List.range (dirArcsCan polys₂ crs₂).length).find? (fun k =>
            let e := (dirArcsCan polys₂ crs₂).getD k (0, 0, 0)
            (e.1 == β p) || (e.2.1 == β p)) := by
        rw [h_dirArcs_map, List.length_map]
        apply List.find?_congr
        intro k hk_mem
        have hk : k < (dirArcsCan polys₂ crs₂).length := List.mem_range.mp hk_mem
        dsimp only
        rw [h_getD _ k (0, 0, 0) (by rw [List.length_map]; exact hk),
            h_getD (dirArcsCan polys₂ crs₂) k (0, 0, 0) hk]
        simp only [List.getElem_map, hβ_beq]
      rw [h_find]

    have h_flat4_len : ∀ {α : Type} (xs : List α) (f : α → List Bool),
        (∀ x, (f x).length = 4) → (xs.flatMap f).length = 4 * xs.length := by
      intro α xs f hf
      induction xs with
      | nil => simp
      | cons hd tl ih => simp [ih, hf hd]; omega

    have h_flat4_get : ∀ {α : Type} (xs : List α) (f : α → List Bool)
        (hf : ∀ x, (f x).length = 4) (r : ℕ) (hr : r < xs.length) (j : ℕ) (hj : j < 4),
        (xs.flatMap f)[4 * r + j]'(by rw [h_flat4_len xs f hf]; omega) =
          (f (xs[r]'hr))[j]'(by rw [hf]; exact hj) := by
      intro α xs f hf
      induction xs with
      | nil => intro r hr; simp at hr
      | cons hd tl ih =>
          intro r hr j hj
          rcases r with _ | r'
          · simp only [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
            exact List.getElem_append_left (by rw [hf]; exact hj)
          · simp only [List.flatMap_cons, List.getElem_cons_succ]
            rw [List.getElem_append_right (by rw [hf]; omega)]
            have h_sub : 4 * (r' + 1) + j - (f hd).length = 4 * r' + j := by rw [hf]; omega
            simpa [h_sub] using ih r' (by simpa using hr) j hj

    have h_ccb_len : ∀ cr : RawPolyCrossing, (CrossingCornerBlock polys₂ cr).length = 4 :=
      fun cr => by simp [CrossingCornerBlock]

    have hLb_cr_len : L_b.crossings.length = can₂.length := by
      simp [L_b, extractCheckerboardLink, crs₂, hcrs₂_len]
    let e_lb : Fin L_b.crossings.length ≃ Fin can₂.length := finCongr hLb_cr_len
    let π_cr : Equiv.Perm (Fin L_b.crossings.length) := e_lb.trans (σ₀.trans e_lb.symm)

    have hMb_eq_perm : M_b = permuteCrossingsLink L_b π_cr := by
      have h_cr_eq : M_b.crossings = (permuteCrossingsLink L_b π_cr).crossings := by
        change (List.range can₂.length).map (fun r' =>
            (portArcCan polys₂ can₂ (4 * r'),
             portArcCan polys₂ can₂ (4 * r' + 1),
             portArcCan polys₂ can₂ (4 * r' + 2),
             portArcCan polys₂ can₂ (4 * r' + 3),
             match can₂[r']? with | some cr => cr.isPos | none => true)) =
          List.ofFn (fun r' : Fin L_b.crossings.length =>
            L_b.crossings[(π_cr r').val]'(π_cr r').isLt)
        apply List.ext_getElem (by simp [hLb_cr_len])
        intro r hr1 hr2
        have hr : r < can₂.length := by simpa using hr1
        have hr_lb : r < L_b.crossings.length := Nat.lt_of_lt_of_eq hr hLb_cr_len.symm
        have hπ_val : (π_cr ⟨r, hr_lb⟩).val = (σ₀ ⟨r, hr⟩).val := by
          simp [π_cr, e_lb]
        have hr₂ : (σ₀ ⟨r, hr⟩).val < crs₂.length :=
          Nat.lt_of_lt_of_eq (σ₀ ⟨r, hr⟩).isLt hcrs₂_len.symm
        simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn,
          List.getElem?_eq_getElem hr]
        have h_rhs : L_b.crossings[(π_cr ⟨r, hr_lb⟩).val]'(π_cr ⟨r, hr_lb⟩).isLt =
            (portArcCan polys₂ crs₂ (4 * (σ₀ ⟨r, hr⟩).val),
             portArcCan polys₂ crs₂ (4 * (σ₀ ⟨r, hr⟩).val + 1),
             portArcCan polys₂ crs₂ (4 * (σ₀ ⟨r, hr⟩).val + 2),
             portArcCan polys₂ crs₂ (4 * (σ₀ ⟨r, hr⟩).val + 3),
             (crs₂[(σ₀ ⟨r, hr⟩).val]'hr₂).isPos) := by
          rw [← h_getD L_b.crossings _ (0, 0, 0, 0, true) (π_cr ⟨r, hr_lb⟩).isLt, hπ_val]
          change ((List.range crs₂.length).map (fun r' =>
              (portArcCan polys₂ crs₂ (4 * r'),
               portArcCan polys₂ crs₂ (4 * r' + 1),
               portArcCan polys₂ crs₂ (4 * r' + 2),
               portArcCan polys₂ crs₂ (4 * r' + 3),
               match crs₂[r']? with | some cr => cr.isPos | none => true))).getD
            (σ₀ ⟨r, hr⟩).val (0, 0, 0, 0, true) = _
          rw [h_getD _ _ (0, 0, 0, 0, true) (by simp [hr₂])]
          simp only [List.getElem_map, List.getElem_range, List.getElem?_eq_getElem hr₂]
        have hβ_j : ∀ j < 4, β (4 * r + j) = 4 * (σ₀ ⟨r, hr⟩).val + j := by
          intro j hj
          dsimp only [β]
          have hd : (4 * r + j) / 4 = r := by omega
          have hm : (4 * r + j) % 4 = j := by omega
          have hlt_d : (4 * r + j) / 4 < can₂.length := by omega
          rw [dif_pos hlt_d, hm]
          have hf : (⟨(4 * r + j) / 4, hlt_d⟩ : Fin can₂.length) = ⟨r, hr⟩ := Fin.ext hd
          rw [hf]
        rw [h_rhs, h_pa_eq, h_pa_eq, h_pa_eq, h_pa_eq,
            show 4 * r = 4 * r + 0 by omega,
            hβ_j 0 (by decide), hβ_j 1 (by decide), hβ_j 2 (by decide), hβ_j 3 (by decide),
            hσ₀_spec ⟨r, hr⟩]
        simp
      have h_nf_eq : M_b.numFree = (permuteCrossingsLink L_b π_cr).numFree := by
        change ((List.range polys₂.length).filter (fun c => (compCrossingEvents can₂ c).isEmpty)).length =
          ((List.range polys₂.length).filter (fun c => (compCrossingEvents crs₂ c).isEmpty)).length
        rw [h_fc_can_eq]
      have h_cc_eq : M_b.cornerColor = (permuteCrossingsLink L_b π_cr).cornerColor := by
        have hCan_cc_len : (can₂.flatMap (CrossingCornerBlock polys₂)).length = 4 * can₂.length :=
          h_flat4_len can₂ _ h_ccb_len
        have hLb_cc_len : L_b.cornerColor.length = 4 * crs₂.length :=
          h_flat4_len crs₂ _ h_ccb_len
        change can₂.flatMap (CrossingCornerBlock polys₂) =
          (List.range (4 * L_b.crossings.length)).map (fun p =>
            if h : p / 4 < L_b.crossings.length then
              L_b.cornerColor.getD (4 * (π_cr ⟨p / 4, h⟩).val + p % 4) false
            else false)
        apply List.ext_getElem (by simp [hCan_cc_len, hLb_cr_len])
        intro p hp1 _
        have hp : p < 4 * can₂.length := by rw [← hCan_cc_len]; exact hp1
        let r := p / 4
        let j := p % 4
        have hr : r < can₂.length := by dsimp [r]; omega
        have hj : j < 4 := by dsimp [j]; omega
        have hp_eq : p = 4 * r + j := by dsimp [r, j]; omega
        have hr_lb : p / 4 < L_b.crossings.length := Nat.lt_of_lt_of_eq hr hLb_cr_len.symm
        have hπ_val : (π_cr ⟨p / 4, hr_lb⟩).val = (σ₀ ⟨r, hr⟩).val := by simp [π_cr, e_lb, r]
        have hr₂ : (σ₀ ⟨r, hr⟩).val < crs₂.length :=
          Nat.lt_of_lt_of_eq (σ₀ ⟨r, hr⟩).isLt hcrs₂_len.symm
        have hq_lt : 4 * (σ₀ ⟨r, hr⟩).val + j < L_b.cornerColor.length := by
          rw [hLb_cc_len]; omega
        have h_lhs : (can₂.flatMap (CrossingCornerBlock polys₂))[p]'hp1 =
            (CrossingCornerBlock polys₂ (can₂[r]'hr))[j]'(by rw [h_ccb_len]; exact hj) := by
          have hg := h_flat4_get can₂ (CrossingCornerBlock polys₂) h_ccb_len r hr j hj
          have hfin : (⟨p, hp1⟩ : Fin (can₂.flatMap (CrossingCornerBlock polys₂)).length) =
              ⟨4 * r + j, by rw [hCan_cc_len]; omega⟩ := Fin.ext hp_eq
          exact (congrArg (fun k : Fin (can₂.flatMap (CrossingCornerBlock polys₂)).length =>
            (can₂.flatMap (CrossingCornerBlock polys₂))[k.val]'k.isLt) hfin).trans hg
        simp only [List.getElem_map, List.getElem_range]
        rw [dif_pos hr_lb, hπ_val, show p % 4 = j from rfl, h_lhs]
        change _ = (crs₂.flatMap (CrossingCornerBlock polys₂)).getD (4 * (σ₀ ⟨r, hr⟩).val + j) false
        rw [h_getD _ _ false (by rw [h_flat4_len crs₂ _ h_ccb_len]; omega),
            h_flat4_get crs₂ (CrossingCornerBlock polys₂) h_ccb_len (σ₀ ⟨r, hr⟩).val hr₂ j hj,
            hσ₀_spec ⟨r, hr⟩]
      have h_frc_eq : M_b.freeRightColor = (permuteCrossingsLink L_b π_cr).freeRightColor := by
        change ((List.range polys₂.length).filter (fun c => (compCrossingEvents can₂ c).isEmpty)).map
            (FreeEdge0RightGerm polys₂) =
          ((List.range polys₂.length).filter (fun c => (compCrossingEvents crs₂ c).isEmpty)).map
            (FreeEdge0RightGerm polys₂)
        rw [h_fc_can_eq]
      have h_psc_eq : M_b.portSurfComp = (permuteCrossingsLink L_b π_cr).portSurfComp := by
        change (List.range (4 * can₂.length)).map (fun q_p =>
            match (dirArcsCan polys₂ can₂).find? (fun e => (e.1 == q_p) || (e.2.1 == q_p)) with
            | some e => e.2.2 | none => 0) =
          (List.range (4 * L_b.crossings.length)).map (fun p =>
            if h : p / 4 < L_b.crossings.length then
              L_b.portSurfComp.getD (4 * (π_cr ⟨p / 4, h⟩).val + p % 4) 0
            else 0)
        apply List.ext_getElem (by simp [hLb_cr_len])
        intro p hp1 _
        have hp : p < 4 * can₂.length := by simpa using hp1
        have hr : p / 4 < can₂.length := by omega
        have hr_lb : p / 4 < L_b.crossings.length := Nat.lt_of_lt_of_eq hr hLb_cr_len.symm
        have hπ_val : (π_cr ⟨p / 4, hr_lb⟩).val = (σ₀ ⟨p / 4, hr⟩).val := by simp [π_cr, e_lb]
        have hβ_p : β p = 4 * (σ₀ ⟨p / 4, hr⟩).val + p % 4 := by simp [β, hr]
        have hβ_lt : β p < 4 * crs₂.length := by
          rw [hcrs₂_len, hβ_p]
          have := (σ₀ ⟨p / 4, hr⟩).isLt
          omega
        simp only [List.getElem_map, List.getElem_range]
        rw [dif_pos hr_lb, hπ_val, ← hβ_p]
        have hLb_psc_def : L_b.portSurfComp = (List.range (4 * crs₂.length)).map (fun q_p =>
            match (dirArcsCan polys₂ crs₂).find? (fun e => (e.1 == q_p) || (e.2.1 == q_p)) with
            | some e => e.2.2 | none => 0) := rfl
        rw [hLb_psc_def, h_getD _ (β p) 0 (by simp [hβ_lt])]
        simp only [List.getElem_map, List.getElem_range]
        rw [h_dirArcs_map, List.find?_map]
        have h_comp : ((fun e : ℕ × ℕ × ℕ => (e.1 == p) || (e.2.1 == p)) ∘
            (fun e : ℕ × ℕ × ℕ => (β_inv e.1, β_inv e.2.1, e.2.2))) =
            (fun e : ℕ × ℕ × ℕ => (e.1 == β p) || (e.2.1 == β p)) := by
          funext e
          dsimp only [Function.comp_apply]
          rw [hβ_beq, hβ_beq]
        rw [h_comp]
        cases (dirArcsCan polys₂ crs₂).find? (fun e => (e.1 == β p) || (e.2.1 == β p)) <;> rfl
      have h_fsc_eq : M_b.freeSurfComp = (permuteCrossingsLink L_b π_cr).freeSurfComp := by
        change ((List.range polys₂.length).filter (fun c => (compCrossingEvents can₂ c).isEmpty)).map
            (fun c => scs.getD c 0) =
          ((List.range polys₂.length).filter (fun c => (compCrossingEvents crs₂ c).isEmpty)).map
            (fun c => scs.getD c 0)
        rw [h_fc_can_eq]
      have h_nsc_eq : M_b.numSecondComps = (permuteCrossingsLink L_b π_cr).numSecondComps := rfl
      cases hm1 : M_b
      cases hm2 : permuteCrossingsLink L_b π_cr
      simp only [hm1, hm2] at h_cr_eq h_nf_eq h_cc_eq h_frc_eq h_nsc_eq h_psc_eq h_fsc_eq
      subst h_cr_eq h_nf_eq h_cc_eq h_frc_eq h_nsc_eq h_psc_eq h_fsc_eq
      rfl

    have hPerm_out : DiagramPermEquiv L_b M_b :=
      hMb_eq_perm.symm ▸ (hPermCr L_b π_cr hVal₂).1
    exact ⟨hPermVal L_b M_b hVal₂ hPerm_out, hPerm_out⟩

  have hVal_Mb : IsValidCheckerboardLink M_b := hPerm_Mb_and_val.1
  have hPerm_Mb : DiagramPermEquiv L_b M_b := hPerm_Mb_and_val.2

  have hBnd₁ : ∀ cr ∈ crs₁, cr.cU < polys₁.length ∧ cr.cO < polys₁.length := by
    intro cr hcr
    rcases hCrProps₁ cr hcr with ⟨hcU, _, hcO, _⟩
    exact ⟨hcU, hcO⟩

  have hBnd_can₂ : ∀ cr ∈ can₂, cr.cU < polys₂.length ∧ cr.cO < polys₂.length := by
    intro cr hcr
    rcases hCrProps₂ cr (hCan₂_mem cr |>.mp hcr) with ⟨hcU, _, hcO, _⟩
    exact ⟨hcU, hcO⟩

  have hLs_def_eq : L_s = extractFromCanCrossings polys₁ scs q crs₁ := rfl
  have hVal_Ls_can : IsValidCheckerboardLink (extractFromCanCrossings polys₁ scs q crs₁) :=
    hLs_def_eq ▸ hVal₁

  obtain ⟨hLs_cr_len, hLs_nsc, hLs_psc_len, hLs_cr_psc, hLs_fwd, hLs_conv⟩ :=
    extract_can_spec polys₁ crs₁ hBnd₁ hVal_Ls_can
  obtain ⟨hMb_cr_len_raw, hMb_nsc, hMb_psc_len_raw, hMb_cr_psc, hMb_fwd, _⟩ :=
    extract_can_spec polys₂ can₂ hBnd_can₂ hVal_Mb

  change L_s.crossings.length = n at hLs_cr_len
  change L_s.numSecondComps = q at hLs_nsc
  change L_s.portSurfComp.length = 4 * n at hLs_psc_len
  change ∀ r : Fin n,
      crossingIsPos (L_s.crossings.getD r.val (0, 0, 0, 0, true)) = (crs₁[r.val]'r.isLt).isPos ∧
      ∀ j < 4, L_s.portSurfComp.getD (4 * r.val + j) 0 =
        scs.getD (if j % 2 = 0 then (crs₁[r.val]'r.isLt).cU else (crs₁[r.val]'r.isLt).cO) 0
    at hLs_cr_psc
  change ∀ c < polys₁.length,
      ∀ idx : Fin (compCrossingEvents crs₁ c).length,
        ((compCrossingEvents crs₁ c)[idx.val]'idx.isLt).2.1 < n ∧
        ((compCrossingEvents crs₁ c)[idx.val]'idx.isLt).2.2.2 < 4 ∧
        ((compCrossingEvents crs₁ c)[(idx.val + 1) % (compCrossingEvents crs₁ c).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt))).2.1 < n ∧
        ((compCrossingEvents crs₁ c)[(idx.val + 1) % (compCrossingEvents crs₁ c).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt))).2.2.1 < 4 ∧
        refPortIn L_s.crossings (4 * ((compCrossingEvents crs₁ c)[idx.val]'idx.isLt).2.1 + ((compCrossingEvents crs₁ c)[idx.val]'idx.isLt).2.2.2) = false ∧
        refPortIn L_s.crossings (4 * ((compCrossingEvents crs₁ c)[(idx.val + 1) % (compCrossingEvents crs₁ c).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt))).2.1 + ((compCrossingEvents crs₁ c)[(idx.val + 1) % (compCrossingEvents crs₁ c).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt))).2.2.1) = true ∧
        sigmaArcFlat L_s.crossings (4 * ((compCrossingEvents crs₁ c)[idx.val]'idx.isLt).2.1 + ((compCrossingEvents crs₁ c)[idx.val]'idx.isLt).2.2.2) =
          4 * ((compCrossingEvents crs₁ c)[(idx.val + 1) % (compCrossingEvents crs₁ c).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt))).2.1 +
            ((compCrossingEvents crs₁ c)[(idx.val + 1) % (compCrossingEvents crs₁ c).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt))).2.2.1
    at hLs_fwd
  change ∀ p < 4 * n, refPortIn L_s.crossings p = false →
      ∃ c < polys₁.length, ∃ idx : Fin (compCrossingEvents crs₁ c).length,
        p = 4 * ((compCrossingEvents crs₁ c)[idx.val]'idx.isLt).2.1 +
            ((compCrossingEvents crs₁ c)[idx.val]'idx.isLt).2.2.2
    at hLs_conv
  change M_b.numSecondComps = q at hMb_nsc
  change ∀ r : Fin can₂.length,
      crossingIsPos (M_b.crossings.getD r.val (0, 0, 0, 0, true)) = (can₂[r.val]'r.isLt).isPos ∧
      ∀ j < 4, M_b.portSurfComp.getD (4 * r.val + j) 0 =
        scs.getD (if j % 2 = 0 then (can₂[r.val]'r.isLt).cU else (can₂[r.val]'r.isLt).cO) 0
    at hMb_cr_psc
  change ∀ c < polys₂.length,
      ∀ idx : Fin (compCrossingEvents can₂ c).length,
        ((compCrossingEvents can₂ c)[idx.val]'idx.isLt).2.1 < can₂.length ∧
        ((compCrossingEvents can₂ c)[idx.val]'idx.isLt).2.2.2 < 4 ∧
        ((compCrossingEvents can₂ c)[(idx.val + 1) % (compCrossingEvents can₂ c).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt))).2.1 < can₂.length ∧
        ((compCrossingEvents can₂ c)[(idx.val + 1) % (compCrossingEvents can₂ c).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt))).2.2.1 < 4 ∧
        refPortIn M_b.crossings (4 * ((compCrossingEvents can₂ c)[idx.val]'idx.isLt).2.1 + ((compCrossingEvents can₂ c)[idx.val]'idx.isLt).2.2.2) = false ∧
        refPortIn M_b.crossings (4 * ((compCrossingEvents can₂ c)[(idx.val + 1) % (compCrossingEvents can₂ c).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt))).2.1 + ((compCrossingEvents can₂ c)[(idx.val + 1) % (compCrossingEvents can₂ c).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt))).2.2.1) = true ∧
        sigmaArcFlat M_b.crossings (4 * ((compCrossingEvents can₂ c)[idx.val]'idx.isLt).2.1 + ((compCrossingEvents can₂ c)[idx.val]'idx.isLt).2.2.2) =
          4 * ((compCrossingEvents can₂ c)[(idx.val + 1) % (compCrossingEvents can₂ c).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt))).2.1 +
            ((compCrossingEvents can₂ c)[(idx.val + 1) % (compCrossingEvents can₂ c).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt))).2.2.1
    at hMb_fwd

  have hCan₂_len : can₂.length = n + 1 := by simp [can₂, n]
  have hMb_cr_len : M_b.crossings.length = n + 1 := hMb_cr_len_raw.trans hCan₂_len
  have hMb_psc_len : M_b.portSurfComp.length = 4 * (n + 1) := by
    rw [hMb_psc_len_raw, hCan₂_len]

  
  have hEv_other : ∀ c : ℕ, c ≠ i.val →
      compCrossingEvents can₂ c = compCrossingEvents crs₁ c := by
    intro c hc_ne
    unfold compCrossingEvents
    dsimp only
    apply congrArg (fun xs : List (ℝ × ℕ × ℕ × ℕ) => List.mergeSort xs polyEventLe)
    have hn_lt : n < can₂.length := by rw [hCan₂_len]; omega
    have hcan_n : can₂[n]'hn_lt = cr_new := by
      dsimp only [can₂]
      rw [List.getElem_append_right (by simp [n])]
      simp [n]
    have hget_n : can₂[n]? = some cr_new := by
      rw [List.getElem?_eq_getElem hn_lt, hcan_n]
    have hcU_ne : cr_new.cU ≠ c := hCrNew_cU.trans_ne hc_ne.symm
    have hcO_ne : cr_new.cO ≠ c := hCrNew_cO.trans_ne hc_ne.symm
    have hcU_f : (cr_new.cU == c) = false := by simp [hcU_ne]
    have hcO_f : (cr_new.cO == c) = false := by simp [hcO_ne]
    rw [hCan₂_len, List.range_succ, List.flatMap_append, List.flatMap_singleton, hget_n]
    dsimp only
    rw [hcU_f, hcO_f]
    simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
    apply List.flatMap_congr
    intro r hr_mem
    have hr : r < n := List.mem_range.mp hr_mem
    have hr_can : r < can₂.length := by rw [hCan₂_len]; omega
    have hcan_r : can₂[r]'hr_can = shiftCr (crs₁[r]'hr) := by
      dsimp only [can₂]
      rw [List.getElem_append_left (by simp [n, hr])]
      simp [shiftCr]
    rw [List.getElem?_eq_getElem hr_can, hcan_r, List.getElem?_eq_getElem hr]
    dsimp only [shiftCr]
    have h_sh_U : (crs₁[r]'hr).cU == c →
        shiftTriEdge i.val m (crs₁[r]'hr).cU (crs₁[r]'hr).kU = (crs₁[r]'hr).kU := by
      intro hbeq
      have heq : (crs₁[r]'hr).cU = c := beq_iff_eq.mp hbeq
      simp [shiftTriEdge, heq, hc_ne]
    have h_sh_O : (crs₁[r]'hr).cO == c →
        shiftTriEdge i.val m (crs₁[r]'hr).cO (crs₁[r]'hr).kO = (crs₁[r]'hr).kO := by
      intro hbeq
      have heq : (crs₁[r]'hr).cO = c := beq_iff_eq.mp hbeq
      simp [shiftTriEdge, heq, hc_ne]
    by_cases hU : ((crs₁[r]'hr).cU == c) = true <;>
      by_cases hO : ((crs₁[r]'hr).cO == c) = true <;>
      simp_all

  
  let sPos := cr_new.isPos
  let tU : ℝ := (cr_new.kU : ℝ) + cr_new.sU
  let tO : ℝ := (cr_new.kO : ℝ) + cr_new.sO
  let uFirst : Bool := @decide (tU < tO) (Classical.propDecidable _)
  let ev_U : ℝ × ℕ × ℕ × ℕ := (tU, n, 0, 2)
  let ev_O : ℝ × ℕ × ℕ × ℕ :=
    (tO, n, if sPos then 3 else 1, if sPos then 1 else 3)
  let e_early := if uFirst then ev_U else ev_O
  let e_late := if uFirst then ev_O else ev_U
  let shiftEv1 : (ℝ × ℕ × ℕ × ℕ) → (ℝ × ℕ × ℕ × ℕ) := fun e =>
    (if @decide ((m : ℝ) < e.1) (Classical.propDecidable _) then e.1 + 1 else e.1, e.2)

  let evs₁ := compCrossingEvents crs₁ i.val
  let pre₁ := evs₁.filter (fun e => @decide (e.1 < (m : ℝ)) (Classical.propDecidable _))
  let suf₁ := evs₁.filter (fun e => !@decide (e.1 < (m : ℝ)) (Classical.propDecidable _))

  have h_all_ge : ∀ (ys : List (ℝ × ℕ × ℕ × ℕ)),
      (∀ y ∈ ys, ¬ (y.1 < (m : ℝ))) →
      ys.filter (fun e => @decide (e.1 < (m : ℝ)) (Classical.propDecidable _)) = [] ∧
      ys.filter (fun e => !@decide (e.1 < (m : ℝ)) (Classical.propDecidable _)) = ys := by
    intro ys hge
    induction ys with
    | nil => exact ⟨rfl, rfl⟩
    | cons y tl ih =>
        have hy := hge y List.mem_cons_self
        have hdy : @decide (y.1 < (m : ℝ)) (Classical.propDecidable _) = false :=
          decide_eq_false hy
        obtain ⟨ih1, ih2⟩ := ih (fun z hz => hge z (List.mem_cons_of_mem y hz))
        simp [hdy, ih1, ih2]

  have h_evs₁_pw : List.Pairwise (fun a b => a.1 < b.1) evs₁ := hEvPw₁ i.val i.isLt

  have h_split_aux : ∀ (xs : List (ℝ × ℕ × ℕ × ℕ)),
      List.Pairwise (fun a b => a.1 < b.1) xs →
      xs = xs.filter (fun e => @decide (e.1 < (m : ℝ)) (Classical.propDecidable _)) ++
           xs.filter (fun e => !@decide (e.1 < (m : ℝ)) (Classical.propDecidable _)) := by
    intro xs hpw
    induction xs with
    | nil => rfl
    | cons x tl ih =>
        rw [List.pairwise_cons] at hpw
        by_cases hx : x.1 < (m : ℝ)
        · have hdx : @decide (x.1 < (m : ℝ)) (Classical.propDecidable _) = true :=
            decide_eq_true hx
          simp only [List.filter_cons, hdx, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            List.cons_append]
          exact congrArg (x :: ·) (ih hpw.2)
        · have hdx : @decide (x.1 < (m : ℝ)) (Classical.propDecidable _) = false :=
            decide_eq_false hx
          obtain ⟨h_nil, h_self⟩ := h_all_ge tl (fun y hy => by
            have hlt := hpw.1 y hy; linarith)
          simp only [List.filter_cons, hdx, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
            h_nil, h_self, List.nil_append]

  have h_evs₁_split : evs₁ = pre₁ ++ suf₁ := h_split_aux evs₁ h_evs₁_pw

  have h_shift_time : ∀ (kX : ℕ) (sX : ℝ),
      kX ≠ m → 0 < sX → sX < 1 →
      ((shiftTriEdge i.val m i.val kX : ℕ) : ℝ) + sX =
        if @decide ((m : ℝ) < (kX : ℝ) + sX) (Classical.propDecidable _) then
          (kX : ℝ) + sX + 1
        else
          (kX : ℝ) + sX := by
    intro kX sX hkne hs0 hs1
    rcases lt_or_gt_of_ne hkne with hlt | hgt
    · have h_sh : shiftTriEdge i.val m i.val kX = kX := by
        dsimp [shiftTriEdge]; split_ifs with h <;> omega
      have h_le : ((kX + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show kX + 1 ≤ m by omega)
      have h_not : ¬ ((m : ℝ) < (kX : ℝ) + sX) := by push_cast at h_le; linarith
      rw [h_sh, if_neg (by simp [decide_eq_false h_not])]
    · have h_sh : shiftTriEdge i.val m i.val kX = kX + 1 := by
        dsimp [shiftTriEdge]; split_ifs with h
        · rfl
        · exact (h ⟨rfl, hgt⟩).elim
      have h_lt_r : (m : ℝ) < (kX : ℝ) := by exact_mod_cast hgt
      have h_gt_r : (m : ℝ) < (kX : ℝ) + sX := by linarith
      rw [h_sh, if_pos (decide_eq_true h_gt_r)]
      push_cast
      ring

  have h_raw_can₂_i :
      ((List.range can₂.length).flatMap (fun r =>
        match can₂[r]? with
        | none => []
        | some cr =>
            (if cr.cU == i.val then [((cr.kU : ℝ) + cr.sU, r, 0, 2)] else []) ++
            (if cr.cO == i.val then
              [((cr.kO : ℝ) + cr.sO, r,
                if cr.isPos then 3 else 1,
                if cr.isPos then 1 else 3)]
             else []))) =
      ((List.range crs₁.length).flatMap (fun r =>
        match crs₁[r]? with
        | none => []
        | some cr =>
            (if cr.cU == i.val then [((cr.kU : ℝ) + cr.sU, r, 0, 2)] else []) ++
            (if cr.cO == i.val then
              [((cr.kO : ℝ) + cr.sO, r,
                if cr.isPos then 3 else 1,
                if cr.isPos then 1 else 3)]
             else []))).map shiftEv1 ++ [ev_U, ev_O] := by
    rw [hCan₂_len, List.range_succ, List.flatMap_append]
    have h_last :
        (List.flatMap (fun r =>
          match can₂[r]? with
          | none => []
          | some cr =>
              (if cr.cU == i.val then [((cr.kU : ℝ) + cr.sU, r, 0, 2)] else []) ++
              (if cr.cO == i.val then
                [((cr.kO : ℝ) + cr.sO, r,
                  if cr.isPos then 3 else 1,
                  if cr.isPos then 1 else 3)]
               else [])) [n]) = [ev_U, ev_O] := by
      have hn_lt : n < can₂.length := by rw [hCan₂_len]; omega
      have hcan_n : can₂[n]'hn_lt = cr_new := by
        dsimp only [can₂]
        rw [List.getElem_append_right (by simp [n])]
        simp [n]
      have hget_n : can₂[n]? = some cr_new := by
        rw [List.getElem?_eq_getElem hn_lt, hcan_n]
      simp [hget_n, hCrNew_cU, hCrNew_cO, ev_U, ev_O, tU, tO, sPos]
    rw [h_last]
    congr 1
    rw [List.map_flatMap]
    apply List.flatMap_congr
    intro r hr_mem
    have hr : r < n := List.mem_range.mp hr_mem
    have hr_can : r < can₂.length := by rw [hCan₂_len]; omega
    let cr₁ := crs₁[r]'hr
    have hcr₁_mem : cr₁ ∈ crs₁ := List.getElem_mem hr
    rcases hCrProps₁ cr₁ hcr₁_mem with ⟨_, _, _, _, hsU0, hsU1, hsO0, hsO1, _, _⟩
    obtain ⟨hneU, hneO, _, _⟩ := hExtFwd cr₁ hcr₁_mem (hOut₁ cr₁ hcr₁_mem)
    have hcan_r : can₂[r]'hr_can = shiftCr cr₁ := by
      dsimp only [can₂, cr₁]
      rw [List.getElem_append_left (by simp [n, hr])]
      simp [shiftCr]
    have hrhs_r : crs₁[r]? = some cr₁ := List.getElem?_eq_getElem hr
    rw [List.getElem?_eq_getElem hr_can, hcan_r, hrhs_r]
    dsimp only [shiftCr]
    rw [List.map_append]
    apply congrArg₂ (· ++ ·)
    · by_cases hcU : (cr₁.cU == i.val) = true
      · have hcU_eq : cr₁.cU = i.val := beq_iff_eq.mp hcU
        have hkU_ne : cr₁.kU ≠ m := fun hk => hneU (Prod.ext hcU_eq hk)
        simp only [hcU, ↓reduceIte, List.map_cons, List.map_nil, shiftEv1]
        rw [hcU_eq, h_shift_time cr₁.kU cr₁.sU hkU_ne hsU0 hsU1]
      · simp [hcU]
    · by_cases hcO : (cr₁.cO == i.val) = true
      · have hcO_eq : cr₁.cO = i.val := beq_iff_eq.mp hcO
        have hkO_ne : cr₁.kO ≠ m := fun hk => hneO (Prod.ext hcO_eq hk)
        simp only [hcO, ↓reduceIte, List.map_cons, List.map_nil, shiftEv1]
        rw [hcO_eq, h_shift_time cr₁.kO cr₁.sO hkO_ne hsO0 hsO1]
      · simp [hcO]

  let pre₂ := pre₁.map shiftEv1
  let suf₂ := suf₁.map shiftEv1
  let spliced := pre₂ ++ ([e_early, e_late] ++ suf₂)

  have h_can₂_i_perm : (compCrossingEvents can₂ i.val).Perm spliced := by
    have hp1 : (compCrossingEvents can₂ i.val).Perm
        (((List.range crs₁.length).flatMap (fun r =>
          match crs₁[r]? with
          | none => []
          | some cr =>
              (if cr.cU == i.val then [((cr.kU : ℝ) + cr.sU, r, 0, 2)] else []) ++
              (if cr.cO == i.val then
                [((cr.kO : ℝ) + cr.sO, r,
                  if cr.isPos then 3 else 1,
                  if cr.isPos then 1 else 3)]
               else []))).map shiftEv1 ++ [ev_U, ev_O]) := by
      have hm : (compCrossingEvents can₂ i.val).Perm
          ((List.range can₂.length).flatMap (fun r =>
            match can₂[r]? with
            | none => []
            | some cr =>
                (if cr.cU == i.val then [((cr.kU : ℝ) + cr.sU, r, 0, 2)] else []) ++
                (if cr.cO == i.val then
                  [((cr.kO : ℝ) + cr.sO, r,
                    if cr.isPos then 3 else 1,
                    if cr.isPos then 1 else 3)]
                 else []))) :=
        List.mergeSort_perm _ polyEventLe
      rw [h_raw_can₂_i] at hm
      exact hm
    have hp2 :
        (((List.range crs₁.length).flatMap (fun r =>
          match crs₁[r]? with
          | none => []
          | some cr =>
              (if cr.cU == i.val then [((cr.kU : ℝ) + cr.sU, r, 0, 2)] else []) ++
              (if cr.cO == i.val then
                [((cr.kO : ℝ) + cr.sO, r,
                  if cr.isPos then 3 else 1,
                  if cr.isPos then 1 else 3)]
               else []))).map shiftEv1).Perm (pre₂ ++ suf₂) := by
      have h_ms :
          (((List.range crs₁.length).flatMap (fun r =>
            match crs₁[r]? with
            | none => []
            | some cr =>
                (if cr.cU == i.val then [((cr.kU : ℝ) + cr.sU, r, 0, 2)] else []) ++
                (if cr.cO == i.val then
                  [((cr.kO : ℝ) + cr.sO, r,
                    if cr.isPos then 3 else 1,
                    if cr.isPos then 1 else 3)]
                 else []))).map shiftEv1).Perm (evs₁.map shiftEv1) :=
        ((List.mergeSort_perm _ polyEventLe).symm).map shiftEv1
      have heq_evs₁ : evs₁.map shiftEv1 = pre₂ ++ suf₂ := by
        rw [h_evs₁_split, List.map_append]
      rw [heq_evs₁] at h_ms
      exact h_ms
    have hp_pair : [ev_U, ev_O].Perm [e_early, e_late] := by
      dsimp only [e_early, e_late]
      cases h_uf : uFirst
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact List.Perm.swap ev_O ev_U []
      · simp only [↓reduceIte]
        exact List.Perm.refl _
    have hp3 : ((pre₂ ++ suf₂) ++ [e_early, e_late]).Perm spliced := by
      dsimp only [spliced]
      rw [List.append_assoc]
      exact List.Perm.append_left pre₂ List.perm_append_comm
    exact hp1.trans ((hp2.append hp_pair).trans hp3)

  have htU_ne_tO : tU ≠ tO := by
    rcases hCrProps₂ cr_new hCrNew_mem with ⟨_, _, _, _, hsU0, hsU1, hsO0, hsO1, _, _⟩
    rcases lt_or_gt_of_ne hCrNew_kNe with hlt | hgt
    · have hle : ((cr_new.kU + 1 : ℕ) : ℝ) ≤ (cr_new.kO : ℝ) := by
        exact_mod_cast (show cr_new.kU + 1 ≤ cr_new.kO by omega)
      push_cast at hle
      dsimp [tU, tO]
      linarith
    · have hle : ((cr_new.kO + 1 : ℕ) : ℝ) ≤ (cr_new.kU : ℝ) := by
        exact_mod_cast (show cr_new.kO + 1 ≤ cr_new.kU by omega)
      push_cast at hle
      dsimp [tU, tO]
      linarith

  have h_early_late :
      e_early.1 = min tU tO ∧ e_late.1 = max tU tO ∧ e_early.1 < e_late.1 := by
    by_cases hlt : tU < tO
    · have hd : uFirst = true := decide_eq_true hlt
      simp only [e_early, e_late, hd, ↓reduceIte, ev_U, ev_O,
        min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
      exact ⟨trivial, trivial, hlt⟩
    · have hd : uFirst = false := decide_eq_false hlt
      have hgt : tO < tU := lt_of_le_of_ne (le_of_not_gt hlt) htU_ne_tO.symm
      simp only [e_early, e_late, hd, Bool.false_eq_true, ↓reduceIte, ev_U, ev_O,
        min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)]
      exact ⟨trivial, trivial, hgt⟩

  have h_evs₁_param : ∀ e ∈ evs₁,
      ∃ (kX : ℕ) (sX : ℝ),
        kX ≠ m ∧ 0 < sX ∧ sX < 1 ∧ e.1 = (kX : ℝ) + sX ∧
        (kX < m → e.1 < min tU tO) ∧
        (m < kX → max tU tO < ((kX + 1 : ℕ) : ℝ) + sX) := by
    intro e he
    have hmem := (List.mergeSort_perm _ polyEventLe).mem_iff.mp he
    simp only [List.mem_flatMap, List.mem_range] at hmem
    rcases hmem with ⟨r, hr, hr_ev⟩
    let cr₁ := crs₁[r]'hr
    have hcr₁_mem : cr₁ ∈ crs₁ := List.getElem_mem hr
    rcases hCrProps₁ cr₁ hcr₁_mem with ⟨_, _, _, _, hsU0, hsU1, hsO0, hsO1, _, _⟩
    obtain ⟨hneU, hneO, _, _⟩ := hExtFwd cr₁ hcr₁_mem (hOut₁ cr₁ hcr₁_mem)
    obtain ⟨hsepU, hsepO⟩ := hCrNew_sep cr₁ hcr₁_mem
    have hget₁ : crs₁[r]? = some cr₁ := List.getElem?_eq_getElem hr
    rw [hget₁] at hr_ev
    dsimp only at hr_ev
    rw [List.mem_append] at hr_ev
    rcases hr_ev with hU | hO
    · by_cases hcU : (cr₁.cU == i.val) = true
      · simp only [hcU, ↓reduceIte, List.mem_singleton] at hU
        have hcU_eq : cr₁.cU = i.val := beq_iff_eq.mp hcU
        have hkU_ne : cr₁.kU ≠ m := fun hk => hneU (Prod.ext hcU_eq hk)
        subst hU
        exact ⟨cr₁.kU, cr₁.sU, hkU_ne, hsU0, hsU1, rfl,
          (hsepU hcU_eq).1, (hsepU hcU_eq).2⟩
      · simp [hcU] at hU
    · by_cases hcO : (cr₁.cO == i.val) = true
      · simp only [hcO, ↓reduceIte, List.mem_singleton] at hO
        have hcO_eq : cr₁.cO = i.val := beq_iff_eq.mp hcO
        have hkO_ne : cr₁.kO ≠ m := fun hk => hneO (Prod.ext hcO_eq hk)
        subst hO
        exact ⟨cr₁.kO, cr₁.sO, hkO_ne, hsO0, hsO1, rfl,
          (hsepO hcO_eq).1, (hsepO hcO_eq).2⟩
      · simp [hcO] at hO

  have h_pre₁_shift : ∀ e ∈ pre₁,
      (shiftEv1 e).1 = e.1 ∧ (shiftEv1 e).1 < e_early.1 := by
    intro e he
    dsimp only [pre₁] at he
    rw [List.mem_filter] at he
    rcases he with ⟨he_mem, hdec⟩
    have hlt_m : e.1 < (m : ℝ) := of_decide_eq_true hdec
    have hnot_gt : ¬ ((m : ℝ) < e.1) := by linarith
    have hsh_eq : (shiftEv1 e).1 = e.1 := by
      dsimp only [shiftEv1]
      rw [if_neg (by simp [decide_eq_false hnot_gt])]
    obtain ⟨kX, sX, _, hs0, _, he1, h_lt_min, _⟩ := h_evs₁_param e he_mem
    have hk_lt : kX < m := by
      by_contra hge
      have hle_r : (m : ℝ) ≤ (kX : ℝ) := by exact_mod_cast (show m ≤ kX by omega)
      linarith
    refine ⟨hsh_eq, ?_⟩
    rw [hsh_eq, h_early_late.1]
    exact h_lt_min hk_lt

  have h_suf₁_shift : ∀ e ∈ suf₁,
      (shiftEv1 e).1 = e.1 + 1 ∧ e_late.1 < (shiftEv1 e).1 := by
    intro e he
    dsimp only [suf₁] at he
    rw [List.mem_filter] at he
    rcases he with ⟨he_mem, hdec⟩
    have hge_m : ¬ (e.1 < (m : ℝ)) := by
      intro hlt
      have hd : @decide (e.1 < (m : ℝ)) (Classical.propDecidable _) = true := decide_eq_true hlt
      rw [hd] at hdec
      exact Bool.false_ne_true hdec
    obtain ⟨kX, sX, hk_ne, hs0, hs1, he1, _, h_gt_max⟩ := h_evs₁_param e he_mem
    have hk_gt : m < kX := by
      by_contra hle
      have hlt_k : kX < m := by omega
      have hle_r : ((kX + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show kX + 1 ≤ m by omega)
      push_cast at hle_r
      exact hge_m (by linarith)
    have hgt_m : (m : ℝ) < e.1 := by
      have hlt_r : (m : ℝ) < (kX : ℝ) := by exact_mod_cast hk_gt
      linarith
    have hsh_eq : (shiftEv1 e).1 = e.1 + 1 := by
      dsimp only [shiftEv1]
      rw [if_pos (decide_eq_true hgt_m)]
    refine ⟨hsh_eq, ?_⟩
    rw [hsh_eq, h_early_late.2.1, he1]
    have h_cast : (kX : ℝ) + sX + 1 = ((kX + 1 : ℕ) : ℝ) + sX := by push_cast; ring
    rw [h_cast]
    exact h_gt_max hk_gt

  have h_spliced_pw : List.Pairwise (fun a b => a.1 < b.1) spliced := by
    have hpre_pw : List.Pairwise (fun a b => a.1 < b.1) pre₂ := by
      apply h_pw_map_on pre₁ shiftEv1 (h_evs₁_pw.filter _)
      intro a ha b hb hab
      rw [(h_pre₁_shift a ha).1, (h_pre₁_shift b hb).1]
      exact hab
    have hsuf_pw : List.Pairwise (fun a b => a.1 < b.1) suf₂ := by
      apply h_pw_map_on suf₁ shiftEv1 (h_evs₁_pw.filter _)
      intro a ha b hb hab
      rw [(h_suf₁_shift a ha).1, (h_suf₁_shift b hb).1]
      linarith
    have hmid_pw : List.Pairwise (fun a b => a.1 < b.1) [e_early, e_late] := by
      simp [h_early_late.2.2]
    have h_mid_suf : List.Pairwise (fun a b => a.1 < b.1) ([e_early, e_late] ++ suf₂) := by
      rw [List.pairwise_append]
      refine ⟨hmid_pw, hsuf_pw, ?_⟩
      intro a ha b hb
      rw [List.mem_map] at hb
      rcases hb with ⟨e, he, rfl⟩
      have he_gt := (h_suf₁_shift e he).2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact lt_trans h_early_late.2.2 he_gt
      · exact he_gt
    dsimp only [spliced]
    rw [List.pairwise_append]
    refine ⟨hpre_pw, h_mid_suf, ?_⟩
    intro a ha b hb
    rw [List.mem_map] at ha
    rcases ha with ⟨e, he, rfl⟩
    have he_lt := (h_pre₁_shift e he).2
    rw [List.mem_append] at hb
    rcases hb with hb_mid | hb_suf
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb_mid
      rcases hb_mid with rfl | rfl
      · exact he_lt
      · exact lt_trans he_lt h_early_late.2.2
    · rw [List.mem_map] at hb_suf
      rcases hb_suf with ⟨e', he', rfl⟩
      exact lt_trans (lt_trans he_lt h_early_late.2.2) (h_suf₁_shift e' he').2

  have hEv_i : compCrossingEvents can₂ i.val = spliced :=
    h_ms_eq_of_perm_pw can₂ i.val spliced h_can₂_i_perm h_spliced_pw

  
  
  
  have hHeader_pos : ∀ r < n,
      crossingIsPos (M_b.crossings.getD r (0, 0, 0, 0, true)) =
        crossingIsPos (L_s.crossings.getD r (0, 0, 0, 0, true)) := by
    intro r hr
    have hr_can₂ : r < can₂.length := by rw [hCan₂_len]; omega
    have hcan_r : can₂[r]'hr_can₂ = shiftCr (crs₁[r]'hr) := by
      dsimp only [can₂]
      rw [List.getElem_append_left (by simp [n, hr])]
      simp [shiftCr]
    rw [(hMb_cr_psc ⟨r, hr_can₂⟩).1, (hLs_cr_psc ⟨r, hr⟩).1, hcan_r]

  have hHeader_pos_new :
      crossingIsPos (M_b.crossings.getD n (0, 0, 0, 0, true)) = sPos := by
    have hn_can₂ : n < can₂.length := by rw [hCan₂_len]; omega
    have hcan_n : can₂[n]'hn_can₂ = cr_new := by
      dsimp only [can₂]
      rw [List.getElem_append_right (by simp [n])]
      simp [n]
    rw [(hMb_cr_psc ⟨n, hn_can₂⟩).1, hcan_n]

  have hHeader_cc : M_b.cornerColor.take (4 * n) = L_s.cornerColor := by
    have hLs_cc_len : L_s.cornerColor.length = 4 * n := by
      have h : L_s.cornerColor.length = 4 * L_s.crossings.length := hVal₁.2.1
      rw [hLs_cr_len] at h
      exact h
    have hMb_cc_eq : M_b.cornerColor =
        L_s.cornerColor ++ CrossingCornerBlock polys₂ cr_new := by
      change can₂.flatMap (CrossingCornerBlock polys₂) =
        crs₁.flatMap (CrossingCornerBlock polys₁) ++ CrossingCornerBlock polys₂ cr_new
      dsimp only [can₂]
      rw [List.flatMap_append, List.flatMap_map, List.flatMap_singleton]
      congr 1
      apply List.flatMap_congr
      intro cr₁ hcr₁
      exact (hExtFwd cr₁ hcr₁ (hOut₁ cr₁ hcr₁)).2.2.2
    rw [hMb_cc_eq, ← hLs_cc_len, List.take_left]

  have hHeader_psc : M_b.portSurfComp.take (4 * n) = L_s.portSurfComp := by
    have hlen_t : (M_b.portSurfComp.take (4 * n)).length = 4 * n := by
      rw [List.length_take, hMb_psc_len]
      omega
    apply List.ext_getElem (by rw [hlen_t, hLs_psc_len])
    intro p hp1 hp2
    have hp_lt : p < 4 * n := by rw [hlen_t] at hp1; exact hp1
    have hp_mb : p < M_b.portSurfComp.length := by rw [hMb_psc_len]; omega
    rw [List.getElem_take, ← h_getD M_b.portSurfComp p 0 hp_mb,
        ← h_getD L_s.portSurfComp p 0 hp2]
    let r := p / 4
    let j := p % 4
    have hr : r < n := by dsimp [r]; omega
    have hr_can₂ : r < can₂.length := by rw [hCan₂_len]; omega
    have hj : j < 4 := by dsimp [j]; omega
    have hp_eq : p = 4 * r + j := by dsimp [r, j]; omega
    have hcan_r : can₂[r]'hr_can₂ = shiftCr (crs₁[r]'hr) := by
      dsimp only [can₂]
      rw [List.getElem_append_left (by simp [n, hr])]
      simp [shiftCr]
    rw [hp_eq, (hMb_cr_psc ⟨r, hr_can₂⟩).2 j hj, (hLs_cr_psc ⟨r, hr⟩).2 j hj, hcan_r]

  
  
  
  by_cases hEmpty : evs₁ = []
  · 
    
    
    have hpre₁_nil : pre₁ = [] := by simp [pre₁, hEmpty]
    have hsuf₁_nil : suf₁ = [] := by simp [suf₁, hEmpty]
    have hEv_i_pair : compCrossingEvents can₂ i.val = [e_early, e_late] := by
      simpa [spliced, pre₂, suf₂, hpre₁_nil, hsuf₁_nil] using hEv_i

    let N_p := polys₁.length
    have hNp_split : N_p = (i.val + 1) + (N_p - 1 - i.val) := by have := i.isLt; omega
    let R_pre := List.range i.val
    let R_suf := List.map (fun d => (i.val + 1) + d) (List.range (N_p - 1 - i.val))
    have h_range_split : List.range N_p = (R_pre ++ [i.val]) ++ R_suf := by
      dsimp only [R_pre, R_suf]
      conv_lhs => rw [hNp_split]
      rw [List.range_add, List.range_succ]

    let fc₁ := (List.range polys₁.length).filter (fun c => (compCrossingEvents crs₁ c).isEmpty)
    let fc₂ := (List.range polys₂.length).filter (fun c => (compCrossingEvents can₂ c).isEmpty)
    let fc_pre := R_pre.filter (fun c => (compCrossingEvents crs₁ c).isEmpty)
    let fc_suf := R_suf.filter (fun c => (compCrossingEvents crs₁ c).isEmpty)

    have h_fc₁_eq : fc₁ = (fc_pre ++ [i.val]) ++ fc_suf := by
      dsimp only [fc₁]
      change (List.range N_p).filter _ = _
      rw [h_range_split, List.filter_append, List.filter_append]
      have hi_emp : (compCrossingEvents crs₁ i.val).isEmpty = true := by
        change evs₁.isEmpty = true
        simp [hEmpty]
      simp [fc_pre, fc_suf, hi_emp]

    have h_fc₂_eq : fc₂ = fc_pre ++ fc_suf := by
      dsimp only [fc₂]
      rw [← hlen_p]
      change (List.range N_p).filter _ = _
      rw [h_range_split, List.filter_append, List.filter_append]
      have h_pre_c : R_pre.filter (fun c => (compCrossingEvents can₂ c).isEmpty) = fc_pre := by
        apply List.filter_congr
        intro c hc
        dsimp only [R_pre] at hc
        rw [List.mem_range] at hc
        rw [hEv_other c (by omega)]
      have h_suf_c : R_suf.filter (fun c => (compCrossingEvents can₂ c).isEmpty) = fc_suf := by
        apply List.filter_congr
        intro c hc
        dsimp only [R_suf] at hc
        rw [List.mem_map] at hc
        rcases hc with ⟨d, _, rfl⟩
        rw [hEv_other ((i.val + 1) + d) (by omega)]
      have hi_nemp : (compCrossingEvents can₂ i.val).isEmpty = false := by
        rw [hEv_i_pair]; rfl
      simp [h_pre_c, h_suf_c, hi_nemp]

    let nf := L_s.numFree
    let u₀ := fc_pre.length
    have hnf_eq : nf = u₀ + 1 + fc_suf.length := by
      change fc₁.length = u₀ + 1 + fc_suf.length
      rw [h_fc₁_eq]
      simp [u₀]
      omega
    have hMb_nf_eq : M_b.numFree = u₀ + fc_suf.length := by
      change fc₂.length = u₀ + fc_suf.length
      rw [h_fc₂_eq]
      simp [u₀]
    have hnf_pos : 1 ≤ nf := by omega
    have hu₀_lt : u₀ < nf := by omega

    let π_free : Equiv.Perm (Fin nf) :=
      { toFun := fun k =>
          ⟨if k.val < u₀ then k.val else if k.val < nf - 1 then k.val + 1 else u₀,
           by have := k.isLt; split_ifs <;> omega⟩
        invFun := fun j =>
          ⟨if j.val < u₀ then j.val else if j.val = u₀ then nf - 1 else j.val - 1,
           by have := j.isLt; split_ifs <;> omega⟩
        left_inv := fun k => by
          ext; dsimp only; split_ifs <;> omega
        right_inv := fun j => by
          ext; dsimp only; split_ifs <;> omega }

    let M_s := permuteFreeAndSurfLink L_s π_free id
    have hPerm_Ms : DiagramPermEquiv L_s M_s := hPermFree L_s π_free hVal₁
    have hMs_cr : M_s.crossings = L_s.crossings := rfl
    have hMs_nf : M_s.numFree = nf := rfl
    have hMs_nsc : M_s.numSecondComps = L_s.numSecondComps := rfl
    have hMs_cc : M_s.cornerColor = L_s.cornerColor := rfl
    have hMs_psc : M_s.portSurfComp = L_s.portSurfComp := List.map_id _

    have h_fc_idx_lt : ∀ (k : ℕ) (hk : k < nf - 1),
        fc₁.getD (π_free ⟨k, by omega⟩).val 0 = fc₂.getD k 0 := by
      intro k hk
      have hπ_k : (π_free ⟨k, by omega⟩).val = if k < u₀ then k else k + 1 := by
        dsimp [π_free]
        rw [if_pos hk]
      by_cases hku : k < u₀
      · have hπ_eq : (π_free ⟨k, by omega⟩).val = k := by rw [hπ_k, if_pos hku]
        rw [hπ_eq, h_fc₁_eq, h_fc₂_eq,
            h_getD _ k 0 (by simp [u₀]; omega),
            h_getD _ k 0 (by simp [u₀]; omega),
            List.getElem_append_left (by simp [u₀]; omega),
            List.getElem_append_left hku,
            List.getElem_append_left hku]
      · have hπ_eq : (π_free ⟨k, by omega⟩).val = k + 1 := by rw [hπ_k, if_neg hku]
        have hks : k - u₀ < fc_suf.length := by omega
        rw [hπ_eq, h_fc₁_eq, h_fc₂_eq,
            h_getD _ (k + 1) 0 (by simp [u₀]; omega),
            h_getD _ k 0 (by simp [u₀]; omega),
            List.getElem_append_right (by simp [u₀]; omega),
            List.getElem_append_right (by dsimp [u₀] at hku; omega)]
        have hsub : k + 1 - (fc_pre ++ [i.val]).length = k - fc_pre.length := by
          simp [u₀]
        congr 1

    have h_fc_mem_lt : ∀ c ∈ fc₂, c < polys₁.length := by
      intro c hc
      dsimp only [fc₂] at hc
      rw [List.mem_filter, List.mem_range] at hc
      omega

    have hFreeRC_eq : M_b.freeRightColor = M_s.freeRightColor.take (M_s.numFree - 1) := by
      change fc₂.map (FreeEdge0RightGerm polys₂) =
        (List.ofFn (fun u : Fin nf =>
          L_s.freeRightColor.getD (π_free u).val false)).take (nf - 1)
      apply List.ext_getElem
      · rw [List.length_map, List.length_take, List.length_ofFn, h_fc₂_eq]
        simp [u₀]
        omega
      · intro k hk1 hk2
        have hk_lt : k < nf - 1 := by
          rw [List.length_take, List.length_ofFn] at hk2
          omega
        have hk_fc₂ : k < fc₂.length := by rw [h_fc₂_eq]; simp [u₀]; omega
        rw [List.getElem_take]
        simp only [List.getElem_map, List.getElem_ofFn]
        let idx₁ := (π_free ⟨k, by omega⟩).val
        have hidx₁_fc₁ : idx₁ < fc₁.length := (π_free ⟨k, by omega⟩).isLt
        have h_rhs : L_s.freeRightColor.getD idx₁ false =
            FreeEdge0RightGerm polys₁ (fc₁.getD idx₁ 0) := by
          change (fc₁.map (FreeEdge0RightGerm polys₁)).getD idx₁ false = _
          rw [h_getD _ idx₁ false (by rw [List.length_map]; exact hidx₁_fc₁),
              h_getD fc₁ idx₁ 0 hidx₁_fc₁, List.getElem_map]
        rw [h_rhs, h_fc_idx_lt k hk_lt, h_getD fc₂ k 0 hk_fc₂]
        exact hGermEq (fc₂[k]'hk_fc₂) (h_fc_mem_lt _ (List.getElem_mem hk_fc₂))

    have hFreeSC_eq : M_b.freeSurfComp = M_s.freeSurfComp.take (M_s.numFree - 1) := by
      change fc₂.map (fun c => scs.getD c 0) =
        (List.ofFn (fun u : Fin nf =>
          L_s.freeSurfComp.getD (π_free u).val 0)).take (nf - 1)
      apply List.ext_getElem
      · rw [List.length_map, List.length_take, List.length_ofFn, h_fc₂_eq]
        simp [u₀]
        omega
      · intro k hk1 hk2
        have hk_lt : k < nf - 1 := by
          rw [List.length_take, List.length_ofFn] at hk2
          omega
        have hk_fc₂ : k < fc₂.length := by rw [h_fc₂_eq]; simp [u₀]; omega
        rw [List.getElem_take]
        simp only [List.getElem_map, List.getElem_ofFn]
        let idx₁ := (π_free ⟨k, by omega⟩).val
        have hidx₁_fc₁ : idx₁ < fc₁.length := (π_free ⟨k, by omega⟩).isLt
        have h_rhs : L_s.freeSurfComp.getD idx₁ 0 =
            scs.getD (fc₁.getD idx₁ 0) 0 := by
          change (fc₁.map (fun c => scs.getD c 0)).getD idx₁ 0 = _
          rw [h_getD _ idx₁ 0 (by rw [List.length_map]; exact hidx₁_fc₁),
              h_getD fc₁ idx₁ 0 hidx₁_fc₁, List.getElem_map]
        rw [h_rhs, h_fc_idx_lt k hk_lt, h_getD fc₂ k 0 hk_fc₂]

    have hCurlSurf : M_b.portSurfComp.getD (4 * n) 0 =
        M_s.freeSurfComp.getD (M_s.numFree - 1) 0 := by
      have hn_can₂ : n < can₂.length := by rw [hCan₂_len]; omega
      have hcan_n : can₂[n]'hn_can₂ = cr_new := by
        dsimp only [can₂]
        rw [List.getElem_append_right (by simp [n])]
        simp [n]
      have h_lhs : M_b.portSurfComp.getD (4 * n) 0 = scs.getD i.val 0 := by
        have h := (hMb_cr_psc ⟨n, hn_can₂⟩).2 0 (by decide)
        simpa [hcan_n, hCrNew_cU] using h
      have hπ_last : (π_free ⟨nf - 1, by omega⟩).val = u₀ := by
        dsimp [π_free]
        split_ifs <;> omega
      have hu₀_fc₁ : u₀ < fc₁.length := hu₀_lt
      have hfc₁_u₀ : fc₁.getD u₀ 0 = i.val := by
        have hu₀_app : u₀ < ((fc_pre ++ [i.val]) ++ fc_suf).length := by
          dsimp [u₀]
          rw [List.length_append, List.length_append, List.length_singleton]
          omega
        have hu₀_pre : u₀ < (fc_pre ++ [i.val]).length := by
          dsimp [u₀]
          rw [List.length_append, List.length_singleton]
          omega
        rw [h_fc₁_eq, h_getD _ u₀ 0 hu₀_app,
            List.getElem_append_left hu₀_pre,
            List.getElem_append_right le_rfl]
        simp [u₀]
      have h_rhs : M_s.freeSurfComp.getD (nf - 1) 0 = scs.getD i.val 0 := by
        change (List.ofFn (fun u : Fin nf =>
            L_s.freeSurfComp.getD (π_free u).val 0)).getD (nf - 1) 0 = scs.getD i.val 0
        rw [h_getD _ (nf - 1) 0 (by rw [List.length_ofFn]; omega)]
        simp only [List.getElem_ofFn, hπ_last]
        have h_ls : L_s.freeSurfComp.getD u₀ 0 = scs.getD (fc₁.getD u₀ 0) 0 := by
          change (fc₁.map (fun c => scs.getD c 0)).getD u₀ 0 = _
          rw [h_getD _ u₀ 0 (by rw [List.length_map]; exact hu₀_fc₁),
              h_getD fc₁ u₀ 0 hu₀_fc₁, List.getElem_map]
        rw [h_ls, hfc₁_u₀]
      rw [h_lhs, hMs_nf, h_rhs]

    have hSig_ext_free : ∀ p < 4 * n,
        sigmaArcFlat M_b.crossings p = sigmaArcFlat L_s.crossings p := by
      have h_false : ∀ p < 4 * n, refPortIn L_s.crossings p = false →
          sigmaArcFlat M_b.crossings p = sigmaArcFlat L_s.crossings p := by
        intro p hp href
        obtain ⟨c, hc, idx, hp_eq⟩ := hLs_conv p hp href
        have hc_ne : c ≠ i.val := by
          intro hci
          subst hci
          have h0 : (compCrossingEvents crs₁ i.val).length = 0 := by
            change evs₁.length = 0
            simp [hEmpty]
          have hlt_z : idx.val < (compCrossingEvents crs₁ i.val).length := idx.isLt
          omega
        have h_fwd₁ := (hLs_fwd c hc idx).2.2.2.2.2.2
        have hc₂ : c < polys₂.length := hlen_p ▸ hc
        have hev_eq := hEv_other c hc_ne
        let idx₂ : Fin (compCrossingEvents can₂ c).length :=
          ⟨idx.val, by rw [hev_eq]; exact idx.isLt⟩
        have h_fwd₂ := (hMb_fwd c hc₂ idx₂).2.2.2.2.2.2
        dsimp only [idx₂] at h_fwd₂
        simp only [hev_eq] at h_fwd₂
        rw [hp_eq, h_fwd₂, h_fwd₁]
      intro p hp
      cases href : refPortIn L_s.crossings p
      · exact h_false p hp href
      · have h1le_n : 1 ≤ L_s.crossings.length := by rw [hLs_cr_len]; omega
        obtain ⟨_, hPK_Ls, _, _⟩ := hPortKit L_s hVal₁ h1le_n
        obtain ⟨_, hq_lt_Ls, _, hq_inv_Ls, hq_ref_Ls, _, _⟩ :=
          hPK_Ls p (by rw [hLs_cr_len]; exact hp)
        let q_port := sigmaArcFlat L_s.crossings p
        have hq_lt : q_port < 4 * n := by simpa [q_port, hLs_cr_len] using hq_lt_Ls
        have hq_ref : refPortIn L_s.crossings q_port = false := by
          simpa [q_port, href] using hq_ref_Ls
        have h_mb_q : sigmaArcFlat M_b.crossings q_port = p := by
          rw [h_false q_port hq_lt hq_ref]
          exact hq_inv_Ls
        have h1le_Mb : 1 ≤ M_b.crossings.length := by rw [hMb_cr_len]; omega
        obtain ⟨_, hPK_Mb, _, _⟩ := hPortKit M_b hVal_Mb h1le_Mb
        have hq_inv_Mb := (hPK_Mb q_port (by rw [hMb_cr_len]; omega)).2.2.2.1
        rw [h_mb_q] at hq_inv_Mb
        exact hq_inv_Mb

    have hSig_curl :
        sigmaArcFlat M_b.crossings (4 * n + 2) = (if sPos then 4 * n + 3 else 4 * n + 1) ∧
        sigmaArcFlat M_b.crossings (if sPos then 4 * n + 1 else 4 * n + 3) = 4 * n := by
      have hi₂ : i.val < polys₂.length := hlen_p ▸ i.isLt
      have hlen2 : (compCrossingEvents can₂ i.val).length = 2 := by rw [hEv_i_pair]; rfl
      have hf0 := (hMb_fwd i.val hi₂ ⟨0, by rw [hlen2]; decide⟩).2.2.2.2.2.2
      have hf1 := (hMb_fwd i.val hi₂ ⟨1, by rw [hlen2]; decide⟩).2.2.2.2.2.2
      have h_ev0 : (compCrossingEvents can₂ i.val)[0]'(by rw [hlen2]; decide) = e_early := by
        simp [hEv_i_pair]
      have h_ev1 : (compCrossingEvents can₂ i.val)[1]'(by rw [hlen2]; decide) = e_late := by
        simp [hEv_i_pair]
      have h_mod0 : (0 + 1) % (compCrossingEvents can₂ i.val).length = 1 := by rw [hlen2]
      have h_mod1 : (1 + 1) % (compCrossingEvents can₂ i.val).length = 0 := by rw [hlen2]
      dsimp only at hf0 hf1
      simp only [h_mod0, h_ev0, h_ev1] at hf0
      simp only [h_mod1, h_ev0, h_ev1] at hf1
      dsimp only [e_early, e_late, ev_U, ev_O] at hf0 hf1
      have h_if : 4 * n + (if sPos = true then 1 else 3) =
          (if sPos = true then 4 * n + 1 else 4 * n + 3) := by
        cases h_sp : sPos <;> simp [h_sp]
      have h_if2 : 4 * n + (if sPos = true then 3 else 1) =
          (if sPos = true then 4 * n + 3 else 4 * n + 1) := by
        cases h_sp : sPos <;> simp [h_sp]
      cases h_uf : uFirst
      · rw [h_uf] at hf0 hf1
        simp only [Bool.false_eq_true, ↓reduceIte] at hf0 hf1
        rw [h_if] at hf0
        rw [h_if2] at hf1
        exact ⟨hf1, hf0⟩
      · rw [h_uf] at hf0 hf1
        simp only [↓reduceIte] at hf0 hf1
        rw [h_if2] at hf0
        rw [h_if] at hf1
        exact ⟨hf0, hf1⟩

    refine ⟨M_s, M_b, sPos, hPerm_Ms, hPerm_Mb,
      by rw [hMs_cr, hLs_cr_len]; exact hMb_cr_len,
      by rw [hMs_nsc, hMb_nsc, hLs_nsc],
      by rw [hMs_cr, hLs_cr_len]; exact hHeader_pos,
      by rw [hMs_cr, hLs_cr_len]; exact hHeader_pos_new,
      by rw [hMs_cr, hLs_cr_len, hMs_cc]; exact hHeader_cc,
      by rw [hMs_cr, hLs_cr_len, hMs_psc]; exact hHeader_psc,
      Or.inl ⟨by rw [hMs_nf]; exact hnf_pos,
              by rw [hMs_nf, hMb_nf_eq, hnf_eq]; omega,
              hFreeRC_eq,
              hFreeSC_eq,
              by rw [hMs_cr, hLs_cr_len]; exact hCurlSurf,
              by rw [hMs_cr, hLs_cr_len]; exact hSig_ext_free,
              by rw [hMs_cr, hLs_cr_len]; exact hSig_curl.1,
              by rw [hMs_cr, hLs_cr_len]; exact hSig_curl.2⟩⟩

  · 
    
    
    let M := evs₁.length
    have hM_pos : 1 ≤ M := by
      cases h_ev : evs₁ with
      | nil => exact (hEmpty h_ev).elim
      | cons _ _ => dsimp [M]; rw [h_ev]; simp
    have h1le_n : 1 ≤ n := by
      have hr0 := (hLs_fwd i.val i.isLt ⟨0, hM_pos⟩).1
      omega

    let M_s := L_s
    have hPerm_Ms : DiagramPermEquiv L_s M_s := hPermRefl L_s hVal₁

    let fc₁ := (List.range polys₁.length).filter (fun c => (compCrossingEvents crs₁ c).isEmpty)
    let fc₂ := (List.range polys₂.length).filter (fun c => (compCrossingEvents can₂ c).isEmpty)
    have h_fc_eq : fc₂ = fc₁ := by
      dsimp only [fc₁, fc₂]
      rw [← hlen_p]
      apply List.filter_congr
      intro c _
      by_cases hci : c = i.val
      · subst hci
        have h1 : (compCrossingEvents crs₁ i.val).isEmpty = false := by
          change evs₁.isEmpty = false
          cases h_ev : evs₁ with
          | nil => exact (hEmpty h_ev).elim
          | cons _ _ => rfl
        have h2 : (compCrossingEvents can₂ i.val).isEmpty = false := by
          rw [hEv_i]
          dsimp only [spliced]
          cases h_p2 : pre₂ <;> simp [h_p2]
        rw [h1, h2]
      · rw [hEv_other c hci]

    have hMb_nf_eq : M_b.numFree = M_s.numFree := by
      change fc₂.length = fc₁.length
      rw [h_fc_eq]

    have hFreeRC_eq : M_b.freeRightColor = M_s.freeRightColor := by
      change fc₂.map (FreeEdge0RightGerm polys₂) = fc₁.map (FreeEdge0RightGerm polys₁)
      rw [h_fc_eq]
      apply List.map_congr_left
      intro c hc_mem
      dsimp only [fc₁] at hc_mem
      rw [List.mem_filter, List.mem_range] at hc_mem
      exact hGermEq c hc_mem.1

    have hFreeSC_eq : M_b.freeSurfComp = M_s.freeSurfComp := by
      change fc₂.map (fun c => scs.getD c 0) = fc₁.map (fun c => scs.getD c 0)
      rw [h_fc_eq]

    let K := pre₁.length
    have hM_split : M = K + suf₁.length := by
      dsimp only [M, K]
      conv_lhs => rw [h_evs₁_split]
      exact List.length_append
    have hK_le : K ≤ M := by omega
    have hpre₂_len : pre₂.length = K := List.length_map _
    have hsuf₂_len : suf₂.length = M - K := by
      dsimp only [suf₂]
      rw [List.length_map]
      omega

    let evs₂ := compCrossingEvents can₂ i.val
    have hevs₂_len : evs₂.length = M + 2 := by
      change (compCrossingEvents can₂ i.val).length = M + 2
      rw [hEv_i]
      dsimp only [spliced]
      simp only [List.length_append, List.length_cons, List.length_nil, hpre₂_len, hsuf₂_len]
      omega

    have h_ev2_pre : ∀ a (ha : a < K),
        (evs₂[a]'(by rw [hevs₂_len]; omega)).2 = (evs₁[a]'(by omega)).2 := by
      intro a ha
      have ha1 : a < evs₁.length := by change a < M; omega
      have ha2 : a < evs₂.length := by rw [hevs₂_len]; omega
      have h1 : evs₁[a]'ha1 = pre₁[a]'ha := by
        rw [← h_getD evs₁ a (0, 0, 0, 0) ha1, h_evs₁_split,
            h_getD _ a (0, 0, 0, 0) (by rw [List.length_append]; dsimp [K] at ha; omega),
            List.getElem_append_left ha]
      have h2 : evs₂[a]'ha2 = shiftEv1 (pre₁[a]'ha) := by
        rw [← h_getD evs₂ a (0, 0, 0, 0) ha2]
        change (compCrossingEvents can₂ i.val).getD a (0, 0, 0, 0) = _
        rw [hEv_i]
        dsimp only [spliced]
        rw [h_getD _ a (0, 0, 0, 0) (by simp [hpre₂_len, hsuf₂_len]; omega),
            List.getElem_append_left (by rw [hpre₂_len]; exact ha)]
        simp [pre₂]
      rw [h1, h2]

    have h_ev2_K : evs₂[K]'(by rw [hevs₂_len]; omega) = e_early := by
      have hK2 : K < evs₂.length := by rw [hevs₂_len]; omega
      rw [← h_getD evs₂ K (0, 0, 0, 0) hK2]
      change (compCrossingEvents can₂ i.val).getD K (0, 0, 0, 0) = e_early
      rw [hEv_i]
      dsimp only [spliced]
      rw [h_getD _ K (0, 0, 0, 0) (by simp [hpre₂_len, hsuf₂_len]),
          List.getElem_append_right (by rw [hpre₂_len])]
      simp [hpre₂_len]

    have h_ev2_K1 : evs₂[K + 1]'(by rw [hevs₂_len]; omega) = e_late := by
      have hK2 : K + 1 < evs₂.length := by rw [hevs₂_len]; omega
      rw [← h_getD evs₂ (K + 1) (0, 0, 0, 0) hK2]
      change (compCrossingEvents can₂ i.val).getD (K + 1) (0, 0, 0, 0) = e_late
      rw [hEv_i]
      dsimp only [spliced]
      rw [h_getD _ (K + 1) (0, 0, 0, 0) (by simp [hpre₂_len, hsuf₂_len]),
          List.getElem_append_right (by rw [hpre₂_len]; omega)]
      have hs : K + 1 - pre₂.length = 1 := by rw [hpre₂_len]; omega
      simp [hs]

    have h_ev2_suf : ∀ b (hb : K + b < M),
        (evs₂[K + 2 + b]'(by rw [hevs₂_len]; omega)).2 = (evs₁[K + b]'hb).2 := by
      intro b hb
      have hbs : b < suf₁.length := by omega
      have hb1 : K + b < evs₁.length := hb
      have hb2 : K + 2 + b < evs₂.length := by rw [hevs₂_len]; omega
      have h1 : evs₁[K + b]'hb = suf₁[b]'hbs := by
        rw [← h_getD evs₁ (K + b) (0, 0, 0, 0) hb1, h_evs₁_split,
            h_getD _ (K + b) (0, 0, 0, 0) (by rw [List.length_append]; dsimp [K]; omega),
            List.getElem_append_right (by dsimp [K]; omega)]
        have hs : K + b - pre₁.length = b := by dsimp [K]; omega
        congr 1
      have h2 : evs₂[K + 2 + b]'hb2 = shiftEv1 (suf₁[b]'hbs) := by
        rw [← h_getD evs₂ (K + 2 + b) (0, 0, 0, 0) hb2]
        change (compCrossingEvents can₂ i.val).getD (K + 2 + b) (0, 0, 0, 0) = _
        rw [hEv_i]
        dsimp only [spliced]
        rw [h_getD _ (K + 2 + b) (0, 0, 0, 0) (by simp [hpre₂_len, hsuf₂_len]; omega),
            List.getElem_append_right (by rw [hpre₂_len]; omega)]
        have hs1 : K + 2 + b - pre₂.length = 2 + b := by rw [hpre₂_len]; omega
        have h_mid : ([e_early, e_late] ++ suf₂)[K + 2 + b - pre₂.length]'(by
            simp [hpre₂_len, hsuf₂_len]; omega) = suf₂[b]'(by rw [hsuf₂_len]; omega) := by
          rw [List.getElem_append_right (by simp [hs1])]
          have hs2 : K + 2 + b - pre₂.length - [e_early, e_late].length = b := by
            simp [hpre₂_len]; omega
          congr 1
        rw [h_mid]
        simp [suf₂]
      rw [h1, h2]

    let idx_out := (K + M - 1) % M
    let idx_in := (idx_out + 1) % M
    have hidx_out_lt : idx_out < M := Nat.mod_lt _ (by omega)
    have hidx_in_lt : idx_in < M := Nat.mod_lt _ (by omega)

    let pOut := 4 * (evs₁[idx_out]'hidx_out_lt).2.1 + (evs₁[idx_out]'hidx_out_lt).2.2.2
    obtain ⟨hr_pOut, hj_pOut, _, _, href_pOut, href_pIn_raw, hsig_pOut⟩ :=
      hLs_fwd i.val i.isLt ⟨idx_out, hidx_out_lt⟩
    change (evs₁[idx_out]'hidx_out_lt).2.1 < n at hr_pOut
    change (evs₁[idx_out]'hidx_out_lt).2.2.2 < 4 at hj_pOut
    change refPortIn L_s.crossings pOut = false at href_pOut
    have hpOut_lt : pOut < 4 * n := by dsimp only [pOut]; omega
    let pIn := sigmaArcFlat L_s.crossings pOut
    have hpIn_eq : pIn = 4 * (evs₁[idx_in]'hidx_in_lt).2.1 + (evs₁[idx_in]'hidx_in_lt).2.2.1 :=
      hsig_pOut
    have href_pIn : refPortIn L_s.crossings pIn = true := by
      rw [hpIn_eq]; exact href_pIn_raw

    let pU_in := 4 * n
    let pU_out := 4 * n + 2
    let pO_in := if sPos then 4 * n + 3 else 4 * n + 1
    let pO_out := if sPos then 4 * n + 1 else 4 * n + 3
    let e1_in := if uFirst then pU_in else pO_in
    let e1_out := if uFirst then pU_out else pO_out
    let e2_in := if uFirst then pO_in else pU_in
    let e2_out := if uFirst then pO_out else pU_out

    have he1_ports : 4 * e_early.2.1 + e_early.2.2.1 = e1_in ∧
        4 * e_early.2.1 + e_early.2.2.2 = e1_out := by
      dsimp only [e_early, ev_U, ev_O, e1_in, e1_out, pU_in, pU_out, pO_in, pO_out]
      cases h_uf : uFirst <;> cases h_sp : sPos <;> simp [h_uf, h_sp]

    have he2_ports : 4 * e_late.2.1 + e_late.2.2.1 = e2_in ∧
        4 * e_late.2.1 + e_late.2.2.2 = e2_out := by
      dsimp only [e_late, ev_U, ev_O, e2_in, e2_out, pU_in, pU_out, pO_in, pO_out]
      cases h_uf : uFirst <;> cases h_sp : sPos <;> simp [h_uf, h_sp]

    have hi₂ : i.val < polys₂.length := hlen_p ▸ i.isLt

    
    have hTrans1 : sigmaArcFlat M_b.crossings pOut = e1_in := by
      rcases Nat.eq_zero_or_pos K with hK0 | hKpos
      · have h_io : idx_out = M - 1 := by
          dsimp [idx_out]
          rw [hK0, Nat.zero_add]
          exact Nat.mod_eq_of_lt (by omega)
        have h_idx2_lt : M + 1 < evs₂.length := by rw [hevs₂_len]; omega
        have h_fwd := (hMb_fwd i.val hi₂ ⟨M + 1, h_idx2_lt⟩).2.2.2.2.2.2
        have h_nxt : (M + 1 + 1) % evs₂.length = K := by
          rw [hevs₂_len, hK0]
          exact Nat.mod_self (M + 2)
        have h_src : (evs₂[M + 1]'h_idx2_lt).2 = (evs₁[idx_out]'hidx_out_lt).2 := by
          have h_idx_eq : M + 1 = K + 2 + (M - 1) := by omega
          have h_suf := h_ev2_suf (M - 1) (by omega)
          have h_evs1_eq : K + (M - 1) = idx_out := by omega
          simpa [h_idx_eq, h_evs1_eq] using h_suf
        dsimp only at h_fwd
        simp only [evs₂] at h_src h_ev2_K h_nxt ⊢
        have h_in_eq : (compCrossingEvents can₂ i.val)[(M + 1 + 1) % (compCrossingEvents can₂ i.val).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt h_idx2_lt)) = e_early := by
          conv_lhs => simp only [h_nxt]
          exact h_ev2_K
        rw [h_in_eq, he1_ports.1] at h_fwd
        have h_out_eq : 4 * ((compCrossingEvents can₂ i.val)[M + 1]'h_idx2_lt).2.1 +
            ((compCrossingEvents can₂ i.val)[M + 1]'h_idx2_lt).2.2.2 = pOut := by
          dsimp only [pOut]
          rw [h_src]
        rw [← h_out_eq]
        exact h_fwd
      · have h_io : idx_out = K - 1 := by
          dsimp [idx_out]
          have hsum : K + M - 1 = (K - 1) + M := by omega
          rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h_idx2_lt : K - 1 < evs₂.length := by rw [hevs₂_len]; omega
        have h_fwd := (hMb_fwd i.val hi₂ ⟨K - 1, h_idx2_lt⟩).2.2.2.2.2.2
        have h_nxt : (K - 1 + 1) % evs₂.length = K := by
          rw [hevs₂_len, show K - 1 + 1 = K by omega]
          exact Nat.mod_eq_of_lt (by omega)
        have h_src : (evs₂[K - 1]'h_idx2_lt).2 = (evs₁[idx_out]'hidx_out_lt).2 := by
          have hp := h_ev2_pre (K - 1) (by omega)
          simpa [h_io] using hp
        dsimp only at h_fwd
        have h_in_eq : (compCrossingEvents can₂ i.val)[(K - 1 + 1) % (compCrossingEvents can₂ i.val).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt h_idx2_lt)) = e_early := by
          change evs₂[(K - 1 + 1) % evs₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt h_idx2_lt)) = e_early
          simp only [h_nxt]
          exact h_ev2_K
        have h_out_eq : 4 * ((compCrossingEvents can₂ i.val)[K - 1]'h_idx2_lt).2.1 +
            ((compCrossingEvents can₂ i.val)[K - 1]'h_idx2_lt).2.2.2 = pOut := by
          change 4 * (evs₂[K - 1]'h_idx2_lt).2.1 + (evs₂[K - 1]'h_idx2_lt).2.2.2 = pOut
          dsimp only [pOut]
          rw [h_src]
        rw [h_out_eq, h_in_eq, he1_ports.1] at h_fwd
        exact h_fwd

    
    have hTrans2 : sigmaArcFlat M_b.crossings e1_out = e2_in := by
      have h_idx2_lt : K < evs₂.length := by rw [hevs₂_len]; omega
      have h_fwd := (hMb_fwd i.val hi₂ ⟨K, h_idx2_lt⟩).2.2.2.2.2.2
      have h_nxt : (K + 1) % evs₂.length = K + 1 := by
        rw [hevs₂_len]
        exact Nat.mod_eq_of_lt (by omega)
      dsimp only at h_fwd
      have h_in_eq : (compCrossingEvents can₂ i.val)[(K + 1) % (compCrossingEvents can₂ i.val).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt h_idx2_lt)) = e_late := by
        change evs₂[(K + 1) % evs₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt h_idx2_lt)) = e_late
        simp only [h_nxt]
        exact h_ev2_K1
      have h_out_eq : (compCrossingEvents can₂ i.val)[K]'h_idx2_lt = e_early := h_ev2_K
      rw [h_out_eq, h_in_eq, he1_ports.2, he2_ports.1] at h_fwd
      exact h_fwd

    
    have hTrans3 : sigmaArcFlat M_b.crossings e2_out = pIn := by
      have h_idx2_lt : K + 1 < evs₂.length := by rw [hevs₂_len]; omega
      have h_fwd := (hMb_fwd i.val hi₂ ⟨K + 1, h_idx2_lt⟩).2.2.2.2.2.2
      dsimp only at h_fwd
      have h_out_eq : (compCrossingEvents can₂ i.val)[K + 1]'h_idx2_lt = e_late := h_ev2_K1
      have h_ii_mod : idx_in = K % M := by
        rcases Nat.eq_zero_or_pos K with hK0 | hKpos
        · have h_io : idx_out = M - 1 := by
            dsimp only [idx_out]
            rw [hK0, Nat.zero_add]
            exact Nat.mod_eq_of_lt (by omega)
          dsimp only [idx_in]
          rw [h_io, hK0, show M - 1 + 1 = M by omega, Nat.mod_self, Nat.zero_mod]
        · have h_io : idx_out = K - 1 := by
            dsimp only [idx_out]
            have hsum : K + M - 1 = (K - 1) + M := by omega
            rw [hsum, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by omega)
          dsimp only [idx_in]
          rw [h_io, show K - 1 + 1 = K by omega]
      rcases eq_or_lt_of_le hK_le with hKM | hK_lt
      · have h_ii0 : idx_in = 0 := by rw [h_ii_mod, hKM, Nat.mod_self]
        have h_nxt : (K + 1 + 1) % evs₂.length = 0 := by
          rw [hevs₂_len, hKM, show M + 1 + 1 = M + 2 by omega, Nat.mod_self]
        have h_dst : (evs₂[0]'(by rw [hevs₂_len]; omega)).2 = (evs₁[idx_in]'hidx_in_lt).2 := by
          have hp := h_ev2_pre 0 (by omega)
          simpa [h_ii0] using hp
        have h_in_eq : 4 * ((compCrossingEvents can₂ i.val)[(K + 1 + 1) % (compCrossingEvents can₂ i.val).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt h_idx2_lt))).2.1 +
            ((compCrossingEvents can₂ i.val)[(K + 1 + 1) % (compCrossingEvents can₂ i.val).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt h_idx2_lt))).2.2.1 = pIn := by
          change 4 * (evs₂[(K + 1 + 1) % evs₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt h_idx2_lt))).2.1 +
            (evs₂[(K + 1 + 1) % evs₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt h_idx2_lt))).2.2.1 = pIn
          simp only [h_nxt]
          rw [hpIn_eq, h_dst]
        rw [h_out_eq, he2_ports.2, h_in_eq] at h_fwd
        exact h_fwd
      · have h_iiK : idx_in = K := by rw [h_ii_mod, Nat.mod_eq_of_lt hK_lt]
        have h_nxt : (K + 1 + 1) % evs₂.length = K + 2 := by
          rw [hevs₂_len, show K + 1 + 1 = K + 2 by omega]
          exact Nat.mod_eq_of_lt (by omega)
        have h_dst : (evs₂[K + 2]'(by rw [hevs₂_len]; omega)).2 = (evs₁[idx_in]'hidx_in_lt).2 := by
          have hs := h_ev2_suf 0 (by omega)
          simpa [h_iiK] using hs
        have h_in_eq : 4 * ((compCrossingEvents can₂ i.val)[(K + 1 + 1) % (compCrossingEvents can₂ i.val).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt h_idx2_lt))).2.1 +
            ((compCrossingEvents can₂ i.val)[(K + 1 + 1) % (compCrossingEvents can₂ i.val).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt h_idx2_lt))).2.2.1 = pIn := by
          change 4 * (evs₂[(K + 1 + 1) % evs₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt h_idx2_lt))).2.1 +
            (evs₂[(K + 1 + 1) % evs₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt h_idx2_lt))).2.2.1 = pIn
          simp only [h_nxt]
          rw [hpIn_eq, h_dst]
        rw [h_out_eq, he2_ports.2, h_in_eq] at h_fwd
        exact h_fwd

    
    have hSig_ext_act : ∀ p < 4 * n, p ≠ pOut → p ≠ pIn →
        sigmaArcFlat M_b.crossings p = sigmaArcFlat L_s.crossings p := by
      have h_false : ∀ p < 4 * n, p ≠ pOut → refPortIn L_s.crossings p = false →
          sigmaArcFlat M_b.crossings p = sigmaArcFlat L_s.crossings p := by
        intro p hp hp_ne_out href
        obtain ⟨c, hc, idx, hp_eq⟩ := hLs_conv p hp href
        have h_fwd₁ := (hLs_fwd c hc idx).2.2.2.2.2.2
        by_cases hci : c = i.val
        · subst hci
          have hidx_M : idx.val < M := idx.isLt
          have hidx_ne : idx.val ≠ idx_out := by
            intro heq
            apply hp_ne_out
            dsimp only [pOut]
            rw [hp_eq]
            have hfin : (⟨idx.val, idx.isLt⟩ : Fin evs₁.length) = ⟨idx_out, hidx_out_lt⟩ :=
              Fin.ext heq
            have h_el : evs₁[idx.val]'idx.isLt = evs₁[idx_out]'hidx_out_lt :=
              congrArg (fun k : Fin evs₁.length => evs₁[k.val]'k.isLt) hfin
            change 4 * (evs₁[idx.val]'idx.isLt).2.1 + (evs₁[idx.val]'idx.isLt).2.2.2 =
              4 * (evs₁[idx_out]'hidx_out_lt).2.1 + (evs₁[idx_out]'hidx_out_lt).2.2.2
            rw [h_el]
          have h_io_cases : (K = 0 ∧ idx_out = M - 1) ∨ (1 ≤ K ∧ idx_out = K - 1) := by
            rcases Nat.eq_zero_or_pos K with hK0 | hKpos
            · left
              refine ⟨hK0, ?_⟩
              dsimp [idx_out]; rw [hK0, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
            · right
              refine ⟨hKpos, ?_⟩
              dsimp [idx_out]
              have hsum : K + M - 1 = (K - 1) + M := by omega
              rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have h_tri : (idx.val + 1 < K) ∨
              (K ≤ idx.val ∧ idx.val + 1 < M) ∨
              (1 ≤ K ∧ K < M ∧ idx.val = M - 1) := by
            rcases h_io_cases with ⟨hK0, hio⟩ | ⟨hKpos, hio⟩ <;> omega
          have h_ex_idx2 : ∃ idx2 : Fin evs₂.length,
              (evs₂[idx2.val]'idx2.isLt).2 = (evs₁[idx.val]'hidx_M).2 ∧
              (evs₂[(idx2.val + 1) % evs₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx2.isLt))).2 =
                (evs₁[(idx.val + 1) % M]'(Nat.mod_lt _ hM_pos)).2 := by
            rcases h_tri with h_sub1 | ⟨hK_le_idx, h_idx1_lt⟩ | ⟨hKpos, hK_lt_M, h_idx_last⟩
            · have h_lt2 : idx.val < evs₂.length := by rw [hevs₂_len]; omega
              refine ⟨⟨idx.val, h_lt2⟩, h_ev2_pre idx.val (by omega), ?_⟩
              have hn1 : (idx.val + 1) % M = idx.val + 1 := Nat.mod_eq_of_lt (by omega)
              have hn2 : (idx.val + 1) % evs₂.length = idx.val + 1 := by
                rw [hevs₂_len]; exact Nat.mod_eq_of_lt (by omega)
              simp only [hn1, hn2]
              exact h_ev2_pre (idx.val + 1) h_sub1
            · let idx2_v := K + 2 + (idx.val - K)
              have h_lt2 : idx2_v < evs₂.length := by rw [hevs₂_len]; dsimp [idx2_v]; omega
              refine ⟨⟨idx2_v, h_lt2⟩, ?_, ?_⟩
              · have hs := h_ev2_suf (idx.val - K) (by omega)
                have he1 : K + (idx.val - K) = idx.val := by omega
                simpa [idx2_v, he1] using hs
              · have hn1 : (idx.val + 1) % M = idx.val + 1 := Nat.mod_eq_of_lt h_idx1_lt
                have hn2 : (idx2_v + 1) % evs₂.length = K + 2 + (idx.val + 1 - K) := by
                  rw [hevs₂_len]
                  have heq_v : idx2_v + 1 = K + 2 + (idx.val + 1 - K) := by dsimp [idx2_v]; omega
                  rw [heq_v]
                  exact Nat.mod_eq_of_lt (by omega)
                simp only [hn1, hn2]
                have hs := h_ev2_suf (idx.val + 1 - K) (by omega)
                have he1 : K + (idx.val + 1 - K) = idx.val + 1 := by omega
                simpa [he1] using hs
            · have h_lt2 : M + 1 < evs₂.length := by rw [hevs₂_len]; omega
              refine ⟨⟨M + 1, h_lt2⟩, ?_, ?_⟩
              · have hs := h_ev2_suf (M - 1 - K) (by omega)
                have he2 : K + 2 + (M - 1 - K) = M + 1 := by omega
                have he1 : K + (M - 1 - K) = idx.val := by omega
                simpa [he2, he1] using hs
              · have hn1 : (idx.val + 1) % M = 0 := by
                  rw [h_idx_last, show M - 1 + 1 = M by omega, Nat.mod_self]
                have hn2 : (M + 1 + 1) % evs₂.length = 0 := by
                  rw [hevs₂_len, show M + 1 + 1 = M + 2 by omega, Nat.mod_self]
                simp only [hn1, hn2]
                exact h_ev2_pre 0 hKpos
          rcases h_ex_idx2 with ⟨idx2, h_out_snd, h_in_snd⟩
          have h_fwd₂ := (hMb_fwd i.val hi₂ idx2).2.2.2.2.2.2
          have hp_eq₂ : 4 * ((compCrossingEvents can₂ i.val)[idx2.val]'idx2.isLt).2.1 +
              ((compCrossingEvents can₂ i.val)[idx2.val]'idx2.isLt).2.2.2 = p := by
            change 4 * (evs₂[idx2.val]'idx2.isLt).2.1 + (evs₂[idx2.val]'idx2.isLt).2.2.2 = p
            rw [hp_eq, h_out_snd]
          have h_in_eq₂ :
              4 * ((compCrossingEvents can₂ i.val)[(idx2.val + 1) % (compCrossingEvents can₂ i.val).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx2.isLt))).2.1 +
                ((compCrossingEvents can₂ i.val)[(idx2.val + 1) % (compCrossingEvents can₂ i.val).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx2.isLt))).2.2.1 =
              4 * ((compCrossingEvents crs₁ i.val)[(idx.val + 1) % (compCrossingEvents crs₁ i.val).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt))).2.1 +
                ((compCrossingEvents crs₁ i.val)[(idx.val + 1) % (compCrossingEvents crs₁ i.val).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt))).2.2.1 := by
            change 4 * (evs₂[(idx2.val + 1) % evs₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx2.isLt))).2.1 +
              (evs₂[(idx2.val + 1) % evs₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx2.isLt))).2.2.1 =
              4 * (evs₁[(idx.val + 1) % M]'(Nat.mod_lt _ hM_pos)).2.1 +
              (evs₁[(idx.val + 1) % M]'(Nat.mod_lt _ hM_pos)).2.2.1
            rw [h_in_snd]
          rw [hp_eq₂, h_in_eq₂] at h_fwd₂
          rw [h_fwd₂, hp_eq, h_fwd₁]
        · have hc₂ : c < polys₂.length := hlen_p ▸ hc
          have hev_eq := hEv_other c hci
          let idx₂ : Fin (compCrossingEvents can₂ c).length :=
            ⟨idx.val, by rw [hev_eq]; exact idx.isLt⟩
          have h_fwd₂ := (hMb_fwd c hc₂ idx₂).2.2.2.2.2.2
          dsimp only [idx₂] at h_fwd₂
          simp only [hev_eq] at h_fwd₂
          rw [hp_eq, h_fwd₂, h_fwd₁]
      intro p hp hp_ne_out hp_ne_in
      cases href : refPortIn L_s.crossings p
      · exact h_false p hp hp_ne_out href
      · have h1le_Ls : 1 ≤ L_s.crossings.length := by rw [hLs_cr_len]; exact h1le_n
        obtain ⟨_, hPK_Ls, _, _⟩ := hPortKit L_s hVal₁ h1le_Ls
        obtain ⟨_, hq_lt_Ls, _, hq_inv_Ls, hq_ref_Ls, _, _⟩ :=
          hPK_Ls p (by rw [hLs_cr_len]; exact hp)
        let q_port := sigmaArcFlat L_s.crossings p
        have hq_lt : q_port < 4 * n := by simpa [q_port, hLs_cr_len] using hq_lt_Ls
        have hq_ref : refPortIn L_s.crossings q_port = false := by
          simpa [q_port, href] using hq_ref_Ls
        have hq_ne_out : q_port ≠ pOut := by
          intro hq_eq
          apply hp_ne_in
          have h := congrArg (sigmaArcFlat L_s.crossings) hq_eq
          dsimp only [q_port, pIn] at h ⊢
          rw [hq_inv_Ls] at h
          exact h
        have h_mb_q : sigmaArcFlat M_b.crossings q_port = p := by
          rw [h_false q_port hq_lt hq_ne_out hq_ref]
          exact hq_inv_Ls
        have h1le_Mb : 1 ≤ M_b.crossings.length := by rw [hMb_cr_len]; omega
        obtain ⟨_, hPK_Mb, _, _⟩ := hPortKit M_b hVal_Mb h1le_Mb
        have hq_inv_Mb := (hPK_Mb q_port (by rw [hMb_cr_len]; omega)).2.2.2.1
        rw [h_mb_q] at hq_inv_Mb
        exact hq_inv_Mb

    refine ⟨M_s, M_b, sPos, hPerm_Ms, hPerm_Mb,
      by dsimp only [M_s]; rw [hLs_cr_len]; exact hMb_cr_len,
      by dsimp only [M_s]; rw [hMb_nsc, hLs_nsc],
      by dsimp only [M_s]; rw [hLs_cr_len]; exact hHeader_pos,
      by dsimp only [M_s]; rw [hLs_cr_len]; exact hHeader_pos_new,
      by dsimp only [M_s]; rw [hLs_cr_len]; exact hHeader_cc,
      by dsimp only [M_s]; rw [hLs_cr_len]; exact hHeader_psc,
      Or.inr ⟨by dsimp only [M_s]; rw [hLs_cr_len]; exact h1le_n,
              hMb_nf_eq,
              hFreeRC_eq,
              hFreeSC_eq,
              pOut, uFirst,
              by dsimp only [M_s]; rw [hLs_cr_len]; exact hpOut_lt,
              href_pOut,
              ?_, ?_, ?_, ?_⟩⟩
    · dsimp only [M_s]
      rw [hLs_cr_len]
      exact hSig_ext_act
    · dsimp only [M_s]
      simp only [hLs_cr_len]
      exact hTrans1
    · dsimp only [M_s]
      simp only [hLs_cr_len]
      exact hTrans2
    · dsimp only [M_s]
      simp only [hLs_cr_len]
      exact hTrans3


theorem r1_tri_to_discrete_insert (polys₁ polys₂ : List (List R3)) (scs : List ℕ) (q : ℕ)
    (i : Fin polys₁.length) (L₁ : List R3) (A B C : R3) (L₂ : List R3)
    (hKit : CurlStabilizesValidSpec)
    (hCom : CommonTriRegular polys₁ polys₂ i L₁ A B C L₂)
    (hSync : TriCommonSync polys₁ polys₂ scs q i L₁ A B C L₂)
    (hSurf : IsValidSurfLabeling polys₁ scs q)
    (hVal₁ : IsValidCheckerboardLink (extractCheckerboardLink polys₁ scs q))
    (hVal₂ : IsValidCheckerboardLink (extractCheckerboardLink polys₂ scs q))
    (hGeom :
      let T2D := triHull2D (projXY A, projXY B, projXY C)
      (∀ c k, IsNonIncBgEdgeIdx polys₁ i L₁.length c k →
        Disjoint (polyEdgeSeg2D polys₁ c k) T2D) ∧
      ((polyEdgeSeg2D polys₁ i.val (L₁.length + 1) ∩ T2D = {projXY C} ∧
        projXY ((polys₁[i.val]'i.isLt).getD (L₁.length - 1) 0) ∉ T2D ∧
        (polyEdgeSeg2D polys₁ i.val (L₁.length - 1) ∩ openSegment ℝ (projXY B) (projXY C)).Nonempty) ∨
       (polyEdgeSeg2D polys₁ i.val (L₁.length - 1) ∩ T2D = {projXY A} ∧
        projXY ((polys₁[i.val]'i.isLt).getD
          ((L₁.length + 2) % (polys₁[i.val]'i.isLt).length) 0) ∉ T2D ∧
        (polyEdgeSeg2D polys₁ i.val (L₁.length + 1) ∩ openSegment ℝ (projXY A) (projXY B)).Nonempty))) :
    IsDiscreteR1Insert
      (extractCheckerboardLink polys₁ scs q)
      (extractCheckerboardLink polys₂ scs q) :=
by
  rcases hGeom with ⟨hBgDisj, hPrevTwist | hNextTwist⟩
  · exact r1_twist_spec_to_discrete_insert polys₁ polys₂ scs q i L₁ A B C L₂
      hKit hSync hSurf hVal₁ hVal₂
      (r1_subbranch_prev_to_twist_spec polys₁ polys₂ scs q i L₁ A B C L₂
        hCom hSync hBgDisj hPrevTwist)
  · exact r1_twist_spec_to_discrete_insert polys₁ polys₂ scs q i L₁ A B C L₂
      hKit hSync hSurf hVal₁ hVal₂
      (r1_subbranch_next_to_twist_spec polys₁ polys₂ scs q i L₁ A B C L₂
        hCom hSync hBgDisj hNextTwist)

