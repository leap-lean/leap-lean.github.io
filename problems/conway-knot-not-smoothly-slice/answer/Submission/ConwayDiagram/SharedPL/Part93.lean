import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part07

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem trapezoid_two_bridge_collar_engine : PAOpenAndSubPartitionProp →
    WindingEngineSpec →
    MeistersParabolaProp →
    ∀ (z_L z_R : ℝ) (u_N u_S v_N v_S : List ℝ)
      (Q_N Q_S : List (ℝ × ℝ)) (γ_L γ_R : ℝ → ℝ × ℝ),
      z_L < z_R →
      ValidTwoBridgePair u_N u_S v_N v_S Q_N Q_S γ_L γ_R →
      ∃ Ψ_col : ℝ × ℝ → ℝ × ℝ,
        (∀ θ z : ℝ, Ψ_col (θ + 1, z) = Ψ_col (θ, z)) ∧
        (∀ θ : ℝ, Ψ_col (θ, z_L) = γ_L θ ∧ Ψ_col (θ, z_R) = γ_R θ) ∧
        (∀ θ : ℝ, ∀ z ∈ Set.Icc z_L z_R,
          Ψ_col (θ, z) ∈ filledPoly2D Q_N ∪ filledPoly2D Q_S) ∧
        (∀ θ : ℝ, ∀ z ∈ Set.Ioo z_L z_R,
          Ψ_col (θ, z) ∉ γ_L '' Set.univ ∧ Ψ_col (θ, z) ∉ γ_R '' Set.univ) ∧
        (∀ θ₁ θ₂ : ℝ, ∀ z₁ ∈ Set.Icc z_L z_R, ∀ z₂ ∈ Set.Icc z_L z_R,
          Ψ_col (θ₁, z₁) = Ψ_col (θ₂, z₂) →
          z₁ = z₂ ∧ ∃ k : ℤ, θ₁ - θ₂ = (k : ℝ)) ∧
        IsPiecewiseAffineMapOn (stripBandBox3 z_L z_R) (liftStrip2D Ψ_col) :=
by
  
  
  
  have hBary : ∀ (u : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (u.2.1 - u.1) (u.2.2 - u.1) →
      (∀ q : ℝ × ℝ,
        pcr_bary0 u q • u.1 + pcr_bary1 u q • u.2.1 + pcr_bary2 u q • u.2.2 = q) ∧
      (∀ (α β γ : ℝ), α + β + γ = 1 →
        let q := α • u.1 + β • u.2.1 + γ • u.2.2
        pcr_bary0 u q = α ∧ pcr_bary1 u q = β ∧ pcr_bary2 u q = γ) ∧
      (∀ q : ℝ × ℝ,
        q ∈ triHull2D u ↔ 0 ≤ pcr_bary0 u q ∧ 0 ≤ pcr_bary1 u q ∧ 0 ≤ pcr_bary2 u q) ∧
      (∀ q : ℝ × ℝ,
        q ∈ triInt2D u ↔ 0 < pcr_bary0 u q ∧ 0 < pcr_bary1 u q ∧ 0 < pcr_bary2 u q) := by
    intro u hD
    let D := det2D (u.2.1 - u.1) (u.2.2 - u.1)
    have hD_ne : D ≠ 0 := ne_of_gt hD
    have hRecons : ∀ q : ℝ × ℝ,
        pcr_bary0 u q • u.1 + pcr_bary1 u q • u.2.1 + pcr_bary2 u q • u.2.2 = q := by
      intro q
      ext
      · dsimp [pcr_bary0, pcr_bary1, pcr_bary2]
        change (1 - det2D (q - u.1) (u.2.2 - u.1) / D - det2D (u.2.1 - u.1) (q - u.1) / D) * u.1.1 +
          (det2D (q - u.1) (u.2.2 - u.1) / D) * u.2.1.1 +
          (det2D (u.2.1 - u.1) (q - u.1) / D) * u.2.2.1 = q.1
        field_simp [hD_ne]
        dsimp [D, det2D]; ring
      · dsimp [pcr_bary0, pcr_bary1, pcr_bary2]
        change (1 - det2D (q - u.1) (u.2.2 - u.1) / D - det2D (u.2.1 - u.1) (q - u.1) / D) * u.1.2 +
          (det2D (q - u.1) (u.2.2 - u.1) / D) * u.2.1.2 +
          (det2D (u.2.1 - u.1) (q - u.1) / D) * u.2.2.2 = q.2
        field_simp [hD_ne]
        dsimp [D, det2D]; ring
    have hUniq : ∀ (α β γ : ℝ), α + β + γ = 1 →
        let q := α • u.1 + β • u.2.1 + γ • u.2.2
        pcr_bary0 u q = α ∧ pcr_bary1 u q = β ∧ pcr_bary2 u q = γ := by
      intro α β γ hsum
      have hα : α = 1 - β - γ := by linarith
      have hb1 : pcr_bary1 u (α • u.1 + β • u.2.1 + γ • u.2.2) = β := by
        change det2D ((α • u.1 + β • u.2.1 + γ • u.2.2) - u.1) (u.2.2 - u.1) / D = β
        rw [hα]
        field_simp [hD_ne]
        dsimp [D, det2D]; ring
      have hb2 : pcr_bary2 u (α • u.1 + β • u.2.1 + γ • u.2.2) = γ := by
        change det2D (u.2.1 - u.1) ((α • u.1 + β • u.2.1 + γ • u.2.2) - u.1) / D = γ
        rw [hα]
        field_simp [hD_ne]
        dsimp [D, det2D]; ring
      refine ⟨?_, hb1, hb2⟩
      dsimp [pcr_bary0]
      rw [hb1, hb2, hα]
    have hHull : ∀ q : ℝ × ℝ,
        q ∈ triHull2D u ↔ 0 ≤ pcr_bary0 u q ∧ 0 ≤ pcr_bary1 u q ∧ 0 ≤ pcr_bary2 u q := by
      intro q
      constructor
      · intro hq
        have hSub : triHull2D u ⊆ {p : ℝ × ℝ |
            0 ≤ pcr_bary0 u p ∧ 0 ≤ pcr_bary1 u p ∧ 0 ≤ pcr_bary2 u p} := by
          refine convexHull_min ?_ ?_
          · intro p hp
            rcases hp with rfl | rfl | rfl
            · obtain ⟨h0, h1, h2⟩ := hUniq 1 0 0 (by ring)
              simp only [one_smul, zero_smul, add_zero] at h0 h1 h2
              exact ⟨by linarith, by linarith, by linarith⟩
            · obtain ⟨h0, h1, h2⟩ := hUniq 0 1 0 (by ring)
              simp only [one_smul, zero_smul, zero_add, add_zero] at h0 h1 h2
              exact ⟨by linarith, by linarith, by linarith⟩
            · obtain ⟨h0, h1, h2⟩ := hUniq 0 0 1 (by ring)
              simp only [one_smul, zero_smul, zero_add] at h0 h1 h2
              exact ⟨by linarith, by linarith, by linarith⟩
          · intro x hx y hy a b ha hb hab
            have hb1_lin : pcr_bary1 u (a • x + b • y) = a * pcr_bary1 u x + b * pcr_bary1 u y := by
              change det2D ((a • x + b • y) - u.1) (u.2.2 - u.1) / D =
                a * (det2D (x - u.1) (u.2.2 - u.1) / D) + b * (det2D (y - u.1) (u.2.2 - u.1) / D)
              have ha' : a = 1 - b := by linarith
              rw [ha']
              field_simp [hD_ne]
              dsimp [det2D]; ring
            have hb2_lin : pcr_bary2 u (a • x + b • y) = a * pcr_bary2 u x + b * pcr_bary2 u y := by
              change det2D (u.2.1 - u.1) ((a • x + b • y) - u.1) / D =
                a * (det2D (u.2.1 - u.1) (x - u.1) / D) + b * (det2D (u.2.1 - u.1) (y - u.1) / D)
              have ha' : a = 1 - b := by linarith
              rw [ha']
              field_simp [hD_ne]
              dsimp [det2D]; ring
            have hb0_lin : pcr_bary0 u (a • x + b • y) = a * pcr_bary0 u x + b * pcr_bary0 u y := by
              dsimp [pcr_bary0]
              rw [hb1_lin, hb2_lin]
              have ha' : a = 1 - b := by linarith
              rw [ha']
              ring
            exact ⟨by rw [hb0_lin]; exact add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
                   by rw [hb1_lin]; exact add_nonneg (mul_nonneg ha hx.2.1) (mul_nonneg hb hy.2.1),
                   by rw [hb2_lin]; exact add_nonneg (mul_nonneg ha hx.2.2) (mul_nonneg hb hy.2.2)⟩
        exact hSub hq
      · rintro ⟨hb0, hb1, hb2⟩
        rw [← hRecons q]
        have ha_mem : u.1 ∈ triHull2D u := subset_convexHull ℝ _ (by simp)
        have hb_mem : u.2.1 ∈ triHull2D u := subset_convexHull ℝ _ (by simp)
        have hc_mem : u.2.2 ∈ triHull2D u := subset_convexHull ℝ _ (by simp)
        have hconv : Convex ℝ (triHull2D u) := convex_convexHull ℝ _
        by_cases h12 : pcr_bary1 u q + pcr_bary2 u q = 0
        · have h1 : pcr_bary1 u q = 0 := by linarith
          have h2 : pcr_bary2 u q = 0 := by linarith
          have h0 : pcr_bary0 u q = 1 := by dsimp [pcr_bary0]; linarith
          rw [h0, h1, h2]
          simpa using ha_mem
        · have h12_pos : 0 < pcr_bary1 u q + pcr_bary2 u q :=
            lt_of_le_of_ne (by linarith) (Ne.symm h12)
          let s := pcr_bary1 u q + pcr_bary2 u q
          let w := (pcr_bary1 u q / s) • u.2.1 + (pcr_bary2 u q / s) • u.2.2
          have hw_mem : w ∈ triHull2D u :=
            hconv hb_mem hc_mem (div_nonneg hb1 (le_of_lt h12_pos))
              (div_nonneg hb2 (le_of_lt h12_pos))
              (by dsimp [s]; field_simp [ne_of_gt h12_pos])
          have hcomb : pcr_bary0 u q • u.1 + s • w =
              pcr_bary0 u q • u.1 + pcr_bary1 u q • u.2.1 + pcr_bary2 u q • u.2.2 := by
            dsimp [w]
            rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ (ne_of_gt h12_pos),
                mul_div_cancel₀ _ (ne_of_gt h12_pos), add_assoc]
          rw [← hcomb]
          exact hconv ha_mem hw_mem hb0 (le_of_lt h12_pos) (by dsimp [s, pcr_bary0]; ring)
    refine ⟨hRecons, hUniq, hHull, ?_⟩
    intro q
    constructor
    · rintro ⟨hq_hull, hq_not_edge⟩
      obtain ⟨hb0, hb1, hb2⟩ := (hHull q).mp hq_hull
      have h0_ne : pcr_bary0 u q ≠ 0 := by
        intro h0
        apply hq_not_edge
        left; right
        refine ⟨pcr_bary1 u q, pcr_bary2 u q, hb1, hb2, by dsimp [pcr_bary0] at h0; linarith, ?_⟩
        have h := hRecons q
        rw [h0, zero_smul, zero_add] at h
        exact h
      have h1_ne : pcr_bary1 u q ≠ 0 := by
        intro h1
        apply hq_not_edge
        right
        refine ⟨pcr_bary2 u q, pcr_bary0 u q, hb2, hb0, by dsimp [pcr_bary0]; linarith, ?_⟩
        have h := hRecons q
        rw [h1, zero_smul, add_zero] at h
        rw [add_comm]
        exact h
      have h2_ne : pcr_bary2 u q ≠ 0 := by
        intro h2
        apply hq_not_edge
        left; left
        refine ⟨pcr_bary0 u q, pcr_bary1 u q, hb0, hb1, by dsimp [pcr_bary0]; linarith, ?_⟩
        have h := hRecons q
        rw [h2, zero_smul, add_zero] at h
        exact h
      exact ⟨lt_of_le_of_ne hb0 (Ne.symm h0_ne),
             lt_of_le_of_ne hb1 (Ne.symm h1_ne),
             lt_of_le_of_ne hb2 (Ne.symm h2_ne)⟩
    · rintro ⟨hb0, hb1, hb2⟩
      refine ⟨(hHull q).mpr ⟨le_of_lt hb0, le_of_lt hb1, le_of_lt hb2⟩, ?_⟩
      rintro ((⟨a, b, ha, hb, hab, rfl⟩ | ⟨b, c, hb, hc, hbc, rfl⟩) | ⟨c, a, hc, ha, hca, rfl⟩)
      · have h := (hUniq a b 0 (by linarith)).2.2
        simp only [zero_smul, add_zero] at h
        linarith
      · have h := (hUniq 0 b c (by linarith)).1
        simp only [zero_smul, zero_add] at h
        linarith
      · have h := (hUniq a 0 c (by linarith)).2.1
        simp only [zero_smul, add_zero] at h
        rw [add_comm (a • u.1) (c • u.2.2)] at h
        linarith

  
  
  
  have hS2 : ∀ (hWind : WindingEngineSpec) (hMeisters : MeistersParabolaProp)
      (z_L z_R : ℝ) (u v : List ℝ)
      (_hzLR : z_L < z_R) (_hu : IsStrictlyDescList u) (_hv : IsStrictlyAscList v)
      (hu0 : 0 < u.length) (huL : u.length - 1 < u.length)
      (hv0 : 0 < v.length) (hvL : v.length - 1 < v.length),
      let u_top := u[0]'hu0
      let u_bot := u[u.length - 1]'huL
      let v_bot := v[0]'hv0
      let v_top := v[v.length - 1]'hvL
      let T := subdivTrapPoly z_L z_R u v
      u_bot < u_top ∧ v_bot < v_top ∧ IsSimplePoly2D T ∧
      (∃ y₀ ∉ polyEdgeSet2D T, wRay T y₀ = 1) ∧
      filledPoly2D T = ttbce_trapSetZT z_L z_R u_bot u_top v_bot v_top := by
    intro hWind hMeisters z_L z_R u v hzLR hu hv hu0 huL hv0 hvL
    dsimp only
    let k := u.length
    let m := v.length
    have hk_def : u.length = k := rfl
    have hm_def : v.length = m := rfl
    have hk2 : 2 ≤ k := hu.1
    have hm2 : 2 ≤ m := hv.1
    let u_top := u[0]'hu0
    let u_bot := u[k - 1]'huL
    let v_bot := v[0]'hv0
    let v_top := v[m - 1]'hvL
    let T := subdivTrapPoly z_L z_R u v

    have hConvLo : ∀ {α β lo x y : ℝ}, 0 ≤ α → 0 ≤ β → α + β = 1 → lo ≤ x → lo ≤ y →
        lo ≤ α * x + β * y := by
      intro α β lo x y hα hβ h1 hx hy
      calc lo = (α + β) * lo := by rw [h1, one_mul]
        _ = α * lo + β * lo := by ring
        _ ≤ α * x + β * y :=
            add_le_add (mul_le_mul_of_nonneg_left hx hα) (mul_le_mul_of_nonneg_left hy hβ)
    have hConvHi : ∀ {α β hi x y : ℝ}, 0 ≤ α → 0 ≤ β → α + β = 1 → x ≤ hi → y ≤ hi →
        α * x + β * y ≤ hi := by
      intro α β hi x y hα hβ h1 hx hy
      calc α * x + β * y ≤ α * hi + β * hi :=
            add_le_add (mul_le_mul_of_nonneg_left hx hα) (mul_le_mul_of_nonneg_left hy hβ)
        _ = (α + β) * hi := by ring
        _ = hi := by rw [h1, one_mul]

    have hDescPair : ∀ {i j : ℕ} (hi : i < k) (hj : j < k), i < j → u[j]'hj < u[i]'hi := by
      intro i j hi hj hij
      induction j with
      | zero => omega
      | succ r ih =>
        have hr : r < k := Nat.lt_of_succ_lt hj
        have hstep : u[r + 1]'hj < u[r]'hr := hu.2 r hj
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hij) with rfl | hlt
        · exact hstep
        · exact lt_trans hstep (ih hr hlt)

    have hAscPair : ∀ {i j : ℕ} (hi : i < m) (hj : j < m), i < j → v[i]'hi < v[j]'hj := by
      intro i j hi hj hij
      induction j with
      | zero => omega
      | succ r ih =>
        have hr : r < m := Nat.lt_of_succ_lt hj
        have hstep : v[r]'hr < v[r + 1]'hj := hv.2 r hj
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hij) with rfl | hlt
        · exact hstep
        · exact lt_trans (ih hr hlt) hstep

    have hubot_lt_utop : u_bot < u_top := hDescPair hu0 huL (by omega)
    have hvbot_lt_vtop : v_bot < v_top := hAscPair hv0 hvL (by omega)

    have hVertSegAsc : ∀ (z₀ a b : ℝ), a < b →
        ∀ q : ℝ × ℝ, q ∈ segment ℝ (z₀, a) (z₀, b) ↔ q.1 = z₀ ∧ a ≤ q.2 ∧ q.2 ≤ b := by
      intro z₀ a b hab q
      constructor
      · rintro ⟨α, β, hα, hβ, hαβ, rfl⟩
        refine ⟨?_, ?_, ?_⟩
        · change α * z₀ + β * z₀ = z₀; calc α * z₀ + β * z₀ = (α + β) * z₀ := by ring
            _ = z₀ := by rw [hαβ, one_mul]
        · exact hConvLo hα hβ hαβ le_rfl (le_of_lt hab)
        · exact hConvHi hα hβ hαβ (le_of_lt hab) le_rfl
      · rintro ⟨hq1, hlo, hhi⟩
        have hdiff : 0 < b - a := sub_pos.mpr hab
        let β : ℝ := (q.2 - a) / (b - a)
        have hβ0 : 0 ≤ β := div_nonneg (sub_nonneg.mpr hlo) (le_of_lt hdiff)
        have hβ1 : β ≤ 1 := (div_le_one hdiff).mpr (by linarith)
        refine ⟨1 - β, β, by linarith, hβ0, by ring, ?_⟩
        ext
        · dsimp; rw [hq1]; ring
        · dsimp [β]; field_simp [ne_of_gt hdiff]; ring

    have hVertSegDesc : ∀ (z₀ a b : ℝ), b < a →
        ∀ q : ℝ × ℝ, q ∈ segment ℝ (z₀, a) (z₀, b) ↔ q.1 = z₀ ∧ b ≤ q.2 ∧ q.2 ≤ a := by
      intro z₀ a b hba q
      rw [segment_symm]
      exact hVertSegAsc z₀ b a hba q

    have hdz : 0 < z_R - z_L := sub_pos.mpr hzLR
    have hdz_ne : z_R - z_L ≠ 0 := ne_of_gt hdz

    have hTrapLine_zL : ∀ a c : ℝ, ttbce_trapLine z_L z_R a c z_L = a := by
      intro a c; simp [ttbce_trapLine]
    have hTrapLine_zR : ∀ a c : ℝ, ttbce_trapLine z_L z_R a c z_R = c := by
      intro a c; dsimp [ttbce_trapLine]; field_simp [hdz_ne]; ring
    have hTrapLine_lt : ∀ z ∈ Set.Icc z_L z_R,
        ttbce_trapLine z_L z_R u_bot v_bot z < ttbce_trapLine z_L z_R u_top v_top z := by
      intro z hz
      dsimp [ttbce_trapLine]
      let α : ℝ := (z - z_L) / (z_R - z_L)
      have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr hz.1) (le_of_lt hdz)
      have hα1 : α ≤ 1 := (div_le_one hdz).mpr (by linarith [hz.2])
      change (1 - α) * u_bot + α * v_bot < (1 - α) * u_top + α * v_top
      rcases eq_or_lt_of_le hα0 with h0 | hpos
      · rw [← h0]; linarith
      · have h1 : (1 - α) * u_bot ≤ (1 - α) * u_top :=
          mul_le_mul_of_nonneg_left (le_of_lt hubot_lt_utop) (by linarith)
        have h2 : α * v_bot < α * v_top := mul_lt_mul_of_pos_left hvbot_lt_vtop hpos
        linarith

    have hBridgeSeg : ∀ (u₀ v₀ : ℝ) (q : ℝ × ℝ),
        q ∈ segment ℝ (z_L, u₀) (z_R, v₀) ↔
          z_L ≤ q.1 ∧ q.1 ≤ z_R ∧ q.2 = ttbce_trapLine z_L z_R u₀ v₀ q.1 := by
      intro u₀ v₀ q
      constructor
      · rintro ⟨α, β, hα, hβ, hαβ, rfl⟩
        have hα_eq : α = 1 - β := by linarith
        have hβ_val : (((α • (z_L, u₀) + β • (z_R, v₀)).1 - z_L) / (z_R - z_L)) = β := by
          dsimp; rw [hα_eq]; field_simp [hdz_ne]; ring
        refine ⟨hConvLo hα hβ hαβ le_rfl (le_of_lt hzLR),
               hConvHi hα hβ hαβ (le_of_lt hzLR) le_rfl, ?_⟩
        dsimp only [ttbce_trapLine]
        rw [hβ_val]
        dsimp; rw [hα_eq]
      · rintro ⟨hlo, hhi, hq2⟩
        let β : ℝ := (q.1 - z_L) / (z_R - z_L)
        have hβ0 : 0 ≤ β := div_nonneg (sub_nonneg.mpr hlo) (le_of_lt hdz)
        have hβ1 : β ≤ 1 := (div_le_one hdz).mpr (by linarith)
        refine ⟨1 - β, β, by linarith, hβ0, by ring, ?_⟩
        ext
        · dsimp [β]; field_simp [hdz_ne]; ring
        · dsimp [β]; rw [hq2]; rfl

    have hT_len : T.length = k + m := by simp [T, subdivTrapPoly, k, m]
    have hT_left : ∀ (r : ℕ) (hr : r < k),
        T[r]'(by rw [hT_len]; omega) = (z_L, u[r]'hr) := by
      intro r hr
      simp only [T, subdivTrapPoly]
      rw [List.getElem_append_left (by simp [hk_def]; exact hr), List.getElem_map]
    have hT_right : ∀ (r : ℕ) (hr : k ≤ r) (hrm : r < k + m),
        T[r]'(by rw [hT_len]; exact hrm) = (z_R, v[r - k]'(by omega)) := by
      intro r hr hrm
      simp only [T, subdivTrapPoly]
      rw [List.getElem_append_right (by simp [hk_def]; exact hr), List.getElem_map]
      simp [hk_def]

    let A : ℝ × ℝ := (z_L, u_top)
    let B : ℝ × ℝ := (z_L, u_bot)
    let C : ℝ × ℝ := (z_R, v_bot)
    let D : ℝ × ℝ := (z_R, v_top)
    let T₀ : List (ℝ × ℝ) := [A, B, C, D]

    let segT (i : ℕ) : Set (ℝ × ℝ) :=
      if hi : i < T.length then
        segment ℝ (T[i]'hi) (T[(i + 1) % T.length]'(Nat.mod_lt _ (by omega)))
      else ∅

    have hSegT_eq : ∀ (i : ℕ) (hi : i < T.length),
        segment ℝ (T[i]'hi) (T[(i + 1) % T.length]'(Nat.mod_lt _ (by omega))) = segT i := by
      intro i hi; dsimp [segT]; rw [dite_eq_left hi]

    have hSegL : ∀ (i : ℕ) (hi : i < k - 1),
        segT i =
          {q : ℝ × ℝ | q.1 = z_L ∧ u[i + 1]'(by omega) ≤ q.2 ∧ q.2 ≤ u[i]'(by omega)} := by
      intro i hi
      dsimp [segT]
      rw [dite_eq_left (by omega)]
      have hmod : (i + 1) % T.length = i + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hmod]
      rw [hT_left i (by omega), hT_left (i + 1) (by omega)]
      ext q
      exact hVertSegDesc z_L (u[i]'(by omega)) (u[i + 1]'(by omega)) (hu.2 i (by omega)) q

    have hSegBot : segT (k - 1) = segment ℝ B C := by
      dsimp [segT]
      rw [dite_eq_left (by omega)]
      have hmod : (k - 1 + 1) % T.length = k := by
        rw [show k - 1 + 1 = k by omega]
        exact Nat.mod_eq_of_lt (by omega)
      simp only [hmod]
      rw [hT_left (k - 1) (by omega), hT_right k le_rfl (by omega)]
      simp [B, C, u_bot, v_bot]

    have hSegR : ∀ (i : ℕ) (hik : k ≤ i) (hiM : i < k + m - 1),
        segT i =
          {q : ℝ × ℝ | q.1 = z_R ∧ v[i - k]'(by omega) ≤ q.2 ∧ q.2 ≤ v[i + 1 - k]'(by omega)} := by
      intro i hik hiM
      dsimp [segT]
      rw [dite_eq_left (by omega)]
      have hmod : (i + 1) % T.length = i + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hmod]
      rw [hT_right i hik (by omega), hT_right (i + 1) (by omega) (by omega)]
      have hidx : i + 1 - k = (i - k) + 1 := by omega
      ext q
      have hlt : v[i - k]'(by omega) < v[i + 1 - k]'(by omega) := by
        simpa [hidx] using hv.2 (i - k) (by omega)
      exact hVertSegAsc z_R _ _ hlt q

    have hSegTop : segT (k + m - 1) = segment ℝ D A := by
      dsimp [segT]
      rw [dite_eq_left (by omega)]
      have hmod : (k + m - 1 + 1) % T.length = 0 := by
        rw [show k + m - 1 + 1 = T.length by omega, Nat.mod_self]
      simp only [hmod]
      rw [hT_right (k + m - 1) (by omega) (by omega), hT_left 0 hu0]
      have hsub : k + m - 1 - k = m - 1 := by omega
      simp [hsub, D, A, v_top, u_top]

    have hSimp_T : IsSimplePoly2D T := by
      refine ⟨by omega, ?_, ?_, ?_⟩
      · intro i
        have hiM : i.val < k + m := by linarith [i.isLt]
        by_cases h1 : i.val < k - 1
        · have hmod : (i.val + 1) % T.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          simp only [hmod]
          rw [hT_left i.val (by omega), hT_left (i.val + 1) (by omega)]
          intro hEq
          have h2 := congrArg Prod.snd hEq
          linarith [hu.2 i.val (by omega)]
        · by_cases h2 : i.val = k - 1
          · have hmod : (k - 1 + 1) % T.length = k := by
              rw [show k - 1 + 1 = k by omega]; exact Nat.mod_eq_of_lt (by omega)
            simp only [h2, hmod]
            rw [hT_left (k - 1) (by omega), hT_right k le_rfl (by omega)]
            intro hEq
            linarith [congrArg Prod.fst hEq]
          · by_cases h3 : i.val < k + m - 1
            · have hmod : (i.val + 1) % T.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
              simp only [hmod]
              rw [hT_right i.val (by omega) (by omega), hT_right (i.val + 1) (by omega) (by omega)]
              intro hEq
              have h2' := congrArg Prod.snd hEq
              have hlt := hAscPair (show i.val - k < m by omega) (show i.val + 1 - k < m by omega) (by omega)
              linarith
            · have h4 : i.val = k + m - 1 := by omega
              have hmod : (k + m - 1 + 1) % T.length = 0 := by
                rw [show k + m - 1 + 1 = T.length by omega, Nat.mod_self]
              simp only [h4, hmod]
              rw [hT_right (k + m - 1) (by omega) (by omega), hT_left 0 hu0]
              intro hEq
              linarith [congrArg Prod.fst hEq]
      · intro i q hq
        have hiM : i.val < k + m := by linarith [i.isLt]
        let j1 := (i.val + 1) % T.length
        have hj1 : j1 < T.length := Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)
        have hmod2 : (j1 + 1) % T.length = (i.val + 2) % T.length := by
          dsimp [j1]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hEqSeg1 : segment ℝ (T[i.val]'i.isLt) (T[j1]'hj1) = segT i.val := hSegT_eq i.val i.isLt
        have hEqSeg2 : segment ℝ (T[j1]'hj1)
            (T[(i.val + 2) % T.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) = segT j1 := by
          rw [← hSegT_eq j1 hj1]; simp only [hmod2]
        change q ∈ segment ℝ (T[i.val]'i.isLt) (T[j1]'hj1) ∩
          segment ℝ (T[j1]'hj1) (T[(i.val + 2) % T.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) at hq
        change q ∈ {T[j1]'hj1}
        rw [hEqSeg1, hEqSeg2] at hq
        rcases hq with ⟨hq1, hq2⟩
        by_cases hc1 : i.val + 1 < k - 1
        · have hj1_eq : j1 = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          rw [hj1_eq, hSegL (i.val + 1) (by omega)] at hq2
          rw [hSegL i.val (by omega)] at hq1
          simp only [hj1_eq, Set.mem_singleton_iff]
          rw [hT_left (i.val + 1) (by omega)]
          ext
          · exact hq1.1
          · linarith [hq1.2.1, hq2.2.2]
        · by_cases hc2 : i.val + 1 = k - 1
          · have hj1_eq : j1 = k - 1 := by dsimp [j1]; rw [hc2]; exact Nat.mod_eq_of_lt (by omega)
            rw [hj1_eq, hSegBot, hBridgeSeg] at hq2
            rw [hSegL i.val (by omega)] at hq1
            simp only [hj1_eq, Set.mem_singleton_iff]
            rw [hT_left (k - 1) (by omega)]
            ext
            · exact hq1.1
            · rw [hq2.2.2, hq1.1, hTrapLine_zL]
          · by_cases hc3 : i.val = k - 1
            · have hj1_eq : j1 = k := by
                dsimp [j1]; rw [hc3, show k - 1 + 1 = k by omega]; exact Nat.mod_eq_of_lt (by omega)
              rw [hc3, hSegBot, hBridgeSeg] at hq1
              rw [hj1_eq, hSegR k le_rfl (by omega)] at hq2
              simp only [hj1_eq, Set.mem_singleton_iff]
              rw [hT_right k le_rfl (by omega)]
              ext
              · exact hq2.1
              · simp only [Nat.sub_self]; rw [hq1.2.2, hq2.1, hTrapLine_zR]
            · by_cases hc4 : i.val + 1 < k + m - 1
              · have hj1_eq : j1 = i.val + 1 := Nat.mod_eq_of_lt (by omega)
                rw [hSegR i.val (by omega) (by omega)] at hq1
                rw [hj1_eq, hSegR (i.val + 1) (by omega) (by omega)] at hq2
                simp only [hj1_eq, Set.mem_singleton_iff]
                rw [hT_right (i.val + 1) (by omega) (by omega)]
                ext
                · exact hq1.1
                · linarith [hq1.2.2, hq2.2.1]
              · by_cases hc5 : i.val + 1 = k + m - 1
                · have hj1_eq : j1 = k + m - 1 := by
                    dsimp [j1]; rw [hc5]; exact Nat.mod_eq_of_lt (by omega)
                  rw [hSegR i.val (by omega) (by omega)] at hq1
                  rw [hj1_eq, hSegTop, segment_symm, hBridgeSeg] at hq2
                  simp only [hj1_eq, Set.mem_singleton_iff]
                  rw [hT_right (k + m - 1) (by omega) (by omega)]
                  have hsub : k + m - 1 - k = m - 1 := by omega
                  ext
                  · exact hq1.1
                  · simp only [hsub]; rw [hq2.2.2, hq1.1, hTrapLine_zR]
                · have hc6 : i.val = k + m - 1 := by omega
                  have hj1_eq : j1 = 0 := by
                    dsimp [j1]; rw [hc6, show k + m - 1 + 1 = T.length by omega, Nat.mod_self]
                  rw [hc6, hSegTop, segment_symm, hBridgeSeg] at hq1
                  rw [hj1_eq, hSegL 0 (by omega)] at hq2
                  simp only [hj1_eq, Set.mem_singleton_iff]
                  rw [hT_left 0 hu0]
                  ext
                  · exact hq2.1
                  · rw [hq1.2.2, hq2.1, hTrapLine_zL]
      · have hDisjHelper : ∀ (a b : Fin T.length),
            a.val < b.val →
            (a.val + 1) % T.length ≠ b.val →
            (b.val + 1) % T.length ≠ a.val →
            Disjoint (segT a.val) (segT b.val) := by
          intro a b hab hna hnb
          rw [Set.disjoint_left]
          intro q hqa hqb
          have haM : a.val < k + m := by linarith [a.isLt]
          have hbM : b.val < k + m := by linarith [b.isLt]
          have hamod : (a.val + 1) % T.length = a.val + 1 := Nat.mod_eq_of_lt (by omega)
          have hanext : a.val + 1 < b.val := by omega
          by_cases ha1 : a.val < k - 1
          · rw [hSegL a.val ha1] at hqa
            by_cases hb1 : b.val < k - 1
            · rw [hSegL b.val hb1] at hqb
              have hlt := hDescPair (show a.val + 1 < k by omega) (show b.val < k by omega) hanext
              linarith [hqa.2.1, hqb.2.2]
            · by_cases hb2 : b.val = k - 1
              · rw [hb2, hSegBot, hBridgeSeg] at hqb
                have hq2 : q.2 = u_bot := by rw [hqb.2.2, hqa.1, hTrapLine_zL]
                have hlt := hDescPair (show a.val + 1 < k by omega) huL (by omega)
                linarith [hqa.2.1]
              · by_cases hb3 : b.val < k + m - 1
                · rw [hSegR b.val (by omega) hb3] at hqb
                  linarith [hqa.1, hqb.1]
                · have hb4 : b.val = k + m - 1 := by omega
                  have ha_pos : 0 < a.val := by
                    by_contra ha0
                    apply hnb
                    rw [hb4, show k + m - 1 + 1 = T.length by omega, Nat.mod_self]
                    omega
                  rw [hb4, hSegTop, segment_symm, hBridgeSeg] at hqb
                  have hq2 : q.2 = u_top := by rw [hqb.2.2, hqa.1, hTrapLine_zL]
                  have hlt := hDescPair hu0 (show a.val < k by omega) ha_pos
                  linarith [hqa.2.2]
          · by_cases ha2 : a.val = k - 1
            · rw [ha2, hSegBot, hBridgeSeg] at hqa
              by_cases hb3 : b.val < k + m - 1
              · rw [hSegR b.val (by omega) hb3] at hqb
                have hq2 : q.2 = v_bot := by rw [hqa.2.2, hqb.1, hTrapLine_zR]
                have hlt := hAscPair hv0 (show b.val - k < m by omega) (by omega)
                linarith [hqb.2.1]
              · have hb4 : b.val = k + m - 1 := by omega
                rw [hb4, hSegTop, segment_symm, hBridgeSeg] at hqb
                have hlt := hTrapLine_lt q.1 ⟨hqa.1, hqa.2.1⟩
                linarith [hqa.2.2, hqb.2.2]
            · have ha3 : a.val < k + m - 1 := by omega
              rw [hSegR a.val (by omega) ha3] at hqa
              by_cases hb3 : b.val < k + m - 1
              · rw [hSegR b.val (by omega) hb3] at hqb
                have hlt := hAscPair (show a.val + 1 - k < m by omega) (show b.val - k < m by omega) (by omega)
                linarith [hqa.2.2, hqb.2.1]
              · have hb4 : b.val = k + m - 1 := by omega
                rw [hb4, hSegTop, segment_symm, hBridgeSeg] at hqb
                have hq2 : q.2 = v_top := by rw [hqb.2.2, hqa.1, hTrapLine_zR]
                have hlt := hAscPair (show a.val + 1 - k < m by omega) hvL (by omega)
                linarith [hqa.2.2]
        intro i j hij h1 h2
        rw [hSegT_eq i.val i.isLt, hSegT_eq j.val j.isLt]
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact hDisjHelper i j hlt h1 h2
        · exact (hDisjHelper j i hgt h2 h1).symm

    have hT0_edges : polyEdgeSet2D T₀ =
        segment ℝ A B ∪ segment ℝ B C ∪ segment ℝ C D ∪ segment ℝ D A := by
      ext q
      simp only [polyEdgeSet2D, Set.mem_iUnion, Set.mem_union]
      constructor
      · rintro ⟨i, hi⟩
        have hi4 : i.val < 4 := by simp [T₀]
        rcases (show i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 by omega) with h0 | h1 | h2 | h3
        · exact Or.inl (Or.inl (Or.inl (by simpa [h0, T₀] using hi)))
        · exact Or.inl (Or.inl (Or.inr (by simpa [h1, T₀] using hi)))
        · exact Or.inl (Or.inr (by simpa [h2, T₀] using hi))
        · exact Or.inr (by simpa [h3, T₀] using hi)
      · rintro (((h0 | h1) | h2) | h3)
        · exact ⟨⟨0, by simp [T₀]⟩, by simpa [T₀] using h0⟩
        · exact ⟨⟨1, by simp [T₀]⟩, by simpa [T₀] using h1⟩
        · exact ⟨⟨2, by simp [T₀]⟩, by simpa [T₀] using h2⟩
        · exact ⟨⟨3, by simp [T₀]⟩, by simpa [T₀] using h3⟩

    have hEdgeSetEq : polyEdgeSet2D T = polyEdgeSet2D T₀ := by
      rw [hT0_edges]
      ext q
      simp only [polyEdgeSet2D, Set.mem_iUnion, Set.mem_union]
      constructor
      · rintro ⟨i, hi⟩
        rw [hSegT_eq i.val i.isLt] at hi
        have hiM : i.val < k + m := by linarith [i.isLt]
        by_cases h1 : i.val < k - 1
        · rw [hSegL i.val h1] at hi
          left; left; left
          rw [hVertSegDesc z_L u_top u_bot hubot_lt_utop]
          have hlo : u_bot ≤ u[i.val + 1]'(by omega) := by
            rcases Nat.eq_or_lt_of_le (show i.val + 1 ≤ k - 1 by omega) with heq | hlt
            · simp [u_bot, heq]
            · exact le_of_lt (hDescPair (by omega) huL hlt)
          have hhi : u[i.val]'(by omega) ≤ u_top := by
            rcases Nat.eq_zero_or_pos i.val with heq | hpos
            · simp [u_top, heq]
            · exact le_of_lt (hDescPair hu0 (by omega) hpos)
          exact ⟨hi.1, by linarith [hi.2.1], by linarith [hi.2.2]⟩
        · by_cases h2 : i.val = k - 1
          · rw [h2, hSegBot] at hi; exact Or.inl (Or.inl (Or.inr hi))
          · by_cases h3 : i.val < k + m - 1
            · rw [hSegR i.val (by omega) h3] at hi
              left; right
              rw [hVertSegAsc z_R v_bot v_top hvbot_lt_vtop]
              have hlo : v_bot ≤ v[i.val - k]'(by omega) := by
                rcases Nat.eq_zero_or_pos (i.val - k) with heq | hpos
                · simp [v_bot, heq]
                · exact le_of_lt (hAscPair hv0 (by omega) hpos)
              have hhi : v[i.val + 1 - k]'(by omega) ≤ v_top := by
                rcases Nat.eq_or_lt_of_le (show i.val + 1 - k ≤ m - 1 by omega) with heq | hlt
                · simp [v_top, heq]
                · exact le_of_lt (hAscPair (by omega) hvL hlt)
              exact ⟨hi.1, by linarith [hi.2.1], by linarith [hi.2.2]⟩
            · have h4 : i.val = k + m - 1 := by omega
              rw [h4, hSegTop] at hi; exact Or.inr hi
      · rintro (((hAB | hBC) | hCD) | hDA)
        · rw [hVertSegDesc z_L u_top u_bot hubot_lt_utop] at hAB
          let S : Finset (Fin k) := Finset.univ.filter (fun j : Fin k => q.2 ≤ u[j.val]'j.isLt)
          have h0_mem : (⟨0, hu0⟩ : Fin k) ∈ S := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact hAB.2.2
          obtain ⟨j, hj_mem, hj_max⟩ := Finset.exists_max_image S (fun j => j.val) ⟨_, h0_mem⟩
          have hqj : q.2 ≤ u[j.val]'j.isLt := (Finset.mem_filter.mp hj_mem).2
          by_cases hlast : j.val = k - 1
          · refine ⟨⟨k - 2, by omega⟩, ?_⟩
            rw [hSegT_eq (k - 2) (by omega), hSegL (k - 2) (by omega)]
            have hq_eq : q.2 = u_bot := by
              have hub : u[j.val]'j.isLt = u_bot := by simp [u_bot, hlast]
              linarith [hAB.2.1]
            have hub2 : u[k - 2 + 1]'(by omega) = u_bot := by
              dsimp [u_bot]; congr 1; omega
            have hlt2 : u_bot < u[k - 2]'(by omega) := by
              rw [← hub2]; exact hu.2 (k - 2) (by omega)
            exact ⟨hAB.1, by linarith, by linarith⟩
          · have hj_lt : j.val < k - 1 := by omega
            have hgt : u[j.val + 1]'(by omega) < q.2 := by
              by_contra hle
              have hmem' : (⟨j.val + 1, by omega⟩ : Fin k) ∈ S :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hle⟩
              have hbad : j.val + 1 ≤ j.val := hj_max _ hmem'
              omega
            refine ⟨⟨j.val, by omega⟩, ?_⟩
            rw [hSegT_eq j.val (by omega), hSegL j.val hj_lt]
            exact ⟨hAB.1, le_of_lt hgt, hqj⟩
        · refine ⟨⟨k - 1, by omega⟩, ?_⟩
          rw [hSegT_eq (k - 1) (by omega), hSegBot]
          exact hBC
        · rw [hVertSegAsc z_R v_bot v_top hvbot_lt_vtop] at hCD
          let S : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => v[j.val]'j.isLt ≤ q.2)
          have h0_mem : (⟨0, hv0⟩ : Fin m) ∈ S := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact hCD.2.1
          obtain ⟨j, hj_mem, hj_max⟩ := Finset.exists_max_image S (fun j => j.val) ⟨_, h0_mem⟩
          have hqj : v[j.val]'j.isLt ≤ q.2 := (Finset.mem_filter.mp hj_mem).2
          by_cases hlast : j.val = m - 1
          · refine ⟨⟨k + m - 2, by omega⟩, ?_⟩
            rw [hSegT_eq (k + m - 2) (by omega), hSegR (k + m - 2) (by omega) (by omega)]
            have hq_eq : q.2 = v_top := by
              have hvt : v[j.val]'j.isLt = v_top := by simp [v_top, hlast]
              linarith [hCD.2.2]
            have hvt1 : v[k + m - 2 - k]'(by omega) = v[m - 2]'(by omega) := by congr 1; omega
            have hvt2 : v[k + m - 2 + 1 - k]'(by omega) = v_top := by
              dsimp [v_top]; congr 1; omega
            have hlt2 : v[m - 2]'(by omega) < v_top := by
              have hstep := hv.2 (m - 2) (by omega)
              have heq : v[m - 2 + 1]'(by omega) = v_top := by dsimp [v_top]; congr 1; omega
              linarith
            exact ⟨hCD.1, by linarith, by linarith⟩
          · have hj_lt : j.val < m - 1 := by omega
            have hlt : q.2 < v[j.val + 1]'(by omega) := by
              by_contra hge
              have hmem' : (⟨j.val + 1, by omega⟩ : Fin m) ∈ S :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hge⟩
              have hbad : j.val + 1 ≤ j.val := hj_max _ hmem'
              omega
            refine ⟨⟨k + j.val, by omega⟩, ?_⟩
            rw [hSegT_eq (k + j.val) (by omega), hSegR (k + j.val) (by omega) (by omega)]
            have hs1 : v[k + j.val - k]'(by omega) = v[j.val]'j.isLt := by congr 1; omega
            have hs2 : v[k + j.val + 1 - k]'(by omega) = v[j.val + 1]'(by omega) := by congr 1; omega
            exact ⟨hCD.1, by linarith, by linarith⟩
        · refine ⟨⟨k + m - 1, by omega⟩, ?_⟩
          rw [hSegT_eq (k + m - 1) (by omega), hSegTop]
          exact hDA

    have hFinRangeSum : ∀ (n : ℕ) (f : Fin n → ℤ) (g : ℕ → ℤ),
        (∀ i : Fin n, f i = g i.val) →
        ((List.finRange n).map f).sum = ((List.range n).map g).sum := by
      intro n
      induction n with
      | zero => intro f g _; rfl
      | succ r ih =>
        intro f g hfg
        rw [List.finRange_succ_last, List.range_succ, List.map_append, List.map_append,
          List.sum_append, List.sum_append, List.map_map]
        simp only [List.map_singleton, List.sum_singleton]
        rw [ih (f ∘ Fin.castSucc) g (fun i => hfg i.castSucc), hfg (Fin.last r)]
        rfl

    have hTelDesc : ∀ (r : ℕ) (hr : r < k) (x : ℝ × ℝ),
        ((List.range r).map (fun i =>
          if hi : i + 1 < k then
            edgeCrossInt (z_L, u[i]'(by omega)) (z_L, u[i + 1]'hi) x
          else 0)).sum = edgeCrossInt (z_L, u[0]'hu0) (z_L, u[r]'hr) x := by
      intro r
      induction r with
      | zero =>
        intro hr x
        simp only [List.range_zero, List.map_nil, List.sum_nil]
        have hself := hWind.1 (z_L, u[0]'hu0) (z_L, u[0]'hu0) x
        omega
      | succ s ih =>
        intro hs x
        have hs0 : s < k := Nat.lt_of_succ_lt hs
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
            ih hs0 x, dif_pos hs]
        rcases Nat.eq_zero_or_pos s with rfl | hs_pos
        · have hself := hWind.1 (z_L, u[0]'hu0) (z_L, u[0]'hu0) x
          have h0 : edgeCrossInt (z_L, u[0]'hu0) (z_L, u[0]'hu0) x = 0 := by omega
          rw [h0, zero_add]
        · have hmem : (z_L, u[s]'hs0) ∈ segment ℝ (z_L, u[0]'hu0) (z_L, u[s + 1]'hs) := by
            rw [hVertSegDesc z_L (u[0]'hu0) (u[s + 1]'hs) (hDescPair hu0 hs (by omega))]
            exact ⟨rfl, le_of_lt (hu.2 s hs), le_of_lt (hDescPair hu0 hs0 hs_pos)⟩
          exact hWind.2.1 _ _ _ x hmem

    have hTelAsc : ∀ (r : ℕ) (hr : r < m) (x : ℝ × ℝ),
        ((List.range r).map (fun s =>
          if hs : s + 1 < m then
            edgeCrossInt (z_R, v[s]'(by omega)) (z_R, v[s + 1]'hs) x
          else 0)).sum = edgeCrossInt (z_R, v[0]'hv0) (z_R, v[r]'hr) x := by
      intro r
      induction r with
      | zero =>
        intro hr x
        simp only [List.range_zero, List.map_nil, List.sum_nil]
        have hself := hWind.1 (z_R, v[0]'hv0) (z_R, v[0]'hv0) x
        omega
      | succ s ih =>
        intro hs x
        have hs0 : s < m := Nat.lt_of_succ_lt hs
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
            ih hs0 x, dif_pos hs]
        rcases Nat.eq_zero_or_pos s with rfl | hs_pos
        · have hself := hWind.1 (z_R, v[0]'hv0) (z_R, v[0]'hv0) x
          have h0 : edgeCrossInt (z_R, v[0]'hv0) (z_R, v[0]'hv0) x = 0 := by omega
          rw [h0, zero_add]
        · have hmem : (z_R, v[s]'hs0) ∈ segment ℝ (z_R, v[0]'hv0) (z_R, v[s + 1]'hs) := by
            rw [hVertSegAsc z_R (v[0]'hv0) (v[s + 1]'hs) (hAscPair hv0 hs (by omega))]
            exact ⟨rfl, le_of_lt (hAscPair hv0 hs0 hs_pos), le_of_lt (hv.2 s hs)⟩
          exact hWind.2.1 _ _ _ x hmem

    have hwRay_T_eq_T0 : ∀ x : ℝ × ℝ, wRay T x = wRay T₀ x := by
      intro x
      let g : ℕ → ℤ := fun i =>
        if hi : i < T.length then
          edgeCrossInt (T[i]'hi) (T[(i + 1) % T.length]'(Nat.mod_lt _ (by omega))) x
        else 0
      have hwT : wRay T x = ((List.range (k + m)).map g).sum := by
        unfold wRay
        rw [hFinRangeSum T.length _ g (fun i => by dsimp [g]; rw [dif_pos i.isLt]), hT_len]
      rw [hwT, List.range_add]
      have hk_split : k = (k - 1) + 1 := by omega
      have hm_split : m = (m - 1) + 1 := by omega
      conv_lhs =>
        rw [hk_split, List.range_succ, ← hk_split]
        rw [hm_split, List.range_succ]
      simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
                 List.map_map]
      have hL_eq : List.map g (List.range (k - 1)) =
          List.map (fun i => if hi : i + 1 < k then
            edgeCrossInt (z_L, u[i]'(by omega)) (z_L, u[i + 1]'hi) x else 0) (List.range (k - 1)) := by
        refine List.map_congr_left fun i hi => ?_
        have hi_lt : i < k - 1 := List.mem_range.mp hi
        dsimp [g]
        rw [dif_pos (by omega), dif_pos (by omega)]
        have hmod : (i + 1) % T.length = i + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hmod]
        rw [hT_left i (by omega), hT_left (i + 1) (by omega)]
      have hBot_eq : g (k - 1) = edgeCrossInt B C x := by
        dsimp [g]
        rw [dif_pos (by omega)]
        have hmod : (k - 1 + 1) % T.length = k := by
          rw [show k - 1 + 1 = k by omega]; exact Nat.mod_eq_of_lt (by omega)
        simp only [hmod]
        rw [hT_left (k - 1) (by omega), hT_right k le_rfl (by omega)]
        simp [B, C, u_bot, v_bot]
      have hR_eq : List.map (g ∘ fun s => k + s) (List.range (m - 1)) =
          List.map (fun s => if hs : s + 1 < m then
            edgeCrossInt (z_R, v[s]'(by omega)) (z_R, v[s + 1]'hs) x else 0) (List.range (m - 1)) := by
        refine List.map_congr_left fun s hs => ?_
        have hs_lt : s < m - 1 := List.mem_range.mp hs
        dsimp [g]
        rw [dif_pos (by omega), dif_pos (by omega)]
        have hmod : (k + s + 1) % T.length = k + s + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hmod]
        rw [hT_right (k + s) (by omega) (by omega), hT_right (k + s + 1) (by omega) (by omega)]
        have h1 : k + s - k = s := by omega
        have h2 : k + s + 1 - k = s + 1 := by omega
        simp only [h1, h2]
      have hTop_eq : g (k + (m - 1)) = edgeCrossInt D A x := by
        dsimp [g]
        rw [dif_pos (by omega)]
        have hmod : (k + (m - 1) + 1) % T.length = 0 := by
          rw [show k + (m - 1) + 1 = T.length by omega, Nat.mod_self]
        simp only [hmod]
        rw [hT_right (k + (m - 1)) (by omega) (by omega), hT_left 0 hu0]
        have hsub : k + (m - 1) - k = m - 1 := by omega
        simp [hsub, D, A, v_top, u_top]
      rw [hL_eq, hTelDesc (k - 1) huL x, hBot_eq, hR_eq, hTelAsc (m - 1) hvL x, hTop_eq]
      have hwT0 : wRay T₀ x =
          edgeCrossInt A B x + edgeCrossInt B C x + edgeCrossInt C D x + edgeCrossInt D A x := by
        unfold wRay
        have hfr4 : List.finRange 4 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩] := rfl
        change ((List.finRange 4).map _).sum = _
        rw [hfr4]
        simp [T₀]
        ring
      rw [hwT0]
      dsimp [A, B, C, D, u_top, u_bot, v_bot, v_top]
      ring

    let Δ₁ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := (A, B, C)
    let Δ₂ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := (A, C, D)
    have hDet1 : 0 < det2D (B - A) (C - A) := by
      have heq : det2D (B - A) (C - A) = (u_top - u_bot) * (z_R - z_L) := by
        dsimp [det2D, A, B, C]; ring
      rw [heq]
      exact mul_pos (sub_pos.mpr hubot_lt_utop) hdz
    have hDet2 : 0 < det2D (C - A) (D - A) := by
      have heq : det2D (C - A) (D - A) = (z_R - z_L) * (v_top - v_bot) := by
        dsimp [det2D, A, C, D]; ring
      rw [heq]
      exact mul_pos hdz (sub_pos.mpr hvbot_lt_vtop)

    have hwRay4_gen : ∀ (p0 p1 p2 p3 x : ℝ × ℝ),
        wRay [p0, p1, p2, p3] x = wRay [p0, p1, p2] x + wRay [p0, p2, p3] x := by
      intro p0 p1 p2 p3 x
      have h4 : List.finRange 4 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩] := rfl
      have h3 : List.finRange 3 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] := rfl
      unfold wRay
      change ((List.finRange 4).map _).sum = ((List.finRange 3).map _).sum + ((List.finRange 3).map _).sum
      rw [h4, h3]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMod, List.getElem_cons_zero,
        List.getElem_cons_succ]
      have hca : edgeCrossInt p0 p2 x = -edgeCrossInt p2 p0 x := hWind.1 p2 p0 x
      omega

    have hwRay_T0_split : ∀ x : ℝ × ℝ, wRay T₀ x = wRay [A, B, C] x + wRay [A, C, D] x :=
      fun x => hwRay4_gen A B C D x

    have hUnionTrap : triHull2D Δ₁ ∪ triHull2D Δ₂ = ttbce_trapSetZT z_L z_R u_bot u_top v_bot v_top := by
      have hConvTrap : Convex ℝ (ttbce_trapSetZT z_L z_R u_bot u_top v_bot v_top) := by
        intro x hx y hy a b ha hb hab
        have hb_eq : b = 1 - a := by linarith
        have hlin : ∀ u₀ v₀ : ℝ,
            ttbce_trapLine z_L z_R u₀ v₀ ((a • x + b • y).1) =
              a * ttbce_trapLine z_L z_R u₀ v₀ x.1 + b * ttbce_trapLine z_L z_R u₀ v₀ y.1 := by
          intro u₀ v₀
          dsimp [ttbce_trapLine]
          rw [hb_eq]
          field_simp [hdz_ne]
          ring
        refine ⟨hConvLo ha hb hab hx.1 hy.1,
               hConvHi ha hb hab hx.2.1 hy.2.1,
               ?_, ?_⟩
        · rw [hlin]
          exact add_le_add (mul_le_mul_of_nonneg_left hx.2.2.1 ha)
            (mul_le_mul_of_nonneg_left hy.2.2.1 hb)
        · rw [hlin]
          exact add_le_add (mul_le_mul_of_nonneg_left hx.2.2.2 ha)
            (mul_le_mul_of_nonneg_left hy.2.2.2 hb)
      have hA_in : A ∈ ttbce_trapSetZT z_L z_R u_bot u_top v_bot v_top := by
        refine ⟨le_rfl, le_of_lt hzLR, ?_, ?_⟩ <;> simp [A, hTrapLine_zL, le_of_lt hubot_lt_utop]
      have hB_in : B ∈ ttbce_trapSetZT z_L z_R u_bot u_top v_bot v_top := by
        refine ⟨le_rfl, le_of_lt hzLR, ?_, ?_⟩ <;> simp [B, hTrapLine_zL, le_of_lt hubot_lt_utop]
      have hC_in : C ∈ ttbce_trapSetZT z_L z_R u_bot u_top v_bot v_top := by
        refine ⟨le_of_lt hzLR, le_rfl, ?_, ?_⟩ <;> simp [C, hTrapLine_zR, le_of_lt hvbot_lt_vtop]
      have hD_in : D ∈ ttbce_trapSetZT z_L z_R u_bot u_top v_bot v_top := by
        refine ⟨le_of_lt hzLR, le_rfl, ?_, ?_⟩ <;> simp [D, hTrapLine_zR, le_of_lt hvbot_lt_vtop]
      refine Set.Subset.antisymm ?_ ?_
      · refine Set.union_subset (convexHull_min ?_ hConvTrap) (convexHull_min ?_ hConvTrap)
        · rintro p (rfl | rfl | rfl) <;> assumption
        · rintro p (rfl | rfl | rfl) <;> assumption
      · intro q ⟨hz_lo, hz_hi, hθ_lo, hθ_hi⟩
        let α := (q.1 - z_L) / (z_R - z_L)
        have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr hz_lo) (le_of_lt hdz)
        have hα1 : α ≤ 1 := (div_le_one hdz).mpr (by linarith)
        let d := (1 - α) * u_top + α * v_bot
        obtain ⟨_, hUniq1, hHull1, _⟩ := hBary Δ₁ hDet1
        obtain ⟨_, hUniq2, hHull2, _⟩ := hBary Δ₂ hDet2
        rcases le_total q.2 d with hle | hge
        · left
          have hdu : 0 < u_top - u_bot := sub_pos.mpr hubot_lt_utop
          let lamB := (d - q.2) / (u_top - u_bot)
          have hlamB0 : 0 ≤ lamB := div_nonneg (sub_nonneg.mpr hle) (le_of_lt hdu)
          have hlamB_hi : lamB ≤ 1 - α := by
            rw [div_le_iff₀ hdu]
            dsimp [d]
            dsimp [ttbce_trapLine] at hθ_lo
            change d - q.2 ≤ (1 - α) * (u_top - u_bot)
            linarith
          let lamA := 1 - α - lamB
          have hq_eq : lamA • A + lamB • B + α • C = q := by
            ext
            · dsimp [lamA, α, A, B, C]; field_simp [hdz_ne]; ring
            · dsimp [lamA, lamB, d, α, A, B, C]; field_simp [ne_of_gt hdu]; ring
          rw [← hq_eq, hHull1]
          obtain ⟨hb0, hb1, hb2⟩ := hUniq1 lamA lamB α (by dsimp [lamA]; ring)
          rw [hb0, hb1, hb2]
          exact ⟨by dsimp [lamA]; linarith, hlamB0, hα0⟩
        · right
          have hdv : 0 < v_top - v_bot := sub_pos.mpr hvbot_lt_vtop
          let muD := (q.2 - d) / (v_top - v_bot)
          have hmuD0 : 0 ≤ muD := div_nonneg (sub_nonneg.mpr hge) (le_of_lt hdv)
          have hmuD_hi : muD ≤ α := by
            rw [div_le_iff₀ hdv]
            dsimp [d]
            dsimp [ttbce_trapLine] at hθ_hi
            change q.2 - d ≤ α * (v_top - v_bot)
            linarith
          let muC := α - muD
          have hq_eq : (1 - α) • A + muC • C + muD • D = q := by
            ext
            · dsimp [muC, α, A, C, D]; field_simp [hdz_ne]; ring
            · dsimp [muC, muD, d, α, A, C, D]; field_simp [ne_of_gt hdv]; ring
          rw [← hq_eq, hHull2]
          obtain ⟨hb0, hb1, hb2⟩ := hUniq2 (1 - α) muC muD (by dsimp [muC]; ring)
          rw [hb0, hb1, hb2]
          exact ⟨by linarith, by dsimp [muC]; linarith, hmuD0⟩

    obtain ⟨hRec1, hUniq1, hHull1, hInt1⟩ := hBary Δ₁ hDet1
    obtain ⟨hRec2, _, hHull2, hInt2⟩ := hBary Δ₂ hDet2

    let L_diag (q : ℝ × ℝ) : ℝ := det2D (C - A) (q - A)
    have hL_Δ1 : ∀ q ∈ triInt2D Δ₁, L_diag q < 0 := by
      intro q hq
      obtain ⟨hb0, hb1, hb2⟩ := (hInt1 q).mp hq
      rw [← hRec1 q]
      have hb0_eq : pcr_bary0 Δ₁ q = 1 - pcr_bary1 Δ₁ q - pcr_bary2 Δ₁ q := rfl
      have hval : L_diag (pcr_bary0 Δ₁ q • A + pcr_bary1 Δ₁ q • B + pcr_bary2 Δ₁ q • C) =
          -(pcr_bary1 Δ₁ q * (z_R - z_L) * (u_top - u_bot)) := by
        dsimp [L_diag, det2D, A, B, C]
        rw [hb0_eq]
        ring
      rw [hval]
      exact neg_lt_zero.mpr (mul_pos (mul_pos hb1 hdz) (sub_pos.mpr hubot_lt_utop))

    have hL_Δ2_nonneg : ∀ q ∈ triHull2D Δ₂, 0 ≤ L_diag q := by
      intro q hq
      obtain ⟨hb0, hb1, hb2⟩ := (hHull2 q).mp hq
      rw [← hRec2 q]
      have hb0_eq : pcr_bary0 Δ₂ q = 1 - pcr_bary1 Δ₂ q - pcr_bary2 Δ₂ q := rfl
      have hval : L_diag (pcr_bary0 Δ₂ q • A + pcr_bary1 Δ₂ q • C + pcr_bary2 Δ₂ q • D) =
          pcr_bary2 Δ₂ q * (z_R - z_L) * (v_top - v_bot) := by
        dsimp [L_diag, det2D, A, C, D]
        rw [hb0_eq]
        ring
      rw [hval]
      exact mul_nonneg (mul_nonneg hb2 (le_of_lt hdz)) (le_of_lt (sub_pos.mpr hvbot_lt_vtop))

    have hL_Δ2_pos : ∀ q ∈ triInt2D Δ₂, 0 < L_diag q := by
      intro q hq
      obtain ⟨hb0, hb1, hb2⟩ := (hInt2 q).mp hq
      rw [← hRec2 q]
      have hb0_eq : pcr_bary0 Δ₂ q = 1 - pcr_bary1 Δ₂ q - pcr_bary2 Δ₂ q := rfl
      have hval : L_diag (pcr_bary0 Δ₂ q • A + pcr_bary1 Δ₂ q • C + pcr_bary2 Δ₂ q • D) =
          pcr_bary2 Δ₂ q * (z_R - z_L) * (v_top - v_bot) := by
        dsimp [L_diag, det2D, A, C, D]
        rw [hb0_eq]
        ring
      rw [hval]
      exact mul_pos (mul_pos hb2 hdz) (sub_pos.mpr hvbot_lt_vtop)

    have hL_Δ1_nonpos : ∀ q ∈ triHull2D Δ₁, L_diag q ≤ 0 := by
      intro q hq
      obtain ⟨hb0, hb1, hb2⟩ := (hHull1 q).mp hq
      rw [← hRec1 q]
      have hb0_eq : pcr_bary0 Δ₁ q = 1 - pcr_bary1 Δ₁ q - pcr_bary2 Δ₁ q := rfl
      have hval : L_diag (pcr_bary0 Δ₁ q • A + pcr_bary1 Δ₁ q • B + pcr_bary2 Δ₁ q • C) =
          -(pcr_bary1 Δ₁ q * (z_R - z_L) * (u_top - u_bot)) := by
        dsimp [L_diag, det2D, A, B, C]
        rw [hb0_eq]
        ring
      rw [hval]
      exact neg_nonpos.mpr (mul_nonneg (mul_nonneg hb1 (le_of_lt hdz)) (le_of_lt (sub_pos.mpr hubot_lt_utop)))

    have hT0_sub_edges : polyEdgeSet2D T₀ ⊆ triEdges2D Δ₁ ∪ triHull2D Δ₂ := by
      rw [hT0_edges]
      rintro q (((hi | hi) | hi) | hi)
      · exact Or.inl (Or.inl (Or.inl hi))
      · exact Or.inl (Or.inl (Or.inr hi))
      · right
        exact (convex_convexHull ℝ _).segment_subset
          (subset_convexHull ℝ _ (by simp [Δ₂])) (subset_convexHull ℝ _ (by simp [Δ₂])) hi
      · right
        rw [segment_symm] at hi
        exact (convex_convexHull ℝ _).segment_subset
          (subset_convexHull ℝ _ (by simp [Δ₂])) (subset_convexHull ℝ _ (by simp [Δ₂])) hi

    have hT0_sub_edges2 : polyEdgeSet2D T₀ ⊆ triHull2D Δ₁ ∪ triEdges2D Δ₂ := by
      rw [hT0_edges]
      rintro q (((hi | hi) | hi) | hi)
      · left
        exact (convex_convexHull ℝ _).segment_subset
          (subset_convexHull ℝ _ (by simp [Δ₁])) (subset_convexHull ℝ _ (by simp [Δ₁])) hi
      · left
        exact (convex_convexHull ℝ _).segment_subset
          (subset_convexHull ℝ _ (by simp [Δ₁])) (subset_convexHull ℝ _ (by simp [Δ₁])) hi
      · exact Or.inr (Or.inl (Or.inr hi))
      · exact Or.inr (Or.inr hi)

    have hTri1_wind := hWind.2.2.2.2.1 A B C 1 (Or.inl rfl) (by simpa using hDet1)
    have hTri2_wind := hWind.2.2.2.2.1 A C D 1 (Or.inl rfl) (by simpa using hDet2)

    have hInt1_in_filled : ∀ q ∈ triInt2D Δ₁, q ∉ polyEdgeSet2D T ∧ wRay T q = 1 := by
      intro q hq
      have hlt : L_diag q < 0 := hL_Δ1 q hq
      have hnot_hull2 : q ∉ triHull2D Δ₂ := fun h2 => by linarith [hL_Δ2_nonneg q h2]
      have hnot_edge : q ∉ polyEdgeSet2D T := by
        rw [hEdgeSetEq]
        intro he
        rcases hT0_sub_edges he with he1 | he2
        · exact hq.2 he1
        · exact hnot_hull2 he2
      refine ⟨hnot_edge, ?_⟩
      rw [hwRay_T_eq_T0, hwRay_T0_split, hTri1_wind.2.1 q hq, hTri2_wind.1 q hnot_hull2]
      ring

    have hInt2_in_filled : ∀ q ∈ triInt2D Δ₂, q ∉ polyEdgeSet2D T ∧ wRay T q = 1 := by
      intro q hq
      have hgt : 0 < L_diag q := hL_Δ2_pos q hq
      have hnot_hull1 : q ∉ triHull2D Δ₁ := fun h1 => by linarith [hL_Δ1_nonpos q h1]
      have hnot_edge : q ∉ polyEdgeSet2D T := by
        rw [hEdgeSetEq]
        intro he
        rcases hT0_sub_edges2 he with he1 | he2
        · exact hnot_hull1 he1
        · exact hq.2 he2
      refine ⟨hnot_edge, ?_⟩
      rw [hwRay_T_eq_T0, hwRay_T0_split, hTri1_wind.1 q hnot_hull1, hTri2_wind.2.1 q hq]
      ring

    let y₀ : ℝ × ℝ := (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
    have hy₀_int : y₀ ∈ triInt2D Δ₁ := by
      rw [hInt1]
      obtain ⟨hb0, hb1, hb2⟩ := hUniq1 (1 / 3) (1 / 3) (1 / 3) (by ring)
      rw [hb0, hb1, hb2]
      norm_num
    have hy₀_wit : y₀ ∉ polyEdgeSet2D T ∧ wRay T y₀ = 1 := hInt1_in_filled y₀ hy₀_int

    obtain ⟨ε_T, tris_T, hTri_T, _⟩ := hMeisters T hSimp_T
    have hε_T : ε_T = 1 := by
      have hor := (hTri_T.2.2.2.2.1 y₀ hy₀_wit.1).2
      rw [hy₀_wit.2] at hor
      rcases hor with hbad | heq
      · omega
      · exact heq.symm

    have hFilled_eq_D : filledPoly2D T = ⋃ t ∈ tris_T, triHull2D t := by
      ext x
      by_cases hx : x ∈ polyEdgeSet2D T
      · exact ⟨fun _ => hTri_T.2.2.2.1 hx, fun _ => Or.inl hx⟩
      · have hiff := (hTri_T.2.2.2.2.1 x hx).1
        rw [hε_T] at hiff
        simp only [filledPoly2D, Set.mem_ofPred_eq, hx, false_or]
        exact hiff.symm

    have hClosed_filled : IsClosed (filledPoly2D T) := by
      rw [hFilled_eq_D]
      have hClList : ∀ L : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
          IsClosed (⋃ t ∈ L, triHull2D t) := by
        intro L
        induction L with
        | nil => simp
        | cons t rest ih =>
          have hEq : (⋃ u ∈ t :: rest, triHull2D u) = triHull2D t ∪ (⋃ u ∈ rest, triHull2D u) := by
            ext p; simp
          rw [hEq]
          have hFin : ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)).Finite :=
            ((Set.finite_singleton _).insert _).insert _
          exact (Set.Finite.isCompact_convexHull ℝ hFin).isClosed.union ih
      exact hClList tris_T

    have hClosSub : ∀ (Δ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        0 < det2D (Δ.2.1 - Δ.1) (Δ.2.2 - Δ.1) →
        (∀ p ∈ triInt2D Δ, p ∈ filledPoly2D T) →
        triHull2D Δ ⊆ filledPoly2D T := by
      intro Δ hDet hIntSub q hq
      rw [← hClosed_filled.closure_eq, mem_closure_iff]
      intro O hOpen hqO
      obtain ⟨hRec, hUniq, hHull, hInt⟩ := hBary Δ hDet
      obtain ⟨hb0, hb1, hb2⟩ := (hHull q).mp hq
      let c : ℝ × ℝ := (1 / 3 : ℝ) • Δ.1 + (1 / 3 : ℝ) • Δ.2.1 + (1 / 3 : ℝ) • Δ.2.2
      let g : ℝ → ℝ × ℝ := fun δ => (1 - δ) • q + δ • c
      have hg0 : g 0 = q := by simp [g]
      have hCont_g : Continuous g := by
        dsimp [g]
        exact ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp (hOpen.preimage hCont_g) 0 (by simpa [hg0] using hqO)
      let δ : ℝ := min (ε / 2) (1 / 2)
      have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
      have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      have hδ_ball : δ ∈ Metric.ball (0 : ℝ) ε := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
        linarith [min_le_left (ε / 2) (1 / 2)]
      have hg_O : g δ ∈ O := hBall hδ_ball
      have hg_int : g δ ∈ triInt2D Δ := by
        rw [hInt]
        have hq_exp := hRec q
        have hg_exp : g δ =
            ((1 - δ) * pcr_bary0 Δ q + δ / 3) • Δ.1 +
            ((1 - δ) * pcr_bary1 Δ q + δ / 3) • Δ.2.1 +
            ((1 - δ) * pcr_bary2 Δ q + δ / 3) • Δ.2.2 := by
          dsimp [g, c]
          conv_lhs => rw [← hq_exp]
          ext <;> dsimp <;> ring
        rw [hg_exp]
        obtain ⟨u0, u1, u2⟩ := hUniq
          ((1 - δ) * pcr_bary0 Δ q + δ / 3)
          ((1 - δ) * pcr_bary1 Δ q + δ / 3)
          ((1 - δ) * pcr_bary2 Δ q + δ / 3)
          (by dsimp [pcr_bary0]; ring)
        rw [u0, u1, u2]
        exact ⟨add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hb0) (by linarith),
               add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hb1) (by linarith),
               add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hb2) (by linarith)⟩
      exact ⟨g δ, hg_O, hIntSub (g δ) hg_int⟩

    refine ⟨hubot_lt_utop, hvbot_lt_vtop, hSimp_T, ⟨y₀, hy₀_wit⟩, ?_⟩
    refine Set.Subset.antisymm ?_ ?_
    · intro q hq
      rw [← hUnionTrap]
      by_contra hnot
      rw [Set.mem_union, not_or] at hnot
      have hnot_edge : q ∉ polyEdgeSet2D T := by
        rw [hEdgeSetEq]
        intro he
        rcases hT0_sub_edges he with he1 | he2
        · exact hnot.1 (by
            rcases he1 with (h1 | h2) | h3
            · exact (convex_convexHull ℝ _).segment_subset
                (subset_convexHull ℝ _ (by simp [Δ₁])) (subset_convexHull ℝ _ (by simp [Δ₁])) h1
            · exact (convex_convexHull ℝ _).segment_subset
                (subset_convexHull ℝ _ (by simp [Δ₁])) (subset_convexHull ℝ _ (by simp [Δ₁])) h2
            · exact (convex_convexHull ℝ _).segment_subset
                (subset_convexHull ℝ _ (by simp [Δ₁])) (subset_convexHull ℝ _ (by simp [Δ₁])) h3)
        · exact hnot.2 he2
      have hw0 : wRay T q = 0 := by
        rw [hwRay_T_eq_T0, hwRay_T0_split, hTri1_wind.1 q hnot.1, hTri2_wind.1 q hnot.2]
        ring
      rcases hq with hedge | hw1
      · exact hnot_edge hedge
      · change wRay T q = 1 at hw1; omega
    · rw [← hUnionTrap]
      exact Set.union_subset
        (hClosSub Δ₁ hDet1 (fun p hp => Or.inr (hInt1_in_filled p hp).2))
        (hClosSub Δ₂ hDet2 (fun p hp => Or.inr (hInt2_in_filled p hp).2))

  
  
  
  have hS3 : ∀ (_hPAOpen : PAOpenAndSubPartitionProp)
      (_hMeisters : MeistersParabolaProp)
      (P₁ P₂ : List (ℝ × ℝ))
      (_hlen : P₁.length = P₂.length)
      (_hSimp₁ : IsSimplePoly2D P₁) (_hSimp₂ : IsSimplePoly2D P₂)
      (_hWit₁ : ∃ y₁ ∉ polyEdgeSet2D P₁, wRay P₁ y₁ = 1)
      (_hWit₂ : ∃ y₂ ∉ polyEdgeSet2D P₂, wRay P₂ y₂ = 1),
      ∃ ψ : ℝ × ℝ → ℝ × ℝ,
        Set.BijOn ψ (filledPoly2D P₁) (filledPoly2D P₂) ∧
        ψ '' polyEdgeSet2D P₁ = polyEdgeSet2D P₂ ∧
        (∀ i : Fin P₁.length, ∀ hi₂ : i.val < P₂.length,
          ∀ hj₂ : (i.val + 1) % P₁.length < P₂.length, ∀ α ∈ Set.Icc (0 : ℝ) 1,
            ψ ((1 - α) • (P₁[i.val]'i.isLt) +
                α • (P₁[(i.val + 1) % P₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) =
              (1 - α) • (P₂[i.val]'hi₂) + α • (P₂[(i.val + 1) % P₁.length]'hj₂)) ∧
        IsPiecewiseAffineMapOn (ttbce_prism3D (filledPoly2D P₁)) (liftStrip2D ψ) := by
    intro hPAOpen hMeisters P₁ P₂ hlen hSimp₁ hSimp₂ hWit₁ hWit₂
    have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
      fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
    have hCont_mkR3 : Continuous (fun p : (ℝ × ℝ) × ℝ => BraidClosure.mkR3 p.1.1 p.1.2 p.2) := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i <;> dsimp
      · exact continuous_fst.fst
      · exact continuous_fst.snd
      · exact continuous_snd
    have hInner3 : ∀ n x : R3, inner ℝ n x = n 0 * x 0 + n 1 * x 1 + n 2 * x 2 := by
      intro n x
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp only [RCLike.inner_apply, conj_trivial]
      change x 0 * n 0 + x 1 * n 1 + x 2 * n 2 = _
      ring
    have hR3_ext : ∀ {x y : R3}, x 0 = y 0 → x 1 = y 1 → x 2 = y 2 → x = y := by
      intro x y h0 h1 h2; ext i; fin_cases i <;> assumption

    have hIntTri : ∀ u : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
        0 < det2D (u.2.1 - u.1) (u.2.2 - u.1) →
        interior (triHull2D u) = triInt2D u := by
      intro u hD
      obtain ⟨hRec, hUniq, hHull, hInt⟩ := hBary u hD
      have hCont_b1 : Continuous (pcr_bary1 u) := by
        unfold pcr_bary1 det2D
        exact (((continuous_fst.sub continuous_const).mul continuous_const).sub
          ((continuous_snd.sub continuous_const).mul continuous_const)).div_const _
      have hCont_b2 : Continuous (pcr_bary2 u) := by
        unfold pcr_bary2 det2D
        exact ((continuous_const.mul (continuous_snd.sub continuous_const)).sub
          (continuous_const.mul (continuous_fst.sub continuous_const))).div_const _
      have hCont_b0 : Continuous (pcr_bary0 u) := by
        unfold pcr_bary0
        exact (continuous_const.sub hCont_b1).sub hCont_b2
      have hOpenInt : IsOpen (triInt2D u) := by
        have hEq : triInt2D u =
            {q | 0 < pcr_bary0 u q} ∩ ({q | 0 < pcr_bary1 u q} ∩ {q | 0 < pcr_bary2 u q}) := by
          ext q; simp only [hInt q, Set.mem_inter_iff, Set.mem_ofPred_eq]
        rw [hEq]
        exact (isOpen_lt continuous_const hCont_b0).inter
          ((isOpen_lt continuous_const hCont_b1).inter (isOpen_lt continuous_const hCont_b2))
      refine Set.Subset.antisymm ?_ (interior_maximal Set.sdiff_subset hOpenInt)
      intro q hq_int
      rw [hInt]
      have hStepPos : ∀ (v : ℝ × ℝ),
          ∃ t : ℝ, 0 < t ∧ q + t • v ∈ triHull2D u := by
        intro v
        let g : ℝ → ℝ × ℝ := fun t => q + t • v
        have hCont_g : Continuous g := continuous_const.add (continuous_id.smul continuous_const)
        have hOpen_pre : IsOpen (g ⁻¹' interior (triHull2D u)) := isOpen_interior.preimage hCont_g
        obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp hOpen_pre 0 (by simpa [g] using hq_int)
        refine ⟨ε / 2, by linarith, interior_subset (hBall ?_)⟩
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
        linarith
      have hq_rec := hRec q
      have hb0_sum : pcr_bary0 u q + pcr_bary1 u q + pcr_bary2 u q = 1 := by
        dsimp [pcr_bary0]; ring
      obtain ⟨t1, ht1_pos, ht1_mem⟩ := hStepPos (u.1 - u.2.1)
      have hb1_pos : 0 < pcr_bary1 u q := by
        have hEq : q + t1 • (u.1 - u.2.1) =
            (pcr_bary0 u q + t1) • u.1 + (pcr_bary1 u q - t1) • u.2.1 + pcr_bary2 u q • u.2.2 := by
          conv_lhs => rw [← hq_rec]
          ext <;> dsimp <;> ring
        rw [hEq] at ht1_mem
        have hge := ((hHull _).mp ht1_mem).2.1
        rw [(hUniq _ _ _ (by linarith)).2.1] at hge
        linarith
      obtain ⟨t2, ht2_pos, ht2_mem⟩ := hStepPos (u.1 - u.2.2)
      have hb2_pos : 0 < pcr_bary2 u q := by
        have hEq : q + t2 • (u.1 - u.2.2) =
            (pcr_bary0 u q + t2) • u.1 + pcr_bary1 u q • u.2.1 + (pcr_bary2 u q - t2) • u.2.2 := by
          conv_lhs => rw [← hq_rec]
          ext <;> dsimp <;> ring
        rw [hEq] at ht2_mem
        have hge := ((hHull _).mp ht2_mem).2.2
        rw [(hUniq _ _ _ (by linarith)).2.2] at hge
        linarith
      obtain ⟨t0, ht0_pos, ht0_mem⟩ := hStepPos (u.2.1 - u.1)
      have hb0_pos : 0 < pcr_bary0 u q := by
        have hEq : q + t0 • (u.2.1 - u.1) =
            (pcr_bary0 u q - t0) • u.1 + (pcr_bary1 u q + t0) • u.2.1 + pcr_bary2 u q • u.2.2 := by
          conv_lhs => rw [← hq_rec]
          ext <;> dsimp <;> ring
        rw [hEq] at ht0_mem
        have hge := ((hHull _).mp ht0_mem).1
        rw [(hUniq _ _ _ (by linarith)).1] at hge
        linarith
      exact ⟨hb0_pos, hb1_pos, hb2_pos⟩

    have hPrismCell : ∀ u : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
        0 < det2D (u.2.1 - u.1) (u.2.2 - u.1) →
        polyCellSet (ttbce_triPrismCell3 u) = ttbce_prism3D (triHull2D u) ∧
        (interior (polyCellSet (ttbce_triPrismCell3 u))).Nonempty ∧
        (∀ x ∈ interior (polyCellSet (ttbce_triPrismCell3 u)), (x 0, x 1) ∈ triInt2D u) := by
      intro u hD
      have hD_ne : det2D (u.2.1 - u.1) (u.2.2 - u.1) ≠ 0 := ne_of_gt hD
      obtain ⟨_, hUniq, hHull, hInt⟩ := hBary u hD
      have hSetEq : polyCellSet (ttbce_triPrismCell3 u) = ttbce_prism3D (triHull2D u) := by
        ext x
        simp only [polyCellSet, ttbce_triPrismCell3, List.mem_cons, List.not_mem_nil, or_false,
                   forall_eq_or_imp, forall_eq, hInner3, ttbce_prism3D, Set.mem_ofPred_eq, hHull (x 0, x 1)]
        let q : ℝ × ℝ := (x 0, x 1)
        let D : ℝ := det2D (u.2.1 - u.1) (u.2.2 - u.1)
        have hD_pos : 0 < D := hD
        have hb1_sign : 0 ≤ pcr_bary1 u q ↔ 0 ≤ det2D (q - u.1) (u.2.2 - u.1) := by
          dsimp [pcr_bary1]
          exact ⟨fun h => by have := mul_nonneg h (le_of_lt hD_pos); rwa [div_mul_cancel₀ _ hD_ne] at this,
                 fun h => div_nonneg h (le_of_lt hD_pos)⟩
        have hb2_sign : 0 ≤ pcr_bary2 u q ↔ 0 ≤ det2D (u.2.1 - u.1) (q - u.1) := by
          dsimp [pcr_bary2]
          exact ⟨fun h => by have := mul_nonneg h (le_of_lt hD_pos); rwa [div_mul_cancel₀ _ hD_ne] at this,
                 fun h => div_nonneg h (le_of_lt hD_pos)⟩
        have hb0_sign : 0 ≤ pcr_bary0 u q ↔
            det2D (q - u.1) (u.2.2 - u.1) + det2D (u.2.1 - u.1) (q - u.1) ≤ D := by
          dsimp [pcr_bary0, pcr_bary1, pcr_bary2]
          rw [sub_sub, sub_nonneg, ← add_div, div_le_one hD_pos]
        change (_ ∧ _ ∧ _ ∧ _ ∧ _) ↔ (0 ≤ pcr_bary0 u q ∧ 0 ≤ pcr_bary1 u q ∧ 0 ≤ pcr_bary2 u q) ∧ _
        rw [hb0_sign, hb1_sign, hb2_sign]
        have h00 : (BraidClosure.mkR3 (-(u.2.2.2 - u.1.2)) (u.2.2.1 - u.1.1) 0) 0 = -(u.2.2.2 - u.1.2) := rfl
        have h01 : (BraidClosure.mkR3 (-(u.2.2.2 - u.1.2)) (u.2.2.1 - u.1.1) 0) 1 = u.2.2.1 - u.1.1 := rfl
        have h02 : (BraidClosure.mkR3 (-(u.2.2.2 - u.1.2)) (u.2.2.1 - u.1.1) 0) 2 = 0 := rfl
        have h10 : (BraidClosure.mkR3 (u.2.1.2 - u.1.2) (-(u.2.1.1 - u.1.1)) 0) 0 = u.2.1.2 - u.1.2 := rfl
        have h11 : (BraidClosure.mkR3 (u.2.1.2 - u.1.2) (-(u.2.1.1 - u.1.1)) 0) 1 = -(u.2.1.1 - u.1.1) := rfl
        have h12 : (BraidClosure.mkR3 (u.2.1.2 - u.1.2) (-(u.2.1.1 - u.1.1)) 0) 2 = 0 := rfl
        let n₁ := BraidClosure.mkR3 (-(u.2.2.2 - u.1.2)) (u.2.2.1 - u.1.1) 0
        let n₂ := BraidClosure.mkR3 (u.2.1.2 - u.1.2) (-(u.2.1.1 - u.1.1)) 0
        have h20 : (-n₁ - n₂) 0 = -n₁ 0 - n₂ 0 := rfl
        have h21 : (-n₁ - n₂) 1 = -n₁ 1 - n₂ 1 := rfl
        have h22 : (-n₁ - n₂) 2 = -n₁ 2 - n₂ 2 := rfl
        have h30 : (BraidClosure.mkR3 0 0 (-1)) 0 = 0 := rfl
        have h31 : (BraidClosure.mkR3 0 0 (-1)) 1 = 0 := rfl
        have h32 : (BraidClosure.mkR3 0 0 (-1)) 2 = -1 := rfl
        have h40 : (BraidClosure.mkR3 0 0 1) 0 = 0 := rfl
        have h41 : (BraidClosure.mkR3 0 0 1) 1 = 0 := rfl
        have h42 : (BraidClosure.mkR3 0 0 1) 2 = 1 := rfl
        rw [h20, h21, h22, h00, h01, h02, h10, h11, h12, h30, h31, h32, h40, h41, h42]
        have hid1 : (-(u.2.2.2 - u.1.2) * u.1.1 + (u.2.2.1 - u.1.1) * u.1.2) -
            (-(u.2.2.2 - u.1.2) * x 0 + (u.2.2.1 - u.1.1) * x 1 + 0 * x 2) =
            det2D (q - u.1) (u.2.2 - u.1) := by dsimp [q, det2D]; ring
        have hid2 : ((u.2.1.2 - u.1.2) * u.1.1 - (u.2.1.1 - u.1.1) * u.1.2) -
            ((u.2.1.2 - u.1.2) * x 0 + -(u.2.1.1 - u.1.1) * x 1 + 0 * x 2) =
            det2D (u.2.1 - u.1) (q - u.1) := by dsimp [q, det2D]; ring
        have hid3 : D - (-(u.2.2.2 - u.1.2) * u.1.1 + (u.2.2.1 - u.1.1) * u.1.2) -
            ((u.2.1.2 - u.1.2) * u.1.1 - (u.2.1.1 - u.1.1) * u.1.2) -
            ((- -(u.2.2.2 - u.1.2) - (u.2.1.2 - u.1.2)) * x 0 +
              (-(u.2.2.1 - u.1.1) - -(u.2.1.1 - u.1.1)) * x 1 + (-0 - 0) * x 2) =
            D - (det2D (q - u.1) (u.2.2 - u.1) + det2D (u.2.1 - u.1) (q - u.1)) := by
          dsimp [q, D, det2D]; ring
        constructor
        · rintro ⟨hc1, hc2, hc3, hc4, hc5⟩
          exact ⟨⟨by linarith, by linarith, by linarith⟩, by linarith, by linarith⟩
        · rintro ⟨⟨hb0, hb1, hb2⟩, hz0, hz1⟩
          exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
      refine ⟨hSetEq, ?_, ?_⟩
      · rw [hSetEq]
        let U : Set R3 := {x : R3 | (x 0, x 1) ∈ interior (triHull2D u) ∧ 0 < x 2 ∧ x 2 < 1}
        have hOpenU : IsOpen U := by
          have hCont01 : Continuous (fun x : R3 => (x 0, x 1)) :=
            (hCont_coord 0).prodMk (hCont_coord 1)
          exact (isOpen_interior.preimage hCont01).inter
            ((isOpen_lt continuous_const (hCont_coord 2)).inter
              (isOpen_lt (hCont_coord 2) continuous_const))
        have hSubU : U ⊆ ttbce_prism3D (triHull2D u) :=
          fun x hx => ⟨interior_subset hx.1, le_of_lt hx.2.1, le_of_lt hx.2.2⟩
        let c2 : ℝ × ℝ := (1 / 3 : ℝ) • u.1 + (1 / 3 : ℝ) • u.2.1 + (1 / 3 : ℝ) • u.2.2
        have hc2_int : c2 ∈ interior (triHull2D u) := by
          rw [hIntTri u hD, hInt]
          obtain ⟨b0, b1, b2⟩ := hUniq (1 / 3) (1 / 3) (1 / 3) (by ring)
          rw [b0, b1, b2]; norm_num
        refine ⟨BraidClosure.mkR3 c2.1 c2.2 (1 / 2), mem_interior.mpr ⟨U, hSubU, hOpenU, ?_⟩⟩
        refine ⟨?_, ?_, ?_⟩
        · change c2 ∈ interior (triHull2D u); exact hc2_int
        · change (0 : ℝ) < 1 / 2; norm_num
        · change (1 / 2 : ℝ) < 1; norm_num
      · intro x hx
        rw [hSetEq] at hx
        rw [← hIntTri u hD, mem_interior]
        let slice : ℝ × ℝ → R3 := fun p => BraidClosure.mkR3 p.1 p.2 (x 2)
        have hCont_slice : Continuous slice :=
          hCont_mkR3.comp (continuous_id.prodMk continuous_const)
        refine ⟨slice ⁻¹' interior (ttbce_prism3D (triHull2D u)), ?_,
          isOpen_interior.preimage hCont_slice, ?_⟩
        · intro p hp
          have hp' : slice p ∈ ttbce_prism3D (triHull2D u) := interior_subset hp
          exact hp'.1
        · change BraidClosure.mkR3 (x 0) (x 1) (x 2) ∈ interior (ttbce_prism3D (triHull2D u))
          have hx_eta : BraidClosure.mkR3 (x 0) (x 1) (x 2) = x := hR3_ext rfl rfl rfl
          rwa [hx_eta]

    let M := P₁.length
    let C := parabolaPoly M
    let convC : Set (ℝ × ℝ) := convexHull ℝ {p | p ∈ C}

    have hComp_convC : IsCompact convC := by
      have hFin : {p : ℝ × ℝ | p ∈ C}.Finite := List.finite_toSet C
      exact Set.Finite.isCompact_convexHull ℝ hFin

    have hComp_prismC : IsCompact (ttbce_prism3D convC) := by
      have hImg : ttbce_prism3D convC =
          (fun p : (ℝ × ℝ) × ℝ => BraidClosure.mkR3 p.1.1 p.1.2 p.2) '' (convC ×ˢ Set.Icc (0 : ℝ) 1) := by
        ext x
        constructor
        · rintro ⟨hx01, hx2a, hx2b⟩
          exact ⟨((x 0, x 1), x 2), ⟨hx01, hx2a, hx2b⟩, hR3_ext rfl rfl rfl⟩
        · rintro ⟨⟨p, s⟩, ⟨hp, hs0, hs1⟩, rfl⟩
          exact ⟨hp, hs0, hs1⟩
      rw [hImg]
      exact (hComp_convC.prod isCompact_Icc).image hCont_mkR3

    have hLiftPoly : ∀ (P : List (ℝ × ℝ)),
        P.length = M →
        IsSimplePoly2D P →
        (∃ y₀ ∉ polyEdgeSet2D P, wRay P y₀ = 1) →
        ∃ Φ : ℝ × ℝ → ℝ × ℝ,
          Set.BijOn Φ convC (filledPoly2D P) ∧
          Φ '' polyEdgeSet2D C = polyEdgeSet2D P ∧
          (∀ i : Fin M, ∀ hiP : i.val < P.length, ∀ hjP : (i.val + 1) % M < P.length,
            ∀ α ∈ Set.Icc (0 : ℝ) 1,
              let ci : ℝ × ℝ := ((i.val : ℝ), (i.val : ℝ) ^ 2)
              let j : ℕ := (i.val + 1) % M
              let ci1 : ℝ × ℝ := ((j : ℝ), (j : ℝ) ^ 2)
              Φ ((1 - α) • ci + α • ci1) = (1 - α) • (P[i.val]'hiP) + α • (P[j]'hjP)) ∧
          IsPiecewiseAffineMapOn (ttbce_prism3D convC) (liftStrip2D Φ) ∧
          Set.InjOn (liftStrip2D Φ) (ttbce_prism3D convC) ∧
          (liftStrip2D Φ) '' (ttbce_prism3D convC) = ttbce_prism3D (filledPoly2D P) := by
      intro P hPM hSimpP ⟨y₀, hy₀_ne, hy₀_w⟩
      obtain ⟨ε_P, tris_P, hTri_P, hPara_P⟩ := hMeisters P hSimpP
      have hε_P : ε_P = 1 := by
        have hor := (hTri_P.2.2.2.2.1 y₀ hy₀_ne).2
        rw [hy₀_w] at hor
        rcases hor with hbad | heq
        · omega
        · exact heq.symm
      obtain ⟨uTris_P, Φ, hPH⟩ := hPara_P hε_P
      have hD_eq_filled : (⋃ t ∈ tris_P, triHull2D t) = filledPoly2D P := by
        ext x
        by_cases hx : x ∈ polyEdgeSet2D P
        · exact ⟨fun _ => Or.inl hx, fun _ => hTri_P.2.2.2.1 hx⟩
        · have hiff := (hTri_P.2.2.2.2.1 x hx).1
          rw [hε_P] at hiff
          simp only [filledPoly2D, Set.mem_ofPred_eq, hx, false_or]
          exact hiff
      have hConvC_eq : convexHull ℝ {p | p ∈ parabolaPoly P.length} = convC := by
        rw [hPM]

      obtain ⟨hLen_u, hUnion_u, hTris_det, hUTris_det, hBij_Φ, hEdge_Φ, hAff_Φ, hChord_Φ⟩ := hPH
      rw [hConvC_eq] at hUnion_u hBij_Φ
      rw [hD_eq_filled] at hBij_Φ
      rw [show parabolaPoly P.length = C by rw [hPM]] at hEdge_Φ

      have hImgTriInt : ∀ (k : Fin tris_P.length) (hk : k.val < uTris_P.length),
          Φ '' triInt2D (uTris_P[k.val]'hk) = triInt2D (tris_P[k.val]'k.isLt) := by
        intro k hk
        let u := uTris_P[k.val]'hk
        let t := tris_P[k.val]'k.isLt
        have hDu : 0 < det2D (u.2.1 - u.1) (u.2.2 - u.1) := hUTris_det u (List.getElem_mem _)
        have hDt : 0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) := (hTris_det t (List.getElem_mem _)).2.2.2
        obtain ⟨hImg_hull, m00, m01, m10, m11, b0, b1, hd_pos, hEqOn_u⟩ := hAff_Φ k hk
        let d := m00 * m11 - m01 * m10
        have hd_ne : d ≠ 0 := ne_of_gt hd_pos
        let fwd : ℝ × ℝ → ℝ × ℝ := fun p => (m00 * p.1 + m01 * p.2 + b0, m10 * p.1 + m11 * p.2 + b1)
        let bwd : ℝ × ℝ → ℝ × ℝ := fun q =>
          ((m11 * (q.1 - b0) - m01 * (q.2 - b1)) / d, (-m10 * (q.1 - b0) + m00 * (q.2 - b1)) / d)
        let hHomeo : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := {
          toFun := fwd
          invFun := bwd
          left_inv := fun p => by ext <;> (dsimp [fwd, bwd]; field_simp [hd_ne]; dsimp [d]; ring)
          right_inv := fun q => by ext <;> (dsimp [fwd, bwd]; field_simp [hd_ne]; dsimp [d]; ring)
          continuous_toFun :=
            (((continuous_const.mul continuous_fst).add
              (continuous_const.mul continuous_snd)).add continuous_const).prodMk
            (((continuous_const.mul continuous_fst).add
              (continuous_const.mul continuous_snd)).add continuous_const)
          continuous_invFun :=
            ((((continuous_const.mul (continuous_fst.sub continuous_const)).sub
              (continuous_const.mul (continuous_snd.sub continuous_const))).div_const d)).prodMk
            ((((continuous_const.neg.mul (continuous_fst.sub continuous_const)).add
              (continuous_const.mul (continuous_snd.sub continuous_const))).div_const d))
        }
        have hEqOn_fwd : Set.EqOn Φ hHomeo (triHull2D u) := hEqOn_u
        calc Φ '' triInt2D u
            = hHomeo '' triInt2D u := (hEqOn_fwd.mono Set.sdiff_subset).image_eq
          _ = hHomeo '' interior (triHull2D u) := by rw [hIntTri u hDu]
          _ = interior (hHomeo '' triHull2D u) := hHomeo.image_interior (triHull2D u)
          _ = interior (Φ '' triHull2D u) := by rw [hEqOn_fwd.image_eq]
          _ = interior (triHull2D t) := by rw [hImg_hull]
          _ = triInt2D t := hIntTri t hDt

      let cells := uTris_P.map ttbce_triPrismCell3
      have hPart : IsPolyCellPartition (ttbce_prism3D convC) cells := by
        refine ⟨?_, ?_, ?_⟩
        · intro H hH
          rcases List.mem_map.mp hH with ⟨u, hu, rfl⟩
          exact (hPrismCell u (hUTris_det u hu)).2.1
        · intro i j hij
          have hi_u : i.val < uTris_P.length := by simpa [cells] using i.isLt
          have hj_u : j.val < uTris_P.length := by simpa [cells] using j.isLt
          have hi_t : i.val < tris_P.length := hLen_u ▸ hi_u
          have hj_t : j.val < tris_P.length := hLen_u ▸ hj_u
          change Disjoint (interior (polyCellSet (cells[i.val]'i.isLt)))
            (interior (polyCellSet (cells[j.val]'j.isLt)))
          simp only [cells, List.getElem_map]
          rw [Set.disjoint_left]
          intro x hxi hxj
          have hqi : (x 0, x 1) ∈ triInt2D (uTris_P[i.val]'hi_u) :=
            (hPrismCell _ (hUTris_det _ (List.getElem_mem _))).2.2 x hxi
          have hqj : (x 0, x 1) ∈ triInt2D (uTris_P[j.val]'hj_u) :=
            (hPrismCell _ (hUTris_det _ (List.getElem_mem _))).2.2 x hxj
          have hΦi : Φ (x 0, x 1) ∈ triInt2D (tris_P[i.val]'hi_t) := by
            rw [← hImgTriInt ⟨i.val, hi_t⟩ hi_u]
            exact Set.mem_image_of_mem Φ hqi
          have hΦj : Φ (x 0, x 1) ∈ triInt2D (tris_P[j.val]'hj_t) := by
            rw [← hImgTriInt ⟨j.val, hj_t⟩ hj_u]
            exact Set.mem_image_of_mem Φ hqj
          have hDisj_ij : Disjoint (triInt2D (tris_P[i.val]'hi_t)) (triInt2D (tris_P[j.val]'hj_t)) := by
            rcases lt_or_gt_of_ne (Fin.val_ne_iff.mpr hij) with hlt | hgt
            · exact List.pairwise_iff_getElem.mp hTri_P.2.2.1 i.val j.val hi_t hj_t hlt
            · exact (List.pairwise_iff_getElem.mp hTri_P.2.2.1 j.val i.val hj_t hi_t hgt).symm
          exact Set.disjoint_left.mp hDisj_ij hΦi hΦj
        · ext x
          simp only [cells, List.mem_map, Set.mem_ofPred_eq]
          constructor
          · intro hx
            have hx1 : (x 0, x 1) ∈ convC := hx.1
            rw [← hUnion_u, Set.mem_iUnion₂] at hx1
            rcases hx1 with ⟨u, hu, hxu⟩
            refine ⟨ttbce_triPrismCell3 u, ⟨u, hu, rfl⟩, ?_⟩
            rw [(hPrismCell u (hUTris_det u hu)).1]
            exact ⟨hxu, hx.2.1, hx.2.2⟩
          · rintro ⟨_, ⟨u, hu, rfl⟩, hx⟩
            rw [(hPrismCell u (hUTris_det u hu)).1] at hx
            refine ⟨?_, hx.2.1, hx.2.2⟩
            rw [← hUnion_u, Set.mem_iUnion₂]
            exact ⟨u, hu, hx.1⟩

      have hCellAff : ∀ H ∈ cells, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn (liftStrip2D Φ) A (polyCellSet H) := by
        intro H hH
        rcases List.mem_map.mp hH with ⟨u, hu, rfl⟩
        rcases List.mem_iff_getElem.mp hu with ⟨n, hn_u, rfl⟩
        have hn_t : n < tris_P.length := hLen_u ▸ hn_u
        obtain ⟨_, m00, m01, m10, m11, b0, b1, _, hEq_u⟩ := hAff_Φ ⟨n, hn_t⟩ hn_u
        let A_lin : R3 →ₗ[ℝ] R3 := {
          toFun := fun v => BraidClosure.mkR3 (m00 * v 0 + m01 * v 1) (m10 * v 0 + m11 * v 1) (v 2)
          map_add' := fun x y => by ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
          map_smul' := fun r x => by ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> ring
        }
        let A_map : R3 →ᵃ[ℝ] R3 := {
          toFun := fun x => BraidClosure.mkR3 (m00 * x 0 + m01 * x 1 + b0) (m10 * x 0 + m11 * x 1 + b1) (x 2)
          linear := A_lin
          map_vadd' := fun p v => by ext i; fin_cases i <;> simp [A_lin, BraidClosure.mkR3] <;> ring
        }
        refine ⟨A_map, fun x hx => ?_⟩
        rw [(hPrismCell _ (hUTris_det _ (List.getElem_mem _))).1] at hx
        dsimp [liftStrip2D, A_map]
        rw [hEq_u (x 0, x 1) hx.1]

      have hClosedCell : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
        intro H
        have hEq : polyCellSet H = ⋂ p ∈ H, {x : R3 | inner ℝ p.1 x ≤ p.2} := by
          ext x; simp [polyCellSet]
        rw [hEq]
        refine isClosed_biInter fun p _ => isClosed_le ?_ continuous_const
        have hCont_in : Continuous (fun x : R3 => inner ℝ p.1 x) := by
          have hEqf : (fun x : R3 => inner ℝ p.1 x) =
              fun x : R3 => p.1 0 * x 0 + p.1 1 * x 1 + p.1 2 * x 2 := by
            ext x; exact hInner3 p.1 x
          rw [hEqf]
          exact (((continuous_const.mul (hCont_coord 0)).add
            (continuous_const.mul (hCont_coord 1))).add
            (continuous_const.mul (hCont_coord 2)))
        exact hCont_in

      have hCont_liftΦ : ContinuousOn (liftStrip2D Φ) (ttbce_prism3D convC) := by
        have hListCont : ∀ L : List PolyCell3,
            (∀ H ∈ L, ContinuousOn (liftStrip2D Φ) (polyCellSet H)) →
            IsClosed (⋃ H ∈ L, polyCellSet H) ∧ ContinuousOn (liftStrip2D Φ) (⋃ H ∈ L, polyCellSet H) := by
          intro L
          induction L with
          | nil => intro _; simp [continuousOn_empty]
          | cons H rest ih =>
            intro hSub
            obtain ⟨hCl_r, hCont_r⟩ := ih (fun H' hH' => hSub H' (List.mem_cons_of_mem _ hH'))
            have hEq : (⋃ H' ∈ H :: rest, polyCellSet H') = polyCellSet H ∪ (⋃ H' ∈ rest, polyCellSet H') := by
              ext x; simp
            rw [hEq]
            exact ⟨(hClosedCell H).union hCl_r,
              (hSub H List.mem_cons_self).union_of_isClosed hCont_r (hClosedCell H) hCl_r⟩
        have hDomEq : ttbce_prism3D convC = ⋃ H ∈ cells, polyCellSet H := by
          rw [hPart.2.2]; ext x; simp
        rw [hDomEq]
        refine (hListCont cells fun H hH => ?_).2
        obtain ⟨A, hA⟩ := hCellAff H hH
        exact A.continuous_of_finiteDimensional.continuousOn.congr hA

      have hInj_liftΦ : Set.InjOn (liftStrip2D Φ) (ttbce_prism3D convC) := by
        intro x₁ hx₁ x₂ hx₂ hEq
        have h0 : (Φ (x₁ 0, x₁ 1)).1 = (Φ (x₂ 0, x₂ 1)).1 := congrArg (fun z : R3 => z 0) hEq
        have h1 : (Φ (x₁ 0, x₁ 1)).2 = (Φ (x₂ 0, x₂ 1)).2 := congrArg (fun z : R3 => z 1) hEq
        have h2 : (liftStrip2D Φ x₁) 2 = (liftStrip2D Φ x₂) 2 := congrArg (fun z : R3 => z 2) hEq
        have hΦ_eq : Φ (x₁ 0, x₁ 1) = Φ (x₂ 0, x₂ 1) := Prod.ext h0 h1
        have hp_eq : (x₁ 0, x₁ 1) = (x₂ 0, x₂ 1) := hBij_Φ.injOn hx₁.1 hx₂.1 hΦ_eq
        exact hR3_ext (congrArg Prod.fst hp_eq) (congrArg Prod.snd hp_eq) h2

      have hImg_liftΦ : (liftStrip2D Φ) '' (ttbce_prism3D convC) = ttbce_prism3D (filledPoly2D P) := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨hBij_Φ.mapsTo hx.1, hx.2.1, hx.2.2⟩
        · rintro ⟨hy01, hy2a, hy2b⟩
          obtain ⟨p, hp, hp_eq⟩ := hBij_Φ.surjOn hy01
          refine ⟨BraidClosure.mkR3 p.1 p.2 (y 2), ⟨hp, hy2a, hy2b⟩, ?_⟩
          apply hR3_ext
          · change (Φ p).1 = y 0; rw [hp_eq]
          · change (Φ p).2 = y 1; rw [hp_eq]
          · rfl

      refine ⟨Φ, hBij_Φ, hEdge_Φ, ?_, ⟨hCont_liftΦ, cells, hPart, hCellAff⟩, hInj_liftΦ, hImg_liftΦ⟩
      intro i hiP hjP α hα
      let i' : Fin P.length := ⟨i.val, hiP⟩
      have h := hChord_Φ i' α hα
      have hi_eq : i'.val = i.val := rfl
      dsimp only at h ⊢
      simp only [hi_eq, hPM] at h
      exact h

    obtain ⟨Φ₁, hBij₁, hEdge₁, hChord₁, hPA₁, hInj₁, hImg₁⟩ := hLiftPoly P₁ rfl hSimp₁ hWit₁
    obtain ⟨Φ₂, hBij₂, hEdge₂, hChord₂, hPA₂, _, _⟩ := hLiftPoly P₂ hlen.symm hSimp₂ hWit₂

    obtain ⟨_, F₁_inv, hPL₁⟩ := hPAOpen.1 (ttbce_prism3D convC) (liftStrip2D Φ₁) hComp_prismC hPA₁ hInj₁
    rw [hImg₁] at hPL₁
    have hComp_prismP₁ : IsCompact (ttbce_prism3D (filledPoly2D P₁)) := by
      rw [← hImg₁]
      exact hComp_prismC.image_of_continuousOn hPA₁.1

    have hPA_comp : IsPiecewiseAffineMapOn (ttbce_prism3D (filledPoly2D P₁))
        (fun y => liftStrip2D Φ₂ (F₁_inv y)) :=
      hPAOpen.2.1 (ttbce_prism3D (filledPoly2D P₁)) (ttbce_prism3D convC) F₁_inv (liftStrip2D Φ₂)
        hComp_prismP₁ hComp_prismC hPL₁.2.2.2.1 hPL₁.2.1 hPA₂

    let ψ : ℝ × ℝ → ℝ × ℝ := fun q =>
      let w := F₁_inv (BraidClosure.mkR3 q.1 q.2 0)
      Φ₂ (w 0, w 1)

    have hψ_on_Φ₁ : ∀ p ∈ convC, ψ (Φ₁ p) = Φ₂ p := by
      intro p hp
      have hx_mem : BraidClosure.mkR3 p.1 p.2 0 ∈ ttbce_prism3D convC := ⟨hp, le_rfl, zero_le_one⟩
      have hLift_eq : BraidClosure.mkR3 (Φ₁ p).1 (Φ₁ p).2 0 = liftStrip2D Φ₁ (BraidClosure.mkR3 p.1 p.2 0) := rfl
      dsimp [ψ]
      rw [hLift_eq, hPL₁.2.2.2.2.1 _ hx_mem]
      rfl

    have hEqOn_liftψ : Set.EqOn (liftStrip2D ψ) (fun y => liftStrip2D Φ₂ (F₁_inv y))
        (ttbce_prism3D (filledPoly2D P₁)) := by
      intro y hy
      let y₀ : R3 := BraidClosure.mkR3 (y 0) (y 1) 0
      have hy₀_mem : y₀ ∈ ttbce_prism3D (filledPoly2D P₁) := ⟨hy.1, le_rfl, zero_le_one⟩
      let w₀ : R3 := F₁_inv y₀
      have hw₀_mem : w₀ ∈ ttbce_prism3D convC := hPL₁.2.2.2.1 hy₀_mem
      have hw₀_right : liftStrip2D Φ₁ w₀ = y₀ := hPL₁.2.2.2.2.2 y₀ hy₀_mem
      have hΦ₁_w₀ : Φ₁ (w₀ 0, w₀ 1) = (y 0, y 1) := by
        ext
        · exact congrArg (fun z : R3 => z 0) hw₀_right
        · exact congrArg (fun z : R3 => z 1) hw₀_right
      let w_s : R3 := BraidClosure.mkR3 (w₀ 0) (w₀ 1) (y 2)
      have hws_mem : w_s ∈ ttbce_prism3D convC := ⟨hw₀_mem.1, hy.2.1, hy.2.2⟩
      have hLift_ws : liftStrip2D Φ₁ w_s = y := by
        apply hR3_ext
        · change (Φ₁ (w₀ 0, w₀ 1)).1 = y 0; rw [hΦ₁_w₀]
        · change (Φ₁ (w₀ 0, w₀ 1)).2 = y 1; rw [hΦ₁_w₀]
        · rfl
      have hFinv_y : F₁_inv y = w_s := by
        rw [← hLift_ws, hPL₁.2.2.2.2.1 w_s hws_mem]
      dsimp [liftStrip2D, ψ]
      rw [hFinv_y]
      rfl

    have hPA_liftψ : IsPiecewiseAffineMapOn (ttbce_prism3D (filledPoly2D P₁)) (liftStrip2D ψ) := by
      obtain ⟨hCont, cells_ψ, hPart_ψ, hAff_ψ⟩ := hPA_comp
      refine ⟨hCont.congr hEqOn_liftψ, cells_ψ, hPart_ψ, fun H hH => ?_⟩
      obtain ⟨A, hA⟩ := hAff_ψ H hH
      refine ⟨A, (hEqOn_liftψ.mono ?_).trans hA⟩
      intro x hx
      rw [hPart_ψ.2.2]
      exact ⟨H, hH, hx⟩

    refine ⟨ψ, ?_, ?_, ?_, hPA_liftψ⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro q hq
        obtain ⟨p, hp, rfl⟩ := hBij₁.surjOn hq
        rw [hψ_on_Φ₁ p hp]
        exact hBij₂.mapsTo hp
      · intro q₁ hq₁ q₂ hq₂ hEq
        obtain ⟨p₁, hp₁, rfl⟩ := hBij₁.surjOn hq₁
        obtain ⟨p₂, hp₂, rfl⟩ := hBij₁.surjOn hq₂
        rw [hψ_on_Φ₁ p₁ hp₁, hψ_on_Φ₁ p₂ hp₂] at hEq
        rw [hBij₂.injOn hp₁ hp₂ hEq]
      · intro r hr
        obtain ⟨p, hp, rfl⟩ := hBij₂.surjOn hr
        exact ⟨Φ₁ p, hBij₁.mapsTo hp, hψ_on_Φ₁ p hp⟩
    · have hEdgeSub : polyEdgeSet2D C ⊆ convC := by
        intro p hp
        simp only [polyEdgeSet2D, Set.mem_iUnion] at hp
        rcases hp with ⟨i, hi⟩
        exact (convex_convexHull ℝ {p | p ∈ C}).segment_subset
          (subset_convexHull ℝ {p | p ∈ C} (List.getElem_mem _))
          (subset_convexHull ℝ {p | p ∈ C} (List.getElem_mem _)) hi
      rw [← hEdge₁, ← Set.image_comp]
      have hCongr : Set.EqOn (ψ ∘ Φ₁) Φ₂ (polyEdgeSet2D C) :=
        fun p hp => hψ_on_Φ₁ p (hEdgeSub hp)
      rw [hCongr.image_eq, hEdge₂]
    · intro i hi₂ hj₂ α hα
      let ci : ℝ × ℝ := ((i.val : ℝ), (i.val : ℝ) ^ 2)
      let j : ℕ := (i.val + 1) % M
      let ci1 : ℝ × ℝ := ((j : ℝ), (j : ℝ) ^ 2)
      have hci_mem : ci ∈ convC :=
        subset_convexHull ℝ _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
      have hci1_mem : ci1 ∈ convC :=
        subset_convexHull ℝ _ (List.mem_ofFn.mpr ⟨⟨j, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩, rfl⟩)
      have hp_mem : (1 - α) • ci + α • ci1 ∈ convC :=
        (convex_convexHull ℝ _) hci_mem hci1_mem (by linarith [hα.2]) hα.1 (by ring)
      rw [← hChord₁ i i.isLt (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) α hα,
          hψ_on_Φ₁ _ hp_mem,
          hChord₂ i hi₂ hj₂ α hα]

  
  
  
  have hS4 : ∀ (z_L z_R : ℝ) (u v : List ℝ) (γ_L γ_R : ℝ → ℝ × ℝ)
      (T Q : List (ℝ × ℝ))
      (_hT : T = subdivTrapPoly z_L z_R u v)
      (_hQ : Q = (u.map γ_L) ++ (v.map γ_R))
      (_hzLR : z_L < z_R) (_hu : IsStrictlyDescList u) (_hv : IsStrictlyAscList v)
      (_hAffL : IsAffineOnListSegs u γ_L) (_hAffR : IsAffineOnListSegs v γ_R),
      T.length = Q.length ∧
      ∀ (ψ : ℝ × ℝ → ℝ × ℝ),
        (∀ i : Fin T.length, ∀ hiQ : i.val < Q.length, ∀ hjQ : (i.val + 1) % T.length < Q.length,
          ∀ α ∈ Set.Icc (0 : ℝ) 1,
            ψ ((1 - α) • (T[i.val]'i.isLt) +
                α • (T[(i.val + 1) % T.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) =
              (1 - α) • (Q[i.val]'hiQ) + α • (Q[(i.val + 1) % T.length]'hjQ)) →
        ∀ (hu0 : 0 < u.length) (huL : u.length - 1 < u.length)
          (hv0 : 0 < v.length) (hvL : v.length - 1 < v.length),
          let u_top := u[0]'hu0
          let u_bot := u[u.length - 1]'huL
          let v_bot := v[0]'hv0
          let v_top := v[v.length - 1]'hvL
          (∀ θ ∈ Set.Icc u_bot u_top, ψ (z_L, θ) = γ_L θ) ∧
          (∀ θ ∈ Set.Icc v_bot v_top, ψ (z_R, θ) = γ_R θ) ∧
          (∀ z ∈ Set.Icc z_L z_R,
            let α := (z - z_L) / (z_R - z_L)
            ψ (z, ttbce_trapLine z_L z_R u_bot v_bot z) = (1 - α) • γ_L u_bot + α • γ_R v_bot) ∧
          (∀ z ∈ Set.Icc z_L z_R,
            let α := (z - z_L) / (z_R - z_L)
            ψ (z, ttbce_trapLine z_L z_R u_top v_top z) = (1 - α) • γ_L u_top + α • γ_R v_top) := by
    intro z_L z_R u v γ_L γ_R T Q hT hQ hzLR hu hv hAffL hAffR
    let k := u.length
    let m := v.length
    have hk_def : u.length = k := rfl
    have hm_def : v.length = m := rfl
    have hk2 : 2 ≤ k := hu.1
    have hm2 : 2 ≤ m := hv.1
    have hT_len : T.length = k + m := by simp [hT, subdivTrapPoly, k, m]
    have hQ_len : Q.length = k + m := by simp [hQ, k, m]
    refine ⟨hT_len.trans hQ_len.symm, ?_⟩
    intro ψ hEdge hu0 huL hv0 hvL
    let u_top := u[0]'hu0
    let u_bot := u[k - 1]'huL
    let v_bot := v[0]'hv0
    let v_top := v[m - 1]'hvL
    have hdz : 0 < z_R - z_L := sub_pos.mpr hzLR
    have hdz_ne : z_R - z_L ≠ 0 := ne_of_gt hdz

    have hT_left : ∀ (r : ℕ) (hr : r < k), T[r]'(by omega) = (z_L, u[r]'hr) := by
      intro r hr; subst hT; simp only [subdivTrapPoly]
      rw [List.getElem_append_left (by simp [hk_def]; exact hr), List.getElem_map]
    have hT_right : ∀ (r : ℕ) (hr : k ≤ r) (hrm : r < k + m),
        T[r]'(by omega) = (z_R, v[r - k]'(by omega)) := by
      intro r hr hrm; subst hT; simp only [subdivTrapPoly]
      rw [List.getElem_append_right (by simp [hk_def]; exact hr), List.getElem_map]; simp [hk_def]
    have hQ_left : ∀ (r : ℕ) (hr : r < k), Q[r]'(by omega) = γ_L (u[r]'hr) := by
      intro r hr; subst hQ
      rw [List.getElem_append_left (by simp [hk_def]; exact hr), List.getElem_map]
    have hQ_right : ∀ (r : ℕ) (hr : k ≤ r) (hrm : r < k + m),
        Q[r]'(by omega) = γ_R (v[r - k]'(by omega)) := by
      intro r hr hrm; subst hQ
      rw [List.getElem_append_right (by simp [hk_def]; exact hr), List.getElem_map]; simp [hk_def]

    refine ⟨?_, ?_, ?_, ?_⟩
    · intro θ hθ
      have hExistsSegL : ∃ (r : ℕ) (hr : r + 1 < k),
          u[r + 1]'hr ≤ θ ∧ θ ≤ u[r]'(Nat.lt_of_succ_lt hr) := by
        let S : Finset (Fin k) := Finset.univ.filter (fun j : Fin k => θ ≤ u[j.val]'j.isLt)
        have h0_mem : (⟨0, hu0⟩ : Fin k) ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hθ.2⟩
        obtain ⟨j, hj_mem, hj_max⟩ := Finset.exists_max_image S (fun j => j.val) ⟨_, h0_mem⟩
        have hθj : θ ≤ u[j.val]'j.isLt := (Finset.mem_filter.mp hj_mem).2
        by_cases hlast : j.val = k - 1
        · refine ⟨k - 2, by omega, ?_, ?_⟩
          · have h1 : k - 2 + 1 = k - 1 := by omega
            simpa [h1] using hθ.1
          · have hθ_eq : θ = u_bot := by
              have hub : u[j.val]'j.isLt = u_bot := by simp [u_bot, hlast]
              linarith [hθ.1]
            rw [hθ_eq]
            exact le_of_lt (by simpa [show k - 2 + 1 = k - 1 by omega] using hu.2 (k - 2) (by omega))
        · refine ⟨j.val, by omega, ?_, hθj⟩
          by_contra hnot
          have hmem' : (⟨j.val + 1, by omega⟩ : Fin k) ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt (not_le.mp hnot)⟩
          have hbad : j.val + 1 ≤ j.val := hj_max _ hmem'
          omega
      obtain ⟨r, hr, hlo, hhi⟩ := hExistsSegL
      let a := u[r]'(Nat.lt_of_succ_lt hr)
      let b := u[r + 1]'hr
      have hba : b < a := hu.2 r hr
      have hdiff : 0 < a - b := sub_pos.mpr hba
      let α := (a - θ) / (a - b)
      have hα_mem : α ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.mpr hhi) (le_of_lt hdiff), (div_le_one hdiff).mpr (by linarith)⟩
      have hcomb_θ : (1 - α) * a + α * b = θ := by
        dsimp [α]; field_simp [ne_of_gt hdiff]; ring
      have hmod : (r + 1) % T.length = r + 1 := Nat.mod_eq_of_lt (by omega)
      have hEq := hEdge ⟨r, by omega⟩ (by omega) (by change (r + 1) % T.length < Q.length; omega) α hα_mem
      dsimp only at hEq
      simp only [hmod] at hEq
      rw [hT_left r (by omega), hT_left (r + 1) hr, hQ_left r (by omega), hQ_left (r + 1) hr] at hEq
      have hpt : (1 - α) • (z_L, a) + α • (z_L, b) = (z_L, θ) := by
        ext
        · dsimp; ring
        · dsimp; exact hcomb_θ
      rw [hpt] at hEq
      rw [hEq, ← hAffL r hr α hα_mem, hcomb_θ]

    · intro θ hθ
      have hExistsSegR : ∃ (s : ℕ) (hs : s + 1 < m),
          v[s]'(Nat.lt_of_succ_lt hs) ≤ θ ∧ θ ≤ v[s + 1]'hs := by
        let S : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => v[j.val]'j.isLt ≤ θ)
        have h0_mem : (⟨0, hv0⟩ : Fin m) ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hθ.1⟩
        obtain ⟨j, hj_mem, hj_max⟩ := Finset.exists_max_image S (fun j => j.val) ⟨_, h0_mem⟩
        have hθj : v[j.val]'j.isLt ≤ θ := (Finset.mem_filter.mp hj_mem).2
        by_cases hlast : j.val = m - 1
        · refine ⟨m - 2, by omega, ?_, ?_⟩
          · have hθ_eq : θ = v_top := by
              have hvt : v[j.val]'j.isLt = v_top := by simp [v_top, hlast]
              linarith [hθ.2]
            rw [hθ_eq]
            exact le_of_lt (by simpa [show m - 2 + 1 = m - 1 by omega] using hv.2 (m - 2) (by omega))
          · have h1 : m - 2 + 1 = m - 1 := by omega
            simpa [h1] using hθ.2
        · refine ⟨j.val, by omega, hθj, ?_⟩
          by_contra hnot
          have hmem' : (⟨j.val + 1, by omega⟩ : Fin m) ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt (not_le.mp hnot)⟩
          have hbad : j.val + 1 ≤ j.val := hj_max _ hmem'
          omega
      obtain ⟨s, hs, hlo, hhi⟩ := hExistsSegR
      let a := v[s]'(Nat.lt_of_succ_lt hs)
      let b := v[s + 1]'hs
      have hab : a < b := hv.2 s hs
      have hdiff : 0 < b - a := sub_pos.mpr hab
      let α := (θ - a) / (b - a)
      have hα_mem : α ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.mpr hlo) (le_of_lt hdiff), (div_le_one hdiff).mpr (by linarith)⟩
      have hcomb_θ : (1 - α) * a + α * b = θ := by
        dsimp [α]; field_simp [ne_of_gt hdiff]; ring
      have hmod : (k + s + 1) % T.length = k + s + 1 := Nat.mod_eq_of_lt (by omega)
      have hEq := hEdge ⟨k + s, by omega⟩ (by omega) (by change (k + s + 1) % T.length < Q.length; omega) α hα_mem
      dsimp only at hEq
      simp only [hmod] at hEq
      rw [hT_right (k + s) (by omega) (by omega), hT_right (k + s + 1) (by omega) (by omega),
          hQ_right (k + s) (by omega) (by omega), hQ_right (k + s + 1) (by omega) (by omega)] at hEq
      have hs1 : k + s - k = s := by omega
      have hs2 : k + s + 1 - k = s + 1 := by omega
      simp only [hs1, hs2] at hEq
      have hpt : (1 - α) • (z_R, a) + α • (z_R, b) = (z_R, θ) := by
        ext
        · dsimp; ring
        · dsimp; exact hcomb_θ
      rw [hpt] at hEq
      rw [hEq, ← hAffR s hs α hα_mem, hcomb_θ]

    · intro z hz
      let α := (z - z_L) / (z_R - z_L)
      have hα_mem : α ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.mpr hz.1) (le_of_lt hdz), (div_le_one hdz).mpr (by linarith [hz.2])⟩
      have hmod : (k - 1 + 1) % T.length = k := by
        rw [show k - 1 + 1 = k by omega]; exact Nat.mod_eq_of_lt (by omega)
      have hEq := hEdge ⟨k - 1, by omega⟩ (by omega) (by change (k - 1 + 1) % T.length < Q.length; omega) α hα_mem
      dsimp only at hEq
      simp only [hmod] at hEq
      rw [hT_left (k - 1) huL, hT_right k le_rfl (by omega),
          hQ_left (k - 1) huL, hQ_right k le_rfl (by omega)] at hEq
      simp only [Nat.sub_self] at hEq
      have hpt : (1 - α) • (z_L, u_bot) + α • (z_R, v_bot) = (z, ttbce_trapLine z_L z_R u_bot v_bot z) := by
        ext
        · dsimp [α]; field_simp [hdz_ne]; ring
        · rfl
      rw [hpt] at hEq
      exact hEq

    · intro z hz
      let α := (z - z_L) / (z_R - z_L)
      have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr hz.1) (le_of_lt hdz)
      have hα1 : α ≤ 1 := (div_le_one hdz).mpr (by linarith [hz.2])
      let β := 1 - α
      have hβ_mem : β ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [β]; linarith, by dsimp [β]; linarith⟩
      have hmod : (k + m - 1 + 1) % T.length = 0 := by
        rw [show k + m - 1 + 1 = T.length by omega, Nat.mod_self]
      have hEq := hEdge ⟨k + m - 1, by omega⟩ (by omega) (by change (k + m - 1 + 1) % T.length < Q.length; omega) β hβ_mem
      dsimp only at hEq
      simp only [hmod] at hEq
      rw [hT_right (k + m - 1) (by omega) (by omega), hT_left 0 hu0,
          hQ_right (k + m - 1) (by omega) (by omega), hQ_left 0 hu0] at hEq
      have hsub : k + m - 1 - k = m - 1 := by omega
      simp only [hsub] at hEq
      have hpt : (1 - β) • (z_R, v_top) + β • (z_L, u_top) = (z, ttbce_trapLine z_L z_R u_top v_top z) := by
        ext
        · dsimp [β, α]; field_simp [hdz_ne]; ring
        · dsimp [β, α, ttbce_trapLine]; ring
      rw [hpt] at hEq
      rw [hEq]
      ext <;> dsimp [β] <;> ring

  
  
  
  have hS5 : ∀ (_hPAOpen : PAOpenAndSubPartitionProp)
      (z_L z_R u_bot u_top v_bot v_top : ℝ) (ψ_N ψ_S Ψ_col : ℝ × ℝ → ℝ × ℝ)
      (_hzLR : z_L < z_R)
      (_hub0 : 0 ≤ u_bot) (_hub_ut : u_bot < u_top) (_hut_ub1 : u_top < u_bot + 1) (_hub1 : u_bot < 1)
      (_hvb0 : 0 ≤ v_bot) (_hvb_vt : v_bot < v_top) (_hvt_vb1 : v_top < v_bot + 1) (_hvb1 : v_bot < 1)
      (_hPA_N : IsPiecewiseAffineMapOn (ttbce_prism3D (ttbce_trapSetZT z_L z_R u_bot u_top v_bot v_top))
        (liftStrip2D ψ_N))
      (_hPA_S : IsPiecewiseAffineMapOn (ttbce_prism3D (ttbce_trapSetZT z_L z_R u_top (u_bot + 1) v_top (v_bot + 1)))
        (liftStrip2D ψ_S))
      (_hPer : ∀ θ z : ℝ, Ψ_col (θ + 1, z) = Ψ_col (θ, z))
      (_hEqN : ∀ z ∈ Set.Icc z_L z_R, ∀ θ : ℝ,
        ttbce_trapLine z_L z_R u_bot v_bot z ≤ θ → θ ≤ ttbce_trapLine z_L z_R u_top v_top z →
        Ψ_col (θ, z) = ψ_N (z, θ))
      (_hEqS : ∀ z ∈ Set.Icc z_L z_R, ∀ θ : ℝ,
        ttbce_trapLine z_L z_R u_top v_top z ≤ θ → θ ≤ ttbce_trapLine z_L z_R u_bot v_bot z + 1 →
        Ψ_col (θ, z) = ψ_S (z, θ)),
      IsPiecewiseAffineMapOn (stripBandBox3 z_L z_R) (liftStrip2D Ψ_col) := by
    intro hPAOpen z_L z_R u_bot u_top v_bot v_top ψ_N ψ_S Ψ_col hzLR
      hub0 hub_ut hut_ub1 hub1 hvb0 hvb_vt hvt_vb1 hvb1 hPA_N hPA_S hPer hEqN hEqS
    have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
      fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
    have hInner3 : ∀ n x : R3, inner ℝ n x = n 0 * x 0 + n 1 * x 1 + n 2 * x 2 := by
      intro n x
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp only [RCLike.inner_apply, conj_trivial]
      change x 0 * n 0 + x 1 * n 1 + x 2 * n 2 = _
      ring
    have hR3_ext : ∀ {x y : R3}, x 0 = y 0 → x 1 = y 1 → x 2 = y 2 → x = y := by
      intro x y h0 h1 h2; ext i; fin_cases i <;> assumption

    let swapLin : R3 →ₗ[ℝ] R3 := {
      toFun := fun v => BraidClosure.mkR3 (v 1) (v 0) (v 2)
      map_add' := fun x y => by ext i; fin_cases i <;> simp [BraidClosure.mkR3]
      map_smul' := fun r x => by ext i; fin_cases i <;> simp [BraidClosure.mkR3]
    }
    let swapShiftAff (m : ℤ) : R3 →ᵃ[ℝ] R3 := {
      toFun := fun p => BraidClosure.mkR3 (p 1) (p 0 - (m : ℝ)) (p 2)
      linear := swapLin
      map_vadd' := fun p v => by ext i; fin_cases i <;> simp [swapLin, BraidClosure.mkR3] <;> ring
    }
    let swapShiftHomeo (m : ℤ) : R3 ≃ₜ R3 := {
      toFun := swapShiftAff m
      invFun := fun x => BraidClosure.mkR3 (x 1 + (m : ℝ)) (x 0) (x 2)
      left_inv := fun p => by apply hR3_ext <;> dsimp [swapShiftAff] <;> simp [BraidClosure.mkR3]
      right_inv := fun x => by apply hR3_ext <;> dsimp [swapShiftAff] <;> simp [BraidClosure.mkR3]
      continuous_toFun := (swapShiftAff m).continuous_of_finiteDimensional
      continuous_invFun := by
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
        fin_cases i <;> dsimp
        · exact (hCont_coord 1).add continuous_const
        · exact hCont_coord 0
        · exact hCont_coord 2
    }
    let pullSwapCell (m : ℤ) (H : PolyCell3) : PolyCell3 :=
      H.map (fun nr => (BraidClosure.mkR3 (nr.1 1) (nr.1 0) (nr.1 2), nr.2 + (m : ℝ) * nr.1 1))

    have hPullCellSet : ∀ (m : ℤ) (H : PolyCell3),
        polyCellSet (pullSwapCell m H) = (swapShiftAff m) ⁻¹' polyCellSet H := by
      intro m H
      ext p
      simp only [polyCellSet, pullSwapCell, List.mem_map, Set.mem_preimage, Set.mem_ofPred_eq]
      constructor
      · intro hp q hq
        have h := hp (BraidClosure.mkR3 (q.1 1) (q.1 0) (q.1 2), q.2 + (m : ℝ) * q.1 1) ⟨q, hq, rfl⟩
        rw [hInner3] at h ⊢
        change q.1 1 * p 0 + q.1 0 * p 1 + q.1 2 * p 2 ≤ q.2 + (m : ℝ) * q.1 1 at h
        change q.1 0 * p 1 + q.1 1 * (p 0 - (m : ℝ)) + q.1 2 * p 2 ≤ q.2
        linarith
      · intro hp nr hnr
        rcases hnr with ⟨q, hq, rfl⟩
        have h := hp q hq
        rw [hInner3] at h ⊢
        change q.1 0 * p 1 + q.1 1 * (p 0 - (m : ℝ)) + q.1 2 * p 2 ≤ q.2 at h
        change q.1 1 * p 0 + q.1 0 * p 1 + q.1 2 * p 2 ≤ q.2 + (m : ℝ) * q.1 1
        linarith

    have hPullPA : ∀ (m : ℤ) {X : Set R3} {F : R3 → R3},
        IsPiecewiseAffineMapOn X F →
        IsPiecewiseAffineMapOn ((swapShiftAff m) ⁻¹' X) (fun p => F (swapShiftAff m p)) := by
      intro m X F ⟨hCont, cells, ⟨hNe, hDisj, hUnion⟩, hAff⟩
      refine ⟨hCont.comp (swapShiftHomeo m).continuous.continuousOn (fun _ hp => hp),
              cells.map (pullSwapCell m), ⟨?_, ?_, ?_⟩, ?_⟩
      · intro H' hH'
        rcases List.mem_map.mp hH' with ⟨H, hH, rfl⟩
        rw [hPullCellSet m H]
        change (interior ((swapShiftHomeo m) ⁻¹' polyCellSet H)).Nonempty
        rw [← (swapShiftHomeo m).preimage_interior]
        obtain ⟨y, hy⟩ := hNe H hH
        exact ⟨(swapShiftHomeo m).symm y, by simpa using hy⟩
      · intro i j hij
        have hi : i.val < cells.length := by simpa using i.isLt
        have hj : j.val < cells.length := by simpa using j.isLt
        change Disjoint (interior (polyCellSet ((cells.map (pullSwapCell m))[i.val]'i.isLt)))
          (interior (polyCellSet ((cells.map (pullSwapCell m))[j.val]'j.isLt)))
        rw [List.getElem_map, List.getElem_map, hPullCellSet m, hPullCellSet m]
        change Disjoint (interior ((swapShiftHomeo m) ⁻¹' polyCellSet (cells[i.val]'hi)))
          (interior ((swapShiftHomeo m) ⁻¹' polyCellSet (cells[j.val]'hj)))
        rw [← (swapShiftHomeo m).preimage_interior, ← (swapShiftHomeo m).preimage_interior]
        exact (hDisj ⟨i.val, hi⟩ ⟨j.val, hj⟩ (fun h => hij (Fin.ext (Fin.mk.inj h)))).preimage _
      · ext p
        simp only [Set.mem_preimage, hUnion, Set.mem_ofPred_eq, List.mem_map]
        constructor
        · rintro ⟨H, hH, hp⟩
          exact ⟨pullSwapCell m H, ⟨H, hH, rfl⟩, by rwa [hPullCellSet]⟩
        · rintro ⟨_, ⟨H, hH, rfl⟩, hp⟩
          rw [hPullCellSet] at hp
          exact ⟨H, hH, hp⟩
      · intro H' hH'
        rcases List.mem_map.mp hH' with ⟨H, hH, rfl⟩
        obtain ⟨A, hA⟩ := hAff H hH
        refine ⟨A.comp (swapShiftAff m), fun p hp => ?_⟩
        rw [hPullCellSet] at hp
        exact hA hp

    have hAppendPart : ∀ {X₁ X₂ : Set R3} {L₁ L₂ : List PolyCell3},
        IsPolyCellPartition X₁ L₁ →
        IsPolyCellPartition X₂ L₂ →
        Disjoint (interior X₁) (interior X₂) →
        IsPolyCellPartition (X₁ ∪ X₂) (L₁ ++ L₂) := by
      intro X₁ X₂ L₁ L₂ hP₁ hP₂ hDisjInt
      have hSub₁ : ∀ H ∈ L₁, polyCellSet H ⊆ X₁ :=
        fun H hH x hx => by rw [hP₁.2.2]; exact ⟨H, hH, hx⟩
      have hSub₂ : ∀ H ∈ L₂, polyCellSet H ⊆ X₂ :=
        fun H hH x hx => by rw [hP₂.2.2]; exact ⟨H, hH, hx⟩
      refine ⟨?_, ?_, ?_⟩
      · intro H hH
        rcases List.mem_append.mp hH with h1 | h2
        · exact hP₁.1 H h1
        · exact hP₂.1 H h2
      · intro i j hij
        by_cases hi : i.val < L₁.length <;> by_cases hj : j.val < L₁.length
        · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
            (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
          rw [List.getElem_append_left hi, List.getElem_append_left hj]
          exact hP₁.2.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ (fun h => hij (Fin.ext (Fin.mk.inj h)))
        · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
            (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
          rw [List.getElem_append_left hi, List.getElem_append_right (Nat.le_of_not_lt hj)]
          exact hDisjInt.mono (interior_mono (hSub₁ _ (List.getElem_mem _)))
            (interior_mono (hSub₂ _ (List.getElem_mem _)))
        · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
            (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
          rw [List.getElem_append_right (Nat.le_of_not_lt hi), List.getElem_append_left hj]
          exact hDisjInt.symm.mono (interior_mono (hSub₂ _ (List.getElem_mem _)))
            (interior_mono (hSub₁ _ (List.getElem_mem _)))
        · change Disjoint (interior (polyCellSet ((L₁ ++ L₂)[i.val]'i.isLt)))
            (interior (polyCellSet ((L₁ ++ L₂)[j.val]'j.isLt)))
          have hi_len : i.val < L₁.length + L₂.length := by simpa using i.isLt
          have hj_len : j.val < L₁.length + L₂.length := by simpa using j.isLt
          rw [List.getElem_append_right (Nat.le_of_not_lt hi),
              List.getElem_append_right (Nat.le_of_not_lt hj)]
          refine hP₂.2.1 ⟨i.val - L₁.length, by omega⟩ ⟨j.val - L₁.length, by omega⟩ ?_
          intro h
          have hval := Fin.mk.inj h
          exact hij (Fin.ext (by omega))
      · ext x
        simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_append, hP₁.2.2, hP₂.2.2]
        exact ⟨fun h => h.elim (fun ⟨H, hH, hx⟩ => ⟨H, Or.inl hH, hx⟩)
                               (fun ⟨H, hH, hx⟩ => ⟨H, Or.inr hH, hx⟩),
               fun ⟨H, hH, hx⟩ => hH.elim (fun h1 => Or.inl ⟨H, h1, hx⟩)
                                          (fun h2 => Or.inr ⟨H, h2, hx⟩)⟩

    have hPastePA : ∀ {X₁ X₂ : Set R3} {F F₁ F₂ : R3 → R3},
        IsClosed X₁ → IsClosed X₂ → Disjoint (interior X₁) (interior X₂) →
        IsPiecewiseAffineMapOn X₁ F₁ → IsPiecewiseAffineMapOn X₂ F₂ →
        Set.EqOn F F₁ X₁ → Set.EqOn F F₂ X₂ →
        IsPiecewiseAffineMapOn (X₁ ∪ X₂) F := by
      intro X₁ X₂ F F₁ F₂ hCl₁ hCl₂ hDisj hPA₁ hPA₂ hEq₁ hEq₂
      obtain ⟨L₁, hP₁, hA₁⟩ := hPA₁.2
      obtain ⟨L₂, hP₂, hA₂⟩ := hPA₂.2
      refine ⟨(hPA₁.1.congr hEq₁).union_of_isClosed (hPA₂.1.congr hEq₂) hCl₁ hCl₂,
              L₁ ++ L₂, hAppendPart hP₁ hP₂ hDisj, fun H hH => ?_⟩
      rcases List.mem_append.mp hH with h1 | h2
      · obtain ⟨A, hA⟩ := hA₁ H h1
        exact ⟨A, (hEq₁.mono fun x hx => by rw [hP₁.2.2]; exact ⟨H, h1, hx⟩).trans hA⟩
      · obtain ⟨A, hA⟩ := hA₂ H h2
        exact ⟨A, (hEq₂.mono fun x hx => by rw [hP₂.2.2]; exact ⟨H, h2, hx⟩).trans hA⟩

    have hDisjSep0 : ∀ {X_lo X_hi : Set R3} (f : ℝ → ℝ),
        (∀ p ∈ X_lo, p 0 ≤ f (p 1)) →
        (∀ p ∈ X_hi, f (p 1) ≤ p 0) →
        Disjoint (interior X_lo) (interior X_hi) := by
      intro X_lo X_hi f hLo hHi
      rw [Set.disjoint_left]
      intro p hp_lo hp_hi
      have hp_eq : p 0 = f (p 1) :=
        le_antisymm (hLo p (interior_subset hp_lo)) (hHi p (interior_subset hp_hi))
      let g : ℝ → R3 := fun t => BraidClosure.mkR3 (p 0 + t) (p 1) (p 2)
      have hCont_g : Continuous g := by
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
        fin_cases i <;> dsimp
        · exact continuous_const.add continuous_id
        · exact continuous_const
        · exact continuous_const
      have hg0 : g 0 = p := hR3_ext (by change p 0 + 0 = p 0; ring) rfl rfl
      obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp (isOpen_interior.preimage hCont_g) 0
        (by simpa [hg0] using hp_lo)
      have hIn : g (ε / 2) ∈ X_lo := interior_subset (hBall (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith))
      have hle := hLo (g (ε / 2)) hIn
      change p 0 + ε / 2 ≤ f (p 1) at hle
      linarith

    let DomN := ttbce_prism3D (ttbce_trapSetZT z_L z_R u_bot u_top v_bot v_top)
    let DomS := ttbce_prism3D (ttbce_trapSetZT z_L z_R u_top (u_bot + 1) v_top (v_bot + 1))
    let W₁ : Set R3 := (swapShiftAff (-1)) ⁻¹' DomN
    let W₂ : Set R3 := (swapShiftAff (-1)) ⁻¹' DomS
    let W₃ : Set R3 := (swapShiftAff 0) ⁻¹' DomN
    let W₄ : Set R3 := (swapShiftAff 0) ⁻¹' DomS

    have hClosedTrapPrism : ∀ a b c d : ℝ,
        IsClosed (ttbce_prism3D (ttbce_trapSetZT z_L z_R a b c d)) := by
      intro a b c d
      have hContTrap : ∀ u₀ v₀ : ℝ, Continuous (fun x : R3 => ttbce_trapLine z_L z_R u₀ v₀ (x 0)) := by
        intro u₀ v₀
        unfold ttbce_trapLine
        exact ((continuous_const.sub ((hCont_coord 0).sub continuous_const |>.div_const _)).mul
          continuous_const).add
          (((hCont_coord 0).sub continuous_const |>.div_const _).mul continuous_const)
      have hEq : ttbce_prism3D (ttbce_trapSetZT z_L z_R a b c d) =
          {x | z_L ≤ x 0} ∩ ({x | x 0 ≤ z_R} ∩
            ({x | ttbce_trapLine z_L z_R a c (x 0) ≤ x 1} ∩
              ({x | x 1 ≤ ttbce_trapLine z_L z_R b d (x 0)} ∩
                ({x | 0 ≤ x 2} ∩ {x | x 2 ≤ 1})))) := by
        ext x; simp [ttbce_prism3D, ttbce_trapSetZT]; tauto
      rw [hEq]
      exact (isClosed_le continuous_const (hCont_coord 0)).inter
        ((isClosed_le (hCont_coord 0) continuous_const).inter
          ((isClosed_le (hContTrap a c) (hCont_coord 1)).inter
            ((isClosed_le (hCont_coord 1) (hContTrap b d)).inter
              ((isClosed_le continuous_const (hCont_coord 2)).inter
                (isClosed_le (hCont_coord 2) continuous_const)))))

    have hCl1 : IsClosed W₁ := (hClosedTrapPrism _ _ _ _).preimage (swapShiftAff (-1)).continuous_of_finiteDimensional
    have hCl2 : IsClosed W₂ := (hClosedTrapPrism _ _ _ _).preimage (swapShiftAff (-1)).continuous_of_finiteDimensional
    have hCl3 : IsClosed W₃ := (hClosedTrapPrism _ _ _ _).preimage (swapShiftAff 0).continuous_of_finiteDimensional
    have hCl4 : IsClosed W₄ := (hClosedTrapPrism _ _ _ _).preimage (swapShiftAff 0).continuous_of_finiteDimensional

    let b0 (z : ℝ) : ℝ := ttbce_trapLine z_L z_R u_bot v_bot z
    let bmid (z : ℝ) : ℝ := ttbce_trapLine z_L z_R u_top v_top z
    have hTrapPlus1 : ∀ z : ℝ, ttbce_trapLine z_L z_R (u_bot + 1) (v_bot + 1) z = b0 z + 1 := by
      intro z; dsimp [b0, ttbce_trapLine]; ring

    have hEqW1 : Set.EqOn (liftStrip2D Ψ_col)
        (fun p => liftStrip2D ψ_N (swapShiftAff (-1) p)) W₁ := by
      intro p hp
      rcases hp with ⟨⟨hz1, hz2, hlo, hhi⟩, _⟩
      change z_L ≤ p 1 at hz1; change p 1 ≤ z_R at hz2
      change b0 (p 1) ≤ p 0 - ((-1 : ℤ) : ℝ) at hlo
      change p 0 - ((-1 : ℤ) : ℝ) ≤ bmid (p 1) at hhi
      have hp1 : p 0 - ((-1 : ℤ) : ℝ) = p 0 + 1 := by push_cast; ring
      rw [hp1] at hlo hhi
      dsimp [liftStrip2D]
      rw [← hPer (p 0) (p 1), hEqN (p 1) ⟨hz1, hz2⟩ (p 0 + 1) hlo hhi]
      change BraidClosure.mkR3 (ψ_N (p 1, p 0 + 1)).1 (ψ_N (p 1, p 0 + 1)).2 (p 2) =
        BraidClosure.mkR3 (ψ_N (p 1, p 0 - ((-1 : ℤ) : ℝ))).1 (ψ_N (p 1, p 0 - ((-1 : ℤ) : ℝ))).2 (p 2)
      rw [hp1]

    have hEqW2 : Set.EqOn (liftStrip2D Ψ_col)
        (fun p => liftStrip2D ψ_S (swapShiftAff (-1) p)) W₂ := by
      intro p hp
      rcases hp with ⟨⟨hz1, hz2, hlo, hhi⟩, _⟩
      change z_L ≤ p 1 at hz1; change p 1 ≤ z_R at hz2
      change bmid (p 1) ≤ p 0 - ((-1 : ℤ) : ℝ) at hlo
      change p 0 - ((-1 : ℤ) : ℝ) ≤ ttbce_trapLine z_L z_R (u_bot + 1) (v_bot + 1) (p 1) at hhi
      have hp1 : p 0 - ((-1 : ℤ) : ℝ) = p 0 + 1 := by push_cast; ring
      rw [hp1] at hlo
      rw [hp1, hTrapPlus1] at hhi
      dsimp [liftStrip2D]
      rw [← hPer (p 0) (p 1), hEqS (p 1) ⟨hz1, hz2⟩ (p 0 + 1) hlo hhi]
      change BraidClosure.mkR3 (ψ_S (p 1, p 0 + 1)).1 (ψ_S (p 1, p 0 + 1)).2 (p 2) =
        BraidClosure.mkR3 (ψ_S (p 1, p 0 - ((-1 : ℤ) : ℝ))).1 (ψ_S (p 1, p 0 - ((-1 : ℤ) : ℝ))).2 (p 2)
      rw [hp1]

    have hEqW3 : Set.EqOn (liftStrip2D Ψ_col)
        (fun p => liftStrip2D ψ_N (swapShiftAff 0 p)) W₃ := by
      intro p hp
      rcases hp with ⟨⟨hz1, hz2, hlo, hhi⟩, _⟩
      change z_L ≤ p 1 at hz1; change p 1 ≤ z_R at hz2
      change b0 (p 1) ≤ p 0 - ((0 : ℤ) : ℝ) at hlo
      change p 0 - ((0 : ℤ) : ℝ) ≤ bmid (p 1) at hhi
      have hp0 : p 0 - ((0 : ℤ) : ℝ) = p 0 := by simp
      rw [hp0] at hlo hhi
      dsimp [liftStrip2D]
      rw [hEqN (p 1) ⟨hz1, hz2⟩ (p 0) hlo hhi]
      change BraidClosure.mkR3 (ψ_N (p 1, p 0)).1 (ψ_N (p 1, p 0)).2 (p 2) =
        BraidClosure.mkR3 (ψ_N (p 1, p 0 - ((0 : ℤ) : ℝ))).1 (ψ_N (p 1, p 0 - ((0 : ℤ) : ℝ))).2 (p 2)
      rw [hp0]

    have hEqW4 : Set.EqOn (liftStrip2D Ψ_col)
        (fun p => liftStrip2D ψ_S (swapShiftAff 0 p)) W₄ := by
      intro p hp
      rcases hp with ⟨⟨hz1, hz2, hlo, hhi⟩, _⟩
      change z_L ≤ p 1 at hz1; change p 1 ≤ z_R at hz2
      change bmid (p 1) ≤ p 0 - ((0 : ℤ) : ℝ) at hlo
      change p 0 - ((0 : ℤ) : ℝ) ≤ ttbce_trapLine z_L z_R (u_bot + 1) (v_bot + 1) (p 1) at hhi
      have hp0 : p 0 - ((0 : ℤ) : ℝ) = p 0 := by simp
      rw [hp0] at hlo
      rw [hp0, hTrapPlus1] at hhi
      dsimp [liftStrip2D]
      rw [hEqS (p 1) ⟨hz1, hz2⟩ (p 0) hlo hhi]
      change BraidClosure.mkR3 (ψ_S (p 1, p 0)).1 (ψ_S (p 1, p 0)).2 (p 2) =
        BraidClosure.mkR3 (ψ_S (p 1, p 0 - ((0 : ℤ) : ℝ))).1 (ψ_S (p 1, p 0 - ((0 : ℤ) : ℝ))).2 (p 2)
      rw [hp0]

    have hPA12 : IsPiecewiseAffineMapOn (W₁ ∪ W₂) (liftStrip2D Ψ_col) := by
      refine hPastePA hCl1 hCl2 (hDisjSep0 (fun z => bmid z - 1) ?_ ?_)
        (hPullPA (-1) hPA_N) (hPullPA (-1) hPA_S) hEqW1 hEqW2
      · intro p hp
        have hhi : p 0 - ((-1 : ℤ) : ℝ) ≤ bmid (p 1) := hp.1.2.2.2
        push_cast at hhi; linarith
      · intro p hp
        have hlo : bmid (p 1) ≤ p 0 - ((-1 : ℤ) : ℝ) := hp.1.2.2.1
        push_cast at hlo; linarith

    have hPA123 : IsPiecewiseAffineMapOn ((W₁ ∪ W₂) ∪ W₃) (liftStrip2D Ψ_col) := by
      refine hPastePA (hCl1.union hCl2) hCl3 (hDisjSep0 b0 ?_ ?_)
        hPA12 (hPullPA 0 hPA_N) (Set.eqOn_refl _ _) hEqW3
      · rintro p (hp1 | hp2)
        · have hhi : p 0 - ((-1 : ℤ) : ℝ) ≤ bmid (p 1) := hp1.1.2.2.2
          have hz1 : z_L ≤ p 1 := hp1.1.1
          have hz2 : p 1 ≤ z_R := hp1.1.2.1
          have hdz : 0 < z_R - z_L := sub_pos.mpr hzLR
          let α := (p 1 - z_L) / (z_R - z_L)
          have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr hz1) (le_of_lt hdz)
          have hα1 : α ≤ 1 := (div_le_one hdz).mpr (by linarith)
          have hmid_le : bmid (p 1) ≤ b0 (p 1) + 1 := by
            dsimp [bmid, b0, ttbce_trapLine]
            change (1 - α) * u_top + α * v_top ≤ (1 - α) * u_bot + α * v_bot + 1
            nlinarith
          push_cast at hhi; linarith
        · have hhi : p 0 - ((-1 : ℤ) : ℝ) ≤ ttbce_trapLine z_L z_R (u_bot + 1) (v_bot + 1) (p 1) := hp2.1.2.2.2
          rw [hTrapPlus1] at hhi; push_cast at hhi; linarith
      · intro p hp3
        have hlo : b0 (p 1) ≤ p 0 - ((0 : ℤ) : ℝ) := hp3.1.2.2.1
        simpa using hlo

    have hPA1234 : IsPiecewiseAffineMapOn (((W₁ ∪ W₂) ∪ W₃) ∪ W₄) (liftStrip2D Ψ_col) := by
      refine hPastePA ((hCl1.union hCl2).union hCl3) hCl4 (hDisjSep0 bmid ?_ ?_)
        hPA123 (hPullPA 0 hPA_S) (Set.eqOn_refl _ _) hEqW4
      · rintro p ((hp1 | hp2) | hp3)
        · have hhi : p 0 - ((-1 : ℤ) : ℝ) ≤ bmid (p 1) := hp1.1.2.2.2
          push_cast at hhi; linarith
        · have hhi : p 0 - ((-1 : ℤ) : ℝ) ≤ ttbce_trapLine z_L z_R (u_bot + 1) (v_bot + 1) (p 1) := hp2.1.2.2.2
          rw [hTrapPlus1] at hhi
          have hz1 : z_L ≤ p 1 := hp2.1.1
          have hz2 : p 1 ≤ z_R := hp2.1.2.1
          have hdz : 0 < z_R - z_L := sub_pos.mpr hzLR
          let α := (p 1 - z_L) / (z_R - z_L)
          have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr hz1) (le_of_lt hdz)
          have hα1 : α ≤ 1 := (div_le_one hdz).mpr (by linarith)
          have hb0_le : b0 (p 1) ≤ bmid (p 1) := by
            dsimp [bmid, b0, ttbce_trapLine]
            change (1 - α) * u_bot + α * v_bot ≤ (1 - α) * u_top + α * v_top
            nlinarith
          push_cast at hhi; linarith
        · have hhi : p 0 - ((0 : ℤ) : ℝ) ≤ bmid (p 1) := hp3.1.2.2.2
          simpa using hhi
      · intro p hp4
        have hlo : bmid (p 1) ≤ p 0 - ((0 : ℤ) : ℝ) := hp4.1.2.2.1
        simpa using hlo

    have hSubBox : stripBandBox3 z_L z_R ⊆ (((W₁ ∪ W₂) ∪ W₃) ∪ W₄) := by
      intro p ⟨hp0_lo, hp0_hi, hp1_lo, hp1_hi, hp2_lo, hp2_hi⟩
      have hdz : 0 < z_R - z_L := sub_pos.mpr hzLR
      let α : ℝ := (p 1 - z_L) / (z_R - z_L)
      have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr hp1_lo) (le_of_lt hdz)
      have hα1 : α ≤ 1 := (div_le_one hdz).mpr (by linarith)
      have hb0_ge0 : 0 ≤ b0 (p 1) := by
        dsimp [b0, ttbce_trapLine]
        exact add_nonneg (mul_nonneg (by linarith) hub0) (mul_nonneg hα0 hvb0)
      have hb0_lt1 : b0 (p 1) < 1 := by
        dsimp [b0, ttbce_trapLine]
        calc (1 - ((p 1 - z_L) / (z_R - z_L))) * u_bot + ((p 1 - z_L) / (z_R - z_L)) * v_bot
            = (1 - α) * u_bot + α * v_bot := rfl
          _ ≤ (1 - α) * max u_bot v_bot + α * max u_bot v_bot :=
              add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith))
                (mul_le_mul_of_nonneg_left (le_max_right _ _) hα0)
          _ = max u_bot v_bot := by ring
          _ < 1 := max_lt hub1 hvb1
      by_cases h1 : p 0 ≤ bmid (p 1) - 1
      · left; left; left
        refine ⟨⟨hp1_lo, hp1_hi, ?_, ?_⟩, hp2_lo, hp2_hi⟩
        · change b0 (p 1) ≤ p 0 - ((-1 : ℤ) : ℝ); push_cast; linarith
        · change p 0 - ((-1 : ℤ) : ℝ) ≤ bmid (p 1); push_cast; linarith
      · by_cases h2 : p 0 ≤ b0 (p 1)
        · left; left; right
          refine ⟨⟨hp1_lo, hp1_hi, ?_, ?_⟩, hp2_lo, hp2_hi⟩
          · change bmid (p 1) ≤ p 0 - ((-1 : ℤ) : ℝ); push_cast; linarith
          · change p 0 - ((-1 : ℤ) : ℝ) ≤ ttbce_trapLine z_L z_R (u_bot + 1) (v_bot + 1) (p 1)
            rw [hTrapPlus1]; push_cast; linarith
        · by_cases h3 : p 0 ≤ bmid (p 1)
          · left; right
            refine ⟨⟨hp1_lo, hp1_hi, ?_, ?_⟩, hp2_lo, hp2_hi⟩
            · change b0 (p 1) ≤ p 0 - ((0 : ℤ) : ℝ); simp; linarith
            · change p 0 - ((0 : ℤ) : ℝ) ≤ bmid (p 1); simp; linarith
          · right
            refine ⟨⟨hp1_lo, hp1_hi, ?_, ?_⟩, hp2_lo, hp2_hi⟩
            · change bmid (p 1) ≤ p 0 - ((0 : ℤ) : ℝ); simp; linarith
            · change p 0 - ((0 : ℤ) : ℝ) ≤ ttbce_trapLine z_L z_R (u_bot + 1) (v_bot + 1) (p 1)
              rw [hTrapPlus1]; simp; linarith

    let boxCell : PolyCell3 :=
      [(BraidClosure.mkR3 (-1) 0 0, 0), (BraidClosure.mkR3 1 0 0, 1),
       (BraidClosure.mkR3 0 (-1) 0, -z_L), (BraidClosure.mkR3 0 1 0, z_R),
       (BraidClosure.mkR3 0 0 (-1), 0), (BraidClosure.mkR3 0 0 1, 1)]
    have hBoxCellSet : polyCellSet boxCell = stripBandBox3 z_L z_R := by
      ext p
      simp only [polyCellSet, boxCell, List.mem_cons, List.not_mem_nil, or_false,
                 forall_eq_or_imp, forall_eq, hInner3, stripBandBox3, Set.mem_ofPred_eq]
      have c0 : (BraidClosure.mkR3 (-1) 0 0) 0 = -1 ∧ (BraidClosure.mkR3 (-1) 0 0) 1 = 0 ∧ (BraidClosure.mkR3 (-1) 0 0) 2 = 0 := ⟨rfl, rfl, rfl⟩
      have c1 : (BraidClosure.mkR3 1 0 0) 0 = 1 ∧ (BraidClosure.mkR3 1 0 0) 1 = 0 ∧ (BraidClosure.mkR3 1 0 0) 2 = 0 := ⟨rfl, rfl, rfl⟩
      have c2 : (BraidClosure.mkR3 0 (-1) 0) 0 = 0 ∧ (BraidClosure.mkR3 0 (-1) 0) 1 = -1 ∧ (BraidClosure.mkR3 0 (-1) 0) 2 = 0 := ⟨rfl, rfl, rfl⟩
      have c3 : (BraidClosure.mkR3 0 1 0) 0 = 0 ∧ (BraidClosure.mkR3 0 1 0) 1 = 1 ∧ (BraidClosure.mkR3 0 1 0) 2 = 0 := ⟨rfl, rfl, rfl⟩
      have c4 : (BraidClosure.mkR3 0 0 (-1)) 0 = 0 ∧ (BraidClosure.mkR3 0 0 (-1)) 1 = 0 ∧ (BraidClosure.mkR3 0 0 (-1)) 2 = -1 := ⟨rfl, rfl, rfl⟩
      have c5 : (BraidClosure.mkR3 0 0 1) 0 = 0 ∧ (BraidClosure.mkR3 0 0 1) 1 = 0 ∧ (BraidClosure.mkR3 0 0 1) 2 = 1 := ⟨rfl, rfl, rfl⟩
      rw [c0.1, c0.2.1, c0.2.2, c1.1, c1.2.1, c1.2.2, c2.1, c2.2.1, c2.2.2,
          c3.1, c3.2.1, c3.2.2, c4.1, c4.2.1, c4.2.2, c5.1, c5.2.1, c5.2.2]
      constructor <;> intro h
      · exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2.1],
               by linarith [h.2.2.2.1], by linarith [h.2.2.2.2.1], by linarith [h.2.2.2.2.2]⟩
      · exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2.1],
               by linarith [h.2.2.2.1], by linarith [h.2.2.2.2.1], by linarith [h.2.2.2.2.2]⟩

    have hBoxPart : IsPolyCellPartition (stripBandBox3 z_L z_R) [boxCell] := by
      refine ⟨?_, ?_, ?_⟩
      · intro H hH
        rcases List.mem_singleton.mp hH with rfl
        rw [hBoxCellSet]
        let U : Set R3 := {p : R3 | 0 < p 0 ∧ p 0 < 1 ∧ z_L < p 1 ∧ p 1 < z_R ∧ 0 < p 2 ∧ p 2 < 1}
        have hOpenU : IsOpen U :=
          (isOpen_lt continuous_const (hCont_coord 0)).inter
            ((isOpen_lt (hCont_coord 0) continuous_const).inter
              ((isOpen_lt continuous_const (hCont_coord 1)).inter
                ((isOpen_lt (hCont_coord 1) continuous_const).inter
                  ((isOpen_lt continuous_const (hCont_coord 2)).inter
                    (isOpen_lt (hCont_coord 2) continuous_const)))))
        have hSubU : U ⊆ stripBandBox3 z_L z_R :=
          fun p hp => ⟨le_of_lt hp.1, le_of_lt hp.2.1, le_of_lt hp.2.2.1,
                       le_of_lt hp.2.2.2.1, le_of_lt hp.2.2.2.2.1, le_of_lt hp.2.2.2.2.2⟩
        refine ⟨BraidClosure.mkR3 (1 / 2) ((z_L + z_R) / 2) (1 / 2), mem_interior.mpr ⟨U, hSubU, hOpenU, ?_⟩⟩
        change (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ z_L < (z_L + z_R) / 2 ∧
               (z_L + z_R) / 2 < z_R ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1
        exact ⟨by norm_num, by norm_num, by linarith, by linarith, by norm_num, by norm_num⟩
      · intro i j hij
        have hi : i.val < 1 := by simp
        have hj : j.val < 1 := by simp
        exact absurd (Fin.ext (by omega)) hij
      · ext p
        simp only [List.mem_singleton, exists_eq_left, hBoxCellSet, Set.mem_ofPred_eq]

    exact hPAOpen.2.2.1 (((W₁ ∪ W₂) ∪ W₃) ∪ W₄) (stripBandBox3 z_L z_R) [boxCell]
      (liftStrip2D Ψ_col) hPA1234 hSubBox hBoxPart

  
  
  
  classical
  intro hPAOpen hWind hMeisters z_L z_R u_N u_S v_N v_S Q_N Q_S γ_L γ_R hzLR hValid
  rcases hValid with ⟨huN, huS, hvN, hvS, hPerγ, hAffLN, hAffLS, hAffRN, hAffRS,
    hQN_def, hQS_def, hSimpleQN, hSimpleQS, hWindQN, hWindQS, hBridgeSpec⟩

  have huN0 : 0 < u_N.length := by linarith [huN.1]
  have huNL : u_N.length - 1 < u_N.length := by omega
  have huS0 : 0 < u_S.length := by linarith [huS.1]
  have huSL : u_S.length - 1 < u_S.length := by omega
  have hvN0 : 0 < v_N.length := by linarith [hvN.1]
  have hvNL : v_N.length - 1 < v_N.length := by omega
  have hvS0 : 0 < v_S.length := by linarith [hvS.1]
  have hvSL : v_S.length - 1 < v_S.length := by omega

  let u_bot := u_N[u_N.length - 1]'huNL
  let u_top := u_N[0]'huN0
  let v_bot := v_N[0]'hvN0
  let v_top := v_N[v_N.length - 1]'hvNL
  let S_bot := segment ℝ (γ_L u_bot) (γ_R v_bot)
  let S_top := segment ℝ (γ_L u_top) (γ_R v_top)

  rcases hBridgeSpec huN0 huNL huS0 huSL hvN0 hvNL hvS0 hvSL with
    ⟨hubot0, hubot1, huS_last, huS_first, hvbot0, hvbot1, hvS_first, hvS_last,
     _hDisjBridges, _hDisjBotOpen, _hDisjTopOpen, hInterSub⟩

  let T_N := subdivTrapPoly z_L z_R u_N v_N
  let T_S := subdivTrapPoly z_L z_R u_S v_S

  obtain ⟨hubot_lt_utop, hvbot_lt_vtop, hSimpTN, hWitTN, hFilledTN⟩ :=
    hS2 hWind hMeisters z_L z_R u_N v_N hzLR huN hvN huN0 huNL hvN0 hvNL
  obtain ⟨hutop_lt_ubot1_raw, hvtop_lt_vbot1_raw, hSimpTS, hWitTS, hFilledTS_raw⟩ :=
    hS2 hWind hMeisters z_L z_R u_S v_S hzLR huS hvS huS0 huSL hvS0 hvSL

  have hutop_lt_ubot1 : u_top < u_bot + 1 := by
    simpa [huS_last, huS_first] using hutop_lt_ubot1_raw
  have hvtop_lt_vbot1 : v_top < v_bot + 1 := by
    simpa [hvS_first, hvS_last] using hvtop_lt_vbot1_raw
  have hFilledTS : filledPoly2D T_S = ttbce_trapSetZT z_L z_R u_top (u_bot + 1) v_top (v_bot + 1) := by
    simpa [huS_last, huS_first, hvS_first, hvS_last] using hFilledTS_raw

  obtain ⟨hLenN, hEvalN⟩ :=
    hS4 z_L z_R u_N v_N γ_L γ_R T_N Q_N rfl hQN_def hzLR huN hvN hAffLN hAffRN
  obtain ⟨hLenS, hEvalS⟩ :=
    hS4 z_L z_R u_S v_S γ_L γ_R T_S Q_S rfl hQS_def hzLR huS hvS hAffLS hAffRS

  obtain ⟨ψ_N, hBijN_raw, _, hEdgeN, hPA_N_raw⟩ :=
    hS3 hPAOpen hMeisters T_N Q_N hLenN hSimpTN hSimpleQN hWitTN hWindQN
  obtain ⟨ψ_S, hBijS_raw, _, hEdgeS, hPA_S_raw⟩ :=
    hS3 hPAOpen hMeisters T_S Q_S hLenS hSimpTS hSimpleQS hWitTS hWindQS

  have hBijN : Set.BijOn ψ_N (ttbce_trapSetZT z_L z_R u_bot u_top v_bot v_top) (filledPoly2D Q_N) := by
    rwa [← hFilledTN]
  have hPA_N : IsPiecewiseAffineMapOn (ttbce_prism3D (ttbce_trapSetZT z_L z_R u_bot u_top v_bot v_top))
      (liftStrip2D ψ_N) := by
    rwa [← hFilledTN]
  have hBijS : Set.BijOn ψ_S (ttbce_trapSetZT z_L z_R u_top (u_bot + 1) v_top (v_bot + 1))
      (filledPoly2D Q_S) := by
    rwa [← hFilledTS]
  have hPA_S : IsPiecewiseAffineMapOn
      (ttbce_prism3D (ttbce_trapSetZT z_L z_R u_top (u_bot + 1) v_top (v_bot + 1))) (liftStrip2D ψ_S) := by
    rwa [← hFilledTS]

  obtain ⟨hNL, hNR, hNBot, hNTop⟩ := hEvalN ψ_N hEdgeN huN0 huNL hvN0 hvNL
  obtain ⟨hSL_raw, hSR_raw, hSBot_raw, hSTop_raw⟩ := hEvalS ψ_S hEdgeS huS0 huSL hvS0 hvSL

  have hSL : ∀ θ ∈ Set.Icc u_top (u_bot + 1), ψ_S (z_L, θ) = γ_L θ := by
    simpa [huS_last, huS_first] using hSL_raw
  have hSR : ∀ θ ∈ Set.Icc v_top (v_bot + 1), ψ_S (z_R, θ) = γ_R θ := by
    simpa [hvS_first, hvS_last] using hSR_raw
  have hSBot : ∀ z ∈ Set.Icc z_L z_R,
      let α := (z - z_L) / (z_R - z_L)
      ψ_S (z, ttbce_trapLine z_L z_R u_top v_top z) = (1 - α) • γ_L u_top + α • γ_R v_top := by
    simpa [huS_last, hvS_first] using hSBot_raw
  have hSTop : ∀ z ∈ Set.Icc z_L z_R,
      let α := (z - z_L) / (z_R - z_L)
      ψ_S (z, ttbce_trapLine z_L z_R (u_bot + 1) (v_bot + 1) z) =
        (1 - α) • γ_L (u_bot + 1) + α • γ_R (v_bot + 1) := by
    simpa [huS_first, hvS_last] using hSTop_raw

  have hdz : 0 < z_R - z_L := sub_pos.mpr hzLR
  have hdz_ne : z_R - z_L ≠ 0 := ne_of_gt hdz

  let b0 : ℝ → ℝ := fun z => ttbce_trapLine z_L z_R u_bot v_bot z
  let b_mid : ℝ → ℝ := fun z => ttbce_trapLine z_L z_R u_top v_top z

  have hb1_eq : ∀ z : ℝ, ttbce_trapLine z_L z_R (u_bot + 1) (v_bot + 1) z = b0 z + 1 := by
    intro z; dsimp [b0, ttbce_trapLine]; ring
  have hb0_zL : b0 z_L = u_bot := by simp [b0, ttbce_trapLine]
  have hb0_zR : b0 z_R = v_bot := by dsimp [b0, ttbce_trapLine]; field_simp [hdz_ne]; ring
  have hbmid_zL : b_mid z_L = u_top := by simp [b_mid, ttbce_trapLine]
  have hbmid_zR : b_mid z_R = v_top := by dsimp [b_mid, ttbce_trapLine]; field_simp [hdz_ne]; ring

  have hTrapLtGen : ∀ {a₁ c₁ a₂ c₂ : ℝ}, a₁ < a₂ → c₁ < c₂ → ∀ z ∈ Set.Icc z_L z_R,
      ttbce_trapLine z_L z_R a₁ c₁ z < ttbce_trapLine z_L z_R a₂ c₂ z := by
    intro a₁ c₁ a₂ c₂ ha hc z hz
    dsimp [ttbce_trapLine]
    let α := (z - z_L) / (z_R - z_L)
    have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr hz.1) (le_of_lt hdz)
    have hα1 : α ≤ 1 := (div_le_one hdz).mpr (by linarith [hz.2])
    change (1 - α) * a₁ + α * c₁ < (1 - α) * a₂ + α * c₂
    rcases eq_or_lt_of_le hα0 with h0 | hpos
    · rw [← h0]; linarith
    · have h1 : (1 - α) * a₁ ≤ (1 - α) * a₂ :=
        mul_le_mul_of_nonneg_left (le_of_lt ha) (by linarith)
      have h2 : α * c₁ < α * c₂ := mul_lt_mul_of_pos_left hc hpos
      linarith

  have hb0_lt_bmid : ∀ z ∈ Set.Icc z_L z_R, b0 z < b_mid z :=
    hTrapLtGen hubot_lt_utop hvbot_lt_vtop
  have hbmid_lt_b1 : ∀ z ∈ Set.Icc z_L z_R, b_mid z < b0 z + 1 := by
    intro z hz
    rw [← hb1_eq z]
    exact hTrapLtGen hutop_lt_ubot1 hvtop_lt_vbot1 z hz

  have hSeam1 : ∀ z ∈ Set.Icc z_L z_R, ψ_N (z, b_mid z) = ψ_S (z, b_mid z) := by
    intro z hz
    dsimp [b_mid]
    rw [hNTop z hz, hSBot z hz]

  have hSeam2 : ∀ z ∈ Set.Icc z_L z_R, ψ_S (z, b0 z + 1) = ψ_N (z, b0 z) := by
    intro z hz
    rw [← hb1_eq z, hSTop z hz, (hPerγ u_bot).1, (hPerγ v_bot).2]
    exact (hNBot z hz).symm

  have hPerInt : ∀ (g : ℝ → ℝ × ℝ), (∀ t : ℝ, g (t + 1) = g t) →
      ∀ (k : ℤ) (t : ℝ), g (t + (k : ℝ)) = g t := by
    intro g hg k
    have hNat : ∀ (n : ℕ) (t : ℝ), g (t + (n : ℝ)) = g t := by
      intro n
      induction n with
      | zero => intro t; simp
      | succ n ih =>
        intro t
        have hstep : t + ((n + 1 : ℕ) : ℝ) = (t + (n : ℝ)) + 1 := by push_cast; ring
        rw [hstep, hg, ih]
    rcases k with n | n
    · intro t; exact hNat n t
    · intro t
      have hstep : (t + (Int.negSucc n : ℝ)) + ((n + 1 : ℕ) : ℝ) = t := by push_cast; ring
      calc g (t + (Int.negSucc n : ℝ))
          = g ((t + (Int.negSucc n : ℝ)) + ((n + 1 : ℕ) : ℝ)) := (hNat (n + 1) _).symm
        _ = g t := congrArg g hstep

  let Ψ_fund : ℝ × ℝ → ℝ × ℝ := fun p =>
    if p.1 ≤ b_mid p.2 then ψ_N (p.2, p.1) else ψ_S (p.2, p.1)

  let Ψ_col : ℝ × ℝ → ℝ × ℝ := fun p =>
    let k : ℤ := Int.floor (p.1 - b0 p.2)
    Ψ_fund (p.1 - (k : ℝ), p.2)

  have hFloorAdd1 : ∀ x : ℝ, Int.floor (x + 1) = Int.floor x + 1 := by
    intro x
    exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith [Int.floor_le x],
      by push_cast; linarith [Int.lt_floor_add_one x]⟩

  have hFloorZero : ∀ x : ℝ, 0 ≤ x → x < 1 → Int.floor x = 0 := by
    intro x hx0 hx1
    exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩

  have hPerCol : ∀ θ z : ℝ, Ψ_col (θ + 1, z) = Ψ_col (θ, z) := by
    intro θ z
    dsimp [Ψ_col]
    have hsh : θ + 1 - b0 z = (θ - b0 z) + 1 := by ring
    rw [hsh, hFloorAdd1]
    have harg : θ + 1 - ((Int.floor (θ - b0 z) + 1 : ℤ) : ℝ) =
        θ - (Int.floor (θ - b0 z) : ℝ) := by push_cast; ring
    rw [harg]

  have hEqN : ∀ z ∈ Set.Icc z_L z_R, ∀ θ : ℝ,
      b0 z ≤ θ → θ ≤ b_mid z → Ψ_col (θ, z) = ψ_N (z, θ) := by
    intro z hz θ hlo hhi
    have hlt1 : θ < b0 z + 1 := lt_of_le_of_lt hhi (hbmid_lt_b1 z hz)
    have hfl : Int.floor (θ - b0 z) = 0 := hFloorZero _ (by linarith) (by linarith)
    dsimp [Ψ_col]
    rw [hfl]
    simp only [Int.cast_zero, sub_zero]
    dsimp [Ψ_fund]
    rw [if_pos hhi]

  have hEqS : ∀ z ∈ Set.Icc z_L z_R, ∀ θ : ℝ,
      b_mid z ≤ θ → θ ≤ b0 z + 1 → Ψ_col (θ, z) = ψ_S (z, θ) := by
    intro z hz θ hlo hhi
    rcases eq_or_lt_of_le hlo with rfl | hgt
    · rw [hEqN z hz (b_mid z) (le_of_lt (hb0_lt_bmid z hz)) le_rfl, hSeam1 z hz]
    · rcases eq_or_lt_of_le hhi with rfl | hlt1
      · rw [hPerCol (b0 z) z, hEqN z hz (b0 z) le_rfl (le_of_lt (hb0_lt_bmid z hz)),
            (hSeam2 z hz).symm]
      · have hb0_lt : b0 z < θ := lt_trans (hb0_lt_bmid z hz) hgt
        have hfl : Int.floor (θ - b0 z) = 0 := hFloorZero _ (by linarith) (by linarith)
        dsimp [Ψ_col]
        rw [hfl]
        simp only [Int.cast_zero, sub_zero]
        dsimp [Ψ_fund]
        rw [if_neg (not_le.mpr hgt)]

  have hzL_mem : z_L ∈ Set.Icc z_L z_R := ⟨le_rfl, le_of_lt hzLR⟩
  have hzR_mem : z_R ∈ Set.Icc z_L z_R := ⟨le_of_lt hzLR, le_rfl⟩

  have hPerColInt : ∀ (k : ℤ) (θ z : ℝ), Ψ_col (θ + (k : ℝ), z) = Ψ_col (θ, z) :=
    fun k θ z => hPerInt (fun t => Ψ_col (t, z)) (fun t => hPerCol t z) k θ

  have hBdry : ∀ θ : ℝ, Ψ_col (θ, z_L) = γ_L θ ∧ Ψ_col (θ, z_R) = γ_R θ := by
    intro θ
    constructor
    · let k : ℤ := Int.floor (θ - u_bot)
      let θ' : ℝ := θ - (k : ℝ)
      have hθ_eq : θ = θ' + (k : ℝ) := by dsimp [θ']; ring
      have hlo : u_bot ≤ θ' := by dsimp [θ', k]; linarith [Int.floor_le (θ - u_bot)]
      have hhi : θ' < u_bot + 1 := by dsimp [θ', k]; linarith [Int.lt_floor_add_one (θ - u_bot)]
      rw [hθ_eq, hPerColInt k θ' z_L, hPerInt γ_L (fun t => (hPerγ t).1) k θ']
      rcases le_or_gt θ' u_top with hle | hgt
      · rw [hEqN z_L hzL_mem θ' (by simpa [hb0_zL] using hlo) (by simpa [hbmid_zL] using hle)]
        exact hNL θ' ⟨hlo, hle⟩
      · rw [hEqS z_L hzL_mem θ' (by simpa [hbmid_zL] using le_of_lt hgt)
              (by simpa [hb0_zL] using le_of_lt hhi)]
        exact hSL θ' ⟨le_of_lt hgt, le_of_lt hhi⟩
    · let k : ℤ := Int.floor (θ - v_bot)
      let θ' : ℝ := θ - (k : ℝ)
      have hθ_eq : θ = θ' + (k : ℝ) := by dsimp [θ']; ring
      have hlo : v_bot ≤ θ' := by dsimp [θ', k]; linarith [Int.floor_le (θ - v_bot)]
      have hhi : θ' < v_bot + 1 := by dsimp [θ', k]; linarith [Int.lt_floor_add_one (θ - v_bot)]
      rw [hθ_eq, hPerColInt k θ' z_R, hPerInt γ_R (fun t => (hPerγ t).2) k θ']
      rcases le_or_gt θ' v_top with hle | hgt
      · rw [hEqN z_R hzR_mem θ' (by simpa [hb0_zR] using hlo) (by simpa [hbmid_zR] using hle)]
        exact hNR θ' ⟨hlo, hle⟩
      · rw [hEqS z_R hzR_mem θ' (by simpa [hbmid_zR] using le_of_lt hgt)
              (by simpa [hb0_zR] using le_of_lt hhi)]
        exact hSR θ' ⟨le_of_lt hgt, le_of_lt hhi⟩

  have hContain : ∀ θ : ℝ, ∀ z ∈ Set.Icc z_L z_R,
      Ψ_col (θ, z) ∈ filledPoly2D Q_N ∪ filledPoly2D Q_S := by
    intro θ z hz
    let k : ℤ := Int.floor (θ - b0 z)
    let θ' : ℝ := θ - (k : ℝ)
    have hlo : b0 z ≤ θ' := by dsimp [θ', k]; linarith [Int.floor_le (θ - b0 z)]
    have hhi : θ' < b0 z + 1 := by dsimp [θ', k]; linarith [Int.lt_floor_add_one (θ - b0 z)]
    change Ψ_fund (θ', z) ∈ _
    dsimp [Ψ_fund]
    split_ifs with hle
    · left
      exact hBijN.mapsTo ⟨hz.1, hz.2, hlo, hle⟩
    · right
      have hgt : b_mid z < θ' := not_le.mp hle
      exact hBijS.mapsTo ⟨hz.1, hz.2, le_of_lt hgt, by rw [hb1_eq z]; exact le_of_lt hhi⟩

  have hNoCross : ∀ z₁ ∈ Set.Icc z_L z_R, ∀ z₂ ∈ Set.Icc z_L z_R,
      ∀ t₁ t₂ : ℝ, b0 z₁ ≤ t₁ → t₁ ≤ b_mid z₁ → b_mid z₂ < t₂ → t₂ < b0 z₂ + 1 →
      ψ_N (z₁, t₁) ≠ ψ_S (z₂, t₂) := by
    intro z₁ hz₁ z₂ hz₂ t₁ t₂ ht₁_lo ht₁_hi ht₂_lo ht₂_hi hEq
    have hmemN : (z₁, t₁) ∈ ttbce_trapSetZT z_L z_R u_bot u_top v_bot v_top :=
      ⟨hz₁.1, hz₁.2, ht₁_lo, ht₁_hi⟩
    have hmemS : (z₂, t₂) ∈ ttbce_trapSetZT z_L z_R u_top (u_bot + 1) v_top (v_bot + 1) :=
      ⟨hz₂.1, hz₂.2, le_of_lt ht₂_lo, by rw [hb1_eq z₂]; exact le_of_lt ht₂_hi⟩
    have hy_inter : ψ_S (z₂, t₂) ∈ filledPoly2D Q_N ∩ filledPoly2D Q_S :=
      ⟨hEq ▸ hBijN.mapsTo hmemN, hBijS.mapsTo hmemS⟩
    rcases hInterSub hy_inter with hbot | htop
    · rcases hbot with ⟨α, β, hα, hβ, hαβ, hy_seg⟩
      have hα_eq : α = 1 - β := by linarith
      let z_star : ℝ := (1 - β) * z_L + β * z_R
      have hz_star : z_star ∈ Set.Icc z_L z_R := by
        refine ⟨?_, ?_⟩
        · dsimp [z_star]; nlinarith
        · dsimp [z_star]; nlinarith
      have hβ_ratio : (z_star - z_L) / (z_R - z_L) = β := by
        dsimp [z_star]; field_simp [hdz_ne]; ring
      have hψS_star : ψ_S (z_star, b0 z_star + 1) = ψ_S (z₂, t₂) := by
        rw [hSeam2 z_star hz_star]
        have hnb := hNBot z_star hz_star
        dsimp only at hnb
        rw [hβ_ratio] at hnb
        change ψ_N (z_star, b0 z_star) = _ at hnb
        rw [hnb, ← hα_eq, hy_seg]
      have hmem_star : (z_star, b0 z_star + 1) ∈
          ttbce_trapSetZT z_L z_R u_top (u_bot + 1) v_top (v_bot + 1) :=
        ⟨hz_star.1, hz_star.2, le_of_lt (hbmid_lt_b1 z_star hz_star),
         by rw [hb1_eq z_star]⟩
      have hinj := hBijS.injOn hmem_star hmemS hψS_star
      have hz_eq : z_star = z₂ := congrArg Prod.fst hinj
      have ht_eq : b0 z_star + 1 = t₂ := congrArg Prod.snd hinj
      rw [hz_eq] at ht_eq
      linarith
    · rcases htop with ⟨α, β, hα, hβ, hαβ, hy_seg⟩
      have hα_eq : α = 1 - β := by linarith
      let z_star : ℝ := (1 - β) * z_L + β * z_R
      have hz_star : z_star ∈ Set.Icc z_L z_R := by
        refine ⟨?_, ?_⟩
        · dsimp [z_star]; nlinarith
        · dsimp [z_star]; nlinarith
      have hβ_ratio : (z_star - z_L) / (z_R - z_L) = β := by
        dsimp [z_star]; field_simp [hdz_ne]; ring
      have hψS_star : ψ_S (z_star, b_mid z_star) = ψ_S (z₂, t₂) := by
        have hsb := hSBot z_star hz_star
        dsimp only at hsb
        rw [hβ_ratio] at hsb
        change ψ_S (z_star, b_mid z_star) = _ at hsb
        rw [hsb, ← hα_eq, hy_seg]
      have hmem_star : (z_star, b_mid z_star) ∈
          ttbce_trapSetZT z_L z_R u_top (u_bot + 1) v_top (v_bot + 1) :=
        ⟨hz_star.1, hz_star.2, le_rfl,
         by rw [hb1_eq z_star]; exact le_of_lt (hbmid_lt_b1 z_star hz_star)⟩
      have hinj := hBijS.injOn hmem_star hmemS hψS_star
      have hz_eq : z_star = z₂ := congrArg Prod.fst hinj
      have ht_eq : b_mid z_star = t₂ := congrArg Prod.snd hinj
      rw [hz_eq] at ht_eq
      linarith

  have hInjMod1 : ∀ θ₁ θ₂ : ℝ, ∀ z₁ ∈ Set.Icc z_L z_R, ∀ z₂ ∈ Set.Icc z_L z_R,
      Ψ_col (θ₁, z₁) = Ψ_col (θ₂, z₂) →
      z₁ = z₂ ∧ ∃ k : ℤ, θ₁ - θ₂ = (k : ℝ) := by
    intro θ₁ θ₂ z₁ hz₁ z₂ hz₂ hEq
    let k₁ : ℤ := Int.floor (θ₁ - b0 z₁)
    let t₁ : ℝ := θ₁ - (k₁ : ℝ)
    let k₂ : ℤ := Int.floor (θ₂ - b0 z₂)
    let t₂ : ℝ := θ₂ - (k₂ : ℝ)
    have ht₁_lo : b0 z₁ ≤ t₁ := by dsimp [t₁, k₁]; linarith [Int.floor_le (θ₁ - b0 z₁)]
    have ht₁_hi : t₁ < b0 z₁ + 1 := by dsimp [t₁, k₁]; linarith [Int.lt_floor_add_one (θ₁ - b0 z₁)]
    have ht₂_lo : b0 z₂ ≤ t₂ := by dsimp [t₂, k₂]; linarith [Int.floor_le (θ₂ - b0 z₂)]
    have ht₂_hi : t₂ < b0 z₂ + 1 := by dsimp [t₂, k₂]; linarith [Int.lt_floor_add_one (θ₂ - b0 z₂)]
    change Ψ_fund (t₁, z₁) = Ψ_fund (t₂, z₂) at hEq
    dsimp [Ψ_fund] at hEq
    split_ifs at hEq with h1 h2 h2
    · have hinj := hBijN.injOn ⟨hz₁.1, hz₁.2, ht₁_lo, h1⟩ ⟨hz₂.1, hz₂.2, ht₂_lo, h2⟩ hEq
      have ht_eq : t₁ = t₂ := congrArg Prod.snd hinj
      refine ⟨congrArg Prod.fst hinj, k₁ - k₂, ?_⟩
      push_cast
      dsimp [t₁, t₂] at ht_eq
      linarith
    · exact False.elim (hNoCross z₁ hz₁ z₂ hz₂ t₁ t₂ ht₁_lo h1 (not_le.mp h2) ht₂_hi hEq)
    · exact False.elim (hNoCross z₂ hz₂ z₁ hz₁ t₂ t₁ ht₂_lo h2 (not_le.mp h1) ht₁_hi hEq.symm)
    · have hinj := hBijS.injOn
        ⟨hz₁.1, hz₁.2, le_of_lt (not_le.mp h1), by rw [hb1_eq z₁]; exact le_of_lt ht₁_hi⟩
        ⟨hz₂.1, hz₂.2, le_of_lt (not_le.mp h2), by rw [hb1_eq z₂]; exact le_of_lt ht₂_hi⟩ hEq
      have ht_eq : t₁ = t₂ := congrArg Prod.snd hinj
      refine ⟨congrArg Prod.fst hinj, k₁ - k₂, ?_⟩
      push_cast
      dsimp [t₁, t₂] at ht_eq
      linarith

  have hAvoid : ∀ θ : ℝ, ∀ z ∈ Set.Ioo z_L z_R,
      Ψ_col (θ, z) ∉ γ_L '' Set.univ ∧ Ψ_col (θ, z) ∉ γ_R '' Set.univ := by
    intro θ z hz
    have hz_cc : z ∈ Set.Icc z_L z_R := ⟨le_of_lt hz.1, le_of_lt hz.2⟩
    constructor
    · rintro ⟨t, _, ht⟩
      have hEq : Ψ_col (θ, z) = Ψ_col (t, z_L) := by rw [← ht, (hBdry t).1]
      have hz_eq := (hInjMod1 θ t z hz_cc z_L hzL_mem hEq).1
      linarith [hz.1]
    · rintro ⟨t, _, ht⟩
      have hEq : Ψ_col (θ, z) = Ψ_col (t, z_R) := by rw [← ht, (hBdry t).2]
      have hz_eq := (hInjMod1 θ t z hz_cc z_R hzR_mem hEq).1
      linarith [hz.2]

  have hPA_col : IsPiecewiseAffineMapOn (stripBandBox3 z_L z_R) (liftStrip2D Ψ_col) :=
    hS5 hPAOpen z_L z_R u_bot u_top v_bot v_top ψ_N ψ_S Ψ_col hzLR
      hubot0 hubot_lt_utop hutop_lt_ubot1 hubot1
      hvbot0 hvbot_lt_vtop hvtop_lt_vbot1 hvbot1
      hPA_N hPA_S hPerCol hEqN hEqS

  exact ⟨Ψ_col, hPerCol, hBdry, hContain, hAvoid, hInjMod1, hPA_col⟩


theorem periodic_pa_curve_bijection_and_grid_subdiv : WindingEngineSpec →
    ∀ (ts : List ℝ) (γ : ℝ → ℝ × ℝ),
      3 ≤ ts.length →
      (∀ h0 : 0 < ts.length, ts[0]'h0 = 0) →
      (∀ i : ℕ, ∀ hi : i + 1 < ts.length, ts[i]'(Nat.lt_of_succ_lt hi) < ts[i + 1]'hi) →
      (∀ t ∈ ts, t < 1) →
      (∀ θ : ℝ, γ (θ + 1) = γ θ) →
      (∀ i : Fin ts.length, ∀ α ∈ Set.Icc (0 : ℝ) 1,
        let t₀ := ts[i.val]'i.isLt
        let t₁ := if h : i.val + 1 < ts.length then ts[i.val + 1]'h else 1
        γ ((1 - α) * t₀ + α * t₁) = (1 - α) • γ t₀ + α • γ t₁) →
      IsSimplePoly2D (ts.map γ) →
      γ '' Set.univ = polyEdgeSet2D (ts.map γ) ∧
      (∀ p ∈ polyEdgeSet2D (ts.map γ), ∃ t ∈ Set.Ico (0 : ℝ) 1, γ t = p) ∧
      (∀ θ₁ θ₂ : ℝ, γ θ₁ = γ θ₂ ↔ ∃ k : ℤ, θ₁ - θ₂ = (k : ℝ)) ∧
      (∀ t_E t_W : ℝ,
        0 ≤ t_E → t_E < 1 → t_E < t_W → t_W < t_E + 1 →
        let pts_N := tbpGridPts ts t_E t_W
        let pts_S := tbpGridPts ts t_W (t_E + 1)
        IsStrictlyAscList pts_N ∧
        IsStrictlyAscList pts_S ∧
        IsStrictlyDescList pts_N.reverse ∧
        IsStrictlyDescList pts_S.reverse ∧
        (∀ (hN0 : 0 < pts_N.length) (hNL : pts_N.length - 1 < pts_N.length),
          pts_N[0]'hN0 = t_E ∧ pts_N[pts_N.length - 1]'hNL = t_W) ∧
        (∀ (hS0 : 0 < pts_S.length) (hSL : pts_S.length - 1 < pts_S.length),
          pts_S[0]'hS0 = t_W ∧ pts_S[pts_S.length - 1]'hSL = t_E + 1) ∧
        IsAffineOnListSegs pts_N γ ∧
        IsAffineOnListSegs pts_S γ ∧
        IsAffineOnListSegs pts_N.reverse γ ∧
        IsAffineOnListSegs pts_S.reverse γ ∧
        IsOpenSimpleChain2D (pts_N.map γ) ∧
        IsOpenSimpleChain2D (pts_S.map γ) ∧
        IsOpenSimpleChain2D (pts_N.reverse.map γ) ∧
        IsOpenSimpleChain2D (pts_S.reverse.map γ) ∧
        openChainSet2D (pts_N.map γ) = γ '' Set.Icc t_E t_W ∧
        openChainSet2D (pts_S.map γ) = γ '' Set.Icc t_W (t_E + 1) ∧
        openChainSet2D (pts_N.reverse.map γ) = γ '' Set.Icc t_E t_W ∧
        openChainSet2D (pts_S.reverse.map γ) = γ '' Set.Icc t_W (t_E + 1) ∧
        (∀ x : ℝ × ℝ,
          chainCross (pts_N.map γ) x + chainCross (pts_S.map γ) x = wRay (ts.map γ) x) ∧
        (∀ x : ℝ × ℝ,
          chainCross (pts_N.reverse.map γ) x + chainCross (pts_S.reverse.map γ) x =
            -wRay (ts.map γ) x)) :=
by
  classical
  intro hWind ts γ hts3 hts0 hts_mono hts_lt1 hPer hAff hSimp
  let P : List (ℝ × ℝ) := ts.map γ
  have h0_pos : 0 < ts.length := by omega
  have hPlen : P.length = ts.length := List.length_map _
  have hP0_pos : 0 < P.length := by omega

  
  
  
  have hGetEq : ∀ {α : Type} (xs : List α) {j₁ j₂ : ℕ}
      (h₁ : j₁ < xs.length) (h₂ : j₂ < xs.length),
      j₁ = j₂ → xs[j₁]'h₁ = xs[j₂]'h₂ := by
    rintro _ _ _ _ h₁ _ rfl
    rfl

  have hRevGet : ∀ {α : Type} (xs : List α) {k r : ℕ}
      (hk : k < xs.reverse.length) (hr : r < xs.length),
      xs.length - 1 - k = r → xs.reverse[k]'hk = xs[r]'hr := by
    intro _ xs k r hk hr hidx
    rw [List.getElem_reverse]
    exact hGetEq xs _ hr hidx

  have hListMono : ∀ (L : List ℝ),
      (∀ i : ℕ, ∀ hi : i + 1 < L.length, L[i]'(Nat.lt_of_succ_lt hi) < L[i + 1]'hi) →
      ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i < j → L[i]'hi < L[j]'hj := by
    intro L hStep i j hi hj hij
    induction j with
    | zero => omega
    | succ j ih =>
        rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt | rfl
        · exact lt_trans (ih (Nat.lt_of_succ_lt hj) hlt) (hStep j hj)
        · exact hStep i hj

  have hListMonoLe : ∀ (L : List ℝ),
      (∀ i : ℕ, ∀ hi : i + 1 < L.length, L[i]'(Nat.lt_of_succ_lt hi) < L[i + 1]'hi) →
      ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i ≤ j → L[i]'hi ≤ L[j]'hj := by
    intro L hStep i j hi hj hij
    rcases lt_or_eq_of_le hij with hlt | heq
    · exact le_of_lt (hListMono L hStep i j hi hj hlt)
    · rw [hGetEq L hi hj heq]

  have hTakeCons₂ : ∀ (xs : List ℝ) (k : ℕ) (hk : k + 1 < xs.length),
      xs = xs.take k ++ xs[k]'(Nat.lt_of_succ_lt hk) :: xs[k + 1]'hk :: xs.drop (k + 2) := by
    intro xs k
    induction k generalizing xs with
    | zero =>
        intro hk
        rcases xs with _ | ⟨x₀, _ | ⟨x₁, rest⟩⟩
        · simp at hk
        · simp at hk
        · rfl
    | succ k ih =>
        intro hk
        rcases xs with _ | ⟨x₀, rest⟩
        · simp at hk
        · simp only [List.length_cons] at hk
          have hk' : k + 1 < rest.length := by omega
          exact congrArg (x₀ :: ·) (ih rest hk')

  have hSumFinRangeEq : ∀ {M N : ℕ}, M = N →
      ∀ (f : Fin M → ℤ) (g : Fin N → ℤ),
      (∀ (k : ℕ) (hkM : k < M) (hkN : k < N), f ⟨k, hkM⟩ = g ⟨k, hkN⟩) →
      ((List.finRange M).map f).sum = ((List.finRange N).map g).sum := by
    rintro M _ rfl f g hfg
    congr 1
    exact List.map_congr_left (fun i _ => hfg i.val i.isLt i.isLt)

  
  
  
  have h0_mem_ts : (0 : ℝ) ∈ ts := by
    rw [← hts0 h0_pos]
    exact List.getElem_mem h0_pos

  have hts_bounds : ∀ s ∈ ts, 0 ≤ s ∧ s < 1 := by
    intro s hs
    rcases List.mem_iff_getElem.mp hs with ⟨k, hk, rfl⟩
    have h0le : 0 ≤ ts[k]'hk := by
      rw [← hts0 h0_pos]
      exact hListMonoLe ts hts_mono 0 k h0_pos hk (Nat.zero_le k)
    exact ⟨h0le, hts_lt1 _ hs⟩

  have hts_pair : ts.Pairwise (· < ·) :=
    List.pairwise_iff_getElem.mpr (fun i j hi hj hij => hListMono ts hts_mono i j hi hj hij)

  have hPer_nat : ∀ (m : ℕ) (θ : ℝ), γ (θ + (m : ℝ)) = γ θ := by
    intro m
    induction m with
    | zero => intro θ; simp
    | succ m ih =>
        intro θ
        have hadd : θ + ((m + 1 : ℕ) : ℝ) = (θ + (m : ℝ)) + 1 := by push_cast; ring
        rw [hadd, hPer, ih θ]

  have hPer_int : ∀ (k : ℤ) (θ : ℝ), γ (θ + (k : ℝ)) = γ θ := by
    intro k θ
    rcases k with m | m
    · exact_mod_cast hPer_nat m θ
    · have hcast : (Int.negSucc m : ℝ) = -((m + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast]
      have hback := hPer_nat (m + 1) (θ + -((m + 1 : ℕ) : ℝ))
      have hcancel : θ + -((m + 1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ) = θ := by ring
      rw [hcancel] at hback
      exact hback.symm

  let t₀_of : Fin ts.length → ℝ := fun i => ts[i.val]'i.isLt
  let t₁_of : Fin ts.length → ℝ :=
    fun i => if h : i.val + 1 < ts.length then ts[i.val + 1]'h else 1

  have ht₀_lt_t₁ : ∀ i : Fin ts.length, t₀_of i < t₁_of i := by
    intro i
    dsimp only [t₀_of, t₁_of]
    split_ifs with h
    · exact hts_mono i.val h
    · exact hts_lt1 _ (List.getElem_mem _)

  have hCurVert : ∀ (i : Fin ts.length) (hi : i.val < P.length),
      P[i.val]'hi = γ (t₀_of i) := by
    intro i hi
    simp only [P, List.getElem_map, t₀_of]

  have hNextVert : ∀ (i : Fin ts.length) (hmod : (i.val + 1) % P.length < P.length),
      P[(i.val + 1) % P.length]'hmod = γ (t₁_of i) := by
    intro i hmod
    dsimp only [t₁_of]
    by_cases h : i.val + 1 < ts.length
    · rw [dite_eq_left h]
      have hmod_eq : (i.val + 1) % P.length = i.val + 1 := by
        rw [hPlen]
        exact Nat.mod_eq_of_lt h
      have hi1P : i.val + 1 < P.length := by omega
      rw [hGetEq P hmod hi1P hmod_eq]
      simp only [P, List.getElem_map]
    · rw [dite_eq_right h]
      have hi_eq : i.val + 1 = P.length := by omega
      have hmod_eq : (i.val + 1) % P.length = 0 := by rw [hi_eq, Nat.mod_self]
      rw [hGetEq P hmod hP0_pos hmod_eq]
      simp only [P, List.getElem_map, hts0 h0_pos]
      simpa using (hPer 0).symm

  have hBin : ∀ u ∈ Set.Ico (0 : ℝ) 1,
      ∃ i : Fin ts.length, ∃ α ∈ Set.Ico (0 : ℝ) 1,
        u = (1 - α) * t₀_of i + α * t₁_of i ∧
        γ u = (1 - α) • γ (t₀_of i) + α • γ (t₁_of i) := by
    rintro u ⟨hu0, hu1⟩
    let S_u : Finset (Fin ts.length) :=
      Finset.univ.filter (fun j : Fin ts.length => ts[j.val]'j.isLt ≤ u)
    have h0_in : (⟨0, h0_pos⟩ : Fin ts.length) ∈ S_u := by
      simp only [S_u, Finset.mem_filter, Finset.mem_univ, true_and, hts0 h0_pos]
      exact hu0
    obtain ⟨i, hi_mem, hi_max⟩ := Finset.exists_max_image S_u (fun j => j.val) ⟨_, h0_in⟩
    have ht₀_le : t₀_of i ≤ u := (Finset.mem_filter.mp hi_mem).2
    have hu_lt_t₁ : u < t₁_of i := by
      dsimp only [t₁_of]
      split_ifs with h
      · by_contra hnot
        have hle : ts[i.val + 1]'h ≤ u := not_lt.mp hnot
        have hip1 : (⟨i.val + 1, h⟩ : Fin ts.length) ∈ S_u :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
        have hbad : i.val + 1 ≤ i.val := hi_max ⟨i.val + 1, h⟩ hip1
        omega
      · exact hu1
    have hpos : 0 < t₁_of i - t₀_of i := sub_pos.mpr (ht₀_lt_t₁ i)
    have hne : t₁_of i - t₀_of i ≠ 0 := ne_of_gt hpos
    let α : ℝ := (u - t₀_of i) / (t₁_of i - t₀_of i)
    have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr ht₀_le) (le_of_lt hpos)
    have hα1 : α < 1 := (div_lt_one hpos).mpr (by linarith)
    have hu_eq : (1 - α) * t₀_of i + α * t₁_of i = u := by
      dsimp only [α]
      field_simp [hne]
      ring
    refine ⟨i, α, ⟨hα0, hα1⟩, hu_eq.symm, ?_⟩
    rw [← hu_eq]
    exact hAff i α ⟨hα0, le_of_lt hα1⟩

  have hUniv : γ '' Set.univ = polyEdgeSet2D P := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨θ, _, rfl⟩
      let m : ℤ := Int.floor θ
      let u : ℝ := θ - (m : ℝ)
      have hu_mem : u ∈ Set.Ico (0 : ℝ) 1 :=
        ⟨by dsimp only [u, m]; linarith [Int.floor_le θ],
         by dsimp only [u, m]; linarith [Int.lt_floor_add_one θ]⟩
      have hγ_eq : γ θ = γ u := by
        have hθ : θ = u + (m : ℝ) := by dsimp only [u]; ring
        conv_lhs => rw [hθ]
        exact hPer_int m u
      rw [hγ_eq]
      obtain ⟨i, α, ⟨hα0, hα1⟩, _, hγu⟩ := hBin u hu_mem
      rw [hγu]
      let k : Fin P.length := ⟨i.val, by omega⟩
      refine Set.mem_iUnion.mpr ⟨k, ?_⟩
      change (1 - α) • γ (t₀_of i) + α • γ (t₁_of i) ∈
        segment ℝ (P[i.val]'k.isLt)
          (P[(i.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))
      rw [hCurVert i k.isLt, hNextVert i]
      exact ⟨1 - α, α, by linarith, hα0, by ring, rfl⟩
    · intro p hp
      rcases Set.mem_iUnion.mp hp with ⟨k, hk_seg⟩
      let i : Fin ts.length := ⟨k.val, by omega⟩
      have hk_seg' : p ∈ segment ℝ (P[i.val]'k.isLt)
          (P[(i.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) := hk_seg
      rw [hCurVert i k.isLt, hNextVert i] at hk_seg'
      rcases hk_seg' with ⟨a, b, ha, hb, hab, rfl⟩
      have ha_eq : a = 1 - b := by linarith
      rw [ha_eq, ← hAff i b ⟨hb, by linarith⟩]
      exact ⟨_, Set.mem_univ _, rfl⟩

  have hPreIco : ∀ p ∈ polyEdgeSet2D P, ∃ t ∈ Set.Ico (0 : ℝ) 1, γ t = p := by
    intro p hp
    rw [← hUniv] at hp
    rcases hp with ⟨θ, _, rfl⟩
    let m : ℤ := Int.floor θ
    let t : ℝ := θ - (m : ℝ)
    refine ⟨t, ⟨by dsimp only [t, m]; linarith [Int.floor_le θ],
      by dsimp only [t, m]; linarith [Int.lt_floor_add_one θ]⟩, ?_⟩
    have hθ : θ = t + (m : ℝ) := by dsimp only [t]; ring
    conv_rhs => rw [hθ]
    exact (hPer_int m t).symm

  have hInjIco : Set.InjOn γ (Set.Ico (0 : ℝ) 1) := by
    intro u₁ hu₁ u₂ hu₂ hEq
    obtain ⟨i₁, α₁, ⟨hα₁0, hα₁1⟩, hu₁_eq, hγu₁⟩ := hBin u₁ hu₁
    obtain ⟨i₂, α₂, ⟨hα₂0, hα₂1⟩, hu₂_eq, hγu₂⟩ := hBin u₂ hu₂
    let k₁ : Fin P.length := ⟨i₁.val, by omega⟩
    let k₂ : Fin P.length := ⟨i₂.val, by omega⟩
    let a₁ : ℝ × ℝ := P[k₁.val]'k₁.isLt
    let b₁ : ℝ × ℝ := P[(k₁.val + 1) % P.length]'(Nat.mod_lt _ hP0_pos)
    let a₂ : ℝ × ℝ := P[k₂.val]'k₂.isLt
    let b₂ : ℝ × ℝ := P[(k₂.val + 1) % P.length]'(Nat.mod_lt _ hP0_pos)
    have ha₁ : a₁ = γ (t₀_of i₁) := hCurVert i₁ k₁.isLt
    have hb₁ : b₁ = γ (t₁_of i₁) := hNextVert i₁ _
    have ha₂ : a₂ = γ (t₀_of i₂) := hCurVert i₂ k₂.isLt
    have hb₂ : b₂ = γ (t₁_of i₂) := hNextVert i₂ _
    have hp₁ : γ u₁ = (1 - α₁) • a₁ + α₁ • b₁ := by rw [ha₁, hb₁]; exact hγu₁
    have hp₂ : γ u₂ = (1 - α₂) • a₂ + α₂ • b₂ := by rw [ha₂, hb₂]; exact hγu₂
    have hmem₁ : γ u₁ ∈ segment ℝ a₁ b₁ := by
      rw [hp₁]
      exact ⟨1 - α₁, α₁, by linarith, hα₁0, by ring, rfl⟩
    have hmem₂ : γ u₁ ∈ segment ℝ a₂ b₂ := by
      rw [hEq, hp₂]
      exact ⟨1 - α₂, α₂, by linarith, hα₂0, by ring, rfl⟩
    have hne_b₁ : γ u₁ ≠ b₁ := by
      intro hpb
      rw [hp₁] at hpb
      have h1 := congrArg Prod.fst hpb
      have h2 := congrArg Prod.snd hpb
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
      have hm1 : (1 - α₁) * (a₁.1 - b₁.1) = 0 := by linarith
      have hm2 : (1 - α₁) * (a₁.2 - b₁.2) = 0 := by linarith
      have h1α_ne : 1 - α₁ ≠ 0 := by linarith
      have hab_eq : a₁ = b₁ := by
        ext
        · rcases mul_eq_zero.mp hm1 with hc | hc
          · exact absurd hc h1α_ne
          · linarith
        · rcases mul_eq_zero.mp hm2 with hc | hc
          · exact absurd hc h1α_ne
          · linarith
      exact hSimp.2.1 k₁ hab_eq
    have hne_b₂ : γ u₁ ≠ b₂ := by
      intro hpb
      rw [hEq, hp₂] at hpb
      have h1 := congrArg Prod.fst hpb
      have h2 := congrArg Prod.snd hpb
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
      have hm1 : (1 - α₂) * (a₂.1 - b₂.1) = 0 := by linarith
      have hm2 : (1 - α₂) * (a₂.2 - b₂.2) = 0 := by linarith
      have h1α_ne : 1 - α₂ ≠ 0 := by linarith
      have hab_eq : a₂ = b₂ := by
        ext
        · rcases mul_eq_zero.mp hm1 with hc | hc
          · exact absurd hc h1α_ne
          · linarith
        · rcases mul_eq_zero.mp hm2 with hc | hc
          · exact absurd hc h1α_ne
          · linarith
      exact hSimp.2.1 k₂ hab_eq
    by_cases hk_eq : k₁.val = k₂.val
    · have hi_eq : i₁ = i₂ := Fin.ext hk_eq
      subst hi_eq
      have hcomb : (1 - α₁) • a₁ + α₁ • b₁ = (1 - α₂) • a₁ + α₂ • b₁ := by
        rw [← hp₁, ← hp₂, hEq]
      have h1 := congrArg Prod.fst hcomb
      have h2 := congrArg Prod.snd hcomb
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
      have hm1 : (α₁ - α₂) * (b₁.1 - a₁.1) = 0 := by linarith
      have hm2 : (α₁ - α₂) * (b₁.2 - a₁.2) = 0 := by linarith
      have hα_eq : α₁ = α₂ := by
        by_contra hα_ne
        have hd_ne : α₁ - α₂ ≠ 0 := sub_ne_zero.mpr hα_ne
        have hab_eq : a₁ = b₁ := by
          ext
          · rcases mul_eq_zero.mp hm1 with hc | hc
            · exact absurd hc hd_ne
            · linarith
          · rcases mul_eq_zero.mp hm2 with hc | hc
            · exact absurd hc hd_ne
            · linarith
        exact hSimp.2.1 k₁ hab_eq
      rw [hu₁_eq, hu₂_eq, hα_eq]
    · by_cases hk_next₁ : (k₁.val + 1) % P.length = k₂.val
      · exfalso
        have ha₂_eq : a₂ = b₁ := hGetEq P k₂.isLt _ hk_next₁.symm
        have hmod₂ : (k₂.val + 1) % P.length = (k₁.val + 2) % P.length := by
          rw [← hk_next₁, Nat.mod_add_mod]
        have hb₂_eq : b₂ = P[(k₁.val + 2) % P.length]'(Nat.mod_lt _ hP0_pos) :=
          hGetEq P _ _ hmod₂
        have hmem₂' : γ u₁ ∈ segment ℝ b₁
            (P[(k₁.val + 2) % P.length]'(Nat.mod_lt _ hP0_pos)) := by
          rwa [← ha₂_eq, ← hb₂_eq]
        have hin : γ u₁ = b₁ := hSimp.2.2.1 k₁ ⟨hmem₁, hmem₂'⟩
        exact hne_b₁ hin
      · by_cases hk_next₂ : (k₂.val + 1) % P.length = k₁.val
        · exfalso
          have ha₁_eq : a₁ = b₂ := hGetEq P k₁.isLt _ hk_next₂.symm
          have hmod₁ : (k₁.val + 1) % P.length = (k₂.val + 2) % P.length := by
            rw [← hk_next₂, Nat.mod_add_mod]
          have hb₁_eq : b₁ = P[(k₂.val + 2) % P.length]'(Nat.mod_lt _ hP0_pos) :=
            hGetEq P _ _ hmod₁
          have hmem₁' : γ u₁ ∈ segment ℝ b₂
              (P[(k₂.val + 2) % P.length]'(Nat.mod_lt _ hP0_pos)) := by
            rwa [← ha₁_eq, ← hb₁_eq]
          have hin : γ u₁ = b₂ := hSimp.2.2.1 k₂ ⟨hmem₂, hmem₁'⟩
          exact hne_b₂ hin
        · exfalso
          have hDisj := hSimp.2.2.2 k₁ k₂ hk_eq hk_next₁ hk_next₂
          exact Set.disjoint_left.mp hDisj hmem₁ hmem₂

  have hMod1 : ∀ θ₁ θ₂ : ℝ, γ θ₁ = γ θ₂ ↔ ∃ k : ℤ, θ₁ - θ₂ = (k : ℝ) := by
    intro θ₁ θ₂
    constructor
    · intro hEq
      let m₁ : ℤ := Int.floor θ₁
      let u₁ : ℝ := θ₁ - (m₁ : ℝ)
      let m₂ : ℤ := Int.floor θ₂
      let u₂ : ℝ := θ₂ - (m₂ : ℝ)
      have hu₁ : u₁ ∈ Set.Ico (0 : ℝ) 1 :=
        ⟨by dsimp only [u₁, m₁]; linarith [Int.floor_le θ₁],
         by dsimp only [u₁, m₁]; linarith [Int.lt_floor_add_one θ₁]⟩
      have hu₂ : u₂ ∈ Set.Ico (0 : ℝ) 1 :=
        ⟨by dsimp only [u₂, m₂]; linarith [Int.floor_le θ₂],
         by dsimp only [u₂, m₂]; linarith [Int.lt_floor_add_one θ₂]⟩
      have hγ₁ : γ u₁ = γ θ₁ := by
        have hθ : θ₁ = u₁ + (m₁ : ℝ) := by dsimp only [u₁]; ring
        conv_rhs => rw [hθ]
        exact (hPer_int m₁ u₁).symm
      have hγ₂ : γ u₂ = γ θ₂ := by
        have hθ : θ₂ = u₂ + (m₂ : ℝ) := by dsimp only [u₂]; ring
        conv_rhs => rw [hθ]
        exact (hPer_int m₂ u₂).symm
      have hu_eq : u₁ = u₂ := hInjIco hu₁ hu₂ (by rw [hγ₁, hEq, ← hγ₂])
      refine ⟨m₁ - m₂, ?_⟩
      push_cast
      dsimp only [u₁, u₂] at hu_eq
      linarith
    · rintro ⟨k, hk⟩
      have hθ : θ₁ = θ₂ + (k : ℝ) := by linarith
      rw [hθ, hPer_int k θ₂]

  have hInjOfLtOne : ∀ {a b : ℝ}, b - a < 1 → Set.InjOn γ (Set.Icc a b) := by
    intro a b hlt u hu v hv hEq
    obtain ⟨k, hk⟩ := (hMod1 u v).mp hEq
    have hlo_r : (-1 : ℝ) < (k : ℝ) := by linarith [hu.1, hu.2, hv.1, hv.2]
    have hhi_r : (k : ℝ) < (1 : ℝ) := by linarith [hu.1, hu.2, hv.1, hv.2]
    have hlo : (-1 : ℤ) < k := by exact_mod_cast hlo_r
    have hhi : k < (1 : ℤ) := by exact_mod_cast hhi_r
    have hk0 : k = 0 := by omega
    rw [hk0] at hk
    push_cast at hk
    linarith

  
  
  
  have hCrossNil : ∀ x : ℝ × ℝ, chainCross [] x = 0 := by
    intro x
    simp [chainCross]

  have hCrossSing : ∀ (p x : ℝ × ℝ), chainCross [p] x = 0 := by
    intro p x
    simp [chainCross]

  have hCrossCons₂ : ∀ (p q : ℝ × ℝ) (rest : List (ℝ × ℝ)) (x : ℝ × ℝ),
      chainCross (p :: q :: rest) x = edgeCrossInt p q x + chainCross (q :: rest) x := by
    intro p q rest x
    unfold chainCross
    change ((List.finRange (rest.length + 1)).map (fun i =>
      edgeCrossInt
        ((p :: q :: rest)[i.val]'(Nat.lt_of_lt_of_le i.isLt (by simp)))
        ((p :: q :: rest)[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt)) x)).sum =
      edgeCrossInt p q x +
        ((List.finRange rest.length).map (fun i =>
          edgeCrossInt
            ((q :: rest)[i.val]'(Nat.lt_of_lt_of_le i.isLt (by simp)))
            ((q :: rest)[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt)) x)).sum
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]
    rfl

  have hCrossSplit : ∀ (M₁ : List (ℝ × ℝ)) (p : ℝ × ℝ) (M₂ : List (ℝ × ℝ)) (x : ℝ × ℝ),
      chainCross (M₁ ++ p :: M₂) x = chainCross (M₁ ++ [p]) x + chainCross (p :: M₂) x := by
    intro M₁ p M₂ x
    induction M₁ with
    | nil =>
        simp only [List.nil_append, hCrossSing, zero_add]
    | cons a M₁' ih =>
        cases M₁' with
        | nil =>
            simp only [List.cons_append, List.nil_append, hCrossCons₂, hCrossSing, add_zero]
        | cons b rest =>
            simp only [List.cons_append] at ih ⊢
            rw [hCrossCons₂, hCrossCons₂, ih]
            omega

  have hCrossRev : ∀ (C : List (ℝ × ℝ)) (x : ℝ × ℝ),
      chainCross C.reverse x = -chainCross C x := by
    intro C x
    induction C with
    | nil =>
        simp [hCrossNil]
    | cons p C' ih =>
        cases C' with
        | nil =>
            simp [hCrossSing]
        | cons q rest =>
            have hrev1 : (p :: q :: rest).reverse = rest.reverse ++ q :: [p] := by
              simp [List.reverse_cons, List.append_assoc]
            have hrev2 : (q :: rest).reverse = rest.reverse ++ [q] := List.reverse_cons
            rw [hrev1, hCrossSplit, ← hrev2, ih, hCrossCons₂ q p [] x, hCrossSing,
              add_zero, hWind.1 p q x, hCrossCons₂]
            omega

  have hCrossInsertMid : ∀ (M₁ : List (ℝ × ℝ)) (p m q : ℝ × ℝ) (M₂ : List (ℝ × ℝ)) (x : ℝ × ℝ),
      m ∈ segment ℝ p q →
      chainCross (M₁ ++ p :: m :: q :: M₂) x = chainCross (M₁ ++ p :: q :: M₂) x := by
    intro M₁ p m q M₂ x hm
    rw [hCrossSplit M₁ p (m :: q :: M₂) x, hCrossSplit M₁ p (q :: M₂) x,
      hCrossCons₂ p m (q :: M₂) x, hCrossCons₂ m q M₂ x, hCrossCons₂ p q M₂ x]
    have hsub := hWind.2.1 p q m x hm
    omega

  
  
  
  have hRevOpenSet : ∀ C : List (ℝ × ℝ), openChainSet2D C.reverse = openChainSet2D C := by
    intro C
    ext p
    simp only [openChainSet2D, Set.mem_iUnion, List.length_reverse]
    constructor
    · rintro ⟨i, hi, hp⟩
      let r : ℕ := C.length - 2 - i
      have hr : r + 1 < C.length := by omega
      have h0 : C.reverse[i]'(Nat.lt_of_succ_lt (by simpa using hi)) = C[r + 1]'hr :=
        hRevGet C _ hr (by omega)
      have h1 : C.reverse[i + 1]'(by simpa using hi) = C[r]'(Nat.lt_of_succ_lt hr) :=
        hRevGet C _ (Nat.lt_of_succ_lt hr) (by omega)
      rw [h0, h1, segment_symm ℝ] at hp
      exact ⟨r, hr, hp⟩
    · rintro ⟨r, hr, hp⟩
      let i : ℕ := C.length - 2 - r
      have hi : i + 1 < C.length := by omega
      have h0 : C.reverse[i]'(Nat.lt_of_succ_lt (by simpa using hi)) = C[r + 1]'hr :=
        hRevGet C _ hr (by omega)
      have h1 : C.reverse[i + 1]'(by simpa using hi) = C[r]'(Nat.lt_of_succ_lt hr) :=
        hRevGet C _ (Nat.lt_of_succ_lt hr) (by omega)
      refine ⟨i, hi, ?_⟩
      rw [h0, h1, segment_symm ℝ]
      exact hp

  have hRevSimpleChain : ∀ C : List (ℝ × ℝ),
      IsOpenSimpleChain2D C → IsOpenSimpleChain2D C.reverse := by
    intro C hC
    refine ⟨by simp [hC.1], ?_, ?_, ?_⟩
    · intro i hi
      simp only [List.length_reverse] at hi
      let r : ℕ := C.length - 2 - i
      have hr : r + 1 < C.length := by omega
      rw [hRevGet C _ hr (by omega), hRevGet C _ (Nat.lt_of_succ_lt hr) (by omega)]
      exact (hC.2.1 r hr).symm
    · intro i hi
      simp only [List.length_reverse] at hi
      let k : ℕ := C.length - 3 - i
      have hk : k + 2 < C.length := by omega
      have hk1 : k + 1 < C.length := Nat.lt_of_succ_lt hk
      have hk0 : k < C.length := Nat.lt_of_succ_lt hk1
      rw [hRevGet C _ hk (by omega), hRevGet C _ hk1 (by omega), hRevGet C _ hk0 (by omega),
        segment_symm ℝ (C[k + 2]'hk) (C[k + 1]'hk1),
        segment_symm ℝ (C[k + 1]'hk1) (C[k]'hk0), Set.inter_comm]
      exact hC.2.2.1 k hk
    · intro i j hi hj hij
      simp only [List.length_reverse] at hi hj
      let r_j : ℕ := C.length - 2 - j
      let r_i : ℕ := C.length - 2 - i
      have hr_j : r_j + 1 < C.length := by omega
      have hr_i : r_i + 1 < C.length := by omega
      have hlt_r : r_j + 1 < r_i := by omega
      rw [hRevGet C _ hr_i (by omega), hRevGet C _ (Nat.lt_of_succ_lt hr_i) (by omega),
        hRevGet C _ hr_j (by omega), hRevGet C _ (Nat.lt_of_succ_lt hr_j) (by omega),
        segment_symm ℝ (C[r_i + 1]'hr_i) (C[r_i]'(Nat.lt_of_succ_lt hr_i)),
        segment_symm ℝ (C[r_j + 1]'hr_j) (C[r_j]'(Nat.lt_of_succ_lt hr_j))]
      exact (hC.2.2.2 r_j r_i hr_j hr_i hlt_r).symm

  have hAscChainProps : ∀ (L : List ℝ) (a b : ℝ),
      IsStrictlyAscList L →
      (∀ (h0 : 0 < L.length) (hL : L.length - 1 < L.length),
        L[0]'h0 = a ∧ L[L.length - 1]'hL = b) →
      IsAffineOnListSegs L γ →
      Set.InjOn γ (Set.Icc a b) →
      IsStrictlyDescList L.reverse ∧
      IsAffineOnListSegs L.reverse γ ∧
      IsOpenSimpleChain2D (L.map γ) ∧
      IsOpenSimpleChain2D (L.reverse.map γ) ∧
      openChainSet2D (L.map γ) = γ '' Set.Icc a b ∧
      openChainSet2D (L.reverse.map γ) = γ '' Set.Icc a b := by
    intro L a b hAsc hEnd hAffL hInj
    have hL2 : 2 ≤ L.length := hAsc.1
    have hLpos : 0 < L.length := by omega
    have hLlast : L.length - 1 < L.length := by omega
    obtain ⟨hL0, hLL⟩ := hEnd hLpos hLlast
    have hElemIn : ∀ (k : ℕ) (hk : k < L.length), L[k]'hk ∈ Set.Icc a b := by
      intro k hk
      refine ⟨?_, ?_⟩
      · rw [← hL0]
        exact hListMonoLe L hAsc.2 0 k hLpos hk (Nat.zero_le k)
      · rw [← hLL]
        exact hListMonoLe L hAsc.2 k (L.length - 1) hk hLlast (by omega)
    have hDescRev : IsStrictlyDescList L.reverse := by
      refine ⟨by simp [hL2], fun i hi => ?_⟩
      simp only [List.length_reverse] at hi
      let r : ℕ := L.length - 2 - i
      have hr : r + 1 < L.length := by omega
      rw [hRevGet L _ (Nat.lt_of_succ_lt hr) (by omega), hRevGet L _ hr (by omega)]
      exact hAsc.2 r hr
    have hAffRev : IsAffineOnListSegs L.reverse γ := by
      intro i hi α hα
      simp only [List.length_reverse] at hi
      let r : ℕ := L.length - 2 - i
      have hr : r + 1 < L.length := by omega
      dsimp only
      rw [hRevGet L _ hr (by omega), hRevGet L _ (Nat.lt_of_succ_lt hr) (by omega)]
      let β : ℝ := 1 - α
      have hβ : β ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [β]; linarith [hα.2], by dsimp [β]; linarith [hα.1]⟩
      have harg : (1 - α) * (L[r + 1]'hr) + α * (L[r]'(Nat.lt_of_succ_lt hr)) =
          (1 - β) * (L[r]'(Nat.lt_of_succ_lt hr)) + β * (L[r + 1]'hr) := by
        dsimp [β]
        ring
      rw [harg, hAffL r hr β hβ]
      have h1β : 1 - β = α := by dsimp [β]; ring
      rw [h1β, add_comm]
    have hSubSeg : ∀ (i : ℕ) (hi : i + 1 < L.length),
        segment ℝ (γ (L[i]'(Nat.lt_of_succ_lt hi))) (γ (L[i + 1]'hi)) =
          γ '' Set.Icc (L[i]'(Nat.lt_of_succ_lt hi)) (L[i + 1]'hi) := by
      intro i hi
      let u := L[i]'(Nat.lt_of_succ_lt hi)
      let v := L[i + 1]'hi
      have huv : u < v := hAsc.2 i hi
      refine Set.Subset.antisymm ?_ ?_
      · rintro _ ⟨c, d, hc, hd, hcd, rfl⟩
        have hc_eq : c = 1 - d := by linarith
        rw [hc_eq, ← hAffL i hi d ⟨hd, by linarith⟩]
        refine ⟨(1 - d) * u + d * v, ⟨?_, ?_⟩, rfl⟩
        · calc u = (1 - d) * u + d * u := by ring
            _ ≤ (1 - d) * u + d * v :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_of_lt huv) hd)
        · calc (1 - d) * u + d * v
              ≤ (1 - d) * v + d * v :=
                add_le_add (mul_le_mul_of_nonneg_left (le_of_lt huv) (by linarith)) le_rfl
            _ = v := by ring
      · rintro _ ⟨t, ⟨htu, htv⟩, rfl⟩
        have hpos : 0 < v - u := sub_pos.mpr huv
        have hne : v - u ≠ 0 := ne_of_gt hpos
        let α : ℝ := (t - u) / (v - u)
        have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr htu) (le_of_lt hpos)
        have hα1 : α ≤ 1 := (div_le_one hpos).mpr (by linarith)
        have ht_eq : (1 - α) * u + α * v = t := by
          dsimp [α]
          field_simp [hne]
          ring
        rw [← ht_eq, hAffL i hi α ⟨hα0, hα1⟩]
        exact ⟨1 - α, α, by linarith, hα0, by ring, rfl⟩
    have hSetFwd : openChainSet2D (L.map γ) = γ '' Set.Icc a b := by
      refine Set.Subset.antisymm ?_ ?_
      · intro p hp
        simp only [openChainSet2D, Set.mem_iUnion, List.length_map, List.getElem_map] at hp
        rcases hp with ⟨i, hi, hp_seg⟩
        rw [hSubSeg i hi] at hp_seg
        rcases hp_seg with ⟨t, ⟨ht_lo, ht_hi⟩, rfl⟩
        have hlo_ab := (hElemIn i (Nat.lt_of_succ_lt hi)).1
        have hhi_ab := (hElemIn (i + 1) hi).2
        exact ⟨t, ⟨le_trans hlo_ab ht_lo, le_trans ht_hi hhi_ab⟩, rfl⟩
      · rintro _ ⟨t, ⟨hta, htb⟩, rfl⟩
        simp only [openChainSet2D, Set.mem_iUnion, List.length_map, List.getElem_map]
        rcases lt_or_eq_of_le htb with hlt_b | hteq
        · let S_t : Finset (Fin L.length) :=
            Finset.univ.filter (fun j : Fin L.length => L[j.val]'j.isLt ≤ t)
          have h0_in : (⟨0, hLpos⟩ : Fin L.length) ∈ S_t := by
            simp only [S_t, Finset.mem_filter, Finset.mem_univ, true_and, hL0]
            exact hta
          obtain ⟨j, hj_mem, hj_max⟩ := Finset.exists_max_image S_t (fun j => j.val) ⟨_, h0_in⟩
          have hLj_le : L[j.val]'j.isLt ≤ t := (Finset.mem_filter.mp hj_mem).2
          have hj1 : j.val + 1 < L.length := by
            by_contra hnot
            have hj_eq : j.val = L.length - 1 := by omega
            have hb_le : b ≤ t := by
              rw [← hLL, ← hGetEq L j.isLt hLlast hj_eq]
              exact hLj_le
            linarith
          have ht_lt : t < L[j.val + 1]'hj1 := by
            by_contra hnot
            have hle : L[j.val + 1]'hj1 ≤ t := not_lt.mp hnot
            have hmem1 : (⟨j.val + 1, hj1⟩ : Fin L.length) ∈ S_t :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
            have hbad : j.val + 1 ≤ j.val := hj_max ⟨j.val + 1, hj1⟩ hmem1
            omega
          refine ⟨j.val, hj1, ?_⟩
          rw [hSubSeg j.val hj1]
          exact ⟨t, ⟨hLj_le, le_of_lt ht_lt⟩, rfl⟩
        · rw [hteq]
          let i : ℕ := L.length - 2
          have hi : i + 1 < L.length := by omega
          refine ⟨i, hi, ?_⟩
          rw [hSubSeg i hi]
          have hi1_eq : L[i + 1]'hi = b := by
            rw [hGetEq L hi hLlast (by omega)]
            exact hLL
          have hi_le : L[i]'(Nat.lt_of_succ_lt hi) ≤ b :=
            (hElemIn i (Nat.lt_of_succ_lt hi)).2
          exact ⟨b, ⟨hi_le, le_of_eq hi1_eq.symm⟩, rfl⟩
    have hChainFwd : IsOpenSimpleChain2D (L.map γ) := by
      refine ⟨by simp [hL2], ?_, ?_, ?_⟩
      · intro i hi
        simp only [List.length_map] at hi
        simp only [List.getElem_map]
        intro hEq
        have heq_t := hInj (hElemIn i (Nat.lt_of_succ_lt hi)) (hElemIn (i + 1) hi) hEq
        linarith [hAsc.2 i hi]
      · intro i hi
        simp only [List.length_map] at hi
        have hi1 : i + 1 < L.length := Nat.lt_of_succ_lt hi
        have hi0 : i < L.length := Nat.lt_of_succ_lt hi1
        simp only [List.getElem_map]
        rw [hSubSeg i hi1, hSubSeg (i + 1) hi]
        rintro p ⟨⟨s₁, ⟨hs₁_lo, hs₁_hi⟩, rfl⟩, ⟨s₂, ⟨hs₂_lo, hs₂_hi⟩, hEq⟩⟩
        have hs₁_ab : s₁ ∈ Set.Icc a b :=
          ⟨le_trans (hElemIn i hi0).1 hs₁_lo, le_trans hs₁_hi (hElemIn (i + 1) hi1).2⟩
        have hs₂_ab : s₂ ∈ Set.Icc a b :=
          ⟨le_trans (hElemIn (i + 1) hi1).1 hs₂_lo, le_trans hs₂_hi (hElemIn (i + 2) hi).2⟩
        have hs_eq : s₁ = s₂ := hInj hs₂_ab hs₁_ab hEq |>.symm
        have hs₁_val : s₁ = L[i + 1]'hi1 := by linarith
        simp only [Set.mem_singleton_iff, hs₁_val]
      · intro i j hi hj hij
        simp only [List.length_map] at hi hj
        simp only [List.getElem_map]
        rw [hSubSeg i hi, hSubSeg j hj, Set.disjoint_left]
        rintro p ⟨s₁, ⟨hs₁_lo, hs₁_hi⟩, rfl⟩ ⟨s₂, ⟨hs₂_lo, hs₂_hi⟩, hEq⟩
        have hs₁_ab : s₁ ∈ Set.Icc a b :=
          ⟨le_trans (hElemIn i (Nat.lt_of_succ_lt hi)).1 hs₁_lo,
           le_trans hs₁_hi (hElemIn (i + 1) hi).2⟩
        have hs₂_ab : s₂ ∈ Set.Icc a b :=
          ⟨le_trans (hElemIn j (Nat.lt_of_succ_lt hj)).1 hs₂_lo,
           le_trans hs₂_hi (hElemIn (j + 1) hj).2⟩
        have hs_eq : s₂ = s₁ := hInj hs₂_ab hs₁_ab hEq
        have hsep : L[i + 1]'hi < L[j]'(Nat.lt_of_succ_lt hj) :=
          hListMono L hAsc.2 (i + 1) j hi (Nat.lt_of_succ_lt hj) hij
        linarith
    have hChainRev : IsOpenSimpleChain2D (L.reverse.map γ) := by
      rw [List.map_reverse]
      exact hRevSimpleChain (L.map γ) hChainFwd
    have hSetRev : openChainSet2D (L.reverse.map γ) = γ '' Set.Icc a b := by
      rw [List.map_reverse, hRevOpenSet, hSetFwd]
    exact ⟨hDescRev, hAffRev, hChainFwd, hChainRev, hSetFwd, hSetRev⟩

  
  
  
  let IsG₂Pt : ℝ → Prop :=
    fun t => t ∈ ts ∨ (∃ s ∈ ts, s + 1 = t) ∨ (∃ s ∈ ts, s + 2 = t)

  have h1_in_G₂ : IsG₂Pt 1 := Or.inr (Or.inl ⟨0, h0_mem_ts, by ring⟩)

  have hSortPairLt : ∀ F : Finset ℝ, (F.sort (· ≤ ·)).Pairwise (· < ·) := by
    intro F
    have hp := Finset.pairwise_sort F (· ≤ ·)
    have hn := Finset.sort_nodup F (· ≤ ·)
    rw [List.pairwise_iff_getElem] at hp ⊢
    intro i j hi hj hij
    have hle := hp i j hi hj hij
    have hne : (F.sort (· ≤ ·))[i]'hi ≠ (F.sort (· ≤ ·))[j]'hj := by
      intro heq
      have hInjGet := List.nodup_iff_injective_getElem.mp hn
      have hinj : (⟨i, hi⟩ : Fin (F.sort (· ≤ ·)).length) = ⟨j, hj⟩ := hInjGet heq
      have hval : i = j := congrArg Fin.val hinj
      omega
    exact lt_of_le_of_ne hle hne

  have hPairGrid : ∀ a b : ℝ, (tbpGridPts ts a b).Pairwise (· < ·) := by
    intro a b
    unfold tbpGridPts
    exact hSortPairLt _

  have hMemGrid : ∀ (a b t : ℝ),
      t ∈ tbpGridPts ts a b ↔ (IsG₂Pt t ∧ a ≤ t ∧ t ≤ b) ∨ t = a ∨ t = b := by
    intro a b t
    unfold tbpGridPts
    simp only [Finset.mem_sort, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
      List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton, IsG₂Pt, or_assoc]

  have hMemGridBounds : ∀ {a b t : ℝ}, a ≤ b → t ∈ tbpGridPts ts a b → a ≤ t ∧ t ≤ b := by
    intro a b t hab ht
    rcases (hMemGrid a b t).mp ht with ⟨_, hlo, hhi⟩ | rfl | rfl
    · exact ⟨hlo, hhi⟩
    · exact ⟨le_rfl, hab⟩
    · exact ⟨hab, le_rfl⟩

  have hGridSame : ∀ a : ℝ, tbpGridPts ts a a = [a] := by
    intro a
    refine List.Pairwise.eq_of_mem_iff (hPairGrid a a) (List.pairwise_singleton _ _) ?_
    intro t
    simp only [List.mem_singleton]
    constructor
    · intro ht
      have hb := hMemGridBounds le_rfl ht
      linarith
    · rintro rfl
      exact (hMemGrid t t t).mpr (Or.inr (Or.inl rfl))

  have hGridLtProps : ∀ {a b : ℝ}, a < b →
      IsStrictlyAscList (tbpGridPts ts a b) ∧
      (∀ (h0 : 0 < (tbpGridPts ts a b).length)
         (hL : (tbpGridPts ts a b).length - 1 < (tbpGridPts ts a b).length),
        (tbpGridPts ts a b)[0]'h0 = a ∧
        (tbpGridPts ts a b)[(tbpGridPts ts a b).length - 1]'hL = b) ∧
      (∀ (r : ℕ) (hr : r + 1 < (tbpGridPts ts a b).length) (g : ℝ),
        IsG₂Pt g →
          ¬ ((tbpGridPts ts a b)[r]'(Nat.lt_of_succ_lt hr) < g ∧
             g < (tbpGridPts ts a b)[r + 1]'hr)) := by
    intro a b hab
    have hPair : (tbpGridPts ts a b).Pairwise (· < ·) := hPairGrid a b
    have ha_mem : a ∈ tbpGridPts ts a b := (hMemGrid a b a).mpr (Or.inr (Or.inl rfl))
    have hb_mem : b ∈ tbpGridPts ts a b := (hMemGrid a b b).mpr (Or.inr (Or.inr rfl))
    have hLen2 : 2 ≤ (tbpGridPts ts a b).length := by
      rcases hL : tbpGridPts ts a b with _ | ⟨x, _ | ⟨y, rest⟩⟩
      · rw [hL] at ha_mem; simp at ha_mem
      · rw [hL] at ha_mem hb_mem
        simp only [List.mem_singleton] at ha_mem hb_mem
        linarith
      · simp
    have hStep : ∀ i : ℕ, ∀ hi : i + 1 < (tbpGridPts ts a b).length,
        (tbpGridPts ts a b)[i]'(Nat.lt_of_succ_lt hi) < (tbpGridPts ts a b)[i + 1]'hi :=
      fun i hi => List.pairwise_iff_getElem.mp hPair i (i + 1) (Nat.lt_of_succ_lt hi) hi (by omega)
    have hAsc : IsStrictlyAscList (tbpGridPts ts a b) := ⟨hLen2, hStep⟩
    have hEnd : ∀ (h0 : 0 < (tbpGridPts ts a b).length)
        (hL : (tbpGridPts ts a b).length - 1 < (tbpGridPts ts a b).length),
        (tbpGridPts ts a b)[0]'h0 = a ∧
        (tbpGridPts ts a b)[(tbpGridPts ts a b).length - 1]'hL = b := by
      intro h0 hL
      have h0_ge : a ≤ (tbpGridPts ts a b)[0]'h0 :=
        (hMemGridBounds (le_of_lt hab) (List.getElem_mem h0)).1
      rcases List.mem_iff_getElem.mp ha_mem with ⟨ka, hka, ha_eq⟩
      have h0_le : (tbpGridPts ts a b)[0]'h0 ≤ a := by
        calc (tbpGridPts ts a b)[0]'h0 ≤ (tbpGridPts ts a b)[ka]'hka :=
            hListMonoLe _ hStep 0 ka h0 hka (Nat.zero_le ka)
          _ = a := ha_eq
      have hL_le : (tbpGridPts ts a b)[(tbpGridPts ts a b).length - 1]'hL ≤ b :=
        (hMemGridBounds (le_of_lt hab) (List.getElem_mem hL)).2
      rcases List.mem_iff_getElem.mp hb_mem with ⟨kb, hkb, hb_eq⟩
      have hL_ge : b ≤ (tbpGridPts ts a b)[(tbpGridPts ts a b).length - 1]'hL := by
        calc b = (tbpGridPts ts a b)[kb]'hkb := hb_eq.symm
          _ ≤ (tbpGridPts ts a b)[(tbpGridPts ts a b).length - 1]'hL :=
            hListMonoLe _ hStep kb ((tbpGridPts ts a b).length - 1) hkb hL (by omega)
      exact ⟨le_antisymm h0_le h0_ge, le_antisymm hL_le hL_ge⟩
    refine ⟨hAsc, hEnd, ?_⟩
    intro r hr g hg ⟨hgt, hlt⟩
    have hpos : 0 < (tbpGridPts ts a b).length := by omega
    have hlast : (tbpGridPts ts a b).length - 1 < (tbpGridPts ts a b).length := by omega
    obtain ⟨h0_eq, hL_eq⟩ := hEnd hpos hlast
    have ha_le_r : a ≤ (tbpGridPts ts a b)[r]'(Nat.lt_of_succ_lt hr) := by
      calc a = (tbpGridPts ts a b)[0]'hpos := h0_eq.symm
        _ ≤ (tbpGridPts ts a b)[r]'(Nat.lt_of_succ_lt hr) :=
          hListMonoLe _ hStep 0 r hpos (Nat.lt_of_succ_lt hr) (Nat.zero_le r)
    have hr1_le_b : (tbpGridPts ts a b)[r + 1]'hr ≤ b := by
      calc (tbpGridPts ts a b)[r + 1]'hr
          ≤ (tbpGridPts ts a b)[(tbpGridPts ts a b).length - 1]'hlast :=
            hListMonoLe _ hStep (r + 1) ((tbpGridPts ts a b).length - 1) hr hlast (by omega)
        _ = b := hL_eq
    have hg_mem : g ∈ tbpGridPts ts a b :=
      (hMemGrid a b g).mpr (Or.inl ⟨hg, by linarith, by linarith⟩)
    rcases List.mem_iff_getElem.mp hg_mem with ⟨m, hm, hg_eq⟩
    by_cases hmr : m ≤ r
    · have hle := hListMonoLe _ hStep m r hm (Nat.lt_of_succ_lt hr) hmr
      linarith [hg_eq]
    · have hrm : r + 1 ≤ m := by omega
      have hge := hListMonoLe _ hStep (r + 1) m hr hm hrm
      linarith [hg_eq]

  have hAffSub : ∀ (i : Fin ts.length) (u' v' : ℝ),
      t₀_of i ≤ u' → u' ≤ v' → v' ≤ t₁_of i →
      ∀ α ∈ Set.Icc (0 : ℝ) 1,
        γ ((1 - α) * u' + α * v') = (1 - α) • γ u' + α • γ v' := by
    intro i u' v' hu' huv' hv' α hα
    have hpos : 0 < t₁_of i - t₀_of i := sub_pos.mpr (ht₀_lt_t₁ i)
    have hne : t₁_of i - t₀_of i ≠ 0 := ne_of_gt hpos
    have hEval : ∀ w : ℝ, t₀_of i ≤ w → w ≤ t₁_of i →
        γ w = (1 - (w - t₀_of i) / (t₁_of i - t₀_of i)) • γ (t₀_of i) +
          ((w - t₀_of i) / (t₁_of i - t₀_of i)) • γ (t₁_of i) := by
      intro w hw_lo hw_hi
      let lam : ℝ := (w - t₀_of i) / (t₁_of i - t₀_of i)
      have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr hw_lo) (le_of_lt hpos)
      have hlam1 : lam ≤ 1 := (div_le_one hpos).mpr (by linarith)
      have hw_eq : (1 - lam) * t₀_of i + lam * t₁_of i = w := by
        dsimp [lam]
        field_simp [hne]
        ring
      conv_lhs => rw [← hw_eq]
      exact hAff i lam ⟨hlam0, hlam1⟩
    let w : ℝ := (1 - α) * u' + α * v'
    have hw_lo : t₀_of i ≤ w := by
      calc t₀_of i = (1 - α) * t₀_of i + α * t₀_of i := by ring
        _ ≤ (1 - α) * u' + α * v' :=
          add_le_add (mul_le_mul_of_nonneg_left hu' (by linarith [hα.2]))
            (mul_le_mul_of_nonneg_left (le_trans hu' huv') hα.1)
    have hw_hi : w ≤ t₁_of i := by
      calc (1 - α) * u' + α * v'
          ≤ (1 - α) * t₁_of i + α * t₁_of i :=
            add_le_add (mul_le_mul_of_nonneg_left (le_trans huv' hv') (by linarith [hα.2]))
              (mul_le_mul_of_nonneg_left hv' hα.1)
        _ = t₁_of i := by ring
    rw [hEval w hw_lo hw_hi, hEval u' hu' (le_trans huv' hv'), hEval v' (le_trans hu' huv') hv']
    dsimp only [w]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      ring

  have hGridAff : ∀ {a b : ℝ}, 0 ≤ a → a < b → b < 2 →
      IsAffineOnListSegs (tbpGridPts ts a b) γ := by
    intro a b ha0 hab hb2 r hr α hα
    obtain ⟨hAsc, hEnd, hGap⟩ := hGridLtProps hab
    have hpos : 0 < (tbpGridPts ts a b).length := by omega
    have hlast : (tbpGridPts ts a b).length - 1 < (tbpGridPts ts a b).length := by omega
    obtain ⟨h0_eq, hL_eq⟩ := hEnd hpos hlast
    let u := (tbpGridPts ts a b)[r]'(Nat.lt_of_succ_lt hr)
    let v := (tbpGridPts ts a b)[r + 1]'hr
    have huv : u < v := hAsc.2 r hr
    have ha_le_u : a ≤ u := by
      calc a = (tbpGridPts ts a b)[0]'hpos := h0_eq.symm
        _ ≤ u := hListMonoLe _ hAsc.2 0 r hpos (Nat.lt_of_succ_lt hr) (Nat.zero_le r)
    have hv_le_b : v ≤ b := by
      calc v ≤ (tbpGridPts ts a b)[(tbpGridPts ts a b).length - 1]'hlast :=
          hListMonoLe _ hAsc.2 (r + 1) ((tbpGridPts ts a b).length - 1) hr hlast (by omega)
        _ = b := hL_eq
    by_cases hv1 : v ≤ 1
    · have hu0 : 0 ≤ u := le_trans ha0 ha_le_u
      let S_u : Finset (Fin ts.length) :=
        Finset.univ.filter (fun j : Fin ts.length => ts[j.val]'j.isLt ≤ u)
      have h0_in : (⟨0, h0_pos⟩ : Fin ts.length) ∈ S_u := by
        simp only [S_u, Finset.mem_filter, Finset.mem_univ, true_and, hts0 h0_pos]
        exact hu0
      obtain ⟨i, hi_mem, hi_max⟩ := Finset.exists_max_image S_u (fun j => j.val) ⟨_, h0_in⟩
      have ht₀_le : t₀_of i ≤ u := (Finset.mem_filter.mp hi_mem).2
      have hv_le_t₁ : v ≤ t₁_of i := by
        dsimp only [t₁_of]
        split_ifs with h
        · have hu_lt : u < ts[i.val + 1]'h := by
            by_contra hnot
            have hle : ts[i.val + 1]'h ≤ u := not_lt.mp hnot
            have hip1 : (⟨i.val + 1, h⟩ : Fin ts.length) ∈ S_u :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
            have hbad : i.val + 1 ≤ i.val := hi_max ⟨i.val + 1, h⟩ hip1
            omega
          by_contra hnot_v
          have hlt_v : ts[i.val + 1]'h < v := not_le.mp hnot_v
          have hg_in : IsG₂Pt (ts[i.val + 1]'h) := Or.inl (List.getElem_mem h)
          exact hGap r hr (ts[i.val + 1]'h) hg_in ⟨hu_lt, hlt_v⟩
        · exact hv1
      exact hAffSub i u v ht₀_le (le_of_lt huv) hv_le_t₁ α hα
    · have hv_gt1 : 1 < v := not_le.mp hv1
      have hu_ge1 : 1 ≤ u := by
        by_contra hnot
        exact hGap r hr 1 h1_in_G₂ ⟨not_le.mp hnot, hv_gt1⟩
      let u' : ℝ := u - 1
      let v' : ℝ := v - 1
      have hu'0 : 0 ≤ u' := by dsimp [u']; linarith
      have huv' : u' < v' := by dsimp [u', v']; linarith
      have hv'1 : v' ≤ 1 := by dsimp [v']; linarith
      let S_u' : Finset (Fin ts.length) :=
        Finset.univ.filter (fun j : Fin ts.length => ts[j.val]'j.isLt ≤ u')
      have h0_in : (⟨0, h0_pos⟩ : Fin ts.length) ∈ S_u' := by
        simp only [S_u', Finset.mem_filter, Finset.mem_univ, true_and, hts0 h0_pos]
        exact hu'0
      obtain ⟨i, hi_mem, hi_max⟩ := Finset.exists_max_image S_u' (fun j => j.val) ⟨_, h0_in⟩
      have ht₀_le : t₀_of i ≤ u' := (Finset.mem_filter.mp hi_mem).2
      have hv'_le_t₁ : v' ≤ t₁_of i := by
        dsimp only [t₁_of]
        split_ifs with h
        · have hu'_lt : u' < ts[i.val + 1]'h := by
            by_contra hnot
            have hle : ts[i.val + 1]'h ≤ u' := not_lt.mp hnot
            have hip1 : (⟨i.val + 1, h⟩ : Fin ts.length) ∈ S_u' :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
            have hbad : i.val + 1 ≤ i.val := hi_max ⟨i.val + 1, h⟩ hip1
            omega
          by_contra hnot_v
          have hlt_v' : ts[i.val + 1]'h < v' := not_le.mp hnot_v
          let g : ℝ := ts[i.val + 1]'h + 1
          have hg_in : IsG₂Pt g := Or.inr (Or.inl ⟨ts[i.val + 1]'h, List.getElem_mem h, rfl⟩)
          exact hGap r hr g hg_in
            ⟨by dsimp [g, u'] at *; linarith, by dsimp [g, v'] at *; linarith⟩
        · exact hv'1
      have hcomb_shift : (1 - α) * u + α * v = ((1 - α) * u' + α * v') + 1 := by
        dsimp [u', v']
        ring
      have hu_shift : u = u' + 1 := by dsimp [u']; ring
      have hv_shift : v = v' + 1 := by dsimp [v']; ring
      dsimp only
      change γ ((1 - α) * u + α * v) = (1 - α) • γ u + α • γ v
      rw [hcomb_shift, hPer, hAffSub i u' v' ht₀_le (le_of_lt huv') hv'_le_t₁ α hα]
      conv_rhs => rw [hu_shift, hv_shift, hPer u', hPer v']

  have hGridAdd : ∀ {a b c : ℝ} (x : ℝ × ℝ),
      0 ≤ a → a ≤ b → b ≤ c → c < 2 →
      chainCross ((tbpGridPts ts a b).map γ) x +
        chainCross ((tbpGridPts ts b c).map γ) x =
        chainCross ((tbpGridPts ts a c).map γ) x := by
    intro a b c x ha0 hab hbc hc2
    rcases eq_or_lt_of_le hab with rfl | hlt_ab
    · rw [hGridSame a, List.map_singleton, hCrossSing, zero_add]
    · rcases eq_or_lt_of_le hbc with rfl | hlt_bc
      · rw [hGridSame b, List.map_singleton, hCrossSing, add_zero]
      · have hlt_ac : a < c := lt_trans hlt_ab hlt_bc
        obtain ⟨hAsc_ab, hEnd_ab, _⟩ := hGridLtProps hlt_ab
        obtain ⟨hAsc_bc, hEnd_bc, _⟩ := hGridLtProps hlt_bc
        obtain ⟨hAsc_ac, hEnd_ac, _⟩ := hGridLtProps hlt_ac
        have hne_ab : tbpGridPts ts a b ≠ [] := by
          have h2 := hAsc_ab.1
          intro hnil; rw [hnil] at h2; simp at h2
        let U : List ℝ := (tbpGridPts ts a b).dropLast
        have hLast_ab : (tbpGridPts ts a b).getLast hne_ab = b := by
          rw [List.getLast_eq_getElem]
          exact (hEnd_ab (by have := hAsc_ab.1; omega) (by have := hAsc_ab.1; omega)).2
        have hSplit_ab : tbpGridPts ts a b = U ++ [b] := by
          conv_lhs => rw [← List.dropLast_append_getLast hne_ab, hLast_ab]
        obtain ⟨V, hSplit_bc⟩ : ∃ V : List ℝ, tbpGridPts ts b c = b :: V := by
          rcases hL : tbpGridPts ts b c with _ | ⟨hd, V⟩
          · exfalso; have h2 := hAsc_bc.1; rw [hL] at h2; simp at h2
          · refine ⟨V, ?_⟩
            have h0_bc : (hd :: V)[0]'(by simp) = b := by
              have h := (hEnd_bc (by have := hAsc_bc.1; omega) (by have := hAsc_bc.1; omega)).1
              simpa [hL] using h
            simpa using congrArg (· :: V) h0_bc
        have hPair_ab : (U ++ [b]).Pairwise (· < ·) := hSplit_ab ▸ hPairGrid a b
        have hPair_bc : (b :: V).Pairwise (· < ·) := hSplit_bc ▸ hPairGrid b c
        obtain ⟨hPair_U, _, hU_lt_b⟩ := List.pairwise_append.mp hPair_ab
        obtain ⟨hb_lt_V, _⟩ := List.pairwise_cons.mp hPair_bc
        let L_abc : List ℝ := U ++ b :: V
        have hPair_abc : L_abc.Pairwise (· < ·) := by
          refine List.pairwise_append.mpr ⟨hPair_U, hPair_bc, ?_⟩
          intro u hu z hz
          have hub : u < b := hU_lt_b u hu b (List.mem_singleton_self b)
          rcases List.mem_cons.mp hz with rfl | hzV
          · exact hub
          · exact lt_trans hub (hb_lt_V z hzV)
        have hMem_abc : ∀ t : ℝ, t ∈ L_abc ↔ t = b ∨ t ∈ tbpGridPts ts a c := by
          intro t
          have h1 : t ∈ L_abc ↔ t ∈ tbpGridPts ts a b ∨ t ∈ tbpGridPts ts b c := by
            simp only [L_abc, hSplit_ab, hSplit_bc, List.mem_append, List.mem_cons]
            tauto
          rw [h1, hMemGrid a b t, hMemGrid b c t, hMemGrid a c t]
          constructor
          · rintro ((⟨hg, hlo, hhi⟩ | rfl | rfl) | (⟨hg, hlo, hhi⟩ | rfl | rfl))
            · exact Or.inr (Or.inl ⟨hg, hlo, le_of_lt (lt_of_le_of_lt hhi hlt_bc)⟩)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inl rfl
            · exact Or.inr (Or.inl ⟨hg, le_of_lt (lt_of_lt_of_le hlt_ab hlo), hhi⟩)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inr rfl))
          · rintro (rfl | ⟨hg, hlo, hhi⟩ | rfl | rfl)
            · exact Or.inl (Or.inr (Or.inr rfl))
            · rcases le_total t b with htb | hbt
              · exact Or.inl (Or.inl ⟨hg, hlo, htb⟩)
              · exact Or.inr (Or.inl ⟨hg, hbt, hhi⟩)
            · exact Or.inl (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr rfl))
        have hCross_abc_sum :
            chainCross (L_abc.map γ) x =
              chainCross ((tbpGridPts ts a b).map γ) x +
                chainCross ((tbpGridPts ts b c).map γ) x := by
          dsimp only [L_abc]
          rw [List.map_append, List.map_cons, hCrossSplit (U.map γ) (γ b) (V.map γ) x]
          have hMap_ab : (tbpGridPts ts a b).map γ = U.map γ ++ [γ b] := by
            rw [hSplit_ab, List.map_append, List.map_singleton]
          have hMap_bc : (tbpGridPts ts b c).map γ = γ b :: V.map γ := by
            rw [hSplit_bc, List.map_cons]
          rw [← hMap_ab, ← hMap_bc]
        rw [← hCross_abc_sum]
        by_cases hb_in : b ∈ tbpGridPts ts a c
        · have hEq_ac : L_abc = tbpGridPts ts a c := by
            refine List.Pairwise.eq_of_mem_iff hPair_abc (hPairGrid a c) ?_
            intro t
            rw [hMem_abc t]
            exact ⟨fun h => h.elim (fun htb => htb ▸ hb_in) id, Or.inr⟩
          rw [hEq_ac]
        · have hac_pos : 0 < (tbpGridPts ts a c).length := by have := hAsc_ac.1; omega
          have hac_last : (tbpGridPts ts a c).length - 1 < (tbpGridPts ts a c).length := by
            have := hAsc_ac.1; omega
          obtain ⟨hac0, hacL⟩ := hEnd_ac hac_pos hac_last
          let S_b : Finset (Fin (tbpGridPts ts a c).length) :=
            Finset.univ.filter (fun j : Fin (tbpGridPts ts a c).length =>
              (tbpGridPts ts a c)[j.val]'j.isLt ≤ b)
          have h0_in : (⟨0, hac_pos⟩ : Fin (tbpGridPts ts a c).length) ∈ S_b := by
            simp only [S_b, Finset.mem_filter, Finset.mem_univ, true_and]
            change (tbpGridPts ts a c)[0]'hac_pos ≤ b
            linarith [hac0]
          obtain ⟨r, hr_mem, hr_max⟩ := Finset.exists_max_image S_b (fun j => j.val) ⟨_, h0_in⟩
          have hu_le : (tbpGridPts ts a c)[r.val]'r.isLt ≤ b := (Finset.mem_filter.mp hr_mem).2
          have hr1 : r.val + 1 < (tbpGridPts ts a c).length := by
            by_contra hnot
            have hr_eq : r.val = (tbpGridPts ts a c).length - 1 := by omega
            have hc_le : c ≤ b := by
              calc c = (tbpGridPts ts a c)[(tbpGridPts ts a c).length - 1]'hac_last := hacL.symm
                _ = (tbpGridPts ts a c)[r.val]'r.isLt :=
                  hGetEq (tbpGridPts ts a c) hac_last r.isLt hr_eq.symm
                _ ≤ b := hu_le
            linarith
          let u : ℝ := (tbpGridPts ts a c)[r.val]'(Nat.lt_of_succ_lt hr1)
          let v : ℝ := (tbpGridPts ts a c)[r.val + 1]'hr1
          have hu_ne_b : u ≠ b := fun heq => hb_in (heq ▸ List.getElem_mem _)
          have hub : u < b := lt_of_le_of_ne hu_le hu_ne_b
          have hbv : b < v := by
            by_contra hnot
            have hle : v ≤ b := not_lt.mp hnot
            have hmem1 : (⟨r.val + 1, hr1⟩ : Fin (tbpGridPts ts a c).length) ∈ S_b :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
            have hbad : r.val + 1 ≤ r.val := hr_max ⟨r.val + 1, hr1⟩ hmem1
            omega
          let P₁ : List ℝ := (tbpGridPts ts a c).take r.val
          let P₂ : List ℝ := (tbpGridPts ts a c).drop (r.val + 2)
          have hDecomp_ac : tbpGridPts ts a c = P₁ ++ u :: v :: P₂ :=
            hTakeCons₂ (tbpGridPts ts a c) r.val hr1
          have hPair_ac' : (P₁ ++ u :: v :: P₂).Pairwise (· < ·) :=
            hDecomp_ac ▸ hPairGrid a c
          obtain ⟨hPair_P₁, hPair_uvP₂, hCross_P₁⟩ := List.pairwise_append.mp hPair_ac'
          obtain ⟨hu_lt_vP₂, hPair_vP₂⟩ := List.pairwise_cons.mp hPair_uvP₂
          obtain ⟨hv_lt_P₂, _⟩ := List.pairwise_cons.mp hPair_vP₂
          have hPair_ins : (P₁ ++ u :: b :: v :: P₂).Pairwise (· < ·) := by
            refine List.pairwise_append.mpr ⟨hPair_P₁, ?_, ?_⟩
            · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, hPair_vP₂⟩⟩
              · intro z hz
                rcases List.mem_cons.mp hz with rfl | hz'
                · exact hub
                · exact hu_lt_vP₂ z hz'
              · intro z hz
                rcases List.mem_cons.mp hz with rfl | hz'
                · exact hbv
                · exact lt_trans hbv (hv_lt_P₂ z hz')
            · intro y hy z hz
              have hyu : y < u := hCross_P₁ y hy u (List.mem_cons_self)
              rcases List.mem_cons.mp hz with rfl | hz1
              · exact hyu
              · rcases List.mem_cons.mp hz1 with rfl | hz2
                · exact lt_trans hyu hub
                · exact lt_trans hyu (hu_lt_vP₂ z hz2)
          have hEq_ins : L_abc = P₁ ++ u :: b :: v :: P₂ := by
            refine List.Pairwise.eq_of_mem_iff hPair_abc hPair_ins ?_
            intro t
            rw [hMem_abc t, hDecomp_ac]
            simp only [List.mem_append, List.mem_cons]
            tauto
          have hAff_ac := hGridAff ha0 hlt_ac hc2 r.val hr1
          have hpos_uv : 0 < v - u := sub_pos.mpr (lt_trans hub hbv)
          have hne_uv : v - u ≠ 0 := ne_of_gt hpos_uv
          let α : ℝ := (b - u) / (v - u)
          have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr (le_of_lt hub)) (le_of_lt hpos_uv)
          have hα1 : α ≤ 1 := (div_le_one hpos_uv).mpr (by linarith)
          have hb_comb : (1 - α) * u + α * v = b := by
            dsimp [α]
            field_simp [hne_uv]
            ring
          have hγb_seg : γ b ∈ segment ℝ (γ u) (γ v) := by
            rw [← hb_comb, hAff_ac α ⟨hα0, hα1⟩]
            exact ⟨1 - α, α, by linarith, hα0, by ring, rfl⟩
          rw [hEq_ins, hDecomp_ac]
          simp only [List.map_append, List.map_cons]
          exact hCrossInsertMid (P₁.map γ) (γ u) (γ b) (γ v) (P₂.map γ) x hγb_seg

  have hGridShift : ∀ {t_E : ℝ} (x : ℝ × ℝ),
      0 ≤ t_E → t_E < 1 →
      chainCross ((tbpGridPts ts 1 (t_E + 1)).map γ) x =
        chainCross ((tbpGridPts ts 0 t_E).map γ) x := by
    intro t_E x htE0 htE1
    have hEqList : tbpGridPts ts 1 (t_E + 1) = (tbpGridPts ts 0 t_E).map (· + 1) := by
      refine List.Pairwise.eq_of_mem_iff (hPairGrid 1 (t_E + 1))
        ((hPairGrid 0 t_E).map (· + 1) (fun u v huv => by linarith)) ?_
      intro y
      rw [List.mem_map, hMemGrid 1 (t_E + 1) y]
      constructor
      · rintro (⟨hg, h1y, hyt⟩ | rfl | rfl)
        · rcases hg with hy_ts | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
          · exfalso; linarith [(hts_bounds y hy_ts).2]
          · refine ⟨s, (hMemGrid 0 t_E s).mpr
              (Or.inl ⟨Or.inl hs, (hts_bounds s hs).1, by linarith⟩), rfl⟩
          · exfalso; linarith [(hts_bounds s hs).1]
        · exact ⟨0, (hMemGrid 0 t_E 0).mpr (Or.inr (Or.inl rfl)), by ring⟩
        · exact ⟨t_E, (hMemGrid 0 t_E t_E).mpr (Or.inr (Or.inr rfl)), rfl⟩
      · rintro ⟨t, ht_mem, rfl⟩
        rcases (hMemGrid 0 t_E t).mp ht_mem with ⟨hg, h0t, htt⟩ | rfl | rfl
        · rcases hg with ht_ts | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
          · exact Or.inl ⟨Or.inr (Or.inl ⟨t, ht_ts, rfl⟩), by linarith, by linarith⟩
          · exfalso; linarith [(hts_bounds s hs).1]
          · exfalso; linarith [(hts_bounds s hs).1]
        · exact Or.inr (Or.inl (by ring))
        · exact Or.inr (Or.inr rfl)
    rw [hEqList, List.map_map]
    have hfn : (γ ∘ fun t : ℝ => t + 1) = γ := funext hPer
    rw [hfn]

  have hGrid01 : ∀ x : ℝ × ℝ,
      chainCross ((tbpGridPts ts 0 1).map γ) x = wRay P x := by
    intro x
    have hPair_ts1 : (ts ++ [1]).Pairwise (· < ·) := by
      refine List.pairwise_append.mpr ⟨hts_pair, List.pairwise_singleton _ _, ?_⟩
      intro s hs z hz
      rw [List.mem_singleton.mp hz]
      exact (hts_bounds s hs).2
    have hEq01 : tbpGridPts ts 0 1 = ts ++ [1] := by
      refine List.Pairwise.eq_of_mem_iff (hPairGrid 0 1) hPair_ts1 ?_
      intro t
      rw [hMemGrid 0 1 t, List.mem_append, List.mem_singleton]
      constructor
      · rintro (⟨hg, h0t, ht1⟩ | rfl | rfl)
        · rcases hg with ht_ts | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
          · exact Or.inl ht_ts
          · have hs0 : s = 0 := by linarith [(hts_bounds s hs).1]
            exact Or.inr (by linarith)
          · exfalso; linarith [(hts_bounds s hs).1]
        · exact Or.inl h0_mem_ts
        · exact Or.inr rfl
      · rintro (ht_ts | rfl)
        · exact Or.inl ⟨Or.inl ht_ts, (hts_bounds t ht_ts).1, le_of_lt (hts_bounds t ht_ts).2⟩
        · exact Or.inr (Or.inr rfl)
    rw [hEq01, List.map_append, List.map_singleton]
    have hγ1 : γ 1 = P[0]'hP0_pos := by
      have h10 : γ 1 = γ 0 := by simpa using hPer 0
      rw [h10]
      simp only [P, List.getElem_map, hts0 h0_pos]
    change chainCross (P ++ [γ 1]) x = wRay P x
    rw [hγ1]
    unfold chainCross wRay
    have hLenSub : (P ++ [P[0]'hP0_pos]).length - 1 = P.length := by
      simp [List.length_append]
    refine hSumFinRangeEq hLenSub _ _ ?_
    intro k hkM hkN
    have hfst : (P ++ [P[0]'hP0_pos])[k]'(Nat.lt_of_lt_of_le hkM (Nat.sub_le _ _)) =
        P[k]'hkN := List.getElem_append_left hkN
    have hsnd : (P ++ [P[0]'hP0_pos])[k + 1]'(Nat.add_lt_of_lt_sub hkM) =
        P[(k + 1) % P.length]'(Nat.mod_lt _ hP0_pos) := by
      by_cases hk1 : k + 1 < P.length
      · rw [List.getElem_append_left hk1]
        exact hGetEq P hk1 _ (Nat.mod_eq_of_lt hk1).symm
      · have hk_eq : k + 1 = P.length := by omega
        rw [List.getElem_append_right (by omega)]
        have hsub0 : k + 1 - P.length = 0 := by omega
        have hmod0 : (k + 1) % P.length = 0 := by rw [hk_eq, Nat.mod_self]
        rw [hGetEq [P[0]'hP0_pos] _ (by simp) hsub0, hGetEq P _ hP0_pos hmod0]
        rfl
    dsimp only
    rw [hfst, hsnd]

  
  
  
  refine ⟨hUniv, hPreIco, hMod1, ?_⟩
  intro t_E t_W htE0 htE1 htEW htW_hi
  let pts_N := tbpGridPts ts t_E t_W
  let pts_S := tbpGridPts ts t_W (t_E + 1)
  have htW0 : 0 ≤ t_W := by linarith
  have htW2 : t_W < 2 := by linarith
  have htE1_lt2 : t_E + 1 < 2 := by linarith
  obtain ⟨hAscN, hEndN, _⟩ := hGridLtProps htEW
  obtain ⟨hAscS, hEndS, _⟩ := hGridLtProps htW_hi
  have hAffN : IsAffineOnListSegs pts_N γ := hGridAff htE0 htEW htW2
  have hAffS : IsAffineOnListSegs pts_S γ := hGridAff htW0 htW_hi htE1_lt2
  have hInjN : Set.InjOn γ (Set.Icc t_E t_W) := hInjOfLtOne (by linarith)
  have hInjS : Set.InjOn γ (Set.Icc t_W (t_E + 1)) := hInjOfLtOne (by linarith)
  obtain ⟨hDescN, hAffRevN, hChainN, hChainRevN, hSetN, hSetRevN⟩ :=
    hAscChainProps pts_N t_E t_W hAscN hEndN hAffN hInjN
  obtain ⟨hDescS, hAffRevS, hChainS, hChainRevS, hSetS, hSetRevS⟩ :=
    hAscChainProps pts_S t_W (t_E + 1) hAscS hEndS hAffS hInjS
  have hCrossFwd : ∀ x : ℝ × ℝ,
      chainCross (pts_N.map γ) x + chainCross (pts_S.map γ) x = wRay P x := by
    intro x
    have h1 := hGridAdd x htE0 (le_of_lt htEW) (le_of_lt htW_hi) htE1_lt2
    have h2 := hGridAdd x htE0 (le_of_lt htE1) (by linarith : (1 : ℝ) ≤ t_E + 1) htE1_lt2
    have h3 := hGridShift x htE0 htE1
    have h4 := hGridAdd x (le_rfl : (0 : ℝ) ≤ 0) htE0 (le_of_lt htE1) (by norm_num : (1 : ℝ) < 2)
    have h5 := hGrid01 x
    dsimp only [pts_N, pts_S]
    omega
  have hCrossBwd : ∀ x : ℝ × ℝ,
      chainCross (pts_N.reverse.map γ) x + chainCross (pts_S.reverse.map γ) x = -wRay P x := by
    intro x
    rw [List.map_reverse, List.map_reverse, hCrossRev, hCrossRev]
    have h := hCrossFwd x
    omega
  exact ⟨hAscN, hAscS, hDescN, hDescS, hEndN, hEndS,
    hAffN, hAffS, hAffRevN, hAffRevS,
    hChainN, hChainS, hChainRevN, hChainRevS,
    hSetN, hSetS, hSetRevN, hSetRevS,
    hCrossFwd, hCrossBwd⟩


theorem two_chain_bridge_loop_and_square_half_chains : WindingEngineSpec →
    (∀ (A B : List (ℝ × ℝ)),
      IsOpenSimpleChain2D A →
      IsOpenSimpleChain2D B →
      Disjoint (openChainSet2D A) (openChainSet2D B) →
      (∀ (ha0 : 0 < A.length) (haL : A.length - 1 < A.length)
         (hb0 : 0 < B.length) (hbL : B.length - 1 < B.length),
        let a₀ := A[0]'ha0
        let a_L := A[A.length - 1]'haL
        let b₀ := B[0]'hb0
        let b_L := B[B.length - 1]'hbL
        Disjoint (segment ℝ a_L b₀) (segment ℝ b_L a₀) ∧
        segment ℝ a_L b₀ ∩ openChainSet2D A ⊆ {a_L} ∧
        segment ℝ a_L b₀ ∩ openChainSet2D B ⊆ {b₀} ∧
        segment ℝ b_L a₀ ∩ openChainSet2D A ⊆ {a₀} ∧
        segment ℝ b_L a₀ ∩ openChainSet2D B ⊆ {b_L}) →
      IsSimplePoly2D (A ++ B) ∧
      ∀ (ha0 : 0 < A.length) (haL : A.length - 1 < A.length)
        (hb0 : 0 < B.length) (hbL : B.length - 1 < B.length),
        let a₀ := A[0]'ha0
        let a_L := A[A.length - 1]'haL
        let b₀ := B[0]'hb0
        let b_L := B[B.length - 1]'hbL
        polyEdgeSet2D (A ++ B) =
          openChainSet2D A ∪ segment ℝ a_L b₀ ∪ openChainSet2D B ∪ segment ℝ b_L a₀ ∧
        ∀ x : ℝ × ℝ,
          wRay (A ++ B) x =
            chainCross A x + edgeCrossInt a_L b₀ x + chainCross B x + edgeCrossInt b_L a₀ x) ∧
    (IsOpenSimpleChain2D [(-1, 0), (-1, 1), (1, 1), (1, 0)] ∧
      IsOpenSimpleChain2D [(1, 0), (1, -1), (-1, -1), (-1, 0)] ∧
      IsOpenSimpleChain2D [(2, 0), (2, 2), (-2, 2), (-2, 0)] ∧
      IsOpenSimpleChain2D [(-2, 0), (-2, -2), (2, -2), (2, 0)] ∧
      openChainSet2D [(-1, 0), (-1, 1), (1, 1), (1, 0)] =
        {p : ℝ × ℝ | max (|p.1|) (|p.2|) = 1 ∧ 0 ≤ p.2} ∧
      openChainSet2D [(1, 0), (1, -1), (-1, -1), (-1, 0)] =
        {p : ℝ × ℝ | max (|p.1|) (|p.2|) = 1 ∧ p.2 ≤ 0} ∧
      openChainSet2D [(2, 0), (2, 2), (-2, 2), (-2, 0)] =
        {p : ℝ × ℝ | max (|p.1|) (|p.2|) = 2 ∧ 0 ≤ p.2} ∧
      openChainSet2D [(-2, 0), (-2, -2), (2, -2), (2, 0)] =
        {p : ℝ × ℝ | max (|p.1|) (|p.2|) = 2 ∧ p.2 ≤ 0} ∧
      (∀ x : ℝ × ℝ,
        chainCross [(-1, 0), (-1, 1), (1, 1), (1, 0)] x +
          chainCross [(1, 0), (1, -1), (-1, -1), (-1, 0)] x = -wRay (squareLoop2D 1) x) ∧
      (∀ x : ℝ × ℝ,
        chainCross [(2, 0), (2, 2), (-2, 2), (-2, 0)] x +
          chainCross [(-2, 0), (-2, -2), (2, -2), (2, 0)] x = wRay (squareLoop2D 2) x) ∧
      (∀ R : ℝ, 0 < R → ∀ x : ℝ × ℝ,
        (wRay (squareLoop2D R) x = 0 ∨ wRay (squareLoop2D R) x = 1) ∧
        (R < max (|x.1|) (|x.2|) → wRay (squareLoop2D R) x = 0) ∧
        (max (|x.1|) (|x.2|) < R → wRay (squareLoop2D R) x = 1))) :=
by
  intro hWind
  refine ⟨?_, ?_⟩
  · 
    intro A B hA hB hDisjAB hBridges
    have hA_len : 2 ≤ A.length := hA.1
    have hA_ne := hA.2.1
    have hA_adj := hA.2.2.1
    have hA_disj := hA.2.2.2
    have hB_len : 2 ≤ B.length := hB.1
    have hB_ne := hB.2.1
    have hB_adj := hB.2.2.1
    have hB_disj := hB.2.2.2
    let m : ℕ := A.length
    let k : ℕ := B.length
    let Q : List (ℝ × ℝ) := A ++ B
    let N : ℕ := Q.length
    have hN : N = m + k := List.length_append
    have hm_pos : 0 < A.length := by omega
    have hm_sub : A.length - 1 < A.length := by omega
    have hk_pos : 0 < B.length := by omega
    have hk_sub : B.length - 1 < B.length := by omega
    obtain ⟨hDisj_br, hBr1_A, hBr1_B, hBr2_A, hBr2_B⟩ := hBridges hm_pos hm_sub hk_pos hk_sub
    let a₀ : ℝ × ℝ := A[0]'hm_pos
    let a_L : ℝ × ℝ := A[A.length - 1]'hm_sub
    let b₀ : ℝ × ℝ := B[0]'hk_pos
    let b_L : ℝ × ℝ := B[B.length - 1]'hk_sub
    let pt : List (ℝ × ℝ) → ℕ → ℝ × ℝ := fun L i =>
      if h : i < L.length then L[i]'h else (0, 0)
    have hpt_eq : ∀ (L : List (ℝ × ℝ)) (i : ℕ) (h : i < L.length), L[i]'h = pt L i := by
      intro L i h
      dsimp only [pt]
      exact (dif_pos h).symm
    have ha₀_pt : pt A 0 = a₀ := (hpt_eq A 0 hm_pos).symm
    have haL_pt : pt A (m - 1) = a_L := (hpt_eq A (m - 1) hm_sub).symm
    have hb₀_pt : pt B 0 = b₀ := (hpt_eq B 0 hk_pos).symm
    have hbL_pt : pt B (k - 1) = b_L := (hpt_eq B (k - 1) hk_sub).symm
    have hChainSegSub : ∀ {C : List (ℝ × ℝ)} {i : ℕ}, i + 1 < C.length →
        segment ℝ (pt C i) (pt C (i + 1)) ⊆ openChainSet2D C := by
      intro C i hi p hp
      rw [← hpt_eq C i (Nat.lt_of_succ_lt hi), ← hpt_eq C (i + 1) hi] at hp
      exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, hp⟩⟩
    have hChainHeadMem : ∀ {C : List (ℝ × ℝ)}, IsOpenSimpleChain2D C →
        pt C 0 ∈ openChainSet2D C := by
      intro C hC
      have h01 : 0 + 1 < C.length := by have := hC.1; omega
      exact hChainSegSub h01 (left_mem_segment ℝ _ _)
    have hChainLastMem : ∀ {C : List (ℝ × ℝ)}, IsOpenSimpleChain2D C →
        pt C (C.length - 1) ∈ openChainSet2D C := by
      intro C hC
      have hlen := hC.1
      have hr : (C.length - 2) + 1 < C.length := by omega
      have hidx : (C.length - 2) + 1 = C.length - 1 := by omega
      have hmem := hChainSegSub hr
        (right_mem_segment ℝ (pt C (C.length - 2)) (pt C ((C.length - 2) + 1)))
      rwa [hidx] at hmem
    have hHeadAvoid : ∀ {C : List (ℝ × ℝ)}, IsOpenSimpleChain2D C →
        ∀ {i : ℕ}, 1 ≤ i → i + 1 < C.length →
        pt C 0 ∉ segment ℝ (pt C i) (pt C (i + 1)) := by
      intro C ⟨hC_len, hC_ne, hC_adj, hC_disj⟩ i hi1 hi hmem
      have h0_mem : pt C 0 ∈ segment ℝ (pt C 0) (pt C 1) := left_mem_segment ℝ _ _
      by_cases hi_eq : i = 1
      · subst hi_eq
        have h02 : 0 + 2 < C.length := hi
        rw [← hpt_eq C 0 (by omega), ← hpt_eq C 1 (by omega)] at h0_mem
        rw [← hpt_eq C 1 (by omega), ← hpt_eq C 2 h02, ← hpt_eq C 0 (by omega)] at hmem
        have heq : C[0]'(by omega) = C[1]'(by omega) :=
          Set.mem_singleton_iff.mp (hC_adj 0 h02 ⟨h0_mem, hmem⟩)
        exact hC_ne 0 (by omega) heq
      · have h0i : 0 + 1 < i := by omega
        have hdisj := hC_disj 0 i (by omega) hi h0i
        rw [hpt_eq C 0 (by omega), hpt_eq C 1 (by omega),
            hpt_eq C i (Nat.lt_of_succ_lt hi), hpt_eq C (i + 1) hi] at hdisj
        exact Set.disjoint_left.mp hdisj h0_mem hmem
    have hLastAvoid : ∀ {C : List (ℝ × ℝ)}, IsOpenSimpleChain2D C →
        ∀ {i : ℕ}, i + 2 < C.length →
        pt C (C.length - 1) ∉ segment ℝ (pt C i) (pt C (i + 1)) := by
      intro C ⟨hC_len, hC_ne, hC_adj, hC_disj⟩ i hi2 hmem
      let r : ℕ := C.length - 2
      have hr1 : r + 1 = C.length - 1 := by omega
      have hr_lt : r + 1 < C.length := by omega
      have hL_mem : pt C (C.length - 1) ∈ segment ℝ (pt C r) (pt C (r + 1)) := by
        rw [← hr1]
        exact right_mem_segment ℝ _ _
      by_cases hir : i + 1 = r
      · have hi2_eq : i + 2 = C.length - 1 := by omega
        rw [← hi2_eq, ← hpt_eq C i (by omega), ← hpt_eq C (i + 1) (by omega),
            ← hpt_eq C (i + 2) hi2] at hmem
        have hmem2 : C[i + 2]'hi2 ∈ segment ℝ (C[i + 1]'(by omega)) (C[i + 2]'hi2) :=
          right_mem_segment ℝ _ _
        have heq : C[i + 2]'hi2 = C[i + 1]'(by omega) :=
          Set.mem_singleton_iff.mp (hC_adj i hi2 ⟨hmem, hmem2⟩)
        exact hC_ne (i + 1) hi2 heq.symm
      · have hir_lt : i + 1 < r := by omega
        have hdisj := hC_disj i r (by omega) hr_lt hir_lt
        rw [hpt_eq C i (by omega), hpt_eq C (i + 1) (by omega),
            hpt_eq C r (by omega), hpt_eq C (r + 1) hr_lt] at hdisj
        exact Set.disjoint_left.mp hdisj hmem hL_mem
    have hpt_Q_left : ∀ {i : ℕ}, i < m → pt Q i = pt A i := by
      intro i hi
      have hiQ : i < Q.length := by change i < N; omega
      rw [← hpt_eq Q i hiQ, ← hpt_eq A i hi]
      exact List.getElem_append_left hi
    have hpt_Q_right : ∀ {i : ℕ}, m ≤ i → i < m + k → pt Q i = pt B (i - m) := by
      intro i hlo hhi
      have hiQ : i < Q.length := by change i < N; omega
      have hiB : i - m < B.length := by change i - m < k; omega
      rw [← hpt_eq Q i hiQ, ← hpt_eq B (i - m) hiB]
      exact List.getElem_append_right hlo
    have hReg1 : ∀ {i : ℕ}, i + 1 < m →
        pt Q i = pt A i ∧ pt Q ((i + 1) % N) = pt A (i + 1) := by
      intro i hi
      have hmod : (i + 1) % N = i + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      exact ⟨hpt_Q_left (by omega), hpt_Q_left hi⟩
    have hReg2 : pt Q (m - 1) = a_L ∧ pt Q ((m - 1 + 1) % N) = b₀ := by
      have hm1 : m - 1 + 1 = m := by omega
      have hmod : m % N = m := Nat.mod_eq_of_lt (by omega)
      rw [hm1, hmod, hpt_Q_left hm_sub, haL_pt, hpt_Q_right le_rfl (by omega), Nat.sub_self, hb₀_pt]
      exact ⟨rfl, rfl⟩
    have hReg3 : ∀ {i : ℕ}, m ≤ i → i < m + k - 1 →
        pt Q i = pt B (i - m) ∧ pt Q ((i + 1) % N) = pt B (i - m + 1) := by
      intro i hlo hhi
      have hmod : (i + 1) % N = i + 1 := Nat.mod_eq_of_lt (by omega)
      have hsub : i + 1 - m = i - m + 1 := by omega
      rw [hmod, hpt_Q_right hlo (by omega), hpt_Q_right (by omega) (by omega), hsub]
      exact ⟨rfl, rfl⟩
    have hReg4 : pt Q (m + k - 1) = b_L ∧ pt Q ((m + k - 1 + 1) % N) = a₀ := by
      have hadd : m + k - 1 + 1 = N := by omega
      have hsub : m + k - 1 - m = k - 1 := by omega
      rw [hadd, Nat.mod_self, hpt_Q_right (by omega) (by omega), hsub, hbL_pt,
          hpt_Q_left hm_pos, ha₀_pt]
      exact ⟨rfl, rfl⟩
    let S_Q : ℕ → Set (ℝ × ℝ) := fun i => segment ℝ (pt Q i) (pt Q ((i + 1) % N))
    have hSimpleQ : IsSimplePoly2D Q := by
      refine ⟨by change 3 ≤ N; omega, ?_, ?_, ?_⟩
      · intro idx
        rw [hpt_eq Q idx.val idx.isLt,
            hpt_eq Q ((idx.val + 1) % N) (Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt))]
        have hiN : idx.val < m + k := by have := idx.isLt; change idx.val < N at this; omega
        by_cases h1 : idx.val + 1 < m
        · obtain ⟨e1, e2⟩ := hReg1 h1
          rw [e1, e2, ← hpt_eq A idx.val (by omega), ← hpt_eq A (idx.val + 1) h1]
          exact hA_ne idx.val h1
        · by_cases h2 : idx.val = m - 1
          · rw [h2, hReg2.1, hReg2.2]
            intro heq
            have haL_mem : a_L ∈ openChainSet2D A := haL_pt ▸ hChainLastMem hA
            have hb₀_mem : b₀ ∈ openChainSet2D B := hb₀_pt ▸ hChainHeadMem hB
            rw [heq] at haL_mem
            exact Set.disjoint_left.mp hDisjAB haL_mem hb₀_mem
          · by_cases h3 : idx.val < m + k - 1
            · have hm_le : m ≤ idx.val := by omega
              obtain ⟨e1, e2⟩ := hReg3 hm_le h3
              have hr_lt : idx.val - m + 1 < B.length := by change idx.val - m + 1 < k; omega
              rw [e1, e2, ← hpt_eq B (idx.val - m) (by omega), ← hpt_eq B (idx.val - m + 1) hr_lt]
              exact hB_ne (idx.val - m) hr_lt
            · have h4 : idx.val = m + k - 1 := by omega
              rw [h4, hReg4.1, hReg4.2]
              intro heq
              have ha₀_mem : a₀ ∈ openChainSet2D A := ha₀_pt ▸ hChainHeadMem hA
              have hbL_mem : b_L ∈ openChainSet2D B := hbL_pt ▸ hChainLastMem hB
              rw [← heq] at ha₀_mem
              exact Set.disjoint_left.mp hDisjAB ha₀_mem hbL_mem
      · intro idx
        have hposN : 0 < N := Nat.zero_lt_of_lt idx.isLt
        rw [hpt_eq Q idx.val idx.isLt,
            hpt_eq Q ((idx.val + 1) % N) (Nat.mod_lt _ hposN),
            hpt_eq Q ((idx.val + 2) % N) (Nat.mod_lt _ hposN)]
        have hmod2 : (idx.val + 2) % N = ((idx.val + 1) % N + 1) % N := by
          have h := Nat.mod_add_mod (idx.val + 1) N 1
          have hadd2 : idx.val + 1 + 1 = idx.val + 2 := by omega
          rw [hadd2] at h
          exact h.symm
        rw [hmod2]
        change S_Q idx.val ∩ S_Q ((idx.val + 1) % N) ⊆ {pt Q ((idx.val + 1) % N)}
        let i : ℕ := idx.val
        have hiN : i < m + k := by have := idx.isLt; change i < N at this; omega
        change S_Q i ∩ S_Q ((i + 1) % N) ⊆ {pt Q ((i + 1) % N)}
        by_cases hc1 : i + 2 < m
        · have hmod : (i + 1) % N = i + 1 := Nat.mod_eq_of_lt (by omega)
          rw [hmod]
          obtain ⟨u1, u2⟩ := hReg1 (by omega : i + 1 < m)
          obtain ⟨v1, v2⟩ := hReg1 (by omega : (i + 1) + 1 < m)
          dsimp only [S_Q]
          rw [u1, u2, v1, v2]
          rw [← hpt_eq A i (by omega), ← hpt_eq A (i + 1) (by omega), ← hpt_eq A (i + 2) hc1]
          exact hA_adj i hc1
        · by_cases hc2 : i = m - 2
          · have hmod : (i + 1) % N = m - 1 := by
              have : i + 1 = m - 1 := by omega
              rw [this]
              exact Nat.mod_eq_of_lt (by omega)
            rw [hmod]
            obtain ⟨u1, u2⟩ := hReg1 (by omega : i + 1 < m)
            dsimp only [S_Q]
            rw [u1, u2, hReg2.1, hReg2.2]
            intro p ⟨hp1, hp2⟩
            exact hBr1_A ⟨hp2, hChainSegSub (by omega : i + 1 < A.length) hp1⟩
          · by_cases hc3 : i = m - 1
            · rw [hc3]
              have hmod' : (m - 1 + 1) % N = m := by
                have : m - 1 + 1 = m := by omega
                rw [this]
                exact Nat.mod_eq_of_lt (by omega)
              rw [hmod']
              obtain ⟨v1, v2⟩ := hReg3 (le_rfl : m ≤ m) (by omega : m < m + k - 1)
              dsimp only [S_Q]
              rw [hReg2.1, hmod', v1, v2, Nat.sub_self, hb₀_pt]
              intro p ⟨hp1, hp2⟩
              rw [← hb₀_pt] at hp2
              have hpB : p ∈ openChainSet2D B :=
                hChainSegSub (by change 0 + 1 < k; omega) hp2
              exact hBr1_B ⟨hp1, hpB⟩
            · by_cases hc4 : i + 2 < m + k
              · have hm_le : m ≤ i := by omega
                have hmod : (i + 1) % N = i + 1 := Nat.mod_eq_of_lt (by omega)
                rw [hmod]
                obtain ⟨u1, u2⟩ := hReg3 hm_le (by omega)
                obtain ⟨v1, v2⟩ := hReg3 (by omega : m ≤ i + 1) (by omega : i + 1 < m + k - 1)
                have hsub1 : i + 1 - m = i - m + 1 := by omega
                have hsub2 : i - m + 1 + 1 = (i - m) + 2 := by omega
                have hr2 : (i - m) + 2 < B.length := by change (i - m) + 2 < k; omega
                dsimp only [S_Q]
                rw [u1, u2, v1, v2, hsub1, hsub2]
                rw [← hpt_eq B (i - m) (by omega), ← hpt_eq B (i - m + 1) (by omega),
                    ← hpt_eq B ((i - m) + 2) hr2]
                exact hB_adj (i - m) hr2
              · by_cases hc5 : i = m + k - 2
                · have hmod : (i + 1) % N = m + k - 1 := by
                    have : i + 1 = m + k - 1 := by omega
                    rw [this]
                    exact Nat.mod_eq_of_lt (by omega)
                  rw [hmod]
                  obtain ⟨u1, u2⟩ := hReg3 (by omega : m ≤ i) (by omega : i < m + k - 1)
                  dsimp only [S_Q]
                  rw [u1, u2, hReg4.1, hReg4.2]
                  intro p ⟨hp1, hp2⟩
                  have hpB : p ∈ openChainSet2D B :=
                    hChainSegSub (by change i - m + 1 < k; omega) hp1
                  exact hBr2_B ⟨hp2, hpB⟩
                · have hc6 : i = m + k - 1 := by omega
                  rw [hc6]
                  have hmod : (m + k - 1 + 1) % N = 0 := by
                    have : m + k - 1 + 1 = N := by omega
                    rw [this, Nat.mod_self]
                  rw [hmod]
                  obtain ⟨v1, v2⟩ := hReg1 (by omega : 0 + 1 < m)
                  dsimp only [S_Q]
                  rw [hReg4.1, hmod, v1, v2, ha₀_pt]
                  intro p ⟨hp1, hp2⟩
                  rw [← ha₀_pt] at hp2
                  have hpA : p ∈ openChainSet2D A :=
                    hChainSegSub (by change 0 + 1 < m; omega) hp2
                  exact hBr2_A ⟨hp1, hpA⟩
      · have hOrdDisj : ∀ {i j : ℕ}, i < j → j < N →
            (i + 1) % N ≠ j → (j + 1) % N ≠ i → Disjoint (S_Q i) (S_Q j) := by
          intro i j hij hjN hij_adj hji_adj
          have hi_mod : (i + 1) % N = i + 1 := Nat.mod_eq_of_lt (by omega)
          have hij1 : i + 1 < j := by omega
          have hnot_wrap : ¬ (i = 0 ∧ j = N - 1) := by
            rintro ⟨rfl, rfl⟩
            have hj1 : N - 1 + 1 = N := by omega
            rw [hj1, Nat.mod_self] at hji_adj
            exact hji_adj rfl
          by_cases hi1 : i + 1 < m
          · obtain ⟨ui1, ui2⟩ := hReg1 hi1
            have hSubAi : S_Q i ⊆ openChainSet2D A := by
              dsimp only [S_Q]; rw [ui1, ui2]; exact hChainSegSub hi1
            by_cases hj1 : j + 1 < m
            · obtain ⟨uj1, uj2⟩ := hReg1 hj1
              dsimp only [S_Q]
              rw [ui1, ui2, uj1, uj2,
                  ← hpt_eq A i (by omega), ← hpt_eq A (i + 1) hi1,
                  ← hpt_eq A j (by omega), ← hpt_eq A (j + 1) hj1]
              exact hA_disj i j hi1 hj1 hij1
            · by_cases hj2 : j = m - 1
              · dsimp only [S_Q]
                rw [hj2, hReg2.1, hReg2.2, ui1, ui2]
                rw [Set.disjoint_left]
                intro p hpA hpBr
                have hp_eq : p = a_L :=
                  Set.mem_singleton_iff.mp (hBr1_A ⟨hpBr, hChainSegSub hi1 hpA⟩)
                rw [hp_eq, ← haL_pt] at hpA
                exact hLastAvoid hA (by change i + 2 < m; omega) hpA
              · by_cases hj3 : j < m + k - 1
                · obtain ⟨uj1, uj2⟩ := hReg3 (by omega : m ≤ j) hj3
                  have hSubBj : S_Q j ⊆ openChainSet2D B := by
                    dsimp only [S_Q]; rw [uj1, uj2]
                    exact hChainSegSub (by change j - m + 1 < k; omega)
                  exact hDisjAB.mono hSubAi hSubBj
                · have hj4 : j = m + k - 1 := by omega
                  have hi_ge1 : 1 ≤ i := by omega
                  dsimp only [S_Q]
                  rw [hj4, hReg4.1, hReg4.2, ui1, ui2]
                  rw [Set.disjoint_left]
                  intro p hpA hpBr
                  have hp_eq : p = a₀ :=
                    Set.mem_singleton_iff.mp (hBr2_A ⟨hpBr, hChainSegSub hi1 hpA⟩)
                  rw [hp_eq, ← ha₀_pt] at hpA
                  exact hHeadAvoid hA hi_ge1 hi1 hpA
          · by_cases hi2 : i = m - 1
            · by_cases hj3 : j < m + k - 1
              · have hm_lt_j : m < j := by omega
                obtain ⟨uj1, uj2⟩ := hReg3 (by omega : m ≤ j) hj3
                dsimp only [S_Q]
                rw [hi2, hReg2.1, hReg2.2, uj1, uj2]
                rw [Set.disjoint_left]
                intro p hpBr hpB
                have hr_lt : j - m + 1 < B.length := by change j - m + 1 < k; omega
                have hp_eq : p = b₀ :=
                  Set.mem_singleton_iff.mp (hBr1_B ⟨hpBr, hChainSegSub hr_lt hpB⟩)
                rw [hp_eq, ← hb₀_pt] at hpB
                exact hHeadAvoid hB (by omega : 1 ≤ j - m) hr_lt hpB
              · have hj4 : j = m + k - 1 := by omega
                dsimp only [S_Q]
                rw [hi2, hReg2.1, hReg2.2, hj4, hReg4.1, hReg4.2]
                exact hDisj_br
            · have hi3 : m ≤ i ∧ i < m + k - 1 := by omega
              obtain ⟨ui1, ui2⟩ := hReg3 hi3.1 hi3.2
              by_cases hj3 : j < m + k - 1
              · obtain ⟨uj1, uj2⟩ := hReg3 (by omega : m ≤ j) hj3
                have hri : i - m + 1 < B.length := by change i - m + 1 < k; omega
                have hrj : j - m + 1 < B.length := by change j - m + 1 < k; omega
                dsimp only [S_Q]
                rw [ui1, ui2, uj1, uj2,
                    ← hpt_eq B (i - m) (by omega), ← hpt_eq B (i - m + 1) hri,
                    ← hpt_eq B (j - m) (by omega), ← hpt_eq B (j - m + 1) hrj]
                exact hB_disj (i - m) (j - m) hri hrj (by omega)
              · have hj4 : j = m + k - 1 := by omega
                dsimp only [S_Q]
                rw [hj4, hReg4.1, hReg4.2, ui1, ui2]
                rw [Set.disjoint_left]
                intro p hpB hpBr
                have hri : i - m + 1 < B.length := by change i - m + 1 < k; omega
                have hp_eq : p = b_L :=
                  Set.mem_singleton_iff.mp (hBr2_B ⟨hpBr, hChainSegSub hri hpB⟩)
                rw [hp_eq, ← hbL_pt] at hpB
                exact hLastAvoid hB (by change (i - m) + 2 < k; omega) hpB
        intro idx jdx hne hadj1 hadj2
        have hposN : 0 < N := Nat.zero_lt_of_lt idx.isLt
        rw [hpt_eq Q idx.val idx.isLt,
            hpt_eq Q ((idx.val + 1) % N) (Nat.mod_lt _ hposN),
            hpt_eq Q jdx.val jdx.isLt,
            hpt_eq Q ((jdx.val + 1) % N) (Nat.mod_lt _ hposN)]
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hOrdDisj hlt jdx.isLt hadj1 hadj2
        · exact (hOrdDisj hgt idx.isLt hadj2 hadj1).symm
    refine ⟨hSimpleQ, ?_⟩
    intro ha0 haL hb0 hbL
    change polyEdgeSet2D Q =
        openChainSet2D A ∪ segment ℝ a_L b₀ ∪ openChainSet2D B ∪ segment ℝ b_L a₀ ∧
      ∀ x : ℝ × ℝ,
        wRay Q x =
          chainCross A x + edgeCrossInt a_L b₀ x + chainCross B x + edgeCrossInt b_L a₀ x
    refine ⟨?_, ?_⟩
    · ext p
      simp only [polyEdgeSet2D, openChainSet2D, Set.mem_iUnion, Set.mem_union]
      constructor
      · rintro ⟨idx, hp⟩
        have hposN : 0 < N := Nat.zero_lt_of_lt idx.isLt
        rw [hpt_eq Q idx.val idx.isLt,
            hpt_eq Q ((idx.val + 1) % N) (Nat.mod_lt _ hposN)] at hp
        have hiN : idx.val < m + k := by have := idx.isLt; change idx.val < N at this; omega
        by_cases h1 : idx.val + 1 < m
        · obtain ⟨u1, u2⟩ := hReg1 h1
          rw [u1, u2] at hp
          left; left; left
          have hpA := hChainSegSub h1 hp
          simpa only [openChainSet2D, Set.mem_iUnion] using hpA
        · by_cases h2 : idx.val = m - 1
          · rw [h2, hReg2.1, hReg2.2] at hp
            left; left; right; exact hp
          · by_cases h3 : idx.val < m + k - 1
            · obtain ⟨u1, u2⟩ := hReg3 (by omega) h3
              rw [u1, u2] at hp
              left; right
              have hpB := hChainSegSub (by change idx.val - m + 1 < k; omega) hp
              simpa only [openChainSet2D, Set.mem_iUnion] using hpB
            · have h4 : idx.val = m + k - 1 := by omega
              rw [h4, hReg4.1, hReg4.2] at hp
              right; exact hp
      · rintro (((⟨i, hi, hp⟩ | hpBr1) | ⟨r, hr, hp⟩) | hpBr2)
        · refine ⟨⟨i, by change i < N; omega⟩, ?_⟩
          have hposN : 0 < N := by omega
          rw [hpt_eq Q i (by omega), hpt_eq Q ((i + 1) % N) (Nat.mod_lt _ hposN)]
          obtain ⟨u1, u2⟩ := hReg1 hi
          rw [u1, u2, ← hpt_eq A i (Nat.lt_of_succ_lt hi), ← hpt_eq A (i + 1) hi]
          exact hp
        · refine ⟨⟨m - 1, by change m - 1 < N; omega⟩, ?_⟩
          have hposN : 0 < N := by omega
          rw [hpt_eq Q (m - 1) (by omega), hpt_eq Q ((m - 1 + 1) % N) (Nat.mod_lt _ hposN),
              hReg2.1, hReg2.2]
          exact hpBr1
        · refine ⟨⟨m + r, by change m + r < N; omega⟩, ?_⟩
          have hposN : 0 < N := by omega
          rw [hpt_eq Q (m + r) (by omega), hpt_eq Q ((m + r + 1) % N) (Nat.mod_lt _ hposN)]
          obtain ⟨u1, u2⟩ := hReg3 (by omega : m ≤ m + r) (by omega)
          have hsub : m + r - m = r := by omega
          rw [u1, u2, hsub, ← hpt_eq B r (Nat.lt_of_succ_lt hr), ← hpt_eq B (r + 1) hr]
          exact hp
        · refine ⟨⟨m + k - 1, by change m + k - 1 < N; omega⟩, ?_⟩
          have hposN : 0 < N := by omega
          rw [hpt_eq Q (m + k - 1) (by omega),
              hpt_eq Q ((m + k - 1 + 1) % N) (Nat.mod_lt _ hposN),
              hReg4.1, hReg4.2]
          exact hpBr2
    · intro x
      let fQ : ℕ → ℤ := fun i => edgeCrossInt (pt Q i) (pt Q ((i + 1) % N)) x
      let fA : ℕ → ℤ := fun i => edgeCrossInt (pt A i) (pt A (i + 1)) x
      let fB : ℕ → ℤ := fun r => edgeCrossInt (pt B r) (pt B (r + 1)) x
      have hwQ : wRay Q x = ∑ i ∈ Finset.range N, fQ i := by
        dsimp only [wRay]
        have hmap : (List.finRange Q.length).map (fun i =>
            edgeCrossInt (Q[i.val]'i.isLt)
              (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) x) =
            (List.finRange Q.length).map (fun i => fQ i.val) := by
          refine List.map_congr_left ?_
          intro i _
          dsimp only [fQ]
          rw [hpt_eq Q i.val i.isLt,
              hpt_eq Q ((i.val + 1) % Q.length) (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))]
        rw [hmap, ← Fin.sum_univ_def, Fin.sum_univ_eq_sum_range]
      have hcA : chainCross A x = ∑ i ∈ Finset.range (m - 1), fA i := by
        dsimp only [chainCross]
        have hmap : (List.finRange (A.length - 1)).map (fun i =>
            edgeCrossInt
              (A[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))
              (A[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt)) x) =
            (List.finRange (A.length - 1)).map (fun i => fA i.val) := by
          refine List.map_congr_left ?_
          intro i _
          dsimp only [fA]
          rw [hpt_eq A i.val (Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)),
              hpt_eq A (i.val + 1) (Nat.add_lt_of_lt_sub i.isLt)]
        rw [hmap, ← Fin.sum_univ_def, Fin.sum_univ_eq_sum_range]
      have hcB : chainCross B x = ∑ r ∈ Finset.range (k - 1), fB r := by
        dsimp only [chainCross]
        have hmap : (List.finRange (B.length - 1)).map (fun i =>
            edgeCrossInt
              (B[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))
              (B[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt)) x) =
            (List.finRange (B.length - 1)).map (fun i => fB i.val) := by
          refine List.map_congr_left ?_
          intro i _
          dsimp only [fB]
          rw [hpt_eq B i.val (Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)),
              hpt_eq B (i.val + 1) (Nat.add_lt_of_lt_sub i.isLt)]
        rw [hmap, ← Fin.sum_univ_def, Fin.sum_univ_eq_sum_range]
      rw [hwQ, hN, Finset.sum_range_add]
      have hm_eq : m = (m - 1) + 1 := by omega
      have hk_eq : k = (k - 1) + 1 := by omega
      conv_lhs =>
        arg 1
        rw [hm_eq, Finset.sum_range_succ]
      conv_lhs =>
        arg 2
        rw [hk_eq, Finset.sum_range_succ]
      have hSum1 : ∑ i ∈ Finset.range (m - 1), fQ i = chainCross A x := by
        rw [hcA]
        refine Finset.sum_congr rfl ?_
        intro i hi
        have hi_lt : i + 1 < m := by rw [Finset.mem_range] at hi; omega
        obtain ⟨u1, u2⟩ := hReg1 hi_lt
        dsimp only [fQ, fA]
        rw [u1, u2]
      have hTerm2 : fQ (m - 1) = edgeCrossInt a_L b₀ x := by
        dsimp only [fQ]
        rw [hReg2.1, hReg2.2]
      have hSum3 : ∑ r ∈ Finset.range (k - 1), fQ (m + r) = chainCross B x := by
        rw [hcB]
        refine Finset.sum_congr rfl ?_
        intro r hr
        have hr_lt : r < k - 1 := Finset.mem_range.mp hr
        obtain ⟨u1, u2⟩ := hReg3 (by omega : m ≤ m + r) (by omega : m + r < m + k - 1)
        have hsub : m + r - m = r := by omega
        dsimp only [fQ, fB]
        rw [u1, u2, hsub]
      have hTerm4 : fQ (m + (k - 1)) = edgeCrossInt b_L a₀ x := by
        have hidx : m + (k - 1) = m + k - 1 := by omega
        rw [hidx]
        dsimp only [fQ]
        rw [hReg4.1, hReg4.2]
      rw [hSum1, hTerm2, hSum3, hTerm4]
      ring
  · 
    have hArch : ∀ (R sx sy : ℝ), 0 < R → (sx = 1 ∨ sx = -1) → (sy = 1 ∨ sy = -1) →
        let C : List (ℝ × ℝ) := [(sx * R, 0), (sx * R, sy * R), (-sx * R, sy * R), (-sx * R, 0)]
        IsOpenSimpleChain2D C ∧
        openChainSet2D C = {p : ℝ × ℝ | max (|p.1|) (|p.2|) = R ∧ 0 ≤ sy * p.2} := by
      intro R sx sy hR hsx hsy
      have hsx_sq : sx ^ 2 = 1 := by rcases hsx with rfl | rfl <;> norm_num
      have hsy_sq : sy ^ 2 = 1 := by rcases hsy with rfl | rfl <;> norm_num
      have hSegVert : ∀ (x₀ : ℝ) (p : ℝ × ℝ),
          p ∈ segment ℝ (x₀, (0 : ℝ)) (x₀, sy * R) ↔
            p.1 = x₀ ∧ 0 ≤ sy * p.2 ∧ sy * p.2 ≤ R := by
        intro x₀ p
        simp only [segment, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨a, b, ha, hb, hab, rfl⟩
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          have hbR : sy * (a * 0 + b * (sy * R)) = b * R := by
            linear_combination b * R * hsy_sq
          refine ⟨by linear_combination x₀ * hab, ?_, ?_⟩
          · rw [hbR]; exact mul_nonneg hb (le_of_lt hR)
          · rw [hbR]; nlinarith
        · rintro ⟨hp1, hlo, hhi⟩
          have hR_ne : R ≠ 0 := ne_of_gt hR
          let b : ℝ := (sy * p.2) / R
          let a : ℝ := 1 - b
          have hb0 : 0 ≤ b := div_nonneg hlo (le_of_lt hR)
          have hb1 : b ≤ 1 := (div_le_one hR).mpr hhi
          refine ⟨a, b, by linarith, hb0, by dsimp only [a]; ring, ?_⟩
          ext
          · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, a]
            linarith
          · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, b]
            field_simp [hR_ne]
            linear_combination p.2 * hsy_sq
      have hSegHoriz : ∀ p : ℝ × ℝ,
          p ∈ segment ℝ (sx * R, sy * R) (-sx * R, sy * R) ↔
            |p.1| ≤ R ∧ p.2 = sy * R := by
        intro p
        simp only [segment, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨a, b, ha, hb, hab, rfl⟩
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          refine ⟨abs_le.mpr ?_, by linear_combination (sy * R) * hab⟩
          rcases hsx with rfl | rfl <;> exact ⟨by nlinarith, by nlinarith⟩
        · rintro ⟨hp1_abs, hp2⟩
          rcases abs_le.mp hp1_abs with ⟨hp1_lo, hp1_hi⟩
          have hR_ne : R ≠ 0 := ne_of_gt hR
          have hsxp : -R ≤ sx * p.1 ∧ sx * p.1 ≤ R := by
            rcases hsx with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
          let a : ℝ := (R + sx * p.1) / (2 * R)
          let b : ℝ := (R - sx * p.1) / (2 * R)
          have ha0 : 0 ≤ a := div_nonneg (by linarith) (by linarith)
          have hb0 : 0 ≤ b := div_nonneg (by linarith) (by linarith)
          have hab : a + b = 1 := by
            dsimp only [a, b]
            field_simp [hR_ne]
            ring
          refine ⟨a, b, ha0, hb0, hab, ?_⟩
          ext
          · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, a, b]
            rcases hsx with rfl | rfl <;> (field_simp [hR_ne]; ring)
          · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
            rw [hp2]
            linear_combination (sy * R) * hab
      let C : List (ℝ × ℝ) := [(sx * R, 0), (sx * R, sy * R), (-sx * R, sy * R), (-sx * R, 0)]
      refine ⟨?_, ?_⟩
      · refine ⟨by simp, ?_, ?_, ?_⟩
        · intro i hi
          simp only [List.length_cons, List.length_nil] at hi
          match i with
          | 0 =>
            intro hEq
            have h2 := congrArg Prod.snd hEq
            change (0 : ℝ) = sy * R at h2
            rcases hsy with rfl | rfl <;> linarith
          | 1 =>
            intro hEq
            have h1 := congrArg Prod.fst hEq
            change sx * R = -sx * R at h1
            rcases hsx with rfl | rfl <;> linarith
          | 2 =>
            intro hEq
            have h2 := congrArg Prod.snd hEq
            change sy * R = (0 : ℝ) at h2
            rcases hsy with rfl | rfl <;> linarith
          | n + 3 => omega
        · intro i hi
          simp only [List.length_cons, List.length_nil] at hi
          match i with
          | 0 =>
            intro p ⟨hp0, hp1⟩
            have hx := (hSegVert (sx * R) p).mp hp0
            have hy := (hSegHoriz p).mp hp1
            exact Set.mem_singleton_iff.mpr (Prod.ext hx.1 hy.2)
          | 1 =>
            intro p ⟨hp1, hp2⟩
            rw [segment_symm ℝ] at hp2
            have hy := (hSegHoriz p).mp hp1
            have hx := (hSegVert (-sx * R) p).mp hp2
            exact Set.mem_singleton_iff.mpr (Prod.ext hx.1 hy.2)
          | n + 2 => omega
        · intro i j hi hj hij
          simp only [List.length_cons, List.length_nil] at hi hj
          have hi0 : i = 0 := by omega
          have hj2 : j = 2 := by omega
          subst hi0; subst hj2
          rw [Set.disjoint_left]
          intro p hp0 hp2
          rw [segment_symm ℝ] at hp2
          have hx0 := ((hSegVert (sx * R) p).mp hp0).1
          have hx2 := ((hSegVert (-sx * R) p).mp hp2).1
          rcases hsx with rfl | rfl <;> linarith
      · ext p
        have hMemC : p ∈ openChainSet2D C ↔
            p ∈ segment ℝ (sx * R, 0) (sx * R, sy * R) ∨
            p ∈ segment ℝ (sx * R, sy * R) (-sx * R, sy * R) ∨
            p ∈ segment ℝ (-sx * R, sy * R) (-sx * R, 0) := by
          simp only [openChainSet2D, Set.mem_iUnion]
          constructor
          · rintro ⟨i, hi, hp⟩
            simp only [C, List.length_cons, List.length_nil] at hi
            match i with
            | 0 => left; exact hp
            | 1 => right; left; exact hp
            | 2 => right; right; exact hp
            | n + 3 => omega
          · rintro (hp0 | hp1 | hp2)
            · exact ⟨0, by simp [C], hp0⟩
            · exact ⟨1, by simp [C], hp1⟩
            · exact ⟨2, by simp [C], hp2⟩
        rw [hMemC, segment_symm ℝ (-sx * R, sy * R) (-sx * R, 0),
            hSegVert (sx * R) p, hSegHoriz p, hSegVert (-sx * R) p]
        simp only [Set.mem_ofPred_eq]
        constructor
        · rintro (⟨hx, hlo, hhi⟩ | ⟨hx_abs, hy⟩ | ⟨hx, hlo, hhi⟩)
          · have hx_abs : |p.1| = R := by
              rw [hx]
              rcases hsx with rfl | rfl <;> simp [abs_of_pos hR]
            have hy_abs : |p.2| ≤ R := by
              rcases hsy with rfl | rfl <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
            rw [hx_abs, max_eq_left hy_abs]
            exact ⟨rfl, hlo⟩
          · have hy_abs : |p.2| = R := by
              rw [hy]
              rcases hsy with rfl | rfl <;> simp [abs_of_pos hR]
            rw [hy_abs, max_eq_right hx_abs, hy]
            exact ⟨rfl, by nlinarith⟩
          · have hx_abs : |p.1| = R := by
              rw [hx]
              rcases hsx with rfl | rfl <;> simp [abs_of_pos hR]
            have hy_abs : |p.2| ≤ R := by
              rcases hsy with rfl | rfl <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
            rw [hx_abs, max_eq_left hy_abs]
            exact ⟨rfl, hlo⟩
        · rintro ⟨hmax, hlo⟩
          have hx_le : |p.1| ≤ R := hmax ▸ le_max_left (|p.1|) (|p.2|)
          have hy_le : |p.2| ≤ R := hmax ▸ le_max_right (|p.1|) (|p.2|)
          rcases abs_le.mp hy_le with ⟨hy_lo, hy_hi⟩
          have hhi : sy * p.2 ≤ R := by rcases hsy with rfl | rfl <;> linarith
          rcases max_choice (|p.1|) (|p.2|) with hm1 | hm2
          · have hx_abs : |p.1| = R := hm1.symm.trans hmax
            have hx_cases : p.1 = sx * R ∨ p.1 = -sx * R := by
              rcases le_or_gt 0 p.1 with hp0 | hp0
              · have hpR : p.1 = R := by linarith [abs_of_nonneg hp0]
                rcases hsx with rfl | rfl
                · left; linarith
                · right; linarith
              · have hpR : p.1 = -R := by linarith [abs_of_neg hp0]
                rcases hsx with rfl | rfl
                · right; linarith
                · left; linarith
            rcases hx_cases with hx1 | hx2
            · left; exact ⟨hx1, hlo, hhi⟩
            · right; right; exact ⟨hx2, hlo, hhi⟩
          · have hy_abs : |p.2| = R := hm2.symm.trans hmax
            have hy_eq : p.2 = sy * R := by
              rcases hsy with rfl | rfl
              · have hp0 : 0 ≤ p.2 := by linarith
                linarith [abs_of_nonneg hp0]
              · have hp0 : p.2 ≤ 0 := by linarith
                linarith [abs_of_nonpos hp0]
            right; left; exact ⟨hx_le, hy_eq⟩
    have hA1 := hArch 1 (-1) 1 (by norm_num) (Or.inr rfl) (Or.inl rfl)
    have hA2 := hArch 1 1 (-1) (by norm_num) (Or.inl rfl) (Or.inr rfl)
    have hA3 := hArch 2 1 1 (by norm_num) (Or.inl rfl) (Or.inl rfl)
    have hA4 := hArch 2 (-1) (-1) (by norm_num) (Or.inr rfl) (Or.inr rfl)
    have hL1 : [((-1 : ℝ) * 1, (0 : ℝ)), ((-1 : ℝ) * 1, 1 * 1), (-(-1 : ℝ) * 1, 1 * 1),
        (-(-1 : ℝ) * 1, 0)] = [(-1, 0), (-1, 1), (1, 1), (1, 0)] := by norm_num
    have hL2 : [((1 : ℝ) * 1, (0 : ℝ)), ((1 : ℝ) * 1, (-1) * 1), (-(1 : ℝ) * 1, (-1) * 1),
        (-(1 : ℝ) * 1, 0)] = [(1, 0), (1, -1), (-1, -1), (-1, 0)] := by norm_num
    have hL3 : [((1 : ℝ) * 2, (0 : ℝ)), ((1 : ℝ) * 2, 1 * 2), (-(1 : ℝ) * 2, 1 * 2),
        (-(1 : ℝ) * 2, 0)] = [(2, 0), (2, 2), (-2, 2), (-2, 0)] := by norm_num
    have hL4 : [((-1 : ℝ) * 2, (0 : ℝ)), ((-1 : ℝ) * 2, (-1) * 2), (-(-1 : ℝ) * 2, (-1) * 2),
        (-(-1 : ℝ) * 2, 0)] = [(-2, 0), (-2, -2), (2, -2), (2, 0)] := by norm_num
    dsimp only at hA1 hA2 hA3 hA4
    rw [hL1] at hA1
    rw [hL2] at hA2
    rw [hL3] at hA3
    rw [hL4] at hA4
    have hS1 : {p : ℝ × ℝ | max (|p.1|) (|p.2|) = 1 ∧ 0 ≤ (1 : ℝ) * p.2} =
        {p : ℝ × ℝ | max (|p.1|) (|p.2|) = 1 ∧ 0 ≤ p.2} := by
      ext p; simp
    have hS2 : {p : ℝ × ℝ | max (|p.1|) (|p.2|) = 1 ∧ 0 ≤ (-1 : ℝ) * p.2} =
        {p : ℝ × ℝ | max (|p.1|) (|p.2|) = 1 ∧ p.2 ≤ 0} := by
      ext p; simp only [Set.mem_ofPred_eq]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
    have hS3 : {p : ℝ × ℝ | max (|p.1|) (|p.2|) = 2 ∧ 0 ≤ (1 : ℝ) * p.2} =
        {p : ℝ × ℝ | max (|p.1|) (|p.2|) = 2 ∧ 0 ≤ p.2} := by
      ext p; simp
    have hS4 : {p : ℝ × ℝ | max (|p.1|) (|p.2|) = 2 ∧ 0 ≤ (-1 : ℝ) * p.2} =
        {p : ℝ × ℝ | max (|p.1|) (|p.2|) = 2 ∧ p.2 ≤ 0} := by
      ext p; simp only [Set.mem_ofPred_eq]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
    have hChain4 : ∀ (v₀ v₁ v₂ v₃ x : ℝ × ℝ),
        chainCross [v₀, v₁, v₂, v₃] x =
          edgeCrossInt v₀ v₁ x + edgeCrossInt v₁ v₂ x + edgeCrossInt v₂ v₃ x := by
      intro v₀ v₁ v₂ v₃ x
      change ((List.finRange 3).map (fun i : Fin 3 =>
        edgeCrossInt
          ([v₀, v₁, v₂, v₃][i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le 4 1)))
          ([v₀, v₁, v₂, v₃][i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt)) x)).sum = _
      rw [← Fin.sum_univ_def, Fin.sum_univ_three]
      rfl
    have hwRay4 : ∀ (v₀ v₁ v₂ v₃ x : ℝ × ℝ),
        wRay [v₀, v₁, v₂, v₃] x =
          edgeCrossInt v₀ v₁ x + edgeCrossInt v₁ v₂ x +
            edgeCrossInt v₂ v₃ x + edgeCrossInt v₃ v₀ x := by
      intro v₀ v₁ v₂ v₃ x
      change ((List.finRange 4).map (fun i : Fin 4 =>
        edgeCrossInt ([v₀, v₁, v₂, v₃][i.val]'i.isLt)
          ([v₀, v₁, v₂, v₃][(i.val + 1) % 4]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) x)).sum = _
      rw [← Fin.sum_univ_def, Fin.sum_univ_four]
      rfl
    have hCrossGeneral : ∀ (R : ℝ) (x : ℝ × ℝ),
        chainCross [(R, 0), (R, R), (-R, R), (-R, 0)] x +
          chainCross [(-R, 0), (-R, -R), (R, -R), (R, 0)] x = wRay (squareLoop2D R) x ∧
        chainCross [(-R, 0), (-R, R), (R, R), (R, 0)] x +
          chainCross [(R, 0), (R, -R), (-R, -R), (-R, 0)] x = -wRay (squareLoop2D R) x := by
      intro R x
      have hmE : (R, (0 : ℝ)) ∈ segment ℝ (R, -R) (R, R) := by
        refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
        ext <;> (simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
      have hmW : (-R, (0 : ℝ)) ∈ segment ℝ (-R, R) (-R, -R) := by
        refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
        ext <;> (simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
      have hSubE := hWind.2.1 (R, -R) (R, R) (R, 0) x hmE
      have hSubW := hWind.2.1 (-R, R) (-R, -R) (-R, 0) x hmW
      dsimp only [squareLoop2D]
      rw [hwRay4, hChain4, hChain4, hChain4, hChain4]
      constructor
      · linarith
      · have r1 := hWind.1 (R, 0) (R, R) x
        have r2 := hWind.1 (R, R) (-R, R) x
        have r3 := hWind.1 (-R, R) (-R, 0) x
        have r4 := hWind.1 (-R, 0) (-R, -R) x
        have r5 := hWind.1 (-R, -R) (R, -R) x
        have r6 := hWind.1 (R, -R) (R, 0) x
        linarith
    refine ⟨hA1.1, hA2.1, hA3.1, hA4.1, hA1.2.trans hS1, hA2.2.trans hS2,
      hA3.2.trans hS3, hA4.2.trans hS4,
      fun x => (hCrossGeneral 1 x).2,
      fun x => (hCrossGeneral 2 x).1, ?_⟩
    intro R hR x
    have hHorizCross : ∀ (a₁ b₁ y₀ : ℝ), edgeCrossInt (a₁, y₀) (b₁, y₀) x = 0 := by
      intro a₁ b₁ y₀
      dsimp only [edgeCrossInt]
      have hfalse : ¬ (y₀ ≤ x.2 ∧ x.2 < y₀) := fun ⟨h1, h2⟩ => by linarith
      rw [if_neg hfalse, if_neg hfalse]
    have hEastCross : edgeCrossInt (R, -R) (R, R) x =
        if -R ≤ x.2 ∧ x.2 < R then (if x.1 < R then 1 else 0) else 0 := by
      dsimp only [edgeCrossInt]
      by_cases hy : -R ≤ x.2 ∧ x.2 < R
      · rw [if_pos hy, if_pos hy]
        have hiff : ((x.1 - R) * (R - -R) < (R - R) * (x.2 - -R)) ↔ x.1 < R := by
          constructor <;> intro h <;> nlinarith
        by_cases hx1 : x.1 < R
        · rw [if_pos (hiff.mpr hx1), if_pos hx1]
        · rw [if_neg (mt hiff.mp hx1), if_neg hx1]
      · have hy2 : ¬ (R ≤ x.2 ∧ x.2 < -R) := fun ⟨h1, h2⟩ => by linarith
        rw [if_neg hy, if_neg hy2, if_neg hy]
    have hWestCross : edgeCrossInt (-R, R) (-R, -R) x =
        if -R ≤ x.2 ∧ x.2 < R then (if x.1 < -R then -1 else 0) else 0 := by
      dsimp only [edgeCrossInt]
      have hy_bad : ¬ (R ≤ x.2 ∧ x.2 < -R) := fun ⟨h1, h2⟩ => by linarith
      rw [if_neg hy_bad]
      by_cases hy : -R ≤ x.2 ∧ x.2 < R
      · rw [if_pos hy, if_pos hy]
        have hiff : ((x.1 - -R) * (R - -R) < (-R - -R) * (x.2 - -R)) ↔ x.1 < -R := by
          constructor <;> intro h <;> nlinarith
        by_cases hx1 : x.1 < -R
        · rw [if_pos (hiff.mpr hx1), if_pos hx1]
        · rw [if_neg (mt hiff.mp hx1), if_neg hx1]
      · rw [if_neg hy, if_neg hy]
    have hwSqInd : wRay (squareLoop2D R) x =
        if -R ≤ x.1 ∧ x.1 < R ∧ -R ≤ x.2 ∧ x.2 < R then 1 else 0 := by
      dsimp only [squareLoop2D]
      rw [hwRay4, hEastCross, hHorizCross R (-R) R, hWestCross, hHorizCross (-R) R (-R)]
      by_cases hy : -R ≤ x.2 ∧ x.2 < R
      · rw [if_pos hy, if_pos hy]
        by_cases hx_lo : x.1 < -R
        · have hx_hi : x.1 < R := by linarith
          have hcond : ¬ (-R ≤ x.1 ∧ x.1 < R ∧ -R ≤ x.2 ∧ x.2 < R) := fun h => by linarith [h.1]
          rw [if_pos hx_hi, if_pos hx_lo, if_neg hcond]
          norm_num
        · by_cases hx_hi : x.1 < R
          · have hcond : -R ≤ x.1 ∧ x.1 < R ∧ -R ≤ x.2 ∧ x.2 < R :=
              ⟨by linarith, hx_hi, hy.1, hy.2⟩
            rw [if_pos hx_hi, if_neg hx_lo, if_pos hcond]
            norm_num
          · have hcond : ¬ (-R ≤ x.1 ∧ x.1 < R ∧ -R ≤ x.2 ∧ x.2 < R) := fun h => hx_hi h.2.1
            rw [if_neg hx_hi, if_neg hx_lo, if_neg hcond]
            norm_num
      · have hcond : ¬ (-R ≤ x.1 ∧ x.1 < R ∧ -R ≤ x.2 ∧ x.2 < R) :=
          fun h => hy ⟨h.2.2.1, h.2.2.2⟩
        rw [if_neg hy, if_neg hy, if_neg hcond]
        norm_num
    rw [hwSqInd]
    refine ⟨?_, ?_, ?_⟩
    · by_cases hc : -R ≤ x.1 ∧ x.1 < R ∧ -R ≤ x.2 ∧ x.2 < R
      · rw [if_pos hc]; exact Or.inr rfl
      · rw [if_neg hc]; exact Or.inl rfl
    · intro hgt
      refine if_neg ?_
      rintro ⟨hx1_lo, hx1_hi, hx2_lo, hx2_hi⟩
      have hx1_abs : |x.1| ≤ R := abs_le.mpr ⟨hx1_lo, le_of_lt hx1_hi⟩
      have hx2_abs : |x.2| ≤ R := abs_le.mpr ⟨hx2_lo, le_of_lt hx2_hi⟩
      linarith [max_le hx1_abs hx2_abs]
    · intro hlt
      refine if_pos ?_
      rcases max_lt_iff.mp hlt with ⟨hx1_abs, hx2_abs⟩
      rcases abs_lt.mp hx1_abs with ⟨hx1_lo, hx1_hi⟩
      rcases abs_lt.mp hx2_abs with ⟨hx2_lo, hx2_hi⟩
      exact ⟨le_of_lt hx1_lo, hx1_hi, le_of_lt hx2_lo, hx2_hi⟩


theorem half_annulus_pair_triangulation_and_winding : WindingEngineSpec →
    MeistersParabolaProp →
    ∀ (P Q_N Q_S : List (ℝ × ℝ)) (S_bot S_top : Set (ℝ × ℝ))
      (i_N : Fin Q_N.length) (i_S : Fin Q_S.length) (σ_P : ℤ),
      3 ≤ P.length →
      IsSimplePoly2D Q_N →
      IsSimplePoly2D Q_S →
      polyEdgeSet2D Q_N ∩ polyEdgeSet2D Q_S ⊆ S_bot ∪ S_top →
      (∀ v ∈ Q_N, v ∈ closedSquare2 2) →
      (∀ v ∈ Q_S, v ∈ closedSquare2 2) →
      (∀ p ∈ polyEdgeSet2D Q_N ∪ polyEdgeSet2D Q_S, 1 ≤ max (|p.1|) (|p.2|)) →
      Q_S[i_S.val]'i_S.isLt =
        Q_N[(i_N.val + 1) % Q_N.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i_N.isLt)) →
      Q_S[(i_S.val + 1) % Q_S.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i_S.isLt)) =
        Q_N[i_N.val]'i_N.isLt →
      (let a := Q_N[i_N.val]'i_N.isLt
       let b := Q_N[(i_N.val + 1) % Q_N.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i_N.isLt))
       let mid := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
       ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ z : ℝ × ℝ,
         |z.1 - mid.1| < r₀ → |z.2 - mid.2| < r₀ → wRay Q_N z + wRay Q_S z = 1) →
      (∀ x : ℝ × ℝ, wRay Q_N x + wRay Q_S x ≤ 1) →
      (∀ x : ℝ × ℝ, max (|x.1|) (|x.2|) < 1 → wRay Q_N x + wRay Q_S x = 0) →
      (∀ y : ℝ × ℝ, 1 ≤ wRay Q_N y + wRay Q_S y → wRay P y = σ_P) →
      (∃ y_N ∉ polyEdgeSet2D Q_N, wRay Q_N y_N = 1) ∧
      (∃ y_S ∉ polyEdgeSet2D Q_S, wRay Q_S y_S = 1) ∧
      filledPoly2D Q_N ∩ filledPoly2D Q_S ⊆ S_bot ∪ S_top ∧
      filledPoly2D Q_N ∪ filledPoly2D Q_S ⊆ annulusSq12 ∧
      (∀ x ∈ filledPoly2D Q_N ∪ filledPoly2D Q_S, x ∉ polyEdgeSet2D P → wRay P x = σ_P) :=
by
  classical
  intro hWind hMeisters P Q_N Q_S S_bot S_top i_N i_S σ_P
    hPlen3 hSimp_N hSimp_S hEdgeInter hVerts_N hVerts_S hEdges_ge1
    hShared_0 hShared_1 hMid_nbhd hSum_le1 hSum_lt1 hPin_P

  obtain ⟨ε_N, tris_N, hPT_N, _⟩ := hMeisters Q_N hSimp_N
  obtain ⟨ε_S, tris_S, hPT_S, _⟩ := hMeisters Q_S hSimp_S

  let a : ℝ × ℝ := Q_N[i_N.val]'i_N.isLt
  let b : ℝ × ℝ := Q_N[(i_N.val + 1) % Q_N.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i_N.isLt))
  let mid : ℝ × ℝ := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
  let nL : ℝ × ℝ := (-(b.2 - a.2), b.1 - a.1)

  obtain ⟨r₀, hr₀, hBox_mid⟩ := hMid_nbhd
  obtain ⟨δ₁, hδ₁, hJump_N⟩ := hWind.2.2.2.1 Q_N hSimp_N i_N
  obtain ⟨δ₂, hδ₂, hJump_S⟩ := hWind.2.2.2.1 Q_S hSimp_S i_S

  let a_S : ℝ × ℝ := Q_S[i_S.val]'i_S.isLt
  let b_S : ℝ × ℝ := Q_S[(i_S.val + 1) % Q_S.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i_S.isLt))
  let mid_S : ℝ × ℝ := (1 / 2 : ℝ) • a_S + (1 / 2 : ℝ) • b_S
  let nL_S : ℝ × ℝ := (-(b_S.2 - a_S.2), b_S.1 - a_S.1)

  have hMidS_plus : ∀ δ : ℝ, mid_S + δ • nL_S = mid - δ • nL := by
    intro δ
    dsimp only [mid_S, nL_S, mid, nL]
    rw [show a_S = b from hShared_0, show b_S = a from hShared_1]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

  have hMidS_minus : ∀ δ : ℝ, mid_S - δ • nL_S = mid + δ • nL := by
    intro δ
    dsimp only [mid_S, nL_S, mid, nL]
    rw [show a_S = b from hShared_0, show b_S = a from hShared_1]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

  let Mn : ℝ := |b.2 - a.2| + |b.1 - a.1| + 1
  have hMn_pos : 0 < Mn := by
    dsimp only [Mn]
    linarith [abs_nonneg (b.2 - a.2), abs_nonneg (b.1 - a.1)]
  have h2Mn_pos : 0 < 2 * Mn := by linarith

  let δ : ℝ := min (δ₁ / 2) (min (δ₂ / 2) (r₀ / (2 * Mn)))
  have hδ_pos : 0 < δ :=
    lt_min (half_pos hδ₁) (lt_min (half_pos hδ₂) (div_pos hr₀ h2Mn_pos))
  have hδ_lt1 : δ < δ₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁)
  have hδ_lt2 : δ < δ₂ :=
    lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (half_lt_self hδ₂)
  have hδ_Mn : 2 * (δ * Mn) ≤ r₀ := by
    have hle : δ ≤ r₀ / (2 * Mn) := le_trans (min_le_right _ _) (min_le_right _ _)
    have hmul : δ * (2 * Mn) ≤ r₀ := (le_div_iff₀ h2Mn_pos).mp hle
    linarith

  let y_p : ℝ × ℝ := mid + δ • nL
  let y_m : ℝ × ℝ := mid - δ • nL

  have hδ_exp : δ * Mn = δ * |b.2 - a.2| + δ * |b.1 - a.1| + δ := by
    dsimp only [Mn]; ring
  have hδ_nn2 : 0 ≤ δ * |b.2 - a.2| := mul_nonneg (le_of_lt hδ_pos) (abs_nonneg _)
  have hδ_nn1 : 0 ≤ δ * |b.1 - a.1| := mul_nonneg (le_of_lt hδ_pos) (abs_nonneg _)

  have hym_1 : |y_m.1 - mid.1| < r₀ := by
    have hsub : y_m.1 - mid.1 = δ * (b.2 - a.2) := by
      dsimp only [y_m, nL, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]; ring
    rw [hsub, abs_mul, abs_of_pos hδ_pos]
    linarith

  have hym_2 : |y_m.2 - mid.2| < r₀ := by
    have hsub : y_m.2 - mid.2 = -(δ * (b.1 - a.1)) := by
      dsimp only [y_m, nL, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]; ring
    rw [hsub, abs_neg, abs_mul, abs_of_pos hδ_pos]
    linarith

  have hJump_N_δ := hJump_N δ hδ_pos hδ_lt1
  change y_p ∉ polyEdgeSet2D Q_N ∧ y_m ∉ polyEdgeSet2D Q_N ∧
    wRay Q_N y_p - wRay Q_N y_m = 1 at hJump_N_δ
  obtain ⟨hyp_not_N, hym_not_N, hwN_jump⟩ := hJump_N_δ
  have hJump_S_δ := hJump_S δ hδ_pos hδ_lt2
  change mid_S + δ • nL_S ∉ polyEdgeSet2D Q_S ∧
    mid_S - δ • nL_S ∉ polyEdgeSet2D Q_S ∧
    wRay Q_S (mid_S + δ • nL_S) - wRay Q_S (mid_S - δ • nL_S) = 1 at hJump_S_δ
  rw [hMidS_plus δ, hMidS_minus δ] at hJump_S_δ
  obtain ⟨hym_not_S, _, _⟩ := hJump_S_δ

  have hw_sum_m : wRay Q_N y_m + wRay Q_S y_m = 1 := hBox_mid y_m hym_1 hym_2
  have hwN_p_cases : wRay Q_N y_p = 0 ∨ wRay Q_N y_p = ε_N := (hPT_N.2.2.2.2.1 y_p hyp_not_N).2
  have hwN_m_cases : wRay Q_N y_m = 0 ∨ wRay Q_N y_m = ε_N := (hPT_N.2.2.2.2.1 y_m hym_not_N).2
  have hwS_m_cases : wRay Q_S y_m = 0 ∨ wRay Q_S y_m = ε_S := (hPT_S.2.2.2.2.1 y_m hym_not_S).2

  have hOrient : ε_N = 1 ∧ ε_S = 1 ∧ wRay Q_N y_p = 1 ∧ wRay Q_S y_m = 1 := by
    rcases hPT_N.1 with hεN | hεN <;>
    rcases hPT_S.1 with hεS | hεS <;>
    rcases hwN_p_cases with h1 | h1 <;>
    rcases hwN_m_cases with h2 | h2 <;>
    rcases hwS_m_cases with h3 | h3 <;>
    omega
  obtain ⟨hε_N, hε_S, hwN_yp, hwS_ym⟩ := hOrient

  have hwN_01 : ∀ x : ℝ × ℝ, wRay Q_N x = 0 ∨ wRay Q_N x = 1 := hPT_N.2.2.2.2.2 hε_N
  have hwS_01 : ∀ x : ℝ × ℝ, wRay Q_S x = 0 ∨ wRay Q_S x = 1 := hPT_S.2.2.2.2.2 hε_S
  have hPT_N1 : PolyTriangulationData Q_N 1 tris_N := hε_N ▸ hPT_N
  have hPT_S1 : PolyTriangulationData Q_S 1 tris_S := hε_S ▸ hPT_S

  have hFilledEq : ∀ (Q : List (ℝ × ℝ))
      (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
      PolyTriangulationData Q 1 tris →
      filledPoly2D Q = ⋃ t ∈ tris, triHull2D t := by
    intro Q tris hPT
    ext x
    by_cases hx : x ∈ polyEdgeSet2D Q
    · exact ⟨fun _ => hPT.2.2.2.1 hx, fun _ => Or.inl hx⟩
    · constructor
      · rintro (hEdge | hw1)
        · exact absurd hEdge hx
        · exact (hPT.2.2.2.2.1 x hx).1.mpr hw1
      · intro hMem
        exact Or.inr ((hPT.2.2.2.2.1 x hx).1.mp hMem)

  have hConv3 : ∀ (v₁ v₂ v₃ : ℝ × ℝ) (α₁ α₂ α₃ : ℝ),
      0 ≤ α₁ → 0 < α₂ → 0 < α₃ → α₁ + α₂ + α₃ = 1 →
      α₁ • v₁ + α₂ • v₂ + α₃ • v₃ ∈ triHull2D (v₁, v₂, v₃) := by
    intro v₁ v₂ v₃ α₁ α₂ α₃ hα₁ hα₂ hα₃ hsum
    have hv₁ : v₁ ∈ triHull2D (v₁, v₂, v₃) :=
      subset_convexHull ℝ {v₁, v₂, v₃} (by simp)
    have hv₂ : v₂ ∈ triHull2D (v₁, v₂, v₃) :=
      subset_convexHull ℝ {v₁, v₂, v₃} (by simp)
    have hv₃ : v₃ ∈ triHull2D (v₁, v₂, v₃) :=
      subset_convexHull ℝ {v₁, v₂, v₃} (by simp)
    have hConvT : Convex ℝ (triHull2D (v₁, v₂, v₃)) :=
      convex_convexHull ℝ {v₁, v₂, v₃}
    let s : ℝ := α₂ + α₃
    have hs_pos : 0 < s := by dsimp only [s]; linarith
    have hs_ne : s ≠ 0 := ne_of_gt hs_pos
    let w₂₃ : ℝ × ℝ := (α₂ / s) • v₂ + (α₃ / s) • v₃
    have hw₂₃ : w₂₃ ∈ triHull2D (v₁, v₂, v₃) := by
      refine hConvT hv₂ hv₃ (div_nonneg (le_of_lt hα₂) (le_of_lt hs_pos))
        (div_nonneg (le_of_lt hα₃) (le_of_lt hs_pos)) ?_
      rw [← add_div, div_self hs_ne]
    have hw_in : α₁ • v₁ + s • w₂₃ ∈ triHull2D (v₁, v₂, v₃) :=
      hConvT hv₁ hw₂₃ hα₁ (le_of_lt hs_pos) (by dsimp only [s]; linarith)
    have hw_eq : α₁ • v₁ + s • w₂₃ = α₁ • v₁ + α₂ • v₂ + α₃ • v₃ := by
      dsimp only [w₂₃]
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ α₂ hs_ne,
        mul_div_cancel₀ α₃ hs_ne, ← add_assoc]
    rwa [hw_eq] at hw_in

  have hDenseOffEdge : ∀ (Q : List (ℝ × ℝ))
      (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
      IsSimplePoly2D Q →
      PolyTriangulationData Q 1 tris →
      ∀ x ∈ filledPoly2D Q, ∀ r : ℝ, 0 < r →
        ∃ y : ℝ × ℝ,
          |y.1 - x.1| < r ∧ |y.2 - x.2| < r ∧
          y ∉ polyEdgeSet2D Q ∧ wRay Q y = 1 := by
    intro Q tris hSimp hPT x hx r hr
    rw [hFilledEq Q tris hPT] at hx
    rcases Set.mem_iUnion₂.mp hx with ⟨⟨v₁, v₂, v₃⟩, ht, hx_t⟩
    let e₁ : ℝ × ℝ := v₂ - v₁
    let e₂ : ℝ × ℝ := v₃ - v₁
    have hΔ_pos : 0 < det2D e₁ e₂ := by
      simpa only [Int.cast_one, one_mul] using (hPT.2.1 (v₁, v₂, v₃) ht).2.2.2
    let c_t : ℝ × ℝ := (1 / 3 : ℝ) • v₁ + (1 / 3 : ℝ) • v₂ + (1 / 3 : ℝ) • v₃
    let Dx : ℝ := |c_t.1 - x.1| + |c_t.2 - x.2| + 1
    have hDx_pos : 0 < Dx := by
      dsimp only [Dx]
      linarith [abs_nonneg (c_t.1 - x.1), abs_nonneg (c_t.2 - x.2)]
    have h4Dx_pos : 0 < 4 * Dx := by linarith
    let lam : ℝ := min (1 / 2) (r / (4 * Dx))
    have hlam_pos : 0 < lam := lt_min (by norm_num) (div_pos hr h4Dx_pos)
    have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
    have hlam_le_half : lam ≤ 1 / 2 := min_le_left _ _
    have hlam_Dx : 4 * (lam * Dx) ≤ r := by
      have hle : lam ≤ r / (4 * Dx) := min_le_right _ _
      have hmul : lam * (4 * Dx) ≤ r := (le_div_iff₀ h4Dx_pos).mp hle
      linarith
    let p₀ : ℝ × ℝ := (1 - lam) • x + lam • c_t
    have hlam_exp : lam * Dx = lam * |c_t.1 - x.1| + lam * |c_t.2 - x.2| + lam := by
      dsimp only [Dx]; ring
    have hlam_nn1 : 0 ≤ lam * |c_t.1 - x.1| := mul_nonneg (le_of_lt hlam_pos) (abs_nonneg _)
    have hlam_nn2 : 0 ≤ lam * |c_t.2 - x.2| := mul_nonneg (le_of_lt hlam_pos) (abs_nonneg _)
    have hp₀_1 : |p₀.1 - x.1| < r / 2 := by
      have hsub : p₀.1 - x.1 = lam * (c_t.1 - x.1) := by
        dsimp only [p₀, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
      rw [hsub, abs_mul, abs_of_pos hlam_pos]
      linarith
    have hp₀_2 : |p₀.2 - x.2| < r / 2 := by
      have hsub : p₀.2 - x.2 = lam * (c_t.2 - x.2) := by
        dsimp only [p₀, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
      rw [hsub, abs_mul, abs_of_pos hlam_pos]
      linarith

    let g : ℝ → ℝ × ℝ := fun μ => p₀ + μ • e₁ + (μ ^ 2) • e₂

    have hSegEscape : ∀ a₀ b₀ : ℝ × ℝ, a₀ ≠ b₀ →
        ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ < μ₀ → g μ ∉ segment ℝ a₀ b₀ := by
      intro a₀ b₀ hab
      let d : ℝ × ℝ := b₀ - a₀
      let c₀ : ℝ := det2D d (p₀ - a₀)
      let c₁ : ℝ := det2D d e₁
      let c₂ : ℝ := det2D d e₂
      have hCollin : ∀ z ∈ segment ℝ a₀ b₀, det2D d (z - a₀) = 0 := by
        rintro z ⟨u, v, _, _, huv, rfl⟩
        have hu_eq : u = 1 - v := by linarith
        rw [hu_eq]
        dsimp only [det2D, d, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      have hQuad : ∀ μ : ℝ, det2D d (g μ - a₀) = c₀ + c₁ * μ + c₂ * μ ^ 2 := by
        intro μ
        dsimp only [det2D, g, d, c₀, c₁, c₂, Prod.fst_sub, Prod.snd_sub,
          Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      have hNotBothZero : ¬ (c₁ = 0 ∧ c₂ = 0) := by
        rintro ⟨hc1, hc2⟩
        have hd1 : d.1 * det2D e₁ e₂ = e₁.1 * c₂ - e₂.1 * c₁ := by
          dsimp only [det2D, c₁, c₂]; ring
        have hd2 : d.2 * det2D e₁ e₂ = e₁.2 * c₂ - e₂.2 * c₁ := by
          dsimp only [det2D, c₁, c₂]; ring
        rw [hc1, hc2] at hd1 hd2
        have hd1_zero : d.1 = 0 := by nlinarith
        have hd2_zero : d.2 = 0 := by nlinarith
        apply hab
        ext
        · dsimp only [d, Prod.fst_sub] at hd1_zero; linarith
        · dsimp only [d, Prod.snd_sub] at hd2_zero; linarith
      by_cases hc0 : c₀ = 0
      · by_cases hc1 : c₁ = 0
        · have hc2 : c₂ ≠ 0 := fun hc2 => hNotBothZero ⟨hc1, hc2⟩
          refine ⟨1, zero_lt_one, ?_⟩
          intro μ hμ_lo _ hmem
          have hprod_ne : c₂ * μ ^ 2 ≠ 0 := mul_ne_zero hc2 (pow_ne_zero 2 (ne_of_gt hμ_lo))
          have hval_zero : c₀ + c₁ * μ + c₂ * μ ^ 2 = 0 :=
            (hQuad μ).symm.trans (hCollin (g μ) hmem)
          have hval_eq : c₀ + c₁ * μ + c₂ * μ ^ 2 = c₂ * μ ^ 2 := by rw [hc0, hc1]; ring
          exact hprod_ne (hval_eq ▸ hval_zero)
        · let denom₁ : ℝ := 2 * (|c₂| + 1)
          have hdenom₁_pos : 0 < denom₁ := by
            dsimp only [denom₁]; linarith [abs_nonneg c₂]
          refine ⟨min 1 (|c₁| / denom₁),
            lt_min zero_lt_one (div_pos (abs_pos.mpr hc1) hdenom₁_pos), ?_⟩
          intro μ hμ_lo hμ_hi hmem
          have hμ_mul : μ * denom₁ < |c₁| :=
            (lt_div_iff₀ hdenom₁_pos).mp (lt_of_lt_of_le hμ_hi (min_le_right _ _))
          have habs_c2 : |c₂ * μ| = |c₂| * μ := by rw [abs_mul, abs_of_pos hμ_lo]
          have hexp₁ : μ * denom₁ = 2 * (|c₂| * μ + μ) := by dsimp only [denom₁]; ring
          have hnn_c2μ : 0 ≤ |c₂| * μ := mul_nonneg (abs_nonneg c₂) (le_of_lt hμ_lo)
          have hlt_abs : |c₂ * μ| < |c₁| := by linarith
          have hlin_ne : c₁ + c₂ * μ ≠ 0 := by
            intro hzero
            have heq_neg : c₂ * μ = -c₁ := by linarith
            rw [heq_neg, abs_neg] at hlt_abs
            exact lt_irrefl _ hlt_abs
          have hprod_ne : μ * (c₁ + c₂ * μ) ≠ 0 := mul_ne_zero (ne_of_gt hμ_lo) hlin_ne
          have hval_zero : c₀ + c₁ * μ + c₂ * μ ^ 2 = 0 :=
            (hQuad μ).symm.trans (hCollin (g μ) hmem)
          have hval_eq : c₀ + c₁ * μ + c₂ * μ ^ 2 = μ * (c₁ + c₂ * μ) := by rw [hc0]; ring
          exact hprod_ne (hval_eq ▸ hval_zero)
      · let denom : ℝ := 2 * (|c₁| + |c₂| + 1)
        have hdenom_pos : 0 < denom := by
          dsimp only [denom]; linarith [abs_nonneg c₁, abs_nonneg c₂]
        refine ⟨min 1 (|c₀| / denom), lt_min zero_lt_one (div_pos (abs_pos.mpr hc0) hdenom_pos), ?_⟩
        intro μ hμ_lo hμ_hi hmem
        have hμ_lt1 : μ < 1 := lt_of_lt_of_le hμ_hi (min_le_left _ _)
        have hμ_sq : μ ^ 2 < μ := by nlinarith
        have hμ_sq_pos : 0 < μ ^ 2 := sq_pos_of_pos hμ_lo
        have hμ_mul : μ * denom < |c₀| :=
          (lt_div_iff₀ hdenom_pos).mp (lt_of_lt_of_le hμ_hi (min_le_right _ _))
        have htri : |c₁ * μ + c₂ * μ ^ 2| ≤ |c₁| * μ + |c₂| * μ ^ 2 := by
          calc |c₁ * μ + c₂ * μ ^ 2|
              ≤ |c₁ * μ| + |c₂ * μ ^ 2| := abs_add_le _ _
            _ = |c₁| * |μ| + |c₂| * |μ ^ 2| := by rw [abs_mul, abs_mul]
            _ = |c₁| * μ + |c₂| * μ ^ 2 := by rw [abs_of_pos hμ_lo, abs_of_pos hμ_sq_pos]
        have hsq_le : |c₂| * μ ^ 2 ≤ |c₂| * μ :=
          mul_le_mul_of_nonneg_left (le_of_lt hμ_sq) (abs_nonneg c₂)
        have hexp : μ * denom = 2 * (|c₁| * μ + |c₂| * μ + μ) := by dsimp only [denom]; ring
        have hnn_c1μ : 0 ≤ |c₁| * μ := mul_nonneg (abs_nonneg c₁) (le_of_lt hμ_lo)
        have hnn_c2μ : 0 ≤ |c₂| * μ := mul_nonneg (abs_nonneg c₂) (le_of_lt hμ_lo)
        have hlt_abs : |c₁ * μ + c₂ * μ ^ 2| < |c₀| := by linarith
        have hval_zero : c₀ + c₁ * μ + c₂ * μ ^ 2 = 0 := (hQuad μ).symm.trans (hCollin (g μ) hmem)
        have heq_neg : c₁ * μ + c₂ * μ ^ 2 = -c₀ := by linarith
        rw [heq_neg, abs_neg] at hlt_abs
        exact lt_irrefl _ hlt_abs

    choose μ_fn hμ_pos hμ_avoid using fun i : Fin Q.length =>
      hSegEscape (Q[i.val]'i.isLt)
        (Q[(i.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
        (hSimp.2.1 i)

    have hQ_nonempty : (Finset.univ : Finset (Fin Q.length)).Nonempty :=
      ⟨⟨0, by have := hSimp.1; omega⟩, Finset.mem_univ _⟩
    obtain ⟨i_min, _, hi_min⟩ := Finset.exists_min_image Finset.univ μ_fn hQ_nonempty

    let De : ℝ := |e₁.1| + |e₂.1| + |e₁.2| + |e₂.2| + 1
    have hDe_pos : 0 < De := by
      dsimp only [De]
      linarith [abs_nonneg e₁.1, abs_nonneg e₂.1, abs_nonneg e₁.2, abs_nonneg e₂.2]
    have h4De_pos : 0 < 4 * De := by linarith
    let m_bd : ℝ := min (μ_fn i_min) (min (lam / 12) (r / (4 * De)))
    have hmbd_pos : 0 < m_bd :=
      lt_min (hμ_pos i_min) (lt_min (by linarith) (div_pos hr h4De_pos))
    let μ_star : ℝ := (1 / 2) * m_bd
    have hμ_star_pos : 0 < μ_star := by dsimp only [μ_star]; linarith
    have hμ_star_lt_mbd : μ_star < m_bd := by dsimp only [μ_star]; linarith
    have hμ_star_lt_lam12 : μ_star < lam / 12 :=
      lt_of_lt_of_le hμ_star_lt_mbd (le_trans (min_le_right _ _) (min_le_left _ _))
    have hμ_star_lt1 : μ_star < 1 := by linarith
    have hμ_star_sq_lt : μ_star ^ 2 < μ_star := by nlinarith
    have hμ_star_sq_pos : 0 < μ_star ^ 2 := sq_pos_of_pos hμ_star_pos
    have hμ_star_De : 4 * (μ_star * De) < r := by
      have hlt_div : μ_star < r / (4 * De) :=
        lt_of_lt_of_le hμ_star_lt_mbd (le_trans (min_le_right _ _) (min_le_right _ _))
      have hmul : μ_star * (4 * De) < r := (lt_div_iff₀ h4De_pos).mp hlt_div
      linarith

    let y : ℝ × ℝ := g μ_star

    have hy_not_edge : y ∉ polyEdgeSet2D Q := by
      intro hy_edge
      rcases Set.mem_iUnion.mp hy_edge with ⟨i, hi_seg⟩
      have hlt_i : μ_star < μ_fn i :=
        lt_of_lt_of_le hμ_star_lt_mbd
          (le_trans (min_le_left _ _) (hi_min i (Finset.mem_univ i)))
      exact hμ_avoid i μ_star hμ_star_pos hlt_i hi_seg

    have hμ_De_exp : μ_star * De =
        μ_star * |e₁.1| + μ_star * |e₂.1| + μ_star * |e₁.2| + μ_star * |e₂.2| + μ_star := by
      dsimp only [De]; ring
    have hnn_e11 : 0 ≤ μ_star * |e₁.1| := mul_nonneg (le_of_lt hμ_star_pos) (abs_nonneg _)
    have hnn_e21 : 0 ≤ μ_star * |e₂.1| := mul_nonneg (le_of_lt hμ_star_pos) (abs_nonneg _)
    have hnn_e12 : 0 ≤ μ_star * |e₁.2| := mul_nonneg (le_of_lt hμ_star_pos) (abs_nonneg _)
    have hnn_e22 : 0 ≤ μ_star * |e₂.2| := mul_nonneg (le_of_lt hμ_star_pos) (abs_nonneg _)

    have hy_p₀_1 : |y.1 - p₀.1| < r / 2 := by
      have hsub : y.1 - p₀.1 = μ_star * e₁.1 + μ_star ^ 2 * e₂.1 := by
        dsimp only [y, g, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
      rw [hsub]
      have htri : |μ_star * e₁.1 + μ_star ^ 2 * e₂.1| ≤ μ_star * |e₁.1| + μ_star ^ 2 * |e₂.1| := by
        calc |μ_star * e₁.1 + μ_star ^ 2 * e₂.1|
            ≤ |μ_star * e₁.1| + |μ_star ^ 2 * e₂.1| := abs_add_le _ _
          _ = |μ_star| * |e₁.1| + |μ_star ^ 2| * |e₂.1| := by
              rw [abs_mul μ_star, abs_mul (μ_star ^ 2)]
          _ = μ_star * |e₁.1| + μ_star ^ 2 * |e₂.1| := by
              rw [abs_of_pos hμ_star_pos, abs_of_pos hμ_star_sq_pos]
      have hsq_le : μ_star ^ 2 * |e₂.1| ≤ μ_star * |e₂.1| :=
        mul_le_mul_of_nonneg_right (le_of_lt hμ_star_sq_lt) (abs_nonneg _)
      linarith

    have hy_p₀_2 : |y.2 - p₀.2| < r / 2 := by
      have hsub : y.2 - p₀.2 = μ_star * e₁.2 + μ_star ^ 2 * e₂.2 := by
        dsimp only [y, g, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
      rw [hsub]
      have htri : |μ_star * e₁.2 + μ_star ^ 2 * e₂.2| ≤ μ_star * |e₁.2| + μ_star ^ 2 * |e₂.2| := by
        calc |μ_star * e₁.2 + μ_star ^ 2 * e₂.2|
            ≤ |μ_star * e₁.2| + |μ_star ^ 2 * e₂.2| := abs_add_le _ _
          _ = |μ_star| * |e₁.2| + |μ_star ^ 2| * |e₂.2| := by
              rw [abs_mul μ_star, abs_mul (μ_star ^ 2)]
          _ = μ_star * |e₁.2| + μ_star ^ 2 * |e₂.2| := by
              rw [abs_of_pos hμ_star_pos, abs_of_pos hμ_star_sq_pos]
      have hsq_le : μ_star ^ 2 * |e₂.2| ≤ μ_star * |e₂.2| :=
        mul_le_mul_of_nonneg_right (le_of_lt hμ_star_sq_lt) (abs_nonneg _)
      linarith

    have hy_x_1 : |y.1 - x.1| < r := by
      have hsplit : y.1 - x.1 = (y.1 - p₀.1) + (p₀.1 - x.1) := by ring
      rw [hsplit]
      linarith [abs_add_le (y.1 - p₀.1) (p₀.1 - x.1)]

    have hy_x_2 : |y.2 - x.2| < r := by
      have hsplit : y.2 - x.2 = (y.2 - p₀.2) + (p₀.2 - x.2) := by ring
      rw [hsplit]
      linarith [abs_add_le (y.2 - p₀.2) (p₀.2 - x.2)]

    let α₁ : ℝ := 1 / 3 - μ_star / lam - μ_star ^ 2 / lam
    let α₂ : ℝ := 1 / 3 + μ_star / lam
    let α₃ : ℝ := 1 / 3 + μ_star ^ 2 / lam
    have hdiv1_lt : μ_star / lam < 1 / 12 := (div_lt_iff₀ hlam_pos).mpr (by linarith)
    have hdiv2_lt : μ_star ^ 2 / lam < 1 / 12 := (div_lt_iff₀ hlam_pos).mpr (by linarith)
    have hα₁_nonneg : 0 ≤ α₁ := by dsimp only [α₁]; linarith
    have hα₂_pos : 0 < α₂ := by
      dsimp only [α₂]; linarith [div_pos hμ_star_pos hlam_pos]
    have hα₃_pos : 0 < α₃ := by
      dsimp only [α₃]; linarith [div_pos hμ_star_sq_pos hlam_pos]
    have hα_sum : α₁ + α₂ + α₃ = 1 := by dsimp only [α₁, α₂, α₃]; ring

    let w : ℝ × ℝ := α₁ • v₁ + α₂ • v₂ + α₃ • v₃
    have hw_in_t : w ∈ triHull2D (v₁, v₂, v₃) :=
      hConv3 v₁ v₂ v₃ α₁ α₂ α₃ hα₁_nonneg hα₂_pos hα₃_pos hα_sum
    have hy_comb : y = (1 - lam) • x + lam • w := by
      dsimp only [y, g, p₀, c_t, e₁, e₂, w, α₁, α₂, α₃]
      ext <;>
        simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
        field_simp [hlam_ne] <;>
        ring
    have hy_in_t : y ∈ triHull2D (v₁, v₂, v₃) := by
      rw [hy_comb]
      exact (convex_convexHull ℝ {v₁, v₂, v₃}) hx_t hw_in_t
        (by linarith) (le_of_lt hlam_pos) (by ring)
    have hy_in_D : y ∈ ⋃ t' ∈ tris, triHull2D t' :=
      Set.mem_iUnion₂.mpr ⟨(v₁, v₂, v₃), ht, hy_in_t⟩
    have hwQ_y : wRay Q y = 1 := (hPT.2.2.2.2.1 y hy_not_edge).1.mp hy_in_D
    exact ⟨y, hy_x_1, hy_x_2, hy_not_edge, hwQ_y⟩

  have hComp_seg : ∀ u v : ℝ × ℝ, IsCompact (segment ℝ u v) := by
    intro u v
    rw [← convexHull_pair u v]
    exact Set.Finite.isCompact_convexHull ℝ ((Set.finite_singleton v).insert u)

  have hClosed_poly : ∀ L : List (ℝ × ℝ), IsClosed (polyEdgeSet2D L) :=
    fun L => (isCompact_iUnion (fun _ => hComp_seg _ _)).isClosed

  have hMemBall : ∀ (x y : ℝ × ℝ) (r : ℝ),
      |y.1 - x.1| < r → |y.2 - x.2| < r → y ∈ Metric.ball x r := by
    intro x y r h1 h2
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt h1 h2

  have hOpenSep : ∀ (L : List (ℝ × ℝ)) (x : ℝ × ℝ),
      x ∉ polyEdgeSet2D L →
      ∃ r : ℝ, 0 < r ∧ Disjoint (Metric.ball x r) (polyEdgeSet2D L) := by
    intro L x hx
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (hClosed_poly L).isOpen_compl x hx
    exact ⟨r, hr, Set.disjoint_left.mpr (fun z hz hzL => hsub hz hzL)⟩

  refine ⟨⟨y_p, hyp_not_N, hwN_yp⟩, ⟨y_m, hym_not_S, hwS_ym⟩, ?_, ?_, ?_⟩

  · intro x ⟨hxN, hxS⟩
    have hx_edge_N : x ∈ polyEdgeSet2D Q_N := by
      by_contra hnN
      have hwNx : wRay Q_N x = 1 := by
        rcases hxN with hEdge | hw1
        · exact absurd hEdge hnN
        · exact hw1
      obtain ⟨r, hr, hDisj⟩ := hOpenSep Q_N x hnN
      obtain ⟨y, hy1, hy2, _, hwSy⟩ := hDenseOffEdge Q_S tris_S hSimp_S hPT_S1 x hxS r hr
      have hwNy : wRay Q_N y = 1 :=
        (hWind.2.2.1 Q_N hSimp_N.1 (Metric.ball x r) (convex_ball x r).isPreconnected
          hDisj y (hMemBall x y r hy1 hy2) x (Metric.mem_ball_self hr)).trans hwNx
      have hle := hSum_le1 y
      omega
    have hx_edge_S : x ∈ polyEdgeSet2D Q_S := by
      by_contra hnS
      have hwSx : wRay Q_S x = 1 := by
        rcases hxS with hEdge | hw1
        · exact absurd hEdge hnS
        · exact hw1
      obtain ⟨r, hr, hDisj⟩ := hOpenSep Q_S x hnS
      obtain ⟨y, hy1, hy2, _, hwNy⟩ := hDenseOffEdge Q_N tris_N hSimp_N hPT_N1 x hxN r hr
      have hwSy : wRay Q_S y = 1 :=
        (hWind.2.2.1 Q_S hSimp_S.1 (Metric.ball x r) (convex_ball x r).isPreconnected
          hDisj y (hMemBall x y r hy1 hy2) x (Metric.mem_ball_self hr)).trans hwSx
      have hle := hSum_le1 y
      omega
    exact hEdgeInter ⟨hx_edge_N, hx_edge_S⟩

  · have hEqBall2 : closedSquare2 2 = Metric.closedBall ((0 : ℝ), (0 : ℝ)) 2 := by
      ext q
      simp only [closedSquare2, Set.mem_ofPred_eq, Metric.mem_closedBall,
        Prod.dist_eq, Real.dist_eq, sub_zero, max_le_iff]
    have hConv_sq2 : Convex ℝ (closedSquare2 2) :=
      hEqBall2 ▸ convex_closedBall ((0 : ℝ), (0 : ℝ)) 2
    have hTriSubSq2 : ∀ (Q : List (ℝ × ℝ))
        (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
        PolyTriangulationData Q 1 tris →
        (∀ v ∈ Q, v ∈ closedSquare2 2) →
        ∀ x ∈ filledPoly2D Q, max (|x.1|) (|x.2|) ≤ 2 := by
      intro Q tris hPT hVerts x hx
      rw [hFilledEq Q tris hPT] at hx
      rcases Set.mem_iUnion₂.mp hx with ⟨t, ht, hx_t⟩
      obtain ⟨ht1, ht2, ht3, _⟩ := hPT.2.1 t ht
      have hSub : ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) ⊆ closedSquare2 2 := by
        intro v hv
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl
        · exact hVerts _ ht1
        · exact hVerts _ ht2
        · exact hVerts _ ht3
      have hx_sq : x ∈ closedSquare2 2 := convexHull_min hSub hConv_sq2 hx_t
      exact max_le hx_sq.1 hx_sq.2
    rintro x (hxN | hxS)
    · refine ⟨?_, hTriSubSq2 Q_N tris_N hPT_N1 hVerts_N x hxN⟩
      by_contra hnot
      have hlt : max (|x.1|) (|x.2|) < 1 := not_le.mp hnot
      rcases hxN with hEdge | hw1
      · have hge := hEdges_ge1 x (Or.inl hEdge)
        linarith
      · have hsum0 := hSum_lt1 x hlt
        rcases hwS_01 x with hs0 | hs1 <;> omega
    · refine ⟨?_, hTriSubSq2 Q_S tris_S hPT_S1 hVerts_S x hxS⟩
      by_contra hnot
      have hlt : max (|x.1|) (|x.2|) < 1 := not_le.mp hnot
      rcases hxS with hEdge | hw1
      · have hge := hEdges_ge1 x (Or.inr hEdge)
        linarith
      · have hsum0 := hSum_lt1 x hlt
        rcases hwN_01 x with hn0 | hn1 <;> omega

  · intro x hx hx_not_P
    obtain ⟨r, hr, hDisj_P⟩ := hOpenSep P x hx_not_P
    rcases hx with hxN | hxS
    · obtain ⟨y, hy1, hy2, _, hwNy⟩ := hDenseOffEdge Q_N tris_N hSimp_N hPT_N1 x hxN r hr
      have hge1 : 1 ≤ wRay Q_N y + wRay Q_S y := by
        rcases hwS_01 y with hs0 | hs1 <;> omega
      have hwPy : wRay P y = σ_P := hPin_P y hge1
      exact (hWind.2.2.1 P hPlen3 (Metric.ball x r) (convex_ball x r).isPreconnected
        hDisj_P x (Metric.mem_ball_self hr) y (hMemBall x y r hy1 hy2)).trans hwPy
    · obtain ⟨y, hy1, hy2, _, hwSy⟩ := hDenseOffEdge Q_S tris_S hSimp_S hPT_S1 x hxS r hr
      have hge1 : 1 ≤ wRay Q_N y + wRay Q_S y := by
        rcases hwN_01 y with hn0 | hn1 <;> omega
      have hwPy : wRay P y = σ_P := hPin_P y hge1
      exact (hWind.2.2.1 P hPlen3 (Metric.ball x r) (convex_ball x r).isPreconnected
        hDisj_P x (Metric.mem_ball_self hr) y (hMemBall x y r hy1 hy2)).trans hwPy

