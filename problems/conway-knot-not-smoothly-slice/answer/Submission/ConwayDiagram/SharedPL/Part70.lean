import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part69

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem rotated_box_radial_cone_partition_and_bijection : TetBarySpec →
    ∀ (c_k d_k : ℝ × ℝ) (ρ_d ρ_n z_a z_b : ℝ) (q_dom q_tgt : R3)
      (aL_lo aR_lo aL_b aR_b : ℝ × ℝ)
      (dom_bot tgt_bot dom_top tgt_top : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
      (φ_bot φ_bot_inv φ_top φ_top_inv : ℝ × ℝ → ℝ × ℝ)
      (W W_inv : R3 → R3),
      d_k.1 ^ 2 + d_k.2 ^ 2 = 1 →
      0 < ρ_d →
      0 < ρ_n →
      z_a < z_b →
      let n_k := (-d_k.2, d_k.1)
      let B_k := rotRect2D c_k d_k n_k ρ_d ρ_n
      let B_k_open := openRotRect2D c_k d_k n_k ρ_d ρ_n
      ((q_dom 0, q_dom 1) ∈ B_k_open ∧ z_a < q_dom 2 ∧ q_dom 2 < z_b) →
      ((q_tgt 0, q_tgt 1) ∈ B_k_open ∧ z_a < q_tgt 2 ∧ q_tgt 2 < z_b) →
      ((aL_lo.1 - c_k.1) * d_k.1 + (aL_lo.2 - c_k.2) * d_k.2 = -ρ_d ∧
        |(aL_lo.1 - c_k.1) * n_k.1 + (aL_lo.2 - c_k.2) * n_k.2| < ρ_n) →
      ((aR_lo.1 - c_k.1) * d_k.1 + (aR_lo.2 - c_k.2) * d_k.2 = ρ_d ∧
        |(aR_lo.1 - c_k.1) * n_k.1 + (aR_lo.2 - c_k.2) * n_k.2| < ρ_n) →
      ((aL_b.1 - c_k.1) * d_k.1 + (aL_b.2 - c_k.2) * d_k.2 = -ρ_d ∧
        |(aL_b.1 - c_k.1) * n_k.1 + (aL_b.2 - c_k.2) * n_k.2| < ρ_n) →
      ((aR_b.1 - c_k.1) * d_k.1 + (aR_b.2 - c_k.2) * d_k.2 = ρ_d ∧
        |(aR_b.1 - c_k.1) * n_k.1 + (aR_b.2 - c_k.2) * n_k.2| < ρ_n) →
      IsPairedTri2D B_k dom_bot tgt_bot φ_bot φ_bot_inv →
      IsPairedTri2D B_k dom_top tgt_top φ_top φ_top_inv →
      (∀ p ∈ B_k \ B_k_open,
        W (liftPt2D z_a p) = liftPt2D z_a (φ_bot p) ∧
        W_inv (liftPt2D z_a p) = liftPt2D z_a (φ_bot_inv p) ∧
        W (liftPt2D z_b p) = liftPt2D z_b (φ_top p) ∧
        W_inv (liftPt2D z_b p) = liftPt2D z_b (φ_top_inv p)) →
      (∀ k : Fin 6,
        let s_lo := (vboxBdrySegs c_k d_k ρ_d ρ_n aL_lo aR_lo)[k.val]'(by simp [vboxBdrySegs])
        let s_b := (vboxBdrySegs c_k d_k ρ_d ρ_n aL_b aR_b)[k.val]'(by simp [vboxBdrySegs])
        ∀ pair ∈ vboxWall2Tris z_a z_b s_lo.1 s_lo.2 s_b.1 s_b.2
            s_lo.1 s_lo.2 s_lo.1 s_lo.2 s_lo.1 s_lo.2,
          ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
            W (α • pair.1.1 + β • pair.1.2.1 + γ • pair.1.2.2) =
              α • pair.2.1 + β • pair.2.2.1 + γ • pair.2.2.2 ∧
            W_inv (α • pair.2.1 + β • pair.2.2.1 + γ • pair.2.2.2) =
              α • pair.1.1 + β • pair.1.2.1 + γ • pair.1.2.2) →
      ∃ (L_box : List (Tet3 × Tet3)) (Φ_box Φ_box_inv : R3 → R3),
        L_box ≠ [] ∧
        (∀ p ∈ L_box, 0 < tetDet p.1 ∧ 0 < tetDet p.2) ∧
        IsPolyCellPartition {x : R3 | (x 0, x 1) ∈ B_k ∧ z_a ≤ x 2 ∧ x 2 ≤ z_b}
          (L_box.map (fun p => tetCell p.1)) ∧
        IsPolyCellPartition {x : R3 | (x 0, x 1) ∈ B_k ∧ z_a ≤ x 2 ∧ x 2 ≤ z_b}
          (L_box.map (fun p => tetCell p.2)) ∧
        (∀ p ∈ L_box, ∀ x ∈ polyCellSet (tetCell p.1), tetAffineMap p.1 p.2 x = Φ_box x) ∧
        (∀ p ∈ L_box, ∀ y ∈ polyCellSet (tetCell p.2), tetAffineMap p.2 p.1 y = Φ_box_inv y) ∧
        (∀ p ∈ B_k,
          Φ_box (liftPt2D z_a p) = liftPt2D z_a (φ_bot p) ∧
          Φ_box_inv (liftPt2D z_a p) = liftPt2D z_a (φ_bot_inv p) ∧
          Φ_box (liftPt2D z_b p) = liftPt2D z_b (φ_top p) ∧
          Φ_box_inv (liftPt2D z_b p) = liftPt2D z_b (φ_top_inv p)) ∧
        (∀ x : R3, (x 0, x 1) ∈ B_k \ B_k_open → z_a ≤ x 2 → x 2 ≤ z_b →
          Φ_box x = W x ∧ Φ_box_inv x = W_inv x) ∧
        (∀ b : R3, (b 0, b 1) ∈ B_k → z_a ≤ b 2 → b 2 ≤ z_b →
          ((b 0, b 1) ∈ B_k \ B_k_open ∨ b 2 = z_a ∨ b 2 = z_b) →
          ∀ t ∈ Set.Icc (0 : ℝ) 1,
            Φ_box ((1 - t) • q_dom + t • b) = (1 - t) • q_tgt + t • Φ_box b) :=
by
  classical
  intro hTetBary c_k d_k ρ_d ρ_n z_a z_b q_dom q_tgt aL_lo aR_lo aL_b aR_b
    dom_bot tgt_bot dom_top tgt_top φ_bot φ_bot_inv φ_top φ_top_inv W W_inv
    hd hρ_d hρ_n hz_ab n_k B_k B_k_open hq_dom hq_tgt
    haL_lo haR_lo haL_b haR_b hPaired_bot hPaired_top hSeam hWall

  have hLift0 : ∀ (z : ℝ) (p : ℝ × ℝ), (liftPt2D z p) 0 = p.1 := by
    intro z p; simp [liftPt2D, BraidClosure.mkR3]
  have hLift1 : ∀ (z : ℝ) (p : ℝ × ℝ), (liftPt2D z p) 1 = p.2 := by
    intro z p; simp [liftPt2D, BraidClosure.mkR3]
  have hLift2 : ∀ (z : ℝ) (p : ℝ × ℝ), (liftPt2D z p) 2 = z := by
    intro z p; simp [liftPt2D, BraidClosure.mkR3]
  have hLiftPair : ∀ (z : ℝ) (p : ℝ × ℝ), ((liftPt2D z p) 0, (liftPt2D z p) 1) = p := by
    intro z p; exact Prod.ext (hLift0 z p) (hLift1 z p)
  have hLiftEta : ∀ (x : R3) (z : ℝ), x 2 = z → liftPt2D z (x 0, x 1) = x := by
    intro x z hz
    ext i
    fin_cases i <;> simp [liftPt2D, BraidClosure.mkR3, hz]
  have hLiftComb : ∀ (z₁ z₂ z₃ : ℝ) (p₁ p₂ p₃ : ℝ × ℝ) (α β γ : ℝ),
      α • liftPt2D z₁ p₁ + β • liftPt2D z₂ p₂ + γ • liftPt2D z₃ p₃ =
        liftPt2D (α * z₁ + β * z₂ + γ * z₃) (α • p₁ + β • p₂ + γ • p₃) := by
    intro z₁ z₂ z₃ p₁ p₂ p₃ α β γ
    ext i
    fin_cases i <;> simp [liftPt2D, BraidClosure.mkR3] <;> ring

  
  have hVboxU : ∀ u v : ℝ,
      ((vboxPtDN c_k d_k u v).1 - c_k.1) * d_k.1 +
        ((vboxPtDN c_k d_k u v).2 - c_k.2) * d_k.2 = u := by
    intro u v; dsimp only [vboxPtDN]; linear_combination u * hd
  have hVboxV : ∀ u v : ℝ,
      ((vboxPtDN c_k d_k u v).1 - c_k.1) * (-d_k.2) +
        ((vboxPtDN c_k d_k u v).2 - c_k.2) * d_k.1 = v := by
    intro u v; dsimp only [vboxPtDN]; linear_combination v * hd
  have hVboxEta : ∀ p : ℝ × ℝ,
      vboxPtDN c_k d_k ((p.1 - c_k.1) * d_k.1 + (p.2 - c_k.2) * d_k.2)
        ((p.1 - c_k.1) * (-d_k.2) + (p.2 - c_k.2) * d_k.1) = p := by
    intro p
    ext
    · dsimp only [vboxPtDN]; linear_combination (p.1 - c_k.1) * hd
    · dsimp only [vboxPtDN]; linear_combination (p.2 - c_k.2) * hd
  have hDet2_uv : ∀ w₁ w₂ : ℝ × ℝ,
      det2D w₁ w₂ =
        (w₁.1 * d_k.1 + w₁.2 * d_k.2) * (w₂.1 * (-d_k.2) + w₂.2 * d_k.1) -
        (w₁.1 * (-d_k.2) + w₁.2 * d_k.1) * (w₂.1 * d_k.1 + w₂.2 * d_k.2) := by
    intro w₁ w₂
    dsimp only [det2D]
    linear_combination -(w₁.1 * w₂.2 - w₁.2 * w₂.1) * hd
  have hVboxAff : ∀ u₁ v₁ u₂ v₂ t : ℝ,
      vboxPtDN c_k d_k u₁ v₁ + t • (vboxPtDN c_k d_k u₂ v₂ - vboxPtDN c_k d_k u₁ v₁) =
        vboxPtDN c_k d_k (u₁ + t * (u₂ - u₁)) (v₁ + t * (v₂ - v₁)) := by
    intro u₁ v₁ u₂ v₂ t
    dsimp only [vboxPtDN]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  have hDet2_vbox : ∀ (p : ℝ × ℝ) (u₁ v₁ u₂ v₂ : ℝ),
      det2D (vboxPtDN c_k d_k u₂ v₂ - vboxPtDN c_k d_k u₁ v₁) (p - vboxPtDN c_k d_k u₁ v₁) =
        (u₂ - u₁) * (((p.1 - c_k.1) * (-d_k.2) + (p.2 - c_k.2) * d_k.1) - v₁) -
        (v₂ - v₁) * (((p.1 - c_k.1) * d_k.1 + (p.2 - c_k.2) * d_k.2) - u₁) := by
    intro p u₁ v₁ u₂ v₂
    rw [hDet2_uv]
    simp only [Prod.fst_sub, Prod.snd_sub]
    have hu₁ := hVboxU u₁ v₁
    have hv₁ := hVboxV u₁ v₁
    have hu₂ := hVboxU u₂ v₂
    have hv₂ := hVboxV u₂ v₂
    have hEu : ((vboxPtDN c_k d_k u₂ v₂).1 - (vboxPtDN c_k d_k u₁ v₁).1) * d_k.1 +
        ((vboxPtDN c_k d_k u₂ v₂).2 - (vboxPtDN c_k d_k u₁ v₁).2) * d_k.2 = u₂ - u₁ := by
      linear_combination hu₂ - hu₁
    have hEv : ((vboxPtDN c_k d_k u₂ v₂).1 - (vboxPtDN c_k d_k u₁ v₁).1) * (-d_k.2) +
        ((vboxPtDN c_k d_k u₂ v₂).2 - (vboxPtDN c_k d_k u₁ v₁).2) * d_k.1 = v₂ - v₁ := by
      linear_combination hv₂ - hv₁
    have hWu : (p.1 - (vboxPtDN c_k d_k u₁ v₁).1) * d_k.1 +
        (p.2 - (vboxPtDN c_k d_k u₁ v₁).2) * d_k.2 =
        ((p.1 - c_k.1) * d_k.1 + (p.2 - c_k.2) * d_k.2) - u₁ := by
      linear_combination -hu₁
    have hWv : (p.1 - (vboxPtDN c_k d_k u₁ v₁).1) * (-d_k.2) +
        (p.2 - (vboxPtDN c_k d_k u₁ v₁).2) * d_k.1 =
        ((p.1 - c_k.1) * (-d_k.2) + (p.2 - c_k.2) * d_k.1) - v₁ := by
      linear_combination -hv₁
    rw [hEu, hEv, hWu, hWv]
  have hDet3_uv : ∀ e₁ e₂ e₃ : R3,
      det3Vec e₁ e₂ e₃ =
        (e₁ 0 * d_k.1 + e₁ 1 * d_k.2) *
          ((e₂ 0 * (-d_k.2) + e₂ 1 * d_k.1) * e₃ 2 - e₂ 2 * (e₃ 0 * (-d_k.2) + e₃ 1 * d_k.1)) -
        (e₁ 0 * (-d_k.2) + e₁ 1 * d_k.1) *
          ((e₂ 0 * d_k.1 + e₂ 1 * d_k.2) * e₃ 2 - e₂ 2 * (e₃ 0 * d_k.1 + e₃ 1 * d_k.2)) +
        e₁ 2 *
          ((e₂ 0 * d_k.1 + e₂ 1 * d_k.2) * (e₃ 0 * (-d_k.2) + e₃ 1 * d_k.1) -
           (e₂ 0 * (-d_k.2) + e₂ 1 * d_k.1) * (e₃ 0 * d_k.1 + e₃ 1 * d_k.2)) := by
    intro e₁ e₂ e₃
    calc det3Vec e₁ e₂ e₃
        = det3Vec e₁ e₂ e₃ * (d_k.1 ^ 2 + d_k.2 ^ 2) := by rw [hd, mul_one]
      _ = _ := by dsimp only [det3Vec]; ring
  have hTetDetShift : ∀ q A B C : R3,
      tetDet (q, A, B, C) = det3Vec (A - q) (B - A) (C - A) := by
    intro q A B C
    dsimp only [tetDet, det3Vec]
    simp only [PiLp.sub_apply]
    ring

  have hConv_Bk : Convex ℝ B_k := by
    intro p hp q hq a b ha hb hab
    have hd_eq : ((a • p + b • q).1 - c_k.1) * d_k.1 + ((a • p + b • q).2 - c_k.2) * d_k.2 =
        a * ((p.1 - c_k.1) * d_k.1 + (p.2 - c_k.2) * d_k.2) +
        b * ((q.1 - c_k.1) * d_k.1 + (q.2 - c_k.2) * d_k.2) := by
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      rw [show b = 1 - a by linarith]; ring
    have hn_eq : ((a • p + b • q).1 - c_k.1) * n_k.1 + ((a • p + b • q).2 - c_k.2) * n_k.2 =
        a * ((p.1 - c_k.1) * n_k.1 + (p.2 - c_k.2) * n_k.2) +
        b * ((q.1 - c_k.1) * n_k.1 + (q.2 - c_k.2) * n_k.2) := by
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      rw [show b = 1 - a by linarith]; ring
    refine ⟨?_, ?_⟩
    · change |((a • p + b • q).1 - c_k.1) * d_k.1 + ((a • p + b • q).2 - c_k.2) * d_k.2| ≤ ρ_d
      rw [hd_eq]
      calc |a * ((p.1 - c_k.1) * d_k.1 + (p.2 - c_k.2) * d_k.2) +
            b * ((q.1 - c_k.1) * d_k.1 + (q.2 - c_k.2) * d_k.2)|
          ≤ |a * ((p.1 - c_k.1) * d_k.1 + (p.2 - c_k.2) * d_k.2)| +
            |b * ((q.1 - c_k.1) * d_k.1 + (q.2 - c_k.2) * d_k.2)| := abs_add_le _ _
        _ = a * |(p.1 - c_k.1) * d_k.1 + (p.2 - c_k.2) * d_k.2| +
            b * |(q.1 - c_k.1) * d_k.1 + (q.2 - c_k.2) * d_k.2| := by
              rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * ρ_d + b * ρ_d :=
              add_le_add (mul_le_mul_of_nonneg_left hp.1 ha) (mul_le_mul_of_nonneg_left hq.1 hb)
        _ = ρ_d := by linear_combination ρ_d * hab
    · change |((a • p + b • q).1 - c_k.1) * n_k.1 + ((a • p + b • q).2 - c_k.2) * n_k.2| ≤ ρ_n
      rw [hn_eq]
      calc |a * ((p.1 - c_k.1) * n_k.1 + (p.2 - c_k.2) * n_k.2) +
            b * ((q.1 - c_k.1) * n_k.1 + (q.2 - c_k.2) * n_k.2)|
          ≤ |a * ((p.1 - c_k.1) * n_k.1 + (p.2 - c_k.2) * n_k.2)| +
            |b * ((q.1 - c_k.1) * n_k.1 + (q.2 - c_k.2) * n_k.2)| := abs_add_le _ _
        _ = a * |(p.1 - c_k.1) * n_k.1 + (p.2 - c_k.2) * n_k.2| +
            b * |(q.1 - c_k.1) * n_k.1 + (q.2 - c_k.2) * n_k.2| := by
              rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * ρ_n + b * ρ_n :=
              add_le_add (mul_le_mul_of_nonneg_left hp.2 ha) (mul_le_mul_of_nonneg_left hq.2 hb)
        _ = ρ_n := by linear_combination ρ_n * hab

  have hTriHullBary : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (p : ℝ × ℝ),
      p ∈ triHull2D t →
      ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
        p = α • t.1 + β • t.2.1 + γ • t.2.2 := by
    intro t
    let S : Set (ℝ × ℝ) := {q | ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
      q = α • t.1 + β • t.2.1 + γ • t.2.2}
    have hSub : ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) ⊆ S := by
      rintro q (rfl | rfl | rfl)
      · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by ring, by simp⟩
      · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by ring, by simp⟩
      · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by ring, by simp⟩
    have hConvS : Convex ℝ S := by
      rintro q₁ ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hsum₁, rfl⟩
        q₂ ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hsum₂, rfl⟩ a b ha hb hab
      refine ⟨a * α₁ + b * α₂, a * β₁ + b * β₂, a * γ₁ + b * γ₂,
        by positivity, by positivity, by positivity, by nlinarith, ?_⟩
      ext <;> simp <;> ring
    exact convexHull_min hSub hConvS

  have hTriIntOfPos : ∀ (t : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (w₀ w₁ w₂ : ℝ),
      0 < det2D (t.2.1 - t.1) (t.2.2 - t.1) →
      0 < w₀ → 0 < w₁ → 0 < w₂ → w₀ + w₁ + w₂ = 1 →
      w₀ • t.1 + w₁ • t.2.1 + w₂ • t.2.2 ∈ triInt2D t := by
    intro t w₀ w₁ w₂ hDet hw₀ hw₁ hw₂ hwsum
    let p := w₀ • t.1 + w₁ • t.2.1 + w₂ • t.2.2
    have hA : t.1 ∈ triHull2D t := subset_convexHull ℝ _ (by simp)
    have hB : t.2.1 ∈ triHull2D t := subset_convexHull ℝ _ (by simp)
    have hC : t.2.2 ∈ triHull2D t := subset_convexHull ℝ _ (by simp)
    have hBC : (w₁ / (w₁ + w₂)) • t.2.1 + (w₂ / (w₁ + w₂)) • t.2.2 ∈ triHull2D t :=
      (convex_convexHull ℝ _) hB hC (by positivity) (by positivity)
        (by rw [← add_div, div_self (by linarith)])
    have hp_eq : p = w₀ • t.1 + (w₁ + w₂) • ((w₁ / (w₁ + w₂)) • t.2.1 + (w₂ / (w₁ + w₂)) • t.2.2) := by
      have hne : w₁ + w₂ ≠ 0 := by linarith
      dsimp only [p]
      ext <;> simp <;> field_simp [hne] <;> ring
    have hp_hull : p ∈ triHull2D t := by
      rw [hp_eq]
      exact (convex_convexHull ℝ _) hA hBC (le_of_lt hw₀) (by linarith) (by linarith)
    refine ⟨hp_hull, ?_⟩
    rintro ((hsegAB | hsegBC) | hsegCA)
    · rcases hsegAB with ⟨a, b, _, _, hab, hcomb⟩
      have hd1 : det2D (t.2.1 - t.1) (p - t.1) = w₂ * det2D (t.2.1 - t.1) (t.2.2 - t.1) := by
        dsimp only [p, det2D]
        simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        rw [show w₀ = 1 - w₁ - w₂ by linarith]; ring
      have hd0 : det2D (t.2.1 - t.1) (p - t.1) = 0 := by
        dsimp only [p]
        rw [← hcomb]
        dsimp only [det2D]
        simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        rw [show a = 1 - b by linarith]; ring
      nlinarith
    · rcases hsegBC with ⟨a, b, _, _, hab, hcomb⟩
      have hd1 : det2D (t.2.2 - t.2.1) (p - t.2.1) = w₀ * det2D (t.2.1 - t.1) (t.2.2 - t.1) := by
        dsimp only [p, det2D]
        simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        rw [show w₁ = 1 - w₀ - w₂ by linarith]; ring
      have hd0 : det2D (t.2.2 - t.2.1) (p - t.2.1) = 0 := by
        dsimp only [p]
        rw [← hcomb]
        dsimp only [det2D]
        simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        rw [show a = 1 - b by linarith]; ring
      nlinarith
    · rcases hsegCA with ⟨a, b, _, _, hab, hcomb⟩
      have hd1 : det2D (p - t.1) (t.2.2 - t.1) = w₁ * det2D (t.2.1 - t.1) (t.2.2 - t.1) := by
        dsimp only [p, det2D]
        simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        rw [show w₀ = 1 - w₁ - w₂ by linarith]; ring
      have hd0 : det2D (p - t.1) (t.2.2 - t.1) = 0 := by
        dsimp only [p]
        rw [← hcomb]
        dsimp only [det2D]
        simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        rw [show a = 1 - b by linarith]; ring
      nlinarith

  
  let B_box : Set R3 := {x : R3 | (x 0, x 1) ∈ B_k ∧ z_a ≤ x 2 ∧ x 2 ≤ z_b}
  have hConv_Box : Convex ℝ B_box := by
    intro x hx y hy a b ha hb hab
    have hxy : (a • (x 0, x 1) + b • (y 0, y 1)) = ((a • x + b • y) 0, (a • x + b • y) 1) := by
      ext <;> simp
    refine ⟨hxy ▸ hConv_Bk hx.1 hy.1 ha hb hab, ?_, ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [show b = 1 - a by linarith]; nlinarith [hx.2.1, hy.2.1]
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [show b = 1 - a by linarith]; nlinarith [hx.2.2, hy.2.2]

  have hFaceValLin : ∀ (q : R3) (m : Fin 6) (a b : ℝ) (w₁ w₂ : R3),
      rotBoxFaceVal c_k d_k ρ_d ρ_n z_a z_b q m (a • w₁ + b • w₂) =
        a * rotBoxFaceVal c_k d_k ρ_d ρ_n z_a z_b q m w₁ +
        b * rotBoxFaceVal c_k d_k ρ_d ρ_n z_a z_b q m w₂ := by
    intro q m a b w₁ w₂
    fin_cases m <;> simp only [rotBoxFaceVal, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

  have hFaceValLin3 : ∀ (q : R3) (m : Fin 6) (a b c : ℝ) (w₁ w₂ w₃ : R3),
      rotBoxFaceVal c_k d_k ρ_d ρ_n z_a z_b q m (a • w₁ + b • w₂ + c • w₃) =
        a * rotBoxFaceVal c_k d_k ρ_d ρ_n z_a z_b q m w₁ +
        b * rotBoxFaceVal c_k d_k ρ_d ρ_n z_a z_b q m w₂ +
        c * rotBoxFaceVal c_k d_k ρ_d ρ_n z_a z_b q m w₃ := by
    intro q m a b c w₁ w₂ w₃
    have h1 := hFaceValLin q m 1 c (a • w₁ + b • w₂) w₃
    rw [one_smul, one_mul] at h1
    rw [h1, hFaceValLin q m a b w₁ w₂]

  have hGaugeLeIff : ∀ (q w : R3) (C : ℝ),
      rotBoxGauge c_k d_k ρ_d ρ_n z_a z_b q w ≤ C ↔
        ∀ m : Fin 6, rotBoxFaceVal c_k d_k ρ_d ρ_n z_a z_b q m w ≤ C := by
    intro q w C
    dsimp only [rotBoxGauge]
    simp only [max_le_iff]
    constructor
    · rintro ⟨⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩, ⟨h4, h5⟩⟩ m
      fin_cases m
      · exact h0
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact h5
    · intro h
      exact ⟨⟨⟨h ⟨0, by decide⟩, h ⟨1, by decide⟩⟩,
              ⟨h ⟨2, by decide⟩, h ⟨3, by decide⟩⟩⟩,
             ⟨h ⟨4, by decide⟩, h ⟨5, by decide⟩⟩⟩

  have hLeGauge : ∀ (q w : R3) (m : Fin 6),
      rotBoxFaceVal c_k d_k ρ_d ρ_n z_a z_b q m w ≤ rotBoxGauge c_k d_k ρ_d ρ_n z_a z_b q w := by
    intro q w m
    exact (hGaugeLeIff q w _).mp le_rfl m

  have hGaugeSmul : ∀ (q w : R3) (c : ℝ), 0 ≤ c →
      rotBoxGauge c_k d_k ρ_d ρ_n z_a z_b q (c • w) =
        c * rotBoxGauge c_k d_k ρ_d ρ_n z_a z_b q w := by
    intro q w c hc
    have hf : ∀ m : Fin 6,
        rotBoxFaceVal c_k d_k ρ_d ρ_n z_a z_b q m (c • w) =
          c * rotBoxFaceVal c_k d_k ρ_d ρ_n z_a z_b q m w := by
      intro m
      have h := hFaceValLin q m c 0 w 0
      simpa using h
    dsimp only [rotBoxGauge]
    simp only [hf, mul_max_of_nonneg _ _ hc]

  have hGaugeZero : ∀ q : R3, rotBoxGauge c_k d_k ρ_d ρ_n z_a z_b q 0 = 0 := by
    intro q
    have h := hGaugeSmul q 0 0 le_rfl
    simpa using h

  have hGaugeSuite : ∀ (q : R3),
      ((q 0, q 1) ∈ B_k_open ∧ z_a < q 2 ∧ q 2 < z_b) →
      (∀ w : R3, 0 ≤ rotBoxGauge c_k d_k ρ_d ρ_n z_a z_b q w) ∧
      (∀ w : R3, rotBoxGauge c_k d_k ρ_d ρ_n z_a z_b q w ≤ 0 → w = 0) ∧
      (∀ x : R3, x ∈ B_box ↔ rotBoxGauge c_k d_k ρ_d ρ_n z_a z_b q (x - q) ≤ 1) ∧
      (∀ (m : Fin 6) (x : R3),
        rotBoxOnFace c_k d_k ρ_d ρ_n z_a z_b m x ↔
          rotBoxFaceVal c_k d_k ρ_d ρ_n z_a z_b q m (x - q) = 1) ∧
      (∀ b : R3, b ∈ B_box →
        (((b 0, b 1) ∈ B_k \ B_k_open ∨ b 2 = z_a ∨ b 2 = z_b) ↔
          rotBoxGauge c_k d_k ρ_d ρ_n z_a z_b q (b - q) = 1)) ∧
      (∀ (m : Fin 6) (A B C : R3) (b₁ b₂ b₃ : ℝ),
        A ∈ B_box → B ∈ B_box → C ∈ B_box →
        rotBoxOnFace c_k d_k ρ_d ρ_n z_a z_b m A →
        rotBoxOnFace c_k d_k ρ_d ρ_n z_a z_b m B →
        rotBoxOnFace c_k d_k ρ_d ρ_n z_a z_b m C →
        0 ≤ b₁ → 0 ≤ b₂ → 0 ≤ b₃ →
        rotBoxGauge c_k d_k ρ_d ρ_n z_a z_b q
          (b₁ • (A - q) + b₂ • (B - q) + b₃ • (C - q)) = b₁ + b₂ + b₃) := by
    intro q ⟨⟨hq_u, hq_v⟩, hq_za, hq_zb⟩
    rcases abs_lt.mp hq_u with ⟨hq_u_lo, hq_u_hi⟩
    rcases abs_lt.mp hq_v with ⟨hq_v_lo, hq_v_hi⟩
    let uq := (q 0 - c_k.1) * d_k.1 + (q 1 - c_k.2) * d_k.2
    let vq := (q 0 - c_k.1) * (-d_k.2) + (q 1 - c_k.2) * d_k.1
    have hD0 : 0 < ρ_d - uq := by dsimp only [uq]; linarith
    have hD1 : 0 < ρ_d + uq := by dsimp only [uq]; linarith
    have hD2 : 0 < ρ_n - vq := by dsimp only [vq]; linarith
    have hD3 : 0 < ρ_n + vq := by dsimp only [vq]; linarith
    have hD4 : 0 < z_b - q 2 := by linarith
    have hD5 : 0 < q 2 - z_a := by linarith
    have hNonneg : ∀ w : R3, 0 ≤ rotBoxGauge c_k d_k ρ_d ρ_n z_a z_b q w := by
      intro w
      let u0 := w 0 * d_k.1 + w 1 * d_k.2
      by_cases hu : 0 ≤ u0
      · have hle := hLeGauge q w ⟨0, by decide⟩
        simp only [rotBoxFaceVal] at hle
        exact le_trans (div_nonneg hu (le_of_lt hD0)) hle
      · have hnu : 0 ≤ -u0 := by linarith
        have hle := hLeGauge q w ⟨1, by decide⟩
        simp only [rotBoxFaceVal] at hle
        exact le_trans (div_nonneg hnu (le_of_lt hD1)) hle
    have hZero : ∀ w : R3, rotBoxGauge c_k d_k ρ_d ρ_n z_a z_b q w ≤ 0 → w = 0 := by
      intro w hw
      rw [hGaugeLeIff] at hw
      have hf0 := (div_le_iff₀ hD0).mp (hw ⟨0, by decide⟩)
      have hf1 := (div_le_iff₀ hD1).mp (hw ⟨1, by decide⟩)
      have hf2 := (div_le_iff₀ hD2).mp (hw ⟨2, by decide⟩)
      have hf3 := (div_le_iff₀ hD3).mp (hw ⟨3, by decide⟩)
      have hf4 := (div_le_iff₀ hD4).mp (hw ⟨4, by decide⟩)
      have hf5 := (div_le_iff₀ hD5).mp (hw ⟨5, by decide⟩)
      dsimp only [rotBoxFaceVal] at hf0 hf1 hf2 hf3 hf4 hf5
      have hu0 : w 0 * d_k.1 + w 1 * d_k.2 = 0 := by linarith
      have hv0 : w 0 * (-d_k.2) + w 1 * d_k.1 = 0 := by linarith
      have hw2 : w 2 = 0 := by linarith
      have hw0 : w 0 = 0 := by
        linear_combination d_k.1 * hu0 - d_k.2 * hv0 - (w 0) * hd
      have hw1 : w 1 = 0 := by
        linear_combination d_k.2 * hu0 + d_k.1 * hv0 - (w 1) * hd
      ext i
      fin_cases i
      · exact hw0
      · exact hw1
      · exact hw2
    have hInBox : ∀ x : R3, x ∈ B_box ↔ rotBoxGauge c_k d_k ρ_d ρ_n z_a z_b q (x - q) ≤ 1 := by
      intro x
      rw [hGaugeLeIff]
      constructor
      · rintro ⟨⟨hxu, hxv⟩, hxza, hxzb⟩ m
        rcases abs_le.mp hxu with ⟨hxu_lo, hxu_hi⟩
        rcases abs_le.mp hxv with ⟨hxv_lo, hxv_hi⟩
        fin_cases m
        · exact (div_le_one hD0).mpr (by dsimp only [uq]; simp only [PiLp.sub_apply]; linarith)
        · exact (div_le_one hD1).mpr (by dsimp only [uq]; simp only [PiLp.sub_apply]; linarith)
        · exact (div_le_one hD2).mpr (by dsimp only [vq, n_k] at hxv_lo hxv_hi ⊢; simp only [PiLp.sub_apply]; linarith)
        · exact (div_le_one hD3).mpr (by dsimp only [vq, n_k] at hxv_lo hxv_hi ⊢; simp only [PiLp.sub_apply]; linarith)
        · exact (div_le_one hD4).mpr (by simp only [PiLp.sub_apply]; linarith)
        · exact (div_le_one hD5).mpr (by simp only [PiLp.sub_apply]; linarith)
      · intro hm
        have hm0 := (div_le_one hD0).mp (hm ⟨0, by decide⟩)
        have hm1 := (div_le_one hD1).mp (hm ⟨1, by decide⟩)
        have hm2 := (div_le_one hD2).mp (hm ⟨2, by decide⟩)
        have hm3 := (div_le_one hD3).mp (hm ⟨3, by decide⟩)
        have hm4 := (div_le_one hD4).mp (hm ⟨4, by decide⟩)
        have hm5 := (div_le_one hD5).mp (hm ⟨5, by decide⟩)
        simp only [PiLp.sub_apply] at hm0 hm1 hm2 hm3 hm4 hm5
        refine ⟨⟨abs_le.mpr ⟨by dsimp only [uq] at hm1; linarith, by dsimp only [uq] at hm0; linarith⟩,
                 abs_le.mpr ⟨by dsimp only [vq, n_k] at hm3 ⊢; linarith,
                             by dsimp only [vq, n_k] at hm2 ⊢; linarith⟩⟩,
                by linarith, by linarith⟩
    have hOnFace : ∀ (m : Fin 6) (x : R3),
        rotBoxOnFace c_k d_k ρ_d ρ_n z_a z_b m x ↔
          rotBoxFaceVal c_k d_k ρ_d ρ_n z_a z_b q m (x - q) = 1 := by
      intro m x
      fin_cases m
      · simp only [rotBoxOnFace, rotBoxFaceVal]
        rw [div_eq_one_iff_eq (ne_of_gt hD0)]
        simp only [PiLp.sub_apply]; constructor <;> intro h <;> linarith
      · simp only [rotBoxOnFace, rotBoxFaceVal]
        rw [div_eq_one_iff_eq (ne_of_gt hD1)]
        simp only [PiLp.sub_apply]; constructor <;> intro h <;> linarith
      · simp only [rotBoxOnFace, rotBoxFaceVal]
        rw [div_eq_one_iff_eq (ne_of_gt hD2)]
        simp only [PiLp.sub_apply]; constructor <;> intro h <;> linarith
      · simp only [rotBoxOnFace, rotBoxFaceVal]
        rw [div_eq_one_iff_eq (ne_of_gt hD3)]
        simp only [PiLp.sub_apply]; constructor <;> intro h <;> linarith
      · simp only [rotBoxOnFace, rotBoxFaceVal]
        rw [div_eq_one_iff_eq (ne_of_gt hD4)]
        simp only [PiLp.sub_apply]; constructor <;> intro h <;> linarith
      · simp only [rotBoxOnFace, rotBoxFaceVal]
        rw [div_eq_one_iff_eq (ne_of_gt hD5)]
        simp only [PiLp.sub_apply]; constructor <;> intro h <;> linarith
    have hBdry : ∀ b : R3, b ∈ B_box →
        (((b 0, b 1) ∈ B_k \ B_k_open ∨ b 2 = z_a ∨ b 2 = z_b) ↔
          rotBoxGauge c_k d_k ρ_d ρ_n z_a z_b q (b - q) = 1) := by
      intro b hb
      have hle1 : rotBoxGauge c_k d_k ρ_d ρ_n z_a z_b q (b - q) ≤ 1 := (hInBox b).mp hb
      constructor
      · intro hbdry
        apply le_antisymm hle1
        have hex : ∃ m : Fin 6, rotBoxOnFace c_k d_k ρ_d ρ_n z_a z_b m b := by
          rcases hbdry with ⟨hbB, hbNO⟩ | hza | hzb
          · by_contra hnone
            push Not at hnone
            have h0 := hnone ⟨0, by decide⟩
            have h1 := hnone ⟨1, by decide⟩
            have h2 := hnone ⟨2, by decide⟩
            have h3 := hnone ⟨3, by decide⟩
            simp only [rotBoxOnFace] at h0 h1 h2 h3
            rcases abs_le.mp hbB.1 with ⟨hu1, hu2⟩
            rcases abs_le.mp hbB.2 with ⟨hv1, hv2⟩
            dsimp only [n_k] at hv1 hv2
            exact hbNO ⟨abs_lt.mpr ⟨lt_of_le_of_ne hu1 (Ne.symm h1), lt_of_le_of_ne hu2 h0⟩,
                        abs_lt.mpr ⟨lt_of_le_of_ne hv1 (Ne.symm h3), lt_of_le_of_ne hv2 h2⟩⟩
          · exact ⟨⟨5, by decide⟩, by simpa only [rotBoxOnFace] using hza⟩
          · exact ⟨⟨4, by decide⟩, by simpa only [rotBoxOnFace] using hzb⟩
        rcases hex with ⟨m, hm⟩
        have hval := (hOnFace m b).mp hm
        linarith [hLeGauge q (b - q) m]
      · intro hg1
        by_contra hnot
        push Not at hnot
        obtain ⟨hnot_lat, hne_za, hne_zb⟩ := hnot
        have hb_open : (b 0, b 1) ∈ B_k_open := by
          by_contra hno
          exact hnot_lat ⟨hb.1, hno⟩
        rcases abs_lt.mp hb_open.1 with ⟨hbu_lo, hbu_hi⟩
        rcases abs_lt.mp hb_open.2 with ⟨hbv_lo, hbv_hi⟩
        dsimp only [n_k] at hbv_lo hbv_hi
        have hb_za : z_a < b 2 := lt_of_le_of_ne hb.2.1 (Ne.symm hne_za)
        have hb_zb : b 2 < z_b := lt_of_le_of_ne hb.2.2 hne_zb
        have hf0 : rotBoxFaceVal c_k d_k ρ_d ρ_n z_a z_b q ⟨0, by decide⟩ (b - q) < 1 :=
          (div_lt_one hD0).mpr (by dsimp only [uq]; simp only [PiLp.sub_apply]; linarith)
        have hf1 : rotBoxFaceVal c_k d_k ρ_d ρ_n z_a z_b q ⟨1, by decide⟩ (b - q) < 1 :=
          (div_lt_one hD1).mpr (by dsimp only [uq]; simp only [PiLp.sub_apply]; linarith)
        have hf2 : rotBoxFaceVal c_k d_k ρ_d ρ_n z_a z_b q ⟨2, by decide⟩ (b - q) < 1 :=
          (div_lt_one hD2).mpr (by dsimp only [vq]; simp only [PiLp.sub_apply]; linarith)
        have hf3 : rotBoxFaceVal c_k d_k ρ_d ρ_n z_a z_b q ⟨3, by decide⟩ (b - q) < 1 :=
          (div_lt_one hD3).mpr (by dsimp only [vq]; simp only [PiLp.sub_apply]; linarith)
        have hf4 : rotBoxFaceVal c_k d_k ρ_d ρ_n z_a z_b q ⟨4, by decide⟩ (b - q) < 1 :=
          (div_lt_one hD4).mpr (by simp only [PiLp.sub_apply]; linarith)
        have hf5 : rotBoxFaceVal c_k d_k ρ_d ρ_n z_a z_b q ⟨5, by decide⟩ (b - q) < 1 :=
          (div_lt_one hD5).mpr (by simp only [PiLp.sub_apply]; linarith)
        have hlt1 : rotBoxGauge c_k d_k ρ_d ρ_n z_a z_b q (b - q) < 1 := by
          dsimp only [rotBoxGauge]
          simp only [max_lt_iff]
          exact ⟨⟨⟨hf0, hf1⟩, ⟨hf2, hf3⟩⟩, ⟨hf4, hf5⟩⟩
        linarith
    have hSingleFace : ∀ (m : Fin 6) (A B C : R3) (b₁ b₂ b₃ : ℝ),
        A ∈ B_box → B ∈ B_box → C ∈ B_box →
        rotBoxOnFace c_k d_k ρ_d ρ_n z_a z_b m A →
        rotBoxOnFace c_k d_k ρ_d ρ_n z_a z_b m B →
        rotBoxOnFace c_k d_k ρ_d ρ_n z_a z_b m C →
        0 ≤ b₁ → 0 ≤ b₂ → 0 ≤ b₃ →
        rotBoxGauge c_k d_k ρ_d ρ_n z_a z_b q
          (b₁ • (A - q) + b₂ • (B - q) + b₃ • (C - q)) = b₁ + b₂ + b₃ := by
      intro m A B C b₁ b₂ b₃ hA hB hC hmA hmB hmC hb₁ hb₂ hb₃
      let w := b₁ • (A - q) + b₂ • (B - q) + b₃ • (C - q)
      apply le_antisymm
      · rw [hGaugeLeIff]
        intro j
        rw [hFaceValLin3]
        have hjA := (hGaugeLeIff q (A - q) 1).mp ((hInBox A).mp hA) j
        have hjB := (hGaugeLeIff q (B - q) 1).mp ((hInBox B).mp hB) j
        have hjC := (hGaugeLeIff q (C - q) 1).mp ((hInBox C).mp hC) j
        nlinarith
      · have hval : rotBoxFaceVal c_k d_k ρ_d ρ_n z_a z_b q m w = b₁ + b₂ + b₃ := by
          rw [hFaceValLin3, (hOnFace m A).mp hmA, (hOnFace m B).mp hmB, (hOnFace m C).mp hmC]
          ring
        linarith [hLeGauge q w m]
    exact ⟨hNonneg, hZero, hInBox, hOnFace, hBdry, hSingleFace⟩

  have hConeMapProps : ∀ (q_src q_dst : R3) (g_bdry : R3 → R3),
      ((q_src 0, q_src 1) ∈ B_k_open ∧ z_a < q_src 2 ∧ q_src 2 < z_b) →
      (∀ b : R3, b ∈ B_box →
        ((b 0, b 1) ∈ B_k \ B_k_open ∨ b 2 = z_a ∨ b 2 = z_b) →
        rotBoxConeMap c_k d_k ρ_d ρ_n z_a z_b q_src q_dst g_bdry b = g_bdry b ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          rotBoxConeMap c_k d_k ρ_d ρ_n z_a z_b q_src q_dst g_bdry ((1 - t) • q_src + t • b) =
            (1 - t) • q_dst + t • rotBoxConeMap c_k d_k ρ_d ρ_n z_a z_b q_src q_dst g_bdry b) ∧
      (∀ (F_src F_dst : R3 × R3 × R3) (m : Fin 6),
        0 < tetDet (q_src, F_src.1, F_src.2.1, F_src.2.2) →
        F_src.1 ∈ B_box → F_src.2.1 ∈ B_box → F_src.2.2 ∈ B_box →
        rotBoxOnFace c_k d_k ρ_d ρ_n z_a z_b m F_src.1 →
        rotBoxOnFace c_k d_k ρ_d ρ_n z_a z_b m F_src.2.1 →
        rotBoxOnFace c_k d_k ρ_d ρ_n z_a z_b m F_src.2.2 →
        (∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
          g_bdry (α • F_src.1 + β • F_src.2.1 + γ • F_src.2.2) =
            α • F_dst.1 + β • F_dst.2.1 + γ • F_dst.2.2) →
        ∀ x ∈ polyCellSet (tetCell (q_src, F_src.1, F_src.2.1, F_src.2.2)),
          tetAffineMap (q_src, F_src.1, F_src.2.1, F_src.2.2)
            (q_dst, F_dst.1, F_dst.2.1, F_dst.2.2) x =
            rotBoxConeMap c_k d_k ρ_d ρ_n z_a z_b q_src q_dst g_bdry x) := by
    intro q_src q_dst g_bdry hq_src
    obtain ⟨_, _, _, _, hBdry, hSingleFace⟩ := hGaugeSuite q_src hq_src
    refine ⟨?_, ?_⟩
    · intro b hb hbdry_b
      have hrb : rotBoxGauge c_k d_k ρ_d ρ_n z_a z_b q_src (b - q_src) = 1 :=
        (hBdry b hb).mp hbdry_b
      have hEvalB : rotBoxConeMap c_k d_k ρ_d ρ_n z_a z_b q_src q_dst g_bdry b = g_bdry b := by
        dsimp only [rotBoxConeMap]
        rw [hrb, inv_one, one_smul, one_smul, add_sub_cancel, add_sub_cancel]
      refine ⟨hEvalB, ?_⟩
      intro t ⟨ht0, _⟩
      have hdiff : ((1 - t) • q_src + t • b) - q_src = t • (b - q_src) := by
        ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hrt : rotBoxGauge c_k d_k ρ_d ρ_n z_a z_b q_src (((1 - t) • q_src + t • b) - q_src) = t := by
        rw [hdiff, hGaugeSmul q_src (b - q_src) t ht0, hrb, mul_one]
      rw [hEvalB]
      dsimp only [rotBoxConeMap]
      rw [hrt, hdiff]
      by_cases ht_ne : t = 0
      · subst ht_ne
        simp
      · rw [smul_smul, inv_mul_cancel₀ ht_ne, one_smul, add_sub_cancel]
        ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · intro F_src F_dst m hDet hA hB hC hmA hmB hmC hAff x hx
      let T : Tet3 := (q_src, F_src.1, F_src.2.1, F_src.2.2)
      let S : Tet3 := (q_dst, F_dst.1, F_dst.2.1, F_dst.2.2)
      obtain ⟨hMem, _, _, hComb, hExpand⟩ := hTetBary T S hDet
      obtain ⟨hb₀, hb₁, hb₂, hb₃⟩ := (hMem x).mp hx
      let b₀ := tetBary0 T x
      let b₁ := tetBary1 T x
      let b₂ := tetBary2 T x
      let b₃ := tetBary3 T x
      have hsum : b₀ + b₁ + b₂ + b₃ = 1 := by
        dsimp only [b₀, b₁, b₂, b₃, tetBary0]; ring
      have hx_eq : x = b₀ • q_src + b₁ • F_src.1 + b₂ • F_src.2.1 + b₃ • F_src.2.2 := hExpand x
      have hAff_eq : tetAffineMap T S x =
          b₀ • q_dst + b₁ • F_dst.1 + b₂ • F_dst.2.1 + b₃ • F_dst.2.2 := by
        have hc := (hComb b₀ b₁ b₂ b₃ hsum).2.2.2.2
        rwa [← hx_eq] at hc
      have hdiff : x - q_src =
          b₁ • (F_src.1 - q_src) + b₂ • (F_src.2.1 - q_src) + b₃ • (F_src.2.2 - q_src) := by
        rw [hx_eq, show b₀ = 1 - b₁ - b₂ - b₃ by linarith]
        ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hr : rotBoxGauge c_k d_k ρ_d ρ_n z_a z_b q_src (x - q_src) = b₁ + b₂ + b₃ := by
        rw [hdiff]
        exact hSingleFace m F_src.1 F_src.2.1 F_src.2.2 b₁ b₂ b₃ hA hB hC hmA hmB hmC hb₁ hb₂ hb₃
      rw [hAff_eq]
      dsimp only [rotBoxConeMap]
      rw [hr]
      by_cases hr0 : b₁ + b₂ + b₃ = 0
      · have hb10 : b₁ = 0 := by linarith
        have hb20 : b₂ = 0 := by linarith
        have hb30 : b₃ = 0 := by linarith
        have hb01 : b₀ = 1 := by linarith
        rw [hr0, hb10, hb20, hb30, hb01]
        simp
      · let r := b₁ + b₂ + b₃
        have hr_pos : 0 < r := lt_of_le_of_ne (by dsimp only [r]; linarith) (Ne.symm hr0)
        have hr_ne : r ≠ 0 := hr0
        have hproj : q_src + r⁻¹ • (x - q_src) =
            (b₁ / r) • F_src.1 + (b₂ / r) • F_src.2.1 + (b₃ / r) • F_src.2.2 := by
          rw [hdiff]
          have h1 : 1 - (b₁ + b₂ + b₃) / r = 0 := by
            dsimp only [r]; rw [div_self hr_ne, sub_self]
          ext i
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          calc q_src i + r⁻¹ * (b₁ * (F_src.1 i - q_src i) +
                b₂ * (F_src.2.1 i - q_src i) + b₃ * (F_src.2.2 i - q_src i))
              = (1 - (b₁ + b₂ + b₃) / r) * q_src i +
                (b₁ / r) * F_src.1 i + (b₂ / r) * F_src.2.1 i + (b₃ / r) * F_src.2.2 i := by
                  ring
            _ = (b₁ / r) * F_src.1 i + (b₂ / r) * F_src.2.1 i + (b₃ / r) * F_src.2.2 i := by
                  rw [h1]; ring
        have hg_proj : g_bdry (q_src + r⁻¹ • (x - q_src)) =
            (b₁ / r) • F_dst.1 + (b₂ / r) • F_dst.2.1 + (b₃ / r) • F_dst.2.2 := by
          rw [hproj]
          refine hAff (b₁ / r) (b₂ / r) (b₃ / r) (by positivity) (by positivity) (by positivity) ?_
          rw [← add_div, ← add_div, div_self hr_ne]
        change b₀ • q_dst + b₁ • F_dst.1 + b₂ • F_dst.2.1 + b₃ • F_dst.2.2 =
          q_dst + r • (g_bdry (q_src + r⁻¹ • (x - q_src)) - q_dst)
        rw [hg_proj, show b₀ = 1 - r by dsimp only [r]; linarith]
        ext i
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hr_ne]
        ring

  have hNoTwoFaces : ∀ (q_star A B C : R3) (m₁ m₂ : Fin 6),
      m₁ ≠ m₂ →
      0 < tetDet (q_star, A, B, C) →
      rotBoxOnFace c_k d_k ρ_d ρ_n z_a z_b m₁ A →
      rotBoxOnFace c_k d_k ρ_d ρ_n z_a z_b m₁ B →
      rotBoxOnFace c_k d_k ρ_d ρ_n z_a z_b m₁ C →
      rotBoxOnFace c_k d_k ρ_d ρ_n z_a z_b m₂ A →
      rotBoxOnFace c_k d_k ρ_d ρ_n z_a z_b m₂ B →
      rotBoxOnFace c_k d_k ρ_d ρ_n z_a z_b m₂ C →
      False := by
    let grp : Fin 6 → Fin 3 := fun m =>
      match m.val with
      | 0 | 1 => ⟨0, by decide⟩
      | 2 | 3 => ⟨1, by decide⟩
      | _ => ⟨2, by decide⟩
    let oppFace : Fin 6 → Fin 6 := fun m =>
      match m.val with
      | 0 => ⟨1, by decide⟩
      | 1 => ⟨0, by decide⟩
      | 2 => ⟨3, by decide⟩
      | 3 => ⟨2, by decide⟩
      | 4 => ⟨5, by decide⟩
      | _ => ⟨4, by decide⟩
    have hSameGrp : ∀ m₁ m₂ : Fin 6, m₁ ≠ m₂ → grp m₁ = grp m₂ → m₂ = oppFace m₁ := by decide
    have hOppDisj : ∀ (A : R3) (m : Fin 6),
        rotBoxOnFace c_k d_k ρ_d ρ_n z_a z_b m A →
        rotBoxOnFace c_k d_k ρ_d ρ_n z_a z_b (oppFace m) A → False := by
      intro A m h1 h2
      fin_cases m <;> simp only [oppFace, rotBoxOnFace] at h1 h2 <;>
        linarith only [hρ_d, hρ_n, hz_ab, h1, h2]
    intro q_star A B C m₁ m₂ hm_ne hDet hm1A hm1B hm1C hm2A hm2B hm2C
    by_cases hgrp : grp m₁ = grp m₂
    · rw [hSameGrp m₁ m₂ hm_ne hgrp] at hm2A
      exact hOppDisj A m₁ hm1A hm2A
    · let e₁ := A - q_star
      let e₂ := B - A
      let e₃ := C - A
      have hDetEq : tetDet (q_star, A, B, C) = det3Vec e₁ e₂ e₃ := hTetDetShift q_star A B C
      have hCoordZero : ∀ (m : Fin 6),
          rotBoxOnFace c_k d_k ρ_d ρ_n z_a z_b m A →
          rotBoxOnFace c_k d_k ρ_d ρ_n z_a z_b m B →
          rotBoxOnFace c_k d_k ρ_d ρ_n z_a z_b m C →
          match (grp m).val with
          | 0 => (e₂ 0 * d_k.1 + e₂ 1 * d_k.2 = 0) ∧ (e₃ 0 * d_k.1 + e₃ 1 * d_k.2 = 0)
          | 1 => (e₂ 0 * (-d_k.2) + e₂ 1 * d_k.1 = 0) ∧ (e₃ 0 * (-d_k.2) + e₃ 1 * d_k.1 = 0)
          | _ => e₂ 2 = 0 ∧ e₃ 2 = 0 := by
        intro m hA hB hC
        fin_cases m <;> simp only [grp, rotBoxOnFace, e₂, e₃, PiLp.sub_apply] at hA hB hC ⊢ <;>
          exact ⟨by linarith only [hA, hB], by linarith only [hA, hC]⟩
      have hc1 := hCoordZero m₁ hm1A hm1B hm1C
      have hc2 := hCoordZero m₂ hm2A hm2B hm2C
      have hZeroDet : det3Vec e₁ e₂ e₃ = 0 := by
        rw [hDet3_uv]
        rcases g1 : grp m₁ with ⟨v1, hv1⟩
        rcases g2 : grp m₂ with ⟨v2, hv2⟩
        rw [g1] at hc1 hgrp
        rw [g2] at hc2 hgrp
        interval_cases v1 <;> interval_cases v2 <;> simp only at hc1 hc2
        · exact absurd rfl hgrp
        · rw [hc1.1, hc1.2, hc2.1, hc2.2]; ring
        · rw [hc1.1, hc1.2, hc2.1, hc2.2]; ring
        · rw [hc1.1, hc1.2, hc2.1, hc2.2]; ring
        · exact absurd rfl hgrp
        · rw [hc1.1, hc1.2, hc2.1, hc2.2]; ring
        · rw [hc1.1, hc1.2, hc2.1, hc2.2]; ring
        · rw [hc1.1, hc1.2, hc2.1, hc2.2]; ring
        · exact absurd rfl hgrp
      linarith only [hDet, hDetEq, hZeroDet]

  
  let mkWallTri : Bool → Bool → R3 → R3 → R3 → R3 → R3 × R3 × R3 :=
    fun lex sub P₁ Q₁ P₂ Q₂ =>
      match lex, sub with
      | true, false => (P₁, Q₁, Q₂)
      | true, true => (P₁, Q₂, P₂)
      | false, false => (Q₁, P₂, P₁)
      | false, true => (Q₁, Q₂, P₂)

  have hTrap1D : ∀ (q_star : R3) (p₁ q₁ p₂ q₂ : ℝ × ℝ) (κ σ : ℝ) (lex : Bool),
      let e := q₁ - p₁
      let P₁ := liftPt2D z_a p₁
      let Q₁ := liftPt2D z_a q₁
      let P₂ := liftPt2D z_b p₂
      let Q₂ := liftPt2D z_b q₂
      let D_in := det2D e ((q_star 0, q_star 1) - p₁)
      0 < κ →
      p₂ = p₁ + σ • e →
      q₂ = p₁ + (σ + κ) • e →
      0 < D_in →
      (∀ sub : Bool, 0 < tetDet (q_star,
          (mkWallTri lex sub P₁ Q₁ P₂ Q₂).1,
          (mkWallTri lex sub P₁ Q₁ P₂ Q₂).2.1,
          (mkWallTri lex sub P₁ Q₁ P₂ Q₂).2.2)) ∧
      (∀ (lam s : ℝ), 0 ≤ lam → lam ≤ 1 →
        lam * σ ≤ s → s ≤ lam * σ + (1 - lam) + lam * κ →
        ∃ (sub : Bool) (α β γ : ℝ), 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
          let F := mkWallTri lex sub P₁ Q₁ P₂ Q₂
          liftPt2D ((1 - lam) * z_a + lam * z_b) (p₁ + s • e) =
            α • F.1 + β • F.2.1 + γ • F.2.2) ∧
      (∀ (sub : Bool) (α₁ α₂ α₃ : ℝ) (b : R3),
        0 < α₁ → 0 < α₂ → 0 < α₃ → α₁ + α₂ + α₃ = 1 →
        b = α₁ • (mkWallTri lex sub P₁ Q₁ P₂ Q₂).1 +
            α₂ • (mkWallTri lex sub P₁ Q₁ P₂ Q₂).2.1 +
            α₃ • (mkWallTri lex sub P₁ Q₁ P₂ Q₂).2.2 →
        let lam := (b 2 - z_a) / (z_b - z_a)
        ∃ s : ℝ,
          0 < lam ∧ lam < 1 ∧
          lam * σ < s ∧ s < lam * σ + (1 - lam) + lam * κ ∧
          (b 0, b 1) = p₁ + s • e ∧
          (match lex, sub with
           | true, true => s < lam * (σ + κ)
           | true, false => lam * (σ + κ) < s
           | false, true => 1 - lam + lam * σ < s
           | false, false => s < 1 - lam + lam * σ)) := by
    intro q_star p₁ q₁ p₂ q₂ κ σ lex e P₁ Q₁ P₂ Q₂ D_in hκ hp₂ hq₂ hDin
    have hz_pos : 0 < z_b - z_a := sub_pos.mpr hz_ab
    have hz_ne : z_b - z_a ≠ 0 := ne_of_gt hz_pos
    have hκ_ne : κ ≠ 0 := ne_of_gt hκ
    have hq₁_eq : q₁ = p₁ + (1 : ℝ) • e := by
      dsimp only [e]
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
    refine ⟨?_, ?_, ?_⟩
    · intro sub
      cases lex <;> cases sub <;> dsimp only [mkWallTri]
      · have hEq : tetDet (q_star, Q₁, P₂, P₁) = (z_b - z_a) * D_in := by
          dsimp only [P₁, Q₁, P₂, D_in, tetDet, det3Vec, det2D]
          simp only [PiLp.sub_apply, hLift0, hLift1, hLift2]
          rw [hp₂]; dsimp only [e]
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
          ring
        rw [hEq]; positivity
      · have hEq : tetDet (q_star, Q₁, Q₂, P₂) = κ * (z_b - z_a) * D_in := by
          dsimp only [Q₁, P₂, Q₂, D_in, tetDet, det3Vec, det2D]
          simp only [PiLp.sub_apply, hLift0, hLift1, hLift2]
          rw [hp₂, hq₂]; dsimp only [e]
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
          ring
        rw [hEq]; positivity
      · have hEq : tetDet (q_star, P₁, Q₁, Q₂) = (z_b - z_a) * D_in := by
          dsimp only [P₁, Q₁, Q₂, D_in, tetDet, det3Vec, det2D]
          simp only [PiLp.sub_apply, hLift0, hLift1, hLift2]
          rw [hq₂]; dsimp only [e]
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
          ring
        rw [hEq]; positivity
      · have hEq : tetDet (q_star, P₁, Q₂, P₂) = κ * (z_b - z_a) * D_in := by
          dsimp only [P₁, P₂, Q₂, D_in, tetDet, det3Vec, det2D]
          simp only [PiLp.sub_apply, hLift0, hLift1, hLift2]
          rw [hp₂, hq₂]; dsimp only [e]
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
          ring
        rw [hEq]; positivity
    · intro lam s hlam0 hlam1 hs_lo hs_hi
      cases lex
      · by_cases hdiag : s ≤ 1 - lam + lam * σ
        · refine ⟨false, s - lam * σ, lam, 1 - lam + lam * σ - s,
            by linarith only [hs_lo], hlam0, by linarith only [hdiag], by ring, ?_⟩
          dsimp only [mkWallTri, P₁, Q₁, P₂]
          rw [hLiftComb, hp₂]
          congr 1
          · ring
          · rw [hq₁_eq]
            ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
        · refine ⟨true, 1 - lam, (s - (1 - lam + lam * σ)) / κ,
            (lam * σ + (1 - lam) + lam * κ - s) / κ,
            by linarith only [hlam1], div_nonneg (by linarith only [hdiag]) (le_of_lt hκ),
            div_nonneg (by linarith only [hs_hi]) (le_of_lt hκ), ?_, ?_⟩
          · field_simp [hκ_ne]; ring
          · dsimp only [mkWallTri, Q₁, P₂, Q₂]
            rw [hLiftComb, hp₂, hq₂]
            congr 1
            · field_simp [hκ_ne]; ring
            · rw [hq₁_eq]
              ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
                field_simp [hκ_ne] <;> ring
      · by_cases hdiag : lam * (σ + κ) ≤ s
        · refine ⟨false, lam * σ + (1 - lam) + lam * κ - s, s - lam * (σ + κ), lam,
            by linarith only [hs_hi], by linarith only [hdiag], hlam0, by ring, ?_⟩
          dsimp only [mkWallTri, P₁, Q₁, Q₂]
          rw [hLiftComb, hq₂]
          congr 1
          · ring
          · rw [hq₁_eq]
            ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
        · refine ⟨true, 1 - lam, (s - lam * σ) / κ, (lam * (σ + κ) - s) / κ,
            by linarith only [hlam1], div_nonneg (by linarith only [hs_lo]) (le_of_lt hκ),
            div_nonneg (by linarith only [hdiag]) (le_of_lt hκ), ?_, ?_⟩
          · field_simp [hκ_ne]; ring
          · dsimp only [mkWallTri, P₁, P₂, Q₂]
            rw [hLiftComb, hp₂, hq₂]
            congr 1
            · field_simp [hκ_ne]; ring
            · ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
                field_simp [hκ_ne] <;> ring
    · intro sub α₁ α₂ α₃ b hα₁ hα₂ hα₃ hsum hb_def
      cases lex <;> cases sub <;> dsimp only [mkWallTri] at hb_def ⊢
      · 
        have hb : b = liftPt2D (α₁ * z_a + α₂ * z_b + α₃ * z_a) (p₁ + (α₁ + α₂ * σ) • e) := by
          rw [hb_def]; dsimp only [P₁, Q₁, P₂]
          rw [hLiftComb, hp₂, hq₁_eq]
          congr 1
          rw [show α₃ = 1 - α₁ - α₂ by linarith only [hsum]]
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
        have hlam_eq : (b 2 - z_a) / (z_b - z_a) = α₂ := by
          rw [hb, hLift2, show α₃ = 1 - α₁ - α₂ by linarith only [hsum]]
          field_simp [hz_ne]; ring
        refine ⟨α₁ + α₂ * σ, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hlam_eq]; exact hα₂
        · rw [hlam_eq]; linarith only [hα₁, hα₃, hsum]
        · rw [hlam_eq]; linarith only [hα₁]
        · rw [hlam_eq]; nlinarith only [hα₂, hα₃, hsum, hκ]
        · rw [hb, hLiftPair]
        · rw [hlam_eq]; linarith only [hα₃, hsum]
      · 
        have hb : b = liftPt2D (α₁ * z_a + α₂ * z_b + α₃ * z_b)
            (p₁ + (α₁ + (α₂ + α₃) * σ + α₂ * κ) • e) := by
          rw [hb_def]; dsimp only [Q₁, P₂, Q₂]
          rw [hLiftComb, hp₂, hq₂, hq₁_eq]
          congr 1
          rw [show α₁ = 1 - α₂ - α₃ by linarith only [hsum]]
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
        have hlam_eq : (b 2 - z_a) / (z_b - z_a) = α₂ + α₃ := by
          rw [hb, hLift2, show α₁ = 1 - α₂ - α₃ by linarith only [hsum]]
          field_simp [hz_ne]; ring
        refine ⟨α₁ + (α₂ + α₃) * σ + α₂ * κ, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hlam_eq]; linarith only [hα₂, hα₃]
        · rw [hlam_eq]; linarith only [hα₁, hsum]
        · rw [hlam_eq]; nlinarith only [hα₁, hα₂, hκ]
        · rw [hlam_eq]; nlinarith only [hα₃, hsum, hκ]
        · rw [hb, hLiftPair]
        · rw [hlam_eq]; nlinarith only [hα₂, hsum, hκ]
      · 
        have hb : b = liftPt2D (α₁ * z_a + α₂ * z_a + α₃ * z_b)
            (p₁ + (α₂ + α₃ * (σ + κ)) • e) := by
          rw [hb_def]; dsimp only [P₁, Q₁, Q₂]
          rw [hLiftComb, hq₂, hq₁_eq]
          congr 1
          rw [show α₁ = 1 - α₂ - α₃ by linarith only [hsum]]
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
        have hlam_eq : (b 2 - z_a) / (z_b - z_a) = α₃ := by
          rw [hb, hLift2, show α₁ = 1 - α₂ - α₃ by linarith only [hsum]]
          field_simp [hz_ne]; ring
        refine ⟨α₂ + α₃ * (σ + κ), ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hlam_eq]; exact hα₃
        · rw [hlam_eq]; linarith only [hα₁, hα₂, hsum]
        · rw [hlam_eq]; nlinarith only [hα₂, hα₃, hκ]
        · rw [hlam_eq]; linarith only [hα₁, hsum]
        · rw [hb, hLiftPair]
        · rw [hlam_eq]; linarith only [hα₂]
      · 
        have hb : b = liftPt2D (α₁ * z_a + α₂ * z_b + α₃ * z_b)
            (p₁ + ((α₂ + α₃) * σ + α₂ * κ) • e) := by
          rw [hb_def]; dsimp only [P₁, P₂, Q₂]
          rw [hLiftComb, hp₂, hq₂]
          congr 1
          rw [show α₁ = 1 - α₂ - α₃ by linarith only [hsum]]
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
        have hlam_eq : (b 2 - z_a) / (z_b - z_a) = α₂ + α₃ := by
          rw [hb, hLift2, show α₁ = 1 - α₂ - α₃ by linarith only [hsum]]
          field_simp [hz_ne]; ring
        refine ⟨(α₂ + α₃) * σ + α₂ * κ, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hlam_eq]; linarith only [hα₂, hα₃]
        · rw [hlam_eq]; linarith only [hα₁, hsum]
        · rw [hlam_eq]; nlinarith only [hα₂, hκ]
        · rw [hlam_eq]; nlinarith only [hα₁, hα₃, hsum, hκ]
        · rw [hb, hLiftPair]
        · rw [hlam_eq]; nlinarith only [hα₃, hκ]
  have hWallProps : ∀ (q_star : R3) (aL_top aR_top : ℝ × ℝ) (W12 : List (R3 × R3 × R3)),
      ((q_star 0, q_star 1) ∈ B_k_open ∧ z_a < q_star 2 ∧ q_star 2 < z_b) →
      ((aL_top.1 - c_k.1) * d_k.1 + (aL_top.2 - c_k.2) * d_k.2 = -ρ_d ∧
        |(aL_top.1 - c_k.1) * n_k.1 + (aL_top.2 - c_k.2) * n_k.2| < ρ_n) →
      ((aR_top.1 - c_k.1) * d_k.1 + (aR_top.2 - c_k.2) * d_k.2 = ρ_d ∧
        |(aR_top.1 - c_k.1) * n_k.1 + (aR_top.2 - c_k.2) * n_k.2| < ρ_n) →
      W12 = rotBoxWallTris12 c_k d_k ρ_d ρ_n z_a z_b aL_lo aR_lo aL_top aR_top →
      W12.length = 12 ∧
      (∀ F ∈ W12, 0 < tetDet (q_star, F.1, F.2.1, F.2.2) ∧
        F.1 ∈ B_box ∧ F.2.1 ∈ B_box ∧ F.2.2 ∈ B_box ∧
        ∃ m : Fin 6, m.val < 4 ∧
          rotBoxOnFace c_k d_k ρ_d ρ_n z_a z_b m F.1 ∧
          rotBoxOnFace c_k d_k ρ_d ρ_n z_a z_b m F.2.1 ∧
          rotBoxOnFace c_k d_k ρ_d ρ_n z_a z_b m F.2.2) ∧
      (∀ b : R3, (b 0, b 1) ∈ B_k \ B_k_open → z_a ≤ b 2 → b 2 ≤ z_b →
        ∃ F ∈ W12, ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
          b = α • F.1 + β • F.2.1 + γ • F.2.2) ∧
      (∀ i j : Fin W12.length, i ≠ j →
        let F_i := W12[i.val]'i.isLt
        let F_j := W12[j.val]'j.isLt
        ∀ α₁ α₂ α₃ β₁ β₂ β₃ : ℝ,
          0 < α₁ → 0 < α₂ → 0 < α₃ → α₁ + α₂ + α₃ = 1 →
          0 < β₁ → 0 < β₂ → 0 < β₃ → β₁ + β₂ + β₃ = 1 →
          α₁ • F_i.1 + α₂ • F_i.2.1 + α₃ • F_i.2.2 ≠
            β₁ • F_j.1 + β₂ • F_j.2.1 + β₃ • F_j.2.2) := by
    intro q_star aL_top aR_top W12 hq_star haL_top haR_top hW12_def
    have hqu_lo : -ρ_d < ((q_star 0, q_star 1).1 - c_k.1) * d_k.1 +
        ((q_star 0, q_star 1).2 - c_k.2) * d_k.2 := (abs_lt.mp hq_star.1.1).1
    have hqu_hi : ((q_star 0, q_star 1).1 - c_k.1) * d_k.1 +
        ((q_star 0, q_star 1).2 - c_k.2) * d_k.2 < ρ_d := (abs_lt.mp hq_star.1.1).2
    have hqv_lo : -ρ_n < ((q_star 0, q_star 1).1 - c_k.1) * (-d_k.2) +
        ((q_star 0, q_star 1).2 - c_k.2) * d_k.1 := (abs_lt.mp hq_star.1.2).1
    have hqv_hi : ((q_star 0, q_star 1).1 - c_k.1) * (-d_k.2) +
        ((q_star 0, q_star 1).2 - c_k.2) * d_k.1 < ρ_n := (abs_lt.mp hq_star.1.2).2
    let vL₁ := (aL_lo.1 - c_k.1) * (-d_k.2) + (aL_lo.2 - c_k.2) * d_k.1
    let vR₁ := (aR_lo.1 - c_k.1) * (-d_k.2) + (aR_lo.2 - c_k.2) * d_k.1
    let vL₂ := (aL_top.1 - c_k.1) * (-d_k.2) + (aL_top.2 - c_k.2) * d_k.1
    let vR₂ := (aR_top.1 - c_k.1) * (-d_k.2) + (aR_top.2 - c_k.2) * d_k.1
    have hvL₁_lo : -ρ_n < vL₁ := (abs_lt.mp haL_lo.2).1
    have hvL₁_hi : vL₁ < ρ_n := (abs_lt.mp haL_lo.2).2
    have hvR₁_lo : -ρ_n < vR₁ := (abs_lt.mp haR_lo.2).1
    have hvR₁_hi : vR₁ < ρ_n := (abs_lt.mp haR_lo.2).2
    have hvL₂_lo : -ρ_n < vL₂ := (abs_lt.mp haL_top.2).1
    have hvL₂_hi : vL₂ < ρ_n := (abs_lt.mp haL_top.2).2
    have hvR₂_lo : -ρ_n < vR₂ := (abs_lt.mp haR_top.2).1
    have hvR₂_hi : vR₂ < ρ_n := (abs_lt.mp haR_top.2).2
    have haL₁_eq : aL_lo = vboxPtDN c_k d_k (-ρ_d) vL₁ := by
      rw [← hVboxEta aL_lo, haL_lo.1]
    have haR₁_eq : aR_lo = vboxPtDN c_k d_k ρ_d vR₁ := by
      rw [← hVboxEta aR_lo, haR_lo.1]
    have haL₂_eq : aL_top = vboxPtDN c_k d_k (-ρ_d) vL₂ := by
      rw [← hVboxEta aL_top, haL_top.1]
    have haR₂_eq : aR_top = vboxPtDN c_k d_k ρ_d vR₂ := by
      rw [← hVboxEta aR_top, haR_top.1]

    let segLo : Fin 6 → (ℝ × ℝ) × (ℝ × ℝ) := fun k =>
      (vboxBdrySegs c_k d_k ρ_d ρ_n aL_lo aR_lo)[k.val]'(by simp [vboxBdrySegs])
    let segHi : Fin 6 → (ℝ × ℝ) × (ℝ × ℝ) := fun k =>
      (vboxBdrySegs c_k d_k ρ_d ρ_n aL_top aR_top)[k.val]'(by simp [vboxBdrySegs])
    let lexK : Fin 6 → Bool := fun k =>
      @decide (LexLt2D (segLo k).1 (segLo k).2) (Classical.propDecidable _)
    let wallElem : Fin 6 → Bool → R3 × R3 × R3 := fun k sub =>
      mkWallTri (lexK k) sub
        (liftPt2D z_a (segLo k).1) (liftPt2D z_a (segLo k).2)
        (liftPt2D z_b (segHi k).1) (liftPt2D z_b (segHi k).2)

    have hSegLo0 : segLo ⟨0, by decide⟩ = (vboxPtDN c_k d_k (-ρ_d) (-ρ_n), vboxPtDN c_k d_k ρ_d (-ρ_n)) := by
      simp only [segLo, vboxBdrySegs, List.getElem_cons_zero]
    have hSegLo1 : segLo ⟨1, by decide⟩ = (vboxPtDN c_k d_k ρ_d (-ρ_n), vboxPtDN c_k d_k ρ_d vR₁) := by
      simp only [segLo, vboxBdrySegs, List.getElem_cons_zero, List.getElem_cons_succ, haR₁_eq]
    have hSegLo2 : segLo ⟨2, by decide⟩ = (vboxPtDN c_k d_k ρ_d vR₁, vboxPtDN c_k d_k ρ_d ρ_n) := by
      simp only [segLo, vboxBdrySegs, List.getElem_cons_zero, List.getElem_cons_succ, haR₁_eq]
    have hSegLo3 : segLo ⟨3, by decide⟩ = (vboxPtDN c_k d_k ρ_d ρ_n, vboxPtDN c_k d_k (-ρ_d) ρ_n) := by
      simp only [segLo, vboxBdrySegs, List.getElem_cons_zero, List.getElem_cons_succ]
    have hSegLo4 : segLo ⟨4, by decide⟩ = (vboxPtDN c_k d_k (-ρ_d) ρ_n, vboxPtDN c_k d_k (-ρ_d) vL₁) := by
      simp only [segLo, vboxBdrySegs, List.getElem_cons_zero, List.getElem_cons_succ, haL₁_eq]
    have hSegLo5 : segLo ⟨5, by decide⟩ = (vboxPtDN c_k d_k (-ρ_d) vL₁, vboxPtDN c_k d_k (-ρ_d) (-ρ_n)) := by
      simp only [segLo, vboxBdrySegs, List.getElem_cons_zero, List.getElem_cons_succ, haL₁_eq]

    have hSegHi0 : segHi ⟨0, by decide⟩ = (vboxPtDN c_k d_k (-ρ_d) (-ρ_n), vboxPtDN c_k d_k ρ_d (-ρ_n)) := by
      simp only [segHi, vboxBdrySegs, List.getElem_cons_zero]
    have hSegHi1 : segHi ⟨1, by decide⟩ = (vboxPtDN c_k d_k ρ_d (-ρ_n), vboxPtDN c_k d_k ρ_d vR₂) := by
      simp only [segHi, vboxBdrySegs, List.getElem_cons_zero, List.getElem_cons_succ, haR₂_eq]
    have hSegHi2 : segHi ⟨2, by decide⟩ = (vboxPtDN c_k d_k ρ_d vR₂, vboxPtDN c_k d_k ρ_d ρ_n) := by
      simp only [segHi, vboxBdrySegs, List.getElem_cons_zero, List.getElem_cons_succ, haR₂_eq]
    have hSegHi3 : segHi ⟨3, by decide⟩ = (vboxPtDN c_k d_k ρ_d ρ_n, vboxPtDN c_k d_k (-ρ_d) ρ_n) := by
      simp only [segHi, vboxBdrySegs, List.getElem_cons_zero, List.getElem_cons_succ]
    have hSegHi4 : segHi ⟨4, by decide⟩ = (vboxPtDN c_k d_k (-ρ_d) ρ_n, vboxPtDN c_k d_k (-ρ_d) vL₂) := by
      simp only [segHi, vboxBdrySegs, List.getElem_cons_zero, List.getElem_cons_succ, haL₂_eq]
    have hSegHi5 : segHi ⟨5, by decide⟩ = (vboxPtDN c_k d_k (-ρ_d) vL₂, vboxPtDN c_k d_k (-ρ_d) (-ρ_n)) := by
      simp only [segHi, vboxBdrySegs, List.getElem_cons_zero, List.getElem_cons_succ, haL₂_eq]

    have hPairEq : ∀ k : Fin 6,
        (if lexK k then
          [(liftPt2D z_a (segLo k).1, liftPt2D z_a (segLo k).2, liftPt2D z_b (segHi k).2),
           (liftPt2D z_a (segLo k).1, liftPt2D z_b (segHi k).2, liftPt2D z_b (segHi k).1)]
         else
          [(liftPt2D z_a (segLo k).2, liftPt2D z_b (segHi k).1, liftPt2D z_a (segLo k).1),
           (liftPt2D z_a (segLo k).2, liftPt2D z_b (segHi k).2, liftPt2D z_b (segHi k).1)]) =
        [wallElem k false, wallElem k true] := by
      intro k
      dsimp only [wallElem, mkWallTri]
      cases lexK k <;> rfl

    have hFinRange6 : List.finRange 6 =
        [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩,
         ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩] := rfl

    have hW12_eq : W12 =
        [wallElem ⟨0, by decide⟩ false, wallElem ⟨0, by decide⟩ true,
         wallElem ⟨1, by decide⟩ false, wallElem ⟨1, by decide⟩ true,
         wallElem ⟨2, by decide⟩ false, wallElem ⟨2, by decide⟩ true,
         wallElem ⟨3, by decide⟩ false, wallElem ⟨3, by decide⟩ true,
         wallElem ⟨4, by decide⟩ false, wallElem ⟨4, by decide⟩ true,
         wallElem ⟨5, by decide⟩ false, wallElem ⟨5, by decide⟩ true] := by
      rw [hW12_def]
      dsimp only [rotBoxWallTris12]
      rw [hFinRange6]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      change (if lexK ⟨0, by decide⟩ then _ else _) ++
        ((if lexK ⟨1, by decide⟩ then _ else _) ++
         ((if lexK ⟨2, by decide⟩ then _ else _) ++
          ((if lexK ⟨3, by decide⟩ then _ else _) ++
           ((if lexK ⟨4, by decide⟩ then _ else _) ++
            (if lexK ⟨5, by decide⟩ then _ else _))))) = _
      rw [hPairEq ⟨0, by decide⟩, hPairEq ⟨1, by decide⟩, hPairEq ⟨2, by decide⟩,
          hPairEq ⟨3, by decide⟩, hPairEq ⟨4, by decide⟩, hPairEq ⟨5, by decide⟩]
      rfl

    have hLen12 : W12.length = 12 := by rw [hW12_eq]; rfl

    let κK : Fin 6 → ℝ := fun k =>
      match k.val with
      | 0 => 1
      | 1 => (vR₂ + ρ_n) / (vR₁ + ρ_n)
      | 2 => (ρ_n - vR₂) / (ρ_n - vR₁)
      | 3 => 1
      | 4 => (ρ_n - vL₂) / (ρ_n - vL₁)
      | _ => (vL₂ + ρ_n) / (vL₁ + ρ_n)
    let σK : Fin 6 → ℝ := fun k =>
      match k.val with
      | 2 => (vR₂ - vR₁) / (ρ_n - vR₁)
      | 5 => (vL₁ - vL₂) / (vL₁ + ρ_n)
      | _ => 0
    let faceK : Fin 6 → Fin 6 := fun k =>
      match k.val with
      | 0 => ⟨3, by decide⟩
      | 1 => ⟨0, by decide⟩
      | 2 => ⟨0, by decide⟩
      | 3 => ⟨2, by decide⟩
      | _ => ⟨1, by decide⟩

    have hdR1 : 0 < vR₁ + ρ_n := by linarith only [hvR₁_lo]
    have hdR2 : 0 < ρ_n - vR₁ := by linarith only [hvR₁_hi]
    have hdL1 : 0 < ρ_n - vL₁ := by linarith only [hvL₁_hi]
    have hdL2 : 0 < vL₁ + ρ_n := by linarith only [hvL₁_lo]
    have hdR1_top : 0 < vR₂ + ρ_n := by linarith only [hvR₂_lo]
    have hdR2_top : 0 < ρ_n - vR₂ := by linarith only [hvR₂_hi]
    have hdL1_top : 0 < ρ_n - vL₂ := by linarith only [hvL₂_hi]
    have hdL2_top : 0 < vL₂ + ρ_n := by linarith only [hvL₂_lo]

    have hSegData : ∀ k : Fin 6,
        let e := (segLo k).2 - (segLo k).1
        0 < κK k ∧
        (segHi k).1 = (segLo k).1 + (σK k) • e ∧
        (segHi k).2 = (segLo k).1 + (σK k + κK k) • e ∧
        0 < det2D e ((q_star 0, q_star 1) - (segLo k).1) ∧
        (faceK k).val < 4 ∧
        (∀ V ∈ ({liftPt2D z_a (segLo k).1, liftPt2D z_a (segLo k).2,
                 liftPt2D z_b (segHi k).1, liftPt2D z_b (segHi k).2} : Set R3),
          V ∈ B_box ∧ rotBoxOnFace c_k d_k ρ_d ρ_n z_a z_b (faceK k) V) := by
      have hLiftInBox : ∀ (z u v : ℝ), z_a ≤ z → z ≤ z_b → |u| ≤ ρ_d → |v| ≤ ρ_n →
          liftPt2D z (vboxPtDN c_k d_k u v) ∈ B_box := by
        intro z u v hza hzb hu hv
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
        · rw [hLift0, hLift1, hVboxU]; exact hu
        · rw [hLift0, hLift1]; dsimp only [n_k]; rw [hVboxV]; exact hv
        · rw [hLift2]; exact hza
        · rw [hLift2]; exact hzb
      have hAbsU_pos : |ρ_d| ≤ ρ_d := le_of_eq (abs_of_pos hρ_d)
      have hAbsU_neg : |-ρ_d| ≤ ρ_d := by rw [abs_neg]; exact hAbsU_pos
      have hAbsV_pos : |ρ_n| ≤ ρ_n := le_of_eq (abs_of_pos hρ_n)
      have hAbsV_neg : |-ρ_n| ≤ ρ_n := by rw [abs_neg]; exact hAbsV_pos
      have hAbsVR1 : |vR₁| ≤ ρ_n := abs_le.mpr ⟨le_of_lt hvR₁_lo, le_of_lt hvR₁_hi⟩
      have hAbsVR2 : |vR₂| ≤ ρ_n := abs_le.mpr ⟨le_of_lt hvR₂_lo, le_of_lt hvR₂_hi⟩
      have hAbsVL1 : |vL₁| ≤ ρ_n := abs_le.mpr ⟨le_of_lt hvL₁_lo, le_of_lt hvL₁_hi⟩
      have hAbsVL2 : |vL₂| ≤ ρ_n := abs_le.mpr ⟨le_of_lt hvL₂_lo, le_of_lt hvL₂_hi⟩
      have hza_le : z_a ≤ z_b := le_of_lt hz_ab
      intro k
      fin_cases k
      · 
        refine ⟨zero_lt_one, ?_, ?_, ?_, by decide, ?_⟩
        · rw [hSegLo0, hSegHi0]; simp only [σK, zero_smul, add_zero]
        · rw [hSegLo0, hSegHi0]; simp only [σK, κK]; rw [hVboxAff]; congr 1 <;> ring
        · rw [hSegLo0, hDet2_vbox]; nlinarith only [hρ_d, hqv_lo]
        · rintro V (rfl | rfl | rfl | rfl) <;>
            simp only [hSegLo0, hSegHi0, faceK, rotBoxOnFace]
          · exact ⟨hLiftInBox z_a (-ρ_d) (-ρ_n) le_rfl hza_le hAbsU_neg hAbsV_neg, by rw [hLift0, hLift1, hVboxV]⟩
          · exact ⟨hLiftInBox z_a ρ_d (-ρ_n) le_rfl hza_le hAbsU_pos hAbsV_neg, by rw [hLift0, hLift1, hVboxV]⟩
          · exact ⟨hLiftInBox z_b (-ρ_d) (-ρ_n) hza_le le_rfl hAbsU_neg hAbsV_neg, by rw [hLift0, hLift1, hVboxV]⟩
          · exact ⟨hLiftInBox z_b ρ_d (-ρ_n) hza_le le_rfl hAbsU_pos hAbsV_neg, by rw [hLift0, hLift1, hVboxV]⟩
      · 
        refine ⟨div_pos hdR1_top hdR1, ?_, ?_, ?_, by decide, ?_⟩
        · rw [hSegLo1, hSegHi1]; simp only [σK, zero_smul, add_zero]
        · rw [hSegLo1, hSegHi1]; simp only [σK, κK]; rw [hVboxAff]; congr 1 <;> (field_simp [ne_of_gt hdR1]; ring)
        · rw [hSegLo1, hDet2_vbox]; nlinarith only [hdR1, hqu_hi]
        · rintro V (rfl | rfl | rfl | rfl) <;>
            simp only [hSegLo1, hSegHi1, faceK, rotBoxOnFace]
          · exact ⟨hLiftInBox z_a ρ_d (-ρ_n) le_rfl hza_le hAbsU_pos hAbsV_neg, by rw [hLift0, hLift1, hVboxU]⟩
          · exact ⟨hLiftInBox z_a ρ_d vR₁ le_rfl hza_le hAbsU_pos hAbsVR1, by rw [hLift0, hLift1, hVboxU]⟩
          · exact ⟨hLiftInBox z_b ρ_d (-ρ_n) hza_le le_rfl hAbsU_pos hAbsV_neg, by rw [hLift0, hLift1, hVboxU]⟩
          · exact ⟨hLiftInBox z_b ρ_d vR₂ hza_le le_rfl hAbsU_pos hAbsVR2, by rw [hLift0, hLift1, hVboxU]⟩
      · 
        refine ⟨div_pos hdR2_top hdR2, ?_, ?_, ?_, by decide, ?_⟩
        · rw [hSegLo2, hSegHi2]; simp only [σK]; rw [hVboxAff]; congr 1 <;> (field_simp [ne_of_gt hdR2]; ring)
        · rw [hSegLo2, hSegHi2]; simp only [σK, κK]; rw [hVboxAff]; congr 1 <;> (field_simp [ne_of_gt hdR2]; ring)
        · rw [hSegLo2, hDet2_vbox]; nlinarith only [hdR2, hqu_hi]
        · rintro V (rfl | rfl | rfl | rfl) <;>
            simp only [hSegLo2, hSegHi2, faceK, rotBoxOnFace]
          · exact ⟨hLiftInBox z_a ρ_d vR₁ le_rfl hza_le hAbsU_pos hAbsVR1, by rw [hLift0, hLift1, hVboxU]⟩
          · exact ⟨hLiftInBox z_a ρ_d ρ_n le_rfl hza_le hAbsU_pos hAbsV_pos, by rw [hLift0, hLift1, hVboxU]⟩
          · exact ⟨hLiftInBox z_b ρ_d vR₂ hza_le le_rfl hAbsU_pos hAbsVR2, by rw [hLift0, hLift1, hVboxU]⟩
          · exact ⟨hLiftInBox z_b ρ_d ρ_n hza_le le_rfl hAbsU_pos hAbsV_pos, by rw [hLift0, hLift1, hVboxU]⟩
      · 
        refine ⟨zero_lt_one, ?_, ?_, ?_, by decide, ?_⟩
        · rw [hSegLo3, hSegHi3]; simp only [σK, zero_smul, add_zero]
        · rw [hSegLo3, hSegHi3]; simp only [σK, κK]; rw [hVboxAff]; congr 1 <;> ring
        · rw [hSegLo3, hDet2_vbox]; nlinarith only [hρ_d, hqv_hi]
        · rintro V (rfl | rfl | rfl | rfl) <;>
            simp only [hSegLo3, hSegHi3, faceK, rotBoxOnFace]
          · exact ⟨hLiftInBox z_a ρ_d ρ_n le_rfl hza_le hAbsU_pos hAbsV_pos, by rw [hLift0, hLift1, hVboxV]⟩
          · exact ⟨hLiftInBox z_a (-ρ_d) ρ_n le_rfl hza_le hAbsU_neg hAbsV_pos, by rw [hLift0, hLift1, hVboxV]⟩
          · exact ⟨hLiftInBox z_b ρ_d ρ_n hza_le le_rfl hAbsU_pos hAbsV_pos, by rw [hLift0, hLift1, hVboxV]⟩
          · exact ⟨hLiftInBox z_b (-ρ_d) ρ_n hza_le le_rfl hAbsU_neg hAbsV_pos, by rw [hLift0, hLift1, hVboxV]⟩
      · 
        refine ⟨div_pos hdL1_top hdL1, ?_, ?_, ?_, by decide, ?_⟩
        · rw [hSegLo4, hSegHi4]; simp only [σK, zero_smul, add_zero]
        · rw [hSegLo4, hSegHi4]; simp only [σK, κK]; rw [hVboxAff]; congr 1 <;> (field_simp [ne_of_gt hdL1]; ring)
        · rw [hSegLo4, hDet2_vbox]; nlinarith only [hdL1, hqu_lo]
        · rintro V (rfl | rfl | rfl | rfl) <;>
            simp only [hSegLo4, hSegHi4, faceK, rotBoxOnFace]
          · exact ⟨hLiftInBox z_a (-ρ_d) ρ_n le_rfl hza_le hAbsU_neg hAbsV_pos, by rw [hLift0, hLift1, hVboxU]⟩
          · exact ⟨hLiftInBox z_a (-ρ_d) vL₁ le_rfl hza_le hAbsU_neg hAbsVL1, by rw [hLift0, hLift1, hVboxU]⟩
          · exact ⟨hLiftInBox z_b (-ρ_d) ρ_n hza_le le_rfl hAbsU_neg hAbsV_pos, by rw [hLift0, hLift1, hVboxU]⟩
          · exact ⟨hLiftInBox z_b (-ρ_d) vL₂ hza_le le_rfl hAbsU_neg hAbsVL2, by rw [hLift0, hLift1, hVboxU]⟩
      · 
        refine ⟨div_pos hdL2_top hdL2, ?_, ?_, ?_, by decide, ?_⟩
        · rw [hSegLo5, hSegHi5]; simp only [σK]; rw [hVboxAff]; congr 1 <;> (field_simp [ne_of_gt hdL2]; ring)
        · rw [hSegLo5, hSegHi5]; simp only [σK, κK]; rw [hVboxAff]; congr 1 <;> (field_simp [ne_of_gt hdL2]; ring)
        · rw [hSegLo5, hDet2_vbox]; nlinarith only [hdL2, hqu_lo]
        · rintro V (rfl | rfl | rfl | rfl) <;>
            simp only [hSegLo5, hSegHi5, faceK, rotBoxOnFace]
          · exact ⟨hLiftInBox z_a (-ρ_d) vL₁ le_rfl hza_le hAbsU_neg hAbsVL1, by rw [hLift0, hLift1, hVboxU]⟩
          · exact ⟨hLiftInBox z_a (-ρ_d) (-ρ_n) le_rfl hza_le hAbsU_neg hAbsV_neg, by rw [hLift0, hLift1, hVboxU]⟩
          · exact ⟨hLiftInBox z_b (-ρ_d) vL₂ hza_le le_rfl hAbsU_neg hAbsVL2, by rw [hLift0, hLift1, hVboxU]⟩
          · exact ⟨hLiftInBox z_b (-ρ_d) (-ρ_n) hza_le le_rfl hAbsU_neg hAbsV_neg, by rw [hLift0, hLift1, hVboxU]⟩

    have hElemProps : ∀ (k : Fin 6) (sub : Bool),
        let F := wallElem k sub
        0 < tetDet (q_star, F.1, F.2.1, F.2.2) ∧
        F.1 ∈ B_box ∧ F.2.1 ∈ B_box ∧ F.2.2 ∈ B_box ∧
        ∃ m : Fin 6, m.val < 4 ∧
          rotBoxOnFace c_k d_k ρ_d ρ_n z_a z_b m F.1 ∧
          rotBoxOnFace c_k d_k ρ_d ρ_n z_a z_b m F.2.1 ∧
          rotBoxOnFace c_k d_k ρ_d ρ_n z_a z_b m F.2.2 := by
      intro k sub
      obtain ⟨hκ, hp2, hq2, hDin, hflt4, hVerts⟩ := hSegData k
      have hDet := (hTrap1D q_star (segLo k).1 (segLo k).2 (segHi k).1 (segHi k).2
        (κK k) (σK k) (lexK k) hκ hp2 hq2 hDin).1 sub
      have hP1 := hVerts _ (Or.inl rfl)
      have hQ1 := hVerts _ (Or.inr (Or.inl rfl))
      have hP2 := hVerts _ (Or.inr (Or.inr (Or.inl rfl)))
      have hQ2 := hVerts _ (Or.inr (Or.inr (Or.inr rfl)))
      refine ⟨hDet, ?_⟩
      dsimp only [wallElem, mkWallTri]
      cases lexK k <;> cases sub <;> dsimp only
      · exact ⟨hQ1.1, hP2.1, hP1.1, faceK k, hflt4, hQ1.2, hP2.2, hP1.2⟩
      · exact ⟨hQ1.1, hQ2.1, hP2.1, faceK k, hflt4, hQ1.2, hQ2.2, hP2.2⟩
      · exact ⟨hP1.1, hQ1.1, hQ2.1, faceK k, hflt4, hP1.2, hQ1.2, hQ2.2⟩
      · exact ⟨hP1.1, hQ2.1, hP2.1, faceK k, hflt4, hP1.2, hQ2.2, hP2.2⟩

    refine ⟨hLen12, ?_, ?_, ?_⟩
    · intro F hF
      rw [hW12_eq] at hF
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
      rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact hElemProps _ _
    · 
      intro b ⟨hbB, hbNO⟩ hb_za hb_zb
      have hz_pos : 0 < z_b - z_a := sub_pos.mpr hz_ab
      let lam := (b 2 - z_a) / (z_b - z_a)
      have hlam0 : 0 ≤ lam := div_nonneg (by linarith only [hb_za]) (le_of_lt hz_pos)
      have hlam1 : lam ≤ 1 := (div_le_one hz_pos).mpr (by linarith only [hb_zb])
      have hzb_eq : (1 - lam) * z_a + lam * z_b = b 2 := by
        dsimp only [lam]; field_simp [ne_of_gt hz_pos]; ring
      let ub := (b 0 - c_k.1) * d_k.1 + (b 1 - c_k.2) * d_k.2
      let vb := (b 0 - c_k.1) * (-d_k.2) + (b 1 - c_k.2) * d_k.1
      have hub_lo : -ρ_d ≤ ub := (abs_le.mp hbB.1).1
      have hub_hi : ub ≤ ρ_d := (abs_le.mp hbB.1).2
      have hvb_lo : -ρ_n ≤ vb := (abs_le.mp hbB.2).1
      have hvb_hi : vb ≤ ρ_n := (abs_le.mp hbB.2).2
      have hb_xy : (b 0, b 1) = vboxPtDN c_k d_k ub vb := (hVboxEta (b 0, b 1)).symm
      have hb_wall : ub = ρ_d ∨ ub = -ρ_d ∨ vb = ρ_n ∨ vb = -ρ_n := by
        by_contra hnone
        push Not at hnone
        exact hbNO ⟨abs_lt.mpr ⟨lt_of_le_of_ne hub_lo (Ne.symm hnone.2.1),
                                lt_of_le_of_ne hub_hi hnone.1⟩,
                    abs_lt.mpr ⟨lt_of_le_of_ne hvb_lo (Ne.symm hnone.2.2.2),
                                lt_of_le_of_ne hvb_hi hnone.2.2.1⟩⟩
      have hUseSeg : ∀ (k : Fin 6) (s : ℝ),
          lam * σK k ≤ s → s ≤ lam * σK k + (1 - lam) + lam * κK k →
          (b 0, b 1) = (segLo k).1 + s • ((segLo k).2 - (segLo k).1) →
          ∃ F ∈ W12, ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
            b = α • F.1 + β • F.2.1 + γ • F.2.2 := by
        intro k s hs_lo hs_hi hxy_s
        obtain ⟨hκ, hp2, hq2, hDin, _, _⟩ := hSegData k
        obtain ⟨sub, α, β, γ, hα, hβ, hγ, hsum, hcomb⟩ :=
          (hTrap1D q_star (segLo k).1 (segLo k).2 (segHi k).1 (segHi k).2
            (κK k) (σK k) (lexK k) hκ hp2 hq2 hDin).2.1 lam s hlam0 hlam1 hs_lo hs_hi
        have hmem : wallElem k sub ∈ W12 := by
          rw [hW12_eq]
          fin_cases k <;> cases sub <;> simp only [List.mem_cons, true_or, or_true]
        refine ⟨wallElem k sub, hmem, α, β, γ, hα, hβ, hγ, hsum, ?_⟩
        rw [← hcomb, ← hxy_s, hzb_eq, hLiftEta b (b 2) rfl]
      rcases hb_wall with hu_pos | hu_neg | hv_pos | hv_neg
      · 
        by_cases hv_split : vb ≤ (1 - lam) * vR₁ + lam * vR₂
        · refine hUseSeg ⟨1, by decide⟩ ((vb + ρ_n) / (vR₁ + ρ_n))
            (by simp only [σK, mul_zero]; exact div_nonneg (by linarith only [hvb_lo]) (le_of_lt hdR1))
            ?_ ?_
          · simp only [σK, κK, mul_zero, zero_add]
            have hnum : (1 - lam) + lam * ((vR₂ + ρ_n) / (vR₁ + ρ_n)) =
                ((1 - lam) * vR₁ + lam * vR₂ + ρ_n) / (vR₁ + ρ_n) := by
              field_simp [ne_of_gt hdR1]; ring
            rw [hnum]
            exact div_le_div_of_nonneg_right (by linarith only [hv_split]) (le_of_lt hdR1)
          · rw [hb_xy, hu_pos, hSegLo1, hVboxAff]; congr 1 <;> (field_simp [ne_of_gt hdR1]; ring)
        · refine hUseSeg ⟨2, by decide⟩ ((vb - vR₁) / (ρ_n - vR₁)) ?_ ?_ ?_
          · simp only [σK]
            rw [show lam * ((vR₂ - vR₁) / (ρ_n - vR₁)) =
              ((1 - lam) * vR₁ + lam * vR₂ - vR₁) / (ρ_n - vR₁) by field_simp [ne_of_gt hdR2]; ring]
            exact div_le_div_of_nonneg_right (by linarith only [hv_split]) (le_of_lt hdR2)
          · simp only [σK, κK]
            have h1 : lam * ((vR₂ - vR₁) / (ρ_n - vR₁)) + (1 - lam) +
                lam * ((ρ_n - vR₂) / (ρ_n - vR₁)) = 1 := by
              field_simp [ne_of_gt hdR2]; ring
            rw [h1]
            exact (div_le_one hdR2).mpr (by linarith only [hvb_hi])
          · rw [hb_xy, hu_pos, hSegLo2, hVboxAff]; congr 1 <;> (field_simp [ne_of_gt hdR2]; ring)
      · 
        by_cases hv_split : (1 - lam) * vL₁ + lam * vL₂ ≤ vb
        · refine hUseSeg ⟨4, by decide⟩ ((ρ_n - vb) / (ρ_n - vL₁))
            (by simp only [σK, mul_zero]; exact div_nonneg (by linarith only [hvb_hi]) (le_of_lt hdL1))
            ?_ ?_
          · simp only [σK, κK, mul_zero, zero_add]
            have hnum : (1 - lam) + lam * ((ρ_n - vL₂) / (ρ_n - vL₁)) =
                (ρ_n - ((1 - lam) * vL₁ + lam * vL₂)) / (ρ_n - vL₁) := by
              field_simp [ne_of_gt hdL1]; ring
            rw [hnum]
            exact div_le_div_of_nonneg_right (by linarith only [hv_split]) (le_of_lt hdL1)
          · rw [hb_xy, hu_neg, hSegLo4, hVboxAff]; congr 1 <;> (field_simp [ne_of_gt hdL1]; ring)
        · refine hUseSeg ⟨5, by decide⟩ ((vL₁ - vb) / (vL₁ + ρ_n)) ?_ ?_ ?_
          · simp only [σK]
            rw [show lam * ((vL₁ - vL₂) / (vL₁ + ρ_n)) =
              (vL₁ - ((1 - lam) * vL₁ + lam * vL₂)) / (vL₁ + ρ_n) by field_simp [ne_of_gt hdL2]; ring]
            exact div_le_div_of_nonneg_right (by linarith only [hv_split]) (le_of_lt hdL2)
          · simp only [σK, κK]
            have h1 : lam * ((vL₁ - vL₂) / (vL₁ + ρ_n)) + (1 - lam) +
                lam * ((vL₂ + ρ_n) / (vL₁ + ρ_n)) = 1 := by
              field_simp [ne_of_gt hdL2]; ring
            rw [h1]
            exact (div_le_one hdL2).mpr (by linarith only [hvb_lo])
          · rw [hb_xy, hu_neg, hSegLo5, hVboxAff]; congr 1 <;> (field_simp [ne_of_gt hdL2]; ring)
      · 
        refine hUseSeg ⟨3, by decide⟩ ((ρ_d - ub) / (2 * ρ_d))
          (by simp only [σK, mul_zero]; exact div_nonneg (by linarith only [hub_hi]) (by positivity))
          (by simp only [σK, κK, mul_zero, zero_add, mul_one, sub_add_cancel];
              exact (div_le_one (by positivity)).mpr (by linarith only [hub_lo]))
          ?_
        rw [hb_xy, hv_pos, hSegLo3, hVboxAff]; congr 1 <;> (field_simp [ne_of_gt hρ_d]; ring)
      · 
        refine hUseSeg ⟨0, by decide⟩ ((ub + ρ_d) / (2 * ρ_d))
          (by simp only [σK, mul_zero]; exact div_nonneg (by linarith only [hub_lo]) (by positivity))
          (by simp only [σK, κK, mul_zero, zero_add, mul_one, sub_add_cancel];
              exact (div_le_one (by positivity)).mpr (by linarith only [hub_hi]))
          ?_
        rw [hb_xy, hv_neg, hSegLo0, hVboxAff]; congr 1 <;> (field_simp [ne_of_gt hρ_d]; ring)
    · 
      have hOpenUV : ∀ (k : Fin 6) (sub : Bool) (α₁ α₂ α₃ : ℝ) (b : R3),
          0 < α₁ → 0 < α₂ → 0 < α₃ → α₁ + α₂ + α₃ = 1 →
          b = α₁ • (wallElem k sub).1 + α₂ • (wallElem k sub).2.1 + α₃ • (wallElem k sub).2.2 →
          let lam := (b 2 - z_a) / (z_b - z_a)
          let ub := (b 0 - c_k.1) * d_k.1 + (b 1 - c_k.2) * d_k.2
          let vb := (b 0 - c_k.1) * (-d_k.2) + (b 1 - c_k.2) * d_k.1
          match k.val with
          | 0 => -ρ_d < ub ∧ ub < ρ_d ∧ vb = -ρ_n
          | 1 => ub = ρ_d ∧ -ρ_n < vb ∧ vb < (1 - lam) * vR₁ + lam * vR₂
          | 2 => ub = ρ_d ∧ (1 - lam) * vR₁ + lam * vR₂ < vb ∧ vb < ρ_n
          | 3 => -ρ_d < ub ∧ ub < ρ_d ∧ vb = ρ_n
          | 4 => ub = -ρ_d ∧ (1 - lam) * vL₁ + lam * vL₂ < vb ∧ vb < ρ_n
          | _ => ub = -ρ_d ∧ -ρ_n < vb ∧ vb < (1 - lam) * vL₁ + lam * vL₂ := by
        intro k sub α₁ α₂ α₃ b hα₁ hα₂ hα₃ hsum hb_def
        obtain ⟨hκ, hp2, hq2, hDin, _, _⟩ := hSegData k
        obtain ⟨s, hlam0, hlam1, hs_lo, hs_hi, hb_xy, _⟩ :=
          (hTrap1D q_star (segLo k).1 (segLo k).2 (segHi k).1 (segHi k).2
            (κK k) (σK k) (lexK k) hκ hp2 hq2 hDin).2.2 sub α₁ α₂ α₃ b hα₁ hα₂ hα₃ hsum hb_def
        let lam := (b 2 - z_a) / (z_b - z_a)
        change match k.val with
          | 0 => _ | 1 => _ | 2 => _ | 3 => _ | 4 => _ | _ => _
        have hUV_of_xy : ∀ u v : ℝ, (b 0, b 1) = vboxPtDN c_k d_k u v →
            (b 0 - c_k.1) * d_k.1 + (b 1 - c_k.2) * d_k.2 = u ∧
            (b 0 - c_k.1) * (-d_k.2) + (b 1 - c_k.2) * d_k.1 = v := by
          intro u v hxy
          constructor
          · change ((b 0, b 1).1 - c_k.1) * d_k.1 + ((b 0, b 1).2 - c_k.2) * d_k.2 = u
            rw [hxy, hVboxU]
          · change ((b 0, b 1).1 - c_k.1) * (-d_k.2) + ((b 0, b 1).2 - c_k.2) * d_k.1 = v
            rw [hxy, hVboxV]
        fin_cases k
        · simp only [σK, κK] at hs_lo hs_hi ⊢
          have hxy : (b 0, b 1) = vboxPtDN c_k d_k (-ρ_d + s * (ρ_d - -ρ_d)) (-ρ_n + s * (-ρ_n - -ρ_n)) := by
            rw [hb_xy, hSegLo0, hVboxAff]
          obtain ⟨hu, hv⟩ := hUV_of_xy _ _ hxy
          exact ⟨by rw [hu]; nlinarith only [hρ_d, hs_lo, hs_hi, hlam0, hlam1],
                 by rw [hu]; nlinarith only [hρ_d, hs_lo, hs_hi, hlam0, hlam1],
                 by rw [hv]; ring⟩
        · simp only [σK, κK] at hs_lo hs_hi ⊢
          have hxy : (b 0, b 1) = vboxPtDN c_k d_k (ρ_d + s * (ρ_d - ρ_d)) (-ρ_n + s * (vR₁ - -ρ_n)) := by
            rw [hb_xy, hSegLo1, hVboxAff]
          obtain ⟨hu, hv⟩ := hUV_of_xy _ _ hxy
          have htop : (lam * 0 + (1 - lam) + lam * ((vR₂ + ρ_n) / (vR₁ + ρ_n))) * (vR₁ + ρ_n) =
              (1 - lam) * vR₁ + lam * vR₂ + ρ_n := by
            field_simp [ne_of_gt hdR1]; ring
          have hmul := mul_lt_mul_of_pos_right hs_hi hdR1
          rw [htop] at hmul
          exact ⟨by rw [hu]; ring,
                 by rw [hv]; nlinarith only [hdR1, hs_lo],
                 by rw [hv]; linarith only [hmul]⟩
        · simp only [σK, κK] at hs_lo hs_hi ⊢
          have hxy : (b 0, b 1) = vboxPtDN c_k d_k (ρ_d + s * (ρ_d - ρ_d)) (vR₁ + s * (ρ_n - vR₁)) := by
            rw [hb_xy, hSegLo2, hVboxAff]
          obtain ⟨hu, hv⟩ := hUV_of_xy _ _ hxy
          have hbot : (lam * ((vR₂ - vR₁) / (ρ_n - vR₁))) * (ρ_n - vR₁) =
              (1 - lam) * vR₁ + lam * vR₂ - vR₁ := by
            field_simp [ne_of_gt hdR2]; ring
          have htop : (lam * ((vR₂ - vR₁) / (ρ_n - vR₁)) + (1 - lam) +
              lam * ((ρ_n - vR₂) / (ρ_n - vR₁))) = 1 := by
            field_simp [ne_of_gt hdR2]; ring
          have hmul := mul_lt_mul_of_pos_right hs_lo hdR2
          rw [hbot] at hmul
          rw [htop] at hs_hi
          exact ⟨by rw [hu]; ring,
                 by rw [hv]; linarith only [hmul],
                 by rw [hv]; nlinarith only [hdR2, hs_hi]⟩
        · simp only [σK, κK] at hs_lo hs_hi ⊢
          have hxy : (b 0, b 1) = vboxPtDN c_k d_k (ρ_d + s * (-ρ_d - ρ_d)) (ρ_n + s * (ρ_n - ρ_n)) := by
            rw [hb_xy, hSegLo3, hVboxAff]
          obtain ⟨hu, hv⟩ := hUV_of_xy _ _ hxy
          exact ⟨by rw [hu]; nlinarith only [hρ_d, hs_lo, hs_hi, hlam0, hlam1],
                 by rw [hu]; nlinarith only [hρ_d, hs_lo, hs_hi, hlam0, hlam1],
                 by rw [hv]; ring⟩
        · simp only [σK, κK] at hs_lo hs_hi ⊢
          have hxy : (b 0, b 1) = vboxPtDN c_k d_k (-ρ_d + s * (-ρ_d - -ρ_d)) (ρ_n + s * (vL₁ - ρ_n)) := by
            rw [hb_xy, hSegLo4, hVboxAff]
          obtain ⟨hu, hv⟩ := hUV_of_xy _ _ hxy
          have htop : (lam * 0 + (1 - lam) + lam * ((ρ_n - vL₂) / (ρ_n - vL₁))) * (ρ_n - vL₁) =
              ρ_n - ((1 - lam) * vL₁ + lam * vL₂) := by
            field_simp [ne_of_gt hdL1]; ring
          have hmul := mul_lt_mul_of_pos_right hs_hi hdL1
          rw [htop] at hmul
          exact ⟨by rw [hu]; ring,
                 by rw [hv]; linarith only [hmul],
                 by rw [hv]; nlinarith only [hdL1, hs_lo]⟩
        · simp only [σK, κK] at hs_lo hs_hi ⊢
          have hxy : (b 0, b 1) = vboxPtDN c_k d_k (-ρ_d + s * (-ρ_d - -ρ_d)) (vL₁ + s * (-ρ_n - vL₁)) := by
            rw [hb_xy, hSegLo5, hVboxAff]
          obtain ⟨hu, hv⟩ := hUV_of_xy _ _ hxy
          have hbot : (lam * ((vL₁ - vL₂) / (vL₁ + ρ_n))) * (vL₁ + ρ_n) =
              vL₁ - ((1 - lam) * vL₁ + lam * vL₂) := by
            field_simp [ne_of_gt hdL2]; ring
          have htop : (lam * ((vL₁ - vL₂) / (vL₁ + ρ_n)) + (1 - lam) +
              lam * ((vL₂ + ρ_n) / (vL₁ + ρ_n))) = 1 := by
            field_simp [ne_of_gt hdL2]; ring
          have hmul := mul_lt_mul_of_pos_right hs_lo hdL2
          rw [hbot] at hmul
          rw [htop] at hs_hi
          exact ⟨by rw [hu]; ring,
                 by rw [hv]; nlinarith only [hdL2, hs_hi],
                 by rw [hv]; linarith only [hmul]⟩

      have hSameKDisj : ∀ (k : Fin 6) (sub₁ sub₂ : Bool) (α₁ α₂ α₃ β₁ β₂ β₃ : ℝ),
          sub₁ ≠ sub₂ →
          0 < α₁ → 0 < α₂ → 0 < α₃ → α₁ + α₂ + α₃ = 1 →
          0 < β₁ → 0 < β₂ → 0 < β₃ → β₁ + β₂ + β₃ = 1 →
          α₁ • (wallElem k sub₁).1 + α₂ • (wallElem k sub₁).2.1 + α₃ • (wallElem k sub₁).2.2 ≠
            β₁ • (wallElem k sub₂).1 + β₂ • (wallElem k sub₂).2.1 + β₃ • (wallElem k sub₂).2.2 := by
        intro k sub₁ sub₂ α₁ α₂ α₃ β₁ β₂ β₃ hne hα₁ hα₂ hα₃ hsumα hβ₁ hβ₂ hβ₃ hsumβ hEq
        let b := α₁ • (wallElem k sub₁).1 + α₂ • (wallElem k sub₁).2.1 + α₃ • (wallElem k sub₁).2.2
        obtain ⟨hκ, hp2, hq2, hDin, _, _⟩ := hSegData k
        obtain ⟨s₁, _, _, _, _, hxy₁, hsep₁⟩ :=
          (hTrap1D q_star (segLo k).1 (segLo k).2 (segHi k).1 (segHi k).2
            (κK k) (σK k) (lexK k) hκ hp2 hq2 hDin).2.2 sub₁ α₁ α₂ α₃ b hα₁ hα₂ hα₃ hsumα rfl
        obtain ⟨s₂, _, _, _, _, hxy₂, hsep₂⟩ :=
          (hTrap1D q_star (segLo k).1 (segLo k).2 (segHi k).1 (segHi k).2
            (κK k) (σK k) (lexK k) hκ hp2 hq2 hDin).2.2 sub₂ β₁ β₂ β₃ b hβ₁ hβ₂ hβ₃ hsumβ hEq
        let e := (segLo k).2 - (segLo k).1
        have he_ne : e.1 ^ 2 + e.2 ^ 2 ≠ 0 := by
          intro he0
          have he1 : e.1 = 0 := by nlinarith only [he0]
          have he2 : e.2 = 0 := by nlinarith only [he0]
          dsimp only [det2D] at hDin
          rw [he1, he2] at hDin
          linarith only [hDin]
        have hxy_eq : (segLo k).1 + s₁ • e = (segLo k).1 + s₂ • e := hxy₁.symm.trans hxy₂
        have hs_eq : s₁ = s₂ := by
          have h1 := congrArg Prod.fst hxy_eq
          have h2 := congrArg Prod.snd hxy_eq
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
          have hcomb : (s₁ - s₂) * (e.1 ^ 2 + e.2 ^ 2) = 0 := by
            linear_combination e.1 * h1 + e.2 * h2
          rcases mul_eq_zero.mp hcomb with h0 | h0
          · linarith only [h0]
          · exact False.elim (he_ne h0)
        cases sub₁ <;> cases sub₂
        · exact hne rfl
        · cases hlk : lexK k <;> rw [hlk] at hsep₁ hsep₂ <;> dsimp only at hsep₁ hsep₂ <;>
            linarith only [hs_eq, hsep₁, hsep₂]
        · cases hlk : lexK k <;> rw [hlk] at hsep₁ hsep₂ <;> dsimp only at hsep₁ hsep₂ <;>
            linarith only [hs_eq, hsep₁, hsep₂]
        · exact hne rfl

      have hDiffKDisj : ∀ (k₁ k₂ : Fin 6) (sub₁ sub₂ : Bool) (α₁ α₂ α₃ β₁ β₂ β₃ : ℝ),
          k₁ ≠ k₂ →
          0 < α₁ → 0 < α₂ → 0 < α₃ → α₁ + α₂ + α₃ = 1 →
          0 < β₁ → 0 < β₂ → 0 < β₃ → β₁ + β₂ + β₃ = 1 →
          α₁ • (wallElem k₁ sub₁).1 + α₂ • (wallElem k₁ sub₁).2.1 + α₃ • (wallElem k₁ sub₁).2.2 ≠
            β₁ • (wallElem k₂ sub₂).1 + β₂ • (wallElem k₂ sub₂).2.1 + β₃ • (wallElem k₂ sub₂).2.2 := by
        intro k₁ k₂ sub₁ sub₂ α₁ α₂ α₃ β₁ β₂ β₃ hkne hα₁ hα₂ hα₃ hsumα hβ₁ hβ₂ hβ₃ hsumβ hEq
        obtain ⟨b, hb_def⟩ : ∃ b, b = α₁ • (wallElem k₁ sub₁).1 + α₂ • (wallElem k₁ sub₁).2.1 +
            α₃ • (wallElem k₁ sub₁).2.2 := ⟨_, rfl⟩
        have hUV₁ := hOpenUV k₁ sub₁ α₁ α₂ α₃ b hα₁ hα₂ hα₃ hsumα hb_def
        have hUV₂ := hOpenUV k₂ sub₂ β₁ β₂ β₃ b hβ₁ hβ₂ hβ₃ hsumβ (hb_def.trans hEq)
        rcases k₁ with ⟨v1, hv1⟩
        rcases k₂ with ⟨v2, hv2⟩
        have hv_ne : v1 ≠ v2 := fun hv => hkne (Fin.ext hv)
        interval_cases v1 <;> interval_cases v2 <;>
          first
          | exact hv_ne rfl
          | (simp only at hUV₁ hUV₂;
             linarith only [hρ_d, hρ_n, hUV₁.1, hUV₁.2.1, hUV₁.2.2, hUV₂.1, hUV₂.2.1, hUV₂.2.2])

      let kOf12 : Fin 12 → Fin 6 := fun idx =>
        match idx.val with
        | 0 | 1 => ⟨0, by decide⟩
        | 2 | 3 => ⟨1, by decide⟩
        | 4 | 5 => ⟨2, by decide⟩
        | 6 | 7 => ⟨3, by decide⟩
        | 8 | 9 => ⟨4, by decide⟩
        | _ => ⟨5, by decide⟩
      let subOf12 : Fin 12 → Bool := fun idx => decide (idx.val % 2 = 1)
      have hInj12 : ∀ a b : Fin 12, a ≠ b → kOf12 a = kOf12 b → subOf12 a ≠ subOf12 b := by decide
      have hGetW12 : ∀ (idx : Fin 12) (h : idx.val < W12.length),
          W12[idx.val]'h = wallElem (kOf12 idx) (subOf12 idx) := by
        intro idx h
        simp only [hW12_eq]
        fin_cases idx <;> rfl

      intro i j hij F_i F_j α₁ α₂ α₃ β₁ β₂ β₃ hα₁ hα₂ hα₃ hsumα hβ₁ hβ₂ hβ₃ hsumβ
      let i12 : Fin 12 := ⟨i.val, by rw [← hLen12]; exact i.isLt⟩
      let j12 : Fin 12 := ⟨j.val, by rw [← hLen12]; exact j.isLt⟩
      have hij12 : i12 ≠ j12 := fun h => hij (Fin.ext (Fin.mk.inj h))
      have hFi : F_i = wallElem (kOf12 i12) (subOf12 i12) := hGetW12 i12 i.isLt
      have hFj : F_j = wallElem (kOf12 j12) (subOf12 j12) := hGetW12 j12 j.isLt
      rw [hFi, hFj]
      by_cases hk : kOf12 i12 = kOf12 j12
      · rw [hk]
        exact hSameKDisj _ _ _ α₁ α₂ α₃ β₁ β₂ β₃ (hInj12 i12 j12 hij12 hk)
          hα₁ hα₂ hα₃ hsumα hβ₁ hβ₂ hβ₃ hsumβ
      · exact hDiffKDisj _ _ _ _ α₁ α₂ α₃ β₁ β₂ β₃ hk hα₁ hα₂ hα₃ hsumα hβ₁ hβ₂ hβ₃ hsumβ

  have hWallAff : ∀ (W12_dom W12_tgt : List (R3 × R3 × R3)),
      W12_dom = rotBoxWallTris12 c_k d_k ρ_d ρ_n z_a z_b aL_lo aR_lo aL_b aR_b →
      W12_tgt = rotBoxWallTris12 c_k d_k ρ_d ρ_n z_a z_b aL_lo aR_lo aL_lo aR_lo →
      ∀ (i : Fin W12_dom.length) (hi : i.val < W12_tgt.length),
        let F_d := W12_dom[i.val]'i.isLt
        let F_t := W12_tgt[i.val]'hi
        ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
          W (α • F_d.1 + β • F_d.2.1 + γ • F_d.2.2) =
            α • F_t.1 + β • F_t.2.1 + γ • F_t.2.2 ∧
          W_inv (α • F_t.1 + β • F_t.2.1 + γ • F_t.2.2) =
            α • F_d.1 + β • F_d.2.1 + γ • F_d.2.2 := by
    intro W12_dom W12_tgt hDomDef hTgtDef
    let segLo : Fin 6 → (ℝ × ℝ) × (ℝ × ℝ) := fun k =>
      (vboxBdrySegs c_k d_k ρ_d ρ_n aL_lo aR_lo)[k.val]'(by simp [vboxBdrySegs])
    let segB : Fin 6 → (ℝ × ℝ) × (ℝ × ℝ) := fun k =>
      (vboxBdrySegs c_k d_k ρ_d ρ_n aL_b aR_b)[k.val]'(by simp [vboxBdrySegs])
    let lexK : Fin 6 → Bool := fun k =>
      @decide (LexLt2D (segLo k).1 (segLo k).2) (Classical.propDecidable _)
    let domElem : Fin 6 → Bool → R3 × R3 × R3 := fun k sub =>
      mkWallTri (lexK k) sub
        (liftPt2D z_a (segLo k).1) (liftPt2D z_a (segLo k).2)
        (liftPt2D z_b (segB k).1) (liftPt2D z_b (segB k).2)
    let tgtElem : Fin 6 → Bool → R3 × R3 × R3 := fun k sub =>
      mkWallTri (lexK k) sub
        (liftPt2D z_a (segLo k).1) (liftPt2D z_a (segLo k).2)
        (liftPt2D z_b (segLo k).1) (liftPt2D z_b (segLo k).2)
    have hFinRange6 : List.finRange 6 =
        [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩,
         ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩] := rfl
    have hPairDom : ∀ k : Fin 6,
        (if lexK k then
          [(liftPt2D z_a (segLo k).1, liftPt2D z_a (segLo k).2, liftPt2D z_b (segB k).2),
           (liftPt2D z_a (segLo k).1, liftPt2D z_b (segB k).2, liftPt2D z_b (segB k).1)]
         else
          [(liftPt2D z_a (segLo k).2, liftPt2D z_b (segB k).1, liftPt2D z_a (segLo k).1),
           (liftPt2D z_a (segLo k).2, liftPt2D z_b (segB k).2, liftPt2D z_b (segB k).1)]) =
        [domElem k false, domElem k true] := by
      intro k; dsimp only [domElem, mkWallTri]; cases lexK k <;> rfl
    have hPairTgt : ∀ k : Fin 6,
        (if lexK k then
          [(liftPt2D z_a (segLo k).1, liftPt2D z_a (segLo k).2, liftPt2D z_b (segLo k).2),
           (liftPt2D z_a (segLo k).1, liftPt2D z_b (segLo k).2, liftPt2D z_b (segLo k).1)]
         else
          [(liftPt2D z_a (segLo k).2, liftPt2D z_b (segLo k).1, liftPt2D z_a (segLo k).1),
           (liftPt2D z_a (segLo k).2, liftPt2D z_b (segLo k).2, liftPt2D z_b (segLo k).1)]) =
        [tgtElem k false, tgtElem k true] := by
      intro k; dsimp only [tgtElem, mkWallTri]; cases lexK k <;> rfl
    have hDomEq : W12_dom =
        [domElem ⟨0, by decide⟩ false, domElem ⟨0, by decide⟩ true,
         domElem ⟨1, by decide⟩ false, domElem ⟨1, by decide⟩ true,
         domElem ⟨2, by decide⟩ false, domElem ⟨2, by decide⟩ true,
         domElem ⟨3, by decide⟩ false, domElem ⟨3, by decide⟩ true,
         domElem ⟨4, by decide⟩ false, domElem ⟨4, by decide⟩ true,
         domElem ⟨5, by decide⟩ false, domElem ⟨5, by decide⟩ true] := by
      rw [hDomDef]; dsimp only [rotBoxWallTris12]
      rw [hFinRange6]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      change (if lexK ⟨0, by decide⟩ then _ else _) ++
        ((if lexK ⟨1, by decide⟩ then _ else _) ++
         ((if lexK ⟨2, by decide⟩ then _ else _) ++
          ((if lexK ⟨3, by decide⟩ then _ else _) ++
           ((if lexK ⟨4, by decide⟩ then _ else _) ++
            (if lexK ⟨5, by decide⟩ then _ else _))))) = _
      rw [hPairDom ⟨0, by decide⟩, hPairDom ⟨1, by decide⟩, hPairDom ⟨2, by decide⟩,
          hPairDom ⟨3, by decide⟩, hPairDom ⟨4, by decide⟩, hPairDom ⟨5, by decide⟩]
      rfl
    have hTgtEq : W12_tgt =
        [tgtElem ⟨0, by decide⟩ false, tgtElem ⟨0, by decide⟩ true,
         tgtElem ⟨1, by decide⟩ false, tgtElem ⟨1, by decide⟩ true,
         tgtElem ⟨2, by decide⟩ false, tgtElem ⟨2, by decide⟩ true,
         tgtElem ⟨3, by decide⟩ false, tgtElem ⟨3, by decide⟩ true,
         tgtElem ⟨4, by decide⟩ false, tgtElem ⟨4, by decide⟩ true,
         tgtElem ⟨5, by decide⟩ false, tgtElem ⟨5, by decide⟩ true] := by
      rw [hTgtDef]; dsimp only [rotBoxWallTris12]
      rw [hFinRange6]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      change (if lexK ⟨0, by decide⟩ then _ else _) ++
        ((if lexK ⟨1, by decide⟩ then _ else _) ++
         ((if lexK ⟨2, by decide⟩ then _ else _) ++
          ((if lexK ⟨3, by decide⟩ then _ else _) ++
           ((if lexK ⟨4, by decide⟩ then _ else _) ++
            (if lexK ⟨5, by decide⟩ then _ else _))))) = _
      rw [hPairTgt ⟨0, by decide⟩, hPairTgt ⟨1, by decide⟩, hPairTgt ⟨2, by decide⟩,
          hPairTgt ⟨3, by decide⟩, hPairTgt ⟨4, by decide⟩, hPairTgt ⟨5, by decide⟩]
      rfl
    have hPerElem : ∀ (k : Fin 6) (sub : Bool) (α β γ : ℝ),
        0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
        let F_d := domElem k sub
        let F_t := tgtElem k sub
        W (α • F_d.1 + β • F_d.2.1 + γ • F_d.2.2) =
          α • F_t.1 + β • F_t.2.1 + γ • F_t.2.2 ∧
        W_inv (α • F_t.1 + β • F_t.2.1 + γ • F_t.2.2) =
          α • F_d.1 + β • F_d.2.1 + γ • F_d.2.2 := by
      intro k sub α β γ hα hβ hγ hsum
      have hk := hWall k
      dsimp only [vboxWall2Tris] at hk
      change ∀ pair ∈ (if lexK k then _ else _), _ at hk
      dsimp only [domElem, tgtElem, mkWallTri]
      cases hlk : lexK k <;>
        simp only [hlk, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
          or_false, forall_eq_or_imp, forall_eq] at hk <;>
        cases sub <;> dsimp only
      · 
        have hp := hk.1 α γ β hα hγ hβ (by linarith only [hsum])
        simpa only [add_right_comm] using hp
      · 
        have hp := hk.2 α γ β hα hγ hβ (by linarith only [hsum])
        simpa only [add_right_comm] using hp
      · 
        exact hk.1 α β γ hα hβ hγ hsum
      · 
        exact hk.2 α β γ hα hβ hγ hsum
    have hLenDom : W12_dom.length = 12 := by rw [hDomEq]; rfl
    let kOf12 : Fin 12 → Fin 6 := fun idx =>
      match idx.val with
      | 0 | 1 => ⟨0, by decide⟩
      | 2 | 3 => ⟨1, by decide⟩
      | 4 | 5 => ⟨2, by decide⟩
      | 6 | 7 => ⟨3, by decide⟩
      | 8 | 9 => ⟨4, by decide⟩
      | _ => ⟨5, by decide⟩
    let subOf12 : Fin 12 → Bool := fun idx => decide (idx.val % 2 = 1)
    have hGetDom : ∀ (idx : Fin 12) (h : idx.val < W12_dom.length),
        W12_dom[idx.val]'h = domElem (kOf12 idx) (subOf12 idx) := by
      intro idx h; simp only [hDomEq]; fin_cases idx <;> rfl
    have hGetTgt : ∀ (idx : Fin 12) (h : idx.val < W12_tgt.length),
        W12_tgt[idx.val]'h = tgtElem (kOf12 idx) (subOf12 idx) := by
      intro idx h; simp only [hTgtEq]; fin_cases idx <;> rfl
    intro i hi F_d F_t α β γ hα hβ hγ hsum
    let i12 : Fin 12 := ⟨i.val, by rw [← hLenDom]; exact i.isLt⟩
    have hFd : F_d = domElem (kOf12 i12) (subOf12 i12) := hGetDom i12 i.isLt
    have hFt : F_t = tgtElem (kOf12 i12) (subOf12 i12) := hGetTgt i12 hi
    rw [hFd, hFt]
    exact hPerElem _ _ α β γ hα hβ hγ hsum
  
  have hSingleConePart : ∀ (q_star : R3) (aL_top aR_top : ℝ × ℝ)
      (tris_bot tris_top : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
      (bdry : List (R3 × R3 × R3)),
      ((q_star 0, q_star 1) ∈ B_k_open ∧ z_a < q_star 2 ∧ q_star 2 < z_b) →
      ((aL_top.1 - c_k.1) * d_k.1 + (aL_top.2 - c_k.2) * d_k.2 = -ρ_d ∧
        |(aL_top.1 - c_k.1) * n_k.1 + (aL_top.2 - c_k.2) * n_k.2| < ρ_n) →
      ((aR_top.1 - c_k.1) * d_k.1 + (aR_top.2 - c_k.2) * d_k.2 = ρ_d ∧
        |(aR_top.1 - c_k.1) * n_k.1 + (aR_top.2 - c_k.2) * n_k.2| < ρ_n) →
      tris_bot ≠ [] →
      (∀ t ∈ tris_bot, 0 < det2D (t.2.1 - t.1) (t.2.2 - t.1)) →
      List.Pairwise (fun t₁ t₂ => Disjoint (triInt2D t₁) (triInt2D t₂)) tris_bot →
      (⋃ t ∈ tris_bot, triHull2D t) = B_k →
      (∀ t ∈ tris_top, 0 < det2D (t.2.1 - t.1) (t.2.2 - t.1)) →
      List.Pairwise (fun t₁ t₂ => Disjoint (triInt2D t₁) (triInt2D t₂)) tris_top →
      (⋃ t ∈ tris_top, triHull2D t) = B_k →
      bdry = rotBoxSingleBdryTris c_k d_k ρ_d ρ_n z_a z_b aL_lo aR_lo aL_top aR_top
        tris_bot tris_top →
      bdry ≠ [] ∧
      (∀ F ∈ bdry, 0 < tetDet (q_star, F.1, F.2.1, F.2.2) ∧
        F.1 ∈ B_box ∧ F.2.1 ∈ B_box ∧ F.2.2 ∈ B_box ∧
        ∃ m : Fin 6,
          rotBoxOnFace c_k d_k ρ_d ρ_n z_a z_b m F.1 ∧
          rotBoxOnFace c_k d_k ρ_d ρ_n z_a z_b m F.2.1 ∧
          rotBoxOnFace c_k d_k ρ_d ρ_n z_a z_b m F.2.2) ∧
      IsPolyCellPartition B_box (bdry.map (fun F => tetCell (q_star, F.1, F.2.1, F.2.2))) := by
    intro q_star aL_top aR_top tris_bot tris_top bdry hq_star haL_top haR_top
      hBot_ne hBot_det hBot_pw hBot_cov hTop_det hTop_pw hTop_cov hBdryDef
    obtain ⟨hG_nonneg, hG_zero, hInBox, hOnFace, hBdryG, hSingleFace⟩ := hGaugeSuite q_star hq_star
    obtain ⟨botList, hBotListDef⟩ : ∃ x, x = tris_bot.map
        (fun t => (liftPt2D z_a t.1, liftPt2D z_a t.2.2, liftPt2D z_a t.2.1)) := ⟨_, rfl⟩
    obtain ⟨topList, hTopListDef⟩ : ∃ x, x = tris_top.map
        (fun t => (liftPt2D z_b t.1, liftPt2D z_b t.2.1, liftPt2D z_b t.2.2)) := ⟨_, rfl⟩
    obtain ⟨W_lat, hWlatDef⟩ : ∃ x, x =
        rotBoxWallTris12 c_k d_k ρ_d ρ_n z_a z_b aL_lo aR_lo aL_top aR_top := ⟨_, rfl⟩
    obtain ⟨hW_len, hW_meta, hW_cov, hW_disj⟩ :=
      hWallProps q_star aL_top aR_top W_lat hq_star haL_top haR_top hWlatDef
    have hBdryEq : bdry = botList ++ topList ++ W_lat := by
      rw [hBdryDef, hBotListDef, hTopListDef, hWlatDef]; rfl
    have hLenBotList : botList.length = tris_bot.length := by rw [hBotListDef, List.length_map]
    have hLenTopList : topList.length = tris_top.length := by rw [hTopListDef, List.length_map]

    have hBdry_ne : bdry ≠ [] := by
      rw [hBdryEq]
      apply List.ne_nil_of_length_pos
      simp only [List.length_append, hLenBotList]
      have hpos := List.length_pos_of_ne_nil hBot_ne
      omega

    have hBotTriProps : ∀ t ∈ tris_bot,
        let F := (liftPt2D z_a t.1, liftPt2D z_a t.2.2, liftPt2D z_a t.2.1)
        0 < tetDet (q_star, F.1, F.2.1, F.2.2) ∧
        F.1 ∈ B_box ∧ F.2.1 ∈ B_box ∧ F.2.2 ∈ B_box ∧
        rotBoxOnFace c_k d_k ρ_d ρ_n z_a z_b ⟨5, by decide⟩ F.1 ∧
        rotBoxOnFace c_k d_k ρ_d ρ_n z_a z_b ⟨5, by decide⟩ F.2.1 ∧
        rotBoxOnFace c_k d_k ρ_d ρ_n z_a z_b ⟨5, by decide⟩ F.2.2 := by
      intro t ht
      have hDet2 := hBot_det t ht
      have hSubBk : triHull2D t ⊆ B_k := by
        rw [← hBot_cov]; exact Set.subset_biUnion_of_mem ht
      have hA_Bk : t.1 ∈ B_k := hSubBk (subset_convexHull ℝ _ (Or.inl rfl))
      have hB_Bk : t.2.1 ∈ B_k := hSubBk (subset_convexHull ℝ _ (Or.inr (Or.inl rfl)))
      have hC_Bk : t.2.2 ∈ B_k := hSubBk (subset_convexHull ℝ _ (Or.inr (Or.inr rfl)))
      have hDet3 : tetDet (q_star, liftPt2D z_a t.1, liftPt2D z_a t.2.2, liftPt2D z_a t.2.1) =
          (q_star 2 - z_a) * det2D (t.2.1 - t.1) (t.2.2 - t.1) := by
        dsimp only [tetDet, det3Vec, det2D]
        simp only [PiLp.sub_apply, Prod.fst_sub, Prod.snd_sub, hLift0, hLift1, hLift2]
        ring
      refine ⟨by rw [hDet3]; exact mul_pos (sub_pos.mpr hq_star.2.1) hDet2,
        ⟨by rwa [hLiftPair], by rw [hLift2], by rw [hLift2]; exact le_of_lt hz_ab⟩,
        ⟨by rwa [hLiftPair], by rw [hLift2], by rw [hLift2]; exact le_of_lt hz_ab⟩,
        ⟨by rwa [hLiftPair], by rw [hLift2], by rw [hLift2]; exact le_of_lt hz_ab⟩,
        by simpa only [rotBoxOnFace] using hLift2 z_a t.1,
        by simpa only [rotBoxOnFace] using hLift2 z_a t.2.2,
        by simpa only [rotBoxOnFace] using hLift2 z_a t.2.1⟩

    have hTopTriProps : ∀ t ∈ tris_top,
        let F := (liftPt2D z_b t.1, liftPt2D z_b t.2.1, liftPt2D z_b t.2.2)
        0 < tetDet (q_star, F.1, F.2.1, F.2.2) ∧
        F.1 ∈ B_box ∧ F.2.1 ∈ B_box ∧ F.2.2 ∈ B_box ∧
        rotBoxOnFace c_k d_k ρ_d ρ_n z_a z_b ⟨4, by decide⟩ F.1 ∧
        rotBoxOnFace c_k d_k ρ_d ρ_n z_a z_b ⟨4, by decide⟩ F.2.1 ∧
        rotBoxOnFace c_k d_k ρ_d ρ_n z_a z_b ⟨4, by decide⟩ F.2.2 := by
      intro t ht
      have hDet2 := hTop_det t ht
      have hSubBk : triHull2D t ⊆ B_k := by
        rw [← hTop_cov]; exact Set.subset_biUnion_of_mem ht
      have hA_Bk : t.1 ∈ B_k := hSubBk (subset_convexHull ℝ _ (Or.inl rfl))
      have hB_Bk : t.2.1 ∈ B_k := hSubBk (subset_convexHull ℝ _ (Or.inr (Or.inl rfl)))
      have hC_Bk : t.2.2 ∈ B_k := hSubBk (subset_convexHull ℝ _ (Or.inr (Or.inr rfl)))
      have hDet3 : tetDet (q_star, liftPt2D z_b t.1, liftPt2D z_b t.2.1, liftPt2D z_b t.2.2) =
          (z_b - q_star 2) * det2D (t.2.1 - t.1) (t.2.2 - t.1) := by
        dsimp only [tetDet, det3Vec, det2D]
        simp only [PiLp.sub_apply, Prod.fst_sub, Prod.snd_sub, hLift0, hLift1, hLift2]
        ring
      refine ⟨by rw [hDet3]; exact mul_pos (sub_pos.mpr hq_star.2.2) hDet2,
        ⟨by rwa [hLiftPair], by rw [hLift2]; exact le_of_lt hz_ab, by rw [hLift2]⟩,
        ⟨by rwa [hLiftPair], by rw [hLift2]; exact le_of_lt hz_ab, by rw [hLift2]⟩,
        ⟨by rwa [hLiftPair], by rw [hLift2]; exact le_of_lt hz_ab, by rw [hLift2]⟩,
        by simpa only [rotBoxOnFace] using hLift2 z_b t.1,
        by simpa only [rotBoxOnFace] using hLift2 z_b t.2.1,
        by simpa only [rotBoxOnFace] using hLift2 z_b t.2.2⟩

    have hBdryMeta : ∀ F ∈ bdry,
        0 < tetDet (q_star, F.1, F.2.1, F.2.2) ∧
        F.1 ∈ B_box ∧ F.2.1 ∈ B_box ∧ F.2.2 ∈ B_box ∧
        ∃ m : Fin 6,
          rotBoxOnFace c_k d_k ρ_d ρ_n z_a z_b m F.1 ∧
          rotBoxOnFace c_k d_k ρ_d ρ_n z_a z_b m F.2.1 ∧
          rotBoxOnFace c_k d_k ρ_d ρ_n z_a z_b m F.2.2 := by
      intro F hF
      rw [hBdryEq] at hF
      rcases List.mem_append.mp hF with hBT | hW
      · rcases List.mem_append.mp hBT with hB | hT
        · rw [hBotListDef] at hB
          rcases List.mem_map.mp hB with ⟨t, ht, rfl⟩
          obtain ⟨hd1, hb1, hb2, hb3, hf1, hf2, hf3⟩ := hBotTriProps t ht
          exact ⟨hd1, hb1, hb2, hb3, ⟨5, by decide⟩, hf1, hf2, hf3⟩
        · rw [hTopListDef] at hT
          rcases List.mem_map.mp hT with ⟨t, ht, rfl⟩
          obtain ⟨hd1, hb1, hb2, hb3, hf1, hf2, hf3⟩ := hTopTriProps t ht
          exact ⟨hd1, hb1, hb2, hb3, ⟨4, by decide⟩, hf1, hf2, hf3⟩
      · obtain ⟨hd1, hb1, hb2, hb3, m, _, hf1, hf2, hf3⟩ := hW_meta F hW
        exact ⟨hd1, hb1, hb2, hb3, m, hf1, hf2, hf3⟩

    refine ⟨hBdry_ne, hBdryMeta, ?_, ?_, ?_⟩
    · 
      intro H hH
      rcases List.mem_map.mp hH with ⟨F, hF, rfl⟩
      have hDet := (hBdryMeta F hF).1
      exact (hTetBary (q_star, F.1, F.2.1, F.2.2) (q_star, F.1, F.2.1, F.2.2) hDet).2.2.1
    · 
      have hCellsLen : (bdry.map (fun F => tetCell (q_star, F.1, F.2.1, F.2.2))).length = bdry.length :=
        List.length_map _

      
      have hIdxClass : ∀ (idx : Fin bdry.length),
          let F := bdry[idx.val]'idx.isLt
          let nB := tris_bot.length
          let nT := tris_top.length
          (∃ (h : idx.val < nB),
            F = (let t := tris_bot[idx.val]'h;
                 (liftPt2D z_a t.1, liftPt2D z_a t.2.2, liftPt2D z_a t.2.1)) ∧
            rotBoxOnFace c_k d_k ρ_d ρ_n z_a z_b ⟨5, by decide⟩ F.1 ∧
            rotBoxOnFace c_k d_k ρ_d ρ_n z_a z_b ⟨5, by decide⟩ F.2.1 ∧
            rotBoxOnFace c_k d_k ρ_d ρ_n z_a z_b ⟨5, by decide⟩ F.2.2) ∨
          (∃ (hlo : nB ≤ idx.val) (hhi : idx.val - nB < nT),
            F = (let t := tris_top[idx.val - nB]'hhi;
                 (liftPt2D z_b t.1, liftPt2D z_b t.2.1, liftPt2D z_b t.2.2)) ∧
            rotBoxOnFace c_k d_k ρ_d ρ_n z_a z_b ⟨4, by decide⟩ F.1 ∧
            rotBoxOnFace c_k d_k ρ_d ρ_n z_a z_b ⟨4, by decide⟩ F.2.1 ∧
            rotBoxOnFace c_k d_k ρ_d ρ_n z_a z_b ⟨4, by decide⟩ F.2.2) ∨
          (∃ (hlo : nB + nT ≤ idx.val) (hhi : idx.val - (nB + nT) < W_lat.length) (m : Fin 6),
            m.val < 4 ∧
            F = W_lat[idx.val - (nB + nT)]'hhi ∧
            rotBoxOnFace c_k d_k ρ_d ρ_n z_a z_b m F.1 ∧
            rotBoxOnFace c_k d_k ρ_d ρ_n z_a z_b m F.2.1 ∧
            rotBoxOnFace c_k d_k ρ_d ρ_n z_a z_b m F.2.2) := by
        intro idx
        have hLenBdry : bdry.length = tris_bot.length + tris_top.length + W_lat.length := by
          rw [hBdryEq, List.length_append, List.length_append, hLenBotList, hLenTopList]
        have hLenBT : (botList ++ topList).length = tris_bot.length + tris_top.length := by
          rw [List.length_append, hLenBotList, hLenTopList]
        by_cases h1 : idx.val < tris_bot.length
        · left
          have hEqF : bdry[idx.val]'idx.isLt =
              (let t := tris_bot[idx.val]'h1;
               (liftPt2D z_a t.1, liftPt2D z_a t.2.2, liftPt2D z_a t.2.1)) := by
            simp only [hBdryEq]
            rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
            simp only [hBotListDef, List.getElem_map]
          refine ⟨h1, hEqF, ?_⟩
          rw [hEqF]
          exact (hBotTriProps _ (List.getElem_mem h1)).2.2.2.2
        · by_cases h2 : idx.val < tris_bot.length + tris_top.length
          · right; left
            have hlo : tris_bot.length ≤ idx.val := by omega
            have hhi : idx.val - tris_bot.length < tris_top.length := by omega
            have hEqF : bdry[idx.val]'idx.isLt =
                (let t := tris_top[idx.val - tris_bot.length]'hhi;
                 (liftPt2D z_b t.1, liftPt2D z_b t.2.1, liftPt2D z_b t.2.2)) := by
              simp only [hBdryEq]
              rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
              simp only [hLenBotList, hTopListDef, List.getElem_map]
            refine ⟨hlo, hhi, hEqF, ?_⟩
            rw [hEqF]
            exact (hTopTriProps _ (List.getElem_mem hhi)).2.2.2.2
          · right; right
            have hlo : tris_bot.length + tris_top.length ≤ idx.val := by omega
            have hhi : idx.val - (tris_bot.length + tris_top.length) < W_lat.length := by omega
            have hEqF : bdry[idx.val]'idx.isLt =
                W_lat[idx.val - (tris_bot.length + tris_top.length)]'hhi := by
              simp only [hBdryEq]
              rw [List.getElem_append_right (by omega)]
              congr 1
              rw [hLenBT]
            obtain ⟨_, _, _, _, m, hmlt, hf1, hf2, hf3⟩ := hW_meta _ (List.getElem_mem hhi)
            refine ⟨hlo, hhi, m, hmlt, hEqF, ?_⟩
            rw [hEqF]
            exact ⟨hf1, hf2, hf3⟩

      intro i j hij
      rw [Set.disjoint_left]
      intro x hxi hxj
      let iB : Fin bdry.length := ⟨i.val, by rw [← hCellsLen]; exact i.isLt⟩
      let jB : Fin bdry.length := ⟨j.val, by rw [← hCellsLen]; exact j.isLt⟩
      obtain ⟨F_i, hFiDef⟩ : ∃ F, F = bdry[iB.val]'iB.isLt := ⟨_, rfl⟩
      obtain ⟨F_j, hFjDef⟩ : ∃ F, F = bdry[jB.val]'jB.isLt := ⟨_, rfl⟩
      have hCell_i : (bdry.map (fun F => tetCell (q_star, F.1, F.2.1, F.2.2)))[i] =
          tetCell (q_star, F_i.1, F_i.2.1, F_i.2.2) := by
        rw [hFiDef]; exact List.getElem_map _
      have hCell_j : (bdry.map (fun F => tetCell (q_star, F.1, F.2.1, F.2.2)))[j] =
          tetCell (q_star, F_j.1, F_j.2.1, F_j.2.2) := by
        rw [hFjDef]; exact List.getElem_map _
      rw [hCell_i] at hxi
      rw [hCell_j] at hxj
      obtain ⟨hDet_i, hAi, hBi, hCi, _⟩ := hBdryMeta F_i (hFiDef ▸ List.getElem_mem iB.isLt)
      obtain ⟨hDet_j, hAj, hBj, hCj, _⟩ := hBdryMeta F_j (hFjDef ▸ List.getElem_mem jB.isLt)
      let T_i : Tet3 := (q_star, F_i.1, F_i.2.1, F_i.2.2)
      let T_j : Tet3 := (q_star, F_j.1, F_j.2.1, F_j.2.2)
      obtain ⟨_, hInt_i, _, _, hExp_i⟩ := hTetBary T_i T_i hDet_i
      obtain ⟨_, hInt_j, _, _, hExp_j⟩ := hTetBary T_j T_j hDet_j
      obtain ⟨hb0_i, hb1_i, hb2_i, hb3_i⟩ := (hInt_i x).mp hxi
      obtain ⟨hb0_j, hb1_j, hb2_j, hb3_j⟩ := (hInt_j x).mp hxj
      
      have hIdx_i := hIdxClass iB
      dsimp only at hIdx_i
      rw [← hFiDef] at hIdx_i
      have hIdx_j := hIdxClass jB
      dsimp only at hIdx_j
      rw [← hFjDef] at hIdx_j
      have hex_mi : ∃ m_i : Fin 6,
          ((iB.val < tris_bot.length ∧ m_i = ⟨5, by decide⟩) ∨
           (tris_bot.length ≤ iB.val ∧ iB.val - tris_bot.length < tris_top.length ∧ m_i = ⟨4, by decide⟩) ∨
           (tris_bot.length + tris_top.length ≤ iB.val ∧
             iB.val - (tris_bot.length + tris_top.length) < W_lat.length ∧ m_i.val < 4)) ∧
          rotBoxOnFace c_k d_k ρ_d ρ_n z_a z_b m_i F_i.1 ∧
          rotBoxOnFace c_k d_k ρ_d ρ_n z_a z_b m_i F_i.2.1 ∧
          rotBoxOnFace c_k d_k ρ_d ρ_n z_a z_b m_i F_i.2.2 := by
        rcases hIdx_i with ⟨h1, _, hf1, hf2, hf3⟩ | ⟨h1, h2, _, hf1, hf2, hf3⟩ |
            ⟨h1, h2, m, hmlt, _, hf1, hf2, hf3⟩
        · exact ⟨⟨5, by decide⟩, Or.inl ⟨h1, rfl⟩, hf1, hf2, hf3⟩
        · exact ⟨⟨4, by decide⟩, Or.inr (Or.inl ⟨h1, h2, rfl⟩), hf1, hf2, hf3⟩
        · exact ⟨m, Or.inr (Or.inr ⟨h1, h2, hmlt⟩), hf1, hf2, hf3⟩
      have hex_mj : ∃ m_j : Fin 6,
          ((jB.val < tris_bot.length ∧ m_j = ⟨5, by decide⟩) ∨
           (tris_bot.length ≤ jB.val ∧ jB.val - tris_bot.length < tris_top.length ∧ m_j = ⟨4, by decide⟩) ∨
           (tris_bot.length + tris_top.length ≤ jB.val ∧
             jB.val - (tris_bot.length + tris_top.length) < W_lat.length ∧ m_j.val < 4)) ∧
          rotBoxOnFace c_k d_k ρ_d ρ_n z_a z_b m_j F_j.1 ∧
          rotBoxOnFace c_k d_k ρ_d ρ_n z_a z_b m_j F_j.2.1 ∧
          rotBoxOnFace c_k d_k ρ_d ρ_n z_a z_b m_j F_j.2.2 := by
        rcases hIdx_j with ⟨h1, _, hf1, hf2, hf3⟩ | ⟨h1, h2, _, hf1, hf2, hf3⟩ |
            ⟨h1, h2, m, hmlt, _, hf1, hf2, hf3⟩
        · exact ⟨⟨5, by decide⟩, Or.inl ⟨h1, rfl⟩, hf1, hf2, hf3⟩
        · exact ⟨⟨4, by decide⟩, Or.inr (Or.inl ⟨h1, h2, rfl⟩), hf1, hf2, hf3⟩
        · exact ⟨m, Or.inr (Or.inr ⟨h1, h2, hmlt⟩), hf1, hf2, hf3⟩
      rcases hex_mi with ⟨m_i, hCls_i, hmi1, hmi2, hmi3⟩
      rcases hex_mj with ⟨m_j, hCls_j, hmj1, hmj2, hmj3⟩

      let b₁ := tetBary1 T_i x; let b₂ := tetBary2 T_i x; let b₃ := tetBary3 T_i x
      let b₁' := tetBary1 T_j x; let b₂' := tetBary2 T_j x; let b₃' := tetBary3 T_j x
      have hdiff_i : x - q_star =
          b₁ • (F_i.1 - q_star) + b₂ • (F_i.2.1 - q_star) + b₃ • (F_i.2.2 - q_star) := by
        have hx_eq := hExp_i x
        dsimp only [T_i, tetBary0] at hx_eq
        conv_lhs => rw [hx_eq]
        ext k; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hdiff_j : x - q_star =
          b₁' • (F_j.1 - q_star) + b₂' • (F_j.2.1 - q_star) + b₃' • (F_j.2.2 - q_star) := by
        have hx_eq := hExp_j x
        dsimp only [T_j, tetBary0] at hx_eq
        conv_lhs => rw [hx_eq]
        ext k; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      let r := rotBoxGauge c_k d_k ρ_d ρ_n z_a z_b q_star (x - q_star)
      have hr_i : r = b₁ + b₂ + b₃ := by
        dsimp only [r]; rw [hdiff_i]
        exact hSingleFace m_i F_i.1 F_i.2.1 F_i.2.2 b₁ b₂ b₃ hAi hBi hCi hmi1 hmi2 hmi3
          (le_of_lt hb1_i) (le_of_lt hb2_i) (le_of_lt hb3_i)
      have hr_j : r = b₁' + b₂' + b₃' := by
        dsimp only [r]; rw [hdiff_j]
        exact hSingleFace m_j F_j.1 F_j.2.1 F_j.2.2 b₁' b₂' b₃' hAj hBj hCj hmj1 hmj2 hmj3
          (le_of_lt hb1_j) (le_of_lt hb2_j) (le_of_lt hb3_j)
      have hr_pos : 0 < r := by rw [hr_i]; linarith only [hb1_i, hb2_i, hb3_i]
      have hr_ne : r ≠ 0 := ne_of_gt hr_pos
      let α₁ := b₁ / r; let α₂ := b₂ / r; let α₃ := b₃ / r
      let β₁ := b₁' / r; let β₂ := b₂' / r; let β₃ := b₃' / r
      have hα₁ : 0 < α₁ := div_pos hb1_i hr_pos
      have hα₂ : 0 < α₂ := div_pos hb2_i hr_pos
      have hα₃ : 0 < α₃ := div_pos hb3_i hr_pos
      have hβ₁ : 0 < β₁ := div_pos hb1_j hr_pos
      have hβ₂ : 0 < β₂ := div_pos hb2_j hr_pos
      have hβ₃ : 0 < β₃ := div_pos hb3_j hr_pos
      have hsumα : α₁ + α₂ + α₃ = 1 := by
        dsimp only [α₁, α₂, α₃]; rw [← add_div, ← add_div, ← hr_i, div_self hr_ne]
      have hsumβ : β₁ + β₂ + β₃ = 1 := by
        dsimp only [β₁, β₂, β₃]; rw [← add_div, ← add_div, ← hr_j, div_self hr_ne]
      let b := q_star + r⁻¹ • (x - q_star)
      have hb_i : b = α₁ • F_i.1 + α₂ • F_i.2.1 + α₃ • F_i.2.2 := by
        dsimp only [b, α₁, α₂, α₃]
        rw [hdiff_i]
        have h1 : 1 - (b₁ + b₂ + b₃) / r = 0 := by rw [← hr_i, div_self hr_ne, sub_self]
        ext k
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        calc q_star k + r⁻¹ * (b₁ * (F_i.1 k - q_star k) +
              b₂ * (F_i.2.1 k - q_star k) + b₃ * (F_i.2.2 k - q_star k))
            = (1 - (b₁ + b₂ + b₃) / r) * q_star k +
              (b₁ / r) * F_i.1 k + (b₂ / r) * F_i.2.1 k + (b₃ / r) * F_i.2.2 k := by ring
          _ = (b₁ / r) * F_i.1 k + (b₂ / r) * F_i.2.1 k + (b₃ / r) * F_i.2.2 k := by rw [h1]; ring
      have hb_j : b = β₁ • F_j.1 + β₂ • F_j.2.1 + β₃ • F_j.2.2 := by
        dsimp only [b, β₁, β₂, β₃]
        rw [hdiff_j]
        have h1 : 1 - (b₁' + b₂' + b₃') / r = 0 := by rw [← hr_j, div_self hr_ne, sub_self]
        ext k
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        calc q_star k + r⁻¹ * (b₁' * (F_j.1 k - q_star k) +
              b₂' * (F_j.2.1 k - q_star k) + b₃' * (F_j.2.2 k - q_star k))
            = (1 - (b₁' + b₂' + b₃') / r) * q_star k +
              (b₁' / r) * F_j.1 k + (b₂' / r) * F_j.2.1 k + (b₃' / r) * F_j.2.2 k := by ring
          _ = (b₁' / r) * F_j.1 k + (b₂' / r) * F_j.2.1 k + (b₃' / r) * F_j.2.2 k := by rw [h1]; ring

      by_cases hm_eq : m_i = m_j
      · 
        have hij_val : iB.val ≠ jB.val := fun hv => hij (Fin.ext hv)
        rcases hCls_i with ⟨hi_bot, hmi_eq⟩ | ⟨hi_lo, hi_hi, hmi_eq⟩ | ⟨hi_lo, hi_hi, hmi_lt⟩
        · have hj_bot : jB.val < tris_bot.length := by
            rcases hCls_j with ⟨hj_bot, _⟩ | ⟨_, _, hmj_eq⟩ | ⟨_, _, hmj_lt⟩
            · exact hj_bot
            · rw [hmi_eq, hmj_eq] at hm_eq; exact absurd (Fin.mk.inj hm_eq) (by decide)
            · rw [← hm_eq, hmi_eq] at hmj_lt; exact absurd hmj_lt (by decide)
          have hFi_eq : F_i = (let t := tris_bot[iB.val]'hi_bot;
              (liftPt2D z_a t.1, liftPt2D z_a t.2.2, liftPt2D z_a t.2.1)) := by
            rcases hIdx_i with ⟨_, hEq, _⟩ | ⟨hlo, _⟩ | ⟨hlo, _⟩
            · exact hEq
            · omega
            · omega
          have hFj_eq : F_j = (let t := tris_bot[jB.val]'hj_bot;
              (liftPt2D z_a t.1, liftPt2D z_a t.2.2, liftPt2D z_a t.2.1)) := by
            rcases hIdx_j with ⟨_, hEq, _⟩ | ⟨hlo, _⟩ | ⟨hlo, _⟩
            · exact hEq
            · omega
            · omega
          let t₁ := tris_bot[iB.val]'hi_bot
          let t₂ := tris_bot[jB.val]'hj_bot
          have hInt1 : α₁ • t₁.1 + α₃ • t₁.2.1 + α₂ • t₁.2.2 ∈ triInt2D t₁ :=
            hTriIntOfPos t₁ α₁ α₃ α₂ (hBot_det t₁ (List.getElem_mem hi_bot))
              hα₁ hα₃ hα₂ (by linarith only [hsumα])
          have hInt2 : β₁ • t₂.1 + β₃ • t₂.2.1 + β₂ • t₂.2.2 ∈ triInt2D t₂ :=
            hTriIntOfPos t₂ β₁ β₃ β₂ (hBot_det t₂ (List.getElem_mem hj_bot))
              hβ₁ hβ₃ hβ₂ (by linarith only [hsumβ])
          have hxy1 : (b 0, b 1) = α₁ • t₁.1 + α₃ • t₁.2.1 + α₂ • t₁.2.2 := by
            rw [hb_i, hFi_eq]; dsimp only [t₁]; rw [hLiftComb, hLiftPair]
            ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
          have hxy2 : (b 0, b 1) = β₁ • t₂.1 + β₃ • t₂.2.1 + β₂ • t₂.2.2 := by
            rw [hb_j, hFj_eq]; dsimp only [t₂]; rw [hLiftComb, hLiftPair]
            ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
          rw [← hxy1] at hInt1
          rw [← hxy2] at hInt2
          have hDisj2D : Disjoint (triInt2D t₁) (triInt2D t₂) := by
            rcases lt_or_gt_of_ne hij_val with hlt | hgt
            · exact (List.pairwise_iff_getElem.mp hBot_pw) iB.val jB.val hi_bot hj_bot hlt
            · exact ((List.pairwise_iff_getElem.mp hBot_pw) jB.val iB.val hj_bot hi_bot hgt).symm
          exact Set.disjoint_left.mp hDisj2D hInt1 hInt2
        · have hj_top : tris_bot.length ≤ jB.val ∧ jB.val - tris_bot.length < tris_top.length := by
            rcases hCls_j with ⟨_, hmj_eq⟩ | ⟨hj_lo, hj_hi, _⟩ | ⟨_, _, hmj_lt⟩
            · rw [hmi_eq, hmj_eq] at hm_eq; exact absurd (Fin.mk.inj hm_eq) (by decide)
            · exact ⟨hj_lo, hj_hi⟩
            · rw [← hm_eq, hmi_eq] at hmj_lt; exact absurd hmj_lt (by decide)
          have hhi_i : iB.val - tris_bot.length < tris_top.length := hi_hi
          have hhi_j : jB.val - tris_bot.length < tris_top.length := hj_top.2
          have hFi_eq : F_i = (let t := tris_top[iB.val - tris_bot.length]'hhi_i;
              (liftPt2D z_b t.1, liftPt2D z_b t.2.1, liftPt2D z_b t.2.2)) := by
            rcases hIdx_i with ⟨hlt, _⟩ | ⟨_, _, hEq, _⟩ | ⟨hlo, _⟩
            · omega
            · exact hEq
            · omega
          have hFj_eq : F_j = (let t := tris_top[jB.val - tris_bot.length]'hhi_j;
              (liftPt2D z_b t.1, liftPt2D z_b t.2.1, liftPt2D z_b t.2.2)) := by
            rcases hIdx_j with ⟨hlt, _⟩ | ⟨_, _, hEq, _⟩ | ⟨hlo, _⟩
            · omega
            · exact hEq
            · omega
          let t₁ := tris_top[iB.val - tris_bot.length]'hhi_i
          let t₂ := tris_top[jB.val - tris_bot.length]'hhi_j
          have hInt1 : α₁ • t₁.1 + α₂ • t₁.2.1 + α₃ • t₁.2.2 ∈ triInt2D t₁ :=
            hTriIntOfPos t₁ α₁ α₂ α₃ (hTop_det t₁ (List.getElem_mem hhi_i))
              hα₁ hα₂ hα₃ hsumα
          have hInt2 : β₁ • t₂.1 + β₂ • t₂.2.1 + β₃ • t₂.2.2 ∈ triInt2D t₂ :=
            hTriIntOfPos t₂ β₁ β₂ β₃ (hTop_det t₂ (List.getElem_mem hhi_j))
              hβ₁ hβ₂ hβ₃ hsumβ
          have hxy1 : (b 0, b 1) = α₁ • t₁.1 + α₂ • t₁.2.1 + α₃ • t₁.2.2 := by
            rw [hb_i, hFi_eq]; dsimp only [t₁]; rw [hLiftComb, hLiftPair]
          have hxy2 : (b 0, b 1) = β₁ • t₂.1 + β₂ • t₂.2.1 + β₃ • t₂.2.2 := by
            rw [hb_j, hFj_eq]; dsimp only [t₂]; rw [hLiftComb, hLiftPair]
          rw [← hxy1] at hInt1
          rw [← hxy2] at hInt2
          have hne_sub : iB.val - tris_bot.length ≠ jB.val - tris_bot.length := by omega
          have hDisj2D : Disjoint (triInt2D t₁) (triInt2D t₂) := by
            rcases lt_or_gt_of_ne hne_sub with hlt | hgt
            · exact (List.pairwise_iff_getElem.mp hTop_pw) _ _ hhi_i hhi_j hlt
            · exact ((List.pairwise_iff_getElem.mp hTop_pw) _ _ hhi_j hhi_i hgt).symm
          exact Set.disjoint_left.mp hDisj2D hInt1 hInt2
        · have hj_wall : tris_bot.length + tris_top.length ≤ jB.val ∧
              jB.val - (tris_bot.length + tris_top.length) < W_lat.length := by
            rcases hCls_j with ⟨_, hmj_eq⟩ | ⟨_, _, hmj_eq⟩ | ⟨hj_lo, hj_hi, _⟩
            · rw [hm_eq, hmj_eq] at hmi_lt; exact absurd hmi_lt (by decide)
            · rw [hm_eq, hmj_eq] at hmi_lt; exact absurd hmi_lt (by decide)
            · exact ⟨hj_lo, hj_hi⟩
          have hhi_i : iB.val - (tris_bot.length + tris_top.length) < W_lat.length := hi_hi
          have hhi_j : jB.val - (tris_bot.length + tris_top.length) < W_lat.length := hj_wall.2
          have hFi_eq : F_i = W_lat[iB.val - (tris_bot.length + tris_top.length)]'hhi_i := by
            rcases hIdx_i with ⟨hlt, _⟩ | ⟨_, hlt, _⟩ | ⟨_, _, _, _, hEq, _⟩
            · omega
            · omega
            · exact hEq
          have hFj_eq : F_j = W_lat[jB.val - (tris_bot.length + tris_top.length)]'hhi_j := by
            rcases hIdx_j with ⟨hlt, _⟩ | ⟨_, hlt, _⟩ | ⟨_, _, _, _, hEq, _⟩
            · omega
            · omega
            · exact hEq
          let wi : Fin W_lat.length := ⟨iB.val - (tris_bot.length + tris_top.length), hhi_i⟩
          let wj : Fin W_lat.length := ⟨jB.val - (tris_bot.length + tris_top.length), hhi_j⟩
          have hw_ne : wi ≠ wj := by
            intro hweq
            have hv := Fin.mk.inj hweq
            omega
          have hCombEq : α₁ • (W_lat[wi.val]'wi.isLt).1 + α₂ • (W_lat[wi.val]'wi.isLt).2.1 +
                α₃ • (W_lat[wi.val]'wi.isLt).2.2 =
              β₁ • (W_lat[wj.val]'wj.isLt).1 + β₂ • (W_lat[wj.val]'wj.isLt).2.1 +
                β₃ • (W_lat[wj.val]'wj.isLt).2.2 := by
            dsimp only [wi, wj]
            rw [← hFi_eq, ← hFj_eq, ← hb_i, ← hb_j]
          exact hW_disj wi wj hw_ne α₁ α₂ α₃ β₁ β₂ β₃ hα₁ hα₂ hα₃ hsumα hβ₁ hβ₂ hβ₃ hsumβ hCombEq
      · 
        have hbd_j : b - q_star =
            β₁ • (F_j.1 - q_star) + β₂ • (F_j.2.1 - q_star) + β₃ • (F_j.2.2 - q_star) := by
          rw [hb_j, show β₁ = 1 - β₂ - β₃ by linarith only [hsumβ]]
          ext k; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        have hbd_i : b - q_star =
            α₁ • (F_i.1 - q_star) + α₂ • (F_i.2.1 - q_star) + α₃ • (F_i.2.2 - q_star) := by
          rw [hb_i, show α₁ = 1 - α₂ - α₃ by linarith only [hsumα]]
          ext k; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        have hfb_mj : rotBoxFaceVal c_k d_k ρ_d ρ_n z_a z_b q_star m_j (b - q_star) = 1 := by
          rw [hbd_j, hFaceValLin3,
              (hOnFace m_j F_j.1).mp hmj1,
              (hOnFace m_j F_j.2.1).mp hmj2,
              (hOnFace m_j F_j.2.2).mp hmj3]
          linarith only [hsumβ]
        have hfi_sum : α₁ * rotBoxFaceVal c_k d_k ρ_d ρ_n z_a z_b q_star m_j (F_i.1 - q_star) +
            α₂ * rotBoxFaceVal c_k d_k ρ_d ρ_n z_a z_b q_star m_j (F_i.2.1 - q_star) +
            α₃ * rotBoxFaceVal c_k d_k ρ_d ρ_n z_a z_b q_star m_j (F_i.2.2 - q_star) = 1 := by
          rw [← hFaceValLin3, ← hbd_i, hfb_mj]
        have hleA := (hGaugeLeIff q_star (F_i.1 - q_star) 1).mp ((hInBox F_i.1).mp hAi) m_j
        have hleB := (hGaugeLeIff q_star (F_i.2.1 - q_star) 1).mp ((hInBox F_i.2.1).mp hBi) m_j
        have hleC := (hGaugeLeIff q_star (F_i.2.2 - q_star) 1).mp ((hInBox F_i.2.2).mp hCi) m_j
        have heqA : rotBoxFaceVal c_k d_k ρ_d ρ_n z_a z_b q_star m_j (F_i.1 - q_star) = 1 := by
          nlinarith only [hα₁, hα₂, hα₃, hsumα, hfi_sum, hleA, hleB, hleC]
        have heqB : rotBoxFaceVal c_k d_k ρ_d ρ_n z_a z_b q_star m_j (F_i.2.1 - q_star) = 1 := by
          nlinarith only [hα₁, hα₂, hα₃, hsumα, hfi_sum, hleA, hleB, hleC]
        have heqC : rotBoxFaceVal c_k d_k ρ_d ρ_n z_a z_b q_star m_j (F_i.2.2 - q_star) = 1 := by
          nlinarith only [hα₁, hα₂, hα₃, hsumα, hfi_sum, hleA, hleB, hleC]
        exact hNoTwoFaces q_star F_i.1 F_i.2.1 F_i.2.2 m_i m_j hm_eq hDet_i hmi1 hmi2 hmi3
          ((hOnFace m_j F_i.1).mpr heqA)
          ((hOnFace m_j F_i.2.1).mpr heqB)
          ((hOnFace m_j F_i.2.2).mpr heqC)
    · 
      ext x
      simp only [Set.mem_ofPred_eq, List.mem_map]
      constructor
      · intro hx
        by_cases hxq : x = q_star
        · rw [hxq]
          have hpos := List.length_pos_of_ne_nil hBdry_ne
          let F₀ := bdry[0]'hpos
          have hF₀_mem : F₀ ∈ bdry := List.getElem_mem hpos
          have hDet₀ := (hBdryMeta F₀ hF₀_mem).1
          let T₀ : Tet3 := (q_star, F₀.1, F₀.2.1, F₀.2.2)
          obtain ⟨hMem₀, _, _, hComb₀, _⟩ := hTetBary T₀ T₀ hDet₀
          obtain ⟨hb0, hb1, hb2, hb3, _⟩ := hComb₀ 1 0 0 0 (by ring)
          have hq_comb : (1 : ℝ) • T₀.1 + (0 : ℝ) • T₀.2.1 + (0 : ℝ) • T₀.2.2.1 +
              (0 : ℝ) • T₀.2.2.2 = q_star := by
            dsimp only [T₀]; simp only [one_smul, zero_smul, add_zero]
          rw [hq_comb] at hb0 hb1 hb2 hb3
          refine ⟨tetCell T₀, ⟨F₀, hF₀_mem, rfl⟩, (hMem₀ q_star).mpr ?_⟩
          rw [hb0, hb1, hb2, hb3]
          exact ⟨zero_le_one, le_rfl, le_rfl, le_rfl⟩
        · let r := rotBoxGauge c_k d_k ρ_d ρ_n z_a z_b q_star (x - q_star)
          have hr_le1 : r ≤ 1 := (hInBox x).mp hx
          have hr_pos : 0 < r := by
            rcases lt_or_eq_of_le (hG_nonneg (x - q_star)) with hpos | hr0
            · exact hpos
            · exfalso
              have hsub0 : x - q_star = 0 := hG_zero (x - q_star) (le_of_eq hr0.symm)
              exact hxq (sub_eq_zero.mp hsub0)
          have hr_ne : r ≠ 0 := ne_of_gt hr_pos
          let b := q_star + r⁻¹ • (x - q_star)
          have hb_sub : b - q_star = r⁻¹ • (x - q_star) := add_sub_cancel_left _ _
          have hrb_eq1 : rotBoxGauge c_k d_k ρ_d ρ_n z_a z_b q_star (b - q_star) = 1 := by
            rw [hb_sub, hGaugeSmul q_star (x - q_star) r⁻¹ (by positivity)]
            exact inv_mul_cancel₀ hr_ne
          have hb_in_box : b ∈ B_box := (hInBox b).mpr (le_of_eq hrb_eq1)
          have hb_bdry : (b 0, b 1) ∈ B_k \ B_k_open ∨ b 2 = z_a ∨ b 2 = z_b :=
            (hBdryG b hb_in_box).mpr hrb_eq1
          have hex_F : ∃ F ∈ bdry, ∃ α β γ : ℝ,
              0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
              b = α • F.1 + β • F.2.1 + γ • F.2.2 := by
            rcases hb_bdry with hlat | hza | hzb
            · obtain ⟨F, hF, α, β, γ, hα, hβ, hγ, hsum, hb_eq⟩ :=
                hW_cov b hlat hb_in_box.2.1 hb_in_box.2.2
              refine ⟨F, ?_, α, β, γ, hα, hβ, hγ, hsum, hb_eq⟩
              rw [hBdryEq]
              exact List.mem_append_right _ hF
            · have hxy_Bk : (b 0, b 1) ∈ ⋃ t ∈ tris_bot, triHull2D t := by
                rw [hBot_cov]; exact hb_in_box.1
              rcases Set.mem_iUnion₂.mp hxy_Bk with ⟨t, ht, hmem_t⟩
              obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hxy_eq⟩ := hTriHullBary t (b 0, b 1) hmem_t
              let F := (liftPt2D z_a t.1, liftPt2D z_a t.2.2, liftPt2D z_a t.2.1)
              have hF_mem : F ∈ bdry := by
                rw [hBdryEq, hBotListDef]
                exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩))
              refine ⟨F, hF_mem, α, γ, β, hα, hγ, hβ, by linarith only [hsum], ?_⟩
              dsimp only [F]
              rw [hLiftComb]
              have hz_comb : α * z_a + γ * z_a + β * z_a = z_a := by linear_combination z_a * hsum
              have hxy_swap : α • t.1 + γ • t.2.2 + β • t.2.1 = (b 0, b 1) := by
                rw [hxy_eq]
                ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
              rw [hz_comb, hxy_swap, hLiftEta b z_a hza]
            · have hxy_Bk : (b 0, b 1) ∈ ⋃ t ∈ tris_top, triHull2D t := by
                rw [hTop_cov]; exact hb_in_box.1
              rcases Set.mem_iUnion₂.mp hxy_Bk with ⟨t, ht, hmem_t⟩
              obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hxy_eq⟩ := hTriHullBary t (b 0, b 1) hmem_t
              let F := (liftPt2D z_b t.1, liftPt2D z_b t.2.1, liftPt2D z_b t.2.2)
              have hF_mem : F ∈ bdry := by
                rw [hBdryEq, hTopListDef]
                exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨t, ht, rfl⟩))
              refine ⟨F, hF_mem, α, β, γ, hα, hβ, hγ, hsum, ?_⟩
              dsimp only [F]
              rw [hLiftComb]
              have hz_comb : α * z_b + β * z_b + γ * z_b = z_b := by linear_combination z_b * hsum
              rw [hz_comb, ← hxy_eq, hLiftEta b z_b hzb]
          rcases hex_F with ⟨F, hF_mem, α, β, γ, hα, hβ, hγ, hsum, hb_eq⟩
          have hDet := (hBdryMeta F hF_mem).1
          let T : Tet3 := (q_star, F.1, F.2.1, F.2.2)
          obtain ⟨hMem, _, _, hComb, _⟩ := hTetBary T T hDet
          have hx_comb : (1 - r) • T.1 + (r * α) • T.2.1 + (r * β) • T.2.2.1 +
              (r * γ) • T.2.2.2 = x := by
            have hxb : (1 - r) • q_star + r • b = x := by
              dsimp only [b]
              ext k
              simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
              field_simp [hr_ne]
              ring
            dsimp only [T]
            rw [← hxb, hb_eq]
            ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          obtain ⟨hb0, hb1, hb2, hb3, _⟩ :=
            hComb (1 - r) (r * α) (r * β) (r * γ) (by linear_combination r * hsum)
          rw [hx_comb] at hb0 hb1 hb2 hb3
          refine ⟨tetCell T, ⟨F, hF_mem, rfl⟩, (hMem x).mpr ?_⟩
          rw [hb0, hb1, hb2, hb3]
          exact ⟨by linarith only [hr_le1], by positivity, by positivity, by positivity⟩
      · rintro ⟨_, ⟨F, hF_mem, rfl⟩, hx_cell⟩
        obtain ⟨hDet, hA, hB, hC, _⟩ := hBdryMeta F hF_mem
        let T : Tet3 := (q_star, F.1, F.2.1, F.2.2)
        obtain ⟨hMem, _, _, _, hExp⟩ := hTetBary T T hDet
        obtain ⟨hb0, hb1, hb2, hb3⟩ := (hMem x).mp hx_cell
        let b₀ := tetBary0 T x; let b₁ := tetBary1 T x
        let b₂ := tetBary2 T x; let b₃ := tetBary3 T x
        have hsum : b₀ + b₁ + b₂ + b₃ = 1 := by dsimp only [b₀, b₁, b₂, b₃, tetBary0]; ring
        have hx_eq : x = b₀ • q_star + b₁ • F.1 + b₂ • F.2.1 + b₃ • F.2.2 := hExp x
        rw [hx_eq]
        
        have hdiff : (b₀ • q_star + b₁ • F.1 + b₂ • F.2.1 + b₃ • F.2.2) - q_star =
            b₁ • (F.1 - q_star) + b₂ • (F.2.1 - q_star) + b₃ • (F.2.2 - q_star) := by
          rw [show b₀ = 1 - b₁ - b₂ - b₃ by linarith only [hsum]]
          ext k; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [hInBox, hdiff, hGaugeLeIff]
        intro j
        rw [hFaceValLin3]
        have hjA := (hGaugeLeIff q_star (F.1 - q_star) 1).mp ((hInBox F.1).mp hA) j
        have hjB := (hGaugeLeIff q_star (F.2.1 - q_star) 1).mp ((hInBox F.2.1).mp hB) j
        have hjC := (hGaugeLeIff q_star (F.2.2 - q_star) 1).mp ((hInBox F.2.2).mp hC) j
        nlinarith only [hb0, hb1, hb2, hb3, hsum, hjA, hjB, hjC]

  
  obtain ⟨hBot_dom_ne, hBot_len, hBot_dom_det, hBot_tgt_det,
      hBot_dom_pw, hBot_tgt_pw, hBot_dom_cov, hBot_tgt_cov,
      _, _, _, _, hBot_aff⟩ := hPaired_bot
  obtain ⟨_, hTop_len, hTop_dom_det, hTop_tgt_det,
      hTop_dom_pw, hTop_tgt_pw, hTop_dom_cov, hTop_tgt_cov,
      _, _, _, _, hTop_aff⟩ := hPaired_top
  have hBot_tgt_ne : tgt_bot ≠ [] := by
    intro hnil
    have hpos := List.length_pos_of_ne_nil hBot_dom_ne
    rw [hBot_len, hnil] at hpos
    exact Nat.lt_irrefl 0 hpos

  obtain ⟨domBdry, hDomBdryDef⟩ : ∃ x, x =
    rotBoxSingleBdryTris c_k d_k ρ_d ρ_n z_a z_b aL_lo aR_lo aL_b aR_b dom_bot dom_top := ⟨_, rfl⟩
  obtain ⟨tgtBdry, hTgtBdryDef⟩ : ∃ x, x =
    rotBoxSingleBdryTris c_k d_k ρ_d ρ_n z_a z_b aL_lo aR_lo aL_lo aR_lo tgt_bot tgt_top := ⟨_, rfl⟩
  obtain ⟨wallD, hWallDDef⟩ : ∃ x, x =
    rotBoxWallTris12 c_k d_k ρ_d ρ_n z_a z_b aL_lo aR_lo aL_b aR_b := ⟨_, rfl⟩
  obtain ⟨wallT, hWallTDef⟩ : ∃ x, x =
    rotBoxWallTris12 c_k d_k ρ_d ρ_n z_a z_b aL_lo aR_lo aL_lo aR_lo := ⟨_, rfl⟩

  obtain ⟨hDom_ne, hDom_meta, hDom_part⟩ :=
    hSingleConePart q_dom aL_b aR_b dom_bot dom_top domBdry hq_dom haL_b haR_b
      hBot_dom_ne hBot_dom_det hBot_dom_pw hBot_dom_cov hTop_dom_det hTop_dom_pw hTop_dom_cov
      hDomBdryDef
  obtain ⟨hTgt_ne, hTgt_meta, hTgt_part⟩ :=
    hSingleConePart q_tgt aL_lo aR_lo tgt_bot tgt_top tgtBdry hq_tgt haL_lo haR_lo
      hBot_tgt_ne hBot_tgt_det hBot_tgt_pw hBot_tgt_cov hTop_tgt_det hTop_tgt_pw hTop_tgt_cov
      hTgtBdryDef

  obtain ⟨hW_dom_len, hW_dom_meta, _, _⟩ :=
    hWallProps q_dom aL_b aR_b wallD hq_dom haL_b haR_b hWallDDef
  obtain ⟨hW_tgt_len, hW_tgt_meta, _, _⟩ :=
    hWallProps q_tgt aL_lo aR_lo wallT hq_tgt haL_lo haR_lo hWallTDef

  have hBdryLenEq : domBdry.length = tgtBdry.length := by
    rw [hDomBdryDef, hTgtBdryDef]
    dsimp only [rotBoxSingleBdryTris]
    simp only [List.length_append, List.length_map, ← hWallDDef, ← hWallTDef]
    rw [hBot_len, hTop_len, hW_dom_len, hW_tgt_len]

  obtain ⟨L_box, hLboxDef⟩ : ∃ x : List (Tet3 × Tet3), x =
    (domBdry.zip tgtBdry).map (fun pair =>
      ((q_dom, pair.1.1, pair.1.2.1, pair.1.2.2),
       (q_tgt, pair.2.1, pair.2.2.1, pair.2.2.2))) := ⟨_, rfl⟩

  let g_dom : R3 → R3 := fun b =>
    if b 2 = z_a then liftPt2D z_a (φ_bot (b 0, b 1))
    else if b 2 = z_b then liftPt2D z_b (φ_top (b 0, b 1))
    else W b

  let g_tgt : R3 → R3 := fun b =>
    if b 2 = z_a then liftPt2D z_a (φ_bot_inv (b 0, b 1))
    else if b 2 = z_b then liftPt2D z_b (φ_top_inv (b 0, b 1))
    else W_inv b

  obtain ⟨Φ_box, hPhiDef⟩ : ∃ f : R3 → R3,
    f = rotBoxConeMap c_k d_k ρ_d ρ_n z_a z_b q_dom q_tgt g_dom := ⟨_, rfl⟩
  obtain ⟨Φ_box_inv, hPhiInvDef⟩ : ∃ f : R3 → R3,
    f = rotBoxConeMap c_k d_k ρ_d ρ_n z_a z_b q_tgt q_dom g_tgt := ⟨_, rfl⟩

  have hG_bot : ∀ p : ℝ × ℝ,
      g_dom (liftPt2D z_a p) = liftPt2D z_a (φ_bot p) ∧
      g_tgt (liftPt2D z_a p) = liftPt2D z_a (φ_bot_inv p) := by
    intro p
    dsimp only [g_dom, g_tgt]
    simp only [hLift2, ↓reduceIte, hLiftPair]
    exact ⟨trivial, trivial⟩

  have hG_top : ∀ p : ℝ × ℝ,
      g_dom (liftPt2D z_b p) = liftPt2D z_b (φ_top p) ∧
      g_tgt (liftPt2D z_b p) = liftPt2D z_b (φ_top_inv p) := by
    intro p
    have hne : z_b ≠ z_a := ne_of_gt hz_ab
    dsimp only [g_dom, g_tgt]
    simp only [hLift2, hne, ↓reduceIte, hLiftPair]
    exact ⟨trivial, trivial⟩

  have hG_lat : ∀ x : R3, (x 0, x 1) ∈ B_k \ B_k_open →
      g_dom x = W x ∧ g_tgt x = W_inv x := by
    intro x hx
    dsimp only [g_dom, g_tgt]
    by_cases hza : x 2 = z_a
    · simp only [hza, ↓reduceIte]
      obtain ⟨hW1, hW2, _, _⟩ := hSeam (x 0, x 1) hx
      rw [← hW1, ← hW2, hLiftEta x z_a hza]
      exact ⟨rfl, rfl⟩
    · simp only [hza, ↓reduceIte]
      by_cases hzb : x 2 = z_b
      · simp only [hzb, ↓reduceIte]
        obtain ⟨_, _, hW3, hW4⟩ := hSeam (x 0, x 1) hx
        rw [← hW3, ← hW4, hLiftEta x z_b hzb]
        exact ⟨rfl, rfl⟩
      · simp only [hzb, ↓reduceIte]
        exact ⟨trivial, trivial⟩

  have hLatFaceInDiff : ∀ (m : Fin 6) (A B C : R3) (α β γ : ℝ),
      m.val < 4 →
      A ∈ B_box → B ∈ B_box → C ∈ B_box →
      rotBoxOnFace c_k d_k ρ_d ρ_n z_a z_b m A →
      rotBoxOnFace c_k d_k ρ_d ρ_n z_a z_b m B →
      rotBoxOnFace c_k d_k ρ_d ρ_n z_a z_b m C →
      0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
      let x := α • A + β • B + γ • C
      (x 0, x 1) ∈ B_k \ B_k_open := by
    intro m A B C α β γ hmlt hA hB hC hmA hmB hmC hα hβ hγ hsum
    let x := α • A + β • B + γ • C
    obtain ⟨_, _, hInBoxD, hOnFaceD, _, _⟩ := hGaugeSuite q_dom hq_dom
    have hxdiff : x - q_dom = α • (A - q_dom) + β • (B - q_dom) + γ • (C - q_dom) := by
      dsimp only [x]
      rw [show α = 1 - β - γ by linarith only [hsum]]
      ext k; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hx_box : x ∈ B_box := by
      rw [hInBoxD, hxdiff, hGaugeLeIff]
      intro j
      rw [hFaceValLin3]
      have hjA := (hGaugeLeIff q_dom (A - q_dom) 1).mp ((hInBoxD A).mp hA) j
      have hjB := (hGaugeLeIff q_dom (B - q_dom) 1).mp ((hInBoxD B).mp hB) j
      have hjC := (hGaugeLeIff q_dom (C - q_dom) 1).mp ((hInBoxD C).mp hC) j
      nlinarith only [hα, hβ, hγ, hsum, hjA, hjB, hjC]
    have hmx : rotBoxOnFace c_k d_k ρ_d ρ_n z_a z_b m x := by
      rw [hOnFaceD, hxdiff, hFaceValLin3,
          (hOnFaceD m A).mp hmA, (hOnFaceD m B).mp hmB, (hOnFaceD m C).mp hmC]
      linarith only [hsum]
    refine ⟨hx_box.1, ?_⟩
    intro hopen
    rcases abs_lt.mp hopen.1 with ⟨hu1, hu2⟩
    rcases abs_lt.mp hopen.2 with ⟨hv1, hv2⟩
    dsimp only [n_k] at hv1 hv2
    rcases m with ⟨mv, hmv⟩
    interval_cases mv <;> simp only [rotBoxOnFace] at hmx <;>
      linarith only [hu1, hu2, hv1, hv2, hmx]

  have hPairAff : ∀ (i : Fin domBdry.length) (hi : i.val < tgtBdry.length),
      let F_d := domBdry[i.val]'i.isLt
      let F_t := tgtBdry[i.val]'hi
      ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
        g_dom (α • F_d.1 + β • F_d.2.1 + γ • F_d.2.2) =
          α • F_t.1 + β • F_t.2.1 + γ • F_t.2.2 ∧
        g_tgt (α • F_t.1 + β • F_t.2.1 + γ • F_t.2.2) =
          α • F_d.1 + β • F_d.2.1 + γ • F_d.2.2 := by
    intro i hi F_d F_t α β γ hα hβ hγ hsum
    have hDomSplit : domBdry =
        dom_bot.map (fun t => (liftPt2D z_a t.1, liftPt2D z_a t.2.2, liftPt2D z_a t.2.1)) ++
        dom_top.map (fun t => (liftPt2D z_b t.1, liftPt2D z_b t.2.1, liftPt2D z_b t.2.2)) ++
        wallD := by rw [hDomBdryDef, hWallDDef]; rfl
    have hTgtSplit : tgtBdry =
        tgt_bot.map (fun t => (liftPt2D z_a t.1, liftPt2D z_a t.2.2, liftPt2D z_a t.2.1)) ++
        tgt_top.map (fun t => (liftPt2D z_b t.1, liftPt2D z_b t.2.1, liftPt2D z_b t.2.2)) ++
        wallT := by rw [hTgtBdryDef, hWallTDef]; rfl
    by_cases h1 : i.val < dom_bot.length
    · have h1_t : i.val < tgt_bot.length := hBot_len ▸ h1
      have hFd : F_d = (let d := dom_bot[i.val]'h1;
          (liftPt2D z_a d.1, liftPt2D z_a d.2.2, liftPt2D z_a d.2.1)) := by
        dsimp only [F_d]; simp only [hDomSplit]
        rw [List.getElem_append_left (by rw [List.length_append, List.length_map]; omega),
            List.getElem_append_left (by rw [List.length_map]; exact h1), List.getElem_map]
      have hFt : F_t = (let u := tgt_bot[i.val]'h1_t;
          (liftPt2D z_a u.1, liftPt2D z_a u.2.2, liftPt2D z_a u.2.1)) := by
        dsimp only [F_t]; simp only [hTgtSplit]
        rw [List.getElem_append_left (by rw [List.length_append, List.length_map]; omega),
            List.getElem_append_left (by rw [List.length_map]; exact h1_t), List.getElem_map]
      obtain ⟨hφ, hφ_inv⟩ := hBot_aff ⟨i.val, h1⟩ h1_t α γ β hα hγ hβ (by linarith only [hsum])
      dsimp only at hφ hφ_inv
      have hz_eq : α * z_a + β * z_a + γ * z_a = z_a := by linear_combination z_a * hsum
      rw [hFd, hFt]
      dsimp only
      rw [hLiftComb, hLiftComb, hz_eq, (hG_bot _).1, (hG_bot _).2]
      have hswap_d : α • (dom_bot[i.val]'h1).1 + β • (dom_bot[i.val]'h1).2.2 +
          γ • (dom_bot[i.val]'h1).2.1 =
          α • (dom_bot[i.val]'h1).1 + γ • (dom_bot[i.val]'h1).2.1 +
          β • (dom_bot[i.val]'h1).2.2 := add_right_comm _ _ _
      have hswap_t : α • (tgt_bot[i.val]'h1_t).1 + β • (tgt_bot[i.val]'h1_t).2.2 +
          γ • (tgt_bot[i.val]'h1_t).2.1 =
          α • (tgt_bot[i.val]'h1_t).1 + γ • (tgt_bot[i.val]'h1_t).2.1 +
          β • (tgt_bot[i.val]'h1_t).2.2 := add_right_comm _ _ _
      rw [hswap_d, hswap_t, hφ, hφ_inv]
      exact ⟨rfl, rfl⟩
    · by_cases h2 : i.val < dom_bot.length + dom_top.length
      · have hsub_d : i.val - dom_bot.length < dom_top.length := by omega
        have hsub_t : i.val - dom_bot.length < tgt_top.length := hTop_len ▸ hsub_d
        have hFd : F_d = (let d := dom_top[i.val - dom_bot.length]'hsub_d;
            (liftPt2D z_b d.1, liftPt2D z_b d.2.1, liftPt2D z_b d.2.2)) := by
          dsimp only [F_d]; simp only [hDomSplit]
          rw [List.getElem_append_left (by rw [List.length_append, List.length_map, List.length_map]; exact h2),
              List.getElem_append_right (by rw [List.length_map]; omega)]
          simp only [List.length_map, List.getElem_map]
        have hFt : F_t = (let u := tgt_top[i.val - dom_bot.length]'hsub_t;
            (liftPt2D z_b u.1, liftPt2D z_b u.2.1, liftPt2D z_b u.2.2)) := by
          have hGetEq : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂) (hk₁ : k₁ < tgt_top.length) (hk₂ : k₂ < tgt_top.length),
              tgt_top[k₁]'hk₁ = tgt_top[k₂]'hk₂ := by rintro k₁ _ rfl _ _; rfl
          dsimp only [F_t]; simp only [hTgtSplit]
          rw [List.getElem_append_left (by rw [List.length_append, List.length_map, List.length_map, ← hBot_len, ← hTop_len]; exact h2),
              List.getElem_append_right (by rw [List.length_map, ← hBot_len]; omega)]
          simp only [List.length_map, List.getElem_map]
          rw [hGetEq (i.val - tgt_bot.length) (i.val - dom_bot.length) (by rw [hBot_len]) _ hsub_t]
        obtain ⟨hφ, hφ_inv⟩ := hTop_aff ⟨i.val - dom_bot.length, hsub_d⟩ hsub_t α β γ hα hβ hγ hsum
        dsimp only at hφ hφ_inv
        have hz_eq : α * z_b + β * z_b + γ * z_b = z_b := by linear_combination z_b * hsum
        rw [hFd, hFt]
        dsimp only
        rw [hLiftComb, hLiftComb, hz_eq, (hG_top _).1, (hG_top _).2, hφ, hφ_inv]
        exact ⟨rfl, rfl⟩
      · have hLenDom : domBdry.length = dom_bot.length + dom_top.length + wallD.length := by
          rw [hDomSplit, List.length_append, List.length_append, List.length_map, List.length_map]
        have hsub_d : i.val - (dom_bot.length + dom_top.length) < wallD.length := by
          have hi_lt : i.val < dom_bot.length + dom_top.length + wallD.length := i.isLt.trans_eq hLenDom
          omega
        have hsub_t : i.val - (dom_bot.length + dom_top.length) < wallT.length := by
          rw [hW_tgt_len]; rw [hW_dom_len] at hsub_d; exact hsub_d
        have hFd : F_d = wallD[i.val - (dom_bot.length + dom_top.length)]'hsub_d := by
          dsimp only [F_d]; simp only [hDomSplit]
          rw [List.getElem_append_right (by rw [List.length_append, List.length_map, List.length_map]; omega)]
          congr 1
          rw [List.length_append, List.length_map, List.length_map]
        have hFt : F_t = wallT[i.val - (dom_bot.length + dom_top.length)]'hsub_t := by
          dsimp only [F_t]; simp only [hTgtSplit]
          rw [List.getElem_append_right (by rw [List.length_append, List.length_map, List.length_map, ← hBot_len, ← hTop_len]; omega)]
          congr 1
          rw [List.length_append, List.length_map, List.length_map, ← hBot_len, ← hTop_len]
        obtain ⟨_, hAd, hBd, hCd, m_d, hmd_lt, hmd1, hmd2, hmd3⟩ :=
          hW_dom_meta _ (List.getElem_mem hsub_d)
        obtain ⟨_, hAt, hBt, hCt, m_t, hmt_lt, hmt1, hmt2, hmt3⟩ :=
          hW_tgt_meta _ (List.getElem_mem hsub_t)
        rw [hFd, hFt]
        have hx_lat := hLatFaceInDiff m_d _ _ _ α β γ hmd_lt hAd hBd hCd hmd1 hmd2 hmd3 hα hβ hγ hsum
        have hy_lat := hLatFaceInDiff m_t _ _ _ α β γ hmt_lt hAt hBt hCt hmt1 hmt2 hmt3 hα hβ hγ hsum
        rw [(hG_lat _ hx_lat).1, (hG_lat _ hy_lat).2]
        exact hWallAff wallD wallT hWallDDef hWallTDef
          ⟨i.val - (dom_bot.length + dom_top.length), hsub_d⟩ hsub_t α β γ hα hβ hγ hsum

  obtain ⟨hConeDom_bdry, hConeDom_tet⟩ := hConeMapProps q_dom q_tgt g_dom hq_dom
  obtain ⟨hConeTgt_bdry, hConeTgt_tet⟩ := hConeMapProps q_tgt q_dom g_tgt hq_tgt

  have hZipLen : (domBdry.zip tgtBdry).length = domBdry.length := by
    rw [List.length_zip, hBdryLenEq, min_self]

  refine ⟨L_box, Φ_box, Φ_box_inv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · 
    apply List.ne_nil_of_length_pos
    rw [hLboxDef, List.length_map, hZipLen]
    exact List.length_pos_of_ne_nil hDom_ne
  · 
    intro p hp
    rw [hLboxDef] at hp
    rcases List.mem_map.mp hp with ⟨pair, hpair, rfl⟩
    rcases List.mem_iff_getElem.mp hpair with ⟨i, hi, hpair_eq⟩
    have hi_d : i < domBdry.length := hZipLen ▸ hi
    have hi_t : i < tgtBdry.length := hBdryLenEq ▸ hi_d
    have hzip_i : (domBdry.zip tgtBdry)[i]'hi = (domBdry[i]'hi_d, tgtBdry[i]'hi_t) :=
      List.getElem_zip
    rw [← hpair_eq, hzip_i]
    exact ⟨(hDom_meta _ (List.getElem_mem hi_d)).1, (hTgt_meta _ (List.getElem_mem hi_t)).1⟩
  · 
    have hMap1 : L_box.map (fun p => tetCell p.1) =
        domBdry.map (fun F => tetCell (q_dom, F.1, F.2.1, F.2.2)) := by
      rw [hLboxDef]
      have hf : ((fun p : Tet3 × Tet3 => tetCell p.1) ∘
          (fun pair : (R3 × R3 × R3) × (R3 × R3 × R3) =>
            ((q_dom, pair.1.1, pair.1.2.1, pair.1.2.2),
             (q_tgt, pair.2.1, pair.2.2.1, pair.2.2.2)))) =
          (fun F : R3 × R3 × R3 => tetCell (q_dom, F.1, F.2.1, F.2.2)) ∘ Prod.fst := rfl
      rw [List.map_map, hf, ← List.map_map, List.map_fst_zip (le_of_eq hBdryLenEq)]
    rw [hMap1]
    exact hDom_part
  · 
    have hMap2 : L_box.map (fun p => tetCell p.2) =
        tgtBdry.map (fun F => tetCell (q_tgt, F.1, F.2.1, F.2.2)) := by
      rw [hLboxDef]
      have hf : ((fun p : Tet3 × Tet3 => tetCell p.2) ∘
          (fun pair : (R3 × R3 × R3) × (R3 × R3 × R3) =>
            ((q_dom, pair.1.1, pair.1.2.1, pair.1.2.2),
             (q_tgt, pair.2.1, pair.2.2.1, pair.2.2.2)))) =
          (fun F : R3 × R3 × R3 => tetCell (q_tgt, F.1, F.2.1, F.2.2)) ∘ Prod.snd := rfl
      rw [List.map_map, hf, ← List.map_map, List.map_snd_zip (le_of_eq hBdryLenEq.symm)]
    rw [hMap2]
    exact hTgt_part
  · 
    intro p hp x hx
    rw [hLboxDef] at hp
    rw [hPhiDef]
    rcases List.mem_map.mp hp with ⟨pair, hpair, rfl⟩
    rcases List.mem_iff_getElem.mp hpair with ⟨i, hi, hpair_eq⟩
    have hi_d : i < domBdry.length := hZipLen ▸ hi
    have hi_t : i < tgtBdry.length := hBdryLenEq ▸ hi_d
    have hzip_i : (domBdry.zip tgtBdry)[i]'hi = (domBdry[i]'hi_d, tgtBdry[i]'hi_t) :=
      List.getElem_zip
    rw [← hpair_eq, hzip_i] at hx ⊢
    obtain ⟨hDet, hA, hB, hC, m, hmA, hmB, hmC⟩ := hDom_meta _ (List.getElem_mem hi_d)
    exact hConeDom_tet (domBdry[i]'hi_d) (tgtBdry[i]'hi_t) m hDet hA hB hC hmA hmB hmC
      (fun α β γ hα hβ hγ hsum => (hPairAff ⟨i, hi_d⟩ hi_t α β γ hα hβ hγ hsum).1) x hx
  · 
    intro p hp y hy
    rw [hLboxDef] at hp
    rw [hPhiInvDef]
    rcases List.mem_map.mp hp with ⟨pair, hpair, rfl⟩
    rcases List.mem_iff_getElem.mp hpair with ⟨i, hi, hpair_eq⟩
    have hi_d : i < domBdry.length := hZipLen ▸ hi
    have hi_t : i < tgtBdry.length := hBdryLenEq ▸ hi_d
    have hzip_i : (domBdry.zip tgtBdry)[i]'hi = (domBdry[i]'hi_d, tgtBdry[i]'hi_t) :=
      List.getElem_zip
    rw [← hpair_eq, hzip_i] at hy ⊢
    obtain ⟨hDet, hA, hB, hC, m, hmA, hmB, hmC⟩ := hTgt_meta _ (List.getElem_mem hi_t)
    exact hConeTgt_tet (tgtBdry[i]'hi_t) (domBdry[i]'hi_d) m hDet hA hB hC hmA hmB hmC
      (fun α β γ hα hβ hγ hsum => (hPairAff ⟨i, hi_d⟩ hi_t α β γ hα hβ hγ hsum).2) y hy
  · 
    intro p hp
    rw [hPhiDef, hPhiInvDef]
    have hza_box : liftPt2D z_a p ∈ B_box :=
      ⟨by rwa [hLiftPair], by rw [hLift2], by rw [hLift2]; exact le_of_lt hz_ab⟩
    have hzb_box : liftPt2D z_b p ∈ B_box :=
      ⟨by rwa [hLiftPair], by rw [hLift2]; exact le_of_lt hz_ab, by rw [hLift2]⟩
    have hza_bdry : ((liftPt2D z_a p) 0, (liftPt2D z_a p) 1) ∈ B_k \ B_k_open ∨
        (liftPt2D z_a p) 2 = z_a ∨ (liftPt2D z_a p) 2 = z_b :=
      Or.inr (Or.inl (hLift2 z_a p))
    have hzb_bdry : ((liftPt2D z_b p) 0, (liftPt2D z_b p) 1) ∈ B_k \ B_k_open ∨
        (liftPt2D z_b p) 2 = z_a ∨ (liftPt2D z_b p) 2 = z_b :=
      Or.inr (Or.inr (hLift2 z_b p))
    exact ⟨(hConeDom_bdry _ hza_box hza_bdry).1.trans (hG_bot p).1,
           (hConeTgt_bdry _ hza_box hza_bdry).1.trans (hG_bot p).2,
           (hConeDom_bdry _ hzb_box hzb_bdry).1.trans (hG_top p).1,
           (hConeTgt_bdry _ hzb_box hzb_bdry).1.trans (hG_top p).2⟩
  · 
    intro x hx hz1 hz2
    rw [hPhiDef, hPhiInvDef]
    have hx_box : x ∈ B_box := ⟨hx.1, hz1, hz2⟩
    exact ⟨(hConeDom_bdry x hx_box (Or.inl hx)).1.trans (hG_lat x hx).1,
           (hConeTgt_bdry x hx_box (Or.inl hx)).1.trans (hG_lat x hx).2⟩
  · 
    intro b hb_Bk hz1 hz2 hb_bdry t ht
    rw [hPhiDef]
    exact (hConeDom_bdry b ⟨hb_Bk, hz1, hz2⟩ hb_bdry).2 t ht


theorem vertex_cone_perimeter_flattening_3d : ∀ (v_k : R3) (ε₁ : ℝ) (d_k : ℝ × ℝ) (ρ_d ρ_n : ℝ)
      (Γ_lo Γ_hi : Set (ℝ × ℝ))
      (aL_lo aR_lo aL_hi aR_hi : ℝ × ℝ)
      (hk_inv gk_plus : ℝ × ℝ → ℝ × ℝ)
      (Φ_mid Φ_Ω : R3 → R3),
      0 < ε₁ →
      d_k.1 ^ 2 + d_k.2 ^ 2 = 1 →
      0 < ρ_d →
      0 < ρ_n →
      let c_k := (v_k 0, v_k 1)
      let n_k := (-d_k.2, d_k.1)
      let B_k := rotRect2D c_k d_k n_k ρ_d ρ_n
      let B_k_open := openRotRect2D c_k d_k n_k ρ_d ρ_n
      let z_lo := v_k 2 - ε₁
      let z_hi₁ := v_k 2 + ε₁
      let m_k := ((1 / 2 : ℝ) • aL_lo + (1 / 2 : ℝ) • aR_lo)
      let p_k_star := liftPt2D (v_k 2) m_k
      ((aL_lo.1 - c_k.1) * d_k.1 + (aL_lo.2 - c_k.2) * d_k.2 = -ρ_d ∧
        |(aL_lo.1 - c_k.1) * n_k.1 + (aL_lo.2 - c_k.2) * n_k.2| < ρ_n) →
      ((aR_lo.1 - c_k.1) * d_k.1 + (aR_lo.2 - c_k.2) * d_k.2 = ρ_d ∧
        |(aR_lo.1 - c_k.1) * n_k.1 + (aR_lo.2 - c_k.2) * n_k.2| < ρ_n) →
      ((aL_hi.1 - c_k.1) * d_k.1 + (aL_hi.2 - c_k.2) * d_k.2 = -ρ_d ∧
        |(aL_hi.1 - c_k.1) * n_k.1 + (aL_hi.2 - c_k.2) * n_k.2| < ρ_n) →
      ((aR_hi.1 - c_k.1) * d_k.1 + (aR_hi.2 - c_k.2) * d_k.2 = ρ_d ∧
        |(aR_hi.1 - c_k.1) * n_k.1 + (aR_hi.2 - c_k.2) * n_k.2| < ρ_n) →
      Γ_lo ⊆ B_k →
      Γ_hi ⊆ B_k →
      hk_inv '' Γ_lo = segment ℝ aL_lo aR_lo →
      gk_plus '' Γ_hi = segment ℝ aL_lo aR_lo →
      (∀ p ∈ B_k,
        Φ_mid (liftPt2D z_lo p) = liftPt2D z_lo (hk_inv p) ∧
        Φ_mid (liftPt2D z_hi₁ p) = liftPt2D z_hi₁ (gk_plus p)) →
      (∀ x : R3, (x 0, x 1) ∈ B_k \ B_k_open → z_lo ≤ x 2 → x 2 ≤ z_hi₁ → Φ_mid x = Φ_Ω x) →
      (∀ k : Fin 6,
        let s_lo := (vboxBdrySegs c_k d_k ρ_d ρ_n aL_lo aR_lo)[k.val]'(by simp [vboxBdrySegs])
        let s_hi := (vboxBdrySegs c_k d_k ρ_d ρ_n aL_hi aR_hi)[k.val]'(by simp [vboxBdrySegs])
        ∀ pair ∈ vboxWall2Tris z_lo z_hi₁ s_lo.1 s_lo.2 s_hi.1 s_hi.2
            s_lo.1 s_lo.2 s_lo.1 s_lo.2 s_lo.1 s_lo.2,
          ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
            Φ_Ω (α • pair.1.1 + β • pair.1.2.1 + γ • pair.1.2.2) =
              α • pair.2.1 + β • pair.2.2.1 + γ • pair.2.2.2) →
      (∀ b : R3, (b 0, b 1) ∈ B_k → z_lo ≤ b 2 → b 2 ≤ z_hi₁ →
        ((b 0, b 1) ∈ B_k \ B_k_open ∨ b 2 = z_lo ∨ b 2 = z_hi₁) →
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          Φ_mid ((1 - t) • v_k + t • b) = (1 - t) • p_k_star + t • Φ_mid b) →
      Φ_mid '' coneSet3D v_k
          ((liftPt2D z_lo '' Γ_lo) ∪
           (liftPt2D z_hi₁ '' Γ_hi) ∪
           segment ℝ (liftPt2D z_lo aL_lo) (liftPt2D z_hi₁ aL_hi) ∪
           segment ℝ (liftPt2D z_lo aR_lo) (liftPt2D z_hi₁ aR_hi)) =
        {y : R3 | z_lo ≤ y 2 ∧ y 2 ≤ z_hi₁ ∧ (y 0, y 1) ∈ segment ℝ aL_lo aR_lo} :=
by
  intro v_k ε₁ d_k ρ_d ρ_n Γ_lo Γ_hi aL_lo aR_lo aL_hi aR_hi hk_inv gk_plus Φ_mid Φ_Ω
    hε₁ _hdk hρd _hρn
    c_k n_k B_k B_k_open z_lo z_hi₁ m_k p_k_star
    haL_lo haR_lo haL_hi haR_hi
    hΓ_lo_sub hΓ_hi_sub hImg_lo hImg_hi
    hLids hSeam hWall hRay

  
  have hLift0 : ∀ (z : ℝ) (p : ℝ × ℝ), (liftPt2D z p) 0 = p.1 := by
    intro z p; simp [liftPt2D, BraidClosure.mkR3]
  have hLift1 : ∀ (z : ℝ) (p : ℝ × ℝ), (liftPt2D z p) 1 = p.2 := by
    intro z p; simp [liftPt2D, BraidClosure.mkR3]
  have hLift2 : ∀ (z : ℝ) (p : ℝ × ℝ), (liftPt2D z p) 2 = z := by
    intro z p; simp [liftPt2D, BraidClosure.mkR3]
  have hLiftPair : ∀ (z : ℝ) (p : ℝ × ℝ), ((liftPt2D z p) 0, (liftPt2D z p) 1) = p :=
    fun z p => Prod.ext (hLift0 z p) (hLift1 z p)
  have hR3_ext : ∀ {u v : R3}, u 0 = v 0 → u 1 = v 1 → u 2 = v 2 → u = v := by
    intro u v h0 h1 h2
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hLiftComb : ∀ (a b z₁ z₂ : ℝ) (p₁ p₂ : ℝ × ℝ),
      a • liftPt2D z₁ p₁ + b • liftPt2D z₂ p₂ =
        liftPt2D (a * z₁ + b * z₂) (a • p₁ + b • p₂) := by
    intro a b z₁ z₂ p₁ p₂
    ext i
    fin_cases i <;> simp [liftPt2D, BraidClosure.mkR3]

  have hz_lo_le_c : z_lo ≤ v_k 2 := by dsimp only [z_lo]; linarith
  have hc_le_zhi₁ : v_k 2 ≤ z_hi₁ := by dsimp only [z_hi₁]; linarith
  have hz_lo_le_hi₁ : z_lo ≤ z_hi₁ := le_trans hz_lo_le_c hc_le_zhi₁

  
  let Γ_base : Set R3 :=
    (liftPt2D z_lo '' Γ_lo) ∪ (liftPt2D z_hi₁ '' Γ_hi) ∪
    segment ℝ (liftPt2D z_lo aL_lo) (liftPt2D z_hi₁ aL_hi) ∪
    segment ℝ (liftPt2D z_lo aR_lo) (liftPt2D z_hi₁ aR_hi)

  have hSideSegBdry : ∀ (q_lo q_hi : ℝ × ℝ) (σ : ℝ),
      |σ| = ρ_d →
      (q_lo.1 - c_k.1) * d_k.1 + (q_lo.2 - c_k.2) * d_k.2 = σ →
      |(q_lo.1 - c_k.1) * n_k.1 + (q_lo.2 - c_k.2) * n_k.2| < ρ_n →
      (q_hi.1 - c_k.1) * d_k.1 + (q_hi.2 - c_k.2) * d_k.2 = σ →
      |(q_hi.1 - c_k.1) * n_k.1 + (q_hi.2 - c_k.2) * n_k.2| < ρ_n →
      ∀ b ∈ segment ℝ (liftPt2D z_lo q_lo) (liftPt2D z_hi₁ q_hi),
        (b 0, b 1) ∈ B_k \ B_k_open ∧ z_lo ≤ b 2 ∧ b 2 ≤ z_hi₁ := by
    intro q_lo q_hi σ hσ hq_lo_d hq_lo_n hq_hi_d hq_hi_n b hb
    rw [segment_eq_image ℝ] at hb
    rcases hb with ⟨t, ⟨ht0, ht1⟩, hb_eq⟩
    dsimp only at hb_eq
    have h1t : 0 ≤ 1 - t := by linarith
    let p : ℝ × ℝ := (1 - t) • q_lo + t • q_hi
    have hb_lift : b = liftPt2D ((1 - t) * z_lo + t * z_hi₁) p := by
      rw [← hb_eq, hLiftComb]
    have hb_pair : (b 0, b 1) = p := by rw [hb_lift, hLiftPair]
    have hb_z : b 2 = (1 - t) * z_lo + t * z_hi₁ := by rw [hb_lift, hLift2]
    have hz1 : z_lo ≤ b 2 := by rw [hb_z]; nlinarith [hz_lo_le_hi₁]
    have hz2 : b 2 ≤ z_hi₁ := by rw [hb_z]; nlinarith [hz_lo_le_hi₁]
    have hp_d : (p.1 - c_k.1) * d_k.1 + (p.2 - c_k.2) * d_k.2 = σ := by
      have hlin : (p.1 - c_k.1) * d_k.1 + (p.2 - c_k.2) * d_k.2 =
          (1 - t) * ((q_lo.1 - c_k.1) * d_k.1 + (q_lo.2 - c_k.2) * d_k.2) +
          t * ((q_hi.1 - c_k.1) * d_k.1 + (q_hi.2 - c_k.2) * d_k.2) := by
        dsimp only [p]
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [hlin, hq_lo_d, hq_hi_d]
      ring
    have hp_n : |(p.1 - c_k.1) * n_k.1 + (p.2 - c_k.2) * n_k.2| ≤ ρ_n := by
      have hlin : (p.1 - c_k.1) * n_k.1 + (p.2 - c_k.2) * n_k.2 =
          (1 - t) * ((q_lo.1 - c_k.1) * n_k.1 + (q_lo.2 - c_k.2) * n_k.2) +
          t * ((q_hi.1 - c_k.1) * n_k.1 + (q_hi.2 - c_k.2) * n_k.2) := by
        dsimp only [p]
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [hlin]
      calc |(1 - t) * ((q_lo.1 - c_k.1) * n_k.1 + (q_lo.2 - c_k.2) * n_k.2) +
            t * ((q_hi.1 - c_k.1) * n_k.1 + (q_hi.2 - c_k.2) * n_k.2)|
          ≤ |(1 - t) * ((q_lo.1 - c_k.1) * n_k.1 + (q_lo.2 - c_k.2) * n_k.2)| +
            |t * ((q_hi.1 - c_k.1) * n_k.1 + (q_hi.2 - c_k.2) * n_k.2)| := abs_add_le _ _
        _ = (1 - t) * |(q_lo.1 - c_k.1) * n_k.1 + (q_lo.2 - c_k.2) * n_k.2| +
            t * |(q_hi.1 - c_k.1) * n_k.1 + (q_hi.2 - c_k.2) * n_k.2| := by
              rw [abs_mul, abs_mul, abs_of_nonneg h1t, abs_of_nonneg ht0]
        _ ≤ (1 - t) * ρ_n + t * ρ_n :=
              add_le_add (mul_le_mul_of_nonneg_left (le_of_lt hq_lo_n) h1t)
                (mul_le_mul_of_nonneg_left (le_of_lt hq_hi_n) ht0)
        _ = ρ_n := by ring
    have hp_Bk : p ∈ B_k := ⟨by rw [hp_d, hσ], hp_n⟩
    have hp_not_open : p ∉ B_k_open := by
      intro hopen
      have hlt : |(p.1 - c_k.1) * d_k.1 + (p.2 - c_k.2) * d_k.2| < ρ_d := hopen.1
      rw [hp_d, hσ] at hlt
      exact lt_irrefl ρ_d hlt
    rw [hb_pair]
    exact ⟨⟨hp_Bk, hp_not_open⟩, hz1, hz2⟩

  have hLeftSegBdry : ∀ b ∈ segment ℝ (liftPt2D z_lo aL_lo) (liftPt2D z_hi₁ aL_hi),
      (b 0, b 1) ∈ B_k \ B_k_open ∧ z_lo ≤ b 2 ∧ b 2 ≤ z_hi₁ :=
    hSideSegBdry aL_lo aL_hi (-ρ_d) (by rw [abs_neg, abs_of_pos hρd])
      haL_lo.1 haL_lo.2 haL_hi.1 haL_hi.2

  have hRightSegBdry : ∀ b ∈ segment ℝ (liftPt2D z_lo aR_lo) (liftPt2D z_hi₁ aR_hi),
      (b 0, b 1) ∈ B_k \ B_k_open ∧ z_lo ≤ b 2 ∧ b 2 ≤ z_hi₁ :=
    hSideSegBdry aR_lo aR_hi ρ_d (abs_of_pos hρd)
      haR_lo.1 haR_lo.2 haR_hi.1 haR_hi.2

  have hBaseBdry : ∀ b ∈ Γ_base,
      (b 0, b 1) ∈ B_k ∧ z_lo ≤ b 2 ∧ b 2 ≤ z_hi₁ ∧
      ((b 0, b 1) ∈ B_k \ B_k_open ∨ b 2 = z_lo ∨ b 2 = z_hi₁) := by
    intro b hb
    rcases hb with ((hb_lo | hb_hi) | hb_L) | hb_R
    · rcases hb_lo with ⟨p, hp, rfl⟩
      rw [hLiftPair, hLift2]
      exact ⟨hΓ_lo_sub hp, le_rfl, hz_lo_le_hi₁, Or.inr (Or.inl rfl)⟩
    · rcases hb_hi with ⟨p, hp, rfl⟩
      rw [hLiftPair, hLift2]
      exact ⟨hΓ_hi_sub hp, hz_lo_le_hi₁, le_rfl, Or.inr (Or.inr rfl)⟩
    · obtain ⟨hdiff, hz1, hz2⟩ := hLeftSegBdry b hb_L
      exact ⟨hdiff.1, hz1, hz2, Or.inl hdiff⟩
    · obtain ⟨hdiff, hz1, hz2⟩ := hRightSegBdry b hb_R
      exact ⟨hdiff.1, hz1, hz2, Or.inl hdiff⟩

  have hSegPush : ∀ b ∈ Γ_base, Φ_mid '' segment ℝ v_k b = segment ℝ p_k_star (Φ_mid b) := by
    intro b hb
    obtain ⟨hb_Bk, hz1, hz2, hbdry⟩ := hBaseBdry b hb
    rw [segment_eq_image ℝ v_k b, segment_eq_image ℝ p_k_star (Φ_mid b), ← Set.image_comp]
    exact (show Set.EqOn _ _ (Set.Icc (0 : ℝ) 1) from
      fun t ht => hRay b hb_Bk hz1 hz2 hbdry t ht).image_eq

  have hEq1 : Φ_mid '' coneSet3D v_k Γ_base = coneSet3D p_k_star (Φ_mid '' Γ_base) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simp only [coneSet3D, Set.mem_iUnion] at hx ⊢
      obtain ⟨b, hb, hxb⟩ := hx
      refine ⟨Φ_mid b, Set.mem_image_of_mem Φ_mid hb, ?_⟩
      rw [← hSegPush b hb]
      exact Set.mem_image_of_mem Φ_mid hxb
    · intro hy
      simp only [coneSet3D, Set.mem_iUnion] at hy
      obtain ⟨_, ⟨b, hb, rfl⟩, hyb⟩ := hy
      rw [← hSegPush b hb] at hyb
      rcases hyb with ⟨x, hxb, rfl⟩
      refine ⟨x, ?_, rfl⟩
      simp only [coneSet3D, Set.mem_iUnion]
      exact ⟨b, hb, hxb⟩

  
  let I_k : Set (ℝ × ℝ) := segment ℝ aL_lo aR_lo
  let bdryRect : Set R3 :=
    (liftPt2D z_lo '' I_k) ∪ (liftPt2D z_hi₁ '' I_k) ∪
    segment ℝ (liftPt2D z_lo aL_lo) (liftPt2D z_hi₁ aL_lo) ∪
    segment ℝ (liftPt2D z_lo aR_lo) (liftPt2D z_hi₁ aR_lo)

  have hPieceBot : Φ_mid '' (liftPt2D z_lo '' Γ_lo) = liftPt2D z_lo '' I_k := by
    rw [← Set.image_comp,
      (show Set.EqOn (Φ_mid ∘ liftPt2D z_lo) (liftPt2D z_lo ∘ hk_inv) Γ_lo from
        fun p hp => (hLids p (hΓ_lo_sub hp)).1).image_eq,
      Set.image_comp, hImg_lo]

  have hPieceTop : Φ_mid '' (liftPt2D z_hi₁ '' Γ_hi) = liftPt2D z_hi₁ '' I_k := by
    rw [← Set.image_comp,
      (show Set.EqOn (Φ_mid ∘ liftPt2D z_hi₁) (liftPt2D z_hi₁ ∘ gk_plus) Γ_hi from
        fun p hp => (hLids p (hΓ_hi_sub hp)).2).image_eq,
      Set.image_comp, hImg_hi]

  have hWallSegMap : ∀ (p_c q_lo q_hi : ℝ × ℝ),
      (∀ b ∈ segment ℝ (liftPt2D z_lo q_lo) (liftPt2D z_hi₁ q_hi),
        (b 0, b 1) ∈ B_k \ B_k_open ∧ z_lo ≤ b 2 ∧ b 2 ≤ z_hi₁) →
      (∀ pair ∈ vboxWall2Tris z_lo z_hi₁ p_c q_lo p_c q_hi p_c q_lo p_c q_lo p_c q_lo,
        ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
          Φ_Ω (α • pair.1.1 + β • pair.1.2.1 + γ • pair.1.2.2) =
            α • pair.2.1 + β • pair.2.2.1 + γ • pair.2.2.2) →
      Φ_mid '' segment ℝ (liftPt2D z_lo q_lo) (liftPt2D z_hi₁ q_hi) =
        segment ℝ (liftPt2D z_lo q_lo) (liftPt2D z_hi₁ q_lo) := by
    intro p_c q_lo q_hi hBdrySeg hAffTri
    rw [segment_eq_image ℝ (liftPt2D z_lo q_lo) (liftPt2D z_hi₁ q_hi),
      segment_eq_image ℝ (liftPt2D z_lo q_lo) (liftPt2D z_hi₁ q_lo),
      ← Set.image_comp]
    refine (show Set.EqOn _ _ (Set.Icc (0 : ℝ) 1) from ?_).image_eq
    intro t ht
    dsimp only [Function.comp_apply]
    let b : R3 := (1 - t) • liftPt2D z_lo q_lo + t • liftPt2D z_hi₁ q_hi
    have hb_mem : b ∈ segment ℝ (liftPt2D z_lo q_lo) (liftPt2D z_hi₁ q_hi) := by
      rw [segment_eq_image ℝ]
      exact ⟨t, ht, rfl⟩
    obtain ⟨hb_diff, hbz1, hbz2⟩ := hBdrySeg b hb_mem
    change Φ_mid b = (1 - t) • liftPt2D z_lo q_lo + t • liftPt2D z_hi₁ q_lo
    rw [hSeam b hb_diff hbz1 hbz2]
    dsimp only [b]
    unfold vboxWall2Tris at hAffTri
    split_ifs at hAffTri
    · have hEval := hAffTri _ (List.Mem.head _) 0 (1 - t) t
        (le_refl 0) (by linarith [ht.2]) ht.1 (by ring)
      dsimp only at hEval
      simpa only [zero_smul, zero_add] using hEval
    · have hEval := hAffTri _ (List.Mem.tail _ (List.Mem.head _)) (1 - t) 0 t
        (by linarith [ht.2]) (le_refl 0) ht.1 (by ring)
      dsimp only at hEval
      simpa only [zero_smul, add_zero] using hEval

  have hPieceLeft : Φ_mid '' segment ℝ (liftPt2D z_lo aL_lo) (liftPt2D z_hi₁ aL_hi) =
      segment ℝ (liftPt2D z_lo aL_lo) (liftPt2D z_hi₁ aL_lo) :=
    hWallSegMap (vboxPtDN c_k d_k (-ρ_d) ρ_n) aL_lo aL_hi hLeftSegBdry
      (by simpa [vboxBdrySegs] using hWall ⟨4, by decide⟩)

  have hPieceRight : Φ_mid '' segment ℝ (liftPt2D z_lo aR_lo) (liftPt2D z_hi₁ aR_hi) =
      segment ℝ (liftPt2D z_lo aR_lo) (liftPt2D z_hi₁ aR_lo) :=
    hWallSegMap (vboxPtDN c_k d_k ρ_d (-ρ_n)) aR_lo aR_hi hRightSegBdry
      (by simpa [vboxBdrySegs] using hWall ⟨1, by decide⟩)

  have hEq2 : Φ_mid '' Γ_base = bdryRect := by
    dsimp only [Γ_base, bdryRect]
    rw [Set.image_union, Set.image_union, Set.image_union,
      hPieceBot, hPieceTop, hPieceLeft, hPieceRight]

  
  let R_rect : Set R3 := {y : R3 | z_lo ≤ y 2 ∧ y 2 ≤ z_hi₁ ∧ (y 0, y 1) ∈ I_k}

  have hConvRect : Convex ℝ R_rect := by
    intro x hx y hy a b ha hb hab
    rcases hx with ⟨hx1, hx2, hxI⟩
    rcases hy with ⟨hy1, hy2, hyI⟩
    have hz_coord : (a • x + b • y) 2 = a * x 2 + b * y 2 := rfl
    have hxy_pair : ((a • x + b • y) 0, (a • x + b • y) 1) =
        a • (x 0, x 1) + b • (y 0, y 1) := rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [hz_coord]
      calc z_lo = (a + b) * z_lo := by rw [hab, one_mul]
        _ = a * z_lo + b * z_lo := by ring
        _ ≤ a * x 2 + b * y 2 :=
            add_le_add (mul_le_mul_of_nonneg_left hx1 ha) (mul_le_mul_of_nonneg_left hy1 hb)
    · rw [hz_coord]
      calc a * x 2 + b * y 2
          ≤ a * z_hi₁ + b * z_hi₁ :=
            add_le_add (mul_le_mul_of_nonneg_left hx2 ha) (mul_le_mul_of_nonneg_left hy2 hb)
        _ = (a + b) * z_hi₁ := by ring
        _ = z_hi₁ := by rw [hab, one_mul]
    · rw [hxy_pair]; exact (convex_segment aL_lo aR_lo) hxI hyI ha hb hab

  have hp_star_rect : p_k_star ∈ R_rect := by
    refine ⟨by dsimp only [p_k_star]; rw [hLift2]; exact hz_lo_le_c,
      by dsimp only [p_k_star]; rw [hLift2]; exact hc_le_zhi₁, ?_⟩
    dsimp only [p_k_star, I_k]
    rw [hLiftPair, segment_eq_image ℝ]
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    dsimp only [m_k]
    have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hhalf]

  have hBdry_sub_rect : bdryRect ⊆ R_rect := by
    intro q hq
    rcases hq with ((hq_lo | hq_hi) | hq_L) | hq_R
    · rcases hq_lo with ⟨p, hp, rfl⟩
      exact ⟨by rw [hLift2], by rw [hLift2]; exact hz_lo_le_hi₁, by rwa [hLiftPair]⟩
    · rcases hq_hi with ⟨p, hp, rfl⟩
      exact ⟨by rw [hLift2]; exact hz_lo_le_hi₁, by rw [hLift2], by rwa [hLiftPair]⟩
    · have haL_I : aL_lo ∈ I_k := left_mem_segment ℝ aL_lo aR_lo
      have h1 : liftPt2D z_lo aL_lo ∈ R_rect :=
        ⟨by rw [hLift2], by rw [hLift2]; exact hz_lo_le_hi₁, by rwa [hLiftPair]⟩
      have h2 : liftPt2D z_hi₁ aL_lo ∈ R_rect :=
        ⟨by rw [hLift2]; exact hz_lo_le_hi₁, by rw [hLift2], by rwa [hLiftPair]⟩
      exact hConvRect.segment_subset h1 h2 hq_L
    · have haR_I : aR_lo ∈ I_k := right_mem_segment ℝ aL_lo aR_lo
      have h1 : liftPt2D z_lo aR_lo ∈ R_rect :=
        ⟨by rw [hLift2], by rw [hLift2]; exact hz_lo_le_hi₁, by rwa [hLiftPair]⟩
      have h2 : liftPt2D z_hi₁ aR_lo ∈ R_rect :=
        ⟨by rw [hLift2]; exact hz_lo_le_hi₁, by rw [hLift2], by rwa [hLiftPair]⟩
      exact hConvRect.segment_subset h1 h2 hq_R

  have hCone_sub_rect : coneSet3D p_k_star bdryRect ⊆ R_rect := by
    intro y hy
    simp only [coneSet3D, Set.mem_iUnion] at hy
    obtain ⟨q, hq, hy_seg⟩ := hy
    exact hConvRect.segment_subset hp_star_rect (hBdry_sub_rect hq) hy_seg

  
  have hRect_sub_cone : R_rect ⊆ coneSet3D p_k_star bdryRect := by
    intro y ⟨hz1, hz2, hxy⟩
    have hxy' : (y 0, y 1) ∈ segment ℝ aL_lo aR_lo := hxy
    rw [segment_eq_image ℝ] at hxy'
    rcases hxy' with ⟨θ, ⟨hθ0, hθ1⟩, hθ_eq⟩
    dsimp only at hθ_eq
    have hθ_0 : (1 - θ) * aL_lo.1 + θ * aR_lo.1 = y 0 := by
      simpa only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] using congrArg Prod.fst hθ_eq
    have hθ_1 : (1 - θ) * aL_lo.2 + θ * aR_lo.2 = y 1 := by
      simpa only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] using congrArg Prod.snd hθ_eq
    have hε₁_ne : ε₁ ≠ 0 := ne_of_gt hε₁
    let s : ℝ := 2 * θ - 1
    let t : ℝ := (y 2 - v_k 2) / ε₁
    let r : ℝ := max (|s|) (|t|)
    have hs_abs : |s| ≤ 1 :=
      abs_le.mpr ⟨by dsimp only [s]; linarith, by dsimp only [s]; linarith⟩
    have ht_abs : |t| ≤ 1 := by
      dsimp only [t]
      rw [abs_div, abs_of_pos hε₁, div_le_one hε₁]
      exact abs_le.mpr ⟨by dsimp only [z_lo] at hz1; linarith,
        by dsimp only [z_hi₁] at hz2; linarith⟩
    have hr_nonneg : 0 ≤ r := le_trans (abs_nonneg s) (le_max_left _ _)
    have hr_le_one : r ≤ 1 := max_le hs_abs ht_abs
    have ht_mul : t * ε₁ = y 2 - v_k 2 := div_mul_cancel₀ (y 2 - v_k 2) hε₁_ne
    rcases eq_or_lt_of_le hr_nonneg with hr_zero | hr_pos
    · 
      have hs_le0 : |s| ≤ 0 := by
        dsimp only [r] at hr_zero
        linarith [le_max_left (|s|) (|t|)]
      have ht_le0 : |t| ≤ 0 := by
        dsimp only [r] at hr_zero
        linarith [le_max_right (|s|) (|t|)]
      have hs0 : s = 0 := abs_eq_zero.mp (le_antisymm hs_le0 (abs_nonneg s))
      have ht0 : t = 0 := abs_eq_zero.mp (le_antisymm ht_le0 (abs_nonneg t))
      have hθ_half : θ = 1 / 2 := by dsimp only [s] at hs0; linarith
      have hy2_eq : y 2 = v_k 2 := by rw [ht0, zero_mul] at ht_mul; linarith
      rw [hθ_half] at hθ_0 hθ_1
      have hy_star : y = p_k_star := by
        apply hR3_ext
        · dsimp only [p_k_star, m_k]
          rw [hLift0]
          simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
          linarith
        · dsimp only [p_k_star, m_k]
          rw [hLift1]
          simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
          linarith
        · dsimp only [p_k_star]
          rw [hLift2]
          exact hy2_eq
      let q₀ : R3 := liftPt2D z_lo aL_lo
      have hq₀_bdry : q₀ ∈ bdryRect :=
        Or.inl (Or.inl (Or.inl (Set.mem_image_of_mem _ (left_mem_segment ℝ aL_lo aR_lo))))
      have hy_seg₀ : y ∈ segment ℝ p_k_star q₀ := by
        rw [hy_star]
        exact left_mem_segment ℝ p_k_star q₀
      simp only [coneSet3D, Set.mem_iUnion]
      exact ⟨q₀, hq₀_bdry, hy_seg₀⟩
    · 
      have hr_ne : r ≠ 0 := ne_of_gt hr_pos
      let s_hat : ℝ := s / r
      let t_hat : ℝ := t / r
      let p_shat : ℝ × ℝ := ((1 - s_hat) / 2) • aL_lo + ((1 + s_hat) / 2) • aR_lo
      let q : R3 := liftPt2D (v_k 2 + t_hat * ε₁) p_shat
      have hrs : r * s_hat = s := mul_div_cancel₀ s hr_ne
      have hrt : r * t_hat = t := mul_div_cancel₀ t hr_ne
      have hs_hat_abs : |s_hat| ≤ 1 := by
        dsimp only [s_hat, r]
        rw [abs_div, abs_of_pos hr_pos, div_le_one hr_pos]
        exact le_max_left _ _
      have ht_hat_abs : |t_hat| ≤ 1 := by
        dsimp only [t_hat, r]
        rw [abs_div, abs_of_pos hr_pos, div_le_one hr_pos]
        exact le_max_right _ _
      rcases abs_le.mp hs_hat_abs with ⟨hs_lo, hs_hi⟩
      rcases abs_le.mp ht_hat_abs with ⟨ht_lo, ht_hi⟩
      have hy_seg : y ∈ segment ℝ p_k_star q := by
        rw [segment_eq_image ℝ]
        refine ⟨r, ⟨hr_nonneg, hr_le_one⟩, ?_⟩
        dsimp only
        apply hR3_ext
        · change (1 - r) * p_k_star 0 + r * q 0 = y 0
          dsimp only [p_k_star, m_k, q, p_shat]
          rw [hLift0, hLift0]
          simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
          calc (1 - r) * (1 / 2 * aL_lo.1 + 1 / 2 * aR_lo.1) +
                r * ((1 - s_hat) / 2 * aL_lo.1 + (1 + s_hat) / 2 * aR_lo.1)
              = (1 - r * s_hat) / 2 * aL_lo.1 + (1 + r * s_hat) / 2 * aR_lo.1 := by ring
            _ = (1 - s) / 2 * aL_lo.1 + (1 + s) / 2 * aR_lo.1 := by rw [hrs]
            _ = (1 - θ) * aL_lo.1 + θ * aR_lo.1 := by dsimp only [s]; ring
            _ = y 0 := hθ_0
        · change (1 - r) * p_k_star 1 + r * q 1 = y 1
          dsimp only [p_k_star, m_k, q, p_shat]
          rw [hLift1, hLift1]
          simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
          calc (1 - r) * (1 / 2 * aL_lo.2 + 1 / 2 * aR_lo.2) +
                r * ((1 - s_hat) / 2 * aL_lo.2 + (1 + s_hat) / 2 * aR_lo.2)
              = (1 - r * s_hat) / 2 * aL_lo.2 + (1 + r * s_hat) / 2 * aR_lo.2 := by ring
            _ = (1 - s) / 2 * aL_lo.2 + (1 + s) / 2 * aR_lo.2 := by rw [hrs]
            _ = (1 - θ) * aL_lo.2 + θ * aR_lo.2 := by dsimp only [s]; ring
            _ = y 1 := hθ_1
        · change (1 - r) * p_k_star 2 + r * q 2 = y 2
          dsimp only [p_k_star, q]
          rw [hLift2, hLift2]
          calc (1 - r) * v_k 2 + r * (v_k 2 + t_hat * ε₁)
              = v_k 2 + (r * t_hat) * ε₁ := by ring
            _ = v_k 2 + t * ε₁ := by rw [hrt]
            _ = y 2 := by linarith [ht_mul]
      have hp_shat_I : p_shat ∈ I_k := by
        dsimp only [I_k]
        rw [segment_eq_image ℝ]
        refine ⟨(1 + s_hat) / 2, ⟨by linarith, by linarith⟩, ?_⟩
        dsimp only [p_shat]
        have hc : 1 - (1 + s_hat) / 2 = (1 - s_hat) / 2 := by ring
        rw [hc]
      have hVertSeg : ∀ p : ℝ × ℝ,
          liftPt2D (v_k 2 + t_hat * ε₁) p ∈ segment ℝ (liftPt2D z_lo p) (liftPt2D z_hi₁ p) := by
        intro p
        rw [segment_eq_image ℝ]
        refine ⟨(1 + t_hat) / 2, ⟨by linarith, by linarith⟩, ?_⟩
        dsimp only
        rw [hLiftComb]
        have hz_comb : (1 - (1 + t_hat) / 2) * z_lo + (1 + t_hat) / 2 * z_hi₁ =
            v_k 2 + t_hat * ε₁ := by
          dsimp only [z_lo, z_hi₁]
          ring
        have hp_comb : (1 - (1 + t_hat) / 2) • p + ((1 + t_hat) / 2) • p = p := by
          ext <;> simp [smul_eq_mul] <;> ring
        rw [hz_comb, hp_comb]
      have hq_bdry : q ∈ bdryRect := by
        rcases max_cases (|s|) (|t|) with ⟨hr_s, _⟩ | ⟨hr_t, _⟩
        · have hr_s' : |s| = r := hr_s.symm
          rcases eq_or_eq_neg_of_abs_eq hr_s' with hs_pos | hs_neg
          · have hs1 : s_hat = 1 := by dsimp only [s_hat]; rw [hs_pos, div_self hr_ne]
            have hp_eq : p_shat = aR_lo := by
              dsimp only [p_shat]; rw [hs1]; ext <;> simp
            dsimp only [bdryRect, q]
            right
            rw [hp_eq]
            exact hVertSeg aR_lo
          · have hsm1 : s_hat = -1 := by dsimp only [s_hat]; rw [hs_neg, neg_div, div_self hr_ne]
            have hp_eq : p_shat = aL_lo := by
              dsimp only [p_shat]; rw [hsm1]; ext <;> simp
            dsimp only [bdryRect, q]
            left; right
            rw [hp_eq]
            exact hVertSeg aL_lo
        · have hr_t' : |t| = r := hr_t.symm
          rcases eq_or_eq_neg_of_abs_eq hr_t' with ht_pos | ht_neg
          · have ht1 : t_hat = 1 := by dsimp only [t_hat]; rw [ht_pos, div_self hr_ne]
            have hz_eq : v_k 2 + t_hat * ε₁ = z_hi₁ := by
              dsimp only [z_hi₁]; rw [ht1]; ring
            dsimp only [bdryRect, q]
            left; left; right
            rw [hz_eq]
            exact Set.mem_image_of_mem _ hp_shat_I
          · have htm1 : t_hat = -1 := by dsimp only [t_hat]; rw [ht_neg, neg_div, div_self hr_ne]
            have hz_eq : v_k 2 + t_hat * ε₁ = z_lo := by
              dsimp only [z_lo]; rw [htm1]; ring
            dsimp only [bdryRect, q]
            left; left; left
            rw [hz_eq]
            exact Set.mem_image_of_mem _ hp_shat_I
      simp only [coneSet3D, Set.mem_iUnion]
      exact ⟨q, hq_bdry, hy_seg⟩

  
  have hEq3 : coneSet3D p_k_star bdryRect = R_rect :=
    Set.Subset.antisymm hCone_sub_rect hRect_sub_cone

  change Φ_mid '' coneSet3D v_k Γ_base = R_rect
  rw [hEq1, hEq2, hEq3]


theorem vertex_box_cone_and_collar_slab_bijections : ∀ (S : Set R3) (R₀ ε₁ : ℝ) (v_k : R3) (d_k : ℝ × ℝ) (ρ_d ρ_n : ℝ)
      (γ_lo₁ γ_hi₁ : List (ℝ × ℝ))
      (dom_B_lo tgt_B_lo dom_B_hi tgt_B_hi tris_Ω_lo tris_Ω_hi :
        List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
      (hk_inv hk gk_plus gk_plus_inv ψ_Ω ψ_Ω_inv : ℝ × ℝ → ℝ × ℝ)
      (L_Ω_mid : List (Tet3 × Tet3))
      (Φ_Ω Φ_Ω_inv : R3 → R3),
      2 < R₀ →
      0 < ε₁ →
      d_k.1 ^ 2 + d_k.2 ^ 2 = 1 →
      0 < ρ_d →
      0 < ρ_n →
      (∀ p ∈ rotRect2D (v_k 0, v_k 1) d_k (-d_k.2, d_k.1) ρ_d ρ_n,
        |p.1| < R₀ / 2 ∧ |p.2| < R₀ / 2) →
      ∀ hlo0 : 0 < γ_lo₁.length, ∀ hloL : γ_lo₁.length - 1 < γ_lo₁.length,
      ∀ hhi0 : 0 < γ_hi₁.length, ∀ hhiL : γ_hi₁.length - 1 < γ_hi₁.length,
        let c_k := (v_k 0, v_k 1)
        let n_k := (-d_k.2, d_k.1)
        let B_k := rotRect2D c_k d_k n_k ρ_d ρ_n
        let B_k_open := openRotRect2D c_k d_k n_k ρ_d ρ_n
        let Ω_k := closedSquare2 R₀ \ B_k_open
        let aL_lo := γ_lo₁[0]'hlo0
        let aR_lo := γ_lo₁[γ_lo₁.length - 1]'hloL
        let aL_hi := γ_hi₁[0]'hhi0
        let aR_hi := γ_hi₁[γ_hi₁.length - 1]'hhiL
        let z_0 := v_k 2 - 3 * ε₁
        let z_lo := v_k 2 - ε₁
        let z_hi₁ := v_k 2 + ε₁
        ((aL_lo.1 - c_k.1) * d_k.1 + (aL_lo.2 - c_k.2) * d_k.2 = -ρ_d ∧
          |(aL_lo.1 - c_k.1) * n_k.1 + (aL_lo.2 - c_k.2) * n_k.2| < ρ_n) →
        ((aR_lo.1 - c_k.1) * d_k.1 + (aR_lo.2 - c_k.2) * d_k.2 = ρ_d ∧
          |(aR_lo.1 - c_k.1) * n_k.1 + (aR_lo.2 - c_k.2) * n_k.2| < ρ_n) →
        ((aL_hi.1 - c_k.1) * d_k.1 + (aL_hi.2 - c_k.2) * d_k.2 = -ρ_d ∧
          |(aL_hi.1 - c_k.1) * n_k.1 + (aL_hi.2 - c_k.2) * n_k.2| < ρ_n) →
        ((aR_hi.1 - c_k.1) * d_k.1 + (aR_hi.2 - c_k.2) * d_k.2 = ρ_d ∧
          |(aR_hi.1 - c_k.1) * n_k.1 + (aR_hi.2 - c_k.2) * n_k.2| < ρ_n) →
        polyChainSet2D γ_lo₁ ⊆ B_k →
        polyChainSet2D γ_hi₁ ⊆ B_k →
        S ∩ {y : R3 | (y 0, y 1) ∈ B_k ∧ z_lo ≤ y 2 ∧ y 2 ≤ z_hi₁} =
          coneSet3D v_k
            ((liftPt2D z_lo '' polyChainSet2D γ_lo₁) ∪
             (liftPt2D z_hi₁ '' polyChainSet2D γ_hi₁) ∪
             segment ℝ (liftPt2D z_lo aL_lo) (liftPt2D z_hi₁ aL_hi) ∪
             segment ℝ (liftPt2D z_lo aR_lo) (liftPt2D z_hi₁ aR_hi)) →
        IsPairedTri2D B_k dom_B_lo tgt_B_lo hk_inv hk →
        hk_inv '' polyChainSet2D γ_lo₁ = segment ℝ aL_lo aR_lo →
        IsPairedTri2D B_k dom_B_hi tgt_B_hi gk_plus gk_plus_inv →
        gk_plus '' polyChainSet2D γ_hi₁ = segment ℝ aL_lo aR_lo →
        IsPairedTri2D Ω_k tris_Ω_hi tris_Ω_lo ψ_Ω ψ_Ω_inv →
        (∀ k : Fin 6,
          let s_lo := (vboxBdrySegs c_k d_k ρ_d ρ_n aL_lo aR_lo)[k.val]'(by simp [vboxBdrySegs])
          let s_hi := (vboxBdrySegs c_k d_k ρ_d ρ_n aL_hi aR_hi)[k.val]'(by simp [vboxBdrySegs])
          (∃ d ∈ dom_B_lo,
            segment ℝ s_lo.1 s_lo.2 ∈
              ({segment ℝ d.1 d.2.1, segment ℝ d.2.1 d.2.2, segment ℝ d.2.2 d.1} :
                Set (Set (ℝ × ℝ)))) ∧
          (∃ d ∈ dom_B_hi,
            segment ℝ s_hi.1 s_hi.2 ∈
              ({segment ℝ d.1 d.2.1, segment ℝ d.2.1 d.2.2, segment ℝ d.2.2 d.1} :
                Set (Set (ℝ × ℝ)))) ∧
          (∃ t ∈ tris_Ω_lo,
            segment ℝ s_lo.1 s_lo.2 ∈
              ({segment ℝ t.1 t.2.1, segment ℝ t.2.1 t.2.2, segment ℝ t.2.2 t.1} :
                Set (Set (ℝ × ℝ)))) ∧
          (∀ α ∈ Set.Icc (0 : ℝ) 1,
            hk_inv ((1 - α) • s_lo.1 + α • s_lo.2) = (1 - α) • s_lo.1 + α • s_lo.2 ∧
            hk ((1 - α) • s_lo.1 + α • s_lo.2) = (1 - α) • s_lo.1 + α • s_lo.2 ∧
            gk_plus ((1 - α) • s_hi.1 + α • s_hi.2) = (1 - α) • s_lo.1 + α • s_lo.2 ∧
            gk_plus_inv ((1 - α) • s_lo.1 + α • s_lo.2) = (1 - α) • s_hi.1 + α • s_hi.2 ∧
            ψ_Ω ((1 - α) • s_hi.1 + α • s_hi.2) = (1 - α) • s_lo.1 + α • s_lo.2 ∧
            ψ_Ω_inv ((1 - α) • s_lo.1 + α • s_lo.2) = (1 - α) • s_hi.1 + α • s_hi.2) ∧
          (∀ pair ∈ vboxWall2Tris z_lo z_hi₁ s_lo.1 s_lo.2 s_hi.1 s_hi.2
              s_lo.1 s_lo.2 s_lo.1 s_lo.2 s_lo.1 s_lo.2,
            ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
              Φ_Ω (α • pair.1.1 + β • pair.1.2.1 + γ • pair.1.2.2) =
                α • pair.2.1 + β • pair.2.2.1 + γ • pair.2.2.2 ∧
              Φ_Ω_inv (α • pair.2.1 + β • pair.2.2.1 + γ • pair.2.2.2) =
                α • pair.1.1 + β • pair.1.2.1 + γ • pair.1.2.2)) →
        L_Ω_mid ≠ [] →
        (∀ p ∈ L_Ω_mid, 0 < tetDet p.1 ∧ 0 < tetDet p.2) →
        IsPolyCellPartition {x : R3 | (x 0, x 1) ∈ Ω_k ∧ z_lo ≤ x 2 ∧ x 2 ≤ z_hi₁}
          (L_Ω_mid.map (fun p => tetCell p.1)) →
        IsPolyCellPartition {x : R3 | (x 0, x 1) ∈ Ω_k ∧ z_lo ≤ x 2 ∧ x 2 ≤ z_hi₁}
          (L_Ω_mid.map (fun p => tetCell p.2)) →
        (∀ p ∈ L_Ω_mid, ∀ x ∈ polyCellSet (tetCell p.1), tetAffineMap p.1 p.2 x = Φ_Ω x) →
        (∀ p ∈ L_Ω_mid, ∀ y ∈ polyCellSet (tetCell p.2), tetAffineMap p.2 p.1 y = Φ_Ω_inv y) →
        (∀ p ∈ Ω_k,
          Φ_Ω (liftPt2D z_lo p) = liftPt2D z_lo p ∧
          Φ_Ω_inv (liftPt2D z_lo p) = liftPt2D z_lo p ∧
          Φ_Ω (liftPt2D z_hi₁ p) = liftPt2D z_hi₁ (ψ_Ω p) ∧
          Φ_Ω_inv (liftPt2D z_hi₁ p) = liftPt2D z_hi₁ (ψ_Ω_inv p)) →
        (∀ x : R3, (x 0, x 1) ∈ Ω_k → z_lo ≤ x 2 → x 2 ≤ z_hi₁ →
          max (|x 0|) (|x 1|) = R₀ → Φ_Ω x = x ∧ Φ_Ω_inv x = x) →
        ∃ (L_collar L_mid : List (Tet3 × Tet3))
          (Φ_col Φ_col_inv Φ_mid Φ_mid_inv : R3 → R3)
          (ψ₁ ψ₁_inv hk_ext hk_ext_inv : ℝ × ℝ → ℝ × ℝ),
          IsPairedTri2D (closedSquare2 R₀) (dom_B_hi ++ tris_Ω_hi) (tgt_B_hi ++ tris_Ω_lo)
            ψ₁ ψ₁_inv ∧
          IsPairedTri2D (closedSquare2 R₀) (tgt_B_lo ++ tris_Ω_lo) (dom_B_lo ++ tris_Ω_lo)
            hk_ext hk_ext_inv ∧
          (∀ p ∈ B_k, ψ₁ p = gk_plus p ∧ hk_ext p = hk p) ∧
          (∀ p ∈ Ω_k, ψ₁ p = ψ_Ω p ∧ hk_ext p = p) ∧
          IsSlabTetBijection R₀ z_0 z_lo L_collar Φ_col Φ_col_inv ∧
          (∀ p ∈ closedSquare2 R₀,
            Φ_col (liftPt2D z_0 p) = liftPt2D z_0 p ∧
            Φ_col_inv (liftPt2D z_0 p) = liftPt2D z_0 p ∧
            Φ_col (liftPt2D z_lo p) = liftPt2D z_lo (hk_ext_inv p) ∧
            Φ_col_inv (liftPt2D z_lo p) = liftPt2D z_lo (hk_ext p)) ∧
          IsSlabTetBijection R₀ z_lo z_hi₁ L_mid Φ_mid Φ_mid_inv ∧
          (∀ p ∈ closedSquare2 R₀,
            Φ_mid (liftPt2D z_lo p) = liftPt2D z_lo (hk_ext_inv p) ∧
            Φ_mid_inv (liftPt2D z_lo p) = liftPt2D z_lo (hk_ext p) ∧
            Φ_mid (liftPt2D z_hi₁ p) = liftPt2D z_hi₁ (ψ₁ p) ∧
            Φ_mid_inv (liftPt2D z_hi₁ p) = liftPt2D z_hi₁ (ψ₁_inv p)) ∧
          (∀ x : R3, (x 0, x 1) ∈ Ω_k → z_lo ≤ x 2 → x 2 ≤ z_hi₁ → Φ_mid x = Φ_Ω x) ∧
          Φ_mid '' (S ∩ {y : R3 | (y 0, y 1) ∈ B_k ∧ z_lo ≤ y 2 ∧ y 2 ≤ z_hi₁}) =
            {y : R3 | z_lo ≤ y 2 ∧ y 2 ≤ z_hi₁ ∧ (y 0, y 1) ∈ segment ℝ aL_lo aR_lo} :=
by
  intro S R₀ ε₁ v_k d_k ρ_d ρ_n γ_lo₁ γ_hi₁
    dom_B_lo tgt_B_lo dom_B_hi tgt_B_hi tris_Ω_lo tris_Ω_hi
    hk_inv hk gk_plus gk_plus_inv ψ_Ω ψ_Ω_inv L_Ω_mid Φ_Ω Φ_Ω_inv
    hR₀ hε₁ hdk hρd hρn hBk_in hlo0 hloL hhi0 hhiL
    c_k n_k B_k B_k_open Ω_k aL_lo aR_lo aL_hi aR_hi z_0 z_lo z_hi₁
    haL_lo haR_lo haL_hi haR_hi hγlo_sub hγhi_sub hSCone
    hPaired_Blo hImg_hk_inv hPaired_Bhi hImg_gk_plus hPaired_Ω hWall6
    _hLΩ_ne hLΩ_det hLΩ_part1 hLΩ_part2 hLΩ_aff1 hLΩ_aff2 hEnds_ΦΩ hRim_ΦΩ

  have hLift0 : ∀ (z : ℝ) (p : ℝ × ℝ), (liftPt2D z p) 0 = p.1 := by
    intro z p; simp [liftPt2D, BraidClosure.mkR3]
  have hLift1 : ∀ (z : ℝ) (p : ℝ × ℝ), (liftPt2D z p) 1 = p.2 := by
    intro z p; simp [liftPt2D, BraidClosure.mkR3]
  have hLift2 : ∀ (z : ℝ) (p : ℝ × ℝ), (liftPt2D z p) 2 = z := by
    intro z p; simp [liftPt2D, BraidClosure.mkR3]
  have hLiftPair : ∀ (z : ℝ) (p : ℝ × ℝ), ((liftPt2D z p) 0, (liftPt2D z p) 1) = p := by
    intro z p; exact Prod.ext (hLift0 z p) (hLift1 z p)

  have hz_0_lt_lo : z_0 < z_lo := by dsimp only [z_0, z_lo]; linarith
  have hz_lo_lt_hi₁ : z_lo < z_hi₁ := by dsimp only [z_lo, z_hi₁]; linarith

  have hBk_sub_sq : B_k ⊆ closedSquare2 R₀ := by
    intro p hp
    obtain ⟨h1, h2⟩ := hBk_in p hp
    exact ⟨by linarith, by linarith⟩
  have hOpen_sub_Bk : B_k_open ⊆ B_k := by
    intro p hp
    exact ⟨le_of_lt hp.1, le_of_lt hp.2⟩
  have hDiff_sub_Ω : B_k \ B_k_open ⊆ Ω_k := by
    intro p hp
    exact ⟨hBk_sub_sq hp.1, hp.2⟩
  have hSq_split : ∀ p ∈ closedSquare2 R₀, p ∈ B_k ∨ p ∈ Ω_k := by
    intro p hp
    by_cases hpB : p ∈ B_k
    · exact Or.inl hpB
    · exact Or.inr ⟨hp, fun ho => hpB (hOpen_sub_Bk ho)⟩

  
  obtain ⟨_hBdryLo, _hBdryHi, ψ₁, ψ₁_inv, hk_ext, hk_ext_inv,
      hPaired_ψ₁, hPaired_hk, hOn_Bk, hOn_Ωk⟩ :=
    paired_tri_square_paste_and_bdry_2d R₀ c_k d_k ρ_d ρ_n aL_lo aR_lo aL_hi aR_hi
      dom_B_lo tgt_B_lo dom_B_hi tgt_B_hi tris_Ω_lo tris_Ω_hi
      hk_inv hk gk_plus gk_plus_inv ψ_Ω ψ_Ω_inv
      hR₀ hdk hρd hρn hBk_in haL_lo haR_lo haL_hi haR_hi
      hPaired_Blo hPaired_Bhi hPaired_Ω (fun k => (hWall6 k).2.2.2.1)

  have hSeam2D : ∀ p ∈ B_k \ B_k_open,
      hk p = p ∧ hk_inv p = p ∧ gk_plus p = ψ_Ω p ∧ gk_plus_inv p = ψ_Ω_inv p := by
    intro p hp
    have hpB := hOn_Bk p hp.1
    have hpΩ := hOn_Ωk p (hDiff_sub_Ω hp)
    exact ⟨hpB.2.2.1.symm.trans hpΩ.2.2.1,
           hpB.2.2.2.symm.trans hpΩ.2.2.2,
           hpB.1.symm.trans hpΩ.1,
           hpB.2.1.symm.trans hpΩ.2.1⟩

  
  obtain ⟨hTetBary, hStaticPrism, hSlabPaste⟩ := tet_bary_and_static_prism_slab_glue

  obtain ⟨hΩ_hi_ne, hΩ_len, _, hΩ_lo_det, _, hΩ_lo_pw, _, hΩ_lo_cov, _⟩ := hPaired_Ω
  have hΩ_lo_ne : tris_Ω_lo ≠ [] := by
    intro hnil
    have hpos : 0 < tris_Ω_hi.length := List.length_pos_of_ne_nil hΩ_hi_ne
    rw [hΩ_len, hnil] at hpos
    simp at hpos

  obtain ⟨L_collar_Ω, _hColΩ_ne, hColΩ_det, hColΩ_part1, hColΩ_part2, hColΩ_id⟩ :=
    hStaticPrism Ω_k tris_Ω_lo z_0 z_lo hΩ_lo_ne hΩ_lo_det hΩ_lo_pw hΩ_lo_cov hz_0_lt_lo

  
  have hPaired_Blo_id : IsPairedTri2D B_k dom_B_lo dom_B_lo id id := by
    obtain ⟨hBlo_ne, _, hBlo_det, _, hBlo_pw, _, hBlo_cov, _⟩ := hPaired_Blo
    refine ⟨hBlo_ne, rfl, hBlo_det, hBlo_det, hBlo_pw, hBlo_pw, hBlo_cov, hBlo_cov,
      fun _ hp => hp, fun _ hp => hp, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
    intro r _ _d _u α β γ _ _ _ _
    exact ⟨rfl, rfl⟩

  let apex_col : R3 := liftPt2D (v_k 2 - 2 * ε₁) c_k
  have hapex_col_in : (apex_col 0, apex_col 1) ∈ B_k_open ∧ z_0 < apex_col 2 ∧ apex_col 2 < z_lo := by
    rw [hLiftPair, hLift2]
    refine ⟨⟨?_, ?_⟩, by dsimp only [z_0]; linarith, by dsimp only [z_lo]; linarith⟩
    · simp only [sub_self, zero_mul, add_zero, abs_zero]; exact hρd
    · simp only [sub_self, zero_mul, add_zero, abs_zero]; exact hρn

  have hSeam_col : ∀ p ∈ B_k \ B_k_open,
      (id : R3 → R3) (liftPt2D z_0 p) = liftPt2D z_0 (id p) ∧
      (id : R3 → R3) (liftPt2D z_0 p) = liftPt2D z_0 (id p) ∧
      (id : R3 → R3) (liftPt2D z_lo p) = liftPt2D z_lo (hk_inv p) ∧
      (id : R3 → R3) (liftPt2D z_lo p) = liftPt2D z_lo (hk p) := by
    intro p hp
    obtain ⟨hhk, hhk_inv, _, _⟩ := hSeam2D p hp
    exact ⟨rfl, rfl, congrArg (liftPt2D z_lo) hhk_inv.symm, congrArg (liftPt2D z_lo) hhk.symm⟩

  have hWall_col : ∀ k : Fin 6,
      let s_lo := (vboxBdrySegs c_k d_k ρ_d ρ_n aL_lo aR_lo)[k.val]'(by simp [vboxBdrySegs])
      ∀ pair ∈ vboxWall2Tris z_0 z_lo s_lo.1 s_lo.2 s_lo.1 s_lo.2
          s_lo.1 s_lo.2 s_lo.1 s_lo.2 s_lo.1 s_lo.2,
        ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
          (id : R3 → R3) (α • pair.1.1 + β • pair.1.2.1 + γ • pair.1.2.2) =
            α • pair.2.1 + β • pair.2.2.1 + γ • pair.2.2.2 ∧
          (id : R3 → R3) (α • pair.2.1 + β • pair.2.2.1 + γ • pair.2.2.2) =
            α • pair.1.1 + β • pair.1.2.1 + γ • pair.1.2.2 := by
    intro k s_lo pair hpair α β γ _ _ _ _
    unfold vboxWall2Tris at hpair
    split_ifs at hpair <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair <;>
      rcases hpair with rfl | rfl <;> exact ⟨rfl, rfl⟩

  obtain ⟨L_collar_B, Φ_col_B, Φ_col_B_inv,
      hColB_ne, hColB_det, hColB_part1, hColB_part2, hColB_aff1, hColB_aff2,
      hColB_ends, hColB_seam, _hColB_ray⟩ :=
    rotated_box_radial_cone_partition_and_bijection hTetBary
      c_k d_k ρ_d ρ_n z_0 z_lo apex_col apex_col
      aL_lo aR_lo aL_lo aR_lo
      dom_B_lo dom_B_lo dom_B_lo tgt_B_lo
      id id hk_inv hk id id
      hdk hρd hρn hz_0_lt_lo hapex_col_in hapex_col_in
      haL_lo haR_lo haL_lo haR_lo
      hPaired_Blo_id hPaired_Blo hSeam_col hWall_col

  obtain ⟨Φ_col, Φ_col_inv, hSlab_col, hCol_on_B, hCol_on_Ω⟩ :=
    hSlabPaste R₀ z_0 z_lo c_k d_k ρ_d ρ_n
      L_collar_B L_collar_Ω Φ_col_B Φ_col_B_inv id id
      hR₀ hz_0_lt_lo hdk hρd hρn hBk_in
      hColB_ne hColB_det hColB_part1 hColB_part2 hColB_aff1 hColB_aff2
      hColΩ_det hColΩ_part1 hColΩ_part2
      (fun p hp x _ => (hColΩ_id p hp x).1)
      (fun p hp y _ => (hColΩ_id p hp y).2)
      hColB_seam
      (fun _ _ _ _ _ => ⟨rfl, rfl⟩)

  
  have hv_k_in : (v_k 0, v_k 1) ∈ B_k_open ∧ z_lo < v_k 2 ∧ v_k 2 < z_hi₁ := by
    refine ⟨⟨?_, ?_⟩, by dsimp only [z_lo]; linarith, by dsimp only [z_hi₁]; linarith⟩
    · dsimp only [c_k]; simp only [sub_self, zero_mul, add_zero, abs_zero]; exact hρd
    · dsimp only [c_k]; simp only [sub_self, zero_mul, add_zero, abs_zero]; exact hρn

  let m_k : ℝ × ℝ := (1 / 2 : ℝ) • aL_lo + (1 / 2 : ℝ) • aR_lo
  let p_k_star : R3 := liftPt2D (v_k 2) m_k
  have hp_star_in : (p_k_star 0, p_k_star 1) ∈ B_k_open ∧ z_lo < p_k_star 2 ∧ p_k_star 2 < z_hi₁ := by
    rw [hLiftPair, hLift2]
    refine ⟨⟨?_, ?_⟩, by dsimp only [z_lo]; linarith, by dsimp only [z_hi₁]; linarith⟩
    · have hmu : (m_k.1 - c_k.1) * d_k.1 + (m_k.2 - c_k.2) * d_k.2 =
          (1 / 2 : ℝ) * ((aL_lo.1 - c_k.1) * d_k.1 + (aL_lo.2 - c_k.2) * d_k.2) +
          (1 / 2 : ℝ) * ((aR_lo.1 - c_k.1) * d_k.1 + (aR_lo.2 - c_k.2) * d_k.2) := by
        dsimp only [m_k, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [hmu, haL_lo.1, haR_lo.1]
      have hzero : (1 / 2 : ℝ) * (-ρ_d) + (1 / 2 : ℝ) * ρ_d = 0 := by ring
      rw [hzero, abs_zero]
      exact hρd
    · have hmv : (m_k.1 - c_k.1) * n_k.1 + (m_k.2 - c_k.2) * n_k.2 =
          (1 / 2 : ℝ) * ((aL_lo.1 - c_k.1) * n_k.1 + (aL_lo.2 - c_k.2) * n_k.2) +
          (1 / 2 : ℝ) * ((aR_lo.1 - c_k.1) * n_k.1 + (aR_lo.2 - c_k.2) * n_k.2) := by
        dsimp only [m_k, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [hmv]
      have htri := abs_add_le
        ((1 / 2 : ℝ) * ((aL_lo.1 - c_k.1) * n_k.1 + (aL_lo.2 - c_k.2) * n_k.2))
        ((1 / 2 : ℝ) * ((aR_lo.1 - c_k.1) * n_k.1 + (aR_lo.2 - c_k.2) * n_k.2))
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at htri
      linarith [haL_lo.2, haR_lo.2]

  have hSeam_vc : ∀ p ∈ B_k \ B_k_open,
      Φ_Ω (liftPt2D z_lo p) = liftPt2D z_lo (hk_inv p) ∧
      Φ_Ω_inv (liftPt2D z_lo p) = liftPt2D z_lo (hk p) ∧
      Φ_Ω (liftPt2D z_hi₁ p) = liftPt2D z_hi₁ (gk_plus p) ∧
      Φ_Ω_inv (liftPt2D z_hi₁ p) = liftPt2D z_hi₁ (gk_plus_inv p) := by
    intro p hp
    obtain ⟨hhk, hhk_inv, hgk, hgk_inv⟩ := hSeam2D p hp
    obtain ⟨hΩ1, hΩ2, hΩ3, hΩ4⟩ := hEnds_ΦΩ p (hDiff_sub_Ω hp)
    exact ⟨hΩ1.trans (congrArg (liftPt2D z_lo) hhk_inv.symm),
           hΩ2.trans (congrArg (liftPt2D z_lo) hhk.symm),
           hΩ3.trans (congrArg (liftPt2D z_hi₁) hgk.symm),
           hΩ4.trans (congrArg (liftPt2D z_hi₁) hgk_inv.symm)⟩

  obtain ⟨L_vcone, Φ_vc, Φ_vc_inv,
      hVc_ne, hVc_det, hVc_part1, hVc_part2, hVc_aff1, hVc_aff2,
      hVc_ends, hVc_seam, hVc_ray⟩ :=
    rotated_box_radial_cone_partition_and_bijection hTetBary
      c_k d_k ρ_d ρ_n z_lo z_hi₁ v_k p_k_star
      aL_lo aR_lo aL_hi aR_hi
      dom_B_lo tgt_B_lo dom_B_hi tgt_B_hi
      hk_inv hk gk_plus gk_plus_inv Φ_Ω Φ_Ω_inv
      hdk hρd hρn hz_lo_lt_hi₁ hv_k_in hp_star_in
      haL_lo haR_lo haL_hi haR_hi
      hPaired_Blo hPaired_Bhi hSeam_vc (fun k => (hWall6 k).2.2.2.2)

  obtain ⟨Φ_mid, Φ_mid_inv, hSlab_mid, hMid_on_B, hMid_on_Ω⟩ :=
    hSlabPaste R₀ z_lo z_hi₁ c_k d_k ρ_d ρ_n
      L_vcone L_Ω_mid Φ_vc Φ_vc_inv Φ_Ω Φ_Ω_inv
      hR₀ hz_lo_lt_hi₁ hdk hρd hρn hBk_in
      hVc_ne hVc_det hVc_part1 hVc_part2 hVc_aff1 hVc_aff2
      hLΩ_det hLΩ_part1 hLΩ_part2 hLΩ_aff1 hLΩ_aff2
      hVc_seam hRim_ΦΩ

  
  refine ⟨L_collar_B ++ L_collar_Ω, L_vcone ++ L_Ω_mid,
    Φ_col, Φ_col_inv, Φ_mid, Φ_mid_inv, ψ₁, ψ₁_inv, hk_ext, hk_ext_inv,
    hPaired_ψ₁, hPaired_hk,
    fun p hp => ⟨(hOn_Bk p hp).1, (hOn_Bk p hp).2.2.1⟩,
    fun p hp => ⟨(hOn_Ωk p hp).1, (hOn_Ωk p hp).2.2.1⟩,
    hSlab_col, ?_, hSlab_mid, ?_,
    fun x hxΩ hz1 hz2 => (hMid_on_Ω x hxΩ hz1 hz2).1, ?_⟩
  · 
    intro p hp
    have hz0_in : z_0 ≤ (liftPt2D z_0 p) 2 ∧ (liftPt2D z_0 p) 2 ≤ z_lo := by
      rw [hLift2]; exact ⟨le_rfl, le_of_lt hz_0_lt_lo⟩
    have hzlo_in : z_0 ≤ (liftPt2D z_lo p) 2 ∧ (liftPt2D z_lo p) 2 ≤ z_lo := by
      rw [hLift2]; exact ⟨le_of_lt hz_0_lt_lo, le_rfl⟩
    rcases hSq_split p hp with hpB | hpΩ
    · have hp0B : ((liftPt2D z_0 p) 0, (liftPt2D z_0 p) 1) ∈ B_k := by rwa [hLiftPair]
      have hploB : ((liftPt2D z_lo p) 0, (liftPt2D z_lo p) 1) ∈ B_k := by rwa [hLiftPair]
      obtain ⟨he1, he2, he3, he4⟩ := hColB_ends p hpB
      obtain ⟨_, _, hhk, hhk_inv⟩ := hOn_Bk p hpB
      exact ⟨(hCol_on_B _ hp0B hz0_in.1 hz0_in.2).1.trans he1,
             (hCol_on_B _ hp0B hz0_in.1 hz0_in.2).2.trans he2,
             (hCol_on_B _ hploB hzlo_in.1 hzlo_in.2).1.trans
               (he3.trans (congrArg (liftPt2D z_lo) hhk_inv.symm)),
             (hCol_on_B _ hploB hzlo_in.1 hzlo_in.2).2.trans
               (he4.trans (congrArg (liftPt2D z_lo) hhk.symm))⟩
    · have hp0Ω : ((liftPt2D z_0 p) 0, (liftPt2D z_0 p) 1) ∈ Ω_k := by rwa [hLiftPair]
      have hploΩ : ((liftPt2D z_lo p) 0, (liftPt2D z_lo p) 1) ∈ Ω_k := by rwa [hLiftPair]
      obtain ⟨_, _, hhk, hhk_inv⟩ := hOn_Ωk p hpΩ
      exact ⟨(hCol_on_Ω _ hp0Ω hz0_in.1 hz0_in.2).1,
             (hCol_on_Ω _ hp0Ω hz0_in.1 hz0_in.2).2,
             (hCol_on_Ω _ hploΩ hzlo_in.1 hzlo_in.2).1.trans
               (congrArg (liftPt2D z_lo) hhk_inv.symm),
             (hCol_on_Ω _ hploΩ hzlo_in.1 hzlo_in.2).2.trans
               (congrArg (liftPt2D z_lo) hhk.symm)⟩
  · 
    intro p hp
    have hzlo_in : z_lo ≤ (liftPt2D z_lo p) 2 ∧ (liftPt2D z_lo p) 2 ≤ z_hi₁ := by
      rw [hLift2]; exact ⟨le_rfl, le_of_lt hz_lo_lt_hi₁⟩
    have hzhi_in : z_lo ≤ (liftPt2D z_hi₁ p) 2 ∧ (liftPt2D z_hi₁ p) 2 ≤ z_hi₁ := by
      rw [hLift2]; exact ⟨le_of_lt hz_lo_lt_hi₁, le_rfl⟩
    rcases hSq_split p hp with hpB | hpΩ
    · have hploB : ((liftPt2D z_lo p) 0, (liftPt2D z_lo p) 1) ∈ B_k := by rwa [hLiftPair]
      have hphiB : ((liftPt2D z_hi₁ p) 0, (liftPt2D z_hi₁ p) 1) ∈ B_k := by rwa [hLiftPair]
      obtain ⟨he1, he2, he3, he4⟩ := hVc_ends p hpB
      obtain ⟨hψ, hψ_inv, hhk, hhk_inv⟩ := hOn_Bk p hpB
      exact ⟨(hMid_on_B _ hploB hzlo_in.1 hzlo_in.2).1.trans
               (he1.trans (congrArg (liftPt2D z_lo) hhk_inv.symm)),
             (hMid_on_B _ hploB hzlo_in.1 hzlo_in.2).2.trans
               (he2.trans (congrArg (liftPt2D z_lo) hhk.symm)),
             (hMid_on_B _ hphiB hzhi_in.1 hzhi_in.2).1.trans
               (he3.trans (congrArg (liftPt2D z_hi₁) hψ.symm)),
             (hMid_on_B _ hphiB hzhi_in.1 hzhi_in.2).2.trans
               (he4.trans (congrArg (liftPt2D z_hi₁) hψ_inv.symm))⟩
    · have hploΩ : ((liftPt2D z_lo p) 0, (liftPt2D z_lo p) 1) ∈ Ω_k := by rwa [hLiftPair]
      have hphiΩ : ((liftPt2D z_hi₁ p) 0, (liftPt2D z_hi₁ p) 1) ∈ Ω_k := by rwa [hLiftPair]
      obtain ⟨hΩ1, hΩ2, hΩ3, hΩ4⟩ := hEnds_ΦΩ p hpΩ
      obtain ⟨hψ, hψ_inv, hhk, hhk_inv⟩ := hOn_Ωk p hpΩ
      exact ⟨(hMid_on_Ω _ hploΩ hzlo_in.1 hzlo_in.2).1.trans
               (hΩ1.trans (congrArg (liftPt2D z_lo) hhk_inv.symm)),
             (hMid_on_Ω _ hploΩ hzlo_in.1 hzlo_in.2).2.trans
               (hΩ2.trans (congrArg (liftPt2D z_lo) hhk.symm)),
             (hMid_on_Ω _ hphiΩ hzhi_in.1 hzhi_in.2).1.trans
               (hΩ3.trans (congrArg (liftPt2D z_hi₁) hψ.symm)),
             (hMid_on_Ω _ hphiΩ hzhi_in.1 hzhi_in.2).2.trans
               (hΩ4.trans (congrArg (liftPt2D z_hi₁) hψ_inv.symm))⟩
  · 
    rw [hSCone]
    have hMid_lids_B : ∀ p ∈ B_k,
        Φ_mid (liftPt2D z_lo p) = liftPt2D z_lo (hk_inv p) ∧
        Φ_mid (liftPt2D z_hi₁ p) = liftPt2D z_hi₁ (gk_plus p) := by
      intro p hpB
      have hploB : ((liftPt2D z_lo p) 0, (liftPt2D z_lo p) 1) ∈ B_k := by rwa [hLiftPair]
      have hphiB : ((liftPt2D z_hi₁ p) 0, (liftPt2D z_hi₁ p) 1) ∈ B_k := by rwa [hLiftPair]
      have hzlo_in : z_lo ≤ (liftPt2D z_lo p) 2 ∧ (liftPt2D z_lo p) 2 ≤ z_hi₁ := by
        rw [hLift2]; exact ⟨le_rfl, le_of_lt hz_lo_lt_hi₁⟩
      have hzhi_in : z_lo ≤ (liftPt2D z_hi₁ p) 2 ∧ (liftPt2D z_hi₁ p) 2 ≤ z_hi₁ := by
        rw [hLift2]; exact ⟨le_of_lt hz_lo_lt_hi₁, le_rfl⟩
      obtain ⟨he1, _, he3, _⟩ := hVc_ends p hpB
      exact ⟨(hMid_on_B _ hploB hzlo_in.1 hzlo_in.2).1.trans he1,
             (hMid_on_B _ hphiB hzhi_in.1 hzhi_in.2).1.trans he3⟩
    have hMid_ray : ∀ b : R3, (b 0, b 1) ∈ B_k → z_lo ≤ b 2 → b 2 ≤ z_hi₁ →
        ((b 0, b 1) ∈ B_k \ B_k_open ∨ b 2 = z_lo ∨ b 2 = z_hi₁) →
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          Φ_mid ((1 - t) • v_k + t • b) = (1 - t) • p_k_star + t • Φ_mid b := by
      intro b hb_Bk hb_z1 hb_z2 hb_bdry t ht
      let w : R3 := (1 - t) • v_k + t • b
      have hw0 : w 0 = (1 - t) * v_k 0 + t * b 0 := by simp [w]
      have hw1 : w 1 = (1 - t) * v_k 1 + t * b 1 := by simp [w]
      have hw2 : w 2 = (1 - t) * v_k 2 + t * b 2 := by simp [w]
      have hw_Bk : (w 0, w 1) ∈ B_k := by
        constructor
        · have hu : (w 0 - c_k.1) * d_k.1 + (w 1 - c_k.2) * d_k.2 =
              t * ((b 0 - c_k.1) * d_k.1 + (b 1 - c_k.2) * d_k.2) := by
            rw [hw0, hw1]; dsimp only [c_k]; ring
          rw [hu, abs_mul, abs_of_nonneg ht.1]
          nlinarith [hb_Bk.1, ht.2, abs_nonneg ((b 0 - c_k.1) * d_k.1 + (b 1 - c_k.2) * d_k.2)]
        · have hv : (w 0 - c_k.1) * n_k.1 + (w 1 - c_k.2) * n_k.2 =
              t * ((b 0 - c_k.1) * n_k.1 + (b 1 - c_k.2) * n_k.2) := by
            rw [hw0, hw1]; dsimp only [c_k]; ring
          rw [hv, abs_mul, abs_of_nonneg ht.1]
          nlinarith [hb_Bk.2, ht.2, abs_nonneg ((b 0 - c_k.1) * n_k.1 + (b 1 - c_k.2) * n_k.2)]
      have hw_z1 : z_lo ≤ w 2 := by
        rw [hw2]; dsimp only [z_lo] at hb_z1 ⊢; nlinarith [ht.1, ht.2]
      have hw_z2 : w 2 ≤ z_hi₁ := by
        rw [hw2]; dsimp only [z_hi₁] at hb_z2 ⊢; nlinarith [ht.1, ht.2]
      change Φ_mid w = (1 - t) • p_k_star + t • Φ_mid b
      rw [(hMid_on_B w hw_Bk hw_z1 hw_z2).1, (hMid_on_B b hb_Bk hb_z1 hb_z2).1]
      exact hVc_ray b hb_Bk hb_z1 hb_z2 hb_bdry t ht
    exact vertex_cone_perimeter_flattening_3d v_k ε₁ d_k ρ_d ρ_n
      (polyChainSet2D γ_lo₁) (polyChainSet2D γ_hi₁)
      aL_lo aR_lo aL_hi aR_hi hk_inv gk_plus Φ_mid Φ_Ω
      hε₁ hdk hρd hρn haL_lo haR_lo haL_hi haR_hi
      hγlo_sub hγhi_sub hImg_hk_inv hImg_gk_plus
      hMid_lids_B
      (fun x hxB hz1 hz2 => (hMid_on_Ω x (hDiff_sub_Ω hxB) hz1 hz2).1)
      (fun k pair hpair α β γ hα hβ hγ hsum =>
        ((hWall6 k).2.2.2.2 pair hpair α β γ hα hβ hγ hsum).1)
      hMid_ray

