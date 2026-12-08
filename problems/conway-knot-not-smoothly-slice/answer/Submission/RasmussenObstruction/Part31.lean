import ChallengeDeps
import Mathlib
import Submission.Defs.RasmussenObstruction.Part

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem star_radial_rays_and_inner_chord_gp (R : ℕ) (X : ℕ → R3 × ℝ) (v₀ k : ℕ)
    (C : StarCollarData R X v₀ k)
    (hValidC : ValidStarCollarData R X v₀ k C) :
    ∃ d_sep : ℝ, StarInnerAndRayGeometry R X v₀ k C d_sep :=
by
  have hk_pos : 0 < k := by cases C.hk <;> omega
  have h2k_ge4 : 4 ≤ 2 * k := by cases C.hk <;> omega
  let tStar : ℝ := (X v₀).2
  let VStar : R3 := (X v₀).1
  let pStar : ℝ × ℝ := projXY VStar
  let r_mid : ℝ := C.ρ_out * C.r_ext
  let Q_star : Fin (2 * k) → R3 := fun s => plLevelPt X tStar (C.bdyEdges s)
  let W_pt : Fin (2 * k) → R3 := fun s => (1 - C.ρ_out) • VStar + C.ρ_out • Q_star s
  let Z_pt : Fin (2 * k) → R3 := fun s => (1 - C.ρ_in) • VStar + C.ρ_in • Q_star s
  let S_pt : ℕ → R3 := fun u => (1 - C.ρ_in / 2) • VStar + (C.ρ_in / 2) • (X u).1

  unfold ValidStarCollarData at hValidC
  dsimp only at hValidC
  rcases hValidC with ⟨hr_ext_pos, hρ_out_pos, hρ_out_lt, hρ_in_pos, hρ_in_lt,
    hDet, hFlatXY, hBdyInj, hBdyProps, hRunsProps, hRunsDisj, hStarLink,
    _hExt, _hBgLen, _hBg3, _hSurf, hRadBdy, hRadLink, _hRest⟩

  have hρ_in_lt_out : C.ρ_in < C.ρ_out := by linarith
  have hρ_out_lt_one : C.ρ_out < 1 := by linarith
  have hρ_in_lt_one : C.ρ_in < 1 := by linarith
  have hrmid_pos : 0 < r_mid := mul_pos hρ_out_pos hr_ext_pos

  
  let UnordStar : ℕ → ℕ → Prop := fun a b => triMemStar R v₀ a b ∨ triMemStar R v₀ b a

  have hTriDist : ∀ t ∈ hexPolarTriangles R, v₀ ∈ [t.1, t.2.1, t.2.2] →
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := by
    intro t ht hv
    have hpos := hDet t ht hv
    refine ⟨?_, ?_, ?_⟩
    · intro heq
      have h0 : det2XY (X t.1).1 (X t.2.1).1 (X t.2.2).1 = 0 := by
        rw [heq]; unfold det2XY; ring
      rw [h0, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    · intro heq
      have h0 : det2XY (X t.1).1 (X t.2.1).1 (X t.2.2).1 = 0 := by
        rw [heq]; unfold det2XY; ring
      rw [h0, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    · intro heq
      have h0 : det2XY (X t.1).1 (X t.2.1).1 (X t.2.2).1 = 0 := by
        rw [heq]; unfold det2XY; ring
      rw [h0, mul_zero] at hpos
      exact lt_irrefl 0 hpos

  have hLiftStar : ∀ (a b : ℕ) (w : ℝ × ℝ × ℝ),
      UnordStar a b → IsBarycentric3 w →
      (v₀ ≠ a ∧ v₀ ≠ b ∧ a ≠ b) ∧
      ∃ (t : ℕ × ℕ × ℕ) (w' : ℝ × ℝ × ℝ),
        t ∈ hexPolarTriangles R ∧
        v₀ ∈ [t.1, t.2.1, t.2.2] ∧
        IsBarycentric3 w' ∧
        (plEvalTri X t w').1 = w.1 • VStar + w.2.1 • (X a).1 + w.2.2 • (X b).1 ∧
        ∀ u : ℕ, plTriWeight t w' u =
          (if u = v₀ then w.1 else 0) + (if u = a then w.2.1 else 0) + (if u = b then w.2.2 else 0) := by
    intro a b ⟨w₀, w₁, w₂⟩ hstar ⟨hw0, hw1, hw2, hsum⟩
    rcases hstar with (ht | ht | ht) | (ht | ht | ht)
    · have hv : v₀ ∈ [(v₀, a, b).1, (v₀, a, b).2.1, (v₀, a, b).2.2] := by simp
      obtain ⟨hd1, hd2, hd3⟩ := hTriDist (v₀, a, b) ht hv
      refine ⟨⟨hd1, hd2, hd3⟩, (v₀, a, b), (w₀, w₁, w₂), ht, hv, ⟨hw0, hw1, hw2, hsum⟩, ?_, ?_⟩
      · simp only [plEvalTri, Prod.fst_add, Prod.smul_fst]; rfl
      · intro u; rfl
    · have hv : v₀ ∈ [(a, b, v₀).1, (a, b, v₀).2.1, (a, b, v₀).2.2] := by simp
      obtain ⟨hd1, hd2, hd3⟩ := hTriDist (a, b, v₀) ht hv
      refine ⟨⟨hd2.symm, hd3.symm, hd1⟩, (a, b, v₀), (w₁, w₂, w₀), ht, hv,
        ⟨hw1, hw2, hw0, by linarith⟩, ?_, ?_⟩
      · simp only [plEvalTri, Prod.fst_add, Prod.smul_fst]; dsimp only [VStar]; abel
      · intro u; unfold plTriWeight; dsimp only; ring
    · have hv : v₀ ∈ [(b, v₀, a).1, (b, v₀, a).2.1, (b, v₀, a).2.2] := by simp
      obtain ⟨hd1, hd2, hd3⟩ := hTriDist (b, v₀, a) ht hv
      refine ⟨⟨hd3, hd1.symm, hd2.symm⟩, (b, v₀, a), (w₂, w₀, w₁), ht, hv,
        ⟨hw2, hw0, hw1, by linarith⟩, ?_, ?_⟩
      · simp only [plEvalTri, Prod.fst_add, Prod.smul_fst]; dsimp only [VStar]; abel
      · intro u; unfold plTriWeight; dsimp only; ring
    · have hv : v₀ ∈ [(v₀, b, a).1, (v₀, b, a).2.1, (v₀, b, a).2.2] := by simp
      obtain ⟨hd1, hd2, hd3⟩ := hTriDist (v₀, b, a) ht hv
      refine ⟨⟨hd2, hd1, hd3.symm⟩, (v₀, b, a), (w₀, w₂, w₁), ht, hv,
        ⟨hw0, hw2, hw1, by linarith⟩, ?_, ?_⟩
      · simp only [plEvalTri, Prod.fst_add, Prod.smul_fst]; dsimp only [VStar]; abel
      · intro u; unfold plTriWeight; dsimp only; ring
    · have hv : v₀ ∈ [(b, a, v₀).1, (b, a, v₀).2.1, (b, a, v₀).2.2] := by simp
      obtain ⟨hd1, hd2, hd3⟩ := hTriDist (b, a, v₀) ht hv
      refine ⟨⟨hd3.symm, hd2.symm, hd1.symm⟩, (b, a, v₀), (w₂, w₁, w₀), ht, hv,
        ⟨hw2, hw1, hw0, by linarith⟩, ?_, ?_⟩
      · simp only [plEvalTri, Prod.fst_add, Prod.smul_fst]; dsimp only [VStar]; abel
      · intro u; unfold plTriWeight; dsimp only; ring
    · have hv : v₀ ∈ [(a, v₀, b).1, (a, v₀, b).2.1, (a, v₀, b).2.2] := by simp
      obtain ⟨hd1, hd2, hd3⟩ := hTriDist (a, v₀, b) ht hv
      refine ⟨⟨hd1.symm, hd3, hd2⟩, (a, v₀, b), (w₁, w₀, w₂), ht, hv,
        ⟨hw1, hw0, hw2, by linarith⟩, ?_, ?_⟩
      · simp only [plEvalTri, Prod.fst_add, Prod.smul_fst]; dsimp only [VStar]; abel
      · intro u; unfold plTriWeight; dsimp only; ring

  have hUnordDist : ∀ a b : ℕ, UnordStar a b → v₀ ≠ a ∧ v₀ ≠ b ∧ a ≠ b := by
    intro a b hst
    exact (hLiftStar a b (1, 0, 0) hst ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩).1

  have hWeightEq : ∀ (a₁ b₁ a₂ b₂ : ℕ) (w₁ w₂ : ℝ × ℝ × ℝ),
      UnordStar a₁ b₁ → IsBarycentric3 w₁ →
      UnordStar a₂ b₂ → IsBarycentric3 w₂ →
      projXY (w₁.1 • VStar + w₁.2.1 • (X a₁).1 + w₁.2.2 • (X b₁).1) =
        projXY (w₂.1 • VStar + w₂.2.1 • (X a₂).1 + w₂.2.2 • (X b₂).1) →
      w₁.1 = w₂.1 ∧
      ∀ u : ℕ,
        (if u = v₀ then w₁.1 else 0) + (if u = a₁ then w₁.2.1 else 0) + (if u = b₁ then w₁.2.2 else 0) =
        (if u = v₀ then w₂.1 else 0) + (if u = a₂ then w₂.2.1 else 0) + (if u = b₂ then w₂.2.2 else 0) := by
    intro a₁ b₁ a₂ b₂ w₁ w₂ hst₁ hb₁ hst₂ hb₂ hxy
    obtain ⟨⟨hv_a₁, hv_b₁, _⟩, t₁, w₁', ht₁, hv₁, hbw₁', hev₁, hwt₁⟩ := hLiftStar a₁ b₁ w₁ hst₁ hb₁
    obtain ⟨⟨hv_a₂, hv_b₂, _⟩, t₂, w₂', ht₂, hv₂, hbw₂', hev₂, hwt₂⟩ := hLiftStar a₂ b₂ w₂ hst₂ hb₂
    rw [← hev₁, ← hev₂] at hxy
    have hall : ∀ u : ℕ,
        (if u = v₀ then w₁.1 else 0) + (if u = a₁ then w₁.2.1 else 0) + (if u = b₁ then w₁.2.2 else 0) =
        (if u = v₀ then w₂.1 else 0) + (if u = a₂ then w₂.2.1 else 0) + (if u = b₂ then w₂.2.2 else 0) := by
      intro u
      rw [← hwt₁ u, ← hwt₂ u]
      exact hFlatXY t₁ ht₁ hv₁ w₁' hbw₁' t₂ ht₂ hv₂ w₂' hbw₂' hxy u
    refine ⟨?_, hall⟩
    have hv0 := hall v₀
    simp only [↓reduceIte, hv_a₁, hv_b₁, hv_a₂, hv_b₂, add_zero] at hv0
    exact hv0

  
  let α_bdy : Fin (2 * k) → ℝ := fun s =>
    (tStar - (X (C.bdyEdges s).2).2) / ((X (C.bdyEdges s).1).2 - (X (C.bdyEdges s).2).2)

  have hα_bdy : ∀ s : Fin (2 * k),
      0 < α_bdy s ∧ α_bdy s < 1 ∧ 0 < 1 - α_bdy s ∧
      Q_star s = α_bdy s • (X (C.bdyEdges s).1).1 + (1 - α_bdy s) • (X (C.bdyEdges s).2).1 := by
    intro s
    obtain ⟨_, _, _, _, hhi, hlo⟩ := hBdyProps s
    have hnum : 0 < tStar - (X (C.bdyEdges s).2).2 := by linarith
    have hden : 0 < (X (C.bdyEdges s).1).2 - (X (C.bdyEdges s).2).2 := by linarith
    have hα_pos : 0 < α_bdy s := div_pos hnum hden
    have hα_lt : α_bdy s < 1 := (div_lt_one hden).mpr (by linarith)
    exact ⟨hα_pos, hα_lt, by linarith, rfl⟩

  have hBdyStar : ∀ s : Fin (2 * k), UnordStar (C.bdyEdges s).1 (C.bdyEdges s).2 := by
    intro s
    let j : Fin k := ⟨s.val / 2, by omega⟩
    rcases hStarLink j with ⟨_, _, hlow0, hlowL, _, _, htriIn, htriOut, _, _, _⟩
    by_cases hpar : s.val % 2 = 0
    · left
      have hs_eq : (⟨2 * j.val, by omega⟩ : Fin (2 * k)) = s := by
        apply Fin.ext; dsimp [j]; omega
      rw [hlow0, hs_eq] at htriIn
      exact htriIn
    · right
      have hs_eq : (⟨2 * j.val + 1, by omega⟩ : Fin (2 * k)) = s := by
        apply Fin.ext; dsimp [j]; omega
      rw [hlowL, hs_eq] at htriOut
      exact htriOut

  let P_ray : Fin (2 * k) → ℝ → R3 := fun s ρ => (1 - ρ) • VStar + ρ • Q_star s
  let w_ray : Fin (2 * k) → ℝ → ℝ × ℝ × ℝ := fun s ρ =>
    (1 - ρ, ρ * α_bdy s, ρ * (1 - α_bdy s))

  have hPrayEq : ∀ (s : Fin (2 * k)) (ρ : ℝ),
      P_ray s ρ = (w_ray s ρ).1 • VStar + (w_ray s ρ).2.1 • (X (C.bdyEdges s).1).1 +
        (w_ray s ρ).2.2 • (X (C.bdyEdges s).2).1 := by
    intro s ρ
    dsimp only [P_ray, w_ray]
    rw [(hα_bdy s).2.2.2]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

  have hWrayBary : ∀ (s : Fin (2 * k)) (ρ : ℝ), 0 ≤ ρ → ρ ≤ 1 → IsBarycentric3 (w_ray s ρ) := by
    intro s ρ h0 h1
    obtain ⟨hα0, _, h1α0, _⟩ := hα_bdy s
    exact ⟨by linarith, mul_nonneg h0 (le_of_lt hα0), mul_nonneg h0 (le_of_lt h1α0),
      by dsimp [w_ray]; ring⟩

  have hRayInj : ∀ (s₁ s₂ : Fin (2 * k)) (ρ₁ ρ₂ : ℝ),
      0 < ρ₁ → ρ₁ ≤ 1 → 0 < ρ₂ → ρ₂ ≤ 1 →
      projXY (P_ray s₁ ρ₁) = projXY (P_ray s₂ ρ₂) → s₁ = s₂ ∧ ρ₁ = ρ₂ := by
    intro s₁ s₂ ρ₁ ρ₂ hρ₁0 hρ₁1 hρ₂0 hρ₂1 hxy
    rw [hPrayEq s₁ ρ₁, hPrayEq s₂ ρ₂] at hxy
    obtain ⟨hw0_eq, hall⟩ := hWeightEq _ _ _ _ (w_ray s₁ ρ₁) (w_ray s₂ ρ₂)
      (hBdyStar s₁) (hWrayBary s₁ ρ₁ (le_of_lt hρ₁0) hρ₁1)
      (hBdyStar s₂) (hWrayBary s₂ ρ₂ (le_of_lt hρ₂0) hρ₂1) hxy
    have hρ_eq : ρ₁ = ρ₂ := by dsimp [w_ray] at hw0_eq; linarith
    obtain ⟨hv_a₁, hv_b₁, ha₁_b₁⟩ := hUnordDist _ _ (hBdyStar s₁)
    obtain ⟨_, _, _, _, hhi₁, hlo₁⟩ := hBdyProps s₁
    obtain ⟨_, _, _, _, hhi₂, hlo₂⟩ := hBdyProps s₂
    obtain ⟨hα₁_pos, _, h1α₁_pos, _⟩ := hα_bdy s₁
    have he1_eq : (C.bdyEdges s₁).1 = (C.bdyEdges s₂).1 := by
      have hu := hall (C.bdyEdges s₁).1
      have hne_v : (C.bdyEdges s₁).1 ≠ v₀ := hv_a₁.symm
      have hne_b₂ : (C.bdyEdges s₁).1 ≠ (C.bdyEdges s₂).2 := by
        intro heq; rw [heq] at hhi₁; linarith
      simp only [hne_v, ↓reduceIte, ha₁_b₁, hne_b₂, zero_add, add_zero] at hu
      by_cases he : (C.bdyEdges s₁).1 = (C.bdyEdges s₂).1
      · exact he
      · simp only [he, ↓reduceIte] at hu
        have hpos : 0 < (w_ray s₁ ρ₁).2.1 := mul_pos hρ₁0 hα₁_pos
        linarith
    have he2_eq : (C.bdyEdges s₁).2 = (C.bdyEdges s₂).2 := by
      have hu := hall (C.bdyEdges s₁).2
      have hne_v : (C.bdyEdges s₁).2 ≠ v₀ := hv_b₁.symm
      have hne_a₁ : (C.bdyEdges s₁).2 ≠ (C.bdyEdges s₁).1 := ha₁_b₁.symm
      have hne_a₂ : (C.bdyEdges s₁).2 ≠ (C.bdyEdges s₂).1 := by
        intro heq; rw [heq] at hlo₁; linarith
      simp only [hne_v, hne_a₁, hne_a₂, ↓reduceIte, zero_add] at hu
      by_cases he : (C.bdyEdges s₁).2 = (C.bdyEdges s₂).2
      · exact he
      · simp only [he, ↓reduceIte] at hu
        have hpos : 0 < (w_ray s₁ ρ₁).2.2 := mul_pos hρ₁0 h1α₁_pos
        linarith
    exact ⟨hBdyInj (Prod.ext he1_eq he2_eq), hρ_eq⟩

  have hWZ_ne : ∀ s : Fin (2 * k), projXY (W_pt s) ≠ projXY (Z_pt s) := by
    intro s heq
    have h := (hRayInj s s C.ρ_out C.ρ_in hρ_out_pos (le_of_lt hρ_out_lt_one)
      hρ_in_pos (le_of_lt hρ_in_lt_one) heq).2
    linarith

  have hZ_inj : ∀ s₁ s₂ : Fin (2 * k), projXY (Z_pt s₁) = projXY (Z_pt s₂) → s₁ = s₂ := by
    intro s₁ s₂ heq
    exact (hRayInj s₁ s₂ C.ρ_in C.ρ_in hρ_in_pos (le_of_lt hρ_in_lt_one)
      hρ_in_pos (le_of_lt hρ_in_lt_one) heq).1

  have hRaySeg : ∀ (s : Fin (2 * k)) (x : ℝ × ℝ),
      x ∈ segment ℝ (projXY (Z_pt s)) (projXY (W_pt s)) →
      ∃ (a b : ℕ) (w : ℝ × ℝ × ℝ),
        UnordStar a b ∧ IsBarycentric3 w ∧
        w.1 ≤ 1 - C.ρ_in ∧ (w.1 = 1 - C.ρ_in → x = projXY (Z_pt s)) ∧
        x = projXY (w.1 • VStar + w.2.1 • (X a).1 + w.2.2 • (X b).1) := by
    intro s x hx
    rw [segment_eq_image] at hx
    rcases hx with ⟨τ, ⟨hτ0, hτ1⟩, rfl⟩
    let ρ : ℝ := (1 - τ) * C.ρ_in + τ * C.ρ_out
    have hρ_ge : C.ρ_in ≤ ρ := by dsimp [ρ]; nlinarith
    have hρ_le : ρ ≤ C.ρ_out := by dsimp [ρ]; nlinarith
    refine ⟨(C.bdyEdges s).1, (C.bdyEdges s).2, w_ray s ρ,
      hBdyStar s, hWrayBary s ρ (by linarith) (by linarith),
      by dsimp [w_ray]; linarith, ?_, ?_⟩
    · intro hw1
      dsimp only [w_ray] at hw1
      have hτ_eq : τ = 0 := by dsimp [ρ] at hw1; nlinarith
      simp [hτ_eq]
    · rw [← hPrayEq s ρ]
      ext <;> simp only [projXY, P_ray, Z_pt, W_pt, ρ, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

  let I_full : Fin (2 * k) → Set (ℝ × ℝ) := fun s =>
    segment ℝ (projXY (Z_pt s)) (projXY (Q_star s))

  have hIfull_disj : ∀ s₁ s₂ : Fin (2 * k), s₁ ≠ s₂ →
      ∀ x ∈ I_full s₁, ∀ y ∈ I_full s₂, x ≠ y := by
    intro s₁ s₂ hne x hx y hy hxy
    dsimp only [I_full] at hx hy
    rw [segment_eq_image] at hx hy
    rcases hx with ⟨τ₁, ⟨hτ₁0, hτ₁1⟩, rfl⟩
    rcases hy with ⟨τ₂, ⟨hτ₂0, hτ₂1⟩, rfl⟩
    let ρ₁ : ℝ := (1 - τ₁) * C.ρ_in + τ₁
    let ρ₂ : ℝ := (1 - τ₂) * C.ρ_in + τ₂
    have hρ₁0 : 0 < ρ₁ := by dsimp [ρ₁]; nlinarith
    have hρ₁1 : ρ₁ ≤ 1 := by dsimp [ρ₁]; nlinarith
    have hρ₂0 : 0 < ρ₂ := by dsimp [ρ₂]; nlinarith
    have hρ₂1 : ρ₂ ≤ 1 := by dsimp [ρ₂]; nlinarith
    have heq1 : (1 - τ₁) • projXY (Z_pt s₁) + τ₁ • projXY (Q_star s₁) = projXY (P_ray s₁ ρ₁) := by
      ext <;> simp only [projXY, P_ray, Z_pt, ρ₁, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
    have heq2 : (1 - τ₂) • projXY (Z_pt s₂) + τ₂ • projXY (Q_star s₂) = projXY (P_ray s₂ ρ₂) := by
      ext <;> simp only [projXY, P_ray, Z_pt, ρ₂, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
    dsimp only at hxy
    rw [heq1, heq2] at hxy
    exact hne (hRayInj s₁ s₂ ρ₁ ρ₂ hρ₁0 hρ₁1 hρ₂0 hρ₂1 hxy).1

  have hW_mem_Ifull : ∀ s : Fin (2 * k), projXY (W_pt s) ∈ I_full s := by
    intro s
    dsimp only [I_full]
    rw [segment_eq_image]
    let θ_W : ℝ := (C.ρ_out - C.ρ_in) / (1 - C.ρ_in)
    have hden_pos : 0 < 1 - C.ρ_in := by linarith
    have hden_ne : 1 - C.ρ_in ≠ 0 := ne_of_gt hden_pos
    have hθ0 : 0 ≤ θ_W := div_nonneg (by linarith) (le_of_lt hden_pos)
    have hθ1 : θ_W ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
    refine ⟨θ_W, ⟨hθ0, hθ1⟩, ?_⟩
    ext <;> simp only [projXY, Z_pt, W_pt, θ_W, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
      field_simp [hden_ne] <;> ring

  have hSubWZ : ∀ s : Fin (2 * k),
      segment ℝ (projXY (W_pt s)) (projXY (Z_pt s)) ⊆ I_full s := by
    intro s
    exact (convex_segment (projXY (Z_pt s)) (projXY (Q_star s))).segment_subset
      (hW_mem_Ifull s) (left_mem_segment ℝ _ _)

  have hSubWQ : ∀ s : Fin (2 * k),
      segment ℝ (projXY (W_pt s)) (projXY (Q_star s)) ⊆ I_full s := by
    intro s
    exact (convex_segment (projXY (Z_pt s)) (projXY (Q_star s))).segment_subset
      (hW_mem_Ifull s) (right_mem_segment ℝ _ _)

  have hPairMin : ∀ p : Fin (2 * k) × Fin (2 * k),
      ∃ d : ℝ, p.1 ≠ p.2 → 0 < d ∧ ∀ x ∈ I_full p.1, ∀ y ∈ I_full p.2, d ≤ dist x y := by
    intro p
    by_cases hne : p.1 = p.2
    · exact ⟨0, fun h => False.elim (h hne)⟩
    · have hc1 : IsCompact (I_full p.1) := by
        dsimp only [I_full]; rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop)
      have hc2 : IsCompact (I_full p.2) := by
        dsimp only [I_full]; rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop)
      have hne_prod : (I_full p.1 ×ˢ I_full p.2).Nonempty :=
        ⟨(projXY (Z_pt p.1), projXY (Z_pt p.2)),
          left_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩
      obtain ⟨z₀, hz₀_mem, hz₀_min⟩ :=
        (hc1.prod hc2).exists_isMinOn hne_prod continuous_dist.continuousOn
      refine ⟨dist z₀.1 z₀.2, fun _ => ⟨dist_pos.mpr (hIfull_disj p.1 p.2 hne z₀.1 hz₀_mem.1 z₀.2 hz₀_mem.2), ?_⟩⟩
      intro x hx y hy
      exact hz₀_min (Set.mk_mem_prod hx hy)

  let dPair : Fin (2 * k) × Fin (2 * k) → ℝ := fun p => Classical.choose (hPairMin p)
  have hdPair := fun p => Classical.choose_spec (hPairMin p)

  let offDiag : Finset (Fin (2 * k) × Fin (2 * k)) :=
    Finset.univ.filter (fun p => p.1 ≠ p.2)
  have hoffDiag_ne : offDiag.Nonempty := by
    refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
    simp only [offDiag, Finset.mem_filter, Finset.mem_univ, true_and]
    intro heq
    have hval : (0 : ℕ) = 1 := congrArg Fin.val heq
    omega

  let dVals : Finset ℝ := offDiag.image dPair
  have hdVals_ne : dVals.Nonempty := hoffDiag_ne.image dPair
  let d_sep : ℝ := dVals.min' hdVals_ne

  have hd_sep_pos : 0 < d_sep := by
    rw [Finset.lt_min'_iff]
    intro v hv
    simp only [dVals, offDiag, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rcases hv with ⟨p, hp_ne, rfl⟩
    exact (hdPair p hp_ne).1

  have hRaySep : ∀ s₁ s₂ : Fin (2 * k), s₁ ≠ s₂ →
      (∀ x ∈ segment ℝ (projXY (W_pt s₁)) (projXY (Z_pt s₁)),
        ∀ y ∈ segment ℝ (projXY (W_pt s₂)) (projXY (Z_pt s₂)), d_sep ≤ dist x y) ∧
      (∀ x ∈ segment ℝ (projXY (W_pt s₁)) (projXY (Z_pt s₁)),
        ∀ y ∈ segment ℝ (projXY (W_pt s₂)) (projXY (Q_star s₂)), d_sep ≤ dist x y) := by
    intro s₁ s₂ hne
    have hmem : dPair (s₁, s₂) ∈ dVals := by
      simp only [dVals, offDiag, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(s₁, s₂), hne, rfl⟩
    have hle : d_sep ≤ dPair (s₁, s₂) := Finset.min'_le dVals _ hmem
    have hmin := (hdPair (s₁, s₂) hne).2
    refine ⟨?_, ?_⟩
    · intro x hx y hy
      exact le_trans hle (hmin x (hSubWZ s₁ hx) y (hSubWZ s₂ hy))
    · intro x hx y hy
      exact le_trans hle (hmin x (hSubWZ s₁ hx) y (hSubWQ s₂ hy))

  
  have hWrapGetD : ∀ (a b : R3) (L : List R3),
      ([a] ++ L ++ [b]).length = L.length + 2 ∧
      ([a] ++ L ++ [b]).getD 0 0 = a ∧
      (∀ idx : ℕ, 0 < idx → idx ≤ L.length → ([a] ++ L ++ [b]).getD idx 0 = L.getD (idx - 1) 0) ∧
      ([a] ++ L ++ [b]).getD (L.length + 1) 0 = b := by
    intro a b L
    have hcons : [a] ++ L ++ [b] = a :: (L ++ [b]) := by simp
    refine ⟨by rw [hcons]; simp, by rw [hcons]; rfl, ?_, ?_⟩
    · intro idx h0 hle
      rcases idx with _ | m
      · omega
      · have hm : m < L.length := by omega
        have htot : m < (L ++ [b]).length := by simp; omega
        rw [hcons]
        change (L ++ [b]).getD m 0 = L.getD m 0
        rw [List.getD_eq_getElem _ 0 htot, List.getD_eq_getElem _ 0 hm,
          List.getElem_append_left hm]
    · rw [hcons]
      change (L ++ [b]).getD L.length 0 = b
      have htot : L.length < (L ++ [b]).length := by simp
      rw [List.getD_eq_getElem _ 0 htot, List.getElem_append_right (le_refl L.length)]
      simp

  have hMapGetD : ∀ (L : List ℕ) (idx : ℕ), idx < L.length →
      (L.map S_pt).getD idx 0 = S_pt (L.getD idx 0) := by
    intro L idx hidx
    have hmap : idx < (L.map S_pt).length := by simp [hidx]
    rw [List.getD_eq_getElem _ 0 hmap, List.getD_eq_getElem _ 0 hidx, List.getElem_map]

  have hGetDMem : ∀ {α : Type} (L : List α) (d : α) (idx : ℕ), idx < L.length →
      L.getD idx d ∈ L := by
    intro α L d idx hidx
    rw [List.getD_eq_getElem L d hidx]
    exact List.getElem_mem hidx

  have hGetDInj : ∀ (L : List ℕ), L.Nodup → ∀ i₁ < L.length, ∀ i₂ < L.length,
      L.getD i₁ 0 = L.getD i₂ 0 → i₁ = i₂ := by
    intro L hnd i₁ hi₁ i₂ hi₂ heq
    rw [List.getD_eq_getElem L 0 hi₁, List.getD_eq_getElem L 0 hi₂] at heq
    exact hnd.getElem_inj_iff.mp heq

  have hRevGetD : ∀ (L : List ℕ) (idx : ℕ), idx < L.length →
      L.reverse.getD idx 0 = L.getD (L.length - 1 - idx) 0 := by
    intro L idx hidx
    have hrev : idx < L.reverse.length := by simp [hidx]
    have hsub : L.length - 1 - idx < L.length := by omega
    rw [List.getD_eq_getElem _ 0 hrev, List.getD_eq_getElem _ 0 hsub, List.getElem_reverse]

  let Atlas : (Fin k → List R3) → (Fin k → Fin k) → Prop := fun chFn inOf =>
    let chChain := fun j : Fin k =>
      [Z_pt ⟨2 * (inOf j).val, by omega⟩] ++ chFn j ++ [Z_pt ⟨2 * j.val + 1, by omega⟩]
    Function.Bijective inOf ∧
    (∀ j : Fin k, 1 ≤ (chFn j).length) ∧
    (∀ j : Fin k, ∀ m < (chChain j).length,
      dist (projXY ((chChain j).getD m 0)) pStar ≤ (3 / 4) * r_mid) ∧
    ∃ (suppA suppB : Fin k → ℕ → ℕ) (wtA wtB : Fin k → ℕ → ℝ × ℝ × ℝ),
      (∀ j : Fin k, ∀ r : ℕ, r + 1 < (chChain j).length →
        let a := suppA j r
        let b := suppB j r
        let wA := wtA j r
        let wB := wtB j r
        UnordStar a b ∧
        IsBarycentric3 wA ∧ IsBarycentric3 wB ∧ wA ≠ wB ∧
        (chChain j).getD r 0 = wA.1 • VStar + wA.2.1 • (X a).1 + wA.2.2 • (X b).1 ∧
        (chChain j).getD (r + 1) 0 = wB.1 • VStar + wB.2.1 • (X a).1 + wB.2.2 • (X b).1 ∧
        (r = 0 → wA.1 = 1 - C.ρ_in ∧ 1 - C.ρ_in < wB.1) ∧
        (0 < r → r < (chFn j).length → 1 - C.ρ_in < wA.1 ∧ 1 - C.ρ_in < wB.1) ∧
        (r = (chFn j).length → 1 - C.ρ_in < wA.1 ∧ wB.1 = 1 - C.ρ_in) ∧
        (0 < wA.2.1 ∨ 0 < wB.2.1) ∧
        (0 < wA.2.2 ∨ 0 < wB.2.2)) ∧
      (∀ j : Fin k, ∀ m : ℕ, 0 < m → m ≤ (chFn j).length →
        wtA j m = (1, 0, 0) ∨ wtA j m = (1 - C.ρ_in / 2, C.ρ_in / 2, 0)) ∧
      (∀ j₁ j₂ : Fin k, ∀ m₁ m₂ : ℕ,
        0 < m₁ → m₁ ≤ (chFn j₁).length →
        0 < m₂ → m₂ ≤ (chFn j₂).length →
        wtA j₁ m₁ = (1, 0, 0) → wtA j₂ m₂ = (1, 0, 0) →
        j₁ = j₂ ∧ m₁ = m₂) ∧
      (∀ j₁ j₂ : Fin k, ∀ m₁ m₂ : ℕ,
        0 < m₁ → m₁ ≤ (chFn j₁).length →
        0 < m₂ → m₂ ≤ (chFn j₂).length →
        wtA j₁ m₁ = (1 - C.ρ_in / 2, C.ρ_in / 2, 0) →
        wtA j₂ m₂ = (1 - C.ρ_in / 2, C.ρ_in / 2, 0) →
        suppA j₁ m₁ = suppA j₂ m₂ →
        j₁ = j₂ ∧ m₁ = m₂) ∧
      (∀ j₁ j₂ : Fin k, ∀ r₁ r₂ : ℕ,
        r₁ + 1 < (chChain j₁).length → r₂ + 1 < (chChain j₂).length →
        ((suppA j₁ r₁ = suppA j₂ r₂ ∧ suppB j₁ r₁ = suppB j₂ r₂) ∨
         (suppA j₁ r₁ = suppB j₂ r₂ ∧ suppB j₁ r₁ = suppA j₂ r₂)) →
        j₁ = j₂ ∧ r₁ = r₂)

  
  let wtS : ℝ × ℝ × ℝ := (1 - C.ρ_in / 2, C.ρ_in / 2, 0)
  let wtS_swp : ℝ × ℝ × ℝ := (1 - C.ρ_in / 2, 0, C.ρ_in / 2)
  have hwtS_bary : IsBarycentric3 wtS :=
    ⟨by dsimp [wtS]; linarith, by dsimp [wtS]; linarith, le_rfl, by dsimp [wtS]; ring⟩
  have hwtS_swp_bary : IsBarycentric3 wtS_swp :=
    ⟨by dsimp [wtS_swp]; linarith, le_rfl, by dsimp [wtS_swp]; linarith, by dsimp [wtS_swp]; ring⟩

  let wtZ_std : Fin (2 * k) → ℝ × ℝ × ℝ := fun s =>
    (1 - C.ρ_in, C.ρ_in * α_bdy s, C.ρ_in * (1 - α_bdy s))
  let wtZ_swp : Fin (2 * k) → ℝ × ℝ × ℝ := fun s =>
    (1 - C.ρ_in, C.ρ_in * (1 - α_bdy s), C.ρ_in * α_bdy s)

  have hwtZ_std_props : ∀ s : Fin (2 * k),
      IsBarycentric3 (wtZ_std s) ∧
      0 < (wtZ_std s).2.1 ∧ 0 < (wtZ_std s).2.2 ∧
      Z_pt s = (wtZ_std s).1 • VStar + (wtZ_std s).2.1 • (X (C.bdyEdges s).1).1 +
        (wtZ_std s).2.2 • (X (C.bdyEdges s).2).1 := by
    intro s
    obtain ⟨hα0, _, h1α0, hQ⟩ := hα_bdy s
    refine ⟨hWrayBary s C.ρ_in (le_of_lt hρ_in_pos) (le_of_lt hρ_in_lt_one),
      mul_pos hρ_in_pos hα0, mul_pos hρ_in_pos h1α0, ?_⟩
    dsimp only [Z_pt, wtZ_std]
    rw [hQ]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

  have hwtZ_swp_props : ∀ s : Fin (2 * k),
      IsBarycentric3 (wtZ_swp s) ∧
      0 < (wtZ_swp s).2.1 ∧ 0 < (wtZ_swp s).2.2 ∧
      Z_pt s = (wtZ_swp s).1 • VStar + (wtZ_swp s).2.1 • (X (C.bdyEdges s).2).1 +
        (wtZ_swp s).2.2 • (X (C.bdyEdges s).1).1 := by
    intro s
    obtain ⟨hα0, _, h1α0, hQ⟩ := hα_bdy s
    refine ⟨⟨by linarith, mul_nonneg (le_of_lt hρ_in_pos) (le_of_lt h1α0),
        mul_nonneg (le_of_lt hρ_in_pos) (le_of_lt hα0), by dsimp [wtZ_swp]; ring⟩,
      mul_pos hρ_in_pos h1α0, mul_pos hρ_in_pos hα0, ?_⟩
    dsimp only [Z_pt, wtZ_swp]
    rw [hQ]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

  have hRunEngine : ∀ (isLow : Bool) (runs : Fin k → List ℕ)
      (chFn : Fin k → List R3) (inOf : Fin k → Fin k),
      let IsRunSide := fun u : ℕ => if isLow then (X u).2 < tStar else tStar < (X u).2
      let vSame := fun s : Fin (2 * k) => if isLow then (C.bdyEdges s).2 else (C.bdyEdges s).1
      Function.Bijective inOf →
      (∀ j : Fin k, chFn j = (runs j).map S_pt) →
      (∀ j : Fin k, 1 ≤ (runs j).length) →
      (∀ j : Fin k, (runs j).Nodup) →
      (∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → List.Disjoint (runs j₁) (runs j₂)) →
      (∀ j : Fin k, ∀ u ∈ runs j, u ∈ hexPolarLink R v₀ ∧ IsRunSide u) →
      (∀ j : Fin k, (runs j).getD 0 0 = vSame ⟨2 * (inOf j).val, by omega⟩) →
      (∀ j : Fin k, (runs j).getD ((runs j).length - 1) 0 = vSame ⟨2 * j.val + 1, by omega⟩) →
      (∀ j : Fin k, ∀ idx : ℕ, idx + 1 < (runs j).length →
        UnordStar ((runs j).getD idx 0) ((runs j).getD (idx + 1) 0)) →
      Atlas chFn inOf := by
    intro isLow runs chFn inOf IsRunSide vSame hBij hChEq hRLen hRNd hRDisj hRMem hFirst hLast hAdj
    let IsOppSide : ℕ → Prop := fun u => if isLow then tStar < (X u).2 else (X u).2 < tStar
    let vOpp : Fin (2 * k) → ℕ := fun s => if isLow then (C.bdyEdges s).1 else (C.bdyEdges s).2
    let wtZ_ori : Fin (2 * k) → ℝ × ℝ × ℝ := fun s => if isLow then wtZ_swp s else wtZ_std s
    let s_in : Fin k → Fin (2 * k) := fun j => ⟨2 * (inOf j).val, by omega⟩
    let s_out : Fin k → Fin (2 * k) := fun j => ⟨2 * j.val + 1, by omega⟩
    let chChain : Fin k → List R3 := fun j =>
      [Z_pt (s_in j)] ++ chFn j ++ [Z_pt (s_out j)]

    have hSideDisj : ∀ u : ℕ, IsRunSide u → IsOppSide u → False := by
      intro u h1 h2
      cases isLow <;> dsimp [IsRunSide, IsOppSide] at h1 h2 <;> linarith

    have hvOppSide : ∀ s : Fin (2 * k), IsOppSide (vOpp s) := by
      intro s
      obtain ⟨_, _, _, _, hhi, hlo⟩ := hBdyProps s
      cases isLow <;> dsimp [IsOppSide, vOpp] <;> assumption

    have hOriProps : ∀ s : Fin (2 * k),
        UnordStar (vSame s) (vOpp s) ∧
        IsBarycentric3 (wtZ_ori s) ∧
        (wtZ_ori s).1 = 1 - C.ρ_in ∧
        0 < (wtZ_ori s).2.1 ∧ 0 < (wtZ_ori s).2.2 ∧
        Z_pt s = (wtZ_ori s).1 • VStar + (wtZ_ori s).2.1 • (X (vSame s)).1 +
          (wtZ_ori s).2.2 • (X (vOpp s)).1 := by
      intro s
      cases isLow
      · dsimp only [vSame, vOpp, wtZ_ori, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hb, hp1, hp2, hZ⟩ := hwtZ_std_props s
        exact ⟨hBdyStar s, hb, rfl, hp1, hp2, hZ⟩
      · dsimp only [vSame, vOpp, wtZ_ori, ↓reduceIte]
        obtain ⟨hb, hp1, hp2, hZ⟩ := hwtZ_swp_props s
        exact ⟨(hBdyStar s).symm, hb, rfl, hp1, hp2, hZ⟩

    have hSameOppInj : ∀ s₁ s₂ : Fin (2 * k),
        vSame s₁ = vSame s₂ → vOpp s₁ = vOpp s₂ → s₁ = s₂ := by
      intro s₁ s₂ hs ho
      apply hBdyInj
      cases isLow
      · dsimp [vSame, vOpp] at hs ho; exact Prod.ext hs ho
      · dsimp [vSame, vOpp] at hs ho; exact Prod.ext ho hs

    have hChLen : ∀ j : Fin k, (chFn j).length = (runs j).length := by
      intro j; rw [hChEq j, List.length_map]

    have hChainLen : ∀ j : Fin k, (chChain j).length = (runs j).length + 2 := by
      intro j
      exact (hWrapGetD _ _ (chFn j)).1.trans (by rw [hChLen j])

    refine ⟨hBij, fun j => by rw [hChLen j]; exact hRLen j, ?_, ?_⟩
    · intro j m hm
      rw [hChainLen j] at hm
      obtain ⟨_, hw0, hwMid, hwEnd⟩ := hWrapGetD (Z_pt (s_in j)) (Z_pt (s_out j)) (chFn j)
      by_cases hm0 : m = 0
      · subst hm0
        change dist (projXY ((chChain j).getD 0 0)) pStar ≤ (3 / 4) * r_mid
        rw [hw0]
        exact (hRadBdy (s_in j)).2.2.2
      · by_cases hmle : m ≤ (runs j).length
        · have hmle' : m ≤ (chFn j).length := by rwa [hChLen j]
          change dist (projXY ((chChain j).getD m 0)) pStar ≤ (3 / 4) * r_mid
          rw [hwMid m (by omega) hmle', hChEq j, hMapGetD (runs j) (m - 1) (by omega)]
          exact hRadLink _ (hRMem j _ (hGetDMem (runs j) 0 (m - 1) (by omega))).1
        · have hm_end : m = (chFn j).length + 1 := by rw [hChLen j]; omega
          change dist (projXY ((chChain j).getD m 0)) pStar ≤ (3 / 4) * r_mid
          rw [hm_end, hwEnd]
          exact (hRadBdy (s_out j)).2.2.2
    · let suppA : Fin k → ℕ → ℕ := fun j r =>
        if r = 0 then (runs j).getD 0 0
        else if r < (runs j).length then (runs j).getD (r - 1) 0
        else (runs j).getD ((runs j).length - 1) 0
      let suppB : Fin k → ℕ → ℕ := fun j r =>
        if r = 0 then vOpp (s_in j)
        else if r < (runs j).length then (runs j).getD r 0
        else vOpp (s_out j)
      let wtA : Fin k → ℕ → ℝ × ℝ × ℝ := fun j r =>
        if r = 0 then wtZ_ori (s_in j) else wtS
      let wtB : Fin k → ℕ → ℝ × ℝ × ℝ := fun j r =>
        if r = 0 then wtS
        else if r < (runs j).length then wtS_swp
        else wtZ_ori (s_out j)

      refine ⟨suppA, suppB, wtA, wtB, ?_, ?_, ?_, ?_, ?_⟩
      · intro j r hr
        have hr_le : r ≤ (runs j).length := by rw [hChainLen j] at hr; omega
        have hlen_pos : 1 ≤ (runs j).length := hRLen j
        obtain ⟨_, hw0, hwMid, hwEnd⟩ := hWrapGetD (Z_pt (s_in j)) (Z_pt (s_out j)) (chFn j)
        by_cases hr0 : r = 0
        · subst hr0
          have hsA : suppA j 0 = (runs j).getD 0 0 := by simp only [suppA, ↓reduceIte]
          have hsB : suppB j 0 = vOpp (s_in j) := by simp only [suppB, ↓reduceIte]
          have hwA : wtA j 0 = wtZ_ori (s_in j) := by simp only [wtA, ↓reduceIte]
          have hwB : wtB j 0 = wtS := by simp only [wtB, ↓reduceIte]
          dsimp only
          rw [hsA, hsB, hwA, hwB]
          obtain ⟨hst, hbZ, hw1Z, hp1Z, hp2Z, hZeq⟩ := hOriProps (s_in j)
          rw [← hFirst j] at hst hZeq
          refine ⟨hst, hbZ, hwtS_bary, ?_, ?_, ?_, ?_, ?_, ?_, Or.inl hp1Z, Or.inl hp2Z⟩
          · intro heq
            have h1 : (wtZ_ori (s_in j)).1 = wtS.1 := congrArg Prod.fst heq
            rw [hw1Z] at h1; dsimp [wtS] at h1; linarith
          · exact hw0.trans hZeq
          · have h1le : 1 ≤ (chFn j).length := by rw [hChLen j]; exact hlen_pos
            change ([Z_pt (s_in j)] ++ chFn j ++ [Z_pt (s_out j)]).getD 1 0 = _
            rw [hwMid 1 zero_lt_one h1le, hChEq j, hMapGetD (runs j) 0 (by omega)]
            dsimp only [S_pt, wtS]
            ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          · intro _; exact ⟨hw1Z, by dsimp [wtS]; linarith⟩
          · intro h0; omega
          · intro h0; rw [hChLen j] at h0; omega
        · by_cases hr_lt : r < (runs j).length
          · have hsA : suppA j r = (runs j).getD (r - 1) 0 := by
              simp only [suppA, hr0, hr_lt, ↓reduceIte]
            have hsB : suppB j r = (runs j).getD r 0 := by
              simp only [suppB, hr0, hr_lt, ↓reduceIte]
            have hwA : wtA j r = wtS := by simp only [wtA, hr0, ↓reduceIte]
            have hwB : wtB j r = wtS_swp := by simp only [wtB, hr0, hr_lt, ↓reduceIte]
            dsimp only
            rw [hsA, hsB, hwA, hwB]
            have hadj_r : UnordStar ((runs j).getD (r - 1) 0) ((runs j).getD r 0) := by
              have heq_r : r - 1 + 1 = r := by omega
              have h := hAdj j (r - 1) (by omega)
              rwa [heq_r] at h
            refine ⟨hadj_r, hwtS_bary, hwtS_swp_bary, ?_, ?_, ?_, ?_, ?_, ?_,
              Or.inl (by dsimp [wtS]; linarith), Or.inr (by dsimp [wtS_swp]; linarith)⟩
            · intro heq
              have h2 : wtS.2.1 = wtS_swp.2.1 := congrArg (fun z => z.2.1) heq
              dsimp [wtS, wtS_swp] at h2; linarith
            · have hr_chle : r ≤ (chFn j).length := by rw [hChLen j]; omega
              change ([Z_pt (s_in j)] ++ chFn j ++ [Z_pt (s_out j)]).getD r 0 = _
              rw [hwMid r (by omega) hr_chle, hChEq j, hMapGetD (runs j) (r - 1) (by omega)]
              dsimp only [S_pt, wtS]
              ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
            · have hr1_chle : r + 1 ≤ (chFn j).length := by rw [hChLen j]; omega
              change ([Z_pt (s_in j)] ++ chFn j ++ [Z_pt (s_out j)]).getD (r + 1) 0 = _
              rw [hwMid (r + 1) (by omega) hr1_chle, Nat.add_sub_cancel, hChEq j,
                hMapGetD (runs j) r hr_lt]
              dsimp only [S_pt, wtS_swp]
              ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
            · intro h0; exact False.elim (hr0 h0)
            · intro _ _; dsimp [wtS, wtS_swp]; exact ⟨by linarith, by linarith⟩
            · intro heq; rw [hChLen j] at heq; omega
          · have hr_end : r = (runs j).length := by omega
            subst hr_end
            have hsA : suppA j (runs j).length = (runs j).getD ((runs j).length - 1) 0 := by
              simp only [suppA, hr0, lt_irrefl, ↓reduceIte]
            have hsB : suppB j (runs j).length = vOpp (s_out j) := by
              simp only [suppB, hr0, lt_irrefl, ↓reduceIte]
            have hwA : wtA j (runs j).length = wtS := by
              simp only [wtA, hr0, ↓reduceIte]
            have hwB : wtB j (runs j).length = wtZ_ori (s_out j) := by
              simp only [wtB, hr0, lt_irrefl, ↓reduceIte]
            dsimp only
            rw [hsA, hsB, hwA, hwB]
            obtain ⟨hst, hbZ, hw1Z, hp1Z, hp2Z, hZeq⟩ := hOriProps (s_out j)
            rw [← hLast j] at hst hZeq
            refine ⟨hst, hwtS_bary, hbZ, ?_, ?_, ?_, ?_, ?_, ?_, Or.inr hp1Z, Or.inr hp2Z⟩
            · intro heq
              have h1 : wtS.1 = (wtZ_ori (s_out j)).1 := congrArg Prod.fst heq
              rw [hw1Z] at h1; dsimp [wtS] at h1; linarith
            · have hr_chle : (runs j).length ≤ (chFn j).length := by rw [hChLen j]
              change ([Z_pt (s_in j)] ++ chFn j ++ [Z_pt (s_out j)]).getD (runs j).length 0 = _
              rw [hwMid (runs j).length (by omega) hr_chle, hChEq j,
                hMapGetD (runs j) ((runs j).length - 1) (by omega)]
              dsimp only [S_pt, wtS]
              ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
            · have htot : (runs j).length + 1 = (chFn j).length + 1 := by rw [hChLen j]
              change ([Z_pt (s_in j)] ++ chFn j ++ [Z_pt (s_out j)]).getD ((runs j).length + 1) 0 = _
              rw [htot, hwEnd]
              exact hZeq
            · intro h0; exact False.elim (hr0 h0)
            · intro _ hlt; rw [hChLen j] at hlt; exact False.elim ((lt_irrefl _) hlt)
            · intro _; exact ⟨by dsimp [wtS]; linarith, hw1Z⟩
      · intro j m hm0 _
        have hm_ne0 : m ≠ 0 := by omega
        right
        simp only [wtA, hm_ne0, ↓reduceIte]
        rfl
      · intro j₁ _ m₁ _ hm₁0 _ _ _ h1 _
        have hm₁_ne0 : m₁ ≠ 0 := by omega
        have hw1 : wtA j₁ m₁ = wtS := by simp only [wtA, hm₁_ne0, ↓reduceIte]
        change wtA j₁ m₁ = (1, 0, 0) at h1
        rw [hw1] at h1
        have hf : wtS.1 = (1 : ℝ) := congrArg Prod.fst h1
        dsimp [wtS] at hf; linarith
      · intro j₁ j₂ m₁ m₂ hm₁0 hm₁le hm₂0 hm₂le _ _ hsupp
        rw [hChLen j₁] at hm₁le
        rw [hChLen j₂] at hm₂le
        have hsA : ∀ (j : Fin k) (m : ℕ), 0 < m → m ≤ (runs j).length →
            suppA j m = (runs j).getD (m - 1) 0 := by
          intro j m h0 hle
          have hm_ne0 : m ≠ 0 := by omega
          simp only [suppA, hm_ne0, ↓reduceIte]
          split_ifs with hlt
          · rfl
          · have heq : m = (runs j).length := by omega
            rw [heq]
        rw [hsA j₁ m₁ hm₁0 hm₁le, hsA j₂ m₂ hm₂0 hm₂le] at hsupp
        have hmem₁ : (runs j₁).getD (m₁ - 1) 0 ∈ runs j₁ := hGetDMem (runs j₁) 0 (m₁ - 1) (by omega)
        have hmem₂ : (runs j₁).getD (m₁ - 1) 0 ∈ runs j₂ := by
          rw [hsupp]; exact hGetDMem (runs j₂) 0 (m₂ - 1) (by omega)
        have hj_eq : j₁ = j₂ := by
          by_contra hne
          exact hRDisj j₁ j₂ hne hmem₁ hmem₂
        subst hj_eq
        have hidx_eq := hGetDInj (runs j₁) (hRNd j₁) (m₁ - 1) (by omega) (m₂ - 1) (by omega) hsupp
        exact ⟨rfl, by omega⟩
      · intro j₁ j₂ r₁ r₂ hr₁ hr₂ hpair
        rw [hChainLen j₁] at hr₁
        rw [hChainLen j₂] at hr₂
        have hsA_mem : ∀ (j : Fin k) (r : ℕ), suppA j r ∈ runs j := by
          intro j r
          have hlen := hRLen j
          dsimp only [suppA]
          split_ifs with h0 hlt
          · exact hGetDMem (runs j) 0 0 (by omega)
          · exact hGetDMem (runs j) 0 (r - 1) (by omega)
          · exact hGetDMem (runs j) 0 ((runs j).length - 1) (by omega)
        have ha₁_run : IsRunSide (suppA j₁ r₁) := (hRMem j₁ _ (hsA_mem j₁ r₁)).2
        have ha₁_in_j₂ : suppA j₁ r₁ ∈ runs j₂ := by
          rcases hpair with ⟨ha, _⟩ | ⟨ha, _⟩
          · rw [ha]; exact hsA_mem j₂ r₂
          · dsimp only [suppB] at ha
            split_ifs at ha with h0 hlt
            · exfalso
              have hopp : IsOppSide (suppA j₁ r₁) := by rw [ha]; exact hvOppSide (s_in j₂)
              exact hSideDisj _ ha₁_run hopp
            · rw [ha]; exact hGetDMem (runs j₂) 0 r₂ hlt
            · exfalso
              have hopp : IsOppSide (suppA j₁ r₁) := by rw [ha]; exact hvOppSide (s_out j₂)
              exact hSideDisj _ ha₁_run hopp
        have hj_eq : j₁ = j₂ := by
          by_contra hne
          exact hRDisj j₁ j₂ hne (hsA_mem j₁ r₁) ha₁_in_j₂
        subst hj_eq
        refine ⟨rfl, ?_⟩
        have hlen_pos : 1 ≤ (runs j₁).length := hRLen j₁
        by_cases hint₁ : 0 < r₁ ∧ r₁ < (runs j₁).length
        · have hr₁_ne0 : r₁ ≠ 0 := by omega
          have hb₁_eq : suppB j₁ r₁ = (runs j₁).getD r₁ 0 := by
            simp only [suppB, hr₁_ne0, hint₁.2, ↓reduceIte]
          have hb₁_run : IsRunSide (suppB j₁ r₁) := by
            rw [hb₁_eq]
            exact (hRMem j₁ _ (hGetDMem (runs j₁) 0 r₁ hint₁.2)).2
          have hint₂ : 0 < r₂ ∧ r₂ < (runs j₁).length := by
            by_contra hnot₂
            have hopp₂ : IsOppSide (suppB j₁ r₂) := by
              by_cases h0 : r₂ = 0
              · have hb : suppB j₁ r₂ = vOpp (s_in j₁) := by simp only [suppB, h0, ↓reduceIte]
                rw [hb]; exact hvOppSide (s_in j₁)
              · have hge : ¬ r₂ < (runs j₁).length := fun hlt => hnot₂ ⟨by omega, hlt⟩
                have hb : suppB j₁ r₂ = vOpp (s_out j₁) := by simp only [suppB, h0, hge, ↓reduceIte]
                rw [hb]; exact hvOppSide (s_out j₁)
            rcases hpair with ⟨_, hb⟩ | ⟨ha, hb⟩
            · rw [← hb] at hopp₂; exact hSideDisj _ hb₁_run hopp₂
            · rw [← ha] at hopp₂; exact hSideDisj _ ha₁_run hopp₂
          have hr₂_ne0 : r₂ ≠ 0 := by omega
          have ha₁_eq : suppA j₁ r₁ = (runs j₁).getD (r₁ - 1) 0 := by
            simp only [suppA, hr₁_ne0, hint₁.2, ↓reduceIte]
          have ha₂_eq : suppA j₁ r₂ = (runs j₁).getD (r₂ - 1) 0 := by
            simp only [suppA, hr₂_ne0, hint₂.2, ↓reduceIte]
          have hb₂_eq : suppB j₁ r₂ = (runs j₁).getD r₂ 0 := by
            simp only [suppB, hr₂_ne0, hint₂.2, ↓reduceIte]
          rw [ha₁_eq, hb₁_eq, ha₂_eq, hb₂_eq] at hpair
          rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hGetDInj (runs j₁) (hRNd j₁) r₁ hint₁.2 r₂ hint₂.2 h2
          · have e1 := hGetDInj (runs j₁) (hRNd j₁) (r₁ - 1) (by omega) r₂ hint₂.2 h1
            have e2 := hGetDInj (runs j₁) (hRNd j₁) r₁ hint₁.2 (r₂ - 1) (by omega) h2
            omega
        · have hr₁_end : r₁ = 0 ∨ r₁ = (runs j₁).length := by omega
          have hlen_ne0 : (runs j₁).length ≠ 0 := by omega
          have hEnd0A : suppA j₁ 0 = vSame (s_in j₁) := by
            simp only [suppA, ↓reduceIte]; exact hFirst j₁
          have hEnd0B : suppB j₁ 0 = vOpp (s_in j₁) := by
            simp only [suppB, ↓reduceIte]
          have hEndLA : suppA j₁ (runs j₁).length = vSame (s_out j₁) := by
            simp only [suppA, hlen_ne0, lt_irrefl, ↓reduceIte]; exact hLast j₁
          have hEndLB : suppB j₁ (runs j₁).length = vOpp (s_out j₁) := by
            simp only [suppB, hlen_ne0, lt_irrefl, ↓reduceIte]
          have hopp₁ : IsOppSide (suppB j₁ r₁) := by
            rcases hr₁_end with rfl | rfl
            · rw [hEnd0B]; exact hvOppSide (s_in j₁)
            · rw [hEndLB]; exact hvOppSide (s_out j₁)
          have hr₂_end : r₂ = 0 ∨ r₂ = (runs j₁).length := by
            by_contra hnot₂
            have hint₂ : 0 < r₂ ∧ r₂ < (runs j₁).length := ⟨by omega, by omega⟩
            have hr₂_ne0 : r₂ ≠ 0 := by omega
            have ha₂_run : IsRunSide (suppA j₁ r₂) := (hRMem j₁ _ (hsA_mem j₁ r₂)).2
            have hb₂_eq : suppB j₁ r₂ = (runs j₁).getD r₂ 0 := by
              simp only [suppB, hr₂_ne0, hint₂.2, ↓reduceIte]
            have hb₂_run : IsRunSide (suppB j₁ r₂) := by
              rw [hb₂_eq]
              exact (hRMem j₁ _ (hGetDMem (runs j₁) 0 r₂ hint₂.2)).2
            rcases hpair with ⟨_, hb⟩ | ⟨_, hb⟩
            · rw [hb] at hopp₁; exact hSideDisj _ hb₂_run hopp₁
            · rw [hb] at hopp₁; exact hSideDisj _ ha₂_run hopp₁
          have hopp₂ : IsOppSide (suppB j₁ r₂) := by
            rcases hr₂_end with rfl | rfl
            · rw [hEnd0B]; exact hvOppSide (s_in j₁)
            · rw [hEndLB]; exact hvOppSide (s_out j₁)
          have hdirect : suppA j₁ r₁ = suppA j₁ r₂ ∧ suppB j₁ r₁ = suppB j₁ r₂ := by
            rcases hpair with h | ⟨ha, _⟩
            · exact h
            · rw [ha] at ha₁_run; exact False.elim (hSideDisj _ ha₁_run hopp₂)
          have hs_in_out_ne : s_in j₁ ≠ s_out j₁ := by
            intro he
            have hv := congrArg Fin.val he
            dsimp only [s_in, s_out] at hv
            omega
          rcases hr₁_end with rfl | rfl <;> rcases hr₂_end with rfl | rfl
          · rfl
          · rw [hEnd0A, hEndLA] at hdirect
            rw [hEnd0B, hEndLB] at hdirect
            exact False.elim (hs_in_out_ne (hSameOppInj _ _ hdirect.1 hdirect.2))
          · rw [hEndLA, hEnd0A] at hdirect
            rw [hEndLB, hEnd0B] at hdirect
            exact False.elim (hs_in_out_ne (hSameOppInj _ _ hdirect.1 hdirect.2).symm)
          · rfl

  have hBuildAtlas : ∀ (chFn : Fin k → List R3) (inOf : Fin k → Fin k),
      Function.Bijective inOf →
      ((∀ j : Fin k, inOf j = j ∧ chFn j = (C.lowRuns j).map S_pt) ∨
       (∀ j : Fin k, inOf j = ⟨(j.val + 1) % k, Nat.mod_lt _ hk_pos⟩ ∧
         chFn j = ((C.highRuns j).reverse).map S_pt) ∨
       (k = 3 ∧
         inOf ⟨1 % k, Nat.mod_lt _ hk_pos⟩ = ⟨0, hk_pos⟩ ∧
         chFn ⟨1 % k, Nat.mod_lt _ hk_pos⟩ = [VStar] ∧
         inOf ⟨0, hk_pos⟩ = ⟨1 % k, Nat.mod_lt _ hk_pos⟩ ∧
         chFn ⟨0, hk_pos⟩ = ((C.highRuns ⟨0, hk_pos⟩).reverse).map S_pt ∧
         inOf ⟨2 % k, Nat.mod_lt _ hk_pos⟩ = ⟨2 % k, Nat.mod_lt _ hk_pos⟩ ∧
         chFn ⟨2 % k, Nat.mod_lt _ hk_pos⟩ = (C.lowRuns ⟨2 % k, Nat.mod_lt _ hk_pos⟩).map S_pt)) →
      Atlas chFn inOf := by
    intro chFn inOf hBij hWiring
    rcases hWiring with hLow | hHigh | ⟨hk3, hin1, hch1, hin0, hch0, hin2, hch2⟩
    · 
      apply hRunEngine true C.lowRuns chFn inOf hBij
      · exact fun j => (hLow j).2
      · exact fun j => (hRunsProps j).1
      · exact fun j => (hStarLink j).1
      · exact fun j₁ j₂ hne => (hRunsDisj j₁ j₂ hne).1
      · intro j u hu
        obtain ⟨hlk, _, _, hlt⟩ := (hRunsProps j).2.2.2.1 u hu
        exact ⟨hlk, hlt⟩
      · intro j
        have hin : (⟨2 * (inOf j).val, by omega⟩ : Fin (2 * k)) = ⟨2 * j.val, by omega⟩ := by
          apply Fin.ext; dsimp only; rw [(hLow j).1]
        rw [hin]
        exact (hStarLink j).2.2.1
      · exact fun j => (hStarLink j).2.2.2.1
      · exact fun j idx hidx => Or.inl ((hStarLink j).2.2.2.2.2.2.2.2.2.1 idx hidx)
    · 
      apply hRunEngine false (fun j => (C.highRuns j).reverse) chFn inOf hBij
      · exact fun j => (hHigh j).2
      · intro j; rw [List.length_reverse]; exact (hRunsProps j).2.1
      · intro j; exact List.nodup_reverse.mpr (hStarLink j).2.1
      · intro j₁ j₂ hne u hu₁ hu₂
        rw [List.mem_reverse] at hu₁ hu₂
        exact (hRunsDisj j₁ j₂ hne).2 hu₁ hu₂
      · intro j u hu
        rw [List.mem_reverse] at hu
        obtain ⟨hlk, _, _, hgt⟩ := (hRunsProps j).2.2.2.2 u hu
        exact ⟨hlk, hgt⟩
      · intro j
        have hlen : 1 ≤ (C.highRuns j).length := (hRunsProps j).2.1
        rw [hRevGetD (C.highRuns j) 0 (by omega), Nat.sub_zero]
        have hin : (⟨2 * (inOf j).val, by omega⟩ : Fin (2 * k)) =
            ⟨2 * (⟨(j.val + 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k).val, by omega⟩ := by
          apply Fin.ext; dsimp only; rw [(hHigh j).1]
        rw [hin]
        exact (hStarLink j).2.2.2.2.2.1
      · intro j
        have hlen : 1 ≤ (C.highRuns j).length := (hRunsProps j).2.1
        rw [List.length_reverse, hRevGetD (C.highRuns j) ((C.highRuns j).length - 1) (by omega),
          Nat.sub_self]
        exact (hStarLink j).2.2.2.2.1
      · intro j idx hidx
        rw [List.length_reverse] at hidx
        rw [hRevGetD (C.highRuns j) idx (by omega), hRevGetD (C.highRuns j) (idx + 1) hidx]
        right
        let r' := (C.highRuns j).length - 2 - idx
        have hr1 : (C.highRuns j).length - 1 - (idx + 1) = r' := by omega
        have hr2 : (C.highRuns j).length - 1 - idx = r' + 1 := by omega
        rw [hr1, hr2]
        exact (hStarLink j).2.2.2.2.2.2.2.2.2.2 r' (by omega)
    · 
      let j0 : Fin k := ⟨0, hk_pos⟩
      let j1 : Fin k := ⟨1 % k, Nat.mod_lt _ hk_pos⟩
      let j2 : Fin k := ⟨2 % k, Nat.mod_lt _ hk_pos⟩
      let s0 : Fin (2 * k) := ⟨0, by omega⟩
      let s1 : Fin (2 * k) := ⟨1, by omega⟩
      let s2 : Fin (2 * k) := ⟨2, by omega⟩
      let s3 : Fin (2 * k) := ⟨3, by omega⟩
      let s4 : Fin (2 * k) := ⟨4, by omega⟩
      let s5 : Fin (2 * k) := ⟨5, by omega⟩
      let chChain : Fin k → List R3 := fun j =>
        [Z_pt ⟨2 * (inOf j).val, by omega⟩] ++ chFn j ++ [Z_pt ⟨2 * j.val + 1, by omega⟩]

      have hj_cases : ∀ j : Fin k,
          (j.val = 0 ∧ j = j0) ∨ (j.val = 1 ∧ j = j1) ∨ (j.val = 2 ∧ j = j2) := by
        intro j
        have hj_lt : j.val < 3 := hk3 ▸ j.isLt
        rcases (by omega : j.val = 0 ∨ j.val = 1 ∨ j.val = 2) with h0 | h1 | h2
        · exact Or.inl ⟨h0, Fin.ext h0⟩
        · exact Or.inr (Or.inl ⟨h1, Fin.ext (by simp [j1, hk3, h1])⟩)
        · exact Or.inr (Or.inr ⟨h2, Fin.ext (by simp [j2, hk3, h2])⟩)

      have hhr0_len : (C.highRuns j0).length = 1 := ((hRunsProps j0).2.2.1 hk3).2
      have hlr2_len : (C.lowRuns j2).length = 1 := ((hRunsProps j2).2.2.1 hk3).1

      have hMidChLen : ∀ j : Fin k, (chFn j).length = 1 := by
        intro j
        rcases hj_cases j with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
        · rw [hch0, List.length_map, List.length_reverse, hhr0_len]
        · rw [hch1]; rfl
        · rw [hch2, List.length_map, hlr2_len]

      have hMidChainLen : ∀ j : Fin k, (chChain j).length = 3 := by
        intro j
        exact (hWrapGetD _ _ (chFn j)).1.trans (by rw [hMidChLen j])

      let w0 : ℕ := (C.highRuns j0).getD 0 0
      let u2 : ℕ := (C.lowRuns j2).getD 0 0

      have hw0_mem : w0 ∈ C.highRuns j0 := hGetDMem (C.highRuns j0) 0 0 (by omega)
      have hu2_mem : u2 ∈ C.lowRuns j2 := hGetDMem (C.lowRuns j2) 0 0 (by omega)
      have hw0_lk : w0 ∈ hexPolarLink R v₀ ∧ tStar < (X w0).2 :=
        ⟨((hRunsProps j0).2.2.2.2 w0 hw0_mem).1, ((hRunsProps j0).2.2.2.2 w0 hw0_mem).2.2.2⟩
      have hu2_lk : u2 ∈ hexPolarLink R v₀ ∧ (X u2).2 < tStar :=
        ⟨((hRunsProps j2).2.2.2.1 u2 hu2_mem).1, ((hRunsProps j2).2.2.2.1 u2 hu2_mem).2.2.2⟩

      have hw0_s1 : w0 = (C.bdyEdges s1).1 := (hStarLink j0).2.2.2.2.1
      have hw0_s2 : w0 = (C.bdyEdges s2).1 := by
        have hsl := (hStarLink j0).2.2.2.2.2.1
        rw [hhr0_len, Nat.sub_self] at hsl
        have hs2_eq : (⟨2 * (⟨(j0.val + 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k).val, by omega⟩ : Fin (2 * k)) = s2 := by
          apply Fin.ext; simp [j0, s2, hk3]
        rwa [hs2_eq] at hsl

      have hu2_s4 : u2 = (C.bdyEdges s4).2 := by
        have hsl := (hStarLink j2).2.2.1
        have hs4_eq : (⟨2 * j2.val, by omega⟩ : Fin (2 * k)) = s4 := by
          apply Fin.ext; simp [j2, s4, hk3]
        rwa [hs4_eq] at hsl
      have hu2_s5 : u2 = (C.bdyEdges s5).2 := by
        have hsl := (hStarLink j2).2.2.2.1
        rw [hlr2_len, Nat.sub_self] at hsl
        have hs5_eq : (⟨2 * j2.val + 1, by omega⟩ : Fin (2 * k)) = s5 := by
          apply Fin.ext; simp [j2, s5, hk3]
        rwa [hs5_eq] at hsl

      have hch0_pt : (chFn j0).getD 0 0 = S_pt w0 := by
        have h0lt : 0 < (C.highRuns j0).length := (hRunsProps j0).2.1
        rw [hch0, hMapGetD _ 0 (by simp; exact h0lt), hRevGetD (C.highRuns j0) 0 h0lt,
          hhr0_len, Nat.sub_self]
      have hch1_pt : (chFn j1).getD 0 0 = VStar := by rw [hch1]; rfl
      have hch2_pt : (chFn j2).getD 0 0 = S_pt u2 := by
        rw [hch2, hMapGetD _ 0 ((hRunsProps j2).1)]

      refine ⟨hBij, fun j => by rw [hMidChLen j], ?_, ?_⟩
      · intro j m hm
        rw [hMidChainLen j] at hm
        obtain ⟨_, hw0_eq, hwMid, hwEnd⟩ := hWrapGetD
          (Z_pt ⟨2 * (inOf j).val, by omega⟩) (Z_pt ⟨2 * j.val + 1, by omega⟩) (chFn j)
        rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
        · change dist (projXY ((chChain j).getD 0 0)) pStar ≤ (3 / 4) * r_mid
          rw [hw0_eq]; exact (hRadBdy _).2.2.2
        · change dist (projXY ((chChain j).getD 1 0)) pStar ≤ (3 / 4) * r_mid
          rw [hwMid 1 zero_lt_one (by rw [hMidChLen j]), Nat.sub_self]
          rcases hj_cases j with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
          · rw [hch0_pt]; exact hRadLink w0 hw0_lk.1
          · rw [hch1_pt, dist_self]; linarith
          · rw [hch2_pt]; exact hRadLink u2 hu2_lk.1
        · rw [hMidChLen j] at hwEnd
          change dist (projXY ((chChain j).getD (1 + 1) 0)) pStar ≤ (3 / 4) * r_mid
          rw [hwEnd]; exact (hRadBdy _).2.2.2
      · let midBdy : Fin k → ℕ → Fin (2 * k) := fun j r =>
          if j.val = 1 then (if r = 0 then s0 else s3)
          else if j.val = 0 then (if r = 0 then s2 else s1)
          else (if r = 0 then s4 else s5)
        let suppA : Fin k → ℕ → ℕ := fun j r =>
          if j.val = 1 ∨ j.val = 0 then (C.bdyEdges (midBdy j r)).1
          else (C.bdyEdges (midBdy j r)).2
        let suppB : Fin k → ℕ → ℕ := fun j r =>
          if j.val = 1 ∨ j.val = 0 then (C.bdyEdges (midBdy j r)).2
          else (C.bdyEdges (midBdy j r)).1
        let wtA : Fin k → ℕ → ℝ × ℝ × ℝ := fun j r =>
          if r = 0 then
            (if j.val = 1 ∨ j.val = 0 then wtZ_std (midBdy j 0) else wtZ_swp (midBdy j 0))
          else
            (if j.val = 1 then (1, 0, 0) else wtS)
        let wtB : Fin k → ℕ → ℝ × ℝ × ℝ := fun j r =>
          if r = 0 then
            (if j.val = 1 then (1, 0, 0) else wtS)
          else
            (if j.val = 1 ∨ j.val = 0 then wtZ_std (midBdy j r) else wtZ_swp (midBdy j r))

        have hwt100_bary : IsBarycentric3 (1, 0, 0) :=
          ⟨by norm_num, le_rfl, le_rfl, by norm_num⟩

        refine ⟨suppA, suppB, wtA, wtB, ?_, ?_, ?_, ?_, ?_⟩
        · intro j r hr
          rw [hMidChainLen j] at hr
          obtain ⟨_, hw0_eq, hwMid, hwEnd⟩ := hWrapGetD
            (Z_pt ⟨2 * (inOf j).val, by omega⟩) (Z_pt ⟨2 * j.val + 1, by omega⟩) (chFn j)
          have hMid1 : (chChain j).getD 1 0 = (chFn j).getD 0 0 :=
            hwMid 1 zero_lt_one (by rw [hMidChLen j])
          have hMid2 : (chChain j).getD 2 0 = Z_pt ⟨2 * j.val + 1, by omega⟩ := by
            rw [hMidChLen j] at hwEnd
            exact hwEnd
          rcases hj_cases j with ⟨hjv, rfl⟩ | ⟨hjv, rfl⟩ | ⟨hjv, rfl⟩ <;>
            rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
          · 
            have hsA : suppA j0 0 = (C.bdyEdges s2).1 := by simp [suppA, midBdy, hjv]
            have hsB : suppB j0 0 = (C.bdyEdges s2).2 := by simp [suppB, midBdy, hjv]
            have hwA : wtA j0 0 = wtZ_std s2 := by simp [wtA, midBdy, hjv]
            have hwB : wtB j0 0 = wtS := by simp [wtB, hjv]
            dsimp only; rw [hsA, hsB, hwA, hwB]
            obtain ⟨hbZ, hp1Z, hp2Z, hZ⟩ := hwtZ_std_props s2
            refine ⟨hBdyStar s2, hbZ, hwtS_bary, ?_, ?_, ?_,
              fun _ => ⟨rfl, by dsimp [wtS]; linarith⟩,
              fun h => False.elim ((lt_irrefl 0) h),
              fun h => by rw [hMidChLen j0] at h; omega,
              Or.inl hp1Z, Or.inl hp2Z⟩
            · intro heq
              have h1 := congrArg Prod.fst heq; dsimp [wtZ_std, wtS] at h1; linarith
            · have hs_eq : (⟨2 * (inOf j0).val, by omega⟩ : Fin (2 * k)) = s2 := by
                apply Fin.ext; dsimp only; rw [hin0]; simp [s2, hk3]
              exact hw0_eq.trans (by rw [hs_eq]; exact hZ)
            · change (chChain j0).getD 1 0 = _
              rw [hMid1, hch0_pt, hw0_s2]
              dsimp only [S_pt, wtS]
              ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          · 
            have hsA : suppA j0 1 = (C.bdyEdges s1).1 := by simp [suppA, midBdy, hjv]
            have hsB : suppB j0 1 = (C.bdyEdges s1).2 := by simp [suppB, midBdy, hjv]
            have hwA : wtA j0 1 = wtS := by simp [wtA, hjv]
            have hwB : wtB j0 1 = wtZ_std s1 := by simp [wtB, midBdy, hjv]
            dsimp only; rw [hsA, hsB, hwA, hwB]
            obtain ⟨hbZ, hp1Z, hp2Z, hZ⟩ := hwtZ_std_props s1
            refine ⟨hBdyStar s1, hwtS_bary, hbZ, ?_, ?_, ?_,
              fun h => by omega,
              fun _ hlt => by rw [hMidChLen j0] at hlt; omega,
              fun _ => ⟨by dsimp [wtS]; linarith, rfl⟩,
              Or.inr hp1Z, Or.inr hp2Z⟩
            · intro heq
              have h1 := congrArg Prod.fst heq; dsimp [wtZ_std, wtS] at h1; linarith
            · change (chChain j0).getD 1 0 = _
              rw [hMid1, hch0_pt, hw0_s1]
              dsimp only [S_pt, wtS]
              ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
            · have hs_eq : (⟨2 * j0.val + 1, by omega⟩ : Fin (2 * k)) = s1 := by
                apply Fin.ext; simp [j0, s1]
              change (chChain j0).getD 2 0 = _
              exact hMid2.trans (by rw [hs_eq]; exact hZ)
          · 
            have hsA : suppA j1 0 = (C.bdyEdges s0).1 := by simp [suppA, midBdy, hjv]
            have hsB : suppB j1 0 = (C.bdyEdges s0).2 := by simp [suppB, midBdy, hjv]
            have hwA : wtA j1 0 = wtZ_std s0 := by simp [wtA, midBdy, hjv]
            have hwB : wtB j1 0 = (1, 0, 0) := by simp [wtB, hjv]
            dsimp only; rw [hsA, hsB, hwA, hwB]
            obtain ⟨hbZ, hp1Z, hp2Z, hZ⟩ := hwtZ_std_props s0
            refine ⟨hBdyStar s0, hbZ, hwt100_bary, ?_, ?_, ?_,
              fun _ => ⟨rfl, by linarith⟩,
              fun h => False.elim ((lt_irrefl 0) h),
              fun h => by rw [hMidChLen j1] at h; omega,
              Or.inl hp1Z, Or.inl hp2Z⟩
            · intro heq
              have h1 := congrArg Prod.fst heq; dsimp [wtZ_std] at h1; linarith
            · have hs_eq : (⟨2 * (inOf j1).val, by omega⟩ : Fin (2 * k)) = s0 := by
                apply Fin.ext; dsimp only; rw [hin1]; simp [s0]
              exact hw0_eq.trans (by rw [hs_eq]; exact hZ)
            · change (chChain j1).getD 1 0 = _
              rw [hMid1, hch1_pt]
              ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          · 
            have hsA : suppA j1 1 = (C.bdyEdges s3).1 := by simp [suppA, midBdy, hjv]
            have hsB : suppB j1 1 = (C.bdyEdges s3).2 := by simp [suppB, midBdy, hjv]
            have hwA : wtA j1 1 = (1, 0, 0) := by simp [wtA, hjv]
            have hwB : wtB j1 1 = wtZ_std s3 := by simp [wtB, midBdy, hjv]
            dsimp only; rw [hsA, hsB, hwA, hwB]
            obtain ⟨hbZ, hp1Z, hp2Z, hZ⟩ := hwtZ_std_props s3
            refine ⟨hBdyStar s3, hwt100_bary, hbZ, ?_, ?_, ?_,
              fun h => by omega,
              fun _ hlt => by rw [hMidChLen j1] at hlt; omega,
              fun _ => ⟨by linarith, rfl⟩,
              Or.inr hp1Z, Or.inr hp2Z⟩
            · intro heq
              have h1 := congrArg Prod.fst heq; dsimp [wtZ_std] at h1; linarith
            · change (chChain j1).getD 1 0 = _
              rw [hMid1, hch1_pt]
              ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
            · have hs_eq : (⟨2 * j1.val + 1, by omega⟩ : Fin (2 * k)) = s3 := by
                apply Fin.ext; simp [hjv, s3]
              change (chChain j1).getD 2 0 = _
              exact hMid2.trans (by rw [hs_eq]; exact hZ)
          · 
            have hne1 : j2.val ≠ 1 := by omega
            have hne0 : j2.val ≠ 0 := by omega
            have hsA : suppA j2 0 = (C.bdyEdges s4).2 := by simp [suppA, midBdy, hne1, hne0]
            have hsB : suppB j2 0 = (C.bdyEdges s4).1 := by simp [suppB, midBdy, hne1, hne0]
            have hwA : wtA j2 0 = wtZ_swp s4 := by simp [wtA, midBdy, hne1, hne0]
            have hwB : wtB j2 0 = wtS := by simp [wtB, hne1]
            dsimp only; rw [hsA, hsB, hwA, hwB]
            obtain ⟨hbZ, hp1Z, hp2Z, hZ⟩ := hwtZ_swp_props s4
            refine ⟨(hBdyStar s4).symm, hbZ, hwtS_bary, ?_, ?_, ?_,
              fun _ => ⟨rfl, by dsimp [wtS]; linarith⟩,
              fun h => False.elim ((lt_irrefl 0) h),
              fun h => by rw [hMidChLen j2] at h; omega,
              Or.inl hp1Z, Or.inl hp2Z⟩
            · intro heq
              have h1 := congrArg Prod.fst heq; dsimp [wtZ_swp, wtS] at h1; linarith
            · have hs_eq : (⟨2 * (inOf j2).val, by omega⟩ : Fin (2 * k)) = s4 := by
                apply Fin.ext; dsimp only; rw [hin2]; simp [s4, hk3]
              exact hw0_eq.trans (by rw [hs_eq]; exact hZ)
            · change (chChain j2).getD 1 0 = _
              rw [hMid1, hch2_pt, hu2_s4]
              dsimp only [S_pt, wtS]
              ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          · 
            have hne1 : j2.val ≠ 1 := by omega
            have hne0 : j2.val ≠ 0 := by omega
            have hsA : suppA j2 1 = (C.bdyEdges s5).2 := by simp [suppA, midBdy, hne1, hne0]
            have hsB : suppB j2 1 = (C.bdyEdges s5).1 := by simp [suppB, midBdy, hne1, hne0]
            have hwA : wtA j2 1 = wtS := by simp [wtA, hne1]
            have hwB : wtB j2 1 = wtZ_swp s5 := by simp [wtB, midBdy, hne1, hne0]
            dsimp only; rw [hsA, hsB, hwA, hwB]
            obtain ⟨hbZ, hp1Z, hp2Z, hZ⟩ := hwtZ_swp_props s5
            refine ⟨(hBdyStar s5).symm, hwtS_bary, hbZ, ?_, ?_, ?_,
              fun h => by omega,
              fun _ hlt => by rw [hMidChLen j2] at hlt; omega,
              fun _ => ⟨by dsimp [wtS]; linarith, rfl⟩,
              Or.inr hp1Z, Or.inr hp2Z⟩
            · intro heq
              have h1 := congrArg Prod.fst heq; dsimp [wtZ_swp, wtS] at h1; linarith
            · change (chChain j2).getD 1 0 = _
              rw [hMid1, hch2_pt, hu2_s5]
              dsimp only [S_pt, wtS]
              ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
            · have hs_eq : (⟨2 * j2.val + 1, by omega⟩ : Fin (2 * k)) = s5 := by
                apply Fin.ext; simp [hjv, s5]
              change (chChain j2).getD 2 0 = _
              exact hMid2.trans (by rw [hs_eq]; exact hZ)
        · intro j m hm0 hmle
          rw [hMidChLen j] at hmle
          have hm1 : m = 1 := by omega
          subst hm1
          by_cases hj1 : j.val = 1
          · left; simp only [wtA, one_ne_zero, hj1, ↓reduceIte]
          · right; simp only [wtA, one_ne_zero, hj1, ↓reduceIte]; rfl
        · intro j₁ j₂ m₁ m₂ hm₁0 hm₁le hm₂0 hm₂le h1 h2
          rw [hMidChLen j₁] at hm₁le
          rw [hMidChLen j₂] at hm₂le
          have hm₁1 : m₁ = 1 := by omega
          have hm₂1 : m₂ = 1 := by omega
          subst hm₁1 hm₂1
          have hj₁1 : j₁.val = 1 := by
            by_contra hne
            simp only [wtA, one_ne_zero, hne, ↓reduceIte] at h1
            have hf := congrArg Prod.fst h1; dsimp [wtS] at hf; linarith
          have hj₂1 : j₂.val = 1 := by
            by_contra hne
            simp only [wtA, one_ne_zero, hne, ↓reduceIte] at h2
            have hf := congrArg Prod.fst h2; dsimp [wtS] at hf; linarith
          exact ⟨Fin.ext (hj₁1.trans hj₂1.symm), rfl⟩
        · intro j₁ j₂ m₁ m₂ hm₁0 hm₁le hm₂0 hm₂le h1 h2 hsupp
          rw [hMidChLen j₁] at hm₁le
          rw [hMidChLen j₂] at hm₂le
          have hm₁1 : m₁ = 1 := by omega
          have hm₂1 : m₂ = 1 := by omega
          subst hm₁1 hm₂1
          have hj₁_ne1 : j₁.val ≠ 1 := by
            intro heq
            simp only [wtA, one_ne_zero, heq, ↓reduceIte] at h1
            have hf := congrArg Prod.fst h1; dsimp at hf; linarith
          have hj₂_ne1 : j₂.val ≠ 1 := by
            intro heq
            simp only [wtA, one_ne_zero, heq, ↓reduceIte] at h2
            have hf := congrArg Prod.fst h2; dsimp at hf; linarith
          refine ⟨?_, rfl⟩
          rcases hj_cases j₁ with ⟨hv1, rfl⟩ | ⟨hv1, _⟩ | ⟨hv1, rfl⟩
          · rcases hj_cases j₂ with ⟨_, rfl⟩ | ⟨hv2, _⟩ | ⟨hv2, rfl⟩
            · rfl
            · exact False.elim (hj₂_ne1 hv2)
            · exfalso
              have hs1 : suppA j0 1 = w0 := by
                dsimp [suppA, midBdy]; simp [j0, hw0_s1]
              have hs2 : suppA j2 1 = u2 := by
                have hn1 : j2.val ≠ 1 := by omega
                have hn0 : j2.val ≠ 0 := by omega
                dsimp [suppA, midBdy]; simp [hn1, hn0, hu2_s5]
              rw [hs1, hs2] at hsupp
              have hgt := hw0_lk.2
              have hlt := hu2_lk.2
              rw [hsupp] at hgt
              linarith
          · exact False.elim (hj₁_ne1 hv1)
          · rcases hj_cases j₂ with ⟨_, rfl⟩ | ⟨hv2, _⟩ | ⟨_, rfl⟩
            · exfalso
              have hs1 : suppA j2 1 = u2 := by
                have hn1 : j2.val ≠ 1 := by omega
                have hn0 : j2.val ≠ 0 := by omega
                dsimp [suppA, midBdy]; simp [hn1, hn0, hu2_s5]
              have hs2 : suppA j0 1 = w0 := by
                dsimp [suppA, midBdy]; simp [j0, hw0_s1]
              rw [hs1, hs2] at hsupp
              have hgt := hw0_lk.2
              have hlt := hu2_lk.2
              rw [hsupp] at hlt
              linarith
            · exact False.elim (hj₂_ne1 hv2)
            · rfl
        · intro j₁ j₂ r₁ r₂ hr₁ hr₂ hpair
          rw [hMidChainLen j₁] at hr₁
          rw [hMidChainLen j₂] at hr₂
          have hUnordBdy : ∀ (j : Fin k) (r : ℕ),
              (suppA j r = (C.bdyEdges (midBdy j r)).1 ∧ suppB j r = (C.bdyEdges (midBdy j r)).2) ∨
              (suppA j r = (C.bdyEdges (midBdy j r)).2 ∧ suppB j r = (C.bdyEdges (midBdy j r)).1) := by
            intro j r
            dsimp only [suppA, suppB]
            split_ifs
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
          let sb₁ := midBdy j₁ r₁
          let sb₂ := midBdy j₂ r₂
          obtain ⟨_, _, _, _, hhi₁, hlo₁⟩ := hBdyProps sb₁
          obtain ⟨_, _, _, _, hhi₂, hlo₂⟩ := hBdyProps sb₂
          have hbdy_eq : C.bdyEdges sb₁ = C.bdyEdges sb₂ := by
            rcases hUnordBdy j₁ r₁ with ⟨ha₁, hb₁⟩ | ⟨ha₁, hb₁⟩ <;>
              rcases hUnordBdy j₂ r₂ with ⟨ha₂, hb₂⟩ | ⟨ha₂, hb₂⟩ <;>
              rw [ha₁, hb₁, ha₂, hb₂] at hpair
            · rcases hpair with ⟨h1, h2⟩ | ⟨h1, _⟩
              · exact Prod.ext h1 h2
              · rw [h1] at hhi₁; linarith
            · rcases hpair with ⟨h1, _⟩ | ⟨h1, h2⟩
              · rw [h1] at hhi₁; linarith
              · exact Prod.ext h1 h2
            · rcases hpair with ⟨h1, _⟩ | ⟨h1, h2⟩
              · rw [h1] at hlo₁; linarith
              · exact Prod.ext h2 h1
            · rcases hpair with ⟨h1, h2⟩ | ⟨h1, _⟩
              · exact Prod.ext h2 h1
              · rw [h1] at hlo₁; linarith
          have hsb_eq : sb₁ = sb₂ := hBdyInj hbdy_eq
          have hval_eq : (midBdy j₁ r₁).val = (midBdy j₂ r₂).val := congrArg Fin.val hsb_eq
          have hj₁_lt : j₁.val < 3 := hk3 ▸ j₁.isLt
          have hj₂_lt : j₂.val < 3 := hk3 ▸ j₂.isLt
          simp only [midBdy, s0, s1, s2, s3, s4, s5] at hval_eq
          split_ifs at hval_eq <;> simp only at hval_eq <;> exact ⟨Fin.ext (by omega), by omega⟩

  
  have hGPFromAtlas : ∀ (chFn : Fin k → List R3) (inOf : Fin k → Fin k),
      Atlas chFn inOf →
      let chChain := fun j : Fin k =>
        [Z_pt ⟨2 * (inOf j).val, by omega⟩] ++ chFn j ++ [Z_pt ⟨2 * j.val + 1, by omega⟩]
      (∀ j : Fin k, 1 ≤ (chFn j).length) ∧
      (∀ j : Fin k, ∀ r : ℕ, r + 1 < (chChain j).length →
        projXY ((chChain j).getD (r + 1) 0) ≠ projXY ((chChain j).getD r 0) ∧
        ∀ x ∈ segment ℝ (projXY ((chChain j).getD r 0)) (projXY ((chChain j).getD (r + 1) 0)),
          x ∈ Metric.closedBall pStar ((3 / 4) * r_mid)) ∧
      (∀ j₁ j₂ : Fin k, ∀ m₁ < (chChain j₁).length, ∀ r₂ : ℕ, r₂ + 1 < (chChain j₂).length →
        ∀ α ∈ Set.Icc (0 : ℝ) 1,
          projXY ((chChain j₁).getD m₁ 0) =
            (1 - α) • projXY ((chChain j₂).getD r₂ 0) + α • projXY ((chChain j₂).getD (r₂ + 1) 0) →
          j₁ = j₂ ∧ ((m₁ = r₂ ∧ α = 0) ∨ (m₁ = r₂ + 1 ∧ α = 1))) ∧
      (∀ j₁ j₂ : Fin k, ∀ r₁ r₂ : ℕ,
        r₁ + 1 < (chChain j₁).length → r₂ + 1 < (chChain j₂).length →
        ∀ α₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ α₂ ∈ Set.Ioo (0 : ℝ) 1,
          (1 - α₁) • projXY ((chChain j₁).getD r₁ 0) + α₁ • projXY ((chChain j₁).getD (r₁ + 1) 0) =
            (1 - α₂) • projXY ((chChain j₂).getD r₂ 0) + α₂ • projXY ((chChain j₂).getD (r₂ + 1) 0) →
          j₁ = j₂ ∧ r₁ = r₂ ∧ α₁ = α₂) ∧
      (∀ (s : Fin (2 * k)) (j : Fin k) (r : ℕ), r + 1 < (chChain j).length →
        ∀ x ∈ segment ℝ (projXY (Z_pt s)) (projXY (W_pt s)),
        ∀ y ∈ segment ℝ (projXY ((chChain j).getD r 0)) (projXY ((chChain j).getD (r + 1) 0)),
          x = y →
          x = projXY (Z_pt s) ∧
          ((s.val = 2 * (inOf j).val ∧ r = 0) ∨ (s.val = 2 * j.val + 1 ∧ r = (chFn j).length))) := by
    intro chFn inOf hAt
    rcases hAt with ⟨hBij, hChLen1, hBallVert, suppA, suppB, wtA, wtB,
      hEdgeProps, hIntWt, hInt100, hIntS, hSuppInj⟩
    let chChain : Fin k → List R3 := fun j =>
      [Z_pt ⟨2 * (inOf j).val, by omega⟩] ++ chFn j ++ [Z_pt ⟨2 * j.val + 1, by omega⟩]
    have hChainLen : ∀ j : Fin k, (chChain j).length = (chFn j).length + 2 :=
      fun j => (hWrapGetD _ _ (chFn j)).1

    let w_edge : Fin k → ℕ → ℝ → ℝ × ℝ × ℝ := fun j r α =>
      ((1 - α) * (wtA j r).1 + α * (wtB j r).1,
       (1 - α) * (wtA j r).2.1 + α * (wtB j r).2.1,
       (1 - α) * (wtA j r).2.2 + α * (wtB j r).2.2)

    have hwEdgeBary : ∀ (j : Fin k) (r : ℕ), r + 1 < (chChain j).length →
        ∀ α ∈ Set.Icc (0 : ℝ) 1,
        IsBarycentric3 (w_edge j r α) ∧
        (1 - α) • projXY ((chChain j).getD r 0) + α • projXY ((chChain j).getD (r + 1) 0) =
          projXY ((w_edge j r α).1 • VStar + (w_edge j r α).2.1 • (X (suppA j r)).1 +
            (w_edge j r α).2.2 • (X (suppB j r)).1) ∧
        1 - C.ρ_in ≤ (w_edge j r α).1 := by
      intro j r hr α ⟨hα0, hα1⟩
      obtain ⟨_, ⟨ha0, ha1, ha2, hasum⟩, ⟨hb0, hb1, hb2, hbsum⟩, _, hEqR, hEqR1,
        hr0_wt, hrmid_wt, hrend_wt, _, _⟩ := hEdgeProps j r hr
      refine ⟨⟨by dsimp [w_edge]; nlinarith, by dsimp [w_edge]; nlinarith,
          by dsimp [w_edge]; nlinarith, by dsimp [w_edge]; nlinarith⟩, ?_, ?_⟩
      · rw [hEqR, hEqR1]
        ext <;> simp only [projXY, w_edge, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
      · have hr_le : r ≤ (chFn j).length := by rw [hChainLen j] at hr; omega
        by_cases hr0 : r = 0
        · obtain ⟨h1, h2⟩ := hr0_wt hr0
          dsimp [w_edge]; nlinarith
        · by_cases hrlt : r < (chFn j).length
          · obtain ⟨h1, h2⟩ := hrmid_wt (by omega) hrlt
            dsimp [w_edge]; nlinarith
          · obtain ⟨h1, h2⟩ := hrend_wt (by omega)
            dsimp [w_edge]; nlinarith

    have hwEdgeOpen : ∀ (j : Fin k) (r : ℕ), r + 1 < (chChain j).length →
        ∀ α ∈ Set.Ioo (0 : ℝ) 1,
        1 - C.ρ_in < (w_edge j r α).1 ∧ 0 < (w_edge j r α).2.1 ∧ 0 < (w_edge j r α).2.2 := by
      intro j r hr α ⟨hα0, hα1⟩
      obtain ⟨_, ⟨_, ha1, ha2, _⟩, ⟨_, hb1, hb2, _⟩, _, _, _,
        hr0_wt, hrmid_wt, hrend_wt, hp1, hp2⟩ := hEdgeProps j r hr
      have hr_le : r ≤ (chFn j).length := by rw [hChainLen j] at hr; omega
      refine ⟨?_, ?_, ?_⟩
      · by_cases hr0 : r = 0
        · obtain ⟨h1, h2⟩ := hr0_wt hr0; dsimp [w_edge]; nlinarith
        · by_cases hrlt : r < (chFn j).length
          · obtain ⟨h1, h2⟩ := hrmid_wt (by omega) hrlt; dsimp [w_edge]; nlinarith
          · obtain ⟨h1, h2⟩ := hrend_wt (by omega); dsimp [w_edge]; nlinarith
      · rcases hp1 with h | h <;> (dsimp [w_edge]; nlinarith)
      · rcases hp2 with h | h <;> (dsimp [w_edge]; nlinarith)

    have hEdgeInj : ∀ (j : Fin k) (r : ℕ), r + 1 < (chChain j).length →
        ∀ α₁ ∈ Set.Icc (0 : ℝ) 1, ∀ α₂ ∈ Set.Icc (0 : ℝ) 1,
        (1 - α₁) • projXY ((chChain j).getD r 0) + α₁ • projXY ((chChain j).getD (r + 1) 0) =
          (1 - α₂) • projXY ((chChain j).getD r 0) + α₂ • projXY ((chChain j).getD (r + 1) 0) →
        α₁ = α₂ := by
      intro j r hr α₁ hα₁ α₂ hα₂ hxy
      obtain ⟨hst, _, _, hw_ne, _, _, _, _, _, _, _⟩ := hEdgeProps j r hr
      obtain ⟨hb₁, heq₁, _⟩ := hwEdgeBary j r hr α₁ hα₁
      obtain ⟨hb₂, heq₂, _⟩ := hwEdgeBary j r hr α₂ hα₂
      rw [heq₁, heq₂] at hxy
      obtain ⟨hw0, hall⟩ := hWeightEq _ _ _ _ (w_edge j r α₁) (w_edge j r α₂) hst hb₁ hst hb₂ hxy
      obtain ⟨hv_a, hv_b, ha_b⟩ := hUnordDist _ _ hst
      have hwa := hall (suppA j r)
      simp only [hv_a.symm, ↓reduceIte, ha_b, zero_add, add_zero] at hwa
      have hwb := hall (suppB j r)
      simp only [hv_b.symm, ha_b.symm, ↓reduceIte, zero_add] at hwb
      by_contra hne
      have hd_ne : α₁ - α₂ ≠ 0 := sub_ne_zero.mpr hne
      have hf0 : (α₁ - α₂) * ((wtB j r).1 - (wtA j r).1) = 0 := by dsimp [w_edge] at hw0; linarith
      have hf1 : (α₁ - α₂) * ((wtB j r).2.1 - (wtA j r).2.1) = 0 := by dsimp [w_edge] at hwa; linarith
      have hf2 : (α₁ - α₂) * ((wtB j r).2.2 - (wtA j r).2.2) = 0 := by dsimp [w_edge] at hwb; linarith
      have e0 : (wtA j r).1 = (wtB j r).1 := by
        rcases mul_eq_zero.mp hf0 with h | h
        · exact False.elim (hd_ne h)
        · linarith
      have e1 : (wtA j r).2.1 = (wtB j r).2.1 := by
        rcases mul_eq_zero.mp hf1 with h | h
        · exact False.elim (hd_ne h)
        · linarith
      have e2 : (wtA j r).2.2 = (wtB j r).2.2 := by
        rcases mul_eq_zero.mp hf2 with h | h
        · exact False.elim (hd_ne h)
        · linarith
      exact hw_ne (Prod.ext e0 (Prod.ext e1 e2))

    have hVertInj : ∀ (j₁ j₂ : Fin k) (m₁ m₂ : ℕ),
        m₁ < (chChain j₁).length → m₂ < (chChain j₂).length →
        projXY ((chChain j₁).getD m₁ 0) = projXY ((chChain j₂).getD m₂ 0) →
        j₁ = j₂ ∧ m₁ = m₂ := by
      intro j₁ j₂ m₁ m₂ hm₁ hm₂ hxy
      have hm₁_le : m₁ ≤ (chFn j₁).length + 1 := by rw [hChainLen j₁] at hm₁; omega
      have hm₂_le : m₂ ≤ (chFn j₂).length + 1 := by rw [hChainLen j₂] at hm₂; omega
      have hVertRep : ∀ (j : Fin k) (m : ℕ), m ≤ (chFn j).length + 1 →
          ∃ (a b : ℕ) (w : ℝ × ℝ × ℝ),
            UnordStar a b ∧ IsBarycentric3 w ∧
            (chChain j).getD m 0 = w.1 • VStar + w.2.1 • (X a).1 + w.2.2 • (X b).1 ∧
            ((m = 0 ∨ m = (chFn j).length + 1) → w.1 = 1 - C.ρ_in) ∧
            (0 < m → m ≤ (chFn j).length → a = suppA j m ∧ b = suppB j m ∧ w = wtA j m ∧ 1 - C.ρ_in < w.1) := by
        intro j m hm
        have hlen1 := hChLen1 j
        by_cases hm0 : m = 0
        · subst hm0
          have hr : 0 + 1 < (chChain j).length := by rw [hChainLen j]; omega
          obtain ⟨hst, hbA, _, _, heqR, _, hr0_wt, _, _, _, _⟩ := hEdgeProps j 0 hr
          exact ⟨suppA j 0, suppB j 0, wtA j 0, hst, hbA, heqR,
            fun _ => (hr0_wt rfl).1, fun h => False.elim ((lt_irrefl 0) h)⟩
        · by_cases hm_int : m ≤ (chFn j).length
          · have hr : m + 1 < (chChain j).length := by rw [hChainLen j]; omega
            obtain ⟨hst, hbA, _, _, heqR, _, _, _, _, _, _⟩ := hEdgeProps j m hr
            have hgt : 1 - C.ρ_in < (wtA j m).1 := by
              rcases hIntWt j m (by omega) hm_int with hw | hw <;> (rw [hw]; linarith)
            exact ⟨suppA j m, suppB j m, wtA j m, hst, hbA, heqR,
              fun hc => by omega, fun _ _ => ⟨rfl, rfl, rfl, hgt⟩⟩
          · have hm_end : m = (chFn j).length + 1 := by omega
            subst hm_end
            have hr : (chFn j).length + 1 < (chChain j).length := by rw [hChainLen j]; omega
            obtain ⟨hst, _, hbB, _, _, heqR1, _, _, hrend_wt, _, _⟩ := hEdgeProps j (chFn j).length hr
            exact ⟨suppA j (chFn j).length, suppB j (chFn j).length, wtB j (chFn j).length,
              hst, hbB, heqR1, fun _ => (hrend_wt rfl).2, fun _ hle => by omega⟩

      obtain ⟨a₁, b₁, w₁, hst₁, hb₁, heq₁, hend₁, hint₁⟩ := hVertRep j₁ m₁ hm₁_le
      obtain ⟨a₂, b₂, w₂, hst₂, hb₂, heq₂, hend₂, hint₂⟩ := hVertRep j₂ m₂ hm₂_le
      have hxy' : projXY (w₁.1 • VStar + w₁.2.1 • (X a₁).1 + w₁.2.2 • (X b₁).1) =
          projXY (w₂.1 • VStar + w₂.2.1 • (X a₂).1 + w₂.2.2 • (X b₂).1) := by
        rwa [← heq₁, ← heq₂]
      obtain ⟨hw0_eq, hall⟩ := hWeightEq a₁ b₁ a₂ b₂ w₁ w₂ hst₁ hb₁ hst₂ hb₂ hxy'
      by_cases hc₁ : m₁ = 0 ∨ m₁ = (chFn j₁).length + 1
      · have hw₁_end : w₁.1 = 1 - C.ρ_in := hend₁ hc₁
        have hc₂ : m₂ = 0 ∨ m₂ = (chFn j₂).length + 1 := by
          by_contra hnot₂
          have hgt₂ := (hint₂ (by omega) (by omega)).2.2.2
          linarith
        obtain ⟨_, hw0₁, _, hwEnd₁⟩ := hWrapGetD
          (Z_pt ⟨2 * (inOf j₁).val, by omega⟩) (Z_pt ⟨2 * j₁.val + 1, by omega⟩) (chFn j₁)
        obtain ⟨_, hw0₂, _, hwEnd₂⟩ := hWrapGetD
          (Z_pt ⟨2 * (inOf j₂).val, by omega⟩) (Z_pt ⟨2 * j₂.val + 1, by omega⟩) (chFn j₂)
        rcases hc₁ with rfl | rfl <;> rcases hc₂ with rfl | rfl
        · change projXY (([Z_pt _] ++ chFn j₁ ++ [Z_pt _]).getD 0 0) =
            projXY (([Z_pt _] ++ chFn j₂ ++ [Z_pt _]).getD 0 0) at hxy
          rw [hw0₁, hw0₂] at hxy
          have hs := congrArg Fin.val (hZ_inj _ _ hxy)
          dsimp only at hs
          exact ⟨hBij.1 (Fin.ext (by omega)), rfl⟩
        · change projXY (([Z_pt _] ++ chFn j₁ ++ [Z_pt _]).getD 0 0) =
            projXY (([Z_pt _] ++ chFn j₂ ++ [Z_pt _]).getD ((chFn j₂).length + 1) 0) at hxy
          rw [hw0₁, hwEnd₂] at hxy
          have hs := congrArg Fin.val (hZ_inj _ _ hxy)
          dsimp only at hs; omega
        · change projXY (([Z_pt _] ++ chFn j₁ ++ [Z_pt _]).getD ((chFn j₁).length + 1) 0) =
            projXY (([Z_pt _] ++ chFn j₂ ++ [Z_pt _]).getD 0 0) at hxy
          rw [hwEnd₁, hw0₂] at hxy
          have hs := congrArg Fin.val (hZ_inj _ _ hxy)
          dsimp only at hs; omega
        · change projXY (([Z_pt _] ++ chFn j₁ ++ [Z_pt _]).getD ((chFn j₁).length + 1) 0) =
            projXY (([Z_pt _] ++ chFn j₂ ++ [Z_pt _]).getD ((chFn j₂).length + 1) 0) at hxy
          rw [hwEnd₁, hwEnd₂] at hxy
          have hs := congrArg Fin.val (hZ_inj _ _ hxy)
          dsimp only at hs
          have hj_eq : j₁ = j₂ := Fin.ext (by omega)
          subst hj_eq
          exact ⟨rfl, rfl⟩
      · have hm₁_int : 0 < m₁ ∧ m₁ ≤ (chFn j₁).length := ⟨by omega, by omega⟩
        obtain ⟨rfl, rfl, rfl, hgt₁⟩ := hint₁ hm₁_int.1 hm₁_int.2
        have hm₂_int : 0 < m₂ ∧ m₂ ≤ (chFn j₂).length := by
          by_contra hnot₂
          have hend_w₂ := hend₂ (by omega)
          linarith
        obtain ⟨rfl, rfl, rfl, _⟩ := hint₂ hm₂_int.1 hm₂_int.2
        rcases hIntWt j₁ m₁ hm₁_int.1 hm₁_int.2 with hw₁_c | hw₁_c <;>
          rcases hIntWt j₂ m₂ hm₂_int.1 hm₂_int.2 with hw₂_c | hw₂_c
        · exact hInt100 j₁ j₂ m₁ m₂ hm₁_int.1 hm₁_int.2 hm₂_int.1 hm₂_int.2 hw₁_c hw₂_c
        · rw [hw₁_c, hw₂_c] at hw0_eq; dsimp at hw0_eq; linarith
        · rw [hw₁_c, hw₂_c] at hw0_eq; dsimp at hw0_eq; linarith
        · apply hIntS j₁ j₂ m₁ m₂ hm₁_int.1 hm₁_int.2 hm₂_int.1 hm₂_int.2 hw₁_c hw₂_c
          have hu := hall (suppA j₁ m₁)
          obtain ⟨hv_a₁, _, _⟩ := hUnordDist _ _ hst₁
          rw [hw₁_c, hw₂_c] at hu
          simp only [hv_a₁.symm, ↓reduceIte, ite_self, zero_add, add_zero] at hu
          by_cases he : suppA j₁ m₁ = suppA j₂ m₂
          · exact he
          · simp only [he, ↓reduceIte] at hu; linarith

    refine ⟨hChLen1, ?_, ?_, ?_, ?_⟩
    · 
      intro j r hr
      refine ⟨?_, ?_⟩
      · intro heq
        have h10 : (1 - (1 : ℝ)) • projXY ((chChain j).getD r 0) +
            (1 : ℝ) • projXY ((chChain j).getD (r + 1) 0) =
          (1 - (0 : ℝ)) • projXY ((chChain j).getD r 0) +
            (0 : ℝ) • projXY ((chChain j).getD (r + 1) 0) := by
          simp only [sub_self, zero_smul, one_smul, zero_add, sub_zero, add_zero]
          exact heq
        have h := hEdgeInj j r hr 1 ⟨zero_le_one, le_rfl⟩ 0 ⟨le_rfl, zero_le_one⟩ h10
        norm_num at h
      · have hb1 : projXY ((chChain j).getD r 0) ∈ Metric.closedBall pStar ((3 / 4) * r_mid) :=
          Metric.mem_closedBall.mpr (hBallVert j r (Nat.lt_trans (Nat.lt_succ_self r) hr))
        have hb2 : projXY ((chChain j).getD (r + 1) 0) ∈ Metric.closedBall pStar ((3 / 4) * r_mid) :=
          Metric.mem_closedBall.mpr (hBallVert j (r + 1) hr)
        exact (convex_closedBall pStar ((3 / 4) * r_mid)).segment_subset hb1 hb2
    · 
      intro j₁ j₂ m₁ hm₁ r₂ hr₂ α hα hxy
      have hα_end : α = 0 ∨ α = 1 := by
        by_contra hnot_end
        have hα_open : α ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨lt_of_le_of_ne hα.1 (fun h => hnot_end (Or.inl h.symm)),
           lt_of_le_of_ne hα.2 (fun h => hnot_end (Or.inr h))⟩
        obtain ⟨hst₂, _, _, _, _, _, _, _, _, _, _⟩ := hEdgeProps j₂ r₂ hr₂
        obtain ⟨hb₂, heq₂, _⟩ := hwEdgeBary j₂ r₂ hr₂ α hα
        obtain ⟨hw₂_gt, hw₂_p1, hw₂_p2⟩ := hwEdgeOpen j₂ r₂ hr₂ α hα_open
        rw [heq₂] at hxy
        have hm₁_le : m₁ ≤ (chFn j₁).length + 1 := by rw [hChainLen j₁] at hm₁; omega
        have hlen1 := hChLen1 j₁
        by_cases hm0 : m₁ = 0
        · subst hm0
          have hr₁ : 0 + 1 < (chChain j₁).length := by rw [hChainLen j₁]; omega
          obtain ⟨hst₁, hbA₁, _, _, heqR₁, _, hr0_wt₁, _, _, _, _⟩ := hEdgeProps j₁ 0 hr₁
          rw [heqR₁] at hxy
          have hw0 := (hWeightEq _ _ _ _ _ _ hst₁ hbA₁ hst₂ hb₂ hxy).1
          rw [(hr0_wt₁ rfl).1] at hw0; linarith
        · by_cases hm_int : m₁ ≤ (chFn j₁).length
          · have hr₁ : m₁ + 1 < (chChain j₁).length := by rw [hChainLen j₁]; omega
            obtain ⟨hst₁, hbA₁, _, _, heqR₁, _, _, _, _, _, _⟩ := hEdgeProps j₁ m₁ hr₁
            rw [heqR₁] at hxy
            have hall := (hWeightEq _ _ _ _ _ _ hst₁ hbA₁ hst₂ hb₂ hxy).2
            have hw1_z2 : (wtA j₁ m₁).2.2 = 0 := by
              rcases hIntWt j₁ m₁ (by omega) hm_int with hw | hw <;> rw [hw]
            obtain ⟨hv_a₂, hv_b₂, ha₂_b₂⟩ := hUnordDist _ _ hst₂
            have hua := hall (suppA j₂ r₂)
            rw [hw1_z2] at hua
            simp only [hv_a₂.symm, ↓reduceIte, ha₂_b₂, ite_self, zero_add, add_zero] at hua
            have ha₂_eq : suppA j₂ r₂ = suppA j₁ m₁ := by
              by_contra hne; simp only [hne, ↓reduceIte] at hua; linarith
            have hub := hall (suppB j₂ r₂)
            rw [hw1_z2] at hub
            simp only [hv_b₂.symm, ha₂_b₂.symm, ↓reduceIte, ite_self, zero_add, add_zero] at hub
            have hb₂_eq : suppB j₂ r₂ = suppA j₁ m₁ := by
              by_contra hne; simp only [hne, ↓reduceIte] at hub; linarith
            exact ha₂_b₂ (ha₂_eq.trans hb₂_eq.symm)
          · have hm_end : m₁ = (chFn j₁).length + 1 := by omega
            subst hm_end
            have hr₁ : (chFn j₁).length + 1 < (chChain j₁).length := by rw [hChainLen j₁]; omega
            obtain ⟨hst₁, _, hbB₁, _, _, heqR1₁, _, _, hrend_wt₁, _, _⟩ :=
              hEdgeProps j₁ (chFn j₁).length hr₁
            rw [heqR1₁] at hxy
            have hw0 := (hWeightEq _ _ _ _ _ _ hst₁ hbB₁ hst₂ hb₂ hxy).1
            rw [(hrend_wt₁ rfl).2] at hw0; linarith
      rcases hα_end with rfl | rfl
      · simp only [sub_zero, one_smul, zero_smul, add_zero] at hxy
        obtain ⟨hj_eq, hm_eq⟩ := hVertInj j₁ j₂ m₁ r₂ hm₁ (Nat.lt_trans (Nat.lt_succ_self r₂) hr₂) hxy
        exact ⟨hj_eq, Or.inl ⟨hm_eq, rfl⟩⟩
      · simp only [sub_self, zero_smul, one_smul, zero_add] at hxy
        obtain ⟨hj_eq, hm_eq⟩ := hVertInj j₁ j₂ m₁ (r₂ + 1) hm₁ hr₂ hxy
        exact ⟨hj_eq, Or.inr ⟨hm_eq, rfl⟩⟩
    · 
      intro j₁ j₂ r₁ r₂ hr₁ hr₂ α₁ hα₁ α₂ hα₂ hxy
      obtain ⟨hst₁, _, _, _, _, _, _, _, _, _, _⟩ := hEdgeProps j₁ r₁ hr₁
      obtain ⟨hst₂, _, _, _, _, _, _, _, _, _, _⟩ := hEdgeProps j₂ r₂ hr₂
      have hα₁_cc : α₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hα₁.1, le_of_lt hα₁.2⟩
      have hα₂_cc : α₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hα₂.1, le_of_lt hα₂.2⟩
      obtain ⟨hb₁, heq₁, _⟩ := hwEdgeBary j₁ r₁ hr₁ α₁ hα₁_cc
      obtain ⟨hb₂, heq₂, _⟩ := hwEdgeBary j₂ r₂ hr₂ α₂ hα₂_cc
      obtain ⟨_, hp1₁, hp2₁⟩ := hwEdgeOpen j₁ r₁ hr₁ α₁ hα₁
      have hxy' := hxy
      rw [heq₁, heq₂] at hxy'
      have hall := (hWeightEq _ _ _ _ _ _ hst₁ hb₁ hst₂ hb₂ hxy').2
      obtain ⟨hv_a₁, hv_b₁, ha₁_b₁⟩ := hUnordDist _ _ hst₁
      have ha₁_mem : suppA j₁ r₁ = suppA j₂ r₂ ∨ suppA j₁ r₁ = suppB j₂ r₂ := by
        have hu := hall (suppA j₁ r₁)
        simp only [hv_a₁.symm, ↓reduceIte, ha₁_b₁, zero_add, add_zero] at hu
        by_cases h1 : suppA j₁ r₁ = suppA j₂ r₂
        · exact Or.inl h1
        · by_cases h2 : suppA j₁ r₁ = suppB j₂ r₂
          · exact Or.inr h2
          · simp only [h1, h2, ↓reduceIte, add_zero] at hu; linarith
      have hb₁_mem : suppB j₁ r₁ = suppA j₂ r₂ ∨ suppB j₁ r₁ = suppB j₂ r₂ := by
        have hu := hall (suppB j₁ r₁)
        simp only [hv_b₁.symm, ha₁_b₁.symm, ↓reduceIte, zero_add] at hu
        by_cases h1 : suppB j₁ r₁ = suppA j₂ r₂
        · exact Or.inl h1
        · by_cases h2 : suppB j₁ r₁ = suppB j₂ r₂
          · exact Or.inr h2
          · simp only [h1, h2, ↓reduceIte, add_zero] at hu; linarith
      have hpair : (suppA j₁ r₁ = suppA j₂ r₂ ∧ suppB j₁ r₁ = suppB j₂ r₂) ∨
          (suppA j₁ r₁ = suppB j₂ r₂ ∧ suppB j₁ r₁ = suppA j₂ r₂) := by
        rcases ha₁_mem with h1 | h1 <;> rcases hb₁_mem with h2 | h2
        · exact False.elim (ha₁_b₁ (h1.trans h2.symm))
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact False.elim (ha₁_b₁ (h1.trans h2.symm))
      obtain ⟨hj_eq, hr_eq⟩ := hSuppInj j₁ j₂ r₁ r₂ hr₁ hr₂ hpair
      subst hj_eq hr_eq
      exact ⟨rfl, rfl, hEdgeInj j₁ r₁ hr₁ α₁ hα₁_cc α₂ hα₂_cc hxy⟩
    · 
      intro s j r hr x hx y hy hxy
      obtain ⟨ax, bx, wx, hstx, hbx, hwx_le, hwx_eqZ, hx_eq⟩ := hRaySeg s x hx
      rw [segment_eq_image] at hy
      rcases hy with ⟨α, hα, rfl⟩
      obtain ⟨hst_y, _, _, _, _, _, hr0_wt, hrmid_wt, hrend_wt, _, _⟩ := hEdgeProps j r hr
      obtain ⟨hby, hy_eq, hwy_ge⟩ := hwEdgeBary j r hr α hα
      have hxy_bary : projXY (wx.1 • VStar + wx.2.1 • (X ax).1 + wx.2.2 • (X bx).1) =
          projXY ((w_edge j r α).1 • VStar + (w_edge j r α).2.1 • (X (suppA j r)).1 +
            (w_edge j r α).2.2 • (X (suppB j r)).1) := by
        rw [← hx_eq, ← hy_eq]; exact hxy
      have hw0_eq := (hWeightEq ax bx _ _ wx (w_edge j r α) hstx hbx hst_y hby hxy_bary).1
      have hwx_pinch : wx.1 = 1 - C.ρ_in := by linarith
      have hwy_pinch : (w_edge j r α).1 = 1 - C.ρ_in := by linarith
      have hxZ : x = projXY (Z_pt s) := hwx_eqZ hwx_pinch
      refine ⟨hxZ, ?_⟩
      obtain ⟨_, hw0_wrap, _, hwEnd_wrap⟩ := hWrapGetD
        (Z_pt ⟨2 * (inOf j).val, by omega⟩) (Z_pt ⟨2 * j.val + 1, by omega⟩) (chFn j)
      have hr_le : r ≤ (chFn j).length := by rw [hChainLen j] at hr; omega
      by_cases hr0 : r = 0
      · left
        subst hr0
        obtain ⟨hwA0, hwB0⟩ := hr0_wt rfl
        have hα0 : α = 0 := by
          dsimp [w_edge] at hwy_pinch; rw [hwA0] at hwy_pinch
          rcases hα with ⟨h0, _⟩; nlinarith
        subst hα0
        simp only [sub_zero, one_smul, zero_smul, add_zero] at hxy
        rw [hxZ] at hxy
        change projXY (Z_pt s) = projXY (([Z_pt _] ++ chFn j ++ [Z_pt _]).getD 0 0) at hxy
        rw [hw0_wrap] at hxy
        exact ⟨congrArg Fin.val (hZ_inj _ _ hxy), rfl⟩
      · by_cases hrlt : r < (chFn j).length
        · exfalso
          obtain ⟨hwA_gt, hwB_gt⟩ := hrmid_wt (by omega) hrlt
          rcases hα with ⟨h0, h1⟩
          dsimp [w_edge] at hwy_pinch
          have hpA : 0 ≤ (1 - α) * ((wtA j r).1 - (1 - C.ρ_in)) :=
            mul_nonneg (by linarith) (by linarith)
          have hpB : 0 ≤ α * ((wtB j r).1 - (1 - C.ρ_in)) :=
            mul_nonneg h0 (by linarith)
          by_cases hhalf : α ≤ 1 / 2
          · have hposA : 0 < (1 - α) * ((wtA j r).1 - (1 - C.ρ_in)) :=
              mul_pos (by linarith) (by linarith)
            linarith
          · have hposB : 0 < α * ((wtB j r).1 - (1 - C.ρ_in)) :=
              mul_pos (by linarith) (by linarith)
            linarith
        · right
          have hr_end : r = (chFn j).length := by omega
          subst hr_end
          obtain ⟨hwA_gt, hwB_end⟩ := hrend_wt rfl
          have hα1 : α = 1 := by
            dsimp [w_edge] at hwy_pinch; rw [hwB_end] at hwy_pinch
            rcases hα with ⟨_, h1⟩; nlinarith
          subst hα1
          simp only [sub_self, zero_smul, one_smul, zero_add] at hxy
          rw [hxZ] at hxy
          change projXY (Z_pt s) =
            projXY (([Z_pt _] ++ chFn j ++ [Z_pt _]).getD ((chFn j).length + 1) 0) at hxy
          rw [hwEnd_wrap] at hxy
          exact ⟨congrArg Fin.val (hZ_inj _ _ hxy), rfl⟩

  
  refine ⟨d_sep, ?_⟩
  unfold StarInnerAndRayGeometry
  dsimp only
  refine ⟨hd_sep_pos, hWZ_ne, hZ_inj, hRaySep, ?_⟩
  intro chFn inOf hBij hWiring
  exact hGPFromAtlas chFn inOf (hBuildAtlas chFn inOf hBij hWiring)


theorem uniform_collar_leg_curl_and_orbit_equiv (R : ℕ) (X : ℕ → R3 × ℝ) (v₀ k : ℕ)
    (C : StarCollarData R X v₀ k)
    (hValidC : ValidStarCollarData R X v₀ k C)
    (hCurl : LegCurlGadgetSpec)
    (orb_m orb_p : List (List (Fin k)))
    (hOrb : ValidOrbitPair C orb_m orb_p) :
    let hk_pos := Nat.pos_of_ne_zero (by cases C.hk <;> omega)
    let j0 := (⟨0, hk_pos⟩ : Fin k)
    let VStar := (X v₀).1
    let Q_star := fun s : Fin (2 * k) => plLevelPt X (X v₀).2 (C.bdyEdges s)
    let W_pt := fun s : Fin (2 * k) => (1 - C.ρ_out) • VStar + C.ρ_out • Q_star s
    let Z_pt := fun s : Fin (2 * k) => (1 - C.ρ_in) • VStar + C.ρ_in • Q_star s
    let S_pt := fun u : ℕ => (1 - C.ρ_in / 2) • VStar + (C.ρ_in / 2) • (X u).1
    let extBase := fun j : Fin k => (C.extChains j).map (plLevelPt X (X v₀).2)
    let bgBase := C.bgCycles.map (fun cyc => cyc.map (plLevelPt X (X v₀).2))
    let uncurlStrand := fun j : Fin k =>
      [Z_pt ⟨2 * j.val + 1, by omega⟩, W_pt ⟨2 * j.val + 1, by omega⟩] ++
      extBase j ++
      [W_pt ⟨2 * (C.nextIn j).val, by omega⟩, Z_pt ⟨2 * (C.nextIn j).val, by omega⟩]
    let preStrand := fun (δ : ℝ) (j : Fin k) =>
      legCurlGadget (Z_pt ⟨2 * j.val + 1, by omega⟩) (W_pt ⟨2 * j.val + 1, by omega⟩) δ ++
      extBase j ++
      legCurlGadget (W_pt ⟨2 * (C.nextIn j).val, by omega⟩) (Z_pt ⟨2 * (C.nextIn j).val, by omega⟩) δ
    let orb_p_hi := orb_p.map (fun L => L.map (fun j_in =>
      (⟨(j_in.val + k - 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k)))
    let chMid := fun j : Fin k =>
      if j.val = 1 then [VStar]
      else if j.val = 0 then ((C.highRuns ⟨0, hk_pos⟩).reverse).map S_pt
      else (C.lowRuns ⟨2 % k, Nat.mod_lt _ hk_pos⟩).map S_pt
    (∃ (δ_curl_max : ℝ) (orb_mid : List (List (Fin k))),
      δ_curl_max ∈ Set.Ioo (0 : ℝ) (1 / 8) ∧
      (k = 3 →
        (∀ L ∈ orb_mid, 1 ≤ L.length ∧ L.Nodup ∧
          ∀ idx < L.length,
            (let u := L.getD ((idx + 1) % L.length) j0
             if u.val = 1 then j0
             else if u.val = 0 then ⟨1 % k, Nat.mod_lt _ hk_pos⟩
             else ⟨2 % k, Nat.mod_lt _ hk_pos⟩) = C.nextIn (L.getD idx j0)) ∧
        (∀ j : Fin k, ∃! c : Fin orb_mid.length, j ∈ orb_mid[c.val]'c.isLt)) ∧
      (∀ δ_curl ∈ Set.Ioo (0 : ℝ) δ_curl_max,
        (IsEmbeddedPolygonalLink
           (assembleCollarFrame j0 (preStrand δ_curl) (fun j => (C.lowRuns j).map S_pt) bgBase orb_m) ∧
         PLLinkIsotopic
           (assembleCollarFrame j0 uncurlStrand (fun j => (C.lowRuns j).map S_pt) bgBase orb_m)
           (assembleCollarFrame j0 (preStrand δ_curl) (fun j => (C.lowRuns j).map S_pt) bgBase orb_m)) ∧
        (IsEmbeddedPolygonalLink
           (assembleCollarFrame j0 (preStrand δ_curl) (fun j_hi => ((C.highRuns j_hi).reverse).map S_pt) bgBase orb_p_hi) ∧
         PLLinkIsotopic
           (assembleCollarFrame j0 uncurlStrand (fun j_hi => ((C.highRuns j_hi).reverse).map S_pt) bgBase orb_p_hi)
           (assembleCollarFrame j0 (preStrand δ_curl) (fun j_hi => ((C.highRuns j_hi).reverse).map S_pt) bgBase orb_p_hi)) ∧
        (k = 3 →
          IsEmbeddedPolygonalLink
            (assembleCollarFrame j0 (preStrand δ_curl) chMid bgBase orb_mid)))) ∧
    (∀ (strand chFn : Fin k → List R3) (bg : List (List R3))
       (inOf : Fin k → Fin k) (orbs₁ orbs₂ : List (List (Fin k))),
      (∀ j : Fin k, 3 ≤ (strand j).length) →
      Function.Bijective inOf →
      (∀ L ∈ orbs₁, 1 ≤ L.length ∧ L.Nodup ∧
        ∀ idx < L.length, inOf (L.getD ((idx + 1) % L.length) j0) = C.nextIn (L.getD idx j0)) →
      (∀ j : Fin k, ∃! c : Fin orbs₁.length, j ∈ orbs₁[c.val]'c.isLt) →
      (∀ L ∈ orbs₂, 1 ≤ L.length ∧ L.Nodup ∧
        ∀ idx < L.length, inOf (L.getD ((idx + 1) % L.length) j0) = C.nextIn (L.getD idx j0)) →
      (∀ j : Fin k, ∃! c : Fin orbs₂.length, j ∈ orbs₂[c.val]'c.isLt) →
      IsEmbeddedPolygonalLink (assembleCollarFrame j0 strand chFn bg orbs₁) →
      IsEmbeddedPolygonalLink (assembleCollarFrame j0 strand chFn bg orbs₂)) :=
by
  intro hk_pos j0 VStar Q_star W_pt Z_pt S_pt extBase bgBase uncurlStrand preStrand orb_p_hi chMid

  
  
  
  have hCurve_seg : ∀ (V : List R3), 3 ≤ V.length →
      ∀ (m : ℕ) (hm : m < V.length) (α : ℝ), 0 ≤ α → α < 1 →
      plCurve V ((m : ℝ) + α) =
        (1 - α) • V[m]'hm + α • V[(m + 1) % V.length]'(Nat.mod_lt _ (by omega)) := by
    intro V hV3 m hm α hα0 hα1
    have hV0 : V.length ≠ 0 := by omega
    unfold plCurve
    rw [dif_neg hV0]
    dsimp only
    have hn_pos : (0 : ℝ) < (V.length : ℝ) := by exact_mod_cast (show 0 < V.length by omega)
    have hm1_le : (m : ℝ) + 1 ≤ (V.length : ℝ) := by exact_mod_cast (show m + 1 ≤ V.length by omega)
    have ht0 : 0 ≤ (m : ℝ) + α := by positivity
    have htn : (m : ℝ) + α < (V.length : ℝ) := by linarith
    have hfl_div : Int.floor (((m : ℝ) + α) / (V.length : ℝ)) = 0 := by
      rw [Int.floor_eq_zero_iff]
      exact ⟨div_nonneg ht0 (le_of_lt hn_pos), (div_lt_one hn_pos).mpr htn⟩
    let s₀ : ℝ := ((m : ℝ) + α) - (V.length : ℝ) *
      (Int.floor (((m : ℝ) + α) / (V.length : ℝ)) : ℝ)
    let k₀ : ℕ := (Int.floor s₀).toNat
    let α₀ : ℝ := s₀ - (k₀ : ℝ)
    change (1 - α₀) • V[k₀ % V.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hV0)) +
      α₀ • V[(k₀ + 1) % V.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hV0)) = _
    have hs₀ : s₀ = (m : ℝ) + α := by dsimp [s₀]; rw [hfl_div]; simp
    have hk₀ : k₀ = m := by
      dsimp [k₀]
      rw [hs₀, Int.floor_natCast_add, Int.floor_eq_zero_iff.mpr ⟨hα0, hα1⟩, add_zero,
        Int.toNat_natCast]
    have hα₀ : α₀ = α := by dsimp [α₀]; rw [hs₀, hk₀]; ring
    have hv1 : V[k₀ % V.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hV0)) = V[m]'hm := by
      have hidx : k₀ % V.length = m := by rw [hk₀]; exact Nat.mod_eq_of_lt hm
      have ha : ∀ h_i : k₀ % V.length < V.length, V[k₀ % V.length]'h_i = V[m]'hm := by
        intro _; simp only [hidx]
      exact ha _
    have hv2 : V[(k₀ + 1) % V.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hV0)) =
        V[(m + 1) % V.length]'(Nat.mod_lt _ (by omega)) := by
      have hidx : (k₀ + 1) % V.length = (m + 1) % V.length := by rw [hk₀]
      have ha : ∀ h_i : (k₀ + 1) % V.length < V.length,
          V[(k₀ + 1) % V.length]'h_i = V[(m + 1) % V.length]'(Nat.mod_lt _ (by omega)) := by
        intro _; simp only [hidx]
      exact ha _
    rw [hα₀, hv1, hv2]

  have hCurve_vert : ∀ (V : List R3), 3 ≤ V.length →
      ∀ (m : ℕ) (hm : m < V.length), plCurve V (m : ℝ) = V[m]'hm := by
    intro V hV3 m hm
    simpa using hCurve_seg V hV3 m hm 0 le_rfl zero_lt_one

  have hCurve_decomp : ∀ (V : List R3), 3 ≤ V.length →
      ∀ t ∈ Set.Ico (0 : ℝ) (V.length : ℝ),
      ∃ (m : ℕ) (hm : m < V.length) (α : ℝ),
        0 ≤ α ∧ α < 1 ∧ t = (m : ℝ) + α ∧
        plCurve V t =
          (1 - α) • V[m]'hm + α • V[(m + 1) % V.length]'(Nat.mod_lt _ (by omega)) := by
    intro V hV3 t ⟨ht0, htn⟩
    let m : ℕ := (Int.floor t).toNat
    have hfl0 : 0 ≤ Int.floor t := Int.floor_nonneg.mpr ht0
    have hfl_lt : Int.floor t < (V.length : ℤ) := Int.floor_lt.mpr (by exact_mod_cast htn)
    have hm_int : (m : ℤ) = Int.floor t := Int.toNat_of_nonneg hfl0
    have hm_lt : m < V.length := by omega
    have hm_real : (m : ℝ) = (Int.floor t : ℝ) := by exact_mod_cast hm_int
    let α : ℝ := t - (m : ℝ)
    have hα0 : 0 ≤ α := by dsimp [α]; rw [hm_real]; linarith [Int.floor_le t]
    have hα1 : α < 1 := by dsimp [α]; rw [hm_real]; linarith [Int.lt_floor_add_one t]
    have ht_eq : t = (m : ℝ) + α := by dsimp [α]; ring
    exact ⟨m, hm_lt, α, hα0, hα1, ht_eq, ht_eq ▸ hCurve_seg V hV3 m hm_lt α hα0 hα1⟩

  have hImg_eq_union : ∀ (V : List R3), 3 ≤ V.length → plPolyImage V = plEdgeUnion V := by
    intro V hV3
    apply Set.Subset.antisymm
    · rintro x ⟨t, ht, rfl⟩
      obtain ⟨m, hm, α, hα0, hα1, _, hcur⟩ := hCurve_decomp V hV3 t ht
      rw [hcur]
      unfold plEdgeUnion
      rw [Set.mem_iUnion]
      refine ⟨⟨m, hm⟩, ?_⟩
      rw [segment_eq_image]
      exact ⟨α, ⟨hα0, le_of_lt hα1⟩, rfl⟩
    · intro x hx
      unfold plEdgeUnion at hx
      rw [Set.mem_iUnion] at hx
      rcases hx with ⟨⟨m, hm⟩, hx_seg⟩
      rw [segment_eq_image] at hx_seg
      rcases hx_seg with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      rcases lt_or_eq_of_le hθ1 with hθ_lt | rfl
      · refine ⟨(m : ℝ) + θ, ⟨by positivity, ?_⟩, hCurve_seg V hV3 m hm θ hθ0 hθ_lt⟩
        have hm1 : (m : ℝ) + 1 ≤ (V.length : ℝ) := by exact_mod_cast (show m + 1 ≤ V.length by omega)
        linarith
      · simp only [sub_self, zero_smul, one_smul, zero_add]
        let m' : ℕ := (m + 1) % V.length
        have hm' : m' < V.length := Nat.mod_lt _ (by omega)
        exact ⟨(m' : ℝ), ⟨by positivity, by exact_mod_cast hm'⟩, hCurve_vert V hV3 m' hm'⟩

  have hRot_one : ∀ (v : R3) (vs : List R3),
      IsSimplePoly (v :: vs) →
      IsSimplePoly (vs ++ [v]) ∧ plPolyImage (vs ++ [v]) = plPolyImage (v :: vs) := by
    intro v vs hSimp₁
    let V₁ : List R3 := v :: vs
    let V₂ : List R3 := vs ++ [v]
    have hlen₁ : 3 ≤ V₁.length := hSimp₁.1
    let m_vs : ℕ := vs.length
    have hm_vs : 2 ≤ m_vs := by simp [V₁, m_vs] at hlen₁; omega
    let n : ℕ := m_vs + 1
    have hn_V₁ : V₁.length = n := by simp [V₁, n, m_vs]
    have hn_V₂ : V₂.length = n := by simp [V₂, n, m_vs]
    have hlen₂ : 3 ≤ V₂.length := by omega
    let rotP : ℝ → ℝ := fun s => if s < (m_vs : ℝ) then s + 1 else s - (m_vs : ℝ)
    have hrot_mem : ∀ s ∈ Set.Ico (0 : ℝ) (n : ℝ), rotP s ∈ Set.Ico (0 : ℝ) (n : ℝ) := by
      intro s ⟨hs0, hsn⟩
      have hn_eq : (n : ℝ) = (m_vs : ℝ) + 1 := by exact_mod_cast (rfl : n = m_vs + 1)
      dsimp [rotP]
      split_ifs with hlt <;> exact ⟨by linarith, by linarith⟩
    have hrot_inj : ∀ s ∈ Set.Ico (0 : ℝ) (n : ℝ), ∀ t ∈ Set.Ico (0 : ℝ) (n : ℝ),
        rotP s = rotP t → s = t := by
      intro s ⟨hs0, hsn⟩ t ⟨ht0, htn⟩ heq
      have hn_eq : (n : ℝ) = (m_vs : ℝ) + 1 := by exact_mod_cast (rfl : n = m_vs + 1)
      dsimp [rotP] at heq
      split_ifs at heq with hs ht ht <;> linarith
    have hrot_surj : ∀ u ∈ Set.Ico (0 : ℝ) (n : ℝ),
        ∃ s ∈ Set.Ico (0 : ℝ) (n : ℝ), rotP s = u := by
      intro u ⟨hu0, hun⟩
      have hn_eq : (n : ℝ) = (m_vs : ℝ) + 1 := by exact_mod_cast (rfl : n = m_vs + 1)
      have hm_pos : (2 : ℝ) ≤ (m_vs : ℝ) := by exact_mod_cast hm_vs
      by_cases hu1 : u < 1
      · refine ⟨u + (m_vs : ℝ), ⟨by linarith, by linarith⟩, ?_⟩
        dsimp [rotP]; rw [if_neg (by linarith)]; ring
      · refine ⟨u - 1, ⟨by linarith, by linarith⟩, ?_⟩
        dsimp [rotP]; rw [if_pos (by linarith)]; ring
    have hV₂_get : ∀ (m : ℕ) (hm : m < n),
        V₂[m]'(hn_V₂ ▸ hm) = V₁[(m + 1) % n]'(hn_V₁ ▸ Nat.mod_lt _ (by omega)) := by
      intro m hm
      by_cases hm_lt : m < m_vs
      · have hmod : (m + 1) % n = m + 1 := Nat.mod_eq_of_lt (by omega)
        have hL : V₂[m]'(hn_V₂ ▸ hm) = vs[m]'hm_lt := by
          dsimp [V₂]; rw [List.getElem_append_left hm_lt]
        have hR : V₁[(m + 1) % n]'(hn_V₁ ▸ Nat.mod_lt _ (by omega)) = vs[m]'hm_lt := by
          have h1 : ∀ h_idx : (m + 1) % n < V₁.length,
              V₁[(m + 1) % n]'h_idx = V₁[m + 1]'(by rw [hn_V₁]; omega) := by
            intro _; simp only [hmod]
          rw [h1]; rfl
        exact hL.trans hR.symm
      · have hm_eq : m = m_vs := by omega
        subst hm_eq
        have hmod : (m_vs + 1) % n = 0 := Nat.mod_self n
        have hL : V₂[m_vs]'(hn_V₂ ▸ hm) = v := by
          dsimp [V₂]; rw [List.getElem_append_right (le_refl vs.length)]; simp [m_vs]
        have hR : V₁[(m_vs + 1) % n]'(hn_V₁ ▸ Nat.mod_lt _ (by omega)) = v := by
          have h1 : ∀ h_idx : (m_vs + 1) % n < V₁.length,
              V₁[(m_vs + 1) % n]'h_idx = V₁[0]'(by rw [hn_V₁]; omega) := by
            intro _; simp only [hmod]
          rw [h1]; rfl
        exact hL.trans hR.symm
    have hCurve_rot : ∀ s ∈ Set.Ico (0 : ℝ) (n : ℝ),
        plCurve V₂ s = plCurve V₁ (rotP s) := by
      intro s hs
      have hs₂ : s ∈ Set.Ico (0 : ℝ) (V₂.length : ℝ) := by rwa [hn_V₂]
      obtain ⟨m, hm₂, α, hα0, hα1, rfl, hcur₂⟩ := hCurve_decomp V₂ hlen₂ s hs₂
      have hm : m < n := hn_V₂ ▸ hm₂
      rw [hcur₂]
      by_cases hm_lt : m < m_vs
      · have hs_lt : (m : ℝ) + α < (m_vs : ℝ) := by
          have hm1 : (m : ℝ) + 1 ≤ (m_vs : ℝ) := by exact_mod_cast (show m + 1 ≤ m_vs by omega)
          linarith
        have hrot_eq : rotP ((m : ℝ) + α) = ((m + 1 : ℕ) : ℝ) + α := by
          dsimp [rotP]; rw [if_pos hs_lt]; push_cast; ring
        rw [hrot_eq, hCurve_seg V₁ hlen₁ (m + 1) (by rw [hn_V₁]; omega) α hα0 hα1]
        have hv1 : V₂[m]'hm₂ = V₁[m + 1]'(by rw [hn_V₁]; omega) := by
          have h := hV₂_get m hm
          have hmod : (m + 1) % n = m + 1 := Nat.mod_eq_of_lt (by omega)
          simpa [hmod] using h
        have hv2 : V₂[(m + 1) % V₂.length]'(Nat.mod_lt _ (by omega)) =
            V₁[(m + 1 + 1) % V₁.length]'(Nat.mod_lt _ (by omega)) := by
          have hmod1 : (m + 1) % V₂.length = m + 1 := by
            rw [hn_V₂]; exact Nat.mod_eq_of_lt (by omega)
          have h := hV₂_get (m + 1) (by omega)
          simpa [hmod1, hn_V₁] using h
        rw [hv1, hv2]
      · have hm_eq : m = m_vs := by omega
        subst hm_eq
        have hs_nlt : ¬ ((m_vs : ℝ) + α < (m_vs : ℝ)) := by linarith
        have hrot_eq : rotP ((m_vs : ℝ) + α) = ((0 : ℕ) : ℝ) + α := by
          dsimp [rotP]; rw [if_neg hs_nlt]; simp
        rw [hrot_eq, hCurve_seg V₁ hlen₁ 0 (by rw [hn_V₁]; omega) α hα0 hα1]
        have hv1 : V₂[m_vs]'hm₂ = V₁[0]'(by rw [hn_V₁]; omega) := by
          have h := hV₂_get m_vs hm
          have hmod : (m_vs + 1) % n = 0 := Nat.mod_self n
          simpa [hmod] using h
        have hv2 : V₂[(m_vs + 1) % V₂.length]'(Nat.mod_lt _ (by omega)) =
            V₁[(0 + 1) % V₁.length]'(Nat.mod_lt _ (by omega)) := by
          have hmod2 : (m_vs + 1) % V₂.length = 0 := by rw [hn_V₂]; exact Nat.mod_self n
          have h := hV₂_get 0 (by omega)
          simpa [hmod2, hn_V₁] using h
        rw [hv1, hv2]
    have hImg_eq : plPolyImage V₂ = plPolyImage V₁ := by
      ext x
      simp only [plPolyImage, Set.mem_image, hn_V₁, hn_V₂]
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact ⟨rotP s, hrot_mem s hs, (hCurve_rot s hs).symm⟩
      · rintro ⟨u, hu, rfl⟩
        obtain ⟨s, hs, rfl⟩ := hrot_surj u hu
        exact ⟨s, hs, hCurve_rot s hs⟩
    have hSimp₂ : IsSimplePoly V₂ := by
      refine ⟨hlen₂, ?_⟩
      intro s hs t ht heq
      rw [hn_V₂] at hs ht
      rw [hCurve_rot s hs, hCurve_rot t ht] at heq
      have hrot_eq := hSimp₁.2 (rotP s) (by rw [hn_V₁]; exact hrot_mem s hs)
        (rotP t) (by rw [hn_V₁]; exact hrot_mem t ht) heq
      exact hrot_inj s hs t ht hrot_eq
    exact ⟨hSimp₂, hImg_eq⟩

  have hRot_block : ∀ (U V : List R3),
      IsSimplePoly (U ++ V) →
      IsSimplePoly (V ++ U) ∧ plPolyImage (V ++ U) = plPolyImage (U ++ V) := by
    intro U
    induction U with
    | nil =>
        intro V hSimp
        rw [List.append_nil, List.nil_append]
        rw [List.nil_append] at hSimp
        exact ⟨hSimp, rfl⟩
    | cons u us ih =>
        intro V hSimp
        have h1 : (u :: us) ++ V = u :: (us ++ V) := rfl
        rw [h1] at hSimp
        obtain ⟨hSimp1, hImg1⟩ := hRot_one u (us ++ V) hSimp
        have h2 : (us ++ V) ++ [u] = us ++ (V ++ [u]) := List.append_assoc us V [u]
        rw [h2] at hSimp1
        obtain ⟨hSimp2, hImg2⟩ := ih (V ++ [u]) hSimp1
        have h3 : (V ++ [u]) ++ us = V ++ (u :: us) := by simp [List.append_assoc]
        rw [h3] at hSimp2 hImg2
        exact ⟨hSimp2, hImg2.trans (h2 ▸ hImg1)⟩

  have hSimple_vert_inj : ∀ (P : List R3), IsSimplePoly P →
      ∀ (i₁ : ℕ) (hi₁ : i₁ < P.length) (i₂ : ℕ) (hi₂ : i₂ < P.length),
      P[i₁]'hi₁ = P[i₂]'hi₂ → i₁ = i₂ := by
    intro P hSimp i₁ hi₁ i₂ hi₂ heq
    have hc1 := hCurve_vert P hSimp.1 i₁ hi₁
    have hc2 := hCurve_vert P hSimp.1 i₂ hi₂
    have hr := hSimp.2 (i₁ : ℝ) ⟨by positivity, by exact_mod_cast hi₁⟩
      (i₂ : ℝ) ⟨by positivity, by exact_mod_cast hi₂⟩ (by rw [hc1, hc2, heq])
    exact_mod_cast hr

  have hSimple_edge_inter : ∀ (P : List R3), IsSimplePoly P →
      ∀ (k₁ k₂ : Fin P.length), k₁.val ≠ k₂.val →
      let A₁ := P[k₁.val]'k₁.isLt
      let B₁ := P[(k₁.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₁.isLt))
      let A₂ := P[k₂.val]'k₂.isLt
      let B₂ := P[(k₂.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₂.isLt))
      ¬ (B₁ = A₂ ∧ A₁ = B₂) ∧
      ∀ x ∈ segment ℝ A₁ B₁ ∩ segment ℝ A₂ B₂,
        (x = B₁ ∧ B₁ = A₂) ∨ (x = A₁ ∧ A₁ = B₂) := by
    intro P hSimp k₁ k₂ hne A₁ B₁ A₂ B₂
    have hn3 : 3 ≤ P.length := hSimp.1
    have hsucc_inj : ∀ a b : ℕ, a < P.length → b < P.length →
        (a + 1) % P.length = (b + 1) % P.length → a = b := by
      intro a b ha hb hmod
      by_cases ha1 : a + 1 < P.length <;> by_cases hb1 : b + 1 < P.length
      · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at hmod; omega
      · have hb_eq : b + 1 = P.length := by omega
        rw [Nat.mod_eq_of_lt ha1, hb_eq, Nat.mod_self] at hmod; omega
      · have ha_eq : a + 1 = P.length := by omega
        rw [ha_eq, Nat.mod_self, Nat.mod_eq_of_lt hb1] at hmod; omega
      · omega
    refine ⟨?_, ?_⟩
    · rintro ⟨hBA, hAB⟩
      have h1 : (k₁.val + 1) % P.length = k₂.val :=
        hSimple_vert_inj P hSimp _ (Nat.mod_lt _ (by omega)) _ k₂.isLt hBA
      have h2 : k₁.val = (k₂.val + 1) % P.length :=
        hSimple_vert_inj P hSimp _ k₁.isLt _ (Nat.mod_lt _ (by omega)) hAB
      by_cases hk2 : k₂.val + 1 < P.length
      · rw [Nat.mod_eq_of_lt hk2] at h2
        rw [h2] at h1
        by_cases hk22 : k₂.val + 2 < P.length
        · rw [Nat.mod_eq_of_lt hk22] at h1; omega
        · have heq : k₂.val + 1 + 1 = P.length := by omega
          rw [heq, Nat.mod_self] at h1; omega
      · have heq : k₂.val + 1 = P.length := by omega
        rw [heq, Nat.mod_self] at h2
        rw [h2, zero_add, Nat.mod_eq_of_lt (by omega : 1 < P.length)] at h1
        omega
    · rintro x ⟨hx₁, hx₂⟩
      rw [segment_eq_image] at hx₁ hx₂
      rcases hx₁ with ⟨α₁, ⟨hα₁0, hα₁1⟩, hx₁_eq⟩
      rcases hx₂ with ⟨α₂, ⟨hα₂0, hα₂1⟩, hx₂_eq⟩
      rcases lt_or_eq_of_le hα₁1 with hα₁_lt | rfl <;>
        rcases lt_or_eq_of_le hα₂1 with hα₂_lt | rfl
      · exfalso
        have hc1 : plCurve P ((k₁.val : ℝ) + α₁) = x := by
          rw [hCurve_seg P hn3 k₁.val k₁.isLt α₁ hα₁0 hα₁_lt]; exact hx₁_eq
        have hc2 : plCurve P ((k₂.val : ℝ) + α₂) = x := by
          rw [hCurve_seg P hn3 k₂.val k₂.isLt α₂ hα₂0 hα₂_lt]; exact hx₂_eq
        have hk1_le : (k₁.val : ℝ) + 1 ≤ (P.length : ℝ) := by
          exact_mod_cast (show k₁.val + 1 ≤ P.length by omega)
        have hk2_le : (k₂.val : ℝ) + 1 ≤ (P.length : ℝ) := by
          exact_mod_cast (show k₂.val + 1 ≤ P.length by omega)
        have ht_eq := hSimp.2 ((k₁.val : ℝ) + α₁) ⟨by positivity, by linarith⟩
          ((k₂.val : ℝ) + α₂) ⟨by positivity, by linarith⟩ (hc1.trans hc2.symm)
        have hfl := congrArg Int.floor ht_eq
        rw [Int.floor_natCast_add, Int.floor_natCast_add,
          Int.floor_eq_zero_iff.mpr ⟨hα₁0, hα₁_lt⟩,
          Int.floor_eq_zero_iff.mpr ⟨hα₂0, hα₂_lt⟩, add_zero, add_zero] at hfl
        exact hne (by exact_mod_cast hfl)
      · right
        simp only [sub_self, zero_smul, one_smul, zero_add] at hx₂_eq
        let m₂ : ℕ := (k₂.val + 1) % P.length
        have hm₂ : m₂ < P.length := Nat.mod_lt _ (by omega)
        have hc1 : plCurve P ((k₁.val : ℝ) + α₁) = x := by
          rw [hCurve_seg P hn3 k₁.val k₁.isLt α₁ hα₁0 hα₁_lt]; exact hx₁_eq
        have hc2 : plCurve P (m₂ : ℝ) = x := by
          rw [hCurve_vert P hn3 m₂ hm₂]; exact hx₂_eq
        have hk1_le : (k₁.val : ℝ) + 1 ≤ (P.length : ℝ) := by
          exact_mod_cast (show k₁.val + 1 ≤ P.length by omega)
        have ht_eq := hSimp.2 ((k₁.val : ℝ) + α₁) ⟨by positivity, by linarith⟩
          (m₂ : ℝ) ⟨by positivity, by exact_mod_cast hm₂⟩ (hc1.trans hc2.symm)
        have hfl := congrArg Int.floor ht_eq
        rw [Int.floor_natCast_add, Int.floor_eq_zero_iff.mpr ⟨hα₁0, hα₁_lt⟩, add_zero,
          Int.floor_natCast] at hfl
        have hk1_eq : (k₁.val : ℝ) = (m₂ : ℝ) := by exact_mod_cast hfl
        have hα₁_zero : α₁ = 0 := by linarith
        rw [hα₁_zero] at hx₁_eq
        simp only [sub_zero, one_smul, zero_smul, add_zero] at hx₁_eq
        exact ⟨hx₁_eq.symm, hx₁_eq.trans hx₂_eq.symm⟩
      · left
        simp only [sub_self, zero_smul, one_smul, zero_add] at hx₁_eq
        let m₁ : ℕ := (k₁.val + 1) % P.length
        have hm₁ : m₁ < P.length := Nat.mod_lt _ (by omega)
        have hc1 : plCurve P (m₁ : ℝ) = x := by
          rw [hCurve_vert P hn3 m₁ hm₁]; exact hx₁_eq
        have hc2 : plCurve P ((k₂.val : ℝ) + α₂) = x := by
          rw [hCurve_seg P hn3 k₂.val k₂.isLt α₂ hα₂0 hα₂_lt]; exact hx₂_eq
        have hk2_le : (k₂.val : ℝ) + 1 ≤ (P.length : ℝ) := by
          exact_mod_cast (show k₂.val + 1 ≤ P.length by omega)
        have ht_eq := hSimp.2 (m₁ : ℝ) ⟨by positivity, by exact_mod_cast hm₁⟩
          ((k₂.val : ℝ) + α₂) ⟨by positivity, by linarith⟩ (hc1.trans hc2.symm)
        have hfl := congrArg Int.floor ht_eq
        rw [Int.floor_natCast, Int.floor_natCast_add,
          Int.floor_eq_zero_iff.mpr ⟨hα₂0, hα₂_lt⟩, add_zero] at hfl
        have hk2_eq : (m₁ : ℝ) = (k₂.val : ℝ) := by exact_mod_cast hfl
        have hα₂_zero : α₂ = 0 := by linarith
        rw [hα₂_zero] at hx₂_eq
        simp only [sub_zero, one_smul, zero_smul, add_zero] at hx₂_eq
        exact ⟨hx₁_eq.symm, hx₁_eq.trans hx₂_eq.symm⟩
      · exfalso
        simp only [sub_self, zero_smul, one_smul, zero_add] at hx₁_eq hx₂_eq
        have hB_eq : B₁ = B₂ := hx₁_eq.trans hx₂_eq.symm
        have hmod_eq := hSimple_vert_inj P hSimp _ (Nat.mod_lt _ (by omega))
          _ (Nat.mod_lt _ (by omega)) hB_eq
        exact hne (hsucc_inj k₁.val k₂.val k₁.isLt k₂.isLt hmod_eq)

  have hGlobal_inj : ∀ (polys : List (List R3)), IsEmbeddedPolygonalLink polys →
      ∀ (i₁ i₂ : Fin polys.length)
        (v₁ : Fin (polys[i₁.val]'i₁.isLt).length)
        (v₂ : Fin (polys[i₂.val]'i₂.isLt).length),
        (polys[i₁.val]'i₁.isLt)[v₁.val]'v₁.isLt = (polys[i₂.val]'i₂.isLt)[v₂.val]'v₂.isLt →
        i₁ = i₂ ∧ v₁.val = v₂.val := by
    intro polys hEmb i₁ i₂ v₁ v₂ heq
    let P₁ := polys[i₁.val]'i₁.isLt
    let P₂ := polys[i₂.val]'i₂.isLt
    have hSimp₁ : IsSimplePoly P₁ := hEmb.2.1 P₁ (List.getElem_mem i₁.isLt)
    have hSimp₂ : IsSimplePoly P₂ := hEmb.2.1 P₂ (List.getElem_mem i₂.isLt)
    have hmem₁ : P₁[v₁.val]'v₁.isLt ∈ plPolyImage P₁ :=
      ⟨(v₁.val : ℝ), ⟨by positivity, by exact_mod_cast v₁.isLt⟩,
        hCurve_vert P₁ hSimp₁.1 v₁.val v₁.isLt⟩
    have hmem₂ : P₂[v₂.val]'v₂.isLt ∈ plPolyImage P₂ :=
      ⟨(v₂.val : ℝ), ⟨by positivity, by exact_mod_cast v₂.isLt⟩,
        hCurve_vert P₂ hSimp₂.1 v₂.val v₂.isLt⟩
    have hi_eq : i₁ = i₂ := by
      by_contra hne
      exact Set.disjoint_left.mp (hEmb.2.2 i₁ i₂ hne) hmem₁ (heq ▸ hmem₂)
    subst hi_eq
    exact ⟨rfl, hSimple_vert_inj P₁ hSimp₁ v₁.val v₁.isLt v₂.val v₂.isLt heq⟩

  
  
  
  rcases hValidC with ⟨hr_ext_pos, hρ_out_pos, _, _, _, _, _, _, _, hRuns, _, _,
    hExtChains, _, _, _, hRad, _, _, _, hUncurlEmb⟩
  rcases hOrb with ⟨hOrb_m_cyc, hOrb_m_uniq, hOrb_p_cyc, hOrb_p_uniq⟩

  have hWZ_xy : ∀ s : Fin (2 * k), projXY (W_pt s) ≠ projXY (Z_pt s) := by
    intro s heq
    let r_mid : ℝ := C.ρ_out * C.r_ext
    have hr_mid_pos : 0 < r_mid := mul_pos hρ_out_pos hr_ext_pos
    obtain ⟨_, hW_rad, _, hZ_dist⟩ := hRad s
    let z : ℝ × ℝ := projXY (Z_pt s) - projXY VStar
    have hW_eq : projXY (W_pt s) - projXY VStar = z := by
      dsimp [z]; rw [heq]
    rw [hW_eq] at hW_rad
    unfold polarRadius at hW_rad
    have hz_dist : max |z.1| |z.2| ≤ (3 / 4) * r_mid := by
      simpa [z, Prod.dist_eq, Real.dist_eq] using hZ_dist
    have hz1_abs : |z.1| ≤ (3 / 4) * r_mid := le_trans (le_max_left _ _) hz_dist
    have hz2_abs : |z.2| ≤ (3 / 4) * r_mid := le_trans (le_max_right _ _) hz_dist
    have hz1_sq : z.1 ^ 2 ≤ ((3 / 4) * r_mid) ^ 2 := by
      rw [← sq_abs z.1]; nlinarith [abs_nonneg z.1]
    have hz2_sq : z.2 ^ 2 ≤ ((3 / 4) * r_mid) ^ 2 := by
      rw [← sq_abs z.2]; nlinarith [abs_nonneg z.2]
    have hrad_sq : (4 * r_mid) ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2 := by
      have hsq : (4 * r_mid) ^ 2 ≤ (Real.sqrt (z.1 ^ 2 + z.2 ^ 2)) ^ 2 := by nlinarith
      rwa [Real.sq_sqrt (by positivity)] at hsq
    nlinarith [sq_pos_of_pos hr_mid_pos]

  let φ : Fin k → Fin k := fun j_in => ⟨(j_in.val + k - 1) % k, Nat.mod_lt _ hk_pos⟩
  let ψ : Fin k → Fin k := fun j => ⟨(j.val + 1) % k, Nat.mod_lt _ hk_pos⟩
  have hψφ : ∀ x : Fin k, ψ (φ x) = x := by
    intro x; apply Fin.ext; dsimp only [φ, ψ]; have := x.isLt; rcases C.hk with rfl | rfl <;> omega
  have hφψ : ∀ x : Fin k, φ (ψ x) = x := by
    intro x; apply Fin.ext; dsimp only [φ, ψ]; have := x.isLt; rcases C.hk with rfl | rfl <;> omega
  have hφ_inj : Function.Injective φ := Function.LeftInverse.injective hψφ
  have hψ_bij : Function.Bijective ψ :=
    ⟨Function.LeftInverse.injective hφψ, Function.RightInverse.surjective hψφ⟩

  have hOrb_p_hi_cyc : ∀ L' ∈ orb_p_hi, 1 ≤ L'.length ∧ L'.Nodup ∧
      ∀ idx < L'.length, ψ (L'.getD ((idx + 1) % L'.length) j0) = C.nextIn (L'.getD idx j0) := by
    intro L' hL'
    dsimp only [orb_p_hi] at hL'
    rw [List.mem_map] at hL'
    rcases hL' with ⟨L, hL_mem, rfl⟩
    obtain ⟨hL_len, hL_nd, hL_step⟩ := hOrb_p_cyc L hL_mem
    refine ⟨by simpa using hL_len, hL_nd.map hφ_inj, ?_⟩
    intro idx hidx
    have hidx_L : idx < L.length := by simpa using hidx
    have hmod_L : (idx + 1) % L.length < L.length := Nat.mod_lt _ (by omega)
    have hmod_map : (idx + 1) % (L.map φ).length < (L.map φ).length := by simpa using hmod_L
    rw [List.getD_eq_getElem _ j0 hmod_map, List.getD_eq_getElem _ j0 hidx]
    simp only [List.length_map, List.getElem_map]
    rw [hψφ]
    have hstep := hL_step idx hidx_L
    have hlhs : L.getD ((idx + 1) % L.length) ⟨0, hk_pos⟩ = L[(idx + 1) % L.length]'hmod_L :=
      List.getD_eq_getElem _ _ hmod_L
    have harg : (⟨((L.getD idx ⟨0, hk_pos⟩).val + k - 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) =
        φ (L[idx]'hidx_L) := by
      apply Fin.ext; dsimp only [φ]; rw [List.getD_eq_getElem _ _ hidx_L]
    exact hlhs.symm.trans (hstep.trans (congrArg C.nextIn harg))

  have hOrb_p_hi_uniq : ∀ j : Fin k, ∃! c : Fin orb_p_hi.length, j ∈ orb_p_hi[c.val]'c.isLt := by
    intro j
    obtain ⟨c₀, hc₀_mem, hc₀_uniq⟩ := hOrb_p_uniq (ψ j)
    have hlen_eq : orb_p_hi.length = orb_p.length := List.length_map _
    have hc₀_lt : c₀.val < orb_p_hi.length := by have := c₀.isLt; omega
    refine ⟨⟨c₀.val, hc₀_lt⟩, ?_, ?_⟩
    · dsimp only [orb_p_hi]; rw [List.getElem_map, List.mem_map]
      exact ⟨ψ j, hc₀_mem, hφψ j⟩
    · intro c hc
      have hc_lt : c.val < orb_p.length := by have := c.isLt; omega
      dsimp only [orb_p_hi] at hc
      rw [List.getElem_map, List.mem_map] at hc
      rcases hc with ⟨x, hx_mem, rfl⟩
      have hx_eq : x = ψ (φ x) := (hψφ x).symm
      rw [hx_eq] at hx_mem
      have hc_eq := hc₀_uniq ⟨c.val, hc_lt⟩ hx_mem
      exact Fin.ext (congrArg (fun x : Fin orb_p.length => x.val) hc_eq)

  have hEmbLow0 : IsEmbeddedPolygonalLink
      (assembleCollarFrame j0 uncurlStrand (fun j => (C.lowRuns j).map S_pt) bgBase orb_m) :=
    hUncurlEmb orb_m (fun j => (C.lowRuns j).map S_pt) id Function.bijective_id
      hOrb_m_cyc hOrb_m_uniq (Or.inl (fun _ => ⟨rfl, rfl⟩))

  have hEmbHigh0 : IsEmbeddedPolygonalLink
      (assembleCollarFrame j0 uncurlStrand
        (fun j_hi => ((C.highRuns j_hi).reverse).map S_pt) bgBase orb_p_hi) :=
    hUncurlEmb orb_p_hi (fun j_hi => ((C.highRuns j_hi).reverse).map S_pt) ψ hψ_bij
      hOrb_p_hi_cyc hOrb_p_hi_uniq (Or.inr (Or.inl (fun _ => ⟨rfl, rfl⟩)))

  have hMidEx : ∃ orb_mid : List (List (Fin k)),
      (∀ L ∈ orb_mid, 1 ≤ L.length ∧ L.Nodup) ∧
      (∀ j : Fin k, ∃! c : Fin orb_mid.length, j ∈ orb_mid[c.val]'c.isLt) ∧
      (k = 3 →
        (∀ L ∈ orb_mid, 1 ≤ L.length ∧ L.Nodup ∧
          ∀ idx < L.length,
            (let u := L.getD ((idx + 1) % L.length) j0
             if u.val = 1 then j0
             else if u.val = 0 then ⟨1 % k, Nat.mod_lt _ hk_pos⟩
             else ⟨2 % k, Nat.mod_lt _ hk_pos⟩) = C.nextIn (L.getD idx j0)) ∧
        (∀ j : Fin k, ∃! c : Fin orb_mid.length, j ∈ orb_mid[c.val]'c.isLt)) ∧
      (k = 3 →
        IsEmbeddedPolygonalLink (assembleCollarFrame j0 uncurlStrand chMid bgBase orb_mid)) := by
    by_cases hk3 : k = 3
    · subst hk3
      let inOf₃ : Fin 3 → Fin 3 := fun u =>
        if u.val = 1 then j0
        else if u.val = 0 then ⟨1 % 3, Nat.mod_lt _ hk_pos⟩
        else ⟨2 % 3, Nat.mod_lt _ hk_pos⟩
      have hIn3_inv : Function.Involutive inOf₃ := by
        intro u; fin_cases u <;> rfl
      have hIn3_bij : Function.Bijective inOf₃ := hIn3_inv.bijective
      let π₃ : Fin 3 → Fin 3 := fun j => inOf₃ (C.nextIn j)
      have hπ_inj : Function.Injective π₃ := hIn3_bij.1.comp C.nextIn.injective
      have hne01 : π₃ 0 ≠ π₃ 1 := fun h => by have := hπ_inj h; revert this; decide
      have hne02 : π₃ 0 ≠ π₃ 2 := fun h => by have := hπ_inj h; revert this; decide
      have hne12 : π₃ 1 ≠ π₃ 2 := fun h => by have := hπ_inj h; revert this; decide
      have hUniqFin3 : ∀ (orbs : List (List (Fin 3))),
          (∀ j : Fin 3, ∃ c : Fin orbs.length, j ∈ orbs[c.val]'c.isLt ∧
            ∀ c' : Fin orbs.length, j ∈ orbs[c'.val]'c'.isLt → c' = c) →
          ∀ j : Fin 3, ∃! c : Fin orbs.length, j ∈ orbs[c.val]'c.isLt := fun _ h j => h j
      have h6cases :
          ∃ orb_mid : List (List (Fin 3)),
            (∀ L ∈ orb_mid, 1 ≤ L.length ∧ L.Nodup ∧
              ∀ idx < L.length, L.getD ((idx + 1) % L.length) j0 = π₃ (L.getD idx j0)) ∧
            (∀ j : Fin 3, ∃! c : Fin orb_mid.length, j ∈ orb_mid[c.val]'c.isLt) := by
        have h0_lt := (π₃ 0).isLt
        have h1_lt := (π₃ 1).isLt
        have h2_lt := (π₃ 2).isLt
        have hne01_v : (π₃ 0).val ≠ (π₃ 1).val := fun h => hne01 (Fin.ext h)
        have hne02_v : (π₃ 0).val ≠ (π₃ 2).val := fun h => hne02 (Fin.ext h)
        have hne12_v : (π₃ 1).val ≠ (π₃ 2).val := fun h => hne12 (Fin.ext h)
        rcases (by omega : (π₃ 0).val = 0 ∨ (π₃ 0).val = 1 ∨ (π₃ 0).val = 2) with h00 | h01 | h02
        · rcases (by omega : (π₃ 1).val = 1 ∨ (π₃ 1).val = 2) with h11 | h12
          · have hp0 : π₃ 0 = 0 := Fin.ext h00
            have hp1 : π₃ 1 = 1 := Fin.ext h11
            have hp2 : π₃ 2 = 2 := Fin.ext (by omega)
            refine ⟨[[0], [1], [2]], ?_, hUniqFin3 _ (by decide)⟩
            intro L hL
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
            rcases hL with rfl | rfl | rfl <;>
              refine ⟨by decide, by decide, ?_⟩ <;>
              (intro idx hidx; simp only [List.length_cons, List.length_nil] at hidx;
               interval_cases idx; simp [hp0, hp1, hp2])
          · have hp0 : π₃ 0 = 0 := Fin.ext h00
            have hp1 : π₃ 1 = 2 := Fin.ext h12
            have hp2 : π₃ 2 = 1 := Fin.ext (by omega)
            refine ⟨[[0], [1, 2]], ?_, hUniqFin3 _ (by decide)⟩
            intro L hL
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
            rcases hL with rfl | rfl <;>
              refine ⟨by decide, by decide, ?_⟩ <;>
              (intro idx hidx; simp only [List.length_cons, List.length_nil] at hidx;
               interval_cases idx <;> simp [hp0, hp1, hp2])
        · rcases (by omega : (π₃ 1).val = 0 ∨ (π₃ 1).val = 2) with h10 | h12
          · have hp0 : π₃ 0 = 1 := Fin.ext h01
            have hp1 : π₃ 1 = 0 := Fin.ext h10
            have hp2 : π₃ 2 = 2 := Fin.ext (by omega)
            refine ⟨[[0, 1], [2]], ?_, hUniqFin3 _ (by decide)⟩
            intro L hL
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
            rcases hL with rfl | rfl <;>
              refine ⟨by decide, by decide, ?_⟩ <;>
              (intro idx hidx; simp only [List.length_cons, List.length_nil] at hidx;
               interval_cases idx <;> simp [hp0, hp1, hp2])
          · have hp0 : π₃ 0 = 1 := Fin.ext h01
            have hp1 : π₃ 1 = 2 := Fin.ext h12
            have hp2 : π₃ 2 = 0 := Fin.ext (by omega)
            refine ⟨[[0, 1, 2]], ?_, hUniqFin3 _ (by decide)⟩
            intro L hL
            simp only [List.mem_singleton] at hL
            subst hL
            refine ⟨by decide, by decide, ?_⟩
            intro idx hidx; simp only [List.length_cons, List.length_nil] at hidx
            interval_cases idx <;> simp [hp0, hp1, hp2]
        · rcases (by omega : (π₃ 1).val = 1 ∨ (π₃ 1).val = 0) with h11 | h10
          · have hp0 : π₃ 0 = 2 := Fin.ext h02
            have hp1 : π₃ 1 = 1 := Fin.ext h11
            have hp2 : π₃ 2 = 0 := Fin.ext (by omega)
            refine ⟨[[0, 2], [1]], ?_, hUniqFin3 _ (by decide)⟩
            intro L hL
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
            rcases hL with rfl | rfl <;>
              refine ⟨by decide, by decide, ?_⟩ <;>
              (intro idx hidx; simp only [List.length_cons, List.length_nil] at hidx;
               interval_cases idx <;> simp [hp0, hp1, hp2])
          · have hp0 : π₃ 0 = 2 := Fin.ext h02
            have hp1 : π₃ 1 = 0 := Fin.ext h10
            have hp2 : π₃ 2 = 1 := Fin.ext (by omega)
            refine ⟨[[0, 2, 1]], ?_, hUniqFin3 _ (by decide)⟩
            intro L hL
            simp only [List.mem_singleton] at hL
            subst hL
            refine ⟨by decide, by decide, ?_⟩
            intro idx hidx; simp only [List.length_cons, List.length_nil] at hidx
            interval_cases idx <;> simp [hp0, hp1, hp2]
      obtain ⟨orb_mid, hMid_pi, hMid_uniq⟩ := h6cases
      have hMid_cyc : ∀ L ∈ orb_mid, 1 ≤ L.length ∧ L.Nodup ∧
          ∀ idx < L.length,
            inOf₃ (L.getD ((idx + 1) % L.length) j0) = C.nextIn (L.getD idx j0) := by
        intro L hL
        obtain ⟨h1, h2, h3⟩ := hMid_pi L hL
        refine ⟨h1, h2, ?_⟩
        intro idx hidx
        rw [h3 idx hidx]
        exact hIn3_inv (C.nextIn (L.getD idx j0))
      have hEmbMid0 : IsEmbeddedPolygonalLink
          (assembleCollarFrame j0 uncurlStrand chMid bgBase orb_mid) :=
        hUncurlEmb orb_mid chMid inOf₃ hIn3_bij hMid_cyc hMid_uniq
          (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))
      exact ⟨orb_mid, fun L hL => ⟨(hMid_cyc L hL).1, (hMid_cyc L hL).2.1⟩,
        hMid_uniq, fun _ => ⟨hMid_cyc, hMid_uniq⟩, fun _ => hEmbMid0⟩
    · exact ⟨orb_m, fun L hL => ⟨(hOrb_m_cyc L hL).1, (hOrb_m_cyc L hL).2.1⟩,
        hOrb_m_uniq, fun h => False.elim (hk3 h), fun h => False.elim (hk3 h)⟩

  
  
  
  have hExtLen : ∀ j : Fin k, 2 ≤ (extBase j).length := by
    intro j; dsimp [extBase]; rw [List.length_map]; exact (hExtChains j).1

  have hRange_split : ∀ {α : Type} (n idx : ℕ) (_h : idx < n) (f : ℕ → List α),
      (List.range n).flatMap f =
        (List.range idx).flatMap f ++ f idx ++
          ((List.range (n - 1 - idx)).map (fun t => idx + 1 + t)).flatMap f := by
    intro α n idx h f
    have hn_eq : n = (idx + 1) + (n - 1 - idx) := by omega
    conv_lhs => rw [hn_eq, List.range_add, List.range_succ]
    simp only [List.flatMap_append, List.flatMap_singleton, List.append_assoc]

  have hFoldr_min_pos : ∀ (b : ℝ) (xs : List ℝ), 0 < b → (∀ x ∈ xs, 0 < x) →
      0 < xs.foldr min b := by
    intro b xs hb hxs
    induction xs with
    | nil => exact hb
    | cons x tl ih =>
        exact lt_min (hxs x List.mem_cons_self)
          (ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy)))

  have hFrame_get_orb : ∀ (st ch : Fin k → List R3) (bg : List (List R3))
      (os : List (List (Fin k))) (idx : ℕ) (hidx : idx < os.length)
      (hF : idx < (assembleCollarFrame j0 st ch bg os).length),
      (assembleCollarFrame j0 st ch bg os)[idx]'hF =
        assembleCollarOrbit j0 st ch (os[idx]'hidx) := by
    intro st ch bg os idx hidx hF
    unfold assembleCollarFrame at hF ⊢
    rw [List.getElem_append_left (by simp [hidx]), List.getElem_map]

  have hFrame_get_bg : ∀ (st ch : Fin k → List R3) (bg : List (List R3))
      (os : List (List (Fin k))) (idx : ℕ) (hge : os.length ≤ idx)
      (hF : idx < (assembleCollarFrame j0 st ch bg os).length),
      (assembleCollarFrame j0 st ch bg os)[idx]'hF =
        bg[idx - os.length]'(by unfold assembleCollarFrame at hF; simp at hF; omega) := by
    intro st ch bg os idx hge hF
    unfold assembleCollarFrame at hF ⊢
    rw [List.getElem_append_right (by simp [hge])]
    simp only [List.length_map]

  have hFoldr_min_le : ∀ (b x : ℝ) (xs : List ℝ), x ∈ xs → xs.foldr min b ≤ x := by
    intro b x xs hx
    induction xs with
    | nil => cases hx
    | cons hd tl ih =>
        rcases List.mem_cons.mp hx with rfl | htl
        · exact min_le_left _ _
        · exact le_trans (min_le_right _ _) (ih htl)

  have hFoldr_max_ge_base : ∀ (b : ℝ) (xs : List ℝ), b ≤ xs.foldr max b := by
    intro b xs
    induction xs with
    | nil => exact le_rfl
    | cons _ tl ih => exact le_trans ih (le_max_right _ _)

  have hFoldr_max_ge : ∀ (b x : ℝ) (xs : List ℝ), x ∈ xs → x ≤ xs.foldr max b := by
    intro b x xs hx
    induction xs with
    | nil => cases hx
    | cons hd tl ih =>
        rcases List.mem_cons.mp hx with rfl | htl
        · exact le_max_left _ _
        · exact le_trans (ih htl) (le_max_right _ _)

  have hSimulCurl : ∀ (orbs : List (List (Fin k))) (chFn : Fin k → List R3),
      (∀ j : Fin k, 1 ≤ (chFn j).length) →
      (∀ L ∈ orbs, 1 ≤ L.length ∧ L.Nodup) →
      (∀ j : Fin k, ∃! c : Fin orbs.length, j ∈ orbs[c.val]'c.isLt) →
      IsEmbeddedPolygonalLink (assembleCollarFrame j0 uncurlStrand chFn bgBase orbs) →
      ∃ δ_max ∈ Set.Ioo (0 : ℝ) (1 / 8),
        ∀ δ ∈ Set.Ioo (0 : ℝ) δ_max,
          IsEmbeddedPolygonalLink (assembleCollarFrame j0 (preStrand δ) chFn bgBase orbs) ∧
          PLLinkIsotopic
            (assembleCollarFrame j0 uncurlStrand chFn bgBase orbs)
            (assembleCollarFrame j0 (preStrand δ) chFn bgBase orbs) := by
    intro orbs chFn hChLen hOrbsNd hOrbsUniq hEmb0
    let P_lo : Fin (2 * k) → R3 := fun s => if s.val % 2 = 0 then W_pt s else Z_pt s
    let P_hi : Fin (2 * k) → R3 := fun s => if s.val % 2 = 0 then Z_pt s else W_pt s
    have hLeg_xy : ∀ s : Fin (2 * k), projXY (P_hi s) ≠ projXY (P_lo s) := by
      intro s; dsimp [P_lo, P_hi]; split_ifs; exact (hWZ_xy s).symm; exact hWZ_xy s
    have hLeg_ne : ∀ s : Fin (2 * k), P_hi s ≠ P_lo s :=
      fun s h => hLeg_xy s (congrArg projXY h)
    let ℓ_leg : Fin (2 * k) → ℝ := fun s => ‖P_hi s - P_lo s‖
    have hℓ_pos : ∀ s : Fin (2 * k), 0 < ℓ_leg s :=
      fun s => norm_pos_iff.mpr (sub_ne_zero.mpr (hLeg_ne s))

    let s_zero : Fin (2 * k) := ⟨0, by omega⟩
    let legLens : List ℝ := (List.finRange (2 * k)).map ℓ_leg
    let L_max : ℝ := legLens.foldr max 1
    let L_min : ℝ := legLens.foldr min (ℓ_leg s_zero)
    have hLmax_ge1 : 1 ≤ L_max := hFoldr_max_ge_base 1 legLens
    have hLmax_ge : ∀ s : Fin (2 * k), ℓ_leg s ≤ L_max :=
      fun s => hFoldr_max_ge 1 _ legLens (List.mem_map.mpr ⟨s, List.mem_finRange s, rfl⟩)
    have hLmin_pos : 0 < L_min := by
      apply hFoldr_min_pos _ _ (hℓ_pos s_zero)
      intro x hx
      rcases List.mem_map.mp hx with ⟨s, _, rfl⟩
      exact hℓ_pos s
    have hLmin_le : ∀ s : Fin (2 * k), L_min ≤ ℓ_leg s :=
      fun s => hFoldr_min_le _ _ legLens (List.mem_map.mpr ⟨s, List.mem_finRange s, rfl⟩)

    let outPiece : ℝ → ℕ → Fin k → List R3 := fun δ M j =>
      if 2 * j.val + 1 < M then
        legCurlGadget (Z_pt ⟨2 * j.val + 1, by omega⟩) (W_pt ⟨2 * j.val + 1, by omega⟩) δ
      else
        [Z_pt ⟨2 * j.val + 1, by omega⟩, W_pt ⟨2 * j.val + 1, by omega⟩]
    let inPiece : ℝ → ℕ → Fin k → List R3 := fun δ M j =>
      if 2 * (C.nextIn j).val < M then
        legCurlGadget (W_pt ⟨2 * (C.nextIn j).val, by omega⟩)
          (Z_pt ⟨2 * (C.nextIn j).val, by omega⟩) δ
      else
        [W_pt ⟨2 * (C.nextIn j).val, by omega⟩, Z_pt ⟨2 * (C.nextIn j).val, by omega⟩]
    let stepStrand : ℝ → ℕ → Fin k → List R3 := fun δ M j =>
      outPiece δ M j ++ extBase j ++ inPiece δ M j
    let F_hyb : ℝ → ℕ → List (List R3) := fun δ M =>
      assembleCollarFrame j0 (stepStrand δ M) chFn bgBase orbs
    let F_0 : List (List R3) := assembleCollarFrame j0 uncurlStrand chFn bgBase orbs

    have hStep0_eq : ∀ δ : ℝ, stepStrand δ 0 = uncurlStrand := by
      intro δ; funext j
      simp [stepStrand, outPiece, inPiece, uncurlStrand]
    have hF0_eq : ∀ δ : ℝ, F_hyb δ 0 = F_0 := by
      intro δ; dsimp [F_hyb, F_0]; rw [hStep0_eq δ]
    have hStep2k_eq : ∀ δ : ℝ, stepStrand δ (2 * k) = preStrand δ := by
      intro δ; funext j
      have hj1 : 2 * j.val + 1 < 2 * k := by have := j.isLt; omega
      have hj2 : 2 * (C.nextIn j).val < 2 * k := by have := (C.nextIn j).isLt; omega
      simp [stepStrand, outPiece, inPiece, preStrand, hj1, hj2]
    have hF2k_eq : ∀ δ : ℝ,
        F_hyb δ (2 * k) = assembleCollarFrame j0 (preStrand δ) chFn bgBase orbs := by
      intro δ; dsimp [F_hyb]; rw [hStep2k_eq δ]
    have hF_len : ∀ δ M, (F_hyb δ M).length = orbs.length + bgBase.length := by
      intro δ M; simp [F_hyb, assembleCollarFrame]
    have hF0_len : F_0.length = orbs.length + bgBase.length := by
      simp [F_0, assembleCollarFrame]

    let jOfLeg : Fin (2 * k) → Fin k := fun s =>
      if s.val % 2 = 0 then C.nextIn.symm ⟨s.val / 2, by omega⟩ else ⟨s.val / 2, by omega⟩

    have hjOfLeg_even : ∀ (s : Fin (2 * k)), s.val % 2 = 0 →
        (⟨2 * (C.nextIn (jOfLeg s)).val, by omega⟩ : Fin (2 * k)) = s := by
      intro s hs
      apply Fin.ext
      dsimp [jOfLeg]
      rw [if_pos hs, C.nextIn.apply_symm_apply]
      dsimp only
      omega

    have hjOfLeg_odd : ∀ (s : Fin (2 * k)), s.val % 2 ≠ 0 →
        (⟨2 * (jOfLeg s).val + 1, by omega⟩ : Fin (2 * k)) = s := by
      intro s hs
      apply Fin.ext
      dsimp [jOfLeg]
      rw [if_neg hs]
      dsimp only
      omega

    have hStep_other : ∀ (δ : ℝ) (s : Fin (2 * k)) (j : Fin k), j ≠ jOfLeg s →
        stepStrand δ (s.val + 1) j = stepStrand δ s.val j := by
      intro δ s j hj_ne
      have h1 : 2 * j.val + 1 ≠ s.val := by
        intro heq
        by_cases hs : s.val % 2 = 0
        · omega
        · apply hj_ne; apply Fin.ext; dsimp [jOfLeg]; rw [if_neg hs]; dsimp only; omega
      have h2 : 2 * (C.nextIn j).val ≠ s.val := by
        intro heq
        by_cases hs : s.val % 2 = 0
        · apply hj_ne
          dsimp [jOfLeg]; rw [if_pos hs]
          have hfin : C.nextIn j = ⟨s.val / 2, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [← hfin, C.nextIn.symm_apply_apply]
        · omega
      have hp1 : (2 * j.val + 1 < s.val + 1) ↔ (2 * j.val + 1 < s.val) := by omega
      have hp2 : (2 * (C.nextIn j).val < s.val + 1) ↔ (2 * (C.nextIn j).val < s.val) := by omega
      dsimp [stepStrand, outPiece, inPiece]
      simp only [hp1, hp2]

    let compOf : Fin (2 * k) → Fin orbs.length := fun s =>
      Classical.choose (hOrbsUniq (jOfLeg s))
    have hComp_mem : ∀ s : Fin (2 * k), jOfLeg s ∈ orbs[(compOf s).val]'(compOf s).isLt :=
      fun s => (Classical.choose_spec (hOrbsUniq (jOfLeg s))).1
    have hComp_uniq : ∀ (s : Fin (2 * k)) (c : Fin orbs.length),
        jOfLeg s ∈ orbs[c.val]'c.isLt → c = compOf s :=
      fun s c hc => (Classical.choose_spec (hOrbsUniq (jOfLeg s))).2 c hc

    let posOf : Fin (2 * k) → ℕ := fun s =>
      Classical.choose (List.mem_iff_getElem.mp (hComp_mem s))
    have hPos_lt : ∀ s : Fin (2 * k), posOf s < (orbs[(compOf s).val]'(compOf s).isLt).length :=
      fun s => (Classical.choose_spec (List.mem_iff_getElem.mp (hComp_mem s))).1
    have hPos_eq : ∀ s : Fin (2 * k),
        (orbs[(compOf s).val]'(compOf s).isLt)[posOf s]'(hPos_lt s) = jOfLeg s :=
      fun s => (Classical.choose_spec (List.mem_iff_getElem.mp (hComp_mem s))).2

    have hOcc_iff : ∀ (s : Fin (2 * k)) (c : Fin orbs.length) (idx : ℕ)
        (hidx : idx < (orbs[c.val]'c.isLt).length),
        (orbs[c.val]'c.isLt).getD idx j0 = jOfLeg s ↔ c = compOf s ∧ idx = posOf s := by
      intro s c idx hidx
      rw [List.getD_eq_getElem _ j0 hidx]
      constructor
      · intro heq
        have hc_eq : c = compOf s := by
          apply hComp_uniq s c
          rw [← heq]; exact List.getElem_mem hidx
        subst hc_eq
        have hnd := (hOrbsNd _ (List.getElem_mem (compOf s).isLt)).2
        have hidx_eq : idx = posOf s :=
          (hnd.getElem_inj_iff).mp (heq.trans (hPos_eq s).symm)
        exact ⟨rfl, hidx_eq⟩
      · rintro ⟨rfl, rfl⟩
        exact hPos_eq s

    
    have hStep_decomp : ∀ (δ : ℝ) (s : Fin (2 * k)),
        ∃ L₁ L₂ : List R3,
          1 ≤ L₂.length ∧
          (F_hyb δ s.val)[(compOf s).val]'(by rw [hF_len]; have := (compOf s).isLt; omega) =
            L₁ ++ [P_lo s, P_hi s] ++ L₂ ∧
          F_hyb δ (s.val + 1) =
            (F_hyb δ s.val).set (compOf s).val
              (L₁ ++ legCurlGadget (P_lo s) (P_hi s) δ ++ L₂) := by
      intro δ s
      let c_s := compOf s
      let L_s := orbs[c_s.val]'c_s.isLt
      let idx₀ := posOf s
      have hidx₀ : idx₀ < L_s.length := hPos_lt s
      let blkM : ℕ → ℕ → List R3 := fun M idx =>
        stepStrand δ M (L_s.getD idx j0) ++ chFn (L_s.getD ((idx + 1) % L_s.length) j0)
      have hPre_eq : (List.range idx₀).flatMap (blkM (s.val + 1)) =
          (List.range idx₀).flatMap (blkM s.val) := by
        apply List.flatMap_congr
        intro idx hidx
        rw [List.mem_range] at hidx
        have hlt : idx < L_s.length := Nat.lt_trans hidx hidx₀
        have hj_ne : L_s.getD idx j0 ≠ jOfLeg s := by
          intro heq
          have := (hOcc_iff s c_s idx hlt).mp heq
          omega
        dsimp [blkM]; rw [hStep_other δ s _ hj_ne]
      have hSuf_eq : ((List.range (L_s.length - 1 - idx₀)).map (fun t => idx₀ + 1 + t)).flatMap (blkM (s.val + 1)) =
          ((List.range (L_s.length - 1 - idx₀)).map (fun t => idx₀ + 1 + t)).flatMap (blkM s.val) := by
        apply List.flatMap_congr
        intro idx hidx
        rw [List.mem_map] at hidx
        rcases hidx with ⟨t, ht, rfl⟩
        rw [List.mem_range] at ht
        have hlt : idx₀ + 1 + t < L_s.length := by omega
        have hj_ne : L_s.getD (idx₀ + 1 + t) j0 ≠ jOfLeg s := by
          intro heq
          have := (hOcc_iff s c_s (idx₀ + 1 + t) hlt).mp heq
          omega
        dsimp [blkM]; rw [hStep_other δ s _ hj_ne]
      have hj₀_eq : L_s.getD idx₀ j0 = jOfLeg s := by
        rw [List.getD_eq_getElem _ j0 hidx₀]; exact hPos_eq s
      let j_nxt := L_s.getD ((idx₀ + 1) % L_s.length) j0
      let preL := (List.range idx₀).flatMap (blkM s.val)
      let sufL := ((List.range (L_s.length - 1 - idx₀)).map (fun t => idx₀ + 1 + t)).flatMap (blkM s.val)
      have hOrb_s : assembleCollarOrbit j0 (stepStrand δ s.val) chFn L_s =
          preL ++ (stepStrand δ s.val (jOfLeg s) ++ chFn j_nxt) ++ sufL := by
        unfold assembleCollarOrbit
        rw [hRange_split L_s.length idx₀ hidx₀ (blkM s.val)]
        dsimp [preL, sufL, blkM, j_nxt]
        rw [hj₀_eq]
      have hOrb_s1 : assembleCollarOrbit j0 (stepStrand δ (s.val + 1)) chFn L_s =
          preL ++ (stepStrand δ (s.val + 1) (jOfLeg s) ++ chFn j_nxt) ++ sufL := by
        unfold assembleCollarOrbit
        rw [hRange_split L_s.length idx₀ hidx₀ (blkM (s.val + 1)), hPre_eq, hSuf_eq]
        dsimp [preL, sufL, blkM, j_nxt]
        rw [hj₀_eq]
      have hOther_comp : ∀ (c : Fin orbs.length), c ≠ c_s →
          assembleCollarOrbit j0 (stepStrand δ (s.val + 1)) chFn (orbs[c.val]'c.isLt) =
            assembleCollarOrbit j0 (stepStrand δ s.val) chFn (orbs[c.val]'c.isLt) := by
        intro c hc_ne
        unfold assembleCollarOrbit
        apply List.flatMap_congr
        intro idx hidx
        rw [List.mem_range] at hidx
        have hj_ne : (orbs[c.val]'c.isLt).getD idx j0 ≠ jOfLeg s := by
          intro heq
          exact hc_ne ((hOcc_iff s c idx hidx).mp heq).1
        rw [hStep_other δ s _ hj_ne]
      by_cases hs_even : s.val % 2 = 0
      · let L₁ := preL ++ outPiece δ s.val (jOfLeg s) ++ extBase (jOfLeg s)
        let L₂ := chFn j_nxt ++ sufL
        have hL₂_len : 1 ≤ L₂.length := by
          dsimp [L₂]; rw [List.length_append]; have := hChLen j_nxt; omega
        have hin_s : inPiece δ s.val (jOfLeg s) = [P_lo s, P_hi s] := by
          dsimp [inPiece, P_lo, P_hi]
          rw [if_pos hs_even, if_pos hs_even]
          have hfin := hjOfLeg_even s hs_even
          have hnlt : ¬ (2 * (C.nextIn (jOfLeg s)).val < s.val) := by
            have hv : 2 * (C.nextIn (jOfLeg s)).val = s.val := congrArg Fin.val hfin
            omega
          rw [if_neg hnlt, hfin]
        have hin_s1 : inPiece δ (s.val + 1) (jOfLeg s) = legCurlGadget (P_lo s) (P_hi s) δ := by
          dsimp [inPiece, P_lo, P_hi]
          rw [if_pos hs_even, if_pos hs_even]
          have hfin := hjOfLeg_even s hs_even
          have hlt : 2 * (C.nextIn (jOfLeg s)).val < s.val + 1 := by
            have hv : 2 * (C.nextIn (jOfLeg s)).val = s.val := congrArg Fin.val hfin
            omega
          rw [if_pos hlt, hfin]
        have hout_eq : outPiece δ (s.val + 1) (jOfLeg s) = outPiece δ s.val (jOfLeg s) := by
          dsimp [outPiece]
          have hp : (2 * (jOfLeg s).val + 1 < s.val + 1) ↔ (2 * (jOfLeg s).val + 1 < s.val) := by
            omega
          simp only [hp]
        have hmid_s : preL ++ (stepStrand δ s.val (jOfLeg s) ++ chFn j_nxt) ++ sufL =
            L₁ ++ [P_lo s, P_hi s] ++ L₂ := by
          dsimp [stepStrand, L₁, L₂]
          rw [hin_s]
          simp only [List.append_assoc]
        have hmid_s1 : preL ++ (stepStrand δ (s.val + 1) (jOfLeg s) ++ chFn j_nxt) ++ sufL =
            L₁ ++ legCurlGadget (P_lo s) (P_hi s) δ ++ L₂ := by
          dsimp [stepStrand, L₁, L₂]
          rw [hout_eq, hin_s1]
          simp only [List.append_assoc]
        refine ⟨L₁, L₂, hL₂_len, ?_, ?_⟩
        · rw [hFrame_get_orb _ _ _ _ c_s.val c_s.isLt]
          exact hOrb_s.trans hmid_s
        · apply List.ext_getElem (by simp [hF_len])
          intro idx h₁ h₂
          by_cases hlt_orb : idx < orbs.length
          · by_cases h_eq_c : idx = c_s.val
            · subst h_eq_c
              rw [List.getElem_set_self, hFrame_get_orb _ _ _ _ c_s.val c_s.isLt]
              exact hOrb_s1.trans hmid_s1
            · rw [List.getElem_set_ne (Ne.symm h_eq_c),
                  hFrame_get_orb _ _ _ _ idx hlt_orb,
                  hFrame_get_orb _ _ _ _ idx hlt_orb]
              exact hOther_comp ⟨idx, hlt_orb⟩ (fun h => h_eq_c (congrArg Fin.val h))
          · have h_ne_c : c_s.val ≠ idx := by have := c_s.isLt; omega
            have hge : orbs.length ≤ idx := Nat.le_of_not_lt hlt_orb
            rw [List.getElem_set_ne h_ne_c,
                hFrame_get_bg _ _ _ _ idx hge,
                hFrame_get_bg _ _ _ _ idx hge]
      · let L₁ := preL
        let L₂ := extBase (jOfLeg s) ++ inPiece δ s.val (jOfLeg s) ++ chFn j_nxt ++ sufL
        have hL₂_len : 1 ≤ L₂.length := by
          dsimp [L₂]; simp only [List.length_append]; have := hExtLen (jOfLeg s); omega
        have hout_s : outPiece δ s.val (jOfLeg s) = [P_lo s, P_hi s] := by
          dsimp [outPiece, P_lo, P_hi]
          rw [if_neg hs_even, if_neg hs_even]
          have hfin := hjOfLeg_odd s hs_even
          have hnlt : ¬ (2 * (jOfLeg s).val + 1 < s.val) := by
            have hv : 2 * (jOfLeg s).val + 1 = s.val := congrArg Fin.val hfin
            omega
          rw [if_neg hnlt, hfin]
        have hout_s1 : outPiece δ (s.val + 1) (jOfLeg s) = legCurlGadget (P_lo s) (P_hi s) δ := by
          dsimp [outPiece, P_lo, P_hi]
          rw [if_neg hs_even, if_neg hs_even]
          have hfin := hjOfLeg_odd s hs_even
          have hlt : 2 * (jOfLeg s).val + 1 < s.val + 1 := by
            have hv : 2 * (jOfLeg s).val + 1 = s.val := congrArg Fin.val hfin
            omega
          rw [if_pos hlt, hfin]
        have hin_eq : inPiece δ (s.val + 1) (jOfLeg s) = inPiece δ s.val (jOfLeg s) := by
          dsimp [inPiece]
          have hp : (2 * (C.nextIn (jOfLeg s)).val < s.val + 1) ↔
              (2 * (C.nextIn (jOfLeg s)).val < s.val) := by omega
          simp only [hp]
        have hmid_s : preL ++ (stepStrand δ s.val (jOfLeg s) ++ chFn j_nxt) ++ sufL =
            L₁ ++ [P_lo s, P_hi s] ++ L₂ := by
          dsimp [stepStrand, L₁, L₂]
          rw [hout_s]
          simp only [List.append_assoc]
        have hmid_s1 : preL ++ (stepStrand δ (s.val + 1) (jOfLeg s) ++ chFn j_nxt) ++ sufL =
            L₁ ++ legCurlGadget (P_lo s) (P_hi s) δ ++ L₂ := by
          dsimp [stepStrand, L₁, L₂]
          rw [hout_s1, hin_eq]
          simp only [List.append_assoc]
        refine ⟨L₁, L₂, hL₂_len, ?_, ?_⟩
        · rw [hFrame_get_orb _ _ _ _ c_s.val c_s.isLt]
          exact hOrb_s.trans hmid_s
        · apply List.ext_getElem (by simp [hF_len])
          intro idx h₁ h₂
          by_cases hlt_orb : idx < orbs.length
          · by_cases h_eq_c : idx = c_s.val
            · subst h_eq_c
              rw [List.getElem_set_self, hFrame_get_orb _ _ _ _ c_s.val c_s.isLt]
              exact hOrb_s1.trans hmid_s1
            · rw [List.getElem_set_ne (Ne.symm h_eq_c),
                  hFrame_get_orb _ _ _ _ idx hlt_orb,
                  hFrame_get_orb _ _ _ _ idx hlt_orb]
              exact hOther_comp ⟨idx, hlt_orb⟩ (fun h => h_eq_c (congrArg Fin.val h))
          · have h_ne_c : c_s.val ≠ idx := by have := c_s.isLt; omega
            have hge : orbs.length ≤ idx := Nat.le_of_not_lt hlt_orb
            rw [List.getElem_set_ne h_ne_c,
                hFrame_get_bg _ _ _ _ idx hge,
                hFrame_get_bg _ _ _ _ idx hge]

    
    let blk0Of : Fin orbs.length → ℕ → List R3 := fun c idx =>
      let L := orbs[c.val]'c.isLt
      uncurlStrand (L.getD idx j0) ++ chFn (L.getD ((idx + 1) % L.length) j0)

    let off₀ : Fin (2 * k) → ℕ := fun s =>
      let c := compOf s
      let pref := ((List.range (posOf s)).flatMap (blk0Of c)).length
      if s.val % 2 = 0 then pref + 2 + (extBase (jOfLeg s)).length else pref

    have hPref_mono : ∀ (c : Fin orbs.length) (a b : ℕ), a < b →
        ((List.range a).flatMap (blk0Of c)).length +
          (blk0Of c a).length ≤ ((List.range b).flatMap (blk0Of c)).length := by
      intro c a b hab
      have hb_eq : b = (a + 1) + (b - 1 - a) := by omega
      rw [hb_eq, List.range_add, List.range_succ]
      simp only [List.flatMap_append, List.flatMap_singleton, List.length_append]
      omega

    have hF0_slot : ∀ s : Fin (2 * k),
        let c := compOf s
        let hc_F0 : c.val < F_0.length := by rw [hF0_len]; have := c.isLt; omega
        let P := F_0[c.val]'hc_F0
        ∃ hlt : off₀ s + 1 < P.length,
          P[off₀ s]'(Nat.lt_of_succ_lt hlt) = P_lo s ∧
          P[(off₀ s + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hlt)) = P_hi s := by
      intro s c hc_F0 P
      let L_s := orbs[c.val]'c.isLt
      let idx₀ := posOf s
      have hidx₀ : idx₀ < L_s.length := hPos_lt s
      have hj₀ : L_s.getD idx₀ j0 = jOfLeg s := by
        rw [List.getD_eq_getElem _ j0 hidx₀]; exact hPos_eq s
      let j_nxt := L_s.getD ((idx₀ + 1) % L_s.length) j0
      let pre0 := (List.range idx₀).flatMap (blk0Of c)
      let suf0 := ((List.range (L_s.length - 1 - idx₀)).map (fun t => idx₀ + 1 + t)).flatMap (blk0Of c)
      have hP_eq : P = pre0 ++ (uncurlStrand (jOfLeg s) ++ chFn j_nxt) ++ suf0 := by
        dsimp [P, F_0]
        rw [hFrame_get_orb _ _ _ _ c.val c.isLt]
        unfold assembleCollarOrbit
        rw [hRange_split L_s.length idx₀ hidx₀ (blk0Of c)]
        dsimp [pre0, suf0, blk0Of, j_nxt, L_s]
        rw [hj₀]
      by_cases hs_even : s.val % 2 = 0
      · let L₁ := pre0 ++ [Z_pt ⟨2 * (jOfLeg s).val + 1, by omega⟩,
                            W_pt ⟨2 * (jOfLeg s).val + 1, by omega⟩] ++ extBase (jOfLeg s)
        let L₂ := chFn j_nxt ++ suf0
        have hoff_eq : off₀ s = L₁.length := by
          dsimp [off₀, L₁, pre0, c, idx₀]; rw [if_pos hs_even]; simp [List.length_append]; omega
        have hP_split : P = L₁ ++ [P_lo s, P_hi s] ++ L₂ := by
          rw [hP_eq]
          dsimp [uncurlStrand, L₁, L₂, P_lo, P_hi]
          rw [if_pos hs_even, if_pos hs_even, hjOfLeg_even s hs_even]
          simp only [List.append_assoc, List.cons_append, List.nil_append]
        have hL₂_pos : 1 ≤ L₂.length := by
          dsimp [L₂]; rw [List.length_append]; have := hChLen j_nxt; omega
        have hlen_gt : off₀ s + 2 < P.length + 1 := by
          rw [hP_split, hoff_eq]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
        have hlt1 : off₀ s + 1 < P.length := by omega
        have hmod : (off₀ s + 1) % P.length = off₀ s + 1 := Nat.mod_eq_of_lt hlt1
        refine ⟨hlt1, ?_, ?_⟩
        · have ha : ∀ h_i : off₀ s < (L₁ ++ [P_lo s, P_hi s] ++ L₂).length,
              P[off₀ s]'(Nat.lt_of_succ_lt hlt1) = (L₁ ++ [P_lo s, P_hi s] ++ L₂)[off₀ s]'h_i := by
            intro _; simp only [hP_split]
          rw [ha (by simp [hoff_eq]),
              List.getElem_append_left (by simp [hoff_eq]),
              List.getElem_append_right (by omega : L₁.length ≤ off₀ s)]
          simp [hoff_eq]
        · have ha : ∀ h_i : (off₀ s + 1) % P.length < P.length,
              P[(off₀ s + 1) % P.length]'h_i = P[off₀ s + 1]'hlt1 := by
            intro _; simp only [hmod]
          rw [ha]
          have hb : ∀ h_i : off₀ s + 1 < (L₁ ++ [P_lo s, P_hi s] ++ L₂).length,
              P[off₀ s + 1]'hlt1 = (L₁ ++ [P_lo s, P_hi s] ++ L₂)[off₀ s + 1]'h_i := by
            intro _; simp only [hP_split]
          rw [hb (by simp [hoff_eq]),
              List.getElem_append_left (by simp [hoff_eq]),
              List.getElem_append_right (by omega : L₁.length ≤ off₀ s + 1)]
          have hsub : off₀ s + 1 - L₁.length = 1 := by omega
          simp [hsub]
      · let L₁ := pre0
        let L₂ := extBase (jOfLeg s) ++
          [W_pt ⟨2 * (C.nextIn (jOfLeg s)).val, by omega⟩,
           Z_pt ⟨2 * (C.nextIn (jOfLeg s)).val, by omega⟩] ++ chFn j_nxt ++ suf0
        have hoff_eq : off₀ s = L₁.length := by
          dsimp [off₀, L₁, pre0, c, idx₀]; rw [if_neg hs_even]
        have hP_split : P = L₁ ++ [P_lo s, P_hi s] ++ L₂ := by
          rw [hP_eq]
          dsimp [uncurlStrand, L₁, L₂, P_lo, P_hi]
          rw [if_neg hs_even, if_neg hs_even, hjOfLeg_odd s hs_even]
          simp only [List.append_assoc, List.cons_append, List.nil_append]
        have hL₂_pos : 1 ≤ L₂.length := by
          dsimp [L₂]; simp only [List.length_append]; have := hExtLen (jOfLeg s); omega
        have hlt1 : off₀ s + 1 < P.length := by
          rw [hP_split, hoff_eq]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
        have hmod : (off₀ s + 1) % P.length = off₀ s + 1 := Nat.mod_eq_of_lt hlt1
        refine ⟨hlt1, ?_, ?_⟩
        · have ha : ∀ h_i : off₀ s < (L₁ ++ [P_lo s, P_hi s] ++ L₂).length,
              P[off₀ s]'(Nat.lt_of_succ_lt hlt1) = (L₁ ++ [P_lo s, P_hi s] ++ L₂)[off₀ s]'h_i := by
            intro _; simp only [hP_split]
          rw [ha (by simp [hoff_eq]),
              List.getElem_append_left (by simp [hoff_eq]),
              List.getElem_append_right (by omega : L₁.length ≤ off₀ s)]
          simp [hoff_eq]
        · have ha : ∀ h_i : (off₀ s + 1) % P.length < P.length,
              P[(off₀ s + 1) % P.length]'h_i = P[off₀ s + 1]'hlt1 := by
            intro _; simp only [hmod]
          rw [ha]
          have hb : ∀ h_i : off₀ s + 1 < (L₁ ++ [P_lo s, P_hi s] ++ L₂).length,
              P[off₀ s + 1]'hlt1 = (L₁ ++ [P_lo s, P_hi s] ++ L₂)[off₀ s + 1]'h_i := by
            intro _; simp only [hP_split]
          rw [hb (by simp [hoff_eq]),
              List.getElem_append_left (by simp [hoff_eq]),
              List.getElem_append_right (by omega : L₁.length ≤ off₀ s + 1)]
          have hsub : off₀ s + 1 - L₁.length = 1 := by omega
          simp [hsub]

    have hLeg_slot_sep : ∀ (s₁ s₂ : Fin (2 * k)), s₁ ≠ s₂ → compOf s₁ = compOf s₂ →
        off₀ s₁ + 1 < off₀ s₂ ∨ off₀ s₂ + 1 < off₀ s₁ := by
      intro s₁ s₂ hne hc_eq
      let c := compOf s₁
      have hc2 : compOf s₂ = c := hc_eq.symm
      have hBounds : ∀ s : Fin (2 * k), compOf s = c →
          let idx := posOf s
          ((List.range idx).flatMap (blk0Of c)).length ≤ off₀ s ∧
          off₀ s + 2 ≤ ((List.range idx).flatMap (blk0Of c)).length + (blk0Of c idx).length := by
        intro s hs_c idx
        have hidx_lt : idx < (orbs[c.val]'c.isLt).length := hs_c ▸ hPos_lt s
        have hj_eq : (orbs[c.val]'c.isLt).getD idx j0 = jOfLeg s := by
          rw [List.getD_eq_getElem _ j0 hidx_lt]
          have := hPos_eq s
          simpa [hs_c] using this
        have hblk_len : (blk0Of c idx).length =
            4 + (extBase (jOfLeg s)).length +
              (chFn ((orbs[c.val]'c.isLt).getD ((idx + 1) % (orbs[c.val]'c.isLt).length) j0)).length := by
          dsimp [blk0Of, uncurlStrand]
          rw [hj_eq]
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega
        have hch_ge : 1 ≤ (chFn ((orbs[c.val]'c.isLt).getD ((idx + 1) % (orbs[c.val]'c.isLt).length) j0)).length :=
          hChLen _
        have hext_ge : 2 ≤ (extBase (jOfLeg s)).length := hExtLen _
        have hoff_val : off₀ s =
            if s.val % 2 = 0 then
              ((List.range idx).flatMap (blk0Of c)).length + 2 + (extBase (jOfLeg s)).length
            else ((List.range idx).flatMap (blk0Of c)).length := by
          dsimp [off₀, idx]; rw [hs_c]
        rw [hoff_val, hblk_len]
        split_ifs <;> omega
      obtain ⟨hlo₁, hhi₁⟩ := hBounds s₁ rfl
      obtain ⟨hlo₂, hhi₂⟩ := hBounds s₂ hc2
      rcases lt_trichotomy (posOf s₁) (posOf s₂) with hlt | hp_eq | hgt
      · left
        have hm := hPref_mono c (posOf s₁) (posOf s₂) hlt
        omega
      · have hj_eq : jOfLeg s₁ = jOfLeg s₂ := by
          have h1 := hPos_eq s₁
          have h2 := hPos_eq s₂
          have h1' : (orbs[c.val]'c.isLt)[posOf s₁]'(hPos_lt s₁) = jOfLeg s₁ := h1
          have h2' : (orbs[c.val]'c.isLt)[posOf s₁]'(hPos_lt s₁) = jOfLeg s₂ := by
            have ha : ∀ (c' : Fin orbs.length) (hc' : c' = c) (p' : ℕ) (hp' : p' = posOf s₁)
                (h_i : p' < (orbs[c'.val]'c'.isLt).length),
                (orbs[c'.val]'c'.isLt)[p']'h_i = (orbs[c.val]'c.isLt)[posOf s₁]'(hPos_lt s₁) := by
              rintro _ rfl _ rfl _; rfl
            exact (ha (compOf s₂) hc2 (posOf s₂) hp_eq.symm (hPos_lt s₂)).symm.trans h2
          exact h1'.symm.trans h2'
        by_cases he₁ : s₁.val % 2 = 0 <;> by_cases he₂ : s₂.val % 2 = 0
        · exfalso; apply hne
          rw [← hjOfLeg_even s₁ he₁, ← hjOfLeg_even s₂ he₂]
          simp only [hj_eq]
        · right
          have ho₁ : off₀ s₁ = ((List.range (posOf s₁)).flatMap (blk0Of c)).length + 2 +
              (extBase (jOfLeg s₁)).length := by dsimp [off₀, c]; rw [if_pos he₁]
          have ho₂ : off₀ s₂ = ((List.range (posOf s₁)).flatMap (blk0Of c)).length := by
            dsimp [off₀]; rw [hc2, hp_eq, if_neg he₂]
          have := hExtLen (jOfLeg s₁)
          omega
        · left
          have ho₁ : off₀ s₁ = ((List.range (posOf s₁)).flatMap (blk0Of c)).length := by
            dsimp [off₀, c]; rw [if_neg he₁]
          have ho₂ : off₀ s₂ = ((List.range (posOf s₁)).flatMap (blk0Of c)).length + 2 +
              (extBase (jOfLeg s₂)).length := by dsimp [off₀]; rw [hc2, hp_eq, if_pos he₂]
          have := hExtLen (jOfLeg s₂)
          omega
        · exfalso; apply hne
          rw [← hjOfLeg_odd s₁ he₁, ← hjOfLeg_odd s₂ he₂]
          simp only [hj_eq]
      · right
        have hm := hPref_mono c (posOf s₂) (posOf s₁) hgt
        omega
    have hLeg_pts_disj : ∀ (s₁ s₂ : Fin (2 * k)), s₁ ≠ s₂ →
        P_lo s₁ ≠ P_lo s₂ ∧ P_lo s₁ ≠ P_hi s₂ ∧ P_hi s₁ ≠ P_lo s₂ ∧ P_hi s₁ ≠ P_hi s₂ := by
      intro s₁ s₂ hne
      let i₁ : Fin F_0.length := ⟨(compOf s₁).val, by rw [hF0_len]; have := (compOf s₁).isLt; omega⟩
      let i₂ : Fin F_0.length := ⟨(compOf s₂).val, by rw [hF0_len]; have := (compOf s₂).isLt; omega⟩
      obtain ⟨hlt₁, hlo₁, hhi₁⟩ := hF0_slot s₁
      obtain ⟨hlt₂, hlo₂, hhi₂⟩ := hF0_slot s₂
      have hmod₁ : (off₀ s₁ + 1) % (F_0[i₁.val]'i₁.isLt).length = off₀ s₁ + 1 :=
        Nat.mod_eq_of_lt hlt₁
      have hmod₂ : (off₀ s₂ + 1) % (F_0[i₂.val]'i₂.isLt).length = off₀ s₂ + 1 :=
        Nat.mod_eq_of_lt hlt₂
      have hhi₁' : (F_0[i₁.val]'i₁.isLt)[off₀ s₁ + 1]'hlt₁ = P_hi s₁ := by
        have ha : ∀ h_i : (off₀ s₁ + 1) % (F_0[i₁.val]'i₁.isLt).length < (F_0[i₁.val]'i₁.isLt).length,
            (F_0[i₁.val]'i₁.isLt)[(off₀ s₁ + 1) % (F_0[i₁.val]'i₁.isLt).length]'h_i =
              (F_0[i₁.val]'i₁.isLt)[off₀ s₁ + 1]'hlt₁ := by intro _; simp only [hmod₁]
        rw [← ha]; exact hhi₁
      have hhi₂' : (F_0[i₂.val]'i₂.isLt)[off₀ s₂ + 1]'hlt₂ = P_hi s₂ := by
        have ha : ∀ h_i : (off₀ s₂ + 1) % (F_0[i₂.val]'i₂.isLt).length < (F_0[i₂.val]'i₂.isLt).length,
            (F_0[i₂.val]'i₂.isLt)[(off₀ s₂ + 1) % (F_0[i₂.val]'i₂.isLt).length]'h_i =
              (F_0[i₂.val]'i₂.isLt)[off₀ s₂ + 1]'hlt₂ := by intro _; simp only [hmod₂]
        rw [← ha]; exact hhi₂
      have h_no_match : ∀ (a b : ℕ), (a = off₀ s₁ ∨ a = off₀ s₁ + 1) →
          (b = off₀ s₂ ∨ b = off₀ s₂ + 1) → ¬ (i₁ = i₂ ∧ a = b) := by
        rintro a b ha hb ⟨hi_eq, hab⟩
        have hv : i₁.val = i₂.val := congrArg Fin.val hi_eq
        have hc_eq : compOf s₁ = compOf s₂ := Fin.ext hv
        have hsep := hLeg_slot_sep s₁ s₂ hne hc_eq
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hsep with h1 | h2 <;> omega
      have hlt₁_0 : off₀ s₁ < (F_0[i₁.val]'i₁.isLt).length := Nat.lt_of_succ_lt hlt₁
      have hlt₂_0 : off₀ s₂ < (F_0[i₂.val]'i₂.isLt).length := Nat.lt_of_succ_lt hlt₂
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro h; exact h_no_match (off₀ s₁) (off₀ s₂) (Or.inl rfl) (Or.inl rfl)
          (hGlobal_inj F_0 hEmb0 i₁ i₂ ⟨off₀ s₁, hlt₁_0⟩ ⟨off₀ s₂, hlt₂_0⟩
            (hlo₁.trans (h.trans hlo₂.symm)))
      · intro h; exact h_no_match (off₀ s₁) (off₀ s₂ + 1) (Or.inl rfl) (Or.inr rfl)
          (hGlobal_inj F_0 hEmb0 i₁ i₂ ⟨off₀ s₁, hlt₁_0⟩ ⟨off₀ s₂ + 1, hlt₂⟩
            (hlo₁.trans (h.trans hhi₂'.symm)))
      · intro h; exact h_no_match (off₀ s₁ + 1) (off₀ s₂) (Or.inr rfl) (Or.inl rfl)
          (hGlobal_inj F_0 hEmb0 i₁ i₂ ⟨off₀ s₁ + 1, hlt₁⟩ ⟨off₀ s₂, hlt₂_0⟩
            (hhi₁'.trans (h.trans hlo₂.symm)))
      · intro h; exact h_no_match (off₀ s₁ + 1) (off₀ s₂ + 1) (Or.inr rfl) (Or.inr rfl)
          (hGlobal_inj F_0 hEmb0 i₁ i₂ ⟨off₀ s₁ + 1, hlt₁⟩ ⟨off₀ s₂ + 1, hlt₂⟩
            (hhi₁'.trans (h.trans hhi₂'.symm)))

    
    have hUnit_sep_pos : ∀ (P₀ U₁ U₂ : R3),
        U₁ ≠ P₀ → U₂ ≠ P₀ →
        (∀ z ∈ segment ℝ P₀ U₁, z ∈ segment ℝ P₀ U₂ → z = P₀) →
        0 < ‖((1 : ℝ) / ‖U₁ - P₀‖) • (U₁ - P₀) - ((1 : ℝ) / ‖U₂ - P₀‖) • (U₂ - P₀)‖ := by
      intro P₀ U₁ U₂ h₁ h₂ hinter
      rw [norm_pos_iff, sub_ne_zero]
      intro hu_eq
      let n₁ := ‖U₁ - P₀‖
      let n₂ := ‖U₂ - P₀‖
      have hn₁ : 0 < n₁ := norm_pos_iff.mpr (sub_ne_zero.mpr h₁)
      have hn₂ : 0 < n₂ := norm_pos_iff.mpr (sub_ne_zero.mpr h₂)
      let u₁ := ((1 : ℝ) / n₁) • (U₁ - P₀)
      have hu₁_norm : ‖u₁‖ = 1 := by
        dsimp [u₁]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hn₁)]
        exact one_div_mul_cancel (ne_of_gt hn₁)
      let r := min n₁ n₂
      have hr_pos : 0 < r := lt_min hn₁ hn₂
      let z := P₀ + r • u₁
      have hz_seg1 : z ∈ segment ℝ P₀ U₁ := by
        rw [segment_eq_image]
        refine ⟨r / n₁, ⟨div_nonneg (le_of_lt hr_pos) (le_of_lt hn₁),
          (div_le_one hn₁).mpr (min_le_left _ _)⟩, ?_⟩
        dsimp [z, u₁]
        rw [smul_smul, mul_one_div]
        ext idx; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hz_seg2 : z ∈ segment ℝ P₀ U₂ := by
        have hz_eq2 : z = P₀ + r • (((1 : ℝ) / n₂) • (U₂ - P₀)) := by
          dsimp [z, u₁]; rw [hu_eq]
        rw [hz_eq2, segment_eq_image]
        refine ⟨r / n₂, ⟨div_nonneg (le_of_lt hr_pos) (le_of_lt hn₂),
          (div_le_one hn₂).mpr (min_le_right _ _)⟩, ?_⟩
        rw [smul_smul, mul_one_div]
        ext idx; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hz0 : z = P₀ := hinter z hz_seg1 hz_seg2
      have hru0 : r • u₁ = 0 := by
        dsimp [z] at hz0
        have := congrArg (fun w => w - P₀) hz0
        simpa using this
      have hu0 : u₁ = 0 := (smul_eq_zero.mp hru0).resolve_left (ne_of_gt hr_pos)
      rw [hu0, norm_zero] at hu₁_norm
      norm_num at hu₁_norm

    
    have hTriple_bound : ∀ (s : Fin (2 * k)) (j : Fin F_0.length)
        (k_e : Fin (F_0[j.val]'j.isLt).length),
        ∃ (r_t η_t : ℝ), 0 < r_t ∧ 0 < η_t ∧
          ((j.val, k_e.val) ≠ ((compOf s).val, off₀ s) →
            let Pj := F_0[j.val]'j.isLt
            let A := Pj[k_e.val]'k_e.isLt
            let B := Pj[(k_e.val + 1) % Pj.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_e.isLt))
            (B = P_lo s →
              η_t ≤ ‖(1 / ‖A - P_lo s‖) • (A - P_lo s) -
                      (1 / ‖P_hi s - P_lo s‖) • (P_hi s - P_lo s)‖) ∧
            (A = P_hi s →
              η_t ≤ ‖(1 / ‖B - P_hi s‖) • (B - P_hi s) -
                      (1 / ‖P_lo s - P_hi s‖) • (P_lo s - P_hi s)‖) ∧
            (B ≠ P_lo s → A ≠ P_hi s →
              ∀ x ∈ segment ℝ A B, ∀ y ∈ segment ℝ (P_lo s) (P_hi s), r_t ≤ ‖x - y‖)) := by
      intro s j k_e
      by_cases hsame : (j.val, k_e.val) = ((compOf s).val, off₀ s)
      · exact ⟨1, 1, zero_lt_one, zero_lt_one, fun hne => False.elim (hne hsame)⟩
      · let Pj := F_0[j.val]'j.isLt
        let A := Pj[k_e.val]'k_e.isLt
        let B := Pj[(k_e.val + 1) % Pj.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_e.isLt))
        let i_s : Fin F_0.length := ⟨(compOf s).val, by rw [hF0_len]; have := (compOf s).isLt; omega⟩
        obtain ⟨hlt_s, hPlo_eq, hPhi_eq⟩ := hF0_slot s
        let k_s : Fin (F_0[i_s.val]'i_s.isLt).length := ⟨off₀ s, Nat.lt_of_succ_lt hlt_s⟩
        have hSimp_j : IsSimplePoly Pj := hEmb0.2.1 Pj (List.getElem_mem j.isLt)
        by_cases hB_lo : B = P_lo s
        · have hj_eq : j = i_s :=
            (hGlobal_inj F_0 hEmb0 j i_s
              ⟨(k_e.val + 1) % Pj.length, Nat.mod_lt _ (Nat.zero_lt_of_lt k_e.isLt)⟩
              k_s (hB_lo.trans hPlo_eq.symm)).1
          subst hj_eq
          have hk_lt_Pj : k_e.val < Pj.length := k_e.isLt
          have hk_ne : k_e.val ≠ k_s.val := fun hk => hsame (Prod.ext rfl hk)
          obtain ⟨hnot_both, hinter⟩ := hSimple_edge_inter Pj hSimp_j k_e k_s hk_ne
          have hA_ne_hi : A ≠ P_hi s := fun hA => hnot_both ⟨hB_lo.trans hPlo_eq.symm, hA.trans hPhi_eq.symm⟩
          have hA_ne_lo : A ≠ P_lo s := by
            rw [← hB_lo]
            intro hAB
            have hm := hSimple_vert_inj Pj hSimp_j k_e.val k_e.isLt
              ((k_e.val + 1) % Pj.length) (Nat.mod_lt _ (by omega)) hAB
            have hn3 := hSimp_j.1
            by_cases hk1 : k_e.val + 1 < Pj.length
            · rw [Nat.mod_eq_of_lt hk1] at hm; omega
            · have heq : k_e.val + 1 = Pj.length := by omega
              rw [heq, Nat.mod_self] at hm; omega
          have hseg_only : ∀ z ∈ segment ℝ (P_lo s) A, z ∈ segment ℝ (P_lo s) (P_hi s) → z = P_lo s := by
            intro z hz1 hz2
            rw [segment_symm, ← hB_lo] at hz1
            rw [← hPlo_eq, ← hPhi_eq] at hz2
            rcases hinter z ⟨hz1, hz2⟩ with ⟨hzB, _⟩ | ⟨_, hAB₂⟩
            · exact hzB.trans hB_lo
            · exact False.elim (hA_ne_hi (hAB₂.trans hPhi_eq))
          have hη_pos := hUnit_sep_pos (P_lo s) A (P_hi s) hA_ne_lo (hLeg_ne s) hseg_only
          exact ⟨1, _, zero_lt_one, hη_pos, fun _ =>
            ⟨fun _ => le_rfl, fun hA => False.elim (hA_ne_hi hA),
             fun hB => False.elim (hB hB_lo)⟩⟩
        · by_cases hA_hi : A = P_hi s
          · have hmod_s : (off₀ s + 1) % (F_0[i_s.val]'i_s.isLt).length <
                (F_0[i_s.val]'i_s.isLt).length := Nat.mod_lt _ (Nat.zero_lt_of_lt hlt_s)
            have hj_eq : j = i_s :=
              (hGlobal_inj F_0 hEmb0 j i_s k_e ⟨(off₀ s + 1) % _, hmod_s⟩
                (hA_hi.trans hPhi_eq.symm)).1
            subst hj_eq
            have hk_lt_Pj : k_e.val < Pj.length := k_e.isLt
            have hk_ne : k_e.val ≠ k_s.val := fun hk => hsame (Prod.ext rfl hk)
            obtain ⟨_, hinter⟩ := hSimple_edge_inter Pj hSimp_j k_e k_s hk_ne
            have hB_ne_hi : B ≠ P_hi s := by
              rw [← hA_hi]
              intro hBA
              have hm := hSimple_vert_inj Pj hSimp_j k_e.val k_e.isLt
                ((k_e.val + 1) % Pj.length) (Nat.mod_lt _ (by omega)) hBA.symm
              have hn3 := hSimp_j.1
              by_cases hk1 : k_e.val + 1 < Pj.length
              · rw [Nat.mod_eq_of_lt hk1] at hm; omega
              · have heq : k_e.val + 1 = Pj.length := by omega
                rw [heq, Nat.mod_self] at hm; omega
            have hseg_only : ∀ z ∈ segment ℝ (P_hi s) B, z ∈ segment ℝ (P_hi s) (P_lo s) → z = P_hi s := by
              intro z hz1 hz2
              rw [← hA_hi] at hz1
              rw [segment_symm, ← hPlo_eq, ← hPhi_eq] at hz2
              rcases hinter z ⟨hz1, hz2⟩ with ⟨_, hBA₂⟩ | ⟨hzA, _⟩
              · exact False.elim (hB_lo (hBA₂.trans hPlo_eq))
              · exact hzA.trans hA_hi
            have hη_pos := hUnit_sep_pos (P_hi s) B (P_lo s) hB_ne_hi (hLeg_ne s).symm hseg_only
            exact ⟨1, _, zero_lt_one, hη_pos, fun _ =>
              ⟨fun hB => False.elim (hB_lo hB), fun _ => le_rfl,
               fun _ hA => False.elim (hA hA_hi)⟩⟩
          · 
            have hDisj : Disjoint (segment ℝ A B) (segment ℝ (P_lo s) (P_hi s)) := by
              by_cases hj_eq : j = i_s
              · subst hj_eq
                have hk_ne : k_e.val ≠ k_s.val := fun hk => hsame (Prod.ext rfl hk)
                obtain ⟨_, hinter⟩ := hSimple_edge_inter Pj hSimp_j k_e k_s hk_ne
                rw [Set.disjoint_left]
                intro x hx1 hx2
                rw [← hPlo_eq, ← hPhi_eq] at hx2
                rcases hinter x ⟨hx1, hx2⟩ with ⟨_, hBA₂⟩ | ⟨_, hAB₂⟩
                · exact hB_lo (hBA₂.trans hPlo_eq)
                · exact hA_hi (hAB₂.trans hPhi_eq)
              · have hsub1 : segment ℝ A B ⊆ plPolyImage Pj := by
                  rw [hImg_eq_union Pj hSimp_j.1]; unfold plEdgeUnion
                  intro x hx; rw [Set.mem_iUnion]; exact ⟨k_e, hx⟩
                have hSimp_s : IsSimplePoly (F_0[i_s.val]'i_s.isLt) :=
                  hEmb0.2.1 _ (List.getElem_mem i_s.isLt)
                have hsub2 : segment ℝ (P_lo s) (P_hi s) ⊆ plPolyImage (F_0[i_s.val]'i_s.isLt) := by
                  rw [hImg_eq_union _ hSimp_s.1, ← hPlo_eq, ← hPhi_eq]; unfold plEdgeUnion
                  intro x hx; rw [Set.mem_iUnion]; exact ⟨k_s, hx⟩
                exact Disjoint.mono hsub1 hsub2 (hEmb0.2.2 j i_s hj_eq)
            have hComp1 : IsCompact (segment ℝ A B) := by
              rw [segment_eq_image]
              exact isCompact_Icc.image
                (((continuous_const.sub continuous_id).smul continuous_const).add
                  (continuous_id.smul continuous_const))
            have hComp2 : IsCompact (segment ℝ (P_lo s) (P_hi s)) := by
              rw [segment_eq_image]
              exact isCompact_Icc.image
                (((continuous_const.sub continuous_id).smul continuous_const).add
                  (continuous_id.smul continuous_const))
            let K_prod := (segment ℝ A B) ×ˢ (segment ℝ (P_lo s) (P_hi s))
            have hK_comp : IsCompact K_prod := hComp1.prod hComp2
            have hK_ne : K_prod.Nonempty :=
              ⟨(A, P_lo s), left_mem_segment ℝ A B, left_mem_segment ℝ (P_lo s) (P_hi s)⟩
            have hf_cont : ContinuousOn (fun p : R3 × R3 => ‖p.1 - p.2‖) K_prod :=
              ((continuous_fst.sub continuous_snd).norm).continuousOn
            obtain ⟨p₀, hp₀_in, hp₀_min⟩ := hK_comp.exists_isMinOn hK_ne hf_cont
            have hr_pos : 0 < ‖p₀.1 - p₀.2‖ := by
              rw [norm_pos_iff, sub_ne_zero]
              intro heq
              exact Set.disjoint_left.mp hDisj hp₀_in.1 (heq ▸ hp₀_in.2)
            refine ⟨‖p₀.1 - p₀.2‖, 1, hr_pos, zero_lt_one, fun _ =>
              ⟨fun hB => False.elim (hB_lo hB), fun hA => False.elim (hA_hi hA), ?_⟩⟩
            intro _ _ x hx y hy
            exact isMinOn_iff.mp hp₀_min (x, y) ⟨hx, hy⟩

    let TripleT := Σ (_s : Fin (2 * k)) (j : Fin F_0.length), Fin (F_0[j.val]'j.isLt).length
    let allTriples : List TripleT :=
      (List.finRange (2 * k)).flatMap (fun s =>
        (List.finRange F_0.length).flatMap (fun j =>
          (List.finRange (F_0[j.val]'j.isLt).length).map (fun k_e => ⟨s, j, k_e⟩)))
    let r_of_t : TripleT → ℝ := fun t => Classical.choose (hTriple_bound t.1 t.2.1 t.2.2)
    let η_of_t : TripleT → ℝ := fun t =>
      Classical.choose (Classical.choose_spec (hTriple_bound t.1 t.2.1 t.2.2))

    let r_clr_0 : ℝ := (allTriples.map r_of_t).foldr min 1
    let η_cor_0 : ℝ := (allTriples.map η_of_t).foldr min 1

    have hr_clr_pos : 0 < r_clr_0 := by
      apply hFoldr_min_pos 1 _ zero_lt_one
      intro x hx
      rcases List.mem_map.mp hx with ⟨t, _, rfl⟩
      exact (Classical.choose_spec (Classical.choose_spec (hTriple_bound t.1 t.2.1 t.2.2))).1

    have hη_cor_pos : 0 < η_cor_0 := by
      apply hFoldr_min_pos 1 _ zero_lt_one
      intro x hx
      rcases List.mem_map.mp hx with ⟨t, _, rfl⟩
      exact (Classical.choose_spec (Classical.choose_spec (hTriple_bound t.1 t.2.1 t.2.2))).2.1

    have hF0_unif : ∀ (s : Fin (2 * k)) (j : Fin F_0.length)
        (k_e : Fin (F_0[j.val]'j.isLt).length),
        (j.val, k_e.val) ≠ ((compOf s).val, off₀ s) →
        let Pj := F_0[j.val]'j.isLt
        let A := Pj[k_e.val]'k_e.isLt
        let B := Pj[(k_e.val + 1) % Pj.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_e.isLt))
        (B = P_lo s →
          η_cor_0 ≤ ‖(1 / ‖A - P_lo s‖) • (A - P_lo s) -
                      (1 / ‖P_hi s - P_lo s‖) • (P_hi s - P_lo s)‖) ∧
        (A = P_hi s →
          η_cor_0 ≤ ‖(1 / ‖B - P_hi s‖) • (B - P_hi s) -
                      (1 / ‖P_lo s - P_hi s‖) • (P_lo s - P_hi s)‖) ∧
        (B ≠ P_lo s → A ≠ P_hi s →
          ∀ x ∈ segment ℝ A B, ∀ y ∈ segment ℝ (P_lo s) (P_hi s), r_clr_0 ≤ ‖x - y‖) := by
      intro s j k_e hne
      let t : TripleT := ⟨s, j, k_e⟩
      have ht_mem : t ∈ allTriples := by
        dsimp [allTriples]
        rw [List.mem_flatMap]; refine ⟨s, List.mem_finRange s, ?_⟩
        rw [List.mem_flatMap]; refine ⟨j, List.mem_finRange j, ?_⟩
        rw [List.mem_map]; exact ⟨k_e, List.mem_finRange k_e, rfl⟩
      have hr_le : r_clr_0 ≤ r_of_t t :=
        hFoldr_min_le 1 _ _ (List.mem_map.mpr ⟨t, ht_mem, rfl⟩)
      have hη_le : η_cor_0 ≤ η_of_t t :=
        hFoldr_min_le 1 _ _ (List.mem_map.mpr ⟨t, ht_mem, rfl⟩)
      obtain ⟨_, _, hc_imp⟩ :=
        Classical.choose_spec (Classical.choose_spec (hTriple_bound s j k_e))
      obtain ⟨hc1, hc2, hc3⟩ := hc_imp hne
      exact ⟨fun hB => le_trans hη_le (hc1 hB),
             fun hA => le_trans hη_le (hc2 hA),
             fun hB hA x hx y hy => le_trans hr_le (hc3 hB hA x hx y hy)⟩

    let δ_max : ℝ := min (1 / 16)
      (min ((r_clr_0 / 2) / (8 * (L_max + 1))) (η_cor_0 * L_min / (32 * (L_max + 1))))
    have hδ_max_pos : 0 < δ_max := by
      refine lt_min (by norm_num) (lt_min ?_ ?_)
      · exact div_pos (half_pos hr_clr_pos) (by positivity)
      · exact div_pos (mul_pos hη_cor_pos hLmin_pos) (by positivity)
    have hδ_max_lt : δ_max < 1 / 8 :=
      lt_of_le_of_lt (min_le_left _ _) (by norm_num)

    refine ⟨δ_max, ⟨hδ_max_pos, hδ_max_lt⟩, ?_⟩
    intro δ ⟨hδ_pos, hδ_lt_max⟩
    have hδ_eighth : δ ∈ Set.Ioo (0 : ℝ) (1 / 8) :=
      ⟨hδ_pos, lt_trans hδ_lt_max hδ_max_lt⟩

    
    have hSeq_ind : ∀ M ≤ 2 * k,
        IsEmbeddedPolygonalLink (F_hyb δ M) ∧
        PLLinkIsotopic F_0 (F_hyb δ M) ∧
        (∀ (c : Fin (F_hyb δ M).length)
           (k_e : Fin ((F_hyb δ M)[c.val]'c.isLt).length),
           let P := (F_hyb δ M)[c.val]'c.isLt
           let A := P[k_e.val]'k_e.isLt
           let B := P[(k_e.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_e.isLt))
           (∃ (c₀ : Fin F_0.length) (k₀ : Fin (F_0[c₀.val]'c₀.isLt).length),
              let P₀ := F_0[c₀.val]'c₀.isLt
              A = P₀[k₀.val]'k₀.isLt ∧
              B = P₀[(k₀.val + 1) % P₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₀.isLt))) ∨
           (∃ (s₁ : Fin (2 * k)) (m : ℕ),
              s₁.val < M ∧ m < 6 ∧
              A = (legCurlGadget (P_lo s₁) (P_hi s₁) δ).getD m 0 ∧
              B = (legCurlGadget (P_lo s₁) (P_hi s₁) δ).getD (m + 1) 0)) := by
      intro M
      induction M with
      | zero =>
          intro _
          rw [hF0_eq δ]
          refine ⟨hEmb0, Relation.ReflTransGen.refl, ?_⟩
          intro c k_e
          exact Or.inl ⟨c, k_e, rfl, rfl⟩
      | succ M ih =>
          intro hM_le
          have hM_lt : M < 2 * k := by omega
          obtain ⟨hEmb_M, hIso_M, hEdge_M⟩ := ih (by omega)
          let s : Fin (2 * k) := ⟨M, hM_lt⟩
          obtain ⟨L₁, L₂, hL₂_len, hFM_s, hFM_set⟩ := hStep_decomp δ s
          let i_s : Fin (F_hyb δ M).length :=
            ⟨(compOf s).val, by rw [hF_len]; have := (compOf s).isLt; omega⟩
          have hCurl_s := hCurl (P_lo s) (P_hi s) δ (hLeg_xy s) hδ_eighth
          obtain ⟨hGs_len, hGs_0, hGs_6, _, _, _, _, _, _, _, hGs_exp⟩ := hCurl_s

          
          have hClr_M : ∀ (j : Fin (F_hyb δ M).length)
              (k_e : Fin ((F_hyb δ M)[j.val]'j.isLt).length),
              let Pj := (F_hyb δ M)[j.val]'j.isLt
              let A := Pj[k_e.val]'k_e.isLt
              let B := Pj[(k_e.val + 1) % Pj.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_e.isLt))
              (j.val, k_e.val) ≠ (i_s.val, L₁.length) →
              (B = P_lo s →
                η_cor_0 ≤ ‖(1 / ‖A - P_lo s‖) • (A - P_lo s) -
                            (1 / ‖P_hi s - P_lo s‖) • (P_hi s - P_lo s)‖) ∧
              (A = P_hi s →
                η_cor_0 ≤ ‖(1 / ‖B - P_hi s‖) • (B - P_hi s) -
                            (1 / ‖P_lo s - P_hi s‖) • (P_lo s - P_hi s)‖) ∧
              (B ≠ P_lo s → A ≠ P_hi s →
                ∀ x ∈ segment ℝ A B, ∀ y ∈ segment ℝ (P_lo s) (P_hi s), r_clr_0 / 2 ≤ ‖x - y‖) := by
            intro j k_e Pj A B hne_slot
            have hFM_s' : (F_hyb δ M)[i_s.val]'i_s.isLt = L₁ ++ [P_lo s, P_hi s] ++ L₂ := hFM_s
            have hPlo_at_M : ((F_hyb δ M)[i_s.val]'i_s.isLt)[L₁.length]'(by
                rw [hFM_s']; simp only [List.length_append, List.length_cons, List.length_nil]; omega) =
                P_lo s := by
              have ha : ∀ h_i : L₁.length < (L₁ ++ [P_lo s, P_hi s] ++ L₂).length,
                  ((F_hyb δ M)[i_s.val]'i_s.isLt)[L₁.length]'(by rw [hFM_s']; exact h_i) =
                    (L₁ ++ [P_lo s, P_hi s] ++ L₂)[L₁.length]'h_i := by
                intro _; simp only [hFM_s']
              rw [ha (by simp), List.getElem_append_left (by simp),
                  List.getElem_append_right (le_refl L₁.length)]
              simp
            have hA_ne_Plo : A ≠ P_lo s := by
              intro hA_eq
              obtain ⟨hj_eq, hk_eq⟩ := hGlobal_inj (F_hyb δ M) hEmb_M j i_s k_e
                ⟨L₁.length, by rw [hFM_s']; simp⟩ (hA_eq.trans hPlo_at_M.symm)
              exact hne_slot (Prod.ext (congrArg Fin.val hj_eq) hk_eq)
            rcases hEdge_M j k_e with ⟨c₀, k₀, hA0, hB0⟩ | ⟨s₁, m, hs₁_lt, hm_lt, hAg, hBg⟩
            · 
              have hne_0 : (c₀.val, k₀.val) ≠ ((compOf s).val, off₀ s) := by
                intro heq0
                obtain ⟨hc0, hk0⟩ := Prod.mk.inj heq0
                apply hA_ne_Plo
                dsimp [A, Pj]
                rw [hA0]
                obtain ⟨hlt0_s, hPlo0, _⟩ := hF0_slot s
                have ha : ∀ (cv₁ cv₂ : ℕ) (hcv : cv₁ = cv₂) (h1 : cv₁ < F_0.length)
                    (h2 : cv₂ < F_0.length) (kv₁ kv₂ : ℕ) (hkv : kv₁ = kv₂)
                    (hk1 : kv₁ < (F_0[cv₁]'h1).length) (hk2 : kv₂ < (F_0[cv₂]'h2).length),
                    (F_0[cv₁]'h1)[kv₁]'hk1 = (F_0[cv₂]'h2)[kv₂]'hk2 := by
                  rintro _ _ rfl _ _ _ _ rfl _ _; rfl
                exact (ha _ _ hc0 _ _ _ _ hk0 _ _).trans hPlo0
              obtain ⟨hc1, hc2, hc3⟩ := hF0_unif s c₀ k₀ hne_0
              rw [← hA0, ← hB0] at hc1 hc2 hc3
              exact ⟨hc1, hc2, fun hB hA x hx y hy =>
                le_trans (by linarith : r_clr_0 / 2 ≤ r_clr_0) (hc3 hB hA x hx y hy)⟩
            · 
              have hs₁_ne : s₁ ≠ s := by
                intro h; subst h; dsimp [s] at hs₁_lt; omega
              obtain ⟨hll_ne, hlh_ne, hhl_ne, _⟩ := hLeg_pts_disj s₁ s hs₁_ne
              let i_s₁ : Fin F_0.length :=
                ⟨(compOf s₁).val, by rw [hF0_len]; have := (compOf s₁).isLt; omega⟩
              obtain ⟨hlt_s₁, hPlo_s₁, hPhi_s₁⟩ := hF0_slot s₁
              obtain ⟨hlt0_s, hPlo0_s, _⟩ := hF0_slot s
              let k_s₁ : Fin (F_0[i_s₁.val]'i_s₁.isLt).length := ⟨off₀ s₁, Nat.lt_of_succ_lt hlt_s₁⟩
              have hne_s₁ : (i_s₁.val, k_s₁.val) ≠ ((compOf s).val, off₀ s) := by
                intro heq1
                obtain ⟨hc_eq, hk_eq⟩ := Prod.mk.inj heq1
                apply hll_ne
                rw [← hPlo_s₁, ← hPlo0_s]
                have ha : ∀ (cv₁ cv₂ : ℕ) (hcv : cv₁ = cv₂) (h1 : cv₁ < F_0.length)
                    (h2 : cv₂ < F_0.length) (kv₁ kv₂ : ℕ) (hkv : kv₁ = kv₂)
                    (hk1 : kv₁ < (F_0[cv₁]'h1).length) (hk2 : kv₂ < (F_0[cv₂]'h2).length),
                    (F_0[cv₁]'h1)[kv₁]'hk1 = (F_0[cv₂]'h2)[kv₂]'hk2 := by
                  rintro _ _ rfl _ _ _ _ rfl _ _; rfl
                exact ha _ _ hc_eq _ _ _ _ hk_eq _ _
              have hBase_seg_clr : ∀ x₀ ∈ segment ℝ (P_lo s₁) (P_hi s₁),
                  ∀ y ∈ segment ℝ (P_lo s) (P_hi s), r_clr_0 ≤ ‖x₀ - y‖ := by
                have hc := (hF0_unif s i_s₁ k_s₁ hne_s₁).2.2
                rw [hPlo_s₁, hPhi_s₁] at hc
                exact hc hhl_ne hlh_ne
              have hCurl_s₁ := hCurl (P_lo s₁) (P_hi s₁) δ (hLeg_xy s₁) hδ_eighth
              obtain ⟨_, hG1_0, hG1_6, _, _, hG1_mid, _, _, _, _, _⟩ := hCurl_s₁
              let G₁ := legCurlGadget (P_lo s₁) (P_hi s₁) δ
              let basePt : ℕ → R3 := fun r =>
                if r = 0 then P_lo s₁
                else if r = 6 then P_hi s₁
                else (1 / 2 : ℝ) • P_lo s₁ + (1 / 2 : ℝ) • P_hi s₁
              have hBase_in : ∀ r ≤ 6, basePt r ∈ segment ℝ (P_lo s₁) (P_hi s₁) := by
                intro r hr
                dsimp [basePt]
                split_ifs with hr0 hr6
                · exact left_mem_segment ℝ _ _
                · exact right_mem_segment ℝ _ _
                · rw [segment_eq_image]; exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by norm_num⟩
              have hG1_err : ∀ r ≤ 6, ‖G₁.getD r 0 - basePt r‖ ≤ 3 * δ * (L_max + 1) := by
                intro r hr
                dsimp [basePt]
                split_ifs with hr0 hr6
                · subst hr0; rw [hG1_0, sub_self, norm_zero]; positivity
                · subst hr6; rw [hG1_6, sub_self, norm_zero]; positivity
                · have hb := (hG1_mid r (by omega) (by omega)).2
                  have hle := hLmax_ge s₁
                  exact le_trans hb (mul_le_mul_of_nonneg_left (by dsimp [ℓ_leg] at hle; linarith) (by positivity))
              have hSeg_half : ∀ x ∈ segment ℝ A B, ∀ y ∈ segment ℝ (P_lo s) (P_hi s),
                  r_clr_0 / 2 ≤ ‖x - y‖ := by
                intro x hx y hy
                rw [segment_eq_image] at hx
                rcases hx with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
                let x₀ := (1 - θ) • basePt m + θ • basePt (m + 1)
                have hx₀_in : x₀ ∈ segment ℝ (P_lo s₁) (P_hi s₁) :=
                  convex_segment (P_lo s₁) (P_hi s₁)
                    (hBase_in m (by omega)) (hBase_in (m + 1) (by omega))
                    (by linarith) hθ0 (by ring)
                have hclr₀ : r_clr_0 ≤ ‖x₀ - y‖ := hBase_seg_clr x₀ hx₀_in y hy
                have hdiff_eq : ((1 - θ) • A + θ • B) - x₀ =
                    (1 - θ) • (G₁.getD m 0 - basePt m) + θ • (G₁.getD (m + 1) 0 - basePt (m + 1)) := by
                  dsimp [x₀, A, B, Pj]; rw [hAg, hBg]
                  ext idx; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
                have herr_x : ‖((1 - θ) • A + θ • B) - x₀‖ ≤ 3 * δ * (L_max + 1) := by
                  rw [hdiff_eq]
                  calc ‖(1 - θ) • (G₁.getD m 0 - basePt m) + θ • (G₁.getD (m + 1) 0 - basePt (m + 1))‖
                      ≤ ‖(1 - θ) • (G₁.getD m 0 - basePt m)‖ +
                        ‖θ • (G₁.getD (m + 1) 0 - basePt (m + 1))‖ := norm_add_le _ _
                    _ = (1 - θ) * ‖G₁.getD m 0 - basePt m‖ +
                        θ * ‖G₁.getD (m + 1) 0 - basePt (m + 1)‖ := by
                        simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 1 - θ),
                          abs_of_nonneg hθ0]
                    _ ≤ (1 - θ) * (3 * δ * (L_max + 1)) + θ * (3 * δ * (L_max + 1)) :=
                        add_le_add (mul_le_mul_of_nonneg_left (hG1_err m (by omega)) (by linarith))
                          (mul_le_mul_of_nonneg_left (hG1_err (m + 1) (by omega)) hθ0)
                    _ = 3 * δ * (L_max + 1) := by ring
                have hδ_clr_max : δ < (r_clr_0 / 2) / (8 * (L_max + 1)) :=
                  lt_of_lt_of_le hδ_lt_max (le_trans (min_le_right _ _) (min_le_left _ _))
                have hpos8 : 0 < 8 * (L_max + 1) := by positivity
                have hmul8 := (lt_div_iff₀ hpos8).mp hδ_clr_max
                have herr_lt : 3 * δ * (L_max + 1) < r_clr_0 / 2 := by linarith
                have htri : ‖x₀ - y‖ ≤ ‖((1 - θ) • A + θ • B) - x₀‖ + ‖((1 - θ) • A + θ • B) - y‖ := by
                  calc ‖x₀ - y‖
                      = ‖(x₀ - ((1 - θ) • A + θ • B)) + (((1 - θ) • A + θ • B) - y)‖ := by
                        congr 1; abel
                    _ ≤ ‖x₀ - ((1 - θ) • A + θ • B)‖ + ‖((1 - θ) • A + θ • B) - y‖ := norm_add_le _ _
                    _ = ‖((1 - θ) • A + θ • B) - x₀‖ + ‖((1 - θ) • A + θ • B) - y‖ := by
                        rw [norm_sub_rev]
                linarith
              refine ⟨?_, ?_, fun _ _ => hSeg_half⟩
              · intro hB_eq
                exfalso
                have h0 := hSeg_half B (right_mem_segment ℝ A B) (P_lo s)
                  (left_mem_segment ℝ (P_lo s) (P_hi s))
                rw [hB_eq, sub_self, norm_zero] at h0
                linarith
              · intro hA_eq
                exfalso
                have h0 := hSeg_half A (left_mem_segment ℝ A B) (P_hi s)
                  (right_mem_segment ℝ (P_lo s) (P_hi s))
                rw [hA_eq, sub_self, norm_zero] at h0
                linarith

          have hδ_clr_s : δ < (r_clr_0 / 2) / (8 * (‖P_hi s - P_lo s‖ + 1)) := by
            have h1 : δ < (r_clr_0 / 2) / (8 * (L_max + 1)) :=
              lt_of_lt_of_le hδ_lt_max (le_trans (min_le_right _ _) (min_le_left _ _))
            have hle : ℓ_leg s ≤ L_max := hLmax_ge s
            exact lt_of_lt_of_le h1
              (div_le_div_of_nonneg_left (by positivity) (by positivity)
                (by dsimp [ℓ_leg] at hle; linarith))

          have hδ_cor_s : δ < η_cor_0 * ‖P_hi s - P_lo s‖ / (32 * (‖P_hi s - P_lo s‖ + 1)) := by
            have h1 : δ < η_cor_0 * L_min / (32 * (L_max + 1)) :=
              lt_of_lt_of_le hδ_lt_max (le_trans (min_le_right _ _) (min_le_right _ _))
            have hmin_le : L_min ≤ ‖P_hi s - P_lo s‖ := hLmin_le s
            have hmax_ge : ‖P_hi s - P_lo s‖ ≤ L_max := hLmax_ge s
            have hstep1 : η_cor_0 * L_min / (32 * (L_max + 1)) ≤
                η_cor_0 * ‖P_hi s - P_lo s‖ / (32 * (L_max + 1)) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hmin_le (le_of_lt hη_cor_pos))
                (by positivity)
            have hstep2 : η_cor_0 * ‖P_hi s - P_lo s‖ / (32 * (L_max + 1)) ≤
                η_cor_0 * ‖P_hi s - P_lo s‖ / (32 * (‖P_hi s - P_lo s‖ + 1)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
            exact lt_of_lt_of_le h1 (le_trans hstep1 hstep2)

          obtain ⟨hEmb_set, hIso_step⟩ :=
            hGs_exp (F_hyb δ M) i_s L₁ L₂ (r_clr_0 / 2) η_cor_0
              hEmb_M hFM_s (half_pos hr_clr_pos) hη_cor_pos hClr_M hδ_clr_s hδ_cor_s
          have hFM1_eq : F_hyb δ (M + 1) =
              (F_hyb δ M).set i_s.val (L₁ ++ legCurlGadget (P_lo s) (P_hi s) δ ++ L₂) :=
            hFM_set
          rw [← hFM1_eq] at hEmb_set hIso_step

          refine ⟨hEmb_set, Relation.ReflTransGen.trans hIso_M hIso_step, ?_⟩
          intro c k_e
          by_cases hc_eq : c.val = i_s.val
          · 
            let G_s := legCurlGadget (P_lo s) (P_hi s) δ
            let P_old := (F_hyb δ M)[i_s.val]'i_s.isLt
            let P_new := L₁ ++ G_s ++ L₂
            let a := L₁.length
            let b := L₂.length
            have hb_pos : 1 ≤ b := hL₂_len
            have hc_set_lt : c.val < ((F_hyb δ M).set i_s.val P_new).length := by
              rw [List.length_set]
              have hc1 := c.isLt
              have h1 := hF_len δ (M + 1)
              have h2 := hF_len δ M
              omega
            have hPnew_eq : (F_hyb δ (M + 1))[c.val]'c.isLt = P_new := by
              have ha : ∀ h_i : c.val < ((F_hyb δ M).set i_s.val P_new).length,
                  (F_hyb δ (M + 1))[c.val]'c.isLt = ((F_hyb δ M).set i_s.val P_new)[c.val]'h_i := by
                intro _; dsimp [P_new, G_s]; simp only [hFM1_eq]
              rw [ha hc_set_lt]
              simp only [hc_eq, List.getElem_set_self]
            have hPold_eq : P_old = L₁ ++ [P_lo s, P_hi s] ++ L₂ := hFM_s
            have hPold_get : ∀ idx (h1 : idx < P_old.length)
                (h2 : idx < (L₁ ++ [P_lo s, P_hi s] ++ L₂).length),
                P_old[idx]'h1 = (L₁ ++ [P_lo s, P_hi s] ++ L₂)[idx]'h2 := by
              intro _ _ _; simp only [hPold_eq]
            have hPnew_len : P_new.length = a + 7 + b := by
              dsimp [P_new, G_s, a, b]
              rw [List.length_append, List.length_append, hGs_len]
            have hPold_len : P_old.length = a + 2 + b := by
              rw [hPold_eq]; simp [a, b]; omega
            have hFrom_old : ∀ (k_old : ℕ) (hk_old : k_old < P_old.length),
                P_new[k_e.val]'(hPnew_eq ▸ k_e.isLt) = P_old[k_old]'hk_old →
                P_new[(k_e.val + 1) % P_new.length]'(Nat.mod_lt _ (by omega)) =
                  P_old[(k_old + 1) % P_old.length]'(Nat.mod_lt _ (by omega)) →
                (∃ (c₀ : Fin F_0.length) (k₀ : Fin (F_0[c₀.val]'c₀.isLt).length),
                  let P₀ := F_0[c₀.val]'c₀.isLt
                  ((F_hyb δ (M + 1))[c.val]'c.isLt)[k_e.val]'k_e.isLt = P₀[k₀.val]'k₀.isLt ∧
                  ((F_hyb δ (M + 1))[c.val]'c.isLt)[(k_e.val + 1) %
                    ((F_hyb δ (M + 1))[c.val]'c.isLt).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_e.isLt)) =
                    P₀[(k₀.val + 1) % P₀.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₀.isLt))) ∨
                (∃ (s₁ : Fin (2 * k)) (m : ℕ),
                  s₁.val < M + 1 ∧ m < 6 ∧
                  ((F_hyb δ (M + 1))[c.val]'c.isLt)[k_e.val]'k_e.isLt =
                    (legCurlGadget (P_lo s₁) (P_hi s₁) δ).getD m 0 ∧
                  ((F_hyb δ (M + 1))[c.val]'c.isLt)[(k_e.val + 1) %
                    ((F_hyb δ (M + 1))[c.val]'c.isLt).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_e.isLt)) =
                    (legCurlGadget (P_lo s₁) (P_hi s₁) δ).getD (m + 1) 0) := by
              intro k_old hk_old hA_eq hB_eq
              have hlhsA : ((F_hyb δ (M + 1))[c.val]'c.isLt)[k_e.val]'k_e.isLt =
                  P_new[k_e.val]'(hPnew_eq ▸ k_e.isLt) := by simp only [hPnew_eq]
              have hlhsB : ((F_hyb δ (M + 1))[c.val]'c.isLt)[(k_e.val + 1) %
                  ((F_hyb δ (M + 1))[c.val]'c.isLt).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_e.isLt)) =
                  P_new[(k_e.val + 1) % P_new.length]'(Nat.mod_lt _ (by omega)) := by
                simp only [hPnew_eq]
              rw [hlhsA, hlhsB, hA_eq, hB_eq]
              rcases hEdge_M i_s ⟨k_old, hk_old⟩ with ⟨c₀, k₀, h0A, h0B⟩ | ⟨s₁, m, hs₁, hm, hgA, hgB⟩
              · exact Or.inl ⟨c₀, k₀, h0A, h0B⟩
              · exact Or.inr ⟨s₁, m, by omega, hm, hgA, hgB⟩

            have hPnew_L1 : ∀ idx (hidx : idx < a), P_new[idx]'(by omega) = L₁[idx]'hidx := by
              intro idx hidx; dsimp [P_new]
              rw [List.getElem_append_left (by simp [a, hGs_len]; omega), List.getElem_append_left hidx]
            have hPold_L1 : ∀ idx (hidx : idx < a), P_old[idx]'(by omega) = L₁[idx]'hidx := by
              intro idx hidx
              rw [hPold_get idx (by omega) (by simp [a]; omega),
                  List.getElem_append_left (by simp [a]; omega),
                  List.getElem_append_left hidx]
            have hPnew_G : ∀ m (hm : m < 7), P_new[a + m]'(by omega) = G_s.getD m 0 := by
              intro m hm; dsimp [P_new]
              have hlt1 : a + m < (L₁ ++ G_s).length := by rw [List.length_append, hGs_len]; dsimp [a]; omega
              rw [List.getElem_append_left hlt1, List.getElem_append_right (by simp [a])]
              have hsub : a + m - L₁.length = m := by simp [a]
              have hm_G : a + m - L₁.length < G_s.length := by rw [hsub, hGs_len]; exact hm
              rw [← List.getD_eq_getElem G_s 0 hm_G, hsub]
            have hPnew_L2 : ∀ t (ht : t < b), P_new[a + 7 + t]'(by omega) = L₂[t]'ht := by
              intro t ht; dsimp [P_new]
              have hle : (L₁ ++ G_s).length ≤ a + 7 + t := by
                rw [List.length_append, hGs_len]; dsimp [a]; omega
              rw [List.getElem_append_right hle]
              have hsub : a + 7 + t - (L₁ ++ G_s).length = t := by
                rw [List.length_append, hGs_len]; dsimp [a]; omega
              simp only [hsub]
            have hPold_L2 : ∀ t (ht : t < b), P_old[a + 2 + t]'(by omega) = L₂[t]'ht := by
              intro t ht
              rw [hPold_get (a + 2 + t) (by omega) (by simp [a, b]; omega),
                  List.getElem_append_right (by simp [a])]
              have hsub : a + 2 + t - (L₁ ++ [P_lo s, P_hi s]).length = t := by simp [a]
              simp only [hsub]
            have hPold_a : P_old[a]'(by omega) = P_lo s := by
              rw [hPold_get a (by omega) (by simp [a]),
                  List.getElem_append_left (by simp [a]),
                  List.getElem_append_right (le_refl a)]
              simp [a]
            have hPold_a1 : P_old[a + 1]'(by omega) = P_hi s := by
              rw [hPold_get (a + 1) (by omega) (by simp [a]),
                  List.getElem_append_left (by simp [a]),
                  List.getElem_append_right (by simp [a] : L₁.length ≤ a + 1)]
              have hsub : a + 1 - L₁.length = 1 := by simp [a]
              simp [hsub]
            have hP0_head : P_new[0]'(by omega) = P_old[0]'(by omega) := by
              by_cases ha0 : a = 0
              · have h1 : P_new[0]'(by omega) = P_lo s := by
                  have h := hPnew_G 0 (by omega)
                  have h' : P_new[0]'(by omega) = P_new[a + 0]'(by omega) := by simp only [ha0, zero_add]
                  exact (h'.trans h).trans hGs_0
                have h2 : P_old[0]'(by omega) = P_lo s := by
                  have h' : P_old[0]'(by omega) = P_old[a]'(by omega) := by simp only [ha0]
                  exact h'.trans hPold_a
                exact h1.trans h2.symm
              · exact (hPnew_L1 0 (by omega)).trans (hPold_L1 0 (by omega)).symm

            have hk_lt_new : k_e.val < a + 7 + b := by rw [← hPnew_len, ← hPnew_eq]; exact k_e.isLt
            by_cases hk1_a : k_e.val + 1 < a
            · 
              apply hFrom_old k_e.val (by omega)
              · exact (hPnew_L1 k_e.val (by omega)).trans (hPold_L1 k_e.val (by omega)).symm
              · have hm1 : (k_e.val + 1) % P_new.length = k_e.val + 1 := Nat.mod_eq_of_lt (by omega)
                have hm2 : (k_e.val + 1) % P_old.length = k_e.val + 1 := Nat.mod_eq_of_lt (by omega)
                have ha1 : ∀ h_i : (k_e.val + 1) % P_new.length < P_new.length,
                    P_new[(k_e.val + 1) % P_new.length]'h_i = P_new[k_e.val + 1]'(by omega) := by
                  intro _; simp only [hm1]
                have ha2 : ∀ h_i : (k_e.val + 1) % P_old.length < P_old.length,
                    P_old[(k_e.val + 1) % P_old.length]'h_i = P_old[k_e.val + 1]'(by omega) := by
                  intro _; simp only [hm2]
                rw [ha1, ha2]
                exact (hPnew_L1 (k_e.val + 1) hk1_a).trans (hPold_L1 (k_e.val + 1) hk1_a).symm
            · by_cases hk1_eq_a : k_e.val + 1 = a
              · 
                apply hFrom_old k_e.val (by omega)
                · exact (hPnew_L1 k_e.val (by omega)).trans (hPold_L1 k_e.val (by omega)).symm
                · have hm1 : (k_e.val + 1) % P_new.length = a := by
                    rw [hk1_eq_a]; exact Nat.mod_eq_of_lt (by omega)
                  have hm2 : (k_e.val + 1) % P_old.length = a := by
                    rw [hk1_eq_a]; exact Nat.mod_eq_of_lt (by omega)
                  have ha1 : ∀ h_i : (k_e.val + 1) % P_new.length < P_new.length,
                      P_new[(k_e.val + 1) % P_new.length]'h_i = P_new[a + 0]'(by omega) := by
                    intro _; simp only [hm1, add_zero]
                  have ha2 : ∀ h_i : (k_e.val + 1) % P_old.length < P_old.length,
                      P_old[(k_e.val + 1) % P_old.length]'h_i = P_old[a]'(by omega) := by
                    intro _; simp only [hm2]
                  rw [ha1, ha2, hPnew_G 0 (by omega), hGs_0, hPold_a]
              · by_cases hk_a6 : k_e.val < a + 6
                · 
                  right
                  let m := k_e.val - a
                  have hm_lt : m < 6 := by omega
                  have hk_am : k_e.val = a + m := by omega
                  have hm1 : (k_e.val + 1) % P_new.length = a + (m + 1) := by
                    rw [Nat.mod_eq_of_lt (by omega)]; omega
                  refine ⟨s, m, by dsimp [s]; omega, hm_lt, ?_, ?_⟩
                  · have ha1 : ((F_hyb δ (M + 1))[c.val]'c.isLt)[k_e.val]'k_e.isLt =
                        P_new[a + m]'(by omega) := by simp only [hPnew_eq, hk_am]
                  
                    rw [ha1, hPnew_G m (by omega)]
                  · have ha1 : ((F_hyb δ (M + 1))[c.val]'c.isLt)[(k_e.val + 1) %
                        ((F_hyb δ (M + 1))[c.val]'c.isLt).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_e.isLt)) =
                        P_new[a + (m + 1)]'(by omega) := by
                      have h_eq : ∀ h_i : (k_e.val + 1) % P_new.length < P_new.length,
                          P_new[(k_e.val + 1) % P_new.length]'h_i = P_new[a + (m + 1)]'(by omega) := by
                        intro _; simp only [hm1]
                      have h_lhs : ((F_hyb δ (M + 1))[c.val]'c.isLt)[(k_e.val + 1) %
                          ((F_hyb δ (M + 1))[c.val]'c.isLt).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_e.isLt)) =
                          P_new[(k_e.val + 1) % P_new.length]'(Nat.mod_lt _ (by omega)) := by
                        simp only [hPnew_eq]
                      exact h_lhs.trans (h_eq _)
                    rw [ha1, hPnew_G (m + 1) (by omega)]
                · by_cases hk_eq_a6 : k_e.val = a + 6
                  · 
                    apply hFrom_old (a + 1) (by omega)
                    · have ha1 : P_new[k_e.val]'(hPnew_eq ▸ k_e.isLt) = P_new[a + 6]'(by omega) := by
                        simp only [hk_eq_a6]
                      rw [ha1, hPnew_G 6 (by omega), hGs_6, hPold_a1]
                    · have hm1 : (k_e.val + 1) % P_new.length = a + 7 + 0 := by
                        rw [hk_eq_a6, Nat.mod_eq_of_lt (by omega)]
                      have hm2 : (a + 1 + 1) % P_old.length = a + 2 + 0 := by
                        rw [Nat.mod_eq_of_lt (by omega)]
                      have ha1 : ∀ h_i : (k_e.val + 1) % P_new.length < P_new.length,
                          P_new[(k_e.val + 1) % P_new.length]'h_i = P_new[a + 7 + 0]'(by omega) := by
                        intro _; simp only [hm1]
                      have ha2 : ∀ h_i : (a + 1 + 1) % P_old.length < P_old.length,
                          P_old[(a + 1 + 1) % P_old.length]'h_i = P_old[a + 2 + 0]'(by omega) := by
                        intro _; simp only [hm2]
                      rw [ha1, ha2, hPnew_L2 0 hb_pos, hPold_L2 0 hb_pos]
                  · 
                    let t := k_e.val - (a + 7)
                    have ht_lt : t < b := by omega
                    have hk_t : k_e.val = a + 7 + t := by omega
                    apply hFrom_old (a + 2 + t) (by omega)
                    · have ha1 : P_new[k_e.val]'(hPnew_eq ▸ k_e.isLt) = P_new[a + 7 + t]'(by omega) := by
                        simp only [hk_t]
                      rw [ha1, hPnew_L2 t ht_lt, hPold_L2 t ht_lt]
                    · by_cases ht1 : t + 1 < b
                      · have hm1 : (k_e.val + 1) % P_new.length = a + 7 + (t + 1) := by
                          rw [hk_t, Nat.mod_eq_of_lt (by omega)]; omega
                        have hm2 : (a + 2 + t + 1) % P_old.length = a + 2 + (t + 1) := by
                          rw [Nat.mod_eq_of_lt (by omega)]; omega
                        have ha1 : ∀ h_i : (k_e.val + 1) % P_new.length < P_new.length,
                            P_new[(k_e.val + 1) % P_new.length]'h_i = P_new[a + 7 + (t + 1)]'(by omega) := by
                          intro _; simp only [hm1]
                        have ha2 : ∀ h_i : (a + 2 + t + 1) % P_old.length < P_old.length,
                            P_old[(a + 2 + t + 1) % P_old.length]'h_i = P_old[a + 2 + (t + 1)]'(by omega) := by
                          intro _; simp only [hm2]
                        rw [ha1, ha2, hPnew_L2 (t + 1) ht1, hPold_L2 (t + 1) ht1]
                      · have ht_last : t + 1 = b := by omega
                        have hm1 : (k_e.val + 1) % P_new.length = 0 := by
                          have hsum : k_e.val + 1 = P_new.length := by omega
                          rw [hsum, Nat.mod_self]
                        have hm2 : (a + 2 + t + 1) % P_old.length = 0 := by
                          have hsum : a + 2 + t + 1 = P_old.length := by omega
                          rw [hsum, Nat.mod_self]
                        have ha1 : ∀ h_i : (k_e.val + 1) % P_new.length < P_new.length,
                            P_new[(k_e.val + 1) % P_new.length]'h_i = P_new[0]'(by omega) := by
                          intro _; simp only [hm1]
                        have ha2 : ∀ h_i : (a + 2 + t + 1) % P_old.length < P_old.length,
                            P_old[(a + 2 + t + 1) % P_old.length]'h_i = P_old[0]'(by omega) := by
                          intro _; simp only [hm2]
                        rw [ha1, ha2]; exact hP0_head
          · 
            have hc_M : c.val < (F_hyb δ M).length := by
              have hc1 := c.isLt
              have h1 := hF_len δ (M + 1)
              have h2 := hF_len δ M
              omega
            have hcomp_eq : (F_hyb δ (M + 1))[c.val]'c.isLt = (F_hyb δ M)[c.val]'hc_M := by
              have ha : ∀ h_i : c.val < ((F_hyb δ M).set i_s.val
                  (L₁ ++ legCurlGadget (P_lo s) (P_hi s) δ ++ L₂)).length,
                  (F_hyb δ (M + 1))[c.val]'c.isLt =
                    ((F_hyb δ M).set i_s.val
                      (L₁ ++ legCurlGadget (P_lo s) (P_hi s) δ ++ L₂))[c.val]'h_i := by
                intro _; simp only [hFM1_eq]
              rw [ha (by simp [hc_M]), List.getElem_set_ne (Ne.symm hc_eq)]
            let k_M : Fin ((F_hyb δ M)[c.val]'hc_M).length := ⟨k_e.val, hcomp_eq ▸ k_e.isLt⟩
            have hlhsA : ((F_hyb δ (M + 1))[c.val]'c.isLt)[k_e.val]'k_e.isLt =
                ((F_hyb δ M)[c.val]'hc_M)[k_M.val]'k_M.isLt := by simp only [hcomp_eq, k_M]
            have hlhsB : ((F_hyb δ (M + 1))[c.val]'c.isLt)[(k_e.val + 1) %
                ((F_hyb δ (M + 1))[c.val]'c.isLt).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_e.isLt)) =
                ((F_hyb δ M)[c.val]'hc_M)[(k_M.val + 1) %
                  ((F_hyb δ M)[c.val]'hc_M).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_M.isLt)) := by
              simp only [hcomp_eq, k_M]
            dsimp only
            rw [hlhsA, hlhsB]
            rcases hEdge_M ⟨c.val, hc_M⟩ k_M with ⟨c₀, k₀, h0A, h0B⟩ | ⟨s₁, m, hs₁, hm, hgA, hgB⟩
            · exact Or.inl ⟨c₀, k₀, h0A, h0B⟩
            · exact Or.inr ⟨s₁, m, by omega, hm, hgA, hgB⟩

    obtain ⟨hEmb_2k, hIso_2k, _⟩ := hSeq_ind (2 * k) le_rfl
    rw [hF2k_eq δ] at hEmb_2k hIso_2k
    exact ⟨hEmb_2k, hIso_2k⟩

  
  
  
  have hOrbTransfer : ∀ (strand chFn : Fin k → List R3) (bg : List (List R3))
      (inOf : Fin k → Fin k) (orbs₁ orbs₂ : List (List (Fin k))),
      (∀ j : Fin k, 3 ≤ (strand j).length) →
      Function.Bijective inOf →
      (∀ L ∈ orbs₁, 1 ≤ L.length ∧ L.Nodup ∧
        ∀ idx < L.length, inOf (L.getD ((idx + 1) % L.length) j0) = C.nextIn (L.getD idx j0)) →
      (∀ j : Fin k, ∃! c : Fin orbs₁.length, j ∈ orbs₁[c.val]'c.isLt) →
      (∀ L ∈ orbs₂, 1 ≤ L.length ∧ L.Nodup ∧
        ∀ idx < L.length, inOf (L.getD ((idx + 1) % L.length) j0) = C.nextIn (L.getD idx j0)) →
      (∀ j : Fin k, ∃! c : Fin orbs₂.length, j ∈ orbs₂[c.val]'c.isLt) →
      IsEmbeddedPolygonalLink (assembleCollarFrame j0 strand chFn bg orbs₁) →
      IsEmbeddedPolygonalLink (assembleCollarFrame j0 strand chFn bg orbs₂) := by
    intro strand chFn bg inOf orbs₁ orbs₂ _hStrandLen hBij hCyc₁ hUniq₁ hCyc₂ hUniq₂ hEmb₁
    let e_in : Fin k ≃ Fin k := Equiv.ofBijective inOf hBij
    let π : Fin k → Fin k := fun j => e_in.symm (C.nextIn j)
    have h_inOf_iff : ∀ u v : Fin k, inOf u = C.nextIn v ↔ u = π v := by
      intro u v
      change e_in u = C.nextIn v ↔ u = e_in.symm (C.nextIn v)
      exact ⟨fun h => by rw [← h, e_in.symm_apply_apply],
             fun h => by rw [h, e_in.apply_symm_apply]⟩
    let blk : Fin k → List R3 := fun j => strand j ++ chFn (π j)
    have hRange_flatMap : ∀ (L : List (Fin k)),
        (List.range L.length).flatMap (fun idx => blk (L.getD idx j0)) = L.flatMap blk := by
      intro L
      induction L with
      | nil => rfl
      | cons x xs ih =>
          rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
          have hget0 : (x :: xs).getD 0 j0 = x := rfl
          have hgets : (fun a => blk ((x :: xs).getD (Nat.succ a) j0)) =
              (fun a => blk (xs.getD a j0)) := rfl
          rw [hget0, hgets, ih, List.flatMap_cons]
    have hOrbit_eq_flatMap : ∀ (L : List (Fin k)),
        (∀ idx < L.length, inOf (L.getD ((idx + 1) % L.length) j0) = C.nextIn (L.getD idx j0)) →
        assembleCollarOrbit j0 strand chFn L = L.flatMap blk := by
      intro L hstep
      unfold assembleCollarOrbit
      rw [← hRange_flatMap L]
      apply List.flatMap_congr
      intro idx hidx
      rw [List.mem_range] at hidx
      rw [(h_inOf_iff _ _).mp (hstep idx hidx)]

    let IsPiCyc : List (Fin k) → Prop := fun L =>
      1 ≤ L.length ∧ L.Nodup ∧
      ∀ (idx : ℕ) (hidx : idx < L.length),
        L[(idx + 1) % L.length]'(Nat.mod_lt _ (by omega)) = π (L[idx]'hidx)

    have hToPiCyc : ∀ (L : List (Fin k)),
        (1 ≤ L.length ∧ L.Nodup ∧
          ∀ idx < L.length, inOf (L.getD ((idx + 1) % L.length) j0) = C.nextIn (L.getD idx j0)) →
        IsPiCyc L := by
      rintro L ⟨hlen, hnd, hstep⟩
      refine ⟨hlen, hnd, ?_⟩
      intro idx hidx
      have hmod : (idx + 1) % L.length < L.length := Nat.mod_lt _ (by omega)
      have h := (h_inOf_iff _ _).mp (hstep idx hidx)
      rwa [List.getD_eq_getElem L j0 hmod, List.getD_eq_getElem L j0 hidx] at h

    have hPiCyc_iter : ∀ (L : List (Fin k)) (hL : IsPiCyc L) (r : ℕ) (hr : r < L.length),
        L[r]'hr = (π^[r]) (L[0]'(by have := hL.1; omega)) := by
      intro L hL r
      induction r with
      | zero => intro _; rfl
      | succ r ih =>
          intro hr1
          have hmod : (r + 1) % L.length = r + 1 := Nat.mod_eq_of_lt hr1
          have hstep := hL.2.2 r (by omega)
          have hlhs : L[(r + 1) % L.length]'(Nat.mod_lt _ (by have := hL.1; omega)) = L[r + 1]'hr1 := by
            simp only [hmod]
          rw [← hlhs, hstep, ih (by omega), Function.iterate_succ_apply']

    have hPiCyc_wrap : ∀ (L : List (Fin k)) (hL : IsPiCyc L),
        (π^[L.length]) (L[0]'(by have := hL.1; omega)) = L[0]'(by have := hL.1; omega) := by
      intro L hL
      let m := L.length - 1
      have hm_succ : m + 1 = L.length := by have := hL.1; omega
      have hm_lt : m < L.length := by omega
      have hw : (π^[m + 1]) (L[0]'(by have := hL.1; omega)) = L[0]'(by have := hL.1; omega) := by
        rw [Function.iterate_succ_apply', ← hPiCyc_iter L hL m hm_lt]
        have hstep := hL.2.2 m hm_lt
        have hmod : (m + 1) % L.length = 0 := by rw [hm_succ, Nat.mod_self]
        have hlhs : L[(m + 1) % L.length]'(Nat.mod_lt _ (by have := hL.1; omega)) =
            L[0]'(by have := hL.1; omega) := by simp only [hmod]
        exact hstep.symm.trans hlhs
      rwa [hm_succ] at hw

    have hPiCyc_det : ∀ (L₁ L₂ : List (Fin k)) (h₁ : IsPiCyc L₁) (h₂ : IsPiCyc L₂),
        L₁[0]'(by have := h₁.1; omega) = L₂[0]'(by have := h₂.1; omega) → L₁ = L₂ := by
      intro L₁ L₂ h₁ h₂ h0
      have hno_lt : ∀ (U V : List (Fin k)) (hU : IsPiCyc U) (hV : IsPiCyc V),
          U[0]'(by have := hU.1; omega) = V[0]'(by have := hV.1; omega) →
          ¬ (U.length < V.length) := by
        intro U V hU hV hUV hlt
        let m := U.length
        have hm_pos : 1 ≤ m := hU.1
        have hVm : V[m]'hlt = V[0]'(by have := hV.1; omega) := by
          rw [hPiCyc_iter V hV m hlt, ← hUV, hPiCyc_wrap U hU, hUV]
        have hm0 : m = 0 := (hV.2.1.getElem_inj_iff).mp hVm
        omega
      have hlen_eq : L₁.length = L₂.length :=
        Nat.le_antisymm (Nat.le_of_not_lt (hno_lt L₂ L₁ h₂ h₁ h0.symm))
          (Nat.le_of_not_lt (hno_lt L₁ L₂ h₁ h₂ h0))
      apply List.ext_getElem hlen_eq
      intro r hr₁ hr₂
      rw [hPiCyc_iter L₁ h₁ r hr₁, hPiCyc_iter L₂ h₂ r hr₂, h0]

    have hPiCyc_rot : ∀ (A B : List (Fin k)), IsPiCyc (A ++ B) → 1 ≤ B.length → IsPiCyc (B ++ A) := by
      intro A B hAB hB_pos
      let a := A.length
      let b := B.length
      let n := a + b
      have hn_AB : (A ++ B).length = n := by simp [n, a, b]
      have hn_BA : (B ++ A).length = n := by simp [n, a, b]; omega
      have hn_pos : 1 ≤ n := by omega
      have hBA_get : ∀ (idx : ℕ) (hidx : idx < n),
          (B ++ A)[idx]'(hn_BA ▸ hidx) =
            (A ++ B)[(idx + a) % n]'(hn_AB ▸ Nat.mod_lt _ (by omega)) := by
        intro idx hidx
        by_cases hlt : idx < b
        · have hmod : (idx + a) % n = idx + a := Nat.mod_eq_of_lt (by omega)
          have hL : (B ++ A)[idx]'(hn_BA ▸ hidx) = B[idx]'hlt := List.getElem_append_left hlt
          have hR : (A ++ B)[(idx + a) % n]'(hn_AB ▸ Nat.mod_lt _ (by omega)) = B[idx]'hlt := by
            have h1 : ∀ h_i : (idx + a) % n < (A ++ B).length,
                (A ++ B)[(idx + a) % n]'h_i = (A ++ B)[idx + a]'(by rw [hn_AB]; omega) := by
              intro _; simp only [hmod]
            rw [h1, List.getElem_append_right (by simp [a])]
            have hsub : idx + a - A.length = idx := by simp [a]
            simp only [hsub]
          exact hL.trans hR.symm
        · have hsum : idx + a = n + (idx - b) := by omega
          have hmod : (idx + a) % n = idx - b := by
            rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          have hL : (B ++ A)[idx]'(hn_BA ▸ hidx) = A[idx - b]'(by omega) := by
            rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
          have hR : (A ++ B)[(idx + a) % n]'(hn_AB ▸ Nat.mod_lt _ (by omega)) = A[idx - b]'(by dsimp [n, a, b] at hidx hlt; omega) := by
            have hltA : idx - b < A.length := by dsimp [n, a, b] at hidx hlt; omega
            have h1 : ∀ h_i : (idx + a) % n < (A ++ B).length,
                (A ++ B)[(idx + a) % n]'h_i = (A ++ B)[idx - b]'(by rw [hn_AB]; omega) := by
              intro _; simp only [hmod]
            rw [h1, List.getElem_append_left hltA]
          exact hL.trans hR.symm
      refine ⟨by rw [hn_BA]; exact hn_pos, List.nodup_append_comm.mp hAB.2.1, ?_⟩
      intro idx hidx_BA
      have hidx : idx < n := hn_BA ▸ hidx_BA
      have h1_lt : (idx + 1) % n < n := Nat.mod_lt _ (by omega)
      have hlhs : (B ++ A)[(idx + 1) % (B ++ A).length]'(Nat.mod_lt _ (by omega)) =
          (B ++ A)[(idx + 1) % n]'(hn_BA ▸ h1_lt) := by simp only [hn_BA]
      rw [hlhs, hBA_get ((idx + 1) % n) h1_lt, hBA_get idx hidx]
      have hmod_eq : ((idx + 1) % n + a) % n = ((idx + a) % n + 1) % n := by
        rw [Nat.mod_add_mod, Nat.mod_add_mod]
        congr 1; omega
      have hstep := hAB.2.2 ((idx + a) % n) (hn_AB ▸ Nat.mod_lt _ (by omega))
      have hrw : (A ++ B)[((idx + 1) % n + a) % n]'(hn_AB ▸ Nat.mod_lt _ (by omega)) =
          (A ++ B)[(((idx + a) % n) + 1) % (A ++ B).length]'(Nat.mod_lt _ (by omega)) := by
        simp only [hn_AB, hmod_eq]
      rw [hrw, hstep]

    let head₁ : Fin orbs₁.length → Fin k := fun c₁ =>
      (orbs₁[c₁.val]'c₁.isLt)[0]'(by have := (hCyc₁ _ (List.getElem_mem c₁.isLt)).1; omega)
    let head₂ : Fin orbs₂.length → Fin k := fun c₂ =>
      (orbs₂[c₂.val]'c₂.isLt)[0]'(by have := (hCyc₂ _ (List.getElem_mem c₂.isLt)).1; omega)
    let α_c : Fin orbs₂.length → Fin orbs₁.length := fun c₂ =>
      Classical.choose (hUniq₁ (head₂ c₂))
    let β_c : Fin orbs₁.length → Fin orbs₂.length := fun c₁ =>
      Classical.choose (hUniq₂ (head₁ c₁))

    have hAlign₂ : ∀ c₂ : Fin orbs₂.length,
        ∃ A B : List (Fin k),
          orbs₁[(α_c c₂).val]'(α_c c₂).isLt = A ++ B ∧
          orbs₂[c₂.val]'c₂.isLt = B ++ A ∧
          head₁ (α_c c₂) ∈ orbs₂[c₂.val]'c₂.isLt := by
      intro c₂
      have hmem : head₂ c₂ ∈ orbs₁[(α_c c₂).val]'(α_c c₂).isLt :=
        (Classical.choose_spec (hUniq₁ (head₂ c₂))).1
      obtain ⟨A, B', hAB⟩ := List.mem_iff_append.mp hmem
      let B := head₂ c₂ :: B'
      have hAB' : orbs₁[(α_c c₂).val]'(α_c c₂).isLt = A ++ B := hAB
      have hPi₁ : IsPiCyc (A ++ B) :=
        hAB' ▸ hToPiCyc _ (hCyc₁ _ (List.getElem_mem (α_c c₂).isLt))
      have hPi_rot : IsPiCyc (B ++ A) := hPiCyc_rot A B hPi₁ (by simp [B])
      have hPi₂ : IsPiCyc (orbs₂[c₂.val]'c₂.isLt) :=
        hToPiCyc _ (hCyc₂ _ (List.getElem_mem c₂.isLt))
      have hL₂_eq : orbs₂[c₂.val]'c₂.isLt = B ++ A :=
        hPiCyc_det _ _ hPi₂ hPi_rot rfl
      have hh₁_mem : head₁ (α_c c₂) ∈ orbs₂[c₂.val]'c₂.isLt := by
        have hm1 : head₁ (α_c c₂) ∈ A ++ B := by
          rw [← hAB']; exact List.getElem_mem _
        rw [hL₂_eq]
        rcases List.mem_append.mp hm1 with hA | hB
        · exact List.mem_append_right B hA
        · exact List.mem_append_left A hB
      exact ⟨A, B, hAB', hL₂_eq, hh₁_mem⟩

    have hAlign₁ : ∀ c₁ : Fin orbs₁.length,
        head₂ (β_c c₁) ∈ orbs₁[c₁.val]'c₁.isLt := by
      intro c₁
      have hmem : head₁ c₁ ∈ orbs₂[(β_c c₁).val]'(β_c c₁).isLt :=
        (Classical.choose_spec (hUniq₂ (head₁ c₁))).1
      obtain ⟨A, B', hAB⟩ := List.mem_iff_append.mp hmem
      let B := head₁ c₁ :: B'
      have hAB' : orbs₂[(β_c c₁).val]'(β_c c₁).isLt = A ++ B := hAB
      have hPi₂ : IsPiCyc (A ++ B) :=
        hAB' ▸ hToPiCyc _ (hCyc₂ _ (List.getElem_mem (β_c c₁).isLt))
      have hPi_rot : IsPiCyc (B ++ A) := hPiCyc_rot A B hPi₂ (by simp [B])
      have hPi₁ : IsPiCyc (orbs₁[c₁.val]'c₁.isLt) :=
        hToPiCyc _ (hCyc₁ _ (List.getElem_mem c₁.isLt))
      have hL₁_eq : orbs₁[c₁.val]'c₁.isLt = B ++ A :=
        hPiCyc_det _ _ hPi₁ hPi_rot rfl
      have hm2 : head₂ (β_c c₁) ∈ A ++ B := by
        rw [← hAB']; exact List.getElem_mem _
      rw [hL₁_eq]
      rcases List.mem_append.mp hm2 with hA | hB
      · exact List.mem_append_right B hA
      · exact List.mem_append_left A hB

    have hβα : ∀ c₂ : Fin orbs₂.length, β_c (α_c c₂) = c₂ := by
      intro c₂
      obtain ⟨_, _, _, _, hh₁⟩ := hAlign₂ c₂
      exact ((Classical.choose_spec (hUniq₂ (head₁ (α_c c₂)))).2 c₂ hh₁).symm

    have hαβ : ∀ c₁ : Fin orbs₁.length, α_c (β_c c₁) = c₁ := by
      intro c₁
      have hh₂ := hAlign₁ c₁
      exact ((Classical.choose_spec (hUniq₁ (head₂ (β_c c₁)))).2 c₁ hh₂).symm

    have hOrbs_len : orbs₂.length = orbs₁.length := by
      have hcard := Fintype.card_congr ⟨α_c, β_c, hβα, hαβ⟩
      simpa only [Fintype.card_fin] using hcard

    let F₁ := assembleCollarFrame j0 strand chFn bg orbs₁
    let F₂ := assembleCollarFrame j0 strand chFn bg orbs₂
    have hF₁_len : F₁.length = orbs₁.length + bg.length := by simp [F₁, assembleCollarFrame]
    have hF₂_len : F₂.length = orbs₂.length + bg.length := by simp [F₂, assembleCollarFrame]
    have hF_len_eq : F₂.length = F₁.length := by rw [hF₂_len, hF₁_len, hOrbs_len]

    let γ_idx : Fin F₂.length → Fin F₁.length := fun i =>
      if hi : i.val < orbs₂.length then
        ⟨(α_c ⟨i.val, hi⟩).val, by rw [hF₁_len]; have := (α_c ⟨i.val, hi⟩).isLt; omega⟩
      else
        ⟨i.val, hF_len_eq ▸ i.isLt⟩

    have hγ_inj : Function.Injective γ_idx := by
      intro i₁ i₂ heq
      have hval : (γ_idx i₁).val = (γ_idx i₂).val := congrArg Fin.val heq
      dsimp [γ_idx] at hval
      split_ifs at hval with h₁ h₂ h₂
      · have hα_eq : α_c ⟨i₁.val, h₁⟩ = α_c ⟨i₂.val, h₂⟩ := Fin.ext hval
        have hfin_eq : (⟨i₁.val, h₁⟩ : Fin orbs₂.length) = ⟨i₂.val, h₂⟩ := by
          rw [← hβα ⟨i₁.val, h₁⟩, hα_eq, hβα]
        have hv := congrArg Fin.val hfin_eq
        exact Fin.ext hv
      · exfalso
        have hval' : (α_c ⟨i₁.val, h₁⟩).val = i₂.val := hval
        have hlt := (α_c ⟨i₁.val, h₁⟩).isLt
        omega
      · exfalso
        have hval' : i₁.val = (α_c ⟨i₂.val, h₂⟩).val := hval
        have hlt := (α_c ⟨i₂.val, h₂⟩).isLt
        omega
      · exact Fin.ext hval

    have hComp_rot : ∀ i : Fin F₂.length,
        ∃ U V : List R3,
          F₁[(γ_idx i).val]'(γ_idx i).isLt = U ++ V ∧
          F₂[i.val]'i.isLt = V ++ U := by
      intro i
      by_cases hi : i.val < orbs₂.length
      · have hγ_eq : (γ_idx i).val = (α_c ⟨i.val, hi⟩).val := by dsimp [γ_idx]; rw [dif_pos hi]
        obtain ⟨A, B, hAB₁, hBA₂, _⟩ := hAlign₂ ⟨i.val, hi⟩
        let c₁ := α_c ⟨i.val, hi⟩
        have hF₁_get : F₁[(γ_idx i).val]'(γ_idx i).isLt = (A ++ B).flatMap blk := by
          have ha : F₁[(γ_idx i).val]'(γ_idx i).isLt =
              F₁[c₁.val]'(by rw [hF₁_len]; have := c₁.isLt; omega) := by
            simp only [hγ_eq]; rfl
          rw [ha, hFrame_get_orb _ _ _ _ c₁.val c₁.isLt,
              hOrbit_eq_flatMap _ (hCyc₁ _ (List.getElem_mem c₁.isLt)).2.2, hAB₁]
        have hF₂_get : F₂[i.val]'i.isLt = (B ++ A).flatMap blk := by
          rw [hFrame_get_orb _ _ _ _ i.val hi,
              hOrbit_eq_flatMap _ (hCyc₂ _ (List.getElem_mem hi)).2.2, hBA₂]
        rw [List.flatMap_append] at hF₁_get hF₂_get
        exact ⟨A.flatMap blk, B.flatMap blk, hF₁_get, hF₂_get⟩
      · have hγ_eq : (γ_idx i).val = i.val := by dsimp [γ_idx]; rw [dif_neg hi]
        have hge₂ : orbs₂.length ≤ i.val := Nat.le_of_not_lt hi
        have hge₁ : orbs₁.length ≤ i.val := hOrbs_len ▸ hge₂
        have h_eq_bg : F₁[(γ_idx i).val]'(γ_idx i).isLt = F₂[i.val]'i.isLt := by
          have ha : F₁[(γ_idx i).val]'(γ_idx i).isLt = F₁[i.val]'(hF_len_eq ▸ i.isLt) := by
            simp only [hγ_eq]
          rw [ha, hFrame_get_bg _ _ _ _ i.val hge₁, hFrame_get_bg _ _ _ _ i.val hge₂]
          simp only [hOrbs_len]
        exact ⟨[], F₂[i.val]'i.isLt, by simpa using h_eq_bg, by simp⟩

    refine ⟨by rw [hF_len_eq]; exact hEmb₁.1, ?_, ?_⟩
    · intro P hP
      rw [List.mem_iff_getElem] at hP
      rcases hP with ⟨idx, hidx, rfl⟩
      obtain ⟨U, V, hUV₁, hVU₂⟩ := hComp_rot ⟨idx, hidx⟩
      have hSimp₁ : IsSimplePoly (U ++ V) := by
        rw [← hUV₁]; exact hEmb₁.2.1 _ (List.getElem_mem _)
      rw [hVU₂]
      exact (hRot_block U V hSimp₁).1
    · intro i₁ i₂ hij
      obtain ⟨U₁, V₁, hUV₁, hVU₁⟩ := hComp_rot i₁
      obtain ⟨U₂, V₂, hUV₂, hVU₂⟩ := hComp_rot i₂
      have hSimp₁ : IsSimplePoly (U₁ ++ V₁) := by
        rw [← hUV₁]; exact hEmb₁.2.1 _ (List.getElem_mem _)
      have hSimp₂ : IsSimplePoly (U₂ ++ V₂) := by
        rw [← hUV₂]; exact hEmb₁.2.1 _ (List.getElem_mem _)
      have hImg₁ : plPolyImage (F₂[i₁.val]'i₁.isLt) = plPolyImage (F₁[(γ_idx i₁).val]'(γ_idx i₁).isLt) := by
        rw [hVU₁, hUV₁, (hRot_block U₁ V₁ hSimp₁).2]
      have hImg₂ : plPolyImage (F₂[i₂.val]'i₂.isLt) = plPolyImage (F₁[(γ_idx i₂).val]'(γ_idx i₂).isLt) := by
        rw [hVU₂, hUV₂, (hRot_block U₂ V₂ hSimp₂).2]
      rw [hImg₁, hImg₂]
      exact hEmb₁.2.2 (γ_idx i₁) (γ_idx i₂) (fun h => hij (hγ_inj h))

  
  
  
  obtain ⟨orb_mid, hMid_nd, hMid_uniq, hMid_k3, hEmbMid0⟩ := hMidEx

  have hLowChLen : ∀ j : Fin k, 1 ≤ ((C.lowRuns j).map S_pt).length := by
    intro j; rw [List.length_map]; exact (hRuns j).1
  have hHighChLen : ∀ j : Fin k, 1 ≤ (((C.highRuns j).reverse).map S_pt).length := by
    intro j; rw [List.length_map, List.length_reverse]; exact (hRuns j).2.1
  have hMidChLen : ∀ j : Fin k, 1 ≤ (chMid j).length := by
    intro j; dsimp [chMid]; split_ifs
    · simp
    · exact hHighChLen ⟨0, hk_pos⟩
    · exact hLowChLen ⟨2 % k, Nat.mod_lt _ hk_pos⟩

  obtain ⟨δ_low, hδ_low_in, hLowCurl⟩ :=
    hSimulCurl orb_m (fun j => (C.lowRuns j).map S_pt) hLowChLen
      (fun L hL => ⟨(hOrb_m_cyc L hL).1, (hOrb_m_cyc L hL).2.1⟩) hOrb_m_uniq hEmbLow0

  obtain ⟨δ_high, hδ_high_in, hHighCurl⟩ :=
    hSimulCurl orb_p_hi (fun j_hi => ((C.highRuns j_hi).reverse).map S_pt) hHighChLen
      (fun L hL => ⟨(hOrb_p_hi_cyc L hL).1, (hOrb_p_hi_cyc L hL).2.1⟩) hOrb_p_hi_uniq hEmbHigh0

  have hMidCurlEx : ∃ δ_mid ∈ Set.Ioo (0 : ℝ) (1 / 8),
      ∀ δ ∈ Set.Ioo (0 : ℝ) δ_mid,
        k = 3 → IsEmbeddedPolygonalLink (assembleCollarFrame j0 (preStrand δ) chMid bgBase orb_mid) := by
    by_cases hk3 : k = 3
    · obtain ⟨δ_mid, hδ_mid_in, hMidCurl⟩ :=
        hSimulCurl orb_mid chMid hMidChLen hMid_nd hMid_uniq (hEmbMid0 hk3)
      exact ⟨δ_mid, hδ_mid_in, fun δ hδ _ => (hMidCurl δ hδ).1⟩
    · exact ⟨1 / 16, ⟨by norm_num, by norm_num⟩, fun _ _ hk3' => False.elim (hk3 hk3')⟩
  obtain ⟨δ_mid, hδ_mid_in, hMidCurl⟩ := hMidCurlEx

  let δ_curl_max : ℝ := min δ_low (min δ_high δ_mid)
  have hδ_max_pos : 0 < δ_curl_max :=
    lt_min hδ_low_in.1 (lt_min hδ_high_in.1 hδ_mid_in.1)
  have hδ_max_lt : δ_curl_max < 1 / 8 :=
    lt_of_le_of_lt (min_le_left _ _) hδ_low_in.2

  refine ⟨⟨δ_curl_max, orb_mid, ⟨hδ_max_pos, hδ_max_lt⟩, hMid_k3, ?_⟩, hOrbTransfer⟩
  intro δ_curl ⟨hδ_pos, hδ_lt⟩
  have hδ_in_low : δ_curl ∈ Set.Ioo (0 : ℝ) δ_low :=
    ⟨hδ_pos, lt_of_lt_of_le hδ_lt (min_le_left _ _)⟩
  have hδ_in_high : δ_curl ∈ Set.Ioo (0 : ℝ) δ_high :=
    ⟨hδ_pos, lt_of_lt_of_le hδ_lt (le_trans (min_le_right _ _) (min_le_left _ _))⟩
  have hδ_in_mid : δ_curl ∈ Set.Ioo (0 : ℝ) δ_mid :=
    ⟨hδ_pos, lt_of_lt_of_le hδ_lt (le_trans (min_le_right _ _) (min_le_right _ _))⟩
  exact ⟨hLowCurl δ_curl hδ_in_low, hHighCurl δ_curl hδ_in_high, hMidCurl δ_curl hδ_in_mid⟩


theorem curl_gadget_static_zones (R : ℕ) (X : ℕ → R3 × ℝ) (v₀ k : ℕ)
    (C : StarCollarData R X v₀ k)
    (hValidC : ValidStarCollarData R X v₀ k C)
    (hCurl : LegCurlGadgetSpec)
    (d_sep δ_curl : ℝ)
    (hStarGP : StarInnerAndRayGeometry R X v₀ k C d_sep)
    (hδ_in : δ_curl ∈ Set.Ioo (0 : ℝ) (1 / 8))
    (hδ_small :
      let VStar := (X v₀).1
      let Q_star := fun s : Fin (2 * k) => plLevelPt X (X v₀).2 (C.bdyEdges s)
      let W_pt := fun s : Fin (2 * k) => (1 - C.ρ_out) • VStar + C.ρ_out • Q_star s
      let Z_pt := fun s : Fin (2 * k) => (1 - C.ρ_in) • VStar + C.ρ_in • Q_star s
      ∀ s : Fin (2 * k),
        3 * δ_curl * dist (projXY (W_pt s)) (projXY (Z_pt s)) <
          min ((C.ρ_out * C.r_ext) / 5) (min (C.r_ext / 8) (d_sep / 3))) :
    CurlGadgetStaticZones R X v₀ k C d_sep δ_curl :=
by
  
  have projXY_add : ∀ P Q : R3, projXY (P + Q) = projXY P + projXY Q := by
    intro P Q; ext <;> simp [projXY]
  have projXY_sub : ∀ P Q : R3, projXY (P - Q) = projXY P - projXY Q := by
    intro P Q; ext <;> simp [projXY]
  have projXY_smul : ∀ (c : ℝ) (P : R3), projXY (c • P) = c • projXY P := by
    intro c P; ext <;> simp [projXY]
  have projXY_mkR3 : ∀ x y z : ℝ, projXY (BraidClosure.mkR3 x y z) = (x, y) := by
    intro x y z; ext <;> simp [projXY, BraidClosure.mkR3]
  have projXY_interp_sub : ∀ (ρ : ℝ) (V P : R3),
      projXY ((1 - ρ) • V + ρ • P) - projXY V = ρ • (projXY P - projXY V) := by
    intro ρ V P
    rw [projXY_add, projXY_smul, projXY_smul]
    ext <;> simp <;> ring
  have polarRadius_nonneg : ∀ z : ℝ × ℝ, 0 ≤ polarRadius z :=
    fun _ => Real.sqrt_nonneg _
  have polarRadius_sq : ∀ z : ℝ × ℝ, (polarRadius z) ^ 2 = z.1 ^ 2 + z.2 ^ 2 :=
    fun z => Real.sq_sqrt (by positivity)
  have polarRadius_smul_of_nonneg : ∀ {ρ : ℝ} (_hρ : 0 ≤ ρ) (z : ℝ × ℝ),
      polarRadius (ρ • z) = ρ * polarRadius z := by
    intro ρ hρ z
    unfold polarRadius
    have heq : (ρ • z).1 ^ 2 + (ρ • z).2 ^ 2 = ρ ^ 2 * (z.1 ^ 2 + z.2 ^ 2) := by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [heq, Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq hρ]
  have polarRadius_add_le : ∀ u v : ℝ × ℝ,
      polarRadius (u + v) ≤ polarRadius u + polarRadius v := by
    intro u v
    have hu0 : 0 ≤ polarRadius u := polarRadius_nonneg u
    have hv0 : 0 ≤ polarRadius v := polarRadius_nonneg v
    rw [polarRadius, Real.sqrt_le_iff]
    refine ⟨add_nonneg hu0 hv0, ?_⟩
    have husq : (polarRadius u) ^ 2 = u.1 ^ 2 + u.2 ^ 2 := polarRadius_sq u
    have hvsq : (polarRadius v) ^ 2 = v.1 ^ 2 + v.2 ^ 2 := polarRadius_sq v
    have hcs_sq : (u.1 * v.1 + u.2 * v.2) ^ 2 ≤ (polarRadius u * polarRadius v) ^ 2 := by
      have hdiff : 0 ≤ (u.1 * v.2 - u.2 * v.1) ^ 2 := sq_nonneg _
      have hprod : (polarRadius u * polarRadius v) ^ 2 =
          (u.1 ^ 2 + u.2 ^ 2) * (v.1 ^ 2 + v.2 ^ 2) := by
        rw [mul_pow, husq, hvsq]
      nlinarith
    have hprod0 : 0 ≤ polarRadius u * polarRadius v := mul_nonneg hu0 hv0
    have hcs : u.1 * v.1 + u.2 * v.2 ≤ polarRadius u * polarRadius v := by
      by_contra hlt
      have hgt : polarRadius u * polarRadius v < u.1 * v.1 + u.2 * v.2 := lt_of_not_ge hlt
      nlinarith
    simp only [Prod.fst_add, Prod.snd_add]
    nlinarith
  have sq_sum_le_two_mul_dist_sq : ∀ a b : ℝ × ℝ,
      (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2 ≤ 2 * (dist a b) ^ 2 := by
    intro a b
    have hd : dist a b = max |a.1 - b.1| |a.2 - b.2| := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have h1 : |a.1 - b.1| ≤ dist a b := by rw [hd]; exact le_max_left _ _
    have h2 : |a.2 - b.2| ≤ dist a b := by rw [hd]; exact le_max_right _ _
    have h10 : 0 ≤ |a.1 - b.1| := abs_nonneg _
    have h20 : 0 ≤ |a.2 - b.2| := abs_nonneg _
    have hs1 : (a.1 - b.1) ^ 2 ≤ (dist a b) ^ 2 := by
      rw [← sq_abs (a.1 - b.1)]; nlinarith
    have hs2 : (a.2 - b.2) ^ 2 ≤ (dist a b) ^ 2 := by
      rw [← sq_abs (a.2 - b.2)]; nlinarith
    linarith
  have polarRadius_le_two_mul_dist : ∀ a b : ℝ × ℝ,
      polarRadius (a - b) ≤ 2 * dist a b := by
    intro a b
    have hd0 : 0 ≤ dist a b := dist_nonneg
    rw [polarRadius, Real.sqrt_le_iff]
    refine ⟨by linarith, ?_⟩
    have hsq := sq_sum_le_two_mul_dist_sq a b
    simp only [Prod.fst_sub, Prod.snd_sub]
    nlinarith [sq_nonneg (dist a b)]
  have dist_gt_seven_fifths_of_two_mul_le : ∀ (x p : ℝ × ℝ) (r : ℝ),
      0 < r → 2 * r ≤ polarRadius (x - p) → (7 / 5) * r < dist x p := by
    intro x p r hr hpr
    have hsq1 : (2 * r) ^ 2 ≤ (polarRadius (x - p)) ^ 2 := by
      nlinarith [polarRadius_nonneg (x - p)]
    rw [polarRadius_sq] at hsq1
    simp only [Prod.fst_sub, Prod.snd_sub] at hsq1
    have hsq2 := sq_sum_le_two_mul_dist_sq x p
    have hsq3 : ((7 / 5) * r) ^ 2 < (dist x p) ^ 2 := by
      nlinarith [sq_pos_of_pos hr]
    have hd0 : 0 ≤ dist x p := dist_nonneg
    by_contra hle
    have hge : dist x p ≤ (7 / 5) * r := le_of_not_gt hle
    nlinarith
  have dist_combo_le : ∀ (A B A₀ B₀ : ℝ × ℝ) (a b : ℝ),
      0 ≤ a → 0 ≤ b →
      dist (a • A + b • B) (a • A₀ + b • B₀) ≤ a * dist A A₀ + b * dist B B₀ := by
    intro A B A₀ B₀ a b ha hb
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
    have hsub : (a • A + b • B) - (a • A₀ + b • B₀) = a • (A - A₀) + b • (B - B₀) := by
      ext <;> simp <;> ring
    rw [hsub]
    calc ‖a • (A - A₀) + b • (B - B₀)‖
        ≤ ‖a • (A - A₀)‖ + ‖b • (B - B₀)‖ := norm_add_le _ _
      _ = a * ‖A - A₀‖ + b * ‖B - B₀‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg ha, abs_of_nonneg hb]

  
  let VStar : R3 := (X v₀).1
  let pStar : ℝ × ℝ := projXY VStar
  let r_mid : ℝ := C.ρ_out * C.r_ext
  let Q_star : Fin (2 * k) → R3 := fun s => plLevelPt X (X v₀).2 (C.bdyEdges s)
  let W_pt : Fin (2 * k) → R3 := fun s => (1 - C.ρ_out) • VStar + C.ρ_out • Q_star s
  let Z_pt : Fin (2 * k) → R3 := fun s => (1 - C.ρ_in) • VStar + C.ρ_in • Q_star s
  let inLeg : Fin k → List R3 := fun j =>
    legCurlGadget (W_pt ⟨2 * j.val, by omega⟩) (Z_pt ⟨2 * j.val, by omega⟩) δ_curl
  let outLeg : Fin k → List R3 := fun j =>
    legCurlGadget (Z_pt ⟨2 * j.val + 1, by omega⟩) (W_pt ⟨2 * j.val + 1, by omega⟩) δ_curl
  let gadOf : Fin (2 * k) → List R3 := fun s =>
    if s.val % 2 = 0 then inLeg ⟨s.val / 2, by omega⟩ else outLeg ⟨s.val / 2, by omega⟩

  dsimp only [ValidStarCollarData] at hValidC
  rcases hValidC with ⟨hr_ext_pos, hρ_out_pos, _hρ_out_lt, hρ_in_pos, hρ_in_lt,
    _, _, _, _, _, _, _, _, _, _, _, hRadBounds, _⟩
  dsimp only [StarInnerAndRayGeometry] at hStarGP
  rcases hStarGP with ⟨hd_sep_pos, hWZ_ne, _, hRaySep, _⟩
  have hδ_pos : 0 < δ_curl := hδ_in.1
  have hδ_lt : δ_curl < 1 / 8 := hδ_in.2
  have hr_mid_pos : 0 < r_mid := mul_pos hρ_out_pos hr_ext_pos
  have hδ_rmid : ∀ s : Fin (2 * k),
      3 * δ_curl * dist (projXY (W_pt s)) (projXY (Z_pt s)) < r_mid / 5 :=
    fun s => lt_of_lt_of_le (hδ_small s) (min_le_left _ _)
  have hδ_rext : ∀ s : Fin (2 * k),
      3 * δ_curl * dist (projXY (W_pt s)) (projXY (Z_pt s)) < C.r_ext / 8 :=
    fun s => lt_of_lt_of_le (hδ_small s) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδ_dsep : ∀ s : Fin (2 * k),
      3 * δ_curl * dist (projXY (W_pt s)) (projXY (Z_pt s)) < d_sep / 3 :=
    fun s => lt_of_lt_of_le (hδ_small s) (le_trans (min_le_right _ _) (min_le_right _ _))

  let P_lo : Fin (2 * k) → R3 := fun s => if s.val % 2 = 0 then W_pt s else Z_pt s
  let P_hi : Fin (2 * k) → R3 := fun s => if s.val % 2 = 0 then Z_pt s else W_pt s
  let mid_xy : Fin (2 * k) → ℝ × ℝ := fun s =>
    (1 / 2 : ℝ) • projXY (W_pt s) + (1 / 2 : ℝ) • projXY (Z_pt s)

  have gadOf_eq : ∀ s : Fin (2 * k),
      gadOf s = legCurlGadget (P_lo s) (P_hi s) δ_curl := by
    intro s
    dsimp only [gadOf, inLeg, outLeg, P_lo, P_hi]
    by_cases he : s.val % 2 = 0
    · simp only [he, ↓reduceIte]
      have hfin : ∀ (h1 : s.val / 2 < k) (h2 : 2 * (⟨s.val / 2, h1⟩ : Fin k).val < 2 * k),
          (⟨2 * (⟨s.val / 2, h1⟩ : Fin k).val, h2⟩ : Fin (2 * k)) = s := by
        intros; apply Fin.ext; dsimp only; omega
      rw [hfin]
    · simp only [he, ↓reduceIte]
      have hfin : ∀ (h1 : s.val / 2 < k) (h2 : 2 * (⟨s.val / 2, h1⟩ : Fin k).val + 1 < 2 * k),
          (⟨2 * (⟨s.val / 2, h1⟩ : Fin k).val + 1, h2⟩ : Fin (2 * k)) = s := by
        intros; apply Fin.ext; dsimp only; omega
      rw [hfin]

  have hPhiPlo_ne : ∀ s : Fin (2 * k), projXY (P_hi s) ≠ projXY (P_lo s) := by
    intro s; dsimp only [P_lo, P_hi]
    split_ifs
    · exact (hWZ_ne s).symm
    · exact hWZ_ne s

  have hPhiPlo_dist : ∀ s : Fin (2 * k),
      dist (projXY (P_hi s)) (projXY (P_lo s)) = dist (projXY (W_pt s)) (projXY (Z_pt s)) := by
    intro s; dsimp only [P_lo, P_hi]
    split_ifs
    · exact dist_comm _ _
    · rfl

  have hPhiPlo_mid : ∀ s : Fin (2 * k),
      (1 / 2 : ℝ) • projXY (P_lo s) + (1 / 2 : ℝ) • projXY (P_hi s) = mid_xy s := by
    intro s; dsimp only [P_lo, P_hi, mid_xy]
    split_ifs
    · rfl
    · exact add_comm _ _

  have hGadSpec : ∀ s : Fin (2 * k),
      (gadOf s).length = 7 ∧
      (gadOf s).getD 0 0 = P_lo s ∧
      (gadOf s).getD 6 0 = P_hi s ∧
      projXY ((gadOf s).getD 1 0) =
        ((1 + 2 * δ_curl) / 2) • projXY (P_lo s) + ((1 - 2 * δ_curl) / 2) • projXY (P_hi s) ∧
      projXY ((gadOf s).getD 5 0) =
        ((1 - 2 * δ_curl) / 2) • projXY (P_lo s) + ((1 + 2 * δ_curl) / 2) • projXY (P_hi s) ∧
      (∀ m : ℕ, 1 ≤ m → m ≤ 5 →
        dist (projXY ((gadOf s).getD m 0)) (mid_xy s) ≤
          3 * δ_curl * dist (projXY (W_pt s)) (projXY (Z_pt s))) ∧
      (∀ m₁ < 7, ∀ m₂ < 7,
        projXY ((gadOf s).getD m₁ 0) = projXY ((gadOf s).getD m₂ 0) → m₁ = m₂) ∧
      (∀ m < 7, ∀ r < 6, ∀ α ∈ Set.Icc (0 : ℝ) 1,
        projXY ((gadOf s).getD m 0) =
          (1 - α) • projXY ((gadOf s).getD r 0) + α • projXY ((gadOf s).getD (r + 1) 0) →
        (m = r ∧ α = 0) ∨ (m = r + 1 ∧ α = 1)) ∧
      (∀ r₁ < 6, ∀ r₂ < 6, ∀ α₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ α₂ ∈ Set.Ioo (0 : ℝ) 1,
        (r₁, α₁) ≠ (r₂, α₂) →
        (1 - α₁) • projXY ((gadOf s).getD r₁ 0) + α₁ • projXY ((gadOf s).getD (r₁ + 1) 0) =
          (1 - α₂) • projXY ((gadOf s).getD r₂ 0) + α₂ • projXY ((gadOf s).getD (r₂ + 1) 0) →
        (r₁ = 1 ∧ r₂ = 4 ∧ α₁ = 2 / 3 ∧ α₂ = 1 / 3) ∨
        (r₁ = 4 ∧ r₂ = 1 ∧ α₁ = 1 / 3 ∧ α₂ = 2 / 3)) := by
    intro s
    have hC := hCurl (P_lo s) (P_hi s) δ_curl (hPhiPlo_ne s) hδ_in
    dsimp only at hC
    rw [← gadOf_eq s, hPhiPlo_mid s, hPhiPlo_dist s] at hC
    rcases hC with ⟨hLen, h0, h6, h1, h5, hBox, hInj, hVertEdge, hCross, _, _⟩
    exact ⟨hLen, h0, h6, h1, h5, fun m hm1 hm5 => (hBox m hm1 hm5).1, hInj, hVertEdge, hCross⟩

  
  have hClause1 : ∀ s : Fin (2 * k),
      (gadOf s).length = 7 ∧
      (if s.val % 2 = 0 then
         (gadOf s).getD 0 0 = W_pt s ∧ (gadOf s).getD 6 0 = Z_pt s
       else
         (gadOf s).getD 0 0 = Z_pt s ∧ (gadOf s).getD 6 0 = W_pt s) := by
    intro s
    obtain ⟨hLen, h0, h6, _⟩ := hGadSpec s
    refine ⟨hLen, ?_⟩
    dsimp only [P_lo, P_hi] at h0 h6
    split_ifs with he <;> simp only [he, ↓reduceIte] at h0 h6 <;> exact ⟨h0, h6⟩

  
  let lam : ℝ := C.ρ_in / C.ρ_out
  have hlam_pos : 0 < lam := div_pos hρ_in_pos hρ_out_pos
  have hlam_lt : lam < 1 / 4 := by
    dsimp only [lam]
    rw [div_lt_iff₀ hρ_out_pos]
    linarith
  have hW_sub : ∀ s : Fin (2 * k),
      projXY (W_pt s) - pStar = C.ρ_out • (projXY (Q_star s) - pStar) :=
    fun s => projXY_interp_sub C.ρ_out VStar (Q_star s)
  have hZ_sub : ∀ s : Fin (2 * k),
      projXY (Z_pt s) - pStar = C.ρ_in • (projXY (Q_star s) - pStar) :=
    fun s => projXY_interp_sub C.ρ_in VStar (Q_star s)
  have hZ_eq_lam_W : ∀ s : Fin (2 * k),
      projXY (Z_pt s) - pStar = lam • (projXY (W_pt s) - pStar) := by
    intro s
    rw [hZ_sub s, hW_sub s, smul_smul]
    have hmul : lam * C.ρ_out = C.ρ_in := div_mul_cancel₀ C.ρ_in (ne_of_gt hρ_out_pos)
    rw [hmul]
  have hMid_sub : ∀ s : Fin (2 * k),
      mid_xy s - pStar = ((1 + lam) / 2) • (projXY (W_pt s) - pStar) := by
    intro s
    have hZ := hZ_eq_lam_W s
    dsimp only [mid_xy]
    ext
    · have hZ1 : (projXY (Z_pt s)).1 - pStar.1 = lam * ((projXY (W_pt s)).1 - pStar.1) :=
        congrArg Prod.fst hZ
      simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      linarith
    · have hZ2 : (projXY (Z_pt s)).2 - pStar.2 = lam * ((projXY (W_pt s)).2 - pStar.2) :=
        congrArg Prod.snd hZ
      simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      linarith

  
  have hClause2 : ∀ s : Fin (2 * k),
      (∀ x ∈ segment ℝ (projXY ((gadOf s).getD (if s.val % 2 = 0 then 5 else 0) 0))
                       (projXY ((gadOf s).getD (if s.val % 2 = 0 then 6 else 1) 0)),
        x ∈ segment ℝ (projXY (W_pt s)) (projXY (Z_pt s))) ∧
      (∀ m < 6, m ≠ (if s.val % 2 = 0 then 5 else 0) →
        ∀ x ∈ segment ℝ (projXY ((gadOf s).getD m 0)) (projXY ((gadOf s).getD (m + 1) 0)),
          r_mid < dist x pStar) ∧
      (∀ m < 7, m ≠ (if s.val % 2 = 0 then 6 else 0) →
        r_mid < dist (projXY ((gadOf s).getD m 0)) pStar) := by
    intro s
    obtain ⟨_, h0, h6, h1, h5, hBox, _, _, _⟩ := hGadSpec s
    have hEZ_mem : ((1 - 2 * δ_curl) / 2) • projXY (W_pt s) +
        ((1 + 2 * δ_curl) / 2) • projXY (Z_pt s) ∈
        segment ℝ (projXY (W_pt s)) (projXY (Z_pt s)) :=
      ⟨(1 - 2 * δ_curl) / 2, (1 + 2 * δ_curl) / 2, by linarith, by linarith, by ring, rfl⟩
    have hZ_mem : projXY (Z_pt s) ∈ segment ℝ (projXY (W_pt s)) (projXY (Z_pt s)) :=
      right_mem_segment ℝ _ _
    have h2a : ∀ x ∈ segment ℝ (projXY ((gadOf s).getD (if s.val % 2 = 0 then 5 else 0) 0))
                               (projXY ((gadOf s).getD (if s.val % 2 = 0 then 6 else 1) 0)),
        x ∈ segment ℝ (projXY (W_pt s)) (projXY (Z_pt s)) := by
      by_cases he : s.val % 2 = 0
      · simp only [he, ↓reduceIte]
        have hp5 : projXY ((gadOf s).getD 5 0) =
            ((1 - 2 * δ_curl) / 2) • projXY (W_pt s) +
            ((1 + 2 * δ_curl) / 2) • projXY (Z_pt s) := by
          simpa [P_lo, P_hi, he] using h5
        have hp6 : projXY ((gadOf s).getD 6 0) = projXY (Z_pt s) := by
          simpa [P_hi, he] using congrArg projXY h6
        rw [hp5, hp6]
        exact (convex_segment _ _).segment_subset hEZ_mem hZ_mem
      · simp only [he, ↓reduceIte]
        have hp0 : projXY ((gadOf s).getD 0 0) = projXY (Z_pt s) := by
          simpa [P_lo, he] using congrArg projXY h0
        have hp1 : projXY ((gadOf s).getD 1 0) =
            ((1 - 2 * δ_curl) / 2) • projXY (W_pt s) +
            ((1 + 2 * δ_curl) / 2) • projXY (Z_pt s) := by
          have h1' : projXY ((gadOf s).getD 1 0) =
              ((1 + 2 * δ_curl) / 2) • projXY (Z_pt s) +
              ((1 - 2 * δ_curl) / 2) • projXY (W_pt s) := by
            simpa [P_lo, P_hi, he] using h1
          rw [h1', add_comm]
        rw [hp0, hp1]
        exact (convex_segment _ _).segment_subset hZ_mem hEZ_mem
    have h2b : ∀ m < 6, m ≠ (if s.val % 2 = 0 then 5 else 0) →
        ∀ x ∈ segment ℝ (projXY ((gadOf s).getD m 0)) (projXY ((gadOf s).getD (m + 1) 0)),
          r_mid < dist x pStar := by
      intro m hm hne x hx
      let E_W : ℝ × ℝ :=
        ((1 + 2 * δ_curl) / 2) • projXY (W_pt s) + ((1 - 2 * δ_curl) / 2) • projXY (Z_pt s)
      have hEdgeW : ∀ y ∈ segment ℝ (projXY (W_pt s)) E_W, r_mid < dist y pStar := by
        intro y hy
        rcases hy with ⟨a, b, ha, hb, hab, rfl⟩
        let κ : ℝ := a + b * ((1 + 2 * δ_curl) / 2 + ((1 - 2 * δ_curl) / 2) * lam)
        have hκ_ge : 1 / 2 ≤ κ := by
          have hc_gt : 1 / 2 < (1 + 2 * δ_curl) / 2 + ((1 - 2 * δ_curl) / 2) * lam := by
            nlinarith
          dsimp only [κ]
          nlinarith
        have hκ_nonneg : 0 ≤ κ := by linarith
        have hy_sub : (a • projXY (W_pt s) + b • E_W) - pStar =
            κ • (projXY (W_pt s) - pStar) := by
          have hZ := hZ_eq_lam_W s
          have hZ1 : (projXY (Z_pt s)).1 - pStar.1 = lam * ((projXY (W_pt s)).1 - pStar.1) :=
            congrArg Prod.fst hZ
          have hZ2 : (projXY (Z_pt s)).2 - pStar.2 = lam * ((projXY (W_pt s)).2 - pStar.2) :=
            congrArg Prod.snd hZ
          dsimp only [E_W, κ]
          ext
          · simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
            calc a * (projXY (W_pt s)).1 +
                  b * ((1 + 2 * δ_curl) / 2 * (projXY (W_pt s)).1 +
                       (1 - 2 * δ_curl) / 2 * (projXY (Z_pt s)).1) - pStar.1
                = a * ((projXY (W_pt s)).1 - pStar.1) +
                  b * ((1 + 2 * δ_curl) / 2 * ((projXY (W_pt s)).1 - pStar.1) +
                       (1 - 2 * δ_curl) / 2 * ((projXY (Z_pt s)).1 - pStar.1)) +
                  (a + b - 1) * pStar.1 := by ring
              _ = (a + b * ((1 + 2 * δ_curl) / 2 + (1 - 2 * δ_curl) / 2 * lam)) *
                    ((projXY (W_pt s)).1 - pStar.1) := by
                  rw [hZ1, hab]; ring
          · simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
            calc a * (projXY (W_pt s)).2 +
                  b * ((1 + 2 * δ_curl) / 2 * (projXY (W_pt s)).2 +
                       (1 - 2 * δ_curl) / 2 * (projXY (Z_pt s)).2) - pStar.2
                = a * ((projXY (W_pt s)).2 - pStar.2) +
                  b * ((1 + 2 * δ_curl) / 2 * ((projXY (W_pt s)).2 - pStar.2) +
                       (1 - 2 * δ_curl) / 2 * ((projXY (Z_pt s)).2 - pStar.2)) +
                  (a + b - 1) * pStar.2 := by ring
              _ = (a + b * ((1 + 2 * δ_curl) / 2 + (1 - 2 * δ_curl) / 2 * lam)) *
                    ((projXY (W_pt s)).2 - pStar.2) := by
                  rw [hZ2, hab]; ring
        have hpr : 2 * r_mid ≤ polarRadius ((a • projXY (W_pt s) + b • E_W) - pStar) := by
          rw [hy_sub, polarRadius_smul_of_nonneg hκ_nonneg]
          have hw_rad := (hRadBounds s).2.1
          nlinarith
        have hgt := dist_gt_seven_fifths_of_two_mul_le _ pStar r_mid hr_mid_pos hpr
        linarith
      by_cases hmid : 1 ≤ m ∧ m ≤ 4
      · 
        have hmid_pr : 2 * r_mid ≤ polarRadius (mid_xy s - pStar) := by
          rw [hMid_sub s, polarRadius_smul_of_nonneg (by linarith)]
          have hw_rad := (hRadBounds s).2.1
          nlinarith
        have hmid_dist : (7 / 5) * r_mid < dist (mid_xy s) pStar :=
          dist_gt_seven_fifths_of_two_mul_le (mid_xy s) pStar r_mid hr_mid_pos hmid_pr
        let R_tube := 3 * δ_curl * dist (projXY (W_pt s)) (projXY (Z_pt s))
        have hA_ball : projXY ((gadOf s).getD m 0) ∈ Metric.closedBall (mid_xy s) R_tube := by
          rw [Metric.mem_closedBall]
          exact hBox m hmid.1 (by omega)
        have hB_ball : projXY ((gadOf s).getD (m + 1) 0) ∈ Metric.closedBall (mid_xy s) R_tube := by
          rw [Metric.mem_closedBall]
          exact hBox (m + 1) (by omega) (by omega)
        have hx_ball : x ∈ Metric.closedBall (mid_xy s) R_tube :=
          (convex_closedBall (mid_xy s) R_tube).segment_subset hA_ball hB_ball hx
        rw [Metric.mem_closedBall] at hx_ball
        have hx_lt : dist x (mid_xy s) < r_mid / 5 := lt_of_le_of_lt hx_ball (hδ_rmid s)
        have htri : dist (mid_xy s) pStar ≤ dist x (mid_xy s) + dist x pStar := by
          rw [dist_comm x (mid_xy s)]
          exact dist_triangle (mid_xy s) x pStar
        linarith
      · 
        by_cases he : s.val % 2 = 0
        · simp only [he, ↓reduceIte] at hne
          have hm0 : m = 0 := by omega
          subst hm0
          have hp0 : projXY ((gadOf s).getD 0 0) = projXY (W_pt s) := by
            simpa [P_lo, he] using congrArg projXY h0
          have hp1 : projXY ((gadOf s).getD 1 0) = E_W := by
            simpa [P_lo, P_hi, he, E_W] using h1
          rw [hp0, hp1] at hx
          exact hEdgeW x hx
        · simp only [he, ↓reduceIte] at hne
          have hm5 : m = 5 := by omega
          subst hm5
          have hp5 : projXY ((gadOf s).getD 5 0) = E_W := by
            have h5' : projXY ((gadOf s).getD 5 0) =
                ((1 - 2 * δ_curl) / 2) • projXY (Z_pt s) +
                ((1 + 2 * δ_curl) / 2) • projXY (W_pt s) := by
              simpa [P_lo, P_hi, he] using h5
            rw [h5', add_comm]
          have hp6 : projXY ((gadOf s).getD 6 0) = projXY (W_pt s) := by
            simpa [P_hi, he] using congrArg projXY h6
          rw [hp5, hp6, segment_symm ℝ E_W (projXY (W_pt s))] at hx
          exact hEdgeW x hx
    have h2c : ∀ m < 7, m ≠ (if s.val % 2 = 0 then 6 else 0) →
        r_mid < dist (projXY ((gadOf s).getD m 0)) pStar := by
      intro m hm hne
      by_cases he : s.val % 2 = 0
      · simp only [he, ↓reduceIte] at hne
        by_cases hm5 : m < 5
        · exact h2b m (by omega) (by simp [he]; omega) _ (left_mem_segment ℝ _ _)
        · have hmeq : m = 5 := by omega
          subst hmeq
          exact h2b 4 (by omega) (by simp [he]) _ (right_mem_segment ℝ _ _)
      · simp only [he, ↓reduceIte] at hne
        by_cases hm1 : m = 1
        · subst hm1
          exact h2b 1 (by omega) (by simp [he]) _ (left_mem_segment ℝ _ _)
        · have hsub : (m - 1) + 1 = m := by omega
          have hmem : projXY ((gadOf s).getD m 0) ∈
              segment ℝ (projXY ((gadOf s).getD (m - 1) 0))
                        (projXY ((gadOf s).getD ((m - 1) + 1) 0)) := by
            rw [hsub]
            exact right_mem_segment ℝ _ _
          exact h2b (m - 1) (by omega) (by simp [he]; omega) _ hmem
    exact ⟨h2a, h2b, h2c⟩

  
  have hClause3 : ∀ (s : Fin (2 * k)) (m : ℕ), m < 6 →
      ∀ x ∈ segment ℝ (projXY ((gadOf s).getD m 0)) (projXY ((gadOf s).getD (m + 1) 0)),
        polarRadius (x - pStar) ≤ C.r_ext ∧
        ∃ x₀ ∈ segment ℝ (projXY (W_pt s)) (projXY (Z_pt s)), dist x x₀ < d_sep / 3 := by
    intro s m hm x hx
    obtain ⟨_, h0, h6, _, _, hBox, _, _, _⟩ := hGadSpec s
    have hW_ext : polarRadius (projXY (W_pt s) - pStar) ≤ C.r_ext := (hRadBounds s).2.2.1
    have hZ_ext : polarRadius (projXY (Z_pt s) - pStar) ≤ C.r_ext := by
      rw [hZ_eq_lam_W s, polarRadius_smul_of_nonneg (le_of_lt hlam_pos)]
      have hw0 : 0 ≤ polarRadius (projXY (W_pt s) - pStar) := polarRadius_nonneg _
      nlinarith
    have hVertExt : ∀ idx < 7, polarRadius (projXY ((gadOf s).getD idx 0) - pStar) ≤ C.r_ext := by
      intro idx hidx
      by_cases hidx0 : idx = 0
      · subst hidx0
        rw [h0]
        dsimp only [P_lo]
        split_ifs <;> assumption
      · by_cases hidx6 : idx = 6
        · subst hidx6
          rw [h6]
          dsimp only [P_hi]
          split_ifs <;> assumption
        · have hmid_ext : polarRadius (mid_xy s - pStar) ≤ (5 / 8) * C.r_ext := by
            rw [hMid_sub s, polarRadius_smul_of_nonneg (by linarith)]
            have hw0 : 0 ≤ polarRadius (projXY (W_pt s) - pStar) := polarRadius_nonneg _
            nlinarith
          have hbox_idx : dist (projXY ((gadOf s).getD idx 0)) (mid_xy s) < C.r_ext / 8 :=
            lt_of_le_of_lt (hBox idx (by omega) (by omega)) (hδ_rext s)
          have hdiff_ext : polarRadius (projXY ((gadOf s).getD idx 0) - mid_xy s) <
              (1 / 4) * C.r_ext := by
            have hle2 := polarRadius_le_two_mul_dist (projXY ((gadOf s).getD idx 0)) (mid_xy s)
            linarith
          have hsplit : projXY ((gadOf s).getD idx 0) - pStar =
              (projXY ((gadOf s).getD idx 0) - mid_xy s) + (mid_xy s - pStar) := by
            abel
          rw [hsplit]
          have htri := polarRadius_add_le (projXY ((gadOf s).getD idx 0) - mid_xy s) (mid_xy s - pStar)
          linarith
    let base_xy : ℕ → ℝ × ℝ := fun idx =>
      if idx = 0 then projXY (P_lo s)
      else if idx = 6 then projXY (P_hi s)
      else mid_xy s
    have hBaseMem : ∀ idx < 7, base_xy idx ∈ segment ℝ (projXY (W_pt s)) (projXY (Z_pt s)) := by
      intro idx _
      dsimp only [base_xy]
      by_cases hidx0 : idx = 0
      · simp only [hidx0, ↓reduceIte]
        dsimp only [P_lo]
        split_ifs
        · exact left_mem_segment ℝ _ _
        · exact right_mem_segment ℝ _ _
      · simp only [hidx0, ↓reduceIte]
        by_cases hidx6 : idx = 6
        · simp only [hidx6, ↓reduceIte]
          dsimp only [P_hi]
          split_ifs
          · exact right_mem_segment ℝ _ _
          · exact left_mem_segment ℝ _ _
        · simp only [hidx6, ↓reduceIte]
          exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    have hBaseDist : ∀ idx < 7,
        dist (projXY ((gadOf s).getD idx 0)) (base_xy idx) < d_sep / 3 := by
      intro idx hidx
      dsimp only [base_xy]
      by_cases hidx0 : idx = 0
      · subst hidx0
        simp only [↓reduceIte, h0, dist_self]
        linarith
      · simp only [hidx0, ↓reduceIte]
        by_cases hidx6 : idx = 6
        · subst hidx6
          simp only [↓reduceIte, h6, dist_self]
          linarith
        · simp only [hidx6, ↓reduceIte]
          exact lt_of_le_of_lt (hBox idx (by omega) (by omega)) (hδ_dsep s)
    rcases hx with ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨?_, ?_⟩
    · have hsub : (a • projXY ((gadOf s).getD m 0) + b • projXY ((gadOf s).getD (m + 1) 0)) - pStar =
          a • (projXY ((gadOf s).getD m 0) - pStar) +
          b • (projXY ((gadOf s).getD (m + 1) 0) - pStar) := by
        ext
        · simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
          calc a * (projXY ((gadOf s).getD m 0)).1 + b * (projXY ((gadOf s).getD (m + 1) 0)).1 - pStar.1
              = a * ((projXY ((gadOf s).getD m 0)).1 - pStar.1) +
                b * ((projXY ((gadOf s).getD (m + 1) 0)).1 - pStar.1) + (a + b - 1) * pStar.1 := by ring
            _ = _ := by rw [hab]; ring
        · simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
          calc a * (projXY ((gadOf s).getD m 0)).2 + b * (projXY ((gadOf s).getD (m + 1) 0)).2 - pStar.2
              = a * ((projXY ((gadOf s).getD m 0)).2 - pStar.2) +
                b * ((projXY ((gadOf s).getD (m + 1) 0)).2 - pStar.2) + (a + b - 1) * pStar.2 := by ring
            _ = _ := by rw [hab]; ring
      rw [hsub]
      have htri := polarRadius_add_le
        (a • (projXY ((gadOf s).getD m 0) - pStar))
        (b • (projXY ((gadOf s).getD (m + 1) 0) - pStar))
      rw [polarRadius_smul_of_nonneg ha, polarRadius_smul_of_nonneg hb] at htri
      have hm_ext := hVertExt m (by omega)
      have hm1_ext := hVertExt (m + 1) (by omega)
      nlinarith
    · refine ⟨a • base_xy m + b • base_xy (m + 1),
        (convex_segment _ _) (hBaseMem m (by omega)) (hBaseMem (m + 1) (by omega)) ha hb hab, ?_⟩
      have hd_le := dist_combo_le
        (projXY ((gadOf s).getD m 0)) (projXY ((gadOf s).getD (m + 1) 0))
        (base_xy m) (base_xy (m + 1)) a b ha hb
      have hd_m := hBaseDist m (by omega)
      have hd_m1 := hBaseDist (m + 1) (by omega)
      by_cases ha0 : a = 0
      · subst ha0
        have hb1 : b = 1 := by linarith
        subst hb1
        linarith
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        nlinarith

  
  have hClause4 : ∀ (s₁ s₂ : Fin (2 * k)), s₁ ≠ s₂ →
      (∀ m₁ < 6, ∀ m₂ < 6,
        Disjoint
          (segment ℝ (projXY ((gadOf s₁).getD m₁ 0)) (projXY ((gadOf s₁).getD (m₁ + 1) 0)))
          (segment ℝ (projXY ((gadOf s₂).getD m₂ 0)) (projXY ((gadOf s₂).getD (m₂ + 1) 0)))) ∧
      (∀ m₁ < 7, ∀ m₂ < 6,
        projXY ((gadOf s₁).getD m₁ 0) ∉
          segment ℝ (projXY ((gadOf s₂).getD m₂ 0)) (projXY ((gadOf s₂).getD (m₂ + 1) 0))) := by
    intro s₁ s₂ hs₁₂
    have hDisj : ∀ m₁ < 6, ∀ m₂ < 6,
        Disjoint
          (segment ℝ (projXY ((gadOf s₁).getD m₁ 0)) (projXY ((gadOf s₁).getD (m₁ + 1) 0)))
          (segment ℝ (projXY ((gadOf s₂).getD m₂ 0)) (projXY ((gadOf s₂).getD (m₂ + 1) 0))) := by
      intro m₁ hm₁ m₂ hm₂
      rw [Set.disjoint_left]
      intro z hz₁ hz₂
      obtain ⟨_, x₀, hx₀, hzx₀⟩ := hClause3 s₁ m₁ hm₁ z hz₁
      obtain ⟨_, y₀, hy₀, hzy₀⟩ := hClause3 s₂ m₂ hm₂ z hz₂
      have hsep := (hRaySep s₁ s₂ hs₁₂).1 x₀ hx₀ y₀ hy₀
      have htri : dist x₀ y₀ ≤ dist z x₀ + dist z y₀ := by
        rw [dist_comm z x₀]
        exact dist_triangle x₀ z y₀
      linarith
    refine ⟨hDisj, ?_⟩
    intro m₁ hm₁ m₂ hm₂ hmem₂
    let r₁ : ℕ := min m₁ 5
    have hr₁ : r₁ < 6 := by omega
    have hmem₁ : projXY ((gadOf s₁).getD m₁ 0) ∈
        segment ℝ (projXY ((gadOf s₁).getD r₁ 0)) (projXY ((gadOf s₁).getD (r₁ + 1) 0)) := by
      by_cases hm₁5 : m₁ ≤ 5
      · have hr_eq : r₁ = m₁ := min_eq_left hm₁5
        rw [hr_eq]
        exact left_mem_segment ℝ _ _
      · have hm₁6 : m₁ = 6 := by omega
        have hr_eq : r₁ = 5 := by dsimp only [r₁]; omega
        rw [hm₁6, hr_eq]
        exact right_mem_segment ℝ _ _
    exact Set.disjoint_left.mp (hDisj r₁ hr₁ m₂ hm₂) hmem₁ hmem₂

  
  have hClause5 : ∀ s : Fin (2 * k),
      (∀ m₁ < 7, ∀ m₂ < 7, projXY ((gadOf s).getD m₁ 0) = projXY ((gadOf s).getD m₂ 0) → m₁ = m₂) ∧
      (∀ m < 7, ∀ r < 6, ∀ α ∈ Set.Icc (0 : ℝ) 1,
        projXY ((gadOf s).getD m 0) =
          (1 - α) • projXY ((gadOf s).getD r 0) + α • projXY ((gadOf s).getD (r + 1) 0) →
        (m = r ∧ α = 0) ∨ (m = r + 1 ∧ α = 1)) ∧
      (∀ r₁ < 6, ∀ r₂ < 6, ∀ α₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ α₂ ∈ Set.Ioo (0 : ℝ) 1,
        (r₁, α₁) ≠ (r₂, α₂) →
        (1 - α₁) • projXY ((gadOf s).getD r₁ 0) + α₁ • projXY ((gadOf s).getD (r₁ + 1) 0) =
          (1 - α₂) • projXY ((gadOf s).getD r₂ 0) + α₂ • projXY ((gadOf s).getD (r₂ + 1) 0) →
        ((r₁ = 1 ∧ r₂ = 4 ∧ α₁ = 2 / 3 ∧ α₂ = 1 / 3) ∨
         (r₁ = 4 ∧ r₂ = 1 ∧ α₁ = 1 / 3 ∧ α₂ = 2 / 3)) ∧
        (let d₁ := projXY ((gadOf s).getD (r₁ + 1) 0) - projXY ((gadOf s).getD r₁ 0)
         let d₂ := projXY ((gadOf s).getD (r₂ + 1) 0) - projXY ((gadOf s).getD r₂ 0)
         d₁.1 * d₂.2 - d₁.2 * d₂.1 ≠ 0)) := by
    intro s
    obtain ⟨_, _, _, _, _, _, hInj, hVertEdge, hCross⟩ := hGadSpec s
    refine ⟨hInj, hVertEdge, ?_⟩
    intro r₁ hr₁ r₂ hr₂ α₁ hα₁ α₂ hα₂ hne heq
    have hcases := hCross r₁ hr₁ r₂ hr₂ α₁ hα₁ α₂ hα₂ hne heq
    refine ⟨hcases, ?_⟩
    dsimp only
    let A := P_lo s
    let B := P_hi s
    let dx := (projXY B).1 - (projXY A).1
    let dy := (projXY B).2 - (projXY A).2
    have hD_pos : 0 < dx ^ 2 + dy ^ 2 := by
      by_contra hle
      have hge : dx ^ 2 + dy ^ 2 ≤ 0 := le_of_not_gt hle
      have hdx0 : dx = 0 := by nlinarith [sq_nonneg dx, sq_nonneg dy]
      have hdy0 : dy = 0 := by nlinarith [sq_nonneg dx, sq_nonneg dy]
      apply hPhiPlo_ne s
      ext
      · dsimp only [dx, A, B] at hdx0; linarith
      · dsimp only [dy, A, B] at hdy0; linarith
    have hdet_pos : 0 < δ_curl ^ 2 * (dx ^ 2 + dy ^ 2) :=
      mul_pos (sq_pos_of_pos hδ_pos) hD_pos
    have hd1 : projXY ((legCurlGadget A B δ_curl).getD 2 0) -
        projXY ((legCurlGadget A B δ_curl).getD 1 0) =
        ((3 / 2) * δ_curl * dx - δ_curl * dy, (3 / 2) * δ_curl * dy + δ_curl * dx) := by
      dsimp only [legCurlGadget, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, dx, dy]
      simp only [projXY_add, projXY_sub, projXY_smul, projXY_mkR3]
      ext <;> simp <;> ring
    have hd4 : projXY ((legCurlGadget A B δ_curl).getD 5 0) -
        projXY ((legCurlGadget A B δ_curl).getD 4 0) =
        ((3 / 2) * δ_curl * dx + δ_curl * dy, (3 / 2) * δ_curl * dy - δ_curl * dx) := by
      dsimp only [legCurlGadget, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, dx, dy]
      simp only [projXY_add, projXY_smul, projXY_mkR3]
      ext <;> simp <;> ring
    rw [gadOf_eq s]
    change (projXY ((legCurlGadget A B δ_curl).getD (r₁ + 1) 0) -
              projXY ((legCurlGadget A B δ_curl).getD r₁ 0)).1 *
            (projXY ((legCurlGadget A B δ_curl).getD (r₂ + 1) 0) -
              projXY ((legCurlGadget A B δ_curl).getD r₂ 0)).2 -
           (projXY ((legCurlGadget A B δ_curl).getD (r₁ + 1) 0) -
              projXY ((legCurlGadget A B δ_curl).getD r₁ 0)).2 *
            (projXY ((legCurlGadget A B δ_curl).getD (r₂ + 1) 0) -
              projXY ((legCurlGadget A B δ_curl).getD r₂ 0)).1 ≠ 0
    rcases hcases with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩
    · rw [hd1, hd4]
      have hid : ((3 / 2) * δ_curl * dx - δ_curl * dy) * ((3 / 2) * δ_curl * dy - δ_curl * dx) -
          ((3 / 2) * δ_curl * dy + δ_curl * dx) * ((3 / 2) * δ_curl * dx + δ_curl * dy) =
          -3 * (δ_curl ^ 2 * (dx ^ 2 + dy ^ 2)) := by ring
      rw [hid]; linarith
    · rw [hd4, hd1]
      have hid : ((3 / 2) * δ_curl * dx + δ_curl * dy) * ((3 / 2) * δ_curl * dy + δ_curl * dx) -
          ((3 / 2) * δ_curl * dy - δ_curl * dx) * ((3 / 2) * δ_curl * dx - δ_curl * dy) =
          3 * (δ_curl ^ 2 * (dx ^ 2 + dy ^ 2)) := by ring
      rw [hid]; linarith

  
  have hClause6 : ∀ s : Fin (2 * k),
      let q := projXY (Q_star s) - pStar
      let L_q := q.1 ^ 2 + q.2 ^ 2
      let f_s := fun p : ℝ × ℝ => (p.1 - pStar.1) * q.1 + (p.2 - pStar.2) * q.2
      16 * C.r_ext ^ 2 ≤ L_q ∧
      f_s (projXY (W_pt s)) = C.ρ_out * L_q ∧
      ∀ m < 7,
        if m = (if s.val % 2 = 0 then 0 else 6) then
          (gadOf s).getD m 0 = W_pt s
        else
          f_s (projXY ((gadOf s).getD m 0)) < C.ρ_out * L_q := by
    intro s
    let q := projXY (Q_star s) - pStar
    let L_q := q.1 ^ 2 + q.2 ^ 2
    let f_s := fun p : ℝ × ℝ => (p.1 - pStar.1) * q.1 + (p.2 - pStar.2) * q.2
    have hq_rad : 4 * C.r_ext ≤ polarRadius q := (hRadBounds s).1
    have hLq_ge : 16 * C.r_ext ^ 2 ≤ L_q := by
      have hsq : (4 * C.r_ext) ^ 2 ≤ (polarRadius q) ^ 2 := by
        nlinarith [polarRadius_nonneg q]
      rw [polarRadius_sq] at hsq
      dsimp only [L_q]
      linarith
    have hLq_pos : 0 < L_q := by
      nlinarith [sq_pos_of_pos hr_ext_pos]
    have hfW : f_s (projXY (W_pt s)) = C.ρ_out * L_q := by
      have hw := hW_sub s
      have hw1 : (projXY (W_pt s)).1 - pStar.1 = C.ρ_out * q.1 := congrArg Prod.fst hw
      have hw2 : (projXY (W_pt s)).2 - pStar.2 = C.ρ_out * q.2 := congrArg Prod.snd hw
      dsimp only [f_s, L_q]
      rw [hw1, hw2]; ring
    have hfZ : f_s (projXY (Z_pt s)) = C.ρ_in * L_q := by
      have hz := hZ_sub s
      have hz1 : (projXY (Z_pt s)).1 - pStar.1 = C.ρ_in * q.1 := congrArg Prod.fst hz
      have hz2 : (projXY (Z_pt s)).2 - pStar.2 = C.ρ_in * q.2 := congrArg Prod.snd hz
      dsimp only [f_s, L_q]
      rw [hz1, hz2]; ring
    have hρ_in_lt_out : C.ρ_in < C.ρ_out := by linarith
    let c_lo : ℝ := if s.val % 2 = 0 then C.ρ_out else C.ρ_in
    let c_hi : ℝ := if s.val % 2 = 0 then C.ρ_in else C.ρ_out
    have hPlo_sub : projXY (P_lo s) - pStar = c_lo • q := by
      dsimp only [P_lo, c_lo, q]
      split_ifs
      · exact hW_sub s
      · exact hZ_sub s
    have hPhi_sub : projXY (P_hi s) - pStar = c_hi • q := by
      dsimp only [P_hi, c_hi, q]
      split_ifs
      · exact hZ_sub s
      · exact hW_sub s
    let dx := (projXY (P_hi s)).1 - (projXY (P_lo s)).1
    let dy := (projXY (P_hi s)).2 - (projXY (P_lo s)).2
    have hdx_eq : dx = (c_hi - c_lo) * q.1 := by
      have hlo1 : (projXY (P_lo s)).1 - pStar.1 = c_lo * q.1 := congrArg Prod.fst hPlo_sub
      have hhi1 : (projXY (P_hi s)).1 - pStar.1 = c_hi * q.1 := congrArg Prod.fst hPhi_sub
      dsimp only [dx]; linarith
    have hdy_eq : dy = (c_hi - c_lo) * q.2 := by
      have hlo2 : (projXY (P_lo s)).2 - pStar.2 = c_lo * q.2 := congrArg Prod.snd hPlo_sub
      have hhi2 : (projXY (P_hi s)).2 - pStar.2 = c_hi * q.2 := congrArg Prod.snd hPhi_sub
      dsimp only [dy]; linarith
    have hf_ortho : ∀ u v : ℝ, -1 < u → u < 1 →
        f_s (((1 - u) / 2) • projXY (P_lo s) + ((1 + u) / 2) • projXY (P_hi s) + v • (-dy, dx)) <
          C.ρ_out * L_q := by
      intro u v hu1 hu2
      have hlo1 : (projXY (P_lo s)).1 - pStar.1 = c_lo * q.1 := congrArg Prod.fst hPlo_sub
      have hlo2 : (projXY (P_lo s)).2 - pStar.2 = c_lo * q.2 := congrArg Prod.snd hPlo_sub
      have hhi1 : (projXY (P_hi s)).1 - pStar.1 = c_hi * q.1 := congrArg Prod.fst hPhi_sub
      have hhi2 : (projXY (P_hi s)).2 - pStar.2 = c_hi * q.2 := congrArg Prod.snd hPhi_sub
      have hval : f_s (((1 - u) / 2) • projXY (P_lo s) + ((1 + u) / 2) • projXY (P_hi s) +
            v • (-dy, dx)) =
          (((1 - u) / 2) * c_lo + ((1 + u) / 2) * c_hi) * L_q := by
        dsimp only [f_s, L_q]
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        calc (((1 - u) / 2 * (projXY (P_lo s)).1 + (1 + u) / 2 * (projXY (P_hi s)).1 + v * -dy) -
                pStar.1) * q.1 +
              (((1 - u) / 2 * (projXY (P_lo s)).2 + (1 + u) / 2 * (projXY (P_hi s)).2 + v * dx) -
                pStar.2) * q.2
            = ((1 - u) / 2 * ((projXY (P_lo s)).1 - pStar.1) +
               (1 + u) / 2 * ((projXY (P_hi s)).1 - pStar.1) + v * -dy) * q.1 +
              ((1 - u) / 2 * ((projXY (P_lo s)).2 - pStar.2) +
               (1 + u) / 2 * ((projXY (P_hi s)).2 - pStar.2) + v * dx) * q.2 := by ring
          _ = (((1 - u) / 2) * c_lo + ((1 + u) / 2) * c_hi) * (q.1 ^ 2 + q.2 ^ 2) := by
              rw [hlo1, hlo2, hhi1, hhi2, hdx_eq, hdy_eq]; ring
      rw [hval]
      have hcoeff : ((1 - u) / 2) * c_lo + ((1 + u) / 2) * c_hi < C.ρ_out := by
        dsimp only [c_lo, c_hi]
        split_ifs <;> nlinarith
      exact mul_lt_mul_of_pos_right hcoeff hLq_pos
    refine ⟨hLq_ge, hfW, ?_⟩
    intro m hm
    obtain ⟨_, h0, h6, _, _, _, _, _, _⟩ := hGadSpec s
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · by_cases he : s.val % 2 = 0
      · simp only [he, ↓reduceIte]
        simpa [P_lo, he] using h0
      · simp only [he, ↓reduceIte, OfNat.zero_ne_ofNat]
        have hp0 : (gadOf s).getD 0 0 = Z_pt s := by simpa [P_lo, he] using h0
        rw [hp0]
        change f_s (projXY (Z_pt s)) < C.ρ_out * L_q
        rw [hfZ]
        exact mul_lt_mul_of_pos_right hρ_in_lt_out hLq_pos
    · have hne : (1 : ℕ) ≠ (if s.val % 2 = 0 then 0 else 6) := by split_ifs <;> omega
      simp only [hne, ↓reduceIte]
      change f_s (projXY ((gadOf s).getD 1 0)) < C.ρ_out * L_q
      rw [gadOf_eq s]
      have hp : projXY ((legCurlGadget (P_lo s) (P_hi s) δ_curl).getD 1 0) =
          ((1 - (-2 * δ_curl)) / 2) • projXY (P_lo s) +
          ((1 + (-2 * δ_curl)) / 2) • projXY (P_hi s) + (0 : ℝ) • (-dy, dx) := by
        dsimp only [legCurlGadget, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some]
        simp only [projXY_add, projXY_sub, projXY_smul, projXY_mkR3, zero_smul, add_zero]
        ext <;> simp
      rw [hp]
      exact hf_ortho (-2 * δ_curl) 0 (by linarith) (by linarith)
    · have hne : (2 : ℕ) ≠ (if s.val % 2 = 0 then 0 else 6) := by split_ifs <;> omega
      simp only [hne, ↓reduceIte]
      change f_s (projXY ((gadOf s).getD 2 0)) < C.ρ_out * L_q
      rw [gadOf_eq s]
      have hp : projXY ((legCurlGadget (P_lo s) (P_hi s) δ_curl).getD 2 0) =
          ((1 - δ_curl) / 2) • projXY (P_lo s) +
          ((1 + δ_curl) / 2) • projXY (P_hi s) + δ_curl • (-dy, dx) := by
        dsimp only [legCurlGadget, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, dx, dy]
        simp only [projXY_add, projXY_sub, projXY_smul, projXY_mkR3]
        ext <;> simp
      rw [hp]
      exact hf_ortho δ_curl δ_curl (by linarith) (by linarith)
    · have hne : (3 : ℕ) ≠ (if s.val % 2 = 0 then 0 else 6) := by split_ifs <;> omega
      simp only [hne, ↓reduceIte]
      change f_s (projXY ((gadOf s).getD 3 0)) < C.ρ_out * L_q
      rw [gadOf_eq s]
      have hp : projXY ((legCurlGadget (P_lo s) (P_hi s) δ_curl).getD 3 0) =
          ((1 - (0 : ℝ)) / 2) • projXY (P_lo s) +
          ((1 + (0 : ℝ)) / 2) • projXY (P_hi s) + (2 * δ_curl) • (-dy, dx) := by
        dsimp only [legCurlGadget, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, dx, dy]
        simp only [projXY_add, projXY_smul, projXY_mkR3]
      rw [hp]
      exact hf_ortho 0 (2 * δ_curl) (by norm_num) (by norm_num)
    · have hne : (4 : ℕ) ≠ (if s.val % 2 = 0 then 0 else 6) := by split_ifs <;> omega
      simp only [hne, ↓reduceIte]
      change f_s (projXY ((gadOf s).getD 4 0)) < C.ρ_out * L_q
      rw [gadOf_eq s]
      have hp : projXY ((legCurlGadget (P_lo s) (P_hi s) δ_curl).getD 4 0) =
          ((1 - (-δ_curl)) / 2) • projXY (P_lo s) +
          ((1 + (-δ_curl)) / 2) • projXY (P_hi s) + δ_curl • (-dy, dx) := by
        dsimp only [legCurlGadget, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, dx, dy]
        simp only [projXY_add, projXY_smul, projXY_mkR3]
        ext <;> simp
      rw [hp]
      exact hf_ortho (-δ_curl) δ_curl (by linarith) (by linarith)
    · have hne : (5 : ℕ) ≠ (if s.val % 2 = 0 then 0 else 6) := by split_ifs <;> omega
      simp only [hne, ↓reduceIte]
      change f_s (projXY ((gadOf s).getD 5 0)) < C.ρ_out * L_q
      rw [gadOf_eq s]
      have hp : projXY ((legCurlGadget (P_lo s) (P_hi s) δ_curl).getD 5 0) =
          ((1 - 2 * δ_curl) / 2) • projXY (P_lo s) +
          ((1 + 2 * δ_curl) / 2) • projXY (P_hi s) + (0 : ℝ) • (-dy, dx) := by
        dsimp only [legCurlGadget, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some]
        simp only [projXY_add, projXY_smul, projXY_mkR3, zero_smul, add_zero]
        ext <;> simp
      rw [hp]
      exact hf_ortho (2 * δ_curl) 0 (by linarith) (by linarith)
    · by_cases he : s.val % 2 = 0
      · simp only [he, ↓reduceIte, OfNat.ofNat_ne_zero]
        have hp6 : (gadOf s).getD 6 0 = Z_pt s := by simpa [P_hi, he] using h6
        rw [hp6]
        change f_s (projXY (Z_pt s)) < C.ρ_out * L_q
        rw [hfZ]
        exact mul_lt_mul_of_pos_right hρ_in_lt_out hLq_pos
      · simp only [he, ↓reduceIte]
        simpa [P_hi, he] using h6

  
  unfold CurlGadgetStaticZones
  exact ⟨hClause1, hClause2, hClause3, hClause4, hClause5, hClause6⟩


theorem collar_keep_anatomy_and_extraction (R : ℕ) (X : ℕ → R3 × ℝ) (v₀ k : ℕ)
    (C : StarCollarData R X v₀ k)
    (hValidC : ValidStarCollarData R X v₀ k C)
    (orb_m : List (List (Fin k)))
    (hOrb_m_cyc : ∀ L ∈ orb_m, 1 ≤ L.length ∧ L.Nodup ∧
      ∀ idx < L.length,
        L.getD ((idx + 1) % L.length) ⟨0, Nat.pos_of_ne_zero (by cases C.hk <;> omega)⟩ =
          C.nextIn (L.getD idx ⟨0, Nat.pos_of_ne_zero (by cases C.hk <;> omega)⟩))
    (hOrb_m_uniq : ∀ j : Fin k, ∃! c : Fin orb_m.length, j ∈ orb_m[c.val]'c.isLt)
    (δ_curl : ℝ) :
    CollarKeepAnatomy R X v₀ k C orb_m δ_curl ∧
    (let hk_pos := Nat.pos_of_ne_zero (by cases C.hk <;> omega)
     let j0 := (⟨0, hk_pos⟩ : Fin k)
     let VStar := (X v₀).1
     let Q_star := fun s : Fin (2 * k) => plLevelPt X (X v₀).2 (C.bdyEdges s)
     let W_pt := fun s : Fin (2 * k) => (1 - C.ρ_out) • VStar + C.ρ_out • Q_star s
     let Z_pt := fun s : Fin (2 * k) => (1 - C.ρ_in) • VStar + C.ρ_in • Q_star s
     let S_pt := fun u : ℕ => (1 - C.ρ_in / 2) • VStar + (C.ρ_in / 2) • (X u).1
     let extBase := fun j : Fin k => (C.extChains j).map (plLevelPt X (X v₀).2)
     let bgBase := C.bgCycles.map (fun cyc => cyc.map (plLevelPt X (X v₀).2))
     let preStrand := fun j : Fin k =>
       legCurlGadget (Z_pt ⟨2 * j.val + 1, by omega⟩) (W_pt ⟨2 * j.val + 1, by omega⟩) δ_curl ++
       extBase j ++
       legCurlGadget (W_pt ⟨2 * (C.nextIn j).val, by omega⟩) (Z_pt ⟨2 * (C.nextIn j).val, by omega⟩) δ_curl
     let lowCh := fun j : Fin k => (C.lowRuns j).map S_pt
     let F_low_pre := assembleCollarFrame j0 preStrand lowCh bgBase orb_m
     let keep := collarKeepMask C j0 orb_m
     ∀ (polys_reg : List (List R3)) (ε_reg : ℝ),
       polys_reg.length = F_low_pre.length →
       (∀ c < F_low_pre.length, (polys_reg.getD c []).length = (F_low_pre.getD c []).length) →
       (∀ c < F_low_pre.length, ∀ v < (F_low_pre.getD c []).length,
         ‖(polys_reg.getD c []).getD v 0 - (F_low_pre.getD c []).getD v 0‖ < ε_reg) →
       (∀ c < F_low_pre.length, ∀ v < (F_low_pre.getD c []).length,
         keep c v = true → (polys_reg.getD c []).getD v 0 = (F_low_pre.getD c []).getD v 0) →
       ∃ (extRegPts : Fin k → List R3) (bgRegPolys : List (List R3)),
         let curledStrand := fun j : Fin k =>
           legCurlGadget (Z_pt ⟨2 * j.val + 1, by omega⟩) (W_pt ⟨2 * j.val + 1, by omega⟩) δ_curl ++
           extRegPts j ++
           legCurlGadget (W_pt ⟨2 * (C.nextIn j).val, by omega⟩) (Z_pt ⟨2 * (C.nextIn j).val, by omega⟩) δ_curl
         (∀ j : Fin k, (extRegPts j).length = (C.extChains j).length ∧
           ∀ idx < (C.extChains j).length,
             ‖(extRegPts j).getD idx 0 - (extBase j).getD idx 0‖ < ε_reg) ∧
         bgRegPolys.length = C.bgCycles.length ∧
         (∀ c < C.bgCycles.length,
           (bgRegPolys.getD c []).length = (C.bgCycles.getD c []).length ∧
           ∀ idx < (C.bgCycles.getD c []).length,
             ‖(bgRegPolys.getD c []).getD idx 0 - (bgBase.getD c []).getD idx 0‖ < ε_reg) ∧
         polys_reg = assembleCollarFrame j0 curledStrand lowCh bgRegPolys orb_m ∧
         (∀ (ε_target : ℝ), 0 < ε_target → ε_reg ≤ ε_target →
           ∀ (orbs : List (List (Fin k))) (chFn : Fin k → List R3),
             let A := assembleCollarFrame j0 preStrand chFn bgBase orbs
             let B := assembleCollarFrame j0 curledStrand chFn bgRegPolys orbs
             B.length = A.length ∧
             (∀ c < A.length, (B.getD c []).length = (A.getD c []).length) ∧
             (∀ c < A.length, ∀ idx < (A.getD c []).length,
               ‖(B.getD c []).getD idx 0 - (A.getD c []).getD idx 0‖ < ε_target))) :=
by
  have hk_pos : 0 < k := Nat.pos_of_ne_zero (by cases C.hk <;> omega)
  have h2k_pos : 0 < 2 * k := by omega
  rcases hValidC with ⟨_, _, _, _, _, _, _, _, _, hLowRunsC, _, _, hExtChainsC, _⟩
  have hLowLen : ∀ j : Fin k, 1 ≤ (C.lowRuns j).length := fun j => (hLowRunsC j).1
  have hExtLen : ∀ j : Fin k, 2 ≤ (C.extChains j).length := fun j => (hExtChainsC j).1
  let j0 : Fin k := ⟨0, hk_pos⟩
  let VStar := (X v₀).1
  let Q_star := fun s : Fin (2 * k) => plLevelPt X (X v₀).2 (C.bdyEdges s)
  let W_pt := fun s : Fin (2 * k) => (1 - C.ρ_out) • VStar + C.ρ_out • Q_star s
  let Z_pt := fun s : Fin (2 * k) => (1 - C.ρ_in) • VStar + C.ρ_in • Q_star s
  let S_pt := fun u : ℕ => (1 - C.ρ_in / 2) • VStar + (C.ρ_in / 2) • (X u).1
  let inLeg := fun j : Fin k =>
    legCurlGadget (W_pt ⟨2 * j.val, by omega⟩) (Z_pt ⟨2 * j.val, by omega⟩) δ_curl
  let outLeg := fun j : Fin k =>
    legCurlGadget (Z_pt ⟨2 * j.val + 1, by omega⟩) (W_pt ⟨2 * j.val + 1, by omega⟩) δ_curl
  let gadOf := fun s : Fin (2 * k) =>
    if s.val % 2 = 0 then inLeg ⟨s.val / 2, by omega⟩ else outLeg ⟨s.val / 2, by omega⟩
  let extBase := fun j : Fin k => (C.extChains j).map (plLevelPt X (X v₀).2)
  let bgBase := C.bgCycles.map (fun cyc => cyc.map (plLevelPt X (X v₀).2))
  let preStrand := fun j : Fin k => outLeg j ++ extBase j ++ inLeg (C.nextIn j)
  let lowCh := fun j : Fin k => (C.lowRuns j).map S_pt
  let chChainLow := fun j : Fin k =>
    [Z_pt ⟨2 * j.val, by omega⟩] ++ lowCh j ++ [Z_pt ⟨2 * j.val + 1, by omega⟩]
  let F_low_pre := assembleCollarFrame j0 preStrand lowCh bgBase orb_m
  let keep := collarKeepMask C j0 orb_m

  
  have ext_getD : ∀ {α : Type} (d : α) {U V : List α},
      U.length = V.length → (∀ i < U.length, U.getD i d = V.getD i d) → U = V := by
    intro α d U V hlen hget
    apply List.ext_getElem hlen
    intro i hi₁ hi₂
    rw [← List.getD_eq_getElem U d hi₁, ← List.getD_eq_getElem V d hi₂]
    exact hget i hi₁

  have getD_append_left : ∀ {α : Type} (U V : List α) (d : α) {i : ℕ},
      i < U.length → (U ++ V).getD i d = U.getD i d := by
    intro α U V d i hi
    have hi_app : i < (U ++ V).length := by rw [List.length_append]; omega
    rw [List.getD_eq_getElem _ d hi_app, List.getD_eq_getElem U d hi, List.getElem_append_left hi]

  have getD_append_right : ∀ {α : Type} (U V : List α) (d : α) {i : ℕ},
      U.length ≤ i → (U ++ V).getD i d = V.getD (i - U.length) d := by
    intro α U V d i hi
    by_cases hlt : i < (U ++ V).length
    · have hiV : i - U.length < V.length := by rw [List.length_append] at hlt; omega
      rw [List.getD_eq_getElem _ d hlt, List.getD_eq_getElem V d hiV, List.getElem_append_right hi]
    · have hge : (U ++ V).length ≤ i := Nat.le_of_not_lt hlt
      have hgeV : V.length ≤ i - U.length := by rw [List.length_append] at hge; omega
      rw [List.getD_eq_default _ d hge, List.getD_eq_default V d hgeV]

  have getD_replicate_lt : ∀ {α : Type} (n : ℕ) (x d : α) {i : ℕ},
      i < n → (List.replicate n x).getD i d = x := by
    intro α n x d i hi
    have hi' : i < (List.replicate n x).length := by simpa using hi
    rw [List.getD_eq_getElem _ d hi', List.getElem_replicate]

  have getD_replicate_bool_false : ∀ (n i : ℕ),
      (List.replicate n false).getD i false = false := by
    intro n i
    by_cases hi : i < n
    · exact getD_replicate_lt n false false hi
    · have hge : (List.replicate n false).length ≤ i := by simp; omega
      exact List.getD_eq_default _ false hge

  have getD_range_map : ∀ {α : Type} (n : ℕ) (f : ℕ → α) (d : α) {i : ℕ},
      i < n → ((List.range n).map f).getD i d = f i := by
    intro α n f d i hi
    have hi' : i < ((List.range n).map f).length := by simp [hi]
    rw [List.getD_eq_getElem _ d hi', List.getElem_map, List.getElem_range]

  have getD_append4 : ∀ {α : Type} (U₁ U₂ U₃ U₄ : List α) (d : α) (loc : ℕ),
      ((U₁ ++ U₂ ++ U₃) ++ U₄).getD loc d =
        if loc < U₁.length then U₁.getD loc d
        else if loc < U₁.length + U₂.length then U₂.getD (loc - U₁.length) d
        else if loc < U₁.length + U₂.length + U₃.length then
          U₃.getD (loc - (U₁.length + U₂.length)) d
        else U₄.getD (loc - (U₁.length + U₂.length + U₃.length)) d := by
    intro α U₁ U₂ U₃ U₄ d loc
    have h12 : (U₁ ++ U₂).length = U₁.length + U₂.length := List.length_append
    have h123 : (U₁ ++ U₂ ++ U₃).length = U₁.length + U₂.length + U₃.length := by
      rw [List.length_append, h12]
    split_ifs with h1 h2 h3
    · rw [getD_append_left _ U₄ d (by rw [h123]; omega),
          getD_append_left (U₁ ++ U₂) U₃ d (by rw [h12]; omega),
          getD_append_left U₁ U₂ d h1]
    · rw [getD_append_left _ U₄ d (by rw [h123]; omega),
          getD_append_left (U₁ ++ U₂) U₃ d (by rw [h12]; omega),
          getD_append_right U₁ U₂ d (by omega)]
    · rw [getD_append_left _ U₄ d (by rw [h123]; omega),
          getD_append_right (U₁ ++ U₂) U₃ d (by rw [h12]; omega), h12]
    · rw [getD_append_right (U₁ ++ U₂ ++ U₃) U₄ d (by rw [h123]; omega), h123]

  have chChain_getD : ∀ (a b : R3) (M : List R3),
      (([a] ++ M ++ [b]).getD 0 0 = a) ∧
      (∀ r < M.length, ([a] ++ M ++ [b]).getD (r + 1) 0 = M.getD r 0) ∧
      (([a] ++ M ++ [b]).getD (M.length + 1) 0 = b) := by
    intro a b M
    refine ⟨?_, ?_, ?_⟩
    · rfl
    · intro r hr
      change (a :: (M ++ [b])).getD (r + 1) 0 = M.getD r 0
      simpa using getD_append_left M [b] 0 hr
    · change (a :: (M ++ [b])).getD (M.length + 1) 0 = b
      have h : (M ++ [b]).getD M.length 0 = ([b] : List R3).getD (M.length - M.length) 0 :=
        getD_append_right M [b] 0 (le_rfl)
      simpa using h

  let offOf : (ℕ → ℕ) → ℕ → ℕ := fun len idx => ((List.range idx).map len).sum

  have off_zero : ∀ len : ℕ → ℕ, offOf len 0 = 0 := fun _ => rfl

  have off_succ : ∀ (len : ℕ → ℕ) (idx : ℕ), offOf len (idx + 1) = offOf len idx + len idx := by
    intro len idx
    simp [offOf, List.range_succ]

  have off_mono : ∀ (len : ℕ → ℕ) {a b : ℕ}, a ≤ b → offOf len a ≤ offOf len b := by
    intro len a b hab
    induction b with
    | zero =>
        have ha0 : a = 0 := by omega
        subst ha0; exact le_rfl
    | succ b ih =>
        by_cases hlt : a ≤ b
        · exact le_trans (ih hlt) (by rw [off_succ]; omega)
        · have hab_eq : a = b + 1 := by omega
          subst hab_eq; exact le_rfl

  have flatMap_len : ∀ {α : Type} (n : ℕ) (f : ℕ → List α) (len : ℕ → ℕ),
      (∀ r < n, (f r).length = len r) → ((List.range n).flatMap f).length = offOf len n := by
    intro α n f len hlen
    induction n with
    | zero => simp [offOf]
    | succ n ih =>
        rw [List.range_succ, List.flatMap_append, List.length_append,
            ih (fun r hr => hlen r (by omega)), off_succ]
        simp [hlen n (Nat.lt_succ_self n)]

  have flatMap_getD : ∀ {α : Type} (d : α) (n : ℕ) (f : ℕ → List α) (len : ℕ → ℕ),
      (∀ r < n, (f r).length = len r) →
      ∀ idx < n, ∀ loc < len idx,
        ((List.range n).flatMap f).getD (offOf len idx + loc) d = (f idx).getD loc d := by
    intro α d n f len hlen
    induction n with
    | zero => intro idx hidx; omega
    | succ n ih =>
        intro idx hidx loc hloc
        rw [List.range_succ, List.flatMap_append]
        have hpref_len : ((List.range n).flatMap f).length = offOf len n :=
          flatMap_len n f len (fun r hr => hlen r (by omega))
        by_cases hlt : idx < n
        · have h1 : offOf len idx + loc < offOf len (idx + 1) := by rw [off_succ]; omega
          have h2 : offOf len (idx + 1) ≤ offOf len n := off_mono len (by omega)
          rw [getD_append_left _ _ d (by omega)]
          exact ih (fun r hr => hlen r (by omega)) idx hlt loc hloc
        · have heq : idx = n := by omega
          subst heq
          rw [getD_append_right _ _ d (by omega), hpref_len]
          have hsub : offOf len idx + loc - offOf len idx = loc := by omega
          rw [hsub]
          simp

  have flatMap_decomp : ∀ (n : ℕ) (len : ℕ → ℕ) {v : ℕ},
      v < offOf len n → ∃ idx < n, ∃ loc < len idx, v = offOf len idx + loc := by
    intro n len
    induction n with
    | zero => intro v hv; simp [offOf] at hv
    | succ n ih =>
        intro v hv
        rw [off_succ] at hv
        by_cases hlt : v < offOf len n
        · obtain ⟨idx, hidx, loc, hloc, hv_eq⟩ := ih hlt
          exact ⟨idx, by omega, loc, hloc, hv_eq⟩
        · exact ⟨n, Nat.lt_succ_self n, v - offOf len n, by omega, by omega⟩

  have flatMap_succ_mod : ∀ (n : ℕ) (len : ℕ → ℕ),
      1 ≤ n → (∀ r < n, 1 ≤ len r) →
      ∀ idx < n, ∀ loc < len idx,
        let v := offOf len idx + loc
        if loc + 1 < len idx then
          (v + 1) % offOf len n = offOf len idx + (loc + 1)
        else
          (v + 1) % offOf len n = offOf len ((idx + 1) % n) := by
    intro n len hn hpos idx hidx loc hloc
    dsimp only
    have hoff_end : offOf len (idx + 1) ≤ offOf len n := off_mono len (by omega)
    split_ifs with hlt
    · have hv1_lt : offOf len idx + loc + 1 < offOf len n := by
        rw [off_succ] at hoff_end; omega
      rw [Nat.mod_eq_of_lt hv1_lt]
      omega
    · have hloc_eq : loc + 1 = len idx := by omega
      have hv1_eq : offOf len idx + loc + 1 = offOf len (idx + 1) := by
        rw [off_succ]; omega
      rw [hv1_eq]
      by_cases hidx1 : idx + 1 < n
      · have hmod_idx : (idx + 1) % n = idx + 1 := Nat.mod_eq_of_lt hidx1
        have hpos1 : 1 ≤ len (idx + 1) := hpos (idx + 1) hidx1
        have hlt_tot : offOf len (idx + 1) < offOf len n := by
          have hm := off_mono len (by omega : idx + 2 ≤ n)
          rw [off_succ] at hm
          omega
        rw [hmod_idx, Nat.mod_eq_of_lt hlt_tot]
      · have hidx_end : idx + 1 = n := by omega
        simp only [hidx_end, Nat.mod_self, off_zero]

  
  have hGadLen : ∀ (P_lo P_hi : R3), (legCurlGadget P_lo P_hi δ_curl).length = 7 :=
    fun _ _ => rfl
  have hGad0 : ∀ (P_lo P_hi : R3), (legCurlGadget P_lo P_hi δ_curl).getD 0 0 = P_lo :=
    fun _ _ => rfl
  have hGad6 : ∀ (P_lo P_hi : R3), (legCurlGadget P_lo P_hi δ_curl).getD 6 0 = P_hi :=
    fun _ _ => rfl

  have hGadOf_odd : ∀ j : Fin k,
      gadOf ⟨2 * j.val + 1, by omega⟩ = outLeg j := by
    intro j
    dsimp only [gadOf]
    have hmod : (2 * j.val + 1) % 2 ≠ 0 := by omega
    rw [if_neg hmod]
    congr 1
    apply Fin.ext
    dsimp only
    omega

  have hGadOf_even : ∀ j : Fin k,
      gadOf ⟨2 * j.val, by omega⟩ = inLeg j := by
    intro j
    dsimp only [gadOf]
    have hmod : (2 * j.val) % 2 = 0 := by omega
    rw [if_pos hmod]
    congr 1
    apply Fin.ext
    dsimp only
    omega

  let blkLen : List (Fin k) → ℕ → ℕ := fun L idx =>
    14 + (C.extChains (L.getD idx j0)).length +
      (C.lowRuns (L.getD ((idx + 1) % L.length) j0)).length

  have hBlkPos : ∀ (L : List (Fin k)) (r : ℕ), 1 ≤ blkLen L r := by
    intro L r; dsimp only [blkLen]; omega

  have hPreOrbitLen : ∀ L : List (Fin k),
      (assembleCollarOrbit j0 preStrand lowCh L).length = offOf (blkLen L) L.length := by
    intro L
    apply flatMap_len
    intro r _
    dsimp only [preStrand, outLeg, inLeg, extBase, lowCh, blkLen]
    simp only [List.length_append, List.length_map, hGadLen]
    omega

  have hPreOrbit_getD : ∀ (L : List (Fin k)) {idx : ℕ} (hidx : idx < L.length)
      {loc : ℕ} (hloc : loc < blkLen L idx),
      (assembleCollarOrbit j0 preStrand lowCh L).getD (offOf (blkLen L) idx + loc) 0 =
        ((outLeg (L.getD idx j0) ++ extBase (L.getD idx j0) ++
          inLeg (C.nextIn (L.getD idx j0))) ++
         lowCh (L.getD ((idx + 1) % L.length) j0)).getD loc 0 := by
    intro L idx hidx loc hloc
    exact flatMap_getD 0 L.length
      (fun r => preStrand (L.getD r j0) ++ lowCh (L.getD ((r + 1) % L.length) j0))
      (blkLen L)
      (fun r _ => by
        dsimp only [preStrand, outLeg, inLeg, extBase, lowCh, blkLen]
        rw [List.length_append, List.length_append, List.length_append,
            hGadLen, hGadLen, List.length_map, List.length_map]
        omega)
      idx hidx loc hloc

  have hKeepOrbitLen : ∀ L : List (Fin k),
      (collarKeepOrbit C j0 L).length = offOf (blkLen L) L.length := by
    intro L
    apply flatMap_len
    intro r _
    simp only [List.length_append, List.length_replicate, blkLen]
    omega

  have hKeepBgFalse : ∀ c v : ℕ, orb_m.length ≤ c → keep c v = false := by
    intro c v hc
    dsimp only [keep, collarKeepMask, collarKeepFrame]
    have hmap_len : (orb_m.map (collarKeepOrbit C j0)).length = orb_m.length := List.length_map _
    rw [getD_append_right _ _ [] (by omega), hmap_len]
    let b := c - orb_m.length
    by_cases hb : b < C.bgCycles.length
    · have hb_map : b < (C.bgCycles.map (fun cyc => List.replicate cyc.length false)).length := by
        simpa using hb
      rw [List.getD_eq_getElem _ [] hb_map, List.getElem_map]
      exact getD_replicate_bool_false _ v
    · have hb_ge : (C.bgCycles.map (fun cyc => List.replicate cyc.length false)).length ≤ b := by
        simp; omega
      rw [List.getD_eq_default _ [] hb_ge]
      rfl

  have hKeepLtOrb : ∀ c v : ℕ, keep c v = true → c < orb_m.length := by
    intro c v hk
    by_contra hge
    have hf := hKeepBgFalse c v (by omega)
    rw [hf] at hk
    cases hk

  have hPreComp_getD : ∀ {c : ℕ} (hc : c < orb_m.length),
      F_low_pre.getD c [] = assembleCollarOrbit j0 preStrand lowCh (orb_m[c]'hc) := by
    intro c hc
    dsimp only [F_low_pre, assembleCollarFrame]
    have hc_map : c < (orb_m.map (assembleCollarOrbit j0 preStrand lowCh)).length := by
      simpa using hc
    rw [getD_append_left _ bgBase [] hc_map, List.getD_eq_getElem _ [] hc_map, List.getElem_map]

  have hKeepComp_getD : ∀ {c : ℕ} (hc : c < orb_m.length),
      (collarKeepFrame C j0 orb_m).getD c [] = collarKeepOrbit C j0 (orb_m[c]'hc) := by
    intro c hc
    dsimp only [collarKeepFrame]
    have hc_map : c < (orb_m.map (collarKeepOrbit C j0)).length := by simpa using hc
    rw [getD_append_left _ _ [] hc_map, List.getD_eq_getElem _ [] hc_map, List.getElem_map]

  have hKeepOrbit_eval : ∀ {c : ℕ} (hc : c < orb_m.length),
      let L := orb_m[c]'hc
      ∀ idx < L.length, ∀ loc < blkLen L idx,
        let m_j := (C.extChains (L.getD idx j0)).length
        keep c (offOf (blkLen L) idx + loc) = decide (loc < 7 ∨ 7 + m_j ≤ loc) := by
    intro c hc L idx hidx loc hloc m_j
    dsimp only [keep, collarKeepMask]
    rw [hKeepComp_getD hc]
    have hf := flatMap_getD false L.length
      (fun r =>
        let j := L.getD r j0
        let jNext := L.getD ((r + 1) % L.length) j0
        (List.replicate 7 true ++ List.replicate (C.extChains j).length false ++ List.replicate 7 true) ++
        List.replicate (C.lowRuns jNext).length true)
      (blkLen L)
      (fun r _ => by simp only [List.length_append, List.length_replicate, blkLen]; omega)
      idx hidx loc hloc
    change (collarKeepOrbit C j0 L).getD (offOf (blkLen L) idx + loc) false = _
    unfold collarKeepOrbit
    rw [hf, getD_append4]
    simp only [List.length_replicate]
    dsimp only [blkLen] at hloc
    split_ifs with h1 h2 h3
    · rw [getD_replicate_lt 7 true false h1]
      symm; exact decide_eq_true (Or.inl h1)
    · rw [getD_replicate_lt m_j false false (by omega)]
      symm; exact decide_eq_false (by omega)
    · rw [getD_replicate_lt 7 true false (by omega)]
      symm; exact decide_eq_true (Or.inr (by omega))
    · rw [getD_replicate_lt _ true false (by omega)]
      symm; exact decide_eq_true (Or.inr (by omega))

  
  have slot_unique : ∀ {c₁ c₂ : ℕ} (hc₁ : c₁ < orb_m.length) (hc₂ : c₂ < orb_m.length)
      {idx₁ idx₂ : ℕ} (hidx₁ : idx₁ < (orb_m[c₁]'hc₁).length)
      (hidx₂ : idx₂ < (orb_m[c₂]'hc₂).length),
      (orb_m[c₁]'hc₁).getD idx₁ j0 = (orb_m[c₂]'hc₂).getD idx₂ j0 →
      c₁ = c₂ ∧ idx₁ = idx₂ := by
    intro c₁ c₂ hc₁ hc₂ idx₁ idx₂ hidx₁ hidx₂ hj_eq
    rw [List.getD_eq_getElem _ j0 hidx₁, List.getD_eq_getElem _ j0 hidx₂] at hj_eq
    let j := (orb_m[c₁]'hc₁)[idx₁]'hidx₁
    have hmem₁ : j ∈ orb_m[c₁]'hc₁ := List.getElem_mem hidx₁
    have hmem₂ : j ∈ orb_m[c₂]'hc₂ := by
      dsimp only [j]; rw [hj_eq]; exact List.getElem_mem hidx₂
    obtain ⟨c₀, _, hc₀_uniq⟩ := hOrb_m_uniq j
    have heq₁ : (⟨c₁, hc₁⟩ : Fin orb_m.length) = c₀ := hc₀_uniq ⟨c₁, hc₁⟩ hmem₁
    have heq₂ : (⟨c₂, hc₂⟩ : Fin orb_m.length) = c₀ := hc₀_uniq ⟨c₂, hc₂⟩ hmem₂
    have hc_eq : c₁ = c₂ := congrArg Fin.val (heq₁.trans heq₂.symm)
    subst hc_eq
    have hnd : (orb_m[c₁]'hc₁).Nodup := (hOrb_m_cyc _ (List.getElem_mem hc₁)).2.1
    exact ⟨rfl, (hnd.getElem_inj_iff).mp hj_eq⟩

  have orb_step_eq : ∀ {c : ℕ} (hc : c < orb_m.length) {idx : ℕ}
      (hidx : idx < (orb_m[c]'hc).length),
      (orb_m[c]'hc).getD ((idx + 1) % (orb_m[c]'hc).length) j0 =
        C.nextIn ((orb_m[c]'hc).getD idx j0) := by
    intro c hc idx hidx
    exact (hOrb_m_cyc _ (List.getElem_mem hc)).2.2 idx hidx

  
  refine ⟨?_, ?_⟩

  · 
    unfold CollarKeepAnatomy
    dsimp only
    
    have hPlCurve : ∀ (P : List R3) (v : Fin P.length) (t : ℝ),
        t ∈ Set.Ico (v.val : ℝ) ((v.val : ℝ) + 1) →
        plCurve P t =
          (1 - (t - (v.val : ℝ))) • P[v.val]'v.isLt +
            (t - (v.val : ℝ)) • P[(v.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt v.isLt)) := by
      intro P v t ht
      rcases ht with ⟨hv_le, ht_lt⟩
      have hn_pos : 0 < P.length := Nat.zero_lt_of_lt v.isLt
      have hn_ne : P.length ≠ 0 := Nat.ne_of_gt hn_pos
      have hn_real : (0 : ℝ) < (P.length : ℝ) := Nat.cast_pos.mpr hn_pos
      have hv1_le : (v.val : ℝ) + 1 ≤ (P.length : ℝ) := by exact_mod_cast v.isLt
      have ht_nonneg : 0 ≤ t := le_trans (Nat.cast_nonneg v.val) hv_le
      have ht_lt_n : t < (P.length : ℝ) := lt_of_lt_of_le ht_lt hv1_le
      have hdiv_fl : Int.floor (t / (P.length : ℝ)) = 0 :=
        Int.floor_eq_zero_iff.mpr ⟨div_nonneg ht_nonneg (le_of_lt hn_real),
          (div_lt_one hn_real).mpr ht_lt_n⟩
      have ht_fl : Int.floor t = (v.val : ℤ) :=
        Int.floor_eq_iff.mpr ⟨by exact_mod_cast hv_le, by exact_mod_cast ht_lt⟩
      have hk_eq : (Int.floor t).toNat = v.val := by
        rw [ht_fl]
        exact Int.toNat_natCast v.val
      unfold plCurve
      rw [dif_neg hn_ne]
      dsimp only
      have hs_eq : t - (P.length : ℝ) * (Int.floor (t / (P.length : ℝ)) : ℝ) = t := by
        rw [hdiv_fl]; simp
      simp only [hs_eq, hk_eq, Nat.mod_eq_of_lt v.isLt]

    
    let Tag := (Fin (2 * k) × ℕ) ⊕ (Fin k × ℕ)
    let defTag : Tag := Sum.inl (⟨0, h2k_pos⟩, 0)

    let vTagOrbit : List (Fin k) → List Tag := fun js =>
      (List.range js.length).flatMap (fun idx =>
        let j := js.getD idx j0
        let jNext := js.getD ((idx + 1) % js.length) j0
        (((List.range 7).map (fun m => (Sum.inl (⟨2 * j.val + 1, by omega⟩, m) : Tag)) ++
          List.replicate (C.extChains j).length defTag ++
          (List.range 7).map (fun m => (Sum.inl (⟨2 * (C.nextIn j).val, by omega⟩, m) : Tag))) ++
         (List.range (C.lowRuns jNext).length).map (fun r => (Sum.inr (jNext, r) : Tag))))

    let eTagOrbit : List (Fin k) → List Tag := fun js =>
      (List.range js.length).flatMap (fun idx =>
        let j := js.getD idx j0
        let jNext := js.getD ((idx + 1) % js.length) j0
        (((List.range 6).map (fun m => (Sum.inl (⟨2 * j.val + 1, by omega⟩, m) : Tag)) ++
          List.replicate (1 + (C.extChains j).length) defTag ++
          (List.range 6).map (fun m => (Sum.inl (⟨2 * (C.nextIn j).val, by omega⟩, m) : Tag))) ++
         (List.range ((C.lowRuns jNext).length + 1)).map (fun r => (Sum.inr (jNext, r) : Tag))))

    let vTag : ℕ → ℕ → Tag := fun c v => ((orb_m.map vTagOrbit).getD c []).getD v defTag
    let eTag : ℕ → ℕ → Tag := fun c v => ((orb_m.map eTagOrbit).getD c []).getD v defTag

    
    have hvChar : ∀ (c v : ℕ), c < F_low_pre.length → v < (F_low_pre.getD c []).length →
        keep c v = true →
        ∃ (hc : c < orb_m.length),
          let L := orb_m[c]'hc
          ∃ (idx : ℕ) (_ : idx < L.length) (loc : ℕ),
            let j := L.getD idx j0
            let jNext := L.getD ((idx + 1) % L.length) j0
            let m_j := (C.extChains j).length
            let r_jn := (C.lowRuns jNext).length
            v = offOf (blkLen L) idx + loc ∧
            ((loc < 7 ∧
              vTag c v = Sum.inl (⟨2 * j.val + 1, by omega⟩, loc) ∧
              (F_low_pre.getD c []).getD v 0 = (gadOf ⟨2 * j.val + 1, by omega⟩).getD loc 0) ∨
             (7 + m_j ≤ loc ∧ loc < 14 + m_j ∧
              vTag c v = Sum.inl (⟨2 * (C.nextIn j).val, by omega⟩, loc - (7 + m_j)) ∧
              (F_low_pre.getD c []).getD v 0 =
                (gadOf ⟨2 * (C.nextIn j).val, by omega⟩).getD (loc - (7 + m_j)) 0) ∨
             (14 + m_j ≤ loc ∧ loc < 14 + m_j + r_jn ∧
              vTag c v = Sum.inr (jNext, loc - (14 + m_j)) ∧
              (F_low_pre.getD c []).getD v 0 =
                (chChainLow jNext).getD (loc - (14 + m_j) + 1) 0)) := by
      intro c v _ hv_lt hkv
      have hc : c < orb_m.length := hKeepLtOrb c v hkv
      rw [hPreComp_getD hc, hPreOrbitLen (orb_m[c]'hc)] at hv_lt
      obtain ⟨idx, hidx, loc, hloc, hv_eq⟩ :=
        flatMap_decomp (orb_m[c]'hc).length (blkLen (orb_m[c]'hc)) hv_lt
      refine ⟨hc, idx, hidx, loc, hv_eq, ?_⟩
      have hkp := hKeepOrbit_eval hc idx hidx loc hloc
      dsimp only at hkp
      have hPt_blk : (F_low_pre.getD c []).getD v 0 =
          ((outLeg ((orb_m[c]'hc).getD idx j0) ++
            extBase ((orb_m[c]'hc).getD idx j0) ++
            inLeg (C.nextIn ((orb_m[c]'hc).getD idx j0))) ++
           lowCh ((orb_m[c]'hc).getD ((idx + 1) % (orb_m[c]'hc).length) j0)).getD loc 0 := by
        rw [hPreComp_getD hc, hv_eq]
        exact hPreOrbit_getD (orb_m[c]'hc) hidx hloc
      have hvTag_c : (orb_m.map vTagOrbit).getD c [] = vTagOrbit (orb_m[c]'hc) := by
        have hc_m : c < (orb_m.map vTagOrbit).length := by simpa using hc
        rw [List.getD_eq_getElem _ [] hc_m, List.getElem_map]
      have hvTag_blk : vTag c v =
          (((List.range 7).map (fun m =>
              (Sum.inl (⟨2 * ((orb_m[c]'hc).getD idx j0).val + 1, by omega⟩, m) : Tag)) ++
            List.replicate (C.extChains ((orb_m[c]'hc).getD idx j0)).length defTag ++
            (List.range 7).map (fun m =>
              (Sum.inl (⟨2 * (C.nextIn ((orb_m[c]'hc).getD idx j0)).val, by omega⟩, m) : Tag))) ++
           (List.range (C.lowRuns ((orb_m[c]'hc).getD ((idx + 1) % (orb_m[c]'hc).length) j0)).length).map
             (fun r => (Sum.inr ((orb_m[c]'hc).getD ((idx + 1) % (orb_m[c]'hc).length) j0, r) : Tag))).getD
            loc defTag := by
        dsimp only [vTag]
        rw [hvTag_c, hv_eq]
        exact flatMap_getD defTag (orb_m[c]'hc).length _ (blkLen (orb_m[c]'hc))
          (fun r _ => by
            simp only [List.length_append, List.length_map, List.length_range,
              List.length_replicate, blkLen]
            omega)
          idx hidx loc hloc
      have hloc_bound : loc < 14 + (C.extChains ((orb_m[c]'hc).getD idx j0)).length +
          (C.lowRuns ((orb_m[c]'hc).getD ((idx + 1) % (orb_m[c]'hc).length) j0)).length := hloc
      set L := orb_m[c]'hc
      set j := L.getD idx j0
      set jNext := L.getD ((idx + 1) % L.length) j0
      set m_j := (C.extChains j).length
      set r_jn := (C.lowRuns jNext).length
      rw [← hv_eq, hkv] at hkp
      have hloc_cases : loc < 7 ∨ 7 + m_j ≤ loc := of_decide_eq_true hkp.symm
      have hout_len : (outLeg j).length = 7 := hGadLen _ _
      have hext_len : (extBase j).length = m_j := List.length_map _
      have hin_len : (inLeg (C.nextIn j)).length = 7 := hGadLen _ _
      have hlow_len : (lowCh jNext).length = r_jn := List.length_map _
      rcases hloc_cases with hlt7 | hge7m
      · left
        refine ⟨hlt7, ?_, ?_⟩
        · rw [hvTag_blk, getD_append4]
          simp only [List.length_map, List.length_range, hlt7, ↓reduceIte]
          exact getD_range_map 7 _ defTag hlt7
        · rw [hPt_blk, getD_append4]
          simp only [hout_len, hlt7, ↓reduceIte]
          exact congrArg (fun G => G.getD loc 0) (hGadOf_odd j).symm
      · by_cases hlt14m : loc < 14 + m_j
        · right; left
          refine ⟨hge7m, hlt14m, ?_, ?_⟩
          · rw [hvTag_blk, getD_append4]
            have h1 : ¬ loc < 7 := by omega
            have h2 : ¬ loc < 7 + m_j := by omega
            have h3 : loc < 7 + m_j + 7 := by omega
            simp only [List.length_map, List.length_range, List.length_replicate,
              h1, h2, h3, ↓reduceIte]
            exact getD_range_map 7 _ defTag (by omega)
          · rw [hPt_blk, getD_append4]
            have h1 : ¬ loc < 7 := by omega
            have h2 : ¬ loc < 7 + m_j := by omega
            have h3 : loc < 7 + m_j + 7 := by omega
            simp only [hout_len, hext_len, hin_len, h1, h2, h3, ↓reduceIte]
            exact congrArg (fun G => G.getD (loc - (7 + m_j)) 0)
              (hGadOf_even (C.nextIn j)).symm
        · right; right
          have hge14m : 14 + m_j ≤ loc := by omega
          refine ⟨hge14m, hloc_bound, ?_, ?_⟩
          · rw [hvTag_blk, getD_append4]
            have h1 : ¬ loc < 7 := by omega
            have h2 : ¬ loc < 7 + m_j := by omega
            have h3 : ¬ loc < 7 + m_j + 7 := by omega
            simp only [List.length_map, List.length_range, List.length_replicate,
              h1, h2, h3, ↓reduceIte]
            have hsub : loc - (7 + m_j + 7) = loc - (14 + m_j) := by omega
            rw [hsub, getD_range_map r_jn _ defTag (by omega)]
          · rw [hPt_blk, getD_append4]
            have h1 : ¬ loc < 7 := by omega
            have h2 : ¬ loc < 7 + m_j := by omega
            have h3 : ¬ loc < 7 + m_j + 7 := by omega
            simp only [hout_len, hext_len, hin_len, h1, h2, h3, ↓reduceIte]
            have hsub : loc - (7 + m_j + 7) = loc - (14 + m_j) := by omega
            rw [hsub]
            exact ((chChain_getD _ _ (lowCh jNext)).2.1 (loc - (14 + m_j)) (by omega)).symm

    
    have heChar : ∀ (c v : ℕ), c < F_low_pre.length →
        let P := F_low_pre.getD c []
        v < P.length →
        keep c v = true →
        keep c ((v + 1) % P.length) = true →
        ∃ (hc : c < orb_m.length),
          let L := orb_m[c]'hc
          ∃ (idx : ℕ) (_ : idx < L.length) (loc : ℕ),
            let j := L.getD idx j0
            let jNext := L.getD ((idx + 1) % L.length) j0
            let m_j := (C.extChains j).length
            let r_jn := (C.lowRuns jNext).length
            v = offOf (blkLen L) idx + loc ∧
            ((loc < 6 ∧
              eTag c v = Sum.inl (⟨2 * j.val + 1, by omega⟩, loc) ∧
              P.getD v 0 = (gadOf ⟨2 * j.val + 1, by omega⟩).getD loc 0 ∧
              P.getD ((v + 1) % P.length) 0 =
                (gadOf ⟨2 * j.val + 1, by omega⟩).getD (loc + 1) 0) ∨
             (7 + m_j ≤ loc ∧ loc < 13 + m_j ∧
              eTag c v = Sum.inl (⟨2 * (C.nextIn j).val, by omega⟩, loc - (7 + m_j)) ∧
              P.getD v 0 = (gadOf ⟨2 * (C.nextIn j).val, by omega⟩).getD (loc - (7 + m_j)) 0 ∧
              P.getD ((v + 1) % P.length) 0 =
                (gadOf ⟨2 * (C.nextIn j).val, by omega⟩).getD (loc - (7 + m_j) + 1) 0) ∨
             (13 + m_j ≤ loc ∧ loc < 14 + m_j + r_jn ∧
              eTag c v = Sum.inr (jNext, loc - (13 + m_j)) ∧
              P.getD v 0 = (chChainLow jNext).getD (loc - (13 + m_j)) 0 ∧
              P.getD ((v + 1) % P.length) 0 =
                (chChainLow jNext).getD (loc - (13 + m_j) + 1) 0)) := by
      intro c v _ P hv_lt hkv hkv1
      have hc : c < orb_m.length := hKeepLtOrb c v hkv
      have hL_ge1 : 1 ≤ (orb_m[c]'hc).length := (hOrb_m_cyc _ (List.getElem_mem hc)).1
      have hP_eq : P = assembleCollarOrbit j0 preStrand lowCh (orb_m[c]'hc) := hPreComp_getD hc
      have hP_len : P.length = offOf (blkLen (orb_m[c]'hc)) (orb_m[c]'hc).length := by
        rw [hP_eq, hPreOrbitLen (orb_m[c]'hc)]
      have hv_lt' : v < offOf (blkLen (orb_m[c]'hc)) (orb_m[c]'hc).length := hP_len ▸ hv_lt
      obtain ⟨idx, hidx, loc, hloc, hv_eq⟩ :=
        flatMap_decomp (orb_m[c]'hc).length (blkLen (orb_m[c]'hc)) hv_lt'
      refine ⟨hc, idx, hidx, loc, hv_eq, ?_⟩
      have hjNext_eq : (orb_m[c]'hc).getD ((idx + 1) % (orb_m[c]'hc).length) j0 =
          C.nextIn ((orb_m[c]'hc).getD idx j0) := orb_step_eq hc hidx
      have hkp := hKeepOrbit_eval hc idx hidx loc hloc
      dsimp only at hkp
      have hsucc := flatMap_succ_mod (orb_m[c]'hc).length (blkLen (orb_m[c]'hc)) hL_ge1
        (fun r _ => hBlkPos (orb_m[c]'hc) r) idx hidx loc hloc
      dsimp only at hsucc
      have heTag_c : (orb_m.map eTagOrbit).getD c [] = eTagOrbit (orb_m[c]'hc) := by
        have hc_m : c < (orb_m.map eTagOrbit).length := by simpa using hc
        rw [List.getD_eq_getElem _ [] hc_m, List.getElem_map]
      have heTag_blk : eTag c v =
          (((List.range 6).map (fun m =>
              (Sum.inl (⟨2 * ((orb_m[c]'hc).getD idx j0).val + 1, by omega⟩, m) : Tag)) ++
            List.replicate (1 + (C.extChains ((orb_m[c]'hc).getD idx j0)).length) defTag ++
            (List.range 6).map (fun m =>
              (Sum.inl (⟨2 * (C.nextIn ((orb_m[c]'hc).getD idx j0)).val, by omega⟩, m) : Tag))) ++
           (List.range ((C.lowRuns ((orb_m[c]'hc).getD ((idx + 1) % (orb_m[c]'hc).length) j0)).length + 1)).map
             (fun r => (Sum.inr ((orb_m[c]'hc).getD ((idx + 1) % (orb_m[c]'hc).length) j0, r) : Tag))).getD
            loc defTag := by
        dsimp only [eTag]
        rw [heTag_c, hv_eq]
        exact flatMap_getD defTag (orb_m[c]'hc).length _ (blkLen (orb_m[c]'hc))
          (fun r _ => by
            simp only [List.length_append, List.length_map, List.length_range,
              List.length_replicate, blkLen]
            omega)
          idx hidx loc hloc
      have hP_at : ∀ r < (orb_m[c]'hc).length, ∀ u < blkLen (orb_m[c]'hc) r,
          P.getD (offOf (blkLen (orb_m[c]'hc)) r + u) 0 =
            ((outLeg ((orb_m[c]'hc).getD r j0) ++ extBase ((orb_m[c]'hc).getD r j0) ++
              inLeg (C.nextIn ((orb_m[c]'hc).getD r j0))) ++
             lowCh ((orb_m[c]'hc).getD ((r + 1) % (orb_m[c]'hc).length) j0)).getD u 0 := by
        intro r hr u hu
        rw [hP_eq]
        exact hPreOrbit_getD (orb_m[c]'hc) hr hu
      have hblk_idx : blkLen (orb_m[c]'hc) idx =
          14 + (C.extChains ((orb_m[c]'hc).getD idx j0)).length +
            (C.lowRuns ((orb_m[c]'hc).getD ((idx + 1) % (orb_m[c]'hc).length) j0)).length := rfl
      
      have hloc_ne6 : loc ≠ 6 := by
        intro h6
        have hm2 := hExtLen ((orb_m[c]'hc).getD idx j0)
        have hlt_blk : loc + 1 < blkLen (orb_m[c]'hc) idx := by rw [hblk_idx]; omega
        have hsucc6 := hsucc
        rw [if_pos hlt_blk, ← hv_eq, ← hP_len] at hsucc6
        have hkp1 := hKeepOrbit_eval hc idx hidx (loc + 1) hlt_blk
        dsimp only at hkp1
        rw [← hsucc6, hkv1] at hkp1
        have hbad := of_decide_eq_true hkp1.symm
        omega
      set L := orb_m[c]'hc
      set j := L.getD idx j0
      set jNext := L.getD ((idx + 1) % L.length) j0
      set m_j := (C.extChains j).length
      set r_jn := (C.lowRuns jNext).length
      have hm_ge2 : 2 ≤ m_j := hExtLen j
      have hr_ge1 : 1 ≤ r_jn := hLowLen jNext
      have hloc_bound : loc < 14 + m_j + r_jn := by rwa [hblk_idx] at hloc
      rw [← hv_eq, hkv] at hkp
      have hloc_kp : loc < 7 ∨ 7 + m_j ≤ loc := of_decide_eq_true hkp.symm
      rw [← hv_eq, ← hP_len] at hsucc
      have hout_len : (outLeg j).length = 7 := hGadLen _ _
      have hext_len : (extBase j).length = m_j := List.length_map _
      have hin_len : (inLeg (C.nextIn j)).length = 7 := hGadLen _ _
      have hlow_len : (lowCh jNext).length = r_jn := List.length_map _
      have hP_loc : P.getD (offOf (blkLen L) idx + loc) 0 =
          ((outLeg j ++ extBase j ++ inLeg (C.nextIn j)) ++ lowCh jNext).getD loc 0 :=
        hP_at idx hidx loc hloc
      have hP_loc1 : ∀ hlt_blk : loc + 1 < blkLen L idx,
          P.getD (offOf (blkLen L) idx + (loc + 1)) 0 =
            ((outLeg j ++ extBase j ++ inLeg (C.nextIn j)) ++ lowCh jNext).getD (loc + 1) 0 :=
        fun hlt_blk => hP_at idx hidx (loc + 1) hlt_blk
      rcases hloc_kp with hlt7 | hge7m
      · 
        have hlt6 : loc < 6 := by omega
        have hlt_blk : loc + 1 < blkLen L idx := by rw [hblk_idx]; omega
        rw [if_pos hlt_blk] at hsucc
        left
        refine ⟨hlt6, ?_, ?_, ?_⟩
        · rw [heTag_blk, getD_append4]
          simp only [List.length_map, List.length_range, hlt6, ↓reduceIte]
          exact getD_range_map 6 _ defTag hlt6
        · rw [hv_eq, hP_loc, getD_append4]
          simp only [hout_len, hlt7, ↓reduceIte]
          exact congrArg (fun G => G.getD loc 0) (hGadOf_odd j).symm
        · rw [hsucc, hP_loc1 hlt_blk, getD_append4]
          have hlt7' : loc + 1 < 7 := by omega
          simp only [hout_len, hlt7', ↓reduceIte]
          exact congrArg (fun G => G.getD (loc + 1) 0) (hGadOf_odd j).symm
      · by_cases hlt13m : loc < 13 + m_j
        · 
          have hlt_blk : loc + 1 < blkLen L idx := by rw [hblk_idx]; omega
          rw [if_pos hlt_blk] at hsucc
          right; left
          refine ⟨hge7m, hlt13m, ?_, ?_, ?_⟩
          · rw [heTag_blk, getD_append4]
            have h1 : ¬ loc < 6 := by omega
            have h2 : ¬ loc < 6 + (1 + m_j) := by omega
            have h3 : loc < 6 + (1 + m_j) + 6 := by omega
            simp only [List.length_map, List.length_range, List.length_replicate,
              h1, h2, h3, ↓reduceIte]
            have hsub : loc - (6 + (1 + m_j)) = loc - (7 + m_j) := by omega
            rw [hsub, getD_range_map 6 _ defTag (by omega)]
          · rw [hv_eq, hP_loc, getD_append4]
            have h1 : ¬ loc < 7 := by omega
            have h2 : ¬ loc < 7 + m_j := by omega
            have h3 : loc < 7 + m_j + 7 := by omega
            simp only [hout_len, hext_len, hin_len, h1, h2, h3, ↓reduceIte]
            exact congrArg (fun G => G.getD (loc - (7 + m_j)) 0)
              (hGadOf_even (C.nextIn j)).symm
          · rw [hsucc, hP_loc1 hlt_blk, getD_append4]
            have h1 : ¬ loc + 1 < 7 := by omega
            have h2 : ¬ loc + 1 < 7 + m_j := by omega
            have h3 : loc + 1 < 7 + m_j + 7 := by omega
            simp only [hout_len, hext_len, hin_len, h1, h2, h3, ↓reduceIte]
            have hsub : loc + 1 - (7 + m_j) = loc - (7 + m_j) + 1 := by omega
            rw [hsub]
            exact congrArg (fun G => G.getD (loc - (7 + m_j) + 1) 0)
              (hGadOf_even (C.nextIn j)).symm
        · 
          have hge13m : 13 + m_j ≤ loc := by omega
          right; right
          set b := loc - (13 + m_j)
          have hb_lt : b < r_jn + 1 := by omega
          have heTag_eq : eTag c v = Sum.inr (jNext, b) := by
            rw [heTag_blk, getD_append4]
            have h1 : ¬ loc < 6 := by omega
            have h2 : ¬ loc < 6 + (1 + m_j) := by omega
            have h3 : ¬ loc < 6 + (1 + m_j) + 6 := by omega
            simp only [List.length_map, List.length_range, List.length_replicate,
              h1, h2, h3, ↓reduceIte]
            have hsub : loc - (6 + (1 + m_j) + 6) = b := by omega
            rw [hsub, getD_range_map (r_jn + 1) _ defTag hb_lt]
          obtain ⟨hch0, hch_mid, hch_end⟩ :=
            chChain_getD (Z_pt ⟨2 * jNext.val, by omega⟩) (Z_pt ⟨2 * jNext.val + 1, by omega⟩)
              (lowCh jNext)
          refine ⟨hge13m, hloc_bound, heTag_eq, ?_⟩
          by_cases hb0 : b = 0
          · 
            have hlt_blk : loc + 1 < blkLen L idx := by rw [hblk_idx]; omega
            rw [if_pos hlt_blk] at hsucc
            refine ⟨?_, ?_⟩
            · rw [hb0]
              change P.getD v 0 =
                ([Z_pt ⟨2 * jNext.val, by omega⟩] ++ lowCh jNext ++
                  [Z_pt ⟨2 * jNext.val + 1, by omega⟩]).getD 0 0
              rw [hch0, hv_eq, hP_loc, getD_append4]
              have h1 : ¬ loc < 7 := by omega
              have h2 : ¬ loc < 7 + m_j := by omega
              have h3 : loc < 7 + m_j + 7 := by omega
              simp only [hout_len, hext_len, hin_len, h1, h2, h3, ↓reduceIte]
              have hsub6 : loc - (7 + m_j) = 6 := by omega
              rw [hsub6, ← hjNext_eq]
              exact hGad6 _ _
            · rw [hb0, zero_add]
              change P.getD ((v + 1) % P.length) 0 =
                ([Z_pt ⟨2 * jNext.val, by omega⟩] ++ lowCh jNext ++
                  [Z_pt ⟨2 * jNext.val + 1, by omega⟩]).getD (0 + 1) 0
              rw [hch_mid 0 (by omega), hsucc, hP_loc1 hlt_blk, getD_append4]
              have h1 : ¬ loc + 1 < 7 := by omega
              have h2 : ¬ loc + 1 < 7 + m_j := by omega
              have h3 : ¬ loc + 1 < 7 + m_j + 7 := by omega
              simp only [hout_len, hext_len, hin_len, h1, h2, h3, ↓reduceIte]
              have hsub0 : loc + 1 - (7 + m_j + 7) = 0 := by omega
              rw [hsub0]
          · by_cases hb_lt_r : b < r_jn
            · 
              have hlt_blk : loc + 1 < blkLen L idx := by rw [hblk_idx]; omega
              rw [if_pos hlt_blk] at hsucc
              refine ⟨?_, ?_⟩
              · have hb_eq : b = (b - 1) + 1 := by omega
                rw [hb_eq]
                change P.getD v 0 =
                  ([Z_pt ⟨2 * jNext.val, by omega⟩] ++ lowCh jNext ++
                    [Z_pt ⟨2 * jNext.val + 1, by omega⟩]).getD ((b - 1) + 1) 0
                rw [hch_mid (b - 1) (by omega), hv_eq, hP_loc, getD_append4]
                have h1 : ¬ loc < 7 := by omega
                have h2 : ¬ loc < 7 + m_j := by omega
                have h3 : ¬ loc < 7 + m_j + 7 := by omega
                simp only [hout_len, hext_len, hin_len, h1, h2, h3, ↓reduceIte]
                have hsub : loc - (7 + m_j + 7) = b - 1 := by omega
                rw [hsub]
              · change P.getD ((v + 1) % P.length) 0 =
                  ([Z_pt ⟨2 * jNext.val, by omega⟩] ++ lowCh jNext ++
                    [Z_pt ⟨2 * jNext.val + 1, by omega⟩]).getD (b + 1) 0
                rw [hch_mid b (by omega), hsucc, hP_loc1 hlt_blk, getD_append4]
                have h1 : ¬ loc + 1 < 7 := by omega
                have h2 : ¬ loc + 1 < 7 + m_j := by omega
                have h3 : ¬ loc + 1 < 7 + m_j + 7 := by omega
                simp only [hout_len, hext_len, hin_len, h1, h2, h3, ↓reduceIte]
                have hsub : loc + 1 - (7 + m_j + 7) = b := by omega
                rw [hsub]
            · 
              have hb_end : b = r_jn := by omega
              have hnot_lt_blk : ¬ loc + 1 < blkLen L idx := by rw [hblk_idx]; omega
              rw [if_neg hnot_lt_blk] at hsucc
              refine ⟨?_, ?_⟩
              · have hb_eq : b = (r_jn - 1) + 1 := by omega
                rw [hb_eq]
                change P.getD v 0 =
                  ([Z_pt ⟨2 * jNext.val, by omega⟩] ++ lowCh jNext ++
                    [Z_pt ⟨2 * jNext.val + 1, by omega⟩]).getD ((r_jn - 1) + 1) 0
                rw [hch_mid (r_jn - 1) (by omega), hv_eq, hP_loc, getD_append4]
                have h1 : ¬ loc < 7 := by omega
                have h2 : ¬ loc < 7 + m_j := by omega
                have h3 : ¬ loc < 7 + m_j + 7 := by omega
                simp only [hout_len, hext_len, hin_len, h1, h2, h3, ↓reduceIte]
                have hsub : loc - (7 + m_j + 7) = r_jn - 1 := by omega
                rw [hsub]
              · rw [hb_end, ← hlow_len]
                change P.getD ((v + 1) % P.length) 0 =
                  ([Z_pt ⟨2 * jNext.val, by omega⟩] ++ lowCh jNext ++
                    [Z_pt ⟨2 * jNext.val + 1, by omega⟩]).getD ((lowCh jNext).length + 1) 0
                rw [hch_end, hsucc]
                let idx' := (idx + 1) % L.length
                have hidx' : idx' < L.length := Nat.mod_lt _ (by omega)
                have h0_lt : 0 < blkLen L idx' := hBlkPos L idx'
                have h0_eq : offOf (blkLen L) idx' = offOf (blkLen L) idx' + 0 := by omega
                rw [h0_eq, hP_at idx' hidx' 0 h0_lt, getD_append4]
                have hout_len' : (outLeg (L.getD idx' j0)).length = 7 := hGadLen _ _
                have h0_lt7 : 0 < (outLeg (L.getD idx' j0)).length := by rw [hout_len']; omega
                rw [if_pos h0_lt7]
                exact hGad0 _ _

    refine ⟨hPlCurve, vTag, eTag, ?_, ?_, ?_, ?_⟩
    · 
      intro i₁ v₁ hkv₁ i₂ v₂ hkv₂ heq
      have hc₁_len : (F_low_pre.getD i₁.val []).length = (F_low_pre[i₁.val]'i₁.isLt).length := by
        rw [List.getD_eq_getElem _ [] i₁.isLt]
      have hc₂_len : (F_low_pre.getD i₂.val []).length = (F_low_pre[i₂.val]'i₂.isLt).length := by
        rw [List.getD_eq_getElem _ [] i₂.isLt]
      obtain ⟨hc₁, idx₁, hidx₁, loc₁, hv₁_eq, hbr₁⟩ :=
        hvChar i₁.val v₁.val i₁.isLt (hc₁_len.symm ▸ v₁.isLt) hkv₁
      obtain ⟨hc₂, idx₂, hidx₂, loc₂, hv₂_eq, hbr₂⟩ :=
        hvChar i₂.val v₂.val i₂.isLt (hc₂_len.symm ▸ v₂.isLt) hkv₂
      rcases hbr₁ with ⟨_, ht₁, _⟩ | ⟨hlo₁, _, ht₁, _⟩ | ⟨hlo₁, _, ht₁, _⟩ <;>
      rcases hbr₂ with ⟨_, ht₂, _⟩ | ⟨hlo₂, _, ht₂, _⟩ | ⟨hlo₂, _, ht₂, _⟩
      · rw [ht₁, ht₂] at heq
        rcases Prod.mk.inj (Sum.inl.inj heq) with ⟨hs_eq, hloc_eq⟩
        have hs_val : 2 * ((orb_m[i₁.val]'hc₁).getD idx₁ j0).val + 1 =
            2 * ((orb_m[i₂.val]'hc₂).getD idx₂ j0).val + 1 := congrArg Fin.val hs_eq
        have hj_eq : (orb_m[i₁.val]'hc₁).getD idx₁ j0 = (orb_m[i₂.val]'hc₂).getD idx₂ j0 :=
          Fin.ext (by omega)
        obtain ⟨hi_eq, hidx_eq⟩ := slot_unique hc₁ hc₂ hidx₁ hidx₂ hj_eq
        have hi_fin : i₁ = i₂ := Fin.ext hi_eq
        subst hi_fin hidx_eq hloc_eq
        exact ⟨rfl, hv₁_eq.trans hv₂_eq.symm⟩
      · rw [ht₁, ht₂] at heq
        have hs_val := congrArg Fin.val (Prod.mk.inj (Sum.inl.inj heq)).1
        dsimp only at hs_val; omega
      · rw [ht₁, ht₂] at heq; cases heq
      · rw [ht₁, ht₂] at heq
        have hs_val := congrArg Fin.val (Prod.mk.inj (Sum.inl.inj heq)).1
        dsimp only at hs_val; omega
      · rw [ht₁, ht₂] at heq
        rcases Prod.mk.inj (Sum.inl.inj heq) with ⟨hs_eq, hm_eq⟩
        have hs_val : 2 * (C.nextIn ((orb_m[i₁.val]'hc₁).getD idx₁ j0)).val =
            2 * (C.nextIn ((orb_m[i₂.val]'hc₂).getD idx₂ j0)).val := congrArg Fin.val hs_eq
        have hjn_eq : C.nextIn ((orb_m[i₁.val]'hc₁).getD idx₁ j0) =
            C.nextIn ((orb_m[i₂.val]'hc₂).getD idx₂ j0) := Fin.ext (by omega)
        have hj_eq := C.nextIn.injective hjn_eq
        obtain ⟨hi_eq, hidx_eq⟩ := slot_unique hc₁ hc₂ hidx₁ hidx₂ hj_eq
        have hi_fin : i₁ = i₂ := Fin.ext hi_eq
        subst hi_fin hidx_eq
        have hloc_eq : loc₁ = loc₂ := by omega
        subst hloc_eq
        exact ⟨rfl, hv₁_eq.trans hv₂_eq.symm⟩
      · rw [ht₁, ht₂] at heq; cases heq
      · rw [ht₁, ht₂] at heq; cases heq
      · rw [ht₁, ht₂] at heq; cases heq
      · rw [ht₁, ht₂] at heq
        rcases Prod.mk.inj (Sum.inr.inj heq) with ⟨hjn_eq, hr_eq⟩
        rw [orb_step_eq hc₁ hidx₁, orb_step_eq hc₂ hidx₂] at hjn_eq
        have hj_eq := C.nextIn.injective hjn_eq
        obtain ⟨hi_eq, hidx_eq⟩ := slot_unique hc₁ hc₂ hidx₁ hidx₂ hj_eq
        have hi_fin : i₁ = i₂ := Fin.ext hi_eq
        subst hi_fin hidx_eq
        have hloc_eq : loc₁ = loc₂ := by omega
        subst hloc_eq
        exact ⟨rfl, hv₁_eq.trans hv₂_eq.symm⟩

    · 
      intro i v hkv
      have hc_eq : F_low_pre.getD i.val [] = F_low_pre[i.val]'i.isLt :=
        List.getD_eq_getElem _ [] i.isLt
      have hv_lt : v.val < (F_low_pre.getD i.val []).length := by rw [hc_eq]; exact v.isLt
      have hpt_eq : (F_low_pre[i.val]'i.isLt)[v.val]'v.isLt =
          (F_low_pre.getD i.val []).getD v.val 0 := by
        rw [hc_eq, List.getD_eq_getElem _ 0 v.isLt]
      obtain ⟨hc, idx, _, loc, _, hbr⟩ := hvChar i.val v.val i.isLt hv_lt hkv
      rcases hbr with ⟨hlt7, ht, hpt⟩ | ⟨hlo, hhi, ht, hpt⟩ | ⟨hlo, hhi, ht, hpt⟩
      · rw [ht, hpt_eq]; exact ⟨hlt7, hpt⟩
      · rw [ht, hpt_eq]; exact ⟨by omega, hpt⟩
      · rw [ht, hpt_eq]; exact ⟨by omega, hpt⟩

    · 
      intro i₁ v₁ hkv₁ hkv₁_next i₂ v₂ hkv₂ hkv₂_next heq
      have hc₁_eq : F_low_pre.getD i₁.val [] = F_low_pre[i₁.val]'i₁.isLt :=
        List.getD_eq_getElem _ [] i₁.isLt
      have hc₂_eq : F_low_pre.getD i₂.val [] = F_low_pre[i₂.val]'i₂.isLt :=
        List.getD_eq_getElem _ [] i₂.isLt
      obtain ⟨hc₁, idx₁, hidx₁, loc₁, hv₁_eq, hbr₁⟩ :=
        heChar i₁.val v₁.val i₁.isLt (by rw [hc₁_eq]; exact v₁.isLt) hkv₁
          (by rw [hc₁_eq]; exact hkv₁_next)
      obtain ⟨hc₂, idx₂, hidx₂, loc₂, hv₂_eq, hbr₂⟩ :=
        heChar i₂.val v₂.val i₂.isLt (by rw [hc₂_eq]; exact v₂.isLt) hkv₂
          (by rw [hc₂_eq]; exact hkv₂_next)
      rcases hbr₁ with ⟨_, ht₁, _⟩ | ⟨hlo₁, _, ht₁, _⟩ | ⟨hlo₁, _, ht₁, _⟩ <;>
      rcases hbr₂ with ⟨_, ht₂, _⟩ | ⟨hlo₂, _, ht₂, _⟩ | ⟨hlo₂, _, ht₂, _⟩
      · rw [ht₁, ht₂] at heq
        rcases Prod.mk.inj (Sum.inl.inj heq) with ⟨hs_eq, hloc_eq⟩
        have hs_val : 2 * ((orb_m[i₁.val]'hc₁).getD idx₁ j0).val + 1 =
            2 * ((orb_m[i₂.val]'hc₂).getD idx₂ j0).val + 1 := congrArg Fin.val hs_eq
        have hj_eq : (orb_m[i₁.val]'hc₁).getD idx₁ j0 = (orb_m[i₂.val]'hc₂).getD idx₂ j0 :=
          Fin.ext (by omega)
        obtain ⟨hi_eq, hidx_eq⟩ := slot_unique hc₁ hc₂ hidx₁ hidx₂ hj_eq
        have hi_fin : i₁ = i₂ := Fin.ext hi_eq
        subst hi_fin hidx_eq hloc_eq
        exact ⟨rfl, hv₁_eq.trans hv₂_eq.symm⟩
      · rw [ht₁, ht₂] at heq
        have hs_val := congrArg Fin.val (Prod.mk.inj (Sum.inl.inj heq)).1
        dsimp only at hs_val; omega
      · rw [ht₁, ht₂] at heq; cases heq
      · rw [ht₁, ht₂] at heq
        have hs_val := congrArg Fin.val (Prod.mk.inj (Sum.inl.inj heq)).1
        dsimp only at hs_val; omega
      · rw [ht₁, ht₂] at heq
        rcases Prod.mk.inj (Sum.inl.inj heq) with ⟨hs_eq, hm_eq⟩
        have hs_val : 2 * (C.nextIn ((orb_m[i₁.val]'hc₁).getD idx₁ j0)).val =
            2 * (C.nextIn ((orb_m[i₂.val]'hc₂).getD idx₂ j0)).val := congrArg Fin.val hs_eq
        have hjn_eq : C.nextIn ((orb_m[i₁.val]'hc₁).getD idx₁ j0) =
            C.nextIn ((orb_m[i₂.val]'hc₂).getD idx₂ j0) := Fin.ext (by omega)
        have hj_eq := C.nextIn.injective hjn_eq
        obtain ⟨hi_eq, hidx_eq⟩ := slot_unique hc₁ hc₂ hidx₁ hidx₂ hj_eq
        have hi_fin : i₁ = i₂ := Fin.ext hi_eq
        subst hi_fin hidx_eq
        have hloc_eq : loc₁ = loc₂ := by omega
        subst hloc_eq
        exact ⟨rfl, hv₁_eq.trans hv₂_eq.symm⟩
      · rw [ht₁, ht₂] at heq; cases heq
      · rw [ht₁, ht₂] at heq; cases heq
      · rw [ht₁, ht₂] at heq; cases heq
      · rw [ht₁, ht₂] at heq
        rcases Prod.mk.inj (Sum.inr.inj heq) with ⟨hjn_eq, hr_eq⟩
        rw [orb_step_eq hc₁ hidx₁, orb_step_eq hc₂ hidx₂] at hjn_eq
        have hj_eq := C.nextIn.injective hjn_eq
        obtain ⟨hi_eq, hidx_eq⟩ := slot_unique hc₁ hc₂ hidx₁ hidx₂ hj_eq
        have hi_fin : i₁ = i₂ := Fin.ext hi_eq
        subst hi_fin hidx_eq
        have hloc_eq : loc₁ = loc₂ := by omega
        subst hloc_eq
        exact ⟨rfl, hv₁_eq.trans hv₂_eq.symm⟩

    · 
      intro i v hkv hkv1
      have hc_eq : F_low_pre.getD i.val [] = F_low_pre[i.val]'i.isLt :=
        List.getD_eq_getElem _ [] i.isLt
      let P := F_low_pre[i.val]'i.isLt
      have hA_eq : P[v.val]'v.isLt = (F_low_pre.getD i.val []).getD v.val 0 := by
        rw [hc_eq, List.getD_eq_getElem P 0 v.isLt]
      have hB_eq : P[(v.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt v.isLt)) =
          (F_low_pre.getD i.val []).getD ((v.val + 1) % (F_low_pre.getD i.val []).length) 0 := by
        rw [hc_eq, List.getD_eq_getElem P 0 (Nat.mod_lt _ (Nat.zero_lt_of_lt v.isLt))]
      obtain ⟨hc, idx, _, loc, _, hbr⟩ :=
        heChar i.val v.val i.isLt (by rw [hc_eq]; exact v.isLt) hkv (by rw [hc_eq]; exact hkv1)
      rcases hbr with ⟨hlt6, ht, hA, hB⟩ | ⟨hlo, hhi, ht, hA, hB⟩ | ⟨hlo, hhi, ht, hA, hB⟩
      · rw [ht]; exact ⟨hlt6, hA_eq.trans hA, hB_eq.trans hB⟩
      · rw [ht]; exact ⟨by omega, hA_eq.trans hA, hB_eq.trans hB⟩
      · rw [ht]; exact ⟨by omega, hA_eq.trans hA, hB_eq.trans hB⟩

  · 
    dsimp only
    intro polys_reg ε_reg hLen hCLen hDist hKeepEq
    have hPreFrameLen : F_low_pre.length = orb_m.length + C.bgCycles.length := by
      dsimp only [F_low_pre, assembleCollarFrame, bgBase]
      simp [List.length_append, List.length_map]

    let c_of : Fin k → Fin orb_m.length := fun j => Classical.choose (hOrb_m_uniq j)
    have hc_of_mem : ∀ j : Fin k, j ∈ orb_m[(c_of j).val]'(c_of j).isLt :=
      fun j => (Classical.choose_spec (hOrb_m_uniq j)).1
    have hc_of_uniq : ∀ (j : Fin k) (c : Fin orb_m.length),
        j ∈ orb_m[c.val]'c.isLt → c = c_of j :=
      fun j c hm => (Classical.choose_spec (hOrb_m_uniq j)).2 c hm

    let idx_of : Fin k → ℕ := fun j =>
      Classical.choose (List.mem_iff_getElem.mp (hc_of_mem j))
    have hidx_of_spec : ∀ j : Fin k,
        ∃ h : idx_of j < (orb_m[(c_of j).val]'(c_of j).isLt).length,
          (orb_m[(c_of j).val]'(c_of j).isLt)[idx_of j]'h = j :=
      fun j => Classical.choose_spec (List.mem_iff_getElem.mp (hc_of_mem j))

    let extRegPts : Fin k → List R3 := fun j =>
      let L := orb_m[(c_of j).val]'(c_of j).isLt
      let off := offOf (blkLen L) (idx_of j)
      List.ofFn (fun a : Fin (C.extChains j).length =>
        (polys_reg.getD (c_of j).val []).getD (off + 7 + a.val) 0)

    let bgRegPolys : List (List R3) :=
      List.ofFn (fun b : Fin C.bgCycles.length =>
        polys_reg.getD (orb_m.length + b.val) [])

    let curledStrand : Fin k → List R3 := fun j =>
      outLeg j ++ extRegPts j ++ inLeg (C.nextIn j)

    have hExtRegLen : ∀ j : Fin k, (extRegPts j).length = (C.extChains j).length :=
      fun _ => List.length_ofFn

    have hExtReg_getD : ∀ (j : Fin k) {a : ℕ} (ha : a < (C.extChains j).length),
        (extRegPts j).getD a 0 =
          (polys_reg.getD (c_of j).val []).getD
            (offOf (blkLen (orb_m[(c_of j).val]'(c_of j).isLt)) (idx_of j) + 7 + a) 0 := by
      intro j a ha
      have ha' : a < (extRegPts j).length := by rw [hExtRegLen j]; exact ha
      rw [List.getD_eq_getElem _ 0 ha']
      simp [extRegPts]

    have hExtRegBound : ∀ (j : Fin k) (a : ℕ), a < (C.extChains j).length →
        ‖(extRegPts j).getD a 0 - (extBase j).getD a 0‖ < ε_reg := by
      intro j a ha
      rw [hExtReg_getD j ha]
      have hc_lt : (c_of j).val < orb_m.length := (c_of j).isLt
      have hc_F : (c_of j).val < F_low_pre.length := by rw [hPreFrameLen]; omega
      obtain ⟨hidx_lt, hidx_eq⟩ := hidx_of_spec j
      set L := orb_m[(c_of j).val]'hc_lt
      have hj_getD : L.getD (idx_of j) j0 = j := by
        rw [List.getD_eq_getElem L j0 hidx_lt]; exact hidx_eq
      set off := offOf (blkLen L) (idx_of j)
      have hloc_lt : 7 + a < blkLen L (idx_of j) := by
        dsimp only [blkLen]; rw [hj_getD]; omega
      have hv_lt_orb : off + (7 + a) < offOf (blkLen L) L.length := by
        have hm := off_mono (blkLen L) (by omega : idx_of j + 1 ≤ L.length)
        rw [off_succ] at hm; omega
      have hv_lt_F : off + 7 + a < (F_low_pre.getD (c_of j).val []).length := by
        rw [hPreComp_getD hc_lt, hPreOrbitLen L]; omega
      have hF_val : (F_low_pre.getD (c_of j).val []).getD (off + 7 + a) 0 =
          (extBase j).getD a 0 := by
        rw [hPreComp_getD hc_lt]
        have h_assoc : off + 7 + a = off + (7 + a) := by omega
        rw [h_assoc, hPreOrbit_getD L hidx_lt hloc_lt, hj_getD, getD_append4]
        have hout_len : (outLeg j).length = 7 := hGadLen _ _
        have hext_len : (extBase j).length = (C.extChains j).length := List.length_map _
        have h1 : ¬ 7 + a < 7 := by omega
        have h2 : 7 + a < 7 + (C.extChains j).length := by omega
        simp only [hout_len, hext_len, h1, h2, ↓reduceIte]
        congr 1; omega
      rw [← hF_val]
      exact hDist (c_of j).val hc_F (off + 7 + a) hv_lt_F

    have hBgRegLen : bgRegPolys.length = C.bgCycles.length := List.length_ofFn

    have hBgReg_getD : ∀ {b : ℕ} (hb : b < C.bgCycles.length),
        bgRegPolys.getD b [] = polys_reg.getD (orb_m.length + b) [] := by
      intro b hb
      have hb' : b < bgRegPolys.length := by rw [hBgRegLen]; exact hb
      rw [List.getD_eq_getElem _ [] hb']
      simp [bgRegPolys]

    have hPreBg_getD : ∀ {b : ℕ} (hb : b < C.bgCycles.length),
        F_low_pre.getD (orb_m.length + b) [] = bgBase.getD b [] := by
      intro b _
      dsimp only [F_low_pre, assembleCollarFrame]
      have hmap_len : (orb_m.map (assembleCollarOrbit j0 preStrand lowCh)).length = orb_m.length :=
        List.length_map _
      rw [getD_append_right _ bgBase [] (by omega), hmap_len]
      congr 1; omega

    have hBgBaseCompLen : ∀ {b : ℕ} (hb : b < C.bgCycles.length),
        (bgBase.getD b []).length = (C.bgCycles.getD b []).length := by
      intro b hb
      have hb_map : b < bgBase.length := by dsimp only [bgBase]; simpa using hb
      rw [List.getD_eq_getElem bgBase [] hb_map, List.getD_eq_getElem C.bgCycles [] hb]
      dsimp only [bgBase]
      simp [List.getElem_map]

    have hBgProps : ∀ b < C.bgCycles.length,
        (bgRegPolys.getD b []).length = (C.bgCycles.getD b []).length ∧
        ∀ idx < (C.bgCycles.getD b []).length,
          ‖(bgRegPolys.getD b []).getD idx 0 - (bgBase.getD b []).getD idx 0‖ < ε_reg := by
      intro b hb
      have hc_F : orb_m.length + b < F_low_pre.length := by rw [hPreFrameLen]; omega
      rw [hBgReg_getD hb]
      have hcl : (polys_reg.getD (orb_m.length + b) []).length =
          (C.bgCycles.getD b []).length := by
        rw [hCLen (orb_m.length + b) hc_F, hPreBg_getD hb, hBgBaseCompLen hb]
      refine ⟨hcl, ?_⟩
      intro idx hidx
      have hidx_F : idx < (F_low_pre.getD (orb_m.length + b) []).length := by
        rw [hPreBg_getD hb, hBgBaseCompLen hb]; exact hidx
      have hd := hDist (orb_m.length + b) hc_F idx hidx_F
      rwa [hPreBg_getD hb] at hd

    
    have hRebuilt : polys_reg = assembleCollarFrame j0 curledStrand lowCh bgRegPolys orb_m := by
      let F_reg := assembleCollarFrame j0 curledStrand lowCh bgRegPolys orb_m
      have hF_reg_len : F_reg.length = F_low_pre.length := by
        dsimp only [F_reg, assembleCollarFrame]
        rw [List.length_append, List.length_map, hBgRegLen, hPreFrameLen]
      apply ext_getD [] (hLen.trans hF_reg_len.symm)
      intro c hc_reg
      have hc_F : c < F_low_pre.length := hLen ▸ hc_reg
      by_cases hc_orb : c < orb_m.length
      · set L := orb_m[c]'hc_orb
        have hRegComp : F_reg.getD c [] = assembleCollarOrbit j0 curledStrand lowCh L := by
          dsimp only [F_reg, assembleCollarFrame]
          have hc_m : c < (orb_m.map (assembleCollarOrbit j0 curledStrand lowCh)).length := by
            simpa using hc_orb
          rw [getD_append_left _ bgRegPolys [] hc_m, List.getD_eq_getElem _ [] hc_m, List.getElem_map]
        have hCurledOrbitLen : (assembleCollarOrbit j0 curledStrand lowCh L).length =
            offOf (blkLen L) L.length := by
          apply flatMap_len
          intro r _
          dsimp only [curledStrand, outLeg, inLeg, lowCh, blkLen]
          rw [List.length_append, List.length_append, List.length_append,
              hGadLen, hGadLen, hExtRegLen, List.length_map]
          omega
        have hCompLenEq : (polys_reg.getD c []).length = (F_reg.getD c []).length := by
          rw [hCLen c hc_F, hPreComp_getD hc_orb, hPreOrbitLen L, hRegComp, hCurledOrbitLen]
        apply ext_getD (0 : R3) hCompLenEq
        intro v hv_reg
        have hv_F : v < (F_low_pre.getD c []).length := by rwa [← hCLen c hc_F]
        have hv_orb : v < offOf (blkLen L) L.length := by
          rwa [hPreComp_getD hc_orb, hPreOrbitLen L] at hv_F
        obtain ⟨idx, hidx, loc, hloc, hv_eq⟩ := flatMap_decomp L.length (blkLen L) hv_orb
        set j := L.getD idx j0
        set jNext := L.getD ((idx + 1) % L.length) j0
        set m_j := (C.extChains j).length
        have hout_len : (outLeg j).length = 7 := hGadLen _ _
        have hext_pre_len : (extBase j).length = m_j := List.length_map _
        have hext_reg_len : (extRegPts j).length = m_j := hExtRegLen j
        have hin_len : (inLeg (C.nextIn j)).length = 7 := hGadLen _ _
        have hPre_v : (F_low_pre.getD c []).getD v 0 =
            ((outLeg j ++ extBase j ++ inLeg (C.nextIn j)) ++ lowCh jNext).getD loc 0 := by
          rw [hPreComp_getD hc_orb, hv_eq]
          exact hPreOrbit_getD L hidx hloc
        have hReg_v : (F_reg.getD c []).getD v 0 =
            ((outLeg j ++ extRegPts j ++ inLeg (C.nextIn j)) ++ lowCh jNext).getD loc 0 := by
          rw [hRegComp, hv_eq]
          exact flatMap_getD 0 L.length
            (fun r => curledStrand (L.getD r j0) ++ lowCh (L.getD ((r + 1) % L.length) j0))
            (blkLen L)
            (fun r _ => by
              dsimp only [curledStrand, outLeg, inLeg, lowCh, blkLen]
              rw [List.length_append, List.length_append, List.length_append,
                  hGadLen, hGadLen, hExtRegLen, List.length_map]
              omega)
            idx hidx loc hloc
        by_cases hmid : 7 ≤ loc ∧ loc < 7 + m_j
        · 
          rw [hReg_v, getD_append4]
          have h1 : ¬ loc < 7 := by omega
          have h2 : loc < 7 + m_j := hmid.2
          simp only [hout_len, hext_reg_len, h1, h2, ↓reduceIte]
          rw [hExtReg_getD j (by omega : loc - 7 < m_j)]
          obtain ⟨hidx_lt, hidx_eq⟩ := hidx_of_spec j
          have hj_eq : (orb_m[c]'hc_orb).getD idx j0 =
              (orb_m[(c_of j).val]'(c_of j).isLt).getD (idx_of j) j0 := by
            rw [List.getD_eq_getElem _ j0 hidx_lt, hidx_eq]
          obtain ⟨hc_eq, hidx_eq'⟩ := slot_unique hc_orb (c_of j).isLt hidx hidx_lt hj_eq
          have hL_eq : orb_m[(c_of j).val]'(c_of j).isLt = L := by
            dsimp only [L]; congr 1; exact hc_eq.symm
          have hv_re : offOf (blkLen (orb_m[(c_of j).val]'(c_of j).isLt)) (idx_of j) + 7 + (loc - 7) =
              v := by
            rw [hL_eq, ← hidx_eq']
            omega
          rw [hv_re, ← hc_eq]
        · 
          have hkp_cond : loc < 7 ∨ 7 + m_j ≤ loc := by omega
          have hkp_true : keep c v = true := by
            rw [hv_eq]
            have hkp_ev := hKeepOrbit_eval hc_orb idx hidx loc hloc
            dsimp only at hkp_ev
            rw [hkp_ev]
            exact decide_eq_true hkp_cond
          rw [hKeepEq c hc_F v hv_F hkp_true, hPre_v, hReg_v, getD_append4, getD_append4]
          simp only [hout_len, hext_pre_len, hext_reg_len, hin_len]
          by_cases hlt7 : loc < 7
          · simp [hlt7]
          · have hnot2 : ¬ loc < 7 + m_j := by omega
            simp [hlt7, hnot2]
      · 
        let b := c - orb_m.length
        have hb : b < C.bgCycles.length := by rw [hPreFrameLen] at hc_F; omega
        have hF_reg_bg : F_reg.getD c [] = bgRegPolys.getD b [] := by
          dsimp only [F_reg, assembleCollarFrame]
          have hm_len : (orb_m.map (assembleCollarOrbit j0 curledStrand lowCh)).length =
              orb_m.length := List.length_map _
          rw [getD_append_right _ bgRegPolys [] (by omega), hm_len]
        rw [hF_reg_bg, hBgReg_getD hb]
        congr 1; omega

    refine ⟨extRegPts, bgRegPolys,
      fun j => ⟨hExtRegLen j, hExtRegBound j⟩,
      hBgRegLen, hBgProps, hRebuilt, ?_⟩

    
    intro ε_target hε_pos hε_le orbs chFn
    let ListClose : List R3 → List R3 → Prop := fun U V =>
      V.length = U.length ∧ ∀ idx < U.length, ‖V.getD idx 0 - U.getD idx 0‖ < ε_target

    have close_refl : ∀ U : List R3, ListClose U U := by
      intro U
      refine ⟨rfl, fun idx _ => ?_⟩
      rw [sub_self, norm_zero]
      exact hε_pos

    have close_append : ∀ {U₁ U₂ V₁ V₂ : List R3},
        ListClose U₁ V₁ → ListClose U₂ V₂ → ListClose (U₁ ++ U₂) (V₁ ++ V₂) := by
      intro U₁ U₂ V₁ V₂ h₁ h₂
      refine ⟨by simp [List.length_append, h₁.1, h₂.1], ?_⟩
      intro idx hidx
      rw [List.length_append] at hidx
      by_cases hlt : idx < U₁.length
      · have hltV : idx < V₁.length := h₁.1 ▸ hlt
        rw [getD_append_left V₁ V₂ 0 hltV, getD_append_left U₁ U₂ 0 hlt]
        exact h₁.2 idx hlt
      · have hge : U₁.length ≤ idx := by omega
        have hgeV : V₁.length ≤ idx := by rw [h₁.1]; exact hge
        rw [getD_append_right V₁ V₂ 0 hgeV, getD_append_right U₁ U₂ 0 hge, h₁.1]
        exact h₂.2 (idx - U₁.length) (by omega)

    have close_flatMap : ∀ (xs : List ℕ) (fA fB : ℕ → List R3),
        (∀ r ∈ xs, ListClose (fA r) (fB r)) → ListClose (xs.flatMap fA) (xs.flatMap fB) := by
      intro xs fA fB h
      induction xs with
      | nil => exact close_refl []
      | cons hd tl ih =>
          simp only [List.flatMap_cons]
          exact close_append (h hd List.mem_cons_self)
            (ih (fun r hr => h r (List.mem_cons_of_mem hd hr)))

    have hExtClose : ∀ j : Fin k, ListClose (extBase j) (extRegPts j) := by
      intro j
      have hlen : (extRegPts j).length = (extBase j).length := by
        rw [hExtRegLen j]; exact (List.length_map _).symm
      refine ⟨hlen, fun idx hidx => ?_⟩
      have hidx' : idx < (C.extChains j).length := by simpa [extBase] using hidx
      exact lt_of_lt_of_le (hExtRegBound j idx hidx') hε_le

    have hStrandClose : ∀ j : Fin k, ListClose (preStrand j) (curledStrand j) := by
      intro j
      exact close_append (close_append (close_refl _) (hExtClose j)) (close_refl _)

    have hOrbitClose : ∀ js : List (Fin k),
        ListClose (assembleCollarOrbit j0 preStrand chFn js)
                  (assembleCollarOrbit j0 curledStrand chFn js) := by
      intro js
      exact close_flatMap (List.range js.length) _ _
        (fun r _ => close_append (hStrandClose _) (close_refl _))

    let A := assembleCollarFrame j0 preStrand chFn bgBase orbs
    let B := assembleCollarFrame j0 curledStrand chFn bgRegPolys orbs
    have hA_len : A.length = orbs.length + C.bgCycles.length := by
      dsimp only [A, assembleCollarFrame, bgBase]
      simp [List.length_append, List.length_map]
    have hB_len : B.length = orbs.length + C.bgCycles.length := by
      dsimp only [B, assembleCollarFrame]
      rw [List.length_append, List.length_map, hBgRegLen]

    have hFrameCompClose : ∀ c < A.length, ListClose (A.getD c []) (B.getD c []) := by
      intro c hc
      by_cases hc_orb : c < orbs.length
      · have hA_c : A.getD c [] = assembleCollarOrbit j0 preStrand chFn (orbs[c]'hc_orb) := by
          dsimp only [A, assembleCollarFrame]
          have hm : c < (orbs.map (assembleCollarOrbit j0 preStrand chFn)).length := by
            simpa using hc_orb
          rw [getD_append_left _ bgBase [] hm, List.getD_eq_getElem _ [] hm, List.getElem_map]
        have hB_c : B.getD c [] = assembleCollarOrbit j0 curledStrand chFn (orbs[c]'hc_orb) := by
          dsimp only [B, assembleCollarFrame]
          have hm : c < (orbs.map (assembleCollarOrbit j0 curledStrand chFn)).length := by
            simpa using hc_orb
          rw [getD_append_left _ bgRegPolys [] hm, List.getD_eq_getElem _ [] hm, List.getElem_map]
        rw [hA_c, hB_c]
        exact hOrbitClose (orbs[c]'hc_orb)
      · let b := c - orbs.length
        have hb : b < C.bgCycles.length := by rw [hA_len] at hc; omega
        have hA_c : A.getD c [] = bgBase.getD b [] := by
          dsimp only [A, assembleCollarFrame]
          have hm : (orbs.map (assembleCollarOrbit j0 preStrand chFn)).length = orbs.length :=
            List.length_map _
          rw [getD_append_right _ bgBase [] (by omega), hm]
        have hB_c : B.getD c [] = bgRegPolys.getD b [] := by
          dsimp only [B, assembleCollarFrame]
          have hm : (orbs.map (assembleCollarOrbit j0 curledStrand chFn)).length = orbs.length :=
            List.length_map _
          rw [getD_append_right _ bgRegPolys [] (by omega), hm]
        rw [hA_c, hB_c]
        obtain ⟨hb_len, hb_dist⟩ := hBgProps b hb
        refine ⟨hb_len.trans (hBgBaseCompLen hb).symm, ?_⟩
        intro idx hidx
        rw [hBgBaseCompLen hb] at hidx
        exact lt_of_lt_of_le (hb_dist idx hidx) hε_le

    exact ⟨hB_len.trans hA_len.symm,
      fun c hc => (hFrameCompClose c hc).1,
      fun c hc idx hidx => (hFrameCompClose c hc).2 idx hidx⟩

