import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part07
import Submission.ConwayDiagram.ZeroHandle.Part128

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem cut2ea_disk_pushforward_seam_and_bdry_interp : ∀ (N₁ : ℕ) (tris_ann : List (CombTri N₁)) (cyc_m cyc_p : List (Fin N₁))
      (z_m : Fin (cyc_m.length + 1) → ℝ) (z_p : Fin (cyc_p.length + 1) → ℝ)
      (M L_m L_p : ℕ) (z_m_sd : Fin (L_m + 1) → ℝ) (z_p_sd zp_sh : Fin (L_p + 1) → ℝ)
      (k_shift : ℤ)
      (N_D : ℕ) (tris_D : List (Finset (Fin N_D))) (cyc_D : List (Fin N_D))
      (π_gl : (Fin N_D → ℝ) →ₗ[ℝ] (Fin N₁ → ℝ))
      (pTris₀ : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
      (Φ : ℝ × ℝ → (Fin N_D → ℝ))
      (hM : 4 ≤ M) (hLm : 3 ≤ L_m) (hLp : 3 ≤ L_p),
      z_m_sd (Fin.last L_m) = z_m_sd 0 + 1 →
      z_p_sd (Fin.last L_p) = z_p_sd 0 + 1 →
      (∀ s : Fin L_m, z_m_sd s.castSucc < z_m_sd s.succ) →
      (∀ j : Fin L_p, z_p_sd j.castSucc < z_p_sd j.succ) →
      (∀ j : Fin (L_p + 1), zp_sh j = z_p_sd j + (k_shift : ℝ)) →
      convexHull ℝ {q : ℝ × ℝ | q ∈ cut2eaParaPoly M L_m L_p z_m_sd zp_sh} =
        cut2eaFundSet (z_m_sd 0) (zp_sh 0) →
      IsCut2EAPeriodicCombDisk tris_ann cyc_m cyc_p z_m z_p
        M L_m L_p z_m_sd z_p_sd N_D tris_D cyc_D π_gl →
      ConvexDiskParamData N_D tris_D cyc_D (cut2eaParaPoly M L_m L_p z_m_sd zp_sh) pTris₀ Φ →
      let S_fund := cut2eaFundSet (z_m_sd 0) (zp_sh 0)
      let S_half := cut2eaHalfFundSet (z_m_sd 0) (zp_sh 0)
      let Ψ : ℝ × ℝ → (Fin N₁ → ℝ) := fun p => π_gl (Φ p)
      ContinuousOn Ψ S_fund ∧
      Ψ '' S_fund = surf2Carrier N₁ (tris_ann.map dTriFinset) ∧
      Set.InjOn Ψ S_half ∧
      (∀ x₀ ∈ Set.Icc (-(1 / 8 : ℝ)) (1 / 8),
        Ψ (x₀, cut2eaSeamLine (z_m_sd 0) (zp_sh 0) x₀) =
          Ψ (x₀, cut2eaSeamLine (z_m_sd 0) (zp_sh 0) x₀ + 1)) ∧
      (∀ v : Fin N₁, ∃ p ∈ S_half, Ψ p = Pi.single v (1 : ℝ)) ∧
      (∀ y ∈ Set.Icc (z_m_sd 0) (z_m_sd 0 + 1),
        ∃ (i : Fin cyc_m.length) (α : ℝ),
          α ∈ Set.Icc (0 : ℝ) 1 ∧
          Ψ (-(1 / 8 : ℝ), y) =
            (1 - α) • Pi.single (cyc_m[i.val]'i.isLt) (1 : ℝ) +
            α • Pi.single (cyc_m[(i.val + 1) % cyc_m.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) (1 : ℝ) ∧
          (QuotientAddGroup.mk y : AddCircle (1 : ℝ)) =
            QuotientAddGroup.mk ((1 - α) * z_m i.castSucc + α * z_m i.succ)) ∧
      (∀ y ∈ Set.Icc (zp_sh 0) (zp_sh 0 + 1),
        ∃ (i : Fin cyc_p.length) (α : ℝ),
          α ∈ Set.Icc (0 : ℝ) 1 ∧
          Ψ ((1 / 8 : ℝ), y) =
            (1 - α) • Pi.single (cyc_p[i.val]'i.isLt) (1 : ℝ) +
            α • Pi.single (cyc_p[(i.val + 1) % cyc_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) (1 : ℝ) ∧
          (QuotientAddGroup.mk y : AddCircle (1 : ℝ)) =
            QuotientAddGroup.mk ((1 - α) * z_p i.castSucc + α * z_p i.succ)) ∧
      (∃ (i₀ : Fin cyc_p.length) (α_A α_B : ℝ),
        0 ≤ α_A ∧ α_A < α_B ∧ α_B ≤ 1 ∧
        Ψ ((1 / 8 : ℝ), zp_sh 0) =
          (1 - α_A) • Pi.single (cyc_p[i₀.val]'i₀.isLt) (1 : ℝ) +
          α_A • Pi.single (cyc_p[(i₀.val + 1) % cyc_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₀.isLt))) (1 : ℝ) ∧
        Ψ ((1 / 8 : ℝ), (7 / 8 : ℝ) * zp_sh 0 + (1 / 8 : ℝ) * zp_sh ⟨1, by omega⟩) =
          (1 - α_B) • Pi.single (cyc_p[i₀.val]'i₀.isLt) (1 : ℝ) +
          α_B • Pi.single (cyc_p[(i₀.val + 1) % cyc_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₀.isLt))) (1 : ℝ)) :=
by
  intro N₁ tris_ann cyc_m cyc_p z_m z_p M L_m L_p z_m_sd z_p_sd zp_sh k_shift
    N_D tris_D cyc_D π_gl pTris₀ Φ hM hLm hLp
    hzm_per hzp_sd_per hzm_mono hzp_sd_mono hzp_sh hHull hDiskPer hConvData
    S_fund S_half Ψ
  set Q := cut2eaParaPoly M L_m L_p z_m_sd zp_sh with hQ_def
  rcases hDiskPer with
    ⟨_, _, _, hCycLen, _, _, hCarrierπ, hVertπ, _, hInjπ, hSN_π, hEast_π, hWest_π⟩
  rcases hConvData with
    ⟨hQLen, _, _, _, _, _, _, _, hContΦ_raw, hInjΦ_raw, hImgΦ_raw, _, _, hSegΦ⟩
  have hQLen_val : Q.length = 2 * M + L_p + L_m := hQLen.trans hCycLen
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
  have hzp_sh_per : zp_sh (Fin.last L_p) = zp_sh 0 + 1 := by
    rw [hzp_sh (Fin.last L_p), hzp_sh 0, hzp_sd_per]
    ring
  have hzp_sh_mono : ∀ j : Fin L_p, zp_sh j.castSucc < zp_sh j.succ := by
    intro j
    rw [hzp_sh j.castSucc, hzp_sh j.succ]
    linarith [hzp_sd_mono j]
  have hSeam_west : cut2eaSeamLine (z_m_sd 0) (zp_sh 0) (-(1 / 8 : ℝ)) = z_m_sd 0 := by
    dsimp only [cut2eaSeamLine]; ring
  have hSeam_east : cut2eaSeamLine (z_m_sd 0) (zp_sh 0) (1 / 8 : ℝ) = zp_sh 0 := by
    dsimp only [cut2eaSeamLine]; ring
  have hSeam_aff : ∀ x₁ x₂ α : ℝ,
      (1 - α) * cut2eaSeamLine (z_m_sd 0) (zp_sh 0) x₁ +
        α * cut2eaSeamLine (z_m_sd 0) (zp_sh 0) x₂ =
        cut2eaSeamLine (z_m_sd 0) (zp_sh 0) ((1 - α) * x₁ + α * x₂) := by
    intro x₁ x₂ α
    dsimp only [cut2eaSeamLine]; ring
  have hHullQ : convexHull ℝ {q : ℝ × ℝ | q ∈ Q} = S_fund := hHull
  have hContΦ : ContinuousOn Φ S_fund := hHullQ ▸ hContΦ_raw
  have hInjΦ : Set.InjOn Φ S_fund := hHullQ ▸ hInjΦ_raw
  have hImgΦ : Φ '' S_fund = surf2Carrier N_D tris_D := hHullQ ▸ hImgΦ_raw
  have hStd : ∀ w : Fin N_D, stdSimplexVert N_D w = Pi.single w (1 : ℝ) := by
    intro w; ext j; simp [stdSimplexVert, Pi.single_apply]
  have hgetEq : ∀ {L₁ L₂ : List (ℝ × ℝ)} (_hL : L₁ = L₂) (k : ℕ)
      (h₁ : k < L₁.length) (h₂ : k < L₂.length), L₁[k]'h₁ = L₂[k]'h₂ := by
    rintro _ _ rfl _ _ _
    rfl
  have hgetQ : ∀ (k₁ k₂ : ℕ) (h₁ : k₁ < Q.length) (h₂ : k₂ < Q.length),
      k₁ = k₂ → Q[k₁]'h₁ = Q[k₂]'h₂ := by
    rintro _ _ _ _ rfl; rfl
  have hgetCyc : ∀ (k₁ k₂ : ℕ) (h₁ : k₁ < cyc_D.length) (h₂ : k₂ < cyc_D.length),
      k₁ = k₂ → cyc_D[k₁]'h₁ = cyc_D[k₂]'h₂ := by
    rintro _ _ _ _ rfl; rfl

  
  have hContΨ : ContinuousOn Ψ S_fund :=
    (LinearMap.continuous_of_finiteDimensional π_gl).comp_continuousOn' hContΦ

  
  have hImgΨ : Ψ '' S_fund = surf2Carrier N₁ (tris_ann.map dTriFinset) := by
    dsimp only [Ψ]
    rw [← Set.image_image, hImgΦ, hCarrierπ]

  
  have ⟨hQ_S, hQ_E, hQ_N, hQ_W_top, hQ_W_bot⟩ :
      (∀ (r : ℕ), r ≤ M → ∀ (hr : r < Q.length),
        let x₀ : ℝ := -(1 / 8 : ℝ) + (r : ℝ) / (4 * (M : ℝ))
        Q[r]'hr = (x₀, cut2eaSeamLine (z_m_sd 0) (zp_sh 0) x₀)) ∧
      (∀ (k : Fin (L_p + 1)) (hk : M + k.val < Q.length),
        Q[M + k.val]'hk = ((1 / 8 : ℝ), zp_sh k)) ∧
      (∀ (r : ℕ), r ≤ M → ∀ (hr : M + L_p + r < Q.length),
        let x₀ : ℝ := (1 / 8 : ℝ) - (r : ℝ) / (4 * (M : ℝ))
        Q[M + L_p + r]'hr = (x₀, cut2eaSeamLine (z_m_sd 0) (zp_sh 0) x₀ + 1)) ∧
      (∀ (s : Fin L_m) (htQ : 2 * M + L_p + (L_m - 1 - s.val) < Q.length),
        Q[2 * M + L_p + (L_m - 1 - s.val)]'htQ = (-(1 / 8 : ℝ), z_m_sd s.succ)) ∧
      (∀ (s : Fin L_m) (hbQ : (2 * M + L_p + (L_m - s.val)) % cyc_D.length < Q.length),
        Q[(2 * M + L_p + (L_m - s.val)) % cyc_D.length]'hbQ =
          (-(1 / 8 : ℝ), z_m_sd s.castSucc)) := by
    let S_list : List (ℝ × ℝ) := (List.range M).map (fun r : ℕ =>
      let x₀ : ℝ := -(1 / 8 : ℝ) + (r : ℝ) / (4 * (M : ℝ))
      (x₀, cut2eaSeamLine (z_m_sd 0) (zp_sh 0) x₀))
    let E_list : List (ℝ × ℝ) := (List.finRange L_p).map (fun j : Fin L_p =>
      ((1 / 8 : ℝ), zp_sh j.castSucc))
    let N_list : List (ℝ × ℝ) := (List.range M).map (fun r : ℕ =>
      let x₀ : ℝ := (1 / 8 : ℝ) - (r : ℝ) / (4 * (M : ℝ))
      (x₀, cut2eaSeamLine (z_m_sd 0) (zp_sh 0) x₀ + 1))
    let W_list : List (ℝ × ℝ) := (List.finRange L_m).map (fun s : Fin L_m =>
      (-(1 / 8 : ℝ), z_m_sd ⟨L_m - s.val, by omega⟩))
    have hS_len : S_list.length = M := by simp [S_list]
    have hE_len : E_list.length = L_p := by simp [E_list]
    have hN_len : N_list.length = M := by simp [N_list]
    have hW_len : W_list.length = L_m := by simp [W_list]
    have hQ_eq : Q = S_list ++ (E_list ++ (N_list ++ W_list)) := by
      rw [hQ_def]
      simp only [cut2eaParaPoly, S_list, E_list, N_list, W_list, List.append_assoc]
    have hQ_S_lt : ∀ (r : ℕ) (hrM : r < M) (hr : r < Q.length),
        let x₀ : ℝ := -(1 / 8 : ℝ) + (r : ℝ) / (4 * (M : ℝ))
        Q[r]'hr = (x₀, cut2eaSeamLine (z_m_sd 0) (zp_sh 0) x₀) := by
      intro r hrM hr x₀
      have hr' : r < (S_list ++ (E_list ++ (N_list ++ W_list))).length := hQ_eq ▸ hr
      rw [hgetEq hQ_eq r hr hr', List.getElem_append_left (by omega)]
      simp [S_list, x₀]
    have hQ_E_lt : ∀ (r : ℕ) (hrLp : r < L_p) (hr : M + r < Q.length),
        Q[M + r]'hr = ((1 / 8 : ℝ), zp_sh ⟨r, by omega⟩) := by
      intro r hrLp hr
      have hr' : M + r < (S_list ++ (E_list ++ (N_list ++ W_list))).length := hQ_eq ▸ hr
      rw [hgetEq hQ_eq (M + r) hr hr', List.getElem_append_right (by omega)]
      have hrE : M + r - S_list.length < E_list.length := by omega
      rw [List.getElem_append_left hrE]
      have hE_get : E_list[M + r - S_list.length]'hrE = E_list[r]'(by omega) := by
        congr 1; omega
      rw [hE_get]
      simp only [E_list, List.getElem_map, List.getElem_finRange]
      congr 2
    have hQ_N_lt : ∀ (r : ℕ) (hrM : r < M) (hr : M + L_p + r < Q.length),
        let x₀ : ℝ := (1 / 8 : ℝ) - (r : ℝ) / (4 * (M : ℝ))
        Q[M + L_p + r]'hr = (x₀, cut2eaSeamLine (z_m_sd 0) (zp_sh 0) x₀ + 1) := by
      intro r hrM hr x₀
      have hr' : M + L_p + r < (S_list ++ (E_list ++ (N_list ++ W_list))).length := hQ_eq ▸ hr
      rw [hgetEq hQ_eq (M + L_p + r) hr hr',
          List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      have hrN : M + L_p + r - S_list.length - E_list.length < N_list.length := by omega
      rw [List.getElem_append_left hrN]
      have hN_get :
          N_list[M + L_p + r - S_list.length - E_list.length]'hrN = N_list[r]'(by omega) := by
        congr 1; omega
      rw [hN_get]
      simp [N_list, x₀]
    have hQ_W_lt : ∀ (r : ℕ) (hrLm : r < L_m) (hr : 2 * M + L_p + r < Q.length),
        Q[2 * M + L_p + r]'hr = (-(1 / 8 : ℝ), z_m_sd ⟨L_m - r, by omega⟩) := by
      intro r hrLm hr
      have hr' : 2 * M + L_p + r < (S_list ++ (E_list ++ (N_list ++ W_list))).length := hQ_eq ▸ hr
      rw [hgetEq hQ_eq (2 * M + L_p + r) hr hr',
          List.getElem_append_right (by omega), List.getElem_append_right (by omega),
          List.getElem_append_right (by omega)]
      have hW_get :
          W_list[2 * M + L_p + r - S_list.length - E_list.length - N_list.length]'(by
            simp only [List.length_append] at hr'; omega) = W_list[r]'(by omega) := by
        congr 1; omega
      rw [hW_get]
      simp only [W_list, List.getElem_map, List.getElem_finRange]
      congr 2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro r hr_le hr
      rcases lt_or_eq_of_le hr_le with hr_lt | rfl
      · exact hQ_S_lt r hr_lt hr
      · have hM0 : Q[r]'hr = Q[r + 0]'(by omega) := hgetQ _ _ _ _ (by omega)
        rw [hM0, hQ_E_lt 0 (by omega) (by omega)]
        have hx : -(1 / 8 : ℝ) + (r : ℝ) / (4 * (r : ℝ)) = 1 / 8 := by
          field_simp [hM_ne]; ring
        change ((1 / 8 : ℝ), zp_sh ⟨0, _⟩) =
          (-(1 / 8 : ℝ) + (r : ℝ) / (4 * (r : ℝ)),
           cut2eaSeamLine (z_m_sd 0) (zp_sh 0) (-(1 / 8 : ℝ) + (r : ℝ) / (4 * (r : ℝ))))
        rw [hx, hSeam_east]
        rfl
    · intro k hk
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ k.isLt) with hk_lt | hk_eq
      · exact hQ_E_lt k.val hk_lt hk
      · have hk_last : k = Fin.last L_p := Fin.ext hk_eq
        have hN0 : Q[M + k.val]'hk = Q[M + L_p + 0]'(by omega) := hgetQ _ _ _ _ (by omega)
        rw [hN0, hQ_N_lt 0 (by omega) (by omega)]
        have hx : (1 / 8 : ℝ) - ((0 : ℕ) : ℝ) / (4 * (M : ℝ)) = 1 / 8 := by norm_num
        change ((1 / 8 : ℝ) - ((0 : ℕ) : ℝ) / (4 * (M : ℝ)),
            cut2eaSeamLine (z_m_sd 0) (zp_sh 0)
              ((1 / 8 : ℝ) - ((0 : ℕ) : ℝ) / (4 * (M : ℝ))) + 1) =
          ((1 / 8 : ℝ), zp_sh k)
        rw [hx, hSeam_east, hk_last, hzp_sh_per]
    · intro r hr_le hr
      rcases lt_or_eq_of_le hr_le with hr_lt | rfl
      · exact hQ_N_lt r hr_lt hr
      · have hW0 : Q[r + L_p + r]'hr = Q[2 * r + L_p + 0]'(by omega) := hgetQ _ _ _ _ (by omega)
        rw [hW0, hQ_W_lt 0 (by omega) (by omega)]
        have hlast : (⟨L_m - 0, by omega⟩ : Fin (L_m + 1)) = Fin.last L_m := Fin.ext (by simp)
        have hx : (1 / 8 : ℝ) - (r : ℝ) / (4 * (r : ℝ)) = -(1 / 8 : ℝ) := by
          field_simp [hM_ne]; ring
        change (-(1 / 8 : ℝ), z_m_sd ⟨L_m - 0, _⟩) =
          ((1 / 8 : ℝ) - (r : ℝ) / (4 * (r : ℝ)),
           cut2eaSeamLine (z_m_sd 0) (zp_sh 0) ((1 / 8 : ℝ) - (r : ℝ) / (4 * (r : ℝ))) + 1)
        rw [hlast, hzm_per, hx, hSeam_west]
    · intro s htQ
      rw [hQ_W_lt (L_m - 1 - s.val) (by omega) htQ]
      congr 2
      ext
      dsimp
      omega
    · intro s hbQ
      by_cases hs0 : s.val = 0
      · have hbot_zero : (2 * M + L_p + (L_m - s.val)) % cyc_D.length = 0 := by
          rw [hs0, Nat.sub_zero, hCycLen, Nat.mod_self]
        have hcs0 : s.castSucc = 0 := Fin.ext hs0
        have h0Q : Q[(2 * M + L_p + (L_m - s.val)) % cyc_D.length]'hbQ = Q[0]'(by omega) :=
          hgetQ _ _ _ _ hbot_zero
        rw [h0Q, hQ_S_lt 0 (by omega) (by omega)]
        have hx : -(1 / 8 : ℝ) + ((0 : ℕ) : ℝ) / (4 * (M : ℝ)) = -(1 / 8 : ℝ) := by norm_num
        change (-(1 / 8 : ℝ) + ((0 : ℕ) : ℝ) / (4 * (M : ℝ)),
            cut2eaSeamLine (z_m_sd 0) (zp_sh 0)
              (-(1 / 8 : ℝ) + ((0 : ℕ) : ℝ) / (4 * (M : ℝ)))) =
          (-(1 / 8 : ℝ), z_m_sd s.castSucc)
        rw [hx, hSeam_west, hcs0]
      · have hs_pos : 0 < s.val := Nat.pos_of_ne_zero hs0
        have hbot_eq :
            (2 * M + L_p + (L_m - s.val)) % cyc_D.length = 2 * M + L_p + (L_m - s.val) :=
          Nat.mod_eq_of_lt (by omega)
        have hbotQ :
            Q[(2 * M + L_p + (L_m - s.val)) % cyc_D.length]'hbQ =
              Q[2 * M + L_p + (L_m - s.val)]'(by omega) :=
          hgetQ _ _ _ _ hbot_eq
        rw [hbotQ, hQ_W_lt (L_m - s.val) (by omega) (by omega)]
        congr 2
        ext
        dsimp
        omega
  clear hQ_def hHull hContΦ_raw hInjΦ_raw hImgΦ_raw
  clear_value Q

  
  have hΦ_South : ∀ (r : ℕ) (hr_lt : r < M) (hs0 : r < cyc_D.length) (hs1 : r + 1 < cyc_D.length)
      (α : ℝ), α ∈ Set.Icc (0 : ℝ) 1 →
      let x_r : ℝ := -(1 / 8 : ℝ) + (r : ℝ) / (4 * (M : ℝ))
      let x_r1 : ℝ := -(1 / 8 : ℝ) + ((r + 1 : ℕ) : ℝ) / (4 * (M : ℝ))
      let x₀ : ℝ := (1 - α) * x_r + α * x_r1
      Φ (x₀, cut2eaSeamLine (z_m_sd 0) (zp_sh 0) x₀) =
        (1 - α) • Pi.single (cyc_D[r]'hs0) (1 : ℝ) +
        α • Pi.single (cyc_D[r + 1]'hs1) (1 : ℝ) := by
    intro r hr_lt hs0 hs1 α hα x_r x_r1 x₀
    let i_S : Fin cyc_D.length := ⟨r, hs0⟩
    have hiS_mod : (i_S.val + 1) % cyc_D.length = r + 1 := Nat.mod_eq_of_lt hs1
    have hr0Q : r < Q.length := by omega
    have hr1Q : r + 1 < Q.length := by omega
    have hjSQ : (i_S.val + 1) % cyc_D.length < Q.length := by rw [hiS_mod]; exact hr1Q
    have hseg := hSegΦ i_S hr0Q hjSQ α hα
    rw [hgetQ _ (r + 1) hjSQ hr1Q hiS_mod,
        hgetCyc _ (r + 1) _ hs1 hiS_mod,
        hQ_S r (by omega) hr0Q, hQ_S (r + 1) (by omega) hr1Q,
        hStd, hStd] at hseg
    have hpt :
        (1 - α) • (x_r, cut2eaSeamLine (z_m_sd 0) (zp_sh 0) x_r) +
          α • (x_r1, cut2eaSeamLine (z_m_sd 0) (zp_sh 0) x_r1) =
          (x₀, cut2eaSeamLine (z_m_sd 0) (zp_sh 0) x₀) := by
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; rfl
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        exact hSeam_aff x_r x_r1 α
    rw [← hpt]
    exact hseg

  
  have hHalfSub : S_half ⊆ S_fund := by
    rintro p ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, le_of_lt h3, h4⟩
  have hMapsHalf : Set.MapsTo Φ S_half
      (surf2Carrier N_D tris_D \ cut2eaSouthBdrySet N_D cyc_D M) := by
    intro p hp
    have hp_fund : p ∈ S_fund := hHalfSub hp
    refine ⟨hImgΦ ▸ Set.mem_image_of_mem Φ hp_fund, ?_⟩
    rintro ⟨r, hs0, hs1, α, hr_lt, hα, hΦp_eq⟩
    let x_r : ℝ := -(1 / 8 : ℝ) + (r : ℝ) / (4 * (M : ℝ))
    let x_r1 : ℝ := -(1 / 8 : ℝ) + ((r + 1 : ℕ) : ℝ) / (4 * (M : ℝ))
    let x₀ : ℝ := (1 - α) * x_r + α * x_r1
    let q_S : ℝ × ℝ := (x₀, cut2eaSeamLine (z_m_sd 0) (zp_sh 0) x₀)
    have hxr_lo : -(1 / 8 : ℝ) ≤ x_r := by
      dsimp only [x_r]
      have hdiv : 0 ≤ (r : ℝ) / (4 * (M : ℝ)) :=
        div_nonneg (Nat.cast_nonneg r) (by positivity)
      linarith
    have hxr1_hi : x_r1 ≤ 1 / 8 := by
      dsimp only [x_r1]
      have hr1_le : ((r + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hr_lt
      have hdiv : ((r + 1 : ℕ) : ℝ) / (4 * (M : ℝ)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
    have hxr_le_xr1 : x_r ≤ x_r1 := by
      dsimp only [x_r, x_r1]
      have hlt_cast : (r : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ r
      have hdiv : (r : ℝ) / (4 * (M : ℝ)) ≤ ((r + 1 : ℕ) : ℝ) / (4 * (M : ℝ)) :=
        div_le_div_of_nonneg_right hlt_cast (by positivity)
      linarith
    have hx₀_lo : -(1 / 8 : ℝ) ≤ x₀ := by
      dsimp only [x₀]
      calc -(1 / 8 : ℝ) = (1 - α) * (-(1 / 8 : ℝ)) + α * (-(1 / 8 : ℝ)) := by ring
        _ ≤ (1 - α) * x_r + α * x_r1 :=
            add_le_add (mul_le_mul_of_nonneg_left hxr_lo (by linarith [hα.2]))
              (mul_le_mul_of_nonneg_left (le_trans hxr_lo hxr_le_xr1) hα.1)
    have hx₀_hi : x₀ ≤ 1 / 8 := by
      dsimp only [x₀]
      calc (1 - α) * x_r + α * x_r1
          ≤ (1 - α) * (1 / 8 : ℝ) + α * (1 / 8 : ℝ) :=
            add_le_add (mul_le_mul_of_nonneg_left (le_trans hxr_le_xr1 hxr1_hi) (by linarith [hα.2]))
              (mul_le_mul_of_nonneg_left hxr1_hi hα.1)
        _ = 1 / 8 := by ring
    have hqS_fund : q_S ∈ S_fund :=
      ⟨hx₀_lo, hx₀_hi, le_rfl, by linarith⟩
    have hΦ_eq : Φ q_S = Φ p :=
      (hΦ_South r hr_lt hs0 hs1 α hα).trans hΦp_eq.symm
    have hqp : q_S = p := hInjΦ hqS_fund hp_fund hΦ_eq
    have hp_gt : cut2eaSeamLine (z_m_sd 0) (zp_sh 0) p.1 < p.2 := hp.2.2.1
    rw [← hqp] at hp_gt
    exact lt_irrefl _ hp_gt
  have hInjHalfΨ : Set.InjOn Ψ S_half :=
    hInjπ.comp (hInjΦ.mono hHalfSub) hMapsHalf

  
  have hPerSN : ∀ x₀ ∈ Set.Icc (-(1 / 8 : ℝ)) (1 / 8),
      Ψ (x₀, cut2eaSeamLine (z_m_sd 0) (zp_sh 0) x₀) =
        Ψ (x₀, cut2eaSeamLine (z_m_sd 0) (zp_sh 0) x₀ + 1) := by
    intro x₀ hx₀
    let u : ℝ := 4 * (x₀ + 1 / 8) * (M : ℝ)
    have hu0 : 0 ≤ u := by
      dsimp only [u]
      exact mul_nonneg (by linarith [hx₀.1]) (le_of_lt hM_pos)
    have huM : u ≤ (M : ℝ) := by
      dsimp only [u]
      calc 4 * (x₀ + 1 / 8) * (M : ℝ)
          ≤ 1 * (M : ℝ) := mul_le_mul_of_nonneg_right (by linarith [hx₀.2]) (le_of_lt hM_pos)
        _ = (M : ℝ) := one_mul _
    let m : ℕ := (Int.floor u).toNat
    have hm_int : (m : ℤ) = Int.floor u := Int.toNat_of_nonneg (Int.floor_nonneg.mpr hu0)
    have hm_real : (m : ℝ) = (Int.floor u : ℝ) := by exact_mod_cast hm_int
    let r : ℕ := min (M - 1) m
    have hr_lt : r < M := by dsimp only [r]; omega
    let α : ℝ := u - (r : ℝ)
    have hα : α ∈ Set.Icc (0 : ℝ) 1 := by
      rcases le_or_gt m (M - 1) with hm_le | hm_gt
      · have hr_eq : r = m := min_eq_right hm_le
        dsimp only [α]
        rw [hr_eq, hm_real]
        exact ⟨by linarith [Int.floor_le u], by linarith [Int.lt_floor_add_one u]⟩
      · have hr_eq : r = M - 1 := min_eq_left (le_of_lt hm_gt)
        have hM_le_m : M ≤ m := by omega
        have hM_le_m_real : (M : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hM_le_m
        have hm_le_u : (m : ℝ) ≤ u := by rw [hm_real]; exact Int.floor_le u
        have hu_eq : u = (M : ℝ) := le_antisymm huM (le_trans hM_le_m_real hm_le_u)
        have hr_real : (r : ℝ) = (M : ℝ) - 1 := by
          rw [hr_eq, Nat.cast_sub (by omega : 1 ≤ M)]
          simp
        dsimp only [α]
        rw [hu_eq, hr_real]
        exact ⟨by linarith, by linarith⟩
    have hs0 : r < cyc_D.length := by omega
    have hs1 : r + 1 < cyc_D.length := by omega
    have hn0 : 2 * M + L_p - r < cyc_D.length := by omega
    have hn1 : 2 * M + L_p - r - 1 < cyc_D.length := by omega
    let x_r : ℝ := -(1 / 8 : ℝ) + (r : ℝ) / (4 * (M : ℝ))
    let x_r1 : ℝ := -(1 / 8 : ℝ) + ((r + 1 : ℕ) : ℝ) / (4 * (M : ℝ))
    have hx₀_comb : (1 - α) * x_r + α * x_r1 = x₀ := by
      dsimp only [x_r, x_r1, α, u]
      push_cast
      field_simp [hM_ne]
      ring
    have hΦ_S : Φ (x₀, cut2eaSeamLine (z_m_sd 0) (zp_sh 0) x₀) =
        (1 - α) • Pi.single (cyc_D[r]'hs0) (1 : ℝ) +
        α • Pi.single (cyc_D[r + 1]'hs1) (1 : ℝ) := by
      have hS := hΦ_South r hr_lt hs0 hs1 α hα
      dsimp only at hS
      change Φ ((1 - α) * x_r + α * x_r1,
          cut2eaSeamLine (z_m_sd 0) (zp_sh 0) ((1 - α) * x_r + α * x_r1)) = _ at hS
      rwa [hx₀_comb] at hS
    let i_N : Fin cyc_D.length := ⟨2 * M + L_p - r - 1, hn1⟩
    have hiN_val : i_N.val = 2 * M + L_p - r - 1 := rfl
    have hiN_mod : (i_N.val + 1) % cyc_D.length = 2 * M + L_p - r := by
      have hsucc : i_N.val + 1 = 2 * M + L_p - r := by dsimp [i_N]; omega
      rw [hsucc]
      exact Nat.mod_eq_of_lt hn0
    have hn1Q : 2 * M + L_p - r - 1 < Q.length := by omega
    have hn0Q : 2 * M + L_p - r < Q.length := by omega
    have hjNQ : (i_N.val + 1) % cyc_D.length < Q.length := by rw [hiN_mod]; exact hn0Q
    let β : ℝ := 1 - α
    have hβ : β ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
    have hsegN := hSegΦ i_N hn1Q hjNQ β hβ
    rw [hgetQ _ (2 * M + L_p - r - 1) hn1Q hn1Q hiN_val,
        hgetQ _ (2 * M + L_p - r) hjNQ hn0Q hiN_mod,
        hgetCyc _ (2 * M + L_p - r - 1) _ hn1 hiN_val,
        hgetCyc _ (2 * M + L_p - r) _ hn0 hiN_mod,
        hStd, hStd] at hsegN
    have hQn1 : Q[2 * M + L_p - r - 1]'hn1Q =
        (x_r1, cut2eaSeamLine (z_m_sd 0) (zp_sh 0) x_r1 + 1) := by
      have hidx : 2 * M + L_p - r - 1 = M + L_p + (M - 1 - r) := by omega
      rw [hgetQ _ (M + L_p + (M - 1 - r)) hn1Q (by omega) hidx,
          hQ_N (M - 1 - r) (by omega) (by omega)]
      have hx1 : (1 / 8 : ℝ) - ((M - 1 - r : ℕ) : ℝ) / (4 * (M : ℝ)) = x_r1 := by
        dsimp only [x_r1]
        rw [Nat.cast_sub (by omega : r ≤ M - 1), Nat.cast_sub (by omega : 1 ≤ M)]
        push_cast
        field_simp [hM_ne]
        ring
      change ((1 / 8 : ℝ) - ((M - 1 - r : ℕ) : ℝ) / (4 * (M : ℝ)),
          cut2eaSeamLine (z_m_sd 0) (zp_sh 0)
            ((1 / 8 : ℝ) - ((M - 1 - r : ℕ) : ℝ) / (4 * (M : ℝ))) + 1) = _
      rw [hx1]
    have hQn0 : Q[2 * M + L_p - r]'hn0Q =
        (x_r, cut2eaSeamLine (z_m_sd 0) (zp_sh 0) x_r + 1) := by
      have hidx : 2 * M + L_p - r = M + L_p + (M - r) := by omega
      rw [hgetQ _ (M + L_p + (M - r)) hn0Q (by omega) hidx,
          hQ_N (M - r) (by omega) (by omega)]
      have hx0 : (1 / 8 : ℝ) - ((M - r : ℕ) : ℝ) / (4 * (M : ℝ)) = x_r := by
        dsimp only [x_r]
        rw [Nat.cast_sub (by omega : r ≤ M)]
        field_simp [hM_ne]
        ring
      change ((1 / 8 : ℝ) - ((M - r : ℕ) : ℝ) / (4 * (M : ℝ)),
          cut2eaSeamLine (z_m_sd 0) (zp_sh 0)
            ((1 / 8 : ℝ) - ((M - r : ℕ) : ℝ) / (4 * (M : ℝ))) + 1) = _
      rw [hx0]
    have hptN :
        (1 - β) • (Q[2 * M + L_p - r - 1]'hn1Q) + β • (Q[2 * M + L_p - r]'hn0Q) =
          (x₀, cut2eaSeamLine (z_m_sd 0) (zp_sh 0) x₀ + 1) := by
      rw [hQn1, hQn0]
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, β]
        linarith [hx₀_comb]
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, β]
        have haff := hSeam_aff x_r x_r1 α
        rw [hx₀_comb] at haff
        linarith
    have hΦ_N : Φ (x₀, cut2eaSeamLine (z_m_sd 0) (zp_sh 0) x₀ + 1) =
        (1 - α) • Pi.single (cyc_D[2 * M + L_p - r]'hn0) (1 : ℝ) +
        α • Pi.single (cyc_D[2 * M + L_p - r - 1]'hn1) (1 : ℝ) := by
      rw [← hptN, hsegN]
      dsimp only [β]
      rw [sub_sub_cancel, add_comm]
    dsimp only [Ψ]
    rw [hΦ_S, hΦ_N]
    exact hSN_π r hr_lt hs0 hs1 hn0 hn1 α

  
  have hVertHalfΨ : ∀ v : Fin N₁, ∃ p ∈ S_half, Ψ p = Pi.single v (1 : ℝ) := by
    intro v
    obtain ⟨w, hw_verts, hπw⟩ := hVertπ v
    obtain ⟨f, hf_mem, hw_f⟩ := (Finset.mem_filter.mp hw_verts).2
    have hw_carr : Pi.single w (1 : ℝ) ∈ surf2Carrier N_D tris_D := by
      refine ⟨f, hf_mem, fun j => by by_cases h : j = w <;> simp [h],
        Fintype.sum_pi_single' w (1 : ℝ),
        fun j hj => Pi.single_eq_of_ne (by rintro rfl; exact hj hw_f) _⟩
    rw [← hImgΦ] at hw_carr
    rcases hw_carr with ⟨p₀, hp₀_fund, hΦp₀⟩
    have hΨp₀ : Ψ p₀ = Pi.single v (1 : ℝ) := by
      dsimp only [Ψ]
      rw [hΦp₀, hπw]
    rcases lt_or_eq_of_le hp₀_fund.2.2.1 with hlt | heq
    · exact ⟨p₀, ⟨hp₀_fund.1, hp₀_fund.2.1, hlt, hp₀_fund.2.2.2⟩, hΨp₀⟩
    · let p : ℝ × ℝ := (p₀.1, cut2eaSeamLine (z_m_sd 0) (zp_sh 0) p₀.1 + 1)
      have hp_half : p ∈ S_half :=
        ⟨hp₀_fund.1, hp₀_fund.2.1, by dsimp [p]; linarith, le_rfl⟩
      have hp₀_eq : (p₀.1, cut2eaSeamLine (z_m_sd 0) (zp_sh 0) p₀.1) = p₀ :=
        Prod.ext rfl heq
      refine ⟨p, hp_half, ?_⟩
      dsimp only [p]
      rw [← hPerSN p₀.1 ⟨hp₀_fund.1, hp₀_fund.2.1⟩, hp₀_eq, hΨp₀]

  
  have hFindSegL : ∀ (L : ℕ), 1 ≤ L → ∀ (z : Fin (L + 1) → ℝ),
      (∀ k : Fin L, z k.castSucc < z k.succ) →
      ∀ y ∈ Set.Icc (z 0) (z (Fin.last L)),
      ∃ (k : Fin L) (β : ℝ),
        β ∈ Set.Icc (0 : ℝ) 1 ∧ y = (1 - β) * z k.castSucc + β * z k.succ := by
    have hFindSeg : ∀ (n : ℕ) (z : Fin (n + 2) → ℝ),
        (∀ k : Fin (n + 1), z k.castSucc < z k.succ) →
        ∀ y ∈ Set.Icc (z 0) (z (Fin.last (n + 1))),
        ∃ (k : Fin (n + 1)) (β : ℝ),
          β ∈ Set.Icc (0 : ℝ) 1 ∧ y = (1 - β) * z k.castSucc + β * z k.succ := by
      intro n
      induction n with
      | zero =>
        intro z hmono y hy
        let k₀ : Fin 1 := 0
        have hk_cs : k₀.castSucc = (0 : Fin 2) := Fin.ext rfl
        have hk_sc : k₀.succ = Fin.last 1 := Fin.ext rfl
        have hlt : z 0 < z (Fin.last 1) := by
          simpa only [hk_cs, hk_sc] using hmono k₀
        have hpos : 0 < z (Fin.last 1) - z 0 := sub_pos.mpr hlt
        have hne : z (Fin.last 1) - z 0 ≠ 0 := ne_of_gt hpos
        let β : ℝ := (y - z 0) / (z (Fin.last 1) - z 0)
        have hβ0 : 0 ≤ β := div_nonneg (by linarith [hy.1]) (le_of_lt hpos)
        have hβ1 : β ≤ 1 := (div_le_one hpos).mpr (by linarith [hy.2])
        refine ⟨k₀, β, ⟨hβ0, hβ1⟩, ?_⟩
        rw [hk_cs, hk_sc]
        dsimp only [β]
        field_simp [hne]
        ring
      | succ n ih =>
        intro z hmono y hy
        let m_cut : Fin (n + 3) := (Fin.last (n + 1)).castSucc
        rcases le_or_gt y (z m_cut) with hle | hgt
        · let z' : Fin (n + 2) → ℝ := fun i => z i.castSucc
          have hmono' : ∀ i : Fin (n + 1), z' i.castSucc < z' i.succ := by
            intro i
            have heq : i.succ.castSucc = i.castSucc.succ := Fin.ext rfl
            dsimp only [z']
            rw [heq]
            exact hmono i.castSucc
          obtain ⟨k', β, hβ, hy_eq⟩ := ih z' hmono' y ⟨hy.1, hle⟩
          refine ⟨k'.castSucc, β, hβ, ?_⟩
          have heq : k'.castSucc.succ = k'.succ.castSucc := Fin.ext rfl
          rw [heq]
          exact hy_eq
        · let k : Fin (n + 2) := Fin.last (n + 1)
          have hk_cs : k.castSucc = m_cut := rfl
          have hk_sc : k.succ = Fin.last (n + 2) := Fin.ext rfl
          have hpos : 0 < z k.succ - z k.castSucc := sub_pos.mpr (hmono k)
          have hne : z k.succ - z k.castSucc ≠ 0 := ne_of_gt hpos
          let β : ℝ := (y - z k.castSucc) / (z k.succ - z k.castSucc)
          have hβ0 : 0 ≤ β := div_nonneg (by rw [hk_cs]; linarith) (le_of_lt hpos)
          have hβ1 : β ≤ 1 := (div_le_one hpos).mpr (by rw [hk_sc]; linarith [hy.2])
          refine ⟨k, β, ⟨hβ0, hβ1⟩, ?_⟩
          dsimp only [β]
          field_simp [hne]
          ring
    intro L hL
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hL
    exact hFindSeg n

  have hConv01 : ∀ {β α₀ α₁ : ℝ}, β ∈ Set.Icc (0 : ℝ) 1 →
      0 ≤ α₀ → α₀ < α₁ → α₁ ≤ 1 → (1 - β) * α₀ + β * α₁ ∈ Set.Icc (0 : ℝ) 1 := by
    intro β α₀ α₁ hβ h0 hlt h1
    refine ⟨add_nonneg (mul_nonneg (by linarith [hβ.2]) h0) (mul_nonneg hβ.1 (by linarith)), ?_⟩
    calc (1 - β) * α₀ + β * α₁
        ≤ (1 - β) * 1 + β * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by linarith [hβ.2]))
            (mul_le_mul_of_nonneg_left h1 hβ.1)
      _ = 1 := by ring

  
  have hWestΨ : ∀ y ∈ Set.Icc (z_m_sd 0) (z_m_sd 0 + 1),
      ∃ (i : Fin cyc_m.length) (α : ℝ),
        α ∈ Set.Icc (0 : ℝ) 1 ∧
        Ψ (-(1 / 8 : ℝ), y) =
          (1 - α) • Pi.single (cyc_m[i.val]'i.isLt) (1 : ℝ) +
          α • Pi.single (cyc_m[(i.val + 1) % cyc_m.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) (1 : ℝ) ∧
        (QuotientAddGroup.mk y : AddCircle (1 : ℝ)) =
          QuotientAddGroup.mk ((1 - α) * z_m i.castSucc + α * z_m i.succ) := by
    intro y hy
    have hy_last : y ∈ Set.Icc (z_m_sd 0) (z_m_sd (Fin.last L_m)) :=
      ⟨hy.1, by rw [hzm_per]; exact hy.2⟩
    obtain ⟨s, β, hβ, hy_eq⟩ := hFindSegL L_m (by omega) z_m_sd hzm_mono y hy_last
    let m_top := 2 * M + L_p + (L_m - 1 - s.val)
    let m_bot := (2 * M + L_p + (L_m - s.val)) % cyc_D.length
    have ht : m_top < cyc_D.length := by dsimp [m_top]; omega
    have hb : m_bot < cyc_D.length := Nat.mod_lt _ (by omega)
    have htQ : m_top < Q.length := by omega
    have hbQ : m_bot < Q.length := by omega
    let i_W : Fin cyc_D.length := ⟨m_top, ht⟩
    have hiW_mod : (i_W.val + 1) % cyc_D.length = m_bot := by
      have hsucc : i_W.val + 1 = 2 * M + L_p + (L_m - s.val) := by
        dsimp [i_W, m_top]; omega
      rw [hsucc]
    have hjWQ : (i_W.val + 1) % cyc_D.length < Q.length := by rw [hiW_mod]; exact hbQ
    let γ : ℝ := 1 - β
    have hγ : γ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hβ.2], by linarith [hβ.1]⟩
    have hsegW := hSegΦ i_W htQ hjWQ γ hγ
    rw [hgetQ _ m_bot hjWQ hbQ hiW_mod,
        hgetCyc _ m_bot _ hb hiW_mod,
        hQ_W_top s htQ, hQ_W_bot s hbQ,
        hStd, hStd] at hsegW
    have hptW :
        (1 - γ) • (-(1 / 8 : ℝ), z_m_sd s.succ) + γ • (-(1 / 8 : ℝ), z_m_sd s.castSucc) =
          (-(1 / 8 : ℝ), y) := by
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, γ]; ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, γ]; linarith [hy_eq]
    have hΦ_W : Φ (-(1 / 8 : ℝ), y) =
        (1 - β) • Pi.single (cyc_D[m_bot]'hb) (1 : ℝ) +
        β • Pi.single (cyc_D[m_top]'ht) (1 : ℝ) := by
      rw [← hptW, hsegW]
      dsimp only [γ, i_W]
      rw [sub_sub_cancel, add_comm]
    obtain ⟨i, α₀, α₁, hα₀_nn, hα₀₁_lt, hα₁_le, hW_β⟩ := hWest_π s ht hb
    obtain ⟨hπ_W, hz_W⟩ := hW_β β hβ
    let α : ℝ := (1 - β) * α₀ + β * α₁
    have hα : α ∈ Set.Icc (0 : ℝ) 1 := hConv01 hβ hα₀_nn hα₀₁_lt hα₁_le
    refine ⟨i, α, hα, ?_, ?_⟩
    · dsimp only [Ψ]
      rw [hΦ_W]
      exact hπ_W
    · rw [hy_eq]
      exact hz_W

  
  have hΦ_East : ∀ (j : Fin L_p) (hj0 : M + j.val < cyc_D.length)
      (hj1 : M + j.val + 1 < cyc_D.length) (β : ℝ), β ∈ Set.Icc (0 : ℝ) 1 →
      Φ ((1 / 8 : ℝ), (1 - β) * zp_sh j.castSucc + β * zp_sh j.succ) =
        (1 - β) • Pi.single (cyc_D[M + j.val]'hj0) (1 : ℝ) +
        β • Pi.single (cyc_D[M + j.val + 1]'hj1) (1 : ℝ) := by
    intro j hj0 hj1 β hβ
    let i_E : Fin cyc_D.length := ⟨M + j.val, hj0⟩
    have hiE_val : i_E.val = M + j.val := rfl
    have hiE_mod : (i_E.val + 1) % cyc_D.length = M + j.val + 1 := Nat.mod_eq_of_lt hj1
    have hj0Q : M + j.val < Q.length := by omega
    have hj1Q : M + j.val + 1 < Q.length := by omega
    have hjEQ : (i_E.val + 1) % cyc_D.length < Q.length := by rw [hiE_mod]; exact hj1Q
    have hsegE := hSegΦ i_E hj0Q hjEQ β hβ
    rw [hgetQ _ (M + j.val) hj0Q hj0Q hiE_val,
        hgetQ _ (M + j.val + 1) hjEQ hj1Q hiE_mod,
        hgetCyc _ (M + j.val) _ hj0 hiE_val,
        hgetCyc _ (M + j.val + 1) _ hj1 hiE_mod,
        hStd, hStd] at hsegE
    have hQE0 : Q[M + j.val]'hj0Q = ((1 / 8 : ℝ), zp_sh j.castSucc) :=
      hQ_E j.castSucc hj0Q
    have hjsucc_Q : M + j.succ.val < Q.length := by
      have : j.succ.val = j.val + 1 := rfl
      omega
    have hQE1 : Q[M + j.val + 1]'hj1Q = ((1 / 8 : ℝ), zp_sh j.succ) := by
      have hidx : M + j.val + 1 = M + j.succ.val := rfl
      rw [hgetQ _ (M + j.succ.val) hj1Q hjsucc_Q hidx]
      exact hQ_E j.succ hjsucc_Q
    have hptE :
        (1 - β) • (Q[M + j.val]'hj0Q) + β • (Q[M + j.val + 1]'hj1Q) =
          ((1 / 8 : ℝ), (1 - β) * zp_sh j.castSucc + β * zp_sh j.succ) := by
      rw [hQE0, hQE1]
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    rw [← hptE]
    exact hsegE

  
  have hEastΨ : ∀ y ∈ Set.Icc (zp_sh 0) (zp_sh 0 + 1),
      ∃ (i : Fin cyc_p.length) (α : ℝ),
        α ∈ Set.Icc (0 : ℝ) 1 ∧
        Ψ ((1 / 8 : ℝ), y) =
          (1 - α) • Pi.single (cyc_p[i.val]'i.isLt) (1 : ℝ) +
          α • Pi.single (cyc_p[(i.val + 1) % cyc_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) (1 : ℝ) ∧
        (QuotientAddGroup.mk y : AddCircle (1 : ℝ)) =
          QuotientAddGroup.mk ((1 - α) * z_p i.castSucc + α * z_p i.succ) := by
    intro y hy
    have hy_last : y ∈ Set.Icc (zp_sh 0) (zp_sh (Fin.last L_p)) :=
      ⟨hy.1, by rw [hzp_sh_per]; exact hy.2⟩
    obtain ⟨j, β, hβ, hy_eq⟩ := hFindSegL L_p (by omega) zp_sh hzp_sh_mono y hy_last
    have hj0 : M + j.val < cyc_D.length := by omega
    have hj1 : M + j.val + 1 < cyc_D.length := by omega
    obtain ⟨i, α₀, α₁, hα₀_nn, hα₀₁_lt, hα₁_le, hE_β⟩ := hEast_π j hj0 hj1
    obtain ⟨hπ_E, hz_E⟩ := hE_β β hβ
    let α : ℝ := (1 - β) * α₀ + β * α₁
    have hα : α ∈ Set.Icc (0 : ℝ) 1 := hConv01 hβ hα₀_nn hα₀₁_lt hα₁_le
    refine ⟨i, α, hα, ?_, ?_⟩
    · dsimp only [Ψ]
      rw [hy_eq, hΦ_East j hj0 hj1 β hβ]
      exact hπ_E
    · have hy_sh : y = ((1 - β) * z_p_sd j.castSucc + β * z_p_sd j.succ) + (k_shift : ℝ) := by
        rw [hy_eq, hzp_sh j.castSucc, hzp_sh j.succ]
        ring
      have hk0 : (QuotientAddGroup.mk (k_shift : ℝ) : AddCircle (1 : ℝ)) = 0 :=
        (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨k_shift, by simp⟩
      rw [hy_sh, QuotientAddGroup.mk_add, hk0, add_zero]
      exact hz_E

  
  have hAnchorΨ : ∃ (i₀ : Fin cyc_p.length) (α_A α_B : ℝ),
      0 ≤ α_A ∧ α_A < α_B ∧ α_B ≤ 1 ∧
      Ψ ((1 / 8 : ℝ), zp_sh 0) =
        (1 - α_A) • Pi.single (cyc_p[i₀.val]'i₀.isLt) (1 : ℝ) +
        α_A • Pi.single (cyc_p[(i₀.val + 1) % cyc_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₀.isLt))) (1 : ℝ) ∧
      Ψ ((1 / 8 : ℝ), (7 / 8 : ℝ) * zp_sh 0 + (1 / 8 : ℝ) * zp_sh ⟨1, by omega⟩) =
        (1 - α_B) • Pi.single (cyc_p[i₀.val]'i₀.isLt) (1 : ℝ) +
        α_B • Pi.single (cyc_p[(i₀.val + 1) % cyc_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₀.isLt))) (1 : ℝ) := by
    let j₀ : Fin L_p := ⟨0, by omega⟩
    have hj₀_cs : j₀.castSucc = (0 : Fin (L_p + 1)) := Fin.ext rfl
    have hj₀_sc : j₀.succ = (⟨1, by omega⟩ : Fin (L_p + 1)) := Fin.ext rfl
    have hj0 : M + j₀.val < cyc_D.length := by dsimp [j₀]; omega
    have hj1 : M + j₀.val + 1 < cyc_D.length := by dsimp [j₀]; omega
    obtain ⟨i₀, α₀, α₁, hα₀_nn, hα₀₁_lt, hα₁_le, hE₀⟩ := hEast_π j₀ hj0 hj1
    let α_A : ℝ := α₀
    let α_B : ℝ := (7 / 8 : ℝ) * α₀ + (1 / 8 : ℝ) * α₁
    refine ⟨i₀, α_A, α_B, hα₀_nn, by dsimp [α_A, α_B]; linarith,
      by dsimp [α_B]; linarith, ?_, ?_⟩
    · have hβ0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
      have h0 := (hE₀ 0 hβ0).1
      have hΦ0 := hΦ_East j₀ hj0 hj1 0 hβ0
      rw [hj₀_cs, hj₀_sc] at hΦ0
      have hyA : (1 - (0 : ℝ)) * zp_sh 0 + (0 : ℝ) * zp_sh ⟨1, by omega⟩ = zp_sh 0 := by ring
      have hαA : (1 - (0 : ℝ)) * α₀ + (0 : ℝ) * α₁ = α_A := by dsimp [α_A]; ring
      rw [hyA] at hΦ0
      dsimp only [Ψ]
      rw [hΦ0, h0]
      simp only [hαA]
    · have hβ8 : (1 / 8 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      have h8 := (hE₀ (1 / 8) hβ8).1
      have hΦ8 := hΦ_East j₀ hj0 hj1 (1 / 8) hβ8
      rw [hj₀_cs, hj₀_sc] at hΦ8
      have hyB : (1 - (1 / 8 : ℝ)) * zp_sh 0 + (1 / 8 : ℝ) * zp_sh ⟨1, by omega⟩ =
          (7 / 8 : ℝ) * zp_sh 0 + (1 / 8 : ℝ) * zp_sh ⟨1, by omega⟩ := by ring
      have hαB : (1 - (1 / 8 : ℝ)) * α₀ + (1 / 8 : ℝ) * α₁ = α_B := by dsimp [α_B]; ring
      rw [hyB] at hΦ8
      dsimp only [Ψ]
      rw [hΦ8, h8]
      simp only [hαB]

  exact ⟨hContΨ, hImgΨ, hInjHalfΨ, hPerSN, hVertHalfΨ, hWestΨ, hEastΨ, hAnchorΨ⟩


theorem cut2ea_pa_uniform_pos_annulus_ori : ∀ (N₁ : ℕ) (tris_ann : List (CombTri N₁)) (cyc_m cyc_p : List (Fin N₁))
      (zm0 zp0_sh : ℝ) (Q_fine : List (ℝ × ℝ))
      (mTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
      (Ψ : ℝ × ℝ → (Fin N₁ → ℝ))
      (A_east B_east : ℝ × ℝ) (i₀ : Fin cyc_p.length) (α_A α_B : ℝ),
      let S_fund := cut2eaFundSet zm0 zp0_sh
      let S_half := cut2eaHalfFundSet zm0 zp0_sh
      IsCut2EOriAnnulus2 N₁ tris_ann cyc_m cyc_p →
      3 ≤ Q_fine.length →
      convexHull ℝ {q : ℝ × ℝ | q ∈ Q_fine} = S_fund →
      IsConformingPolyTri2D Q_fine mTris →
      Set.InjOn Ψ S_half →
      (∀ v : Fin N₁, ∃ p ∈ S_half, Ψ p = Pi.single v (1 : ℝ)) →
      (∀ T ∈ mTris,
        (∃ A : (ℝ × ℝ) →ᵃ[ℝ] (Fin N₁ → ℝ), Set.EqOn Ψ A (triHull2D T)) ∧
        Set.InjOn Ψ (triHull2D T) ∧
        (∃ σ ∈ tris_ann, ∀ q ∈ tri2Verts T, Ψ q ∈ zhSimplexCarrier N₁ (dTriFinset σ))) →
      (A_east, B_east) ∈ polyDirEdges Q_fine →
      0 ≤ α_A → α_A < α_B → α_B ≤ 1 →
      Ψ A_east =
        (1 - α_A) • Pi.single (cyc_p[i₀.val]'i₀.isLt) (1 : ℝ) +
        α_A • Pi.single (cyc_p[(i₀.val + 1) % cyc_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₀.isLt))) (1 : ℝ) →
      Ψ B_east =
        (1 - α_B) • Pi.single (cyc_p[i₀.val]'i₀.isLt) (1 : ℝ) +
        α_B • Pi.single (cyc_p[(i₀.val + 1) % cyc_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₀.isLt))) (1 : ℝ) →
      (∀ v : Fin N₁, ∃ T ∈ mTris, ∃ q ∈ tri2Verts T, q ∈ S_half ∧ Ψ q = Pi.single v (1 : ℝ)) ∧
      (∀ T ∈ mTris,
        (∃ A : (ℝ × ℝ) →ᵃ[ℝ] (Fin N₁ → ℝ), Set.EqOn Ψ A (triHull2D T)) ∧
        (∃ σ ∈ tris_ann,
          (∀ q ∈ tri2Verts T, Ψ q ∈ zhSimplexCarrier N₁ (dTriFinset σ)) ∧
          let p0 := Ψ T.1
          let p1 := Ψ T.2.1
          let p2 := Ψ T.2.2
          0 < det2D (p1 σ.2.1 - p0 σ.2.1, p1 σ.2.2 - p0 σ.2.2)
                    (p2 σ.2.1 - p0 σ.2.1, p2 σ.2.2 - p0 σ.2.2))) :=
by
  intro N₁ tris_ann cyc_m cyc_p zm0 zp0_sh Q_fine mTris Ψ A_east B_east i₀ α_A α_B
    S_fund S_half hAnn _h3Q hHull hConf hInjHalf hVertHalf hTriΨ heEast
    hαA_nn hαAB_lt hαB_le hΨ_A hΨ_B
  classical
  rcases hAnn with
    ⟨hN₁, _, hF_nodup, hTri_dist, _, _, _, h3_cycp, _, hcycp_nodup, _, hDir_nodup, hBdry_dir, _⟩
  rcases hConf with ⟨hDetPos, hVertsNe, hHullInter, _, hCovQ, _, hPermEdges⟩
  have hCovFund : S_fund = {p : ℝ × ℝ | ∃ T ∈ mTris, p ∈ triHull2D T} :=
    hHull.symm.trans hCovQ

  
  have hMemV0 : ∀ T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ), T.1 ∈ tri2Verts T := fun _ => Or.inl rfl
  have hMemV1 : ∀ T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ), T.2.1 ∈ tri2Verts T :=
    fun _ => Or.inr (Or.inl rfl)
  have hMemV2 : ∀ T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ), T.2.2 ∈ tri2Verts T :=
    fun _ => Or.inr (Or.inr rfl)

  have hFinsetPerm : ∀ {α : Type} [DecidableEq α] (a b c : α),
      ({a, b, c} : Finset α) = {b, c, a} ∧
      ({a, b, c} : Finset α) = {c, a, b} ∧
      ({a, b, c} : Finset α) = {a, c, b} ∧
      ({a, b, c} : Finset α) = {b, a, c} ∧
      ({a, b, c} : Finset α) = {c, b, a} := by
    intro α _ a b c
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      (ext x; simp only [Finset.mem_insert, Finset.mem_singleton];
       constructor <;> rintro (rfl | rfl | rfl) <;> simp only [true_or, or_true])

  have hSetPerm : ∀ {α : Type} (a b c : α),
      ({a, b, c} : Set α) = {b, c, a} ∧
      ({a, b, c} : Set α) = {c, a, b} ∧
      ({a, b, c} : Set α) = {a, c, b} ∧
      ({a, b, c} : Set α) = {b, a, c} ∧
      ({a, b, c} : Set α) = {c, b, a} := by
    intro α a b c
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      (ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff];
       constructor <;> rintro (rfl | rfl | rfl) <;> simp only [true_or, or_true])

  
  let G : ℝ × ℝ → ℝ × ℝ := fun u => (u.1, cut2eaSeamLine zm0 zp0_sh u.1 + u.2)
  let G_inv : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, p.2 - cut2eaSeamLine zm0 zp0_sh p.1)
  let R_open : Set (ℝ × ℝ) :=
    {u : ℝ × ℝ | -(1 / 8 : ℝ) < u.1 ∧ u.1 < 1 / 8 ∧ 0 < u.2 ∧ u.2 < 1}
  let U_fund : Set (ℝ × ℝ) := {p : ℝ × ℝ | G_inv p ∈ R_open}

  have hG_left : ∀ u : ℝ × ℝ, G_inv (G u) = u := fun u => by
    ext
    · rfl
    · dsimp only [G, G_inv]; ring
  have hG_right : ∀ p : ℝ × ℝ, G (G_inv p) = p := fun p => by
    ext
    · rfl
    · dsimp only [G, G_inv]; ring
  have hContG : Continuous G := by
    refine continuous_fst.prodMk ?_
    unfold cut2eaSeamLine
    exact (((continuous_const.mul (continuous_const.sub continuous_fst)).mul continuous_const).add
      ((continuous_const.mul (continuous_fst.add continuous_const)).mul continuous_const)).add
      continuous_snd
  have hGinv_det : ∀ q₀ q₁ q₂ : ℝ × ℝ,
      det2D (G_inv q₁ - G_inv q₀) (G_inv q₂ - G_inv q₀) = det2D (q₁ - q₀) (q₂ - q₀) := by
    intro q₀ q₁ q₂
    dsimp only [G_inv, cut2eaSeamLine, det2D, Prod.fst_sub, Prod.snd_sub]
    ring
  have hGinv_bary : ∀ (q₀ q₁ q₂ : ℝ × ℝ) (w₀ w₁ w₂ : ℝ), w₀ + w₁ + w₂ = 1 →
      G_inv (w₀ • q₀ + w₁ • q₁ + w₂ • q₂) =
        w₀ • G_inv q₀ + w₁ • G_inv q₁ + w₂ • G_inv q₂ := by
    intro q₀ q₁ q₂ w₀ w₁ w₂ hw
    have hw₀ : w₀ = 1 - w₁ - w₂ := by linarith only [hw]
    subst hw₀
    ext
    · change (1 - w₁ - w₂) * q₀.1 + w₁ * q₁.1 + w₂ * q₂.1 =
        (1 - w₁ - w₂) * q₀.1 + w₁ * q₁.1 + w₂ * q₂.1
      rfl
    · change ((1 - w₁ - w₂) * q₀.2 + w₁ * q₁.2 + w₂ * q₂.2) -
        cut2eaSeamLine zm0 zp0_sh ((1 - w₁ - w₂) * q₀.1 + w₁ * q₁.1 + w₂ * q₂.1) =
        (1 - w₁ - w₂) * (q₀.2 - cut2eaSeamLine zm0 zp0_sh q₀.1) +
        w₁ * (q₁.2 - cut2eaSeamLine zm0 zp0_sh q₁.1) +
        w₂ * (q₂.2 - cut2eaSeamLine zm0 zp0_sh q₂.1)
      dsimp only [cut2eaSeamLine]
      ring
  have hHalf_sub_fund : S_half ⊆ S_fund := by
    intro p hp
    exact ⟨hp.1, hp.2.1, le_of_lt hp.2.2.1, hp.2.2.2⟩
  have hU_sub_half : U_fund ⊆ S_half := by
    intro p hp
    rcases hp with ⟨h1, h2, h3, h4⟩
    dsimp only [G_inv] at h1 h2 h3 h4
    exact ⟨le_of_lt h1, le_of_lt h2, by linarith only [h3], by linarith only [h4]⟩
  have hVertInFund : ∀ T ∈ mTris, ∀ q ∈ tri2Verts T, q ∈ S_fund := by
    intro T hT q hq
    rw [hCovFund]
    exact ⟨T, hT, subset_convexHull ℝ (tri2Verts T) hq⟩
  have hStrictInU : ∀ (q₀ q₁ q₂ : ℝ × ℝ) (w₀ w₁ w₂ : ℝ),
      q₀ ∈ S_fund → q₁ ∈ S_fund → q₂ ∈ S_fund →
      0 < det2D (q₁ - q₀) (q₂ - q₀) →
      0 < w₀ → 0 < w₁ → 0 < w₂ → w₀ + w₁ + w₂ = 1 →
      w₀ • q₀ + w₁ • q₁ + w₂ • q₂ ∈ U_fund := by
    intro q₀ q₁ q₂ w₀ w₁ w₂ hq₀ hq₁ hq₂ hDet hw₀ hw₁ hw₂ hw_sum
    have h1D : ∀ (a₀ a₁ a₂ B : ℝ),
        B ≤ a₀ → B ≤ a₁ → B ≤ a₂ → ¬ (a₀ = B ∧ a₁ = B ∧ a₂ = B) →
        B < w₀ * a₀ + w₁ * a₁ + w₂ * a₂ := by
      intro a₀ a₁ a₂ B h0 h1 h2 hnot
      by_contra hle
      have hcomb : w₀ * (a₀ - B) + w₁ * (a₁ - B) + w₂ * (a₂ - B) ≤ 0 := by
        calc w₀ * (a₀ - B) + w₁ * (a₁ - B) + w₂ * (a₂ - B)
            = (w₀ * a₀ + w₁ * a₁ + w₂ * a₂) - (w₀ + w₁ + w₂) * B := by ring
          _ ≤ B - 1 * B := by rw [hw_sum]; linarith only [hle]
          _ = 0 := by ring
      have ht0 : 0 ≤ w₀ * (a₀ - B) := mul_nonneg (le_of_lt hw₀) (sub_nonneg.mpr h0)
      have ht1 : 0 ≤ w₁ * (a₁ - B) := mul_nonneg (le_of_lt hw₁) (sub_nonneg.mpr h1)
      have ht2 : 0 ≤ w₂ * (a₂ - B) := mul_nonneg (le_of_lt hw₂) (sub_nonneg.mpr h2)
      have he0 : a₀ = B := by
        have hz : w₀ * (a₀ - B) = 0 := by linarith only [hcomb, ht0, ht1, ht2]
        linarith only [(mul_eq_zero.mp hz).resolve_left (ne_of_gt hw₀)]
      have he1 : a₁ = B := by
        have hz : w₁ * (a₁ - B) = 0 := by linarith only [hcomb, ht0, ht1, ht2]
        linarith only [(mul_eq_zero.mp hz).resolve_left (ne_of_gt hw₁)]
      have he2 : a₂ = B := by
        have hz : w₂ * (a₂ - B) = 0 := by linarith only [hcomb, ht0, ht1, ht2]
        linarith only [(mul_eq_zero.mp hz).resolve_left (ne_of_gt hw₂)]
      exact hnot ⟨he0, he1, he2⟩
    let u₀ := G_inv q₀
    let u₁ := G_inv q₁
    let u₂ := G_inv q₂
    have hu_det : 0 < det2D (u₁ - u₀) (u₂ - u₀) := by
      dsimp only [u₀, u₁, u₂]; rwa [hGinv_det]
    have hnot_x : ∀ c : ℝ, ¬ (u₀.1 = c ∧ u₁.1 = c ∧ u₂.1 = c) := by
      rintro c ⟨e0, e1, e2⟩
      have hd0 : det2D (u₁ - u₀) (u₂ - u₀) = 0 := by
        change (u₁.1 - u₀.1) * (u₂.2 - u₀.2) - (u₁.2 - u₀.2) * (u₂.1 - u₀.1) = 0
        rw [e0, e1, e2]; ring
      linarith only [hu_det, hd0]
    have hnot_y : ∀ c : ℝ, ¬ (u₀.2 = c ∧ u₁.2 = c ∧ u₂.2 = c) := by
      rintro c ⟨e0, e1, e2⟩
      have hd0 : det2D (u₁ - u₀) (u₂ - u₀) = 0 := by
        change (u₁.1 - u₀.1) * (u₂.2 - u₀.2) - (u₁.2 - u₀.2) * (u₂.1 - u₀.1) = 0
        rw [e0, e1, e2]; ring
      linarith only [hu_det, hd0]
    rcases hq₀ with ⟨hq₀_lo, hq₀_hi, hq₀_s, hq₀_n⟩
    rcases hq₁ with ⟨hq₁_lo, hq₁_hi, hq₁_s, hq₁_n⟩
    rcases hq₂ with ⟨hq₂_lo, hq₂_hi, hq₂_s, hq₂_n⟩
    change G_inv (w₀ • q₀ + w₁ • q₁ + w₂ • q₂) ∈ R_open
    rw [hGinv_bary q₀ q₁ q₂ w₀ w₁ w₂ hw_sum]
    change -(1 / 8 : ℝ) < w₀ * u₀.1 + w₁ * u₁.1 + w₂ * u₂.1 ∧
      w₀ * u₀.1 + w₁ * u₁.1 + w₂ * u₂.1 < 1 / 8 ∧
      0 < w₀ * u₀.2 + w₁ * u₁.2 + w₂ * u₂.2 ∧
      w₀ * u₀.2 + w₁ * u₁.2 + w₂ * u₂.2 < 1
    refine ⟨h1D u₀.1 u₁.1 u₂.1 (-(1 / 8)) hq₀_lo hq₁_lo hq₂_lo (hnot_x _), ?_,
      h1D u₀.2 u₁.2 u₂.2 0 (by dsimp only [u₀, G_inv]; linarith only [hq₀_s])
        (by dsimp only [u₁, G_inv]; linarith only [hq₁_s])
        (by dsimp only [u₂, G_inv]; linarith only [hq₂_s]) (hnot_y 0), ?_⟩
    · have hhi := h1D (-u₀.1) (-u₁.1) (-u₂.1) (-(1 / 8))
        (by dsimp only [u₀, G_inv]; linarith only [hq₀_hi])
        (by dsimp only [u₁, G_inv]; linarith only [hq₁_hi])
        (by dsimp only [u₂, G_inv]; linarith only [hq₂_hi])
        (fun ⟨e0, e1, e2⟩ => hnot_x (1 / 8)
          ⟨by linarith only [e0], by linarith only [e1], by linarith only [e2]⟩)
      linarith only [hhi]
    · have hhi := h1D (-u₀.2) (-u₁.2) (-u₂.2) (-1)
        (by dsimp only [u₀, G_inv]; linarith only [hq₀_n])
        (by dsimp only [u₁, G_inv]; linarith only [hq₁_n])
        (by dsimp only [u₂, G_inv]; linarith only [hq₂_n])
        (fun ⟨e0, e1, e2⟩ => hnot_y 1
          ⟨by linarith only [e0], by linarith only [e1], by linarith only [e2]⟩)
      linarith only [hhi]

  
  have hConv3 : ∀ {E : Type} [AddCommGroup E] [Module ℝ E] {S : Set E},
      Convex ℝ S → ∀ x₀ ∈ S, ∀ x₁ ∈ S, ∀ x₂ ∈ S,
      ∀ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ → 0 ≤ w₁ → 0 ≤ w₂ → w₀ + w₁ + w₂ = 1 →
      w₀ • x₀ + w₁ • x₁ + w₂ • x₂ ∈ S := by
    intro E _ _ S hC x₀ hx₀ x₁ hx₁ x₂ hx₂ w₀ w₁ w₂ hw₀ hw₁ hw₂ hw_sum
    by_cases h12 : w₁ + w₂ = 0
    · have hw₁0 : w₁ = 0 := by linarith only [hw₁, hw₂, h12]
      have hw₂0 : w₂ = 0 := by linarith only [hw₁, hw₂, h12]
      have hw₀1 : w₀ = 1 := by linarith only [hw_sum, hw₁0, hw₂0]
      subst hw₀1 hw₁0 hw₂0
      simp only [one_smul, zero_smul, add_zero]
      exact hx₀
    · have h12_pos : 0 < w₁ + w₂ := lt_of_le_of_ne (by linarith only [hw₁, hw₂]) (Ne.symm h12)
      let u₁ : ℝ := w₁ / (w₁ + w₂)
      let u₂ : ℝ := w₂ / (w₁ + w₂)
      have hu₁ : 0 ≤ u₁ := div_nonneg hw₁ (le_of_lt h12_pos)
      have hu₂ : 0 ≤ u₂ := div_nonneg hw₂ (le_of_lt h12_pos)
      have hu_sum : u₁ + u₂ = 1 := by
        dsimp only [u₁, u₂]; rw [← add_div, div_self h12]
      have hy : u₁ • x₁ + u₂ • x₂ ∈ S := hC hx₁ hx₂ hu₁ hu₂ hu_sum
      have hz : w₀ • x₀ + (w₁ + w₂) • (u₁ • x₁ + u₂ • x₂) ∈ S :=
        hC hx₀ hy hw₀ (le_of_lt h12_pos) (by linarith only [hw_sum])
      have heq : (w₁ + w₂) • (u₁ • x₁ + u₂ • x₂) = w₁ • x₁ + w₂ • x₂ := by
        dsimp only [u₁, u₂]
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h12, mul_div_cancel₀ _ h12]
      rwa [heq, ← add_assoc] at hz

  have hBaryMemHull : ∀ (q₀ q₁ q₂ : ℝ × ℝ) (w₀ w₁ w₂ : ℝ),
      0 ≤ w₀ → 0 ≤ w₁ → 0 ≤ w₂ → w₀ + w₁ + w₂ = 1 →
      w₀ • q₀ + w₁ • q₁ + w₂ • q₂ ∈ triHull2D (q₀, q₁, q₂) := by
    intro q₀ q₁ q₂ w₀ w₁ w₂ hw₀ hw₁ hw₂ hw_sum
    exact hConv3 (convex_convexHull ℝ _)
      q₀ (subset_convexHull ℝ _ (hMemV0 (q₀, q₁, q₂)))
      q₁ (subset_convexHull ℝ _ (hMemV1 (q₀, q₁, q₂)))
      q₂ (subset_convexHull ℝ _ (hMemV2 (q₀, q₁, q₂)))
      w₀ w₁ w₂ hw₀ hw₁ hw₂ hw_sum

  have hHullToBary : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (p : ℝ × ℝ),
      p ∈ triHull2D T →
      ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
        p = w₀ • T.1 + w₁ • T.2.1 + w₂ • T.2.2 := by
    intro T p hp
    let B : Set (ℝ × ℝ) := {x | ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧
      w₀ + w₁ + w₂ = 1 ∧ x = w₀ • T.1 + w₁ • T.2.1 + w₂ • T.2.2}
    have hSub : ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) ⊆ B := by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by norm_num, by simp only [one_smul, zero_smul, add_zero]⟩
      · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by norm_num, by simp only [one_smul, zero_smul, zero_add, add_zero]⟩
      · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by norm_num, by simp only [one_smul, zero_smul, zero_add]⟩
    have hConvB : Convex ℝ B := by
      rintro x ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hw, rfl⟩
        y ⟨u₀, u₁, u₂, hu₀, hu₁, hu₂, hu, rfl⟩ a b ha hb hab
      refine ⟨a * w₀ + b * u₀, a * w₁ + b * u₁, a * w₂ + b * u₂,
        add_nonneg (mul_nonneg ha hw₀) (mul_nonneg hb hu₀),
        add_nonneg (mul_nonneg ha hw₁) (mul_nonneg hb hu₁),
        add_nonneg (mul_nonneg ha hw₂) (mul_nonneg hb hu₂),
        by calc (a * w₀ + b * u₀) + (a * w₁ + b * u₁) + (a * w₂ + b * u₂)
            = a * (w₀ + w₁ + w₂) + b * (u₀ + u₁ + u₂) := by ring
          _ = a * 1 + b * 1 := by rw [hw, hu]
          _ = 1 := by linarith only [hab], ?_⟩
      ext
      · change a * (w₀ * T.1.1 + w₁ * T.2.1.1 + w₂ * T.2.2.1) +
          b * (u₀ * T.1.1 + u₁ * T.2.1.1 + u₂ * T.2.2.1) =
          (a * w₀ + b * u₀) * T.1.1 + (a * w₁ + b * u₁) * T.2.1.1 + (a * w₂ + b * u₂) * T.2.2.1
        ring
      · change a * (w₀ * T.1.2 + w₁ * T.2.1.2 + w₂ * T.2.2.2) +
          b * (u₀ * T.1.2 + u₁ * T.2.1.2 + u₂ * T.2.2.2) =
          (a * w₀ + b * u₀) * T.1.2 + (a * w₁ + b * u₁) * T.2.1.2 + (a * w₂ + b * u₂) * T.2.2.2
        ring
    exact convexHull_min hSub hConvB hp

  have hConvSimp : ∀ s : Finset (Fin N₁), Convex ℝ (zhSimplexCarrier N₁ s) := by
    intro s x hx y hy a b ha hb hab
    rcases hx with ⟨hx_nn, hx_sum, hx_supp⟩
    rcases hy with ⟨hy_nn, hy_sum, hy_supp⟩
    refine ⟨fun i => add_nonneg (mul_nonneg ha (hx_nn i)) (mul_nonneg hb (hy_nn i)), ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hx_sum, hy_sum]
      linarith only [hab]
    · intro i hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx_supp i hi, hy_supp i hi,
        mul_zero, add_zero]

  have hAffBary : ∀ (q₀ q₁ q₂ : ℝ × ℝ) (A : (ℝ × ℝ) →ᵃ[ℝ] (Fin N₁ → ℝ)),
      Set.EqOn Ψ A (triHull2D (q₀, q₁, q₂)) →
      ∀ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ → 0 ≤ w₁ → 0 ≤ w₂ → w₀ + w₁ + w₂ = 1 →
      Ψ (w₀ • q₀ + w₁ • q₁ + w₂ • q₂) = w₀ • Ψ q₀ + w₁ • Ψ q₁ + w₂ • Ψ q₂ := by
    intro q₀ q₁ q₂ A hEq w₀ w₁ w₂ hw₀ hw₁ hw₂ hw_sum
    have hp : w₀ • q₀ + w₁ • q₁ + w₂ • q₂ ∈ triHull2D (q₀, q₁, q₂) :=
      hBaryMemHull q₀ q₁ q₂ w₀ w₁ w₂ hw₀ hw₁ hw₂ hw_sum
    have hq₀_in : q₀ ∈ triHull2D (q₀, q₁, q₂) := subset_convexHull ℝ _ (hMemV0 (q₀, q₁, q₂))
    have hq₁_in : q₁ ∈ triHull2D (q₀, q₁, q₂) := subset_convexHull ℝ _ (hMemV1 (q₀, q₁, q₂))
    have hq₂_in : q₂ ∈ triHull2D (q₀, q₁, q₂) := subset_convexHull ℝ _ (hMemV2 (q₀, q₁, q₂))
    have hA1 : A q₁ = A.linear (q₁ - q₀) + A q₀ := by
      have hqv : q₁ = (q₁ - q₀) +ᵥ q₀ := by simp only [vadd_eq_add, sub_add_cancel]
      conv_lhs => rw [hqv]
      exact A.map_vadd q₀ (q₁ - q₀)
    have hA2 : A q₂ = A.linear (q₂ - q₀) + A q₀ := by
      have hqv : q₂ = (q₂ - q₀) +ᵥ q₀ := by simp only [vadd_eq_add, sub_add_cancel]
      conv_lhs => rw [hqv]
      exact A.map_vadd q₀ (q₂ - q₀)
    have hp_vadd : w₀ • q₀ + w₁ • q₁ + w₂ • q₂ =
        (w₁ • (q₁ - q₀) + w₂ • (q₂ - q₀)) +ᵥ q₀ := by
      have hw₀_eq : w₀ = 1 - w₁ - w₂ := by linarith only [hw_sum]
      subst hw₀_eq
      change (1 - w₁ - w₂) • q₀ + w₁ • q₁ + w₂ • q₂ =
        (w₁ • (q₁ - q₀) + w₂ • (q₂ - q₀)) + q₀
      ext
      · change (1 - w₁ - w₂) * q₀.1 + w₁ * q₁.1 + w₂ * q₂.1 =
          (w₁ * (q₁.1 - q₀.1) + w₂ * (q₂.1 - q₀.1)) + q₀.1
        ring
      · change (1 - w₁ - w₂) * q₀.2 + w₁ * q₁.2 + w₂ * q₂.2 =
          (w₁ * (q₁.2 - q₀.2) + w₂ * (q₂.2 - q₀.2)) + q₀.2
        ring
    rw [hEq hp, hEq hq₀_in, hEq hq₁_in, hEq hq₂_in, hp_vadd, A.map_vadd,
      map_add, LinearMap.map_smul, LinearMap.map_smul]
    have hw₀_eq : w₀ = 1 - w₁ - w₂ := by linarith only [hw_sum]
    subst hw₀_eq
    ext i
    have hA1i := congrFun hA1 i
    have hA2i := congrFun hA2 i
    simp only [vadd_eq_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hA1i hA2i ⊢
    rw [hA1i, hA2i]
    ring

  have hSimpHull : ∀ (q₀ q₁ q₂ : ℝ × ℝ) (s : Finset (Fin N₁)),
      (∃ A : (ℝ × ℝ) →ᵃ[ℝ] (Fin N₁ → ℝ), Set.EqOn Ψ A (triHull2D (q₀, q₁, q₂))) →
      Ψ q₀ ∈ zhSimplexCarrier N₁ s → Ψ q₁ ∈ zhSimplexCarrier N₁ s → Ψ q₂ ∈ zhSimplexCarrier N₁ s →
      ∀ p ∈ triHull2D (q₀, q₁, q₂), Ψ p ∈ zhSimplexCarrier N₁ s := by
    rintro q₀ q₁ q₂ s ⟨A, hEq⟩ h0 h1 h2 p hp
    obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hw_sum, rfl⟩ := hHullToBary (q₀, q₁, q₂) p hp
    dsimp only
    rw [hAffBary q₀ q₁ q₂ A hEq w₀ w₁ w₂ hw₀ hw₁ hw₂ hw_sum]
    exact hConv3 (hConvSimp s) (Ψ q₀) h0 (Ψ q₁) h1 (Ψ q₂) h2 w₀ w₁ w₂ hw₀ hw₁ hw₂ hw_sum

  have hSimpSum3 : ∀ (s₀ s₁ s₂ : Fin N₁) (y : Fin N₁ → ℝ),
      s₀ ≠ s₁ → s₁ ≠ s₂ → s₂ ≠ s₀ →
      y ∈ zhSimplexCarrier N₁ ({s₀, s₁, s₂} : Finset (Fin N₁)) →
      y s₀ + y s₁ + y s₂ = 1 := by
    intro s₀ s₁ s₂ y h01 h12 h20 hy
    have hsub : ∑ i ∈ ({s₀, s₁, s₂} : Finset (Fin N₁)), y i = ∑ i : Fin N₁, y i :=
      Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hy.2.2 i hi)
    have hnot0 : s₀ ∉ ({s₁, s₂} : Finset (Fin N₁)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h01, h20.symm⟩
    have hnot1 : s₁ ∉ ({s₂} : Finset (Fin N₁)) := by
      simp only [Finset.mem_singleton]
      exact h12
    rw [Finset.sum_insert hnot0, Finset.sum_insert hnot1, Finset.sum_singleton, hy.2.1] at hsub
    linarith only [hsub]

  have hSimpProjInj : ∀ (σ : CombTri N₁), σ ∈ tris_ann →
      ∀ y₁ ∈ zhSimplexCarrier N₁ (dTriFinset σ),
      ∀ y₂ ∈ zhSimplexCarrier N₁ (dTriFinset σ),
      y₁ σ.2.1 = y₂ σ.2.1 → y₁ σ.2.2 = y₂ σ.2.2 → y₁ = y₂ := by
    intro σ hσ y₁ hy₁ y₂ hy₂ heq1 heq2
    obtain ⟨h01, h12, h20⟩ := hTri_dist σ hσ
    have hs1 := hSimpSum3 σ.1 σ.2.1 σ.2.2 y₁ h01 h12 h20 hy₁
    have hs2 := hSimpSum3 σ.1 σ.2.1 σ.2.2 y₂ h01 h12 h20 hy₂
    have heq0 : y₁ σ.1 = y₂ σ.1 := by linarith only [hs1, hs2, heq1, heq2]
    ext i
    by_cases hi0 : i = σ.1
    · subst hi0; exact heq0
    · by_cases hi1 : i = σ.2.1
      · subst hi1; exact heq1
      · by_cases hi2 : i = σ.2.2
        · subst hi2; exact heq2
        · have hnot : i ∉ dTriFinset σ := by
            simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hi0, hi1, hi2⟩
          rw [hy₁.2.2 i hnot, hy₂.2.2 i hnot]

  let simpDet : CombTri N₁ → ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → ℝ := fun σ T =>
    let p0 := Ψ T.1
    let p1 := Ψ T.2.1
    let p2 := Ψ T.2.2
    det2D (p1 σ.2.1 - p0 σ.2.1, p1 σ.2.2 - p0 σ.2.2)
          (p2 σ.2.1 - p0 σ.2.1, p2 σ.2.2 - p0 σ.2.2)

  have hDetDomCyc1 : ∀ σ q₀ q₁ q₂, simpDet σ (q₁, q₂, q₀) = simpDet σ (q₀, q₁, q₂) := by
    intro σ q₀ q₁ q₂; dsimp only [simpDet, det2D]; ring
  have hDetDomCyc2 : ∀ σ q₀ q₁ q₂, simpDet σ (q₂, q₀, q₁) = simpDet σ (q₀, q₁, q₂) := by
    intro σ q₀ q₁ q₂; dsimp only [simpDet, det2D]; ring

  have hDetTgtCyc1 : ∀ (s₀ s₁ s₂ : Fin N₁) (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      s₀ ≠ s₁ → s₁ ≠ s₂ → s₂ ≠ s₀ →
      Ψ T.1 ∈ zhSimplexCarrier N₁ ({s₀, s₁, s₂} : Finset (Fin N₁)) →
      Ψ T.2.1 ∈ zhSimplexCarrier N₁ ({s₀, s₁, s₂} : Finset (Fin N₁)) →
      Ψ T.2.2 ∈ zhSimplexCarrier N₁ ({s₀, s₁, s₂} : Finset (Fin N₁)) →
      simpDet (s₁, s₂, s₀) T = simpDet (s₀, s₁, s₂) T := by
    intro s₀ s₁ s₂ T h01 h12 h20 hp0 hp1 hp2
    have hs0 := hSimpSum3 s₀ s₁ s₂ (Ψ T.1) h01 h12 h20 hp0
    have hs1 := hSimpSum3 s₀ s₁ s₂ (Ψ T.2.1) h01 h12 h20 hp1
    have hs2 := hSimpSum3 s₀ s₁ s₂ (Ψ T.2.2) h01 h12 h20 hp2
    have e0 : Ψ T.1 s₀ = 1 - Ψ T.1 s₁ - Ψ T.1 s₂ := by linarith only [hs0]
    have e1 : Ψ T.2.1 s₀ = 1 - Ψ T.2.1 s₁ - Ψ T.2.1 s₂ := by linarith only [hs1]
    have e2 : Ψ T.2.2 s₀ = 1 - Ψ T.2.2 s₁ - Ψ T.2.2 s₂ := by linarith only [hs2]
    dsimp only [simpDet, det2D]
    rw [e0, e1, e2]
    ring

  have hDetTgtCyc2 : ∀ (s₀ s₁ s₂ : Fin N₁) (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      s₀ ≠ s₁ → s₁ ≠ s₂ → s₂ ≠ s₀ →
      Ψ T.1 ∈ zhSimplexCarrier N₁ ({s₀, s₁, s₂} : Finset (Fin N₁)) →
      Ψ T.2.1 ∈ zhSimplexCarrier N₁ ({s₀, s₁, s₂} : Finset (Fin N₁)) →
      Ψ T.2.2 ∈ zhSimplexCarrier N₁ ({s₀, s₁, s₂} : Finset (Fin N₁)) →
      simpDet (s₂, s₀, s₁) T = simpDet (s₀, s₁, s₂) T := by
    intro s₀ s₁ s₂ T h01 h12 h20 hp0 hp1 hp2
    have hset : ({s₁, s₂, s₀} : Finset (Fin N₁)) = {s₀, s₁, s₂} := (hFinsetPerm s₀ s₁ s₂).1.symm
    rw [hDetTgtCyc1 s₁ s₂ s₀ T h12 h20 h01 (hset ▸ hp0) (hset ▸ hp1) (hset ▸ hp2),
      hDetTgtCyc1 s₀ s₁ s₂ T h01 h12 h20 hp0 hp1 hp2]

  
  have hLocalNe0 : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (σ : CombTri N₁),
      0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
      (∃ A : (ℝ × ℝ) →ᵃ[ℝ] (Fin N₁ → ℝ), Set.EqOn Ψ A (triHull2D T)) →
      Set.InjOn Ψ (triHull2D T) →
      σ ∈ tris_ann →
      (∀ q ∈ tri2Verts T, Ψ q ∈ zhSimplexCarrier N₁ (dTriFinset σ)) →
      simpDet σ T ≠ 0 := by
    rintro ⟨q₀, q₁, q₂⟩ σ hDet ⟨A, hEqA⟩ hInjT hσ hVerts hZero
    dsimp only at hDet
    let u : ℝ × ℝ := (Ψ q₁ σ.2.1 - Ψ q₀ σ.2.1, Ψ q₁ σ.2.2 - Ψ q₀ σ.2.2)
    let v : ℝ × ℝ := (Ψ q₂ σ.2.1 - Ψ q₀ σ.2.1, Ψ q₂ σ.2.2 - Ψ q₀ σ.2.2)
    have huv0 : u.1 * v.2 - u.2 * v.1 = 0 := hZero
    have hKer : ∃ c₁ c₂ : ℝ, (c₁ ≠ 0 ∨ c₂ ≠ 0) ∧
        c₁ * u.1 + c₂ * v.1 = 0 ∧ c₁ * u.2 + c₂ * v.2 = 0 := by
      by_cases hu1 : u.1 = 0
      · by_cases hu2 : u.2 = 0
        · exact ⟨1, 0, Or.inl one_ne_zero,
            by rw [hu1]; ring, by rw [hu2]; ring⟩
        · have hv1 : v.1 = 0 := by
            rw [hu1, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at huv0
            exact huv0.resolve_left hu2
          exact ⟨-v.2, u.2, Or.inr hu2, by rw [hu1, hv1]; ring, by ring⟩
      · exact ⟨-v.1, u.1, Or.inr hu1, by ring, by linarith only [huv0]⟩
    obtain ⟨c₁, c₂, hc_ne, hker1, hker2⟩ := hKer
    let D_c : ℝ := 4 * (|c₁| + |c₂| + 1)
    have hDc_pos : 0 < D_c := by
      dsimp only [D_c]; linarith only [abs_nonneg c₁, abs_nonneg c₂]
    let δ : ℝ := 1 / D_c
    have hδ_pos : 0 < δ := div_pos zero_lt_one hDc_pos
    have hδ_bound : δ * (|c₁| + |c₂|) ≤ 1 / 4 := by
      dsimp only [δ]
      rw [one_div_mul_eq_div, div_le_iff₀ hDc_pos]
      dsimp only [D_c]
      linarith only [abs_nonneg c₁, abs_nonneg c₂]
    have hd_c1_le : δ * c₁ ≤ δ * |c₁| :=
      mul_le_mul_of_nonneg_left (le_abs_self c₁) (le_of_lt hδ_pos)
    have hd_c1_ge : -(δ * |c₁|) ≤ δ * c₁ := by
      have h := mul_le_mul_of_nonneg_left (neg_abs_le c₁) (le_of_lt hδ_pos)
      linarith only [h]
    have hd_c2_le : δ * c₂ ≤ δ * |c₂| :=
      mul_le_mul_of_nonneg_left (le_abs_self c₂) (le_of_lt hδ_pos)
    have hd_c2_ge : -(δ * |c₂|) ≤ δ * c₂ := by
      have h := mul_le_mul_of_nonneg_left (neg_abs_le c₂) (le_of_lt hδ_pos)
      linarith only [h]
    have hd_abs1 : 0 ≤ δ * |c₁| := mul_nonneg (le_of_lt hδ_pos) (abs_nonneg c₁)
    have hd_abs2 : 0 ≤ δ * |c₂| := mul_nonneg (le_of_lt hδ_pos) (abs_nonneg c₂)
    have hd_sum_le : δ * |c₁| + δ * |c₂| ≤ 1 / 4 := by
      calc δ * |c₁| + δ * |c₂| = δ * (|c₁| + |c₂|) := by ring
        _ ≤ 1 / 4 := hδ_bound
    have hw0_nn : 0 ≤ 1 / 3 - δ * c₁ - δ * c₂ := by
      linarith only [hd_c1_le, hd_c2_le, hd_sum_le]
    have hw1_nn : 0 ≤ 1 / 3 + δ * c₁ := by
      linarith only [hd_c1_ge, hd_abs2, hd_sum_le]
    have hw2_nn : 0 ≤ 1 / 3 + δ * c₂ := by
      linarith only [hd_c2_ge, hd_abs1, hd_sum_le]
    let x₀ : ℝ × ℝ := (1 / 3 : ℝ) • q₀ + (1 / 3 : ℝ) • q₁ + (1 / 3 : ℝ) • q₂
    let x₁ : ℝ × ℝ :=
      (1 / 3 - δ * c₁ - δ * c₂) • q₀ + (1 / 3 + δ * c₁) • q₁ + (1 / 3 + δ * c₂) • q₂
    have hx₀_in : x₀ ∈ triHull2D (q₀, q₁, q₂) :=
      hBaryMemHull q₀ q₁ q₂ (1 / 3) (1 / 3) (1 / 3)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hx₁_in : x₁ ∈ triHull2D (q₀, q₁, q₂) :=
      hBaryMemHull q₀ q₁ q₂ _ _ _ hw0_nn hw1_nn hw2_nn (by ring)
    have hΨx₀ := hAffBary q₀ q₁ q₂ A hEqA (1 / 3) (1 / 3) (1 / 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hΨx₁ := hAffBary q₀ q₁ q₂ A hEqA _ _ _ hw0_nn hw1_nn hw2_nn (by ring)
    have hq₀_s : Ψ q₀ ∈ zhSimplexCarrier N₁ (dTriFinset σ) := hVerts q₀ (hMemV0 (q₀, q₁, q₂))
    have hq₁_s : Ψ q₁ ∈ zhSimplexCarrier N₁ (dTriFinset σ) := hVerts q₁ (hMemV1 (q₀, q₁, q₂))
    have hq₂_s : Ψ q₂ ∈ zhSimplexCarrier N₁ (dTriFinset σ) := hVerts q₂ (hMemV2 (q₀, q₁, q₂))
    have hx₀_s : Ψ x₀ ∈ zhSimplexCarrier N₁ (dTriFinset σ) :=
      hSimpHull q₀ q₁ q₂ (dTriFinset σ) ⟨A, hEqA⟩ hq₀_s hq₁_s hq₂_s x₀ hx₀_in
    have hx₁_s : Ψ x₁ ∈ zhSimplexCarrier N₁ (dTriFinset σ) :=
      hSimpHull q₀ q₁ q₂ (dTriFinset σ) ⟨A, hEqA⟩ hq₀_s hq₁_s hq₂_s x₁ hx₁_in
    have hΨ_eq : Ψ x₁ = Ψ x₀ := by
      refine hSimpProjInj σ hσ (Ψ x₁) hx₁_s (Ψ x₀) hx₀_s ?_ ?_
      · rw [hΨx₁, hΨx₀]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hsub : (1 / 3 - δ * c₁ - δ * c₂) * Ψ q₀ σ.2.1 + (1 / 3 + δ * c₁) * Ψ q₁ σ.2.1 +
            (1 / 3 + δ * c₂) * Ψ q₂ σ.2.1 -
            (1 / 3 * Ψ q₀ σ.2.1 + 1 / 3 * Ψ q₁ σ.2.1 + 1 / 3 * Ψ q₂ σ.2.1) =
            δ * (c₁ * u.1 + c₂ * v.1) := by
          dsimp only [u, v]; ring
        rw [hker1, mul_zero] at hsub
        linarith only [hsub]
      · rw [hΨx₁, hΨx₀]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hsub : (1 / 3 - δ * c₁ - δ * c₂) * Ψ q₀ σ.2.2 + (1 / 3 + δ * c₁) * Ψ q₁ σ.2.2 +
            (1 / 3 + δ * c₂) * Ψ q₂ σ.2.2 -
            (1 / 3 * Ψ q₀ σ.2.2 + 1 / 3 * Ψ q₁ σ.2.2 + 1 / 3 * Ψ q₂ σ.2.2) =
            δ * (c₁ * u.2 + c₂ * v.2) := by
          dsimp only [u, v]; ring
        rw [hker2, mul_zero] at hsub
        linarith only [hsub]
    have hx_eq : x₁ = x₀ := hInjT hx₁_in hx₀_in hΨ_eq
    have hdiff0 : x₁ - x₀ = (0, 0) := by rw [hx_eq, sub_self]; rfl
    have hcram1 : det2D (x₁ - x₀) (q₂ - q₀) = (δ * c₁) * det2D (q₁ - q₀) (q₂ - q₀) := by
      change (x₁.1 - x₀.1) * (q₂.2 - q₀.2) - (x₁.2 - x₀.2) * (q₂.1 - q₀.1) =
        (δ * c₁) * ((q₁.1 - q₀.1) * (q₂.2 - q₀.2) - (q₁.2 - q₀.2) * (q₂.1 - q₀.1))
      dsimp only [x₀, x₁, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have hcram2 : det2D (q₁ - q₀) (x₁ - x₀) = (δ * c₂) * det2D (q₁ - q₀) (q₂ - q₀) := by
      change (q₁.1 - q₀.1) * (x₁.2 - x₀.2) - (q₁.2 - q₀.2) * (x₁.1 - x₀.1) =
        (δ * c₂) * ((q₁.1 - q₀.1) * (q₂.2 - q₀.2) - (q₁.2 - q₀.2) * (q₂.1 - q₀.1))
      dsimp only [x₀, x₁, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [hdiff0] at hcram1 hcram2
    have hd0_1 : det2D (0, 0) (q₂ - q₀) = 0 := by dsimp only [det2D]; ring
    have hd0_2 : det2D (q₁ - q₀) (0, 0) = 0 := by dsimp only [det2D]; ring
    rw [hd0_1] at hcram1
    rw [hd0_2] at hcram2
    have hc1_0 : c₁ = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hcram1.symm).resolve_right (ne_of_gt hDet))).resolve_left
        (ne_of_gt hδ_pos)
    have hc2_0 : c₂ = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hcram2.symm).resolve_right (ne_of_gt hDet))).resolve_left
        (ne_of_gt hδ_pos)
    rcases hc_ne with h1 | h2
    · exact h1 hc1_0
    · exact h2 hc2_0

  
  have hNodupFlatDisj : ∀ {α β : Type} {L : List α} {f : α → List β},
      (L.flatMap f).Nodup →
      ∀ (i j : Fin L.length), i ≠ j →
      ∀ e : β, e ∈ f (L[i.val]'i.isLt) → e ∈ f (L[j.val]'j.isLt) → False := by
    have hAppDisj : ∀ {β : Type} {l₁ l₂ : List β},
        (l₁ ++ l₂).Nodup → (∀ x ∈ l₁, x ∉ l₂) ∧ l₂.Nodup := by
      intro β l₁ l₂ hnd
      induction l₁ with
      | nil => exact ⟨(fun _ hx => nomatch hx), hnd⟩
      | cons a as ih =>
        rcases List.nodup_cons.mp hnd with ⟨ha, has⟩
        obtain ⟨hd, hnd2⟩ := ih has
        refine ⟨fun x hx hx2 => ?_, hnd2⟩
        rcases List.mem_cons.mp hx with rfl | hx_as
        · exact ha (List.mem_append_right _ hx2)
        · exact hd x hx_as hx2
    intro α β L f hnd
    induction L with
    | nil => intro i; exact Fin.elim0 i
    | cons a as ih =>
      simp only [List.flatMap_cons] at hnd
      obtain ⟨hdisj, hnd_as⟩ := hAppDisj hnd
      intro i j hij e hei hej
      rcases i with ⟨iv, hi⟩
      rcases j with ⟨jv, hj⟩
      cases iv with
      | zero =>
        cases jv with
        | zero => exact hij rfl
        | succ jv' =>
          have hj' : jv' < as.length := Nat.lt_of_succ_lt_succ hj
          exact hdisj e hei (List.mem_flatMap.mpr ⟨as[jv']'hj', List.getElem_mem hj', hej⟩)
      | succ iv' =>
        have hi' : iv' < as.length := Nat.lt_of_succ_lt_succ hi
        cases jv with
        | zero =>
          exact hdisj e hej (List.mem_flatMap.mpr ⟨as[iv']'hi', List.getElem_mem hi', hei⟩)
        | succ jv' =>
          have hj' : jv' < as.length := Nat.lt_of_succ_lt_succ hj
          exact ih hnd_as ⟨iv', hi'⟩ ⟨jv', hj'⟩
            (fun h => hij (Fin.ext (Nat.succ_inj.mpr (Fin.mk.inj h)))) e hei hej

  have hCombPairClassify : ∀ (σ : CombTri N₁) (u v : Fin N₁),
      σ ∈ tris_ann → u ∈ dTriFinset σ → v ∈ dTriFinset σ → u ≠ v →
      (∃ w : Fin N₁, w ≠ u ∧ w ≠ v ∧ dTriFinset σ = {u, v, w} ∧
        (u, v) ∈ [(σ.1, σ.2.1), (σ.2.1, σ.2.2), (σ.2.2, σ.1)] ∧
        (σ = (u, v, w) ∨ σ = (v, w, u) ∨ σ = (w, u, v))) ∨
      (∃ w : Fin N₁, w ≠ u ∧ w ≠ v ∧ dTriFinset σ = {v, u, w} ∧
        (v, u) ∈ [(σ.1, σ.2.1), (σ.2.1, σ.2.2), (σ.2.2, σ.1)] ∧
        (σ = (v, u, w) ∨ σ = (u, w, v) ∨ σ = (w, v, u))) := by
    rintro ⟨s₀, s₁, s₂⟩ u v hσ hu hv huv
    obtain ⟨h01, h12, h20⟩ := hTri_dist (s₀, s₁, s₂) hσ
    dsimp only at h01 h12 h20
    simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with hu0 | hu1 | hu2 <;> rcases hv with hv0 | hv1 | hv2
    · exact absurd (hu0.trans hv0.symm) huv
    · subst hu0 hv1
      exact Or.inl ⟨s₂, h20, h12.symm, rfl, List.Mem.head _, Or.inl rfl⟩
    · subst hu0 hv2
      exact Or.inr ⟨s₁, h01.symm, h12, (hFinsetPerm u s₁ v).2.1,
        List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), Or.inr (Or.inl rfl)⟩
    · subst hu1 hv0
      exact Or.inr ⟨s₂, h12.symm, h20, rfl, List.Mem.head _, Or.inl rfl⟩
    · exact absurd (hu1.trans hv1.symm) huv
    · subst hu1 hv2
      exact Or.inl ⟨s₀, h01, h20.symm, (hFinsetPerm s₀ u v).1,
        List.Mem.tail _ (List.Mem.head _), Or.inr (Or.inr rfl)⟩
    · subst hu2 hv0
      exact Or.inl ⟨s₁, h12, h01.symm, (hFinsetPerm v s₁ u).2.1,
        List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), Or.inr (Or.inl rfl)⟩
    · subst hu2 hv1
      exact Or.inr ⟨s₀, h20.symm, h01, (hFinsetPerm s₀ v u).1,
        List.Mem.tail _ (List.Mem.head _), Or.inr (Or.inr rfl)⟩
    · exact absurd (hu2.trans hv2.symm) huv

  have hTriPairClassify : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (a b : ℝ × ℝ) (σ : CombTri N₁),
      0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
      a ∈ tri2Verts T → b ∈ tri2Verts T → a ≠ b →
      ∃ c : ℝ × ℝ,
        tri2Verts T = {a, b, c} ∧
        triHull2D T = triHull2D (a, b, c) ∧
        ((0 < det2D (b - a) (c - a) ∧ simpDet σ T = simpDet σ (a, b, c)) ∨
         (0 < det2D (a - b) (c - b) ∧ simpDet σ T = simpDet σ (b, a, c))) := by
    rintro ⟨q₀, q₁, q₂⟩ a b σ hDet ha hb hab
    dsimp only at hDet
    simp only [tri2Verts, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with ha0 | ha1 | ha2 <;> rcases hb with hb0 | hb1 | hb2
    · exact absurd (ha0.trans hb0.symm) hab
    · subst ha0 hb1
      exact ⟨q₂, rfl, rfl, Or.inl ⟨hDet, rfl⟩⟩
    · subst ha0 hb2
      have hset : ({a, q₁, b} : Set (ℝ × ℝ)) = {a, b, q₁} := (hSetPerm a q₁ b).2.2.1
      refine ⟨q₁, hset, congrArg (convexHull ℝ) hset, Or.inr ⟨?_, hDetDomCyc1 σ b a q₁⟩⟩
      have hd : det2D (a - b) (q₁ - b) = det2D (q₁ - a) (b - a) := by
        dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
      linarith only [hDet, hd]
    · subst ha1 hb0
      have hset : ({b, a, q₂} : Set (ℝ × ℝ)) = {a, b, q₂} := (hSetPerm b a q₂).2.2.2.1
      exact ⟨q₂, hset, congrArg (convexHull ℝ) hset, Or.inr ⟨hDet, rfl⟩⟩
    · exact absurd (ha1.trans hb1.symm) hab
    · subst ha1 hb2
      have hset : ({q₀, a, b} : Set (ℝ × ℝ)) = {a, b, q₀} := (hSetPerm q₀ a b).1
      refine ⟨q₀, hset, congrArg (convexHull ℝ) hset, Or.inl ⟨?_, (hDetDomCyc1 σ q₀ a b).symm⟩⟩
      have hd : det2D (b - a) (q₀ - a) = det2D (a - q₀) (b - q₀) := by
        dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
      linarith only [hDet, hd]
    · subst ha2 hb0
      have hset : ({b, q₁, a} : Set (ℝ × ℝ)) = {a, b, q₁} := (hSetPerm b q₁ a).2.1
      refine ⟨q₁, hset, congrArg (convexHull ℝ) hset, Or.inl ⟨?_, (hDetDomCyc2 σ b q₁ a).symm⟩⟩
      have hd : det2D (b - a) (q₁ - a) = det2D (q₁ - b) (a - b) := by
        dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
      linarith only [hDet, hd]
    · subst ha2 hb1
      have hset : ({q₀, b, a} : Set (ℝ × ℝ)) = {a, b, q₀} := (hSetPerm q₀ b a).2.2.2.2
      refine ⟨q₀, hset, congrArg (convexHull ℝ) hset, Or.inr ⟨?_, (hDetDomCyc1 σ q₀ b a).symm⟩⟩
      have hd : det2D (a - b) (q₀ - b) = det2D (b - q₀) (a - q₀) := by
        dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
      linarith only [hDet, hd]
    · exact absurd (ha2.trans hb2.symm) hab

  have hCramer2D : ∀ (p₀ p₁ p₂ p₃ : ℝ × ℝ),
      det2D (p₁ - p₀) (p₂ - p₀) ≠ 0 →
      let D := det2D (p₁ - p₀) (p₂ - p₀)
      let α := det2D (p₃ - p₀) (p₂ - p₀) / D
      let β := det2D (p₁ - p₀) (p₃ - p₀) / D
      p₃ = (1 - α - β) • p₀ + α • p₁ + β • p₂ := by
    intro p₀ p₁ p₂ p₃ hD_ne D α β
    have hαD : α * D = det2D (p₃ - p₀) (p₂ - p₀) := div_mul_cancel₀ _ hD_ne
    have hβD : β * D = det2D (p₁ - p₀) (p₃ - p₀) := div_mul_cancel₀ _ hD_ne
    ext
    · refine mul_right_cancel₀ hD_ne ?_
      have hpoly : p₃.1 * D =
          (D - det2D (p₃ - p₀) (p₂ - p₀) - det2D (p₁ - p₀) (p₃ - p₀)) * p₀.1 +
          det2D (p₃ - p₀) (p₂ - p₀) * p₁.1 + det2D (p₁ - p₀) (p₃ - p₀) * p₂.1 := by
        dsimp only [D, det2D, Prod.fst_sub, Prod.snd_sub]; ring
      have hrhs : (((1 - α - β) • p₀ + α • p₁ + β • p₂).1) * D =
          (D - (α * D) - (β * D)) * p₀.1 + (α * D) * p₁.1 + (β * D) * p₂.1 := by
        change ((1 - α - β) * p₀.1 + α * p₁.1 + β * p₂.1) * D = _; ring
      rw [hpoly, hrhs, hαD, hβD]
    · refine mul_right_cancel₀ hD_ne ?_
      have hpoly : p₃.2 * D =
          (D - det2D (p₃ - p₀) (p₂ - p₀) - det2D (p₁ - p₀) (p₃ - p₀)) * p₀.2 +
          det2D (p₃ - p₀) (p₂ - p₀) * p₁.2 + det2D (p₁ - p₀) (p₃ - p₀) * p₂.2 := by
        dsimp only [D, det2D, Prod.fst_sub, Prod.snd_sub]; ring
      have hrhs : (((1 - α - β) • p₀ + α • p₁ + β • p₂).2) * D =
          (D - (α * D) - (β * D)) * p₀.2 + (α * D) * p₁.2 + (β * D) * p₂.2 := by
        change ((1 - α - β) * p₀.2 + α * p₁.2 + β * p₂.2) * D = _; ring
      rw [hpoly, hrhs, hαD, hβD]

  have hLineHullZero : ∀ (A B : ℝ × ℝ),
      ∀ z ∈ convexHull ℝ ({A, B} : Set (ℝ × ℝ)), det2D (B - A) (z - A) = 0 := by
    intro A B
    refine convexHull_min ?_ ?_
    · rintro z (rfl | rfl)
      · change det2D (B - z) (z - z) = 0
        dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
      · change det2D (z - A) (z - A) = 0
        dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
    · intro x hx y hy u v _ _ huv
      change det2D (B - A) ((u • x + v • y) - A) = 0
      have hx' : det2D (B - A) (x - A) = 0 := hx
      have hy' : det2D (B - A) (y - A) = 0 := hy
      have hv_eq : v = 1 - u := by linarith only [huv]
      subst hv_eq
      have hlin : det2D (B - A) ((u • x + (1 - u) • y) - A) =
          u * det2D (B - A) (x - A) + (1 - u) * det2D (B - A) (y - A) := by
        dsimp only [det2D, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [hlin, hx', hy']
      ring

  have hNoSameSide : ∀ a b c₁ c₂ : ℝ × ℝ,
      triHull2D (a, b, c₁) ∩ triHull2D (a, b, c₂) = convexHull ℝ ({a, b} : Set (ℝ × ℝ)) →
      ¬ (0 < det2D (b - a) (c₁ - a) ∧ 0 < det2D (b - a) (c₂ - a)) := by
    rintro a b c₁ c₂ hInter ⟨hΔ₁, hΔ₂⟩
    let Δ₁ := det2D (b - a) (c₁ - a)
    let Δ₂ := det2D (b - a) (c₂ - a)
    have hΔ₁_ne : Δ₁ ≠ 0 := ne_of_gt hΔ₁
    let β₀ : ℝ := Δ₂ / Δ₁
    have hβ₀_pos : 0 < β₀ := div_pos hΔ₂ hΔ₁
    let α₀ : ℝ := det2D (c₂ - a) (c₁ - a) / Δ₁
    have hCramer : c₂ = (1 - α₀ - β₀) • a + α₀ • b + β₀ • c₁ :=
      hCramer2D a b c₁ c₂ hΔ₁_ne
    let D₀ : ℝ := 4 * (1 + |α₀| + β₀)
    have h1αβ_pos : 0 < 1 + |α₀| + β₀ := by linarith only [abs_nonneg α₀, hβ₀_pos]
    have hD₀_pos : 0 < D₀ := by dsimp only [D₀]; linarith only [h1αβ_pos]
    let δ₀ : ℝ := 1 / D₀
    have hδ₀_pos : 0 < δ₀ := div_pos zero_lt_one hD₀_pos
    have hδ₀_eq : δ₀ * (1 + |α₀| + β₀) = 1 / 4 := by
      dsimp only [δ₀, D₀]
      rw [one_div_mul_eq_div, mul_comm 4 _, div_mul_eq_div_div, div_self (ne_of_gt h1αβ_pos)]
    have hδ₀_le : δ₀ ≤ 1 / 4 := by
      have h1 : δ₀ * 1 ≤ δ₀ * (1 + |α₀| + β₀) :=
        mul_le_mul_of_nonneg_left (by linarith only [abs_nonneg α₀, hβ₀_pos]) (le_of_lt hδ₀_pos)
      linarith only [h1, hδ₀_eq]
    have hα_abs := le_abs_self α₀
    have hα_nabs := neg_abs_le α₀
    let p_star : ℝ × ℝ := ((1 - δ₀) / 2) • a + ((1 - δ₀) / 2) • b + δ₀ • c₂
    have hp_T₂ : p_star ∈ triHull2D (a, b, c₂) :=
      hBaryMemHull a b c₂ _ _ _
        (by linarith only [hδ₀_le]) (by linarith only [hδ₀_le]) (le_of_lt hδ₀_pos) (by ring)
    have hp_eq : p_star =
        ((1 - δ₀) / 2 + δ₀ * (1 - α₀ - β₀)) • a +
        ((1 - δ₀) / 2 + δ₀ * α₀) • b + (δ₀ * β₀) • c₁ := by
      dsimp only [p_star]
      rw [hCramer]
      ext <;> dsimp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
        ring
    have hp_T₁ : p_star ∈ triHull2D (a, b, c₁) := by
      rw [hp_eq]
      exact hBaryMemHull a b c₁ _ _ _
        (by nlinarith only [hδ₀_pos, hδ₀_le, hδ₀_eq, hα_abs, hα_nabs, hβ₀_pos])
        (by nlinarith only [hδ₀_pos, hδ₀_le, hδ₀_eq, hα_abs, hα_nabs, hβ₀_pos])
        (mul_nonneg (le_of_lt hδ₀_pos) (le_of_lt hβ₀_pos)) (by ring)
    have hp_ab : p_star ∈ convexHull ℝ ({a, b} : Set (ℝ × ℝ)) := by
      rw [← hInter]; exact ⟨hp_T₁, hp_T₂⟩
    have hp_zero := hLineHullZero a b p_star hp_ab
    have hp_det : det2D (b - a) (p_star - a) = δ₀ * Δ₂ := by
      dsimp only [p_star, Δ₂, det2D, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    linarith only [hp_zero, hp_det, mul_pos hδ₀_pos hΔ₂]

  have hCanonicalEdgePos : ∀ (a b c₁ c₂ : ℝ × ℝ) (σ₁ σ₂ : CombTri N₁),
      a ∈ S_fund → b ∈ S_fund → c₁ ∈ S_fund → c₂ ∈ S_fund →
      a ≠ b →
      0 < det2D (b - a) (c₁ - a) →
      0 < det2D (a - b) (c₂ - b) →
      (∃ A₁ : (ℝ × ℝ) →ᵃ[ℝ] (Fin N₁ → ℝ), Set.EqOn Ψ A₁ (triHull2D (a, b, c₁))) →
      (∃ A₂ : (ℝ × ℝ) →ᵃ[ℝ] (Fin N₁ → ℝ), Set.EqOn Ψ A₂ (triHull2D (b, a, c₂))) →
      Set.InjOn Ψ (triHull2D (a, b, c₁)) →
      σ₁ ∈ tris_ann → σ₂ ∈ tris_ann →
      Ψ a ∈ zhSimplexCarrier N₁ (dTriFinset σ₁) →
      Ψ b ∈ zhSimplexCarrier N₁ (dTriFinset σ₁) →
      Ψ c₁ ∈ zhSimplexCarrier N₁ (dTriFinset σ₁) →
      Ψ a ∈ zhSimplexCarrier N₁ (dTriFinset σ₂) →
      Ψ b ∈ zhSimplexCarrier N₁ (dTriFinset σ₂) →
      Ψ c₂ ∈ zhSimplexCarrier N₁ (dTriFinset σ₂) →
      simpDet σ₁ (a, b, c₁) ≠ 0 →
      simpDet σ₂ (b, a, c₂) ≠ 0 →
      0 < simpDet σ₁ (a, b, c₁) * simpDet σ₂ (b, a, c₂) := by
    intro a b c₁ c₂ σ₁ σ₂ ha_f hb_f hc₁_f hc₂_f hab hΔ₁ hΔ₂
      ⟨A₁, hEqA₁⟩ ⟨A₂, hEqA₂⟩ hInj₁ hσ₁ hσ₂
      ha_s₁ hb_s₁ hc₁_s₁ ha_s₂ hb_s₂ hc₂_s₂ hD₁_ne hD₂_ne
    let D₁ := simpDet σ₁ (a, b, c₁)
    let D₂ := simpDet σ₂ (b, a, c₂)
    by_cases hσ_eq : σ₁ = σ₂
    · 
      subst hσ_eq
      by_contra hNotPos
      have hNegProd : D₁ * D₂ < 0 :=
        lt_of_le_of_ne (not_lt.mp hNotPos) (mul_ne_zero hD₁_ne hD₂_ne)
      let P : ℝ × ℝ → ℝ × ℝ := fun q => (Ψ q σ₁.2.1, Ψ q σ₁.2.2)
      have hD₁_eq : D₁ = det2D (P b - P a) (P c₁ - P a) := rfl
      have hD₂_eq : D₂ = - det2D (P b - P a) (P c₂ - P a) := by
        dsimp only [D₂, simpDet, P, det2D, Prod.fst_sub, Prod.snd_sub]; ring
      let β : ℝ := det2D (P b - P a) (P c₂ - P a) / D₁
      have hβ_eq : β = - D₂ / D₁ := by dsimp only [β]; rw [hD₂_eq, neg_neg]
      have hβ_pos : 0 < β := by
        rw [hβ_eq, div_pos_iff]
        rcases lt_or_gt_of_ne hD₁_ne with h1 | h1
        · exact Or.inr ⟨by nlinarith only [hNegProd, h1], h1⟩
        · exact Or.inl ⟨by nlinarith only [hNegProd, h1], h1⟩
      let α : ℝ := det2D (P c₂ - P a) (P c₁ - P a) / D₁
      have hPCramer : P c₂ = (1 - α - β) • P a + α • P b + β • P c₁ :=
        hCramer2D (P a) (P b) (P c₁) (P c₂) hD₁_ne
      let D_δ : ℝ := 4 * (1 + |α| + β)
      have h1αβ_pos : 0 < 1 + |α| + β := by linarith only [abs_nonneg α, hβ_pos]
      have hDδ_pos : 0 < D_δ := by dsimp only [D_δ]; linarith only [h1αβ_pos]
      let δ : ℝ := 1 / D_δ
      have hδ_pos : 0 < δ := div_pos zero_lt_one hDδ_pos
      have hδ_eq : δ * (1 + |α| + β) = 1 / 4 := by
        dsimp only [δ, D_δ]
        rw [one_div_mul_eq_div, mul_comm 4 _, div_mul_eq_div_div, div_self (ne_of_gt h1αβ_pos)]
      have hδ_le : δ ≤ 1 / 4 := by
        have h1 : δ * 1 ≤ δ * (1 + |α| + β) :=
          mul_le_mul_of_nonneg_left (by linarith only [abs_nonneg α, hβ_pos]) (le_of_lt hδ_pos)
        linarith only [h1, hδ_eq]
      have hα_abs := le_abs_self α
      have hα_nabs := neg_abs_le α
      have hw1_0 : 0 < (1 - δ) / 2 + δ * (1 - α - β) := by
        nlinarith only [hδ_pos, hδ_le, hδ_eq, hα_abs, hα_nabs, hβ_pos]
      have hw1_1 : 0 < (1 - δ) / 2 + δ * α := by
        nlinarith only [hδ_pos, hδ_le, hδ_eq, hα_abs, hα_nabs, hβ_pos]
      have hw1_2 : 0 < δ * β := mul_pos hδ_pos hβ_pos
      let x₁ : ℝ × ℝ :=
        ((1 - δ) / 2 + δ * (1 - α - β)) • a + ((1 - δ) / 2 + δ * α) • b + (δ * β) • c₁
      let x₂ : ℝ × ℝ := ((1 - δ) / 2) • b + ((1 - δ) / 2) • a + δ • c₂
      have hx₁_half : x₁ ∈ S_half := hU_sub_half
        (hStrictInU a b c₁ _ _ _ ha_f hb_f hc₁_f hΔ₁ hw1_0 hw1_1 hw1_2 (by ring))
      have hx₂_half : x₂ ∈ S_half := hU_sub_half
        (hStrictInU b a c₂ _ _ _ hb_f ha_f hc₂_f hΔ₂
          (by linarith only [hδ_le]) (by linarith only [hδ_le]) hδ_pos (by ring))
      have hx₁_hull : x₁ ∈ triHull2D (a, b, c₁) :=
        hBaryMemHull a b c₁ _ _ _ (le_of_lt hw1_0) (le_of_lt hw1_1) (le_of_lt hw1_2) (by ring)
      have hx₂_hull : x₂ ∈ triHull2D (b, a, c₂) :=
        hBaryMemHull b a c₂ _ _ _
          (by linarith only [hδ_le]) (by linarith only [hδ_le]) (le_of_lt hδ_pos) (by ring)
      have hx₁_s : Ψ x₁ ∈ zhSimplexCarrier N₁ (dTriFinset σ₁) :=
        hSimpHull a b c₁ (dTriFinset σ₁) ⟨A₁, hEqA₁⟩ ha_s₁ hb_s₁ hc₁_s₁ x₁ hx₁_hull
      have hx₂_s : Ψ x₂ ∈ zhSimplexCarrier N₁ (dTriFinset σ₁) :=
        hSimpHull b a c₂ (dTriFinset σ₁) ⟨A₂, hEqA₂⟩ hb_s₂ ha_s₂ hc₂_s₂ x₂ hx₂_hull
      have hΨx₁ := hAffBary a b c₁ A₁ hEqA₁
        ((1 - δ) / 2 + δ * (1 - α - β)) ((1 - δ) / 2 + δ * α) (δ * β)
        (le_of_lt hw1_0) (le_of_lt hw1_1) (le_of_lt hw1_2) (by ring)
      have hΨx₂ := hAffBary b a c₂ A₂ hEqA₂
        ((1 - δ) / 2) ((1 - δ) / 2) δ
        (by linarith only [hδ_le]) (by linarith only [hδ_le]) (le_of_lt hδ_pos) (by ring)
      have hPc₂_1 : Ψ c₂ σ₁.2.1 = (1 - α - β) * Ψ a σ₁.2.1 + α * Ψ b σ₁.2.1 + β * Ψ c₁ σ₁.2.1 :=
        congrArg Prod.fst hPCramer
      have hPc₂_2 : Ψ c₂ σ₁.2.2 = (1 - α - β) * Ψ a σ₁.2.2 + α * Ψ b σ₁.2.2 + β * Ψ c₁ σ₁.2.2 :=
        congrArg Prod.snd hPCramer
      have hΨ_eq : Ψ x₁ = Ψ x₂ := by
        refine hSimpProjInj σ₁ hσ₁ (Ψ x₁) hx₁_s (Ψ x₂) hx₂_s ?_ ?_
        · rw [hΨx₁, hΨx₂]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [hPc₂_1]; ring
        · rw [hΨx₁, hΨx₂]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [hPc₂_2]; ring
      have hx_eq : x₁ = x₂ := hInjHalf hx₁_half hx₂_half hΨ_eq
      have hd_x₁ : det2D (b - a) (x₁ - a) = (δ * β) * det2D (b - a) (c₁ - a) := by
        dsimp only [x₁, det2D, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      have hd_x₂ : det2D (b - a) (x₂ - a) = - (δ * det2D (a - b) (c₂ - b)) := by
        dsimp only [x₂, det2D, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [hx_eq] at hd_x₁
      linarith only [hd_x₁, hd_x₂, mul_pos hw1_2 hΔ₁, mul_pos hδ_pos hΔ₂]
    · 
      let I_σ : Finset (Fin N₁) := dTriFinset σ₁ ∩ dTriFinset σ₂
      have ha_I : Ψ a ∈ zhSimplexCarrier N₁ I_σ := by
        refine ⟨ha_s₁.1, ha_s₁.2.1, fun i hi => ?_⟩
        by_cases hi1 : i ∈ dTriFinset σ₁
        · exact ha_s₂.2.2 i (fun hi2 => hi (Finset.mem_inter.mpr ⟨hi1, hi2⟩))
        · exact ha_s₁.2.2 i hi1
      have hb_I : Ψ b ∈ zhSimplexCarrier N₁ I_σ := by
        refine ⟨hb_s₁.1, hb_s₁.2.1, fun i hi => ?_⟩
        by_cases hi1 : i ∈ dTriFinset σ₁
        · exact hb_s₂.2.2 i (fun hi2 => hi (Finset.mem_inter.mpr ⟨hi1, hi2⟩))
        · exact hb_s₁.2.2 i hi1
      have hΨab_ne : Ψ a ≠ Ψ b := fun hEq =>
        hab (hInj₁ (subset_convexHull ℝ _ (hMemV0 (a, b, c₁)))
          (subset_convexHull ℝ _ (hMemV1 (a, b, c₁))) hEq)
      obtain ⟨h1_01, h1_12, h1_20⟩ := hTri_dist σ₁ hσ₁
      have hcard_σ₁ : (dTriFinset σ₁).card = 3 := by
        dsimp only [dTriFinset]
        rw [Finset.card_insert_of_notMem
              (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h1_01, h1_20.symm⟩),
            Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; exact h1_12),
            Finset.card_singleton]
      have hcard_le3 : I_σ.card ≤ 3 :=
        hcard_σ₁ ▸ Finset.card_le_card Finset.inter_subset_left
      have hcard_ne0 : I_σ.card ≠ 0 := by
        have hex : ∃ i : Fin N₁, Ψ a i ≠ 0 := by
          by_contra hAll0
          have h0 : ∑ i : Fin N₁, Ψ a i = 0 :=
            Finset.sum_eq_zero (fun i _ => by by_contra hne; exact hAll0 ⟨i, hne⟩)
          linarith only [ha_I.2.1, h0]
        obtain ⟨i, hi_ne⟩ := hex
        have hi_in : i ∈ I_σ := by
          by_contra hni
          exact hi_ne (ha_I.2.2 i hni)
        exact ne_of_gt (Finset.card_pos.mpr ⟨i, hi_in⟩)
      have hcard_ne1 : I_σ.card ≠ 1 := by
        intro h1
        obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
        have hSingle : ∀ w ∈ zhSimplexCarrier N₁ I_σ, w = Pi.single u (1 : ℝ) := by
          intro w hw
          have hwu : w u = 1 := by
            have hs : ∑ i ∈ ({u} : Finset (Fin N₁)), w i = ∑ i : Fin N₁, w i :=
              Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hw.2.2 i (hu ▸ hi))
            rw [Finset.sum_singleton, hw.2.1] at hs
            exact hs
          ext i
          by_cases hiu : i = u
          · subst hiu; rw [hwu, Pi.single_eq_same]
          · rw [hw.2.2 i (by rw [hu, Finset.mem_singleton]; exact hiu), Pi.single_eq_of_ne hiu]
        exact hΨab_ne ((hSingle (Ψ a) ha_I).trans (hSingle (Ψ b) hb_I).symm)
      obtain ⟨h2_01, h2_12, h2_20⟩ := hTri_dist σ₂ hσ₂
      have hcard_σ₂ : (dTriFinset σ₂).card = 3 := by
        dsimp only [dTriFinset]
        rw [Finset.card_insert_of_notMem
              (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h2_01, h2_20.symm⟩),
            Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; exact h2_12),
            Finset.card_singleton]
      obtain ⟨k₁, hk₁_lt, hk₁_eq⟩ := List.mem_iff_getElem.mp hσ₁
      obtain ⟨k₂, hk₂_lt, hk₂_eq⟩ := List.mem_iff_getElem.mp hσ₂
      have hk_ne : (⟨k₁, hk₁_lt⟩ : Fin tris_ann.length) ≠ ⟨k₂, hk₂_lt⟩ := by
        intro hk
        have hk_val : k₁ = k₂ := Fin.mk.inj hk
        subst hk_val
        exact hσ_eq (hk₁_eq.symm.trans hk₂_eq)
      have hcard_ne3 : I_σ.card ≠ 3 := by
        intro h3
        have heq1 : I_σ = dTriFinset σ₁ :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        have heq2 : I_σ = dTriFinset σ₂ :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        have hd_eq : dTriFinset σ₁ = dTriFinset σ₂ := heq1.symm.trans heq2
        have hk₁_m : k₁ < (tris_ann.map dTriFinset).length := by rw [List.length_map]; exact hk₁_lt
        have hk₂_m : k₂ < (tris_ann.map dTriFinset).length := by rw [List.length_map]; exact hk₂_lt
        have hmap_eq : (tris_ann.map dTriFinset)[k₁]'hk₁_m =
            (tris_ann.map dTriFinset)[k₂]'hk₂_m := by
          simp only [List.getElem_map, hk₁_eq, hk₂_eq, hd_eq]
        have hk_val : k₁ = k₂ := (List.Nodup.getElem_inj_iff hF_nodup).mp hmap_eq
        exact hk_ne (Fin.ext hk_val)
      have hcard2 : I_σ.card = 2 := by omega
      obtain ⟨u₀, v₀, huv₀, hI_eq⟩ := Finset.card_eq_two.mp hcard2
      have hu₀_1 : u₀ ∈ dTriFinset σ₁ :=
        (Finset.mem_inter.mp (hI_eq ▸ Finset.mem_insert_self u₀ {v₀})).1
      have hv₀_1 : v₀ ∈ dTriFinset σ₁ :=
        (Finset.mem_inter.mp (hI_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v₀))).1
      have hu₀_2 : u₀ ∈ dTriFinset σ₂ :=
        (Finset.mem_inter.mp (hI_eq ▸ Finset.mem_insert_self u₀ {v₀})).2
      have hv₀_2 : v₀ ∈ dTriFinset σ₂ :=
        (Finset.mem_inter.mp (hI_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v₀))).2
      have hNoSameEmit : ∀ e : Fin N₁ × Fin N₁,
          e ∈ [(σ₁.1, σ₁.2.1), (σ₁.2.1, σ₁.2.2), (σ₁.2.2, σ₁.1)] →
          e ∈ [(σ₂.1, σ₂.2.1), (σ₂.2.1, σ₂.2.2), (σ₂.2.2, σ₂.1)] → False := by
        intro e he1 he2
        have hDir' : (tris_ann.flatMap (fun t : CombTri N₁ =>
            [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)])).Nodup := hDir_nodup
        exact hNodupFlatDisj hDir' ⟨k₁, hk₁_lt⟩ ⟨k₂, hk₂_lt⟩ hk_ne e
          (by simpa only [hk₁_eq] using he1)
          (by simpa only [hk₂_eq] using he2)
      have hOppHelper : ∀ (u v w₁ w₂ : Fin N₁),
          u ≠ v → I_σ = {u, v} →
          w₁ ≠ u → w₁ ≠ v → dTriFinset σ₁ = {u, v, w₁} →
          (σ₁ = (u, v, w₁) ∨ σ₁ = (v, w₁, u) ∨ σ₁ = (w₁, u, v)) →
          w₂ ≠ u → w₂ ≠ v → dTriFinset σ₂ = {v, u, w₂} →
          (σ₂ = (v, u, w₂) ∨ σ₂ = (u, w₂, v) ∨ σ₂ = (w₂, v, u)) →
          0 < D₁ * D₂ := by
        intro u v w₁ w₂ huv hI hw₁u hw₁v hd₁ hcyc₁ hw₂u hw₂v hd₂ hcyc₂
        have hD₁_red : D₁ = simpDet (u, v, w₁) (a, b, c₁) := by
          have ha' : Ψ a ∈ zhSimplexCarrier N₁ {u, v, w₁} := hd₁ ▸ ha_s₁
          have hb' : Ψ b ∈ zhSimplexCarrier N₁ {u, v, w₁} := hd₁ ▸ hb_s₁
          have hc₁' : Ψ c₁ ∈ zhSimplexCarrier N₁ {u, v, w₁} := hd₁ ▸ hc₁_s₁
          rcases hcyc₁ with h | h | h
          · rw [show D₁ = simpDet σ₁ (a, b, c₁) from rfl, h]
          · rw [show D₁ = simpDet σ₁ (a, b, c₁) from rfl, h]
            exact hDetTgtCyc1 u v w₁ (a, b, c₁) huv hw₁v.symm hw₁u ha' hb' hc₁'
          · rw [show D₁ = simpDet σ₁ (a, b, c₁) from rfl, h]
            exact hDetTgtCyc2 u v w₁ (a, b, c₁) huv hw₁v.symm hw₁u ha' hb' hc₁'
        have hD₂_red : D₂ = simpDet (v, u, w₂) (b, a, c₂) := by
          have hb' : Ψ b ∈ zhSimplexCarrier N₁ {v, u, w₂} := hd₂ ▸ hb_s₂
          have ha' : Ψ a ∈ zhSimplexCarrier N₁ {v, u, w₂} := hd₂ ▸ ha_s₂
          have hc₂' : Ψ c₂ ∈ zhSimplexCarrier N₁ {v, u, w₂} := hd₂ ▸ hc₂_s₂
          rcases hcyc₂ with h | h | h
          · rw [show D₂ = simpDet σ₂ (b, a, c₂) from rfl, h]
          · rw [show D₂ = simpDet σ₂ (b, a, c₂) from rfl, h]
            exact hDetTgtCyc1 v u w₂ (b, a, c₂) huv.symm hw₂u.symm hw₂v hb' ha' hc₂'
          · rw [show D₂ = simpDet σ₂ (b, a, c₂) from rfl, h]
            exact hDetTgtCyc2 v u w₂ (b, a, c₂) huv.symm hw₂u.symm hw₂v hb' ha' hc₂'
        have ha_uv : Ψ a u + Ψ a v = 1 := by
          have hs : ∑ i ∈ ({u, v} : Finset (Fin N₁)), Ψ a i = ∑ i : Fin N₁, Ψ a i :=
            Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => ha_I.2.2 i (hI ▸ hi))
          rw [Finset.sum_pair huv, ha_I.2.1] at hs
          exact hs
        have hb_uv : Ψ b u + Ψ b v = 1 := by
          have hs : ∑ i ∈ ({u, v} : Finset (Fin N₁)), Ψ b i = ∑ i : Fin N₁, Ψ b i :=
            Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hb_I.2.2 i (hI ▸ hi))
          rw [Finset.sum_pair huv, hb_I.2.1] at hs
          exact hs
        have haw₁ : Ψ a w₁ = 0 := ha_I.2.2 w₁ (by
          rw [hI]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hw₁u, hw₁v⟩)
        have hbw₁ : Ψ b w₁ = 0 := hb_I.2.2 w₁ (by
          rw [hI]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hw₁u, hw₁v⟩)
        have haw₂ : Ψ a w₂ = 0 := ha_I.2.2 w₂ (by
          rw [hI]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hw₂u, hw₂v⟩)
        have hbw₂ : Ψ b w₂ = 0 := hb_I.2.2 w₂ (by
          rw [hI]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hw₂u, hw₂v⟩)
        have hau : Ψ a u = 1 - Ψ a v := by linarith only [ha_uv]
        have hbu : Ψ b u = 1 - Ψ b v := by linarith only [hb_uv]
        have hprod_eq : D₁ * D₂ = (Ψ b v - Ψ a v) ^ 2 * (Ψ c₁ w₁) * (Ψ c₂ w₂) := by
          rw [hD₁_red, hD₂_red]
          dsimp only [simpDet, det2D]
          rw [haw₁, hbw₁, haw₂, hbw₂, hau, hbu]
          ring
        have hprod_nn : 0 ≤ D₁ * D₂ := by
          rw [hprod_eq]
          exact mul_nonneg (mul_nonneg (sq_nonneg _) (hc₁_s₁.1 w₁)) (hc₂_s₂.1 w₂)
        exact lt_of_le_of_ne' hprod_nn (mul_ne_zero hD₁_ne hD₂_ne)
      rcases hCombPairClassify σ₁ u₀ v₀ hσ₁ hu₀_1 hv₀_1 huv₀ with
        ⟨w₁, hw₁u, hw₁v, hd₁, hem₁, hcyc₁⟩ | ⟨w₁, hw₁u, hw₁v, hd₁, hem₁, hcyc₁⟩
      · rcases hCombPairClassify σ₂ u₀ v₀ hσ₂ hu₀_2 hv₀_2 huv₀ with
          ⟨w₂, hw₂u, hw₂v, hd₂, hem₂, hcyc₂⟩ | ⟨w₂, hw₂u, hw₂v, hd₂, hem₂, hcyc₂⟩
        · exact False.elim (hNoSameEmit (u₀, v₀) hem₁ hem₂)
        · exact hOppHelper u₀ v₀ w₁ w₂ huv₀ hI_eq hw₁u hw₁v hd₁ hcyc₁ hw₂u hw₂v hd₂ hcyc₂
      · rcases hCombPairClassify σ₂ u₀ v₀ hσ₂ hu₀_2 hv₀_2 huv₀ with
          ⟨w₂, hw₂u, hw₂v, hd₂, hem₂, hcyc₂⟩ | ⟨w₂, hw₂u, hw₂v, hd₂, hem₂, hcyc₂⟩
        · have hI_swap : I_σ = {v₀, u₀} := by
            rw [hI_eq]; exact Finset.pair_comm u₀ v₀
          exact hOppHelper v₀ u₀ w₁ w₂ huv₀.symm hI_swap hw₁v hw₁u hd₁ hcyc₁ hw₂v hw₂u hd₂ hcyc₂
        · exact False.elim (hNoSameEmit (v₀, u₀) hem₁ hem₂)

  let σOf : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → CombTri N₁ := fun T =>
    if hT : T ∈ mTris then Classical.choose (hTriΨ T hT).2.2
    else (⟨0, hN₁⟩, ⟨0, hN₁⟩, ⟨0, hN₁⟩)
  let val : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → ℝ := fun T => simpDet (σOf T) T

  have hσOf_spec : ∀ T ∈ mTris,
      σOf T ∈ tris_ann ∧ ∀ q ∈ tri2Verts T, Ψ q ∈ zhSimplexCarrier N₁ (dTriFinset (σOf T)) := by
    intro T hT
    simp only [σOf, hT, ↓reduceDIte]
    exact Classical.choose_spec (hTriΨ T hT).2.2

  have hValNe : ∀ T ∈ mTris, val T ≠ 0 := by
    intro T hT
    obtain ⟨hσ_mem, hσ_verts⟩ := hσOf_spec T hT
    exact hLocalNe0 T (σOf T) (hDetPos T hT) (hTriΨ T hT).1 (hTriΨ T hT).2.1 hσ_mem hσ_verts

  have hTriVertsNeOfNe : ∀ T₁ ∈ mTris, ∀ T₂ ∈ mTris, T₁ ≠ T₂ → tri2Verts T₁ ≠ tri2Verts T₂ := by
    intro T₁ hT₁ T₂ hT₂ hne
    obtain ⟨r₁, hr₁_lt, hr₁_eq⟩ := List.mem_iff_getElem.mp hT₁
    obtain ⟨r₂, hr₂_lt, hr₂_eq⟩ := List.mem_iff_getElem.mp hT₂
    have hr_ne : (⟨r₁, hr₁_lt⟩ : Fin mTris.length) ≠ ⟨r₂, hr₂_lt⟩ := by
      intro hr
      have hr_val : r₁ = r₂ := Fin.mk.inj hr
      subst hr_val
      exact hne (hr₁_eq.symm.trans hr₂_eq)
    simpa only [hr₁_eq, hr₂_eq] using hVertsNe ⟨r₁, hr₁_lt⟩ ⟨r₂, hr₂_lt⟩ hr_ne

  have hValEdge : ∀ T₁ ∈ mTris, ∀ T₂ ∈ mTris, T₁ ≠ T₂ →
      (∃ a ∈ tri2Verts T₁ ∩ tri2Verts T₂, ∃ b ∈ tri2Verts T₁ ∩ tri2Verts T₂, a ≠ b) →
      0 < val T₁ * val T₂ := by
    rintro T₁ hT₁ T₂ hT₂ hne ⟨a, ⟨ha₁, ha₂⟩, b, ⟨hb₁, hb₂⟩, hab⟩
    have hV_ne := hTriVertsNeOfNe T₁ hT₁ T₂ hT₂ hne
    obtain ⟨hσ₁_mem, hσ₁_verts⟩ := hσOf_spec T₁ hT₁
    obtain ⟨hσ₂_mem, hσ₂_verts⟩ := hσOf_spec T₂ hT₂
    obtain ⟨c₁, hV₁, hH₁, hCases₁⟩ :=
      hTriPairClassify T₁ a b (σOf T₁) (hDetPos T₁ hT₁) ha₁ hb₁ hab
    obtain ⟨c₂, hV₂, hH₂, hCases₂⟩ :=
      hTriPairClassify T₂ a b (σOf T₂) (hDetPos T₂ hT₂) ha₂ hb₂ hab
    have hInter_ab : tri2Verts T₁ ∩ tri2Verts T₂ = ({a, b} : Set (ℝ × ℝ)) := by
      rw [hV₁, hV₂]
      apply Set.Subset.antisymm
      · rintro x ⟨hx1, hx2⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx1 hx2 ⊢
        rcases hx1 with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · rcases hx2 with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exfalso; apply hV_ne; rw [hV₁, hV₂]
      · rintro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        rcases hx with rfl | rfl
        · exact ⟨Or.inl rfl, Or.inl rfl⟩
        · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩
    have hHull_ab : triHull2D (a, b, c₁) ∩ triHull2D (a, b, c₂) =
        convexHull ℝ ({a, b} : Set (ℝ × ℝ)) := by
      rw [← hH₁, ← hH₂, hHullInter T₁ hT₁ T₂ hT₂, hInter_ab]
    have hSwapHull : ∀ c : ℝ × ℝ, triHull2D (b, a, c) = triHull2D (a, b, c) := fun c =>
      congrArg (convexHull ℝ) (hSetPerm b a c).2.2.2.1
    have ha_f : a ∈ S_fund := hVertInFund T₁ hT₁ a ha₁
    have hb_f : b ∈ S_fund := hVertInFund T₁ hT₁ b hb₁
    have hc₁_f : c₁ ∈ S_fund := hVertInFund T₁ hT₁ c₁ (hV₁.symm ▸ hMemV2 (a, b, c₁))
    have hc₂_f : c₂ ∈ S_fund := hVertInFund T₂ hT₂ c₂ (hV₂.symm ▸ hMemV2 (a, b, c₂))
    have ha_s₁ := hσ₁_verts a ha₁
    have hb_s₁ := hσ₁_verts b hb₁
    have hc₁_s₁ := hσ₁_verts c₁ (hV₁.symm ▸ hMemV2 (a, b, c₁))
    have ha_s₂ := hσ₂_verts a ha₂
    have hb_s₂ := hσ₂_verts b hb₂
    have hc₂_s₂ := hσ₂_verts c₂ (hV₂.symm ▸ hMemV2 (a, b, c₂))
    have hNe₁ := hValNe T₁ hT₁
    have hNe₂ := hValNe T₂ hT₂
    dsimp only [val] at hNe₁ hNe₂ ⊢
    rcases hCases₁ with ⟨h1_pos, hD1_eq⟩ | ⟨h1_neg, hD1_eq⟩
    · rcases hCases₂ with ⟨h2_pos, _⟩ | ⟨h2_neg, hD2_eq⟩
      · exact False.elim (hNoSameSide a b c₁ c₂ hHull_ab ⟨h1_pos, h2_pos⟩)
      · rw [hD1_eq, hD2_eq]
        exact hCanonicalEdgePos a b c₁ c₂ (σOf T₁) (σOf T₂) ha_f hb_f hc₁_f hc₂_f hab
          h1_pos h2_neg
          (hH₁ ▸ (hTriΨ T₁ hT₁).1)
          ((hH₂.trans (hSwapHull c₂).symm) ▸ (hTriΨ T₂ hT₂).1)
          (hH₁ ▸ (hTriΨ T₁ hT₁).2.1)
          hσ₁_mem hσ₂_mem ha_s₁ hb_s₁ hc₁_s₁ ha_s₂ hb_s₂ hc₂_s₂
          (hD1_eq ▸ hNe₁) (hD2_eq ▸ hNe₂)
    · rcases hCases₂ with ⟨h2_pos, hD2_eq⟩ | ⟨h2_neg, _⟩
      · rw [hD1_eq, hD2_eq, mul_comm]
        exact hCanonicalEdgePos a b c₂ c₁ (σOf T₂) (σOf T₁) ha_f hb_f hc₂_f hc₁_f hab
          h2_pos h1_neg
          (hH₂ ▸ (hTriΨ T₂ hT₂).1)
          ((hH₁.trans (hSwapHull c₁).symm) ▸ (hTriΨ T₁ hT₁).1)
          (hH₂ ▸ (hTriΨ T₂ hT₂).2.1)
          hσ₂_mem hσ₁_mem ha_s₂ hb_s₂ hc₂_s₂ ha_s₁ hb_s₁ hc₁_s₁
          (hD2_eq ▸ hNe₂) (hD1_eq ▸ hNe₁)
      · exfalso
        have hHull_ba : triHull2D (b, a, c₁) ∩ triHull2D (b, a, c₂) =
            convexHull ℝ ({b, a} : Set (ℝ × ℝ)) := by
          rw [hSwapHull c₁, hSwapHull c₂, hHull_ab]
          exact congrArg (convexHull ℝ) (Set.pair_comm a b)
        exact hNoSameSide b a c₁ c₂ hHull_ba ⟨h1_neg, h2_neg⟩

  
  clear hLocalNe0 hNodupFlatDisj hTriPairClassify hCramer2D hNoSameSide hCanonicalEdgePos
    hSimpHull hSimpProjInj hConvSimp

  
  let V_fin : Finset (ℝ × ℝ) := (mTris.flatMap (fun T => [T.1, T.2.1, T.2.2])).toFinset
  let W_fin : Finset (ℝ × ℝ) := V_fin.image G_inv
  let Ω₀ : Set (ℝ × ℝ) := {u ∈ R_open | u ∉ (W_fin : Set (ℝ × ℝ))}
  let Ω : Set (ℝ × ℝ) := {p ∈ U_fund | p ∉ (V_fin : Set (ℝ × ℝ))}

  have hMemVfin : ∀ T ∈ mTris, ∀ q ∈ tri2Verts T, q ∈ V_fin := by
    intro T hT q hq
    simp only [V_fin, List.mem_toFinset, List.mem_flatMap]
    refine ⟨T, hT, ?_⟩
    simp only [tri2Verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl
    · exact List.Mem.head _
    · exact List.Mem.tail _ (List.Mem.head _)
    · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))

  have hImgΩ₀ : G '' Ω₀ = Ω := by
    ext p
    constructor
    · rintro ⟨u, ⟨hu_R, hu_nW⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · change G_inv (G u) ∈ R_open; rwa [hG_left]
      · intro hGV
        exact hu_nW (Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨G u, Finset.mem_coe.mp hGV, hG_left u⟩))
    · rintro ⟨hp_U, hp_nV⟩
      refine ⟨G_inv p, ⟨hp_U, ?_⟩, hG_right p⟩
      intro hGW
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hGW) with ⟨q, hqV, hq_eq⟩
      have hpq : p = q := by
        calc p = G (G_inv p) := (hG_right p).symm
          _ = G (G_inv q) := by rw [hq_eq]
          _ = q := hG_right q
      exact hp_nV (hpq ▸ Finset.mem_coe.mpr hqV)

  have hAvoidIoo : ∀ S : Finset ℝ, ∃ t : ℝ, 0 < t ∧ t < 1 / 16 ∧ t ∉ S := by
    intro S
    by_contra hAll
    have hAll' : ∀ t : ℝ, 0 < t → t < 1 / 16 → t ∈ S := fun t h1 h2 => by
      by_contra hnot
      exact hAll ⟨t, h1, h2, hnot⟩
    let D_S : ℝ := 16 * ((S.card : ℝ) + 2)
    have hScard_nn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg S.card
    have hDS_pos : 0 < D_S := by dsimp only [D_S]; linarith only [hScard_nn]
    let g : Fin (S.card + 1) → ℝ := fun k => ((k.val : ℝ) + 1) / D_S
    have hg_inj : Function.Injective g := by
      intro k₁ k₂ hk
      have hk1 : ((k₁.val : ℝ) + 1) = g k₁ * D_S := (div_mul_cancel₀ _ (ne_of_gt hDS_pos)).symm
      have hk2 : ((k₂.val : ℝ) + 1) = g k₂ * D_S := (div_mul_cancel₀ _ (ne_of_gt hDS_pos)).symm
      rw [hk] at hk1
      have hreal : (k₁.val : ℝ) = (k₂.val : ℝ) := by linarith only [hk1, hk2]
      exact Fin.ext (Nat.cast_inj.mp hreal)
    have hg_mem : ∀ k : Fin (S.card + 1), g k ∈ S := by
      intro k
      have hk_nn : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg k.val
      have hpos : 0 < g k := div_pos (by linarith only [hk_nn]) hDS_pos
      have hlt : g k < 1 / 16 := by
        change ((k.val : ℝ) + 1) / D_S < 1 / 16
        rw [div_lt_iff₀ hDS_pos]
        dsimp only [D_S]
        have hk_lt : (k.val : ℝ) < ((S.card + 1 : ℕ) : ℝ) := Nat.cast_lt.mpr k.isLt
        push_cast at hk_lt
        linarith only [hk_lt]
      exact hAll' (g k) hpos hlt
    have hsub : Finset.univ.image g ⊆ S := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      exact hg_mem k
    have hcard1 : (Finset.univ.image g).card = S.card + 1 := by
      rw [Finset.card_image_of_injective Finset.univ hg_inj, Finset.card_univ, Fintype.card_fin]
    have hcard2 : (Finset.univ.image g).card ≤ S.card := Finset.card_le_card hsub
    omega

  have hConvR : Convex ℝ R_open := by
    have h1DOpen : ∀ (x y lo hi a : ℝ),
        0 ≤ a → 0 ≤ 1 - a → lo < x → x < hi → lo < y → y < hi →
        lo < a * x + (1 - a) * y ∧ a * x + (1 - a) * y < hi := by
      intro x y lo hi a ha hb hxl hxh hyl hyh
      by_cases ha0 : a = 0
      · subst ha0; constructor <;> linarith only [hyl, hyh]
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have h1 : 0 < a * (x - lo) := mul_pos ha_pos (sub_pos.mpr hxl)
        have h2 : 0 ≤ (1 - a) * (y - lo) := mul_nonneg hb (le_of_lt (sub_pos.mpr hyl))
        have h3 : 0 < a * (hi - x) := mul_pos ha_pos (sub_pos.mpr hxh)
        have h4 : 0 ≤ (1 - a) * (hi - y) := mul_nonneg hb (le_of_lt (sub_pos.mpr hyh))
        constructor <;> linarith only [h1, h2, h3, h4]
    rintro x ⟨hx1, hx2, hx3, hx4⟩ y ⟨hy1, hy2, hy3, hy4⟩ a b ha hb hab
    have hb_eq : b = 1 - a := by linarith only [hab]
    subst hb_eq
    obtain ⟨hc1, hc2⟩ := h1DOpen x.1 y.1 (-(1 / 8)) (1 / 8) a ha hb hx1 hx2 hy1 hy2
    obtain ⟨hc3, hc4⟩ := h1DOpen x.2 y.2 0 1 a ha hb hx3 hx4 hy3 hy4
    exact ⟨hc1, hc2, hc3, hc4⟩

  have hConvSeg : ∀ x y : ℝ × ℝ, Convex ℝ (segment ℝ x y) := by
    rintro x y _ ⟨a₁, b₁, ha₁, hb₁, hab₁, rfl⟩ _ ⟨a₂, b₂, ha₂, hb₂, hab₂, rfl⟩ u v hu hv huv
    refine ⟨u * a₁ + v * a₂, u * b₁ + v * b₂,
      add_nonneg (mul_nonneg hu ha₁) (mul_nonneg hv ha₂),
      add_nonneg (mul_nonneg hu hb₁) (mul_nonneg hv hb₂),
      by calc (u * a₁ + v * a₂) + (u * b₁ + v * b₂)
          = u * (a₁ + b₁) + v * (a₂ + b₂) := by ring
        _ = u * 1 + v * 1 := by rw [hab₁, hab₂]
        _ = 1 := by linarith only [huv], ?_⟩
    ext <;> dsimp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      ring

  have hPreΩ₀ : IsPreconnected Ω₀ := by
    refine isPreconnected_of_forall_pair (fun u hu v hv => ?_)
    obtain ⟨t₀, ht₀_pos, ht₀_lt, ht₀_avoid⟩ :=
      hAvoidIoo (insert u.2 (insert v.2 (W_fin.image Prod.snd)))
    have ht₀_nu : t₀ ≠ u.2 := fun h => ht₀_avoid (Finset.mem_insert.mpr (Or.inl h))
    have ht₀_nv : t₀ ≠ v.2 :=
      fun h => ht₀_avoid (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl h))))
    let badTheta : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun base w =>
      base.1 + (w.1 - base.1) * (t₀ - base.2) / (w.2 - base.2)
    obtain ⟨θ_s, hθ_pos, hθ_lt, hθ_avoid⟩ :=
      hAvoidIoo (W_fin.image (badTheta u) ∪ W_fin.image (badTheta v))
    let r₀ : ℝ × ℝ := (θ_s, t₀)
    have hr₀_R : r₀ ∈ R_open :=
      ⟨by dsimp only [r₀]; linarith only [hθ_pos],
       by dsimp only [r₀]; linarith only [hθ_lt],
       ht₀_pos,
       by dsimp only [r₀]; linarith only [ht₀_lt]⟩
    have hSegSub : ∀ base ∈ Ω₀, t₀ ≠ base.2 →
        (∀ w ∈ W_fin, θ_s ≠ badTheta base w) → segment ℝ base r₀ ⊆ Ω₀ := by
      intro base hbase ht_ne hθ_ne z hz_seg
      rcases hz_seg with ⟨a, b, ha, hb, hab, rfl⟩
      refine ⟨hConvR hbase.1 hr₀_R ha hb hab, ?_⟩
      intro hw_mem
      have hwW : a • base + b • r₀ ∈ W_fin := Finset.mem_coe.mp hw_mem
      by_cases hb0 : b = 0
      · have ha1 : a = 1 := by linarith only [hab, hb0]
        subst hb0 ha1
        simp only [one_smul, zero_smul, add_zero] at hw_mem
        exact hbase.2 hw_mem
      · have ha_eq : a = 1 - b := by linarith only [hab]
        have hw1 : (a • base + b • r₀).1 - base.1 = b * (θ_s - base.1) := by
          change a * base.1 + b * θ_s - base.1 = b * (θ_s - base.1)
          rw [ha_eq]; ring
        have hw2 : (a • base + b • r₀).2 - base.2 = b * (t₀ - base.2) := by
          change a * base.2 + b * t₀ - base.2 = b * (t₀ - base.2)
          rw [ha_eq]; ring
        have hbad : badTheta base (a • base + b • r₀) = θ_s := by
          dsimp only [badTheta]
          rw [hw1, hw2]
          have hmul : b * (θ_s - base.1) * (t₀ - base.2) =
              (θ_s - base.1) * (b * (t₀ - base.2)) := by ring
          rw [hmul, mul_div_cancel_right₀ _ (mul_ne_zero hb0 (sub_ne_zero.mpr ht_ne))]
          ring
        exact hθ_ne (a • base + b • r₀) hwW hbad.symm
    have hSeg_u : segment ℝ u r₀ ⊆ Ω₀ := hSegSub u hu ht₀_nu (fun w hw hEq =>
      hθ_avoid (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w, hw, hEq.symm⟩)))
    have hSeg_v : segment ℝ r₀ v ⊆ Ω₀ := by
      rw [segment_symm ℝ r₀ v]
      exact hSegSub v hv ht₀_nv (fun w hw hEq =>
        hθ_avoid (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w, hw, hEq.symm⟩)))
    refine ⟨segment ℝ u r₀ ∪ segment ℝ r₀ v, Set.union_subset hSeg_u hSeg_v,
      Or.inl (left_mem_segment ℝ u r₀), Or.inr (right_mem_segment ℝ r₀ v), ?_⟩
    exact IsPreconnected.union r₀ (right_mem_segment ℝ u r₀) (left_mem_segment ℝ r₀ v)
      (hConvSeg u r₀).isPreconnected (hConvSeg r₀ v).isPreconnected

  have hPreΩ : IsPreconnected Ω := by
    rw [← hImgΩ₀]
    exact hPreΩ₀.image G hContG.continuousOn

  let baryOf : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → ℝ × ℝ := fun T =>
    (1 / 3 : ℝ) • T.1 + (1 / 3 : ℝ) • T.2.1 + (1 / 3 : ℝ) • T.2.2

  have hBaryOwner : ∀ T ∈ mTris,
      baryOf T ∈ Ω ∧ ∀ T' ∈ mTris, baryOf T ∈ triHull2D T' → T' = T := by
    intro T hT
    let q₀ := T.1
    let q₁ := T.2.1
    let q₂ := T.2.2
    have hD : 0 < det2D (q₁ - q₀) (q₂ - q₀) := hDetPos T hT
    have hb_U : baryOf T ∈ U_fund :=
      hStrictInU q₀ q₁ q₂ (1 / 3) (1 / 3) (1 / 3)
        (hVertInFund T hT q₀ (hMemV0 T))
        (hVertInFund T hT q₁ (hMemV1 T))
        (hVertInFund T hT q₂ (hMemV2 T))
        hD (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hb_T : baryOf T ∈ triHull2D T :=
      hBaryMemHull q₀ q₁ q₂ (1 / 3) (1 / 3) (1 / 3)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hb_not_verts : baryOf T ∉ tri2Verts T := by
      intro hmem
      have hd_b : det2D (q₁ - q₀) (baryOf T - q₀) = (1 / 3) * det2D (q₁ - q₀) (q₂ - q₀) := by
        dsimp only [baryOf, q₀, q₁, q₂, det2D, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
          Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      simp only [tri2Verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with h0 | h1 | h2
      · rw [h0] at hd_b
        have hz : det2D (q₁ - q₀) (T.1 - q₀) = 0 := by
          dsimp only [q₀, det2D, Prod.fst_sub, Prod.snd_sub]; ring
        linarith only [hD, hd_b, hz]
      · rw [h1] at hd_b
        have hz : det2D (q₁ - q₀) (T.2.1 - q₀) = 0 := by
          dsimp only [q₀, q₁, det2D, Prod.fst_sub, Prod.snd_sub]; ring
        linarith only [hD, hd_b, hz]
      · have hd_b2 : det2D (q₂ - q₁) (baryOf T - q₁) = (1 / 3) * det2D (q₁ - q₀) (q₂ - q₀) := by
          dsimp only [baryOf, q₀, q₁, q₂, det2D, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
            Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        rw [h2] at hd_b2
        have hz : det2D (q₂ - q₁) (T.2.2 - q₁) = 0 := by
          dsimp only [q₂, det2D, Prod.fst_sub, Prod.snd_sub]; ring
        linarith only [hD, hd_b2, hz]
    have hUnique : ∀ T' ∈ mTris, baryOf T ∈ triHull2D T' → T' = T := by
      intro T' hT' hb_T'
      by_contra hne
      have hV_ne := hTriVertsNeOfNe T hT T' hT' (Ne.symm hne)
      have h01 : q₀ ≠ q₁ := by
        intro heq
        have hz : det2D (q₁ - q₀) (q₂ - q₀) = 0 := by
          rw [heq]; dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
        linarith only [hD, hz]
      have h12 : q₁ ≠ q₂ := by
        intro heq
        have hz : det2D (q₁ - q₀) (q₂ - q₀) = 0 := by
          rw [heq]; dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
        linarith only [hD, hz]
      have h20 : q₂ ≠ q₀ := by
        intro heq
        have hz : det2D (q₁ - q₀) (q₂ - q₀) = 0 := by
          rw [heq]; dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]; ring
        linarith only [hD, hz]
      have hNotAll : ¬ (q₀ ∈ tri2Verts T' ∧ q₁ ∈ tri2Verts T' ∧ q₂ ∈ tri2Verts T') := by
        rintro ⟨hm0, hm1, hm2⟩
        let F_T : Finset (ℝ × ℝ) := {q₀, q₁, q₂}
        let F_T' : Finset (ℝ × ℝ) := {T'.1, T'.2.1, T'.2.2}
        have hcF : F_T.card = 3 := by
          dsimp only [F_T]
          rw [Finset.card_insert_of_notMem
                (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h01, h20.symm⟩),
              Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; exact h12),
              Finset.card_singleton]
        have hcF' : F_T'.card ≤ 3 :=
          le_trans (Finset.card_insert_le _ _)
            (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _)
              (by rw [Finset.card_singleton])))
        have hsubF : F_T ⊆ F_T' := by
          intro x hx
          simp only [F_T, F_T', Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          simp only [tri2Verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hm0 hm1 hm2
          rcases hx with rfl | rfl | rfl <;> assumption
        have heqF : F_T = F_T' := Finset.eq_of_subset_of_card_le hsubF (by omega)
        have heqSet : tri2Verts T = tri2Verts T' := by
          ext x
          have hiff : x ∈ F_T ↔ x ∈ F_T' := by rw [heqF]
          simpa only [F_T, F_T', q₀, q₁, q₂, tri2Verts, Finset.mem_insert, Finset.mem_singleton,
            Set.mem_insert_iff, Set.mem_singleton_iff] using hiff
        exact hV_ne heqSet
      have hb_inter : baryOf T ∈ convexHull ℝ (tri2Verts T ∩ tri2Verts T') := by
        rw [← hHullInter T hT T' hT']
        exact ⟨hb_T, hb_T'⟩
      by_cases hq₀_in : q₀ ∈ tri2Verts T'
      · by_cases hq₁_in : q₁ ∈ tri2Verts T'
        · have hq₂_nin : q₂ ∉ tri2Verts T' := fun h2 => hNotAll ⟨hq₀_in, hq₁_in, h2⟩
          have hSub01 : tri2Verts T ∩ tri2Verts T' ⊆ ({q₀, q₁} : Set (ℝ × ℝ)) := by
            rintro x ⟨hxT, hxT'⟩
            simp only [tri2Verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hxT ⊢
            rcases hxT with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd hxT' hq₂_nin
          have hb_01 : baryOf T ∈ convexHull ℝ ({q₀, q₁} : Set (ℝ × ℝ)) :=
            convexHull_min (hSub01.trans (subset_convexHull ℝ _)) (convex_convexHull ℝ _) hb_inter
          have hzero := hLineHullZero q₀ q₁ (baryOf T) hb_01
          have hpos : det2D (q₁ - q₀) (baryOf T - q₀) = (1 / 3) * det2D (q₁ - q₀) (q₂ - q₀) := by
            dsimp only [baryOf, q₀, q₁, q₂, det2D, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
              Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
            ring
          linarith only [hD, hzero, hpos]
        · have hSub20 : tri2Verts T ∩ tri2Verts T' ⊆ ({q₂, q₀} : Set (ℝ × ℝ)) := by
            rintro x ⟨hxT, hxT'⟩
            simp only [tri2Verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hxT ⊢
            rcases hxT with rfl | rfl | rfl
            · exact Or.inr rfl
            · exact absurd hxT' hq₁_in
            · exact Or.inl rfl
          have hb_20 : baryOf T ∈ convexHull ℝ ({q₂, q₀} : Set (ℝ × ℝ)) :=
            convexHull_min (hSub20.trans (subset_convexHull ℝ _)) (convex_convexHull ℝ _) hb_inter
          have hzero := hLineHullZero q₂ q₀ (baryOf T) hb_20
          have hpos : det2D (q₀ - q₂) (baryOf T - q₂) = (1 / 3) * det2D (q₁ - q₀) (q₂ - q₀) := by
            dsimp only [baryOf, q₀, q₁, q₂, det2D, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
              Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
            ring
          linarith only [hD, hzero, hpos]
      · have hSub12 : tri2Verts T ∩ tri2Verts T' ⊆ ({q₁, q₂} : Set (ℝ × ℝ)) := by
          rintro x ⟨hxT, hxT'⟩
          simp only [tri2Verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hxT ⊢
          rcases hxT with rfl | rfl | rfl
          · exact absurd hxT' hq₀_in
          · exact Or.inl rfl
          · exact Or.inr rfl
        have hb_12 : baryOf T ∈ convexHull ℝ ({q₁, q₂} : Set (ℝ × ℝ)) :=
          convexHull_min (hSub12.trans (subset_convexHull ℝ _)) (convex_convexHull ℝ _) hb_inter
        have hzero := hLineHullZero q₁ q₂ (baryOf T) hb_12
        have hpos : det2D (q₂ - q₁) (baryOf T - q₁) = (1 / 3) * det2D (q₁ - q₀) (q₂ - q₀) := by
          dsimp only [baryOf, q₀, q₁, q₂, det2D, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
            Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        linarith only [hD, hzero, hpos]
    refine ⟨⟨hb_U, ?_⟩, hUnique⟩
    intro hb_V
    have hmem : baryOf T ∈ mTris.flatMap (fun T' => [T'.1, T'.2.1, T'.2.2]) :=
      List.mem_toFinset.mp (Finset.mem_coe.mp hb_V)
    rcases List.mem_flatMap.mp hmem with ⟨T', hT', hb_list⟩
    have hb_verts' : baryOf T ∈ tri2Verts T' := by
      rcases List.mem_cons.mp hb_list with h | h
      · exact h ▸ hMemV0 T'
      · rcases List.mem_cons.mp h with h | h
        · exact h ▸ hMemV1 T'
        · rcases List.mem_cons.mp h with h | h
          · exact h ▸ hMemV2 T'
          · cases h
    have hEqT : T' = T := hUnique T' hT' (subset_convexHull ℝ _ hb_verts')
    exact hb_not_verts (hEqT ▸ hb_verts')

  have hCompactTri : ∀ T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ), IsCompact (triHull2D T) := by
    intro T
    let Φ_T : ℝ × ℝ → ℝ × ℝ := fun uv =>
      (1 - uv.1) • T.1 + (uv.1 * (1 - uv.2)) • T.2.1 + (uv.1 * uv.2) • T.2.2
    have hContΦ : Continuous Φ_T := by
      dsimp only [Φ_T]
      exact (((continuous_const.sub continuous_fst).smul continuous_const).add
        ((continuous_fst.mul (continuous_const.sub continuous_snd)).smul continuous_const)).add
        ((continuous_fst.mul continuous_snd).smul continuous_const)
    have hImg : Φ_T '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) = triHull2D T := by
      apply Set.Subset.antisymm
      · rintro _ ⟨⟨u, v⟩, ⟨⟨hu0, hu1⟩, ⟨hv0, hv1⟩⟩, rfl⟩
        have h1u : 0 ≤ 1 - u := by linarith only [hu1]
        have h1v : 0 ≤ 1 - v := by linarith only [hv1]
        exact hBaryMemHull T.1 T.2.1 T.2.2 (1 - u) (u * (1 - v)) (u * v)
          h1u (mul_nonneg hu0 h1v) (mul_nonneg hu0 hv0) (by ring)
      · intro p hp
        obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hw_sum, rfl⟩ := hHullToBary T p hp
        by_cases h12 : w₁ + w₂ = 0
        · have hw₁0 : w₁ = 0 := by linarith only [hw₁, hw₂, h12]
          have hw₂0 : w₂ = 0 := by linarith only [hw₁, hw₂, h12]
          have hw₀1 : w₀ = 1 := by linarith only [hw_sum, hw₁0, hw₂0]
          refine ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩, ?_⟩
          subst hw₀1 hw₁0 hw₂0
          ext <;> dsimp only [Φ_T, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul] <;> ring
        · have h12_pos : 0 < w₁ + w₂ := lt_of_le_of_ne (by linarith only [hw₁, hw₂]) (Ne.symm h12)
          refine ⟨(w₁ + w₂, w₂ / (w₁ + w₂)),
            ⟨⟨by linarith only [hw₁, hw₂], by linarith only [hw₀, hw_sum]⟩,
             ⟨div_nonneg hw₂ (le_of_lt h12_pos),
              by rw [div_le_iff₀ h12_pos]; linarith only [hw₁]⟩⟩, ?_⟩
          have hmul1 : (w₁ + w₂) * (1 - w₂ / (w₁ + w₂)) = w₁ := by
            rw [mul_sub, mul_one, mul_div_cancel₀ _ h12, add_sub_cancel_right]
          have hmul2 : (w₁ + w₂) * (w₂ / (w₁ + w₂)) = w₂ := mul_div_cancel₀ _ h12
          have hw₀_eq : 1 - (w₁ + w₂) = w₀ := by linarith only [hw_sum]
          dsimp only [Φ_T]
          rw [hw₀_eq, hmul1, hmul2]
    rw [← hImg]
    exact (isCompact_Icc.prod isCompact_Icc).image hContΦ

  have hClosedHullList : ∀ (P : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → Prop)
      (L : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
      IsClosed {x : ℝ × ℝ | ∃ T ∈ L, P T ∧ x ∈ triHull2D T} := by
    intro P L
    induction L with
    | nil =>
      have hemp : {x : ℝ × ℝ | ∃ T ∈ ([] : List _), P T ∧ x ∈ triHull2D T} = ∅ := by
        ext x
        simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, h, _⟩
        cases h
      rw [hemp]; exact isClosed_empty
    | cons T ts ih =>
      by_cases hPT : P T
      · have hEq : {x : ℝ × ℝ | ∃ T' ∈ T :: ts, P T' ∧ x ∈ triHull2D T'} =
            triHull2D T ∪ {x : ℝ × ℝ | ∃ T' ∈ ts, P T' ∧ x ∈ triHull2D T'} := by
          ext x
          constructor
          · rintro ⟨T', hmem, hP, hx⟩
            rcases List.mem_cons.mp hmem with rfl | hts
            · exact Or.inl hx
            · exact Or.inr ⟨T', hts, hP, hx⟩
          · rintro (hx | ⟨T', hts, hP, hx⟩)
            · exact ⟨T, List.Mem.head _, hPT, hx⟩
            · exact ⟨T', List.Mem.tail _ hts, hP, hx⟩
        rw [hEq]
        exact (hCompactTri T).isClosed.union ih
      · have hEq : {x : ℝ × ℝ | ∃ T' ∈ T :: ts, P T' ∧ x ∈ triHull2D T'} =
            {x : ℝ × ℝ | ∃ T' ∈ ts, P T' ∧ x ∈ triHull2D T'} := by
          ext x
          constructor
          · rintro ⟨T', hmem, hP, hx⟩
            rcases List.mem_cons.mp hmem with rfl | hts
            · exact absurd hP hPT
            · exact ⟨T', hts, hP, hx⟩
          · rintro ⟨T', hts, hP, hx⟩
            exact ⟨T', List.Mem.tail _ hts, hP, hx⟩
        rw [hEq]; exact ih

  let K_pos : Set (ℝ × ℝ) := {x : ℝ × ℝ | ∃ T ∈ mTris, 0 < val T ∧ x ∈ triHull2D T}
  let K_neg : Set (ℝ × ℝ) := {x : ℝ × ℝ | ∃ T ∈ mTris, val T < 0 ∧ x ∈ triHull2D T}

  have hΩ_cov : Ω ⊆ K_pos ∪ K_neg := by
    intro x hx
    have hx_fund : x ∈ S_fund := hHalf_sub_fund (hU_sub_half hx.1)
    rw [hCovFund] at hx_fund
    rcases hx_fund with ⟨T, hT, hxT⟩
    rcases lt_or_gt_of_ne (hValNe T hT) with hneg | hpos
    · exact Or.inr ⟨T, hT, hneg, hxT⟩
    · exact Or.inl ⟨T, hT, hpos, hxT⟩

  have hΩ_disj : Ω ∩ (K_pos ∩ K_neg) = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hxΩ, ⟨T₁, hT₁, hpos₁, hxT₁⟩, ⟨T₂, hT₂, hneg₂, hxT₂⟩⟩
    have hne : T₁ ≠ T₂ := fun hEq => by subst hEq; linarith only [hpos₁, hneg₂]
    have hx_inter : x ∈ convexHull ℝ (tri2Verts T₁ ∩ tri2Verts T₂) := by
      rw [← hHullInter T₁ hT₁ T₂ hT₂]
      exact ⟨hxT₁, hxT₂⟩
    let E : Set (ℝ × ℝ) := tri2Verts T₁ ∩ tri2Verts T₂
    have hE_ne : E.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hx_emp : x ∈ (convexHull ℝ (∅ : Set (ℝ × ℝ))) := hemp ▸ hx_inter
      rw [convexHull_empty] at hx_emp
      exact hx_emp
    obtain ⟨a, haE⟩ := hE_ne
    have hex_b : ∃ b ∈ E, a ≠ b := by
      by_contra hAllEq
      have hAllEq' : ∀ y ∈ E, a = y := fun y hy => by
        by_contra hne'
        exact hAllEq ⟨y, hy, hne'⟩
      have hE_sub : E = {a} := by
        apply Set.Subset.antisymm
        · intro y hy; exact Set.mem_singleton_iff.mpr (hAllEq' y hy).symm
        · intro y hy; rw [Set.mem_singleton_iff.mp hy]; exact haE
      have hx_sing : x ∈ convexHull ℝ ({a} : Set (ℝ × ℝ)) := hE_sub ▸ hx_inter
      rw [convexHull_singleton] at hx_sing
      have hxa : x = a := Set.mem_singleton_iff.mp hx_sing
      exact hxΩ.2 (hxa ▸ Finset.mem_coe.mpr (hMemVfin T₁ hT₁ a haE.1))
    obtain ⟨b, hbE, hab⟩ := hex_b
    have hprod := hValEdge T₁ hT₁ T₂ hT₂ hne ⟨a, haE, b, hbE, hab⟩
    linarith only [hprod, mul_neg_of_pos_of_neg hpos₁ hneg₂]

  have hUniformSign : (∀ T ∈ mTris, 0 < val T) ∨ (∀ T ∈ mTris, val T < 0) := by
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hPreΩ K_pos K_neg
      (hClosedHullList (fun T => 0 < val T) mTris)
      (hClosedHullList (fun T => val T < 0) mTris)
      hΩ_cov hΩ_disj with hSubPos | hSubNeg
    · left
      intro T hT
      obtain ⟨hbΩ, hUniq⟩ := hBaryOwner T hT
      rcases hSubPos hbΩ with ⟨T', hT', hpos', hbT'⟩
      rwa [← hUniq T' hT' hbT']
    · right
      intro T hT
      obtain ⟨hbΩ, hUniq⟩ := hBaryOwner T hT
      rcases hSubNeg hbΩ with ⟨T', hT', hneg', hbT'⟩
      rwa [← hUniq T' hT' hbT']

  
  clear hΩ_disj hΩ_cov K_pos K_neg hClosedHullList hCompactTri hBaryOwner baryOf hPreΩ hPreΩ₀
    hConvSeg hConvR hAvoidIoo hImgΩ₀ hMemVfin Ω Ω₀ W_fin V_fin
    hValEdge hTriVertsNeOfNe hLineHullZero hStrictInU hVertInFund hU_sub_half
    hGinv_bary hGinv_det hContG hG_right hG_left U_fund R_open G_inv G

  
  have hConj1 : ∀ v : Fin N₁,
      ∃ T ∈ mTris, ∃ q ∈ tri2Verts T, q ∈ S_half ∧ Ψ q = Pi.single v (1 : ℝ) := by
    intro v
    obtain ⟨p, hp_half, hpΨ⟩ := hVertHalf v
    have hp_fund : p ∈ S_fund := hHalf_sub_fund hp_half
    rw [hCovFund] at hp_fund
    obtain ⟨T, hT, hp_hull⟩ := hp_fund
    obtain ⟨⟨A_T, hEqA⟩, hInjT, σ, _, hσ_verts⟩ := hTriΨ T hT
    obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hw_sum, hp_eq⟩ := hHullToBary T p hp_hull
    have hΨp : Ψ p = w₀ • Ψ T.1 + w₁ • Ψ T.2.1 + w₂ • Ψ T.2.2 := by
      rw [hp_eq]
      exact hAffBary T.1 T.2.1 T.2.2 A_T hEqA w₀ w₁ w₂ hw₀ hw₁ hw₂ hw_sum
    have hExtreme : ∀ z ∈ zhSimplexCarrier N₁ (dTriFinset σ),
        z v ≤ 1 ∧ (z v = 1 → z = Pi.single v (1 : ℝ)) := by
      intro z hz
      have hzv_le : z v ≤ 1 := by
        calc z v ≤ ∑ i : Fin N₁, z i := Finset.single_le_sum (fun i _ => hz.1 i) (Finset.mem_univ v)
          _ = 1 := hz.2.1
      refine ⟨hzv_le, fun hzv1 => ?_⟩
      ext j
      by_cases hjv : j = v
      · subst hjv; rw [hzv1, Pi.single_eq_same]
      · have hpair_le : z v + z j ≤ 1 := by
          calc z v + z j = ∑ i ∈ ({v, j} : Finset (Fin N₁)), z i :=
                (Finset.sum_pair (Ne.symm hjv)).symm
            _ ≤ ∑ i : Fin N₁, z i :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hz.1 i)
            _ = 1 := hz.2.1
        have hzj0 : z j = 0 := by linarith only [hzv1, hpair_le, hz.1 j]
        rw [hzj0, Pi.single_eq_of_ne hjv]
    obtain ⟨hz0_le, hz0_eq⟩ := hExtreme (Ψ T.1) (hσ_verts T.1 (hMemV0 T))
    obtain ⟨hz1_le, hz1_eq⟩ := hExtreme (Ψ T.2.1) (hσ_verts T.2.1 (hMemV1 T))
    obtain ⟨hz2_le, hz2_eq⟩ := hExtreme (Ψ T.2.2) (hσ_verts T.2.2 (hMemV2 T))
    have hpv1 : w₀ * Ψ T.1 v + w₁ * Ψ T.2.1 v + w₂ * Ψ T.2.2 v = 1 := by
      have hpv := congrFun hΨp v
      rw [hpΨ, Pi.single_eq_same] at hpv
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hpv.symm
    have hex_q : ∃ q ∈ tri2Verts T, Ψ q v = 1 := by
      by_contra hNone
      have hNone' : ∀ q ∈ tri2Verts T, Ψ q v ≠ 1 := fun q hq h1 => hNone ⟨q, hq, h1⟩
      have h0_lt : Ψ T.1 v < 1 := lt_of_le_of_ne hz0_le (hNone' T.1 (hMemV0 T))
      have h1_lt : Ψ T.2.1 v < 1 := lt_of_le_of_ne hz1_le (hNone' T.2.1 (hMemV1 T))
      have h2_lt : Ψ T.2.2 v < 1 := lt_of_le_of_ne hz2_le (hNone' T.2.2 (hMemV2 T))
      have hd0 : 0 ≤ w₀ * (1 - Ψ T.1 v) := mul_nonneg hw₀ (le_of_lt (sub_pos.mpr h0_lt))
      have hd1 : 0 ≤ w₁ * (1 - Ψ T.2.1 v) := mul_nonneg hw₁ (le_of_lt (sub_pos.mpr h1_lt))
      have hd2 : 0 ≤ w₂ * (1 - Ψ T.2.2 v) := mul_nonneg hw₂ (le_of_lt (sub_pos.mpr h2_lt))
      have hd_sum : w₀ * (1 - Ψ T.1 v) + w₁ * (1 - Ψ T.2.1 v) + w₂ * (1 - Ψ T.2.2 v) = 0 := by
        calc w₀ * (1 - Ψ T.1 v) + w₁ * (1 - Ψ T.2.1 v) + w₂ * (1 - Ψ T.2.2 v)
            = (w₀ + w₁ + w₂) - (w₀ * Ψ T.1 v + w₁ * Ψ T.2.1 v + w₂ * Ψ T.2.2 v) := by ring
          _ = 1 - 1 := by rw [hw_sum, hpv1]
          _ = 0 := by ring
      have hw₀0 : w₀ = 0 := (mul_eq_zero.mp (by linarith only [hd0, hd1, hd2, hd_sum])).resolve_right
        (ne_of_gt (sub_pos.mpr h0_lt))
      have hw₁0 : w₁ = 0 := (mul_eq_zero.mp (by linarith only [hd0, hd1, hd2, hd_sum])).resolve_right
        (ne_of_gt (sub_pos.mpr h1_lt))
      have hw₂0 : w₂ = 0 := (mul_eq_zero.mp (by linarith only [hd0, hd1, hd2, hd_sum])).resolve_right
        (ne_of_gt (sub_pos.mpr h2_lt))
      linarith only [hw_sum, hw₀0, hw₁0, hw₂0]
    obtain ⟨q, hq_mem, hqv1⟩ := hex_q
    have hΨq : Ψ q = Pi.single v (1 : ℝ) := by
      simp only [tri2Verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hq_mem
      rcases hq_mem with rfl | rfl | rfl
      · exact hz0_eq hqv1
      · exact hz1_eq hqv1
      · exact hz2_eq hqv1
    have hqp : q = p :=
      hInjT (subset_convexHull ℝ _ hq_mem) hp_hull (hΨq.trans hpΨ.symm)
    exact ⟨T, hT, q, hq_mem, hqp ▸ hp_half, hΨq⟩

  
  let u_p : Fin N₁ := cyc_p[i₀.val]'i₀.isLt
  let v_p : Fin N₁ :=
    cyc_p[(i₀.val + 1) % cyc_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₀.isLt))
  have huv_p : u_p ≠ v_p := by
    have hidx_ne : i₀.val ≠ (i₀.val + 1) % cyc_p.length := by
      by_cases hlt : i₀.val + 1 < cyc_p.length
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · have heq : i₀.val + 1 = cyc_p.length := by omega
        rw [heq, Nat.mod_self]; omega
    intro heq
    exact hidx_ne ((List.Nodup.getElem_inj_iff hcycp_nodup).mp heq)

  have hvu_not_dir : (v_p, u_p) ∉ combDirEdges tris_ann := by
    have huv_mem : (u_p, v_p) ∈ cut2eCycleDirEdges cyc_p :=
      List.mem_map.mpr ⟨i₀, List.mem_finRange i₀, rfl⟩
    exact (hBdry_dir (u_p, v_p) (List.mem_append_left _ huv_mem)).2

  obtain ⟨intEdges, hPerm⟩ := hPermEdges
  have he_tri : (A_east, B_east) ∈ triDirEdges mTris :=
    hPerm.mem_iff.mpr (List.mem_append_left _ (List.mem_append_left _ heEast))
  obtain ⟨T_star, hT_star, he_in⟩ := List.mem_flatMap.mp he_tri
  have hex_C : ∃ C_star : ℝ × ℝ,
      A_east ∈ tri2Verts T_star ∧ B_east ∈ tri2Verts T_star ∧ C_star ∈ tri2Verts T_star ∧
      val T_star = simpDet (σOf T_star) (A_east, B_east, C_star) := by
    rcases T_star with ⟨q₀, q₁, q₂⟩
    rcases List.mem_cons.mp he_in with h | h
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exact ⟨q₂, hMemV0 _, hMemV1 _, hMemV2 _, rfl⟩
    · rcases List.mem_cons.mp h with h | h
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact ⟨q₀, hMemV1 _, hMemV2 _, hMemV0 _,
          (hDetDomCyc1 (σOf (q₀, A_east, B_east)) q₀ A_east B_east).symm⟩
      · rcases List.mem_cons.mp h with h | h
        · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          exact ⟨q₁, hMemV2 _, hMemV0 _, hMemV1 _,
            (hDetDomCyc2 (σOf (B_east, q₁, A_east)) B_east q₁ A_east).symm⟩
        · cases h
  obtain ⟨C_star, hA_v, hB_v, hC_v, hVal_star_eq⟩ := hex_C
  obtain ⟨hσ_star_mem, hσ_star_verts⟩ := hσOf_spec T_star hT_star
  have hA_s := hσ_star_verts A_east hA_v
  have hB_s := hσ_star_verts B_east hB_v
  have hC_s := hσ_star_verts C_star hC_v

  have hΨ_A' : Ψ A_east = (1 - α_A) • (Pi.single u_p (1 : ℝ) : Fin N₁ → ℝ) +
      α_A • (Pi.single v_p (1 : ℝ) : Fin N₁ → ℝ) := hΨ_A
  have hΨ_B' : Ψ B_east = (1 - α_B) • (Pi.single u_p (1 : ℝ) : Fin N₁ → ℝ) +
      α_B • (Pi.single v_p (1 : ℝ) : Fin N₁ → ℝ) := hΨ_B
  have hEvalA : ∀ z : Fin N₁,
      Ψ A_east z = (1 - α_A) * (Pi.single u_p (1 : ℝ) : Fin N₁ → ℝ) z +
        α_A * (Pi.single v_p (1 : ℝ) : Fin N₁ → ℝ) z :=
    fun z => by rw [hΨ_A']; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hEvalB : ∀ z : Fin N₁,
      Ψ B_east z = (1 - α_B) * (Pi.single u_p (1 : ℝ) : Fin N₁ → ℝ) z +
        α_B * (Pi.single v_p (1 : ℝ) : Fin N₁ → ℝ) z :=
    fun z => by rw [hΨ_B']; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]

  have hΨA_u : Ψ A_east u_p = 1 - α_A := by
    rw [hEvalA u_p, Pi.single_eq_same, Pi.single_eq_of_ne huv_p]
    ring
  have hΨB_v : Ψ B_east v_p = α_B := by
    rw [hEvalB v_p, Pi.single_eq_of_ne huv_p.symm, Pi.single_eq_same]
    ring
  have hu_in_σ : u_p ∈ dTriFinset (σOf T_star) := by
    by_contra hnot
    have h0 := hA_s.2.2 u_p hnot
    linarith only [hΨA_u, h0, hαAB_lt, hαB_le]
  have hv_in_σ : v_p ∈ dTriFinset (σOf T_star) := by
    by_contra hnot
    have h0 := hB_s.2.2 v_p hnot
    linarith only [hΨB_v, h0, hαA_nn, hαAB_lt]

  have hPosStar : 0 < val T_star := by
    rcases hCombPairClassify (σOf T_star) u_p v_p hσ_star_mem hu_in_σ hv_in_σ huv_p with
      ⟨w_p, hw_u, hw_v, hd_star, _, hcyc_star⟩ | ⟨w_p, _, _, _, hem_vu, _⟩
    · have hA' : Ψ A_east ∈ zhSimplexCarrier N₁ {u_p, v_p, w_p} := hd_star ▸ hA_s
      have hB' : Ψ B_east ∈ zhSimplexCarrier N₁ {u_p, v_p, w_p} := hd_star ▸ hB_s
      have hC' : Ψ C_star ∈ zhSimplexCarrier N₁ {u_p, v_p, w_p} := hd_star ▸ hC_s
      have hVal_red : val T_star = simpDet (u_p, v_p, w_p) (A_east, B_east, C_star) := by
        rw [hVal_star_eq]
        rcases hcyc_star with h | h | h
        · rw [h]
        · rw [h]
          exact hDetTgtCyc1 u_p v_p w_p (A_east, B_east, C_star)
            huv_p hw_v.symm hw_u hA' hB' hC'
        · rw [h]
          exact hDetTgtCyc2 u_p v_p w_p (A_east, B_east, C_star)
            huv_p hw_v.symm hw_u hA' hB' hC'
      have hΨA_v : Ψ A_east v_p = α_A := by
        rw [hEvalA v_p, Pi.single_eq_of_ne huv_p.symm, Pi.single_eq_same]
        ring
      have hΨA_w : Ψ A_east w_p = 0 := by
        rw [hEvalA w_p, Pi.single_eq_of_ne hw_u, Pi.single_eq_of_ne hw_v]
        ring
      have hΨB_w : Ψ B_east w_p = 0 := by
        rw [hEvalB w_p, Pi.single_eq_of_ne hw_u, Pi.single_eq_of_ne hw_v]
        ring
      have hFormula : val T_star = (α_B - α_A) * (Ψ C_star w_p) := by
        rw [hVal_red]
        dsimp only [simpDet, det2D]
        rw [hΨA_v, hΨB_v, hΨA_w, hΨB_w]
        ring
      have hVal_nn : 0 ≤ val T_star := by
        rw [hFormula]
        exact mul_nonneg (by linarith only [hαAB_lt]) (hC_s.1 w_p)
      exact lt_of_le_of_ne' hVal_nn (hValNe T_star hT_star)
    · exact False.elim (hvu_not_dir (List.mem_flatMap.mpr ⟨σOf T_star, hσ_star_mem, hem_vu⟩))

  refine ⟨hConj1, fun T hT => ⟨(hTriΨ T hT).1, ?_⟩⟩
  rcases hUniformSign with hAllPos | hAllNeg
  · obtain ⟨hσ_mem, hσ_verts⟩ := hσOf_spec T hT
    exact ⟨σOf T, hσ_mem, hσ_verts, hAllPos T hT⟩
  · exfalso
    linarith only [hPosStar, hAllNeg T_star hT_star]


theorem cut2ea_sheared_para_mid3_mesh : (WindingEngineSpec →
      ∀ (M L_m L_p : ℕ) (z_m_sd : Fin (L_m + 1) → ℝ) (zp_sh : Fin (L_p + 1) → ℝ),
        4 ≤ M → 3 ≤ L_m → 3 ≤ L_p →
        z_m_sd (Fin.last L_m) = z_m_sd 0 + 1 →
        zp_sh (Fin.last L_p) = zp_sh 0 + 1 →
        (∀ s : Fin L_m, z_m_sd s.castSucc < z_m_sd s.succ) →
        (∀ j : Fin L_p, zp_sh j.castSucc < zp_sh j.succ) →
        |zp_sh 0 - z_m_sd 0| ≤ 1 / 2 →
        IsWeakConvexCCW (cut2eaParaPoly M L_m L_p z_m_sd zp_sh) ∧
        (cut2eaParaPoly M L_m L_p z_m_sd zp_sh).length = 2 * M + L_p + L_m) ∧
    (∀ (N₁ : ℕ) (tris_ann : List (CombTri N₁)) (cyc_m cyc_p : List (Fin N₁))
      (z_m : Fin (cyc_m.length + 1) → ℝ) (z_p : Fin (cyc_p.length + 1) → ℝ)
      (M L_m L_p : ℕ) (z_m_sd : Fin (L_m + 1) → ℝ) (z_p_sd zp_sh : Fin (L_p + 1) → ℝ)
      (k_shift : ℤ)
      (N_D : ℕ) (tris_D : List (Finset (Fin N_D))) (cyc_D : List (Fin N_D))
      (π_gl : (Fin N_D → ℝ) →ₗ[ℝ] (Fin N₁ → ℝ))
      (pTris₀ : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
      (Φ : ℝ × ℝ → (Fin N_D → ℝ)),
      IsCut2EOriAnnulus2 N₁ tris_ann cyc_m cyc_p →
      z_m_sd (Fin.last L_m) = z_m_sd 0 + 1 →
      z_p_sd (Fin.last L_p) = z_p_sd 0 + 1 →
      (∀ s : Fin L_m, z_m_sd s.castSucc < z_m_sd s.succ) →
      (∀ j : Fin L_p, z_p_sd j.castSucc < z_p_sd j.succ) →
      (∀ j : Fin (L_p + 1), zp_sh j = z_p_sd j + (k_shift : ℝ)) →
      |zp_sh 0 - z_m_sd 0| ≤ 1 / 2 →
      IsCut2EAPeriodicCombDisk tris_ann cyc_m cyc_p z_m z_p
        M L_m L_p z_m_sd z_p_sd N_D tris_D cyc_D π_gl →
      ConvexDiskParamData N_D tris_D cyc_D (cut2eaParaPoly M L_m L_p z_m_sd zp_sh) pTris₀ Φ →
      ∃ (mTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
        (Ψ : ℝ × ℝ → (Fin N₁ → ℝ)),
        IsCut2EAParaPeriodicMesh tris_ann cyc_m cyc_p z_m z_p
          M L_m L_p z_m_sd zp_sh mTris Ψ) :=
by
  constructor
  · intro _hWind M L_m L_p z_m_sd zp_sh hM hLm hLp hzm_per hzp_per hzm_mono hzp_mono hOff
    obtain ⟨hLen, hWeak, _, _, _⟩ :=
      cut2ea_para_poly_geom_and_weak_convex M L_m L_p z_m_sd zp_sh hM hLm hLp
        hzm_per hzp_per hzm_mono hzp_mono hOff
    exact ⟨hWeak, hLen⟩
  · intro N₁ tris_ann cyc_m cyc_p z_m z_p M L_m L_p z_m_sd z_p_sd zp_sh k_shift
      N_D tris_D cyc_D π_gl pTris₀ Φ
      hAnn hzm_per hzp_sd_per hzm_mono hzp_sd_mono hzp_sh hOff hDiskPer hConvData
    have ⟨hM, hLm, hLp, _, _, _, _, _, hDiskTri, _, _, _, _⟩ := hDiskPer
    have ⟨hQLen, hDet0, hVertsNe0, hInter0, hDisj0, hCov0, hBdrySeg0, hPerm0,
      _, hInjΦ, _, hTriΦ, _, _⟩ := hConvData
    have hzp_sh_per : zp_sh (Fin.last L_p) = zp_sh 0 + 1 := by
      rw [hzp_sh (Fin.last L_p), hzp_sh 0, hzp_sd_per]
      ring
    have hzp_sh_mono : ∀ j : Fin L_p, zp_sh j.castSucc < zp_sh j.succ := by
      intro j
      rw [hzp_sh j.castSucc, hzp_sh j.succ]
      linarith [hzp_sd_mono j]
    let Q0 := cut2eaParaPoly M L_m L_p z_m_sd zp_sh
    let S_fund := cut2eaFundSet (z_m_sd 0) (zp_sh 0)
    let S_half := cut2eaHalfFundSet (z_m_sd 0) (zp_sh 0)
    obtain ⟨hQ0Len, _, hHull0, hSpan0, he0⟩ :=
      cut2ea_para_poly_geom_and_weak_convex M L_m L_p z_m_sd zp_sh hM hLm hLp
        hzm_per hzp_sh_per hzm_mono hzp_sh_mono hOff
    have h3Q0 : 3 ≤ Q0.length := by dsimp only [Q0]; omega
    have hConf0 : IsConformingPolyTri2D Q0 pTris₀ := by
      refine ⟨hDet0, hVertsNe0, hInter0, hDisj0, hCov0, ?_, hPerm0⟩
      have hget : ∀ (k₁ k₂ : ℕ) (h₁ : k₁ < Q0.length) (h₂ : k₂ < Q0.length),
          k₁ = k₂ → Q0[k₁]'h₁ = Q0[k₂]'h₂ := by
        rintro k₁ _ h₁ h₂ rfl
        rfl
      intro r
      let i : Fin cyc_D.length := ⟨r.val, hQLen ▸ r.isLt⟩
      have hjQ : (i.val + 1) % cyc_D.length < Q0.length :=
        lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hQLen.symm
      obtain ⟨T, hT, hq0, hq1⟩ := hBdrySeg0 i r.isLt hjQ
      refine ⟨T, hT, hq0, ?_⟩
      have hidx : (r.val + 1) % Q0.length = (i.val + 1) % cyc_D.length :=
        congrArg ((r.val + 1) % ·) hQLen
      rw [hget _ _ _ hjQ hidx]
      exact hq1
    have hVertInFund0 : ∀ T ∈ pTris₀, ∀ q ∈ tri2Verts T, q ∈ S_fund := by
      intro T hT q hq
      have hq_hull : q ∈ triHull2D T := subset_convexHull ℝ (tri2Verts T) hq
      have hq_cov : q ∈ {p : ℝ × ℝ | ∃ T ∈ pTris₀, p ∈ triHull2D T} := ⟨T, hT, hq_hull⟩
      rw [← hCov0, hHull0] at hq_cov
      exact hq_cov
    have hBnd0 : ∀ T ∈ pTris₀,
        |(T.2.1 - T.1).1| ≤ 1 / 4 ∧ |(T.2.1 - T.1).2| ≤ 3 / 2 ∧
        |(T.2.2 - T.1).1| ≤ 1 / 4 ∧ |(T.2.2 - T.1).2| ≤ 3 / 2 ∧
        |(T.2.2 - T.2.1).1| ≤ 1 / 4 ∧ |(T.2.2 - T.2.1).2| ≤ 3 / 2 := by
      intro T hT
      have hv0 : T.1 ∈ S_fund := hVertInFund0 T hT T.1 (by simp [tri2Verts])
      have hv1 : T.2.1 ∈ S_fund := hVertInFund0 T hT T.2.1 (by simp [tri2Verts])
      have hv2 : T.2.2 ∈ S_fund := hVertInFund0 T hT T.2.2 (by simp [tri2Verts])
      obtain ⟨h10x, h10y⟩ := hSpan0 T.1 hv0 T.2.1 hv1
      obtain ⟨h20x, h20y⟩ := hSpan0 T.1 hv0 T.2.2 hv2
      obtain ⟨h21x, h21y⟩ := hSpan0 T.2.1 hv1 T.2.2 hv2
      exact ⟨h10x, h10y, h20x, h20y, h21x, h21y⟩
    let Q2 := cut2eaSubdivPolyOnce Q0
    let mTris₁ := cut2eaMidSubdivOnce pTris₀
    obtain ⟨h3Q2, hHull2_step, hEdge2_step, hConf1, hBnd1, hSub1⟩ :=
      cut2ea_mid_subdiv_once_conforming_step Q0 (1 / 4) (3 / 2) pTris₀ h3Q0 hConf0 hBnd0
    let Q4 := cut2eaSubdivPolyOnce Q2
    let mTris₂ := cut2eaMidSubdivOnce mTris₁
    obtain ⟨h3Q4, hHull4_step, hEdge4_step, hConf2, hBnd2, hSub2⟩ :=
      cut2ea_mid_subdiv_once_conforming_step Q2 ((1 / 4 : ℝ) / 2) ((3 / 2 : ℝ) / 2) mTris₁
        h3Q2 hConf1 hBnd1
    let Q8 := cut2eaSubdivPolyOnce Q4
    let mTris := cut2eaMidSubdivOnce mTris₂
    obtain ⟨h3Q8, hHull8_step, hEdge8_step, hConf3, hBnd3_raw, hSub3⟩ :=
      cut2ea_mid_subdiv_once_conforming_step Q4 (((1 / 4 : ℝ) / 2) / 2) (((3 / 2 : ℝ) / 2) / 2)
        mTris₂ h3Q4 hConf2 hBnd2
    have hHull8 : convexHull ℝ {q : ℝ × ℝ | q ∈ Q8} = S_fund :=
      hHull8_step.trans (hHull4_step.trans (hHull2_step.trans hHull0))
    let y0 : ℝ := zp_sh 0
    let y1 : ℝ := zp_sh ⟨1, by omega⟩
    let A_east : ℝ × ℝ := ((1 / 8 : ℝ), y0)
    let B_east : ℝ × ℝ := ((1 / 8 : ℝ), (7 / 8 : ℝ) * y0 + (1 / 8 : ℝ) * y1)
    have he1 := hEdge2_step _ he0
    have he2 := hEdge4_step _ he1
    have he3_raw := hEdge8_step _ he2
    have he3 : (A_east, B_east) ∈ polyDirEdges Q8 := by
      refine Eq.mp (congrArg (· ∈ polyDirEdges Q8) ?_) he3_raw
      ext <;> dsimp [A_east, B_east, y0, y1] <;> ring
    let Ψ : ℝ × ℝ → (Fin N₁ → ℝ) := fun p => π_gl (Φ p)
    obtain ⟨hContΨ, hImgΨ, hInjHalfΨ, hPerSN, hVertHalfΨ, hWestΨ, hEastΨ,
        ⟨i₀, α_A, α_B, hαA_nn, hαAB_lt, hαB_le, hΨ_A, hΨ_B⟩⟩ :=
      cut2ea_disk_pushforward_seam_and_bdry_interp
        N₁ tris_ann cyc_m cyc_p z_m z_p M L_m L_p z_m_sd z_p_sd zp_sh k_shift
        N_D tris_D cyc_D π_gl pTris₀ Φ
        hM hLm hLp hzm_per hzp_sd_per hzm_mono hzp_sd_mono hzp_sh hHull0 hDiskPer hConvData
    have hTriΨ : ∀ T ∈ mTris,
        (∃ A : (ℝ × ℝ) →ᵃ[ℝ] (Fin N₁ → ℝ), Set.EqOn Ψ A (triHull2D T)) ∧
        Set.InjOn Ψ (triHull2D T) ∧
        (∃ σ ∈ tris_ann, ∀ q ∈ tri2Verts T, Ψ q ∈ zhSimplexCarrier N₁ (dTriFinset σ)) := by
      intro T hT
      obtain ⟨T₂, hT₂, hSubT₂⟩ := hSub3 T hT
      obtain ⟨T₁, hT₁, hSubT₁⟩ := hSub2 T₂ hT₂
      obtain ⟨T₀, hT₀, hSubT₀⟩ := hSub1 T₁ hT₁
      have hSub : triHull2D T ⊆ triHull2D T₀ := hSubT₂.trans (hSubT₁.trans hSubT₀)
      obtain ⟨⟨A₀, hEqA₀⟩, ⟨f, hf_mem, hf_sub⟩⟩ := hTriΦ T₀ hT₀
      obtain ⟨hInjπ_f, σ, hσ_mem, hσ_verts⟩ := hDiskTri f hf_mem
      refine ⟨?_, ?_, ?_⟩
      · refine ⟨π_gl.toAffineMap.comp A₀, ?_⟩
        intro p hp
        dsimp only [Ψ, AffineMap.comp_apply, LinearMap.coe_toAffineMap]
        rw [hEqA₀ (hSub hp)]
      · have hSubHull : triHull2D T ⊆ convexHull ℝ {q : ℝ × ℝ | q ∈ Q0} := by
          intro p hp
          rw [hCov0]
          exact ⟨T₀, hT₀, hSub hp⟩
        have hMaps : Set.MapsTo Φ (triHull2D T) (simplexCarrier N_D f) := by
          intro p hp
          exact hf_sub (Set.mem_image_of_mem Φ (hSub hp))
        exact hInjπ_f.comp (hInjΦ.mono hSubHull) hMaps
      · refine ⟨σ, hσ_mem, ?_⟩
        intro q hq
        have hq_hull : q ∈ triHull2D T := subset_convexHull ℝ (tri2Verts T) hq
        have hy : Φ q ∈ simplexCarrier N_D f :=
          hf_sub (Set.mem_image_of_mem Φ (hSub hq_hull))
        rcases hy with ⟨hy_nn, hy_sum, hy_supp⟩
        have hy_sum_f : ∑ i ∈ f, Φ q i = 1 := by
          rw [← hy_sum]
          exact Finset.sum_subset (Finset.subset_univ f) (fun i _ hi => hy_supp i hi)
        have hy_decomp : Φ q = ∑ i ∈ f, (Φ q i) • Pi.single i (1 : ℝ) := by
          ext j
          rw [Finset.sum_apply]
          simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
          by_cases hj : j ∈ f
          · rw [Finset.sum_eq_single j]
            · simp
            · intro i _ hij; simp [hij.symm]
            · intro hjf; exact absurd hj hjf
          · rw [hy_supp j hj]
            symm
            exact Finset.sum_eq_zero (fun i hi => by
              have hne : j ≠ i := fun h => hj (h ▸ hi)
              simp [hne])
        have hΨq_eq : Ψ q = ∑ i ∈ f, (Φ q i) • π_gl (Pi.single i (1 : ℝ)) := by
          dsimp only [Ψ]
          conv_lhs => rw [hy_decomp]
          rw [map_sum]
          exact Finset.sum_congr rfl (fun i _ => π_gl.map_smul (Φ q i) (Pi.single i 1))
        have hConvSimp : Convex ℝ (zhSimplexCarrier N₁ (dTriFinset σ)) := by
          intro x hx z hz a b ha hb hab
          rcases hx with ⟨hx_nn, hx_sum, hx_supp⟩
          rcases hz with ⟨hz_nn, hz_sum, hz_supp⟩
          refine ⟨fun k => add_nonneg (mul_nonneg ha (hx_nn k)) (mul_nonneg hb (hz_nn k)), ?_, ?_⟩
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
              ← Finset.mul_sum, hx_sum, hz_sum]
            linarith
          · intro k hk
            simp [hx_supp k hk, hz_supp k hk]
        rw [hΨq_eq]
        exact hConvSimp.sum_mem (fun i _ => hy_nn i) hy_sum_f (fun i hi => hσ_verts i hi)
    obtain ⟨hVertMesh, hTriPos⟩ :=
      cut2ea_pa_uniform_pos_annulus_ori
        N₁ tris_ann cyc_m cyc_p (z_m_sd 0) (zp_sh 0) Q8 mTris Ψ A_east B_east i₀ α_A α_B
        hAnn h3Q8 hHull8 hConf3 hInjHalfΨ hVertHalfΨ hTriΨ
        he3 hαA_nn hαAB_lt hαB_le hΨ_A hΨ_B
    obtain ⟨hDet8, hVertsNe8, hInter8, hDisj8, hCov8, _, hPerm8⟩ := hConf3
    have hmTris_ne : mTris ≠ [] := by
      intro hEmpty
      let p_mid : ℝ × ℝ := ((0 : ℝ), cut2eaSeamLine (z_m_sd 0) (zp_sh 0) 0 + 1 / 2)
      have hp_fund : p_mid ∈ S_fund := by
        dsimp [S_fund, cut2eaFundSet, p_mid]
        exact ⟨by norm_num, by norm_num, by linarith, by linarith⟩
      have hp_cov : p_mid ∈ {p : ℝ × ℝ | ∃ T ∈ mTris, p ∈ triHull2D T} := by
        rwa [← hCov8, hHull8]
      rcases hp_cov with ⟨T, hT, _⟩
      rw [hEmpty] at hT
      cases hT
    have hVertInFund8 : ∀ T ∈ mTris, ∀ q ∈ tri2Verts T, q ∈ S_fund := by
      intro T hT q hq
      have hq_hull : q ∈ triHull2D T := subset_convexHull ℝ (tri2Verts T) hq
      have hq_cov : q ∈ {p : ℝ × ℝ | ∃ T ∈ mTris, p ∈ triHull2D T} := ⟨T, hT, hq_hull⟩
      rwa [← hCov8, hHull8] at hq_cov
    have hMeshGeom8 : ∀ T ∈ mTris,
        T.1 ∈ S_fund ∧ T.2.1 ∈ S_fund ∧ T.2.2 ∈ S_fund ∧
        |(T.2.1 - T.1).1| ≤ 1 / 32 ∧ |(T.2.1 - T.1).2| ≤ 3 / 16 ∧
        |(T.2.2 - T.1).1| ≤ 1 / 32 ∧ |(T.2.2 - T.1).2| ≤ 3 / 16 ∧
        |(T.2.2 - T.2.1).1| ≤ 1 / 32 ∧ |(T.2.2 - T.2.1).2| ≤ 3 / 16 ∧
        0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) := by
      intro T hT
      have hv0 : T.1 ∈ S_fund := hVertInFund8 T hT T.1 (by simp [tri2Verts])
      have hv1 : T.2.1 ∈ S_fund := hVertInFund8 T hT T.2.1 (by simp [tri2Verts])
      have hv2 : T.2.2 ∈ S_fund := hVertInFund8 T hT T.2.2 (by simp [tri2Verts])
      have hb := hBnd3_raw T hT
      norm_num at hb
      rcases hb with ⟨hb1, hb2, hb3, hb4, hb5, hb6⟩
      exact ⟨hv0, hv1, hv2, hb1, hb2, hb3, hb4, hb5, hb6, hDet8 T hT⟩
    have hEdge8_cov : ∀ e ∈ polyDirEdges Q8, ∃ T ∈ mTris, e.1 ∈ tri2Verts T ∧ e.2 ∈ tri2Verts T := by
      rcases hPerm8 with ⟨intEdges, hPerm⟩
      intro e he
      have he_tri : e ∈ triDirEdges mTris :=
        hPerm.mem_iff.mpr (List.mem_append_left _ (List.mem_append_left _ he))
      rcases List.mem_flatMap.mp he_tri with ⟨T, hT, he_in⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he_in
      rcases he_in with rfl | rfl | rfl
      · exact ⟨T, hT, by simp [tri2Verts], by simp [tri2Verts]⟩
      · exact ⟨T, hT, by simp [tri2Verts], by simp [tri2Verts]⟩
      · exact ⟨T, hT, by simp [tri2Verts], by simp [tri2Verts]⟩
    exact ⟨mTris, Ψ, hM, hLm, hLp, hzm_per, hzp_sh_per, hzm_mono, hzp_sh_mono, hOff,
      hmTris_ne, hMeshGeom8, fun r s hrs => ⟨hVertsNe8 r s hrs, hDisj8 r s hrs⟩,
      hInter8, hHull8.symm.trans hCov8, hEdge8_cov, hPerm8,
      hContΨ, hImgΨ, hInjHalfΨ, hPerSN, hVertMesh, hTriPos, hWestΨ, hEastΨ⟩


theorem cut2eq_q8_bdry_cycles_and_periodic_hulls : ∀ (N₁ : ℕ) (tris_ann : List (CombTri N₁)) (cyc_m cyc_p : List (Fin N₁))
      (z_m : Fin (cyc_m.length + 1) → ℝ) (z_p : Fin (cyc_p.length + 1) → ℝ)
      (M L_m L_p : ℕ) (z_m_sd : Fin (L_m + 1) → ℝ) (zp_sh : Fin (L_p + 1) → ℝ)
      (mTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
      (Ψ : ℝ × ℝ → (Fin N₁ → ℝ)),
      IsCut2EAParaPeriodicMesh tris_ann cyc_m cyc_p z_m z_p
        M L_m L_p z_m_sd zp_sh mTris Ψ →
      IsCut2EQLiftedStripBase (z_m_sd 0) (zp_sh 0) mTris Ψ →
      IsCut2EQQ8BdryAndPeriodicSpec z_m_sd zp_sh mTris :=
by
  classical
  intro N₁ tris_ann cyc_m cyc_p z_m z_p M L_m L_p z_m_sd zp_sh mTris Ψ hMesh hBase
  rcases hMesh with ⟨hM4, hLm3, hLp3, hzm_per, hzp_per, hzm_mono, hzp_mono, _, _,
    hTriProps, hPairDisj, hHullInter, _, hQ8Mem, ⟨intEdges, hPermQ8⟩, _⟩
  rcases hBase with ⟨hWrapLaws, _, _, _, hN2_pos, _, _, _, hInj_pFund, _, _,
    hVertOrigin, _, _, hLiftFormula, _, _⟩
  let zm0 : ℝ := z_m_sd 0
  let zp0_sh : ℝ := zp_sh 0
  have hM_pos : 0 < M := by omega
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hM_rpos : (0 : ℝ) < 32 * (M : ℝ) := by positivity
  have hSeamL : cut2eaSeamLine zm0 zp0_sh (-(1 / 8 : ℝ)) = zm0 := by
    unfold cut2eaSeamLine; ring
  have hSeamR : cut2eaSeamLine zm0 zp0_sh (1 / 8 : ℝ) = zp0_sh := by
    unfold cut2eaSeamLine; ring

  
  have hGetCongr : ∀ {γ : Type} (l₁ l₂ : List γ) (_hl : l₁ = l₂) (i₁ i₂ : ℕ) (_hi : i₁ = i₂)
      (hb₁ : i₁ < l₁.length) (hb₂ : i₂ < l₂.length),
      l₁[i₁]'hb₁ = l₂[i₂]'hb₂ := by
    rintro γ l₁ _ rfl i₁ _ rfl _ _
    rfl
  have hFinRangeEq : ∀ {n k : ℕ} (hk : k < (List.finRange n).length) (hk' : k < n),
      (List.finRange n)[k]'hk = ⟨k, hk'⟩ := by
    intro n k hk hk'
    ext; simp [List.getElem_finRange]
  have hPolyDirGet : ∀ (Q : List (ℝ × ℝ)) (k : ℕ) (hk : k < (polyDirEdges Q).length)
      (hkQ : k < Q.length),
      (polyDirEdges Q)[k]'hk =
        (Q[k]'hkQ, Q[(k + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hkQ))) := by
    intro Q k hk hkQ
    simp only [polyDirEdges, List.getElem_map]
    rw [hFinRangeEq _ hkQ]
  have hCycleDirGet : ∀ {nV : ℕ} (C : List (Fin nV)) (k : ℕ)
      (hk : k < (cut2eCycleDirEdges C).length) (hkC : k < C.length),
      (cut2eCycleDirEdges C)[k]'hk =
        (C[k]'hkC, C[(k + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hkC))) := by
    intro nV C k hk hkC
    simp only [cut2eCycleDirEdges, List.getElem_map]
    rw [hFinRangeEq _ hkC]
  have hFlatLen : ∀ {α β : Type} (c : ℕ) (l : List α) (g : α → List β),
      (∀ a ∈ l, (g a).length = c) → (l.flatMap g).length = l.length * c := by
    intro α β c l g hg
    induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      rw [hg a (by simp), ih (fun x hx => hg x (by simp [hx]))]
      ring
  have hFlatGet : ∀ {α β : Type} (c : ℕ) (hc : 0 < c) (l : List α) (g : α → List β)
      (_hg : ∀ a ∈ l, (g a).length = c) (k : ℕ)
      (hk : k < (l.flatMap g).length)
      (hdiv : k / c < l.length)
      (hmod : k % c < (g (l[k / c]'hdiv)).length),
      (l.flatMap g)[k]'hk = (g (l[k / c]'hdiv))[k % c]'hmod := by
    intro α β c hc l g hg
    induction l with
    | nil =>
      intro k _ hdiv _
      simp at hdiv
    | cons a as ih =>
      intro k hk hdiv hmod
      have hga : (g a).length = c := hg a (by simp)
      by_cases hkc : k < c
      · have hk_ga : k < (g a).length := by omega
        have hdiv0 : k / c = 0 := Nat.div_eq_of_lt hkc
        have hmod0 : k % c = k := Nat.mod_eq_of_lt hkc
        have helem : (a :: as)[k / c]'hdiv = a := by simp [hdiv0]
        simp only [List.flatMap_cons]
        rw [List.getElem_append_left hk_ga]
        exact hGetCongr (g a) (g ((a :: as)[k / c]'hdiv)) (congrArg g helem.symm)
          k (k % c) hmod0.symm hk_ga hmod
      · have hk_ge : (g a).length ≤ k := by omega
        let k' : ℕ := k - c
        have hk_eq : k = k' + c := by omega
        have hk_sub : k - (g a).length = k' := by omega
        have hdiv_eq : k / c = k' / c + 1 := by rw [hk_eq, Nat.add_div_right k' hc]
        have hmod_eq : k % c = k' % c := by rw [hk_eq, Nat.add_comm, Nat.add_mod_left]
        have hdiv' : k' / c < as.length := by simp only [List.length_cons] at hdiv; omega
        have helem : (a :: as)[k / c]'hdiv = as[k' / c]'hdiv' := by simp [hdiv_eq]
        simp only [List.flatMap_cons]
        rw [List.getElem_append_right hk_ge]
        have hk'_lt : k' < (as.flatMap g).length := by
          simp only [List.flatMap_cons, List.length_append] at hk; omega
        have hmod' : k' % c < (g (as[k' / c]'hdiv')).length := by
          rw [← helem, ← hmod_eq]; exact hmod
        have h1 := hGetCongr (as.flatMap g) (as.flatMap g) rfl (k - (g a).length) k' hk_sub
          (by simp only [List.flatMap_cons, List.length_append] at hk; omega) hk'_lt
        have h2 := ih (fun x hx => hg x (by simp [hx])) k' hk'_lt hdiv' hmod'
        have h3 := hGetCongr (g (as[k' / c]'hdiv')) (g ((a :: as)[k / c]'hdiv))
          (congrArg g helem.symm) (k' % c) (k % c) hmod_eq.symm hmod' hmod
        exact h1.trans (h2.trans h3)

  
  have hQ8_edges :
      polyDirEdges
        (cut2eaSubdivPolyOnce
          (cut2eaSubdivPolyOnce
            (cut2eaSubdivPolyOnce (cut2eaParaPoly M L_m L_p z_m_sd zp_sh)))) =
        cut2eqq8SouthEdges M zm0 zp0_sh ++ cut2eqq8EastEdges zp_sh ++
          cut2eqq8NorthEdges M zm0 zp0_sh ++ cut2eqq8WestEdges z_m_sd := by
    let subdivEdge1 : (ℝ × ℝ) × (ℝ × ℝ) → List ((ℝ × ℝ) × (ℝ × ℝ)) := fun e =>
      [(e.1, (1 / 2 : ℝ) • (e.1 + e.2)), ((1 / 2 : ℝ) • (e.1 + e.2), e.2)]
    let subdivEdge8 : (ℝ × ℝ) × (ℝ × ℝ) → List ((ℝ × ℝ) × (ℝ × ℝ)) := fun e =>
      (List.finRange 8).map (fun r : Fin 8 =>
        ((1 - (r.val : ℝ) / 8) • e.1 + ((r.val : ℝ) / 8) • e.2,
         (1 - ((r.val + 1 : ℕ) : ℝ) / 8) • e.1 + (((r.val + 1 : ℕ) : ℝ) / 8) • e.2))
    have hSub1 : ∀ Q : List (ℝ × ℝ),
        polyDirEdges (cut2eaSubdivPolyOnce Q) = (polyDirEdges Q).flatMap subdivEdge1 := by
      intro Q
      let gQ : Fin Q.length → List (ℝ × ℝ) := fun idx =>
        [Q[idx.val]'idx.isLt,
         (1 / 2 : ℝ) • (Q[idx.val]'idx.isLt +
           Q[(idx.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt)))]
      have hSQ_def : cut2eaSubdivPolyOnce Q = (List.finRange Q.length).flatMap gQ := rfl
      have hSQ_len : (cut2eaSubdivPolyOnce Q).length = 2 * Q.length := by
        rw [hSQ_def, hFlatLen 2 _ _ (fun _ _ => rfl), List.length_finRange]
        ring
      have hSQ_even : ∀ (i : ℕ) (hi : i < Q.length) (hi2 : 2 * i < (cut2eaSubdivPolyOnce Q).length),
          (cut2eaSubdivPolyOnce Q)[2 * i]'hi2 = Q[i]'hi := by
        intro i hi hi2
        have hi2' : 2 * i < ((List.finRange Q.length).flatMap gQ).length := hi2
        have hdiv : (2 * i) / 2 < (List.finRange Q.length).length := by
          rw [List.length_finRange]; omega
        have hmod : (2 * i) % 2 < (gQ ((List.finRange Q.length)[(2 * i) / 2]'hdiv)).length := by
          dsimp [gQ]; omega
        have hfg := hFlatGet 2 (by omega) (List.finRange Q.length) gQ (fun _ _ => rfl)
          (2 * i) hi2' hdiv hmod
        have hfin : (List.finRange Q.length)[(2 * i) / 2]'hdiv = ⟨i, hi⟩ := by
          rw [hFinRangeEq _ (by omega)]; ext; dsimp; omega
        have hcg := hGetCongr (gQ ((List.finRange Q.length)[(2 * i) / 2]'hdiv)) (gQ ⟨i, hi⟩)
          (congrArg gQ hfin) ((2 * i) % 2) 0 (by omega) hmod (by dsimp [gQ]; omega)
        exact hfg.trans hcg
      have hSQ_odd : ∀ (i : ℕ) (hi : i < Q.length)
          (hi2 : 2 * i + 1 < (cut2eaSubdivPolyOnce Q).length),
          (cut2eaSubdivPolyOnce Q)[2 * i + 1]'hi2 =
            (1 / 2 : ℝ) • (Q[i]'hi + Q[(i + 1) % Q.length]'(Nat.mod_lt _ (by omega))) := by
        intro i hi hi2
        have hi2' : 2 * i + 1 < ((List.finRange Q.length).flatMap gQ).length := hi2
        have hdiv : (2 * i + 1) / 2 < (List.finRange Q.length).length := by
          rw [List.length_finRange]; omega
        have hmod : (2 * i + 1) % 2 < (gQ ((List.finRange Q.length)[(2 * i + 1) / 2]'hdiv)).length := by
          dsimp [gQ]; omega
        have hfg := hFlatGet 2 (by omega) (List.finRange Q.length) gQ (fun _ _ => rfl)
          (2 * i + 1) hi2' hdiv hmod
        have hfin : (List.finRange Q.length)[(2 * i + 1) / 2]'hdiv = ⟨i, hi⟩ := by
          rw [hFinRangeEq _ (by omega)]; ext; dsimp; omega
        have hcg := hGetCongr (gQ ((List.finRange Q.length)[(2 * i + 1) / 2]'hdiv)) (gQ ⟨i, hi⟩)
          (congrArg gQ hfin) ((2 * i + 1) % 2) 1 (by omega) hmod (by dsimp [gQ]; omega)
        exact hfg.trans hcg
      have hRHS_len : ((polyDirEdges Q).flatMap subdivEdge1).length = 2 * Q.length := by
        rw [hFlatLen 2 _ _ (fun _ _ => rfl)]
        simp [polyDirEdges]
        ring
      refine List.ext_getElem ?_ (fun k hk1 hk2 => ?_)
      · rw [hRHS_len]; simp [polyDirEdges, hSQ_len]
      · have hk_bound : k < 2 * Q.length := by rwa [hRHS_len] at hk2
        have hk_sq : k < (cut2eaSubdivPolyOnce Q).length := by omega
        let i : ℕ := k / 2
        have hi : i < Q.length := by dsimp [i]; omega
        have hdiv : k / 2 < (polyDirEdges Q).length := by simp [polyDirEdges]; omega
        have hmod : k % 2 < (subdivEdge1 ((polyDirEdges Q)[k / 2]'hdiv)).length := by
          dsimp [subdivEdge1]; omega
        rw [hPolyDirGet (cut2eaSubdivPolyOnce Q) k hk1 hk_sq,
            hFlatGet 2 (by omega) _ _ (fun _ _ => rfl) k hk2 hdiv hmod,
            hPolyDirGet Q (k / 2) hdiv hi]
        let seg2 := subdivEdge1 (Q[k / 2]'hi, Q[(k / 2 + 1) % Q.length]'(Nat.mod_lt _ (by omega)))
        have hseg2_len : seg2.length = 2 := rfl
        rcases Nat.mod_two_eq_zero_or_one k with hr0 | hr1
        · have hk_eq : k = 2 * i := by dsimp [i]; omega
          have hk_lt : 2 * i < (cut2eaSubdivPolyOnce Q).length := by omega
          have hk1_lt : 2 * i + 1 < (cut2eaSubdivPolyOnce Q).length := by omega
          have h1 := hGetCongr _ _ rfl k (2 * i) hk_eq hk_sq hk_lt
          have hnext : (k + 1) % (cut2eaSubdivPolyOnce Q).length = 2 * i + 1 := by
            rw [hSQ_len, hk_eq]; exact Nat.mod_eq_of_lt (by omega)
          have h2 := hGetCongr _ _ rfl ((k + 1) % (cut2eaSubdivPolyOnce Q).length) (2 * i + 1)
            hnext (Nat.mod_lt _ (by omega)) hk1_lt
          have h3 := hGetCongr seg2 seg2 rfl (k % 2) 0 hr0
            (by rw [hseg2_len]; omega) (by rw [hseg2_len]; omega)
          rw [h1, h2, h3, hSQ_even i hi hk_lt, hSQ_odd i hi hk1_lt]
          rfl
        · have hk_eq : k = 2 * i + 1 := by dsimp [i]; omega
          have hk1_lt : 2 * i + 1 < (cut2eaSubdivPolyOnce Q).length := by omega
          have himod : (i + 1) % Q.length < Q.length := Nat.mod_lt _ (by omega)
          have h2mod_lt : 2 * ((i + 1) % Q.length) < (cut2eaSubdivPolyOnce Q).length := by omega
          have h1 := hGetCongr _ _ rfl k (2 * i + 1) hk_eq hk_sq hk1_lt
          have hnext : (k + 1) % (cut2eaSubdivPolyOnce Q).length = 2 * ((i + 1) % Q.length) := by
            rw [hSQ_len, show k + 1 = 2 * (i + 1) by omega]
            exact Nat.mul_mod_mul_left 2 (i + 1) Q.length
          have h2 := hGetCongr _ _ rfl ((k + 1) % (cut2eaSubdivPolyOnce Q).length)
            (2 * ((i + 1) % Q.length)) hnext (Nat.mod_lt _ (by omega)) h2mod_lt
          have h3 := hGetCongr seg2 seg2 rfl (k % 2) 1 hr1
            (by rw [hseg2_len]; omega) (by rw [hseg2_len]; omega)
          rw [h1, h2, h3, hSQ_odd i hi hk1_lt, hSQ_even ((i + 1) % Q.length) himod h2mod_lt]
          rfl

    have hSub8 : ∀ e : (ℝ × ℝ) × (ℝ × ℝ),
        ((subdivEdge1 e).flatMap subdivEdge1).flatMap subdivEdge1 = subdivEdge8 e := by
      intro e
      refine List.ext_getElem (by simp [subdivEdge1, subdivEdge8]) (fun k hk1 hk2 => ?_)
      have hk8 : k < 8 := by simpa [subdivEdge8] using hk2
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (ext <;> dsimp [subdivEdge1, subdivEdge8] <;> norm_num <;> ring)

    generalize hQ0_def : cut2eaParaPoly M L_m L_p z_m_sd zp_sh = Q0
    have hQ8_step :
        polyDirEdges (cut2eaSubdivPolyOnce (cut2eaSubdivPolyOnce (cut2eaSubdivPolyOnce Q0))) =
          (polyDirEdges Q0).flatMap subdivEdge8 := by
      rw [hSub1, hSub1, hSub1, List.flatMap_assoc, List.flatMap_assoc]
      exact List.flatMap_congr (fun e _ => hSub8 e)

    let south_0 : List ((ℝ × ℝ) × (ℝ × ℝ)) :=
      (List.range M).map (fun m : ℕ =>
        (cut2eqq8SouthPt M zm0 zp0_sh (8 * m), cut2eqq8SouthPt M zm0 zp0_sh (8 * (m + 1))))
    let east_0 : List ((ℝ × ℝ) × (ℝ × ℝ)) :=
      (List.finRange L_p).map (fun j : Fin L_p =>
        (((1 / 8 : ℝ), zp_sh j.castSucc), ((1 / 8 : ℝ), zp_sh j.succ)))
    let north_0 : List ((ℝ × ℝ) × (ℝ × ℝ)) :=
      (List.range M).map (fun m : ℕ =>
        (cut2eqq8NorthPt M zm0 zp0_sh (8 * (M - m)),
         cut2eqq8NorthPt M zm0 zp0_sh (8 * (M - 1 - m))))
    let west_0 : List ((ℝ × ℝ) × (ℝ × ℝ)) :=
      (List.finRange L_m).map (fun t : Fin L_m =>
        let s : Fin L_m := ⟨L_m - 1 - t.val, by omega⟩
        ((-(1 / 8 : ℝ), z_m_sd s.succ), (-(1 / 8 : ℝ), z_m_sd s.castSucc)))

    have hQ0_edges : polyDirEdges Q0 = south_0 ++ east_0 ++ north_0 ++ west_0 := by
      let A_S := (List.range M).map (fun r : ℕ =>
        let x₀ : ℝ := -(1 / 8 : ℝ) + (r : ℝ) / (4 * (M : ℝ))
        (x₀, cut2eaSeamLine zm0 zp0_sh x₀))
      let A_E := (List.finRange L_p).map (fun j : Fin L_p => ((1 / 8 : ℝ), zp_sh j.castSucc))
      let A_N := (List.range M).map (fun r : ℕ =>
        let x₀ : ℝ := (1 / 8 : ℝ) - (r : ℝ) / (4 * (M : ℝ))
        (x₀, cut2eaSeamLine zm0 zp0_sh x₀ + 1))
      let A_W := (List.finRange L_m).map (fun s : Fin L_m =>
        (-(1 / 8 : ℝ), z_m_sd ⟨L_m - s.val, by omega⟩))
      have hQ0_eq : Q0 = A_S ++ A_E ++ A_N ++ A_W := hQ0_def.symm
      have hLenS : A_S.length = M := by simp [A_S]
      have hLenE : A_E.length = L_p := by simp [A_E]
      have hLenN : A_N.length = M := by simp [A_N]
      have hLenW : A_W.length = L_m := by simp [A_W]
      have hQ0_len : Q0.length = M + L_p + M + L_m := by
        rw [hQ0_eq]; simp [hLenS, hLenE, hLenN, hLenW]; omega
      have hLenS0 : south_0.length = M := by simp [south_0]
      have hLenE0 : east_0.length = L_p := by simp [east_0]
      have hLenN0 : north_0.length = M := by simp [north_0]
      have hLenW0 : west_0.length = L_m := by simp [west_0]
      have hGetS : ∀ (m : ℕ) (hm : m < M) (hi : m < Q0.length),
          Q0[m]'hi = cut2eqq8SouthPt M zm0 zp0_sh (8 * m) := by
        intro m hm hi
        simp only [hQ0_eq]
        rw [List.getElem_append_left (by simp [hLenS, hLenE, hLenN]; omega),
            List.getElem_append_left (by simp [hLenS, hLenE]; omega),
            List.getElem_append_left (by simp [hLenS]; omega)]
        simp only [A_S, List.getElem_map, List.getElem_range]
        have hx : -(1 / 8 : ℝ) + (m : ℝ) / (4 * (M : ℝ)) =
            -(1 / 8 : ℝ) + ((8 * m : ℕ) : ℝ) / (32 * (M : ℝ)) := by
          push_cast; field_simp; ring
        ext <;> dsimp [cut2eqq8SouthPt] <;> rw [hx]
      have hGetE : ∀ (j : ℕ) (hj : j < L_p) (hi : M + j < Q0.length),
          Q0[M + j]'hi = ((1 / 8 : ℝ), zp_sh ⟨j, by omega⟩) := by
        intro j hj hi
        simp only [hQ0_eq]
        rw [List.getElem_append_left (by simp [hLenS, hLenE, hLenN]; omega),
            List.getElem_append_left (by simp [hLenS, hLenE]; omega),
            List.getElem_append_right (by simp [hLenS])]
        simp only [A_E, hLenS, Nat.add_sub_cancel_left, List.getElem_map]
        rw [hFinRangeEq _ hj]
        rfl
      have hGetN : ∀ (m : ℕ) (hm : m < M) (hi : M + L_p + m < Q0.length),
          Q0[M + L_p + m]'hi = cut2eqq8NorthPt M zm0 zp0_sh (8 * (M - m)) := by
        intro m hm hi
        simp only [hQ0_eq]
        rw [List.getElem_append_left (by simp [hLenS, hLenE, hLenN]; omega),
            List.getElem_append_right (by simp [hLenS, hLenE])]
        have hsub : M + L_p + m - (A_S ++ A_E).length = m := by simp [hLenS, hLenE]
        simp only [A_N, List.getElem_map, List.getElem_range, hsub]
        have hx : (1 / 8 : ℝ) - (m : ℝ) / (4 * (M : ℝ)) =
            -(1 / 8 : ℝ) + ((8 * (M - m) : ℕ) : ℝ) / (32 * (M : ℝ)) := by
          rw [Nat.cast_mul, Nat.cast_sub (by omega)]
          push_cast; field_simp; ring
        ext <;> (dsimp [cut2eqq8NorthPt, cut2eqq8SouthPt, cut2eAddZ1]; rw [hx]); norm_num
      have hGetW : ∀ (t : ℕ) (ht : t < L_m) (hi : M + L_p + M + t < Q0.length),
          Q0[M + L_p + M + t]'hi = (-(1 / 8 : ℝ), z_m_sd ⟨L_m - t, by omega⟩) := by
        intro t ht hi
        simp only [hQ0_eq]
        rw [List.getElem_append_right (by simp [hLenS, hLenE, hLenN]; omega)]
        have hsub : M + L_p + M + t - (A_S ++ A_E ++ A_N).length = t := by
          simp [hLenS, hLenE, hLenN]; omega
        simp only [A_W, List.getElem_map, hsub]
        rw [hFinRangeEq _ ht]
      refine List.ext_getElem ?_ (fun i hi1 hi2 => ?_)
      · simp [polyDirEdges, hQ0_len, hLenS0, hLenE0, hLenN0, hLenW0]; omega
      · have hi_len : i < M + L_p + M + L_m := by simpa [polyDirEdges, hQ0_len] using hi1
        have hiQ0 : i < Q0.length := by omega
        rw [hPolyDirGet Q0 i hi1 hiQ0]
        by_cases h1 : i < M
        · rw [List.getElem_append_left (by simp [hLenS0, hLenE0, hLenN0]; omega),
              List.getElem_append_left (by simp [hLenS0, hLenE0]; omega),
              List.getElem_append_left (by simp [hLenS0]; omega)]
          simp only [south_0, List.getElem_map, List.getElem_range]
          have hfirst := hGetS i h1 hiQ0
          have hmod_lt : (i + 1) % Q0.length = i + 1 := by
            rw [hQ0_len]; exact Nat.mod_eq_of_lt (by omega)
          have hsec_idx := hGetCongr Q0 Q0 rfl ((i + 1) % Q0.length) (i + 1) hmod_lt
            (Nat.mod_lt _ (by omega)) (by omega)
          rw [hfirst, hsec_idx]
          by_cases h1' : i + 1 < M
          · rw [hGetS (i + 1) h1' (by omega)]
          · have hiM : i + 1 = M := by omega
            have hM_get := hGetCongr Q0 Q0 rfl (i + 1) (M + 0) (by omega) (by omega) (by omega)
            rw [hM_get, hGetE 0 (by omega) (by omega), hiM]
            have hx : -(1 / 8 : ℝ) + ((8 * M : ℕ) : ℝ) / (32 * (M : ℝ)) = 1 / 8 := by
              push_cast; field_simp; ring
            have hfin0 : (⟨0, by omega⟩ : Fin (L_p + 1)) = 0 := rfl
            rw [hfin0]
            have hsec_val : ((1 / 8 : ℝ), zp_sh 0) = cut2eqq8SouthPt M zm0 zp0_sh (8 * M) := by
              ext <;> dsimp [cut2eqq8SouthPt]
              · exact hx.symm
              · rw [hx, hSeamR]
            rw [hsec_val]
        · by_cases h2 : i < M + L_p
          · rw [List.getElem_append_left (by simp [hLenS0, hLenE0, hLenN0]; omega),
                List.getElem_append_left (by simp [hLenS0, hLenE0]; omega),
                List.getElem_append_right (by simp [hLenS0]; omega)]
            let j : ℕ := i - M
            have hj : j < L_p := by omega
            have hi_eq : i = M + j := by omega
            have hsub : i - south_0.length = j := by rw [hLenS0]
            simp only [east_0, List.getElem_map, hsub]
            rw [hFinRangeEq _ hj]
            have hfirst : Q0[i]'hiQ0 = ((1 / 8 : ℝ), zp_sh ⟨j, by omega⟩) := by
              rw [hGetCongr Q0 Q0 rfl i (M + j) hi_eq hiQ0 (by omega),
                  hGetE j hj (by omega)]
            have hsec_idx := hGetCongr Q0 Q0 rfl ((i + 1) % Q0.length) (M + (j + 1))
              (by rw [hQ0_len, hi_eq]; exact Nat.mod_eq_of_lt (by omega))
              (Nat.mod_lt _ (by omega)) (by omega)
            rw [hfirst, hsec_idx]
            by_cases hj' : j + 1 < L_p
            · rw [hGetE (j + 1) hj' (by omega)]
              rfl
            · have hjL : j + 1 = L_p := by omega
              have hN0 := hGetCongr Q0 Q0 rfl (M + (j + 1)) (M + L_p + 0)
                (by omega) (by omega) (by omega)
              rw [hN0, hGetN 0 hM_pos (by omega)]
              have hfin_last : (⟨j, hj⟩ : Fin L_p).succ = Fin.last L_p := by ext; simp [hjL]
              rw [hfin_last, hzp_per]
              have hx : -(1 / 8 : ℝ) + ((8 * M : ℕ) : ℝ) / (32 * (M : ℝ)) = 1 / 8 := by
                push_cast; field_simp; ring
              have hsec_val : cut2eqq8NorthPt M zm0 zp0_sh (8 * (M - 0)) =
                  ((1 / 8 : ℝ), zp_sh 0 + 1) := by
                simp only [Nat.sub_zero]
                ext <;> dsimp [cut2eqq8NorthPt, cut2eqq8SouthPt, cut2eAddZ1]
                · exact hx
                · rw [hx, hSeamR]; dsimp [zp0_sh]; norm_num
              rw [hsec_val]
              rfl
          · by_cases h3 : i < M + L_p + M
            · rw [List.getElem_append_left (by simp [hLenS0, hLenE0, hLenN0]; omega),
                  List.getElem_append_right (by simp [hLenS0, hLenE0]; omega)]
              let m : ℕ := i - (M + L_p)
              have hm : m < M := by omega
              have hi_eq : i = M + L_p + m := by omega
              have hsub : i - (south_0 ++ east_0).length = m := by
                simp [hLenS0, hLenE0]; omega
              simp only [north_0, List.getElem_map, List.getElem_range, hsub]
              have hfirst : Q0[i]'hiQ0 = cut2eqq8NorthPt M zm0 zp0_sh (8 * (M - m)) := by
                rw [hGetCongr Q0 Q0 rfl i (M + L_p + m) hi_eq hiQ0 (by omega),
                    hGetN m hm (by omega)]
              have hsec_idx := hGetCongr Q0 Q0 rfl ((i + 1) % Q0.length) (M + L_p + (m + 1))
                (by rw [hQ0_len, hi_eq]; exact Nat.mod_eq_of_lt (by omega))
                (Nat.mod_lt _ (by omega)) (by omega)
              rw [hfirst, hsec_idx]
              by_cases hm' : m + 1 < M
              · rw [hGetN (m + 1) hm' (by omega)]
                have hMsub : M - (m + 1) = M - 1 - m := by omega
                rw [hMsub]
              · have hmM : m + 1 = M := by omega
                have hW0 := hGetCongr Q0 Q0 rfl (M + L_p + (m + 1)) (M + L_p + M + 0)
                  (by omega) (by omega) (by omega)
                rw [hW0, hGetW 0 (by omega) (by omega)]
                have hm0 : M - 1 - m = 0 := by omega
                rw [hm0]
                have hlast : (⟨L_m - 0, by omega⟩ : Fin (L_m + 1)) = Fin.last L_m := by ext; simp
                rw [hlast, hzm_per]
                have hsec_val : (-(1 / 8 : ℝ), z_m_sd 0 + 1) =
                    cut2eqq8NorthPt M zm0 zp0_sh (8 * 0) := by
                  ext <;> dsimp [cut2eqq8NorthPt, cut2eqq8SouthPt, cut2eAddZ1]
                  · norm_num
                  · unfold cut2eaSeamLine; dsimp [zm0]; ring
                rw [hsec_val]
            · rw [List.getElem_append_right (by simp [hLenS0, hLenE0, hLenN0]; omega)]
              let t : ℕ := i - (M + L_p + M)
              have ht : t < L_m := by omega
              have hi_eq : i = M + L_p + M + t := by omega
              have hsub : i - (south_0 ++ east_0 ++ north_0).length = t := by
                simp [hLenS0, hLenE0, hLenN0]; omega
              simp only [west_0, List.getElem_map, hsub]
              rw [hFinRangeEq _ ht]
              let s : Fin L_m := ⟨L_m - 1 - t, by omega⟩
              have hfirst : Q0[i]'hiQ0 = (-(1 / 8 : ℝ), z_m_sd s.succ) := by
                rw [hGetCongr Q0 Q0 rfl i (M + L_p + M + t) hi_eq hiQ0 (by omega),
                    hGetW t ht (by omega)]
                have hs_succ : (⟨L_m - t, by omega⟩ : Fin (L_m + 1)) = s.succ := by
                  ext; dsimp [s]; omega
                rw [hs_succ]
              rw [hfirst]
              by_cases ht' : t + 1 < L_m
              · have hsec_idx := hGetCongr Q0 Q0 rfl ((i + 1) % Q0.length)
                  (M + L_p + M + (t + 1))
                  (by rw [hQ0_len, hi_eq]; exact Nat.mod_eq_of_lt (by omega))
                  (Nat.mod_lt _ (by omega)) (by omega)
                rw [hsec_idx, hGetW (t + 1) ht' (by omega)]
                have hs_cast : (⟨L_m - (t + 1), by omega⟩ : Fin (L_m + 1)) = s.castSucc := by
                  ext; dsimp [s]; omega
                rw [hs_cast]
              · have htL : t + 1 = L_m := by omega
                have hmod0 : (i + 1) % Q0.length = 0 := by
                  rw [hQ0_len, show i + 1 = M + L_p + M + L_m by omega, Nat.mod_self]
                have hsec_idx := hGetCongr Q0 Q0 rfl ((i + 1) % Q0.length) 0 hmod0
                  (Nat.mod_lt _ (by omega)) (by omega)
                rw [hsec_idx, hGetS 0 hM_pos (by omega)]
                have hs0 : s.castSucc = 0 := by ext; dsimp [s]; omega
                have hsec_val : cut2eqq8SouthPt M zm0 zp0_sh (8 * 0) =
                    (-(1 / 8 : ℝ), z_m_sd s.castSucc) := by
                  rw [hs0]
                  ext <;> dsimp [cut2eqq8SouthPt]
                  · norm_num
                  · unfold cut2eaSeamLine; dsimp [zm0]; ring
                rw [hsec_val]

    have hSouthFlat : south_0.flatMap subdivEdge8 = cut2eqq8SouthEdges M zm0 zp0_sh := by
      have hL : (south_0.flatMap subdivEdge8).length = 8 * M := by
        rw [hFlatLen 8 _ _ (fun _ _ => by simp [subdivEdge8])]; simp [south_0]; ring
      refine List.ext_getElem (by simp [hL, cut2eqq8SouthEdges]) (fun k hk1 hk2 => ?_)
      have hk_lt : k < 8 * M := by rwa [hL] at hk1
      have hdiv : k / 8 < south_0.length := by simp [south_0]; omega
      have hmod : k % 8 < (subdivEdge8 (south_0[k / 8]'hdiv)).length := by
        simp [subdivEdge8]; omega
      rw [hFlatGet 8 (by omega) _ _ (fun _ _ => by simp [subdivEdge8]) k hk1 hdiv hmod]
      simp only [south_0, subdivEdge8, cut2eqq8SouthEdges, List.getElem_map, List.getElem_range]
      rw [hFinRangeEq _ (Nat.mod_lt _ (by omega))]
      have hk_decomp : (8 * (k / 8) + k % 8 : ℕ) = k := by omega
      have hcast1 : (k : ℝ) = 8 * ((k / 8 : ℕ) : ℝ) + ((k % 8 : ℕ) : ℝ) := by
        exact_mod_cast hk_decomp.symm
      ext <;> dsimp [cut2eqq8SouthPt, cut2eaSeamLine] <;> push_cast <;> rw [hcast1] <;>
        field_simp <;> ring

    have hEastFlat : east_0.flatMap subdivEdge8 = cut2eqq8EastEdges zp_sh := by
      dsimp only [east_0, cut2eqq8EastEdges]
      rw [List.flatMap_map]
      refine List.flatMap_congr (fun j _ => List.map_congr_left (fun r _ => ?_))
      ext <;> dsimp [cut2eqq8EastPt] <;> push_cast <;> ring

    have hNorthFlat : north_0.flatMap subdivEdge8 = cut2eqq8NorthEdges M zm0 zp0_sh := by
      have hL : (north_0.flatMap subdivEdge8).length = 8 * M := by
        rw [hFlatLen 8 _ _ (fun _ _ => by simp [subdivEdge8])]; simp [north_0]; ring
      refine List.ext_getElem (by simp [hL, cut2eqq8NorthEdges]) (fun q hq1 hq2 => ?_)
      have hq_lt : q < 8 * M := by rwa [hL] at hq1
      have hdiv : q / 8 < north_0.length := by simp [north_0]; omega
      have hmod : q % 8 < (subdivEdge8 (north_0[q / 8]'hdiv)).length := by
        simp [subdivEdge8]; omega
      rw [hFlatGet 8 (by omega) _ _ (fun _ _ => by simp [subdivEdge8]) q hq1 hdiv hmod]
      simp only [north_0, subdivEdge8, cut2eqq8NorthEdges, List.getElem_map, List.getElem_range]
      rw [hFinRangeEq _ (Nat.mod_lt _ (by omega))]
      let m : ℕ := q / 8
      let r : ℕ := q % 8
      have hm_lt : m < M := by dsimp [m]; omega
      have hr_lt : r < 8 := by dsimp [r]; omega
      have hsub1 : ((8 * (M - m) : ℕ) : ℝ) = 8 * (M : ℝ) - 8 * (m : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega)]; ring
      have hsub2 : ((8 * (M - 1 - m) : ℕ) : ℝ) = 8 * (M : ℝ) - 8 - 8 * (m : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      have hsub3 : ((8 * M - q : ℕ) : ℝ) = 8 * (M : ℝ) - 8 * (m : ℝ) - (r : ℝ) := by
        have hq_eq : 8 * M - q = 8 * M - 8 * m - r := by dsimp [m, r]; omega
        rw [hq_eq, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      have hsub4 : ((8 * M - 1 - q : ℕ) : ℝ) = 8 * (M : ℝ) - 8 * (m : ℝ) - (r : ℝ) - 1 := by
        have hq_eq : 8 * M - 1 - q = 8 * M - 8 * m - r - 1 := by dsimp [m, r]; omega
        rw [hq_eq, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        push_cast; ring
      change (((1 : ℝ) - (r : ℝ) / 8) • cut2eqq8NorthPt M zm0 zp0_sh (8 * (M - m)) +
          ((r : ℝ) / 8) • cut2eqq8NorthPt M zm0 zp0_sh (8 * (M - 1 - m)),
        ((1 : ℝ) - ((r + 1 : ℕ) : ℝ) / 8) • cut2eqq8NorthPt M zm0 zp0_sh (8 * (M - m)) +
          (((r + 1 : ℕ) : ℝ) / 8) • cut2eqq8NorthPt M zm0 zp0_sh (8 * (M - 1 - m))) =
        (cut2eqq8NorthPt M zm0 zp0_sh (8 * M - q),
         cut2eqq8NorthPt M zm0 zp0_sh (8 * M - 1 - q))
      ext <;>
        (dsimp [cut2eqq8NorthPt, cut2eqq8SouthPt, cut2eAddZ1, cut2eaSeamLine]
         rw [hsub1, hsub2]
         (try rw [hsub3])
         (try rw [hsub4])
         push_cast; field_simp; ring)

    have hWestFlat : west_0.flatMap subdivEdge8 = cut2eqq8WestEdges z_m_sd := by
      dsimp only [west_0, cut2eqq8WestEdges]
      rw [List.flatMap_map]
      refine List.flatMap_congr (fun t _ => List.map_congr_left (fun rp _ => ?_))
      have h8 : ((8 - rp.val : ℕ) : ℝ) = 8 - (rp.val : ℝ) := by
        rw [Nat.cast_sub (by omega)]; norm_num
      have h7 : ((7 - rp.val : ℕ) : ℝ) = 7 - (rp.val : ℝ) := by
        rw [Nat.cast_sub (by omega)]; norm_num
      ext <;> dsimp [cut2eqq8WestPt] <;> (try rw [h8]) <;> (try rw [h7]) <;> push_cast <;> ring

    rw [hQ8_step, hQ0_edges, List.flatMap_append, List.flatMap_append, List.flatMap_append,
      hSouthFlat, hEastFlat, hNorthFlat, hWestFlat]

  rw [hQ8_edges] at hQ8Mem hPermQ8

  
  have hVertNotSeg : ∀ (U : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (U.2.1 - U.1) (U.2.2 - U.1) →
      ∀ x ∈ tri2Verts U, ∀ y ∈ tri2Verts U, ∀ z ∈ tri2Verts U,
      x ∈ segment ℝ y z → x = y ∨ x = z := by
    intro U hdet x hx y hy z hz hseg
    by_contra hne
    have hxy : x ≠ y := fun h => hne (Or.inl h)
    have hxz : x ≠ z := fun h => hne (Or.inr h)
    rcases hseg with ⟨a, b, _, _, hab, hcomb⟩
    have ha_eq : a = 1 - b := by linarith
    rw [ha_eq] at hcomb
    simp only [tri2Verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy hz
    rcases hx with rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl <;>
      rcases hz with rfl | rfl | rfl
    · exact hxy rfl
    · exact hxy rfl
    · exact hxy rfl
    · exact hxz rfl
    · refine hxy ?_; rw [← hcomb]; ext <;> simp <;> ring
    · rw [← hcomb] at hdet
      have h0 : det2D (U.2.1 - ((1 - b) • U.2.1 + b • U.2.2))
          (U.2.2 - ((1 - b) • U.2.1 + b • U.2.2)) = 0 := by unfold det2D; simp; ring
      linarith
    · exact hxz rfl
    · rw [← hcomb] at hdet
      have h0 : det2D (U.2.1 - ((1 - b) • U.2.2 + b • U.2.1))
          (U.2.2 - ((1 - b) • U.2.2 + b • U.2.1)) = 0 := by unfold det2D; simp; ring
      linarith
    · refine hxy ?_; rw [← hcomb]; ext <;> simp <;> ring
    · refine hxy ?_; rw [← hcomb]; ext <;> simp <;> ring
    · exact hxz rfl
    · rw [← hcomb] at hdet
      have h0 : det2D (((1 - b) • U.1 + b • U.2.2) - U.1) (U.2.2 - U.1) = 0 := by
        unfold det2D; simp; ring
      linarith
    · exact hxy rfl
    · exact hxy rfl
    · exact hxy rfl
    · rw [← hcomb] at hdet
      have h0 : det2D (((1 - b) • U.2.2 + b • U.1) - U.1) (U.2.2 - U.1) = 0 := by
        unfold det2D; simp; ring
      linarith
    · exact hxz rfl
    · refine hxy ?_; rw [← hcomb]; ext <;> simp <;> ring
    · refine hxy ?_; rw [← hcomb]; ext <;> simp <;> ring
    · rw [← hcomb] at hdet
      have h0 : det2D (U.2.1 - U.1) (((1 - b) • U.1 + b • U.2.1) - U.1) = 0 := by
        unfold det2D; simp; ring
      linarith
    · exact hxz rfl
    · rw [← hcomb] at hdet
      have h0 : det2D (U.2.1 - U.1) (((1 - b) • U.2.1 + b • U.1) - U.1) = 0 := by
        unfold det2D; simp; ring
      linarith
    · refine hxy ?_; rw [← hcomb]; ext <;> simp <;> ring
    · exact hxz rfl
    · exact hxy rfl
    · exact hxy rfl
    · exact hxy rfl

  have hMemPairOfVertSeg : ∀ T ∈ mTris, ∀ T_e ∈ mTris,
      ∀ q ∈ tri2Verts T, ∀ a ∈ tri2Verts T_e, ∀ b ∈ tri2Verts T_e,
      q ∈ segment ℝ a b → q = a ∨ q = b := by
    intro T hT T_e hTe q hqT a ha b hb hq_seg
    have hdetT : 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) :=
      (hTriProps T hT).2.2.2.2.2.2.2.2.2
    have hdetTe : 0 < det2D (T_e.2.1 - T_e.1) (T_e.2.2 - T_e.1) :=
      (hTriProps T_e hTe).2.2.2.2.2.2.2.2.2
    have hT_ne12 : T.1 ≠ T.2.1 := fun h => by rw [h, sub_self] at hdetT; simp [det2D] at hdetT
    have hT_ne23 : T.2.1 ≠ T.2.2 := fun h => by
      rw [h] at hdetT
      have : det2D (T.2.2 - T.1) (T.2.2 - T.1) = 0 := by unfold det2D; ring
      linarith
    have hT_ne13 : T.1 ≠ T.2.2 := fun h => by rw [← h, sub_self] at hdetT; simp [det2D] at hdetT
    have hq_hullT : q ∈ triHull2D T := subset_convexHull ℝ (tri2Verts T) hqT
    have hq_hullTe : q ∈ triHull2D T_e := by
      have hsub : ({a, b} : Set (ℝ × ℝ)) ⊆ tri2Verts T_e := by
        intro x hx
        rcases Set.mem_insert_iff.mp hx with rfl | hx'
        · exact ha
        · rw [Set.mem_singleton_iff.mp hx']; exact hb
      exact convexHull_mono hsub (by rwa [convexHull_pair])
    have hq_inter : q ∈ convexHull ℝ (tri2Verts T ∩ tri2Verts T_e) := by
      rw [← hHullInter T hT T_e hTe]
      exact ⟨hq_hullT, hq_hullTe⟩
    have hq_in_Te : q ∈ tri2Verts T_e := by
      by_contra hq_not
      rcases (by simpa [tri2Verts] using hqT : q = T.1 ∨ q = T.2.1 ∨ q = T.2.2) with
        rfl | rfl | rfl
      · have hsub : tri2Verts T ∩ tri2Verts T_e ⊆ {T.2.1, T.2.2} := by
          rintro x ⟨hxT, hxTe⟩
          rcases (by simpa [tri2Verts] using hxT : x = T.1 ∨ x = T.2.1 ∨ x = T.2.2) with
            rfl | rfl | rfl
          · exact absurd hxTe hq_not
          · simp
          · simp
        have hseg' : T.1 ∈ segment ℝ T.2.1 T.2.2 := by
          rw [← convexHull_pair]; exact convexHull_mono hsub hq_inter
        rcases hVertNotSeg T hdetT T.1 (by simp [tri2Verts]) T.2.1 (by simp [tri2Verts])
          T.2.2 (by simp [tri2Verts]) hseg' with h1 | h2
        · exact hT_ne12 h1
        · exact hT_ne13 h2
      · have hsub : tri2Verts T ∩ tri2Verts T_e ⊆ {T.1, T.2.2} := by
          rintro x ⟨hxT, hxTe⟩
          rcases (by simpa [tri2Verts] using hxT : x = T.1 ∨ x = T.2.1 ∨ x = T.2.2) with
            rfl | rfl | rfl
          · simp
          · exact absurd hxTe hq_not
          · simp
        have hseg' : T.2.1 ∈ segment ℝ T.1 T.2.2 := by
          rw [← convexHull_pair]; exact convexHull_mono hsub hq_inter
        rcases hVertNotSeg T hdetT T.2.1 (by simp [tri2Verts]) T.1 (by simp [tri2Verts])
          T.2.2 (by simp [tri2Verts]) hseg' with h1 | h2
        · exact hT_ne12 h1.symm
        · exact hT_ne23 h2
      · have hsub : tri2Verts T ∩ tri2Verts T_e ⊆ {T.1, T.2.1} := by
          rintro x ⟨hxT, hxTe⟩
          rcases (by simpa [tri2Verts] using hxT : x = T.1 ∨ x = T.2.1 ∨ x = T.2.2) with
            rfl | rfl | rfl
          · simp
          · simp
          · exact absurd hxTe hq_not
        have hseg' : T.2.2 ∈ segment ℝ T.1 T.2.1 := by
          rw [← convexHull_pair]; exact convexHull_mono hsub hq_inter
        rcases hVertNotSeg T hdetT T.2.2 (by simp [tri2Verts]) T.1 (by simp [tri2Verts])
          T.2.1 (by simp [tri2Verts]) hseg' with h1 | h2
        · exact hT_ne13 h1.symm
        · exact hT_ne23 h2.symm
    exact hVertNotSeg T_e hdetTe q hq_in_Te a ha b hb hq_seg

  have hSubsegIcc : ∀ (K : ℕ), 0 < K → ∀ t : ℝ, 0 ≤ t → t ≤ (K : ℝ) →
      ∃ k : ℕ, k < K ∧ ∃ α : ℝ, 0 ≤ α ∧ α ≤ 1 ∧ t = (k : ℝ) + α := by
    intro K hK t ht0 htK
    rcases lt_or_eq_of_le htK with hlt | rfl
    · let k : ℕ := (Int.floor t).toNat
      have hf0 : 0 ≤ Int.floor t := Int.floor_nonneg.mpr ht0
      have hk_int : (k : ℤ) = Int.floor t := Int.toNat_of_nonneg hf0
      have hk_real : (k : ℝ) = (Int.floor t : ℝ) := by exact_mod_cast hk_int
      have h1 : (k : ℝ) ≤ t := by rw [hk_real]; exact Int.floor_le t
      have h2 : t < (k : ℝ) + 1 := by rw [hk_real]; exact Int.lt_floor_add_one t
      have hk_lt_r : (k : ℝ) < (K : ℝ) := lt_of_le_of_lt h1 hlt
      have hk_lt : k < K := by exact_mod_cast hk_lt_r
      exact ⟨k, hk_lt, t - (k : ℝ), by linarith, by linarith, by ring⟩
    · refine ⟨K - 1, by omega, 1, by norm_num, by norm_num, ?_⟩
      rw [Nat.cast_sub (by omega)]; push_cast; ring

  
  let vIdx : ℝ × ℝ → Fin (cut2eqNumVerts mTris) := fun p =>
    (cut2eqVertOpt mTris p).getD ⟨0, hN2_pos⟩

  have hvIdx_shift : ∀ (p : ℝ × ℝ) (m : ℤ), vIdx (cut2eAddZ1 p m) = vIdx p := by
    intro p m
    have hopt : cut2eqVertOpt mTris (cut2eAddZ1 p m) = cut2eqVertOpt mTris p := by
      unfold cut2eqVertOpt
      dsimp only
      rw [(hWrapLaws p).2.2.2.2 m]
    dsimp only [vIdx]
    rw [hopt]

  have hVertMemFund : ∀ T ∈ mTris, ∀ q ∈ tri2Verts T,
      (cut2eqWrapStrip q).1 ∈ cut2eqFundVerts mTris := by
    intro T hT q hq
    unfold cut2eqFundVerts
    rw [List.mem_toFinset, List.mem_flatMap]
    refine ⟨T, hT, ?_⟩
    rcases (by simpa [tri2Verts] using hq : q = T.1 ∨ q = T.2.1 ∨ q = T.2.2) with
      rfl | rfl | rfl <;> simp

  have hvIdx_eq : ∀ (p : ℝ × ℝ) (hp : (cut2eqWrapStrip p).1 ∈ cut2eqFundVerts mTris),
      vIdx p = (cut2eqFundVerts mTris).equivFin ⟨(cut2eqWrapStrip p).1, hp⟩ := by
    intro p hp
    have hopt : cut2eqVertOpt mTris p =
        some ((cut2eqFundVerts mTris).equivFin ⟨(cut2eqWrapStrip p).1, hp⟩) := by
      unfold cut2eqVertOpt
      exact dite_eq_left_of_eq_true (eq_true hp)
    dsimp only [vIdx]
    rw [hopt]
    rfl

  have hvIdx_opt_and_pFund : ∀ p : ℝ × ℝ,
      (cut2eqWrapStrip p).1 ∈ cut2eqFundVerts mTris →
      cut2eqVertOpt mTris p = some (vIdx p) ∧
        cut2eqPFund mTris (vIdx p) = (cut2eqWrapStrip p).1 := by
    intro p hp
    constructor
    · rw [hvIdx_eq p hp]
      unfold cut2eqVertOpt
      exact dite_eq_left_of_eq_true (eq_true hp)
    · rw [hvIdx_eq p hp]
      unfold cut2eqPFund
      exact congrArg Subtype.val
        ((cut2eqFundVerts mTris).equivFin.symm_apply_apply ⟨(cut2eqWrapStrip p).1, hp⟩)

  have hFilterMapEqMap : ∀ {α β : Type} (l : List α) (gopt : α → Option β) (g : α → β),
      (∀ x ∈ l, gopt x = some (g x)) → l.filterMap gopt = l.map g := by
    intro α β l gopt g hg
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filterMap_cons, hg x (by simp), List.map_cons]
      rw [ih (fun y hy => hg y (by simp [hy]))]

  have hBdrySide : ∀ (L : ℕ) (z : Fin (L + 1) → ℝ) (x₀ : ℝ),
      3 ≤ L →
      z (Fin.last L) = z 0 + 1 →
      (∀ i : Fin L, z i.castSucc < z i.succ) →
      cut2eaSeamLine zm0 zp0_sh x₀ = z 0 →
      (∀ i : Fin L, ∀ r : Fin 8, ∃ T ∈ mTris,
        (x₀, (1 - (r.val : ℝ) / 8) * z i.castSucc + ((r.val : ℝ) / 8) * z i.succ) ∈ tri2Verts T ∧
        (x₀, (1 - ((r.val + 1 : ℕ) : ℝ) / 8) * z i.castSucc +
          (((r.val + 1 : ℕ) : ℝ) / 8) * z i.succ) ∈ tri2Verts T) →
      let pt : Fin L → ℕ → ℝ × ℝ := fun i m =>
        (x₀, (1 - (m : ℝ) / 8) * z i.castSucc + ((m : ℝ) / 8) * z i.succ)
      let pts : List (ℝ × ℝ) :=
        (List.finRange L).flatMap (fun i : Fin L => (List.finRange 8).map (fun r : Fin 8 => pt i r.val))
      let cyc : List (Fin (cut2eqNumVerts mTris)) := pts.filterMap (cut2eqVertOpt mTris)
      let rawEdges : List ((ℝ × ℝ) × (ℝ × ℝ)) :=
        (List.finRange L).flatMap (fun i : Fin L =>
          (List.finRange 8).map (fun r : Fin 8 => (pt i r.val, pt i (r.val + 1))))
      3 ≤ cyc.length ∧
      cyc.Nodup ∧
      (∀ u ∈ cyc, (cut2eqPFund mTris u).1 = x₀) ∧
      (∀ u ∈ cyc, ∃ (i : Fin L) (r : Fin 8),
        cut2eqPFund mTris u = (cut2eqWrapStrip (pt i r.val)).1) ∧
      (∀ u : Fin (cut2eqNumVerts mTris), (cut2eqPFund mTris u).1 = x₀ ↔ u ∈ cyc) ∧
      rawEdges.map (Prod.map vIdx vIdx) = cut2eCycleDirEdges cyc := by
    intro L z x₀ hL3 hz_per hz_mono hSeam_x0 hBdryMem
    let pt : Fin L → ℕ → ℝ × ℝ := fun i m =>
      (x₀, (1 - (m : ℝ) / 8) * z i.castSucc + ((m : ℝ) / 8) * z i.succ)
    let pts : List (ℝ × ℝ) :=
      (List.finRange L).flatMap (fun i : Fin L => (List.finRange 8).map (fun r : Fin 8 => pt i r.val))
    let cyc : List (Fin (cut2eqNumVerts mTris)) := pts.filterMap (cut2eqVertOpt mTris)
    let rawEdges : List ((ℝ × ℝ) × (ℝ × ℝ)) :=
      (List.finRange L).flatMap (fun i : Fin L =>
        (List.finRange 8).map (fun r : Fin 8 => (pt i r.val, pt i (r.val + 1))))
    have hL_pos : 0 < L := by omega
    have hz_smono : StrictMono z := Fin.strictMono_iff_lt_succ.mpr hz_mono
    have hpt_fund : ∀ (i : Fin L) (r : Fin 8),
        (cut2eqWrapStrip (pt i r.val)).1 ∈ cut2eqFundVerts mTris := by
      intro i r
      obtain ⟨T, hT, h1, _⟩ := hBdryMem i r
      exact hVertMemFund T hT _ h1
    have hcyc_eq : cyc = pts.map vIdx := by
      apply hFilterMapEqMap
      intro p hp
      dsimp only [pts] at hp
      rw [List.mem_flatMap] at hp
      rcases hp with ⟨i, _, hr⟩
      rw [List.mem_map] at hr
      rcases hr with ⟨r, _, rfl⟩
      exact (hvIdx_opt_and_pFund _ (hpt_fund i r)).1
    have hpts_len : pts.length = 8 * L := by
      dsimp only [pts]
      rw [hFlatLen 8 _ _ (fun _ _ => by simp), List.length_finRange]
      ring
    have hcyc_len : cyc.length = 8 * L := by simp [hcyc_eq, hpts_len]
    have hpts_get : ∀ (k : ℕ) (hk : k < pts.length),
        pts[k]'hk = pt ⟨k / 8, by omega⟩ (k % 8) := by
      intro k hk
      have hk8 : k < 8 * L := by rwa [hpts_len] at hk
      dsimp only [pts]
      have hdiv : k / 8 < (List.finRange L).length := by simp; omega
      have hmod : k % 8 < ((List.finRange 8).map (fun r : Fin 8 =>
          pt ((List.finRange L)[k / 8]'hdiv) r.val)).length := by simp; omega
      rw [hFlatGet 8 (by omega) _ _ (fun _ _ => by simp) k hk hdiv hmod,
          List.getElem_map, hFinRangeEq _ (by omega), hFinRangeEq _ (Nat.mod_lt _ (by omega))]
    have hpt_bounds : ∀ (i : Fin L) (r : ℕ), r < 8 →
        z i.castSucc ≤ (pt i r).2 ∧ (pt i r).2 < z i.succ := by
      intro i r hr
      have hdiff : 0 < z i.succ - z i.castSucc := sub_pos.mpr (hz_mono i)
      have hr0 : (0 : ℝ) ≤ (r : ℝ) / 8 := by positivity
      have hr1 : (0 : ℝ) < (8 - (r : ℝ)) / 8 := by
        have : (r : ℝ) < 8 := by exact_mod_cast hr
        linarith
      constructor
      · have heq : (pt i r).2 - z i.castSucc = ((r : ℝ) / 8) * (z i.succ - z i.castSucc) := by
          dsimp [pt]; ring
        linarith [mul_nonneg hr0 (le_of_lt hdiff)]
      · have heq : z i.succ - (pt i r).2 = ((8 - (r : ℝ)) / 8) * (z i.succ - z i.castSucc) := by
          dsimp [pt]; ring
        linarith [mul_pos hr1 hdiff]
    have hpts_mono : ∀ k₁ k₂ : ℕ, k₁ < k₂ → ∀ (hk₁ : k₁ < pts.length) (hk₂ : k₂ < pts.length),
        0 < (pts[k₂]'hk₂).2 - (pts[k₁]'hk₁).2 ∧ (pts[k₂]'hk₂).2 - (pts[k₁]'hk₁).2 < 1 := by
      intro k₁ k₂ hk12 hk₁ hk₂
      rw [hpts_get k₁ hk₁, hpts_get k₂ hk₂]
      have hk₁8 : k₁ < 8 * L := by rwa [hpts_len] at hk₁
      have hk₂8 : k₂ < 8 * L := by rwa [hpts_len] at hk₂
      let i₁ : Fin L := ⟨k₁ / 8, by omega⟩
      let i₂ : Fin L := ⟨k₂ / 8, by omega⟩
      let r₁ : ℕ := k₁ % 8
      let r₂ : ℕ := k₂ % 8
      have hr₁ : r₁ < 8 := Nat.mod_lt _ (by omega)
      have hr₂ : r₂ < 8 := Nat.mod_lt _ (by omega)
      have hb₁ := hpt_bounds i₁ r₁ hr₁
      have hb₂ := hpt_bounds i₂ r₂ hr₂
      have hlt_y : (pt i₁ r₁).2 < (pt i₂ r₂).2 := by
        by_cases hi_eq : i₁.val = i₂.val
        · have hi_fin : i₁ = i₂ := Fin.ext hi_eq
          rw [← hi_fin]
          have hr_lt : r₁ < r₂ := by dsimp [i₁, i₂, r₁, r₂] at hi_eq ⊢; omega
          have hr_r : (0 : ℝ) < ((r₂ : ℝ) - (r₁ : ℝ)) / 8 := by
            have : (r₁ : ℝ) < (r₂ : ℝ) := by exact_mod_cast hr_lt
            linarith
          have hdiff : 0 < z i₁.succ - z i₁.castSucc := sub_pos.mpr (hz_mono i₁)
          have heq : (pt i₁ r₂).2 - (pt i₁ r₁).2 =
              (((r₂ : ℝ) - (r₁ : ℝ)) / 8) * (z i₁.succ - z i₁.castSucc) := by
            dsimp [pt]; ring
          linarith [mul_pos hr_r hdiff]
        · have hi_lt : i₁.val < i₂.val := by dsimp [i₁, i₂] at hi_eq ⊢; omega
          have hle_succ : i₁.succ ≤ i₂.castSucc := by
            change i₁.val + 1 ≤ i₂.val; omega
          have hz_le : z i₁.succ ≤ z i₂.castSucc := hz_smono.monotone hle_succ
          linarith [hb₁.2, hb₂.1]
      have hz0_le : z 0 ≤ (pt i₁ r₁).2 :=
        le_trans (hz_smono.monotone (Fin.zero_le i₁.castSucc)) hb₁.1
      have h_lt_last : (pt i₂ r₂).2 < z 0 + 1 := by
        rw [← hz_per]
        exact lt_of_lt_of_le hb₂.2 (hz_smono.monotone (Fin.le_last i₂.succ))
      exact ⟨by linarith, by linarith⟩
    have hNodup : cyc.Nodup := by
      rw [hcyc_eq, List.nodup_iff_injective_getElem]
      intro a b hab
      by_contra hne
      have hne_val : a.val ≠ b.val := fun h => hne (Fin.ext h)
      have ha_lt : a.val < pts.length := by simpa using a.isLt
      have hb_lt : b.val < pts.length := by simpa using b.isLt
      have hpEq : cut2eqPFund mTris ((pts.map vIdx)[a.val]'a.isLt) =
          cut2eqPFund mTris ((pts.map vIdx)[b.val]'b.isLt) := congrArg (cut2eqPFund mTris) hab
      simp only [List.getElem_map] at hpEq
      have ha_f : (cut2eqWrapStrip (pts[a.val]'ha_lt)).1 ∈ cut2eqFundVerts mTris := by
        rw [hpts_get a.val ha_lt]
        exact hpt_fund ⟨a.val / 8, by omega⟩ ⟨a.val % 8, Nat.mod_lt _ (by omega)⟩
      have hb_f : (cut2eqWrapStrip (pts[b.val]'hb_lt)).1 ∈ cut2eqFundVerts mTris := by
        rw [hpts_get b.val hb_lt]
        exact hpt_fund ⟨b.val / 8, by omega⟩ ⟨b.val % 8, Nat.mod_lt _ (by omega)⟩
      rw [(hvIdx_opt_and_pFund _ ha_f).2, (hvIdx_opt_and_pFund _ hb_f).2] at hpEq
      have hy_eq : (pts[a.val]'ha_lt).2 - (cut2eqWrapZ (pts[a.val]'ha_lt).2 : ℝ) =
          (pts[b.val]'hb_lt).2 - (cut2eqWrapZ (pts[b.val]'hb_lt).2 : ℝ) := by
        simpa [cut2eqWrapStrip] using congrArg Prod.snd hpEq
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · obtain ⟨hd0, hd1⟩ := hpts_mono a.val b.val hlt ha_lt hb_lt
        let d : ℤ := cut2eqWrapZ (pts[b.val]'hb_lt).2 - cut2eqWrapZ (pts[a.val]'ha_lt).2
        have hd_r : (d : ℝ) = (pts[b.val]'hb_lt).2 - (pts[a.val]'ha_lt).2 := by
          dsimp [d]; push_cast; linarith
        have h0z : (0 : ℤ) < d := by exact_mod_cast (show (0 : ℝ) < (d : ℝ) by linarith)
        have h1z : d < 1 := by exact_mod_cast (show (d : ℝ) < 1 by linarith)
        omega
      · obtain ⟨hd0, hd1⟩ := hpts_mono b.val a.val hgt hb_lt ha_lt
        let d : ℤ := cut2eqWrapZ (pts[a.val]'ha_lt).2 - cut2eqWrapZ (pts[b.val]'hb_lt).2
        have hd_r : (d : ℝ) = (pts[a.val]'ha_lt).2 - (pts[b.val]'hb_lt).2 := by
          dsimp [d]; push_cast; linarith
        have h0z : (0 : ℤ) < d := by exact_mod_cast (show (0 : ℝ) < (d : ℝ) by linarith)
        have h1z : d < 1 := by exact_mod_cast (show (d : ℝ) < 1 by linarith)
        omega
    have hExForm : ∀ u ∈ cyc, ∃ (i : Fin L) (r : Fin 8),
        cut2eqPFund mTris u = (cut2eqWrapStrip (pt i r.val)).1 := by
      intro u hu
      rw [hcyc_eq, List.mem_map] at hu
      rcases hu with ⟨p, hp, rfl⟩
      dsimp only [pts] at hp
      rw [List.mem_flatMap] at hp
      rcases hp with ⟨i, _, hr⟩
      rw [List.mem_map] at hr
      rcases hr with ⟨r, _, rfl⟩
      exact ⟨i, r, (hvIdx_opt_and_pFund _ (hpt_fund i r)).2⟩
    have hFstEq : ∀ u ∈ cyc, (cut2eqPFund mTris u).1 = x₀ := by
      intro u hu
      obtain ⟨i, r, hp⟩ := hExForm u hu
      rw [hp]; rfl
    have hIff : ∀ u : Fin (cut2eqNumVerts mTris), (cut2eqPFund mTris u).1 = x₀ ↔ u ∈ cyc := by
      intro u
      constructor
      · intro hx0
        obtain ⟨T, hT, q, hqT, hq_wrap⟩ := hVertOrigin u
        have hq1 : q.1 = x₀ := by
          have : (cut2eqWrapStrip q).1.1 = (cut2eqPFund mTris u).1 := congrArg Prod.fst hq_wrap
          simpa [cut2eqWrapStrip, hx0] using this
        have hTP := hTriProps T hT
        have hq_fund : q ∈ cut2eaFundSet zm0 zp0_sh := by
          rcases (by simpa [tri2Verts] using hqT : q = T.1 ∨ q = T.2.1 ∨ q = T.2.2) with
            rfl | rfl | rfl
          · exact hTP.1
          · exact hTP.2.1
          · exact hTP.2.2.1
        have hq2_lo : z 0 ≤ q.2 := by
          have := hq_fund.2.2.1; rwa [hq1, hSeam_x0] at this
        have hq2_hi : q.2 ≤ z (Fin.last L) := by
          have := hq_fund.2.2.2; rw [hq1, hSeam_x0, ← hz_per] at this; exact this
        let S_idx : Finset (Fin L) := Finset.univ.filter (fun i : Fin L => z i.castSucc ≤ q.2)
        have hS_ne : S_idx.Nonempty := ⟨⟨0, hL_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq2_lo⟩⟩
        let i : Fin L := S_idx.max' hS_ne
        have hi_lo : z i.castSucc ≤ q.2 := (Finset.mem_filter.mp (Finset.max'_mem S_idx hS_ne)).2
        have hi_hi : q.2 ≤ z i.succ := by
          by_cases hlast : i.val + 1 = L
          · have his : i.succ = Fin.last L := Fin.ext hlast
            rwa [his]
          · let i' : Fin L := ⟨i.val + 1, by omega⟩
            have hnot : i' ∉ S_idx := by
              intro hmem
              have hle : i' ≤ i := Finset.le_max' S_idx i' hmem
              change i.val + 1 ≤ i.val at hle
              omega
            simp only [S_idx, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
            have his : i'.castSucc = i.succ := Fin.ext rfl
            rw [← his]; exact le_of_lt hnot
        let δ : ℝ := z i.succ - z i.castSucc
        have hδ : 0 < δ := sub_pos.mpr (hz_mono i)
        let θ : ℝ := 8 * (q.2 - z i.castSucc) / δ
        have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (le_of_lt hδ)
        have hθ8 : θ ≤ (8 : ℕ) := by
          dsimp [θ, δ]
          rw [div_le_iff₀ hδ]; linarith
        obtain ⟨r_nat, hr_lt, α, hα0, hα1, hθ_eq⟩ := hSubsegIcc 8 (by omega) θ hθ0 hθ8
        let r : Fin 8 := ⟨r_nat, hr_lt⟩
        have hq_seg : q ∈ segment ℝ (pt i r.val) (pt i (r.val + 1)) := by
          refine ⟨1 - α, α, by linarith, hα0, by ring, ?_⟩
          have hδ_ne : δ ≠ 0 := ne_of_gt hδ
          have hq2_eq : q.2 = z i.castSucc + (θ / 8) * δ := by
            dsimp only [θ]; field_simp [hδ_ne]; ring
          ext
          · dsimp [pt]; rw [hq1]; ring
          · dsimp [pt, r]; rw [hq2_eq, hθ_eq]; dsimp [δ]; push_cast; ring
        obtain ⟨T_e, hTe, ha_v, hb_v⟩ := hBdryMem i r
        have hMemPts : ∀ (j : Fin L) (m : Fin 8), vIdx (pt j m.val) ∈ cyc := by
          intro j m
          rw [hcyc_eq]
          refine List.mem_map.mpr ⟨pt j m.val, ?_, rfl⟩
          dsimp only [pts]
          exact List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
            List.mem_map.mpr ⟨m, List.mem_finRange m, rfl⟩⟩
        rcases hMemPairOfVertSeg T hT T_e hTe q hqT _ ha_v _ hb_v hq_seg with hq_eq1 | hq_eq2
        · rw [hq_eq1] at hq_wrap
          have hu_eq : u = vIdx (pt i r.val) := by
            apply hInj_pFund
            rw [← hq_wrap, (hvIdx_opt_and_pFund _ (hpt_fund i r)).2]
          rw [hu_eq]; exact hMemPts i r
        · by_cases hr7 : r.val < 7
          · let r' : Fin 8 := ⟨r.val + 1, by omega⟩
            have hpt_eq : pt i (r.val + 1) = pt i r'.val := rfl
            rw [hq_eq2.trans hpt_eq] at hq_wrap
            have hu_eq : u = vIdx (pt i r'.val) := by
              apply hInj_pFund
              rw [← hq_wrap, (hvIdx_opt_and_pFund _ (hpt_fund i r')).2]
            rw [hu_eq]; exact hMemPts i r'
          · have hr_val : r.val = 7 := by omega
            by_cases hiL : i.val + 1 < L
            · let i' : Fin L := ⟨i.val + 1, hiL⟩
              have hpt_eq : pt i (r.val + 1) = pt i' (0 : Fin 8).val := by
                rw [hr_val]
                have his : i.succ = i'.castSucc := Fin.ext rfl
                refine Prod.ext rfl ?_
                dsimp only [pt]
                rw [his]; norm_num
              rw [hq_eq2.trans hpt_eq] at hq_wrap
              have hu_eq : u = vIdx (pt i' (0 : Fin 8).val) := by
                apply hInj_pFund
                rw [← hq_wrap, (hvIdx_opt_and_pFund _ (hpt_fund i' 0)).2]
              rw [hu_eq]; exact hMemPts i' 0
            · have hi_val : i.val + 1 = L := by omega
              let i0 : Fin L := ⟨0, hL_pos⟩
              have hpt_eq : pt i (r.val + 1) = cut2eAddZ1 (pt i0 (0 : Fin 8).val) 1 := by
                rw [hr_val]
                have his : i.succ = Fin.last L := Fin.ext hi_val
                have hi0c : i0.castSucc = 0 := Fin.ext rfl
                refine Prod.ext rfl ?_
                dsimp only [pt, cut2eAddZ1]
                rw [his, hi0c, hz_per]; norm_num
              rw [hq_eq2.trans hpt_eq, (hWrapLaws _).2.2.2.2 1] at hq_wrap
              have hu_eq : u = vIdx (pt i0 (0 : Fin 8).val) := by
                apply hInj_pFund
                rw [← hq_wrap, (hvIdx_opt_and_pFund _ (hpt_fund i0 0)).2]
              rw [hu_eq]; exact hMemPts i0 0
      · exact hFstEq u
    have hEdgesEq : rawEdges.map (Prod.map vIdx vIdx) = cut2eCycleDirEdges cyc := by
      have hRawLen : rawEdges.length = 8 * L := by
        dsimp only [rawEdges]
        rw [hFlatLen 8 _ _ (fun _ _ => by simp), List.length_finRange]; ring
      refine List.ext_getElem (by simp [hRawLen, cut2eCycleDirEdges, hcyc_len]) (fun idx h1 h2 => ?_)
      have hidx8 : idx < 8 * L := by simpa [hRawLen] using h1
      have hidx_raw : idx < rawEdges.length := by rw [hRawLen]; exact hidx8
      have hidx_cyc : idx < cyc.length := by rw [hcyc_len]; exact hidx8
      rw [List.getElem_map, hCycleDirGet cyc idx h2 hidx_cyc]
      have hRawGet : rawEdges[idx]'hidx_raw =
          (pt ⟨idx / 8, by omega⟩ (idx % 8), pt ⟨idx / 8, by omega⟩ (idx % 8 + 1)) := by
        dsimp only [rawEdges]
        have hdiv : idx / 8 < (List.finRange L).length := by simp; omega
        have hmod : idx % 8 < ((List.finRange 8).map (fun r : Fin 8 =>
            (pt ((List.finRange L)[idx / 8]'hdiv) r.val,
             pt ((List.finRange L)[idx / 8]'hdiv) (r.val + 1)))).length := by simp; omega
        rw [hFlatGet 8 (by omega) _ _ (fun _ _ => by simp) idx hidx_raw hdiv hmod,
            List.getElem_map, hFinRangeEq _ (by omega), hFinRangeEq _ (Nat.mod_lt _ (by omega))]
      rw [hRawGet]
      have hCycGet : ∀ (m : ℕ) (hm : m < 8 * L) (hmc : m < cyc.length),
          cyc[m]'hmc = vIdx (pt ⟨m / 8, by omega⟩ (m % 8)) := by
        intro m hm hmc
        have hmp : m < pts.length := by rw [hpts_len]; exact hm
        have : cyc[m]'hmc = (pts.map vIdx)[m]'(by simp [hmp]) := by
          exact hGetCongr cyc (pts.map vIdx) hcyc_eq m m rfl hmc (by simp [hmp])
        rw [this, List.getElem_map, hpts_get m hmp]
      rw [hCycGet idx hidx8 hidx_cyc]
      dsimp only [Prod.map]
      congr 1
      by_cases hr7 : idx % 8 < 7
      · have hnext_lt : idx + 1 < 8 * L := by omega
        have hnext_cyc : idx + 1 < cyc.length := by rw [hcyc_len]; exact hnext_lt
        have hmod_eq : (idx + 1) % cyc.length = idx + 1 := by
          rw [hcyc_len]; exact Nat.mod_eq_of_lt hnext_lt
        have hget_next := hGetCongr cyc cyc rfl ((idx + 1) % cyc.length) (idx + 1) hmod_eq
          (Nat.mod_lt _ (Nat.zero_lt_of_lt hidx_cyc)) hnext_cyc
        rw [hget_next, hCycGet (idx + 1) hnext_lt hnext_cyc]
        have hd : (idx + 1) / 8 = idx / 8 := by omega
        have hm : (idx + 1) % 8 = idx % 8 + 1 := by omega
        congr 2
        · exact Fin.ext hd.symm
        · exact hm.symm
      · have hr_eq : idx % 8 = 7 := by omega
        by_cases hiL : idx / 8 + 1 < L
        · have hnext_lt : idx + 1 < 8 * L := by omega
          have hnext_cyc : idx + 1 < cyc.length := by rw [hcyc_len]; exact hnext_lt
          have hmod_eq : (idx + 1) % cyc.length = idx + 1 := by
            rw [hcyc_len]; exact Nat.mod_eq_of_lt hnext_lt
          have hget_next := hGetCongr cyc cyc rfl ((idx + 1) % cyc.length) (idx + 1) hmod_eq
            (Nat.mod_lt _ (Nat.zero_lt_of_lt hidx_cyc)) hnext_cyc
          rw [hget_next, hCycGet (idx + 1) hnext_lt hnext_cyc]
          have hd : (idx + 1) / 8 = idx / 8 + 1 := by omega
          have hm : (idx + 1) % 8 = 0 := by omega
          congr 1
          rw [hr_eq, hm]
          have his : (⟨idx / 8, by omega⟩ : Fin L).succ =
              (⟨(idx + 1) / 8, by omega⟩ : Fin L).castSucc := by ext; simp [hd]
          refine Prod.ext rfl ?_
          dsimp only [pt]
          rw [his]; norm_num
        · have hidx_end : idx + 1 = 8 * L := by omega
          have h0_cyc : 0 < cyc.length := by rw [hcyc_len]; omega
          have hmod_eq : (idx + 1) % cyc.length = 0 := by rw [hcyc_len, hidx_end, Nat.mod_self]
          have hget_next := hGetCongr cyc cyc rfl ((idx + 1) % cyc.length) 0 hmod_eq
            (Nat.mod_lt _ (Nat.zero_lt_of_lt hidx_cyc)) h0_cyc
          rw [hget_next, hCycGet 0 (by omega) h0_cyc]
          have hpt_add : pt ⟨idx / 8, by omega⟩ (idx % 8 + 1) =
              cut2eAddZ1 (pt ⟨0 / 8, by omega⟩ (0 % 8)) 1 := by
            rw [hr_eq]
            have his : (⟨idx / 8, by omega⟩ : Fin L).succ = Fin.last L := by ext; simp; omega
            have hi0 : (⟨0 / 8, by omega⟩ : Fin L).castSucc = 0 := by ext; simp
            refine Prod.ext rfl ?_
            dsimp only [pt, cut2eAddZ1]
            rw [his, hi0, hz_per]; norm_num
          rw [hpt_add, hvIdx_shift]
    have hcyc_ge3 : 3 ≤ cyc.length := by rw [hcyc_len]; omega
    exact ⟨hcyc_ge3, hNodup, hFstEq, hExForm, hIff, hEdgesEq⟩

  have hWestMem : ∀ s : Fin L_m, ∀ r : Fin 8, ∃ T ∈ mTris,
      cut2eqq8WestPt z_m_sd s r.val ∈ tri2Verts T ∧
      cut2eqq8WestPt z_m_sd s (r.val + 1) ∈ tri2Verts T := by
    intro s r
    let t : Fin L_m := ⟨L_m - 1 - s.val, by omega⟩
    let rp : Fin 8 := ⟨7 - r.val, by omega⟩
    have hs_eq : (⟨L_m - 1 - t.val, by omega⟩ : Fin L_m) = s := by ext; dsimp [t]; omega
    have hrp1 : 8 - rp.val = r.val + 1 := by dsimp [rp]; omega
    have hrp0 : 7 - rp.val = r.val := by dsimp [rp]; omega
    have hmem : (cut2eqq8WestPt z_m_sd s (r.val + 1), cut2eqq8WestPt z_m_sd s r.val) ∈
        cut2eqq8WestEdges z_m_sd := by
      dsimp only [cut2eqq8WestEdges]
      refine List.mem_flatMap.mpr ⟨t, List.mem_finRange t, List.mem_map.mpr ⟨rp, List.mem_finRange rp, ?_⟩⟩
      rw [hs_eq, hrp1, hrp0]
    obtain ⟨T, hT, h1, h2⟩ := hQ8Mem _ (List.mem_append_right _ hmem)
    exact ⟨T, hT, h2, h1⟩

  have hEastMem : ∀ j : Fin L_p, ∀ r : Fin 8, ∃ T ∈ mTris,
      cut2eqq8EastPt zp_sh j r.val ∈ tri2Verts T ∧
      cut2eqq8EastPt zp_sh j (r.val + 1) ∈ tri2Verts T := by
    intro j r
    have hmem : (cut2eqq8EastPt zp_sh j r.val, cut2eqq8EastPt zp_sh j (r.val + 1)) ∈
        cut2eqq8EastEdges zp_sh := by
      dsimp only [cut2eqq8EastEdges]
      exact List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
        List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩⟩
    exact hQ8Mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hmem)))

  obtain ⟨hQ8_1, hQ8_3, hWestFst, hQ8_6, hQ8_8, hUpWestMap⟩ :=
    hBdrySide L_m z_m_sd (-(1 / 8 : ℝ)) hLm3 hzm_per hzm_mono hSeamL hWestMem
  obtain ⟨hQ8_2, hQ8_4, hEastFst, hQ8_7, hQ8_9, hEastMap⟩ :=
    hBdrySide L_p zp_sh (1 / 8 : ℝ) hLp3 hzp_per hzp_mono hSeamR hEastMem

  have hQ8_5 : ∀ u ∈ cut2eqCyc2m z_m_sd mTris, u ∉ cut2eqCyc2p zp_sh mTris := by
    intro u hm hp
    have h1 := hWestFst u hm
    have h2 := hEastFst u hp
    linarith

  let f : (ℝ × ℝ) × (ℝ × ℝ) → Fin (cut2eqNumVerts mTris) × Fin (cut2eqNumVerts mTris) :=
    Prod.map vIdx vIdx
  have hTris2_map : cut2eqTris2 mTris = mTris.map (fun T => (vIdx T.1, vIdx T.2.1, vIdx T.2.2)) := by
    refine List.ext_getElem (by simp [cut2eqTris2]) (fun k hk1 hk2 => ?_)
    simp only [cut2eqTris2, List.getElem_map, List.getElem_attach]
    let T := mTris[k]'(by simpa using hk2)
    have h1 := hVertMemFund T (List.getElem_mem _) T.1 (by simp [tri2Verts])
    have h2 := hVertMemFund T (List.getElem_mem _) T.2.1 (by simp [tri2Verts])
    have h3 := hVertMemFund T (List.getElem_mem _) T.2.2 (by simp [tri2Verts])
    have e1 := hvIdx_eq T.1 h1
    have e2 := hvIdx_eq T.2.1 h2
    have e3 := hvIdx_eq T.2.2 h3
    dsimp only [T] at e1 e2 e3
    rw [e1, e2, e3]
    rfl
  have hCombEdgesMap : combDirEdges (cut2eqTris2 mTris) = (triDirEdges mTris).map f := by
    rw [hTris2_map]
    unfold combDirEdges triDirEdges
    rw [List.flatMap_map, List.map_flatMap]
    rfl

  let upWest : List ((ℝ × ℝ) × (ℝ × ℝ)) :=
    (List.finRange L_m).flatMap (fun s : Fin L_m =>
      (List.finRange 8).map (fun r : Fin 8 =>
        (cut2eqq8WestPt z_m_sd s r.val, cut2eqq8WestPt z_m_sd s (r.val + 1))))
  have hWestRev : cut2eqq8WestEdges z_m_sd = (upWest.map Prod.swap).reverse := by
    have hWLen : (cut2eqq8WestEdges z_m_sd).length = 8 * L_m := by
      dsimp only [cut2eqq8WestEdges]
      rw [hFlatLen 8 _ _ (fun _ _ => by simp), List.length_finRange]; ring
    have hUpLen : upWest.length = 8 * L_m := by
      dsimp only [upWest]
      rw [hFlatLen 8 _ _ (fun _ _ => by simp), List.length_finRange]; ring
    refine List.ext_getElem (by simp [hWLen, hUpLen]) (fun q hq1 hq2 => ?_)
    have hq8 : q < 8 * L_m := by rwa [hWLen] at hq1
    dsimp only [cut2eqq8WestEdges]
    have hdiv1 : q / 8 < (List.finRange L_m).length := by simp; omega
    have hmod1 : q % 8 < ((List.finRange 8).map (fun rp : Fin 8 =>
        let s : Fin L_m := ⟨L_m - 1 - ((List.finRange L_m)[q / 8]'hdiv1).val, by omega⟩
        (cut2eqq8WestPt z_m_sd s (8 - rp.val), cut2eqq8WestPt z_m_sd s (7 - rp.val)))).length := by
      simp; omega
    rw [hFlatGet 8 (by omega) _ _ (fun _ _ => by simp) q hq1 hdiv1 hmod1,
        List.getElem_map, hFinRangeEq _ (by omega), hFinRangeEq _ (Nat.mod_lt _ (by omega))]
    rw [List.getElem_reverse, List.getElem_map]
    let idx : ℕ := upWest.length - 1 - q
    have hidx_eq : idx = 8 * L_m - 1 - q := by dsimp [idx]; rw [hUpLen]
    have hidx_lt : idx < upWest.length := by rw [hUpLen, hidx_eq]; omega
    have hdiv2 : idx / 8 < (List.finRange L_m).length := by rw [List.length_finRange, hidx_eq]; omega
    have hmod2 : idx % 8 < ((List.finRange 8).map (fun r : Fin 8 =>
        (cut2eqq8WestPt z_m_sd ((List.finRange L_m)[idx / 8]'hdiv2) r.val,
         cut2eqq8WestPt z_m_sd ((List.finRange L_m)[idx / 8]'hdiv2) (r.val + 1)))).length := by
      simp; omega
    have hUpGet : upWest[idx]'hidx_lt =
        (cut2eqq8WestPt z_m_sd ⟨idx / 8, by omega⟩ (idx % 8),
         cut2eqq8WestPt z_m_sd ⟨idx / 8, by omega⟩ (idx % 8 + 1)) := by
      dsimp only [upWest]
      rw [hFlatGet 8 (by omega) _ _ (fun _ _ => by simp) idx hidx_lt hdiv2 hmod2,
          List.getElem_map, hFinRangeEq _ (by rw [hidx_eq]; omega),
          hFinRangeEq _ (Nat.mod_lt _ (by omega))]
    have hUpEq := hGetCongr upWest upWest rfl ((upWest.map Prod.swap).length - 1 - q) idx
      (by simp [idx]) (by simp [hUpLen]; omega) hidx_lt
    rw [hUpEq, hUpGet]
    dsimp only [Prod.swap]
    have hs_idx : L_m - 1 - q / 8 = idx / 8 := by rw [hidx_eq]; omega
    have hr1 : 8 - q % 8 = idx % 8 + 1 := by rw [hidx_eq]; omega
    have hr0 : 7 - q % 8 = idx % 8 := by rw [hidx_eq]; omega
    have hs_fin : (⟨L_m - 1 - q / 8, by omega⟩ : Fin L_m) = ⟨idx / 8, by omega⟩ := Fin.ext hs_idx
    rw [hs_fin, hr1, hr0]

  have hSwapMap : ∀ l : List ((ℝ × ℝ) × (ℝ × ℝ)),
      (l.map Prod.swap).map f = (l.map f).map Prod.swap := by
    intro l; rw [List.map_map, List.map_map]; rfl

  have hWestMap : (cut2eqq8WestEdges z_m_sd).map f =
      ((cut2eCycleDirEdges (cut2eqCyc2m z_m_sd mTris)).map Prod.swap).reverse := by
    rw [hWestRev, List.map_reverse, hSwapMap]
    congr 2

  let south_v := (cut2eqq8SouthEdges M zm0 zp0_sh).map f
  have hNorthMap : (cut2eqq8NorthEdges M zm0 zp0_sh).map f =
      (south_v.map Prod.swap).reverse := by
    refine List.ext_getElem (by simp [cut2eqq8NorthEdges, south_v, cut2eqq8SouthEdges])
      (fun q hq1 hq2 => ?_)
    have hq8 : q < 8 * M := by simpa [cut2eqq8NorthEdges] using hq1
    rw [List.getElem_map, List.getElem_reverse, List.getElem_map]
    simp only [cut2eqq8NorthEdges, south_v, cut2eqq8SouthEdges, List.length_map, List.length_range,
      List.getElem_map, List.getElem_range]
    have h1 : 8 * M - q = (8 * M - 1 - q) + 1 := by omega
    rw [h1]
    dsimp only [f, Prod.map, Prod.swap, cut2eqq8NorthPt]
    rw [hvIdx_shift, hvIdx_shift]

  have hQ8_10 : ∃ H : List (Fin (cut2eqNumVerts mTris) × Fin (cut2eqNumVerts mTris)),
      (combDirEdges (cut2eqTris2 mTris)).Perm
        ((cut2eCycleDirEdges (cut2eqCyc2p zp_sh mTris) ++
            (cut2eCycleDirEdges (cut2eqCyc2m z_m_sd mTris)).map Prod.swap) ++
          H ++ H.map Prod.swap) := by
    let P := cut2eCycleDirEdges (cut2eqCyc2p zp_sh mTris)
    let W := (cut2eCycleDirEdges (cut2eqCyc2m z_m_sd mTris)).map Prod.swap
    let S := south_v
    let N := south_v.map Prod.swap
    let I := intEdges.map f
    let I' := I.map Prod.swap
    refine ⟨S ++ I, ?_⟩
    have hHswap : (S ++ I).map Prod.swap = N ++ I' := List.map_append
    rw [hHswap, hCombEdgesMap]
    have h1 : ((triDirEdges mTris).map f).Perm
        (((((cut2eqq8SouthEdges M zm0 zp0_sh).map f ++ (cut2eqq8EastEdges zp_sh).map f) ++
            (cut2eqq8NorthEdges M zm0 zp0_sh).map f) ++
          (cut2eqq8WestEdges z_m_sd).map f) ++ I ++ (intEdges.map Prod.swap).map f) := by
      simpa [List.map_append] using hPermQ8.map f
    have hEastEqP : (cut2eqq8EastEdges zp_sh).map f = P := hEastMap
    rw [hEastEqP, hNorthMap, hWestMap, hSwapMap intEdges] at h1
    have h2 : (((((S ++ P) ++ N.reverse) ++ W.reverse) ++ I) ++ I').Perm
        (((((S ++ P) ++ N) ++ W) ++ I) ++ I') :=
      ((((List.Perm.refl (S ++ P)).append (List.reverse_perm N)).append
        (List.reverse_perm W)).append_right I).append_right I'
    have h3 : ((((S ++ P) ++ N) ++ W) ++ I).Perm (((P ++ W) ++ (S ++ I)) ++ N) := by
      have hp1 : ((((S ++ P) ++ N) ++ W) ++ I).Perm ((((P ++ S) ++ N) ++ W) ++ I) :=
        (((List.perm_append_comm (l₁ := S) (l₂ := P)).append_right N).append_right W).append_right I
      have hp2 : ((((P ++ S) ++ N) ++ W) ++ I) = (P ++ ((S ++ N) ++ W)) ++ I := by
        simp [List.append_assoc]
      have hp3 : ((P ++ ((S ++ N) ++ W)) ++ I).Perm ((P ++ (W ++ (S ++ N))) ++ I) :=
        (List.Perm.append_left P (List.perm_append_comm (l₁ := S ++ N) (l₂ := W))).append_right I
      have hp4 : ((P ++ (W ++ (S ++ N))) ++ I) = ((P ++ W) ++ S) ++ (N ++ I) := by
        simp [List.append_assoc]
      have hp5 : (((P ++ W) ++ S) ++ (N ++ I)).Perm (((P ++ W) ++ S) ++ (I ++ N)) :=
        List.Perm.append_left _ (List.perm_append_comm (l₁ := N) (l₂ := I))
      have hp6 : (((P ++ W) ++ S) ++ (I ++ N)) = ((P ++ W) ++ (S ++ I)) ++ N := by
        simp [List.append_assoc]
      rw [hp2] at hp1
      rw [hp4] at hp3
      rw [hp6] at hp5
      exact hp1.trans (hp3.trans hp5)
    have h4 : (((((S ++ P) ++ N) ++ W) ++ I) ++ I').Perm
        (((P ++ W) ++ (S ++ I)) ++ (N ++ I')) := by
      simpa [List.append_assoc] using h3.append_right I'
    exact h1.trans (h2.trans h4)

  
  let shMap : ℤ → ℝ × ℝ → ℝ × ℝ := fun n p => cut2eAddZ1 p n
  have hShInj : ∀ n : ℤ, Function.Injective (shMap n) := by
    intro n p q hEq
    have h1 := congrArg Prod.fst hEq
    have h2 := congrArg Prod.snd hEq
    dsimp [shMap, cut2eAddZ1] at h1 h2
    ext
    · exact h1
    · linarith
  have hShAdd : ∀ (p : ℝ × ℝ) (d n : ℤ), shMap n (shMap d p) = shMap (d + n) p := by
    intro p d n; refine Prod.ext rfl ?_; dsimp [shMap, cut2eAddZ1]; push_cast; ring
  have hShTriAdd : ∀ (U : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (d n : ℤ),
      cut2eqShiftTri (cut2eqShiftTri U d) n = cut2eqShiftTri U (d + n) := by
    intro U d n; ext <;> dsimp [cut2eqShiftTri, cut2eAddZ1] <;> push_cast <;> ring
  have hShTriZero : ∀ U : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ), cut2eqShiftTri U 0 = U := by
    intro U; ext <;> simp [cut2eqShiftTri, cut2eAddZ1]
  have hShVerts : ∀ (U : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (n : ℤ),
      tri2Verts (cut2eqShiftTri U n) = shMap n '' tri2Verts U := by
    intro U n
    ext x
    simp only [tri2Verts, cut2eqShiftTri, shMap, Set.mem_image, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨U.1, Or.inl rfl, rfl⟩
      · exact ⟨U.2.1, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨U.2.2, Or.inr (Or.inr rfl), rfl⟩
    · rintro ⟨y, rfl | rfl | rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  have hShConv : ∀ (S : Set (ℝ × ℝ)) (n : ℤ),
      shMap n '' convexHull ℝ S = convexHull ℝ (shMap n '' S) := by
    intro S n
    let τ_aff : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) :=
      AffineMap.id ℝ (ℝ × ℝ) + AffineMap.const ℝ (ℝ × ℝ) (0, (n : ℝ))
    have hEq : (τ_aff : ℝ × ℝ → ℝ × ℝ) = shMap n := by
      funext p; ext <;> simp [τ_aff, shMap, cut2eAddZ1]
    rw [← hEq, AffineMap.image_convexHull]
  have hShHull : ∀ (U : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (n : ℤ),
      triHull2D (cut2eqShiftTri U n) = shMap n '' triHull2D U := by
    intro U n
    change convexHull ℝ (tri2Verts (cut2eqShiftTri U n)) = shMap n '' convexHull ℝ (tri2Verts U)
    rw [hShVerts U n, hShConv]
  have hShInt : ∀ (U : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (n : ℤ),
      interior (triHull2D (cut2eqShiftTri U n)) = shMap n '' interior (triHull2D U) := by
    intro U n
    let h_hom : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := Homeomorph.addRight ((0 : ℝ), (n : ℝ))
    have hEq : (h_hom : ℝ × ℝ → ℝ × ℝ) = shMap n := by
      funext p; ext <;> simp [h_hom, shMap, cut2eAddZ1]
    rw [hShHull U n, ← hEq, h_hom.image_interior]

  let φ : ℝ × ℝ → ℝ := fun p => p.2 - cut2eaSeamLine zm0 zp0_sh p.1
  have hPhiShift : ∀ (p : ℝ × ℝ) (n : ℤ), φ (shMap n p) = φ p + (n : ℝ) := by
    intro p n; dsimp [φ, shMap, cut2eAddZ1]; ring
  have hPhiComb2 : ∀ (x y : ℝ × ℝ) (a b : ℝ), a + b = 1 →
      φ (a • x + b • y) = a * φ x + b * φ y := by
    intro x y a b hab
    have hb : b = 1 - a := by linarith
    rw [hb]; dsimp [φ, cut2eaSeamLine]; ring
  have hPhiComb3 : ∀ (v₀ v₁ v₂ : ℝ × ℝ) (a b c : ℝ), a + b + c = 1 →
      φ (a • v₀ + b • v₁ + c • v₂) = a * φ v₀ + b * φ v₁ + c * φ v₂ := by
    intro v₀ v₁ v₂ a b c habc
    have hc : c = 1 - a - b := by linarith
    rw [hc]; dsimp [φ, cut2eaSeamLine]; ring
  have hFundConv : Convex ℝ (cut2eaFundSet zm0 zp0_sh) := by
    intro x hx y hy a b ha hb hab
    rcases hx with ⟨hx1, hx2, hx3, hx4⟩
    rcases hy with ⟨hy1, hy2, hy3, hy4⟩
    have hpx0 : 0 ≤ φ x := by dsimp [φ]; linarith
    have hpx1 : φ x ≤ 1 := by dsimp [φ]; linarith
    have hpy0 : 0 ≤ φ y := by dsimp [φ]; linarith
    have hpy1 : φ y ≤ 1 := by dsimp [φ]; linarith
    have h1lo : -(1 / 8 : ℝ) ≤ (a • x + b • y).1 := by
      change -(1 / 8 : ℝ) ≤ a * x.1 + b * y.1; nlinarith
    have h1hi : (a • x + b • y).1 ≤ 1 / 8 := by
      change a * x.1 + b * y.1 ≤ 1 / 8; nlinarith
    have hp_lo : 0 ≤ φ (a • x + b • y) := by rw [hPhiComb2 x y a b hab]; nlinarith
    have hp_hi : φ (a • x + b • y) ≤ 1 := by rw [hPhiComb2 x y a b hab]; nlinarith
    have h_def : φ (a • x + b • y) = (a • x + b • y).2 - cut2eaSeamLine zm0 zp0_sh (a • x + b • y).1 := rfl
    exact ⟨h1lo, h1hi, by linarith, by linarith⟩
  have hHullSubFund : ∀ T ∈ mTris, triHull2D T ⊆ cut2eaFundSet zm0 zp0_sh := by
    intro T hT
    refine convexHull_min ?_ hFundConv
    intro q hq
    rcases (by simpa [tri2Verts] using hq : q = T.1 ∨ q = T.2.1 ∨ q = T.2.2) with
      rfl | rfl | rfl
    · exact (hTriProps T hT).1
    · exact (hTriProps T hT).2.1
    · exact (hTriProps T hT).2.2.1
  have hIntPhi : ∀ T ∈ mTris, ∀ p ∈ interior (triHull2D T), 0 < φ p ∧ φ p < 1 := by
    intro T hT p hp
    have hpF : p ∈ interior (cut2eaFundSet zm0 zp0_sh) :=
      interior_mono (hHullSubFund T hT) hp
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hpF
    have hlo_mem : (p.1, p.2 - ε / 2) ∈ cut2eaFundSet zm0 zp0_sh := by
      apply interior_subset; apply hball
      rw [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq]
      have habs : |p.2 - ε / 2 - p.2| = ε / 2 := by
        rw [show p.2 - ε / 2 - p.2 = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]
      rw [habs, max_eq_right (by linarith)]; linarith
    have hhi_mem : (p.1, p.2 + ε / 2) ∈ cut2eaFundSet zm0 zp0_sh := by
      apply interior_subset; apply hball
      rw [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq]
      have habs : |p.2 + ε / 2 - p.2| = ε / 2 := by
        rw [show p.2 + ε / 2 - p.2 = ε / 2 by ring, abs_of_pos (by linarith)]
      rw [habs, max_eq_right (by linarith)]; linarith
    exact ⟨by dsimp [φ]; linarith [hlo_mem.2.2.1], by dsimp [φ]; linarith [hhi_mem.2.2.2]⟩

  have hBary3 : ∀ (U : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (p : ℝ × ℝ), p ∈ triHull2D U →
      ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
        a • U.1 + b • U.2.1 + c • U.2.2 = p := by
    intro U p hp
    let B : Set (ℝ × ℝ) := {x | ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
      a • U.1 + b • U.2.1 + c • U.2.2 = x}
    have hSub : tri2Verts U ⊆ B := by
      intro x hx
      rcases (by simpa [tri2Verts] using hx : x = U.1 ∨ x = U.2.1 ∨ x = U.2.2) with
        rfl | rfl | rfl
      · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    have hConv : Convex ℝ B := by
      intro x hx y hy s t hs ht hst
      rcases hx with ⟨a₁, b₁, c₁, ha₁, hb₁, hc₁, hsum₁, rfl⟩
      rcases hy with ⟨a₂, b₂, c₂, ha₂, hb₂, hc₂, hsum₂, rfl⟩
      refine ⟨s * a₁ + t * a₂, s * b₁ + t * b₂, s * c₁ + t * c₂,
        by positivity, by positivity, by positivity, by nlinarith, ?_⟩
      ext <;> simp <;> ring
    exact convexHull_min hSub hConv hp

  have hSeamFaceSeg : ∀ T ∈ mTris, ∀ (σ c_val : ℝ), σ ≠ 0 →
      (∀ v ∈ tri2Verts T, 0 ≤ σ * (φ v - c_val)) →
      ∀ p ∈ triHull2D T, φ p = c_val →
      ∃ u ∈ tri2Verts T, ∃ v ∈ tri2Verts T,
        φ u = c_val ∧ φ v = c_val ∧ p ∈ segment ℝ u v := by
    intro T hT σ c_val hσ hside p hp hφp
    have hdet : 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) := (hTriProps T hT).2.2.2.2.2.2.2.2.2
    obtain ⟨a, b, c, ha, hb, hc, habc, hcomb⟩ := hBary3 T p hp
    have hd0 : 0 ≤ σ * (φ T.1 - c_val) := hside T.1 (by simp [tri2Verts])
    have hd1 : 0 ≤ σ * (φ T.2.1 - c_val) := hside T.2.1 (by simp [tri2Verts])
    have hd2 : 0 ≤ σ * (φ T.2.2 - c_val) := hside T.2.2 (by simp [tri2Verts])
    have had0 : 0 ≤ a * (σ * (φ T.1 - c_val)) := mul_nonneg ha hd0
    have hbd1 : 0 ≤ b * (σ * (φ T.2.1 - c_val)) := mul_nonneg hb hd1
    have hcd2 : 0 ≤ c * (σ * (φ T.2.2 - c_val)) := mul_nonneg hc hd2
    have hsum0 : a * (σ * (φ T.1 - c_val)) + b * (σ * (φ T.2.1 - c_val)) +
        c * (σ * (φ T.2.2 - c_val)) = 0 := by
      have hp_comb := hPhiComb3 T.1 T.2.1 T.2.2 a b c habc
      rw [hcomb, hφp] at hp_comb
      calc a * (σ * (φ T.1 - c_val)) + b * (σ * (φ T.2.1 - c_val)) +
            c * (σ * (φ T.2.2 - c_val))
          = σ * ((a * φ T.1 + b * φ T.2.1 + c * φ T.2.2) - (a + b + c) * c_val) := by ring
        _ = σ * (c_val - 1 * c_val) := by rw [← hp_comb, habc]
        _ = 0 := by ring
    have heq0 : ∀ {w : ℝ}, 0 < w → ∀ {v : ℝ × ℝ}, w * (σ * (φ v - c_val)) = 0 → φ v = c_val := by
      intro w hw v hmul
      rcases mul_eq_zero.mp hmul with hw0 | h2
      · linarith
      · rcases mul_eq_zero.mp h2 with hσ0 | hsub
        · exact absurd hσ0 hσ
        · linarith
    rcases eq_or_lt_of_le ha with rfl | ha_pos <;>
      rcases eq_or_lt_of_le hb with rfl | hb_pos <;>
      rcases eq_or_lt_of_le hc with rfl | hc_pos
    · linarith
    · have hc1 : c = 1 := by linarith
      have hp2 : φ T.2.2 = c_val := heq0 hc_pos (by linarith)
      have hpeq : p = T.2.2 := by rw [← hcomb, hc1]; simp
      rw [hpeq]
      exact ⟨T.2.2, by simp [tri2Verts], T.2.2, by simp [tri2Verts], hp2, hp2, left_mem_segment ℝ _ _⟩
    · have hb1 : b = 1 := by linarith
      have hp1 : φ T.2.1 = c_val := heq0 hb_pos (by linarith)
      have hpeq : p = T.2.1 := by rw [← hcomb, hb1]; simp
      rw [hpeq]
      exact ⟨T.2.1, by simp [tri2Verts], T.2.1, by simp [tri2Verts], hp1, hp1, left_mem_segment ℝ _ _⟩
    · have hp1 : φ T.2.1 = c_val := heq0 hb_pos (by linarith)
      have hp2 : φ T.2.2 = c_val := heq0 hc_pos (by linarith)
      refine ⟨T.2.1, by simp [tri2Verts], T.2.2, by simp [tri2Verts], hp1, hp2, ?_⟩
      exact ⟨b, c, le_of_lt hb_pos, le_of_lt hc_pos, by linarith, by rw [← hcomb]; simp⟩
    · have ha1 : a = 1 := by linarith
      have hp0 : φ T.1 = c_val := heq0 ha_pos (by linarith)
      have hpeq : p = T.1 := by rw [← hcomb, ha1]; simp
      rw [hpeq]
      exact ⟨T.1, by simp [tri2Verts], T.1, by simp [tri2Verts], hp0, hp0, left_mem_segment ℝ _ _⟩
    · have hp0 : φ T.1 = c_val := heq0 ha_pos (by linarith)
      have hp2 : φ T.2.2 = c_val := heq0 hc_pos (by linarith)
      refine ⟨T.1, by simp [tri2Verts], T.2.2, by simp [tri2Verts], hp0, hp2, ?_⟩
      exact ⟨a, c, le_of_lt ha_pos, le_of_lt hc_pos, by linarith, by rw [← hcomb]; simp⟩
    · have hp0 : φ T.1 = c_val := heq0 ha_pos (by linarith)
      have hp1 : φ T.2.1 = c_val := heq0 hb_pos (by linarith)
      refine ⟨T.1, by simp [tri2Verts], T.2.1, by simp [tri2Verts], hp0, hp1, ?_⟩
      exact ⟨a, b, le_of_lt ha_pos, le_of_lt hb_pos, by linarith, by rw [← hcomb]; simp⟩
    · exfalso
      have hp0 : φ T.1 = c_val := heq0 ha_pos (by linarith)
      have hp1 : φ T.2.1 = c_val := heq0 hb_pos (by linarith)
      have hp2 : φ T.2.2 = c_val := heq0 hc_pos (by linarith)
      have hy0 : T.1.2 = cut2eaSeamLine zm0 zp0_sh T.1.1 + c_val := by dsimp [φ] at hp0; linarith
      have hy1 : T.2.1.2 = cut2eaSeamLine zm0 zp0_sh T.2.1.1 + c_val := by dsimp [φ] at hp1; linarith
      have hy2 : T.2.2.2 = cut2eaSeamLine zm0 zp0_sh T.2.2.1 + c_val := by dsimp [φ] at hp2; linarith
      have hdet0 : det2D (T.2.1 - T.1) (T.2.2 - T.1) = 0 := by
        unfold det2D
        simp only [Prod.fst_sub, Prod.snd_sub, hy0, hy1, hy2, cut2eaSeamLine]
        ring
      linarith

  have hSouthMem : ∀ e ∈ cut2eqq8SouthEdges M zm0 zp0_sh,
      ∃ T ∈ mTris, e.1 ∈ tri2Verts T ∧ e.2 ∈ tri2Verts T :=
    fun e he => hQ8Mem e (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ he)))
  have hNorthMem : ∀ e ∈ cut2eqq8NorthEdges M zm0 zp0_sh,
      ∃ T ∈ mTris, e.1 ∈ tri2Verts T ∧ e.2 ∈ tri2Verts T :=
    fun e he => hQ8Mem e (List.mem_append_left _ (List.mem_append_right _ he))

  let K_M : ℕ := 8 * M
  have hKM_pos : 0 < K_M := by dsimp [K_M]; omega
  let xGrid : ℕ → ℝ := fun k => -(1 / 8 : ℝ) + (k : ℝ) / (32 * (M : ℝ))
  have hxGrid_le_iff : ∀ k₁ k₂ : ℕ, xGrid k₁ ≤ xGrid k₂ ↔ k₁ ≤ k₂ := by
    intro k₁ k₂
    dsimp [xGrid]
    constructor
    · intro h
      have hdiv : (k₁ : ℝ) / (32 * (M : ℝ)) ≤ (k₂ : ℝ) / (32 * (M : ℝ)) := by linarith
      have hkr : (k₁ : ℝ) ≤ (k₂ : ℝ) := (div_le_div_iff_of_pos_right hM_rpos).mp hdiv
      exact_mod_cast hkr
    · intro h
      have hkr : (k₁ : ℝ) ≤ (k₂ : ℝ) := Nat.cast_le.mpr h
      have hdiv : (k₁ : ℝ) / (32 * (M : ℝ)) ≤ (k₂ : ℝ) / (32 * (M : ℝ)) :=
        div_le_div_of_nonneg_right hkr (le_of_lt hM_rpos)
      linarith

  have hNorthGridVert : ∀ T ∈ mTris, ∀ v ∈ tri2Verts T, φ v = 1 →
      ∃ r : ℕ, r ≤ K_M ∧ v = cut2eqq8NorthPt M zm0 zp0_sh r := by
    intro T hT v hv hφv
    have hv_fund : v ∈ cut2eaFundSet zm0 zp0_sh := hHullSubFund T hT (subset_convexHull ℝ _ hv)
    let θ : ℝ := (v.1 + 1 / 8) * (32 * (M : ℝ))
    have hθ0 : 0 ≤ θ := mul_nonneg (by linarith [hv_fund.1]) (le_of_lt hM_rpos)
    have hθK : θ ≤ (K_M : ℝ) := by
      dsimp [θ, K_M]; push_cast
      calc (v.1 + 1 / 8) * (32 * (M : ℝ))
          ≤ (1 / 8 + 1 / 8) * (32 * (M : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith [hv_fund.2.1]) (le_of_lt hM_rpos)
        _ = 8 * (M : ℝ) := by ring
    obtain ⟨k, hk_lt, α, hα0, hα1, hθ_eq⟩ := hSubsegIcc K_M hKM_pos θ hθ0 hθK
    have hv_seg : v ∈ segment ℝ (cut2eqq8NorthPt M zm0 zp0_sh (k + 1))
        (cut2eqq8NorthPt M zm0 zp0_sh k) := by
      rw [segment_symm]
      refine ⟨1 - α, α, by linarith, hα0, by ring, ?_⟩
      have hv1 : v.1 = -(1 / 8 : ℝ) + θ / (32 * (M : ℝ)) := by
        dsimp [θ]; field_simp; ring
      have hv2 : v.2 = cut2eaSeamLine zm0 zp0_sh v.1 + 1 := by dsimp [φ] at hφv; linarith
      ext
      · dsimp [cut2eqq8NorthPt, cut2eqq8SouthPt, cut2eAddZ1]
        rw [hv1, hθ_eq]; push_cast; field_simp; ring
      · dsimp [cut2eqq8NorthPt, cut2eqq8SouthPt, cut2eAddZ1]
        rw [hv2, hv1, hθ_eq]; dsimp [cut2eaSeamLine]; push_cast; field_simp; ring
    let q : ℕ := K_M - 1 - k
    have hmem_edge : (cut2eqq8NorthPt M zm0 zp0_sh (k + 1), cut2eqq8NorthPt M zm0 zp0_sh k) ∈
        cut2eqq8NorthEdges M zm0 zp0_sh := by
      dsimp only [cut2eqq8NorthEdges]
      refine List.mem_map.mpr ⟨q, List.mem_range.mpr (by dsimp [q, K_M] at *; omega), ?_⟩
      have h1 : 8 * M - q = k + 1 := by dsimp [q, K_M] at *; omega
      have h2 : 8 * M - 1 - q = k := by dsimp [q, K_M] at *; omega
      rw [h1, h2]
    obtain ⟨T_e, hTe, ha_v, hb_v⟩ := hNorthMem _ hmem_edge
    rcases hMemPairOfVertSeg T hT T_e hTe v hv _ ha_v _ hb_v hv_seg with rfl | rfl
    · exact ⟨k + 1, by omega, rfl⟩
    · exact ⟨k, by omega, rfl⟩

  have hSouthGridVert : ∀ T ∈ mTris, ∀ v ∈ tri2Verts T, φ v = 0 →
      ∃ s : ℕ, s ≤ K_M ∧ v = cut2eqq8SouthPt M zm0 zp0_sh s := by
    intro T hT v hv hφv
    have hv_fund : v ∈ cut2eaFundSet zm0 zp0_sh := hHullSubFund T hT (subset_convexHull ℝ _ hv)
    let θ : ℝ := (v.1 + 1 / 8) * (32 * (M : ℝ))
    have hθ0 : 0 ≤ θ := mul_nonneg (by linarith [hv_fund.1]) (le_of_lt hM_rpos)
    have hθK : θ ≤ (K_M : ℝ) := by
      dsimp [θ, K_M]; push_cast
      calc (v.1 + 1 / 8) * (32 * (M : ℝ))
          ≤ (1 / 8 + 1 / 8) * (32 * (M : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith [hv_fund.2.1]) (le_of_lt hM_rpos)
        _ = 8 * (M : ℝ) := by ring
    obtain ⟨k, hk_lt, α, hα0, hα1, hθ_eq⟩ := hSubsegIcc K_M hKM_pos θ hθ0 hθK
    have hv_seg : v ∈ segment ℝ (cut2eqq8SouthPt M zm0 zp0_sh k)
        (cut2eqq8SouthPt M zm0 zp0_sh (k + 1)) := by
      refine ⟨1 - α, α, by linarith, hα0, by ring, ?_⟩
      have hv1 : v.1 = -(1 / 8 : ℝ) + θ / (32 * (M : ℝ)) := by
        dsimp [θ]; field_simp; ring
      have hv2 : v.2 = cut2eaSeamLine zm0 zp0_sh v.1 := by dsimp [φ] at hφv; linarith
      ext
      · dsimp [cut2eqq8SouthPt]
        rw [hv1, hθ_eq]; push_cast; field_simp; ring
      · dsimp [cut2eqq8SouthPt]
        rw [hv2, hv1, hθ_eq]; dsimp [cut2eaSeamLine]; push_cast; field_simp; ring
    have hmem_edge : (cut2eqq8SouthPt M zm0 zp0_sh k, cut2eqq8SouthPt M zm0 zp0_sh (k + 1)) ∈
        cut2eqq8SouthEdges M zm0 zp0_sh := by
      dsimp only [cut2eqq8SouthEdges]
      exact List.mem_map.mpr ⟨k, List.mem_range.mpr (by dsimp [K_M] at hk_lt; exact hk_lt), rfl⟩
    obtain ⟨T_e, hTe, ha_v, hb_v⟩ := hSouthMem _ hmem_edge
    rcases hMemPairOfVertSeg T hT T_e hTe v hv _ ha_v _ hb_v hv_seg with rfl | rfl
    · exact ⟨k, by omega, rfl⟩
    · exact ⟨k + 1, by omega, rfl⟩

  have hNorthConsec : ∀ T ∈ mTris, ∀ r₁ r₂ : ℕ, r₁ ≤ r₂ → r₂ ≤ K_M →
      cut2eqq8NorthPt M zm0 zp0_sh r₁ ∈ tri2Verts T →
      cut2eqq8NorthPt M zm0 zp0_sh r₂ ∈ tri2Verts T →
      r₂ ≤ r₁ + 1 := by
    intro T hT r₁ r₂ hr12 hr2K hv1 hv2
    by_contra hgap
    have hgap' : r₁ + 1 < r₂ := by omega
    let z : ℝ × ℝ := cut2eqq8NorthPt M zm0 zp0_sh (r₁ + 1)
    have hdiff_pos : (0 : ℝ) < (r₂ : ℝ) - (r₁ : ℝ) := by
      have : (r₁ : ℝ) < (r₂ : ℝ) := by exact_mod_cast (show r₁ < r₂ by omega)
      linarith
    have hdiff_ge1 : (1 : ℝ) ≤ (r₂ : ℝ) - (r₁ : ℝ) := by
      have : (r₁ : ℝ) + 1 ≤ (r₂ : ℝ) := by exact_mod_cast (show r₁ + 1 ≤ r₂ by omega)
      linarith
    let β : ℝ := 1 / ((r₂ : ℝ) - (r₁ : ℝ))
    have hβ0 : 0 ≤ β := div_nonneg zero_le_one (le_of_lt hdiff_pos)
    have hβ1 : β ≤ 1 := (div_le_one hdiff_pos).mpr hdiff_ge1
    have hz_seg : z ∈ segment ℝ (cut2eqq8NorthPt M zm0 zp0_sh r₁)
        (cut2eqq8NorthPt M zm0 zp0_sh r₂) := by
      refine ⟨1 - β, β, by linarith, hβ0, by ring, ?_⟩
      have hne_diff : (r₂ : ℝ) - (r₁ : ℝ) ≠ 0 := ne_of_gt hdiff_pos
      ext <;> dsimp [z, β, cut2eqq8NorthPt, cut2eqq8SouthPt, cut2eAddZ1, cut2eaSeamLine] <;>
        push_cast <;> field_simp <;> ring
    let q : ℕ := K_M - 1 - r₁
    have hmem_edge : (z, cut2eqq8NorthPt M zm0 zp0_sh r₁) ∈ cut2eqq8NorthEdges M zm0 zp0_sh := by
      dsimp only [cut2eqq8NorthEdges, z]
      refine List.mem_map.mpr ⟨q, List.mem_range.mpr (by dsimp [q, K_M] at *; omega), ?_⟩
      have h1 : 8 * M - q = r₁ + 1 := by dsimp [q, K_M] at *; omega
      have h2 : 8 * M - 1 - q = r₁ := by dsimp [q, K_M] at *; omega
      rw [h1, h2]
    obtain ⟨T_e, hTe, hz_Te, _⟩ := hNorthMem _ hmem_edge
    rcases hMemPairOfVertSeg T_e hTe T hT z hz_Te _ hv1 _ hv2 hz_seg with heq1 | heq2
    · have h1 := (hxGrid_le_iff (r₁ + 1) r₁).mp (le_of_eq (congrArg Prod.fst heq1))
      omega
    · have h2 := (hxGrid_le_iff r₂ (r₁ + 1)).mp (le_of_eq (congrArg Prod.fst heq2.symm))
      omega

  have hSouthConsec : ∀ T ∈ mTris, ∀ s₁ s₂ : ℕ, s₁ ≤ s₂ → s₂ ≤ K_M →
      cut2eqq8SouthPt M zm0 zp0_sh s₁ ∈ tri2Verts T →
      cut2eqq8SouthPt M zm0 zp0_sh s₂ ∈ tri2Verts T →
      s₂ ≤ s₁ + 1 := by
    intro T hT s₁ s₂ hs12 hs2K hv1 hv2
    by_contra hgap
    have hgap' : s₁ + 1 < s₂ := by omega
    let z : ℝ × ℝ := cut2eqq8SouthPt M zm0 zp0_sh (s₁ + 1)
    have hdiff_pos : (0 : ℝ) < (s₂ : ℝ) - (s₁ : ℝ) := by
      have : (s₁ : ℝ) < (s₂ : ℝ) := by exact_mod_cast (show s₁ < s₂ by omega)
      linarith
    have hdiff_ge1 : (1 : ℝ) ≤ (s₂ : ℝ) - (s₁ : ℝ) := by
      have : (s₁ : ℝ) + 1 ≤ (s₂ : ℝ) := by exact_mod_cast (show s₁ + 1 ≤ s₂ by omega)
      linarith
    let β : ℝ := 1 / ((s₂ : ℝ) - (s₁ : ℝ))
    have hβ0 : 0 ≤ β := div_nonneg zero_le_one (le_of_lt hdiff_pos)
    have hβ1 : β ≤ 1 := (div_le_one hdiff_pos).mpr hdiff_ge1
    have hz_seg : z ∈ segment ℝ (cut2eqq8SouthPt M zm0 zp0_sh s₁)
        (cut2eqq8SouthPt M zm0 zp0_sh s₂) := by
      refine ⟨1 - β, β, by linarith, hβ0, by ring, ?_⟩
      have hne_diff : (s₂ : ℝ) - (s₁ : ℝ) ≠ 0 := ne_of_gt hdiff_pos
      ext <;> dsimp [z, β, cut2eqq8SouthPt, cut2eaSeamLine] <;> push_cast <;> field_simp <;> ring
    have hmem_edge : (cut2eqq8SouthPt M zm0 zp0_sh s₁, z) ∈ cut2eqq8SouthEdges M zm0 zp0_sh := by
      dsimp only [cut2eqq8SouthEdges, z]
      exact List.mem_map.mpr ⟨s₁, List.mem_range.mpr (by dsimp [K_M] at hs2K; omega), rfl⟩
    obtain ⟨T_e, hTe, _, hz_Te⟩ := hSouthMem _ hmem_edge
    rcases hMemPairOfVertSeg T_e hTe T hT z hz_Te _ hv1 _ hv2 hz_seg with heq1 | heq2
    · have h1 := (hxGrid_le_iff (s₁ + 1) s₁).mp (le_of_eq (congrArg Prod.fst heq1))
      omega
    · have h2 := (hxGrid_le_iff s₂ (s₁ + 1)).mp (le_of_eq (congrArg Prod.fst heq2.symm))
      omega

  have hSeamStep1 : ∀ T_a ∈ mTris, ∀ T_b ∈ mTris,
      triHull2D T_a ∩ triHull2D (cut2eqShiftTri T_b 1) ⊆
        convexHull ℝ (tri2Verts T_a ∩ tri2Verts (cut2eqShiftTri T_b 1)) := by
    intro T_a hTa T_b hTb p ⟨hp1, hp2⟩
    rw [hShHull T_b 1] at hp2
    rcases hp2 with ⟨q, hq_hull, hqp⟩
    have hp_fund : p ∈ cut2eaFundSet zm0 zp0_sh := hHullSubFund T_a hTa hp1
    have hq_fund : q ∈ cut2eaFundSet zm0 zp0_sh := hHullSubFund T_b hTb hq_hull
    have hφp_le1 : φ p ≤ 1 := by dsimp [φ]; linarith [hp_fund.2.2.2]
    have hφq_ge0 : 0 ≤ φ q := by dsimp [φ]; linarith [hq_fund.2.2.1]
    have hφp_eq_q1 : φ p = φ q + 1 := by
      rw [← hqp]; simpa using hPhiShift q 1
    have hφp1 : φ p = 1 := by linarith
    have hφq0 : φ q = 0 := by linarith
    have hSideTop : ∀ v ∈ tri2Verts T_a, 0 ≤ (-1 : ℝ) * (φ v - 1) := by
      intro v hv
      have hvf := hHullSubFund T_a hTa (subset_convexHull ℝ _ hv)
      dsimp [φ]; linarith [hvf.2.2.2]
    have hSideBot : ∀ v ∈ tri2Verts T_b, 0 ≤ (1 : ℝ) * (φ v - 0) := by
      intro v hv
      have hvf := hHullSubFund T_b hTb (subset_convexHull ℝ _ hv)
      dsimp [φ]; linarith [hvf.2.2.1]
    obtain ⟨u₁, hu₁_v, v₁, hv₁_v, hφu₁, hφv₁, hp_seg1⟩ :=
      hSeamFaceSeg T_a hTa (-1) 1 (by norm_num) hSideTop p hp1 hφp1
    obtain ⟨u₀, hu₀_v, v₀, hv₀_v, hφu₀, hφv₀, hq_seg0⟩ :=
      hSeamFaceSeg T_b hTb 1 0 (by norm_num) hSideBot q hq_hull hφq0
    obtain ⟨r_a, hr_a, rfl⟩ := hNorthGridVert T_a hTa u₁ hu₁_v hφu₁
    obtain ⟨r_b, hr_b, rfl⟩ := hNorthGridVert T_a hTa v₁ hv₁_v hφv₁
    obtain ⟨s_a, hs_a, rfl⟩ := hSouthGridVert T_b hTb u₀ hu₀_v hφu₀
    obtain ⟨s_b, hs_b, rfl⟩ := hSouthGridVert T_b hTb v₀ hv₀_v hφv₀
    let r₁ : ℕ := min r_a r_b
    let r₂ : ℕ := max r_a r_b
    let s₁ : ℕ := min s_a s_b
    let s₂ : ℕ := max s_a s_b
    have hr12 : r₁ ≤ r₂ := min_le_max
    have hs12 : s₁ ≤ s₂ := min_le_max
    have hr2K : r₂ ≤ K_M := max_le hr_a hr_b
    have hs2K : s₂ ≤ K_M := max_le hs_a hs_b
    have hr_mem_seg : p ∈ segment ℝ (cut2eqq8NorthPt M zm0 zp0_sh r₁)
        (cut2eqq8NorthPt M zm0 zp0_sh r₂) ∧
        cut2eqq8NorthPt M zm0 zp0_sh r₁ ∈ tri2Verts T_a ∧
        cut2eqq8NorthPt M zm0 zp0_sh r₂ ∈ tri2Verts T_a := by
      rcases le_total r_a r_b with hle | hge
      · simp only [r₁, r₂, min_eq_left hle, max_eq_right hle]
        exact ⟨hp_seg1, hu₁_v, hv₁_v⟩
      · simp only [r₁, r₂, min_eq_right hge, max_eq_left hge]
        rw [segment_symm]
        exact ⟨hp_seg1, hv₁_v, hu₁_v⟩
    have hs_mem_seg : p ∈ segment ℝ (cut2eqq8NorthPt M zm0 zp0_sh s₁)
        (cut2eqq8NorthPt M zm0 zp0_sh s₂) ∧
        cut2eqq8NorthPt M zm0 zp0_sh s₁ ∈ tri2Verts (cut2eqShiftTri T_b 1) ∧
        cut2eqq8NorthPt M zm0 zp0_sh s₂ ∈ tri2Verts (cut2eqShiftTri T_b 1) := by
      have hp_seg2 : p ∈ segment ℝ (cut2eqq8NorthPt M zm0 zp0_sh s_a)
          (cut2eqq8NorthPt M zm0 zp0_sh s_b) := by
        rcases hq_seg0 with ⟨α, β, hα, hβ, hαβ, hq_comb⟩
        refine ⟨α, β, hα, hβ, hαβ, ?_⟩
        rw [← hqp, ← hq_comb]
        have hα_eq : α = 1 - β := by linarith
        rw [hα_eq]
        ext <;> dsimp [shMap, cut2eqq8NorthPt, cut2eAddZ1] <;> ring
      have hsa_v : cut2eqq8NorthPt M zm0 zp0_sh s_a ∈ tri2Verts (cut2eqShiftTri T_b 1) := by
        rw [hShVerts T_b 1]; exact ⟨cut2eqq8SouthPt M zm0 zp0_sh s_a, hu₀_v, rfl⟩
      have hsb_v : cut2eqq8NorthPt M zm0 zp0_sh s_b ∈ tri2Verts (cut2eqShiftTri T_b 1) := by
        rw [hShVerts T_b 1]; exact ⟨cut2eqq8SouthPt M zm0 zp0_sh s_b, hv₀_v, rfl⟩
      rcases le_total s_a s_b with hle | hge
      · simp only [s₁, s₂, min_eq_left hle, max_eq_right hle]
        exact ⟨hp_seg2, hsa_v, hsb_v⟩
      · simp only [s₁, s₂, min_eq_right hge, max_eq_left hge]
        rw [segment_symm]
        exact ⟨hp_seg2, hsb_v, hsa_v⟩
    have hs_orig : cut2eqq8SouthPt M zm0 zp0_sh s₁ ∈ tri2Verts T_b ∧
        cut2eqq8SouthPt M zm0 zp0_sh s₂ ∈ tri2Verts T_b := by
      rcases le_total s_a s_b with hle | hge
      · simp only [s₁, s₂, min_eq_left hle, max_eq_right hle]; exact ⟨hu₀_v, hv₀_v⟩
      · simp only [s₁, s₂, min_eq_right hge, max_eq_left hge]; exact ⟨hv₀_v, hu₀_v⟩
    have hr_consec : r₂ ≤ r₁ + 1 :=
      hNorthConsec T_a hTa r₁ r₂ hr12 hr2K hr_mem_seg.2.1 hr_mem_seg.2.2
    have hs_consec : s₂ ≤ s₁ + 1 :=
      hSouthConsec T_b hTb s₁ s₂ hs12 hs2K hs_orig.1 hs_orig.2
    have hSegBounds : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ →
        p ∈ segment ℝ (cut2eqq8NorthPt M zm0 zp0_sh k₁) (cut2eqq8NorthPt M zm0 zp0_sh k₂) →
        xGrid k₁ ≤ p.1 ∧ p.1 ≤ xGrid k₂ := by
      intro k₁ k₂ hk hseg
      have hx_le : xGrid k₁ ≤ xGrid k₂ := (hxGrid_le_iff k₁ k₂).mpr hk
      rcases hseg with ⟨α, β, hα, hβ, hαβ, hcomb⟩
      have hp1_eq : p.1 = α * xGrid k₁ + β * xGrid k₂ := by rw [← hcomb]; rfl
      rw [hp1_eq]
      constructor
      · calc xGrid k₁ = (α + β) * xGrid k₁ := by rw [hαβ, one_mul]
          _ = α * xGrid k₁ + β * xGrid k₁ := by ring
          _ ≤ α * xGrid k₁ + β * xGrid k₂ :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hx_le hβ)
      · calc α * xGrid k₁ + β * xGrid k₂
            ≤ α * xGrid k₂ + β * xGrid k₂ :=
              add_le_add (mul_le_mul_of_nonneg_left hx_le hα) le_rfl
          _ = (α + β) * xGrid k₂ := by ring
          _ = xGrid k₂ := by rw [hαβ, one_mul]
    have hb_r := hSegBounds hr12 hr_mem_seg.1
    have hb_s := hSegBounds hs12 hs_mem_seg.1
    have hr1_le_s2 : r₁ ≤ s₂ := (hxGrid_le_iff r₁ s₂).mp (le_trans hb_r.1 hb_s.2)
    have hs1_le_r2 : s₁ ≤ r₂ := (hxGrid_le_iff s₁ r₂).mp (le_trans hb_s.1 hb_r.2)
    have hp_y_eq : p.2 = cut2eaSeamLine zm0 zp0_sh p.1 + 1 := by dsimp [φ] at hφp1; linarith
    by_cases heq_r2_s1 : r₂ = s₁
    · have hp1_eq : p.1 = xGrid r₂ := le_antisymm hb_r.2 (by rw [heq_r2_s1]; exact hb_s.1)
      have hp_pt : p = cut2eqq8NorthPt M zm0 zp0_sh r₂ := by
        ext
        · exact hp1_eq
        · rw [hp_y_eq, hp1_eq]; dsimp [cut2eqq8NorthPt, cut2eqq8SouthPt, cut2eAddZ1, xGrid]
          norm_num
      rw [hp_pt]
      apply subset_convexHull ℝ (tri2Verts T_a ∩ tri2Verts (cut2eqShiftTri T_b 1))
      refine ⟨hr_mem_seg.2.2, ?_⟩
      rw [heq_r2_s1]; exact hs_mem_seg.2.1
    · by_cases heq_s2_r1 : s₂ = r₁
      · have hp1_eq : p.1 = xGrid r₁ := le_antisymm (by rw [← heq_s2_r1]; exact hb_s.2) hb_r.1
        have hp_pt : p = cut2eqq8NorthPt M zm0 zp0_sh r₁ := by
          ext
          · exact hp1_eq
          · rw [hp_y_eq, hp1_eq]; dsimp [cut2eqq8NorthPt, cut2eqq8SouthPt, cut2eAddZ1, xGrid]
            norm_num
        rw [hp_pt]
        apply subset_convexHull ℝ (tri2Verts T_a ∩ tri2Verts (cut2eqShiftTri T_b 1))
        refine ⟨hr_mem_seg.2.1, ?_⟩
        rw [← heq_s2_r1]; exact hs_mem_seg.2.2
      · have hr1_eq : r₁ = s₁ := by omega
        have hr2_eq : r₂ = s₂ := by omega
        have hsub : ({cut2eqq8NorthPt M zm0 zp0_sh r₁, cut2eqq8NorthPt M zm0 zp0_sh r₂} :
            Set (ℝ × ℝ)) ⊆ tri2Verts T_a ∩ tri2Verts (cut2eqShiftTri T_b 1) := by
          intro x hx
          rcases Set.mem_insert_iff.mp hx with rfl | hx'
          · exact ⟨hr_mem_seg.2.1, hr1_eq ▸ hs_mem_seg.2.1⟩
          · rw [Set.mem_singleton_iff.mp hx']
            exact ⟨hr_mem_seg.2.2, hr2_eq ▸ hs_mem_seg.2.2⟩
        exact convexHull_mono hsub (by rw [convexHull_pair]; exact hr_mem_seg.1)

  have hQ8_11 : ∀ τ₁ ∈ cut2eqTris2 mTris, ∀ k₁ : ℤ, ∀ τ₂ ∈ cut2eqTris2 mTris, ∀ k₂ : ℤ,
      let T₁ := cut2eLiftTri2D (cut2eqPFund mTris) (cut2eqSh1 mTris) (cut2eqSh2 mTris) τ₁ k₁
      let T₂ := cut2eLiftTri2D (cut2eqPFund mTris) (cut2eqSh1 mTris) (cut2eqSh2 mTris) τ₂ k₂
      ((τ₁, k₁) ≠ (τ₂, k₂) → Disjoint (interior (triHull2D T₁)) (interior (triHull2D T₂))) ∧
      triHull2D T₁ ∩ triHull2D T₂ = convexHull ℝ (tri2Verts T₁ ∩ tri2Verts T₂) := by
    intro τ₁ hτ₁ k₁ τ₂ hτ₂ k₂
    dsimp only [cut2eqTris2] at hτ₁ hτ₂
    rw [List.mem_map] at hτ₁ hτ₂
    rcases hτ₁ with ⟨⟨T_a, hTa⟩, _, rfl⟩
    rcases hτ₂ with ⟨⟨T_b, hTb⟩, _, rfl⟩
    obtain ⟨r₁_idx, hr₁_lt, hget_a⟩ := List.getElem_of_mem hTa
    obtain ⟨r₂_idx, hr₂_lt, hget_b⟩ := List.getElem_of_mem hTb
    let r₁ : Fin mTris.length := ⟨r₁_idx, hr₁_lt⟩
    let r₂ : Fin mTris.length := ⟨r₂_idx, hr₂_lt⟩
    let τ₁ := cut2eqTriOfMem mTris T_a hTa
    let τ₂ := cut2eqTriOfMem mTris T_b hTb
    let m₁ : ℤ := (cut2eqWrapStrip T_a.1).2
    let m₂ : ℤ := (cut2eqWrapStrip T_b.1).2
    let n₁ : ℤ := k₁ - m₁
    let n₂ : ℤ := k₂ - m₂
    let d : ℤ := n₂ - n₁
    have hLF1 := hLiftFormula T_a hTa k₁
    have hLF2 := hLiftFormula T_b hTb k₂
    dsimp only at hLF1 hLF2 ⊢
    rw [hLF1, hLF2]
    change ((τ₁, k₁) ≠ (τ₂, k₂) →
        Disjoint (interior (triHull2D (cut2eqShiftTri T_a n₁)))
                 (interior (triHull2D (cut2eqShiftTri T_b n₂)))) ∧
      triHull2D (cut2eqShiftTri T_a n₁) ∩ triHull2D (cut2eqShiftTri T_b n₂) =
        convexHull ℝ (tri2Verts (cut2eqShiftTri T_a n₁) ∩ tri2Verts (cut2eqShiftTri T_b n₂))
    have hn2_eq : n₂ = d + n₁ := by dsimp [d]; ring
    rw [hn2_eq, ← hShTriAdd T_b d n₁]
    constructor
    · intro hne_pair
      have hrd : r₁ ≠ r₂ ∨ d ≠ 0 := by
        by_contra hboth
        have hr_eq : r₁ = r₂ := Classical.not_not.mp (fun h => hboth (Or.inl h))
        have hd0 : d = 0 := Classical.not_not.mp (fun h => hboth (Or.inr h))
        have hr_val : r₁_idx = r₂_idx := congrArg Fin.val hr_eq
        subst hr_val
        have hTab : T_a = T_b := by rw [← hget_a, ← hget_b]
        subst hTab
        have hk_eq : k₁ = k₂ := by dsimp [d, n₁, n₂] at hd0; omega
        exact hne_pair (Prod.ext rfl hk_eq)
      rw [hShInt T_a n₁, hShInt (cut2eqShiftTri T_b d) n₁, Set.disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
      obtain rfl := hShInj n₁ hxy
      by_cases hd0 : d = 0
      · rw [hd0, hShTriZero] at hy
        have hr_ne : r₁ ≠ r₂ := by rcases hrd with h | h; exact h; exact absurd hd0 h
        have hdisj := (hPairDisj r₁ r₂ hr_ne).2
        dsimp only [r₁, r₂] at hdisj
        rw [hget_a, hget_b] at hdisj
        exact Set.disjoint_left.mp hdisj hx hy
      · rw [hShInt T_b d] at hy
        rcases hy with ⟨q, hq, rfl⟩
        have hx_phi := hIntPhi T_a hTa _ hx
        have hq_phi := hIntPhi T_b hTb q hq
        have hsh_phi := hPhiShift q d
        have hd_lo : (-1 : ℤ) < d := by
          exact_mod_cast (show (-1 : ℝ) < (d : ℝ) by linarith)
        have hd_hi : d < 1 := by
          exact_mod_cast (show (d : ℝ) < 1 by linarith)
        omega
    · rw [hShHull T_a n₁, hShHull (cut2eqShiftTri T_b d) n₁,
          ← Set.image_inter (hShInj n₁),
          hShVerts T_a n₁, hShVerts (cut2eqShiftTri T_b d) n₁,
          ← Set.image_inter (hShInj n₁),
          ← hShConv]
      congr 1
      apply Set.Subset.antisymm
      · by_cases hd0 : d = 0
        · rw [hd0, hShTriZero, hHullInter T_a hTa T_b hTb]
        · by_cases hd1 : d = 1
          · rw [hd1]
            exact hSeamStep1 T_a hTa T_b hTb
          · by_cases hdm1 : d = -1
            · rw [hdm1]
              intro p ⟨hp1, hp2⟩
              rw [hShHull T_b (-1)] at hp2
              rcases hp2 with ⟨q, hq, rfl⟩
              have hq_in1 : q ∈ triHull2D T_b := hq
              have hq_in2 : q ∈ triHull2D (cut2eqShiftTri T_a 1) := by
                rw [hShHull T_a 1]
                refine ⟨shMap (-1) q, hp1, ?_⟩
                rw [hShAdd]; simp [shMap, cut2eAddZ1]
              have hq_conv := hSeamStep1 T_b hTb T_a hTa ⟨hq_in1, hq_in2⟩
              have hp_img : shMap (-1) q ∈ shMap (-1) '' convexHull ℝ
                  (tri2Verts T_b ∩ tri2Verts (cut2eqShiftTri T_a 1)) := ⟨q, hq_conv, rfl⟩
              rw [hShConv, Set.image_inter (hShInj (-1)), ← hShVerts T_b (-1),
                  ← hShVerts (cut2eqShiftTri T_a 1) (-1), hShTriAdd T_a 1 (-1),
                  show (1 + (-1) : ℤ) = 0 by omega, hShTriZero, Set.inter_comm] at hp_img
              exact hp_img
            · intro p ⟨hp1, hp2⟩
              exfalso
              rw [hShHull T_b d] at hp2
              rcases hp2 with ⟨q, hq, rfl⟩
              have hp_f := hHullSubFund T_a hTa hp1
              have hq_f := hHullSubFund T_b hTb hq
              have hp_phi0 : 0 ≤ φ (shMap d q) := by dsimp [φ]; linarith [hp_f.2.2.1]
              have hp_phi1 : φ (shMap d q) ≤ 1 := by dsimp [φ]; linarith [hp_f.2.2.2]
              have hq_phi0 : 0 ≤ φ q := by dsimp [φ]; linarith [hq_f.2.2.1]
              have hq_phi1 : φ q ≤ 1 := by dsimp [φ]; linarith [hq_f.2.2.2]
              have hsh_phi := hPhiShift q d
              have hd_lo : (-1 : ℤ) ≤ d := by
                exact_mod_cast (show (-1 : ℝ) ≤ (d : ℝ) by linarith)
              have hd_hi : d ≤ 1 := by
                exact_mod_cast (show (d : ℝ) ≤ 1 by linarith)
              omega
      · refine convexHull_min ?_ ((convex_convexHull ℝ _).inter (convex_convexHull ℝ _))
        exact Set.inter_subset_inter (subset_convexHull ℝ _) (subset_convexHull ℝ _)

  exact ⟨hQ8_1, hQ8_2, hQ8_3, hQ8_4, hQ8_5, hQ8_6, hQ8_7, hQ8_8, hQ8_9, hQ8_10, hQ8_11⟩


theorem cut2eq_verts_univ_skel1_conn_and_dir_nodup : ∀ (N₁ : ℕ) (tris_ann : List (CombTri N₁)) (cyc_m cyc_p : List (Fin N₁))
      (z_m : Fin (cyc_m.length + 1) → ℝ) (z_p : Fin (cyc_p.length + 1) → ℝ)
      (M L_m L_p : ℕ) (z_m_sd : Fin (L_m + 1) → ℝ) (zp_sh : Fin (L_p + 1) → ℝ)
      (mTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
      (Ψ : ℝ × ℝ → (Fin N₁ → ℝ)),
      IsCut2EAParaPeriodicMesh tris_ann cyc_m cyc_p z_m z_p
        M L_m L_p z_m_sd zp_sh mTris Ψ →
      IsCut2EQLiftedStripBase (z_m_sd 0) (zp_sh 0) mTris Ψ →
      IsCut2EQQ8BdryAndPeriodicSpec z_m_sd zp_sh mTris →
      let N₂ := cut2eqNumVerts mTris
      let tris₂ := cut2eqTris2 mTris
      let F₂_std := tris₂.map dTriFinset
      surf2Verts N₂ F₂_std = Finset.univ ∧
      IsSimpleGraphConn Finset.univ F₂_std ∧
      (combDirEdges tris₂).Nodup :=
by
  classical
  intro N₁ tris_ann cyc_m cyc_p z_m z_p M L_m L_p z_m_sd zp_sh mTris Ψ hMesh hBase hQ8
  dsimp only
  let N₂ : ℕ := cut2eqNumVerts mTris
  let tris₂ : List (CombTri N₂) := cut2eqTris2 mTris
  let F₂_std : List (Finset (Fin N₂)) := tris₂.map dTriFinset
  let pFund : Fin N₂ → ℝ × ℝ := cut2eqPFund mTris
  let sh₁ : CombTri N₂ → ℤ := cut2eqSh1 mTris
  let sh₂ : CombTri N₂ → ℤ := cut2eqSh2 mTris
  let zm0 : ℝ := z_m_sd 0
  let zp0_sh : ℝ := zp_sh 0
  let S_fund : Set (ℝ × ℝ) := cut2eaFundSet zm0 zp0_sh
  change surf2Verts N₂ F₂_std = Finset.univ ∧
    IsSimpleGraphConn Finset.univ F₂_std ∧
    (combDirEdges tris₂).Nodup
  have ⟨_, _, _, _, _, _, _, _, _, hTriProps, _, hConf_M, hCov_M, _⟩ := hMesh
  have ⟨_, _, _, _, hN₂_pos, _, hCornersNe, hNodupF₂, hInj_pFund, _, _, hVertOrigin,
      hTriPFund, _, _, hGeom₀, _⟩ := hBase
  have ⟨_, _, _, _, _, _, _, _, _, _, hConf⟩ := hQ8
  have hMemTris2 : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (hT : T ∈ mTris),
      cut2eqTriOfMem mTris T hT ∈ tris₂ := by
    intro T hT
    dsimp only [tris₂, cut2eqTris2]
    exact List.mem_map.mpr ⟨⟨T, hT⟩, List.mem_attach _ _, rfl⟩
  have hMemF2 : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (hT : T ∈ mTris),
      dTriFinset (cut2eqTriOfMem mTris T hT) ∈ F₂_std := by
    intro T hT
    exact List.mem_map.mpr ⟨cut2eqTriOfMem mTris T hT, hMemTris2 T hT, rfl⟩
  have hCornerOfVert : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (hT : T ∈ mTris)
      (q : ℝ × ℝ), q ∈ tri2Verts T →
      q ∈ S_fund ∧ q ∈ triHull2D T ∧
      ∃ w ∈ dTriFinset (cut2eqTriOfMem mTris T hT), pFund w = (cut2eqWrapStrip q).1 := by
    intro T hT q hq
    have hTP := hTriProps T hT
    have hPF := hTriPFund T hT
    dsimp only at hPF
    have hq_or : q = T.1 ∨ q = T.2.1 ∨ q = T.2.2 := by
      simpa [tri2Verts] using hq
    rcases hq_or with rfl | rfl | rfl
    · refine ⟨hTP.1, subset_convexHull ℝ _ (by simp),
        (cut2eqTriOfMem mTris T hT).1, by simp [dTriFinset], hPF.1⟩
    · refine ⟨hTP.2.1, subset_convexHull ℝ _ (by simp),
        (cut2eqTriOfMem mTris T hT).2.1, by simp [dTriFinset], hPF.2.1⟩
    · refine ⟨hTP.2.2.1, subset_convexHull ℝ _ (by simp),
        (cut2eqTriOfMem mTris T hT).2.2, by simp [dTriFinset], hPF.2.2⟩
  have hVertsUniv : surf2Verts N₂ F₂_std = Finset.univ := by
    refine Finset.ext_iff.mpr (fun u => ?_)
    simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    obtain ⟨T, hT, q, hq, hq_eq⟩ := hVertOrigin u
    obtain ⟨_, _, w, hw, hpw⟩ := hCornerOfVert T hT q hq
    have hw_eq : w = u := hInj_pFund (hpw.trans hq_eq)
    exact ⟨dTriFinset (cut2eqTriOfMem mTris T hT), hMemF2 T hT, hw_eq ▸ hw⟩
  have hConvS : Convex ℝ S_fund := by
    intro x hx y hy a b ha hb hab
    rcases hx with ⟨hx1_lo, hx1_hi, hx2_lo, hx2_hi⟩
    rcases hy with ⟨hy1_lo, hy1_hi, hy2_lo, hy2_hi⟩
    have hf1 : (a • x + b • y).1 = a * x.1 + b * y.1 := by
      simp [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    have hf2 : (a • x + b • y).2 = a * x.2 + b * y.2 := by
      simp [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    have hSeamAff : cut2eaSeamLine zm0 zp0_sh (a * x.1 + b * y.1) =
        a * cut2eaSeamLine zm0 zp0_sh x.1 + b * cut2eaSeamLine zm0 zp0_sh y.1 := by
      unfold cut2eaSeamLine
      have ha' : a = 1 - b := by linarith
      rw [ha']
      ring
    change -(1 / 8 : ℝ) ≤ (a • x + b • y).1 ∧ (a • x + b • y).1 ≤ 1 / 8 ∧
      cut2eaSeamLine zm0 zp0_sh (a • x + b • y).1 ≤ (a • x + b • y).2 ∧
      (a • x + b • y).2 ≤ cut2eaSeamLine zm0 zp0_sh (a • x + b • y).1 + 1
    rw [hf1, hf2, hSeamAff]
    have h1a := mul_le_mul_of_nonneg_left hx1_lo ha
    have h1b := mul_le_mul_of_nonneg_left hy1_lo hb
    have h2a := mul_le_mul_of_nonneg_left hx1_hi ha
    have h2b := mul_le_mul_of_nonneg_left hy1_hi hb
    have h3a := mul_le_mul_of_nonneg_left hx2_lo ha
    have h3b := mul_le_mul_of_nonneg_left hy2_lo hb
    have h4a := mul_le_mul_of_nonneg_left hx2_hi ha
    have h4b := mul_le_mul_of_nonneg_left hy2_hi hb
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hPreS : IsPreconnected S_fund := hConvS.isPreconnected
  have hSkelConn : IsSimpleGraphConn Finset.univ F₂_std := by
    let u₀ : Fin N₂ := ⟨0, hN₂_pos⟩
    let adj : Fin N₂ → Fin N₂ → Prop := fun a b => ∃ c ∈ F₂_std, a ∈ c ∧ b ∈ c
    have hAdjSymm : ∀ {a b : Fin N₂}, adj a b → adj b a := by
      rintro a b ⟨c, hc, ha, hb⟩
      exact ⟨c, hc, hb, ha⟩
    have hRTGSymm : ∀ {a b : Fin N₂},
        Relation.ReflTransGen adj a b → Relation.ReflTransGen adj b a := by
      intro a b hab
      induction hab with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hbc ih => exact Relation.ReflTransGen.head (hAdjSymm hbc) ih
    let R : Set (Fin N₂) := {w : Fin N₂ | Relation.ReflTransGen adj u₀ w}
    have hu₀_R : u₀ ∈ R := Relation.ReflTransGen.refl
    have hSameR : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (hT : T ∈ mTris)
        (w : Fin N₂), w ∈ dTriFinset (cut2eqTriOfMem mTris T hT) →
        (w ∈ R ↔ (cut2eqTriOfMem mTris T hT).1 ∈ R) := by
      intro T hT w hw
      let τ := cut2eqTriOfMem mTris T hT
      have hf_mem : dTriFinset τ ∈ F₂_std := hMemF2 T hT
      have hτ1_mem : τ.1 ∈ dTriFinset τ := by simp [dTriFinset]
      constructor
      · intro hwR
        exact Relation.ReflTransGen.tail hwR ⟨dTriFinset τ, hf_mem, hw, hτ1_mem⟩
      · intro hτ1R
        exact Relation.ReflTransGen.tail hτ1R ⟨dTriFinset τ, hf_mem, hτ1_mem, hw⟩
    let hullUnion : List {T // T ∈ mTris} → Set (ℝ × ℝ) :=
      fun L => L.foldr (fun x acc => triHull2D x.1 ∪ acc) ∅
    have hMemHullUnion : ∀ (L : List {T // T ∈ mTris}) (p : ℝ × ℝ),
        p ∈ hullUnion L ↔ ∃ x ∈ L, p ∈ triHull2D x.1 := by
      intro L p
      induction L with
      | nil => simp [hullUnion]
      | cons x tl ih =>
          change p ∈ triHull2D x.1 ∪ hullUnion tl ↔ ∃ y ∈ x :: tl, p ∈ triHull2D y.1
          rw [Set.mem_union, ih]
          simp only [List.mem_cons, exists_eq_or_imp]
    have hClosedHullUnion : ∀ (L : List {T // T ∈ mTris}), IsClosed (hullUnion L) := by
      intro L
      induction L with
      | nil => exact isClosed_empty
      | cons x tl ih =>
          change IsClosed (triHull2D x.1 ∪ hullUnion tl)
          have hFin : ({x.1.1, x.1.2.1, x.1.2.2} : Set (ℝ × ℝ)).Finite :=
            ((Set.finite_singleton x.1.2.2).insert x.1.2.1).insert x.1.1
          exact (Set.Finite.isClosed_convexHull ℝ hFin).union ih
    let M_in : List {T // T ∈ mTris} :=
      mTris.attach.filter (fun x => decide ((cut2eqTriOfMem mTris x.1 x.2).1 ∈ R))
    let M_out : List {T // T ∈ mTris} :=
      mTris.attach.filter (fun x => decide ((cut2eqTriOfMem mTris x.1 x.2).1 ∉ R))
    let K_in : Set (ℝ × ℝ) := hullUnion M_in
    let K_out : Set (ℝ × ℝ) := hullUnion M_out
    have hSub : S_fund ⊆ K_in ∪ K_out := by
      intro p hp
      have hp' : p ∈ {q : ℝ × ℝ | ∃ T ∈ mTris, q ∈ triHull2D T} := hCov_M ▸ hp
      rcases hp' with ⟨T, hT, hpT⟩
      by_cases hR : (cut2eqTriOfMem mTris T hT).1 ∈ R
      · left
        exact (hMemHullUnion M_in p).mpr
          ⟨⟨T, hT⟩, List.mem_filter.mpr ⟨List.mem_attach _ _, decide_eq_true hR⟩, hpT⟩
      · right
        exact (hMemHullUnion M_out p).mpr
          ⟨⟨T, hT⟩, List.mem_filter.mpr ⟨List.mem_attach _ _, decide_eq_true hR⟩, hpT⟩
    have hDisjK : ∀ p : ℝ × ℝ, ¬ (p ∈ K_in ∧ p ∈ K_out) := by
      rintro p ⟨hp_in, hp_out⟩
      obtain ⟨⟨T₁, hT₁⟩, hx₁, hp₁⟩ := (hMemHullUnion M_in p).mp hp_in
      obtain ⟨⟨T₂, hT₂⟩, hx₂, hp₂⟩ := (hMemHullUnion M_out p).mp hp_out
      have hR₁ : (cut2eqTriOfMem mTris T₁ hT₁).1 ∈ R :=
        of_decide_eq_true (List.mem_filter.mp hx₁).2
      have hR₂ : (cut2eqTriOfMem mTris T₂ hT₂).1 ∉ R :=
        of_decide_eq_true (List.mem_filter.mp hx₂).2
      have hVertEmpty : tri2Verts T₁ ∩ tri2Verts T₂ = ∅ := by
        ext q
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hq₁ hq₂
        obtain ⟨_, _, w₁, hw₁, hpw₁⟩ := hCornerOfVert T₁ hT₁ q hq₁
        obtain ⟨_, _, w₂, hw₂, hpw₂⟩ := hCornerOfVert T₂ hT₂ q hq₂
        have hw_eq : w₁ = w₂ := hInj_pFund (hpw₁.trans hpw₂.symm)
        have hw₁_R : w₁ ∈ R := (hSameR T₁ hT₁ w₁ hw₁).mpr hR₁
        have hw₂_notR : w₂ ∉ R := fun h => hR₂ ((hSameR T₂ hT₂ w₂ hw₂).mp h)
        exact hw₂_notR (hw_eq ▸ hw₁_R)
      have hp_inter : p ∈ triHull2D T₁ ∩ triHull2D T₂ := ⟨hp₁, hp₂⟩
      rw [hConf_M T₁ hT₁ T₂ hT₂, hVertEmpty, convexHull_empty] at hp_inter
      exact hp_inter
    have hNonemptyIn : (S_fund ∩ K_in).Nonempty := by
      obtain ⟨T₀, hT₀, q₀, hq₀, hq₀_eq⟩ := hVertOrigin u₀
      obtain ⟨hq₀_S, hq₀_hull, w₀, hw₀, hpw₀⟩ := hCornerOfVert T₀ hT₀ q₀ hq₀
      have hw₀_eq : w₀ = u₀ := hInj_pFund (hpw₀.trans hq₀_eq)
      have hτ₀_R : (cut2eqTriOfMem mTris T₀ hT₀).1 ∈ R :=
        (hSameR T₀ hT₀ w₀ hw₀).mp (hw₀_eq ▸ hu₀_R)
      refine ⟨q₀, hq₀_S, (hMemHullUnion M_in q₀).mpr
        ⟨⟨T₀, hT₀⟩, List.mem_filter.mpr ⟨List.mem_attach _ _, decide_eq_true hτ₀_R⟩, hq₀_hull⟩⟩
    have hAllR : ∀ w : Fin N₂, w ∈ R := by
      intro w
      by_contra hw_notR
      obtain ⟨Tw, hTw, qw, hqw, hqw_eq⟩ := hVertOrigin w
      obtain ⟨hqw_S, hqw_hull, ww, hww, hpww⟩ := hCornerOfVert Tw hTw qw hqw
      have hww_eq : ww = w := hInj_pFund (hpww.trans hqw_eq)
      have hτw_notR : (cut2eqTriOfMem mTris Tw hTw).1 ∉ R :=
        fun h => hw_notR (hww_eq ▸ (hSameR Tw hTw ww hww).mpr h)
      have hNonemptyOut : (S_fund ∩ K_out).Nonempty :=
        ⟨qw, hqw_S, (hMemHullUnion M_out qw).mpr
          ⟨⟨Tw, hTw⟩, List.mem_filter.mpr ⟨List.mem_attach _ _, decide_eq_true hτw_notR⟩, hqw_hull⟩⟩
      obtain ⟨p, _, hp_in, hp_out⟩ :=
        isPreconnected_closed_iff.mp hPreS K_in K_out
          (hClosedHullUnion M_in) (hClosedHullUnion M_out) hSub hNonemptyIn hNonemptyOut
      exact hDisjK p ⟨hp_in, hp_out⟩
    refine ⟨⟨u₀, Finset.mem_univ u₀⟩, fun u _ v _ => ?_⟩
    exact Relation.ReflTransGen.trans (hRTGSymm (hAllR u)) (hAllR v)
  have hTriOpenSub : ∀ (A B C x : ℝ × ℝ),
      0 < det2D (B - A) (C - A) →
      0 < det2D (x - A) (C - A) →
      0 < det2D (B - A) (x - A) →
      det2D (x - A) (C - A) + det2D (B - A) (x - A) < det2D (B - A) (C - A) →
      x ∈ interior (triHull2D (A, B, C)) := by
    intro A B C x hD hx1 hx2 hx3
    let D : ℝ := det2D (B - A) (C - A)
    let f₁ : ℝ × ℝ → ℝ := fun y => det2D (y - A) (C - A)
    let f₂ : ℝ × ℝ → ℝ := fun y => det2D (B - A) (y - A)
    have hf₁_eq : f₁ = fun y : ℝ × ℝ => (y.1 - A.1) * (C.2 - A.2) - (y.2 - A.2) * (C.1 - A.1) := by
      funext y
      simp [f₁, det2D]
    have hf₂_eq : f₂ = fun y : ℝ × ℝ => (B.1 - A.1) * (y.2 - A.2) - (B.2 - A.2) * (y.1 - A.1) := by
      funext y
      simp [f₂, det2D]
    have hCont₁ : Continuous f₁ := by
      rw [hf₁_eq]
      exact ((continuous_fst.sub continuous_const).mul continuous_const).sub
        ((continuous_snd.sub continuous_const).mul continuous_const)
    have hCont₂ : Continuous f₂ := by
      rw [hf₂_eq]
      exact (continuous_const.mul (continuous_snd.sub continuous_const)).sub
        (continuous_const.mul (continuous_fst.sub continuous_const))
    let U_open : Set (ℝ × ℝ) := {y : ℝ × ℝ | 0 < f₁ y} ∩
      ({y : ℝ × ℝ | 0 < f₂ y} ∩ {y : ℝ × ℝ | f₁ y + f₂ y < D})
    have hOpenU : IsOpen U_open :=
      (isOpen_lt continuous_const hCont₁).inter
        ((isOpen_lt continuous_const hCont₂).inter
          (isOpen_lt (hCont₁.add hCont₂) continuous_const))
    have hSubU : U_open ⊆ triHull2D (A, B, C) := by
      rintro y ⟨hy1, hy2, hy3⟩
      change 0 < f₁ y at hy1
      change 0 < f₂ y at hy2
      change f₁ y + f₂ y < D at hy3
      let β : ℝ := f₁ y / D
      let γ : ℝ := f₂ y / D
      let α : ℝ := 1 - (β + γ)
      have hD_ne : D ≠ 0 := ne_of_gt hD
      have hβ_pos : 0 < β := div_pos hy1 hD
      have hγ_pos : 0 < γ := div_pos hy2 hD
      have hbg_pos : 0 < β + γ := add_pos hβ_pos hγ_pos
      have hbg_ne : β + γ ≠ 0 := ne_of_gt hbg_pos
      have hbg_lt : β + γ < 1 := by
        have hsum : β + γ = (f₁ y + f₂ y) / D := (add_div _ _ _).symm
        rw [hsum]
        exact (div_lt_one hD).mpr hy3
      have hα_pos : 0 < α := by dsimp [α]; linarith
      let S_v : Set (ℝ × ℝ) := {A, B, C}
      have hA : A ∈ convexHull ℝ S_v := subset_convexHull ℝ S_v (by simp [S_v])
      have hB : B ∈ convexHull ℝ S_v := subset_convexHull ℝ S_v (by simp [S_v])
      have hC : C ∈ convexHull ℝ S_v := subset_convexHull ℝ S_v (by simp [S_v])
      let p_BC : ℝ × ℝ := (β / (β + γ)) • B + (γ / (β + γ)) • C
      have hp_BC : p_BC ∈ convexHull ℝ S_v :=
        (convex_convexHull ℝ S_v) hB hC
          (le_of_lt (div_pos hβ_pos hbg_pos))
          (le_of_lt (div_pos hγ_pos hbg_pos))
          (by rw [← add_div, div_self hbg_ne])
      let p_ABC : ℝ × ℝ := α • A + (β + γ) • p_BC
      have hp_ABC : p_ABC ∈ convexHull ℝ S_v :=
        (convex_convexHull ℝ S_v) hA hp_BC
          (le_of_lt hα_pos) (le_of_lt hbg_pos) (by dsimp [α]; ring)
      have hsmul_BC : (β + γ) • p_BC = β • B + γ • C := by
        dsimp [p_BC]
        rw [smul_add, smul_smul, smul_smul,
          mul_div_cancel₀ _ hbg_ne, mul_div_cancel₀ _ hbg_ne]
      have hp_eq : p_ABC = y := by
        dsimp only [p_ABC]
        rw [hsmul_BC]
        have hCramer1 : f₁ y * (B.1 - A.1) + f₂ y * (C.1 - A.1) = (y.1 - A.1) * D := by
          dsimp only [f₁, f₂, D, det2D, Prod.fst_sub, Prod.snd_sub]
          ring
        have hCramer2 : f₁ y * (B.2 - A.2) + f₂ y * (C.2 - A.2) = (y.2 - A.2) * D := by
          dsimp only [f₁, f₂, D, det2D, Prod.fst_sub, Prod.snd_sub]
          ring
        ext
        · calc (α • A + (β • B + γ • C)).1
              = A.1 + (f₁ y * (B.1 - A.1) + f₂ y * (C.1 - A.1)) / D := by
                  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, α, β, γ]
                  ring
            _ = A.1 + ((y.1 - A.1) * D) / D := by rw [hCramer1]
            _ = A.1 + (y.1 - A.1) * (D / D) := by rw [mul_div_assoc]
            _ = A.1 + (y.1 - A.1) * 1 := by rw [div_self hD_ne]
            _ = y.1 := by ring
        · calc (α • A + (β • B + γ • C)).2
              = A.2 + (f₁ y * (B.2 - A.2) + f₂ y * (C.2 - A.2)) / D := by
                  simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, α, β, γ]
                  ring
            _ = A.2 + ((y.2 - A.2) * D) / D := by rw [hCramer2]
            _ = A.2 + (y.2 - A.2) * (D / D) := by rw [mul_div_assoc]
            _ = A.2 + (y.2 - A.2) * 1 := by rw [div_self hD_ne]
            _ = y.2 := by ring
      change y ∈ convexHull ℝ S_v
      rwa [← hp_eq]
    exact interior_maximal hSubU hOpenU ⟨hx1, hx2, hx3⟩
  have hEdgeLift : ∀ (τ : CombTri N₂), τ ∈ tris₂ → ∀ (u v : Fin N₂),
      (u, v) ∈ [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)] →
      ∃ (m k : ℤ) (C : ℝ × ℝ),
        let L := cut2eLiftTri2D pFund sh₁ sh₂ τ m
        let B := cut2eAddZ1 (pFund v) k
        triHull2D L = triHull2D (pFund u, B, C) ∧
        |(B - pFund u).2| < 1 / 3 ∧
        0 < det2D (B - pFund u) (C - pFund u) := by
    intro τ hτ u v huv
    let T₀ := cut2eLiftTri2D pFund sh₁ sh₂ τ 0
    have hG := hGeom₀ τ hτ
    dsimp only at hG
    simp only [List.mem_cons, List.not_mem_nil, or_false] at huv
    rcases huv with h1 | h2 | h3
    · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
      let L := cut2eLiftTri2D pFund sh₁ sh₂ τ 0
      let B := cut2eAddZ1 (pFund τ.2.1) (sh₁ τ)
      have hB_eq : B - pFund τ.1 = T₀.2.1 - T₀.1 :=
        Prod.ext rfl (by dsimp [B, T₀, cut2eLiftTri2D, cut2eAddZ1]; push_cast; ring)
      have hC_eq : L.2.2 - pFund τ.1 = T₀.2.2 - T₀.1 :=
        Prod.ext rfl (by dsimp [L, T₀, cut2eLiftTri2D, cut2eAddZ1]; push_cast; ring)
      refine ⟨0, sh₁ τ, L.2.2, ?_, ?_, ?_⟩
      · have hL1 : L.1 = pFund τ.1 := by
          ext <;> simp [L, cut2eLiftTri2D, cut2eAddZ1]
        have hL2 : L.2.1 = B := by
          ext <;> simp [L, B, cut2eLiftTri2D, cut2eAddZ1]
        unfold triHull2D
        rw [hL1, hL2]
      · rw [hB_eq]
        exact hG.2.1
      · rw [hB_eq, hC_eq]
        exact hG.2.2.2.2.2.2
    · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      let L := cut2eLiftTri2D pFund sh₁ sh₂ τ (-sh₁ τ)
      let B := cut2eAddZ1 (pFund τ.2.2) (sh₂ τ - sh₁ τ)
      have hB_eq : B - pFund τ.2.1 = T₀.2.2 - T₀.2.1 :=
        Prod.ext rfl (by dsimp [B, T₀, cut2eLiftTri2D, cut2eAddZ1]; push_cast; ring)
      have hC_eq : L.1 - pFund τ.2.1 = T₀.1 - T₀.2.1 :=
        Prod.ext rfl (by dsimp [L, T₀, cut2eLiftTri2D, cut2eAddZ1]; push_cast; ring)
      refine ⟨-sh₁ τ, sh₂ τ - sh₁ τ, L.1, ?_, ?_, ?_⟩
      · have hL2 : L.2.1 = pFund τ.2.1 :=
          Prod.ext rfl (by dsimp [L, cut2eLiftTri2D, cut2eAddZ1]; push_cast; ring)
        have hL3 : L.2.2 = B :=
          Prod.ext rfl (by dsimp [L, B, cut2eLiftTri2D, cut2eAddZ1]; push_cast; ring)
        unfold triHull2D
        congr 1
        rw [hL2, hL3]
        ext x
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      · rw [hB_eq]
        exact hG.2.2.2.2.2.1
      · have hDetEq : det2D (T₀.2.2 - T₀.2.1) (T₀.1 - T₀.2.1) =
            det2D (T₀.2.1 - T₀.1) (T₀.2.2 - T₀.1) := by
          unfold det2D
          simp only [Prod.fst_sub, Prod.snd_sub]
          ring
        rw [hB_eq, hC_eq, hDetEq]
        exact hG.2.2.2.2.2.2
    · rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
      let L := cut2eLiftTri2D pFund sh₁ sh₂ τ (-sh₂ τ)
      let B := cut2eAddZ1 (pFund τ.1) (-sh₂ τ)
      have hB_eq : B - pFund τ.2.2 = T₀.1 - T₀.2.2 :=
        Prod.ext rfl (by dsimp [B, T₀, cut2eLiftTri2D, cut2eAddZ1]; push_cast; ring)
      have hC_eq : L.2.1 - pFund τ.2.2 = T₀.2.1 - T₀.2.2 :=
        Prod.ext rfl (by dsimp [L, T₀, cut2eLiftTri2D, cut2eAddZ1]; push_cast; ring)
      refine ⟨-sh₂ τ, -sh₂ τ, L.2.1, ?_, ?_, ?_⟩
      · have hL1 : L.1 = B := rfl
        have hL3 : L.2.2 = pFund τ.2.2 :=
          Prod.ext rfl (by dsimp [L, cut2eLiftTri2D, cut2eAddZ1]; push_cast; ring)
        unfold triHull2D
        congr 1
        rw [hL1, hL3]
        ext x
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      · have hB_snd : (B - pFund τ.2.2).2 = -(T₀.2.2 - T₀.1).2 := by
          dsimp [B, T₀, cut2eLiftTri2D, cut2eAddZ1]
          push_cast
          ring
        rw [hB_snd, abs_neg]
        exact hG.2.2.2.1
      · have hDetEq : det2D (T₀.1 - T₀.2.2) (T₀.2.1 - T₀.2.2) =
            det2D (T₀.2.1 - T₀.1) (T₀.2.2 - T₀.1) := by
          unfold det2D
          simp only [Prod.fst_sub, Prod.snd_sub]
          ring
        rw [hB_eq, hC_eq, hDetEq]
        exact hG.2.2.2.2.2.2
  have hEdgeUnique : ∀ (τ₁ τ₂ : CombTri N₂), τ₁ ∈ tris₂ → τ₂ ∈ tris₂ →
      ∀ (u v : Fin N₂),
      (u, v) ∈ [(τ₁.1, τ₁.2.1), (τ₁.2.1, τ₁.2.2), (τ₁.2.2, τ₁.1)] →
      (u, v) ∈ [(τ₂.1, τ₂.2.1), (τ₂.2.1, τ₂.2.2), (τ₂.2.2, τ₂.1)] →
      τ₁ = τ₂ := by
    intro τ₁ τ₂ hτ₁ hτ₂ u v he₁ he₂
    obtain ⟨m₁, k₁, C₁, hHull₁, hBy₁, hD₁_pos⟩ := hEdgeLift τ₁ hτ₁ u v he₁
    obtain ⟨m₂, k₂, C₂, hHull₂, hBy₂, hD₂_pos⟩ := hEdgeLift τ₂ hτ₂ u v he₂
    let P_u : ℝ × ℝ := pFund u
    let B₁ : ℝ × ℝ := cut2eAddZ1 (pFund v) k₁
    let B₂ : ℝ × ℝ := cut2eAddZ1 (pFund v) k₂
    have hk_rel : ((k₁ - k₂ : ℤ) : ℝ) = (B₁ - P_u).2 - (B₂ - P_u).2 := by
      dsimp [B₁, B₂, cut2eAddZ1]
      push_cast
      ring
    have hb₁ := abs_lt.mp hBy₁
    have hb₂ := abs_lt.mp hBy₂
    have hk_lo_r : (-1 : ℝ) < ((k₁ - k₂ : ℤ) : ℝ) := by linarith
    have hk_hi_r : ((k₁ - k₂ : ℤ) : ℝ) < 1 := by linarith
    have hk_lo : (-1 : ℤ) < k₁ - k₂ := by exact_mod_cast hk_lo_r
    have hk_hi : k₁ - k₂ < 1 := by exact_mod_cast hk_hi_r
    have hk_eq : k₁ = k₂ := by omega
    let B : ℝ × ℝ := B₁
    have hB₂_eq : B₂ = B := by
      dsimp [B, B₁, B₂]
      rw [hk_eq]
    change triHull2D (cut2eLiftTri2D pFund sh₁ sh₂ τ₂ m₂) = triHull2D (P_u, B₂, C₂) at hHull₂
    change 0 < det2D (B₂ - P_u) (C₂ - P_u) at hD₂_pos
    rw [hB₂_eq] at hHull₂ hD₂_pos
    let dB : ℝ × ℝ := B - P_u
    let E₁ : ℝ × ℝ := C₁ - P_u
    let E₂ : ℝ × ℝ := C₂ - P_u
    let D₁ : ℝ := det2D dB E₁
    let D₂ : ℝ := det2D dB E₂
    have hD₁ : 0 < D₁ := hD₁_pos
    have hD₂ : 0 < D₂ := hD₂_pos
    let S_sq : ℝ := dB.1 ^ 2 + dB.2 ^ 2
    have hS_pos : 0 < S_sq := by
      rcases lt_or_eq_of_le (add_nonneg (sq_nonneg dB.1) (sq_nonneg dB.2)) with hpos | hzero
      · exact hpos
      · exfalso
        have hsq1 : dB.1 ^ 2 ≤ 0 := by linarith [sq_nonneg dB.2]
        have hsq2 : dB.2 ^ 2 ≤ 0 := by linarith [sq_nonneg dB.1]
        have hd1 : dB.1 = 0 := sq_eq_zero_iff.mp (le_antisymm hsq1 (sq_nonneg dB.1))
        have hd2 : dB.2 = 0 := sq_eq_zero_iff.mp (le_antisymm hsq2 (sq_nonneg dB.2))
        have hD1_zero : D₁ = 0 := by
          dsimp [D₁, det2D]
          rw [hd1, hd2]
          ring
        linarith
    let n_perp : ℝ × ℝ := (-dB.2, dB.1)
    let J₁ : ℝ := det2D n_perp E₁
    let J₂ : ℝ := det2D n_perp E₂
    let denom₁ : ℝ := |J₁| + S_sq + 1
    let denom₂ : ℝ := |J₂| + S_sq + 1
    have hden₁_pos : 0 < denom₁ := by dsimp [denom₁]; linarith [abs_nonneg J₁]
    have hden₂_pos : 0 < denom₂ := by dsimp [denom₂]; linarith [abs_nonneg J₂]
    let δ : ℝ := min ((D₁ / 4) / denom₁) ((D₂ / 4) / denom₂)
    have hδ_pos : 0 < δ :=
      lt_min (div_pos (by linarith) hden₁_pos) (div_pos (by linarith) hden₂_pos)
    have hδ_le₁ : δ * denom₁ ≤ D₁ / 4 := (le_div_iff₀ hden₁_pos).mp (min_le_left _ _)
    have hδ_le₂ : δ * denom₂ ≤ D₂ / 4 := (le_div_iff₀ hden₂_pos).mp (min_le_right _ _)
    let q_pt : ℝ × ℝ := P_u + (1 / 2 : ℝ) • dB + δ • n_perp
    have hDetB : det2D dB (q_pt - P_u) = δ * S_sq := by
      dsimp only [q_pt, n_perp, S_sq, det2D]
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have hDetB_pos : 0 < det2D dB (q_pt - P_u) := by
      rw [hDetB]
      exact mul_pos hδ_pos hS_pos
    have hδS_pos : 0 < δ * S_sq := mul_pos hδ_pos hS_pos
    have hq₁_int : q_pt ∈ interior (triHull2D (cut2eLiftTri2D pFund sh₁ sh₂ τ₁ m₁)) := by
      rw [hHull₁]
      have hDetE₁ : det2D (q_pt - P_u) E₁ = (1 / 2 : ℝ) * D₁ + δ * J₁ := by
        dsimp only [q_pt, n_perp, D₁, J₁, det2D]
        simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      have hJ₁_lo : -(δ * |J₁|) ≤ δ * J₁ := by
        have h := mul_le_mul_of_nonneg_left (neg_abs_le J₁) (le_of_lt hδ_pos)
        linarith
      have hJ₁_hi : δ * J₁ ≤ δ * |J₁| :=
        mul_le_mul_of_nonneg_left (le_abs_self J₁) (le_of_lt hδ_pos)
      have hexp₁ : δ * denom₁ = δ * |J₁| + δ * S_sq + δ := by
        dsimp [denom₁]; ring
      refine hTriOpenSub P_u B C₁ q_pt hD₁ ?_ hDetB_pos ?_
      · change 0 < det2D (q_pt - P_u) E₁
        rw [hDetE₁]
        linarith
      · change det2D (q_pt - P_u) E₁ + det2D dB (q_pt - P_u) < D₁
        rw [hDetE₁, hDetB]
        linarith
    have hq₂_int : q_pt ∈ interior (triHull2D (cut2eLiftTri2D pFund sh₁ sh₂ τ₂ m₂)) := by
      rw [hHull₂]
      have hDetE₂ : det2D (q_pt - P_u) E₂ = (1 / 2 : ℝ) * D₂ + δ * J₂ := by
        dsimp only [q_pt, n_perp, D₂, J₂, det2D]
        simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      have hJ₂_lo : -(δ * |J₂|) ≤ δ * J₂ := by
        have h := mul_le_mul_of_nonneg_left (neg_abs_le J₂) (le_of_lt hδ_pos)
        linarith
      have hJ₂_hi : δ * J₂ ≤ δ * |J₂| :=
        mul_le_mul_of_nonneg_left (le_abs_self J₂) (le_of_lt hδ_pos)
      have hexp₂ : δ * denom₂ = δ * |J₂| + δ * S_sq + δ := by
        dsimp [denom₂]; ring
      refine hTriOpenSub P_u B C₂ q_pt hD₂ ?_ hDetB_pos ?_
      · change 0 < det2D (q_pt - P_u) E₂
        rw [hDetE₂]
        linarith
      · change det2D (q_pt - P_u) E₂ + det2D dB (q_pt - P_u) < D₂
        rw [hDetE₂, hDetB]
        linarith
    by_contra hne
    have hne_pair : (τ₁, m₁) ≠ (τ₂, m₂) := fun h => hne (Prod.mk.inj h).1
    exact Set.disjoint_left.mp ((hConf τ₁ hτ₁ m₁ τ₂ hτ₂ m₂).1 hne_pair) hq₁_int hq₂_int
  have hDirNodup : (combDirEdges tris₂).Nodup := by
    have hTris₂_nodup : tris₂.Nodup := List.Nodup.of_map dTriFinset hNodupF₂
    have hAux : ∀ l : List (CombTri N₂), (∀ τ ∈ l, τ ∈ tris₂) → l.Nodup →
        (combDirEdges l).Nodup := by
      intro l hl_sub hl_nd
      induction l with
      | nil => simp [combDirEdges]
      | cons τ tl ih =>
          obtain ⟨hτ_not_tl, htl_nd⟩ := List.nodup_cons.mp hl_nd
          have hτ_mem : τ ∈ tris₂ := hl_sub τ (by simp)
          have htl_sub : ∀ t ∈ tl, t ∈ tris₂ :=
            fun t ht => hl_sub t (List.mem_cons_of_mem _ ht)
          obtain ⟨h12, h23, h31⟩ := hCornersNe τ hτ_mem
          have hThreeNodup : [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)].Nodup := by
            rw [List.nodup_cons, List.nodup_cons, List.nodup_cons]
            refine ⟨?_, ?_, ?_, List.nodup_nil⟩
            · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
              exact ⟨fun h => h12 (Prod.mk.inj h).1, fun h => h31 (Prod.mk.inj h).1.symm⟩
            · simp only [List.mem_cons, List.not_mem_nil, or_false]
              exact fun h => h23 (Prod.mk.inj h).1
            · exact List.not_mem_nil
          change ([(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)] ++ combDirEdges tl).Nodup
          refine List.nodup_append.mpr ⟨hThreeNodup, ih htl_sub htl_nd, ?_⟩
          intro e₁ he₁ e₂ he₂ hEq
          subst hEq
          unfold combDirEdges at he₂
          obtain ⟨τ', hτ'_tl, he₁_τ'⟩ := List.mem_flatMap.mp he₂
          have hτ_eq : τ = τ' :=
            hEdgeUnique τ τ' hτ_mem (htl_sub τ' hτ'_tl) e₁.1 e₁.2 he₁ he₁_τ'
          exact hτ_not_tl (hτ_eq ▸ hτ'_tl)
    exact hAux tris₂ (fun _ h => h) hTris₂_nodup
  exact ⟨hVertsUniv, hSkelConn, hDirNodup⟩


theorem cut2eq_bdry_dir_link_degrees_and_double_count : ∀ (nV : ℕ) (tris : List (CombTri nV)) (cyc_m cyc_p : List (Fin nV)),
      let F_std := tris.map dTriFinset
      let bdryDir := cut2eCycleDirEdges cyc_p ++ (cut2eCycleDirEdges cyc_m).map Prod.swap
      F_std.Nodup →
      (∀ τ ∈ tris, τ.1 ≠ τ.2.1 ∧ τ.2.1 ≠ τ.2.2 ∧ τ.2.2 ≠ τ.1) →
      3 ≤ cyc_m.length →
      3 ≤ cyc_p.length →
      cyc_m.Nodup →
      cyc_p.Nodup →
      (∀ u ∈ cyc_m, u ∉ cyc_p) →
      (combDirEdges tris).Nodup →
      (∃ H : List (Fin nV × Fin nV),
        (combDirEdges tris).Perm (bdryDir ++ H ++ H.map Prod.swap)) →
      (∀ e ∈ bdryDir, e ∈ combDirEdges tris ∧ (e.2, e.1) ∉ combDirEdges tris) ∧
      (∀ e ∈ combDirEdges tris, (e.2, e.1) ∈ combDirEdges tris ↔ e ∉ bdryDir) ∧
      (∀ e : Finset (Fin nV),
        e ∈ surf2BdryEdges nV F_std ↔ ∃ d ∈ bdryDir, e = {d.1, d.2}) ∧
      (∀ v : Fin nV,
        let lkEdges := (F_std.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        ((v ∈ cyc_m ∨ v ∈ cyc_p) →
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ lkVerts,
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
        ((v ∉ cyc_m ∧ v ∉ cyc_p) →
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)) ∧
      2 * ((surf2Edges nV F_std).card : ℤ) =
        3 * (tris.length : ℤ) + (cyc_p.length : ℤ) + (cyc_m.length : ℤ) :=
by
  intro nV tris cyc_m cyc_p F_std bdryDir _hNodupF hCornersNe hLm3 hLp3 hNodup_m hNodup_p
    hDisj_mp hDirNodup hPermEx

  
  have hModSucc : ∀ {L k : ℕ}, 3 ≤ L → k < L →
      (k + 1) % L = if k + 1 < L then k + 1 else 0 := by
    intro L k _hL hk
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have hEq : k + 1 = L := by omega
      rw [hEq, Nat.mod_self]

  have hModPred : ∀ {L k : ℕ}, 3 ≤ L → k < L →
      (k + L - 1) % L = if k = 0 then L - 1 else k - 1 := by
    intro L k hL hk
    split_ifs with hk0
    · subst hk0
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · have hEq : k + L - 1 = (k - 1) + L := by omega
      rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

  have hSuccSuccNe : ∀ {L k : ℕ}, 3 ≤ L → k < L → ((k + 1) % L + 1) % L ≠ k := by
    intro L k hL hk
    have hq : (k + 1) % L < L := Nat.mod_lt _ (by omega)
    rw [hModSucc hL hq, hModSucc hL hk]
    split_ifs <;> omega

  have hPredSuccIff : ∀ {L i k : ℕ}, 3 ≤ L → i < L → k < L →
      ((i + 1) % L = k ↔ i = (k + L - 1) % L) := by
    intro L i k hL hi hk
    rw [hModSucc hL hi, hModPred hL hk]
    split_ifs <;> omega

  have hPredNeSucc : ∀ {L k : ℕ}, 3 ≤ L → k < L → (k + L - 1) % L ≠ (k + 1) % L := by
    intro L k hL hk
    rw [hModPred hL hk, hModSucc hL hk]
    split_ifs <;> omega

  have hCycLen : ∀ (cyc : List (Fin nV)), (cut2eCycleDirEdges cyc).length = cyc.length := by
    intro cyc
    simp [cut2eCycleDirEdges]

  have hCycEnds : ∀ (cyc : List (Fin nV)) (d : Fin nV × Fin nV),
      d ∈ cut2eCycleDirEdges cyc → d.1 ∈ cyc ∧ d.2 ∈ cyc := by
    intro cyc d hd
    unfold cut2eCycleDirEdges at hd
    rcases List.mem_map.mp hd with ⟨i, _, rfl⟩
    exact ⟨List.getElem_mem _, List.getElem_mem _⟩

  have hCycNoRev : ∀ (cyc : List (Fin nV)), 3 ≤ cyc.length → cyc.Nodup →
      ∀ d ∈ cut2eCycleDirEdges cyc, (d.2, d.1) ∉ cut2eCycleDirEdges cyc := by
    intro cyc hL3 hNd d hd hrev
    unfold cut2eCycleDirEdges at hd hrev
    rcases List.mem_map.mp hd with ⟨i, _, hdi⟩
    rcases List.mem_map.mp hrev with ⟨j, _, hdj⟩
    rw [← hdi] at hdj
    dsimp only at hdj
    have h1 : cyc[j.val]'j.isLt =
        cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) :=
      congrArg Prod.fst hdj
    have h2 : cyc[(j.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) =
        cyc[i.val]'i.isLt :=
      congrArg Prod.snd hdj
    have hj_eq : j.val = (i.val + 1) % cyc.length := (hNd.getElem_inj_iff).mp h1
    have hi_eq : (j.val + 1) % cyc.length = i.val := (hNd.getElem_inj_iff).mp h2
    rw [hj_eq] at hi_eq
    exact hSuccSuccNe hL3 i.isLt hi_eq

  have hCycNbrs : ∀ (cyc : List (Fin nV)), 3 ≤ cyc.length → cyc.Nodup →
      ∀ v ∈ cyc, ∃ u₁ u₂ : Fin nV, u₁ ≠ u₂ ∧
        ∀ u : Fin nV, ((v, u) ∈ cut2eCycleDirEdges cyc ∨ (u, v) ∈ cut2eCycleDirEdges cyc) ↔
          (u = u₁ ∨ u = u₂) := by
    intro cyc hL3 hNd v hv
    obtain ⟨k, hk, hvk⟩ := List.mem_iff_getElem.mp hv
    have hL_pos : 0 < cyc.length := by omega
    have hq : (k + 1) % cyc.length < cyc.length := Nat.mod_lt _ hL_pos
    have hp : (k + cyc.length - 1) % cyc.length < cyc.length := Nat.mod_lt _ hL_pos
    let u₁ : Fin nV := cyc[(k + 1) % cyc.length]'hq
    let u₂ : Fin nV := cyc[(k + cyc.length - 1) % cyc.length]'hp
    have hu12_ne : u₁ ≠ u₂ := by
      intro hEq
      have hIdx : (k + 1) % cyc.length = (k + cyc.length - 1) % cyc.length :=
        (hNd.getElem_inj_iff).mp hEq
      exact hPredNeSucc hL3 hk hIdx.symm
    refine ⟨u₁, u₂, hu12_ne, fun u => ?_⟩
    have hOut : (v, u) ∈ cut2eCycleDirEdges cyc ↔ u = u₁ := by
      unfold cut2eCycleDirEdges
      rw [List.mem_map]
      constructor
      · rintro ⟨i, _, hi_eq⟩
        have hi1 : cyc[i.val]'i.isLt = cyc[k]'hk := (congrArg Prod.fst hi_eq).trans hvk.symm
        have hik : i.val = k := (hNd.getElem_inj_iff).mp hi1
        have hi2 : cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) = u :=
          congrArg Prod.snd hi_eq
        rw [← hi2]
        dsimp only [u₁]
        congr 1
        rw [hik]
      · rintro rfl
        refine ⟨⟨k, hk⟩, List.mem_finRange _, ?_⟩
        exact Prod.ext hvk rfl
    have hIn : (u, v) ∈ cut2eCycleDirEdges cyc ↔ u = u₂ := by
      unfold cut2eCycleDirEdges
      rw [List.mem_map]
      constructor
      · rintro ⟨i, _, hi_eq⟩
        have hi2 : cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
            cyc[k]'hk := (congrArg Prod.snd hi_eq).trans hvk.symm
        have hik : (i.val + 1) % cyc.length = k := (hNd.getElem_inj_iff).mp hi2
        have hip : i.val = (k + cyc.length - 1) % cyc.length :=
          (hPredSuccIff hL3 i.isLt hk).mp hik
        have hi1 : cyc[i.val]'i.isLt = u := congrArg Prod.fst hi_eq
        rw [← hi1]
        dsimp only [u₂]
        congr 1
      · rintro rfl
        refine ⟨⟨(k + cyc.length - 1) % cyc.length, hp⟩, List.mem_finRange _, ?_⟩
        have hp_succ : ((k + cyc.length - 1) % cyc.length + 1) % cyc.length = k :=
          (hPredSuccIff hL3 hp hk).mpr rfl
        refine Prod.ext rfl ?_
        have hget : cyc[((k + cyc.length - 1) % cyc.length + 1) % cyc.length]'(Nat.mod_lt _ hL_pos) =
            cyc[k]'hk := by
          congr 1
        exact hget.trans hvk
    rw [hOut, hIn]

  have hMemSwap : ∀ (L : List (Fin nV × Fin nV)) (a b : Fin nV),
      (a, b) ∈ L.map Prod.swap ↔ (b, a) ∈ L := by
    intro L a b
    rw [List.mem_map]
    constructor
    · rintro ⟨⟨x, y⟩, hxy, hEq⟩
      dsimp [Prod.swap] at hEq
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      exact hxy
    · intro hba
      exact ⟨(b, a), hba, rfl⟩

  have hBdryMemIff : ∀ (a b : Fin nV),
      (a, b) ∈ bdryDir ↔ (a, b) ∈ cut2eCycleDirEdges cyc_p ∨ (b, a) ∈ cut2eCycleDirEdges cyc_m := by
    intro a b
    dsimp only [bdryDir]
    rw [List.mem_append, hMemSwap]

  have hBdryLen : bdryDir.length = cyc_p.length + cyc_m.length := by
    dsimp only [bdryDir]
    rw [List.length_append, List.length_map, hCycLen, hCycLen]

  have hBdryNoRev : ∀ e ∈ bdryDir, (e.2, e.1) ∉ bdryDir := by
    rintro ⟨a, b⟩ he hrev
    rw [hBdryMemIff] at he hrev
    rcases he with hp | hm
    · rcases hrev with hp_rev | hm_rev
      · exact hCycNoRev cyc_p hLp3 hNodup_p (a, b) hp hp_rev
      · exact hDisj_mp a (hCycEnds cyc_m (a, b) hm_rev).1 (hCycEnds cyc_p (a, b) hp).1
    · rcases hrev with hp_rev | hm_rev
      · exact hDisj_mp b (hCycEnds cyc_m (b, a) hm).1 (hCycEnds cyc_p (b, a) hp_rev).1
      · exact hCycNoRev cyc_m hLm3 hNodup_m (b, a) hm hm_rev

  have hBdryNbrOn : ∀ v : Fin nV, (v ∈ cyc_m ∨ v ∈ cyc_p) →
      ∃ u₁ u₂ : Fin nV, u₁ ≠ u₂ ∧
        ∀ u : Fin nV, ((v, u) ∈ bdryDir ∨ (u, v) ∈ bdryDir) ↔ (u = u₁ ∨ u = u₂) := by
    intro v hv
    rcases hv with hvm | hvp
    · have hvp_not : v ∉ cyc_p := hDisj_mp v hvm
      obtain ⟨u₁, u₂, hne, hiff⟩ := hCycNbrs cyc_m hLm3 hNodup_m v hvm
      refine ⟨u₁, u₂, hne, fun u => ?_⟩
      rw [hBdryMemIff, hBdryMemIff, ← hiff u]
      have hnp1 : (v, u) ∉ cut2eCycleDirEdges cyc_p :=
        fun h => hvp_not (hCycEnds cyc_p (v, u) h).1
      have hnp2 : (u, v) ∉ cut2eCycleDirEdges cyc_p :=
        fun h => hvp_not (hCycEnds cyc_p (u, v) h).2
      tauto
    · have hvm_not : v ∉ cyc_m := fun h => hDisj_mp v h hvp
      obtain ⟨u₁, u₂, hne, hiff⟩ := hCycNbrs cyc_p hLp3 hNodup_p v hvp
      refine ⟨u₁, u₂, hne, fun u => ?_⟩
      rw [hBdryMemIff, hBdryMemIff, ← hiff u]
      have hnm1 : (u, v) ∉ cut2eCycleDirEdges cyc_m :=
        fun h => hvm_not (hCycEnds cyc_m (u, v) h).2
      have hnm2 : (v, u) ∉ cut2eCycleDirEdges cyc_m :=
        fun h => hvm_not (hCycEnds cyc_m (v, u) h).1
      tauto

  have hBdryNbrOff : ∀ v : Fin nV, (v ∉ cyc_m ∧ v ∉ cyc_p) →
      ∀ u : Fin nV, ¬ ((v, u) ∈ bdryDir ∨ (u, v) ∈ bdryDir) := by
    rintro v ⟨hvm, hvp⟩ u h
    rw [hBdryMemIff, hBdryMemIff] at h
    rcases h with (hp | hm) | (hp | hm)
    · exact hvp (hCycEnds cyc_p (v, u) hp).1
    · exact hvm (hCycEnds cyc_m (u, v) hm).2
    · exact hvp (hCycEnds cyc_p (u, v) hp).2
    · exact hvm (hCycEnds cyc_m (v, u) hm).1

  obtain ⟨H, hPerm⟩ := hPermEx
  have hRhsNd : ((bdryDir ++ H) ++ H.map Prod.swap).Nodup := hPerm.nodup_iff.mp hDirNodup
  obtain ⟨hHalfNd, _hSwapNd, hDisjHalfSwap⟩ := List.nodup_append.mp hRhsNd
  obtain ⟨_hBdryNd, _hHNd, hDisjBH⟩ := List.nodup_append.mp hHalfNd

  have hBdryIn : ∀ e ∈ bdryDir, e ∈ combDirEdges tris ∧ (e.2, e.1) ∉ combDirEdges tris := by
    intro e he
    refine ⟨hPerm.mem_iff.mpr (List.mem_append_left _ (List.mem_append_left _ he)), ?_⟩
    intro hrev
    have hrev_rhs := hPerm.mem_iff.mp hrev
    rw [List.mem_append, List.mem_append] at hrev_rhs
    rcases hrev_rhs with (hb | hh) | hs
    · exact hBdryNoRev e he hb
    · have he_swap : e ∈ H.map Prod.swap := by
        have hEq : Prod.swap (e.2, e.1) = e := Prod.ext rfl rfl
        rw [← hEq]
        exact List.mem_map_of_mem hh
      exact hDisjHalfSwap e (List.mem_append_left _ he) e he_swap rfl
    · rcases List.mem_map.mp hs with ⟨d, hdH, hdEq⟩
      have hd_eq_e : d = e := by
        calc d = Prod.swap (Prod.swap d) := (Prod.swap_swap d).symm
          _ = Prod.swap (e.2, e.1) := by rw [hdEq]
          _ = e := Prod.ext rfl rfl
      rw [hd_eq_e] at hdH
      exact hDisjBH e he e hdH rfl

  have hRevIff : ∀ e ∈ combDirEdges tris, (e.2, e.1) ∈ combDirEdges tris ↔ e ∉ bdryDir := by
    intro e he
    constructor
    · intro hrev heb
      exact (hBdryIn e heb).2 hrev
    · intro he_nb
      have he_rhs := hPerm.mem_iff.mp he
      rw [List.mem_append, List.mem_append] at he_rhs
      rcases he_rhs with (hb | hh) | hs
      · exact absurd hb he_nb
      · have hswap_mem : (e.2, e.1) ∈ H.map Prod.swap := List.mem_map_of_mem hh
        exact hPerm.mem_iff.mpr (List.mem_append_right _ hswap_mem)
      · rcases List.mem_map.mp hs with ⟨d, hdH, hdEq⟩
        have hd_rev : d = (e.2, e.1) := by
          calc d = Prod.swap (Prod.swap d) := (Prod.swap_swap d).symm
            _ = Prod.swap e := by rw [hdEq]
            _ = (e.2, e.1) := rfl
        rw [hd_rev] at hdH
        exact hPerm.mem_iff.mpr (List.mem_append_left _ (List.mem_append_right _ hdH))

  have hOneDirIffB : ∀ x y : Fin nV,
      ((x, y) ∈ combDirEdges tris ∧ (y, x) ∉ combDirEdges tris) ↔ (x, y) ∈ bdryDir := by
    intro x y
    constructor
    · rintro ⟨hxy, hyx⟩
      by_contra hnb
      exact hyx ((hRevIff (x, y) hxy).mpr hnb)
    · intro hxyB
      exact hBdryIn (x, y) hxyB

  
  let tDir : CombTri nV → List (Fin nV × Fin nV) :=
    fun τ => [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)]

  have hSlotNe : ∀ (τ : CombTri nV),
      (τ.1 ≠ τ.2.1 ∧ τ.2.1 ≠ τ.2.2 ∧ τ.2.2 ≠ τ.1) → ∀ d ∈ tDir τ, d.1 ≠ d.2 := by
    rintro τ ⟨h12, h23, h31⟩ d hd
    dsimp only [tDir] at hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact h12
    · exact h23
    · exact h31

  have hSlotSub : ∀ (τ : CombTri nV) (d : Fin nV × Fin nV),
      d ∈ tDir τ → ({d.1, d.2} : Finset (Fin nV)) ⊆ dTriFinset τ := by
    intro τ d hd
    dsimp only [tDir] at hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;>
      simp [dTriFinset, Finset.insert_subset_iff, Finset.singleton_subset_iff]

  have hSubIffSlot : ∀ (τ : CombTri nV),
      (τ.1 ≠ τ.2.1 ∧ τ.2.1 ≠ τ.2.2 ∧ τ.2.2 ≠ τ.1) →
      ∀ a b : Fin nV, a ≠ b →
        (({a, b} : Finset (Fin nV)) ⊆ dTriFinset τ ↔ (a, b) ∈ tDir τ ∨ (b, a) ∈ tDir τ) := by
    intro τ _hNe a b hab
    constructor
    · intro hsub
      have ha : a ∈ dTriFinset τ := hsub (Finset.mem_insert_self a {b})
      have hb : b ∈ dTriFinset τ := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at ha hb
      dsimp only [tDir]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rcases ha with rfl | rfl | rfl <;> rcases hb with hbeq | hbeq | hbeq
      · exact absurd hbeq.symm hab
      · rw [hbeq]; exact Or.inl (Or.inl rfl)
      · rw [hbeq]; exact Or.inr (Or.inr (Or.inr rfl))
      · rw [hbeq]; exact Or.inr (Or.inl rfl)
      · exact absurd hbeq.symm hab
      · rw [hbeq]; exact Or.inl (Or.inr (Or.inl rfl))
      · rw [hbeq]; exact Or.inl (Or.inr (Or.inr rfl))
      · rw [hbeq]; exact Or.inr (Or.inr (Or.inl rfl))
      · exact absurd hbeq.symm hab
    · rintro (hab_s | hba_s)
      · exact hSlotSub τ (a, b) hab_s
      · rw [Finset.pair_comm a b]
        exact hSlotSub τ (b, a) hba_s

  have hSlotNotBoth : ∀ (τ : CombTri nV),
      (τ.1 ≠ τ.2.1 ∧ τ.2.1 ≠ τ.2.2 ∧ τ.2.2 ≠ τ.1) →
      ∀ a b : Fin nV, ¬ ((a, b) ∈ tDir τ ∧ (b, a) ∈ tDir τ) := by
    rintro ⟨x, y, z⟩ ⟨h12, h23, h31⟩ a b ⟨h1, h2⟩
    dsimp only [tDir] at h1 h2
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
    · exact h12 h2a.symm
    · exact h31 h2b.symm
    · exact h23 h2a
    · exact h31 h2a
    · exact h23 h2a.symm
    · exact h12 h2b.symm
    · exact h23 h2b.symm
    · exact h12 h2a
    · exact h31 h2a.symm

  have hDE_ne : ∀ d ∈ combDirEdges tris, d.1 ≠ d.2 := by
    intro d hd
    unfold combDirEdges at hd
    rcases List.mem_flatMap.mp hd with ⟨τ, hτ, hd_slot⟩
    exact hSlotNe τ (hCornersNe τ hτ) d hd_slot

  have hDE_face : ∀ d ∈ combDirEdges tris,
      ∃ f ∈ F_std, ({d.1, d.2} : Finset (Fin nV)) ⊆ f := by
    intro d hd
    unfold combDirEdges at hd
    rcases List.mem_flatMap.mp hd with ⟨τ, hτ, hd_slot⟩
    exact ⟨dTriFinset τ, List.mem_map_of_mem hτ, hSlotSub τ d hd_slot⟩

  have hMultFormula : ∀ (l : List (CombTri nV)),
      (∀ τ ∈ l, τ.1 ≠ τ.2.1 ∧ τ.2.1 ≠ τ.2.2 ∧ τ.2.2 ≠ τ.1) →
      (combDirEdges l).Nodup →
      ∀ a b : Fin nV, a ≠ b →
        ((l.map dTriFinset).filter (fun f => decide (({a, b} : Finset (Fin nV)) ⊆ f))).length =
          (if (a, b) ∈ combDirEdges l then 1 else 0) +
          (if (b, a) ∈ combDirEdges l then 1 else 0) := by
    intro l
    induction l with
    | nil =>
        intro _ _ a b _
        simp [combDirEdges]
    | cons τ ts ih =>
        intro hC hN a b hab
        have hC_τ : τ.1 ≠ τ.2.1 ∧ τ.2.1 ≠ τ.2.2 ∧ τ.2.2 ≠ τ.1 := hC τ List.mem_cons_self
        have hC_ts : ∀ σ ∈ ts, σ.1 ≠ σ.2.1 ∧ σ.2.1 ≠ σ.2.2 ∧ σ.2.2 ≠ σ.1 :=
          fun σ hσ => hC σ (List.mem_cons_of_mem τ hσ)
        have hConsDE : combDirEdges (τ :: ts) = tDir τ ++ combDirEdges ts := rfl
        rw [hConsDE] at hN
        obtain ⟨_hNd_τ, hNd_ts, hDisj_step⟩ := List.nodup_append.mp hN
        have hIH := ih hC_ts hNd_ts a b hab
        rw [List.map_cons, List.filter_cons]
        by_cases hSub : ({a, b} : Finset (Fin nV)) ⊆ dTriFinset τ
        · simp only [hSub, decide_true, ↓reduceIte, List.length_cons, hIH, hConsDE]
          rcases (hSubIffSlot τ hC_τ a b hab).mp hSub with hab_τ | hba_τ
          · have hba_nτ : (b, a) ∉ tDir τ := fun h => hSlotNotBoth τ hC_τ a b ⟨hab_τ, h⟩
            have hab_nts : (a, b) ∉ combDirEdges ts :=
              fun h => hDisj_step (a, b) hab_τ (a, b) h rfl
            have hab_all : (a, b) ∈ tDir τ ++ combDirEdges ts := List.mem_append_left _ hab_τ
            have hba_iff : (b, a) ∈ tDir τ ++ combDirEdges ts ↔ (b, a) ∈ combDirEdges ts := by
              rw [List.mem_append]
              exact ⟨fun h => h.resolve_left hba_nτ, Or.inr⟩
            simp only [hab_nts, hab_all, hba_iff, ↓reduceIte]
            omega
          · have hab_nτ : (a, b) ∉ tDir τ := fun h => hSlotNotBoth τ hC_τ a b ⟨h, hba_τ⟩
            have hba_nts : (b, a) ∉ combDirEdges ts :=
              fun h => hDisj_step (b, a) hba_τ (b, a) h rfl
            have hba_all : (b, a) ∈ tDir τ ++ combDirEdges ts := List.mem_append_left _ hba_τ
            have hab_iff : (a, b) ∈ tDir τ ++ combDirEdges ts ↔ (a, b) ∈ combDirEdges ts := by
              rw [List.mem_append]
              exact ⟨fun h => h.resolve_left hab_nτ, Or.inr⟩
            simp only [hba_nts, hba_all, hab_iff, ↓reduceIte]
        · simp only [hSub, decide_false, Bool.false_eq_true, ↓reduceIte, hIH, hConsDE]
          have hab_nτ : (a, b) ∉ tDir τ :=
            fun h => hSub ((hSubIffSlot τ hC_τ a b hab).mpr (Or.inl h))
          have hba_nτ : (b, a) ∉ tDir τ :=
            fun h => hSub ((hSubIffSlot τ hC_τ a b hab).mpr (Or.inr h))
          have hab_iff : (a, b) ∈ tDir τ ++ combDirEdges ts ↔ (a, b) ∈ combDirEdges ts := by
            rw [List.mem_append]
            exact ⟨fun h => h.resolve_left hab_nτ, Or.inr⟩
          have hba_iff : (b, a) ∈ tDir τ ++ combDirEdges ts ↔ (b, a) ∈ combDirEdges ts := by
            rw [List.mem_append]
            exact ⟨fun h => h.resolve_left hba_nτ, Or.inr⟩
          simp only [hab_iff, hba_iff]

  
  have hBdryEdgesIff : ∀ e : Finset (Fin nV),
      e ∈ surf2BdryEdges nV F_std ↔ ∃ d ∈ bdryDir, e = {d.1, d.2} := by
    intro e
    constructor
    · intro he
      unfold surf2BdryEdges surf2Edges at he
      rcases Finset.mem_filter.mp he with ⟨he_ed, he_len1⟩
      rcases Finset.mem_filter.mp he_ed with ⟨_, he_card2, _⟩
      rcases Finset.card_eq_two.mp he_card2 with ⟨a, b, hab, rfl⟩
      have hMult := hMultFormula tris hCornersNe hDirNodup a b hab
      dsimp only [F_std] at he_len1
      rw [hMult] at he_len1
      by_cases hab_in : (a, b) ∈ combDirEdges tris <;>
        by_cases hba_in : (b, a) ∈ combDirEdges tris
      · simp only [hab_in, hba_in, ↓reduceIte] at he_len1
        omega
      · exact ⟨(a, b), (hOneDirIffB a b).mp ⟨hab_in, hba_in⟩, rfl⟩
      · exact ⟨(b, a), (hOneDirIffB b a).mp ⟨hba_in, hab_in⟩, Finset.pair_comm a b⟩
      · simp only [hab_in, hba_in, ↓reduceIte] at he_len1
        omega
    · rintro ⟨d, hdB, rfl⟩
      obtain ⟨hd_in, hd_nrev⟩ := hBdryIn d hdB
      have hd_ne : d.1 ≠ d.2 := hDE_ne d hd_in
      have hd_edge : ({d.1, d.2} : Finset (Fin nV)) ∈ surf2Edges nV F_std :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hd_ne, hDE_face d hd_in⟩
      refine Finset.mem_filter.mpr ⟨hd_edge, ?_⟩
      have hMult := hMultFormula tris hCornersNe hDirNodup d.1 d.2 hd_ne
      dsimp only [F_std]
      rw [hMult]
      have hd_pair : (d.1, d.2) = d := Prod.ext rfl rfl
      rw [hd_pair]
      simp [hd_in, hd_nrev]

  
  have hLkDegs : ∀ v : Fin nV,
      let lkEdges := (F_std.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      ((v ∈ cyc_m ∨ v ∈ cyc_p) →
        (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
        ∀ u ∈ lkVerts,
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
      ((v ∉ cyc_m ∧ v ∉ cyc_p) →
        ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) := by
    intro v lkEdges lkVerts
    have hLkLenEq : ∀ u : Fin nV, u ≠ v →
        (lkEdges.filter (fun s => decide (u ∈ s))).length =
          (F_std.filter (fun f => decide (({v, u} : Finset (Fin nV)) ⊆ f))).length := by
      intro u huv
      dsimp only [lkEdges]
      rw [List.filter_map, List.length_map, List.filter_filter]
      refine congrArg List.length (List.filter_congr fun f _ => ?_)
      rw [Bool.eq_iff_iff]
      simp [Function.comp, Finset.mem_sdiff, Finset.insert_subset_iff,
        Finset.singleton_subset_iff, huv, and_comm]
    have hLkMemNe : ∀ u ∈ lkVerts, u ≠ v ∧
        ∃ f₀ ∈ F_std, ({v, u} : Finset (Fin nV)) ⊆ f₀ := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨_, s, hs_lk, hu_s⟩
      dsimp only [lkEdges] at hs_lk
      rcases List.mem_map.mp hs_lk with ⟨f₀, hf₀_filt, rfl⟩
      rcases List.mem_filter.mp hf₀_filt with ⟨hf₀_in, hv_dec⟩
      have hv_f₀ : v ∈ f₀ := of_decide_eq_true hv_dec
      rcases Finset.mem_sdiff.mp hu_s with ⟨hu_f₀, huv_s⟩
      have huv : u ≠ v := fun h => huv_s (Finset.mem_singleton.mpr h)
      refine ⟨huv, f₀, hf₀_in, ?_⟩
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨hv_f₀, hu_f₀⟩
    have hLkDeg12 : ∀ u ∈ lkVerts,
        (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
        (lkEdges.filter (fun s => decide (u ∈ s))).length = 2 := by
      intro u hu
      obtain ⟨huv, f₀, hf₀_in, hf₀_sub⟩ := hLkMemNe u hu
      have hPos : 0 < (F_std.filter (fun f => decide (({v, u} : Finset (Fin nV)) ⊆ f))).length :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨hf₀_in, decide_eq_true hf₀_sub⟩)
      have hMult := hMultFormula tris hCornersNe hDirNodup v u huv.symm
      rw [hLkLenEq u huv]
      dsimp only [F_std] at hPos ⊢
      rw [hMult] at hPos ⊢
      split_ifs at hPos ⊢ <;> omega
    have hLkDeg1Iff : ∀ u : Fin nV,
        u ∈ lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1) ↔
          ((v, u) ∈ bdryDir ∨ (u, v) ∈ bdryDir) := by
      intro u
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨hu_lk, hlen1⟩
        obtain ⟨huv, _⟩ := hLkMemNe u hu_lk
        rw [hLkLenEq u huv] at hlen1
        dsimp only [F_std] at hlen1
        rw [hMultFormula tris hCornersNe hDirNodup v u huv.symm] at hlen1
        by_cases hvu : (v, u) ∈ combDirEdges tris <;>
          by_cases huv_in : (u, v) ∈ combDirEdges tris
        · simp only [hvu, huv_in, ↓reduceIte] at hlen1
          omega
        · exact Or.inl ((hOneDirIffB v u).mp ⟨hvu, huv_in⟩)
        · exact Or.inr ((hOneDirIffB u v).mp ⟨huv_in, hvu⟩)
        · simp only [hvu, huv_in, ↓reduceIte] at hlen1
          omega
      · intro hB
        have hHelper : ∀ d : Fin nV × Fin nV, d ∈ bdryDir → ({d.1, d.2} : Finset (Fin nV)) = {v, u} →
            u ∈ lkVerts ∧ (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 := by
          intro d hdB hd_eq
          obtain ⟨hd_in, hd_nrev⟩ := hBdryIn d hdB
          have hd_ne : d.1 ≠ d.2 := hDE_ne d hd_in
          have hcard2 : ({v, u} : Finset (Fin nV)).card = 2 := by
            rw [← hd_eq]
            exact Finset.card_pair hd_ne
          have hv_ne_u : v ≠ u := by
            intro hEq
            rw [hEq, Finset.pair_eq_singleton, Finset.card_singleton] at hcard2
            omega
          obtain ⟨f₀, hf₀_in, hf₀_sub⟩ := hDE_face d hd_in
          rw [hd_eq] at hf₀_sub
          have hv_f₀ : v ∈ f₀ := hf₀_sub (Finset.mem_insert_self v {u})
          have hu_f₀ : u ∈ f₀ := hf₀_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self u))
          have hu_lk : u ∈ lkVerts := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, f₀ \ {v}, ?_, ?_⟩
            · exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hf₀_in, decide_eq_true hv_f₀⟩)
            · exact Finset.mem_sdiff.mpr ⟨hu_f₀, fun h => hv_ne_u (Finset.mem_singleton.mp h).symm⟩
          refine ⟨hu_lk, ?_⟩
          rw [hLkLenEq u hv_ne_u.symm]
          dsimp only [F_std]
          rw [hMultFormula tris hCornersNe hDirNodup v u hv_ne_u]
          have hd_vu : d = (v, u) ∨ d = (u, v) := by
            have h1 : d.1 ∈ ({v, u} : Finset (Fin nV)) := by
              rw [← hd_eq]; exact Finset.mem_insert_self _ _
            have h2 : d.2 ∈ ({v, u} : Finset (Fin nV)) := by
              rw [← hd_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
            rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
            · exact absurd (h1.trans h2.symm) hd_ne
            · exact Or.inl (Prod.ext h1 h2)
            · exact Or.inr (Prod.ext h1 h2)
            · exact absurd (h1.trans h2.symm) hd_ne
          rcases hd_vu with rfl | rfl
          · simp [hd_in, hd_nrev]
          · simp [hd_in, hd_nrev]
        rcases hB with hvuB | huvB
        · exact hHelper (v, u) hvuB rfl
        · exact hHelper (u, v) huvB (Finset.pair_comm u v)
    refine ⟨?_, ?_⟩
    · intro hv
      obtain ⟨u₁, u₂, hu12_ne, hu_iff⟩ := hBdryNbrOn v hv
      refine ⟨?_, hLkDeg12⟩
      have hSetEq :
          lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1) =
            ({u₁, u₂} : Finset (Fin nV)) := by
        ext u
        rw [hLkDeg1Iff u, hu_iff u, Finset.mem_insert, Finset.mem_singleton]
      rw [hSetEq, Finset.card_pair hu12_ne]
    · intro hv_off u hu_lk
      rcases hLkDeg12 u hu_lk with h1 | h2
      · exfalso
        have hu_f : u ∈ lkVerts.filter
            (fun w => (lkEdges.filter (fun s => decide (w ∈ s))).length = 1) :=
          Finset.mem_filter.mpr ⟨hu_lk, h1⟩
        exact hBdryNbrOff v hv_off u ((hLkDeg1Iff u).mp hu_f)
      · exact h2

  
  have hDirLen : ∀ (l : List (CombTri nV)), (combDirEdges l).length = 3 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons τ ts ih =>
        have hCons : combDirEdges (τ :: ts) = tDir τ ++ combDirEdges ts := rfl
        rw [hCons, List.length_append, ih]
        dsimp [tDir]
        omega

  have hPermLen : (combDirEdges tris).length = bdryDir.length + H.length + H.length := by
    rw [hPerm.length_eq, List.length_append, List.length_append, List.length_map]

  let L_half : List (Fin nV × Fin nV) := bdryDir ++ H
  have hHalfMemDE : ∀ d ∈ L_half, d ∈ combDirEdges tris :=
    fun d hd => hPerm.mem_iff.mpr (List.mem_append_left _ hd)

  have hCardBij : L_half.toFinset.card = (surf2Edges nV F_std).card := by
    refine Finset.card_bij (fun (d : Fin nV × Fin nV) _ => ({d.1, d.2} : Finset (Fin nV)))
      ?_ ?_ ?_
    · intro d hd_tf
      have hd_in : d ∈ combDirEdges tris := hHalfMemDE d (List.mem_toFinset.mp hd_tf)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.card_pair (hDE_ne d hd_in), hDE_face d hd_in⟩
    · intro d₁ hd₁_tf d₂ hd₂_tf hPairEq
      have hd₁ : d₁ ∈ L_half := List.mem_toFinset.mp hd₁_tf
      have hd₂ : d₂ ∈ L_half := List.mem_toFinset.mp hd₂_tf
      have hne₁ : d₁.1 ≠ d₁.2 := hDE_ne d₁ (hHalfMemDE d₁ hd₁)
      have hm1 : d₁.1 ∈ ({d₂.1, d₂.2} : Finset (Fin nV)) := by
        rw [← hPairEq]; exact Finset.mem_insert_self _ _
      have hm2 : d₁.2 ∈ ({d₂.1, d₂.2} : Finset (Fin nV)) := by
        rw [← hPairEq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
      rcases hm1 with h11 | h12 <;> rcases hm2 with h21 | h22
      · exact absurd (h11.trans h21.symm) hne₁
      · exact Prod.ext h11 h22
      · exfalso
        have hd₁_rev : d₁ = (d₂.2, d₂.1) := Prod.ext h12 h21
        rcases List.mem_append.mp hd₂ with hd₂_B | hd₂_H
        · have hrev_in : (d₂.2, d₂.1) ∈ combDirEdges tris := by
            rw [← hd₁_rev]; exact hHalfMemDE d₁ hd₁
          exact (hBdryIn d₂ hd₂_B).2 hrev_in
        · have hd₁_swap : d₁ ∈ H.map Prod.swap := by
            rw [hd₁_rev]
            exact List.mem_map_of_mem hd₂_H
          exact hDisjHalfSwap d₁ hd₁ d₁ hd₁_swap rfl
      · exact absurd (h12.trans h22.symm) hne₁
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨_, he_card2, f₀, hf₀_F, he_sub⟩
      rcases Finset.card_eq_two.mp he_card2 with ⟨a, b, hab, rfl⟩
      rcases List.mem_map.mp hf₀_F with ⟨τ, hτ, rfl⟩
      have hSlot := (hSubIffSlot τ (hCornersNe τ hτ) a b hab).mp he_sub
      have hex_d₀ : ∃ d₀ ∈ combDirEdges tris, ({d₀.1, d₀.2} : Finset (Fin nV)) = {a, b} := by
        rcases hSlot with hab_s | hba_s
        · exact ⟨(a, b), List.mem_flatMap.mpr ⟨τ, hτ, hab_s⟩, rfl⟩
        · exact ⟨(b, a), List.mem_flatMap.mpr ⟨τ, hτ, hba_s⟩, Finset.pair_comm b a⟩
      rcases hex_d₀ with ⟨d₀, hd₀_in, hd₀_pair⟩
      have hd₀_rhs := hPerm.mem_iff.mp hd₀_in
      rcases List.mem_append.mp hd₀_rhs with hd₀_half | hd₀_swap
      · exact ⟨d₀, List.mem_toFinset.mpr hd₀_half, hd₀_pair⟩
      · rcases List.mem_map.mp hd₀_swap with ⟨d', hd'_H, hd'_eq⟩
        have hd'_half : d' ∈ L_half := List.mem_append_right _ hd'_H
        refine ⟨d', List.mem_toFinset.mpr hd'_half, ?_⟩
        have hd'_pair : ({d'.1, d'.2} : Finset (Fin nV)) = {d₀.1, d₀.2} := by
          rw [← hd'_eq]
          exact Finset.pair_comm d'.1 d'.2
        exact hd'_pair.trans hd₀_pair

  have hEdgesCard : (surf2Edges nV F_std).card = bdryDir.length + H.length := by
    rw [← hCardBij, List.toFinset_card_of_nodup hHalfNd, List.length_append]

  have hDoubleCnt :
      2 * ((surf2Edges nV F_std).card : ℤ) =
        3 * (tris.length : ℤ) + (cyc_p.length : ℤ) + (cyc_m.length : ℤ) := by
    have hDE3 := hDirLen tris
    omega

  exact ⟨hBdryIn, hRevIff, hBdryEdgesIff, hLkDegs, hDoubleCnt⟩

