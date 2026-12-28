import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part147
import Submission.ConwayDiagram.ZeroHandle.Part148

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem cut2cw_core_and_wall_half_eval {n N₂ : ℕ} (h' : Fin n → ℝ) (c₁ δ : ℝ)
    (vMap : Fin N₂ → Fin n) (p₀ : ℝ × ℝ)
    (us : List (Fin N₂)) (Q_u : List (ℝ × ℝ)) (mBotZOf : Fin N₂ → ℝ)
    (tChainInt : Fin N₂ → List (Fin n × Fin n × Fin n × Fin n))
    (wChainInt : Fin N₂ → List (Fin n))
    (tChainBdry : Fin N₂ → List (Fin n × Fin n × Fin n × Fin n))
    (wChainBdry : Fin N₂ → List (Fin n))
    (u : Fin N₂) (isInt : Bool)
    (lidTris2D : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (D_lid : Set (ℝ × ℝ)) (Ψ_lid : ℝ × ℝ → (Fin n → ℝ)) :
    let C'₂ : Finset (Fin n) := Finset.univ.image vMap
    let wallRecs := cut2cwWallRecords h' c₁ δ C'₂ (vMap u) p₀ vMap us Q_u mBotZOf
      tChainInt wChainInt tChainBdry wChainBdry isInt
    let Ψ_cup := cut2cwCupMap (vMap u) p₀ D_lid Ψ_lid wallRecs
    let cupTets := cut2cwCupTets p₀ lidTris2D wallRecs
    let Cyl_u : Set R3 := {x : R3 | ∃ T ∈ cupTets, x ∈ polyCellSet (tetCell T)}
    Function.Injective vMap →
    3 ≤ us.length →
    us.Nodup →
    u ∉ us →
    ∀ (hlen : Q_u.length = us.length),
    (∀ q ∈ Q_u, q ≠ p₀) →
    Q_u.Nodup →
    (∀ i : Fin us.length, (isInt = true ∨ i.val + 1 < us.length) →
      let B := Q_u[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm)
      let C := Q_u[(i.val + 1) % us.length]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen.symm)
      0 < det2D (B - p₀) (C - p₀)) →
    (∀ i₁ i₂ : Fin us.length,
      (isInt = true ∨ i₁.val + 1 < us.length) →
      (isInt = true ∨ i₂.val + 1 < us.length) →
      let B₁ := Q_u[i₁.val]'(Nat.lt_of_lt_of_eq i₁.isLt hlen.symm)
      let C₁ := Q_u[(i₁.val + 1) % us.length]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i₁.isLt)) hlen.symm)
      let B₂ := Q_u[i₂.val]'(Nat.lt_of_lt_of_eq i₂.isLt hlen.symm)
      let C₂ := Q_u[(i₂.val + 1) % us.length]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i₂.isLt)) hlen.symm)
      triHull2D (p₀, B₁, C₁) ∩ triHull2D (p₀, B₂, C₂) =
        convexHull ℝ (({p₀, B₁, C₁} : Set (ℝ × ℝ)) ∩ {p₀, B₂, C₂})) →
    (∀ T ∈ cupTets,
      0 < tetDet T ∧
      polyCellSet (tetCell T) = convexHull ℝ ({T.1, T.2.1, T.2.2.1, T.2.2.2} : Set R3) ∧
      ∀ x : R3,
        (x ∈ polyCellSet (tetCell T) ↔ ∀ j : Fin 4, 0 ≤ cut2cwTetBary T x j) ∧
        x = cut2cwTetBary T x 0 • T.1 + cut2cwTetBary T x 1 • T.2.1 +
            cut2cwTetBary T x 2 • T.2.2.1 + cut2cwTetBary T x 3 • T.2.2.2) →
    (∀ i : Fin us.length,
      let v := us[i.val]'i.isLt
      let rim_R := if isInt = false ∧ i.val = us.length - 1 then
          cut2cBdryEdgeRimSimps (vMap u) (vMap v) (tChainBdry v) (wChainBdry v)
        else
          ((cut2cIntEdgeRimSimps (vMap u) (vMap v) (tChainInt v) (wChainInt v)).take
            ((wChainInt v).length + 1)).reverse
      let rim_L := if isInt = false ∧ i.val = 0 then
          cut2cBdryEdgeRimSimps (vMap u) (vMap v) (tChainBdry v) (wChainBdry v)
        else
          (cut2cIntEdgeRimSimps (vMap u) (vMap v) (tChainInt v) (wChainInt v)).drop
            (wChainInt v).length
      ((isInt = true ∨ 0 < i.val) → 2 ≤ rim_R.length) ∧
      ((isInt = true ∨ i.val + 1 < us.length) → 2 ≤ rim_L.length)) →
    (∀ rec ∈ wallRecs, Set.EqOn Ψ_cup (cut2cwTetAffEval rec.1 rec.2) (polyCellSet (tetCell rec.1))) →
    (∀ i : Fin us.length, (isInt = true ∨ i.val + 1 < us.length) →
      ∀ hiQ : i.val < Q_u.length, ∀ hjQ : (i.val + 1) % us.length < Q_u.length,
      ∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
        let q := α₀ • p₀ + α₁ • (Q_u[i.val]'hiQ) + α₂ • (Q_u[(i.val + 1) % us.length]'hjQ)
        cut2cMkColPt 0 q ∈ Cyl_u →
        Ψ_cup (cut2cMkColPt 0 q) =
          α₀ • simpBarycenter n {vMap u} +
          α₁ • simpBarycenter n {vMap (us[i.val]'i.isLt)} +
          α₂ • simpBarycenter n
            {vMap (us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))}) ∧
    (∀ i : Fin us.length, ∀ hlen' : Q_u.length = us.length,
      let prev := (i.val + us.length - 1) % us.length
      let next := (i.val + 1) % us.length
      let v := us[i.val]'i.isLt
      let A := Q_u[prev]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen'.symm)
      let B := Q_u[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen'.symm)
      let C := Q_u[next]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen'.symm)
      let m_0 := cut2cMkColPt 0 ((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • B)
      let m_1 := cut2cMkColPt 1 (((p₀.1 + B.1) / 2, mBotZOf v))
      ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ((isInt = true ∨ 0 < i.val) →
          let y_R := us[prev]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
          let c_R := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B
          let rim_R := if isInt = false ∧ i.val = us.length - 1 then
              cut2cBdryEdgeRimSimps (vMap u) (vMap v) (tChainBdry v) (wChainBdry v)
            else
              ((cut2cIntEdgeRimSimps (vMap u) (vMap v) (tChainInt v) (wChainInt v)).take
                ((wChainInt v).length + 1)).reverse
          let pt_R := if s ≤ τ then (1 - τ) • m_0 + (τ - s) • m_1 + s • cut2cMkColPt 1 c_R
            else (1 - s) • m_0 + (s - τ) • cut2cMkColPt 0 c_R + τ • cut2cMkColPt 1 c_R
          pt_R ∈ Cyl_u ∧
          Ψ_cup pt_R = cut2cEvalWallHalf h' c₁ δ C'₂ {vMap u, vMap v} {vMap u, vMap v, vMap y_R} rim_R τ s) ∧
        ((isInt = true ∨ i.val + 1 < us.length) →
          let y_L := us[next]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
          let c_L := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
          let rim_L := if isInt = false ∧ i.val = 0 then
              cut2cBdryEdgeRimSimps (vMap u) (vMap v) (tChainBdry v) (wChainBdry v)
            else
              (cut2cIntEdgeRimSimps (vMap u) (vMap v) (tChainInt v) (wChainInt v)).drop
                (wChainInt v).length
          let pt_L := if s ≤ τ then (1 - τ) • m_0 + (τ - s) • m_1 + s • cut2cMkColPt 1 c_L
            else (1 - s) • m_0 + (s - τ) • cut2cMkColPt 0 c_L + τ • cut2cMkColPt 1 c_L
          pt_L ∈ Cyl_u ∧
          Ψ_cup pt_L = cut2cEvalWallHalf h' c₁ δ C'₂ {vMap u, vMap v} {vMap u, vMap v, vMap y_L} rim_L τ s)) :=
by
  intro C'₂ wallRecs Ψ_cup cupTets Cyl_u
    hvInj hus3 hus_nd hu_not_mem hlen hQ_ne_p0 hQ_nodup
    hSecDet hPrimInter hTetCramer hRimLen hWallEq
  have hWallRecs_def : wallRecs = cut2cwWallRecords h' c₁ δ C'₂ (vMap u) p₀ vMap us Q_u mBotZOf
      tChainInt wChainInt tChainBdry wChainBdry isInt := rfl
  have hPsiCup_def : Ψ_cup = cut2cwCupMap (vMap u) p₀ D_lid Ψ_lid wallRecs := rfl
  have hCupTets_def : cupTets = cut2cwCupTets p₀ lidTris2D wallRecs := rfl
  have hCyl_def : Cyl_u = {x : R3 | ∃ T ∈ cupTets, x ∈ polyCellSet (tetCell T)} := rfl
  clear_value wallRecs Ψ_cup cupTets Cyl_u C'₂

  
  have hMkCol1 : ∀ (τ : ℝ) (p : ℝ × ℝ), (cut2cMkColPt τ p) 1 = τ := by
    intro τ p; simp [cut2cMkColPt, BraidClosure.mkR3]
  have hProjMk : ∀ (τ : ℝ) (p : ℝ × ℝ), cut2cProj02 (cut2cMkColPt τ p) = p := by
    intro τ p; simp [cut2cMkColPt, cut2cProj02, BraidClosure.mkR3]
  have hProjAdd : ∀ (x y : R3), cut2cProj02 (x + y) = cut2cProj02 x + cut2cProj02 y := by
    intro x y; ext <;> simp [cut2cProj02, PiLp.add_apply]
  have hProjSmul : ∀ (c : ℝ) (x : R3), cut2cProj02 (c • x) = c • cut2cProj02 x := by
    intro c x; ext <;> simp [cut2cProj02, PiLp.smul_apply, smul_eq_mul]
  have hCol1Aff : ∀ (p q : ℝ × ℝ) (a b : ℝ), a + b = 1 →
      cut2cMkColPt 1 (a • p + b • q) = a • cut2cMkColPt 1 p + b • cut2cMkColPt 1 q := by
    intro p q a b hab
    ext j
    fin_cases j <;> simp [cut2cMkColPt, BraidClosure.mkR3]
    exact hab.symm
  have hAffEval4 : ∀ (T : Tet3) (W : Fin 4 → (Fin n → ℝ)) (x : R3),
      cut2cwTetAffEval T W x =
        cut2cwTetBary T x 0 • W 0 + cut2cwTetBary T x 1 • W 1 +
        cut2cwTetBary T x 2 • W 2 + cut2cwTetBary T x 3 • W 3 := by
    intro T W x
    unfold cut2cwTetAffEval
    rw [Fin.sum_univ_four]
  have hBarySum : ∀ (T : Tet3), 0 < tetDet T → ∀ (x : R3),
      cut2cwTetBary T x 0 + cut2cwTetBary T x 1 +
      cut2cwTetBary T x 2 + cut2cwTetBary T x 3 = 1 := by
    intro T hDet x
    have hne : tetDet T ≠ 0 := ne_of_gt hDet
    have hnum : tetDet (x, T.2.1, T.2.2.1, T.2.2.2) + tetDet (T.1, x, T.2.2.1, T.2.2.2) +
        tetDet (T.1, T.2.1, x, T.2.2.2) + tetDet (T.1, T.2.1, T.2.2.1, x) = tetDet T := by
      simp only [tetDet, det3Vec, PiLp.sub_apply]
      ring
    simp only [cut2cwTetBary, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    calc tetDet (x, T.2.1, T.2.2.1, T.2.2.2) / tetDet T +
           tetDet (T.1, x, T.2.2.1, T.2.2.2) / tetDet T +
           tetDet (T.1, T.2.1, x, T.2.2.2) / tetDet T +
           tetDet (T.1, T.2.1, T.2.2.1, x) / tetDet T
        = (tetDet (x, T.2.1, T.2.2.1, T.2.2.2) + tetDet (T.1, x, T.2.2.1, T.2.2.2) +
           tetDet (T.1, T.2.1, x, T.2.2.2) + tetDet (T.1, T.2.1, T.2.2.1, x)) / tetDet T := by ring
      _ = tetDet T / tetDet T := by rw [hnum]
      _ = 1 := div_self hne
  have hBaryComb : ∀ (T : Tet3), 0 < tetDet T → ∀ (c₀ c₁ c₂ c₃ : ℝ),
      c₀ + c₁ + c₂ + c₃ = 1 →
      let p := c₀ • T.1 + c₁ • T.2.1 + c₂ • T.2.2.1 + c₃ • T.2.2.2
      cut2cwTetBary T p 0 = c₀ ∧ cut2cwTetBary T p 1 = c₁ ∧
      cut2cwTetBary T p 2 = c₂ ∧ cut2cwTetBary T p 3 = c₃ := by
    intro T hDet c₀ c₁ c₂ c₃ hcsum p
    have hne : tetDet T ≠ 0 := ne_of_gt hDet
    have hc0 : c₀ = 1 - c₁ - c₂ - c₃ := by linarith
    have hn0 : tetDet (p, T.2.1, T.2.2.1, T.2.2.2) = c₀ * tetDet T := by
      dsimp only [p]; rw [hc0]
      simp only [tetDet, det3Vec, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hn1 : tetDet (T.1, p, T.2.2.1, T.2.2.2) = c₁ * tetDet T := by
      dsimp only [p]; rw [hc0]
      simp only [tetDet, det3Vec, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hn2 : tetDet (T.1, T.2.1, p, T.2.2.2) = c₂ * tetDet T := by
      dsimp only [p]; rw [hc0]
      simp only [tetDet, det3Vec, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hn3 : tetDet (T.1, T.2.1, T.2.2.1, p) = c₃ * tetDet T := by
      dsimp only [p]; rw [hc0]
      simp only [tetDet, det3Vec, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · change tetDet (p, T.2.1, T.2.2.1, T.2.2.2) / tetDet T = c₀
      rw [hn0, mul_div_cancel_right₀ _ hne]
    · change tetDet (T.1, p, T.2.2.1, T.2.2.2) / tetDet T = c₁
      rw [hn1, mul_div_cancel_right₀ _ hne]
    · change tetDet (T.1, T.2.1, p, T.2.2.2) / tetDet T = c₂
      rw [hn2, mul_div_cancel_right₀ _ hne]
    · change tetDet (T.1, T.2.1, T.2.2.1, p) / tetDet T = c₃
      rw [hn3, mul_div_cancel_right₀ _ hne]
  have hEvalOnWallRec : ∀ (rec : Cut2CWTetRec n) (c₀ c₁ c₂ c₃ : ℝ),
      rec ∈ wallRecs →
      0 ≤ c₀ → 0 ≤ c₁ → 0 ≤ c₂ → 0 ≤ c₃ →
      c₀ + c₁ + c₂ + c₃ = 1 →
      let p := c₀ • rec.1.1 + c₁ • rec.1.2.1 + c₂ • rec.1.2.2.1 + c₃ • rec.1.2.2.2
      p ∈ Cyl_u ∧ Ψ_cup p = c₀ • rec.2 0 + c₁ • rec.2 1 + c₂ • rec.2 2 + c₃ • rec.2 3 := by
    intro rec c₀ c₁ c₂ c₃ hrec hc0 hc1 hc2 hc3 hcsum p
    have hT_mem : rec.1 ∈ cupTets := by
      rw [hCupTets_def]
      exact List.mem_append_right _ (List.mem_map_of_mem hrec)
    have hDet : 0 < tetDet rec.1 := (hTetCramer rec.1 hT_mem).1
    obtain ⟨hb0, hb1, hb2, hb3⟩ := hBaryComb rec.1 hDet c₀ c₁ c₂ c₃ hcsum
    have hp_cell : p ∈ polyCellSet (tetCell rec.1) := by
      rw [((hTetCramer rec.1 hT_mem).2.2 p).1]
      intro j
      fin_cases j
      · change 0 ≤ cut2cwTetBary rec.1 p 0; linarith
      · change 0 ≤ cut2cwTetBary rec.1 p 1; linarith
      · change 0 ≤ cut2cwTetBary rec.1 p 2; linarith
      · change 0 ≤ cut2cwTetBary rec.1 p 3; linarith
    refine ⟨by rw [hCyl_def]; exact ⟨rec.1, hT_mem, hp_cell⟩, ?_⟩
    rw [hWallEq rec hrec hp_cell, hAffEval4]
    dsimp only [p] at hb0 hb1 hb2 hb3 ⊢
    rw [hb0, hb1, hb2, hb3]

  refine ⟨?_, ?_⟩

  
  
  
  · have hk_pos : 0 < us.length := by omega
    let nextIdx : Fin us.length → Fin us.length := fun s =>
      ⟨(s.val + 1) % us.length, Nat.mod_lt _ hk_pos⟩
    let Q_at : Fin us.length → ℝ × ℝ := fun s =>
      Q_u[s.val]'(Nat.lt_of_lt_of_eq s.isLt hlen.symm)
    let b_u : Fin n → ℝ := simpBarycenter n {vMap u}
    let O₀ : R3 := cut2cMkColPt 0 p₀

    have hCramer2D : ∀ {P E C : ℝ × ℝ} {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ},
        det2D (E - P) (C - P) ≠ 0 →
        a₀ + a₁ + a₂ = 1 → b₀ + b₁ + b₂ = 1 →
        a₀ • P + a₁ • E + a₂ • C = b₀ • P + b₁ • E + b₂ • C →
        a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ := by
      intro P E C a₀ a₁ a₂ b₀ b₁ b₂ hD ha hb hEq
      have he1 : a₀ * P.1 + a₁ * E.1 + a₂ * C.1 = b₀ * P.1 + b₁ * E.1 + b₂ * C.1 := by
        simpa only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] using congrArg Prod.fst hEq
      have he2 : a₀ * P.2 + a₁ * E.2 + a₂ * C.2 = b₀ * P.2 + b₁ * E.2 + b₂ * C.2 := by
        simpa only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] using congrArg Prod.snd hEq
      have hm1 : (a₁ - b₁) * det2D (E - P) (C - P) = 0 := by
        simp only [det2D, Prod.fst_sub, Prod.snd_sub]
        linear_combination (C.2 - P.2) * he1 - (C.1 - P.1) * he2 -
          ((C.2 - P.2) * P.1 - (C.1 - P.1) * P.2) * (ha.trans hb.symm)
      have hm2 : (a₂ - b₂) * det2D (E - P) (C - P) = 0 := by
        simp only [det2D, Prod.fst_sub, Prod.snd_sub]
        linear_combination -(E.2 - P.2) * he1 + (E.1 - P.1) * he2 +
          ((E.2 - P.2) * P.1 - (E.1 - P.1) * P.2) * (ha.trans hb.symm)
      have ha1 : a₁ = b₁ := sub_eq_zero.mp ((mul_eq_zero.mp hm1).resolve_right hD)
      have ha2 : a₂ = b₂ := sub_eq_zero.mp ((mul_eq_zero.mp hm2).resolve_right hD)
      exact ⟨by linarith, ha1, ha2⟩

    have hTriHullMem : ∀ (A B C : ℝ × ℝ) (w₀ w₁ w₂ : ℝ),
        0 ≤ w₀ → 0 ≤ w₁ → 0 ≤ w₂ → w₀ + w₁ + w₂ = 1 →
        w₀ • A + w₁ • B + w₂ • C ∈ triHull2D (A, B, C) := by
      intro A B C w₀ w₁ w₂ hw0 hw1 hw2 hwsum
      change w₀ • A + w₁ • B + w₂ • C ∈ convexHull ℝ ({A, B, C} : Set (ℝ × ℝ))
      have hA : A ∈ convexHull ℝ ({A, B, C} : Set (ℝ × ℝ)) :=
        subset_convexHull ℝ _ (by simp)
      have hB : B ∈ convexHull ℝ ({A, B, C} : Set (ℝ × ℝ)) :=
        subset_convexHull ℝ _ (by simp)
      have hC : C ∈ convexHull ℝ ({A, B, C} : Set (ℝ × ℝ)) :=
        subset_convexHull ℝ _ (by simp)
      by_cases h12 : w₁ + w₂ = 0
      · have hw1_0 : w₁ = 0 := by linarith
        have hw2_0 : w₂ = 0 := by linarith
        have hw0_1 : w₀ = 1 := by linarith
        rw [hw0_1, hw1_0, hw2_0, one_smul, zero_smul, zero_smul, add_zero, add_zero]
        exact hA
      · have h12_pos : 0 < w₁ + w₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12)
        have h12_ne : w₁ + w₂ ≠ 0 := ne_of_gt h12_pos
        let P12 : ℝ × ℝ := (w₁ / (w₁ + w₂)) • B + (w₂ / (w₁ + w₂)) • C
        have hP12 : P12 ∈ convexHull ℝ ({A, B, C} : Set (ℝ × ℝ)) :=
          (convex_convexHull ℝ _) hB hC
            (div_nonneg hw1 (le_of_lt h12_pos))
            (div_nonneg hw2 (le_of_lt h12_pos))
            (by field_simp [h12_ne])
        have hFull : w₀ • A + (w₁ + w₂) • P12 ∈ convexHull ℝ ({A, B, C} : Set (ℝ × ℝ)) :=
          (convex_convexHull ℝ _) hA hP12 hw0 (le_of_lt h12_pos) (by linarith)
        have hEq : w₀ • A + (w₁ + w₂) • P12 = w₀ • A + w₁ • B + w₂ • C := by
          dsimp only [P12]
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
            field_simp [h12_ne] <;> ring
        rwa [← hEq]

    have hPairHullElim : ∀ (A B z : ℝ × ℝ),
        z ∈ convexHull ℝ ({A, B} : Set (ℝ × ℝ)) →
        ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = (1 - t) • A + t • B := by
      intro A B z hz
      let S_seg : Set (ℝ × ℝ) := {w | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ w = (1 - t) • A + t • B}
      have hSub : ({A, B} : Set (ℝ × ℝ)) ⊆ S_seg := by
        intro w hw
        rcases Set.mem_insert_iff.mp hw with rfl | hwB
        · exact ⟨0, le_rfl, zero_le_one, by simp⟩
        · rw [Set.mem_singleton_iff.mp hwB]
          exact ⟨1, zero_le_one, le_rfl, by simp⟩
      have hConv : Convex ℝ S_seg := by
        rintro x ⟨t₁, ht₁0, ht₁1, rfl⟩ y ⟨t₂, ht₂0, ht₂1, rfl⟩ a b ha hb hab
        refine ⟨a * t₁ + b * t₂, by nlinarith, by nlinarith, ?_⟩
        have ha_eq : a = 1 - b := by linarith
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
          rw [ha_eq] <;> ring
      exact convexHull_min hSub hConv hz

    have hBaryPair : ∀ {a b : Fin n}, a ≠ b →
        simpBarycenter n {a, b} =
          (1 / 2 : ℝ) • simpBarycenter n {a} + (1 / 2 : ℝ) • simpBarycenter n {b} := by
      intro a b hab
      have hc2 : ({a, b} : Finset (Fin n)).card = 2 := Finset.card_pair hab
      ext w
      simp only [simpBarycenter, hc2, Finset.card_singleton, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Finset.mem_insert, Finset.mem_singleton]
      by_cases hwa : w = a
      · subst hwa; simp [hab]
      · by_cases hwb : w = b
        · subst hwb; simp [hwa]
        · simp [hwa, hwb]

    have hBaryTriple : ∀ {a b c : Fin n}, a ≠ b → a ≠ c → b ≠ c →
        simpBarycenter n {a, b, c} =
          (1 / 3 : ℝ) • simpBarycenter n {a} + (1 / 3 : ℝ) • simpBarycenter n {b} +
          (1 / 3 : ℝ) • simpBarycenter n {c} := by
      intro a b c hab hac hbc
      have hnot : a ∉ ({b, c} : Finset (Fin n)) := by simp [hab, hac]
      have hc3 : ({a, b, c} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem hnot, Finset.card_pair hbc]
      ext w
      simp only [simpBarycenter, hc3, Finset.card_singleton, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Finset.mem_insert, Finset.mem_singleton]
      by_cases hwa : w = a
      · subst hwa; simp [hab, hac]
      · by_cases hwb : w = b
        · subst hwb; simp [hwa, hbc]
        · by_cases hwc : w = c
          · subst hwc; simp [hwa, hwb]
          · simp [hwa, hwb, hwc]

    have hNextNeSelf : ∀ (s : Fin us.length), s ≠ nextIdx s := by
      intro s hs
      have hval : s.val = (s.val + 1) % us.length := congrArg Fin.val hs
      by_cases hlt : s.val + 1 < us.length
      · rw [Nat.mod_eq_of_lt hlt] at hval; omega
      · have heq : s.val + 1 = us.length := by have := s.isLt; omega
        rw [heq, Nat.mod_self] at hval; omega

    have hNextInj : ∀ {a b : Fin us.length}, nextIdx a = nextIdx b → a = b := by
      intro a b hab
      have hval : (a.val + 1) % us.length = (b.val + 1) % us.length := congrArg Fin.val hab
      have ha_lt := a.isLt
      have hb_lt := b.isLt
      by_cases ha1 : a.val + 1 < us.length
      · rw [Nat.mod_eq_of_lt ha1] at hval
        by_cases hb1 : b.val + 1 < us.length
        · rw [Nat.mod_eq_of_lt hb1] at hval; exact Fin.ext (by omega)
        · have hbk : b.val + 1 = us.length := by omega
          rw [hbk, Nat.mod_self] at hval; omega
      · have hak : a.val + 1 = us.length := by omega
        rw [hak, Nat.mod_self] at hval
        by_cases hb1 : b.val + 1 < us.length
        · rw [Nat.mod_eq_of_lt hb1] at hval; omega
        · exact Fin.ext (by omega)

    have hNoTwoCycle : ∀ {a b : Fin us.length}, nextIdx a = b → nextIdx b ≠ a := by
      intro a b hab hba
      have hv1 : (a.val + 1) % us.length = b.val := congrArg Fin.val hab
      have hv2 : (b.val + 1) % us.length = a.val := congrArg Fin.val hba
      have ha_lt := a.isLt
      have hb_lt := b.isLt
      by_cases ha1 : a.val + 1 < us.length
      · rw [Nat.mod_eq_of_lt ha1] at hv1
        by_cases hb1 : b.val + 1 < us.length
        · rw [Nat.mod_eq_of_lt hb1] at hv2; omega
        · have hbk : b.val + 1 = us.length := by omega
          rw [hbk, Nat.mod_self] at hv2; omega
      · have hak : a.val + 1 = us.length := by omega
        rw [hak, Nat.mod_self] at hv1
        by_cases hb1 : b.val + 1 < us.length
        · rw [Nat.mod_eq_of_lt hb1] at hv2; omega
        · omega

    have hPrevSpec : ∀ (iw : Fin us.length), (isInt = true ∨ 0 < iw.val) →
        let sec : Fin us.length := ⟨(iw.val + us.length - 1) % us.length, Nat.mod_lt _ hk_pos⟩
        (isInt = true ∨ sec.val + 1 < us.length) ∧ nextIdx sec = iw := by
      intro iw hiw sec
      by_cases h0 : iw.val = 0
      · have hInt : isInt = true := hiw.resolve_right (by omega)
        have hsec_val : sec.val = us.length - 1 := by
          dsimp only [sec]
          rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
        refine ⟨Or.inl hInt, Fin.ext ?_⟩
        dsimp only [nextIdx]
        rw [hsec_val, show us.length - 1 + 1 = us.length from by omega, Nat.mod_self, h0]
      · have hpos : 0 < iw.val := Nat.pos_of_ne_zero h0
        have hiw_lt := iw.isLt
        have hsec_val : sec.val = iw.val - 1 := by
          dsimp only [sec]
          rw [show iw.val + us.length - 1 = (iw.val - 1) + us.length from by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        refine ⟨Or.inr (by omega), Fin.ext ?_⟩
        dsimp only [nextIdx]
        rw [hsec_val, show iw.val - 1 + 1 = iw.val from by omega, Nat.mod_eq_of_lt hiw_lt]

    have hSecVertsNe : ∀ (s : Fin us.length),
        vMap u ≠ vMap (us[s.val]'s.isLt) ∧
        vMap u ≠ vMap (us[(nextIdx s).val]'(nextIdx s).isLt) ∧
        vMap (us[s.val]'s.isLt) ≠ vMap (us[(nextIdx s).val]'(nextIdx s).isLt) := by
      intro s
      have hus_inj := List.nodup_iff_injective_getElem.mp hus_nd
      have hu1 : u ≠ us[s.val]'s.isLt := fun h => hu_not_mem (h ▸ List.getElem_mem s.isLt)
      have hu2 : u ≠ us[(nextIdx s).val]'(nextIdx s).isLt :=
        fun h => hu_not_mem (h ▸ List.getElem_mem (nextIdx s).isLt)
      have hs12 : us[s.val]'s.isLt ≠ us[(nextIdx s).val]'(nextIdx s).isLt :=
        fun h => hNextNeSelf s (hus_inj h)
      exact ⟨fun h => hu1 (hvInj h), fun h => hu2 (hvInj h), fun h => hs12 (hvInj h)⟩

    have hQInj : ∀ {a b : Fin us.length}, Q_at a = Q_at b → a = b := by
      intro a b hab
      have haQ : a.val < Q_u.length := Nat.lt_of_lt_of_eq a.isLt hlen.symm
      have hbQ : b.val < Q_u.length := Nat.lt_of_lt_of_eq b.isLt hlen.symm
      have hidx : (⟨a.val, haQ⟩ : Fin Q_u.length) = ⟨b.val, hbQ⟩ :=
        (List.nodup_iff_injective_getElem.mp hQ_nodup) hab
      exact Fin.ext (Fin.mk.inj hidx)

    have hQNeP0 : ∀ (a : Fin us.length), Q_at a ≠ p₀ :=
      fun a => hQ_ne_p0 (Q_at a) (List.getElem_mem _)

    intro i hi_act hiQ hjQ α₀ α₁ α₂ hα₀ hα₁ hα₂ hα_sum q hx_cyl
    let x : R3 := cut2cMkColPt 0 q
    change x ∈ Cyl_u at hx_cyl
    rw [hCyl_def] at hx_cyl
    rcases hx_cyl with ⟨T, hT_cup, hx_cell⟩
    obtain ⟨hDetT, _, hBaryChar⟩ := hTetCramer T hT_cup
    obtain ⟨hx_bary_iff, hx_comb⟩ := hBaryChar x
    have hb_nonneg : ∀ j : Fin 4, 0 ≤ cut2cwTetBary T x j := hx_bary_iff.mp hx_cell
    let b₀ := cut2cwTetBary T x 0
    let b₁ := cut2cwTetBary T x 1
    let b₂ := cut2cwTetBary T x 2
    let b₃ := cut2cwTetBary T x 3
    have hb0 : 0 ≤ b₀ := hb_nonneg 0
    have hb1 : 0 ≤ b₁ := hb_nonneg 1
    have hb2 : 0 ≤ b₂ := hb_nonneg 2
    have hb3 : 0 ≤ b₃ := hb_nonneg 3
    have hb_sum : b₀ + b₁ + b₂ + b₃ = 1 := hBarySum T hDetT x
    change x = b₀ • T.1 + b₁ • T.2.1 + b₂ • T.2.2.1 + b₃ • T.2.2.2 at hx_comb
    have hx1_eq0 : x 1 = 0 := hMkCol1 0 q
    have hx_proj : cut2cProj02 x = q := hProjMk 0 q

    have hq_i : q = α₀ • p₀ + α₁ • Q_at i + α₂ • Q_at (nextIdx i) := rfl

    rw [hCupTets_def] at hT_cup
    unfold cut2cwCupTets at hT_cup
    rcases List.mem_append.mp hT_cup with hT_lid | hT_wall
    · 
      rcases List.mem_map.mp hT_lid with ⟨d, _, rfl⟩
      have hx1_comb : x 1 = b₀ * 0 + b₁ * 1 + b₂ * 1 + b₃ * 1 := by
        have hc1 := congrArg (fun z : R3 => z 1) hx_comb
        simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMkCol1] using hc1
      have hb1_0 : b₁ = 0 := by linarith
      have hb2_0 : b₂ = 0 := by linarith
      have hb3_0 : b₃ = 0 := by linarith
      have hb0_1 : b₀ = 1 := by linarith
      have hx_O0 : x = O₀ := by
        rw [hx_comb, hb0_1, hb1_0, hb2_0, hb3_0]
        simp [O₀]
      have hq_p0 : q = p₀ := by
        rw [← hx_proj, hx_O0]
        exact hProjMk 0 p₀
      have hO0_lid : O₀ ∈ cut2cwLidConeSet p₀ D_lid :=
        ⟨⟨le_of_eq (hMkCol1 0 p₀).symm, by rw [hMkCol1]; exact zero_le_one⟩,
          Or.inl ⟨hMkCol1 0 p₀, hProjMk 0 p₀⟩⟩
      have hPsi_O0 : Ψ_cup O₀ = b_u := by
        have hle0 : O₀ 1 ≤ 0 := le_of_eq (hMkCol1 0 p₀)
        rw [hPsiCup_def]
        simp only [cut2cwCupMap, hO0_lid, ↓reduceIte, cut2cwLidEval, hle0]
        rfl
      have hα_vals : α₀ = 1 ∧ α₁ = 0 ∧ α₂ = 0 := by
        apply hCramer2D (ne_of_gt (hSecDet i hi_act)) hα_sum (by norm_num : (1 : ℝ) + 0 + 0 = 1)
        calc α₀ • p₀ + α₁ • Q_at i + α₂ • Q_at (nextIdx i) = q := hq_i.symm
          _ = p₀ := hq_p0
          _ = (1 : ℝ) • p₀ + (0 : ℝ) • Q_at i + (0 : ℝ) • Q_at (nextIdx i) := by simp
      change Ψ_cup x = _
      rw [hx_O0, hPsi_O0, hα_vals.1, hα_vals.2.1, hα_vals.2.2]
      simp [b_u]

    · 
      rcases List.mem_map.mp hT_wall with ⟨rec, hrec, hrec1⟩
      have hPsi_x : Ψ_cup x = b₀ • rec.2 0 + b₁ • rec.2 1 + b₂ • rec.2 2 + b₃ • rec.2 3 := by
        have hx_rec_cell : x ∈ polyCellSet (tetCell rec.1) := hrec1 ▸ hx_cell
        rw [hWallEq rec hrec hx_rec_cell, hAffEval4]
        dsimp only [b₀, b₁, b₂, b₃]
        cases hrec1
        rfl
      
      have hSecRep : ∃ (sec : Fin us.length),
          (isInt = true ∨ sec.val + 1 < us.length) ∧
          ∃ (β₀ β₁ β₂ : ℝ),
            0 ≤ β₀ ∧ 0 ≤ β₁ ∧ 0 ≤ β₂ ∧ β₀ + β₁ + β₂ = 1 ∧
            q = β₀ • p₀ + β₁ • Q_at sec + β₂ • Q_at (nextIdx sec) ∧
            Ψ_cup x =
              β₀ • b_u +
              β₁ • simpBarycenter n {vMap (us[sec.val]'sec.isLt)} +
              β₂ • simpBarycenter n {vMap (us[(nextIdx sec).val]'(nextIdx sec).isLt)} := by
        rw [hWallRecs_def] at hrec
        unfold cut2cwWallRecords at hrec
        rcases List.mem_flatMap.mp hrec with ⟨iw, _, hrec_iw⟩
        dsimp only at hrec_iw
        have hgetD_iw : Q_u.getD iw.val p₀ = Q_at iw :=
          List.getD_eq_getElem Q_u p₀ (Nat.lt_of_lt_of_eq iw.isLt hlen.symm)
        have hgetD_prev : Q_u.getD ((iw.val + us.length - 1) % us.length) p₀ =
            Q_at ⟨(iw.val + us.length - 1) % us.length, Nat.mod_lt _ hk_pos⟩ :=
          List.getD_eq_getElem Q_u p₀ (Nat.lt_of_lt_of_eq (Nat.mod_lt _ hk_pos) hlen.symm)
        have hgetD_next : Q_u.getD ((iw.val + 1) % us.length) p₀ = Q_at (nextIdx iw) :=
          List.getD_eq_getElem Q_u p₀ (Nat.lt_of_lt_of_eq (Nat.mod_lt _ hk_pos) hlen.symm)
        rcases List.mem_append.mp hrec_iw with hrec_R | hrec_L
        · 
          clear hrec hrec_iw
          by_cases hiw_R : isInt = true ∨ 0 < iw.val
          · simp only [hiw_R, ↓reduceIte] at hrec_R
            let sec : Fin us.length :=
              ⟨(iw.val + us.length - 1) % us.length, Nat.mod_lt _ hk_pos⟩
            obtain ⟨hSec_act, hNextSec⟩ := hPrevSpec iw hiw_R
            obtain ⟨hne_u1, hne_u2, hne_12⟩ := hSecVertsNe sec
            have hus_iw : us[iw.val]'iw.isLt = us[(nextIdx sec).val]'(nextIdx sec).isLt := by
              have hval : iw.val = (nextIdx sec).val := congrArg Fin.val hNextSec.symm
              simp only [hval]
            have hQ_iw : Q_at iw = Q_at (nextIdx sec) :=
              congrArg Q_at hNextSec.symm
            have hb_e_exp : simpBarycenter n {vMap u, vMap (us[iw.val]'iw.isLt)} =
                (1 / 2 : ℝ) • b_u +
                (1 / 2 : ℝ) • simpBarycenter n {vMap (us[(nextIdx sec).val]'(nextIdx sec).isLt)} := by
              rw [hus_iw]
              exact hBaryPair hne_u2
            have hb_fR_exp :
                simpBarycenter n {vMap u, vMap (us[iw.val]'iw.isLt), vMap (us[sec.val]'sec.isLt)} =
                (1 / 3 : ℝ) • b_u +
                (1 / 3 : ℝ) • simpBarycenter n {vMap (us[sec.val]'sec.isLt)} +
                (1 / 3 : ℝ) • simpBarycenter n {vMap (us[(nextIdx sec).val]'(nextIdx sec).isLt)} := by
              rw [hus_iw, hBaryTriple hne_u2 hne_u1 hne_12.symm]
              abel
            rcases List.mem_cons.mp hrec_R with hBase | hRimList
            · 
              subst hBase
              have hx_comb' : x = b₀ • O₀ +
                  b₁ • cut2cMkColPt 0 ((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • Q_at (nextIdx sec)) +
                  b₂ • cut2cMkColPt 0 ((1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • Q_at sec +
                    (1 / 3 : ℝ) • Q_at (nextIdx sec)) +
                  b₃ • cut2cMkColPt 1 ((1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • Q_at sec +
                    (1 / 3 : ℝ) • Q_at (nextIdx sec)) := by
                rw [hx_comb, ← hrec1]
                dsimp only [O₀, sec]
                rw [hgetD_iw, hgetD_prev, hQ_iw]
              have hx1' : x 1 = b₀ * 0 + b₁ * 0 + b₂ * 0 + b₃ * 1 := by
                have hc1 := congrArg (fun z : R3 => z 1) hx_comb'
                simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMkCol1, O₀] using hc1
              have hb3_0 : b₃ = 0 := by linarith
              have hq_exp : q =
                  (b₀ + (1 / 2 : ℝ) * b₁ + (1 / 3 : ℝ) * b₂) • p₀ +
                  ((1 / 3 : ℝ) * b₂) • Q_at sec +
                  ((1 / 2 : ℝ) * b₁ + (1 / 3 : ℝ) * b₂) • Q_at (nextIdx sec) := by
                have hp := congrArg cut2cProj02 hx_comb'
                rw [hx_proj, hb3_0, zero_smul, add_zero] at hp
                simp only [hProjAdd, hProjSmul, hProjMk, O₀] at hp
                rw [hp]
                ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
                  smul_eq_mul] <;> ring
              have hPsi_exp : Ψ_cup x =
                  (b₀ + (1 / 2 : ℝ) * b₁ + (1 / 3 : ℝ) * b₂) • b_u +
                  ((1 / 3 : ℝ) * b₂) • simpBarycenter n {vMap (us[sec.val]'sec.isLt)} +
                  ((1 / 2 : ℝ) * b₁ + (1 / 3 : ℝ) * b₂) •
                    simpBarycenter n {vMap (us[(nextIdx sec).val]'(nextIdx sec).isLt)} := by
                rw [hPsi_x, hb3_0, zero_smul, add_zero]
                simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
                change b₀ • b_u + b₁ • simpBarycenter n {vMap u, vMap (us[iw.val]'iw.isLt)} +
                  b₂ • simpBarycenter n {vMap u, vMap (us[iw.val]'iw.isLt), vMap (us[sec.val]'sec.isLt)} = _
                rw [hb_e_exp, hb_fR_exp]
                ext w; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
              exact ⟨sec, hSec_act,
                b₀ + (1 / 2 : ℝ) * b₁ + (1 / 3 : ℝ) * b₂,
                (1 / 3 : ℝ) * b₂,
                (1 / 2 : ℝ) * b₁ + (1 / 3 : ℝ) * b₂,
                by linarith, by linarith, by linarith, by linarith, hq_exp, hPsi_exp⟩
            · 
              rcases List.mem_map.mp hRimList with ⟨r, _, hRimEq⟩
              subst hRimEq
              have hx1' : x 1 = b₀ * 0 + b₁ * 0 + b₂ * 1 + b₃ * 1 := by
                have hc1 := congrArg (fun z : R3 => z 1) hx_comb
                rw [← hrec1] at hc1
                simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMkCol1] using hc1
              have hb2_0 : b₂ = 0 := by linarith
              have hb3_0 : b₃ = 0 := by linarith
              have hx_comb' : x = b₀ • O₀ +
                  b₁ • cut2cMkColPt 0 ((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • Q_at (nextIdx sec)) := by
                rw [hx_comb, ← hrec1, hb2_0, hb3_0, zero_smul, zero_smul, add_zero, add_zero]
                dsimp only [O₀]
                rw [hgetD_iw, hQ_iw]
              have hq_exp : q =
                  (b₀ + (1 / 2 : ℝ) * b₁) • p₀ +
                  (0 : ℝ) • Q_at sec +
                  ((1 / 2 : ℝ) * b₁) • Q_at (nextIdx sec) := by
                have hp := congrArg cut2cProj02 hx_comb'
                rw [hx_proj] at hp
                simp only [hProjAdd, hProjSmul, hProjMk, O₀] at hp
                rw [hp]
                ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
                  smul_eq_mul] <;> ring
              have hPsi_exp : Ψ_cup x =
                  (b₀ + (1 / 2 : ℝ) * b₁) • b_u +
                  (0 : ℝ) • simpBarycenter n {vMap (us[sec.val]'sec.isLt)} +
                  ((1 / 2 : ℝ) * b₁) •
                    simpBarycenter n {vMap (us[(nextIdx sec).val]'(nextIdx sec).isLt)} := by
                rw [hPsi_x, hb2_0, hb3_0, zero_smul, zero_smul, add_zero, add_zero]
                simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
                change b₀ • b_u + b₁ • simpBarycenter n {vMap u, vMap (us[iw.val]'iw.isLt)} = _
                rw [hb_e_exp]
                ext w; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
              exact ⟨sec, hSec_act,
                b₀ + (1 / 2 : ℝ) * b₁, 0, (1 / 2 : ℝ) * b₁,
                by linarith, le_rfl, by linarith, by linarith, hq_exp, hPsi_exp⟩
          · simp only [hiw_R, ↓reduceIte] at hrec_R
            exact False.elim (List.not_mem_nil hrec_R)
        · 
          clear hrec hrec_iw
          by_cases hiw_L : isInt = true ∨ iw.val + 1 < us.length
          · simp only [hiw_L, ↓reduceIte] at hrec_L
            let sec : Fin us.length := iw
            obtain ⟨hne_u1, hne_u2, hne_12⟩ := hSecVertsNe sec
            have hb_e_exp : simpBarycenter n {vMap u, vMap (us[sec.val]'sec.isLt)} =
                (1 / 2 : ℝ) • b_u +
                (1 / 2 : ℝ) • simpBarycenter n {vMap (us[sec.val]'sec.isLt)} :=
              hBaryPair hne_u1
            have hb_fL_exp :
                simpBarycenter n {vMap u, vMap (us[sec.val]'sec.isLt),
                  vMap (us[(nextIdx sec).val]'(nextIdx sec).isLt)} =
                (1 / 3 : ℝ) • b_u +
                (1 / 3 : ℝ) • simpBarycenter n {vMap (us[sec.val]'sec.isLt)} +
                (1 / 3 : ℝ) • simpBarycenter n {vMap (us[(nextIdx sec).val]'(nextIdx sec).isLt)} :=
              hBaryTriple hne_u1 hne_u2 hne_12
            rcases List.mem_cons.mp hrec_L with hBase | hRimList
            · 
              subst hBase
              have hx_comb' : x = b₀ • O₀ +
                  b₁ • cut2cMkColPt 0 ((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • Q_at sec) +
                  b₂ • cut2cMkColPt 1 ((1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • Q_at sec +
                    (1 / 3 : ℝ) • Q_at (nextIdx sec)) +
                  b₃ • cut2cMkColPt 0 ((1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • Q_at sec +
                    (1 / 3 : ℝ) • Q_at (nextIdx sec)) := by
                rw [hx_comb, ← hrec1]
                dsimp only [O₀, sec]
                rw [hgetD_iw, hgetD_next]
              have hx1' : x 1 = b₀ * 0 + b₁ * 0 + b₂ * 1 + b₃ * 0 := by
                have hc1 := congrArg (fun z : R3 => z 1) hx_comb'
                simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMkCol1, O₀] using hc1
              have hb2_0 : b₂ = 0 := by linarith
              have hq_exp : q =
                  (b₀ + (1 / 2 : ℝ) * b₁ + (1 / 3 : ℝ) * b₃) • p₀ +
                  ((1 / 2 : ℝ) * b₁ + (1 / 3 : ℝ) * b₃) • Q_at sec +
                  ((1 / 3 : ℝ) * b₃) • Q_at (nextIdx sec) := by
                have hp := congrArg cut2cProj02 hx_comb'
                rw [hx_proj, hb2_0, zero_smul, add_zero] at hp
                simp only [hProjAdd, hProjSmul, hProjMk, O₀] at hp
                rw [hp]
                ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
                  smul_eq_mul] <;> ring
              have hPsi_exp : Ψ_cup x =
                  (b₀ + (1 / 2 : ℝ) * b₁ + (1 / 3 : ℝ) * b₃) • b_u +
                  ((1 / 2 : ℝ) * b₁ + (1 / 3 : ℝ) * b₃) •
                    simpBarycenter n {vMap (us[sec.val]'sec.isLt)} +
                  ((1 / 3 : ℝ) * b₃) •
                    simpBarycenter n {vMap (us[(nextIdx sec).val]'(nextIdx sec).isLt)} := by
                rw [hPsi_x, hb2_0, zero_smul, add_zero]
                simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
                change b₀ • b_u + b₁ • simpBarycenter n {vMap u, vMap (us[sec.val]'sec.isLt)} +
                  b₃ • simpBarycenter n {vMap u, vMap (us[sec.val]'sec.isLt),
                    vMap (us[(nextIdx sec).val]'(nextIdx sec).isLt)} = _
                rw [hb_e_exp, hb_fL_exp]
                ext w; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
              exact ⟨sec, hiw_L,
                b₀ + (1 / 2 : ℝ) * b₁ + (1 / 3 : ℝ) * b₃,
                (1 / 2 : ℝ) * b₁ + (1 / 3 : ℝ) * b₃,
                (1 / 3 : ℝ) * b₃,
                by linarith, by linarith, by linarith, by linarith, hq_exp, hPsi_exp⟩
            · 
              rcases List.mem_map.mp hRimList with ⟨r, _, hRimEq⟩
              subst hRimEq
              have hx1' : x 1 = b₀ * 0 + b₁ * 0 + b₂ * 1 + b₃ * 1 := by
                have hc1 := congrArg (fun z : R3 => z 1) hx_comb
                rw [← hrec1] at hc1
                simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMkCol1] using hc1
              have hb2_0 : b₂ = 0 := by linarith
              have hb3_0 : b₃ = 0 := by linarith
              have hx_comb' : x = b₀ • O₀ +
                  b₁ • cut2cMkColPt 0 ((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • Q_at sec) := by
                rw [hx_comb, ← hrec1, hb2_0, hb3_0, zero_smul, zero_smul, add_zero, add_zero]
                dsimp only [O₀, sec]
                rw [hgetD_iw]
              have hq_exp : q =
                  (b₀ + (1 / 2 : ℝ) * b₁) • p₀ +
                  ((1 / 2 : ℝ) * b₁) • Q_at sec +
                  (0 : ℝ) • Q_at (nextIdx sec) := by
                have hp := congrArg cut2cProj02 hx_comb'
                rw [hx_proj] at hp
                simp only [hProjAdd, hProjSmul, hProjMk, O₀] at hp
                rw [hp]
                ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
                  smul_eq_mul] <;> ring
              have hPsi_exp : Ψ_cup x =
                  (b₀ + (1 / 2 : ℝ) * b₁) • b_u +
                  ((1 / 2 : ℝ) * b₁) • simpBarycenter n {vMap (us[sec.val]'sec.isLt)} +
                  (0 : ℝ) •
                    simpBarycenter n {vMap (us[(nextIdx sec).val]'(nextIdx sec).isLt)} := by
                rw [hPsi_x, hb2_0, hb3_0, zero_smul, zero_smul, add_zero, add_zero]
                simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
                change b₀ • b_u + b₁ • simpBarycenter n {vMap u, vMap (us[sec.val]'sec.isLt)} = _
                rw [hb_e_exp]
                ext w; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
              exact ⟨sec, hiw_L,
                b₀ + (1 / 2 : ℝ) * b₁, (1 / 2 : ℝ) * b₁, 0,
                by linarith, by linarith, le_rfl, by linarith, hq_exp, hPsi_exp⟩
          · simp only [hiw_L, ↓reduceIte] at hrec_L
            exact False.elim (List.not_mem_nil hrec_L)

      clear hrec hrec1 hT_wall hPsi_x hx_comb hx_bary_iff hBaryChar hx_cell

      
      rcases hSecRep with ⟨sec, hSec_act, β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβ_sum, hq_sec, hPsi_sec⟩
      change Ψ_cup x =
        α₀ • b_u +
        α₁ • simpBarycenter n {vMap (us[i.val]'i.isLt)} +
        α₂ • simpBarycenter n {vMap (us[(nextIdx i).val]'(nextIdx i).isLt)}
      rw [hPsi_sec]
      by_cases hsec_i : sec = i
      · subst hsec_i
        obtain ⟨rfl, rfl, rfl⟩ :=
          hCramer2D (ne_of_gt (hSecDet sec hSec_act)) hβ_sum hα_sum (hq_sec.symm.trans hq_i)
        rfl
      · have hq_in_inter :
            q ∈ triHull2D (p₀, Q_at sec, Q_at (nextIdx sec)) ∩
                triHull2D (p₀, Q_at i, Q_at (nextIdx i)) :=
          ⟨hq_sec ▸ hTriHullMem p₀ (Q_at sec) (Q_at (nextIdx sec)) β₀ β₁ β₂ hβ₀ hβ₁ hβ₂ hβ_sum,
           hq_i ▸ hTriHullMem p₀ (Q_at i) (Q_at (nextIdx i)) α₀ α₁ α₂ hα₀ hα₁ hα₂ hα_sum⟩
        have hInterEq := hPrimInter sec i hSec_act hi_act
        dsimp only at hInterEq
        change triHull2D (p₀, Q_at sec, Q_at (nextIdx sec)) ∩
            triHull2D (p₀, Q_at i, Q_at (nextIdx i)) =
          convexHull ℝ (({p₀, Q_at sec, Q_at (nextIdx sec)} : Set (ℝ × ℝ)) ∩
            {p₀, Q_at i, Q_at (nextIdx i)}) at hInterEq
        rw [hInterEq] at hq_in_inter
        have hNext_ne_Next : nextIdx sec ≠ nextIdx i := fun h => hsec_i (hNextInj h)
        by_cases hAdj1 : nextIdx sec = i
        · have hNoRev : nextIdx i ≠ sec := hNoTwoCycle hAdj1
          have hSubSet :
              (({p₀, Q_at sec, Q_at (nextIdx sec)} : Set (ℝ × ℝ)) ∩
                {p₀, Q_at i, Q_at (nextIdx i)}) ⊆ {p₀, Q_at i} := by
            rintro z ⟨hz1, hz2⟩
            rcases hz1 with rfl | rfl | hz1c
            · exact Set.mem_insert _ _
            · rcases hz2 with heq | heq | hz2c
              · exact False.elim (hQNeP0 sec heq)
              · exact False.elim (hsec_i (hQInj heq))
              · rw [Set.mem_singleton_iff] at hz2c
                exact False.elim (hNoRev (hQInj hz2c).symm)
            · rw [Set.mem_singleton_iff] at hz1c
              rw [hz1c, hAdj1]
              exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
          obtain ⟨t, _, _, hqt⟩ := hPairHullElim p₀ (Q_at i) q (convexHull_mono hSubSet hq_in_inter)
          have hβ_vals : β₀ = 1 - t ∧ β₁ = 0 ∧ β₂ = t := by
            apply hCramer2D (ne_of_gt (hSecDet sec hSec_act)) hβ_sum (by ring : (1 - t) + 0 + t = 1)
            calc β₀ • p₀ + β₁ • Q_at sec + β₂ • Q_at (nextIdx sec) = q := hq_sec.symm
              _ = (1 - t) • p₀ + t • Q_at i := hqt
              _ = (1 - t) • p₀ + (0 : ℝ) • Q_at sec + t • Q_at (nextIdx sec) := by
                rw [hAdj1]; simp
          have hα_vals : α₀ = 1 - t ∧ α₁ = t ∧ α₂ = 0 := by
            apply hCramer2D (ne_of_gt (hSecDet i hi_act)) hα_sum (by ring : (1 - t) + t + 0 = 1)
            calc α₀ • p₀ + α₁ • Q_at i + α₂ • Q_at (nextIdx i) = q := hq_i.symm
              _ = (1 - t) • p₀ + t • Q_at i := hqt
              _ = (1 - t) • p₀ + t • Q_at i + (0 : ℝ) • Q_at (nextIdx i) := by simp
          have hus_adj : us[(nextIdx sec).val]'(nextIdx sec).isLt = us[i.val]'i.isLt := by
            cases hAdj1; rfl
          rw [hβ_vals.1, hβ_vals.2.1, hβ_vals.2.2, hα_vals.1, hα_vals.2.1, hα_vals.2.2, hus_adj]
          simp
        · by_cases hAdj2 : nextIdx i = sec
          · have hSubSet :
                (({p₀, Q_at sec, Q_at (nextIdx sec)} : Set (ℝ × ℝ)) ∩
                  {p₀, Q_at i, Q_at (nextIdx i)}) ⊆ {p₀, Q_at sec} := by
              rintro z ⟨hz1, hz2⟩
              rcases hz1 with rfl | rfl | hz1c
              · exact Set.mem_insert _ _
              · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
              · rw [Set.mem_singleton_iff] at hz1c
                subst hz1c
                rcases hz2 with heq | heq | hz2c
                · exact False.elim (hQNeP0 (nextIdx sec) heq)
                · exact False.elim (hAdj1 (hQInj heq))
                · rw [Set.mem_singleton_iff] at hz2c
                  exact False.elim (hNext_ne_Next (hQInj hz2c))
            obtain ⟨t, _, _, hqt⟩ :=
              hPairHullElim p₀ (Q_at sec) q (convexHull_mono hSubSet hq_in_inter)
            have hβ_vals : β₀ = 1 - t ∧ β₁ = t ∧ β₂ = 0 := by
              apply hCramer2D (ne_of_gt (hSecDet sec hSec_act)) hβ_sum (by ring : (1 - t) + t + 0 = 1)
              calc β₀ • p₀ + β₁ • Q_at sec + β₂ • Q_at (nextIdx sec) = q := hq_sec.symm
                _ = (1 - t) • p₀ + t • Q_at sec := hqt
                _ = (1 - t) • p₀ + t • Q_at sec + (0 : ℝ) • Q_at (nextIdx sec) := by simp
            have hα_vals : α₀ = 1 - t ∧ α₁ = 0 ∧ α₂ = t := by
              apply hCramer2D (ne_of_gt (hSecDet i hi_act)) hα_sum (by ring : (1 - t) + 0 + t = 1)
              calc α₀ • p₀ + α₁ • Q_at i + α₂ • Q_at (nextIdx i) = q := hq_i.symm
                _ = (1 - t) • p₀ + t • Q_at sec := hqt
                _ = (1 - t) • p₀ + (0 : ℝ) • Q_at i + t • Q_at (nextIdx i) := by
                  rw [hAdj2]; simp
            have hus_adj : us[sec.val]'sec.isLt = us[(nextIdx i).val]'(nextIdx i).isLt := by
              cases hAdj2; rfl
            rw [hβ_vals.1, hβ_vals.2.1, hβ_vals.2.2, hα_vals.1, hα_vals.2.1, hα_vals.2.2, hus_adj]
            simp
          · have hSubSingle :
                (({p₀, Q_at sec, Q_at (nextIdx sec)} : Set (ℝ × ℝ)) ∩
                  {p₀, Q_at i, Q_at (nextIdx i)}) ⊆ {p₀} := by
              rintro z ⟨hz1, hz2⟩
              rcases hz1 with rfl | rfl | hz1c
              · exact Set.mem_singleton _
              · rcases hz2 with heq | heq | hz2c
                · exact False.elim (hQNeP0 sec heq)
                · exact False.elim (hsec_i (hQInj heq))
                · rw [Set.mem_singleton_iff] at hz2c
                  exact False.elim (hAdj2 (hQInj hz2c).symm)
              · rw [Set.mem_singleton_iff] at hz1c
                subst hz1c
                rcases hz2 with heq | heq | hz2c
                · exact False.elim (hQNeP0 (nextIdx sec) heq)
                · exact False.elim (hAdj1 (hQInj heq))
                · rw [Set.mem_singleton_iff] at hz2c
                  exact False.elim (hNext_ne_Next (hQInj hz2c))
            have hq_p0 : q = p₀ := by
              have hmem1 := convexHull_mono hSubSingle hq_in_inter
              rwa [convexHull_singleton, Set.mem_singleton_iff] at hmem1
            have hβ_vals : β₀ = 1 ∧ β₁ = 0 ∧ β₂ = 0 := by
              apply hCramer2D (ne_of_gt (hSecDet sec hSec_act)) hβ_sum (by norm_num : (1 : ℝ) + 0 + 0 = 1)
              calc β₀ • p₀ + β₁ • Q_at sec + β₂ • Q_at (nextIdx sec) = q := hq_sec.symm
                _ = p₀ := hq_p0
                _ = (1 : ℝ) • p₀ + (0 : ℝ) • Q_at sec + (0 : ℝ) • Q_at (nextIdx sec) := by simp
            have hα_vals : α₀ = 1 ∧ α₁ = 0 ∧ α₂ = 0 := by
              apply hCramer2D (ne_of_gt (hSecDet i hi_act)) hα_sum (by norm_num : (1 : ℝ) + 0 + 0 = 1)
              calc α₀ • p₀ + α₁ • Q_at i + α₂ • Q_at (nextIdx i) = q := hq_i.symm
                _ = p₀ := hq_p0
                _ = (1 : ℝ) • p₀ + (0 : ℝ) • Q_at i + (0 : ℝ) • Q_at (nextIdx i) := by simp
            rw [hβ_vals.1, hβ_vals.2.1, hβ_vals.2.2, hα_vals.1, hα_vals.2.1, hα_vals.2.2]
            simp

  
  
  
  · have hInterpStep : ∀ (pts : List (Fin n → ℝ)), 2 ≤ pts.length →
        ∀ (τ s : ℝ), 0 < τ → 0 ≤ s → s ≤ τ →
        ∃ (r : Fin (pts.length - 1)) (α : ℝ),
          0 ≤ α ∧ α ≤ 1 ∧
          (1 - α) * ((r.val : ℝ) / ((pts.length - 1 : ℕ) : ℝ)) +
            α * (((r.val + 1 : ℕ) : ℝ) / ((pts.length - 1 : ℕ) : ℝ)) = s / τ ∧
          cut2cInterpChain pts (s / τ) =
            (1 - α) • (pts[r.val]'(by have := r.isLt; omega)) +
            α • (pts[r.val + 1]'(by have := r.isLt; omega)) := by
      intro pts hpts τ s hτ hs0 hsτ
      let S : ℕ := pts.length - 1
      have hS1 : 1 ≤ S := by dsimp [S]; omega
      have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr (by omega)
      have hS_ne : (S : ℝ) ≠ 0 := ne_of_gt hS_pos
      have hu0 : 0 ≤ s / τ := div_nonneg hs0 (le_of_lt hτ)
      have hu1 : s / τ ≤ 1 := (div_le_one hτ).mpr hsτ
      let scl : ℝ := (S : ℝ) * (s / τ)
      have hscl0 : 0 ≤ scl := mul_nonneg (le_of_lt hS_pos) hu0
      have hsclS : scl ≤ (S : ℝ) := by
        calc scl = (S : ℝ) * (s / τ) := rfl
          _ ≤ (S : ℝ) * 1 := mul_le_mul_of_nonneg_left hu1 (le_of_lt hS_pos)
          _ = (S : ℝ) := mul_one _
      have hclamp : max 0 (min (S : ℝ) scl) = scl := by
        rw [min_eq_right hsclS, max_eq_right hscl0]
      let k : ℕ := min (S - 1) (Int.floor scl).toNat
      have hk_lt : k < S := by dsimp [k]; omega
      let α : ℝ := scl - (k : ℝ)
      have hα_bounds : 0 ≤ α ∧ α ≤ 1 := by
        rcases lt_or_eq_of_le hsτ with hlt | rfl
        · have hu_lt : s / τ < 1 := (div_lt_one hτ).mpr hlt
          have hscl_lt : scl < ((S : ℤ) : ℝ) := by
            push_cast
            calc scl = (S : ℝ) * (s / τ) := rfl
              _ < (S : ℝ) * 1 := mul_lt_mul_of_pos_left hu_lt hS_pos
              _ = (S : ℝ) := mul_one _
          have hfl_lt : Int.floor scl < (S : ℤ) := Int.floor_lt.mpr hscl_lt
          have hfl_nn : 0 ≤ Int.floor scl := Int.floor_nonneg.mpr hscl0
          have htonat_int : ((Int.floor scl).toNat : ℤ) = Int.floor scl :=
            Int.toNat_of_nonneg hfl_nn
          have htonat_le : (Int.floor scl).toNat ≤ S - 1 := by omega
          have hk_eq : k = (Int.floor scl).toNat := Nat.min_eq_right htonat_le
          have hk_real : (k : ℝ) = (Int.floor scl : ℝ) := by
            rw [hk_eq]; exact_mod_cast htonat_int
          dsimp only [α]; rw [hk_real]
          exact ⟨by linarith [Int.floor_le scl], by linarith [Int.lt_floor_add_one scl]⟩
        · have hu_eq : s / s = 1 := div_self (ne_of_gt hτ)
          have hscl_eq : scl = (S : ℝ) := by dsimp [scl]; rw [hu_eq, mul_one]
          have hfl_eq : Int.floor scl = (S : ℤ) := by rw [hscl_eq]; exact Int.floor_natCast S
          have htonat_eq : (Int.floor scl).toNat = S := by rw [hfl_eq]; omega
          have hk_eq : k = S - 1 := by dsimp [k]; rw [htonat_eq]; omega
          have hk_real : (k : ℝ) = (S : ℝ) - 1 := by
            rw [hk_eq, Nat.cast_sub hS1, Nat.cast_one]
          have hα1 : α = 1 := by dsimp [α]; rw [hscl_eq, hk_real]; ring
          rw [hα1]; exact ⟨zero_le_one, le_rfl⟩
      refine ⟨⟨k, hk_lt⟩, α, hα_bounds.1, hα_bounds.2, ?_, ?_⟩
      · dsimp only [α, scl, S] at *
        push_cast
        field_simp [hS_ne]
        ring
      · have hnot_le1 : ¬ pts.length ≤ 1 := by omega
        simp only [cut2cInterpChain, hnot_le1, ↓reduceDIte]
        change (1 - (max 0 (min (S : ℝ) scl) -
            ((min (S - 1) (Int.floor (max 0 (min (S : ℝ) scl))).toNat : ℕ) : ℝ))) •
            pts[min (S - 1) (Int.floor (max 0 (min (S : ℝ) scl))).toNat]'_ +
          (max 0 (min (S : ℝ) scl) -
            ((min (S - 1) (Int.floor (max 0 (min (S : ℝ) scl))).toNat : ℕ) : ℝ)) •
            pts[min (S - 1) (Int.floor (max 0 (min (S : ℝ) scl))).toNat + 1]'_ = _
        simp only [hclamp]
        rfl

    intro i hlen' prev next v A B C m_0 m_1 τ hτ_Icc s hs_Icc
    rcases hτ_Icc with ⟨hτ0, hτ1⟩
    rcases hs_Icc with ⟨hs0, hs1⟩
    let m₁_2d : ℝ × ℝ := (((p₀.1 + B.1) / 2, mBotZOf v))
    have hm1_eq : m_1 = cut2cMkColPt 1 m₁_2d := rfl

    
    have hHalfWallEval : ∀ (y : Fin N₂) (c_2d : ℝ × ℝ) (rim : List (Finset (Fin n))),
        2 ≤ rim.length →
        (∀ (w_M w_C0 w_C1 : ℝ),
          0 ≤ w_M → 0 ≤ w_C0 → 0 ≤ w_C1 → w_M + w_C0 + w_C1 = 1 →
          let p := w_M • m_0 + w_C0 • cut2cMkColPt 0 c_2d + w_C1 • cut2cMkColPt 1 c_2d
          p ∈ Cyl_u ∧
          Ψ_cup p =
            w_M • simpBarycenter n {vMap u, vMap v} +
            w_C0 • simpBarycenter n {vMap u, vMap v, vMap y} +
            w_C1 • cut2cFlagPt n h' c₁ δ C'₂ (rim.getLastD {vMap u, vMap v, vMap y})) →
        (∀ (r : Fin (rim.length - 1)) (w_M w_Q0 w_Q1 : ℝ),
          0 ≤ w_M → 0 ≤ w_Q0 → 0 ≤ w_Q1 → w_M + w_Q0 + w_Q1 = 1 →
          let s₀ : ℝ := (r.val : ℝ) / ((rim.length - 1 : ℕ) : ℝ)
          let s₁ : ℝ := ((r.val + 1 : ℕ) : ℝ) / ((rim.length - 1 : ℕ) : ℝ)
          let Q₀ := cut2cMkColPt 1 ((1 - s₀) • m₁_2d + s₀ • c_2d)
          let Q₁ := cut2cMkColPt 1 ((1 - s₁) • m₁_2d + s₁ • c_2d)
          let w₀ := cut2cFlagPt n h' c₁ δ C'₂ (rim[r.val]'(by have := r.isLt; omega))
          let w₁ := cut2cFlagPt n h' c₁ δ C'₂ (rim[r.val + 1]'(by have := r.isLt; omega))
          let p := w_M • m_0 + w_Q0 • Q₀ + w_Q1 • Q₁
          p ∈ Cyl_u ∧
          Ψ_cup p = w_M • simpBarycenter n {vMap u, vMap v} + w_Q0 • w₀ + w_Q1 • w₁) →
        let pt := if s ≤ τ then (1 - τ) • m_0 + (τ - s) • m_1 + s • cut2cMkColPt 1 c_2d
          else (1 - s) • m_0 + (s - τ) • cut2cMkColPt 0 c_2d + τ • cut2cMkColPt 1 c_2d
        pt ∈ Cyl_u ∧
        Ψ_cup pt = cut2cEvalWallHalf h' c₁ δ C'₂ {vMap u, vMap v} {vMap u, vMap v, vMap y} rim τ s := by
      intro y c_2d rim hrim2 hBaseEval hRimEval pt
      by_cases hs_le_τ : s ≤ τ
      · have hpt_eq : pt = (1 - τ) • m_0 + (τ - s) • m_1 + s • cut2cMkColPt 1 c_2d := by
          dsimp only [pt]; simp only [hs_le_τ, ↓reduceIte]
        rcases eq_or_lt_of_le hτ0 with hτ_zero | hτ_pos
        · 
          have hτ_eq0 : τ = 0 := hτ_zero.symm
          have hs_eq0 : s = 0 := by linarith
          have hpt_m0 : pt = (1 : ℝ) • m_0 + (0 : ℝ) • cut2cMkColPt 0 c_2d +
              (0 : ℝ) • cut2cMkColPt 1 c_2d := by
            rw [hpt_eq, hτ_eq0, hs_eq0]; simp
          obtain ⟨hmem, heval⟩ := hBaseEval 1 0 0 zero_le_one le_rfl le_rfl (by norm_num)
          rw [hpt_m0]
          refine ⟨hmem, ?_⟩
          rw [heval, hτ_eq0, hs_eq0]
          unfold cut2cEvalWallHalf
          simp
        · 
          have hnot_max0 : ¬ max τ s ≤ 0 := by
            have : 0 < max τ s := lt_of_lt_of_le hτ_pos (le_max_left _ _)
            linarith
          let rimVecs := rim.map (cut2cFlagPt n h' c₁ δ C'₂)
          have hrv_len : rimVecs.length = rim.length := List.length_map _
          have hrv2 : 2 ≤ rimVecs.length := by omega
          obtain ⟨r_rv, α, hα0, hα1, hs_lin, hchain_eq⟩ :=
            hInterpStep rimVecs hrv2 τ s hτ_pos hs0 hs_le_τ
          let r : Fin (rim.length - 1) := ⟨r_rv.val, by have := r_rv.isLt; omega⟩
          have hr_val : r_rv.val = r.val := rfl
          let s₀ : ℝ := (r.val : ℝ) / ((rim.length - 1 : ℕ) : ℝ)
          let s₁ : ℝ := ((r.val + 1 : ℕ) : ℝ) / ((rim.length - 1 : ℕ) : ℝ)
          have hs_lin' : (1 - α) * s₀ + α * s₁ = s / τ := by
            simpa only [hrv_len, hr_val] using hs_lin
          have hτ_ne : τ ≠ 0 := ne_of_gt hτ_pos
          have hw_s : τ * (1 - α) * s₀ + τ * α * s₁ = s := by
            calc τ * (1 - α) * s₀ + τ * α * s₁
                = τ * ((1 - α) * s₀ + α * s₁) := by ring
              _ = τ * (s / τ) := by rw [hs_lin']
              _ = s := mul_div_cancel₀ s hτ_ne
          have hw_τs : τ * (1 - α) * (1 - s₀) + τ * α * (1 - s₁) = τ - s := by
            linear_combination -hw_s
          let Q₀ := cut2cMkColPt 1 ((1 - s₀) • m₁_2d + s₀ • c_2d)
          let Q₁ := cut2cMkColPt 1 ((1 - s₁) • m₁_2d + s₁ • c_2d)
          have hQ0_aff : Q₀ = (1 - s₀) • m_1 + s₀ • cut2cMkColPt 1 c_2d :=
            hCol1Aff m₁_2d c_2d (1 - s₀) s₀ (by ring)
          have hQ1_aff : Q₁ = (1 - s₁) • m_1 + s₁ • cut2cMkColPt 1 c_2d :=
            hCol1Aff m₁_2d c_2d (1 - s₁) s₁ (by ring)
          have hpt_rim : pt = (1 - τ) • m_0 + (τ * (1 - α)) • Q₀ + (τ * α) • Q₁ := by
            rw [hpt_eq, hQ0_aff, hQ1_aff]
            ext j
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            linear_combination -(hw_τs * m_1 j) - (hw_s * (cut2cMkColPt 1 c_2d) j)
          obtain ⟨hmem, heval⟩ := hRimEval r (1 - τ) (τ * (1 - α)) (τ * α)
            (by linarith) (mul_nonneg hτ0 (by linarith)) (mul_nonneg hτ0 hα0) (by ring)
          rw [hpt_rim]
          refine ⟨hmem, ?_⟩
          rw [heval]
          simp only [cut2cEvalWallHalf, hnot_max0, hs_le_τ, ↓reduceIte]
          change (1 - τ) • simpBarycenter n {vMap u, vMap v} +
              (τ * (1 - α)) • cut2cFlagPt n h' c₁ δ C'₂ (rim[r.val]'(by have := r.isLt; omega)) +
              (τ * α) • cut2cFlagPt n h' c₁ δ C'₂ (rim[r.val + 1]'(by have := r.isLt; omega)) =
            (1 - τ) • simpBarycenter n {vMap u, vMap v} +
              τ • cut2cInterpChain rimVecs (s / τ)
          rw [hchain_eq]
          have hget0 : rimVecs[r_rv.val]'(by have := r_rv.isLt; omega) =
              cut2cFlagPt n h' c₁ δ C'₂ (rim[r.val]'(by have := r.isLt; omega)) := by
            simp [rimVecs, hr_val]
          have hget1 : rimVecs[r_rv.val + 1]'(by have := r_rv.isLt; omega) =
              cut2cFlagPt n h' c₁ δ C'₂ (rim[r.val + 1]'(by have := r.isLt; omega)) := by
            simp [rimVecs, hr_val]
          rw [hget0, hget1]
          ext w; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      · 
        have hτ_lt_s : τ < s := lt_of_not_ge hs_le_τ
        have hs_pos : 0 < s := lt_of_le_of_lt hτ0 hτ_lt_s
        have hnot_max0 : ¬ max τ s ≤ 0 := by
          have : 0 < max τ s := lt_of_lt_of_le hs_pos (le_max_right _ _)
          linarith
        have hpt_eq : pt = (1 - s) • m_0 + (s - τ) • cut2cMkColPt 0 c_2d +
            τ • cut2cMkColPt 1 c_2d := by
          dsimp only [pt]; simp only [hs_le_τ, ↓reduceIte]
        obtain ⟨hmem, heval⟩ := hBaseEval (1 - s) (s - τ) τ
          (by linarith) (by linarith) hτ0 (by ring)
        rw [hpt_eq]
        refine ⟨hmem, ?_⟩
        rw [heval]
        simp only [cut2cEvalWallHalf, hnot_max0, hs_le_τ, ↓reduceIte]

    
    have hgetD_prev : Q_u.getD ((i.val + us.length - 1) % us.length) p₀ = A :=
      List.getD_eq_getElem Q_u p₀ (Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen'.symm)
    have hgetD_B : Q_u.getD i.val p₀ = B :=
      List.getD_eq_getElem Q_u p₀ (Nat.lt_of_lt_of_eq i.isLt hlen'.symm)
    have hgetD_next : Q_u.getD ((i.val + 1) % us.length) p₀ = C :=
      List.getD_eq_getElem Q_u p₀ (Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen'.symm)
    have hm1_fst : (((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • B).1, mBotZOf (us[i.val]'i.isLt)) = m₁_2d := by
      dsimp only [m₁_2d, v]
      refine Prod.ext ?_ rfl
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      ring

    refine ⟨?_, ?_⟩
    · 
      intro hi_R y_R c_R rim_R pt_R
      have hrim_R2 : 2 ≤ rim_R.length := (hRimLen i).1 hi_R
      apply hHalfWallEval y_R c_R rim_R hrim_R2
      · intro w_M w_C0 w_C1 hwM hw0 hw1 hwsum
        let recBase : Cut2CWTetRec n :=
          ((cut2cMkColPt 0 p₀, m_0, cut2cMkColPt 0 c_R, cut2cMkColPt 1 c_R),
           ![simpBarycenter n {vMap u}, simpBarycenter n {vMap u, vMap v},
             simpBarycenter n {vMap u, vMap v, vMap y_R},
             cut2cFlagPt n h' c₁ δ C'₂ (rim_R.getLastD {vMap u, vMap v, vMap y_R})])
        have hrec_mem : recBase ∈ wallRecs := by
          rw [hWallRecs_def]
          unfold cut2cwWallRecords
          refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩
          dsimp only
          rw [List.mem_append]
          left
          simp only [hi_R, ↓reduceIte, hgetD_B, hgetD_prev]
          exact List.mem_cons_self
        obtain ⟨hmem, heval⟩ := hEvalOnWallRec recBase 0 w_M w_C0 w_C1
          hrec_mem le_rfl hwM hw0 hw1 (by linarith)
        dsimp only [recBase] at hmem heval
        simp only [zero_smul, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] at hmem heval
        exact ⟨hmem, heval⟩
      · intro r w_M w_Q0 w_Q1 hwM hw0 hw1 hwsum s₀ s₁ Q₀ Q₁ w₀ w₁
        let recRim : Cut2CWTetRec n :=
          ((cut2cMkColPt 0 p₀, m_0, Q₁, Q₀),
           ![simpBarycenter n {vMap u}, simpBarycenter n {vMap u, vMap v}, w₁, w₀])
        have hrec_mem : recRim ∈ wallRecs := by
          rw [hWallRecs_def]
          unfold cut2cwWallRecords
          refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩
          dsimp only
          rw [List.mem_append]
          left
          simp only [hi_R, ↓reduceIte, hgetD_B, hgetD_prev, hm1_fst]
          exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩)
        obtain ⟨hmem, heval⟩ := hEvalOnWallRec recRim 0 w_M w_Q1 w_Q0
          hrec_mem le_rfl hwM hw1 hw0 (by linarith)
        dsimp only [recRim] at hmem heval
        simp only [zero_smul, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] at hmem heval
        have hp_swap : w_M • m_0 + w_Q0 • Q₀ + w_Q1 • Q₁ = w_M • m_0 + w_Q1 • Q₁ + w_Q0 • Q₀ := by
          abel
        rw [hp_swap]
        refine ⟨hmem, ?_⟩
        rw [heval]
        abel

    · 
      intro hi_L y_L c_L rim_L pt_L
      have hrim_L2 : 2 ≤ rim_L.length := (hRimLen i).2 hi_L
      apply hHalfWallEval y_L c_L rim_L hrim_L2
      · intro w_M w_C0 w_C1 hwM hw0 hw1 hwsum
        let recBase : Cut2CWTetRec n :=
          ((cut2cMkColPt 0 p₀, m_0, cut2cMkColPt 1 c_L, cut2cMkColPt 0 c_L),
           ![simpBarycenter n {vMap u}, simpBarycenter n {vMap u, vMap v},
             cut2cFlagPt n h' c₁ δ C'₂ (rim_L.getLastD {vMap u, vMap v, vMap y_L}),
             simpBarycenter n {vMap u, vMap v, vMap y_L}])
        have hrec_mem : recBase ∈ wallRecs := by
          rw [hWallRecs_def]
          unfold cut2cwWallRecords
          refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩
          dsimp only
          rw [List.mem_append]
          right
          simp only [hi_L, ↓reduceIte, hgetD_B, hgetD_next]
          exact List.mem_cons_self
        obtain ⟨hmem, heval⟩ := hEvalOnWallRec recBase 0 w_M w_C1 w_C0
          hrec_mem le_rfl hwM hw1 hw0 (by linarith)
        dsimp only [recBase] at hmem heval
        simp only [zero_smul, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] at hmem heval
        have hp_swap :
            w_M • m_0 + w_C0 • cut2cMkColPt 0 c_L + w_C1 • cut2cMkColPt 1 c_L =
            w_M • m_0 + w_C1 • cut2cMkColPt 1 c_L + w_C0 • cut2cMkColPt 0 c_L := by
          abel
        rw [hp_swap]
        refine ⟨hmem, ?_⟩
        rw [heval]
        abel
      · intro r w_M w_Q0 w_Q1 hwM hw0 hw1 hwsum s₀ s₁ Q₀ Q₁ w₀ w₁
        let recRim : Cut2CWTetRec n :=
          ((cut2cMkColPt 0 p₀, m_0, Q₀, Q₁),
           ![simpBarycenter n {vMap u}, simpBarycenter n {vMap u, vMap v}, w₀, w₁])
        have hrec_mem : recRim ∈ wallRecs := by
          rw [hWallRecs_def]
          unfold cut2cwWallRecords
          refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩
          dsimp only
          rw [List.mem_append]
          right
          simp only [hi_L, ↓reduceIte, hgetD_B, hgetD_next, hm1_fst]
          exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩)
        obtain ⟨hmem, heval⟩ := hEvalOnWallRec recRim 0 w_M w_Q0 w_Q1
          hrec_mem le_rfl hwM hw0 hw1 (by linarith)
        dsimp only [recRim] at hmem heval
        simp only [zero_smul, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] at hmem heval
        exact ⟨hmem, heval⟩


theorem cut2cw_cup_seam_gluing_and_eval (K' : ZHCombMan3) (h' : Fin K'.n → ℝ) (c₁ δ : ℝ)
    (N₂ : ℕ) (p₀ : ℝ × ℝ) (vMap : Fin N₂ → Fin K'.n)
    (us : List (Fin N₂)) (Q_u : List (ℝ × ℝ)) (mBotZOf : Fin N₂ → ℝ)
    (tChainInt : Fin N₂ → List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n))
    (wChainInt : Fin N₂ → List (Fin K'.n))
    (tChainBdry : Fin N₂ → List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n))
    (wChainBdry : Fin N₂ → List (Fin K'.n))
    (u : Fin N₂) (b isInt : Bool)
    (lidTris2D : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (Φ_star : ℝ × ℝ → (Fin (cut2cSdCard K') → ℝ)) :
    let C'₂ : Finset (Fin K'.n) := Finset.univ.image vMap
    let D_lid := cut2cwLidSetP0 p₀ us Q_u mBotZOf isInt
    let Ψ_lid : ℝ × ℝ → (Fin K'.n → ℝ) := fun q => cut2cSdWeightedIncl K' h' c₁ δ C'₂ (Φ_star q)
    let wallRecs := cut2cwWallRecords h' c₁ δ C'₂ (vMap u) p₀ vMap us Q_u mBotZOf
      tChainInt wChainInt tChainBdry wChainBdry isInt
    let Ψ_cup := cut2cwCupMap (vMap u) p₀ D_lid Ψ_lid wallRecs
    let cupTets := cut2cwCupTets p₀ lidTris2D wallRecs
    let Cyl_u : Set R3 := {x : R3 | ∃ T ∈ cupTets, x ∈ polyCellSet (tetCell T)}
    0 < δ →
    (∀ t ∈ K'.tets, (zhTetFinset t ∩ C'₂).Nonempty → ∀ w ∈ zhTetFinset t \ C'₂, 3 * δ ≤ |h' w - c₁|) →
    Function.Injective vMap →
    3 ≤ us.length →
    us.Nodup →
    u ∉ us →
    ∀ (hlen : Q_u.length = us.length),
    (∀ q ∈ Q_u, q ≠ p₀) →
    Q_u.Nodup →
    (∀ i : Fin us.length,
      let v := us[i.val]'i.isLt
      let B := Q_u[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm)
      ∃ δ_B : ℝ, |δ_B| < 1 / 64 ∧
        (((p₀.1 + B.1) / 2, mBotZOf v) : ℝ × ℝ) = (1 / 2 - δ_B) • p₀ + (1 / 2 + δ_B) • B) →
    (∀ i : Fin us.length, (isInt = true ∨ i.val + 1 < us.length) →
      let B := Q_u[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm)
      let C := Q_u[(i.val + 1) % us.length]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen.symm)
      0 < det2D (B - p₀) (C - p₀)) →
    (∀ i₁ i₂ : Fin us.length,
      (isInt = true ∨ i₁.val + 1 < us.length) →
      (isInt = true ∨ i₂.val + 1 < us.length) →
      let B₁ := Q_u[i₁.val]'(Nat.lt_of_lt_of_eq i₁.isLt hlen.symm)
      let C₁ := Q_u[(i₁.val + 1) % us.length]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i₁.isLt)) hlen.symm)
      let B₂ := Q_u[i₂.val]'(Nat.lt_of_lt_of_eq i₂.isLt hlen.symm)
      let C₂ := Q_u[(i₂.val + 1) % us.length]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i₂.isLt)) hlen.symm)
      triHull2D (p₀, B₁, C₁) ∩ triHull2D (p₀, B₂, C₂) =
        convexHull ℝ (({p₀, B₁, C₁} : Set (ℝ × ℝ)) ∩ {p₀, B₂, C₂})) →
    D_lid = {q : ℝ × ℝ | ∃ d ∈ lidTris2D, q ∈ triHull2D d} →
    (∀ d ∈ lidTris2D,
      (∃ A : (ℝ × ℝ) →ᵃ[ℝ] (Fin (cut2cSdCard K') → ℝ), Set.EqOn Φ_star A (triHull2D d)) ∧
      (∃ f ∈ cut2cLidTris K' h' c₁ vMap u b, Φ_star '' (triHull2D d) ⊆ simplexCarrier (cut2cSdCard K') f)) →
    Cyl_u = cut2cSlantedCupModelSet p₀ us Q_u mBotZOf isInt →
    (∀ T ∈ cupTets,
      0 < tetDet T ∧
      polyCellSet (tetCell T) = convexHull ℝ ({T.1, T.2.1, T.2.2.1, T.2.2.2} : Set R3) ∧
      ∀ x : R3,
        (x ∈ polyCellSet (tetCell T) ↔ ∀ j : Fin 4, 0 ≤ cut2cwTetBary T x j) ∧
        x = cut2cwTetBary T x 0 • T.1 + cut2cwTetBary T x 1 • T.2.1 +
            cut2cwTetBary T x 2 • T.2.2.1 + cut2cwTetBary T x 3 • T.2.2.2) →
    (∀ i : Fin us.length, (isInt = true ∨ i.val + 1 < us.length) →
      let next := (i.val + 1) % us.length
      let v₁ := us[i.val]'i.isLt
      let v₂ := us[next]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
      let rim_L := if isInt = false ∧ i.val = 0 then
          cut2cBdryEdgeRimSimps (vMap u) (vMap v₁) (tChainBdry v₁) (wChainBdry v₁)
        else
          (cut2cIntEdgeRimSimps (vMap u) (vMap v₁) (tChainInt v₁) (wChainInt v₁)).drop
            (wChainInt v₁).length
      let rim_R_nxt := if isInt = false ∧ next = us.length - 1 then
          cut2cBdryEdgeRimSimps (vMap u) (vMap v₂) (tChainBdry v₂) (wChainBdry v₂)
        else
          ((cut2cIntEdgeRimSimps (vMap u) (vMap v₂) (tChainInt v₂) (wChainInt v₂)).take
            ((wChainInt v₂).length + 1)).reverse
      rim_L.getLastD {vMap u, vMap v₁, vMap v₂} = rim_R_nxt.getLastD {vMap u, vMap v₂, vMap v₁}) →
    (∀ i : Fin us.length,
      let prev := (i.val + us.length - 1) % us.length
      let next := (i.val + 1) % us.length
      let v := us[i.val]'i.isLt
      let A := Q_u.getD prev p₀
      let B := Q_u.getD i.val p₀
      let C := Q_u.getD next p₀
      let m₁_2d : ℝ × ℝ := (((p₀.1 + B.1) / 2), mBotZOf v)
      let c_R := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B
      let c_L := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
      let rim_R := if isInt = false ∧ i.val = us.length - 1 then
          cut2cBdryEdgeRimSimps (vMap u) (vMap v) (tChainBdry v) (wChainBdry v)
        else
          ((cut2cIntEdgeRimSimps (vMap u) (vMap v) (tChainInt v) (wChainInt v)).take
            ((wChainInt v).length + 1)).reverse
      let rim_L := if isInt = false ∧ i.val = 0 then
          cut2cBdryEdgeRimSimps (vMap u) (vMap v) (tChainBdry v) (wChainBdry v)
        else
          (cut2cIntEdgeRimSimps (vMap u) (vMap v) (tChainInt v) (wChainInt v)).drop
            (wChainInt v).length
      ((isInt = true ∨ 0 < i.val) →
        2 ≤ rim_R.length ∧
        (∀ s ∈ rim_R, vMap u ∈ s ∧ (s \ C'₂).Nonempty ∧ ∃ t ∈ K'.tets, s ⊆ zhTetFinset t) ∧
        ∀ (r : Fin (rim_R.length - 1)) (γ : ℝ), γ ∈ Set.Icc (0 : ℝ) 1 →
          let S := rim_R.length - 1
          let s₀ : ℝ := (r.val : ℝ) / (S : ℝ)
          let s₁ : ℝ := ((r.val + 1 : ℕ) : ℝ) / (S : ℝ)
          Ψ_lid ((1 - γ) • ((1 - s₀) • m₁_2d + s₀ • c_R) + γ • ((1 - s₁) • m₁_2d + s₁ • c_R)) =
            (1 - γ) • cut2cFlagPt K'.n h' c₁ δ C'₂ (rim_R[r.val]'(by have := r.isLt; omega)) +
            γ • cut2cFlagPt K'.n h' c₁ δ C'₂ (rim_R[r.val + 1]'(by have := r.isLt; omega))) ∧
      ((isInt = true ∨ i.val + 1 < us.length) →
        2 ≤ rim_L.length ∧
        (∀ s ∈ rim_L, vMap u ∈ s ∧ (s \ C'₂).Nonempty ∧ ∃ t ∈ K'.tets, s ⊆ zhTetFinset t) ∧
        ∀ (r : Fin (rim_L.length - 1)) (γ : ℝ), γ ∈ Set.Icc (0 : ℝ) 1 →
          let S := rim_L.length - 1
          let s₀ : ℝ := (r.val : ℝ) / (S : ℝ)
          let s₁ : ℝ := ((r.val + 1 : ℕ) : ℝ) / (S : ℝ)
          Ψ_lid ((1 - γ) • ((1 - s₀) • m₁_2d + s₀ • c_L) + γ • ((1 - s₁) • m₁_2d + s₁ • c_L)) =
            (1 - γ) • cut2cFlagPt K'.n h' c₁ δ C'₂ (rim_L[r.val]'(by have := r.isLt; omega)) +
            γ • cut2cFlagPt K'.n h' c₁ δ C'₂ (rim_L[r.val + 1]'(by have := r.isLt; omega))) ∧
      ((isInt = true ∨ 0 < i.val) → (isInt = true ∨ i.val + 1 < us.length) →
        ∀ hR : 0 < rim_R.length, ∀ hL : 0 < rim_L.length, rim_R[0]'hR = rim_L[0]'hL)) →
    ContinuousOn Ψ_cup Cyl_u ∧
    (∀ T ∈ cupTets,
      (∃ A : R3 →ᵃ[ℝ] (Fin K'.n → ℝ), Set.EqOn Ψ_cup A (polyCellSet (tetCell T))) ∧
      (∀ x ∈ polyCellSet (tetCell T),
        Ψ_cup x = cut2cwTetAffEval T ![Ψ_cup T.1, Ψ_cup T.2.1, Ψ_cup T.2.2.1, Ψ_cup T.2.2.2] x)) ∧
    (∀ rec ∈ wallRecs, Set.EqOn Ψ_cup (cut2cwTetAffEval rec.1 rec.2) (polyCellSet (tetCell rec.1))) ∧
    (∀ x ∈ Cyl_u, cut2cwTauExt h' c₁ δ C'₂ (Ψ_cup x) = x 1) ∧
    (∀ i : Fin us.length, (isInt = true ∨ i.val + 1 < us.length) →
      ∀ hiQ : i.val < Q_u.length, ∀ hjQ : (i.val + 1) % us.length < Q_u.length,
      ∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
        let q := α₀ • p₀ + α₁ • (Q_u[i.val]'hiQ) + α₂ • (Q_u[(i.val + 1) % us.length]'hjQ)
        cut2cMkColPt 0 q ∈ Cyl_u →
        Ψ_cup (cut2cMkColPt 0 q) =
          α₀ • simpBarycenter K'.n {vMap u} +
          α₁ • simpBarycenter K'.n {vMap (us[i.val]'i.isLt)} +
          α₂ • simpBarycenter K'.n
            {vMap (us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))}) ∧
    (∀ i : Fin us.length, ∀ hlen' : Q_u.length = us.length,
      let prev := (i.val + us.length - 1) % us.length
      let next := (i.val + 1) % us.length
      let v := us[i.val]'i.isLt
      let A := Q_u[prev]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen'.symm)
      let B := Q_u[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen'.symm)
      let C := Q_u[next]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen'.symm)
      let m_0 := cut2cMkColPt 0 ((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • B)
      let m_1 := cut2cMkColPt 1 (((p₀.1 + B.1) / 2, mBotZOf v))
      ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ((isInt = true ∨ 0 < i.val) →
          let y_R := us[prev]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
          let c_R := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B
          let rim_R := if isInt = false ∧ i.val = us.length - 1 then
              cut2cBdryEdgeRimSimps (vMap u) (vMap v) (tChainBdry v) (wChainBdry v)
            else
              ((cut2cIntEdgeRimSimps (vMap u) (vMap v) (tChainInt v) (wChainInt v)).take
                ((wChainInt v).length + 1)).reverse
          let pt_R := if s ≤ τ then (1 - τ) • m_0 + (τ - s) • m_1 + s • cut2cMkColPt 1 c_R
            else (1 - s) • m_0 + (s - τ) • cut2cMkColPt 0 c_R + τ • cut2cMkColPt 1 c_R
          pt_R ∈ Cyl_u ∧
          Ψ_cup pt_R = cut2cEvalWallHalf h' c₁ δ C'₂ {vMap u, vMap v} {vMap u, vMap v, vMap y_R} rim_R τ s) ∧
        ((isInt = true ∨ i.val + 1 < us.length) →
          let y_L := us[next]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
          let c_L := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
          let rim_L := if isInt = false ∧ i.val = 0 then
              cut2cBdryEdgeRimSimps (vMap u) (vMap v) (tChainBdry v) (wChainBdry v)
            else
              (cut2cIntEdgeRimSimps (vMap u) (vMap v) (tChainInt v) (wChainInt v)).drop
                (wChainInt v).length
          let pt_L := if s ≤ τ then (1 - τ) • m_0 + (τ - s) • m_1 + s • cut2cMkColPt 1 c_L
            else (1 - s) • m_0 + (s - τ) • cut2cMkColPt 0 c_L + τ • cut2cMkColPt 1 c_L
          pt_L ∈ Cyl_u ∧
          Ψ_cup pt_L = cut2cEvalWallHalf h' c₁ δ C'₂ {vMap u, vMap v} {vMap u, vMap v, vMap y_L} rim_L τ s)) :=
by
  intro C'₂ D_lid Ψ_lid wallRecs Ψ_cup cupTets Cyl_u
    hDeltaPos hThreeDelta hvInj hus3 hus_nd hu_not_mem hlen hQ_ne_p0 hQ_nodup
    hSlant hSecDet hPrimInter hLidCover hLidTri _hC1 hTetCramer hCornerEq hRimSegs
  have hWallTetCramer : ∀ rec ∈ wallRecs,
      0 < tetDet rec.1 ∧
      ∀ x : R3,
        (x ∈ polyCellSet (tetCell rec.1) ↔ ∀ j : Fin 4, 0 ≤ cut2cwTetBary rec.1 x j) ∧
        x = cut2cwTetBary rec.1 x 0 • rec.1.1 + cut2cwTetBary rec.1 x 1 • rec.1.2.1 +
            cut2cwTetBary rec.1 x 2 • rec.1.2.2.1 + cut2cwTetBary rec.1 x 3 • rec.1.2.2.2 := by
    intro rec hrec
    have hmem : rec.1 ∈ cupTets := List.mem_append_right _ (List.mem_map_of_mem hrec)
    exact ⟨(hTetCramer rec.1 hmem).1, (hTetCramer rec.1 hmem).2.2⟩
  have hWallAux : ∀ rec ∈ wallRecs, ∀ x ∈ polyCellSet (tetCell rec.1),
      cut2cwWallEvalAux (vMap u) x wallRecs = cut2cwTetAffEval rec.1 rec.2 x :=
    (cut2cw_wall_records_pairwise_agree h' c₁ δ C'₂ (vMap u) p₀ vMap us Q_u mBotZOf
      tChainInt wChainInt tChainBdry wChainBdry isInt hus3 hlen hQ_ne_p0 hQ_nodup
      hSlant hSecDet hPrimInter hWallTetCramer hCornerEq
      (fun i => ⟨fun hR => ((hRimSegs i).1 hR).1,
                 fun hL => ((hRimSegs i).2.1 hL).1,
                 (hRimSegs i).2.2⟩)).2
  have hLidWall : ∀ rec ∈ wallRecs,
      ∀ x ∈ cut2cwLidConeSet p₀ D_lid ∩ polyCellSet (tetCell rec.1),
      cut2cwLidEval (vMap u) p₀ Ψ_lid x = cut2cwTetAffEval rec.1 rec.2 x :=
    cut2cw_lid_wall_cone_seam_agree h' c₁ δ C'₂ (vMap u) p₀ vMap us Q_u mBotZOf
      tChainInt wChainInt tChainBdry wChainBdry isInt Ψ_lid hus3 hlen hQ_ne_p0 hQ_nodup
      hSlant hSecDet hPrimInter hWallTetCramer
      (fun i => ⟨fun hR => ⟨((hRimSegs i).1 hR).1, ((hRimSegs i).1 hR).2.2⟩,
                 fun hL => ⟨((hRimSegs i).2.1 hL).1, ((hRimSegs i).2.1 hL).2.2⟩⟩)
  have hWallEq : ∀ rec ∈ wallRecs,
      Set.EqOn Ψ_cup (cut2cwTetAffEval rec.1 rec.2) (polyCellSet (tetCell rec.1)) := by
    intro rec hrec x hx
    dsimp only [Ψ_cup, cut2cwCupMap]
    split_ifs with hx_lid
    · exact hLidWall rec hrec x ⟨hx_lid, hx⟩
    · exact hWallAux rec hrec x hx
  obtain ⟨hC4, hC6_and_bary, hTauEq⟩ :=
    cut2cw_lid_affinity_cont_and_tau_eval K' h' c₁ δ N₂ p₀ vMap us Q_u mBotZOf
      tChainInt wChainInt tChainBdry wChainBdry u b isInt lidTris2D Φ_star
      hDeltaPos hThreeDelta hLidCover hLidTri hTetCramer
      (fun i => ⟨fun hR => ⟨((hRimSegs i).1 hR).1, ((hRimSegs i).1 hR).2.1⟩,
                 fun hL => ⟨((hRimSegs i).2.1 hL).1, ((hRimSegs i).2.1 hL).2.1⟩⟩)
      hWallEq
  obtain ⟨hC9, hC10⟩ :=
    cut2cw_core_and_wall_half_eval h' c₁ δ vMap p₀ us Q_u mBotZOf
      tChainInt wChainInt tChainBdry wChainBdry u isInt lidTris2D D_lid Ψ_lid
      hvInj hus3 hus_nd hu_not_mem hlen hQ_ne_p0 hQ_nodup hSecDet hPrimInter hTetCramer
      (fun i => ⟨fun hR => ((hRimSegs i).1 hR).1,
                 fun hL => ((hRimSegs i).2.1 hL).1⟩)
      hWallEq
  exact ⟨hC4, hC6_and_bary, hWallEq, hTauEq, hC9, hC10⟩


theorem cut2cw_bdry_seam_circle_eval (K' : ZHCombMan3) (T_K'_m T_K'_p : Set (Fin K'.n → ℝ))
    (h' : Fin K'.n → ℝ) (ψ' y₂' : (Fin K'.n → ℝ) → AddCircle (1 : ℝ))
    (c₁ δ s₂ : ℝ) (N₂ : ℕ) (tris₂ : List (CombTri N₂)) (cyc₂_m cyc₂_p : List (Fin N₂))
    (pFund : Fin N₂ → ℝ × ℝ) (sh₁ sh₂ : CombTri N₂ → ℤ) (vMap : Fin N₂ → Fin K'.n)
    (usOf : Fin N₂ → List (Fin N₂)) (shOf : (u : Fin N₂) → Fin (usOf u).length → ℤ)
    (mBotZ : Fin N₂ → Fin N₂ → Bool → ℝ) (pVertZ : Fin N₂ → Fin K'.n → ℝ)
    (qCtrOf : Fin N₂ → Bool → ℝ × ℝ)
    (tChainInt : Fin N₂ → Fin N₂ → Bool → List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n))
    (wChainInt : Fin N₂ → Fin N₂ → Bool → List (Fin K'.n))
    (tChainBdry : Fin N₂ → Fin N₂ → Bool → List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n))
    (wChainBdry : Fin N₂ → Fin N₂ → Bool → List (Fin K'.n))
    (bChainOf : Fin N₂ → Bool → List (Fin K'.n))
    (u : Fin N₂) (b : Bool)
    (lidTris2D : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (Φ_star : ℝ × ℝ → (Fin (cut2cSdCard K') → ℝ)) :
    let C'₂ : Finset (Fin K'.n) := Finset.univ.image vMap
    let us := usOf u
    let p₀ := pFund u
    let Q_u := List.ofFn (fun i : Fin us.length =>
      cut2eAddZ1 (pFund (us[i.val]'i.isLt)) (shOf u i))
    let isInt := decide (u ∉ cyc₂_m ∧ u ∉ cyc₂_p)
    let D_lid := cut2cwLidSetP0 p₀ us Q_u (fun v => mBotZ u v b) isInt
    let Ψ_lid : ℝ × ℝ → (Fin K'.n → ℝ) := fun q => cut2cSdWeightedIncl K' h' c₁ δ C'₂ (Φ_star q)
    let wallRecs := cut2cwWallRecords h' c₁ δ C'₂ (vMap u) p₀ vMap us Q_u
      (fun v => mBotZ u v b) (fun v => tChainInt u v b) (fun v => wChainInt u v b)
      (fun v => tChainBdry u v b) (fun v => wChainBdry u v b) isInt
    let Ψ_cup := cut2cwCupMap (vMap u) p₀ D_lid Ψ_lid wallRecs
    let cupTets := cut2cwCupTets p₀ lidTris2D wallRecs
    let Cyl_u : Set R3 := {x : R3 | ∃ T ∈ cupTets, x ∈ polyCellSet (tetCell T)}
    IsCut2EPeriodicStripGeom tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂ →
    IsCut2CSlantedStarSys K' T_K'_m T_K'_p h' ψ' y₂' c₁ δ s₂ N₂ tris₂ cyc₂_m cyc₂_p
      pFund sh₁ sh₂ vMap usOf shOf mBotZ pVertZ qCtrOf →
    ((u ∈ cyc₂_m ∨ u ∈ cyc₂_p) →
      (∀ h0 : 0 < us.length,
        IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u (us[0]'h0) b
          (tChainBdry u (us[0]'h0) b) (wChainBdry u (us[0]'h0) b)) ∧
      (∀ hL : us.length - 1 < us.length,
        IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u (us[us.length - 1]'hL) b
          (tChainBdry u (us[us.length - 1]'hL) b) (wChainBdry u (us[us.length - 1]'hL) b)) ∧
      (∀ h0 : 0 < us.length, ∀ hL : us.length - 1 < us.length,
        IsCut2CBdryArcChain K' h' c₁ vMap u (us[0]'h0) (us[us.length - 1]'hL) b (bChainOf u b))) →
    D_lid = {q : ℝ × ℝ | ∃ d ∈ lidTris2D, q ∈ triHull2D d} →
    (∀ T ∈ cupTets,
      polyCellSet (tetCell T) = convexHull ℝ ({T.1, T.2.1, T.2.2.1, T.2.2.2} : Set R3) ∧
      ∀ x : R3,
        (x ∈ polyCellSet (tetCell T) ↔ ∀ j : Fin 4, 0 ≤ cut2cwTetBary T x j) ∧
        x = cut2cwTetBary T x 0 • T.1 + cut2cwTetBary T x 1 • T.2.1 +
            cut2cwTetBary T x 2 • T.2.2.1 + cut2cwTetBary T x 3 • T.2.2.2) →
    (∀ rec ∈ wallRecs, Set.EqOn Ψ_cup (cut2cwTetAffEval rec.1 rec.2) (polyCellSet (tetCell rec.1))) →
    ((u ∈ cyc₂_m ∨ u ∈ cyc₂_p) →
      ∀ h0 : 0 < us.length, ∀ hL : us.length - 1 < us.length,
      let bChain := bChainOf u b
      1 ≤ bChain.length ∧
      (∀ hw0 : 0 < (wChainBdry u (us[0]'h0) b).length, ∀ hb0 : 0 < bChain.length,
        (wChainBdry u (us[0]'h0) b)[0]'hw0 = bChain[0]'hb0) ∧
      (∀ hwL : 0 < (wChainBdry u (us[us.length - 1]'hL) b).length, ∀ hbL : bChain.length - 1 < bChain.length,
        (wChainBdry u (us[us.length - 1]'hL) b)[0]'hwL = bChain[bChain.length - 1]'hbL) ∧
      (∀ hb0 : 0 < bChain.length, ∀ β ∈ Set.Icc (0 : ℝ) 1,
        Ψ_lid ((1 - β) • (p₀.1, pVertZ u (bChain[0]'hb0)) + β • (p₀.1, mBotZ u (us[0]'h0) b)) =
          (1 - β) • cut2cCrossPt K'.n h' c₁ δ (vMap u) (bChain[0]'hb0) +
          β • cut2cFlagPt K'.n h' c₁ δ C'₂ {vMap u, vMap (us[0]'h0), bChain[0]'hb0}) ∧
      (∀ hbL : bChain.length - 1 < bChain.length, ∀ β ∈ Set.Icc (0 : ℝ) 1,
        Ψ_lid ((1 - β) • (p₀.1, mBotZ u (us[us.length - 1]'hL) b) + β • (p₀.1, pVertZ u (bChain[bChain.length - 1]'hbL))) =
          (1 - β) • cut2cFlagPt K'.n h' c₁ δ C'₂ {vMap u, vMap (us[us.length - 1]'hL), bChain[bChain.length - 1]'hbL} +
          β • cut2cCrossPt K'.n h' c₁ δ (vMap u) (bChain[bChain.length - 1]'hbL)) ∧
      (∀ (r : ℕ) (hr : r + 1 < bChain.length) (α : ℝ), α ∈ Set.Icc (0 : ℝ) 1 →
        Ψ_lid ((1 - α) • (p₀.1, pVertZ u (bChain[r]'(Nat.lt_of_succ_lt hr))) + α • (p₀.1, pVertZ u (bChain[r + 1]'hr))) =
          (1 - α) • cut2cCrossPt K'.n h' c₁ δ (vMap u) (bChain[r]'(Nat.lt_of_succ_lt hr)) +
          α • cut2cCrossPt K'.n h' c₁ δ (vMap u) (bChain[r + 1]'hr))) →
    ∀ x ∈ Cyl_u,
      (u ∈ cyc₂_m → x 0 = -(1 / 8 : ℝ) →
        Ψ_cup x ∈ T_K'_m ∧
        ψ' (Ψ_cup x) = QuotientAddGroup.mk (c₁ + (if b then 1 else -1) * δ * x 1) ∧
        y₂' (Ψ_cup x) = QuotientAddGroup.mk (s₂ * x 2)) ∧
      (u ∈ cyc₂_p → x 0 = (1 / 8 : ℝ) →
        Ψ_cup x ∈ T_K'_p ∧
        ψ' (Ψ_cup x) = QuotientAddGroup.mk (c₁ + (if b then 1 else -1) * δ * x 1) ∧
        y₂' (Ψ_cup x) = QuotientAddGroup.mk (s₂ * x 2)) :=
by
  intro C'₂ us p₀ Q_u isInt D_lid Ψ_lid wallRecs Ψ_cup cupTets Cyl_u
    hStrip hStarSys hBdryChains hLidCover hTetCramer hWallEq hPiece4Eval

  have hMk0 : ∀ (τ : ℝ) (q : ℝ × ℝ), (cut2cMkColPt τ q) 0 = q.1 := by
    intro τ q; simp [cut2cMkColPt, BraidClosure.mkR3]
  have hMk1 : ∀ (τ : ℝ) (q : ℝ × ℝ), (cut2cMkColPt τ q) 1 = τ := by
    intro τ q; simp [cut2cMkColPt, BraidClosure.mkR3]
  have hMk2 : ∀ (τ : ℝ) (q : ℝ × ℝ), (cut2cMkColPt τ q) 2 = q.2 := by
    intro τ q; simp [cut2cMkColPt, BraidClosure.mkR3]

  have hCombCoord : ∀ (b₀ b₁ b₂ b₃ : ℝ) (V₀ V₁ V₂ V₃ : R3) (idx : Fin 3),
      (b₀ • V₀ + b₁ • V₁ + b₂ • V₂ + b₃ • V₃) idx =
        b₀ * V₀ idx + b₁ * V₁ idx + b₂ * V₂ idx + b₃ * V₃ idx := by
    intro b₀ b₁ b₂ b₃ V₀ V₁ V₂ V₃ idx
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

  have hVec4Sum : ∀ (b_w : Fin 4 → ℝ) (w₀ w₁ w₂ w₃ : Fin K'.n → ℝ),
      (∑ j : Fin 4, b_w j • (![w₀, w₁, w₂, w₃] j)) =
        b_w 0 • w₀ + b_w 1 • w₁ + b_w 2 • w₂ + b_w 3 • w₃ := by
    intro b_w w₀ w₁ w₂ w₃
    rw [Fin.sum_univ_four]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one]

  have hBarySingle : simpBarycenter K'.n {vMap u} = Pi.single (vMap u) (1 : ℝ) := by
    ext j
    by_cases hj : j = vMap u
    · subst hj; simp [simpBarycenter]
    · simp [simpBarycenter, hj]

  have hNonnegZero3 : ∀ {a₁ a₂ a₃ : ℝ}, 0 ≤ a₁ → 0 ≤ a₂ → 0 ≤ a₃ → a₁ + a₂ + a₃ = 0 →
      a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0 := by
    intro a₁ a₂ a₃ h₁ h₂ h₃ hsum
    exact ⟨by linarith, by linarith, by linarith⟩

  have hGetEq : ∀ {α : Type} (L₁ : List α) {L₂ : List α} (hL_eq : L₁ = L₂) {i₁ i₂ : ℕ}
      (h₁ : i₁ < L₁.length) (h₂ : i₂ < L₂.length), i₁ = i₂ → L₁[i₁]'h₁ = L₂[i₂]'h₂ := by
    intro α L₁ L₂ hL_eq i₁ i₂ h₁ h₂ hi_eq
    subst hL_eq; subst hi_eq; rfl

  have hTriHullBary : ∀ (A B C q : ℝ × ℝ),
      q ∈ triHull2D (A, B, C) ↔
        ∃ γ₀ γ₁ γ₂ : ℝ, 0 ≤ γ₀ ∧ 0 ≤ γ₁ ∧ 0 ≤ γ₂ ∧ γ₀ + γ₁ + γ₂ = 1 ∧
          q = γ₀ • A + γ₁ • B + γ₂ • C := by
    intro A B C q
    change q ∈ convexHull ℝ ({A, B, C} : Set (ℝ × ℝ)) ↔ _
    constructor
    · intro hq
      let S : Set (ℝ × ℝ) := {p | ∃ γ₀ γ₁ γ₂ : ℝ,
        0 ≤ γ₀ ∧ 0 ≤ γ₁ ∧ 0 ≤ γ₂ ∧ γ₀ + γ₁ + γ₂ = 1 ∧ p = γ₀ • A + γ₁ • B + γ₂ • C}
      have hSub : ({A, B, C} : Set (ℝ × ℝ)) ⊆ S := by
        intro p hp
        rcases hp with rfl | rfl | rfl
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      have hConv : Convex ℝ S := by
        rintro p₁ ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hα, rfl⟩
               p₂ ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβ, rfl⟩ a c ha hc hac
        refine ⟨a * α₀ + c * β₀, a * α₁ + c * β₁, a * α₂ + c * β₂,
          by positivity, by positivity, by positivity, by nlinarith, ?_⟩
        ext <;> simp [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
      exact convexHull_min hSub hConv hq
    · rintro ⟨γ₀, γ₁, γ₂, hγ₀, hγ₁, hγ₂, hsum, rfl⟩
      let H := convexHull ℝ ({A, B, C} : Set (ℝ × ℝ))
      have hConv : Convex ℝ H := convex_convexHull ℝ _
      have hA : A ∈ H := subset_convexHull ℝ _ (by simp)
      have hB : B ∈ H := subset_convexHull ℝ _ (by simp)
      have hC : C ∈ H := subset_convexHull ℝ _ (by simp)
      by_cases h12 : γ₁ + γ₂ = 0
      · have h1 : γ₁ = 0 := by linarith
        have h2 : γ₂ = 0 := by linarith
        have h0 : γ₀ = 1 := by linarith
        rw [h0, h1, h2]
        simpa using hA
      · have h12_pos : 0 < γ₁ + γ₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12)
        let p₁₂ : ℝ × ℝ := (γ₁ / (γ₁ + γ₂)) • B + (γ₂ / (γ₁ + γ₂)) • C
        have hp₁₂ : p₁₂ ∈ H := hConv hB hC (div_nonneg hγ₁ (le_of_lt h12_pos))
          (div_nonneg hγ₂ (le_of_lt h12_pos)) (by rw [← add_div, div_self h12])
        have hEq : γ₀ • A + γ₁ • B + γ₂ • C = γ₀ • A + (γ₁ + γ₂) • p₁₂ := by
          dsimp only [p₁₂]
          ext <;> simp [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp [h12] <;> ring
        rw [hEq]
        exact hConv hA hp₁₂ hγ₀ (le_of_lt h12_pos) (by linarith)

  have hBarySum1 : ∀ T ∈ cupTets, ∀ y : R3,
      cut2cwTetBary T y 0 + cut2cwTetBary T y 1 +
        cut2cwTetBary T y 2 + cut2cwTetBary T y 3 = 1 := by
    intro T hT y
    have hDetNe : tetDet T ≠ 0 := by
      intro h0
      let e₀ : R3 := BraidClosure.mkR3 1 0 0
      have he := ((hTetCramer T hT).2 e₀).2
      have hb0 : cut2cwTetBary T e₀ 0 = 0 := by simp [cut2cwTetBary, h0]
      have hb1 : cut2cwTetBary T e₀ 1 = 0 := by simp [cut2cwTetBary, h0]
      have hb2 : cut2cwTetBary T e₀ 2 = 0 := by simp [cut2cwTetBary, h0]
      have hb3 : cut2cwTetBary T e₀ 3 = 0 := by simp [cut2cwTetBary, h0]
      rw [hb0, hb1, hb2, hb3] at he
      simp only [zero_smul, add_zero] at he
      have he0 : e₀ 0 = (0 : R3) 0 := congrArg (fun v : R3 => v 0) he
      simp [e₀, BraidClosure.mkR3] at he0
    have hNum :
        tetDet (y, T.2.1, T.2.2.1, T.2.2.2) +
        tetDet (T.1, y, T.2.2.1, T.2.2.2) +
        tetDet (T.1, T.2.1, y, T.2.2.2) +
        tetDet (T.1, T.2.1, T.2.2.1, y) = tetDet T := by
      simp only [tetDet, det3Vec, PiLp.sub_apply]
      ring
    have hb0 : cut2cwTetBary T y 0 = tetDet (y, T.2.1, T.2.2.1, T.2.2.2) / tetDet T := by
      simp [cut2cwTetBary]
    have hb1 : cut2cwTetBary T y 1 = tetDet (T.1, y, T.2.2.1, T.2.2.2) / tetDet T := by
      simp [cut2cwTetBary]
    have hb2 : cut2cwTetBary T y 2 = tetDet (T.1, T.2.1, y, T.2.2.2) / tetDet T := by
      simp [cut2cwTetBary]
    have hb3 : cut2cwTetBary T y 3 = tetDet (T.1, T.2.1, T.2.2.1, y) / tetDet T := by
      simp [cut2cwTetBary]
    rw [hb0, hb1, hb2, hb3, ← add_div, ← add_div, ← add_div, hNum, div_self hDetNe]

  have hRimHead : ∀ (v_u v_v : Fin K'.n)
      (tC : List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n))
      (wC : List (Fin K'.n)) (hw : 0 < wC.length)
      (hne : 0 < (cut2cBdryEdgeRimSimps v_u v_v tC wC).length),
      (cut2cBdryEdgeRimSimps v_u v_v tC wC)[0]'hne = {v_u, v_v, wC[0]'hw} := by
    intro v_u v_v tC wC hw hne
    cases wC with
    | nil => simp at hw
    | cons w₀ ws =>
      dsimp only [cut2cBdryEdgeRimSimps] at hne ⊢
      simp only [List.length_cons, List.finRange_succ, List.flatMap_cons,
        Fin.val_zero, List.cons_append, List.nil_append, List.getElem_cons_zero]

  obtain ⟨_, _, hpFundBounds, hpFund_m, hpFund_p, _, _, _⟩ := hStrip
  obtain ⟨_, hStarLink, _, hSecDetLift, _, hmBotSlant, hbArcSys, _⟩ := hStarSys

  have hSeamUnified : ∀ x ∈ Cyl_u, (u ∈ cyc₂_m ∨ u ∈ cyc₂_p) → x 0 = p₀.1 →
      (u ∈ cyc₂_m → Ψ_cup x ∈ T_K'_m) ∧
      (u ∈ cyc₂_p → Ψ_cup x ∈ T_K'_p) ∧
      ψ' (Ψ_cup x) = QuotientAddGroup.mk (c₁ + (if b then 1 else -1) * δ * x 1) ∧
      y₂' (Ψ_cup x) = QuotientAddGroup.mk (s₂ * x 2) := by
    intro x hxCyl hub hx0
    obtain ⟨hus3, _, _, hLinkCases⟩ := hStarLink u
    have hus3' : 3 ≤ us.length := hus3
    have h0 : 0 < us.length := by omega
    have h1 : 1 < us.length := by omega
    have hk2 : us.length - 2 < us.length := by omega
    have hL : us.length - 1 < us.length := by omega
    have hlen : Q_u.length = us.length := List.length_ofFn
    have hisInt_false : isInt = false := decide_eq_false (fun h => hub.elim h.1 h.2)

    have hGetD_Q : ∀ (idx : ℕ) (hidx : idx < us.length),
        Q_u.getD idx p₀ = Q_u[idx]'(Nat.lt_of_lt_of_eq hidx hlen.symm) := by
      intro idx hidx
      have hlt : idx < Q_u.length := Nat.lt_of_lt_of_eq hidx hlen.symm
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]

    have hQ_elem : ∀ (idx : ℕ) (hidx : idx < us.length),
        Q_u[idx]'(Nat.lt_of_lt_of_eq hidx hlen.symm) =
          cut2eAddZ1 (pFund (us[idx]'hidx)) (shOf u ⟨idx, hidx⟩) := by
      intro idx hidx
      simp only [Q_u, List.getElem_ofFn, us]

    let sgn_x : ℝ := if u ∈ cyc₂_m then 1 else -1
    have hsgn_cases : sgn_x = 1 ∨ sgn_x = -1 := by
      dsimp only [sgn_x]
      by_cases hm : u ∈ cyc₂_m
      · exact Or.inl (if_pos hm)
      · exact Or.inr (if_neg hm)
    have hsgn_ne : sgn_x ≠ 0 := by
      rcases hsgn_cases with h | h <;> linarith
    have hsgn_sq : sgn_x * sgn_x = 1 := by
      rcases hsgn_cases with h | h <;> rw [h] <;> norm_num

    let bdryDir := cut2eCycleDirEdges cyc₂_p ++ (cut2eCycleDirEdges cyc₂_m).map Prod.swap
    have hCycEdgeMem : ∀ {cyc : List (Fin N₂)} {e : Fin N₂ × Fin N₂},
        e ∈ cut2eCycleDirEdges cyc → e.1 ∈ cyc ∧ e.2 ∈ cyc := by
      intro cyc e he
      rcases List.mem_map.mp he with ⟨k, _, rfl⟩
      exact ⟨List.getElem_mem _, List.getElem_mem _⟩
    have hBdryDirSingle : ∀ {a c : Fin N₂}, (a, c) ∈ bdryDir → (pFund a).1 = (pFund c).1 := by
      intro a c hac
      rcases List.mem_append.mp hac with hp | hm
      · obtain ⟨ha, hc⟩ := hCycEdgeMem hp
        rw [(hpFund_p a).mpr ha, (hpFund_p c).mpr hc]
      · rcases List.mem_map.mp hm with ⟨e, he_mem, he_swap⟩
        obtain ⟨he1, he2⟩ := hCycEdgeMem he_mem
        have ha_eq : e.2 = a := congrArg Prod.fst he_swap
        have hc_eq : e.1 = c := congrArg Prod.snd he_swap
        have ha : a ∈ cyc₂_m := ha_eq ▸ he2
        have hc : c ∈ cyc₂_m := hc_eq ▸ he1
        rw [(hpFund_m a).mpr ha, (hpFund_m c).mpr hc]
    have hBdryDirX0 : ∀ {a c : Fin N₂},
        ((a, c) ∈ bdryDir ∨ (c, a) ∈ bdryDir) → (pFund a).1 = (pFund c).1 := by
      intro a c h
      rcases h with hac | hca
      · exact hBdryDirSingle hac
      · exact (hBdryDirSingle hca).symm

    have hBdryBranch :
        (∀ i : Fin us.length, i.val ≠ 0 → i.val ≠ us.length - 1 →
          us[i.val]'i.isLt ∉ cyc₂_m ∧ us[i.val]'i.isLt ∉ cyc₂_p) ∧
        ((u, us[0]'h0) ∈ bdryDir ∨ (us[0]'h0, u) ∈ bdryDir) ∧
        ((u, us[us.length - 1]'hL) ∈ bdryDir ∨ (us[us.length - 1]'hL, u) ∈ bdryDir) := by
      rcases hLinkCases with ⟨hnotm, hnotp, _⟩ | ⟨_, hMid, h0_bd, hL_bd, _⟩
      · exact False.elim (hub.elim hnotm hnotp)
      · exact ⟨hMid, h0_bd h0, hL_bd hL⟩
    obtain ⟨hMidInt, hEnd0, hEndL⟩ := hBdryBranch

    have hQ0_fst : (Q_u[0]'(Nat.lt_of_lt_of_eq h0 hlen.symm)).1 = p₀.1 := by
      rw [hQ_elem 0 h0]
      exact (hBdryDirX0 hEnd0).symm
    have hQL_fst : (Q_u[us.length - 1]'(Nat.lt_of_lt_of_eq hL hlen.symm)).1 = p₀.1 := by
      rw [hQ_elem (us.length - 1) hL]
      exact (hBdryDirX0 hEndL).symm

    have hQMid_pos : ∀ (i : Fin us.length), i.val ≠ 0 → i.val ≠ us.length - 1 →
        0 < sgn_x * ((Q_u[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm)).1 - p₀.1) := by
      intro i hi0 hiL
      obtain ⟨hvm, hvp⟩ := hMidInt i hi0 hiL
      let v := us[i.val]'i.isLt
      have hv_lo : -(1 / 8 : ℝ) < (pFund v).1 :=
        lt_of_le_of_ne (hpFundBounds v).1 (fun h => hvm ((hpFund_m v).mp h.symm))
      have hv_hi : (pFund v).1 < (1 / 8 : ℝ) :=
        lt_of_le_of_ne (hpFundBounds v).2.1 (fun h => hvp ((hpFund_p v).mp h))
      have hQi1 : (Q_u[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm)).1 = (pFund v).1 := by
        rw [hQ_elem i.val i.isLt]; rfl
      rw [hQi1]
      dsimp only [sgn_x]
      by_cases hm : u ∈ cyc₂_m
      · have hp0 : p₀.1 = -(1 / 8 : ℝ) := (hpFund_m u).mpr hm
        rw [if_pos hm, hp0]; linarith
      · have hp : u ∈ cyc₂_p := hub.resolve_left hm
        have hp0 : p₀.1 = (1 / 8 : ℝ) := (hpFund_p u).mpr hp
        rw [if_neg hm, hp0]; linarith

    have hQAll_nonneg : ∀ (idx : ℕ) (hidx : idx < us.length),
        0 ≤ sgn_x * ((Q_u[idx]'(Nat.lt_of_lt_of_eq hidx hlen.symm)).1 - p₀.1) := by
      intro idx hidx
      by_cases hidx0 : idx = 0
      · have hEq : Q_u[idx]'(Nat.lt_of_lt_of_eq hidx hlen.symm) =
            Q_u[0]'(Nat.lt_of_lt_of_eq h0 hlen.symm) := by simp only [hidx0]
        rw [hEq, hQ0_fst]; linarith
      · by_cases hidxL : idx = us.length - 1
        · have hEq : Q_u[idx]'(Nat.lt_of_lt_of_eq hidx hlen.symm) =
              Q_u[us.length - 1]'(Nat.lt_of_lt_of_eq hL hlen.symm) := by simp only [hidxL]
          rw [hEq, hQL_fst]; linarith
        · exact le_of_lt (hQMid_pos ⟨idx, hidx⟩ hidx0 hidxL)

    have hCent_pos : ∀ (j : ℕ) (hj1 : j + 1 < us.length),
        let B_j := Q_u[j]'(Nat.lt_of_lt_of_eq (Nat.lt_of_succ_lt hj1) hlen.symm)
        let C_j := Q_u[j + 1]'(Nat.lt_of_lt_of_eq hj1 hlen.symm)
        let c_j := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B_j + (1 / 3 : ℝ) • C_j
        0 < sgn_x * (c_j.1 - p₀.1) := by
      intro j hj1 B_j C_j c_j
      have hc1 : sgn_x * (c_j.1 - p₀.1) =
          (1 / 3 : ℝ) * (sgn_x * (B_j.1 - p₀.1)) +
          (1 / 3 : ℝ) * (sgn_x * (C_j.1 - p₀.1)) := by
        dsimp only [c_j]
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        ring
      rw [hc1]
      have hB_nn := hQAll_nonneg j (Nat.lt_of_succ_lt hj1)
      have hC_nn := hQAll_nonneg (j + 1) hj1
      by_cases hj0 : j = 0
      · have hC_pos : 0 < sgn_x * (C_j.1 - p₀.1) := by
          have h1_pos := hQMid_pos ⟨1, h1⟩
            (show (1 : ℕ) ≠ 0 by omega) (show (1 : ℕ) ≠ us.length - 1 by omega)
          have hEq : C_j = Q_u[1]'(Nat.lt_of_lt_of_eq h1 hlen.symm) := by
            dsimp only [C_j]; simp only [hj0]
          rw [hEq]; exact h1_pos
        linarith
      · have hB_pos : 0 < sgn_x * (B_j.1 - p₀.1) :=
          hQMid_pos ⟨j, Nat.lt_of_succ_lt hj1⟩ hj0 (show j ≠ us.length - 1 by omega)
        linarith

    obtain ⟨hChain0_fn, hChainL_fn, hbArc_fn⟩ := hBdryChains hub
    obtain ⟨ht0_1, hwt0, _, _, hwSide0, _, hwBdry0, _⟩ := hChain0_fn h0
    obtain ⟨htL_1, hwtL, _, _, hwSideL, _, hwBdryL, _⟩ := hChainL_fn hL
    have hbArc := hbArc_fn h0 hL
    have hw0 : 0 < (wChainBdry u (us[0]'h0) b).length := by omega
    have hwL : 0 < (wChainBdry u (us[us.length - 1]'hL) b).length := by omega
    let w0_end := (wChainBdry u (us[0]'h0) b)[0]'hw0
    let wL_end := (wChainBdry u (us[us.length - 1]'hL) b)[0]'hwL

    have hEvalWall0 : ∀ (α₀ α₁ α₂ : ℝ), 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
        x 1 = α₂ →
        x 2 = α₀ * p₀.2 + α₁ * ((p₀.2 + (Q_u[0]'(Nat.lt_of_lt_of_eq h0 hlen.symm)).2) / 2) +
              α₂ * mBotZ u (us[0]'h0) b →
        Ψ_cup x = α₀ • Pi.single (vMap u) (1 : ℝ) +
                  α₁ • simpBarycenter K'.n {vMap u, vMap (us[0]'h0)} +
                  α₂ • cut2cFlagPt K'.n h' c₁ δ C'₂ {vMap u, vMap (us[0]'h0), w0_end} →
        (u ∈ cyc₂_m → Ψ_cup x ∈ T_K'_m) ∧
        (u ∈ cyc₂_p → Ψ_cup x ∈ T_K'_p) ∧
        ψ' (Ψ_cup x) = QuotientAddGroup.mk (c₁ + (if b then 1 else -1) * δ * x 1) ∧
        y₂' (Ψ_cup x) = QuotientAddGroup.mk (s₂ * x 2) := by
      let f_end : Finset (Fin K'.n) := {vMap u, vMap (us[0]'h0), w0_end}
      have hSub : ({vMap u, vMap (us[0]'h0)} : Finset (Fin K'.n)) ⊆ f_end := by
        intro z hz
        simp only [f_end, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      have hSide : ∀ w ∈ f_end \ C'₂, cut2cSidePred h' c₁ b w := by
        intro w hw_diff
        rw [Finset.mem_sdiff] at hw_diff
        rcases hw_diff with ⟨hw_in, hw_not⟩
        simp only [f_end, Finset.mem_insert, Finset.mem_singleton] at hw_in
        rcases hw_in with rfl | rfl | rfl
        · exact False.elim (hw_not (Finset.mem_image_of_mem vMap (Finset.mem_univ u)))
        · exact False.elim (hw_not (Finset.mem_image_of_mem vMap (Finset.mem_univ (us[0]'h0))))
        · exact (hwSide0 w0_end (List.getElem_mem hw0)).2
      intro α₀ α₁ α₂ hα₀ hα₁ hα₂ hsum hx1_eq hx2_eq hw_eq
      have hRes := ((hmBotSlant u ⟨0, h0⟩ b).1 hEnd0).2.2 f_end (hwBdry0 hw0) hSub hSide
        α₀ α₁ α₂ hα₀ hα₁ hα₂ hsum
      have hQ0_snd : (cut2eAddZ1 (pFund (us[0]'h0)) (shOf u ⟨0, h0⟩)).2 =
          (Q_u[0]'(Nat.lt_of_lt_of_eq h0 hlen.symm)).2 := by
        rw [hQ_elem 0 h0]
      rw [hw_eq, hx1_eq, hx2_eq, ← hQ0_snd]
      exact hRes

    have hEvalWallL : ∀ (α₀ α₁ α₂ : ℝ), 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
        x 1 = α₂ →
        x 2 = α₀ * p₀.2 +
              α₁ * ((p₀.2 + (Q_u[us.length - 1]'(Nat.lt_of_lt_of_eq hL hlen.symm)).2) / 2) +
              α₂ * mBotZ u (us[us.length - 1]'hL) b →
        Ψ_cup x = α₀ • Pi.single (vMap u) (1 : ℝ) +
                  α₁ • simpBarycenter K'.n {vMap u, vMap (us[us.length - 1]'hL)} +
                  α₂ • cut2cFlagPt K'.n h' c₁ δ C'₂
                    {vMap u, vMap (us[us.length - 1]'hL), wL_end} →
        (u ∈ cyc₂_m → Ψ_cup x ∈ T_K'_m) ∧
        (u ∈ cyc₂_p → Ψ_cup x ∈ T_K'_p) ∧
        ψ' (Ψ_cup x) = QuotientAddGroup.mk (c₁ + (if b then 1 else -1) * δ * x 1) ∧
        y₂' (Ψ_cup x) = QuotientAddGroup.mk (s₂ * x 2) := by
      let f_end : Finset (Fin K'.n) := {vMap u, vMap (us[us.length - 1]'hL), wL_end}
      have hSub : ({vMap u, vMap (us[us.length - 1]'hL)} : Finset (Fin K'.n)) ⊆ f_end := by
        intro z hz
        simp only [f_end, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      have hSide : ∀ w ∈ f_end \ C'₂, cut2cSidePred h' c₁ b w := by
        intro w hw_diff
        rw [Finset.mem_sdiff] at hw_diff
        rcases hw_diff with ⟨hw_in, hw_not⟩
        simp only [f_end, Finset.mem_insert, Finset.mem_singleton] at hw_in
        rcases hw_in with rfl | rfl | rfl
        · exact False.elim (hw_not (Finset.mem_image_of_mem vMap (Finset.mem_univ u)))
        · exact False.elim (hw_not
            (Finset.mem_image_of_mem vMap (Finset.mem_univ (us[us.length - 1]'hL))))
        · exact (hwSideL wL_end (List.getElem_mem hwL)).2
      intro α₀ α₁ α₂ hα₀ hα₁ hα₂ hsum hx1_eq hx2_eq hw_eq
      have hRes := ((hmBotSlant u ⟨us.length - 1, hL⟩ b).1 hEndL).2.2 f_end (hwBdryL hwL)
        hSub hSide α₀ α₁ α₂ hα₀ hα₁ hα₂ hsum
      have hQL_snd : (cut2eAddZ1 (pFund (us[us.length - 1]'hL)) (shOf u ⟨us.length - 1, hL⟩)).2 =
          (Q_u[us.length - 1]'(Nat.lt_of_lt_of_eq hL hlen.symm)).2 := by
        rw [hQ_elem (us.length - 1) hL]
      rw [hw_eq, hx1_eq, hx2_eq, ← hQL_snd]
      exact hRes

    rcases hxCyl with ⟨T, hT_mem, hx_in_T⟩
    let b_w : Fin 4 → ℝ := cut2cwTetBary T x
    have hbw_nn : ∀ j : Fin 4, 0 ≤ b_w j := ((hTetCramer T hT_mem).2 x).1.mp hx_in_T
    have hbw_sum : b_w 0 + b_w 1 + b_w 2 + b_w 3 = 1 := hBarySum1 T hT_mem x
    have hx_rep : x = b_w 0 • T.1 + b_w 1 • T.2.1 + b_w 2 • T.2.2.1 + b_w 3 • T.2.2.2 :=
      ((hTetCramer T hT_mem).2 x).2
    have hbw0 : 0 ≤ b_w 0 := hbw_nn 0
    have hbw1 : 0 ≤ b_w 1 := hbw_nn 1
    have hbw2 : 0 ≤ b_w 2 := hbw_nn 2
    have hbw3 : 0 ≤ b_w 3 := hbw_nn 3

    rcases List.mem_append.mp hT_mem with hT_lid | hT_wall
    · 
      rcases List.mem_map.mp hT_lid with ⟨d, hd_mem, hd_eq⟩
      obtain ⟨hT1, hT21, hT221, hT222⟩ :
          T.1 = cut2cMkColPt 0 p₀ ∧
          T.2.1 = cut2cMkColPt 1 d.1 ∧
          T.2.2.1 = cut2cMkColPt 1 d.2.2 ∧
          T.2.2.2 = cut2cMkColPt 1 d.2.1 := by
        rw [← hd_eq]; exact ⟨rfl, rfl, rfl, rfl⟩

      let z_lo : ℝ := mBotZ u (us[0]'h0) b
      let z_hi : ℝ := mBotZ u (us[us.length - 1]'hL) b

      
      have hz_lo_lt : sgn_x * z_lo < sgn_x * p₀.2 := by
        have hDet0 := (hSecDetLift u ⟨0, h0⟩ (Or.inr h1)).1
        have hmod1 : (0 + 1) % us.length = 1 := Nat.mod_eq_of_lt h1
        have hB0_eq : cut2eAddZ1 (pFund (us[0]'h0)) (shOf u ⟨0, h0⟩) =
            Q_u[0]'(Nat.lt_of_lt_of_eq h0 hlen.symm) := (hQ_elem 0 h0).symm
        have hC0_eq : cut2eAddZ1 (pFund (us[(0 + 1) % us.length]'(Nat.mod_lt _ h0)))
            (shOf u ⟨(0 + 1) % us.length, Nat.mod_lt _ h0⟩) =
            Q_u[1]'(Nat.lt_of_lt_of_eq h1 hlen.symm) := by
          simp only [Q_u, List.getElem_ofFn, us, hmod1]
        rw [hB0_eq, hC0_eq] at hDet0
        let Q0 := Q_u[0]'(Nat.lt_of_lt_of_eq h0 hlen.symm)
        let Q1 := Q_u[1]'(Nat.lt_of_lt_of_eq h1 hlen.symm)
        have hQ1_pos : 0 < sgn_x * (Q1.1 - p₀.1) :=
          hQMid_pos ⟨1, h1⟩ (show (1 : ℕ) ≠ 0 by omega) (show (1 : ℕ) ≠ us.length - 1 by omega)
        have hDet0' : det2D (Q0 - p₀) (Q1 - p₀) =
            (sgn_x * (p₀.2 - Q0.2)) * (sgn_x * (Q1.1 - p₀.1)) := by
          have hQ0_1 : Q0.1 = p₀.1 := hQ0_fst
          calc det2D (Q0 - p₀) (Q1 - p₀)
              = (Q0.1 - p₀.1) * (Q1.2 - p₀.2) - (Q0.2 - p₀.2) * (Q1.1 - p₀.1) := rfl
            _ = -(Q0.2 - p₀.2) * (Q1.1 - p₀.1) := by rw [hQ0_1]; ring
            _ = (sgn_x * sgn_x) * ((p₀.2 - Q0.2) * (Q1.1 - p₀.1)) := by rw [hsgn_sq]; ring
            _ = (sgn_x * (p₀.2 - Q0.2)) * (sgn_x * (Q1.1 - p₀.1)) := by ring
        rw [hDet0'] at hDet0
        have hΔ0_pos : 0 < sgn_x * (p₀.2 - Q0.2) := by
          by_contra hle
          push_neg at hle
          have : (sgn_x * (p₀.2 - Q0.2)) * (sgn_x * (Q1.1 - p₀.1)) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hle (le_of_lt hQ1_pos)
          linarith
        have hAbs0 : |Q0.2 - p₀.2| = sgn_x * (p₀.2 - Q0.2) := by
          rcases hsgn_cases with hs | hs <;> rw [hs] at hΔ0_pos ⊢
          · rw [abs_of_neg (by linarith)]; ring
          · rw [abs_of_pos (by linarith)]; ring
        have hSlant0 := ((hmBotSlant u ⟨0, h0⟩ b).1 hEnd0).1
        rw [hB0_eq] at hSlant0
        change |z_lo - (p₀.2 + Q0.2) / 2| < (1 / 64) * |Q0.2 - p₀.2| at hSlant0
        rw [hAbs0] at hSlant0
        rcases abs_lt.mp hSlant0 with ⟨hSl_lo, hSl_hi⟩
        have hDiff_hi : sgn_x * (z_lo - (p₀.2 + Q0.2) / 2) < (1 / 64) * (sgn_x * (p₀.2 - Q0.2)) := by
          rcases hsgn_cases with hs | hs <;> rw [hs] at hSl_lo hSl_hi ⊢ <;> linarith
        linarith

      have hz_hi_gt : sgn_x * p₀.2 < sgn_x * z_hi := by
        have hlt_k1 : us.length - 2 + 1 < us.length := by omega
        have hDetL := (hSecDetLift u ⟨us.length - 2, hk2⟩ (Or.inr hlt_k1)).1
        have hmodL : (us.length - 2 + 1) % us.length = us.length - 1 := by
          rw [Nat.mod_eq_of_lt hlt_k1]; omega
        have hBL_eq : cut2eAddZ1 (pFund (us[us.length - 2]'hk2)) (shOf u ⟨us.length - 2, hk2⟩) =
            Q_u[us.length - 2]'(Nat.lt_of_lt_of_eq hk2 hlen.symm) :=
          (hQ_elem (us.length - 2) hk2).symm
        have hCL_eq : cut2eAddZ1 (pFund (us[(us.length - 2 + 1) % us.length]'(Nat.mod_lt _ h0)))
            (shOf u ⟨(us.length - 2 + 1) % us.length, Nat.mod_lt _ h0⟩) =
            Q_u[us.length - 1]'(Nat.lt_of_lt_of_eq hL hlen.symm) := by
          simp only [Q_u, List.getElem_ofFn, us, hmodL]
        rw [hBL_eq, hCL_eq] at hDetL
        let Qk2 := Q_u[us.length - 2]'(Nat.lt_of_lt_of_eq hk2 hlen.symm)
        let Qk1 := Q_u[us.length - 1]'(Nat.lt_of_lt_of_eq hL hlen.symm)
        have hQk2_pos : 0 < sgn_x * (Qk2.1 - p₀.1) :=
          hQMid_pos ⟨us.length - 2, hk2⟩
            (show us.length - 2 ≠ 0 by omega) (show us.length - 2 ≠ us.length - 1 by omega)
        have hDetL' : det2D (Qk2 - p₀) (Qk1 - p₀) =
            (sgn_x * (Qk2.1 - p₀.1)) * (sgn_x * (Qk1.2 - p₀.2)) := by
          have hQk1_1 : Qk1.1 = p₀.1 := hQL_fst
          calc det2D (Qk2 - p₀) (Qk1 - p₀)
              = (Qk2.1 - p₀.1) * (Qk1.2 - p₀.2) - (Qk2.2 - p₀.2) * (Qk1.1 - p₀.1) := rfl
            _ = (Qk2.1 - p₀.1) * (Qk1.2 - p₀.2) := by rw [hQk1_1]; ring
            _ = (sgn_x * sgn_x) * ((Qk2.1 - p₀.1) * (Qk1.2 - p₀.2)) := by rw [hsgn_sq]; ring
            _ = (sgn_x * (Qk2.1 - p₀.1)) * (sgn_x * (Qk1.2 - p₀.2)) := by ring
        rw [hDetL'] at hDetL
        have hΔL_pos : 0 < sgn_x * (Qk1.2 - p₀.2) := by
          by_contra hle
          push_neg at hle
          have : (sgn_x * (Qk2.1 - p₀.1)) * (sgn_x * (Qk1.2 - p₀.2)) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (le_of_lt hQk2_pos) hle
          linarith
        have hAbsL : |Qk1.2 - p₀.2| = sgn_x * (Qk1.2 - p₀.2) := by
          rcases hsgn_cases with hs | hs <;> rw [hs] at hΔL_pos ⊢
          · rw [abs_of_pos (by linarith)]; ring
          · rw [abs_of_neg (by linarith)]; ring
        have hSlantL := ((hmBotSlant u ⟨us.length - 1, hL⟩ b).1 hEndL).1
        have hQk1_eq : cut2eAddZ1 (pFund (us[us.length - 1]'hL)) (shOf u ⟨us.length - 1, hL⟩) =
            Qk1 := (hQ_elem (us.length - 1) hL).symm
        rw [hQk1_eq] at hSlantL
        change |z_hi - (p₀.2 + Qk1.2) / 2| < (1 / 64) * |Qk1.2 - p₀.2| at hSlantL
        rw [hAbsL] at hSlantL
        rcases abs_lt.mp hSlantL with ⟨hSl_lo, hSl_hi⟩
        have hDiff_lo : -(1 / 64) * (sgn_x * (Qk1.2 - p₀.2)) <
            sgn_x * (z_hi - (p₀.2 + Qk1.2) / 2) := by
          rcases hsgn_cases with hs | hs <;> rw [hs] at hSl_lo hSl_hi ⊢ <;> linarith
        linarith

      
      have hLidSlice2D : ∀ q ∈ D_lid, q.1 = p₀.1 →
          sgn_x * z_lo ≤ sgn_x * q.2 ∧ sgn_x * q.2 ≤ sgn_x * z_hi := by
        intro q hq_mem hq1
        have hq_mem' : q ∈ cut2cwLidSetP0 p₀ us Q_u (fun v => mBotZ u v b) false := by
          simpa only [D_lid, hisInt_false] using hq_mem
        rcases hq_mem' with ⟨S, hS_mem, hq_tri⟩
        simp only [cut2cwLidSectorsP0, List.mem_flatMap, List.mem_finRange, true_and] at hS_mem
        rcases hS_mem with ⟨j, hS_j⟩
        by_cases hj1 : j.val + 1 < us.length
        · rw [if_pos (Or.inr hj1)] at hS_j
          simp only [List.mem_cons] at hS_j
          have hnext : (j.val + 1) % us.length = j.val + 1 := Nat.mod_eq_of_lt hj1
          let B_j := Q_u[j.val]'(Nat.lt_of_lt_of_eq j.isLt hlen.symm)
          let C_j := Q_u[j.val + 1]'(Nat.lt_of_lt_of_eq hj1 hlen.symm)
          have hBj_getD : Q_u.getD j.val p₀ = B_j := hGetD_Q j.val j.isLt
          have hCj_getD : Q_u.getD ((j.val + 1) % us.length) p₀ = C_j := by
            simp only [hnext, hGetD_Q (j.val + 1) hj1, C_j]
          let c_T := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B_j + (1 / 3 : ℝ) • C_j
          have hcT_pos : 0 < sgn_x * (c_T.1 - p₀.1) := hCent_pos j.val hj1
          rcases hS_j with hS_eq | hS_eq | hS_nil
          · rw [hS_eq] at hq_tri
            obtain ⟨γ₀, γ₁, γ₂, hγ₀, hγ₁, hγ₂, hγ_sum, hq_eq⟩ :=
              (hTriHullBary _ _ _ q).mp hq_tri
            have hγ₀_eq : γ₀ = 1 - γ₁ - γ₂ := by linarith
            have hq1_expand : sgn_x * (q.1 - p₀.1) =
                γ₁ * ((1 / 2 : ℝ) * (sgn_x * (B_j.1 - p₀.1))) +
                γ₂ * (sgn_x * (c_T.1 - p₀.1)) := by
              have hq1_val : q.1 = γ₀ * p₀.1 + γ₁ * ((p₀.1 + B_j.1) / 2) + γ₂ * c_T.1 := by
                have hfst := congrArg Prod.fst hq_eq
                simp only [c_T, Prod.fst_add, Prod.smul_fst, smul_eq_mul, hBj_getD, hCj_getD] at hfst ⊢
                exact hfst
              rw [hq1_val, hγ₀_eq]
              ring
            rw [hq1, sub_self, mul_zero] at hq1_expand
            have hB_nn : 0 ≤ sgn_x * (B_j.1 - p₀.1) := hQAll_nonneg j.val j.isLt
            have hHalfB_nn : 0 ≤ (1 / 2 : ℝ) * (sgn_x * (B_j.1 - p₀.1)) := by linarith
            obtain ⟨hTerm1, hTerm2, _⟩ := hNonnegZero3
              (mul_nonneg hγ₁ hHalfB_nn)
              (mul_nonneg hγ₂ (le_of_lt hcT_pos))
              le_rfl
              (by linarith)
            have hγ₂_0 : γ₂ = 0 := (mul_eq_zero.mp hTerm2).resolve_right (ne_of_gt hcT_pos)
            have hq2_val : q.2 = γ₀ * p₀.2 + γ₁ * mBotZ u (us[j.val]'j.isLt) b := by
              have := congrArg Prod.snd hq_eq
              simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hγ₂_0, zero_mul, add_zero] at this
              exact this
            by_cases hj0 : j.val = 0
            · have hm_eq : mBotZ u (us[j.val]'j.isLt) b = z_lo := by
                dsimp only [z_lo]; rw [hGetEq us rfl _ _ hj0]
              rw [hq2_val, hm_eq]
              have hγ01 : γ₀ + γ₁ = 1 := by linarith
              refine ⟨?_, ?_⟩
              · calc sgn_x * z_lo = (γ₀ + γ₁) * (sgn_x * z_lo) := by rw [hγ01, one_mul]
                  _ ≤ γ₀ * (sgn_x * p₀.2) + γ₁ * (sgn_x * z_lo) := by nlinarith
                  _ = sgn_x * (γ₀ * p₀.2 + γ₁ * z_lo) := by ring
              · calc sgn_x * (γ₀ * p₀.2 + γ₁ * z_lo)
                    = γ₀ * (sgn_x * p₀.2) + γ₁ * (sgn_x * z_lo) := by ring
                  _ ≤ (γ₀ + γ₁) * (sgn_x * p₀.2) := by nlinarith
                  _ = sgn_x * p₀.2 := by rw [hγ01, one_mul]
                  _ ≤ sgn_x * z_hi := le_of_lt hz_hi_gt
            · have hB_pos : 0 < (1 / 2 : ℝ) * (sgn_x * (B_j.1 - p₀.1)) := by
                have hpos := hQMid_pos j hj0 (by omega)
                dsimp only [B_j]
                linarith
              have hγ₁_0 : γ₁ = 0 := (mul_eq_zero.mp hTerm1).resolve_right (ne_of_gt hB_pos)
              have hγ₀_1 : γ₀ = 1 := by linarith
              rw [hq2_val, hγ₀_1, hγ₁_0]
              exact ⟨by linarith, by linarith⟩
          · rw [hS_eq] at hq_tri
            obtain ⟨γ₀, γ₁, γ₂, hγ₀, hγ₁, hγ₂, hγ_sum, hq_eq⟩ :=
              (hTriHullBary _ _ _ q).mp hq_tri
            have hγ₀_eq : γ₀ = 1 - γ₁ - γ₂ := by linarith
            have hq1_expand : sgn_x * (q.1 - p₀.1) =
                γ₁ * (sgn_x * (c_T.1 - p₀.1)) +
                γ₂ * ((1 / 2 : ℝ) * (sgn_x * (C_j.1 - p₀.1))) := by
              have hq1_val : q.1 = γ₀ * p₀.1 + γ₁ * c_T.1 + γ₂ * ((p₀.1 + C_j.1) / 2) := by
                have hfst := congrArg Prod.fst hq_eq
                simp only [c_T, Prod.fst_add, Prod.smul_fst, smul_eq_mul, hBj_getD, hCj_getD] at hfst ⊢
                exact hfst
              rw [hq1_val, hγ₀_eq]
              ring
            rw [hq1, sub_self, mul_zero] at hq1_expand
            have hC_nn : 0 ≤ sgn_x * (C_j.1 - p₀.1) := hQAll_nonneg (j.val + 1) hj1
            have hHalfC_nn : 0 ≤ (1 / 2 : ℝ) * (sgn_x * (C_j.1 - p₀.1)) := by linarith
            obtain ⟨hTerm1, hTerm2, _⟩ := hNonnegZero3
              (mul_nonneg hγ₁ (le_of_lt hcT_pos))
              (mul_nonneg hγ₂ hHalfC_nn)
              le_rfl
              (by linarith)
            have hγ₁_0 : γ₁ = 0 := (mul_eq_zero.mp hTerm1).resolve_right (ne_of_gt hcT_pos)
            have hq2_val : q.2 =
                γ₀ * p₀.2 + γ₂ * mBotZ u (us[(j.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) b := by
              have := congrArg Prod.snd hq_eq
              simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hγ₁_0, zero_mul, add_zero] at this
              exact this
            by_cases hjL : j.val + 1 = us.length - 1
            · have hm_eq : mBotZ u (us[(j.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) b = z_hi := by
                dsimp only [z_hi]; rw [hGetEq us rfl _ _ (hnext.trans hjL)]
              rw [hq2_val, hm_eq]
              have hγ02 : γ₀ + γ₂ = 1 := by linarith
              refine ⟨?_, ?_⟩
              · calc sgn_x * z_lo ≤ sgn_x * p₀.2 := le_of_lt hz_lo_lt
                  _ = (γ₀ + γ₂) * (sgn_x * p₀.2) := by rw [hγ02, one_mul]
                  _ ≤ γ₀ * (sgn_x * p₀.2) + γ₂ * (sgn_x * z_hi) := by nlinarith
                  _ = sgn_x * (γ₀ * p₀.2 + γ₂ * z_hi) := by ring
              · calc sgn_x * (γ₀ * p₀.2 + γ₂ * z_hi)
                    = γ₀ * (sgn_x * p₀.2) + γ₂ * (sgn_x * z_hi) := by ring
                  _ ≤ (γ₀ + γ₂) * (sgn_x * z_hi) := by nlinarith
                  _ = sgn_x * z_hi := by rw [hγ02, one_mul]
            · have hC_pos : 0 < (1 / 2 : ℝ) * (sgn_x * (C_j.1 - p₀.1)) := by
                have hpos := hQMid_pos ⟨j.val + 1, hj1⟩ (show j.val + 1 ≠ 0 by omega) hjL
                dsimp only [C_j]
                linarith
              have hγ₂_0 : γ₂ = 0 := (mul_eq_zero.mp hTerm2).resolve_right (ne_of_gt hC_pos)
              have hγ₀_1 : γ₀ = 1 := by linarith
              rw [hq2_val, hγ₀_1, hγ₂_0]
              exact ⟨by linarith, by linarith⟩
          · cases hS_nil
        · have hCond : ¬ (false = true ∨ j.val + 1 < us.length) :=
            fun h => h.elim Bool.noConfusion hj1
          rw [if_neg hCond] at hS_j
          simp at hS_j

      
      let bChain := bChainOf u b
      obtain ⟨_, hbMono0, hbMidEval, hbMonoL, hbEndEval, _⟩ := hbArcSys u hub b h0 hL bChain hbArc
      obtain ⟨hbLen1, _, _, hbFace0, hbFaceL, _⟩ := hbArc
      obtain ⟨_, _, _, hSeg0, hSegL, hSegMid⟩ := hPiece4Eval hub h0 hL
      have hbLen1' : 1 ≤ bChain.length := hbLen1
      have hb0 : 0 < bChain.length := by omega
      have hbL : bChain.length - 1 < bChain.length := by omega

      have hx_c0 : x 0 = b_w 0 * p₀.1 + b_w 1 * d.1.1 + b_w 2 * d.2.2.1 + b_w 3 * d.2.1.1 := by
        rw [hx_rep, hCombCoord, hT1, hT21, hT221, hT222, hMk0, hMk0, hMk0, hMk0]
      have hx_c1 : x 1 = b_w 1 + b_w 2 + b_w 3 := by
        rw [hx_rep, hCombCoord, hT1, hT21, hT221, hT222, hMk1, hMk1, hMk1, hMk1]; ring
      have hx_c2 : x 2 = b_w 0 * p₀.2 + b_w 1 * d.1.2 + b_w 2 * d.2.2.2 + b_w 3 * d.2.1.2 := by
        rw [hx_rep, hCombCoord, hT1, hT21, hT221, hT222, hMk2, hMk2, hMk2, hMk2]

      let τ : ℝ := x 1
      have hτ_nn : 0 ≤ τ := by dsimp only [τ]; linarith
      have hτ_le1 : τ ≤ 1 := by dsimp only [τ]; linarith
      have hbw0_eq : b_w 0 = 1 - τ := by dsimp only [τ]; linarith

      by_cases hτ0 : τ = 0
      · have hbw1_0 : b_w 1 = 0 := by linarith
        have hbw2_0 : b_w 2 = 0 := by linarith
        have hbw3_0 : b_w 3 = 0 := by linarith
        have hbw0_1 : b_w 0 = 1 := by linarith
        have hx2_p0 : x 2 = p₀.2 := by rw [hx_c2, hbw0_1, hbw1_0, hbw2_0, hbw3_0]; ring
        have hxCone : x ∈ cut2cwLidConeSet p₀ D_lid :=
          ⟨⟨hτ_nn, hτ_le1⟩, Or.inl ⟨hτ0, Prod.ext hx0 hx2_p0⟩⟩
        have hCup : Ψ_cup x = Pi.single (vMap u) (1 : ℝ) := by
          have h1_le : x 1 ≤ 0 := le_of_eq hτ0
          simp only [Ψ_cup, cut2cwCupMap, hxCone, ↓reduceIte, cut2cwLidEval, h1_le, hBarySingle]
        have hRes := hbEndEval (bChain[0]'hb0) (us[0]'h0) (Set.mem_insert _ _)
          (List.getElem_mem hb0) (hbFace0 hb0) 1 0 0
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have hCup' : Ψ_cup x =
            (1 : ℝ) • Pi.single (vMap u) 1 +
            (0 : ℝ) • cut2cCrossPt K'.n h' c₁ δ (vMap u) (bChain[0]'hb0) +
            (0 : ℝ) • cut2cFlagPt K'.n h' c₁ δ C'₂ {vMap u, vMap (us[0]'h0), bChain[0]'hb0} := by
          rw [hCup]; simp
        have hx1' : x 1 = (0 : ℝ) + (0 : ℝ) := by change τ = 0 + 0; linarith
        have hx2' : x 2 = (1 : ℝ) * (pFund u).2 + (0 : ℝ) * pVertZ u (bChain[0]'hb0) +
            (0 : ℝ) * mBotZ u (us[0]'h0) b := by
          rw [hx2_p0]; dsimp only [p₀]; ring
        rw [hCup', hx1', hx2']
        exact hRes
      · have hτ_pos : 0 < τ := lt_of_le_of_ne hτ_nn (Ne.symm hτ0)
        let q_lid : ℝ × ℝ := p₀ + τ⁻¹ • (cut2cProj02 x - p₀)
        have hq_bary : q_lid =
            (b_w 1 / τ) • d.1 + (b_w 3 / τ) • d.2.1 + (b_w 2 / τ) • d.2.2 := by
          dsimp only [q_lid, cut2cProj02]
          ext
          · simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul, hx_c0, hbw0_eq]
            field_simp [hτ0]; ring
          · simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul, hx_c2, hbw0_eq]
            field_simp [hτ0]; ring
        have hq_in_d : q_lid ∈ triHull2D d := by
          rw [(hTriHullBary d.1 d.2.1 d.2.2 q_lid)]
          refine ⟨b_w 1 / τ, b_w 3 / τ, b_w 2 / τ,
            div_nonneg hbw1 hτ_nn, div_nonneg hbw3 hτ_nn, div_nonneg hbw2 hτ_nn, ?_, hq_bary⟩
          have hsum_b : b_w 1 + b_w 3 + b_w 2 = τ := by dsimp only [τ]; linarith
          rw [← add_div, ← add_div, hsum_b, div_self hτ0]
        have hq_in_D : q_lid ∈ D_lid := by
          rw [hLidCover]
          exact ⟨d, hd_mem, hq_in_d⟩
        have hxCone : x ∈ cut2cwLidConeSet p₀ D_lid :=
          ⟨⟨hτ_nn, hτ_le1⟩, Or.inr ⟨hτ_pos, hq_in_D⟩⟩
        have hCup : Ψ_cup x = (1 - τ) • Pi.single (vMap u) (1 : ℝ) + τ • Ψ_lid q_lid := by
          have hnot_le : ¬ (x 1 ≤ 0) := not_le_of_gt hτ_pos
          simp only [Ψ_cup, cut2cwCupMap, hxCone, ↓reduceIte, cut2cwLidEval, hnot_le, hBarySingle]
          rfl
        have hq1_eq : q_lid.1 = p₀.1 := by
          dsimp only [q_lid, cut2cProj02]
          simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul, hx0, sub_self,
            mul_zero, add_zero]
        have hx2_from_q : x 2 = (1 - τ) * p₀.2 + τ * q_lid.2 := by
          dsimp only [q_lid, cut2cProj02]
          simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]
          field_simp [hτ0]; ring
        obtain ⟨hz_ge_lo, hz_le_hi⟩ := hLidSlice2D q_lid hq_in_D hq1_eq

        let z : ℝ := q_lid.2
        let z₀ : ℝ := pVertZ u (bChain[0]'hb0)
        let z_last : ℝ := pVertZ u (bChain[bChain.length - 1]'hbL)

        by_cases hCaseA : sgn_x * z ≤ sgn_x * z₀
        · 
          have hDen_pos : 0 < sgn_x * z₀ - sgn_x * z_lo := by
            have := hbMono0 hb0
            dsimp only [z₀, z_lo, sgn_x] at this ⊢
            linarith
          let β : ℝ := (sgn_x * z₀ - sgn_x * z) / (sgn_x * z₀ - sgn_x * z_lo)
          have hβ0 : 0 ≤ β := div_nonneg (by linarith) (le_of_lt hDen_pos)
          have hβ1 : β ≤ 1 := (div_le_one hDen_pos).mpr (by linarith)
          have hDen_ne : z₀ - z_lo ≠ 0 := fun h => by
            rw [show z₀ = z_lo by linarith] at hDen_pos; linarith
          have hz_comb : (1 - β) * z₀ + β * z_lo = z := by
            dsimp only [β]
            field_simp [hsgn_ne, hDen_ne]; ring
          have hq_seg : q_lid = (1 - β) • (p₀.1, z₀) + β • (p₀.1, z_lo) := by
            ext
            · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hq1_eq]; ring
            · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; exact hz_comb.symm
          have hPsi_seg := hSeg0 hb0 β ⟨hβ0, hβ1⟩
          let α₀ : ℝ := 1 - τ
          let α₁ : ℝ := τ * (1 - β)
          let α₂ : ℝ := τ * β
          have hα₀ : 0 ≤ α₀ := by dsimp only [α₀]; linarith
          have hα₁ : 0 ≤ α₁ := mul_nonneg hτ_nn (by linarith)
          have hα₂ : 0 ≤ α₂ := mul_nonneg hτ_nn hβ0
          have hsum_α : α₀ + α₁ + α₂ = 1 := by dsimp only [α₀, α₁, α₂]; ring
          have hCup_α : Ψ_cup x =
              α₀ • Pi.single (vMap u) 1 +
              α₁ • cut2cCrossPt K'.n h' c₁ δ (vMap u) (bChain[0]'hb0) +
              α₂ • cut2cFlagPt K'.n h' c₁ δ C'₂ {vMap u, vMap (us[0]'h0), bChain[0]'hb0} := by
            rw [hCup, hq_seg, hPsi_seg]
            dsimp only [α₀, α₁, α₂]
            ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          have hx1_α : x 1 = α₁ + α₂ := by change τ = τ * (1 - β) + τ * β; ring
          have hx2_α : x 2 = α₀ * (pFund u).2 + α₁ * z₀ + α₂ * z_lo := by
            rw [hx2_from_q]
            change (1 - τ) * p₀.2 + τ * z = α₀ * p₀.2 + α₁ * z₀ + α₂ * z_lo
            rw [← hz_comb]; dsimp only [α₀, α₁, α₂]; ring
          have hRes := hbEndEval (bChain[0]'hb0) (us[0]'h0) (Set.mem_insert _ _)
            (List.getElem_mem hb0) (hbFace0 hb0) α₀ α₁ α₂ hα₀ hα₁ hα₂ hsum_α
          rw [hCup_α, hx1_α, hx2_α]
          exact hRes
        · by_cases hCaseB : sgn_x * z_last ≤ sgn_x * z
          · 
            have hDen_pos : 0 < sgn_x * z_hi - sgn_x * z_last := by
              have := hbMonoL hbL
              dsimp only [z_hi, z_last, sgn_x] at this ⊢
              linarith
            let β : ℝ := (sgn_x * z_hi - sgn_x * z) / (sgn_x * z_hi - sgn_x * z_last)
            have hβ0 : 0 ≤ β := div_nonneg (by linarith) (le_of_lt hDen_pos)
            have hβ1 : β ≤ 1 := (div_le_one hDen_pos).mpr (by linarith)
            have hDen_ne : z_hi - z_last ≠ 0 := fun h => by
              rw [show z_hi = z_last by linarith] at hDen_pos; linarith
            have hz_comb : (1 - β) * z_hi + β * z_last = z := by
              dsimp only [β]
              field_simp [hsgn_ne, hDen_ne]; ring
            have hq_seg : q_lid = (1 - β) • (p₀.1, z_hi) + β • (p₀.1, z_last) := by
              ext
              · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hq1_eq]; ring
              · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; exact hz_comb.symm
            have hPsi_seg := hSegL hbL β ⟨hβ0, hβ1⟩
            let α₀ : ℝ := 1 - τ
            let α₁ : ℝ := τ * β
            let α₂ : ℝ := τ * (1 - β)
            have hα₀ : 0 ≤ α₀ := by dsimp only [α₀]; linarith
            have hα₁ : 0 ≤ α₁ := mul_nonneg hτ_nn hβ0
            have hα₂ : 0 ≤ α₂ := mul_nonneg hτ_nn (by linarith)
            have hsum_α : α₀ + α₁ + α₂ = 1 := by dsimp only [α₀, α₁, α₂]; ring
            have hCup_α : Ψ_cup x =
                α₀ • Pi.single (vMap u) 1 +
                α₁ • cut2cCrossPt K'.n h' c₁ δ (vMap u) (bChain[bChain.length - 1]'hbL) +
                α₂ • cut2cFlagPt K'.n h' c₁ δ C'₂
                  {vMap u, vMap (us[us.length - 1]'hL), bChain[bChain.length - 1]'hbL} := by
              rw [hCup, hq_seg, hPsi_seg]
              dsimp only [α₀, α₁, α₂]
              ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
            have hx1_α : x 1 = α₁ + α₂ := by change τ = τ * β + τ * (1 - β); ring
            have hx2_α : x 2 = α₀ * (pFund u).2 + α₁ * z_last + α₂ * z_hi := by
              rw [hx2_from_q]
              change (1 - τ) * p₀.2 + τ * z = α₀ * p₀.2 + α₁ * z_last + α₂ * z_hi
              rw [← hz_comb]; dsimp only [α₀, α₁, α₂]; ring
            have hRes := hbEndEval (bChain[bChain.length - 1]'hbL) (us[us.length - 1]'hL)
              (Set.mem_insert_of_mem _ (Set.mem_singleton _))
              (List.getElem_mem hbL) (hbFaceL hbL) α₀ α₁ α₂ hα₀ hα₁ hα₂ hsum_α
            rw [hCup_α, hx1_α, hx2_α]
            exact hRes
          · 
            have hz_gt0 : sgn_x * z₀ < sgn_x * z := lt_of_not_ge hCaseA
            have hz_ltL : sgn_x * z < sgn_x * z_last := lt_of_not_ge hCaseB
            let S_idx : Finset (Fin bChain.length) :=
              @Finset.filter (Fin bChain.length)
                (fun i => sgn_x * pVertZ u (bChain[i.val]'i.isLt) ≤ sgn_x * z)
                (Classical.decPred _) Finset.univ
            have h0_mem : (⟨0, hb0⟩ : Fin bChain.length) ∈ S_idx := by
              simp only [S_idx, Finset.mem_filter, Finset.mem_univ, true_and]
              exact le_of_lt hz_gt0
            let i_max : Fin bChain.length := S_idx.max' ⟨⟨0, hb0⟩, h0_mem⟩
            let r : ℕ := i_max.val
            have hr_lt_len : r < bChain.length := i_max.isLt
            have hi_mem : i_max ∈ S_idx := Finset.max'_mem S_idx _
            have hzr_le : sgn_x * pVertZ u (bChain[r]'i_max.isLt) ≤ sgn_x * z := by
              simpa only [S_idx, Finset.mem_filter, Finset.mem_univ, true_and] using hi_mem
            have hr_lt : r + 1 < bChain.length := by
              by_contra hge
              have hr_eq : r = bChain.length - 1 := by omega
              have hEq_last : bChain[r]'i_max.isLt = bChain[bChain.length - 1]'hbL :=
                hGetEq bChain rfl _ _ hr_eq
              rw [hEq_last] at hzr_le
              dsimp only [z_last] at hz_ltL
              linarith
            have hzr1_gt : sgn_x * z < sgn_x * pVertZ u (bChain[r + 1]'hr_lt) := by
              by_contra hle
              push_neg at hle
              have hj_mem : (⟨r + 1, hr_lt⟩ : Fin bChain.length) ∈ S_idx := by
                simp only [S_idx, Finset.mem_filter, Finset.mem_univ, true_and]
                exact hle
              have hj_le : (⟨r + 1, hr_lt⟩ : Fin bChain.length) ≤ i_max :=
                Finset.le_max' S_idx ⟨r + 1, hr_lt⟩ hj_mem
              change r + 1 ≤ r at hj_le
              omega
            let z_r : ℝ := pVertZ u (bChain[r]'(Nat.lt_of_succ_lt hr_lt))
            let z_r1 : ℝ := pVertZ u (bChain[r + 1]'hr_lt)
            have hDen_pos : 0 < sgn_x * z_r1 - sgn_x * z_r := by
              dsimp only [z_r, z_r1]; linarith
            let α : ℝ := (sgn_x * z - sgn_x * z_r) / (sgn_x * z_r1 - sgn_x * z_r)
            have hα0 : 0 ≤ α := div_nonneg (by dsimp only [z_r]; linarith) (le_of_lt hDen_pos)
            have hα1 : α ≤ 1 := (div_le_one hDen_pos).mpr (by linarith)
            have hDen_ne : z_r1 - z_r ≠ 0 := fun h => by
              rw [show z_r1 = z_r by linarith] at hDen_pos; linarith
            have hz_comb : (1 - α) * z_r + α * z_r1 = z := by
              dsimp only [α]
              field_simp [hsgn_ne, hDen_ne]; ring
            have hq_seg : q_lid = (1 - α) • (p₀.1, z_r) + α • (p₀.1, z_r1) := by
              ext
              · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hq1_eq]; ring
              · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; exact hz_comb.symm
            have hPsi_seg := hSegMid r hr_lt α ⟨hα0, hα1⟩
            let α₀ : ℝ := 1 - τ
            let α₁ : ℝ := τ * (1 - α)
            let α₂ : ℝ := τ * α
            have hα₀_nn : 0 ≤ α₀ := by dsimp only [α₀]; linarith
            have hα₁_nn : 0 ≤ α₁ := mul_nonneg hτ_nn (by linarith)
            have hα₂_nn : 0 ≤ α₂ := mul_nonneg hτ_nn hα0
            have hsum_α : α₀ + α₁ + α₂ = 1 := by dsimp only [α₀, α₁, α₂]; ring
            have hCup_α : Ψ_cup x =
                α₀ • Pi.single (vMap u) 1 +
                α₁ • cut2cCrossPt K'.n h' c₁ δ (vMap u) (bChain[r]'(Nat.lt_of_succ_lt hr_lt)) +
                α₂ • cut2cCrossPt K'.n h' c₁ δ (vMap u) (bChain[r + 1]'hr_lt) := by
              rw [hCup, hq_seg, hPsi_seg]
              dsimp only [α₀, α₁, α₂]
              ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
            have hx1_α : x 1 = α₁ + α₂ := by change τ = τ * (1 - α) + τ * α; ring
            have hx2_α : x 2 = α₀ * (pFund u).2 + α₁ * z_r + α₂ * z_r1 := by
              rw [hx2_from_q]
              change (1 - τ) * p₀.2 + τ * z = α₀ * p₀.2 + α₁ * z_r + α₂ * z_r1
              rw [← hz_comb]; dsimp only [α₀, α₁, α₂]; ring
            have hRes := (hbMidEval r hr_lt).2 α₀ α₁ α₂ hα₀_nn hα₁_nn hα₂_nn hsum_α
            rw [hCup_α, hx1_α, hx2_α]
            exact hRes

    · 
      rcases List.mem_map.mp hT_wall with ⟨rec, hrec_mem, hrec_fst⟩
      have hCup_rec : Ψ_cup x = ∑ j : Fin 4, b_w j • rec.2 j := by
        have hEqOn := hWallEq rec hrec_mem (hrec_fst.symm ▸ hx_in_T)
        rw [hEqOn]
        dsimp only [cut2cwTetAffEval, b_w]
        rw [hrec_fst]
      have hx_rec : x =
          b_w 0 • rec.1.1 + b_w 1 • rec.1.2.1 + b_w 2 • rec.1.2.2.1 + b_w 3 • rec.1.2.2.2 := by
        simpa only [hrec_fst] using hx_rep

      have hrec' : rec ∈ cut2cwWallRecords h' c₁ δ C'₂ (vMap u) p₀ vMap us Q_u
          (fun v => mBotZ u v b) (fun v => tChainInt u v b) (fun v => wChainInt u v b)
          (fun v => tChainBdry u v b) (fun v => wChainBdry u v b) false := by
        simpa only [wallRecs, hisInt_false] using hrec_mem
      have hbw0_elim : b_w 0 = 1 - b_w 1 - b_w 2 - b_w 3 := by linarith
      dsimp only [cut2cwWallRecords] at hrec'
      rcases List.mem_flatMap.mp hrec' with ⟨i, _, hrec_i⟩
      have hi_lt : i.val < us.length := i.isLt
      rcases List.mem_append.mp hrec_i with hrec_R | hrec_L
      · 
        by_cases hi0 : 0 < i.val
        · rw [if_pos (Or.inr hi0)] at hrec_R
          have hprev_eq : (i.val + us.length - 1) % us.length = i.val - 1 := by
            rw [show i.val + us.length - 1 = (i.val - 1) + us.length by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          let B_i := Q_u[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm)
          let A_i := Q_u[i.val - 1]'(Nat.lt_of_lt_of_eq (by omega) hlen.symm)
          have hBi_getD : Q_u.getD i.val p₀ = B_i := hGetD_Q i.val i.isLt
          have hAi_getD : Q_u.getD ((i.val + us.length - 1) % us.length) p₀ = A_i := by
            simp only [hprev_eq, hGetD_Q (i.val - 1) (by omega), A_i]
          let c_R := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • A_i + (1 / 3 : ℝ) • B_i
          have hcR_pos : 0 < sgn_x * (c_R.1 - p₀.1) := by
            have hcp := hCent_pos (i.val - 1) (by omega)
            have hB_match : Q_u[i.val - 1 + 1]'(Nat.lt_of_lt_of_eq (by omega) hlen.symm) = B_i := by
              dsimp only [B_i]; exact hGetEq Q_u rfl _ _ (by omega)
            simpa only [hB_match, A_i, c_R] using hcp
          have hBi_nn : 0 ≤ sgn_x * (B_i.1 - p₀.1) := hQAll_nonneg i.val i.isLt
          have hHalfBi_nn : 0 ≤ (1 / 2 : ℝ) * (sgn_x * (B_i.1 - p₀.1)) := by linarith

          rcases List.mem_cons.mp hrec_R with hrec_base | hrec_tail
          · 
            obtain ⟨hrec1, hrec2⟩ := Prod.mk.inj hrec_base
            have hx0_expand : sgn_x * (x 0 - p₀.1) =
                b_w 1 * ((1 / 2 : ℝ) * (sgn_x * (B_i.1 - p₀.1))) +
                (b_w 2 + b_w 3) * (sgn_x * (c_R.1 - p₀.1)) := by
              have hx0_val : x 0 =
                  b_w 0 * p₀.1 + b_w 1 * ((1 / 2 : ℝ) * p₀.1 + (1 / 2 : ℝ) * B_i.1) +
                  b_w 2 * c_R.1 + b_w 3 * c_R.1 := by
                rw [hx_rec, hrec1, hCombCoord, hMk0, hMk0, hMk0, hMk0]
                simp only [c_R, Prod.fst_add, Prod.smul_fst, smul_eq_mul, hBi_getD, hAi_getD]
              rw [hx0_val, hbw0_elim]
              ring
            rw [hx0, sub_self, mul_zero] at hx0_expand
            have hbw23_nn : 0 ≤ b_w 2 + b_w 3 := by linarith
            obtain ⟨hT1, hT2, _⟩ := hNonnegZero3
              (mul_nonneg hbw1 hHalfBi_nn)
              (mul_nonneg hbw23_nn (le_of_lt hcR_pos))
              le_rfl (by linarith)
            have hbw23_0 : b_w 2 + b_w 3 = 0 :=
              (mul_eq_zero.mp hT2).resolve_right (ne_of_gt hcR_pos)
            have hbw2_0 : b_w 2 = 0 := by linarith
            have hbw3_0 : b_w 3 = 0 := by linarith
            have hx1_0 : x 1 = 0 := by
              rw [hx_rec, hrec1, hCombCoord, hMk1, hMk1, hMk1, hMk1, hbw2_0, hbw3_0]; ring
            by_cases hiL : i.val = us.length - 1
            · have hv_eq : us[i.val]'i.isLt = us[us.length - 1]'hL := hGetEq us rfl _ _ hiL
              have hB_eq : B_i = Q_u[us.length - 1]'(Nat.lt_of_lt_of_eq hL hlen.symm) :=
                hGetEq Q_u rfl _ _ hiL
              have hx2_eq : x 2 =
                  b_w 0 * p₀.2 +
                  b_w 1 * ((p₀.2 + (Q_u[us.length - 1]'(Nat.lt_of_lt_of_eq hL hlen.symm)).2) / 2) +
                  (0 : ℝ) * mBotZ u (us[us.length - 1]'hL) b := by
                rw [hx_rec, hrec1, hCombCoord, hMk2, hMk2, hMk2, hMk2, hbw2_0, hbw3_0]
                simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hBi_getD, hB_eq]; ring
              have hw_eq : Ψ_cup x =
                  b_w 0 • Pi.single (vMap u) (1 : ℝ) +
                  b_w 1 • simpBarycenter K'.n {vMap u, vMap (us[us.length - 1]'hL)} +
                  (0 : ℝ) • cut2cFlagPt K'.n h' c₁ δ C'₂
                    {vMap u, vMap (us[us.length - 1]'hL), wL_end} := by
                rw [hCup_rec, hrec2, hVec4Sum, hbw2_0, hbw3_0]
                simp only [zero_smul, add_zero]
                rw [hBarySingle, hv_eq]
              exact hEvalWallL (b_w 0) (b_w 1) 0 hbw0 hbw1 le_rfl (by linarith)
                hx1_0 hx2_eq hw_eq
            · have hBi_pos : 0 < (1 / 2 : ℝ) * (sgn_x * (B_i.1 - p₀.1)) := by
                have hpos := hQMid_pos i (by omega) hiL
                dsimp only [B_i]
                linarith
              have hbw1_0 : b_w 1 = 0 := (mul_eq_zero.mp hT1).resolve_right (ne_of_gt hBi_pos)
              have hbw0_1 : b_w 0 = 1 := by linarith
              have hx2_eq : x 2 =
                  (1 : ℝ) * p₀.2 + (0 : ℝ) * ((p₀.2 + (Q_u[0]'(Nat.lt_of_lt_of_eq h0 hlen.symm)).2) / 2) +
                  (0 : ℝ) * mBotZ u (us[0]'h0) b := by
                rw [hx_rec, hrec1, hCombCoord, hMk2, hMk2, hMk2, hMk2, hbw0_1, hbw1_0, hbw2_0, hbw3_0]
                ring
              have hw_eq : Ψ_cup x =
                  (1 : ℝ) • Pi.single (vMap u) (1 : ℝ) +
                  (0 : ℝ) • simpBarycenter K'.n {vMap u, vMap (us[0]'h0)} +
                  (0 : ℝ) • cut2cFlagPt K'.n h' c₁ δ C'₂ {vMap u, vMap (us[0]'h0), w0_end} := by
                rw [hCup_rec, hrec2, hVec4Sum, hbw0_1, hbw1_0, hbw2_0, hbw3_0, hBarySingle]
                simp
              exact hEvalWall0 1 0 0 (by norm_num) le_rfl le_rfl (by norm_num) hx1_0 hx2_eq hw_eq

          · 
            rcases List.mem_map.mp hrec_tail with ⟨r, _, hrec_rim⟩
            obtain ⟨hrec1, hrec2⟩ := Prod.mk.inj hrec_rim.symm
            let rim_R :=
              if false = false ∧ i.val = us.length - 1 then
                cut2cBdryEdgeRimSimps (vMap u) (vMap (us[i.val]'i.isLt))
                  (tChainBdry u (us[i.val]'i.isLt) b) (wChainBdry u (us[i.val]'i.isLt) b)
              else
                ((cut2cIntEdgeRimSimps (vMap u) (vMap (us[i.val]'i.isLt))
                  (tChainInt u (us[i.val]'i.isLt) b) (wChainInt u (us[i.val]'i.isLt) b)).take
                  ((wChainInt u (us[i.val]'i.isLt) b).length + 1)).reverse
            let S_R : ℕ := rim_R.length - 1
            have hSR_def : S_R = rim_R.length - 1 := rfl
            have hr_lt : r.val < S_R := r.isLt
            have hSR_pos : (0 : ℝ) < (S_R : ℝ) := Nat.cast_pos.mpr (by omega)
            let s₀ : ℝ := (r.val : ℝ) / (S_R : ℝ)
            let s₁ : ℝ := ((r.val + 1 : ℕ) : ℝ) / (S_R : ℝ)
            have hs₀_nn : 0 ≤ s₀ := div_nonneg (Nat.cast_nonneg _) (le_of_lt hSR_pos)
            have hs₀_lt1 : s₀ < 1 := (div_lt_one hSR_pos).mpr (Nat.cast_lt.mpr hr_lt)
            have hs₁_pos : 0 < s₁ := div_pos (Nat.cast_pos.mpr (by omega)) hSR_pos
            have hs₁_le1 : s₁ ≤ 1 := (div_le_one hSR_pos).mpr (Nat.cast_le.mpr (by omega))
            let dQ₀ : ℝ :=
              (1 - s₀) * ((1 / 2 : ℝ) * (sgn_x * (B_i.1 - p₀.1))) + s₀ * (sgn_x * (c_R.1 - p₀.1))
            let dQ₁ : ℝ :=
              (1 - s₁) * ((1 / 2 : ℝ) * (sgn_x * (B_i.1 - p₀.1))) + s₁ * (sgn_x * (c_R.1 - p₀.1))
            have hdQ₀_nn : 0 ≤ dQ₀ :=
              add_nonneg (mul_nonneg (by linarith) hHalfBi_nn)
                (mul_nonneg hs₀_nn (le_of_lt hcR_pos))
            have hdQ₁_pos : 0 < dQ₁ :=
              add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hHalfBi_nn)
                (mul_pos hs₁_pos hcR_pos)
            have hx0_expand : sgn_x * (x 0 - p₀.1) =
                b_w 1 * ((1 / 2 : ℝ) * (sgn_x * (B_i.1 - p₀.1))) +
                b_w 2 * dQ₁ + b_w 3 * dQ₀ := by
              have hx0_val : x 0 =
                  b_w 0 * p₀.1 +
                  b_w 1 * ((1 / 2 : ℝ) * p₀.1 + (1 / 2 : ℝ) * B_i.1) +
                  b_w 2 * ((1 - s₁) * ((1 / 2 : ℝ) * p₀.1 + (1 / 2 : ℝ) * B_i.1) + s₁ * c_R.1) +
                  b_w 3 * ((1 - s₀) * ((1 / 2 : ℝ) * p₀.1 + (1 / 2 : ℝ) * B_i.1) + s₀ * c_R.1) := by
                rw [hx_rec, hrec1, hCombCoord, hMk0, hMk0, hMk0, hMk0]
                simp only [s₀, s₁, S_R, rim_R, c_R, Prod.fst_add, Prod.smul_fst, smul_eq_mul,
                  hBi_getD, hAi_getD]
              rw [hx0_val, hbw0_elim]
              dsimp only [dQ₀, dQ₁]
              ring
            rw [hx0, sub_self, mul_zero] at hx0_expand
            obtain ⟨hT1, hT2, hT3⟩ := hNonnegZero3
              (mul_nonneg hbw1 hHalfBi_nn)
              (mul_nonneg hbw2 (le_of_lt hdQ₁_pos))
              (mul_nonneg hbw3 hdQ₀_nn)
              (by linarith)
            have hbw2_0 : b_w 2 = 0 := (mul_eq_zero.mp hT2).resolve_right (ne_of_gt hdQ₁_pos)

            by_cases hiL : i.val = us.length - 1
            · have hv_eq : us[i.val]'i.isLt = us[us.length - 1]'hL := hGetEq us rfl _ _ hiL
              have hB_eq : B_i = Q_u[us.length - 1]'(Nat.lt_of_lt_of_eq hL hlen.symm) :=
                hGetEq Q_u rfl _ _ hiL
              by_cases hr0 : r.val = 0
              · have hs₀_0 : s₀ = 0 := by simp [s₀, hr0]
                have hx1_eq : x 1 = b_w 3 := by
                  rw [hx_rec, hrec1, hCombCoord, hMk1, hMk1, hMk1, hMk1, hbw2_0]; ring
                have hx2_eq : x 2 =
                    b_w 0 * p₀.2 +
                    b_w 1 * ((p₀.2 + (Q_u[us.length - 1]'(Nat.lt_of_lt_of_eq hL hlen.symm)).2) / 2) +
                    b_w 3 * mBotZ u (us[us.length - 1]'hL) b := by
                  have hx2_val : x 2 =
                      b_w 0 * p₀.2 +
                      b_w 1 * ((1 / 2 : ℝ) * p₀.2 + (1 / 2 : ℝ) * B_i.2) +
                      b_w 2 * ((1 - s₁) * mBotZ u (us[i.val]'i.isLt) b + s₁ * c_R.2) +
                      b_w 3 * ((1 - s₀) * mBotZ u (us[i.val]'i.isLt) b + s₀ * c_R.2) := by
                    rw [hx_rec, hrec1, hCombCoord, hMk2, hMk2, hMk2, hMk2]
                    simp only [s₀, s₁, S_R, rim_R, c_R, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
                      hBi_getD, hAi_getD]
                  rw [hx2_val, hbw2_0, hs₀_0, hv_eq, hB_eq]; ring
                have hrim_eq : rim_R =
                    cut2cBdryEdgeRimSimps (vMap u) (vMap (us[us.length - 1]'hL))
                      (tChainBdry u (us[us.length - 1]'hL) b)
                      (wChainBdry u (us[us.length - 1]'hL) b) := by
                  dsimp only [rim_R]
                  rw [if_pos ⟨rfl, hiL⟩, hv_eq]
                have hrim_r0 : rim_R[r.val]'(by omega) =
                    {vMap u, vMap (us[us.length - 1]'hL), wL_end} := by
                  have hne_bdry : 0 < (cut2cBdryEdgeRimSimps (vMap u) (vMap (us[us.length - 1]'hL))
                      (tChainBdry u (us[us.length - 1]'hL) b)
                      (wChainBdry u (us[us.length - 1]'hL) b)).length := by
                    rw [← hrim_eq]; omega
                  exact (hGetEq rim_R hrim_eq _ hne_bdry hr0).trans (hRimHead _ _ _ _ hwL hne_bdry)
                have hw_eq : Ψ_cup x =
                    b_w 0 • Pi.single (vMap u) (1 : ℝ) +
                    b_w 1 • simpBarycenter K'.n {vMap u, vMap (us[us.length - 1]'hL)} +
                    b_w 3 • cut2cFlagPt K'.n h' c₁ δ C'₂
                      {vMap u, vMap (us[us.length - 1]'hL), wL_end} := by
                  rw [hCup_rec, hrec2, hVec4Sum, hbw2_0, zero_smul, add_zero, hBarySingle]
                  change b_w 0 • Pi.single (vMap u) 1 +
                      b_w 1 • simpBarycenter K'.n {vMap u, vMap (us[i.val]'i.isLt)} +
                      b_w 3 • cut2cFlagPt K'.n h' c₁ δ C'₂ (rim_R[r.val]'(by omega)) = _
                  rw [hrim_r0, hv_eq]
                exact hEvalWallL (b_w 0) (b_w 1) (b_w 3) hbw0 hbw1 hbw3 (by linarith)
                  hx1_eq hx2_eq hw_eq
              · have hs₀_pos : 0 < s₀ := div_pos (Nat.cast_pos.mpr (by omega)) hSR_pos
                have hdQ₀_pos : 0 < dQ₀ :=
                  add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hHalfBi_nn)
                    (mul_pos hs₀_pos hcR_pos)
                have hbw3_0 : b_w 3 = 0 := (mul_eq_zero.mp hT3).resolve_right (ne_of_gt hdQ₀_pos)
                have hx1_0 : x 1 = 0 := by
                  rw [hx_rec, hrec1, hCombCoord, hMk1, hMk1, hMk1, hMk1, hbw2_0, hbw3_0]; ring
                have hx2_eq : x 2 =
                    b_w 0 * p₀.2 +
                    b_w 1 * ((p₀.2 + (Q_u[us.length - 1]'(Nat.lt_of_lt_of_eq hL hlen.symm)).2) / 2) +
                    (0 : ℝ) * mBotZ u (us[us.length - 1]'hL) b := by
                  rw [hx_rec, hrec1, hCombCoord, hMk2, hMk2, hMk2, hMk2, hbw2_0, hbw3_0]
                  simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hBi_getD, hB_eq]; ring
                have hw_eq : Ψ_cup x =
                    b_w 0 • Pi.single (vMap u) (1 : ℝ) +
                    b_w 1 • simpBarycenter K'.n {vMap u, vMap (us[us.length - 1]'hL)} +
                    (0 : ℝ) • cut2cFlagPt K'.n h' c₁ δ C'₂
                      {vMap u, vMap (us[us.length - 1]'hL), wL_end} := by
                  rw [hCup_rec, hrec2, hVec4Sum, hbw2_0, hbw3_0]
                  simp only [zero_smul, add_zero]
                  rw [hBarySingle, hv_eq]
                exact hEvalWallL (b_w 0) (b_w 1) 0 hbw0 hbw1 le_rfl (by linarith)
                  hx1_0 hx2_eq hw_eq
            · have hBi_pos : 0 < (1 / 2 : ℝ) * (sgn_x * (B_i.1 - p₀.1)) := by
                have hpos := hQMid_pos i (by omega) hiL
                dsimp only [B_i]
                linarith
              have hdQ₀_pos : 0 < dQ₀ :=
                add_pos_of_pos_of_nonneg (mul_pos (by linarith) hBi_pos)
                  (mul_nonneg hs₀_nn (le_of_lt hcR_pos))
              have hbw1_0 : b_w 1 = 0 := (mul_eq_zero.mp hT1).resolve_right (ne_of_gt hBi_pos)
              have hbw3_0 : b_w 3 = 0 := (mul_eq_zero.mp hT3).resolve_right (ne_of_gt hdQ₀_pos)
              have hbw0_1 : b_w 0 = 1 := by linarith
              have hx1_0 : x 1 = 0 := by
                rw [hx_rec, hrec1, hCombCoord, hMk1, hMk1, hMk1, hMk1, hbw1_0, hbw2_0, hbw3_0]; ring
              have hx2_eq : x 2 =
                  (1 : ℝ) * p₀.2 + (0 : ℝ) * ((p₀.2 + (Q_u[0]'(Nat.lt_of_lt_of_eq h0 hlen.symm)).2) / 2) +
                  (0 : ℝ) * mBotZ u (us[0]'h0) b := by
                rw [hx_rec, hrec1, hCombCoord, hMk2, hMk2, hMk2, hMk2, hbw0_1, hbw1_0, hbw2_0, hbw3_0]
                ring
              have hw_eq : Ψ_cup x =
                  (1 : ℝ) • Pi.single (vMap u) (1 : ℝ) +
                  (0 : ℝ) • simpBarycenter K'.n {vMap u, vMap (us[0]'h0)} +
                  (0 : ℝ) • cut2cFlagPt K'.n h' c₁ δ C'₂ {vMap u, vMap (us[0]'h0), w0_end} := by
                rw [hCup_rec, hrec2, hVec4Sum, hbw0_1, hbw1_0, hbw2_0, hbw3_0, hBarySingle]
                simp
              exact hEvalWall0 1 0 0 (by norm_num) le_rfl le_rfl (by norm_num) hx1_0 hx2_eq hw_eq
        · have hCond : ¬ (false = true ∨ 0 < i.val) := fun h => h.elim Bool.noConfusion hi0
          rw [if_neg hCond] at hrec_R
          simp at hrec_R

      · 
        by_cases hi1 : i.val + 1 < us.length
        · rw [if_pos (Or.inr hi1)] at hrec_L
          have hnext_eq : (i.val + 1) % us.length = i.val + 1 := Nat.mod_eq_of_lt hi1
          let B_i := Q_u[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm)
          let C_i := Q_u[i.val + 1]'(Nat.lt_of_lt_of_eq hi1 hlen.symm)
          have hBi_getD : Q_u.getD i.val p₀ = B_i := hGetD_Q i.val i.isLt
          have hCi_getD : Q_u.getD ((i.val + 1) % us.length) p₀ = C_i := by
            simp only [hnext_eq, hGetD_Q (i.val + 1) hi1, C_i]
          let c_L := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B_i + (1 / 3 : ℝ) • C_i
          have hcL_pos : 0 < sgn_x * (c_L.1 - p₀.1) := hCent_pos i.val hi1
          have hBi_nn : 0 ≤ sgn_x * (B_i.1 - p₀.1) := hQAll_nonneg i.val i.isLt
          have hHalfBi_nn : 0 ≤ (1 / 2 : ℝ) * (sgn_x * (B_i.1 - p₀.1)) := by linarith

          rcases List.mem_cons.mp hrec_L with hrec_base | hrec_tail
          · 
            obtain ⟨hrec1, hrec2⟩ := Prod.mk.inj hrec_base
            have hx0_expand : sgn_x * (x 0 - p₀.1) =
                b_w 1 * ((1 / 2 : ℝ) * (sgn_x * (B_i.1 - p₀.1))) +
                (b_w 2 + b_w 3) * (sgn_x * (c_L.1 - p₀.1)) := by
              have hx0_val : x 0 =
                  b_w 0 * p₀.1 + b_w 1 * ((1 / 2 : ℝ) * p₀.1 + (1 / 2 : ℝ) * B_i.1) +
                  b_w 2 * c_L.1 + b_w 3 * c_L.1 := by
                rw [hx_rec, hrec1, hCombCoord, hMk0, hMk0, hMk0, hMk0]
                simp only [c_L, Prod.fst_add, Prod.smul_fst, smul_eq_mul, hBi_getD, hCi_getD]
              rw [hx0_val, hbw0_elim]
              ring
            rw [hx0, sub_self, mul_zero] at hx0_expand
            have hbw23_nn : 0 ≤ b_w 2 + b_w 3 := by linarith
            obtain ⟨hT1, hT2, _⟩ := hNonnegZero3
              (mul_nonneg hbw1 hHalfBi_nn)
              (mul_nonneg hbw23_nn (le_of_lt hcL_pos))
              le_rfl (by linarith)
            have hbw23_0 : b_w 2 + b_w 3 = 0 :=
              (mul_eq_zero.mp hT2).resolve_right (ne_of_gt hcL_pos)
            have hbw2_0 : b_w 2 = 0 := by linarith
            have hbw3_0 : b_w 3 = 0 := by linarith
            have hx1_0 : x 1 = 0 := by
              rw [hx_rec, hrec1, hCombCoord, hMk1, hMk1, hMk1, hMk1, hbw2_0, hbw3_0]; ring
            by_cases hi0 : i.val = 0
            · have hv_eq : us[i.val]'i.isLt = us[0]'h0 := hGetEq us rfl _ _ hi0
              have hB_eq : B_i = Q_u[0]'(Nat.lt_of_lt_of_eq h0 hlen.symm) :=
                hGetEq Q_u rfl _ _ hi0
              have hx2_eq : x 2 =
                  b_w 0 * p₀.2 +
                  b_w 1 * ((p₀.2 + (Q_u[0]'(Nat.lt_of_lt_of_eq h0 hlen.symm)).2) / 2) +
                  (0 : ℝ) * mBotZ u (us[0]'h0) b := by
                rw [hx_rec, hrec1, hCombCoord, hMk2, hMk2, hMk2, hMk2, hbw2_0, hbw3_0]
                simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hBi_getD, hB_eq]; ring
              have hw_eq : Ψ_cup x =
                  b_w 0 • Pi.single (vMap u) (1 : ℝ) +
                  b_w 1 • simpBarycenter K'.n {vMap u, vMap (us[0]'h0)} +
                  (0 : ℝ) • cut2cFlagPt K'.n h' c₁ δ C'₂ {vMap u, vMap (us[0]'h0), w0_end} := by
                rw [hCup_rec, hrec2, hVec4Sum, hbw2_0, hbw3_0]
                simp only [zero_smul, add_zero]
                rw [hBarySingle, hv_eq]
              exact hEvalWall0 (b_w 0) (b_w 1) 0 hbw0 hbw1 le_rfl (by linarith)
                hx1_0 hx2_eq hw_eq
            · have hBi_pos : 0 < (1 / 2 : ℝ) * (sgn_x * (B_i.1 - p₀.1)) := by
                have hpos := hQMid_pos i hi0 (by omega)
                dsimp only [B_i]
                linarith
              have hbw1_0 : b_w 1 = 0 := (mul_eq_zero.mp hT1).resolve_right (ne_of_gt hBi_pos)
              have hbw0_1 : b_w 0 = 1 := by linarith
              have hx2_eq : x 2 =
                  (1 : ℝ) * p₀.2 + (0 : ℝ) * ((p₀.2 + (Q_u[0]'(Nat.lt_of_lt_of_eq h0 hlen.symm)).2) / 2) +
                  (0 : ℝ) * mBotZ u (us[0]'h0) b := by
                rw [hx_rec, hrec1, hCombCoord, hMk2, hMk2, hMk2, hMk2, hbw0_1, hbw1_0, hbw2_0, hbw3_0]
                ring
              have hw_eq : Ψ_cup x =
                  (1 : ℝ) • Pi.single (vMap u) (1 : ℝ) +
                  (0 : ℝ) • simpBarycenter K'.n {vMap u, vMap (us[0]'h0)} +
                  (0 : ℝ) • cut2cFlagPt K'.n h' c₁ δ C'₂ {vMap u, vMap (us[0]'h0), w0_end} := by
                rw [hCup_rec, hrec2, hVec4Sum, hbw0_1, hbw1_0, hbw2_0, hbw3_0, hBarySingle]
                simp
              exact hEvalWall0 1 0 0 (by norm_num) le_rfl le_rfl (by norm_num) hx1_0 hx2_eq hw_eq

          · 
            rcases List.mem_map.mp hrec_tail with ⟨r, _, hrec_rim⟩
            obtain ⟨hrec1, hrec2⟩ := Prod.mk.inj hrec_rim.symm
            let rim_L :=
              if false = false ∧ i.val = 0 then
                cut2cBdryEdgeRimSimps (vMap u) (vMap (us[i.val]'i.isLt))
                  (tChainBdry u (us[i.val]'i.isLt) b) (wChainBdry u (us[i.val]'i.isLt) b)
              else
                (cut2cIntEdgeRimSimps (vMap u) (vMap (us[i.val]'i.isLt))
                  (tChainInt u (us[i.val]'i.isLt) b) (wChainInt u (us[i.val]'i.isLt) b)).drop
                  (wChainInt u (us[i.val]'i.isLt) b).length
            let S_L : ℕ := rim_L.length - 1
            have hSL_def : S_L = rim_L.length - 1 := rfl
            have hr_lt : r.val < S_L := r.isLt
            have hSL_pos : (0 : ℝ) < (S_L : ℝ) := Nat.cast_pos.mpr (by omega)
            let s₀ : ℝ := (r.val : ℝ) / (S_L : ℝ)
            let s₁ : ℝ := ((r.val + 1 : ℕ) : ℝ) / (S_L : ℝ)
            have hs₀_nn : 0 ≤ s₀ := div_nonneg (Nat.cast_nonneg _) (le_of_lt hSL_pos)
            have hs₀_lt1 : s₀ < 1 := (div_lt_one hSL_pos).mpr (Nat.cast_lt.mpr hr_lt)
            have hs₁_pos : 0 < s₁ := div_pos (Nat.cast_pos.mpr (by omega)) hSL_pos
            have hs₁_le1 : s₁ ≤ 1 := (div_le_one hSL_pos).mpr (Nat.cast_le.mpr (by omega))
            let dQ₀ : ℝ :=
              (1 - s₀) * ((1 / 2 : ℝ) * (sgn_x * (B_i.1 - p₀.1))) + s₀ * (sgn_x * (c_L.1 - p₀.1))
            let dQ₁ : ℝ :=
              (1 - s₁) * ((1 / 2 : ℝ) * (sgn_x * (B_i.1 - p₀.1))) + s₁ * (sgn_x * (c_L.1 - p₀.1))
            have hdQ₀_nn : 0 ≤ dQ₀ :=
              add_nonneg (mul_nonneg (by linarith) hHalfBi_nn)
                (mul_nonneg hs₀_nn (le_of_lt hcL_pos))
            have hdQ₁_pos : 0 < dQ₁ :=
              add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hHalfBi_nn)
                (mul_pos hs₁_pos hcL_pos)
            have hx0_expand : sgn_x * (x 0 - p₀.1) =
                b_w 1 * ((1 / 2 : ℝ) * (sgn_x * (B_i.1 - p₀.1))) +
                b_w 2 * dQ₀ + b_w 3 * dQ₁ := by
              have hx0_val : x 0 =
                  b_w 0 * p₀.1 +
                  b_w 1 * ((1 / 2 : ℝ) * p₀.1 + (1 / 2 : ℝ) * B_i.1) +
                  b_w 2 * ((1 - s₀) * ((1 / 2 : ℝ) * p₀.1 + (1 / 2 : ℝ) * B_i.1) + s₀ * c_L.1) +
                  b_w 3 * ((1 - s₁) * ((1 / 2 : ℝ) * p₀.1 + (1 / 2 : ℝ) * B_i.1) + s₁ * c_L.1) := by
                rw [hx_rec, hrec1, hCombCoord, hMk0, hMk0, hMk0, hMk0]
                simp only [s₀, s₁, S_L, rim_L, c_L, Prod.fst_add, Prod.smul_fst, smul_eq_mul,
                  hBi_getD, hCi_getD]
              rw [hx0_val, hbw0_elim]
              dsimp only [dQ₀, dQ₁]
              ring
            rw [hx0, sub_self, mul_zero] at hx0_expand
            obtain ⟨hT1, hT2, hT3⟩ := hNonnegZero3
              (mul_nonneg hbw1 hHalfBi_nn)
              (mul_nonneg hbw2 hdQ₀_nn)
              (mul_nonneg hbw3 (le_of_lt hdQ₁_pos))
              (by linarith)
            have hbw3_0 : b_w 3 = 0 := (mul_eq_zero.mp hT3).resolve_right (ne_of_gt hdQ₁_pos)

            by_cases hi0 : i.val = 0
            · have hv_eq : us[i.val]'i.isLt = us[0]'h0 := hGetEq us rfl _ _ hi0
              have hB_eq : B_i = Q_u[0]'(Nat.lt_of_lt_of_eq h0 hlen.symm) :=
                hGetEq Q_u rfl _ _ hi0
              by_cases hr0 : r.val = 0
              · have hs₀_0 : s₀ = 0 := by simp [s₀, hr0]
                have hx1_eq : x 1 = b_w 2 := by
                  rw [hx_rec, hrec1, hCombCoord, hMk1, hMk1, hMk1, hMk1, hbw3_0]; ring
                have hx2_eq : x 2 =
                    b_w 0 * p₀.2 +
                    b_w 1 * ((p₀.2 + (Q_u[0]'(Nat.lt_of_lt_of_eq h0 hlen.symm)).2) / 2) +
                    b_w 2 * mBotZ u (us[0]'h0) b := by
                  have hx2_val : x 2 =
                      b_w 0 * p₀.2 +
                      b_w 1 * ((1 / 2 : ℝ) * p₀.2 + (1 / 2 : ℝ) * B_i.2) +
                      b_w 2 * ((1 - s₀) * mBotZ u (us[i.val]'i.isLt) b + s₀ * c_L.2) +
                      b_w 3 * ((1 - s₁) * mBotZ u (us[i.val]'i.isLt) b + s₁ * c_L.2) := by
                    rw [hx_rec, hrec1, hCombCoord, hMk2, hMk2, hMk2, hMk2]
                    simp only [s₀, s₁, S_L, rim_L, c_L, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
                      hBi_getD, hCi_getD]
                  rw [hx2_val, hbw3_0, hs₀_0, hv_eq, hB_eq]; ring
                have hrim_eq : rim_L =
                    cut2cBdryEdgeRimSimps (vMap u) (vMap (us[0]'h0))
                      (tChainBdry u (us[0]'h0) b) (wChainBdry u (us[0]'h0) b) := by
                  dsimp only [rim_L]
                  rw [if_pos ⟨rfl, hi0⟩, hv_eq]
                have hrim_r0 : rim_L[r.val]'(by omega) =
                    {vMap u, vMap (us[0]'h0), w0_end} := by
                  have hne_bdry : 0 < (cut2cBdryEdgeRimSimps (vMap u) (vMap (us[0]'h0))
                      (tChainBdry u (us[0]'h0) b) (wChainBdry u (us[0]'h0) b)).length := by
                    rw [← hrim_eq]; omega
                  exact (hGetEq rim_L hrim_eq _ hne_bdry hr0).trans (hRimHead _ _ _ _ hw0 hne_bdry)
                have hw_eq : Ψ_cup x =
                    b_w 0 • Pi.single (vMap u) (1 : ℝ) +
                    b_w 1 • simpBarycenter K'.n {vMap u, vMap (us[0]'h0)} +
                    b_w 2 • cut2cFlagPt K'.n h' c₁ δ C'₂
                      {vMap u, vMap (us[0]'h0), w0_end} := by
                  rw [hCup_rec, hrec2, hVec4Sum, hbw3_0, zero_smul, add_zero, hBarySingle]
                  change b_w 0 • Pi.single (vMap u) 1 +
                      b_w 1 • simpBarycenter K'.n {vMap u, vMap (us[i.val]'i.isLt)} +
                      b_w 2 • cut2cFlagPt K'.n h' c₁ δ C'₂ (rim_L[r.val]'(by omega)) = _
                  rw [hrim_r0, hv_eq]
                exact hEvalWall0 (b_w 0) (b_w 1) (b_w 2) hbw0 hbw1 hbw2 (by linarith)
                  hx1_eq hx2_eq hw_eq
              · have hs₀_pos : 0 < s₀ := div_pos (Nat.cast_pos.mpr (by omega)) hSL_pos
                have hdQ₀_pos : 0 < dQ₀ :=
                  add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hHalfBi_nn)
                    (mul_pos hs₀_pos hcL_pos)
                have hbw2_0 : b_w 2 = 0 := (mul_eq_zero.mp hT2).resolve_right (ne_of_gt hdQ₀_pos)
                have hx1_0 : x 1 = 0 := by
                  rw [hx_rec, hrec1, hCombCoord, hMk1, hMk1, hMk1, hMk1, hbw2_0, hbw3_0]; ring
                have hx2_eq : x 2 =
                    b_w 0 * p₀.2 +
                    b_w 1 * ((p₀.2 + (Q_u[0]'(Nat.lt_of_lt_of_eq h0 hlen.symm)).2) / 2) +
                    (0 : ℝ) * mBotZ u (us[0]'h0) b := by
                  rw [hx_rec, hrec1, hCombCoord, hMk2, hMk2, hMk2, hMk2, hbw2_0, hbw3_0]
                  simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hBi_getD, hB_eq]; ring
                have hw_eq : Ψ_cup x =
                    b_w 0 • Pi.single (vMap u) (1 : ℝ) +
                    b_w 1 • simpBarycenter K'.n {vMap u, vMap (us[0]'h0)} +
                    (0 : ℝ) • cut2cFlagPt K'.n h' c₁ δ C'₂ {vMap u, vMap (us[0]'h0), w0_end} := by
                  rw [hCup_rec, hrec2, hVec4Sum, hbw2_0, hbw3_0]
                  simp only [zero_smul, add_zero]
                  rw [hBarySingle, hv_eq]
                exact hEvalWall0 (b_w 0) (b_w 1) 0 hbw0 hbw1 le_rfl (by linarith)
                  hx1_0 hx2_eq hw_eq
            · have hBi_pos : 0 < (1 / 2 : ℝ) * (sgn_x * (B_i.1 - p₀.1)) := by
                have hpos := hQMid_pos i hi0 (by omega)
                dsimp only [B_i]
                linarith
              have hdQ₀_pos : 0 < dQ₀ :=
                add_pos_of_pos_of_nonneg (mul_pos (by linarith) hBi_pos)
                  (mul_nonneg hs₀_nn (le_of_lt hcL_pos))
              have hbw1_0 : b_w 1 = 0 := (mul_eq_zero.mp hT1).resolve_right (ne_of_gt hBi_pos)
              have hbw2_0 : b_w 2 = 0 := (mul_eq_zero.mp hT2).resolve_right (ne_of_gt hdQ₀_pos)
              have hbw0_1 : b_w 0 = 1 := by linarith
              have hx1_0 : x 1 = 0 := by
                rw [hx_rec, hrec1, hCombCoord, hMk1, hMk1, hMk1, hMk1, hbw1_0, hbw2_0, hbw3_0]; ring
              have hx2_eq : x 2 =
                  (1 : ℝ) * p₀.2 + (0 : ℝ) * ((p₀.2 + (Q_u[0]'(Nat.lt_of_lt_of_eq h0 hlen.symm)).2) / 2) +
                  (0 : ℝ) * mBotZ u (us[0]'h0) b := by
                rw [hx_rec, hrec1, hCombCoord, hMk2, hMk2, hMk2, hMk2, hbw0_1, hbw1_0, hbw2_0, hbw3_0]
                ring
              have hw_eq : Ψ_cup x =
                  (1 : ℝ) • Pi.single (vMap u) (1 : ℝ) +
                  (0 : ℝ) • simpBarycenter K'.n {vMap u, vMap (us[0]'h0)} +
                  (0 : ℝ) • cut2cFlagPt K'.n h' c₁ δ C'₂ {vMap u, vMap (us[0]'h0), w0_end} := by
                rw [hCup_rec, hrec2, hVec4Sum, hbw0_1, hbw1_0, hbw2_0, hbw3_0, hBarySingle]
                simp
              exact hEvalWall0 1 0 0 (by norm_num) le_rfl le_rfl (by norm_num) hx1_0 hx2_eq hw_eq
        · have hCond : ¬ (false = true ∨ i.val + 1 < us.length) :=
            fun h => h.elim Bool.noConfusion hi1
          rw [if_neg hCond] at hrec_L
          simp at hrec_L

  intro x hxCyl
  refine ⟨?_, ?_⟩
  · intro hu_m hx0_m
    have hp0_m : p₀.1 = -(1 / 8 : ℝ) := (hpFund_m u).mpr hu_m
    obtain ⟨hm_in, _, hψ, hy₂⟩ :=
      hSeamUnified x hxCyl (Or.inl hu_m) (hx0_m.trans hp0_m.symm)
    exact ⟨hm_in hu_m, hψ, hy₂⟩
  · intro hu_p hx0_p
    have hp0_p : p₀.1 = (1 / 8 : ℝ) := (hpFund_p u).mpr hu_p
    obtain ⟨_, hp_in, hψ, hy₂⟩ :=
      hSeamUnified x hxCyl (Or.inr hu_p) (hx0_p.trans hp0_p.symm)
    exact ⟨hp_in hu_p, hψ, hy₂⟩


theorem cut2cw_slanted_cone_partition_and_affinity (W₁₁ M₁_ext K' M₂_ext : ZHCombMan3)
    (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
    (ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
    (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
    (ι₂_ext : (Fin M₂_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
    (X₁ : Set (Fin W₁₁.n → ℝ))
    (T'_minus T'_plus : Set (Fin M₁_ext.n → ℝ))
    (T_K'_m T_K'_p : Set (Fin K'.n → ℝ))
    (T_mer S_mid₂ : Set (Fin M₂_ext.n → ℝ))
    (g'₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
    (φ₁ : (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2)
    (r₂ r₃ c₁ δ s₂ : ℝ)
    (v_r2₂ v_r3₂ : Fin 4 → Fin M₂_ext.n)
    (h' : Fin K'.n → ℝ)
    (ψ' y₂' : (Fin K'.n → ℝ) → AddCircle (1 : ℝ))
    (ψ_ext : (Fin M₂_ext.n → ℝ) → AddCircle (1 : ℝ))
    (N₂ : ℕ) (tris₂ : List (CombTri N₂))
    (cyc₂_m cyc₂_p : List (Fin N₂))
    (pFund : Fin N₂ → ℝ × ℝ) (sh₁ sh₂ : CombTri N₂ → ℤ)
    (vMap : Fin N₂ → Fin K'.n)
    (usOf : Fin N₂ → List (Fin N₂))
    (shOf : (u : Fin N₂) → Fin (usOf u).length → ℤ)
    (mBotZ : Fin N₂ → Fin N₂ → Bool → ℝ)
    (pVertZ : Fin N₂ → Fin K'.n → ℝ)
    (qCtrOf : Fin N₂ → Bool → ℝ × ℝ)
    (tChainInt : Fin N₂ → Fin N₂ → Bool → List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n))
    (wChainInt : Fin N₂ → Fin N₂ → Bool → List (Fin K'.n))
    (tChainBdry : Fin N₂ → Fin N₂ → Bool → List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n))
    (wChainBdry : Fin N₂ → Fin N₂ → Bool → List (Fin K'.n))
    (bChainOf : Fin N₂ → Bool → List (Fin K'.n))
    (u : Fin N₂) (b : Bool)
    (cyc_lid : List (Fin (cut2cSdCard K')))
    (lidTris2D : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (Φ_star : ℝ × ℝ → (Fin (cut2cSdCard K') → ℝ)) :
    let C'₂ : Finset (Fin K'.n) := Finset.univ.image vMap
    let us := usOf u
    let Q_u := List.ofFn (fun i : Fin us.length =>
      cut2eAddZ1 (pFund (us[i.val]'i.isLt)) (shOf u i))
    let isInt := decide (u ∉ cyc₂_m ∧ u ∉ cyc₂_p)
    let P_rim := cut2cwRimVerts2D (pFund u) us Q_u
      (fun v => mBotZ u v b) (fun w => pVertZ u w)
      (fun v => wChainInt u v b) (fun v => wChainBdry u v b) (bChainOf u b) isInt
    let D_lid := cut2cwLidSetP0 (pFund u) us Q_u (fun v => mBotZ u v b) isInt
    let Ψ_lid : ℝ × ℝ → (Fin K'.n → ℝ) := fun q => cut2cSdWeightedIncl K' h' c₁ δ C'₂ (Φ_star q)
    let wallRecs := cut2cwWallRecords h' c₁ δ C'₂ (vMap u) (pFund u) vMap us Q_u
      (fun v => mBotZ u v b) (fun v => tChainInt u v b) (fun v => wChainInt u v b)
      (fun v => tChainBdry u v b) (fun v => wChainBdry u v b) isInt
    let Ψ_cup := cut2cwCupMap (vMap u) (pFund u) D_lid Ψ_lid wallRecs
    let cupTets := cut2cwCupTets (pFund u) lidTris2D wallRecs
    let Cyl_u : Set R3 := {x : R3 | ∃ T ∈ cupTets, x ∈ polyCellSet (tetCell T)}
    IsCut2ETwoSidedAnnulusExcision W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁
      r₂ r₃ c₁ δ s₂ N₂ tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂
      K' ι_K' T_K'_m T_K'_p h' ψ' y₂' vMap
      M₂_ext ι₂_ext T_mer S_mid₂ v_r2₂ v_r3₂ ψ_ext →
    IsCut2CSlantedStarSys K' T_K'_m T_K'_p h' ψ' y₂' c₁ δ s₂ N₂ tris₂ cyc₂_m cyc₂_p
      pFund sh₁ sh₂ vMap usOf shOf mBotZ pVertZ qCtrOf →
    ((u ∉ cyc₂_m ∧ u ∉ cyc₂_p →
      ∀ v ∈ usOf u,
        IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u v b
          (tChainInt u v b) (wChainInt u v b)) ∧
     ((u ∈ cyc₂_m ∨ u ∈ cyc₂_p) →
      (∀ i : Fin (usOf u).length, i.val ≠ 0 → i.val ≠ (usOf u).length - 1 →
        IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u ((usOf u)[i.val]'i.isLt) b
          (tChainInt u ((usOf u)[i.val]'i.isLt) b) (wChainInt u ((usOf u)[i.val]'i.isLt) b)) ∧
      (∀ h0 : 0 < (usOf u).length,
        IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u ((usOf u)[0]'h0) b
          (tChainBdry u ((usOf u)[0]'h0) b) (wChainBdry u ((usOf u)[0]'h0) b)) ∧
      (∀ hL : (usOf u).length - 1 < (usOf u).length,
        IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u ((usOf u)[(usOf u).length - 1]'hL) b
          (tChainBdry u ((usOf u)[(usOf u).length - 1]'hL) b)
          (wChainBdry u ((usOf u)[(usOf u).length - 1]'hL) b)) ∧
      (∀ h0 : 0 < (usOf u).length, ∀ hL : (usOf u).length - 1 < (usOf u).length,
        IsCut2CBdryArcChain K' h' c₁ vMap u ((usOf u)[0]'h0)
          ((usOf u)[(usOf u).length - 1]'hL) b (bChainOf u b)))) →
    (u ∉ cyc₂_m ∧ u ∉ cyc₂_p →
      (cyc_lid.map (fun j => ((cut2cSdEquiv K').symm j).1)) =
        (List.finRange (usOf u).length).flatMap (fun i =>
          let v := (usOf u)[i.val]'i.isLt
          (cut2cIntEdgeRimSimps (vMap u) (vMap v) (tChainInt u v b) (wChainInt u v b)).dropLast)) →
    (∀ h0 : 0 < (usOf u).length, ∀ hL : (usOf u).length - 1 < (usOf u).length,
      (u ∈ cyc₂_m ∨ u ∈ cyc₂_p) →
      (cyc_lid.map (fun j => ((cut2cSdEquiv K').symm j).1)) =
        (cut2cBdryEdgeRimSimps (vMap u) (vMap ((usOf u)[0]'h0))
          (tChainBdry u ((usOf u)[0]'h0) b) (wChainBdry u ((usOf u)[0]'h0) b)).dropLast ++
        ((List.finRange ((usOf u).length - 2)).flatMap (fun i =>
          let v := (usOf u)[i.val + 1]'(by omega)
          (cut2cIntEdgeRimSimps (vMap u) (vMap v) (tChainInt u v b) (wChainInt u v b)).dropLast)) ++
        (cut2cBdryEdgeRimSimps (vMap u) (vMap ((usOf u)[(usOf u).length - 1]'hL))
          (tChainBdry u ((usOf u)[(usOf u).length - 1]'hL) b)
          (wChainBdry u ((usOf u)[(usOf u).length - 1]'hL) b)).reverse ++
        cut2cBdryArcRimSimps (vMap u) (bChainOf u b)) →
    ∀ (hLenP : P_rim.length = cyc_lid.length),
    (∀ d ∈ lidTris2D, 0 < det2D (d.2.1 - d.1) (d.2.2 - d.1)) →
    (∀ i j : Fin lidTris2D.length, i ≠ j →
      Disjoint (interior (triHull2D (lidTris2D[i.val]'i.isLt)))
               (interior (triHull2D (lidTris2D[j.val]'j.isLt)))) →
    D_lid = {q : ℝ × ℝ | ∃ d ∈ lidTris2D, q ∈ triHull2D d} →
    (∀ d ∈ lidTris2D,
      (∃ A : (ℝ × ℝ) →ᵃ[ℝ] (Fin (cut2cSdCard K') → ℝ), Set.EqOn Φ_star A (triHull2D d)) ∧
      (∃ f ∈ cut2cLidTris K' h' c₁ vMap u b, Φ_star '' (triHull2D d) ⊆ simplexCarrier (cut2cSdCard K') f)) →
    (∀ r : Fin P_rim.length, ∀ β ∈ Set.Icc (0 : ℝ) 1,
      Φ_star ((1 - β) • (P_rim[r.val]'r.isLt) +
              β • (P_rim[(r.val + 1) % P_rim.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)))) =
        (1 - β) • (Pi.single (cyc_lid[r.val]'(Nat.lt_of_lt_of_eq r.isLt hLenP)) (1 : ℝ) : Fin (cut2cSdCard K') → ℝ) +
        β • (Pi.single (cyc_lid[(r.val + 1) % cyc_lid.length]'
          (Nat.mod_lt _ (Nat.zero_lt_of_lt (Nat.lt_of_lt_of_eq r.isLt hLenP)))) (1 : ℝ) : Fin (cut2cSdCard K') → ℝ)) →
    Cyl_u = cut2cSlantedCupModelSet (pFund u) us Q_u (fun v => mBotZ u v b) isInt ∧
    (∀ T ∈ cupTets, 0 < tetDet T ∧ ∀ x ∈ polyCellSet (tetCell T),
      x 0 ∈ Set.Icc (-(1 / 8 : ℝ)) (1 / 8) ∧ x 1 ∈ Set.Icc (0 : ℝ) 1 ∧
      |x 2 - (pFund u).2| < 2 / 9 ∧ (u ∉ cyc₂_m ∧ u ∉ cyc₂_p → |x 0| < 1 / 8)) ∧
    (∀ i j : Fin cupTets.length, i ≠ j →
      Disjoint (interior (polyCellSet (tetCell (cupTets[i.val]'i.isLt))))
               (interior (polyCellSet (tetCell (cupTets[j.val]'j.isLt))))) ∧
    ContinuousOn Ψ_cup Cyl_u ∧
    (∀ T ∈ cupTets,
      (∃ A : R3 →ᵃ[ℝ] (Fin K'.n → ℝ), Set.EqOn Ψ_cup A (polyCellSet (tetCell T))) ∧
      (∀ x ∈ polyCellSet (tetCell T),
        Ψ_cup x = cut2cwTetAffEval T ![Ψ_cup T.1, Ψ_cup T.2.1, Ψ_cup T.2.2.1, Ψ_cup T.2.2.2] x)) ∧
    (∀ rec ∈ wallRecs, Set.EqOn Ψ_cup (cut2cwTetAffEval rec.1 rec.2) (polyCellSet (tetCell rec.1))) ∧
    (∀ x ∈ Cyl_u, cut2cwTauExt h' c₁ δ C'₂ (Ψ_cup x) = x 1) ∧
    (∀ i : Fin us.length, (isInt = true ∨ i.val + 1 < us.length) →
      ∀ hiQ : i.val < Q_u.length, ∀ hjQ : (i.val + 1) % us.length < Q_u.length,
      ∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
        let q := α₀ • pFund u + α₁ • (Q_u[i.val]'hiQ) + α₂ • (Q_u[(i.val + 1) % us.length]'hjQ)
        cut2cMkColPt 0 q ∈ Cyl_u →
        Ψ_cup (cut2cMkColPt 0 q) =
          α₀ • simpBarycenter K'.n {vMap u} +
          α₁ • simpBarycenter K'.n {vMap (us[i.val]'i.isLt)} +
          α₂ • simpBarycenter K'.n
            {vMap (us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))}) ∧
    (∀ i : Fin us.length, ∀ hlen : Q_u.length = us.length,
      let prev := (i.val + us.length - 1) % us.length
      let next := (i.val + 1) % us.length
      let v := us[i.val]'i.isLt
      let A := Q_u[prev]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen.symm)
      let B := Q_u[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm)
      let C := Q_u[next]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen.symm)
      let m_0 := cut2cMkColPt 0 ((1 / 2 : ℝ) • pFund u + (1 / 2 : ℝ) • B)
      let m_1 := cut2cMkColPt 1 (((pFund u).1 + B.1) / 2, mBotZ u v b)
      ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ((isInt = true ∨ 0 < i.val) →
          let y_R := us[prev]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
          let c_R := (1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B
          let rim_R := if isInt = false ∧ i.val = us.length - 1 then
              cut2cBdryEdgeRimSimps (vMap u) (vMap v) (tChainBdry u v b) (wChainBdry u v b)
            else
              ((cut2cIntEdgeRimSimps (vMap u) (vMap v) (tChainInt u v b) (wChainInt u v b)).take
                ((wChainInt u v b).length + 1)).reverse
          let pt_R := if s ≤ τ then (1 - τ) • m_0 + (τ - s) • m_1 + s • cut2cMkColPt 1 c_R
            else (1 - s) • m_0 + (s - τ) • cut2cMkColPt 0 c_R + τ • cut2cMkColPt 1 c_R
          pt_R ∈ Cyl_u ∧
          Ψ_cup pt_R = cut2cEvalWallHalf h' c₁ δ C'₂ {vMap u, vMap v} {vMap u, vMap v, vMap y_R} rim_R τ s) ∧
        ((isInt = true ∨ i.val + 1 < us.length) →
          let y_L := us[next]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
          let c_L := (1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
          let rim_L := if isInt = false ∧ i.val = 0 then
              cut2cBdryEdgeRimSimps (vMap u) (vMap v) (tChainBdry u v b) (wChainBdry u v b)
            else
              (cut2cIntEdgeRimSimps (vMap u) (vMap v) (tChainInt u v b) (wChainInt u v b)).drop
                (wChainInt u v b).length
          let pt_L := if s ≤ τ then (1 - τ) • m_0 + (τ - s) • m_1 + s • cut2cMkColPt 1 c_L
            else (1 - s) • m_0 + (s - τ) • cut2cMkColPt 0 c_L + τ • cut2cMkColPt 1 c_L
          pt_L ∈ Cyl_u ∧
          Ψ_cup pt_L = cut2cEvalWallHalf h' c₁ δ C'₂ {vMap u, vMap v} {vMap u, vMap v, vMap y_L} rim_L τ s)) ∧
    (∀ x ∈ Cyl_u,
      (u ∈ cyc₂_m → x 0 = -(1 / 8 : ℝ) →
        Ψ_cup x ∈ T_K'_m ∧
        ψ' (Ψ_cup x) = QuotientAddGroup.mk (c₁ + (if b then 1 else -1) * δ * x 1) ∧
        y₂' (Ψ_cup x) = QuotientAddGroup.mk (s₂ * x 2)) ∧
      (u ∈ cyc₂_p → x 0 = (1 / 8 : ℝ) →
        Ψ_cup x ∈ T_K'_p ∧
        ψ' (Ψ_cup x) = QuotientAddGroup.mk (c₁ + (if b then 1 else -1) * δ * x 1) ∧
        y₂' (Ψ_cup x) = QuotientAddGroup.mk (s₂ * x 2))) :=
by
  intro C'₂ us Q_u isInt P_rim D_lid Ψ_lid wallRecs Ψ_cup cupTets Cyl_u
    hExc hStarSys hChains hCyc_int hCyc_bdry hLenP hLidDet hLidDisj hLidCover hLidTri hPhiRim
  rcases hExc with ⟨_, _, _, _, _, hDeltaPos, _, _, hStrip, hMan,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hvInj, _, _, _, _, hTwoSided, _, hTetCollar, _⟩
  have hStrip' := hStrip
  obtain ⟨hAnn, _, hpFundBounds, hpFund_m, hpFund_p, _, hLiftInter, _⟩ := hStrip'
  have hTriDistinct : ∀ τ ∈ tris₂, τ.1 ≠ τ.2.1 ∧ τ.2.1 ≠ τ.2.2 ∧ τ.2.2 ≠ τ.1 :=
    hAnn.2.2.2.1
  have hThreeDelta : ∀ t ∈ K'.tets, (zhTetFinset t ∩ C'₂).Nonempty →
      ∀ w ∈ zhTetFinset t \ C'₂, 3 * δ ≤ |h' w - c₁| :=
    fun t ht hne => (hTetCollar t ht hne).2.2.1
  have hStarSys' := hStarSys
  obtain ⟨hAddZInj, hStarLink, hShiftBounds, hSecDetLift, _, hmBotSlant, _⟩ := hStarSys'
  obtain ⟨hus3, hus_nd, hu_not_mem, hLinkCases⟩ := hStarLink u

  have hlen : Q_u.length = us.length := List.length_ofFn

  have hQ_ne_p0 : ∀ q ∈ Q_u, q ≠ pFund u := by
    intro q hq hEq
    rcases List.mem_ofFn.mp hq with ⟨i, rfl⟩
    have h0 : cut2eAddZ1 (pFund u) 0 = pFund u := by
      ext <;> simp [cut2eAddZ1]
    have hvi : us[i.val]'i.isLt = u :=
      (hAddZInj _ _ _ _ (hEq.trans h0.symm)).1
    have hmem : us[i.val]'i.isLt ∈ usOf u := List.getElem_mem i.isLt
    rw [hvi] at hmem
    exact hu_not_mem hmem

  have hQ_nodup : Q_u.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    have hi_us : i.val < us.length := Nat.lt_of_lt_of_eq i.isLt hlen
    have hj_us : j.val < us.length := Nat.lt_of_lt_of_eq j.isLt hlen
    have hij' :
        cut2eAddZ1 (pFund (us[i.val]'hi_us)) (shOf u ⟨i.val, hi_us⟩) =
        cut2eAddZ1 (pFund (us[j.val]'hj_us)) (shOf u ⟨j.val, hj_us⟩) := by
      simpa only [Q_u, List.getElem_ofFn] using hij
    have hv_eq : us[i.val]'hi_us = us[j.val]'hj_us := (hAddZInj _ _ _ _ hij').1
    have hidx_eq : (⟨i.val, hi_us⟩ : Fin us.length) = ⟨j.val, hj_us⟩ :=
      (List.nodup_iff_injective_getElem.mp hus_nd) hv_eq
    exact Fin.ext (Fin.mk.inj hidx_eq)

  let bdryDir := cut2eCycleDirEdges cyc₂_p ++ (cut2eCycleDirEdges cyc₂_m).map Prod.swap

  have hCycEdgeMem : ∀ {cyc : List (Fin N₂)} {e : Fin N₂ × Fin N₂},
      e ∈ cut2eCycleDirEdges cyc → e.1 ∈ cyc ∧ e.2 ∈ cyc := by
    intro cyc e he
    rcases List.mem_map.mp he with ⟨k, _, rfl⟩
    exact ⟨List.getElem_mem _, List.getElem_mem _⟩

  have hBdryDirSingle : ∀ {a c : Fin N₂}, (a, c) ∈ bdryDir → (pFund a).1 = (pFund c).1 := by
    intro a c hac
    rcases List.mem_append.mp hac with hp | hm
    · obtain ⟨ha, hc⟩ := hCycEdgeMem hp
      rw [(hpFund_p a).mpr ha, (hpFund_p c).mpr hc]
    · rcases List.mem_map.mp hm with ⟨e, he_mem, he_swap⟩
      obtain ⟨he1, he2⟩ := hCycEdgeMem he_mem
      have ha : a ∈ cyc₂_m := by
        have : e.2 = a := congrArg Prod.fst he_swap
        exact this ▸ he2
      have hc : c ∈ cyc₂_m := by
        have : e.1 = c := congrArg Prod.snd he_swap
        exact this ▸ he1
      rw [(hpFund_m a).mpr ha, (hpFund_m c).mpr hc]

  have hBdryDirX0 : ∀ {a c : Fin N₂},
      ((a, c) ∈ bdryDir ∨ (c, a) ∈ bdryDir) → (pFund a).1 = (pFund c).1 := by
    intro a c h
    rcases h with hac | hca
    · exact hBdryDirSingle hac
    · exact (hBdryDirSingle hca).symm

  have hBdryEndsX0 : ∀ h0 : 0 < us.length, ∀ hL : us.length - 1 < us.length,
      (u ∈ cyc₂_m ∨ u ∈ cyc₂_p) →
      (pFund (us[0]'h0)).1 = (pFund u).1 ∧ (pFund (us[us.length - 1]'hL)).1 = (pFund u).1 := by
    intro h0 hL hub
    rcases hLinkCases with ⟨hnotm, hnotp, _⟩ | ⟨_, _, h0_bd, hL_bd, _⟩
    · exact False.elim (hub.elim hnotm hnotp)
    · exact ⟨(hBdryDirX0 (h0_bd h0)).symm, (hBdryDirX0 (hL_bd hL)).symm⟩

  have hp0_Icc : (pFund u).1 ∈ Set.Icc (-(1 / 8 : ℝ)) (1 / 8) :=
    ⟨(hpFundBounds u).1, (hpFundBounds u).2.1⟩

  have hp0_int : isInt = true → |(pFund u).1| < 1 / 8 := by
    intro hInt
    obtain ⟨hnotm, hnotp⟩ := decide_eq_true_iff.mp hInt
    have hne_m : (pFund u).1 ≠ -(1 / 8 : ℝ) := fun h => hnotm ((hpFund_m u).mp h)
    have hne_p : (pFund u).1 ≠ (1 / 8 : ℝ) := fun h => hnotp ((hpFund_p u).mp h)
    exact abs_lt.mpr ⟨lt_of_le_of_ne (hpFundBounds u).1 hne_m.symm,
      lt_of_le_of_ne (hpFundBounds u).2.1 hne_p⟩

  have hSlantFull : ∀ i : Fin us.length,
      let v := us[i.val]'i.isLt
      let B := Q_u[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm)
      B.1 ∈ Set.Icc (-(1 / 8 : ℝ)) (1 / 8) ∧ |B.2 - (pFund u).2| < 1 / 3 ∧
      ∃ δ_B : ℝ, |δ_B| < 1 / 64 ∧
        ((((pFund u).1 + B.1) / 2, mBotZ u v b) : ℝ × ℝ) =
          (1 / 2 - δ_B) • pFund u + (1 / 2 + δ_B) • B := by
    intro i v B
    have hB_eq : B = cut2eAddZ1 (pFund v) (shOf u i) := by
      simp only [B, Q_u, List.getElem_ofFn, v]
    have hB1 : B.1 ∈ Set.Icc (-(1 / 8 : ℝ)) (1 / 8) := by
      rw [hB_eq]; exact ⟨(hpFundBounds v).1, (hpFundBounds v).2.1⟩
    have hB2 : |B.2 - (pFund u).2| < 1 / 3 := by
      have hsb := (hShiftBounds u i).2.1
      simpa only [hB_eq, v, Prod.snd_sub] using hsb
    refine ⟨hB1, hB2, ?_⟩
    by_cases hbd : (u, v) ∈ bdryDir ∨ (v, u) ∈ bdryDir
    · have hB1_eq : B.1 = (pFund u).1 := by
        rw [hB_eq]; exact (hBdryDirX0 hbd).symm
      have hB_ne : B ≠ pFund u := hQ_ne_p0 B (List.getElem_mem _)
      have hd2_ne : B.2 - (pFund u).2 ≠ 0 := by
        intro hd0
        apply hB_ne
        exact Prod.ext hB1_eq (sub_eq_zero.mp hd0)
      have hd2_pos : 0 < |B.2 - (pFund u).2| := abs_pos.mpr hd2_ne
      have hm_lt : |mBotZ u v b - ((pFund u).2 + B.2) / 2| < (1 / 64) * |B.2 - (pFund u).2| := by
        have hm0 := ((hmBotSlant u i b).1 hbd).1
        rwa [← hB_eq] at hm0
      let δ_B : ℝ := (mBotZ u v b - ((pFund u).2 + B.2) / 2) / (B.2 - (pFund u).2)
      refine ⟨δ_B, ?_, ?_⟩
      · dsimp only [δ_B]
        rw [abs_div, div_lt_iff₀ hd2_pos]
        exact hm_lt
      · ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hB1_eq]
          ring
        · dsimp only [δ_B]
          simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
          field_simp [hd2_ne]
          ring
    · refine ⟨0, by norm_num, ?_⟩
      have hm_eq : mBotZ u v b = ((pFund u).2 + B.2) / 2 := by
        have hm0 := (hmBotSlant u i b).2 ⟨fun h1 => hbd (Or.inl h1), fun h2 => hbd (Or.inr h2)⟩
        rwa [← hB_eq] at hm0
      rw [hm_eq]
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

  have hValidSec : ∀ {i : Fin us.length},
      (isInt = true ∨ i.val + 1 < us.length) →
      ((u ∉ cyc₂_m ∧ u ∉ cyc₂_p) ∨ i.val + 1 < (usOf u).length) := by
    intro i hi
    rcases hi with hInt | hlt
    · exact Or.inl (decide_eq_true_iff.mp hInt)
    · exact Or.inr hlt

  have hSecDet : ∀ i : Fin us.length, (isInt = true ∨ i.val + 1 < us.length) →
      let B := Q_u[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm)
      let C := Q_u[(i.val + 1) % us.length]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen.symm)
      0 < det2D (B - pFund u) (C - pFund u) := by
    intro i hi B C
    have hd := (hSecDetLift u i (hValidSec hi)).1
    simpa only [B, C, Q_u, List.getElem_ofFn, us] using hd

  have hSecTriMem : ∀ i : Fin us.length, (isInt = true ∨ i.val + 1 < us.length) →
      ∃ τ ∈ tris₂,
        (u, us[i.val]'i.isLt, us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ∈
          [(τ.1, τ.2.1, τ.2.2), (τ.2.1, τ.2.2, τ.1), (τ.2.2, τ.1, τ.2.1)] := by
    intro i hi
    obtain ⟨τ, hτ, _, hmem, _⟩ := (hSecDetLift u i (hValidSec hi)).2
    exact ⟨τ, hτ, hmem⟩

  have hPrimInter : ∀ i₁ i₂ : Fin us.length,
      (isInt = true ∨ i₁.val + 1 < us.length) →
      (isInt = true ∨ i₂.val + 1 < us.length) →
      let B₁ := Q_u[i₁.val]'(Nat.lt_of_lt_of_eq i₁.isLt hlen.symm)
      let C₁ := Q_u[(i₁.val + 1) % us.length]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i₁.isLt)) hlen.symm)
      let B₂ := Q_u[i₂.val]'(Nat.lt_of_lt_of_eq i₂.isLt hlen.symm)
      let C₂ := Q_u[(i₂.val + 1) % us.length]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i₂.isLt)) hlen.symm)
      triHull2D (pFund u, B₁, C₁) ∩ triHull2D (pFund u, B₂, C₂) =
        convexHull ℝ (({pFund u, B₁, C₁} : Set (ℝ × ℝ)) ∩ {pFund u, B₂, C₂}) := by
    intro i₁ i₂ hi₁ hi₂ B₁ C₁ B₂ C₂
    obtain ⟨τ₁, hτ₁, k₁, _, hV₁⟩ := (hSecDetLift u i₁ (hValidSec hi₁)).2
    obtain ⟨τ₂, hτ₂, k₂, _, hV₂⟩ := (hSecDetLift u i₂ (hValidSec hi₂)).2
    have hV₁' : tri2Verts (cut2eLiftTri2D pFund sh₁ sh₂ τ₁ k₁) = {pFund u, B₁, C₁} := by
      simpa only [B₁, C₁, Q_u, List.getElem_ofFn, us] using hV₁
    have hV₂' : tri2Verts (cut2eLiftTri2D pFund sh₁ sh₂ τ₂ k₂) = {pFund u, B₂, C₂} := by
      simpa only [B₂, C₂, Q_u, List.getElem_ofFn, us] using hV₂
    have hH₁ : triHull2D (pFund u, B₁, C₁) = triHull2D (cut2eLiftTri2D pFund sh₁ sh₂ τ₁ k₁) := by
      change convexHull ℝ ({pFund u, B₁, C₁} : Set (ℝ × ℝ)) =
        convexHull ℝ (tri2Verts (cut2eLiftTri2D pFund sh₁ sh₂ τ₁ k₁))
      rw [hV₁']
    have hH₂ : triHull2D (pFund u, B₂, C₂) = triHull2D (cut2eLiftTri2D pFund sh₁ sh₂ τ₂ k₂) := by
      change convexHull ℝ ({pFund u, B₂, C₂} : Set (ℝ × ℝ)) =
        convexHull ℝ (tri2Verts (cut2eLiftTri2D pFund sh₁ sh₂ τ₂ k₂))
      rw [hV₂']
    rw [hH₁, hH₂, (hLiftInter τ₁ hτ₁ k₁ τ₂ hτ₂ k₂).2, hV₁', hV₂']

  have hChainLens :
      (isInt = true → ∀ v ∈ us,
        1 ≤ (wChainInt u v b).length ∧ (wChainInt u v b).length + 1 = (tChainInt u v b).length) ∧
      (isInt = false →
        (∀ i : Fin us.length, i.val ≠ 0 → i.val ≠ us.length - 1 →
          1 ≤ (wChainInt u (us[i.val]'i.isLt) b).length ∧
          (wChainInt u (us[i.val]'i.isLt) b).length + 1 = (tChainInt u (us[i.val]'i.isLt) b).length) ∧
        (∀ h0 : 0 < us.length,
          1 ≤ (wChainBdry u (us[0]'h0) b).length ∧
          (wChainBdry u (us[0]'h0) b).length = (tChainBdry u (us[0]'h0) b).length) ∧
        (∀ hL : us.length - 1 < us.length,
          1 ≤ (wChainBdry u (us[us.length - 1]'hL) b).length ∧
          (wChainBdry u (us[us.length - 1]'hL) b).length = (tChainBdry u (us[us.length - 1]'hL) b).length)) := by
    refine ⟨?_, ?_⟩
    · intro hInt v hv
      have hc := hChains.1 (decide_eq_true_iff.mp hInt) v hv
      have ht2 : 2 ≤ (tChainInt u v b).length := hc.2.2.2.1
      have hlen_tw : (wChainInt u v b).length + 1 = (tChainInt u v b).length := hc.2.2.2.2.1
      exact ⟨by omega, hlen_tw⟩
    · intro hFalse
      have hnot_int : ¬ (u ∉ cyc₂_m ∧ u ∉ cyc₂_p) := decide_eq_false_iff_not.mp hFalse
      have hub : u ∈ cyc₂_m ∨ u ∈ cyc₂_p := by
        by_cases hm : u ∈ cyc₂_m
        · exact Or.inl hm
        · exact Or.inr (Classical.not_not.mp (fun hp => hnot_int ⟨hm, hp⟩))
      obtain ⟨hIntMid, hBdry0, hBdryL, _⟩ := hChains.2 hub
      refine ⟨?_, ?_, ?_⟩
      · intro i hi0 hiL
        have hc := hIntMid i hi0 hiL
        have ht2 : 2 ≤ (tChainInt u (us[i.val]'i.isLt) b).length := hc.2.2.2.1
        have hlen_tw : (wChainInt u (us[i.val]'i.isLt) b).length + 1 =
            (tChainInt u (us[i.val]'i.isLt) b).length := hc.2.2.2.2.1
        exact ⟨by omega, hlen_tw⟩
      · intro h0
        have hc := hBdry0 h0
        have ht1 : 1 ≤ (tChainBdry u (us[0]'h0) b).length := hc.1
        have hlen_tw : (wChainBdry u (us[0]'h0) b).length = (tChainBdry u (us[0]'h0) b).length := hc.2.1
        exact ⟨by omega, hlen_tw⟩
      · intro hL
        have hc := hBdryL hL
        have ht1 : 1 ≤ (tChainBdry u (us[us.length - 1]'hL) b).length := hc.1
        have hlen_tw : (wChainBdry u (us[us.length - 1]'hL) b).length =
            (tChainBdry u (us[us.length - 1]'hL) b).length := hc.2.1
        exact ⟨by omega, hlen_tw⟩

  obtain ⟨hC1, hC2_raw, hC3, hTetCramer_full⟩ :=
    cut2cw_cone_tets_cover_bounds_and_disj h' c₁ δ C'₂ (vMap u) (pFund u) vMap us Q_u
      (fun v => mBotZ u v b)
      (fun v => tChainInt u v b) (fun v => wChainInt u v b)
      (fun v => tChainBdry u v b) (fun v => wChainBdry u v b)
      isInt lidTris2D
      hus3 hlen hQ_ne_p0 hQ_nodup hp0_Icc hp0_int hSlantFull hSecDet hPrimInter
      hChainLens hLidDet hLidDisj hLidCover

  have hC2 : ∀ T ∈ cupTets, 0 < tetDet T ∧ ∀ x ∈ polyCellSet (tetCell T),
      x 0 ∈ Set.Icc (-(1 / 8 : ℝ)) (1 / 8) ∧ x 1 ∈ Set.Icc (0 : ℝ) 1 ∧
      |x 2 - (pFund u).2| < 2 / 9 ∧ (u ∉ cyc₂_m ∧ u ∉ cyc₂_p → |x 0| < 1 / 8) := by
    intro T hT
    obtain ⟨hDet, hBounds⟩ := hC2_raw T hT
    refine ⟨hDet, fun x hx => ?_⟩
    obtain ⟨hx0, hx1, hx2, hx_int⟩ := hBounds x hx
    exact ⟨hx0, hx1, hx2, fun hu_int => hx_int (decide_eq_true_iff.mpr hu_int)⟩

  obtain ⟨hCornerEq, hRimSegs, hPiece4Eval⟩ :=
    cut2cw_lid_rim_segs_and_bdry_arc_eval K' h' c₁ δ N₂ tris₂ cyc₂_m cyc₂_p pFund vMap
      usOf shOf mBotZ pVertZ tChainInt wChainInt tChainBdry wChainBdry bChainOf
      u b cyc_lid Φ_star
      hMan hvInj hTriDistinct hTwoSided hus3 hus_nd hu_not_mem hBdryEndsX0 hSecTriMem
      hChains hCyc_int hCyc_bdry hLenP hPhiRim

  obtain ⟨hC4, hC6_and_bary, hWallEq, hTauEq, hC9, hC10⟩ :=
    cut2cw_cup_seam_gluing_and_eval K' h' c₁ δ N₂ (pFund u) vMap us Q_u
      (fun v => mBotZ u v b)
      (fun v => tChainInt u v b) (fun v => wChainInt u v b)
      (fun v => tChainBdry u v b) (fun v => wChainBdry u v b)
      u b isInt lidTris2D Φ_star
      hDeltaPos hThreeDelta hvInj hus3 hus_nd hu_not_mem hlen hQ_ne_p0 hQ_nodup
      (fun i => (hSlantFull i).2.2) hSecDet hPrimInter hLidCover hLidTri hC1
      (fun T hT => ⟨(hC2_raw T hT).1, hTetCramer_full T hT⟩)
      hCornerEq hRimSegs

  have hBdryChainsOnly : (u ∈ cyc₂_m ∨ u ∈ cyc₂_p) →
      (∀ h0 : 0 < us.length,
        IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u (us[0]'h0) b
          (tChainBdry u (us[0]'h0) b) (wChainBdry u (us[0]'h0) b)) ∧
      (∀ hL : us.length - 1 < us.length,
        IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u (us[us.length - 1]'hL) b
          (tChainBdry u (us[us.length - 1]'hL) b) (wChainBdry u (us[us.length - 1]'hL) b)) ∧
      (∀ h0 : 0 < us.length, ∀ hL : us.length - 1 < us.length,
        IsCut2CBdryArcChain K' h' c₁ vMap u (us[0]'h0) (us[us.length - 1]'hL) b (bChainOf u b)) :=
    fun hub => (hChains.2 hub).2

  have hC11 :=
    cut2cw_bdry_seam_circle_eval K' T_K'_m T_K'_p h' ψ' y₂' c₁ δ s₂ N₂ tris₂ cyc₂_m cyc₂_p
      pFund sh₁ sh₂ vMap usOf shOf mBotZ pVertZ qCtrOf
      tChainInt wChainInt tChainBdry wChainBdry bChainOf u b lidTris2D Φ_star
      hStrip hStarSys hBdryChainsOnly hLidCover hTetCramer_full hWallEq hPiece4Eval

  exact ⟨hC1, hC2, hC3, hC4, hC6_and_bary, hWallEq, hTauEq, hC9, hC10, hC11⟩

