import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part05

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem fc1c_half_cup_surj_and_flag_trichotomy {n_amb : ℕ} (K' : ZHCombMan3)
    (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin n_amb → ℝ))
    (σ'_side : Fin K'.n → ℤ)
    (N₂ : ℕ) (tris₂ : List (CombTri N₂))
    (vMap : Fin N₂ → Fin K'.n)
    (pFund : Fin N₂ → ℝ × ℝ) (sh₁ sh₂ : CombTri N₂ → ℤ × ℤ)
    (usOf : Fin N₂ → List (Fin N₂))
    (shOf : (u : Fin N₂) → Fin (usOf u).length → ℤ × ℤ)
    (u : Fin N₂) (b : Bool)
    (tChainOf : Fin N₂ → List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n))
    (wChainOf : Fin N₂ → List (Fin K'.n))
    (Ψ_lid : ℝ × ℝ → (Fin K'.n → ℝ)) :
    let Q_u := List.ofFn (fun i : Fin (usOf u).length =>
      fc1tAddZ2 (pFund ((usOf u)[i.val]'i.isLt)) (shOf u i))
    let D_u := fc1cDualStarSet (pFund u) Q_u
    let Cyl_u : Set R3 := {x : R3 | x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ (x 1, x 2) ∈ D_u}
    let Ψ_cup := fc1cwCupMap (vMap u) (pFund u) vMap (usOf u) Q_u tChainOf wChainOf Ψ_lid
    let C'₁ : Finset (Fin K'.n) := Finset.univ.image vMap
    let sgn : ℤ := if b then 1 else -1
    IsFC1TTwoSidedTorusInMan3 K' ι_K' σ'_side N₂ tris₂ vMap →
    IsFC1CPeriodicDualStarSys tris₂ pFund sh₁ sh₂ usOf shOf →
    (∀ v ∈ usOf u, IsFC1CEdgeLinkChain K' σ'_side N₂ tris₂ vMap u v b (tChainOf v) (wChainOf v)) →
    Ψ_lid '' D_u = fc1cLocalLidSet K' σ'_side vMap u b →
    (∀ q ∈ D_u,
      ∃ (w₀ : Fin K'.n) (s₂ : Finset (Fin K'.n))
        (t_tet : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) (c₁ c₂ c₃ : ℝ),
        t_tet ∈ K'.tets ∧
        w₀ ∉ C'₁ ∧
        (∀ w ∈ zhTetFinset t_tet \ C'₁, σ'_side w = sgn) ∧
        ({vMap u} : Finset (Fin K'.n)) ⊂ {vMap u, w₀} ∧
        {vMap u, w₀} ⊂ s₂ ∧
        s₂ ⊂ zhTetFinset t_tet ∧
        0 ≤ c₁ ∧ 0 ≤ c₂ ∧ 0 ≤ c₃ ∧ c₁ + c₂ + c₃ = 1 ∧
        Ψ_lid q =
          c₁ • simpBarycenter K'.n {vMap u, w₀} +
          c₂ • simpBarycenter K'.n s₂ +
          c₃ • simpBarycenter K'.n (zhTetFinset t_tet)) →
    (∀ pts : List (Fin K'.n → ℝ), 2 ≤ pts.length →
      (∀ (k : ℕ) (hk : k < pts.length - 1) (α : ℝ), α ∈ Set.Icc (0 : ℝ) 1 →
        fc1cInterpChain pts (((k : ℝ) + α) / ((pts.length - 1 : ℕ) : ℝ)) =
          (1 - α) • (pts[k]'(by omega)) + α • (pts[k + 1]'(by omega))) ∧
      (∀ u_ch ∈ Set.Icc (0 : ℝ) 1,
        ∃ (k : ℕ) (hk : k < pts.length - 1) (α : ℝ),
          α ∈ Set.Icc (0 : ℝ) 1 ∧
          ((pts.length - 1 : ℕ) : ℝ) * u_ch = (k : ℝ) + α ∧
          fc1cInterpChain pts u_ch =
            (1 - α) • (pts[k]'(by omega)) + α • (pts[k + 1]'(by omega)))) →
    (∀ (v_u v_v : Fin K'.n) (tC : List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n))
      (wC : List (Fin K'.n)), wC.length + 1 = tC.length →
      let R := fc1cEdgeRimSimps v_u v_v tC wC
      R.length = 2 * wC.length + 1 ∧
      (∀ r : ℕ, ∀ hr : r < tC.length, ∀ h2r : 2 * r < R.length,
        R[2 * r]'h2r = zhTetFinset (tC[r]'hr)) ∧
      (∀ r : ℕ, ∀ hr : r < wC.length, ∀ h2r1 : 2 * r + 1 < R.length,
        R[2 * r + 1]'h2r1 = ({v_u, v_v, wC[r]'hr} : Finset (Fin K'.n)))) →
    (∀ i : Fin (usOf u).length, ∀ hiQ : i.val < Q_u.length,
      ∀ hjQ : (i.val + 1) % (usOf u).length < Q_u.length,
      ∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
        let q := α₀ • pFund u + α₁ • (Q_u[i.val]'hiQ) + α₂ • (Q_u[(i.val + 1) % (usOf u).length]'hjQ)
        q ∈ D_u →
        Ψ_cup (fc1cMkSlabPt 0 q) =
          α₀ • simpBarycenter K'.n {vMap u} +
          α₁ • simpBarycenter K'.n {vMap ((usOf u)[i.val]'i.isLt)} +
          α₂ • simpBarycenter K'.n
            {vMap ((usOf u)[(i.val + 1) % (usOf u).length]'
              (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))}) →
    (∀ i : Fin (usOf u).length,
      let prev := (i.val + (usOf u).length - 1) % (usOf u).length
      let next := (i.val + 1) % (usOf u).length
      let v := (usOf u)[i.val]'i.isLt
      let y_R := (usOf u)[prev]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
      let y_L := (usOf u)[next]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
      let A := Q_u[prev]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) List.length_ofFn.symm)
      let B := Q_u[i.val]'(Nat.lt_of_lt_of_eq i.isLt List.length_ofFn.symm)
      let C := Q_u[next]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) List.length_ofFn.symm)
      let c_R := (1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B
      let m_B := (1 / 2 : ℝ) • pFund u + (1 / 2 : ℝ) • B
      let c_L := (1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
      let fullRim := fc1cEdgeRimSimps (vMap u) (vMap v) (tChainOf v) (wChainOf v)
      let m_cnt := (wChainOf v).length
      let rim_R := (fullRim.take (m_cnt + 1)).reverse
      let rim_L := fullRim.drop m_cnt
      ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        Ψ_cup (fc1cMkSlabPt τ ((1 - s) • m_B + s • c_R)) =
          fc1cEvalWallHalf {vMap u, vMap v} {vMap u, vMap v, vMap y_R} rim_R τ s ∧
        Ψ_cup (fc1cMkSlabPt τ ((1 - s) • m_B + s • c_L)) =
          fc1cEvalWallHalf {vMap u, vMap v} {vMap u, vMap v, vMap y_L} rim_L τ s) →
    Ψ_cup '' Cyl_u = fc1cLocalHalfCupSet K' σ'_side vMap u b :=
by
  intro Q_u D_u Cyl_u Ψ_cup C'₁ sgn
    hTwoSided hStarSys hEdgeChains hLidImg hLidFlags hInterpSeg hFullRimGet _hCupCore hCupWalls
  classical

  
  
  
  have hConv3Iff : ∀ {E : Type} [AddCommGroup E] [Module ℝ E] (P₀ P₁ P₂ z : E),
      z ∈ convexHull ℝ ({P₀, P₁, P₂} : Set E) ↔
        ∃ c₁ c₂ c₃ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ 0 ≤ c₃ ∧ c₁ + c₂ + c₃ = 1 ∧
          z = c₁ • P₀ + c₂ • P₁ + c₃ • P₂ := by
    intro E _ _ P₀ P₁ P₂ z
    constructor
    · intro hz
      let M : Set E := {w | ∃ c₁ c₂ c₃ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ 0 ≤ c₃ ∧ c₁ + c₂ + c₃ = 1 ∧
        w = c₁ • P₀ + c₂ • P₁ + c₃ • P₂}
      have hSub : ({P₀, P₁, P₂} : Set E) ⊆ M := by
        intro w hw
        rcases hw with rfl | rfl | rfl
        · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by norm_num, by simp⟩
      have hConv : Convex ℝ M := by
        rintro x ⟨c₁, c₂, c₃, hc₁, hc₂, hc₃, hcs, rfl⟩
          y ⟨d₁, d₂, d₃, hd₁, hd₂, hd₃, hds, rfl⟩ a_w b_w ha hb hab
        refine ⟨a_w * c₁ + b_w * d₁, a_w * c₂ + b_w * d₂, a_w * c₃ + b_w * d₃,
          add_nonneg (mul_nonneg ha hc₁) (mul_nonneg hb hd₁),
          add_nonneg (mul_nonneg ha hc₂) (mul_nonneg hb hd₂),
          add_nonneg (mul_nonneg ha hc₃) (mul_nonneg hb hd₃), by nlinarith, ?_⟩
        simp only [smul_add, add_smul, mul_smul]
        abel
      exact convexHull_min hSub hConv hz
    · rintro ⟨c₁, c₂, c₃, hc₁, hc₂, hc₃, hcs, rfl⟩
      let S : Set E := {P₀, P₁, P₂}
      have hP₀ : P₀ ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
      have hP₁ : P₁ ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
      have hP₂ : P₂ ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
      have hC : Convex ℝ (convexHull ℝ S) := convex_convexHull ℝ S
      rcases eq_or_lt_of_le (add_nonneg hc₂ hc₃) with h0 | hs_pos
      · have hc₂0 : c₂ = 0 := by linarith
        have hc₃0 : c₃ = 0 := by linarith
        have hc₁1 : c₁ = 1 := by linarith
        simpa [hc₁1, hc₂0, hc₃0] using hP₀
      · let s_w : ℝ := c₂ + c₃
        have hs_ne : s_w ≠ 0 := ne_of_gt hs_pos
        have hw : (c₂ / s_w) • P₁ + (c₃ / s_w) • P₂ ∈ convexHull ℝ S :=
          hC hP₁ hP₂ (div_nonneg hc₂ hs_pos.le) (div_nonneg hc₃ hs_pos.le)
            (by dsimp [s_w]; rw [← add_div, div_self hs_ne])
        have hz' : c₁ • P₀ + s_w • ((c₂ / s_w) • P₁ + (c₃ / s_w) • P₂) ∈ convexHull ℝ S :=
          hC hP₀ hw hc₁ hs_pos.le (by dsimp [s_w]; linarith)
        have heq : c₁ • P₀ + s_w • ((c₂ / s_w) • P₁ + (c₃ / s_w) • P₂) =
            c₁ • P₀ + c₂ • P₁ + c₃ • P₂ := by
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hs_ne, mul_div_cancel₀ _ hs_ne,
              ← add_assoc]
        rwa [heq] at hz'

  have hConv4Iff : ∀ {E : Type} [AddCommGroup E] [Module ℝ E] (P₀ P₁ P₂ P₃ z : E),
      z ∈ convexHull ℝ ({P₀, P₁, P₂, P₃} : Set E) ↔
        ∃ b₀ b₁ b₂ b₃ : ℝ, 0 ≤ b₀ ∧ 0 ≤ b₁ ∧ 0 ≤ b₂ ∧ 0 ≤ b₃ ∧ b₀ + b₁ + b₂ + b₃ = 1 ∧
          z = b₀ • P₀ + b₁ • P₁ + b₂ • P₂ + b₃ • P₃ := by
    intro E _ _ P₀ P₁ P₂ P₃ z
    constructor
    · intro hz
      let M₄ : Set E := {w | ∃ b₀ b₁ b₂ b₃ : ℝ, 0 ≤ b₀ ∧ 0 ≤ b₁ ∧ 0 ≤ b₂ ∧ 0 ≤ b₃ ∧
        b₀ + b₁ + b₂ + b₃ = 1 ∧ w = b₀ • P₀ + b₁ • P₁ + b₂ • P₂ + b₃ • P₃}
      have hSub : ({P₀, P₁, P₂, P₃} : Set E) ⊆ M₄ := by
        intro w hw
        rcases hw with rfl | rfl | rfl | rfl
        · exact ⟨1, 0, 0, 0, zero_le_one, le_rfl, le_rfl, le_rfl, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, 0, le_rfl, zero_le_one, le_rfl, le_rfl, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, 0, le_rfl, le_rfl, zero_le_one, le_rfl, by norm_num, by simp⟩
        · exact ⟨0, 0, 0, 1, le_rfl, le_rfl, le_rfl, zero_le_one, by norm_num, by simp⟩
      have hConv : Convex ℝ M₄ := by
        rintro x ⟨b₀, b₁, b₂, b₃, hb₀, hb₁, hb₂, hb₃, hbs, rfl⟩
          y ⟨d₀, d₁, d₂, d₃, hd₀, hd₁, hd₂, hd₃, hds, rfl⟩ a_w c_w ha hc hac
        refine ⟨a_w * b₀ + c_w * d₀, a_w * b₁ + c_w * d₁, a_w * b₂ + c_w * d₂, a_w * b₃ + c_w * d₃,
          add_nonneg (mul_nonneg ha hb₀) (mul_nonneg hc hd₀),
          add_nonneg (mul_nonneg ha hb₁) (mul_nonneg hc hd₁),
          add_nonneg (mul_nonneg ha hb₂) (mul_nonneg hc hd₂),
          add_nonneg (mul_nonneg ha hb₃) (mul_nonneg hc hd₃), by nlinarith, ?_⟩
        simp only [smul_add, add_smul, mul_smul]
        abel
      exact convexHull_min hSub hConv hz
    · rintro ⟨b₀, b₁, b₂, b₃, hb₀, hb₁, hb₂, hb₃, hbs, rfl⟩
      let S₄ : Set E := {P₀, P₁, P₂, P₃}
      have hP₀ : P₀ ∈ convexHull ℝ S₄ := subset_convexHull ℝ S₄ (by simp [S₄])
      have hnn : 0 ≤ b₁ + b₂ + b₃ := add_nonneg (add_nonneg hb₁ hb₂) hb₃
      rcases eq_or_lt_of_le hnn with h0 | hs_pos
      · have hb₁0 : b₁ = 0 := by linarith
        have hb₂0 : b₂ = 0 := by linarith
        have hb₃0 : b₃ = 0 := by linarith
        have hb₀1 : b₀ = 1 := by linarith
        simpa [hb₀1, hb₁0, hb₂0, hb₃0] using hP₀
      · let s_w : ℝ := b₁ + b₂ + b₃
        have hs_ne : s_w ≠ 0 := ne_of_gt hs_pos
        let w : E := (b₁ / s_w) • P₁ + (b₂ / s_w) • P₂ + (b₃ / s_w) • P₃
        have hw3 : w ∈ convexHull ℝ ({P₁, P₂, P₃} : Set E) := by
          refine (hConv3Iff P₁ P₂ P₃ w).mpr ⟨b₁ / s_w, b₂ / s_w, b₃ / s_w,
            div_nonneg hb₁ hs_pos.le, div_nonneg hb₂ hs_pos.le, div_nonneg hb₃ hs_pos.le, ?_, rfl⟩
          dsimp [s_w]
          rw [← add_div, ← add_div, div_self hs_ne]
        have hw4 : w ∈ convexHull ℝ S₄ := by
          refine convexHull_mono ?_ hw3
          intro x hx
          simp only [S₄, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
          rcases hx with rfl | rfl | rfl <;> simp
        have hz' : b₀ • P₀ + s_w • w ∈ convexHull ℝ S₄ :=
          (convex_convexHull ℝ S₄) hP₀ hw4 hb₀ hs_pos.le (by dsimp [s_w]; linarith)
        have heq : b₀ • P₀ + s_w • w = b₀ • P₀ + b₁ • P₁ + b₂ • P₂ + b₃ • P₃ := by
          dsimp [w]
          rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul,
              mul_div_cancel₀ _ hs_ne, mul_div_cancel₀ _ hs_ne, mul_div_cancel₀ _ hs_ne]
          abel
        rwa [heq] at hz'

  have hGetLastD : ∀ {α : Type} (L : List α) (d : α) (hpos : 0 < L.length),
      L.getLastD d = L[L.length - 1]'(by omega) := by
    intro α L d hpos
    have hne : L ≠ [] := List.ne_nil_of_length_pos hpos
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne, Option.getD_some,
        List.getLast_eq_getElem]

  have hSlab0 : ∀ (t : ℝ) (q : ℝ × ℝ), (fc1cMkSlabPt t q) 0 = t := by
    intro t q; simp [fc1cMkSlabPt, BraidClosure.mkR3]
  have hSlabYZ : ∀ (t : ℝ) (q : ℝ × ℝ),
      ((fc1cMkSlabPt t q) 1, (fc1cMkSlabPt t q) 2) = q := by
    intro t q; ext <;> simp [fc1cMkSlabPt, BraidClosure.mkR3]
  have hSlabEta : ∀ x : R3, fc1cMkSlabPt (x 0) (x 1, x 2) = x := by
    intro x; ext j; fin_cases j <;> simp [fc1cMkSlabPt, BraidClosure.mkR3]

  have hCupBranches : ∀ (t : ℝ) (q : ℝ × ℝ),
      let r := fc1cDualGauge (pFund u) Q_u q
      let b_u := simpBarycenter K'.n {vMap u}
      (max t r ≤ 0 → Ψ_cup (fc1cMkSlabPt t q) = b_u) ∧
      (¬ (max t r ≤ 0) → r ≤ t →
        Ψ_cup (fc1cMkSlabPt t q) = (1 - t) • b_u + t • Ψ_lid (pFund u + t⁻¹ • (q - pFund u))) ∧
      (¬ (max t r ≤ 0) → ¬ (r ≤ t) →
        Ψ_cup (fc1cMkSlabPt t q) = (1 - r) • b_u +
          r • fc1cwWallEval (vMap u) (pFund u) vMap (usOf u) Q_u tChainOf wChainOf
            (t / r) (pFund u + r⁻¹ • (q - pFund u))) := by
    intro t q
    dsimp only [Ψ_cup]
    unfold fc1cwCupMap
    dsimp only
    rw [hSlab0, hSlabYZ]
    refine ⟨?_, ?_, ?_⟩
    · intro h0; simp only [h0, ↓reduceIte]
    · intro hnot0 hle; simp only [hnot0, hle, ↓reduceIte]
    · intro hnot0 hnotle; simp only [hnot0, hnotle, ↓reduceIte]

  have hWallHalfBranches : ∀ (e_edge f_tri : Finset (Fin K'.n))
      (rimHalf : List (Finset (Fin K'.n))) (τ s : ℝ),
      let b_e := simpBarycenter K'.n e_edge
      let b_f := simpBarycenter K'.n f_tri
      let b_last := simpBarycenter K'.n (rimHalf.getLastD f_tri)
      let rimVecs := rimHalf.map (simpBarycenter K'.n)
      (max τ s ≤ 0 → fc1cEvalWallHalf e_edge f_tri rimHalf τ s = b_e) ∧
      (¬ (max τ s ≤ 0) → s ≤ τ →
        fc1cEvalWallHalf e_edge f_tri rimHalf τ s =
          (1 - τ) • b_e + τ • fc1cInterpChain rimVecs (s / τ)) ∧
      (¬ (max τ s ≤ 0) → ¬ (s ≤ τ) →
        fc1cEvalWallHalf e_edge f_tri rimHalf τ s =
          (1 - s) • b_e + (s - τ) • b_f + τ • b_last) := by
    intro e_edge f_tri rimHalf τ s
    unfold fc1cEvalWallHalf
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · intro h0; simp only [h0, ↓reduceIte]
    · intro hnot0 hle; simp only [hnot0, hle, ↓reduceIte]
    · intro hnot0 hnotle; simp only [hnot0, hnotle, ↓reduceIte]

  
  rcases hStarSys.2.1 u with ⟨hus3, hus_nd, hu_not, hQ_len, hLinkPerm, hFanLift,
    _hSym, _hSecDet, _hSecDisj, _hGaugeCont, hSecGauge, hStarIff, _hRimBds⟩
  change Q_u.length = (usOf u).length at hQ_len
  change ∀ S ∈ fc1cDualSectors (pFund u) Q_u, ∀ α₀ α₁ α₂ : ℝ,
    0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
    fc1cDualGauge (pFund u) Q_u (α₀ • pFund u + α₁ • S.2.1 + α₂ • S.2.2) = α₁ + α₂ at hSecGauge
  change ∀ q : ℝ × ℝ, q ∈ D_u ↔
    (0 ≤ fc1cDualGauge (pFund u) Q_u q ∧ fc1cDualGauge (pFund u) Q_u q ≤ 1) at hStarIff

  have hPrimalTris : ∀ i : Fin (usOf u).length, ∃ τ ∈ tris₂,
      (u, (usOf u)[i.val]'i.isLt,
        (usOf u)[(i.val + 1) % (usOf u).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ∈
        [(τ.1, τ.2.1, τ.2.2), (τ.2.1, τ.2.2, τ.1), (τ.2.2, τ.1, τ.2.1)] := by
    intro i
    have hiQ : i.val < Q_u.length := Nat.lt_of_lt_of_eq i.isLt hQ_len.symm
    have hjQ : (i.val + 1) % (usOf u).length < Q_u.length :=
      Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hQ_len.symm
    obtain ⟨τ, hτ, _m, hcyc, _⟩ := (hFanLift i hiQ hjQ).2.2.2
    exact ⟨τ, hτ, hcyc⟩
  clear hStarSys hFanLift _hSym _hSecDet _hSecDisj _hGaugeCont _hRimBds _hCupCore

  
  
  
  have hPrevNext : ∀ idx < (usOf u).length,
      ((idx + 1) % (usOf u).length + (usOf u).length - 1) % (usOf u).length = idx := by
    intro idx hidx
    by_cases h1 : idx + 1 < (usOf u).length
    · have hm1 : (idx + 1) % (usOf u).length = idx + 1 := Nat.mod_eq_of_lt h1
      rw [hm1, show idx + 1 + (usOf u).length - 1 = idx + (usOf u).length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hidx]
    · rw [show idx + 1 = (usOf u).length by omega, Nat.mod_self, Nat.zero_add,
          Nat.mod_eq_of_lt (by omega)]
      omega

  have hNextPrev : ∀ idx < (usOf u).length,
      ((idx + (usOf u).length - 1) % (usOf u).length + 1) % (usOf u).length = idx := by
    intro idx hidx
    by_cases h0 : idx = 0
    · subst h0
      have hm1 : ((usOf u).length - 1) % (usOf u).length = (usOf u).length - 1 :=
        Nat.mod_eq_of_lt (by omega)
      rw [Nat.zero_add, hm1, show (usOf u).length - 1 + 1 = (usOf u).length by omega,
          Nat.mod_self]
    · have hm1 : (idx - 1) % (usOf u).length = idx - 1 := Nat.mod_eq_of_lt (by omega)
      rw [show idx + (usOf u).length - 1 = (idx - 1) + (usOf u).length by omega,
          Nat.add_mod_right, hm1, show idx - 1 + 1 = idx by omega,
          Nat.mod_eq_of_lt hidx]

  have hMemDuIff : ∀ q : ℝ × ℝ,
      q ∈ D_u ↔ ∃ S ∈ fc1cDualSectors (pFund u) Q_u, q ∈ triHull2D S := by
    intro q
    simp only [D_u, fc1cDualStarSet, Set.mem_iUnion, exists_prop]

  have hSecFirst : ∀ S ∈ fc1cDualSectors (pFund u) Q_u, S.1 = pFund u := by
    intro S hS
    unfold fc1cDualSectors at hS
    rcases List.mem_flatMap.mp hS with ⟨iQ, _, hmem⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> rfl

  have hP0InDu : pFund u ∈ D_u ∧ fc1cDualGauge (pFund u) Q_u (pFund u) = 0 := by
    have hQpos : 0 < Q_u.length := by omega
    let i0 : Fin Q_u.length := ⟨0, hQpos⟩
    let B0 := Q_u[i0.val]'i0.isLt
    let C0 := Q_u[(i0.val + 1) % Q_u.length]'(Nat.mod_lt _ hQpos)
    let S0 : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) :=
      (pFund u, (1 / 2 : ℝ) • pFund u + (1 / 2 : ℝ) • B0,
       (1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • B0 + (1 / 3 : ℝ) • C0)
    have hS0 : S0 ∈ fc1cDualSectors (pFund u) Q_u := by
      unfold fc1cDualSectors
      refine List.mem_flatMap.mpr ⟨i0, List.mem_finRange i0, ?_⟩
      simp [S0, B0, C0]
    have hp0_hull : pFund u ∈ triHull2D S0 := by
      unfold triHull2D
      exact (hConv3Iff S0.1 S0.2.1 S0.2.2 (pFund u)).mpr
        ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by norm_num, by simp [S0]⟩
    have hp0_D : pFund u ∈ D_u := (hMemDuIff (pFund u)).mpr ⟨S0, hS0, hp0_hull⟩
    have hgauge0 : fc1cDualGauge (pFund u) Q_u (pFund u) = 0 := by
      have hg := hSecGauge S0 hS0 1 0 0 zero_le_one le_rfl le_rfl (by norm_num)
      simpa using hg
    exact ⟨hp0_D, hgauge0⟩

  have hApexInCyl : fc1cMkSlabPt 0 (pFund u) ∈ Cyl_u ∧
      Ψ_cup (fc1cMkSlabPt 0 (pFund u)) = simpBarycenter K'.n {vMap u} := by
    refine ⟨⟨⟨le_rfl, zero_le_one⟩, hP0InDu.1⟩, ?_⟩
    refine (hCupBranches 0 (pFund u)).1 ?_
    rw [hP0InDu.2, max_self]

  have hCupAtOne : ∀ q ∈ D_u, Ψ_cup (fc1cMkSlabPt 1 q) = Ψ_lid q := by
    intro q hq
    have hr_le : fc1cDualGauge (pFund u) Q_u q ≤ 1 := ((hStarIff q).mp hq).2
    have hnot0 : ¬ (max (1 : ℝ) (fc1cDualGauge (pFund u) Q_u q) ≤ 0) :=
      not_le.mpr (lt_of_lt_of_le zero_lt_one (le_max_left 1 _))
    rw [(hCupBranches 1 q).2.1 hnot0 hr_le]
    have harg : pFund u + (1 : ℝ)⁻¹ • (q - pFund u) = q := by ext <;> simp
    rw [harg]
    simp

  have hLidFwd : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ q ∈ D_u,
      fc1cDualGauge (pFund u) Q_u q ≤ t →
      pFund u + t⁻¹ • (q - pFund u) ∈ D_u ∧
      Ψ_cup (fc1cMkSlabPt t q) =
        (1 - t) • simpBarycenter K'.n {vMap u} + t • Ψ_lid (pFund u + t⁻¹ • (q - pFund u)) := by
    intro t ⟨ht0, _ht1⟩ q hq hr_le
    obtain ⟨S, hS_mem, hq_hull⟩ := (hMemDuIff q).mp hq
    have hS1 : S.1 = pFund u := hSecFirst S hS_mem
    unfold triHull2D at hq_hull
    obtain ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hαs, hq_eq⟩ :=
      (hConv3Iff S.1 S.2.1 S.2.2 q).mp hq_hull
    rw [hS1] at hq_eq
    have hr_eq : fc1cDualGauge (pFund u) Q_u q = α₁ + α₂ := by
      rw [hq_eq]
      exact hSecGauge S hS_mem α₀ α₁ α₂ hα₀ hα₁ hα₂ hαs
    have hsum_le : α₁ + α₂ ≤ t := by linarith
    have ht_ne : t ≠ 0 := ne_of_gt ht0
    let β₀ : ℝ := (t - α₁ - α₂) / t
    let β₁ : ℝ := α₁ / t
    let β₂ : ℝ := α₂ / t
    have hq_lid_hull : pFund u + t⁻¹ • (q - pFund u) ∈ triHull2D S := by
      unfold triHull2D
      refine (hConv3Iff S.1 S.2.1 S.2.2 _).mpr
        ⟨β₀, β₁, β₂, div_nonneg (by linarith) ht0.le, div_nonneg hα₁ ht0.le,
          div_nonneg hα₂ ht0.le, by dsimp [β₀, β₁, β₂]; field_simp; ring, ?_⟩
      have hα₀_eq : α₀ = 1 - α₁ - α₂ := by linarith
      rw [hS1, hq_eq, hα₀_eq]
      ext <;> simp [β₀, β₁, β₂] <;> field_simp <;> ring
    have hnot0 : ¬ (max t (fc1cDualGauge (pFund u) Q_u q) ≤ 0) :=
      not_le.mpr (lt_of_lt_of_le ht0 (le_max_left t _))
    exact ⟨(hMemDuIff _).mpr ⟨S, hS_mem, hq_lid_hull⟩, (hCupBranches t q).2.1 hnot0 hr_le⟩

  have hLidInv : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ q_lid ∈ D_u,
      let q := (1 - t) • pFund u + t • q_lid
      fc1cMkSlabPt t q ∈ Cyl_u ∧
      Ψ_cup (fc1cMkSlabPt t q) =
        (1 - t) • simpBarycenter K'.n {vMap u} + t • Ψ_lid q_lid := by
    intro t ⟨ht0, ht1⟩ q_lid hq_lid q
    obtain ⟨S, hS_mem, hql_hull⟩ := (hMemDuIff q_lid).mp hq_lid
    have hS1 : S.1 = pFund u := hSecFirst S hS_mem
    unfold triHull2D at hql_hull
    obtain ⟨γ₀, γ₁, γ₂, hγ₀, hγ₁, hγ₂, hγs, hql_eq⟩ :=
      (hConv3Iff S.1 S.2.1 S.2.2 q_lid).mp hql_hull
    rw [hS1] at hql_eq
    have h1t : 0 ≤ 1 - t := by linarith
    have hq_exp : q = ((1 - t) + t * γ₀) • pFund u + (t * γ₁) • S.2.1 + (t * γ₂) • S.2.2 := by
      dsimp [q]
      rw [hql_eq]
      ext <;> simp <;> ring
    have hq_D : q ∈ D_u := by
      refine (hMemDuIff q).mpr ⟨S, hS_mem, ?_⟩
      unfold triHull2D
      refine (hConv3Iff S.1 S.2.1 S.2.2 q).mpr
        ⟨(1 - t) + t * γ₀, t * γ₁, t * γ₂,
          add_nonneg h1t (mul_nonneg ht0.le hγ₀), mul_nonneg ht0.le hγ₁, mul_nonneg ht0.le hγ₂,
          by nlinarith, by rw [hS1, hq_exp]⟩
    have hr_le : fc1cDualGauge (pFund u) Q_u q ≤ t := by
      have hg : fc1cDualGauge (pFund u) Q_u q = t * γ₁ + t * γ₂ := by
        rw [hq_exp]
        exact hSecGauge S hS_mem ((1 - t) + t * γ₀) (t * γ₁) (t * γ₂)
          (add_nonneg h1t (mul_nonneg ht0.le hγ₀)) (mul_nonneg ht0.le hγ₁) (mul_nonneg ht0.le hγ₂)
          (by nlinarith)
      rw [hg]
      nlinarith
    have hq_inv : pFund u + t⁻¹ • (q - pFund u) = q_lid := by
      have ht_ne : t ≠ 0 := ne_of_gt ht0
      dsimp [q]
      ext <;> simp <;> field_simp <;> ring
    have hCyl : fc1cMkSlabPt t q ∈ Cyl_u := by
      refine ⟨⟨ht0.le, ht1⟩, ?_⟩
      rw [hSlabYZ]
      exact hq_D
    have hEv := (hLidFwd t ⟨ht0, ht1⟩ q hq_D hr_le).2
    rw [hq_inv] at hEv
    exact ⟨hCyl, hEv⟩

  have hPolar : ∀ q ∈ D_u, 0 < fc1cDualGauge (pFund u) Q_u q →
      let r := fc1cDualGauge (pFund u) Q_u q
      ∃ i : Fin (usOf u).length, ∃ s ∈ Set.Icc (0 : ℝ) 1,
        let prev := (i.val + (usOf u).length - 1) % (usOf u).length
        let next := (i.val + 1) % (usOf u).length
        let A := Q_u[prev]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) List.length_ofFn.symm)
        let B := Q_u[i.val]'(Nat.lt_of_lt_of_eq i.isLt List.length_ofFn.symm)
        let C := Q_u[next]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) List.length_ofFn.symm)
        let c_R := (1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B
        let m_B := (1 / 2 : ℝ) • pFund u + (1 / 2 : ℝ) • B
        let c_L := (1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
        q = (1 - r) • pFund u + r • ((1 - s) • m_B + s • c_R) ∨
        q = (1 - r) • pFund u + r • ((1 - s) • m_B + s • c_L) := by
    intro q hq hr_pos r
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    obtain ⟨S, hS_mem, hq_hull⟩ := (hMemDuIff q).mp hq
    have hS1 : S.1 = pFund u := hSecFirst S hS_mem
    unfold triHull2D at hq_hull
    obtain ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hαs, hq_eq⟩ :=
      (hConv3Iff S.1 S.2.1 S.2.2 q).mp hq_hull
    rw [hS1] at hq_eq
    have hr_sum : r = α₁ + α₂ := by
      dsimp [r]
      rw [hq_eq]
      exact hSecGauge S hS_mem α₀ α₁ α₂ hα₀ hα₁ hα₂ hαs
    have hα₀_eq : α₀ = 1 - r := by linarith
    let s₀ : ℝ := α₂ / r
    have hs₀_mem : s₀ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hα₂ hr_pos.le, (div_le_one hr_pos).mpr (by linarith)⟩
    have hq_pol : q = (1 - r) • pFund u + r • ((1 - s₀) • S.2.1 + s₀ • S.2.2) := by
      have hc1 : r * (1 - s₀) = α₁ := by
        dsimp [s₀]; rw [mul_sub, mul_one, mul_div_cancel₀ _ hr_ne]; linarith
      have hc2 : r * s₀ = α₂ := mul_div_cancel₀ α₂ hr_ne
      rw [hq_eq, hα₀_eq]
      simp only [smul_add, smul_smul, hc1, hc2, add_assoc]
    unfold fc1cDualSectors at hS_mem
    rcases List.mem_flatMap.mp hS_mem with ⟨iQ, _, hS_pair⟩
    let i : Fin (usOf u).length := ⟨iQ.val, Nat.lt_of_lt_of_eq iQ.isLt hQ_len⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hS_pair
    rcases hS_pair with hSL | hSR
    · refine ⟨i, s₀, hs₀_mem, Or.inr ?_⟩
      have hB : Q_u[iQ.val]'iQ.isLt = Q_u[i.val]'(Nat.lt_of_lt_of_eq i.isLt List.length_ofFn.symm) := rfl
      have hC : Q_u[(iQ.val + 1) % Q_u.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt iQ.isLt)) =
          Q_u[(i.val + 1) % (usOf u).length]'
            (Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) List.length_ofFn.symm) := by
        congr 1
        exact congrArg (fun m => (iQ.val + 1) % m) hQ_len
      rw [hq_pol, hSL]
      dsimp only
      rw [hB, hC]
    · let i' : Fin (usOf u).length :=
        ⟨(i.val + 1) % (usOf u).length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
      refine ⟨i', 1 - s₀, ⟨by linarith [hs₀_mem.2], by linarith [hs₀_mem.1]⟩, Or.inl ?_⟩
      have hprev_eq : (i'.val + (usOf u).length - 1) % (usOf u).length = iQ.val := by
        dsimp [i', i]
        exact hPrevNext iQ.val (Nat.lt_of_lt_of_eq iQ.isLt hQ_len)
      have hA' : Q_u[(i'.val + (usOf u).length - 1) % (usOf u).length]'
          (Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i'.isLt)) List.length_ofFn.symm) =
          Q_u[iQ.val]'iQ.isLt := by
        congr 1
      have hB' : Q_u[i'.val]'(Nat.lt_of_lt_of_eq i'.isLt List.length_ofFn.symm) =
          Q_u[(iQ.val + 1) % Q_u.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt iQ.isLt)) := by
        congr 1
        exact congrArg (fun m => (iQ.val + 1) % m) hQ_len.symm
      rw [hq_pol, hSR]
      dsimp only
      rw [hA', hB']
      ext <;> simp <;> ring

  have hEvalOnSector : ∀ (S : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (q_rim : ℝ × ℝ)
      (E_val : ℝ → (Fin K'.n → ℝ)) (β₁ β₂ r t : ℝ),
      S ∈ fc1cDualSectors (pFund u) Q_u →
      0 ≤ β₁ → 0 ≤ β₂ → β₁ + β₂ = 1 →
      q_rim = (0 : ℝ) • pFund u + β₁ • S.2.1 + β₂ • S.2.2 →
      (∀ τ ∈ Set.Icc (0 : ℝ) 1, Ψ_cup (fc1cMkSlabPt τ q_rim) = E_val τ) →
      r ∈ Set.Ioc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) r →
      let q := (1 - r) • pFund u + r • q_rim
      fc1cMkSlabPt t q ∈ Cyl_u ∧
      Ψ_cup (fc1cMkSlabPt t q) =
        (1 - r) • simpBarycenter K'.n {vMap u} + r • E_val (t / r) := by
    intro S q_rim E_val β₁ β₂ r t hS_mem hβ₁ hβ₂ hβs hq_rim hWallAt ⟨hr0, hr1⟩ ⟨ht0, htr⟩ q
    have hS1 : S.1 = pFund u := hSecFirst S hS_mem
    have hr_ne : r ≠ 0 := ne_of_gt hr0
    have hq_rim_D : q_rim ∈ D_u := by
      refine (hMemDuIff q_rim).mpr ⟨S, hS_mem, ?_⟩
      unfold triHull2D
      exact (hConv3Iff S.1 S.2.1 S.2.2 q_rim).mpr
        ⟨0, β₁, β₂, le_rfl, hβ₁, hβ₂, by linarith, by rw [hS1, hq_rim]⟩
    have hg_rim : fc1cDualGauge (pFund u) Q_u q_rim = 1 := by
      rw [hq_rim, hSecGauge S hS_mem 0 β₁ β₂ le_rfl hβ₁ hβ₂ (by linarith), hβs]
    have hq_exp : q = (1 - r) • pFund u + (r * β₁) • S.2.1 + (r * β₂) • S.2.2 := by
      dsimp [q]
      rw [hq_rim]
      ext <;> simp <;> ring
    have h1r : 0 ≤ 1 - r := by linarith
    have hq_D : q ∈ D_u := by
      refine (hMemDuIff q).mpr ⟨S, hS_mem, ?_⟩
      unfold triHull2D
      exact (hConv3Iff S.1 S.2.1 S.2.2 q).mpr
        ⟨1 - r, r * β₁, r * β₂, h1r, mul_nonneg hr0.le hβ₁, mul_nonneg hr0.le hβ₂,
          by nlinarith, by rw [hS1, hq_exp]⟩
    have hg_q : fc1cDualGauge (pFund u) Q_u q = r := by
      rw [hq_exp, hSecGauge S hS_mem (1 - r) (r * β₁) (r * β₂)
        h1r (mul_nonneg hr0.le hβ₁) (mul_nonneg hr0.le hβ₂) (by nlinarith)]
      nlinarith
    have hq_inv : pFund u + r⁻¹ • (q - pFund u) = q_rim := by
      dsimp [q]
      ext <;> simp <;> field_simp <;> ring
    have hCyl : fc1cMkSlabPt t q ∈ Cyl_u := by
      refine ⟨⟨ht0, le_trans htr hr1⟩, ?_⟩
      rw [hSlabYZ]
      exact hq_D
    refine ⟨hCyl, ?_⟩
    rcases lt_or_eq_of_le htr with ht_lt | ht_eq
    · let τ : ℝ := t / r
      have hτ0 : 0 ≤ τ := div_nonneg ht0 hr0.le
      have hτ_lt : τ < 1 := (div_lt_one hr0).mpr ht_lt
      have hnot0_q : ¬ (max t (fc1cDualGauge (pFund u) Q_u q) ≤ 0) := by
        rw [hg_q]
        exact not_le.mpr (lt_of_lt_of_le hr0 (le_max_right t r))
      have hnotle_q : ¬ (fc1cDualGauge (pFund u) Q_u q ≤ t) := by
        rw [hg_q]; exact not_le.mpr ht_lt
      have hEv_q := (hCupBranches t q).2.2 hnot0_q hnotle_q
      rw [hg_q, hq_inv] at hEv_q
      have hnot0_rim : ¬ (max τ (fc1cDualGauge (pFund u) Q_u q_rim) ≤ 0) := by
        rw [hg_rim]
        exact not_le.mpr (lt_of_lt_of_le zero_lt_one (le_max_right τ 1))
      have hnotle_rim : ¬ (fc1cDualGauge (pFund u) Q_u q_rim ≤ τ) := by
        rw [hg_rim]; exact not_le.mpr hτ_lt
      have hEv_rim := (hCupBranches τ q_rim).2.2 hnot0_rim hnotle_rim
      rw [hg_rim] at hEv_rim
      have hrim_arg : pFund u + (1 : ℝ)⁻¹ • (q_rim - pFund u) = q_rim := by ext <;> simp
      rw [div_one, hrim_arg] at hEv_rim
      simp only [sub_self, zero_smul, one_smul, zero_add] at hEv_rim
      rw [hEv_q, ← hEv_rim, hWallAt τ ⟨hτ0, hτ_lt.le⟩]
    · rw [ht_eq]
      have hnot0_q : ¬ (max r (fc1cDualGauge (pFund u) Q_u q) ≤ 0) := by
        rw [hg_q, max_self]; exact not_le.mpr hr0
      have hle_q : fc1cDualGauge (pFund u) Q_u q ≤ r := by rw [hg_q]
      have hEv_q := (hCupBranches r q).2.1 hnot0_q hle_q
      rw [hq_inv] at hEv_q
      rw [div_self hr_ne, hEv_q, ← hCupAtOne q_rim hq_rim_D,
          hWallAt 1 ⟨zero_le_one, le_rfl⟩]

  have hWallEval : ∀ i : Fin (usOf u).length,
      let prev := (i.val + (usOf u).length - 1) % (usOf u).length
      let next := (i.val + 1) % (usOf u).length
      let v := (usOf u)[i.val]'i.isLt
      let y_R := (usOf u)[prev]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
      let y_L := (usOf u)[next]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
      let A := Q_u[prev]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) List.length_ofFn.symm)
      let B := Q_u[i.val]'(Nat.lt_of_lt_of_eq i.isLt List.length_ofFn.symm)
      let C := Q_u[next]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) List.length_ofFn.symm)
      let c_R := (1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B
      let m_B := (1 / 2 : ℝ) • pFund u + (1 / 2 : ℝ) • B
      let c_L := (1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
      let fullRim := fc1cEdgeRimSimps (vMap u) (vMap v) (tChainOf v) (wChainOf v)
      let m_cnt := (wChainOf v).length
      let rim_R := (fullRim.take (m_cnt + 1)).reverse
      let rim_L := fullRim.drop m_cnt
      ∀ r ∈ Set.Ioc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) r, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        let q_R := (1 - r) • pFund u + r • ((1 - s) • m_B + s • c_R)
        let q_L := (1 - r) • pFund u + r • ((1 - s) • m_B + s • c_L)
        (fc1cMkSlabPt t q_R ∈ Cyl_u ∧
          Ψ_cup (fc1cMkSlabPt t q_R) =
            (1 - r) • simpBarycenter K'.n {vMap u} +
            r • fc1cEvalWallHalf {vMap u, vMap v} {vMap u, vMap v, vMap y_R} rim_R (t / r) s) ∧
        (fc1cMkSlabPt t q_L ∈ Cyl_u ∧
          Ψ_cup (fc1cMkSlabPt t q_L) =
            (1 - r) • simpBarycenter K'.n {vMap u} +
            r • fc1cEvalWallHalf {vMap u, vMap v} {vMap u, vMap v, vMap y_L} rim_L (t / r) s) := by
    intro i prev next v y_R y_L A B C c_R m_B c_L fullRim m_cnt rim_R rim_L r hr t ht s hs
    have hSR_mem : (pFund u, c_R, m_B) ∈ fc1cDualSectors (pFund u) Q_u := by
      unfold fc1cDualSectors
      let prevQ : Fin Q_u.length :=
        ⟨prev, Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hQ_len.symm⟩
      refine List.mem_flatMap.mpr ⟨prevQ, List.mem_finRange prevQ, ?_⟩
      have hnext_prev : (prevQ.val + 1) % Q_u.length = i.val := by
        dsimp [prevQ, prev]
        rw [hQ_len]
        exact hNextPrev i.val i.isLt
      have hAq : Q_u[prevQ.val]'prevQ.isLt = A := rfl
      have hBq : Q_u[(prevQ.val + 1) % Q_u.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt prevQ.isLt)) = B := by
        dsimp [B]
        congr 1
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      right
      rw [hAq, hBq]
    have hSL_mem : (pFund u, m_B, c_L) ∈ fc1cDualSectors (pFund u) Q_u := by
      unfold fc1cDualSectors
      let iQ : Fin Q_u.length := ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hQ_len.symm⟩
      refine List.mem_flatMap.mpr ⟨iQ, List.mem_finRange iQ, ?_⟩
      have hBq : Q_u[iQ.val]'iQ.isLt = B := rfl
      have hCq : Q_u[(iQ.val + 1) % Q_u.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt iQ.isLt)) = C := by
        dsimp [C, iQ, next]
        congr 1
        rw [hQ_len]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      left
      rw [hBq, hCq]
    refine ⟨?_, ?_⟩
    · exact hEvalOnSector (pFund u, c_R, m_B) ((1 - s) • m_B + s • c_R)
        (fun τ => fc1cEvalWallHalf {vMap u, vMap v} {vMap u, vMap v, vMap y_R} rim_R τ s)
        s (1 - s) r t hSR_mem hs.1 (by linarith [hs.2]) (by ring)
        (by ext <;> simp <;> ring) (fun τ hτ => (hCupWalls i τ hτ s hs).1) hr ht
    · exact hEvalOnSector (pFund u, m_B, c_L) ((1 - s) • m_B + s • c_L)
        (fun τ => fc1cEvalWallHalf {vMap u, vMap v} {vMap u, vMap v, vMap y_L} rim_L τ s)
        (1 - s) s r t hSL_mem (by linarith [hs.2]) hs.1 (by ring)
        (by ext <;> simp <;> ring) (fun τ hτ => (hCupWalls i τ hτ s hs).2) hr ht

  
  
  
  rcases hTwoSided with ⟨hCombMan, _hInjIota, hvMap_inj, hNotSubC, hEdgeFull, hFaceFull,
    hTriSides, _hNoBdry, hSigZero, hSigPM, hNoMix⟩
  rcases hCombMan with ⟨_hTetsNe, hTetsMapNd, hTetCard4, _hVertInTet, hFaceMult, _⟩
  clear _hInjIota _hNoBdry _hTetsNe _hVertInTet hSigZero

  have hsgn_ne0 : sgn ≠ 0 := by dsimp [sgn]; cases b <;> decide
  have hvu_C : vMap u ∈ C'₁ := Finset.mem_image_of_mem vMap (Finset.mem_univ u)

  have hSwap23 : ∀ (a x y : Fin K'.n),
      ({a, x, y} : Finset (Fin K'.n)) = {a, y, x} := by
    intro a x y
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor <;> (rintro (rfl | rfl | rfl) <;> simp)

  have hSwap34 : ∀ (a x y w : Fin K'.n),
      ({a, x, y, w} : Finset (Fin K'.n)) = {a, x, w, y} := by
    intro a x y w
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)

  have hInsertFront : ∀ (a₁ a₂ a₃ w : Fin K'.n),
      ({a₁, a₂, a₃, w} : Finset (Fin K'.n)) = insert w {a₁, a₂, a₃} := by
    intro a₁ a₂ a₃ w
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)

  have hQuadOfTri : ∀ (a₁ a₂ a₃ b₁ b₂ b₃ w : Fin K'.n),
      ({a₁, a₂, a₃} : Finset (Fin K'.n)) = {b₁, b₂, b₃} →
      ({a₁, a₂, a₃, w} : Finset (Fin K'.n)) = {b₁, b₂, b₃, w} := by
    intro a₁ a₂ a₃ b₁ b₂ b₃ w h3
    rw [hInsertFront a₁ a₂ a₃ w, hInsertFront b₁ b₂ b₃ w, h3]

  have hCyc3Props : ∀ (x y z c₁ c₂ c₃ : Fin N₂),
      (x, y, z) ∈ [(c₁, c₂, c₃), (c₂, c₃, c₁), (c₃, c₁, c₂)] →
      (z, x) ∈ [(c₁, c₂), (c₂, c₃), (c₃, c₁)] ∧
      (x, y) ∈ [(c₁, c₂), (c₂, c₃), (c₃, c₁)] ∧
      ({vMap c₁, vMap c₂, vMap c₃} : Finset (Fin K'.n)) = {vMap x, vMap y, vMap z} := by
    intro x y z c₁ c₂ c₃ hcyc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcyc
    rcases hcyc with h1 | h2 | h3
    · rcases Prod.mk.inj h1 with ⟨rfl, hm⟩; rcases Prod.mk.inj hm with ⟨rfl, rfl⟩
      exact ⟨by simp, by simp, rfl⟩
    · rcases Prod.mk.inj h2 with ⟨rfl, hm⟩; rcases Prod.mk.inj hm with ⟨rfl, rfl⟩
      refine ⟨by simp, by simp, ?_⟩
      ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor <;> (rintro (rfl | rfl | rfl) <;> simp)
    · rcases Prod.mk.inj h3 with ⟨rfl, hm⟩; rcases Prod.mk.inj hm with ⟨rfl, rfl⟩
      refine ⟨by simp, by simp, ?_⟩
      ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor <;> (rintro (rfl | rfl | rfl) <;> simp)

  have hSSub2 : ∀ (a x : Fin K'.n), x ≠ a → ({a} : Finset (Fin K'.n)) ⊂ {a, x} := by
    intro a x hxa
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨by intro z hz; simp at hz ⊢; left; exact hz, fun heq => hxa ?_⟩
    have hx_in : x ∈ ({a} : Finset (Fin K'.n)) := by rw [heq]; simp
    exact Finset.mem_singleton.mp hx_in

  have hSSub3 : ∀ (a x y : Fin K'.n), y ≠ a → y ≠ x →
      ({a, x} : Finset (Fin K'.n)) ⊂ {a, x, y} := by
    intro a x y hya hyx
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with rfl | rfl <;> simp, fun heq => ?_⟩
    have hy_in : y ∈ ({a, x} : Finset (Fin K'.n)) := by rw [heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy_in
    rcases hy_in with rfl | rfl
    · exact hya rfl
    · exact hyx rfl

  have hSSub4 : ∀ (a x y w : Fin K'.n), w ≠ a → w ≠ x → w ≠ y →
      ({a, x, y} : Finset (Fin K'.n)) ⊂ {a, x, y, w} := by
    intro a x y w hwa hwx hwy
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with rfl | rfl | rfl <;> simp, fun heq => ?_⟩
    have hw_in : w ∈ ({a, x, y} : Finset (Fin K'.n)) := by rw [heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
    rcases hw_in with rfl | rfl | rfl
    · exact hwa rfl
    · exact hwx rfl
    · exact hwy rfl

  have hNotSub3 : ∀ (t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n),
      t ∈ K'.tets → ∀ (x y z : Fin K'.n),
        ¬ (zhTetFinset t ⊆ ({x, y, z} : Finset (Fin K'.n))) := by
    intro t ht x y z hsub
    have h4 : (zhTetFinset t).card = 4 := hTetCard4 t ht
    have hle : (zhTetFinset t).card ≤ ({x, y, z} : Finset (Fin K'.n)).card :=
      Finset.card_le_card hsub
    have hc3 : ({x, y, z} : Finset (Fin K'.n)).card ≤ 3 := by
      calc ({x, y, z} : Finset (Fin K'.n)).card
          ≤ ({y, z} : Finset (Fin K'.n)).card + 1 := Finset.card_insert_le x {y, z}
        _ ≤ ({z} : Finset (Fin K'.n)).card + 1 + 1 :=
            Nat.add_le_add_right (Finset.card_insert_le y {z}) 1
        _ = 3 := by simp
    omega

  have hEvenCycleDist : ∀ (x y z a₁ a₂ a₃ : Fin K'.n),
      x ≠ y → y ≠ z → z ≠ x →
      zhEvenCycle3 x y z a₁ a₂ a₃ = true →
      a₁ ≠ a₂ ∧ a₂ ≠ a₃ ∧ a₃ ≠ a₁ := by
    intro x y z a₁ a₂ a₃ hxy hyz hzx hcyc
    simp only [zhEvenCycle3, decide_eq_true_eq] at hcyc
    rcases hcyc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨hxy, hyz, hzx⟩
    · exact ⟨hyz, hzx, hxy⟩
    · exact ⟨hzx, hxy, hyz⟩

  have hTriDist : ∀ τ ∈ tris₂, τ.1 ≠ τ.2.1 ∧ τ.2.1 ≠ τ.2.2 ∧ τ.2.2 ≠ τ.1 := by
    intro τ hτ
    obtain ⟨t_pos, ht_pos, _hf_sub, _hpos_sgn, hori⟩ := (hTriSides τ hτ).2
    have hd01 : t_pos.1 ≠ t_pos.2.1 := fun h =>
      hNotSub3 t_pos ht_pos t_pos.2.1 t_pos.2.2.1 t_pos.2.2.2
        (by intro w hw; simp [zhTetFinset, h] at hw ⊢; exact hw)
    have hd02 : t_pos.1 ≠ t_pos.2.2.1 := fun h =>
      hNotSub3 t_pos ht_pos t_pos.2.1 t_pos.2.2.1 t_pos.2.2.2
        (by intro w hw; simp [zhTetFinset, h] at hw ⊢; exact hw)
    have hd03 : t_pos.1 ≠ t_pos.2.2.2 := fun h =>
      hNotSub3 t_pos ht_pos t_pos.2.1 t_pos.2.2.1 t_pos.2.2.2
        (by intro w hw; simp [zhTetFinset, h] at hw ⊢; exact hw)
    have hd12 : t_pos.2.1 ≠ t_pos.2.2.1 := fun h =>
      hNotSub3 t_pos ht_pos t_pos.1 t_pos.2.2.1 t_pos.2.2.2
        (by
          intro w hw
          simp only [zhTetFinset, h, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
          rcases hw with rfl | rfl | rfl | rfl <;> simp)
    have hd13 : t_pos.2.1 ≠ t_pos.2.2.2 := fun h =>
      hNotSub3 t_pos ht_pos t_pos.1 t_pos.2.2.1 t_pos.2.2.2
        (by
          intro w hw
          simp only [zhTetFinset, h, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
          rcases hw with rfl | rfl | rfl | rfl <;> simp)
    have hd23 : t_pos.2.2.1 ≠ t_pos.2.2.2 := fun h =>
      hNotSub3 t_pos ht_pos t_pos.1 t_pos.2.1 t_pos.2.2.2
        (by
          intro w hw
          simp only [zhTetFinset, h, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
          rcases hw with rfl | rfl | rfl | rfl <;> simp)
    have hvDist : vMap τ.1 ≠ vMap τ.2.1 ∧ vMap τ.2.1 ≠ vMap τ.2.2 ∧ vMap τ.2.2 ≠ vMap τ.1 := by
      simp only [zhTetHasOrientedFace, Bool.or_eq_true] at hori
      rcases hori with ((hc1 | hc2) | hc3) | hc4
      · exact hEvenCycleDist _ _ _ _ _ _ hd12 hd23 hd13.symm hc1
      · exact hEvenCycleDist _ _ _ _ _ _ hd03 hd23.symm hd02.symm hc2
      · exact hEvenCycleDist _ _ _ _ _ _ hd01 hd13 hd03.symm hc3
      · exact hEvenCycleDist _ _ _ _ _ _ hd02 hd12.symm hd01.symm hc4
    exact ⟨fun h => hvDist.1 (congrArg vMap h),
           fun h => hvDist.2.1 (congrArg vMap h),
           fun h => hvDist.2.2 (congrArg vMap h)⟩

  have hTriAtU : ∀ τ ∈ tris₂, u ∈ ({τ.1, τ.2.1, τ.2.2} : Finset (Fin N₂)) →
      ∃ idx : Fin (usOf u).length,
        ({τ.1, τ.2.1, τ.2.2} : Finset (Fin N₂)) =
          {u, (usOf u)[idx.val]'idx.isLt,
           (usOf u)[(idx.val + 1) % (usOf u).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt))} := by
    intro τ hτ hu_in
    obtain ⟨hd12, hd23, hd31⟩ := hTriDist τ hτ
    have hArrow : ∃ (a d : Fin N₂),
        (a, d) ∈ combLinkArrows tris₂ u ∧
        ({τ.1, τ.2.1, τ.2.2} : Finset (Fin N₂)) = {u, a, d} := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in
      rcases hu_in with hu1 | hu2 | hu3
      · refine ⟨τ.2.1, τ.2.2, ?_, by rw [hu1]⟩
        unfold combLinkArrows
        exact List.mem_filterMap.mpr ⟨τ, hτ, by simp [hu1]⟩
      · refine ⟨τ.2.2, τ.1, ?_, ?_⟩
        · unfold combLinkArrows
          exact List.mem_filterMap.mpr ⟨τ, hτ, by simp [hu2, hd12.symm]⟩
        · rw [hu2]
          ext z
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor <;> (rintro (rfl | rfl | rfl) <;> simp)
      · refine ⟨τ.1, τ.2.1, ?_, ?_⟩
        · unfold combLinkArrows
          exact List.mem_filterMap.mpr ⟨τ, hτ, by simp [hu3, hd31, hd23.symm]⟩
        · rw [hu3]
          ext z
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor <;> (rintro (rfl | rfl | rfl) <;> simp)
    obtain ⟨a, d, had_mem, hset_eq⟩ := hArrow
    have had_rhs := hLinkPerm.mem_iff.mp had_mem
    rcases List.mem_map.mp had_rhs with ⟨idx, _, hpair⟩
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    exact ⟨idx, hset_eq⟩

  have hvMapSet3 : ∀ (a₁ a₂ a₃ b₁ b₂ b₃ : Fin N₂),
      ({vMap a₁, vMap a₂, vMap a₃} : Finset (Fin K'.n)) = {vMap b₁, vMap b₂, vMap b₃} ↔
      ({a₁, a₂, a₃} : Finset (Fin N₂)) = {b₁, b₂, b₃} := by
    intro a₁ a₂ a₃ b₁ b₂ b₃
    constructor
    · intro h
      ext z
      have hz : vMap z ∈ ({vMap a₁, vMap a₂, vMap a₃} : Finset (Fin K'.n)) ↔
          vMap z ∈ ({vMap b₁, vMap b₂, vMap b₃} : Finset (Fin K'.n)) := by rw [h]
      simpa only [Finset.mem_insert, Finset.mem_singleton, hvMap_inj.eq_iff] using hz
    · intro h
      have himg : ({a₁, a₂, a₃} : Finset (Fin N₂)).image vMap =
          ({b₁, b₂, b₃} : Finset (Fin N₂)).image vMap := congrArg (Finset.image vMap) h
      simpa only [Finset.image_insert, Finset.image_singleton] using himg

  have hUpgradeSgn : ∀ (t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n),
      t ∈ K'.tets → vMap u ∈ zhTetFinset t →
      (∃ z ∈ zhTetFinset t \ C'₁, σ'_side z = sgn) →
      ∀ w ∈ zhTetFinset t \ C'₁, σ'_side w = sgn := by
    rintro t ht hvu_t ⟨z, hz_diff, hz_sgn⟩ w hw_diff
    rcases Finset.mem_sdiff.mp hz_diff with ⟨hz_t, _hz_notC⟩
    rcases Finset.mem_sdiff.mp hw_diff with ⟨hw_t, hw_notC⟩
    have hne_inter : (zhTetFinset t ∩ C'₁).Nonempty :=
      ⟨vMap u, Finset.mem_inter.mpr ⟨hvu_t, hvu_C⟩⟩
    rcases hSigPM t ht hne_inter w hw_t hw_notC with hw_neg | hw_pos
    · cases b
      · exact hw_neg
      · exfalso
        exact hNoMix t ht hne_inter ⟨⟨w, hw_t, hw_neg⟩, ⟨z, hz_t, hz_sgn⟩⟩
    · cases b
      · exfalso
        exact hNoMix t ht hne_inter ⟨⟨z, hz_t, hz_sgn⟩, ⟨w, hw_t, hw_pos⟩⟩
      · exact hw_pos

  have hUniqSideTet : ∀ (τ₀ : CombTri N₂), τ₀ ∈ tris₂ →
      let f₀ : Finset (Fin K'.n) := {vMap τ₀.1, vMap τ₀.2.1, vMap τ₀.2.2}
      ∀ t₁ ∈ K'.tets, ∀ t₂ ∈ K'.tets,
        f₀ ⊆ zhTetFinset t₁ → f₀ ⊆ zhTetFinset t₂ →
        (∃ w ∈ zhTetFinset t₁ \ C'₁, σ'_side w = sgn) →
        (∃ w ∈ zhTetFinset t₂ \ C'₁, σ'_side w = sgn) →
        t₁ = t₂ := by
    intro τ₀ hτ₀ f₀ t₁ ht₁ t₂ ht₂ hf₁ hf₂ ⟨w₁, hw₁_diff, hw₁_sgn⟩ ⟨w₂, hw₂_diff, hw₂_sgn⟩
    obtain ⟨hd12, hd23, hd31⟩ := hTriDist τ₀ hτ₀
    have hf₀_card : f₀.card = 3 := by
      dsimp [f₀]
      rw [Finset.card_insert_of_notMem (by simp [hvMap_inj.eq_iff, hd12, hd31.symm]),
          Finset.card_pair (fun h => hd23 (hvMap_inj h))]
    have hf₀_subC : f₀ ⊆ C'₁ := by
      intro x hx
      simp only [f₀, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact Finset.mem_image_of_mem vMap (Finset.mem_univ _)
    have hOppEx : ∃ t_opp ∈ K'.tets, f₀ ⊆ zhTetFinset t_opp ∧
        ∀ w ∈ zhTetFinset t_opp \ f₀, σ'_side w = -sgn := by
      cases b
      · obtain ⟨t_pos, ht_pos, hf_pos, hsgn_pos, _⟩ := (hTriSides τ₀ hτ₀).2
        refine ⟨t_pos, ht_pos, hf_pos, fun w hw => ?_⟩
        simpa [sgn] using hsgn_pos w hw
      · obtain ⟨t_neg, ht_neg, hf_neg, hsgn_neg⟩ := (hTriSides τ₀ hτ₀).1
        refine ⟨t_neg, ht_neg, hf_neg, fun w hw => ?_⟩
        simpa [sgn] using hsgn_neg w hw
    obtain ⟨t_opp, ht_opp, hf_opp, hsgn_opp⟩ := hOppEx
    have ht1_ne_opp : t₁ ≠ t_opp := by
      rintro rfl
      rcases Finset.mem_sdiff.mp hw₁_diff with ⟨hw₁_t, hw₁_notC⟩
      have hw₁_notf : w₁ ∉ f₀ := fun h => hw₁_notC (hf₀_subC h)
      have hopp := hsgn_opp w₁ (Finset.mem_sdiff.mpr ⟨hw₁_t, hw₁_notf⟩)
      have : sgn = -sgn := hw₁_sgn.symm.trans hopp
      cases b <;> dsimp [sgn] at this <;> omega
    have ht2_ne_opp : t₂ ≠ t_opp := by
      rintro rfl
      rcases Finset.mem_sdiff.mp hw₂_diff with ⟨hw₂_t, hw₂_notC⟩
      have hw₂_notf : w₂ ∉ f₀ := fun h => hw₂_notC (hf₀_subC h)
      have hopp := hsgn_opp w₂ (Finset.mem_sdiff.mpr ⟨hw₂_t, hw₂_notf⟩)
      have : sgn = -sgn := hw₂_sgn.symm.trans hopp
      cases b <;> dsimp [sgn] at this <;> omega
    by_contra h12_ne
    let L_filt := K'.tets.filter (fun t => decide (f₀ ⊆ zhTetFinset t))
    have hTetsNd : K'.tets.Nodup := List.Nodup.of_map zhTetFinset hTetsMapNd
    have hL_nd : L_filt.Nodup := List.Nodup.filter _ hTetsNd
    have hL_len_le : L_filt.length ≤ 2 := by
      rcases hFaceMult f₀ hf₀_card ⟨t₁, ht₁, hf₁⟩ with h1 | h2 <;> dsimp [L_filt] <;> omega
    have h3_sub : ({t₁, t₂, t_opp} : Finset _) ⊆ L_filt.toFinset := by
      intro t ht_in
      rw [List.mem_toFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht_in
      rcases ht_in with rfl | rfl | rfl
      · exact List.mem_filter.mpr ⟨ht₁, decide_eq_true hf₁⟩
      · exact List.mem_filter.mpr ⟨ht₂, decide_eq_true hf₂⟩
      · exact List.mem_filter.mpr ⟨ht_opp, decide_eq_true hf_opp⟩
    have h3_card : ({t₁, t₂, t_opp} : Finset _).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h12_ne, ht1_ne_opp]),
          Finset.card_pair ht2_ne_opp]
    have hle_card : ({t₁, t₂, t_opp} : Finset _).card ≤ L_filt.toFinset.card :=
      Finset.card_le_card h3_sub
    rw [h3_card, List.toFinset_card_of_nodup hL_nd] at hle_card
    omega

  
  have hChainAndRim : ∀ i : Fin (usOf u).length,
      let prev := (i.val + (usOf u).length - 1) % (usOf u).length
      let next := (i.val + 1) % (usOf u).length
      let v := (usOf u)[i.val]'i.isLt
      let y_R := (usOf u)[prev]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
      let y_L := (usOf u)[next]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
      let fullRim := fc1cEdgeRimSimps (vMap u) (vMap v) (tChainOf v) (wChainOf v)
      let m_cnt := (wChainOf v).length
      let rim_R := (fullRim.take (m_cnt + 1)).reverse
      let rim_L := fullRim.drop m_cnt
      1 ≤ m_cnt ∧
      m_cnt + 1 = (tChainOf v).length ∧
      fullRim.length = 2 * m_cnt + 1 ∧
      2 ≤ rim_R.length ∧ rim_R.length = m_cnt + 1 ∧
      2 ≤ rim_L.length ∧ rim_L.length = m_cnt + 1 ∧
      (∀ idx : ℕ, ∀ h1 : idx < rim_R.length, ∀ h2 : m_cnt - idx < fullRim.length,
        rim_R[idx]'h1 = fullRim[m_cnt - idx]'h2) ∧
      (∀ idx : ℕ, ∀ h1 : idx < rim_L.length, ∀ h2 : m_cnt + idx < fullRim.length,
        rim_L[idx]'h1 = fullRim[m_cnt + idx]'h2) ∧
      (∀ h0 : 0 < (tChainOf v).length, ∀ hw0 : 0 < m_cnt,
        zhTetFinset ((tChainOf v)[0]'h0) = {vMap u, vMap v, vMap y_R, (wChainOf v)[0]'hw0}) ∧
      (∀ hL : (tChainOf v).length - 1 < (tChainOf v).length, ∀ hwL : m_cnt - 1 < m_cnt,
        zhTetFinset ((tChainOf v)[(tChainOf v).length - 1]'hL) =
          {vMap u, vMap v, vMap y_L, (wChainOf v)[m_cnt - 1]'hwL}) ∧
      (∃ t_R ∈ K'.tets,
        rim_R.getLastD {vMap u, vMap v, vMap y_R} = zhTetFinset t_R ∧
        (∀ w ∈ zhTetFinset t_R \ C'₁, σ'_side w = sgn) ∧
        ({vMap u} : Finset (Fin K'.n)) ⊂ {vMap u, vMap v} ∧
        ({vMap u, vMap v} : Finset (Fin K'.n)) ⊂ {vMap u, vMap v, vMap y_R} ∧
        ({vMap u, vMap v, vMap y_R} : Finset (Fin K'.n)) ⊂ zhTetFinset t_R) ∧
      (∃ t_L ∈ K'.tets,
        rim_L.getLastD {vMap u, vMap v, vMap y_L} = zhTetFinset t_L ∧
        (∀ w ∈ zhTetFinset t_L \ C'₁, σ'_side w = sgn) ∧
        ({vMap u} : Finset (Fin K'.n)) ⊂ {vMap u, vMap v} ∧
        ({vMap u, vMap v} : Finset (Fin K'.n)) ⊂ {vMap u, vMap v, vMap y_L} ∧
        ({vMap u, vMap v, vMap y_L} : Finset (Fin K'.n)) ⊂ zhTetFinset t_L) ∧
      (∀ k_ch : ℕ, ∀ hk : k_ch < rim_R.length - 1,
        ∃ (s₂ : Finset (Fin K'.n)) (t_a : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n),
          t_a ∈ K'.tets ∧
          (∀ w ∈ zhTetFinset t_a \ C'₁, σ'_side w = sgn) ∧
          ({vMap u} : Finset (Fin K'.n)) ⊂ {vMap u, vMap v} ∧
          ({vMap u, vMap v} : Finset (Fin K'.n)) ⊂ s₂ ∧
          s₂ ⊂ zhTetFinset t_a ∧
          ((rim_R[k_ch]'(by omega) = s₂ ∧ rim_R[k_ch + 1]'(by omega) = zhTetFinset t_a) ∨
           (rim_R[k_ch]'(by omega) = zhTetFinset t_a ∧ rim_R[k_ch + 1]'(by omega) = s₂))) ∧
      (∀ k_ch : ℕ, ∀ hk : k_ch < rim_L.length - 1,
        ∃ (s₂ : Finset (Fin K'.n)) (t_a : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n),
          t_a ∈ K'.tets ∧
          (∀ w ∈ zhTetFinset t_a \ C'₁, σ'_side w = sgn) ∧
          ({vMap u} : Finset (Fin K'.n)) ⊂ {vMap u, vMap v} ∧
          ({vMap u, vMap v} : Finset (Fin K'.n)) ⊂ s₂ ∧
          s₂ ⊂ zhTetFinset t_a ∧
          ((rim_L[k_ch]'(by omega) = s₂ ∧ rim_L[k_ch + 1]'(by omega) = zhTetFinset t_a) ∨
           (rim_L[k_ch]'(by omega) = zhTetFinset t_a ∧ rim_L[k_ch + 1]'(by omega) = s₂))) := by
    intro i prev next v y_R y_L fullRim m_cnt rim_R rim_L
    have hv_mem : v ∈ usOf u := List.getElem_mem i.isLt
    rcases hEdgeChains v hv_mem with ⟨_hdir, ht_len2, hw_len, _ht_nd, hw_nd, hw_out,
      ht_iff, ht_first, ht_mid, ht_last⟩
    obtain ⟨hFR_len, hFR_even, hFR_odd⟩ :=
      hFullRimGet (vMap u) (vMap v) (tChainOf v) (wChainOf v) hw_len
    change m_cnt + 1 = (tChainOf v).length at hw_len
    change fullRim.length = 2 * m_cnt + 1 at hFR_len
    have hm_pos : 1 ≤ m_cnt := by omega
    have htake_le : m_cnt + 1 ≤ fullRim.length := by omega
    have hrimR_len : rim_R.length = m_cnt + 1 := by
      dsimp [rim_R]; rw [List.length_reverse, List.length_take_of_le htake_le]
    have hrimL_len : rim_L.length = m_cnt + 1 := by
      dsimp [rim_L]; rw [List.length_drop, hFR_len]; omega
    have hrimR_get : ∀ idx : ℕ, ∀ h1 : idx < rim_R.length, ∀ h2 : m_cnt - idx < fullRim.length,
        rim_R[idx]'h1 = fullRim[m_cnt - idx]'h2 := by
      intro idx h1 h2
      dsimp only [rim_R]
      rw [List.getElem_reverse, List.getElem_take]
      congr 1
      rw [List.length_take_of_le htake_le]
      omega
    have hrimL_get : ∀ idx : ℕ, ∀ h1 : idx < rim_L.length, ∀ h2 : m_cnt + idx < fullRim.length,
        rim_L[idx]'h1 = fullRim[m_cnt + idx]'h2 := by
      intro idx h1 h2
      dsimp only [rim_L]
      rw [List.getElem_drop]

    
    have hv_ne_u : v ≠ u := fun h => hu_not (h ▸ hv_mem)
    have hyR_mem : y_R ∈ usOf u := List.getElem_mem _
    have hyL_mem : y_L ∈ usOf u := List.getElem_mem _
    have hyR_ne_u : y_R ≠ u := fun h => hu_not (h ▸ hyR_mem)
    have hyL_ne_u : y_L ≠ u := fun h => hu_not (h ▸ hyL_mem)
    have hprev_ne_i : prev ≠ i.val := by
      dsimp [prev]
      by_cases h0 : i.val = 0
      · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [show i.val + (usOf u).length - 1 = (i.val - 1) + (usOf u).length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    have hnext_ne_i : next ≠ i.val := by
      dsimp [next]
      by_cases h1 : i.val + 1 < (usOf u).length
      · rw [Nat.mod_eq_of_lt h1]; omega
      · rw [show i.val + 1 = (usOf u).length by omega, Nat.mod_self]; omega
    have hyR_ne_v : y_R ≠ v := fun h => hprev_ne_i ((hus_nd.getElem_inj_iff).mp h)
    have hyL_ne_v : y_L ≠ v := fun h => hnext_ne_i ((hus_nd.getElem_inj_iff).mp h)
    have hss_uv : ({vMap u} : Finset (Fin K'.n)) ⊂ {vMap u, vMap v} :=
      hSSub2 (vMap u) (vMap v) (fun h => hv_ne_u (hvMap_inj h))
    have hss_uvR : ({vMap u, vMap v} : Finset (Fin K'.n)) ⊂ {vMap u, vMap v, vMap y_R} :=
      hSSub3 (vMap u) (vMap v) (vMap y_R)
        (fun h => hyR_ne_u (hvMap_inj h)) (fun h => hyR_ne_v (hvMap_inj h))
    have hss_uvL : ({vMap u, vMap v} : Finset (Fin K'.n)) ⊂ {vMap u, vMap v, vMap y_L} :=
      hSSub3 (vMap u) (vMap v) (vMap y_L)
        (fun h => hyL_ne_u (hvMap_inj h)) (fun h => hyL_ne_v (hvMap_inj h))

    
    have ht0_eq : ∀ h0 : 0 < (tChainOf v).length, ∀ hw0 : 0 < m_cnt,
        zhTetFinset ((tChainOf v)[0]'h0) =
          {vMap u, vMap v, vMap y_R, (wChainOf v)[0]'hw0} := by
      intro h0 hw0
      let prevFin : Fin (usOf u).length := ⟨prev, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
      obtain ⟨τ_R, hτ_R, hcyc_R⟩ := hPrimalTris prevFin
      have hnext_p : (prevFin.val + 1) % (usOf u).length = i.val := hNextPrev i.val i.isLt
      have hv_eq : (usOf u)[(prevFin.val + 1) % (usOf u).length]'
          (Nat.mod_lt _ (Nat.zero_lt_of_lt prevFin.isLt)) = v := by
        dsimp [v]; congr 1
      rw [hv_eq] at hcyc_R
      obtain ⟨hvu_in, _, htri_R⟩ := hCyc3Props u y_R v τ_R.1 τ_R.2.1 τ_R.2.2 hcyc_R
      rw [ht_first τ_R hτ_R hvu_in h0 hw0]
      exact hQuadOfTri _ _ _ _ _ _ _ (htri_R.trans (hSwap23 (vMap u) (vMap y_R) (vMap v)))

    have htL_eq : ∀ hL : (tChainOf v).length - 1 < (tChainOf v).length, ∀ hwL : m_cnt - 1 < m_cnt,
        zhTetFinset ((tChainOf v)[(tChainOf v).length - 1]'hL) =
          {vMap u, vMap v, vMap y_L, (wChainOf v)[m_cnt - 1]'hwL} := by
      intro hL hwL
      obtain ⟨τ_L, hτ_L, hcyc_L⟩ := hPrimalTris i
      obtain ⟨_, huv_in, htri_L⟩ := hCyc3Props u v y_L τ_L.1 τ_L.2.1 τ_L.2.2 hcyc_L
      rw [ht_last τ_L hτ_L huv_in hL hwL]
      exact hQuadOfTri _ _ _ _ _ _ _ htri_L

    
    have hTetChainProps : ∀ t_a ∈ tChainOf v,
        t_a ∈ K'.tets ∧ ∀ w ∈ zhTetFinset t_a \ C'₁, σ'_side w = sgn := by
      intro t_a ht_a
      obtain ⟨ht_mem, huv_sub, hex_sgn⟩ := (ht_iff t_a).mpr ht_a
      exact ⟨ht_mem, hUpgradeSgn t_a ht_mem (huv_sub (by simp)) hex_sgn⟩

    
    have hFullAdjValid : ∀ j : ℕ, ∀ hj : j < 2 * m_cnt,
        ∃ (s₂ : Finset (Fin K'.n)) (t_a : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n),
          t_a ∈ K'.tets ∧
          (∀ w ∈ zhTetFinset t_a \ C'₁, σ'_side w = sgn) ∧
          ({vMap u} : Finset (Fin K'.n)) ⊂ {vMap u, vMap v} ∧
          ({vMap u, vMap v} : Finset (Fin K'.n)) ⊂ s₂ ∧
          s₂ ⊂ zhTetFinset t_a ∧
          ((fullRim[j]'(by omega) = s₂ ∧ fullRim[j + 1]'(by omega) = zhTetFinset t_a) ∨
           (fullRim[j]'(by omega) = zhTetFinset t_a ∧ fullRim[j + 1]'(by omega) = s₂)) := by
      intro j hj
      let r : ℕ := j / 2
      have hr_lt : r < m_cnt := by omega
      let w_r : Fin K'.n := (wChainOf v)[r]'hr_lt
      have hw_r_notC : w_r ∉ C'₁ := (hw_out w_r (List.getElem_mem hr_lt)).1
      have hss_w : ({vMap u, vMap v} : Finset (Fin K'.n)) ⊂ {vMap u, vMap v, w_r} :=
        hSSub3 (vMap u) (vMap v) w_r
          (fun h => hw_r_notC (h ▸ hvu_C))
          (fun h => hw_r_notC (h ▸ Finset.mem_image_of_mem vMap (Finset.mem_univ v)))
      by_cases hpar : j % 2 = 0
      · have hj_eq : j = 2 * r := by omega
        have hj1_eq : j + 1 = 2 * r + 1 := by omega
        have htr : r < (tChainOf v).length := by omega
        let t_a := (tChainOf v)[r]'htr
        obtain ⟨ht_mem, ht_sgn⟩ := hTetChainProps t_a (List.getElem_mem htr)
        have hss34 : ({vMap u, vMap v, w_r} : Finset (Fin K'.n)) ⊂ zhTetFinset t_a := by
          by_cases hr0 : r = 0
          · have h0 : 0 < (tChainOf v).length := by omega
            have hw0 : 0 < m_cnt := by omega
            have hta0 : t_a = (tChainOf v)[0]'h0 := by dsimp [t_a]; congr 1
            have hwr0 : (wChainOf v)[0]'hw0 = w_r := by dsimp [w_r]; congr 1; exact hr0.symm
            rw [hta0, ht0_eq h0 hw0, hwr0, hSwap34 (vMap u) (vMap v) (vMap y_R) w_r]
            exact hSSub4 (vMap u) (vMap v) w_r (vMap y_R)
              (fun h => hyR_ne_u (hvMap_inj h))
              (fun h => hyR_ne_v (hvMap_inj h))
              (fun h => hw_r_notC (h ▸ Finset.mem_image_of_mem vMap (Finset.mem_univ y_R)))
          · let r' : ℕ := r - 1
            have hr'_lt : r' + 1 < m_cnt := by omega
            have htr' : r' + 1 < (tChainOf v).length := by omega
            have hta_eq : t_a = (tChainOf v)[r' + 1]'htr' := by dsimp [t_a]; congr 1; omega
            rw [hta_eq, ht_mid r' hr'_lt htr']
            let w_prev := (wChainOf v)[r']'(Nat.lt_of_succ_lt hr'_lt)
            have hw_prev_notC : w_prev ∉ C'₁ :=
              (hw_out w_prev (List.getElem_mem (Nat.lt_of_succ_lt hr'_lt))).1
            have hw_ne : w_prev ≠ w_r :=
              fun h => (show r' ≠ r by omega) ((hw_nd.getElem_inj_iff).mp h)
            have hw_eq : (wChainOf v)[r' + 1]'hr'_lt = w_r := by dsimp [w_r]; congr 1; omega
            rw [hw_eq, hSwap34 (vMap u) (vMap v) w_prev w_r]
            exact hSSub4 (vMap u) (vMap v) w_r w_prev
              (fun h => hw_prev_notC (h ▸ hvu_C))
              (fun h => hw_prev_notC (h ▸ Finset.mem_image_of_mem vMap (Finset.mem_univ v)))
              hw_ne
        refine ⟨{vMap u, vMap v, w_r}, t_a, ht_mem, ht_sgn, hss_uv, hss_w, hss34, Or.inr ⟨?_, ?_⟩⟩
        · have hidx : fullRim[j]'(by omega) = fullRim[2 * r]'(by omega) := by congr 1
          rw [hidx, hFR_even r htr]
        · have hidx : fullRim[j + 1]'(by omega) = fullRim[2 * r + 1]'(by omega) := by congr 1
          rw [hidx, hFR_odd r hr_lt]
      · have hj_eq : j = 2 * r + 1 := by omega
        have hj1_eq : j + 1 = 2 * (r + 1) := by omega
        have htr1 : r + 1 < (tChainOf v).length := by omega
        let t_a := (tChainOf v)[r + 1]'htr1
        obtain ⟨ht_mem, ht_sgn⟩ := hTetChainProps t_a (List.getElem_mem htr1)
        have hss34 : ({vMap u, vMap v, w_r} : Finset (Fin K'.n)) ⊂ zhTetFinset t_a := by
          by_cases hr1 : r + 1 < m_cnt
          · dsimp [t_a]
            rw [ht_mid r hr1 htr1]
            let w_next := (wChainOf v)[r + 1]'hr1
            have hw_next_notC : w_next ∉ C'₁ := (hw_out w_next (List.getElem_mem hr1)).1
            have hw_ne : w_next ≠ w_r :=
              fun h => (show r + 1 ≠ r by omega) ((hw_nd.getElem_inj_iff).mp h)
            exact hSSub4 (vMap u) (vMap v) w_r w_next
              (fun h => hw_next_notC (h ▸ hvu_C))
              (fun h => hw_next_notC (h ▸ Finset.mem_image_of_mem vMap (Finset.mem_univ v)))
              hw_ne
          · have hr_end : r = m_cnt - 1 := by omega
            have hL_bd : (tChainOf v).length - 1 < (tChainOf v).length := by omega
            have hwL_bd : m_cnt - 1 < m_cnt := by omega
            have hta_eq : t_a = (tChainOf v)[(tChainOf v).length - 1]'hL_bd := by
              dsimp [t_a]; congr 1; omega
            have hwr_eq : (wChainOf v)[m_cnt - 1]'hwL_bd = w_r := by dsimp [w_r]; congr 1; omega
            rw [hta_eq, htL_eq hL_bd hwL_bd, hwr_eq, hSwap34 (vMap u) (vMap v) (vMap y_L) w_r]
            exact hSSub4 (vMap u) (vMap v) w_r (vMap y_L)
              (fun h => hyL_ne_u (hvMap_inj h))
              (fun h => hyL_ne_v (hvMap_inj h))
              (fun h => hw_r_notC (h ▸ Finset.mem_image_of_mem vMap (Finset.mem_univ y_L)))
        refine ⟨{vMap u, vMap v, w_r}, t_a, ht_mem, ht_sgn, hss_uv, hss_w, hss34, Or.inl ⟨?_, ?_⟩⟩
        · have hidx : fullRim[j]'(by omega) = fullRim[2 * r + 1]'(by omega) := by congr 1
          rw [hidx, hFR_odd r hr_lt]
        · have hidx : fullRim[j + 1]'(by omega) = fullRim[2 * (r + 1)]'(by omega) := by congr 1
          rw [hidx, hFR_even (r + 1) htr1]

    refine ⟨hm_pos, hw_len, hFR_len, by omega, hrimR_len, by omega, hrimL_len,
      hrimR_get, hrimL_get, ht0_eq, htL_eq, ?_, ?_, ?_, ?_⟩
    · 
      have h0 : 0 < (tChainOf v).length := by omega
      have hw0 : 0 < m_cnt := by omega
      let t_R := (tChainOf v)[0]'h0
      obtain ⟨htR_mem, htR_sgn⟩ := hTetChainProps t_R (List.getElem_mem h0)
      have hlastR : rim_R.getLastD {vMap u, vMap v, vMap y_R} = zhTetFinset t_R := by
        rw [hGetLastD rim_R _ (by omega)]
        have hidx : rim_R[rim_R.length - 1]'(by omega) =
            rim_R[m_cnt]'(by rw [hrimR_len]; omega) := by congr 1; omega
        rw [hidx, hrimR_get m_cnt (by rw [hrimR_len]; omega) (by omega)]
        have hf0 : fullRim[m_cnt - m_cnt]'(by omega) = fullRim[2 * 0]'(by omega) := by
          congr 1; omega
        rw [hf0, hFR_even 0 h0]
      have hw0_notC : (wChainOf v)[0]'hw0 ∉ C'₁ := (hw_out _ (List.getElem_mem hw0)).1
      refine ⟨t_R, htR_mem, hlastR, htR_sgn, hss_uv, hss_uvR, ?_⟩
      dsimp [t_R]
      rw [ht0_eq h0 hw0]
      exact hSSub4 (vMap u) (vMap v) (vMap y_R) ((wChainOf v)[0]'hw0)
        (fun h => hw0_notC (h ▸ hvu_C))
        (fun h => hw0_notC (h ▸ Finset.mem_image_of_mem vMap (Finset.mem_univ v)))
        (fun h => hw0_notC (h ▸ Finset.mem_image_of_mem vMap (Finset.mem_univ y_R)))
    · 
      have hL : (tChainOf v).length - 1 < (tChainOf v).length := by omega
      have hwL : m_cnt - 1 < m_cnt := by omega
      let t_L := (tChainOf v)[(tChainOf v).length - 1]'hL
      obtain ⟨htL_mem, htL_sgn⟩ := hTetChainProps t_L (List.getElem_mem hL)
      have hlastL : rim_L.getLastD {vMap u, vMap v, vMap y_L} = zhTetFinset t_L := by
        rw [hGetLastD rim_L _ (by omega)]
        have hidx : rim_L[rim_L.length - 1]'(by omega) =
            rim_L[m_cnt]'(by rw [hrimL_len]; omega) := by congr 1; omega
        rw [hidx, hrimL_get m_cnt (by rw [hrimL_len]; omega) (by omega)]
        have hfL : fullRim[m_cnt + m_cnt]'(by omega) =
            fullRim[2 * ((tChainOf v).length - 1)]'(by omega) := by
          congr 1; omega
        rw [hfL, hFR_even ((tChainOf v).length - 1) hL]
      have hwL_notC : (wChainOf v)[m_cnt - 1]'hwL ∉ C'₁ := (hw_out _ (List.getElem_mem hwL)).1
      refine ⟨t_L, htL_mem, hlastL, htL_sgn, hss_uv, hss_uvL, ?_⟩
      dsimp [t_L]
      rw [htL_eq hL hwL]
      exact hSSub4 (vMap u) (vMap v) (vMap y_L) ((wChainOf v)[m_cnt - 1]'hwL)
        (fun h => hwL_notC (h ▸ hvu_C))
        (fun h => hwL_notC (h ▸ Finset.mem_image_of_mem vMap (Finset.mem_univ v)))
        (fun h => hwL_notC (h ▸ Finset.mem_image_of_mem vMap (Finset.mem_univ y_L)))
    · 
      intro k_ch hk
      let j : ℕ := m_cnt - 1 - k_ch
      obtain ⟨s₂, t_a, ht_a, hsgn_a, h1, h2, h3, hpair⟩ := hFullAdjValid j (by omega)
      refine ⟨s₂, t_a, ht_a, hsgn_a, h1, h2, h3, ?_⟩
      have hr0 : rim_R[k_ch]'(by omega) = fullRim[j + 1]'(by omega) := by
        rw [hrimR_get k_ch (by omega) (by omega)]; congr 1; omega
      have hr1 : rim_R[k_ch + 1]'(by omega) = fullRim[j]'(by omega) := by
        rw [hrimR_get (k_ch + 1) (by omega) (by omega)]; congr 1; omega
      rw [hr0, hr1]
      rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Or.inr ⟨hb, ha⟩
      · exact Or.inl ⟨hb, ha⟩
    · 
      intro k_ch hk
      let j : ℕ := m_cnt + k_ch
      obtain ⟨s₂, t_a, ht_a, hsgn_a, h1, h2, h3, hpair⟩ := hFullAdjValid j (by omega)
      refine ⟨s₂, t_a, ht_a, hsgn_a, h1, h2, h3, ?_⟩
      have hl0 : rim_L[k_ch]'(by omega) = fullRim[j]'(by omega) :=
        hrimL_get k_ch (by omega) (by omega)
      have hl1 : rim_L[k_ch + 1]'(by omega) = fullRim[j + 1]'(by omega) := by
        rw [hrimL_get (k_ch + 1) (by omega) (by omega)]; congr 1
      rw [hl0, hl1]
      exact hpair

  
  have hTrichotomy : ∀ (s₁ s₂ : Finset (Fin K'.n))
      (t_tet : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n),
      t_tet ∈ K'.tets →
      (∀ w ∈ zhTetFinset t_tet \ C'₁, σ'_side w = sgn) →
      ({vMap u} : Finset (Fin K'.n)) ⊂ s₁ →
      s₁ ⊂ s₂ →
      s₂ ⊂ zhTetFinset t_tet →
      (∃ w₀ : Fin K'.n, s₁ = {vMap u, w₀} ∧ σ'_side w₀ = sgn) ∨
      (∃ i : Fin (usOf u).length,
        let prev := (i.val + (usOf u).length - 1) % (usOf u).length
        let next := (i.val + 1) % (usOf u).length
        let v := (usOf u)[i.val]'i.isLt
        let y_R := (usOf u)[prev]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
        let y_L := (usOf u)[next]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
        let fullRim := fc1cEdgeRimSimps (vMap u) (vMap v) (tChainOf v) (wChainOf v)
        let m_cnt := (wChainOf v).length
        let rim_R := (fullRim.take (m_cnt + 1)).reverse
        let rim_L := fullRim.drop m_cnt
        s₁ = {vMap u, vMap v} ∧
        ((s₂ = {vMap u, vMap v, vMap y_R} ∧
            zhTetFinset t_tet = rim_R.getLastD {vMap u, vMap v, vMap y_R}) ∨
         (s₂ = {vMap u, vMap v, vMap y_L} ∧
            zhTetFinset t_tet = rim_L.getLastD {vMap u, vMap v, vMap y_L}))) ∨
      (∃ i : Fin (usOf u).length,
        let v := (usOf u)[i.val]'i.isLt
        let fullRim := fc1cEdgeRimSimps (vMap u) (vMap v) (tChainOf v) (wChainOf v)
        let m_cnt := (wChainOf v).length
        let rim_R := (fullRim.take (m_cnt + 1)).reverse
        let rim_L := fullRim.drop m_cnt
        s₁ = {vMap u, vMap v} ∧
        ((∃ k_ch : ℕ, ∃ hk : k_ch < rim_R.length - 1,
            (rim_R[k_ch]'(by omega) = s₂ ∧ rim_R[k_ch + 1]'(by omega) = zhTetFinset t_tet) ∨
            (rim_R[k_ch]'(by omega) = zhTetFinset t_tet ∧ rim_R[k_ch + 1]'(by omega) = s₂)) ∨
         (∃ k_ch : ℕ, ∃ hk : k_ch < rim_L.length - 1,
            (rim_L[k_ch]'(by omega) = s₂ ∧ rim_L[k_ch + 1]'(by omega) = zhTetFinset t_tet) ∨
            (rim_L[k_ch]'(by omega) = zhTetFinset t_tet ∧ rim_L[k_ch + 1]'(by omega) = s₂)))) := by
    intro s₁ s₂ t_tet ht_tet hSgn hs₁_ss hs₂_ss hs₃_ss
    have hc0 : ({vMap u} : Finset (Fin K'.n)).card = 1 := Finset.card_singleton (vMap u)
    have hc3 : (zhTetFinset t_tet).card = 4 := hTetCard4 t_tet ht_tet
    have hlt1 : ({vMap u} : Finset (Fin K'.n)).card < s₁.card := Finset.card_lt_card hs₁_ss
    have hlt2 : s₁.card < s₂.card := Finset.card_lt_card hs₂_ss
    have hlt3 : s₂.card < (zhTetFinset t_tet).card := Finset.card_lt_card hs₃_ss
    have hs₁_card : s₁.card = 2 := by omega
    have hs₂_card : s₂.card = 3 := by omega
    obtain ⟨x₁, hx₁_in, hx₁_not⟩ := Finset.not_subset.mp hs₁_ss.2
    have hx₁_ne : x₁ ≠ vMap u := by simpa using hx₁_not
    have hs₁_eq : s₁ = {vMap u, x₁} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hs₁_ss.1 (Finset.mem_singleton_self _)
        · exact hx₁_in
      · rw [Finset.card_pair hx₁_ne.symm, hs₁_card]
    obtain ⟨x₂, hx₂_in, hx₂_not⟩ := Finset.not_subset.mp hs₂_ss.2
    have hs₂_eq : s₂ = {vMap u, x₁, x₂} := by
      have hins_sub : insert x₂ s₁ ⊆ s₂ := Finset.insert_subset hx₂_in hs₂_ss.1
      have hins_card : (insert x₂ s₁).card = 3 := by
        rw [Finset.card_insert_of_notMem hx₂_not, hs₁_card]
      have heq_ins : s₂ = insert x₂ s₁ :=
        (Finset.eq_of_subset_of_card_le hins_sub (by omega)).symm
      rw [heq_ins, hs₁_eq]
      ext z
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor <;> (rintro (rfl | rfl | rfl) <;> simp)

    by_cases hx₁C : x₁ ∈ C'₁
    · 
      rcases Finset.mem_image.mp hx₁C with ⟨v_raw, _, hv_raw_eq⟩
      have hv_raw_ne : v_raw ≠ u := fun h => hx₁_ne (hv_raw_eq ▸ congrArg vMap h)
      have hs₁_sub_tet : s₁ ⊆ zhTetFinset t_tet := hs₂_ss.1.trans hs₃_ss.1
      have hs₁_subC : s₁ ⊆ C'₁ := by
        rw [hs₁_eq, ← hv_raw_eq]
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> exact Finset.mem_image_of_mem vMap (Finset.mem_univ _)
      obtain ⟨τ_e, hτ_e, he_sub⟩ := hEdgeFull s₁ hs₁_card hs₁_subC ⟨t_tet, ht_tet, hs₁_sub_tet⟩
      have hu_in_τe : u ∈ ({τ_e.1, τ_e.2.1, τ_e.2.2} : Finset (Fin N₂)) := by
        have hvu_in : vMap u ∈ ({vMap τ_e.1, vMap τ_e.2.1, vMap τ_e.2.2} : Finset (Fin K'.n)) :=
          he_sub (by rw [hs₁_eq]; simp)
        simpa only [Finset.mem_insert, Finset.mem_singleton, hvMap_inj.eq_iff] using hvu_in
      have hv_in_τe : v_raw ∈ ({τ_e.1, τ_e.2.1, τ_e.2.2} : Finset (Fin N₂)) := by
        have hvv_in : vMap v_raw ∈ ({vMap τ_e.1, vMap τ_e.2.1, vMap τ_e.2.2} : Finset (Fin K'.n)) :=
          he_sub (by rw [hs₁_eq, ← hv_raw_eq]; simp)
        simpa only [Finset.mem_insert, Finset.mem_singleton, hvMap_inj.eq_iff] using hvv_in
      obtain ⟨idx_e, hτe_fan⟩ := hTriAtU τ_e hτ_e hu_in_τe
      rw [hτe_fan] at hv_in_τe
      have hi_ex : ∃ i : Fin (usOf u).length, (usOf u)[i.val]'i.isLt = v_raw := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in_τe
        rcases hv_in_τe with h_eq_u | h_cur | h_nxt
        · exact absurd h_eq_u hv_raw_ne
        · exact ⟨idx_e, h_cur.symm⟩
        · exact ⟨⟨(idx_e.val + 1) % (usOf u).length,
            Nat.mod_lt _ (Nat.zero_lt_of_lt idx_e.isLt)⟩, h_nxt.symm⟩
      obtain ⟨i, hi_eq⟩ := hi_ex
      let v := (usOf u)[i.val]'i.isLt
      have hv_x₁ : vMap v = x₁ := by dsimp [v]; rw [hi_eq, hv_raw_eq]
      have hs₁_uv : s₁ = {vMap u, vMap v} := by rw [hs₁_eq, hv_x₁]
      obtain ⟨w_out, hw_out_tet, hw_out_notC⟩ := Finset.not_subset.mp (hNotSubC t_tet ht_tet)
      have hw_out_sgn : σ'_side w_out = sgn :=
        hSgn w_out (Finset.mem_sdiff.mpr ⟨hw_out_tet, hw_out_notC⟩)
      have hv_mem : v ∈ usOf u := List.getElem_mem i.isLt
      rcases hEdgeChains v hv_mem with ⟨_, _, hw_len, _, _, _, ht_iff, _, ht_mid, _⟩
      have ht_in_chain : t_tet ∈ tChainOf v :=
        (ht_iff t_tet).mp ⟨ht_tet, hs₁_uv ▸ hs₁_sub_tet, ⟨w_out,
          Finset.mem_sdiff.mpr ⟨hw_out_tet, hw_out_notC⟩, hw_out_sgn⟩⟩
      let prev := (i.val + (usOf u).length - 1) % (usOf u).length
      let next := (i.val + 1) % (usOf u).length
      let y_R := (usOf u)[prev]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
      let y_L := (usOf u)[next]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
      let fullRim := fc1cEdgeRimSimps (vMap u) (vMap v) (tChainOf v) (wChainOf v)
      let m_cnt := (wChainOf v).length
      let rim_R := (fullRim.take (m_cnt + 1)).reverse
      let rim_L := fullRim.drop m_cnt
      obtain ⟨hm_pos, hw_len', hFR_len, _, hrimR_len, _, hrimL_len, hrimR_get, hrimL_get,
        ht0_eq, htL_eq, hEndR, hEndL, _, _⟩ := hChainAndRim i
      obtain ⟨_, hFR_even, hFR_odd⟩ :=
        hFullRimGet (vMap u) (vMap v) (tChainOf v) (wChainOf v) hw_len
      change 1 ≤ m_cnt at hm_pos
      change m_cnt + 1 = (tChainOf v).length at hw_len'
      change fullRim.length = 2 * m_cnt + 1 at hFR_len
      change rim_R.length = m_cnt + 1 at hrimR_len
      change rim_L.length = m_cnt + 1 at hrimL_len
      change ∀ idx : ℕ, ∀ h1 : idx < rim_R.length, ∀ h2 : m_cnt - idx < fullRim.length,
        rim_R[idx]'h1 = fullRim[m_cnt - idx]'h2 at hrimR_get
      change ∀ idx : ℕ, ∀ h1 : idx < rim_L.length, ∀ h2 : m_cnt + idx < fullRim.length,
        rim_L[idx]'h1 = fullRim[m_cnt + idx]'h2 at hrimL_get

      by_cases hx₂C : x₂ ∈ C'₁
      · 
        right; left
        refine ⟨i, hs₁_uv, ?_⟩
        rcases Finset.mem_image.mp hx₂C with ⟨y, _, hy_eq⟩
        have hy_ne_u : y ≠ u := fun h => hx₂_not (by rw [hs₁_eq, ← hy_eq, h]; simp)
        have hy_ne_v : y ≠ v := fun h => hx₂_not (by rw [hs₁_uv, ← hy_eq, h]; simp)
        have hs₂_uvy : s₂ = {vMap u, vMap v, vMap y} := by rw [hs₂_eq, hv_x₁, hy_eq]
        have hs₂_subC : s₂ ⊆ C'₁ := by
          rw [hs₂_uvy]
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> exact Finset.mem_image_of_mem vMap (Finset.mem_univ _)
        obtain ⟨τ₀, hτ₀, hf_eq⟩ := hFaceFull s₂ hs₂_card hs₂_subC ⟨t_tet, ht_tet, hs₃_ss.1⟩
        have hset3 : ({u, v, y} : Finset (Fin N₂)) = {τ₀.1, τ₀.2.1, τ₀.2.2} :=
          (hvMapSet3 u v y τ₀.1 τ₀.2.1 τ₀.2.2).mp (hs₂_uvy ▸ hf_eq)
        obtain ⟨idx₀, hτ₀_fan⟩ := hTriAtU τ₀ hτ₀ (by rw [← hset3]; simp)
        rw [hτ₀_fan] at hset3
        have hv_in_fan : v ∈ ({u, (usOf u)[idx₀.val]'idx₀.isLt,
            (usOf u)[(idx₀.val + 1) % (usOf u).length]'
              (Nat.mod_lt _ (Nat.zero_lt_of_lt idx₀.isLt))} : Finset (Fin N₂)) := by
          rw [← hset3]; simp
        have hy_in_fan : y ∈ ({u, (usOf u)[idx₀.val]'idx₀.isLt,
            (usOf u)[(idx₀.val + 1) % (usOf u).length]'
              (Nat.mod_lt _ (Nat.zero_lt_of_lt idx₀.isLt))} : Finset (Fin N₂)) := by
          rw [← hset3]; simp
        have hv_ne_u' : v ≠ u := fun h => hu_not (h ▸ hv_mem)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in_fan hy_in_fan
        rcases hv_in_fan with hvu_bad | hv_cur | hv_nxt
        · exact absurd hvu_bad hv_ne_u'
        · 
          have hidx_eq : idx₀.val = i.val := (hus_nd.getElem_inj_iff).mp hv_cur.symm
          have hy_eq_yL : y = y_L := by
            rcases hy_in_fan with hyu | hy_cur | hy_nxt
            · exact absurd hyu hy_ne_u
            · exact absurd (hy_cur.trans hv_cur.symm) hy_ne_v
            · rw [hy_nxt]; dsimp [y_L, next]; congr 1; rw [hidx_eq]
          right
          have hs₂_yL : s₂ = {vMap u, vMap v, vMap y_L} := by rw [hs₂_uvy, hy_eq_yL]
          refine ⟨hs₂_yL, ?_⟩
          obtain ⟨t_L, htL_mem, hlastL, htL_sgn, _, _, hssL_tet⟩ := hEndL
          obtain ⟨w_L, hwL_tet, hwL_notC⟩ := Finset.not_subset.mp (hNotSubC t_L htL_mem)
          have ht_eq : t_tet = t_L :=
            hUniqSideTet τ₀ hτ₀ t_tet ht_tet t_L htL_mem
              (hf_eq ▸ hs₃_ss.1) (hf_eq ▸ hs₂_yL ▸ hssL_tet.1)
              ⟨w_out, Finset.mem_sdiff.mpr ⟨hw_out_tet, hw_out_notC⟩, hw_out_sgn⟩
              ⟨w_L, Finset.mem_sdiff.mpr ⟨hwL_tet, hwL_notC⟩,
                htL_sgn w_L (Finset.mem_sdiff.mpr ⟨hwL_tet, hwL_notC⟩)⟩
          rw [ht_eq, hlastL]
        · 
          have hmod_eq : (idx₀.val + 1) % (usOf u).length = i.val :=
            (hus_nd.getElem_inj_iff).mp hv_nxt.symm
          have hprev_idx : prev = idx₀.val := by
            dsimp [prev]
            rw [← hmod_eq]
            exact hPrevNext idx₀.val idx₀.isLt
          have hy_eq_yR : y = y_R := by
            rcases hy_in_fan with hyu | hy_cur | hy_nxt
            · exact absurd hyu hy_ne_u
            · rw [hy_cur]; dsimp [y_R]; congr 1; exact hprev_idx.symm
            · exact absurd (hy_nxt.trans hv_nxt.symm) hy_ne_v
          left
          have hs₂_yR : s₂ = {vMap u, vMap v, vMap y_R} := by rw [hs₂_uvy, hy_eq_yR]
          refine ⟨hs₂_yR, ?_⟩
          obtain ⟨t_R, htR_mem, hlastR, htR_sgn, _, _, hssR_tet⟩ := hEndR
          obtain ⟨w_R, hwR_tet, hwR_notC⟩ := Finset.not_subset.mp (hNotSubC t_R htR_mem)
          have ht_eq : t_tet = t_R :=
            hUniqSideTet τ₀ hτ₀ t_tet ht_tet t_R htR_mem
              (hf_eq ▸ hs₃_ss.1) (hf_eq ▸ hs₂_yR ▸ hssR_tet.1)
              ⟨w_out, Finset.mem_sdiff.mpr ⟨hw_out_tet, hw_out_notC⟩, hw_out_sgn⟩
              ⟨w_R, Finset.mem_sdiff.mpr ⟨hwR_tet, hwR_notC⟩,
                htR_sgn w_R (Finset.mem_sdiff.mpr ⟨hwR_tet, hwR_notC⟩)⟩
          rw [ht_eq, hlastR]

      · 
        right; right
        refine ⟨i, hs₁_uv, ?_⟩
        change (∃ k_ch : ℕ, ∃ hk : k_ch < rim_R.length - 1,
            (rim_R[k_ch]'(by omega) = s₂ ∧ rim_R[k_ch + 1]'(by omega) = zhTetFinset t_tet) ∨
            (rim_R[k_ch]'(by omega) = zhTetFinset t_tet ∧ rim_R[k_ch + 1]'(by omega) = s₂)) ∨
          (∃ k_ch : ℕ, ∃ hk : k_ch < rim_L.length - 1,
            (rim_L[k_ch]'(by omega) = s₂ ∧ rim_L[k_ch + 1]'(by omega) = zhTetFinset t_tet) ∨
            (rim_L[k_ch]'(by omega) = zhTetFinset t_tet ∧ rim_L[k_ch + 1]'(by omega) = s₂))
        obtain ⟨a, ha_lt, ha_eq⟩ := List.mem_iff_getElem.mp ht_in_chain
        have hx₂_tet : x₂ ∈ zhTetFinset ((tChainOf v)[a]'ha_lt) := by
          rw [ha_eq]; exact hs₃_ss.1 hx₂_in
        have hs₂_uvw : s₂ = {vMap u, vMap v, x₂} := by rw [hs₂_eq, hv_x₁]
        have hFindJ : ∃ j : ℕ, ∃ hj : j < 2 * m_cnt,
            (fullRim[j]'(by omega) = s₂ ∧ fullRim[j + 1]'(by omega) = zhTetFinset t_tet) ∨
            (fullRim[j]'(by omega) = zhTetFinset t_tet ∧ fullRim[j + 1]'(by omega) = s₂) := by
          by_cases ha0 : a = 0
          · subst ha0
            have hw0 : 0 < m_cnt := by omega
            rw [ht0_eq ha_lt hw0] at hx₂_tet
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx₂_tet
            have hx₂_w0 : x₂ = (wChainOf v)[0]'hw0 := by
              rcases hx₂_tet with h1 | h2 | h3 | h_ok
              · exact absurd (h1.symm ▸ hvu_C) hx₂C
              · exact absurd (h2.symm ▸ Finset.mem_image_of_mem vMap (Finset.mem_univ v)) hx₂C
              · exact absurd (h3.symm ▸ Finset.mem_image_of_mem vMap (Finset.mem_univ y_R)) hx₂C
              · exact h_ok
            refine ⟨0, by omega, Or.inr ⟨?_, ?_⟩⟩
            · rw [← ha_eq]; exact hFR_even 0 ha_lt _
            · rw [hs₂_uvw, hx₂_w0]; exact hFR_odd 0 hw0 _
          · by_cases ha_end : a = m_cnt
            · have hL_bd : (tChainOf v).length - 1 < (tChainOf v).length := by omega
              have hwL_bd : m_cnt - 1 < m_cnt := by omega
              have ha_eqL : (tChainOf v)[a]'ha_lt =
                  (tChainOf v)[(tChainOf v).length - 1]'hL_bd := by congr 1; omega
              rw [ha_eqL, htL_eq hL_bd hwL_bd] at hx₂_tet
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx₂_tet
              have hx₂_wL : x₂ = (wChainOf v)[m_cnt - 1]'hwL_bd := by
                rcases hx₂_tet with h1 | h2 | h3 | h_ok
                · exact absurd (h1.symm ▸ hvu_C) hx₂C
                · exact absurd (h2.symm ▸ Finset.mem_image_of_mem vMap (Finset.mem_univ v)) hx₂C
                · exact absurd (h3.symm ▸ Finset.mem_image_of_mem vMap (Finset.mem_univ y_L)) hx₂C
                · exact h_ok
              refine ⟨2 * (m_cnt - 1) + 1, by omega, Or.inl ⟨?_, ?_⟩⟩
              · rw [hs₂_uvw, hx₂_wL]; exact hFR_odd (m_cnt - 1) hwL_bd _
              · rw [← ha_eq, ha_eqL]
                have hidx : fullRim[2 * (m_cnt - 1) + 1 + 1]'(by omega) =
                    fullRim[2 * ((tChainOf v).length - 1)]'(by omega) := by
                  congr 1; omega
                rw [hidx, hFR_even ((tChainOf v).length - 1) hL_bd]
            · let r : ℕ := a - 1
              have hr_lt : r + 1 < m_cnt := by omega
              have htr1 : r + 1 < (tChainOf v).length := by omega
              have ha_eqM : (tChainOf v)[a]'ha_lt = (tChainOf v)[r + 1]'htr1 := by congr 1; omega
              rw [ha_eqM, ht_mid r hr_lt htr1] at hx₂_tet
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx₂_tet
              rcases hx₂_tet with h1 | h2 | hx_r | hx_r1
              · exact absurd (h1.symm ▸ hvu_C) hx₂C
              · exact absurd (h2.symm ▸ Finset.mem_image_of_mem vMap (Finset.mem_univ v)) hx₂C
              · refine ⟨2 * r + 1, by omega, Or.inl ⟨?_, ?_⟩⟩
                · rw [hs₂_uvw, hx_r]; exact hFR_odd r (Nat.lt_of_succ_lt hr_lt) _
                · rw [← ha_eq, ha_eqM]
                  have hidx : fullRim[2 * r + 1 + 1]'(by omega) =
                      fullRim[2 * (r + 1)]'(by omega) := by
                    congr 1
                  rw [hidx, hFR_even (r + 1) htr1]
              · refine ⟨2 * (r + 1), by omega, Or.inr ⟨?_, ?_⟩⟩
                · rw [← ha_eq, ha_eqM]; exact hFR_even (r + 1) htr1 _
                · rw [hs₂_uvw, hx_r1]; exact hFR_odd (r + 1) hr_lt _
        obtain ⟨j, hj_lt, hj_pair⟩ := hFindJ
        by_cases hj_half : j < m_cnt
        · left
          let k_ch : ℕ := m_cnt - 1 - j
          have hk_ch_def : k_ch = m_cnt - 1 - j := rfl
          refine ⟨k_ch, by omega, ?_⟩
          have hr0 : rim_R[k_ch]'(by omega) = fullRim[j + 1]'(by omega) := by
            rw [hrimR_get k_ch (by omega) (by omega)]; congr 1; omega
          have hr1 : rim_R[k_ch + 1]'(by omega) = fullRim[j]'(by omega) := by
            rw [hrimR_get (k_ch + 1) (by omega) (by omega)]; congr 1; omega
          rw [hr0, hr1]
          rcases hj_pair with ⟨ha_s, hb_s⟩ | ⟨ha_s, hb_s⟩
          · exact Or.inr ⟨hb_s, ha_s⟩
          · exact Or.inl ⟨hb_s, ha_s⟩
        · right
          let k_ch : ℕ := j - m_cnt
          have hk_ch_def : k_ch = j - m_cnt := rfl
          refine ⟨k_ch, by omega, ?_⟩
          have hl0 : rim_L[k_ch]'(by omega) = fullRim[j]'(by omega) := by
            rw [hrimL_get k_ch (by omega) (by omega)]; congr 1; omega
          have hl1 : rim_L[k_ch + 1]'(by omega) = fullRim[j + 1]'(by omega) := by
            rw [hrimL_get (k_ch + 1) (by omega) (by omega)]; congr 1; omega
          rw [hl0, hl1]
          exact hj_pair

    · 
      left
      have hx₁_tet : x₁ ∈ zhTetFinset t_tet := hs₃_ss.1 (hs₂_ss.1 hx₁_in)
      exact ⟨x₁, hs₁_eq, hSgn x₁ (Finset.mem_sdiff.mpr ⟨hx₁_tet, hx₁C⟩)⟩
  clear hLinkPerm hPrimalTris hPrevNext hNextPrev hEdgeChains hFullRimGet hvMap_inj hNotSubC
    hEdgeFull hFaceFull hTriSides hSigPM hNoMix hTetsMapNd hTetCard4 hFaceMult hsgn_ne0 hvu_C
    hSwap23 hSwap34 hInsertFront hQuadOfTri hCyc3Props hSSub2 hSSub3 hSSub4 hNotSub3
    hEvenCycleDist hTriDist hTriAtU hvMapSet3 hUpgradeSgn hUniqSideTet hCupAtOne hCupWalls
    hEvalOnSector hSecFirst hSecGauge hMemDuIff

  
  
  
  have hWallHalfFwd : ∀ (e_edge f_tri : Finset (Fin K'.n))
      (rimHalf : List (Finset (Fin K'.n))), 2 ≤ rimHalf.length →
      ∀ r ∈ Set.Ioc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) r, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        let b_u := simpBarycenter K'.n {vMap u}
        let b_e := simpBarycenter K'.n e_edge
        let b_f := simpBarycenter K'.n f_tri
        let b_last := simpBarycenter K'.n (rimHalf.getLastD f_tri)
        let z := (1 - r) • b_u + r • fc1cEvalWallHalf e_edge f_tri rimHalf (t / r) s
        (∃ w₀ w₁ w₂ w₃ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ 0 ≤ w₃ ∧
          w₀ + w₁ + w₂ + w₃ = 1 ∧ z = w₀ • b_u + w₁ • b_e + w₂ • b_f + w₃ • b_last) ∨
        (∃ (k_ch : ℕ) (hk : k_ch < rimHalf.length - 1) (w₀ w₁ w₂ w₃ : ℝ),
          0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ 0 ≤ w₃ ∧ w₀ + w₁ + w₂ + w₃ = 1 ∧
          z = w₀ • b_u + w₁ • b_e +
              w₂ • simpBarycenter K'.n (rimHalf[k_ch]'(by omega)) +
              w₃ • simpBarycenter K'.n (rimHalf[k_ch + 1]'(by omega))) := by
    intro e_edge f_tri rimHalf hrim2 r ⟨hr0, hr1⟩ t ⟨ht0, htr⟩ s ⟨hs0, hs1⟩
      b_u b_e b_f b_last z
    let τ : ℝ := t / r
    have hr_ne : r ≠ 0 := ne_of_gt hr0
    have hrτ : r * τ = t := mul_div_cancel₀ t hr_ne
    have h1r : 0 ≤ 1 - r := by linarith
    by_cases h0 : max τ s ≤ 0
    · left
      refine ⟨1 - r, r, 0, 0, h1r, hr0.le, le_rfl, le_rfl, by ring, ?_⟩
      dsimp [z, τ]
      rw [(hWallHalfBranches e_edge f_tri rimHalf (t / r) s).1 h0]
      simp [b_e]
    · by_cases hsτ : s ≤ τ
      · right
        have hτ_pos : 0 < τ := by
          have hm : 0 < max τ s := not_le.mp h0
          rwa [max_eq_left hsτ] at hm
        have hu_ch : s / τ ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg hs0 hτ_pos.le, (div_le_one hτ_pos).mpr hsτ⟩
        let rimVecs := rimHalf.map (simpBarycenter K'.n)
        have hrv_len : rimVecs.length = rimHalf.length := List.length_map _
        obtain ⟨k_ch, hk_ch, α, ⟨hα0, hα1⟩, _, hch_eq⟩ :=
          (hInterpSeg rimVecs (by omega)).2 (s / τ) hu_ch
        have hk_rh : k_ch < rimHalf.length - 1 := by omega
        refine ⟨k_ch, hk_rh, 1 - r, r - t, t * (1 - α), t * α,
          h1r, by linarith, mul_nonneg ht0 (by linarith), mul_nonneg ht0 hα0, by ring, ?_⟩
        dsimp [z, τ]
        rw [(hWallHalfBranches e_edge f_tri rimHalf (t / r) s).2.1 h0 hsτ]
        change (1 - r) • b_u + r • ((1 - τ) • b_e + τ • fc1cInterpChain rimVecs (s / τ)) = _
        rw [hch_eq]
        have hget0 : rimVecs[k_ch]'(by omega) =
            simpBarycenter K'.n (rimHalf[k_ch]'(by omega)) := List.getElem_map _
        have hget1 : rimVecs[k_ch + 1]'(by omega) =
            simpBarycenter K'.n (rimHalf[k_ch + 1]'(by omega)) := List.getElem_map _
        rw [hget0, hget1]
        have hc1 : r * (1 - τ) = r - t := by nlinarith [hrτ]
        have hc2 : r * (τ * (1 - α)) = t * (1 - α) := by nlinarith [hrτ]
        have hc3 : r * (τ * α) = t * α := by nlinarith [hrτ]
        simp only [smul_add, smul_smul, hc1, hc2, hc3]
        abel
      · left
        have hτs : τ < s := not_le.mp hsτ
        have hrs_ge : t ≤ r * s := by
          calc t = r * τ := hrτ.symm
            _ ≤ r * s := mul_le_mul_of_nonneg_left hτs.le hr0.le
        refine ⟨1 - r, r * (1 - s), r * s - t, t,
          h1r, mul_nonneg hr0.le (by linarith), by linarith, ht0, by ring, ?_⟩
        dsimp [z, τ]
        rw [(hWallHalfBranches e_edge f_tri rimHalf (t / r) s).2.2 h0 hsτ]
        have hc2 : r * (s - t / r) = r * s - t := by nlinarith [hrτ]
        have hc3 : r * (t / r) = t := hrτ
        simp only [smul_add, smul_smul, hc2, hc3]
        abel

  have hWallHalfCornerPre : ∀ (e_edge f_tri : Finset (Fin K'.n))
      (rimHalf : List (Finset (Fin K'.n))), 2 ≤ rimHalf.length →
      ∀ b₀ b₁ b₂ b₃ : ℝ, 0 ≤ b₀ → 0 ≤ b₁ → 0 ≤ b₂ → 0 ≤ b₃ →
        b₀ + b₁ + b₂ + b₃ = 1 → 0 < b₁ + b₂ + b₃ →
        let r := b₁ + b₂ + b₃
        ∃ t ∈ Set.Icc (0 : ℝ) r, ∃ s ∈ Set.Icc (0 : ℝ) 1,
          (1 - r) • simpBarycenter K'.n {vMap u} +
            r • fc1cEvalWallHalf e_edge f_tri rimHalf (t / r) s =
          b₀ • simpBarycenter K'.n {vMap u} +
            b₁ • simpBarycenter K'.n e_edge +
            b₂ • simpBarycenter K'.n f_tri +
            b₃ • simpBarycenter K'.n (rimHalf.getLastD f_tri) := by
    intro e_edge f_tri rimHalf hrim2 b₀ b₁ b₂ b₃ _hb₀ _hb₁ hb₂ hb₃ hbs hr_pos r
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    have hb₀_eq : 1 - r = b₀ := by dsimp [r]; linarith
    let t : ℝ := b₃
    let s : ℝ := (b₂ + b₃) / r
    refine ⟨t, ⟨hb₃, by dsimp [t, r]; linarith⟩, s,
      ⟨div_nonneg (by linarith) hr_pos.le, (div_le_one hr_pos).mpr (by linarith)⟩, ?_⟩
    rcases eq_or_lt_of_le hb₂ with rfl | hb₂_pos
    · rcases eq_or_lt_of_le hb₃ with rfl | hb₃_pos
      · have h0 : max (t / r) s ≤ 0 := by
          dsimp [t, s]; simp
        rw [(hWallHalfBranches e_edge f_tri rimHalf (t / r) s).1 h0, hb₀_eq]
        have hr_b1 : r = b₁ := by dsimp [r]; ring
        rw [hr_b1]
        simp
      · have hs_eq_τ : s = t / r := by dsimp [s, t]; rw [zero_add]
        have hτ_pos : 0 < t / r := div_pos hb₃_pos hr_pos
        have hnot0 : ¬ (max (t / r) s ≤ 0) :=
          not_le.mpr (lt_of_lt_of_le hτ_pos (le_max_left _ _))
        have hsτ : s ≤ t / r := le_of_eq hs_eq_τ
        rw [(hWallHalfBranches e_edge f_tri rimHalf (t / r) s).2.1 hnot0 hsτ]
        have hdiv1 : s / (t / r) = 1 := by rw [hs_eq_τ, div_self (ne_of_gt hτ_pos)]
        rw [hdiv1]
        let rimVecs := rimHalf.map (simpBarycenter K'.n)
        have hrv_len : rimVecs.length = rimHalf.length := List.length_map _
        let k_last : ℕ := rimHalf.length - 2
        have hk_lt : k_last < rimVecs.length - 1 := by omega
        have hn_ne : ((rimVecs.length - 1 : ℕ) : ℝ) ≠ 0 :=
          ne_of_gt (Nat.cast_pos.mpr (by omega))
        have h1_frac : (((k_last : ℝ) + 1) / ((rimVecs.length - 1 : ℕ) : ℝ)) = 1 := by
          have hnum : (k_last : ℝ) + 1 = ((rimVecs.length - 1 : ℕ) : ℝ) := by
            exact_mod_cast (show k_last + 1 = rimVecs.length - 1 by omega)
          rw [hnum, div_self hn_ne]
        have hch1 : fc1cInterpChain rimVecs 1 =
            simpBarycenter K'.n (rimHalf.getLastD f_tri) := by
          rw [← h1_frac, (hInterpSeg rimVecs (by omega)).1 k_last hk_lt 1 ⟨zero_le_one, le_rfl⟩]
          simp only [sub_self, zero_smul, one_smul, zero_add]
          rw [List.getElem_map, hGetLastD rimHalf f_tri (by omega)]
          congr 2
          omega
        change (1 - r) • simpBarycenter K'.n {vMap u} +
          r • ((1 - t / r) • simpBarycenter K'.n e_edge +
            (t / r) • fc1cInterpChain rimVecs 1) = _
        rw [hch1, hb₀_eq]
        have hc1 : r * (1 - t / r) = b₁ := by
          rw [mul_sub, mul_one, mul_div_cancel₀ _ hr_ne]; dsimp [t, r]; ring
        have hc3 : r * (t / r) = b₃ := mul_div_cancel₀ b₃ hr_ne
        simp only [smul_add, smul_smul, hc1, hc3, zero_smul, add_zero]
        abel
    · have hs_pos : 0 < s := div_pos (by linarith) hr_pos
      have hnot0 : ¬ (max (t / r) s ≤ 0) :=
        not_le.mpr (lt_of_lt_of_le hs_pos (le_max_right _ _))
      have hτ_lt_s : t / r < s := div_lt_div_of_pos_right (by dsimp [t]; linarith) hr_pos
      have hnot_le : ¬ (s ≤ t / r) := not_le.mpr hτ_lt_s
      rw [(hWallHalfBranches e_edge f_tri rimHalf (t / r) s).2.2 hnot0 hnot_le, hb₀_eq]
      have hc1 : r * (1 - s) = b₁ := by
        dsimp [s]; rw [mul_sub, mul_one, mul_div_cancel₀ _ hr_ne]; dsimp [r]; ring
      have hc2 : r * (s - t / r) = b₂ := by
        dsimp [s]; rw [mul_sub, mul_div_cancel₀ _ hr_ne, mul_div_cancel₀ _ hr_ne]; dsimp [t]; ring
      have hc3 : r * (t / r) = b₃ := mul_div_cancel₀ b₃ hr_ne
      simp only [smul_add, smul_smul, hc1, hc2, hc3]
      abel

  have hWallHalfSegPre : ∀ (e_edge f_tri : Finset (Fin K'.n))
      (rimHalf : List (Finset (Fin K'.n))), 2 ≤ rimHalf.length →
      ∀ (k_ch : ℕ) (hk : k_ch < rimHalf.length - 1) (b₀ b₁ d₀ d₁ : ℝ),
        0 ≤ b₀ → 0 ≤ b₁ → 0 ≤ d₀ → 0 ≤ d₁ →
        b₀ + b₁ + d₀ + d₁ = 1 → 0 < b₁ + d₀ + d₁ →
        let r := b₁ + d₀ + d₁
        ∃ t ∈ Set.Icc (0 : ℝ) r, ∃ s ∈ Set.Icc (0 : ℝ) 1,
          (1 - r) • simpBarycenter K'.n {vMap u} +
            r • fc1cEvalWallHalf e_edge f_tri rimHalf (t / r) s =
          b₀ • simpBarycenter K'.n {vMap u} +
            b₁ • simpBarycenter K'.n e_edge +
            d₀ • simpBarycenter K'.n (rimHalf[k_ch]'(by omega)) +
            d₁ • simpBarycenter K'.n (rimHalf[k_ch + 1]'(by omega)) := by
    intro e_edge f_tri rimHalf hrim2 k_ch hk b₀ b₁ d₀ d₁ _hb₀ _hb₁ hd₀ hd₁ hbs hr_pos r
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    have hb₀_eq : 1 - r = b₀ := by dsimp [r]; linarith
    rcases eq_or_lt_of_le (add_nonneg hd₀ hd₁) with ht0_eq | ht_pos
    · have hd₀0 : d₀ = 0 := by linarith
      have hd₁0 : d₁ = 0 := by linarith
      refine ⟨0, ⟨le_rfl, hr_pos.le⟩, 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      have h0 : max ((0 : ℝ) / r) 0 ≤ 0 := by simp
      rw [(hWallHalfBranches e_edge f_tri rimHalf ((0 : ℝ) / r) 0).1 h0, hb₀_eq, hd₀0, hd₁0]
      have hr_b1 : r = b₁ := by dsimp [r]; linarith
      rw [hr_b1]
      simp
    · let t_ht : ℝ := d₀ + d₁
      have ht_ne : t_ht ≠ 0 := ne_of_gt ht_pos
      let τ : ℝ := t_ht / r
      have hτ_pos : 0 < τ := div_pos ht_pos hr_pos
      have hτ_le1 : τ ≤ 1 := (div_le_one hr_pos).mpr (by dsimp [t_ht, r]; linarith)
      let α : ℝ := d₁ / t_ht
      have hα_mem : α ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hd₁ ht_pos.le, (div_le_one ht_pos).mpr (by linarith)⟩
      let rimVecs := rimHalf.map (simpBarycenter K'.n)
      have hrv_len : rimVecs.length = rimHalf.length := List.length_map _
      let n_seg : ℕ := rimVecs.length - 1
      have hn_pos : (0 : ℝ) < (n_seg : ℝ) := Nat.cast_pos.mpr (by omega)
      let u_ch : ℝ := ((k_ch : ℝ) + α) / (n_seg : ℝ)
      have hk_le_n : (k_ch : ℝ) + 1 ≤ (n_seg : ℝ) := by
        exact_mod_cast (show k_ch + 1 ≤ n_seg by omega)
      have hu_ch_mem : u_ch ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k_ch, hα_mem.1]) hn_pos.le,
         (div_le_one hn_pos).mpr (by linarith [hα_mem.2])⟩
      let s : ℝ := τ * u_ch
      have hs_le_τ : s ≤ τ := by
        calc τ * u_ch ≤ τ * 1 := mul_le_mul_of_nonneg_left hu_ch_mem.2 hτ_pos.le
          _ = τ := mul_one τ
      have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg hτ_pos.le hu_ch_mem.1, le_trans hs_le_τ hτ_le1⟩
      refine ⟨t_ht, ⟨ht_pos.le, by dsimp [t_ht, r]; linarith⟩, s, hs_mem, ?_⟩
      have hnot0 : ¬ (max (t_ht / r) s ≤ 0) :=
        not_le.mpr (lt_of_lt_of_le hτ_pos (le_max_left _ _))
      rw [(hWallHalfBranches e_edge f_tri rimHalf (t_ht / r) s).2.1 hnot0 hs_le_τ]
      have hs_div : s / (t_ht / r) = u_ch := mul_div_cancel_left₀ u_ch (ne_of_gt hτ_pos)
      change (1 - r) • simpBarycenter K'.n {vMap u} +
        r • ((1 - t_ht / r) • simpBarycenter K'.n e_edge +
          (t_ht / r) • fc1cInterpChain rimVecs (s / (t_ht / r))) = _
      rw [hs_div]
      have hch_ev := (hInterpSeg rimVecs (by omega)).1 k_ch (by omega) α hα_mem
      change fc1cInterpChain rimVecs u_ch = _ at hch_ev
      rw [hch_ev, List.getElem_map, List.getElem_map, hb₀_eq]
      have hc1 : r * (1 - t_ht / r) = b₁ := by
        rw [mul_sub, mul_one, mul_div_cancel₀ _ hr_ne]; dsimp [t_ht, r]; ring
      have hc2 : r * ((t_ht / r) * (1 - α)) = d₀ := by
        rw [← mul_assoc, mul_div_cancel₀ _ hr_ne]; dsimp [α]
        rw [mul_sub, mul_one, mul_div_cancel₀ _ ht_ne]; dsimp [t_ht]; ring
      have hc3 : r * ((t_ht / r) * α) = d₁ := by
        rw [← mul_assoc, mul_div_cancel₀ _ hr_ne]; exact mul_div_cancel₀ d₁ ht_ne
      simp only [smul_add, smul_smul, hc1, hc2, hc3]
      abel

  
  
  
  apply Set.Subset.antisymm
  · 
    rintro _ ⟨x, ⟨⟨hx0_nn, hx0_le1⟩, hq_in⟩, rfl⟩
    let t := x 0
    let q := (x 1, x 2)
    let r := fc1cDualGauge (pFund u) Q_u q
    obtain ⟨hr_nn, hr_le1⟩ := (hStarIff q).mp hq_in
    have hx_eq : x = fc1cMkSlabPt t q := (hSlabEta x).symm
    rw [hx_eq]
    by_cases hr_le : r ≤ t
    · rcases eq_or_lt_of_le hx0_nn with ht0 | ht_pos
      · 
        have hmax0 : max t r ≤ 0 := max_le (by linarith) (by linarith)
        rw [(hCupBranches t q).1 hmax0]
        obtain ⟨w₀, s₂, t_tet, c₁, c₂, c₃, ht_tet, _hw₀, hSgn, hss1, hss2, hss3,
          _, _, _, _, _⟩ := hLidFlags (pFund u) hP0InDu.1
        refine ⟨{vMap u, w₀}, s₂, t_tet, ht_tet, hSgn, hss1, hss2, hss3, ?_⟩
        exact (hConv4Iff _ _ _ _ _).mpr
          ⟨1, 0, 0, 0, zero_le_one, le_rfl, le_rfl, le_rfl, by norm_num, by simp⟩
      · 
        obtain ⟨hq_lid, hEv⟩ := hLidFwd t ⟨ht_pos, hx0_le1⟩ q hq_in hr_le
        rw [hEv]
        obtain ⟨w₀, s₂, t_tet, c₁, c₂, c₃, ht_tet, _hw₀, hSgn, hss1, hss2, hss3,
          hc₁, hc₂, hc₃, hcsum, hPsi_eq⟩ := hLidFlags _ hq_lid
        rw [hPsi_eq]
        refine ⟨{vMap u, w₀}, s₂, t_tet, ht_tet, hSgn, hss1, hss2, hss3, ?_⟩
        refine (hConv4Iff _ _ _ _ _).mpr ⟨1 - t, t * c₁, t * c₂, t * c₃,
          by linarith, mul_nonneg ht_pos.le hc₁, mul_nonneg ht_pos.le hc₂,
          mul_nonneg ht_pos.le hc₃, by nlinarith, ?_⟩
        simp only [smul_add, smul_smul]
        abel
    · 
      have ht_lt : t < r := not_le.mp hr_le
      have hr_pos : 0 < r := lt_of_le_of_lt hx0_nn ht_lt
      obtain ⟨i, s, hs, hq_or⟩ := hPolar q hq_in hr_pos
      let prev := (i.val + (usOf u).length - 1) % (usOf u).length
      let next := (i.val + 1) % (usOf u).length
      let v := (usOf u)[i.val]'i.isLt
      let y_R := (usOf u)[prev]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
      let y_L := (usOf u)[next]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
      let fullRim := fc1cEdgeRimSimps (vMap u) (vMap v) (tChainOf v) (wChainOf v)
      let m_cnt := (wChainOf v).length
      let rim_R := (fullRim.take (m_cnt + 1)).reverse
      let rim_L := fullRim.drop m_cnt
      obtain ⟨_, _, _, hrimR2, _, hrimL2, _, _, _, _, _, hEndR, hEndL, hAdjR, hAdjL⟩ :=
        hChainAndRim i
      rcases hq_or with hqR | hqL
      · 
        have hEv := ((hWallEval i r ⟨hr_pos, hr_le1⟩ t ⟨hx0_nn, ht_lt.le⟩ s hs).1).2
        change Ψ_cup (fc1cMkSlabPt t _) = _ at hEv
        rw [hqR, hEv]
        rcases hWallHalfFwd {vMap u, vMap v} {vMap u, vMap v, vMap y_R} rim_R hrimR2
            r ⟨hr_pos, hr_le1⟩ t ⟨hx0_nn, ht_lt.le⟩ s hs with
          ⟨w₀, w₁, w₂, w₃, hw₀, hw₁, hw₂, hw₃, hws, hz_eq⟩ |
          ⟨k_ch, hk_ch, w₀, w₁, w₂, w₃, hw₀, hw₁, hw₂, hw₃, hws, hz_eq⟩
        · obtain ⟨t_R, htR_mem, hlastR, htR_sgn, h1, h2, h3⟩ := hEndR
          rw [hz_eq, hlastR]
          exact ⟨{vMap u, vMap v}, {vMap u, vMap v, vMap y_R}, t_R, htR_mem, htR_sgn,
            h1, h2, h3, (hConv4Iff _ _ _ _ _).mpr ⟨w₀, w₁, w₂, w₃, hw₀, hw₁, hw₂, hw₃, hws, rfl⟩⟩
        · obtain ⟨s₂, t_a, ht_a, hsgn_a, h1, h2, h3, hpair⟩ := hAdjR k_ch hk_ch
          refine ⟨{vMap u, vMap v}, s₂, t_a, ht_a, hsgn_a, h1, h2, h3, ?_⟩
          rcases hpair with ⟨hp0, hp1⟩ | ⟨hp0, hp1⟩
          · rw [hz_eq, hp0, hp1]
            exact (hConv4Iff _ _ _ _ _).mpr ⟨w₀, w₁, w₂, w₃, hw₀, hw₁, hw₂, hw₃, hws, rfl⟩
          · rw [hz_eq, hp0, hp1]
            exact (hConv4Iff _ _ _ _ _).mpr
              ⟨w₀, w₁, w₃, w₂, hw₀, hw₁, hw₃, hw₂, by linarith, by abel⟩
      · 
        have hEv := ((hWallEval i r ⟨hr_pos, hr_le1⟩ t ⟨hx0_nn, ht_lt.le⟩ s hs).2).2
        change Ψ_cup (fc1cMkSlabPt t _) = _ at hEv
        rw [hqL, hEv]
        rcases hWallHalfFwd {vMap u, vMap v} {vMap u, vMap v, vMap y_L} rim_L hrimL2
            r ⟨hr_pos, hr_le1⟩ t ⟨hx0_nn, ht_lt.le⟩ s hs with
          ⟨w₀, w₁, w₂, w₃, hw₀, hw₁, hw₂, hw₃, hws, hz_eq⟩ |
          ⟨k_ch, hk_ch, w₀, w₁, w₂, w₃, hw₀, hw₁, hw₂, hw₃, hws, hz_eq⟩
        · obtain ⟨t_L, htL_mem, hlastL, htL_sgn, h1, h2, h3⟩ := hEndL
          rw [hz_eq, hlastL]
          exact ⟨{vMap u, vMap v}, {vMap u, vMap v, vMap y_L}, t_L, htL_mem, htL_sgn,
            h1, h2, h3, (hConv4Iff _ _ _ _ _).mpr ⟨w₀, w₁, w₂, w₃, hw₀, hw₁, hw₂, hw₃, hws, rfl⟩⟩
        · obtain ⟨s₂, t_a, ht_a, hsgn_a, h1, h2, h3, hpair⟩ := hAdjL k_ch hk_ch
          refine ⟨{vMap u, vMap v}, s₂, t_a, ht_a, hsgn_a, h1, h2, h3, ?_⟩
          rcases hpair with ⟨hp0, hp1⟩ | ⟨hp0, hp1⟩
          · rw [hz_eq, hp0, hp1]
            exact (hConv4Iff _ _ _ _ _).mpr ⟨w₀, w₁, w₂, w₃, hw₀, hw₁, hw₂, hw₃, hws, rfl⟩
          · rw [hz_eq, hp0, hp1]
            exact (hConv4Iff _ _ _ _ _).mpr
              ⟨w₀, w₁, w₃, w₂, hw₀, hw₁, hw₃, hw₂, by linarith, by abel⟩

  · 
    rintro z ⟨s₁, s₂, t_tet, ht_tet, hSgn, hs₁_ss, hs₂_ss, hs₃_ss, hz_hull⟩
    obtain ⟨b₀, b₁, b₂, b₃, hb₀, hb₁, hb₂, hb₃, hbs, rfl⟩ :=
      (hConv4Iff _ _ _ _ z).mp hz_hull
    let r : ℝ := b₁ + b₂ + b₃
    have hr_nn : 0 ≤ r := add_nonneg (add_nonneg hb₁ hb₂) hb₃
    have hr_le1 : r ≤ 1 := by dsimp [r]; linarith
    rcases eq_or_lt_of_le hr_nn with hr0 | hr_pos
    · 
      have hb₁0 : b₁ = 0 := by dsimp [r] at hr0; linarith
      have hb₂0 : b₂ = 0 := by dsimp [r] at hr0; linarith
      have hb₃0 : b₃ = 0 := by dsimp [r] at hr0; linarith
      have hb₀1 : b₀ = 1 := by linarith
      refine ⟨fc1cMkSlabPt 0 (pFund u), hApexInCyl.1, ?_⟩
      rw [hApexInCyl.2, hb₀1, hb₁0, hb₂0, hb₃0]
      simp
    · 
      rcases hTrichotomy s₁ s₂ t_tet ht_tet hSgn hs₁_ss hs₂_ss hs₃_ss with
        ⟨w₀, rfl, hw₀_sgn⟩ | ⟨i, rfl, hCorner⟩ | ⟨i, rfl, hSeg⟩
      · 
        have hr_ne : r ≠ 0 := ne_of_gt hr_pos
        let z_lid : Fin K'.n → ℝ :=
          (b₁ / r) • simpBarycenter K'.n {vMap u, w₀} +
          (b₂ / r) • simpBarycenter K'.n s₂ +
          (b₃ / r) • simpBarycenter K'.n (zhTetFinset t_tet)
        have hz_lid_mem : z_lid ∈ fc1cLocalLidSet K' σ'_side vMap u b := by
          refine ⟨w₀, s₂, t_tet, ht_tet, hw₀_sgn, hs₂_ss, hs₃_ss, ?_⟩
          refine (hConv3Iff _ _ _ z_lid).mpr ⟨b₁ / r, b₂ / r, b₃ / r,
            div_nonneg hb₁ hr_pos.le, div_nonneg hb₂ hr_pos.le, div_nonneg hb₃ hr_pos.le,
            ?_, rfl⟩
          dsimp [r]
          rw [← add_div, ← add_div, div_self hr_ne]
        rw [← hLidImg] at hz_lid_mem
        rcases hz_lid_mem with ⟨q_lid, hq_lid, hPsi_qlid⟩
        obtain ⟨hCyl_pre, hEv_pre⟩ := hLidInv r ⟨hr_pos, hr_le1⟩ q_lid hq_lid
        refine ⟨_, hCyl_pre, ?_⟩
        rw [hEv_pre, hPsi_qlid]
        dsimp [z_lid]
        have hb₀_eq : 1 - r = b₀ := by dsimp [r]; linarith
        rw [hb₀_eq, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
            mul_div_cancel₀ _ hr_ne, mul_div_cancel₀ _ hr_ne, mul_div_cancel₀ _ hr_ne]
        abel
      · 
        obtain ⟨_, _, _, hrimR2, _, hrimL2, _, _, _, _, _, _, _, _, _⟩ := hChainAndRim i
        rcases hCorner with ⟨rfl, htetR⟩ | ⟨rfl, htetL⟩
        · obtain ⟨t, ht, s, hs, hPre⟩ :=
            hWallHalfCornerPre {vMap u, vMap ((usOf u)[i.val]'i.isLt)}
              {vMap u, vMap ((usOf u)[i.val]'i.isLt),
               vMap ((usOf u)[(i.val + (usOf u).length - 1) % (usOf u).length]'
                 (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))}
              _ hrimR2 b₀ b₁ b₂ b₃ hb₀ hb₁ hb₂ hb₃ hbs hr_pos
          obtain ⟨hCyl_pre, hEv_pre⟩ := (hWallEval i r ⟨hr_pos, hr_le1⟩ t ht s hs).1
          refine ⟨_, hCyl_pre, ?_⟩
          rw [hEv_pre, htetR]
          exact hPre
        · obtain ⟨t, ht, s, hs, hPre⟩ :=
            hWallHalfCornerPre {vMap u, vMap ((usOf u)[i.val]'i.isLt)}
              {vMap u, vMap ((usOf u)[i.val]'i.isLt),
               vMap ((usOf u)[(i.val + 1) % (usOf u).length]'
                 (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))}
              _ hrimL2 b₀ b₁ b₂ b₃ hb₀ hb₁ hb₂ hb₃ hbs hr_pos
          obtain ⟨hCyl_pre, hEv_pre⟩ := (hWallEval i r ⟨hr_pos, hr_le1⟩ t ht s hs).2
          refine ⟨_, hCyl_pre, ?_⟩
          rw [hEv_pre, htetL]
          exact hPre
      · 
        obtain ⟨_, _, _, hrimR2, _, hrimL2, _, _, _, _, _, _, _, _, _⟩ := hChainAndRim i
        rcases hSeg with ⟨k_ch, hk_ch, hpairR⟩ | ⟨k_ch, hk_ch, hpairL⟩
        · rcases hpairR with ⟨hp0, hp1⟩ | ⟨hp0, hp1⟩
          · obtain ⟨t, ht, s, hs, hPre⟩ :=
              hWallHalfSegPre {vMap u, vMap ((usOf u)[i.val]'i.isLt)}
                {vMap u, vMap ((usOf u)[i.val]'i.isLt),
                 vMap ((usOf u)[(i.val + (usOf u).length - 1) % (usOf u).length]'
                   (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))}
                _ hrimR2 k_ch hk_ch b₀ b₁ b₂ b₃ hb₀ hb₁ hb₂ hb₃ hbs hr_pos
            obtain ⟨hCyl_pre, hEv_pre⟩ := (hWallEval i r ⟨hr_pos, hr_le1⟩ t ht s hs).1
            refine ⟨_, hCyl_pre, ?_⟩
            rw [hEv_pre, hPre, hp0, hp1]
          · have hr_pos' : 0 < b₁ + b₃ + b₂ := by dsimp [r] at hr_pos; linarith
            have hbs' : b₀ + b₁ + b₃ + b₂ = 1 := by linarith
            obtain ⟨t, ht, s, hs, hPre⟩ :=
              hWallHalfSegPre {vMap u, vMap ((usOf u)[i.val]'i.isLt)}
                {vMap u, vMap ((usOf u)[i.val]'i.isLt),
                 vMap ((usOf u)[(i.val + (usOf u).length - 1) % (usOf u).length]'
                   (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))}
                _ hrimR2 k_ch hk_ch b₀ b₁ b₃ b₂ hb₀ hb₁ hb₃ hb₂ hbs' hr_pos'
            have hr_eq : b₁ + b₃ + b₂ = r := by dsimp [r]; ring
            rw [hr_eq] at ht hPre
            obtain ⟨hCyl_pre, hEv_pre⟩ := (hWallEval i r ⟨hr_pos, hr_le1⟩ t ht s hs).1
            refine ⟨_, hCyl_pre, ?_⟩
            rw [hEv_pre, hPre, hp0, hp1]
            abel
        · rcases hpairL with ⟨hp0, hp1⟩ | ⟨hp0, hp1⟩
          · obtain ⟨t, ht, s, hs, hPre⟩ :=
              hWallHalfSegPre {vMap u, vMap ((usOf u)[i.val]'i.isLt)}
                {vMap u, vMap ((usOf u)[i.val]'i.isLt),
                 vMap ((usOf u)[(i.val + 1) % (usOf u).length]'
                   (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))}
                _ hrimL2 k_ch hk_ch b₀ b₁ b₂ b₃ hb₀ hb₁ hb₂ hb₃ hbs hr_pos
            obtain ⟨hCyl_pre, hEv_pre⟩ := (hWallEval i r ⟨hr_pos, hr_le1⟩ t ht s hs).2
            refine ⟨_, hCyl_pre, ?_⟩
            rw [hEv_pre, hPre, hp0, hp1]
          · have hr_pos' : 0 < b₁ + b₃ + b₂ := by dsimp [r] at hr_pos; linarith
            have hbs' : b₀ + b₁ + b₃ + b₂ = 1 := by linarith
            obtain ⟨t, ht, s, hs, hPre⟩ :=
              hWallHalfSegPre {vMap u, vMap ((usOf u)[i.val]'i.isLt)}
                {vMap u, vMap ((usOf u)[i.val]'i.isLt),
                 vMap ((usOf u)[(i.val + 1) % (usOf u).length]'
                   (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))}
                _ hrimL2 k_ch hk_ch b₀ b₁ b₃ b₂ hb₀ hb₁ hb₃ hb₂ hbs' hr_pos'
            have hr_eq : b₁ + b₃ + b₂ = r := by dsimp [r]; ring
            rw [hr_eq] at ht hPre
            obtain ⟨hCyl_pre, hEv_pre⟩ := (hWallEval i r ⟨hr_pos, hr_le1⟩ t ht s hs).2
            refine ⟨_, hCyl_pre, ?_⟩
            rw [hEv_pre, hPre, hp0, hp1]
            abel


theorem fc1c_lid_tie_arc_of_rim_param {n_amb : ℕ} (K' : ZHCombMan3)
    (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin n_amb → ℝ))
    (σ'_side : Fin K'.n → ℤ)
    (N₂ : ℕ) (tris₂ : List (CombTri N₂))
    (vMap : Fin N₂ → Fin K'.n)
    (pFund : Fin N₂ → ℝ × ℝ) (sh₁ sh₂ : CombTri N₂ → ℤ × ℤ)
    (usOf : Fin N₂ → List (Fin N₂))
    (shOf : (u : Fin N₂) → Fin (usOf u).length → ℤ × ℤ)
    (u : Fin N₂) (b : Bool)
    (tChainOf : Fin N₂ → List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n))
    (wChainOf : Fin N₂ → List (Fin K'.n))
    (cyc_lid : List (Fin (fc1cSdCard K')))
    (lidTris2D : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (Φ_star : ℝ × ℝ → (Fin (fc1cSdCard K') → ℝ)) :
    let Q_u := List.ofFn (fun i : Fin (usOf u).length =>
      fc1tAddZ2 (pFund ((usOf u)[i.val]'i.isLt)) (shOf u i))
    let mOf : Fin Q_u.length → ℕ := fun i =>
      (wChainOf ((usOf u)[i.val]'(Nat.lt_of_lt_of_eq i.isLt List.length_ofFn))).length
    let P_rim := fc1cwRimVerts2D (pFund u) Q_u mOf
    let D_u := fc1cDualStarSet (pFund u) Q_u
    IsFC1TTwoSidedTorusInMan3 K' ι_K' σ'_side N₂ tris₂ vMap →
    IsFC1CPeriodicDualStarSys tris₂ pFund sh₁ sh₂ usOf shOf →
    (∀ v ∈ usOf u, IsFC1CEdgeLinkChain K' σ'_side N₂ tris₂ vMap u v b (tChainOf v) (wChainOf v)) →
    (∀ i : Fin (usOf u).length,
      ∀ hL : (tChainOf ((usOf u)[i.val]'i.isLt)).length - 1 <
             (tChainOf ((usOf u)[i.val]'i.isLt)).length,
      ∀ h0 : 0 < (tChainOf ((usOf u)[(i.val + 1) % (usOf u).length]'
        (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))).length,
      zhTetFinset ((tChainOf ((usOf u)[i.val]'i.isLt))[(tChainOf ((usOf u)[i.val]'i.isLt)).length - 1]'hL) =
        zhTetFinset ((tChainOf ((usOf u)[(i.val + 1) % (usOf u).length]'
          (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))[0]'h0)) →
    (cyc_lid.map (fun j => ((fc1cSdEquiv K').symm j).1)) =
      (List.finRange (usOf u).length).flatMap (fun i =>
        let v := (usOf u)[i.val]'i.isLt
        (fc1cEdgeRimSimps (vMap u) (vMap v) (tChainOf v) (wChainOf v)).dropLast) →
    D_u = {q : ℝ × ℝ | ∃ d ∈ lidTris2D, q ∈ triHull2D d} →
    (∃ hlenP : P_rim.length = cyc_lid.length,
      Set.InjOn Φ_star D_u ∧
      (∀ d ∈ lidTris2D,
        ∃ f ∈ fc1cLidTris K' σ'_side vMap u b,
          Φ_star '' (triHull2D d) ⊆ simplexCarrier (fc1cSdCard K') f) ∧
      (∀ r : Fin P_rim.length, ∀ β ∈ Set.Icc (0 : ℝ) 1,
        Φ_star ((1 - β) • (P_rim[r.val]'r.isLt) +
                β • (P_rim[(r.val + 1) % P_rim.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)))) =
          (1 - β) • (Pi.single (cyc_lid[r.val]'(Nat.lt_of_lt_of_eq r.isLt hlenP)) (1 : ℝ) :
            Fin (fc1cSdCard K') → ℝ) +
          β • (Pi.single (cyc_lid[(r.val + 1) % cyc_lid.length]'
            (Nat.mod_lt _ (Nat.zero_lt_of_lt (Nat.lt_of_lt_of_eq r.isLt hlenP)))) (1 : ℝ) :
            Fin (fc1cSdCard K') → ℝ))) →
    (∀ (v_u v_v : Fin K'.n) (tC : List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n))
      (wC : List (Fin K'.n)), wC.length + 1 = tC.length →
      let R := fc1cEdgeRimSimps v_u v_v tC wC
      R.length = 2 * wC.length + 1 ∧
      (∀ r : ℕ, ∀ hr : r < tC.length, ∀ h2r : 2 * r < R.length,
        R[2 * r]'h2r = zhTetFinset (tC[r]'hr)) ∧
      (∀ r : ℕ, ∀ hr : r < wC.length, ∀ h2r1 : 2 * r + 1 < R.length,
        R[2 * r + 1]'h2r1 = ({v_u, v_v, wC[r]'hr} : Finset (Fin K'.n)))) →
    ∀ q ∈ D_u, ∀ u' : Fin N₂, u' ≠ u →
      fc1cSdBaryIncl K' (Φ_star q) (vMap u') = fc1cSdBaryIncl K' (Φ_star q) (vMap u) →
      ∀ hlen : Q_u.length = (usOf u).length,
      ∃ i : Fin (usOf u).length,
        (usOf u)[i.val]'i.isLt = u' ∧
        q ∈ fc1cDualWallArc (pFund u) Q_u ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hlen.symm⟩ :=
by
  intro Q_u mOf P_rim D_u
    hTwoSided hStarSys hEdgeChains hCornerTet hCyc_map hLidCover hPhiPkg hFullRimGet
    q hq u' hu' hTie hlen
  rcases hPhiPkg with ⟨hlenP, hPhiInj, hPhiTri, hPhiRim⟩
  let C'₁ : Finset (Fin K'.n) := Finset.univ.image vMap
  let sgn : ℤ := if b then 1 else -1
  have hTetCard : ∀ t ∈ K'.tets, (zhTetFinset t).card = 4 := hTwoSided.1.2.2.1
  have hvMap_inj : Function.Injective vMap := hTwoSided.2.2.1
  have hEdgeFull := hTwoSided.2.2.2.2.1
  have hSigZero := hTwoSided.2.2.2.2.2.2.2.2.1
  have hus3 : 3 ≤ (usOf u).length := (hStarSys.2.1 u).1
  have hLinkPerm := (hStarSys.2.1 u).2.2.2.2.1
  have hPrimalFan := (hStarSys.2.1 u).2.2.2.2.2.1

  
  have hNextOfPrev : ∀ (idx n : ℕ), 0 < n → idx < n →
      ((idx + n - 1) % n + 1) % n = idx := by
    intro idx n hn hlt
    by_cases h0 : idx = 0
    · subst h0
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n),
        show n - 1 + 1 = n by omega, Nat.mod_self]
    · have hsum : idx + n - 1 = (idx - 1) + n := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : idx - 1 < n),
        show idx - 1 + 1 = idx by omega, Nat.mod_eq_of_lt hlt]

  have hPrevOfNext : ∀ (idx n : ℕ), 0 < n → idx < n →
      ((idx + 1) % n + n - 1) % n = idx := by
    intro idx n hn hlt
    by_cases h1 : idx + 1 < n
    · rw [Nat.mod_eq_of_lt h1]
      have hsum : idx + 1 + n - 1 = idx + n := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    · have heq : idx + 1 = n := by omega
      rw [heq, Nat.mod_self]
      have hsub : 0 + n - 1 = idx := by omega
      rw [hsub, Nat.mod_eq_of_lt hlt]

  have hOfGetElem? : ∀ {α : Type} {L : List α} {idx : ℕ} {v : α} (h : idx < L.length),
      L[idx]? = some v → L[idx]'h = v := by
    intro α L idx v h heq
    rw [List.getElem?_eq_getElem h] at heq
    exact Option.some.inj heq

  have hFlatMapGet? : ∀ {α β : Type} (L : List α) (g : α → List β) (idx : ℕ) (a : α) (j : ℕ),
      L[idx]? = some a → j < (g a).length →
      let off := ((L.take idx).map (fun x => (g x).length)).sum
      off + j < (L.flatMap g).length ∧ (L.flatMap g)[off + j]? = (g a)[j]? := by
    intro α β L g idx a j hL hj
    induction L generalizing idx with
    | nil => simp at hL
    | cons x xs ih =>
      cases idx with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hL
        subst hL
        simp only [List.take_zero, List.map_nil, List.sum_nil, zero_add, List.flatMap_cons]
        have hlen' : j < (g x ++ xs.flatMap g).length := by rw [List.length_append]; omega
        refine ⟨hlen', ?_⟩
        rw [List.getElem?_eq_getElem hlen', List.getElem?_eq_getElem hj, List.getElem_append_left hj]
      | succ s =>
        simp only [List.getElem?_cons_succ] at hL
        obtain ⟨hbd, heq⟩ := ih s hL
        simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatMap_cons]
        have hlen' : ((g x).length + ((xs.take s).map (fun y => (g y).length)).sum) + j <
            (g x ++ xs.flatMap g).length := by
          rw [List.length_append]; omega
        refine ⟨hlen', ?_⟩
        have hge : (g x).length ≤ ((g x).length + ((xs.take s).map (fun y => (g y).length)).sum) + j := by
          omega
        have hsub : (((g x).length + ((xs.take s).map (fun y => (g y).length)).sum) + j) - (g x).length =
            ((xs.take s).map (fun y => (g y).length)).sum + j := by omega
        rw [List.getElem?_eq_getElem hlen', List.getElem_append_right hge,
          ← List.getElem?_eq_getElem (by omega), hsub, heq]

  have hOffSucc : ∀ {α β : Type} (L : List α) (g : α → List β) (idx : ℕ) (a : α),
      L[idx]? = some a →
      ((L.take (idx + 1)).map (fun x => (g x).length)).sum =
        ((L.take idx).map (fun x => (g x).length)).sum + (g a).length := by
    intro α β L g idx a hL
    induction L generalizing idx with
    | nil => simp at hL
    | cons x xs ih =>
      cases idx with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hL
        subst hL; simp
      | succ s =>
        simp only [List.getElem?_cons_succ] at hL
        simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
        rw [ih s hL, Nat.add_assoc]

  have hDropLastProps : ∀ {α : Type} (L : List α),
      L.dropLast.length = L.length - 1 ∧
      ∀ k : ℕ, k < L.length - 1 → L.dropLast[k]? = L[k]? := by
    intro α L
    induction L with
    | nil => simp
    | cons x xs ih =>
      cases xs with
      | nil => simp
      | cons y ys =>
        have hne : y :: ys ≠ [] := List.cons_ne_nil y ys
        rw [List.dropLast_cons_of_ne_nil hne]
        simp only [List.length_cons, Nat.add_sub_cancel] at ih ⊢
        refine ⟨by omega, ?_⟩
        intro k hk
        cases k with
        | zero => rfl
        | succ k' =>
          simp only [List.getElem?_cons_succ]
          exact ih.2 k' (by omega)

  
  have hq_cov : q ∈ {p : ℝ × ℝ | ∃ d ∈ lidTris2D, p ∈ triHull2D d} := by
    rwa [← hLidCover]
  rcases hq_cov with ⟨d, hd_mem, hqd⟩
  obtain ⟨f, hf_mem, hf_sub⟩ := hPhiTri d hd_mem
  let w : Fin (fc1cSdCard K') → ℝ := Φ_star q
  have hw_carr : w ∈ simplexCarrier (fc1cSdCard K') f :=
    hf_sub (Set.mem_image_of_mem Φ_star hqd)
  rcases List.mem_map.mp hf_mem with ⟨⟨fl, hfl_mem⟩, _, hf_eq⟩
  have hfl_filt := Finset.mem_filter.mp hfl_mem
  have hprod := hfl_filt.1
  let hs1 : fl.1 ∈ fc1cSdFinset K' := (Finset.mem_product.mp hprod).1
  let hs23_p := (Finset.mem_product.mp hprod).2
  let hs2 : fl.2.1 ∈ fc1cSdFinset K' := (Finset.mem_product.mp hs23_p).1
  let hs3 : fl.2.2 ∈ fc1cSdFinset K' := (Finset.mem_product.mp hs23_p).2
  rcases hfl_filt.2 with ⟨hs1_card, hvu_in, ⟨w₀, hw₀_in, hw₀_sgn⟩, hs12, hs23_sub, ⟨t_tet, ht_tet, hs3_eq⟩⟩

  have hsgn_ne0 : sgn ≠ 0 := by dsimp [sgn]; cases b <;> decide
  have hw₀_notC : w₀ ∉ C'₁ := by
    intro hwC
    exact hsgn_ne0 (hw₀_sgn.symm.trans ((hSigZero w₀).mpr hwC))
  have hvu_C : vMap u ∈ C'₁ := Finset.mem_image_of_mem vMap (Finset.mem_univ u)
  have hvu'_C : vMap u' ∈ C'₁ := Finset.mem_image_of_mem vMap (Finset.mem_univ u')
  have hvu_ne_u' : vMap u ≠ vMap u' := fun h => hu' (hvMap_inj h).symm
  have hvu_ne_w0 : vMap u ≠ w₀ := fun h => hw₀_notC (h ▸ hvu_C)
  have hvu'_ne_w0 : vMap u' ≠ w₀ := fun h => hw₀_notC (h ▸ hvu'_C)
  have hs1_eq : fl.1 = {vMap u, w₀} := by
    symm
    refine (Finset.subset_iff_eq_of_card_le ?_).mp ?_
    · rw [hs1_card, Finset.card_pair hvu_ne_w0]
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
  have hs3_card : fl.2.2.card = 4 := by
    rw [hs3_eq]
    exact hTetCard t_tet ht_tet
  have hs2_card : fl.2.1.card = 3 := by
    have hlt12 : fl.1.card < fl.2.1.card := Finset.card_lt_card hs12
    have hlt23 : fl.2.1.card < fl.2.2.card := Finset.card_lt_card hs23_sub
    omega

  let j₁ : Fin (fc1cSdCard K') := fc1cSdEquiv K' ⟨fl.1, hs1⟩
  let j₂ : Fin (fc1cSdCard K') := fc1cSdEquiv K' ⟨fl.2.1, hs2⟩
  let j₃ : Fin (fc1cSdCard K') := fc1cSdEquiv K' ⟨fl.2.2, hs3⟩
  have hj12 : j₁ ≠ j₂ := fun h =>
    hs12.ne (congrArg Subtype.val ((fc1cSdEquiv K').injective h))
  have hj23 : j₂ ≠ j₃ := fun h =>
    hs23_sub.ne (congrArg Subtype.val ((fc1cSdEquiv K').injective h))
  have hj13 : j₁ ≠ j₃ := fun h =>
    (hs12.trans hs23_sub).ne (congrArg Subtype.val ((fc1cSdEquiv K').injective h))
  have hsym1 : ((fc1cSdEquiv K').symm j₁).1 = fl.1 := by
    dsimp [j₁]; rw [Equiv.symm_apply_apply]
  have hsym2 : ((fc1cSdEquiv K').symm j₂).1 = fl.2.1 := by
    dsimp [j₂]; rw [Equiv.symm_apply_apply]
  have hsym3 : ((fc1cSdEquiv K').symm j₃).1 = fl.2.2 := by
    dsimp [j₃]; rw [Equiv.symm_apply_apply]
  have hf_eq' : f = {j₁, j₂, j₃} := hf_eq.symm
  rw [hf_eq'] at hw_carr
  rcases hw_carr with ⟨hw_nn, hw_sum, hw_zero⟩
  let wt₁ : ℝ := w j₁
  let wt₂ : ℝ := w j₂
  let wt₃ : ℝ := w j₃
  have hwt1_nn : 0 ≤ wt₁ := hw_nn j₁
  have hwt2_nn : 0 ≤ wt₂ := hw_nn j₂
  have hwt3_nn : 0 ≤ wt₃ := hw_nn j₃
  have hwt_sum : wt₁ + wt₂ + wt₃ = 1 := by
    have h1_not : j₁ ∉ ({j₂, j₃} : Finset (Fin (fc1cSdCard K'))) := by simp [hj12, hj13]
    have h2_not : j₂ ∉ ({j₃} : Finset (Fin (fc1cSdCard K'))) := by simp [hj23]
    have hsum3 : (∑ j ∈ ({j₁, j₂, j₃} : Finset (Fin (fc1cSdCard K'))), w j) = wt₁ + wt₂ + wt₃ := by
      rw [Finset.sum_insert h1_not, Finset.sum_insert h2_not, Finset.sum_singleton, add_assoc]
    have hsum_eq : (∑ j ∈ ({j₁, j₂, j₃} : Finset (Fin (fc1cSdCard K'))), w j) =
        ∑ j : Fin (fc1cSdCard K'), w j :=
      Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => hw_zero x hx)
    rw [← hsum3, hsum_eq, hw_sum]

  have hw_decomp : w =
      wt₁ • (Pi.single j₁ (1 : ℝ) : Fin (fc1cSdCard K') → ℝ) +
      wt₂ • (Pi.single j₂ (1 : ℝ) : Fin (fc1cSdCard K') → ℝ) +
      wt₃ • (Pi.single j₃ (1 : ℝ) : Fin (fc1cSdCard K') → ℝ) := by
    ext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hx1 : x = j₁
    · subst hx1
      simp [Pi.single_apply, hj12, hj13, wt₁]
    · by_cases hx2 : x = j₂
      · subst hx2
        simp [Pi.single_apply, Ne.symm hj12, hj23, wt₂]
      · by_cases hx3 : x = j₃
        · subst hx3
          simp [Pi.single_apply, Ne.symm hj13, Ne.symm hj23, wt₃]
        · have hx_not : x ∉ ({j₁, j₂, j₃} : Finset (Fin (fc1cSdCard K'))) := by
            simp [hx1, hx2, hx3]
          rw [hw_zero x hx_not]
          simp [Pi.single_apply, hx1, hx2, hx3]

  have hBarySingle : ∀ j₀ : Fin (fc1cSdCard K'),
      fc1cSdBaryIncl K' (Pi.single j₀ (1 : ℝ)) =
        simpBarycenter K'.n ((fc1cSdEquiv K').symm j₀).1 := by
    intro j₀
    change ∑ j : Fin (fc1cSdCard K'),
      (Pi.single j₀ (1 : ℝ) : Fin (fc1cSdCard K') → ℝ) j •
        simpBarycenter K'.n ((fc1cSdEquiv K').symm j).1 = _
    rw [Finset.sum_eq_single j₀]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ j₀) h

  have hBary_w : fc1cSdBaryIncl K' w =
      wt₁ • simpBarycenter K'.n fl.1 +
      wt₂ • simpBarycenter K'.n fl.2.1 +
      wt₃ • simpBarycenter K'.n fl.2.2 := by
    conv_lhs => rw [hw_decomp]
    rw [map_add, map_add, map_smul, map_smul, map_smul,
      hBarySingle, hBarySingle, hBarySingle, hsym1, hsym2, hsym3]

  
  have hBaryDiff : ∀ (s : Finset (Fin K'.n)), vMap u ∈ s → 0 < s.card →
      0 ≤ simpBarycenter K'.n s (vMap u) - simpBarycenter K'.n s (vMap u') ∧
      (simpBarycenter K'.n s (vMap u) - simpBarycenter K'.n s (vMap u') = 0 → vMap u' ∈ s) := by
    intro s hus hcard
    have hc_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hcard
    have hdiv_pos : (0 : ℝ) < 1 / (s.card : ℝ) := one_div_pos.mpr hc_pos
    simp only [simpBarycenter, hus, ↓reduceIte]
    by_cases hu's : vMap u' ∈ s
    · simp [hu's]
    · simp only [hu's, ↓reduceIte, sub_zero]
      exact ⟨le_of_lt hdiv_pos, fun h0 => absurd h0 (ne_of_gt hdiv_pos)⟩

  have hvu_in2 : vMap u ∈ fl.2.1 := hs12.subset hvu_in
  have hvu_in3 : vMap u ∈ fl.2.2 := hs23_sub.subset hvu_in2
  obtain ⟨hd1_nn, hd1_zero⟩ := hBaryDiff fl.1 hvu_in (by omega)
  obtain ⟨hd2_nn, hd2_zero⟩ := hBaryDiff fl.2.1 hvu_in2 (by omega)
  obtain ⟨hd3_nn, hd3_zero⟩ := hBaryDiff fl.2.2 hvu_in3 (by omega)

  have hTie_expanded :
      wt₁ * (simpBarycenter K'.n fl.1 (vMap u) - simpBarycenter K'.n fl.1 (vMap u')) +
      wt₂ * (simpBarycenter K'.n fl.2.1 (vMap u) - simpBarycenter K'.n fl.2.1 (vMap u')) +
      wt₃ * (simpBarycenter K'.n fl.2.2 (vMap u) - simpBarycenter K'.n fl.2.2 (vMap u')) = 0 := by
    have hEq : fc1cSdBaryIncl K' w (vMap u') = fc1cSdBaryIncl K' w (vMap u) := hTie
    rw [hBary_w] at hEq
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hEq
    linarith
  have hm1_nn := mul_nonneg hwt1_nn hd1_nn
  have hm2_nn := mul_nonneg hwt2_nn hd2_nn
  have hm3_nn := mul_nonneg hwt3_nn hd3_nn
  have hm1_eq0 : wt₁ * (simpBarycenter K'.n fl.1 (vMap u) - simpBarycenter K'.n fl.1 (vMap u')) = 0 := by
    linarith
  have hm2_eq0 : wt₂ * (simpBarycenter K'.n fl.2.1 (vMap u) - simpBarycenter K'.n fl.2.1 (vMap u')) = 0 := by
    linarith
  have hm3_eq0 : wt₃ * (simpBarycenter K'.n fl.2.2 (vMap u) - simpBarycenter K'.n fl.2.2 (vMap u')) = 0 := by
    linarith
  have hvu'_not_s1 : vMap u' ∉ fl.1 := by
    rw [hs1_eq]
    simp [hvu_ne_u'.symm, hvu'_ne_w0]
  have hwt1_zero : wt₁ = 0 :=
    (mul_eq_zero.mp hm1_eq0).resolve_right (fun hd0 => hvu'_not_s1 (hd1_zero hd0))
  have hwt23_sum : wt₂ + wt₃ = 1 := by linarith
  have hw_decomp23 : w =
      wt₂ • (Pi.single j₂ (1 : ℝ) : Fin (fc1cSdCard K') → ℝ) +
      wt₃ • (Pi.single j₃ (1 : ℝ) : Fin (fc1cSdCard K') → ℝ) := by
    rw [hw_decomp, hwt1_zero, zero_smul, zero_add]
  have hvu'_in_s3 : vMap u' ∈ fl.2.2 := by
    by_cases hwt2 : wt₂ = 0
    · have hwt3_ne : wt₃ ≠ 0 := by linarith
      exact hd3_zero ((mul_eq_zero.mp hm3_eq0).resolve_left hwt3_ne)
    · exact hs23_sub.subset (hd2_zero ((mul_eq_zero.mp hm2_eq0).resolve_left hwt2))

  
  have he_card : ({vMap u, vMap u'} : Finset (Fin K'.n)).card = 2 := Finset.card_pair hvu_ne_u'
  have he_sub_C1 : ({vMap u, vMap u'} : Finset (Fin K'.n)) ⊆ C'₁ := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have he_sub_tet : ({vMap u, vMap u'} : Finset (Fin K'.n)) ⊆ zhTetFinset t_tet := by
    rw [← hs3_eq]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hvu_in3
    · exact hvu'_in_s3
  obtain ⟨τ, hτ_mem, he_sub_τ⟩ := hEdgeFull {vMap u, vMap u'} he_card he_sub_C1 ⟨t_tet, ht_tet, he_sub_tet⟩
  have hu_in_τ : u = τ.1 ∨ u = τ.2.1 ∨ u = τ.2.2 := by
    have hmem : vMap u ∈ ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n)) :=
      he_sub_τ (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h
    · exact Or.inl (hvMap_inj h)
    · exact Or.inr (Or.inl (hvMap_inj h))
    · exact Or.inr (Or.inr (hvMap_inj h))
  have hu'_in_τ : u' = τ.1 ∨ u' = τ.2.1 ∨ u' = τ.2.2 := by
    have hmem : vMap u' ∈ ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n)) :=
      he_sub_τ (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h
    · exact Or.inl (hvMap_inj h)
    · exact Or.inr (Or.inl (hvMap_inj h))
    · exact Or.inr (Or.inr (hvMap_inj h))
  have hex_arrow : ∃ x y : Fin N₂, (x, y) ∈ combLinkArrows tris₂ u ∧ (u' = x ∨ u' = y) := by
    unfold combLinkArrows
    by_cases h1 : u = τ.1
    · refine ⟨τ.2.1, τ.2.2, List.mem_filterMap.mpr ⟨τ, hτ_mem, by simp [h1]⟩, ?_⟩
      rcases hu'_in_τ with h | h | h
      · exact absurd (h.trans h1.symm) hu'
      · exact Or.inl h
      · exact Or.inr h
    · by_cases h2 : u = τ.2.1
      · refine ⟨τ.2.2, τ.1, List.mem_filterMap.mpr ⟨τ, hτ_mem, by rw [if_neg h1, if_pos h2]⟩, ?_⟩
        rcases hu'_in_τ with h | h | h
        · exact Or.inr h
        · exact absurd (h.trans h2.symm) hu'
        · exact Or.inl h
      · have h3 : u = τ.2.2 := by
          rcases hu_in_τ with h | h | h
          · exact absurd h h1
          · exact absurd h h2
          · exact h
        refine ⟨τ.1, τ.2.1, List.mem_filterMap.mpr ⟨τ, hτ_mem, by rw [if_neg h1, if_neg h2, if_pos h3]⟩, ?_⟩
        rcases hu'_in_τ with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd (h.trans h3.symm) hu'
  obtain ⟨x_arr, y_arr, hxy_arr, hu'_xy⟩ := hex_arrow
  rcases List.mem_map.mp (hLinkPerm.mem_iff.mp hxy_arr) with ⟨idx_arr, _, hpair_eq⟩
  rcases Prod.mk.inj hpair_eq with ⟨hx_eq, hy_eq⟩
  have hex_i : ∃ i : Fin (usOf u).length, (usOf u)[i.val]'i.isLt = u' := by
    rcases hu'_xy with rfl | rfl
    · exact ⟨idx_arr, hx_eq⟩
    · exact ⟨⟨(idx_arr.val + 1) % (usOf u).length,
        Nat.mod_lt _ (Nat.zero_lt_of_lt idx_arr.isLt)⟩, hy_eq⟩
  obtain ⟨i, hui⟩ := hex_i

  
  have hu'_mem_us : u' ∈ usOf u := hui ▸ List.getElem_mem i.isLt
  have hCh := hEdgeChains u' hu'_mem_us
  let tC := tChainOf u'
  let wC := wChainOf u'
  let m := wC.length
  have htC_ge2 : 2 ≤ tC.length := hCh.2.1
  have hm_add1 : m + 1 = tC.length := hCh.2.2.1
  have hm_ge1 : 1 ≤ m := by omega
  let R_i := fc1cEdgeRimSimps (vMap u) (vMap u') tC wC
  obtain ⟨hRi_len, hRi_even, hRi_odd⟩ := hFullRimGet (vMap u) (vMap u') tC wC hm_add1

  have hw0_in_tet : w₀ ∈ zhTetFinset t_tet := by
    rw [← hs3_eq]
    exact (hs12.trans hs23_sub).subset hw₀_in
  have htet_in_tC : t_tet ∈ tC :=
    (hCh.2.2.2.2.2.2.1 t_tet).mp ⟨ht_tet, he_sub_tet,
      ⟨w₀, Finset.mem_sdiff.mpr ⟨hw0_in_tet, hw₀_notC⟩, hw₀_sgn⟩⟩
  obtain ⟨a, ha_lt, ha_tet⟩ := List.mem_iff_getElem.mp htet_in_tC
  have h2a_lt : 2 * a < R_i.length := by rw [hRi_len]; omega
  have hRi_2a : R_i[2 * a]'h2a_lt = fl.2.2 := by
    rw [hRi_even a ha_lt h2a_lt, ha_tet, hs3_eq]

  have hEqJ2 : ∀ c : Fin (fc1cSdCard K'), ((fc1cSdEquiv K').symm c).1 = fl.2.1 → c = j₂ := by
    intro c hc
    apply (fc1cSdEquiv K').symm.injective
    apply Subtype.ext
    rw [hc, hsym2]
  have hEqJ3 : ∀ c : Fin (fc1cSdCard K'), ((fc1cSdEquiv K').symm c).1 = fl.2.2 → c = j₃ := by
    intro c hc
    apply (fc1cSdEquiv K').symm.injective
    apply Subtype.ext
    rw [hc, hsym3]

  have hex_step : ∃ (j : ℕ) (hj : j < 2 * m) (hj1 : j + 1 < R_i.length) (β : ℝ),
      β ∈ Set.Icc (0 : ℝ) 1 ∧
      ∀ (c₀ c₁ : Fin (fc1cSdCard K')),
        ((fc1cSdEquiv K').symm c₀).1 = R_i[j]'(Nat.lt_trans (Nat.lt_succ_self j) hj1) →
        ((fc1cSdEquiv K').symm c₁).1 = R_i[j + 1]'hj1 →
        w = (1 - β) • (Pi.single c₀ (1 : ℝ) : Fin (fc1cSdCard K') → ℝ) +
            β • (Pi.single c₁ (1 : ℝ) : Fin (fc1cSdCard K') → ℝ) := by
    by_cases hwt2_zero : wt₂ = 0
    · have hwt3_one : wt₃ = 1 := by linarith
      have hw_single : w = (Pi.single j₃ (1 : ℝ) : Fin (fc1cSdCard K') → ℝ) := by
        rw [hw_decomp23, hwt2_zero, hwt3_one, zero_smul, one_smul, zero_add]
      by_cases ha_lt_m : a < m
      · refine ⟨2 * a, by omega, by rw [hRi_len]; omega, 0, ⟨by norm_num, by norm_num⟩, ?_⟩
        intro c₀ c₁ hc₀ _hc₁
        have hc₀_j3 : c₀ = j₃ := hEqJ3 c₀ (hc₀.trans hRi_2a)
        rw [hc₀_j3, hw_single]
        simp
      · have ha_eq_m : a = m := by omega
        refine ⟨2 * m - 1, by omega, by rw [hRi_len]; omega, 1, ⟨by norm_num, by norm_num⟩, ?_⟩
        intro c₀ c₁ _hc₀ hc₁
        have hidx_eq : R_i[2 * m - 1 + 1]'(by rw [hRi_len]; omega) = R_i[2 * a]'h2a_lt := by
          congr 1; omega
        have hc₁_j3 : c₁ = j₃ := hEqJ3 c₁ (hc₁.trans (hidx_eq.trans hRi_2a))
        rw [hc₁_j3, hw_single]
        simp
    · 
      have hvu'_in_s2 : vMap u' ∈ fl.2.1 :=
        hd2_zero ((mul_eq_zero.mp hm2_eq0).resolve_left hwt2_zero)
      have hs2_eq : fl.2.1 = {vMap u, vMap u', w₀} := by
        symm
        refine (Finset.subset_iff_eq_of_card_le ?_).mp ?_
        · rw [hs2_card]
          simp [hvu_ne_u', hvu_ne_w0, hvu'_ne_w0]
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact hvu_in2
          · exact hvu'_in_s2
          · exact hs12.subset hw₀_in
      by_cases ha0 : a = 0
      · 
        let prev : Fin (usOf u).length :=
          ⟨(i.val + (usOf u).length - 1) % (usOf u).length,
            Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
        have hprevQ_lt : prev.val < Q_u.length := Nat.lt_of_lt_of_eq prev.isLt hlen.symm
        have hprev1Q_lt : (prev.val + 1) % (usOf u).length < Q_u.length :=
          Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt prev.isLt)) hlen.symm
        obtain ⟨_, _, _, τ_R, hτ_R, _, hcyc_R, _⟩ := hPrimalFan prev hprevQ_lt hprev1Q_lt
        have hthird : (usOf u)[(prev.val + 1) % (usOf u).length]'
            (Nat.mod_lt _ (Nat.zero_lt_of_lt prev.isLt)) = u' := by
          rw [← hui]
          congr 1
          exact hNextOfPrev i.val (usOf u).length (by omega) i.isLt
        rw [hthird] at hcyc_R
        have hu'u_edge : (u', u) ∈ [(τ_R.1, τ_R.2.1), (τ_R.2.1, τ_R.2.2), (τ_R.2.2, τ_R.1)] := by
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hcyc_R
          rcases hcyc_R with ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩ <;> simp [← h1, ← h3]
        have ht0 : 0 < tC.length := by omega
        have hw0 : 0 < wC.length := by omega
        have hTet0_set : zhTetFinset (tC[0]'ht0) =
            {vMap τ_R.1, vMap τ_R.2.1, vMap τ_R.2.2, wC[0]'hw0} :=
          hCh.2.2.2.2.2.2.2.1 τ_R hτ_R hu'u_edge ht0 hw0
        have ht0_eq : tC[0]'ht0 = t_tet := by
          rw [← ha_tet]; congr 1; exact ha0.symm
        have hw0_in_tet0 : w₀ ∈ zhTetFinset (tC[0]'ht0) := by
          rw [ht0_eq]; exact hw0_in_tet
        rw [hTet0_set] at hw0_in_tet0
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw0_in_tet0
        have hw0_eq : w₀ = wC[0]'hw0 := by
          rcases hw0_in_tet0 with rfl | rfl | rfl | h_eq
          · exact absurd (Finset.mem_image_of_mem vMap (Finset.mem_univ _)) hw₀_notC
          · exact absurd (Finset.mem_image_of_mem vMap (Finset.mem_univ _)) hw₀_notC
          · exact absurd (Finset.mem_image_of_mem vMap (Finset.mem_univ _)) hw₀_notC
          · exact h_eq
        refine ⟨0, by omega, by rw [hRi_len]; omega, wt₂, ⟨hwt2_nn, by linarith⟩, ?_⟩
        intro c₀ c₁ hc₀ hc₁
        have hR0 : R_i[0]'(by rw [hRi_len]; omega) = fl.2.2 := by
          have htmp : R_i[0]'(by rw [hRi_len]; omega) = R_i[2 * a]'h2a_lt := by
            congr 1; omega
          exact htmp.trans hRi_2a
        have hR1 : R_i[1]'(by rw [hRi_len]; omega) = fl.2.1 := by
          have htmp := hRi_odd 0 hw0 (by rw [hRi_len]; omega)
          simp only [Nat.mul_zero, Nat.zero_add] at htmp
          rw [htmp, ← hw0_eq, hs2_eq]
        rw [hEqJ3 c₀ (hc₀.trans hR0), hEqJ2 c₁ (hc₁.trans hR1), hw_decomp23]
        have h1m : 1 - wt₂ = wt₃ := by linarith
        rw [h1m, add_comm]
      · by_cases ha_lt_m : a < m
        · 
          let r := a - 1
          have hr_add1 : r + 1 = a := by omega
          have hr_w : r + 1 < wC.length := by change r + 1 < m; omega
          have hr_t : r + 1 < tC.length := by omega
          have hTetR_set : zhTetFinset (tC[r + 1]'hr_t) =
              {vMap u, vMap u', wC[r]'(Nat.lt_of_succ_lt hr_w), wC[r + 1]'hr_w} :=
            hCh.2.2.2.2.2.2.2.2.1 r hr_w hr_t
          have htr_eq : tC[r + 1]'hr_t = t_tet := by
            rw [← ha_tet]; congr 1
          have hw0_in_tetr : w₀ ∈ zhTetFinset (tC[r + 1]'hr_t) := by
            rw [htr_eq]; exact hw0_in_tet
          rw [hTetR_set] at hw0_in_tetr
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw0_in_tetr
          have hw0_or : w₀ = wC[r]'(Nat.lt_of_succ_lt hr_w) ∨ w₀ = wC[r + 1]'hr_w := by
            rcases hw0_in_tetr with rfl | rfl | h_eq | h_eq
            · exact absurd hvu_C hw₀_notC
            · exact absurd hvu'_C hw₀_notC
            · exact Or.inl h_eq
            · exact Or.inr h_eq
          rcases hw0_or with hw0_r | hw0_r1
          · refine ⟨2 * r + 1, by omega, by rw [hRi_len]; omega, wt₃, ⟨hwt3_nn, by linarith⟩, ?_⟩
            intro c₀ c₁ hc₀ hc₁
            have hR_lo : R_i[2 * r + 1]'(by rw [hRi_len]; omega) = fl.2.1 := by
              rw [hRi_odd r (Nat.lt_of_succ_lt hr_w) (by rw [hRi_len]; omega), ← hw0_r, hs2_eq]
            have hR_hi : R_i[2 * r + 1 + 1]'(by rw [hRi_len]; omega) = fl.2.2 := by
              have htmp : R_i[2 * r + 1 + 1]'(by rw [hRi_len]; omega) = R_i[2 * a]'h2a_lt := by
                congr 1; omega
              exact htmp.trans hRi_2a
            rw [hEqJ2 c₀ (hc₀.trans hR_lo), hEqJ3 c₁ (hc₁.trans hR_hi), hw_decomp23]
            have h1m : 1 - wt₃ = wt₂ := by linarith
            rw [h1m]
          · refine ⟨2 * (r + 1), by omega, by rw [hRi_len]; omega, wt₂, ⟨hwt2_nn, by linarith⟩, ?_⟩
            intro c₀ c₁ hc₀ hc₁
            have hR_lo : R_i[2 * (r + 1)]'(by rw [hRi_len]; omega) = fl.2.2 := by
              have htmp : R_i[2 * (r + 1)]'(by rw [hRi_len]; omega) = R_i[2 * a]'h2a_lt := by
                congr 1; omega
              exact htmp.trans hRi_2a
            have hR_hi : R_i[2 * (r + 1) + 1]'(by rw [hRi_len]; omega) = fl.2.1 := by
              rw [hRi_odd (r + 1) hr_w (by rw [hRi_len]; omega), ← hw0_r1, hs2_eq]
            rw [hEqJ3 c₀ (hc₀.trans hR_lo), hEqJ2 c₁ (hc₁.trans hR_hi), hw_decomp23]
            have h1m : 1 - wt₂ = wt₃ := by linarith
            rw [h1m, add_comm]
        · 
          have ha_eq_m : a = m := by omega
          have hiQ_lt : i.val < Q_u.length := Nat.lt_of_lt_of_eq i.isLt hlen.symm
          have hi1Q_lt : (i.val + 1) % (usOf u).length < Q_u.length :=
            Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen.symm
          obtain ⟨_, _, _, τ_L, hτ_L, _, hcyc_L, _⟩ := hPrimalFan i hiQ_lt hi1Q_lt
          rw [hui] at hcyc_L
          have huu'_edge : (u, u') ∈ [(τ_L.1, τ_L.2.1), (τ_L.2.1, τ_L.2.2), (τ_L.2.2, τ_L.1)] := by
            simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hcyc_L
            rcases hcyc_L with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> simp [← h1, ← h2]
          have htL : tC.length - 1 < tC.length := by omega
          have hwL : wC.length - 1 < wC.length := by omega
          have hTetL_set : zhTetFinset (tC[tC.length - 1]'htL) =
              {vMap τ_L.1, vMap τ_L.2.1, vMap τ_L.2.2, wC[wC.length - 1]'hwL} :=
            hCh.2.2.2.2.2.2.2.2.2 τ_L hτ_L huu'_edge htL hwL
          have htL_eq : tC[tC.length - 1]'htL = t_tet := by
            rw [← ha_tet]; congr 1; omega
          have hw0_in_tetL : w₀ ∈ zhTetFinset (tC[tC.length - 1]'htL) := by
            rw [htL_eq]; exact hw0_in_tet
          rw [hTetL_set] at hw0_in_tetL
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw0_in_tetL
          have hw0_eq : w₀ = wC[wC.length - 1]'hwL := by
            rcases hw0_in_tetL with rfl | rfl | rfl | h_eq
            · exact absurd (Finset.mem_image_of_mem vMap (Finset.mem_univ _)) hw₀_notC
            · exact absurd (Finset.mem_image_of_mem vMap (Finset.mem_univ _)) hw₀_notC
            · exact absurd (Finset.mem_image_of_mem vMap (Finset.mem_univ _)) hw₀_notC
            · exact h_eq
          refine ⟨2 * m - 1, by omega, by rw [hRi_len]; omega, wt₃, ⟨hwt3_nn, by linarith⟩, ?_⟩
          intro c₀ c₁ hc₀ hc₁
          have hR_lo : R_i[2 * m - 1]'(by rw [hRi_len]; omega) = fl.2.1 := by
            have hidx_lo : R_i[2 * m - 1]'(by rw [hRi_len]; omega) =
                R_i[2 * (wC.length - 1) + 1]'(by rw [hRi_len]; omega) := by
              congr 1; omega
            rw [hidx_lo, hRi_odd (wC.length - 1) hwL (by rw [hRi_len]; omega), ← hw0_eq, hs2_eq]
          have hR_hi : R_i[2 * m - 1 + 1]'(by rw [hRi_len]; omega) = fl.2.2 := by
            have hidx_hi : R_i[2 * m - 1 + 1]'(by rw [hRi_len]; omega) = R_i[2 * a]'h2a_lt := by
              congr 1; omega
            exact hidx_hi.trans hRi_2a
          rw [hEqJ2 c₀ (hc₀.trans hR_lo), hEqJ3 c₁ (hc₁.trans hR_hi), hw_decomp23]
          have h1m : 1 - wt₃ = wt₂ := by linarith
          rw [h1m]

  obtain ⟨j, hj, hj1, β, hβ, hw_step⟩ := hex_step

  
  let iQ : Fin Q_u.length := ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hlen.symm⟩
  have hQ_pos : 0 < Q_u.length := Nat.zero_lt_of_lt iQ.isLt
  let p₀ := pFund u
  let prevQ := (iQ.val + Q_u.length - 1) % Q_u.length
  let nextQ := (iQ.val + 1) % Q_u.length
  let A_pt := Q_u[prevQ]'(Nat.mod_lt _ hQ_pos)
  let B_pt := Q_u[iQ.val]'iQ.isLt
  let C_pt := Q_u[nextQ]'(Nat.mod_lt _ hQ_pos)
  let c_R := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • A_pt + (1 / 3 : ℝ) • B_pt
  let m_B := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • B_pt
  let c_L := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B_pt + (1 / 3 : ℝ) • C_pt

  have hWallArcSub : fc1cDualWallArc p₀ Q_u iQ ⊆ D_u := by
    intro x hx
    change x ∈ segment ℝ c_R m_B ∪ segment ℝ m_B c_L at hx
    dsimp only [D_u]
    simp only [fc1cDualStarSet, Set.mem_iUnion, exists_prop]
    rcases hx with hxR | hxL
    · let prevFin : Fin Q_u.length := ⟨prevQ, Nat.mod_lt _ hQ_pos⟩
      have hsecR_mem : (p₀, c_R, m_B) ∈ fc1cDualSectors p₀ Q_u := by
        unfold fc1cDualSectors
        refine List.mem_flatMap.mpr ⟨prevFin, List.mem_finRange prevFin, ?_⟩
        have hB_prev : Q_u[(prevFin.val + 1) % Q_u.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt prevFin.isLt)) = B_pt := by
          dsimp only [B_pt, prevFin, prevQ]
          congr 1
          exact hNextOfPrev iQ.val Q_u.length hQ_pos iQ.isLt
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        right
        rw [hB_prev]
      have hcR_in : c_R ∈ triHull2D (p₀, c_R, m_B) := subset_convexHull ℝ _ (by simp)
      have hmB_in : m_B ∈ triHull2D (p₀, c_R, m_B) := subset_convexHull ℝ _ (by simp)
      exact ⟨(p₀, c_R, m_B), hsecR_mem, (convex_convexHull ℝ _).segment_subset hcR_in hmB_in hxR⟩
    · have hsecL_mem : (p₀, m_B, c_L) ∈ fc1cDualSectors p₀ Q_u := by
        unfold fc1cDualSectors
        refine List.mem_flatMap.mpr ⟨iQ, List.mem_finRange iQ, ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        left
        rfl
      have hmB_in : m_B ∈ triHull2D (p₀, m_B, c_L) := subset_convexHull ℝ _ (by simp)
      have hcL_in : c_L ∈ triHull2D (p₀, m_B, c_L) := subset_convexHull ℝ _ (by simp)
      exact ⟨(p₀, m_B, c_L), hsecL_mem, (convex_convexHull ℝ _).segment_subset hmB_in hcL_in hxL⟩

  let g_prim : Fin Q_u.length → List (ℝ × ℝ) := fun idx =>
    let prev := (idx.val + Q_u.length - 1) % Q_u.length
    let next := (idx.val + 1) % Q_u.length
    let A := Q_u[prev]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt))
    let B := Q_u[idx.val]'idx.isLt
    let C := Q_u[next]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt))
    let cR := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B
    let mB := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • B
    let cL := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
    let m_cnt := mOf idx
    (List.finRange m_cnt).map (fun r =>
      let α : ℝ := (r.val : ℝ) / (m_cnt : ℝ)
      (1 - α) • cR + α • mB) ++
    (List.finRange m_cnt).map (fun r =>
      let α : ℝ := (r.val : ℝ) / (m_cnt : ℝ)
      (1 - α) • mB + α • cL)

  let g_drop : Fin (usOf u).length → List (Finset (Fin K'.n)) := fun idx =>
    let v := (usOf u)[idx.val]'idx.isLt
    (fc1cEdgeRimSimps (vMap u) (vMap v) (tChainOf v) (wChainOf v)).dropLast

  have hChainLen : ∀ idx : Fin (usOf u).length,
      1 ≤ (wChainOf ((usOf u)[idx.val]'idx.isLt)).length ∧
      (wChainOf ((usOf u)[idx.val]'idx.isLt)).length + 1 =
        (tChainOf ((usOf u)[idx.val]'idx.isLt)).length := by
    intro idx
    have hCh_idx := hEdgeChains ((usOf u)[idx.val]'idx.isLt) (List.getElem_mem _)
    have h1 := hCh_idx.2.1
    have h2 := hCh_idx.2.2.1
    exact ⟨by omega, h2⟩

  have hmPos : ∀ idx : Fin Q_u.length, 1 ≤ mOf idx := by
    intro idx
    exact (hChainLen ⟨idx.val, Nat.lt_of_lt_of_eq idx.isLt hlen⟩).1

  have hg_prim_len : ∀ idx : Fin Q_u.length, (g_prim idx).length = 2 * mOf idx := by
    intro idx
    dsimp only [g_prim]
    rw [List.length_append, List.length_map, List.length_map, List.length_finRange]
    omega

  have hg_drop_props : ∀ idx : Fin (usOf u).length,
      let v := (usOf u)[idx.val]'idx.isLt
      let fR := fc1cEdgeRimSimps (vMap u) (vMap v) (tChainOf v) (wChainOf v)
      (g_drop idx).length = 2 * (wChainOf v).length ∧
      ∀ k : ℕ, k < 2 * (wChainOf v).length → (g_drop idx)[k]? = fR[k]? := by
    intro idx v fR
    obtain ⟨_, hmt⟩ := hChainLen idx
    have hfR_len : fR.length = 2 * (wChainOf v).length + 1 :=
      (hFullRimGet (vMap u) (vMap v) (tChainOf v) (wChainOf v) hmt).1
    obtain ⟨hdl_len, hdl_get⟩ := hDropLastProps fR
    refine ⟨by change fR.dropLast.length = _; omega, ?_⟩
    intro k hk
    exact hdl_get k (by omega)

  have hLenListsEq :
      (List.finRange Q_u.length).map (fun idx => (g_prim idx).length) =
      (List.finRange (usOf u).length).map (fun idx => (g_drop idx).length) := by
    apply List.ext_getElem
    · simp [hlen]
    · intro idx h1 h2
      simp only [List.getElem_map, List.getElem_finRange]
      rw [hg_prim_len, (hg_drop_props _).1]
      rfl

  let L_len := (List.finRange (usOf u).length).map (fun x => (g_drop x).length)
  let offOf : ℕ → ℕ := fun idx => (L_len.take idx).sum
  let M := P_rim.length
  have hM_eq : M = L_len.sum := by
    dsimp only [M, P_rim, L_len]
    show ((List.finRange Q_u.length).flatMap g_prim).length = _
    rw [List.length_flatMap, hLenListsEq]
  have hOffP : ∀ idx : ℕ,
      (((List.finRange Q_u.length).take idx).map (fun x => (g_prim x).length)).sum = offOf idx := by
    intro idx
    rw [List.map_take, hLenListsEq]
  have hOffC : ∀ idx : ℕ,
      (((List.finRange (usOf u).length).take idx).map (fun x => (g_drop x).length)).sum = offOf idx := by
    intro idx
    rw [List.map_take]
  have hFR_P : ∀ (idx : ℕ) (h : idx < Q_u.length),
      (List.finRange Q_u.length)[idx]? = some ⟨idx, h⟩ := by
    intro idx h
    rw [List.getElem?_eq_getElem (by simp [h])]; simp
  have hFR_C : ∀ (idx : ℕ) (h : idx < (usOf u).length),
      (List.finRange (usOf u).length)[idx]? = some ⟨idx, h⟩ := by
    intro idx h
    rw [List.getElem?_eq_getElem (by simp [h])]; simp

  have hBlockP : ∀ (idx : Fin Q_u.length) (k : ℕ) (hk : k < 2 * mOf idx),
      offOf idx.val + k < M ∧
      P_rim[offOf idx.val + k]? = (g_prim idx)[k]? := by
    intro idx k hk
    have hk' : k < (g_prim idx).length := by rw [hg_prim_len]; exact hk
    obtain ⟨hbd, heq⟩ := hFlatMapGet? (List.finRange Q_u.length) g_prim idx.val idx k
      (hFR_P idx.val idx.isLt) hk'
    rw [hOffP] at hbd heq
    exact ⟨hbd, heq⟩

  have hCyc_len_gdrop : cyc_lid.length = ((List.finRange (usOf u).length).flatMap g_drop).length := by
    have hm_len := congrArg List.length hCyc_map
    rw [List.length_map] at hm_len
    exact hm_len

  have hBlockC_bd : ∀ (idx : Fin (usOf u).length) (k : ℕ),
      k < 2 * (wChainOf ((usOf u)[idx.val]'idx.isLt)).length →
      offOf idx.val + k < cyc_lid.length := by
    intro idx k hk
    have hk' : k < (g_drop idx).length := by rw [(hg_drop_props idx).1]; exact hk
    have hbd := (hFlatMapGet? (List.finRange (usOf u).length) g_drop idx.val idx k
      (hFR_C idx.val idx.isLt) hk').1
    rw [hOffC, ← hCyc_len_gdrop] at hbd
    exact hbd

  have hBlockC : ∀ (idx : Fin (usOf u).length) (k : ℕ)
      (hk : k < 2 * (wChainOf ((usOf u)[idx.val]'idx.isLt)).length),
      let v := (usOf u)[idx.val]'idx.isLt
      let fR_idx := fc1cEdgeRimSimps (vMap u) (vMap v) (tChainOf v) (wChainOf v)
      fR_idx[k]? = some ((fc1cSdEquiv K').symm
        (cyc_lid[offOf idx.val + k]'(hBlockC_bd idx k hk))).1 := by
    intro idx k hk v fR_idx
    have hk' : k < (g_drop idx).length := by rw [(hg_drop_props idx).1]; exact hk
    obtain ⟨_, heq⟩ := hFlatMapGet? (List.finRange (usOf u).length) g_drop idx.val idx k
      (hFR_C idx.val idx.isLt) hk'
    rw [hOffC] at heq
    have hbd_cyc := hBlockC_bd idx k hk
    have hmap_get : (cyc_lid.map (fun x => ((fc1cSdEquiv K').symm x).1))[offOf idx.val + k]? =
        some ((fc1cSdEquiv K').symm (cyc_lid[offOf idx.val + k]'hbd_cyc)).1 := by
      rw [List.getElem?_eq_getElem (by simp [hbd_cyc]), List.getElem_map]
    have hc_eq : cyc_lid.map (fun x => ((fc1cSdEquiv K').symm x).1) =
        (List.finRange (usOf u).length).flatMap g_drop := hCyc_map
    rw [hc_eq, heq, (hg_drop_props idx).2 k hk] at hmap_get
    exact hmap_get

  have hmOf_iQ : mOf iQ = m := by
    dsimp only [mOf, iQ, m, wC]
    have hget_eq : (usOf u)[i.val]'(Nat.lt_of_lt_of_eq
        (Nat.lt_of_lt_of_eq i.isLt hlen.symm) List.length_ofFn) = u' := hui
    rw [hget_eq]

  have hg_prim_eval1 : ∀ (k : ℕ) (hk : k < m),
      (g_prim iQ)[k]? = some ((1 - (k : ℝ) / (m : ℝ)) • c_R + ((k : ℝ) / (m : ℝ)) • m_B) := by
    intro k hk
    have htot : k < (g_prim iQ).length := by rw [hg_prim_len, hmOf_iQ]; omega
    dsimp only [g_prim] at htot ⊢
    rw [List.getElem?_eq_getElem htot, Option.some.injEq]
    rw [List.getElem_append_left (by simp [hmOf_iQ]; omega)]
    simp only [List.getElem_map, List.getElem_finRange, hmOf_iQ]
    rfl

  have hg_prim_eval2 : ∀ (k : ℕ) (hk : k < m),
      (g_prim iQ)[m + k]? = some ((1 - (k : ℝ) / (m : ℝ)) • m_B + ((k : ℝ) / (m : ℝ)) • c_L) := by
    intro k hk
    have htot : m + k < (g_prim iQ).length := by rw [hg_prim_len, hmOf_iQ]; omega
    dsimp only [g_prim] at htot ⊢
    rw [List.getElem?_eq_getElem htot, Option.some.injEq]
    rw [List.getElem_append_right (by simp [hmOf_iQ])]
    simp only [List.getElem_map, List.getElem_finRange, List.length_map, List.length_finRange,
      hmOf_iQ, Nat.add_sub_cancel_left]
    rfl

  have hSegCombo : ∀ (X Y : ℝ × ℝ) (t : ℝ), 0 ≤ t → t ≤ 1 →
      (1 - t) • X + t • Y ∈ segment ℝ X Y := by
    intro X Y t ht0 ht1
    exact ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩

  have hm_pos_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_ge1
  have hm_ne0_real : (m : ℝ) ≠ 0 := ne_of_gt hm_pos_real

  obtain ⟨hr0_M, hP_r0⟩ := hBlockP iQ j (by rw [hmOf_iQ]; exact hj)
  let r₀ := offOf i.val + j
  have hr0_C : r₀ < cyc_lid.length := Nat.lt_of_lt_of_eq hr0_M hlenP
  let q' : ℝ × ℝ :=
    (1 - β) • (P_rim[r₀]'hr0_M) +
    β • (P_rim[(r₀ + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr0_M)))
  let c₀ : Fin (fc1cSdCard K') := cyc_lid[r₀]'hr0_C
  let c₁ : Fin (fc1cSdCard K') :=
    cyc_lid[(r₀ + 1) % cyc_lid.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr0_C))

  have hPhi_q' : Φ_star q' =
      (1 - β) • (Pi.single c₀ (1 : ℝ) : Fin (fc1cSdCard K') → ℝ) +
      β • (Pi.single c₁ (1 : ℝ) : Fin (fc1cSdCard K') → ℝ) :=
    hPhiRim ⟨r₀, hr0_M⟩ β hβ

  have hj_lt_ui : j < 2 * (wChainOf ((usOf u)[i.val]'i.isLt)).length := by
    rw [hui]; exact hj

  have hc₀_match : ((fc1cSdEquiv K').symm c₀).1 = R_i[j]'(Nat.lt_trans (Nat.lt_succ_self j) hj1) := by
    have htmp := hBlockC i j hj_lt_ui
    dsimp only at htmp
    have hR_eq : fc1cEdgeRimSimps (vMap u) (vMap ((usOf u)[i.val]'i.isLt))
        (tChainOf ((usOf u)[i.val]'i.isLt)) (wChainOf ((usOf u)[i.val]'i.isLt)) = R_i := by
      rw [hui]
    rw [hR_eq] at htmp
    exact (hOfGetElem? (Nat.lt_trans (Nat.lt_succ_self j) hj1) htmp).symm

  have hc₁_and_arc :
      ((fc1cSdEquiv K').symm c₁).1 = R_i[j + 1]'hj1 ∧
      q' ∈ fc1cDualWallArc p₀ Q_u iQ := by
    by_cases hj_lt_m : j < m
    · 
      have hPr0_val : P_rim[r₀]'hr0_M =
          (1 - (j : ℝ) / (m : ℝ)) • c_R + ((j : ℝ) / (m : ℝ)) • m_B := by
        dsimp only [r₀, iQ] at hP_r0 ⊢
        rw [hg_prim_eval1 j hj_lt_m] at hP_r0
        exact hOfGetElem? hr0_M hP_r0
      have hPr0_seg : P_rim[r₀]'hr0_M ∈ segment ℝ c_R m_B := by
        rw [hPr0_val]
        refine hSegCombo c_R m_B ((j : ℝ) / (m : ℝ))
          (div_nonneg (Nat.cast_nonneg j) (le_of_lt hm_pos_real)) ?_
        rw [div_le_one hm_pos_real]
        exact_mod_cast (show j ≤ m by omega)
      obtain ⟨hr1_M, hP_r1⟩ := hBlockP iQ (j + 1) (by rw [hmOf_iQ]; omega)
      have hmod1 : (r₀ + 1) % M = offOf i.val + (j + 1) := by
        dsimp only [r₀]
        have hlt : offOf i.val + j + 1 < M := by dsimp only [iQ] at hr1_M; omega
        rw [Nat.mod_eq_of_lt hlt]; omega
      have hmod1_C : (r₀ + 1) % cyc_lid.length = offOf i.val + (j + 1) := by
        rw [← hlenP]; exact hmod1
      have hj1_lt_ui : j + 1 < 2 * (wChainOf ((usOf u)[i.val]'i.isLt)).length := by
        rw [hui]; change j + 1 < 2 * m; omega
      have hc₁_eq : ((fc1cSdEquiv K').symm c₁).1 = R_i[j + 1]'hj1 := by
        have hcyc_idx : c₁ = cyc_lid[offOf i.val + (j + 1)]'(hBlockC_bd i (j + 1) hj1_lt_ui) := by
          dsimp only [c₁]; congr 1
        rw [hcyc_idx]
        have htmp := hBlockC i (j + 1) hj1_lt_ui
        dsimp only at htmp
        have hR_eq : fc1cEdgeRimSimps (vMap u) (vMap ((usOf u)[i.val]'i.isLt))
            (tChainOf ((usOf u)[i.val]'i.isLt)) (wChainOf ((usOf u)[i.val]'i.isLt)) = R_i := by
          rw [hui]
        rw [hR_eq] at htmp
        exact (hOfGetElem? hj1 htmp).symm
      have hPr1_seg : P_rim[(r₀ + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr0_M)) ∈
          segment ℝ c_R m_B := by
        have hP_idx : P_rim[(r₀ + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr0_M)) =
            P_rim[offOf iQ.val + (j + 1)]'hr1_M := by
          congr 1
        rw [hP_idx]
        by_cases hj1_lt_m : j + 1 < m
        · rw [hg_prim_eval1 (j + 1) hj1_lt_m] at hP_r1
          rw [hOfGetElem? hr1_M hP_r1]
          refine hSegCombo c_R m_B (((j + 1 : ℕ) : ℝ) / (m : ℝ))
            (div_nonneg (Nat.cast_nonneg _) (le_of_lt hm_pos_real)) ?_
          rw [div_le_one hm_pos_real]
          exact_mod_cast (show j + 1 ≤ m by omega)
        · have hj1_eq_m : j + 1 = m := by omega
          have hg_m : (g_prim iQ)[j + 1]? =
              some ((1 - ((0 : ℕ) : ℝ) / (m : ℝ)) • m_B + (((0 : ℕ) : ℝ) / (m : ℝ)) • c_L) := by
            rw [hj1_eq_m, ← Nat.add_zero m]
            exact hg_prim_eval2 0 (by omega)
          rw [hg_m] at hP_r1
          rw [hOfGetElem? hr1_M hP_r1]
          simp only [Nat.cast_zero, zero_div, sub_zero, one_smul, zero_smul, add_zero]
          simpa using hSegCombo c_R m_B 1 (by norm_num) (by norm_num)
      refine ⟨hc₁_eq, Or.inl ?_⟩
      exact (convex_segment c_R m_B) hPr0_seg hPr1_seg (by linarith [hβ.2]) hβ.1 (by ring)
    · 
      let k := j - m
      have hj_eq : j = m + k := by omega
      have hk_lt_m : k < m := by omega
      have hPr0_val : P_rim[r₀]'hr0_M =
          (1 - (k : ℝ) / (m : ℝ)) • m_B + ((k : ℝ) / (m : ℝ)) • c_L := by
        dsimp only [r₀, iQ] at hP_r0 ⊢
        rw [hj_eq, hg_prim_eval2 k hk_lt_m] at hP_r0
        have hidx_eq : P_rim[offOf i.val + j]'hr0_M =
            P_rim[offOf i.val + (m + k)]'(by rw [← hj_eq]; exact hr0_M) := by
          congr 1; rw [hj_eq]
        rw [hidx_eq]
        exact hOfGetElem? _ hP_r0
      have hPr0_seg : P_rim[r₀]'hr0_M ∈ segment ℝ m_B c_L := by
        rw [hPr0_val]
        refine hSegCombo m_B c_L ((k : ℝ) / (m : ℝ))
          (div_nonneg (Nat.cast_nonneg k) (le_of_lt hm_pos_real)) ?_
        rw [div_le_one hm_pos_real]
        exact_mod_cast (show k ≤ m by omega)
      by_cases hk1_lt_m : k + 1 < m
      · obtain ⟨hr1_M, hP_r1⟩ := hBlockP iQ (m + (k + 1)) (by rw [hmOf_iQ]; omega)
        have hmod1 : (r₀ + 1) % M = offOf i.val + (m + (k + 1)) := by
          dsimp only [r₀]
          have hlt : offOf i.val + j + 1 < M := by dsimp only [iQ] at hr1_M; omega
          rw [Nat.mod_eq_of_lt hlt]; omega
        have hmod1_C : (r₀ + 1) % cyc_lid.length = offOf i.val + (j + 1) := by
          rw [← hlenP, hmod1]; omega
        have hj1_lt_ui : j + 1 < 2 * (wChainOf ((usOf u)[i.val]'i.isLt)).length := by
          rw [hui]; change j + 1 < 2 * m; omega
        have hc₁_eq : ((fc1cSdEquiv K').symm c₁).1 = R_i[j + 1]'hj1 := by
          have hcyc_idx : c₁ = cyc_lid[offOf i.val + (j + 1)]'(hBlockC_bd i (j + 1) hj1_lt_ui) := by
            dsimp only [c₁]; congr 1
          rw [hcyc_idx]
          have htmp := hBlockC i (j + 1) hj1_lt_ui
          dsimp only at htmp
          have hR_eq : fc1cEdgeRimSimps (vMap u) (vMap ((usOf u)[i.val]'i.isLt))
              (tChainOf ((usOf u)[i.val]'i.isLt)) (wChainOf ((usOf u)[i.val]'i.isLt)) = R_i := by
            rw [hui]
          rw [hR_eq] at htmp
          exact (hOfGetElem? hj1 htmp).symm
        have hPr1_seg : P_rim[(r₀ + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr0_M)) ∈
            segment ℝ m_B c_L := by
          have hP_idx : P_rim[(r₀ + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr0_M)) =
              P_rim[offOf iQ.val + (m + (k + 1))]'hr1_M := by
            congr 1
          rw [hP_idx]
          rw [hg_prim_eval2 (k + 1) hk1_lt_m] at hP_r1
          rw [hOfGetElem? hr1_M hP_r1]
          refine hSegCombo m_B c_L (((k + 1 : ℕ) : ℝ) / (m : ℝ))
            (div_nonneg (Nat.cast_nonneg _) (le_of_lt hm_pos_real)) ?_
          rw [div_le_one hm_pos_real]
          exact_mod_cast (show k + 1 ≤ m by omega)
        refine ⟨hc₁_eq, Or.inr ?_⟩
        exact (convex_segment m_B c_L) hPr0_seg hPr1_seg (by linarith [hβ.2]) hβ.1 (by ring)
      · 
        have hk1_eq_m : k + 1 = m := by omega
        have hj1_eq_2m : j + 1 = 2 * m := by omega
        have hsum_eq : r₀ + 1 = offOf (i.val + 1) := by
          have hstep := hOffSucc (List.finRange (usOf u).length) g_drop i.val i (hFR_C i.val i.isLt)
          rw [hOffC, hOffC, (hg_drop_props i).1, hui] at hstep
          change offOf i.val + j + 1 = offOf (i.val + 1)
          change offOf (i.val + 1) = offOf i.val + 2 * m at hstep
          omega
        let next_idx := (i.val + 1) % (usOf u).length
        let nextFin : Fin (usOf u).length := ⟨next_idx, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
        let nextFinQ : Fin Q_u.length := ⟨next_idx, Nat.lt_of_lt_of_eq nextFin.isLt hlen.symm⟩
        obtain ⟨hbd_nextP, hP_next0⟩ := hBlockP nextFinQ 0 (by have := hmPos nextFinQ; omega)
        have hWrapMod : (r₀ + 1) % M = offOf next_idx := by
          rw [hsum_eq]
          by_cases hi1 : i.val + 1 < (usOf u).length
          · have heq_next : next_idx = i.val + 1 := Nat.mod_eq_of_lt hi1
            rw [← heq_next]
            exact Nat.mod_eq_of_lt (by omega)
          · have hi1_eq : i.val + 1 = (usOf u).length := by omega
            have hnext0 : next_idx = 0 := by
              dsimp only [next_idx]; rw [hi1_eq, Nat.mod_self]
            have hoff_full : offOf (i.val + 1) = M := by
              dsimp only [offOf]
              have hlenL : L_len.length = (usOf u).length := by simp [L_len]
              rw [hi1_eq, ← hlenL, List.take_length, hM_eq]
            rw [hoff_full, Nat.mod_self, hnext0]
            simp [offOf]
        have hPr1_seg : P_rim[(r₀ + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr0_M)) ∈
            segment ℝ m_B c_L := by
          have hP_idx : P_rim[(r₀ + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr0_M)) =
              P_rim[offOf nextFinQ.val + 0]'hbd_nextP := by
            dsimp only [nextFinQ]; congr 1
          rw [hP_idx]
          have hnext_prev : (nextFinQ.val + Q_u.length - 1) % Q_u.length = iQ.val := by
            dsimp only [nextFinQ, next_idx, iQ]
            rw [hlen]
            exact hPrevOfNext i.val (usOf u).length (by omega) i.isLt
          have hnextQ_eq : nextFinQ.val = nextQ := by
            dsimp only [nextFinQ, next_idx, nextQ, iQ]; rw [hlen]
          have hg0 : (g_prim nextFinQ)[0]? = some c_L := by
            have htot0 : 0 < (g_prim nextFinQ).length := by
              rw [hg_prim_len]; have := hmPos nextFinQ; omega
            dsimp only [g_prim] at htot0 ⊢
            rw [List.getElem?_eq_getElem htot0, Option.some.injEq]
            rw [List.getElem_append_left (by simp; exact hmPos nextFinQ)]
            simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast,
              Nat.cast_zero, zero_div, sub_zero, one_smul, zero_smul, add_zero]
            have hA_next : Q_u[(nextFinQ.val + Q_u.length - 1) % Q_u.length]'
                (Nat.mod_lt _ (Nat.zero_lt_of_lt nextFinQ.isLt)) = B_pt := by
              dsimp only [B_pt]; congr 1
            have hB_next : Q_u[nextFinQ.val]'nextFinQ.isLt = C_pt := by
              dsimp only [C_pt]; congr 1
            rw [hA_next, hB_next]
          rw [hg0] at hP_next0
          rw [hOfGetElem? hbd_nextP hP_next0]
          simpa using hSegCombo m_B c_L 1 (by norm_num) (by norm_num)
        have hm_next_pos : 0 < 2 * (wChainOf ((usOf u)[nextFin.val]'nextFin.isLt)).length := by
          have := (hChainLen nextFin).1; omega
        have hbd_nextC := hBlockC_bd nextFin 0 hm_next_pos
        have hc₁_eq : ((fc1cSdEquiv K').symm c₁).1 = R_i[j + 1]'hj1 := by
          have hcyc_idx : c₁ = cyc_lid[offOf nextFin.val + 0]'hbd_nextC := by
            dsimp only [c₁, nextFin]
            congr 1
            rw [← hlenP, hWrapMod, Nat.add_zero]
          rw [hcyc_idx]
          have hC_next0 := hBlockC nextFin 0 hm_next_pos
          dsimp only at hC_next0
          let v_next := (usOf u)[nextFin.val]'nextFin.isLt
          obtain ⟨hw_next_ge1, hmt_next⟩ := hChainLen nextFin
          obtain ⟨hRnext_len, hRnext_even, _⟩ :=
            hFullRimGet (vMap u) (vMap v_next) (tChainOf v_next) (wChainOf v_next) hmt_next
          have ht0_next : 0 < (tChainOf v_next).length := by
            dsimp only [v_next]; omega
          have h0_Rnext : 0 < (fc1cEdgeRimSimps (vMap u) (vMap v_next)
              (tChainOf v_next) (wChainOf v_next)).length := by
            rw [hRnext_len]; omega
          have hFirstNext : (fc1cEdgeRimSimps (vMap u) (vMap v_next)
              (tChainOf v_next) (wChainOf v_next))[0]'h0_Rnext =
              zhTetFinset ((tChainOf v_next)[0]'ht0_next) :=
            hRnext_even 0 ht0_next h0_Rnext
          have hNextSym : ((fc1cSdEquiv K').symm (cyc_lid[offOf nextFin.val + 0]'hbd_nextC)).1 =
              zhTetFinset ((tChainOf v_next)[0]'ht0_next) := by
            rw [← hFirstNext]
            exact (hOfGetElem? h0_Rnext hC_next0).symm
          have htL_i : (tChainOf ((usOf u)[i.val]'i.isLt)).length - 1 <
              (tChainOf ((usOf u)[i.val]'i.isLt)).length := by
            rw [hui]; change tC.length - 1 < tC.length; omega
          have hCornerEq := hCornerTet i htL_i ht0_next
          have hLastRi : R_i[j + 1]'hj1 =
              zhTetFinset ((tChainOf ((usOf u)[i.val]'i.isLt))[
                (tChainOf ((usOf u)[i.val]'i.isLt)).length - 1]'htL_i) := by
            have hm_lt_tC : m < tC.length := by omega
            have h2m_lt_Ri : 2 * m < R_i.length := by rw [hRi_len]; omega
            have hidx_2m : R_i[j + 1]'hj1 = R_i[2 * m]'h2m_lt_Ri := by
              congr 1
            rw [hidx_2m, hRi_even m hm_lt_tC h2m_lt_Ri]
            have ht_elem : tC[m]'hm_lt_tC =
                (tChainOf ((usOf u)[i.val]'i.isLt))[
                  (tChainOf ((usOf u)[i.val]'i.isLt)).length - 1]'htL_i := by
              have hL_eq : tC = tChainOf ((usOf u)[i.val]'i.isLt) := by
                dsimp only [tC]; rw [hui]
              have hidx_m : m = (tChainOf ((usOf u)[i.val]'i.isLt)).length - 1 := by
                rw [← hL_eq]; omega
              apply Option.some.inj
              rw [← List.getElem?_eq_getElem hm_lt_tC, ← List.getElem?_eq_getElem htL_i,
                hL_eq, hidx_m]
            rw [ht_elem]
          rw [hNextSym, ← hCornerEq, ← hLastRi]
        refine ⟨hc₁_eq, Or.inr ?_⟩
        exact (convex_segment m_B c_L) hPr0_seg hPr1_seg (by linarith [hβ.2]) hβ.1 (by ring)

  obtain ⟨hc₁_match, hq'_arc⟩ := hc₁_and_arc
  have hPhi_eq : Φ_star q = Φ_star q' :=
    (hw_step c₀ c₁ hc₀_match hc₁_match).trans hPhi_q'.symm
  have hq'_Du : q' ∈ D_u := hWallArcSub hq'_arc
  have hq_eq_q' : q = q' := hPhiInj hq hq'_Du hPhi_eq
  refine ⟨i, hui, ?_⟩
  rwa [hq_eq_q']


theorem fc1c_cup_coord_bounds_and_cone_ties {n_amb : ℕ} (K' : ZHCombMan3)
    (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin n_amb → ℝ))
    (σ'_side : Fin K'.n → ℤ)
    (N₂ : ℕ) (tris₂ : List (CombTri N₂))
    (vMap : Fin N₂ → Fin K'.n)
    (pFund : Fin N₂ → ℝ × ℝ) (sh₁ sh₂ : CombTri N₂ → ℤ × ℤ)
    (usOf : Fin N₂ → List (Fin N₂))
    (shOf : (u : Fin N₂) → Fin (usOf u).length → ℤ × ℤ)
    (u : Fin N₂) (b : Bool)
    (tChainOf : Fin N₂ → List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n))
    (wChainOf : Fin N₂ → List (Fin K'.n))
    (Ψ_lid : ℝ × ℝ → (Fin K'.n → ℝ)) :
    let Q_u := List.ofFn (fun i : Fin (usOf u).length =>
      fc1tAddZ2 (pFund ((usOf u)[i.val]'i.isLt)) (shOf u i))
    let D_u := fc1cDualStarSet (pFund u) Q_u
    let Cyl_u : Set R3 := {x : R3 | x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ (x 1, x 2) ∈ D_u}
    let Ψ_cup := fc1cwCupMap (vMap u) (pFund u) vMap (usOf u) Q_u tChainOf wChainOf Ψ_lid
    let C'₁ : Finset (Fin K'.n) := Finset.univ.image vMap
    let sgn : ℤ := if b then 1 else -1
    IsFC1TTwoSidedTorusInMan3 K' ι_K' σ'_side N₂ tris₂ vMap →
    IsFC1CPeriodicDualStarSys tris₂ pFund sh₁ sh₂ usOf shOf →
    (∀ v ∈ usOf u, IsFC1CEdgeLinkChain K' σ'_side N₂ tris₂ vMap u v b (tChainOf v) (wChainOf v)) →
    (∀ q ∈ D_u,
      ∃ (w₀ : Fin K'.n) (s₂ : Finset (Fin K'.n))
        (t_tet : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) (c₁ c₂ c₃ : ℝ),
        t_tet ∈ K'.tets ∧
        w₀ ∉ C'₁ ∧
        (∀ w ∈ zhTetFinset t_tet \ C'₁, σ'_side w = sgn) ∧
        ({vMap u} : Finset (Fin K'.n)) ⊂ {vMap u, w₀} ∧
        {vMap u, w₀} ⊂ s₂ ∧
        s₂ ⊂ zhTetFinset t_tet ∧
        0 ≤ c₁ ∧ 0 ≤ c₂ ∧ 0 ≤ c₃ ∧ c₁ + c₂ + c₃ = 1 ∧
        Ψ_lid q =
          c₁ • simpBarycenter K'.n {vMap u, w₀} +
          c₂ • simpBarycenter K'.n s₂ +
          c₃ • simpBarycenter K'.n (zhTetFinset t_tet)) →
    (∀ pts : List (Fin K'.n → ℝ), 2 ≤ pts.length →
      (∀ (k : ℕ) (hk : k < pts.length - 1) (α : ℝ), α ∈ Set.Icc (0 : ℝ) 1 →
        fc1cInterpChain pts (((k : ℝ) + α) / ((pts.length - 1 : ℕ) : ℝ)) =
          (1 - α) • (pts[k]'(by omega)) + α • (pts[k + 1]'(by omega))) ∧
      (∀ u_ch ∈ Set.Icc (0 : ℝ) 1,
        ∃ (k : ℕ) (hk : k < pts.length - 1) (α : ℝ),
          α ∈ Set.Icc (0 : ℝ) 1 ∧
          ((pts.length - 1 : ℕ) : ℝ) * u_ch = (k : ℝ) + α ∧
          fc1cInterpChain pts u_ch =
            (1 - α) • (pts[k]'(by omega)) + α • (pts[k + 1]'(by omega)))) →
    (∀ (v_u v_v : Fin K'.n) (tC : List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n))
      (wC : List (Fin K'.n)), wC.length + 1 = tC.length →
      let R := fc1cEdgeRimSimps v_u v_v tC wC
      R.length = 2 * wC.length + 1 ∧
      (∀ r : ℕ, ∀ hr : r < tC.length, ∀ h2r : 2 * r < R.length,
        R[2 * r]'h2r = zhTetFinset (tC[r]'hr)) ∧
      (∀ r : ℕ, ∀ hr : r < wC.length, ∀ h2r1 : 2 * r + 1 < R.length,
        R[2 * r + 1]'h2r1 = ({v_u, v_v, wC[r]'hr} : Finset (Fin K'.n)))) →
    (∀ i : Fin (usOf u).length, ∀ hiQ : i.val < Q_u.length,
      ∀ hjQ : (i.val + 1) % (usOf u).length < Q_u.length,
      ∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
        let q := α₀ • pFund u + α₁ • (Q_u[i.val]'hiQ) + α₂ • (Q_u[(i.val + 1) % (usOf u).length]'hjQ)
        q ∈ D_u →
        Ψ_cup (fc1cMkSlabPt 0 q) =
          α₀ • simpBarycenter K'.n {vMap u} +
          α₁ • simpBarycenter K'.n {vMap ((usOf u)[i.val]'i.isLt)} +
          α₂ • simpBarycenter K'.n
            {vMap ((usOf u)[(i.val + 1) % (usOf u).length]'
              (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))}) →
    (∀ i : Fin (usOf u).length,
      let prev := (i.val + (usOf u).length - 1) % (usOf u).length
      let next := (i.val + 1) % (usOf u).length
      let v := (usOf u)[i.val]'i.isLt
      let y_R := (usOf u)[prev]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
      let y_L := (usOf u)[next]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
      let A := Q_u[prev]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) List.length_ofFn.symm)
      let B := Q_u[i.val]'(Nat.lt_of_lt_of_eq i.isLt List.length_ofFn.symm)
      let C := Q_u[next]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) List.length_ofFn.symm)
      let c_R := (1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B
      let m_B := (1 / 2 : ℝ) • pFund u + (1 / 2 : ℝ) • B
      let c_L := (1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
      let fullRim := fc1cEdgeRimSimps (vMap u) (vMap v) (tChainOf v) (wChainOf v)
      let m_cnt := (wChainOf v).length
      let rim_R := (fullRim.take (m_cnt + 1)).reverse
      let rim_L := fullRim.drop m_cnt
      ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        Ψ_cup (fc1cMkSlabPt τ ((1 - s) • m_B + s • c_R)) =
          fc1cEvalWallHalf {vMap u, vMap v} {vMap u, vMap v, vMap y_R} rim_R τ s ∧
        Ψ_cup (fc1cMkSlabPt τ ((1 - s) • m_B + s • c_L)) =
          fc1cEvalWallHalf {vMap u, vMap v} {vMap u, vMap v, vMap y_L} rim_L τ s) →
    ∀ x ∈ Cyl_u,
      let z := Ψ_cup x
      (∀ j : Fin K'.n, z j ≤ z (vMap u)) ∧
      (x 0 = 0 ↔ ∀ w : Fin K'.n, w ∉ C'₁ → z w = 0) ∧
      (0 < x 0 → (∃ w : Fin K'.n, w ∉ C'₁ ∧ 0 < z w) ∧
        (∀ w : Fin K'.n, w ∉ C'₁ → 0 < z w → σ'_side w = sgn)) ∧
      (∀ u' : Fin N₂, u' ≠ u → z (vMap u') = z (vMap u) →
        (x 0 = 1 ∧ Ψ_lid (x 1, x 2) (vMap u') = Ψ_lid (x 1, x 2) (vMap u)) ∨
        (∀ hlen : Q_u.length = (usOf u).length,
          ∃ i : Fin (usOf u).length,
            (usOf u)[i.val]'i.isLt = u' ∧
            (x 1, x 2) ∈ fc1cDualWallArc (pFund u) Q_u ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hlen.symm⟩)) :=
by
  intro Q_u D_u Cyl_u Ψ_cup C'₁ sgn
    hTwoSided hStarSys hEdgeChains hLidFlags hInterpSeg hFullRimGet hCupCore hCupWalls
  have hv_inj : Function.Injective vMap := hTwoSided.2.2.1
  have hSigPM := hTwoSided.2.2.2.2.2.2.2.2.2.1
  have hNoMix := hTwoSided.2.2.2.2.2.2.2.2.2.2
  have hStar_u := hStarSys.2.1 u
  have hus3 : 3 ≤ (usOf u).length := hStar_u.1
  have hus_nd : (usOf u).Nodup := hStar_u.2.1
  have hu_not_us : u ∉ usOf u := hStar_u.2.2.1
  have hQ_len : Q_u.length = (usOf u).length := List.length_ofFn
  have hPrimalFan := hStar_u.2.2.2.2.2.1
  have hSecGauge := hStar_u.2.2.2.2.2.2.2.2.2.2.1
  have hk_pos : 0 < (usOf u).length := by omega
  have hQ_pos : 0 < Q_u.length := by omega
  have hvu_C : vMap u ∈ C'₁ := Finset.mem_image_of_mem vMap (Finset.mem_univ u)
  have hsgn_pm : sgn = 1 ∨ sgn = -1 := by
    dsimp [sgn]
    cases b <;> simp

  have hSlabCoords : ∀ (t : ℝ) (q : ℝ × ℝ) (x : R3),
      (fc1cMkSlabPt t q) 0 = t ∧
      ((fc1cMkSlabPt t q) 1, (fc1cMkSlabPt t q) 2) = q ∧
      fc1cMkSlabPt (x 0) (x 1, x 2) = x := by
    intro t q x
    refine ⟨?_, ?_, ?_⟩
    · simp [fc1cMkSlabPt, BraidClosure.mkR3]
    · ext <;> simp [fc1cMkSlabPt, BraidClosure.mkR3]
    · ext i
      fin_cases i <;> simp [fc1cMkSlabPt, BraidClosure.mkR3]

  have hPrevOfNext : ∀ (idx m : ℕ), 0 < m → idx < m →
      ((idx + 1) % m + m - 1) % m = idx := by
    intro idx m _hm hlt
    by_cases h1 : idx + 1 < m
    · rw [Nat.mod_eq_of_lt h1]
      have hsum : idx + 1 + m - 1 = idx + m := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    · have heq : idx + 1 = m := by omega
      rw [heq, Nat.mod_self]
      have hsub : 0 + m - 1 = idx := by omega
      rw [hsub, Nat.mod_eq_of_lt hlt]

  have hNeSelfNext : ∀ (idx m : ℕ), 3 ≤ m → idx < m → idx ≠ (idx + 1) % m := by
    intro idx m _hm hlt
    by_cases h1 : idx + 1 < m
    · rw [Nat.mod_eq_of_lt h1]; omega
    · have heq : idx + 1 = m := by omega
      rw [heq, Nat.mod_self]; omega

  have hSegMem : ∀ (A B : ℝ × ℝ) (θ : ℝ), 0 ≤ θ → θ ≤ 1 →
      (1 - θ) • A + θ • B ∈ segment ℝ A B := by
    intro A B θ h0 h1
    rw [segment_eq_image]
    exact ⟨θ, ⟨h0, h1⟩, rfl⟩

  have hFinset4Of3 : ∀ (a₁ a₂ a₃ b₁ b₂ b₃ d : Fin K'.n),
      ({a₁, a₂, a₃} : Finset (Fin K'.n)) = {b₁, b₂, b₃} →
      ({a₁, a₂, a₃, d} : Finset (Fin K'.n)) = {b₁, b₂, b₃, d} := by
    intro a₁ a₂ a₃ b₁ b₂ b₃ d h3
    ext x
    have hx := Finset.ext_iff.mp h3 x
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    constructor
    · rintro (h | h | h | h)
      · rcases hx.mp (Or.inl h) with h' | h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr (Or.inl h'))
      · rcases hx.mp (Or.inr (Or.inl h)) with h' | h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr (Or.inl h'))
      · rcases hx.mp (Or.inr (Or.inr h)) with h' | h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr (Or.inl h'))
      · exact Or.inr (Or.inr (Or.inr h))
    · rintro (h | h | h | h)
      · rcases hx.mpr (Or.inl h) with h' | h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr (Or.inl h'))
      · rcases hx.mpr (Or.inr (Or.inl h)) with h' | h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr (Or.inl h'))
      · rcases hx.mpr (Or.inr (Or.inr h)) with h' | h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr (Or.inl h'))
      · exact Or.inr (Or.inr (Or.inr h))

  have hCycTriProps : ∀ (a b_v c : Fin N₂) (τ : CombTri N₂),
      (a, b_v, c) ∈ [(τ.1, τ.2.1, τ.2.2), (τ.2.1, τ.2.2, τ.1), (τ.2.2, τ.1, τ.2.1)] →
      ((a, b_v) ∈ [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)] ∧
        ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n)) = {vMap a, vMap b_v, vMap c}) ∧
      ((c, a) ∈ [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)] ∧
        ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n)) = {vMap a, vMap c, vMap b_v}) := by
    intro a b_v c τ hcyc
    have hPerm23 : ∀ (x y z : Fin K'.n), ({x, y, z} : Finset (Fin K'.n)) = {x, z, y} := by
      intro x y z; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => h.elim Or.inl (fun h' => h'.elim (Or.inr ∘ Or.inr) (Or.inr ∘ Or.inl)),
             fun h => h.elim Or.inl (fun h' => h'.elim (Or.inr ∘ Or.inr) (Or.inr ∘ Or.inl))⟩
    have hRot : ∀ (x y z : Fin K'.n), ({x, y, z} : Finset (Fin K'.n)) = {y, z, x} := by
      intro x y z; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => h.elim (Or.inr ∘ Or.inr) (fun h' => h'.elim Or.inl (Or.inr ∘ Or.inl)),
             fun h => h.elim (Or.inr ∘ Or.inl) (fun h' => h'.elim (Or.inr ∘ Or.inr) Or.inl)⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hcyc
    rcases hcyc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · refine ⟨⟨by simp, rfl⟩, ⟨by simp, hPerm23 _ _ _⟩⟩
    · have hset : ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n)) =
          {vMap τ.2.1, vMap τ.2.2, vMap τ.1} := hRot _ _ _
      refine ⟨⟨by simp, hset⟩, ⟨by simp, hset.trans (hPerm23 _ _ _)⟩⟩
    · have hset : ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n)) =
          {vMap τ.2.2, vMap τ.1, vMap τ.2.1} := (hRot _ _ _).trans (hRot _ _ _)
      refine ⟨⟨by simp, hset⟩, ⟨by simp, hset.trans (hPerm23 _ _ _)⟩⟩

  have hWallArcEq : ∀ (idx : Fin (usOf u).length) (hlen : Q_u.length = (usOf u).length),
      let prev := (idx.val + (usOf u).length - 1) % (usOf u).length
      let next := (idx.val + 1) % (usOf u).length
      let A := Q_u[prev]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt)) List.length_ofFn.symm)
      let B := Q_u[idx.val]'(Nat.lt_of_lt_of_eq idx.isLt List.length_ofFn.symm)
      let C := Q_u[next]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt)) List.length_ofFn.symm)
      let c_R := (1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B
      let m_B := (1 / 2 : ℝ) • pFund u + (1 / 2 : ℝ) • B
      let c_L := (1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
      fc1cDualWallArc (pFund u) Q_u ⟨idx.val, Nat.lt_of_lt_of_eq idx.isLt hlen.symm⟩ =
        segment ℝ c_R m_B ∪ segment ℝ m_B c_L := by
    intro idx hlen prev next A B C c_R m_B c_L
    let iQ' : Fin Q_u.length := ⟨idx.val, Nat.lt_of_lt_of_eq idx.isLt hlen.symm⟩
    let iv : ℕ := idx.val
    have hprev_eq : (iQ'.val + Q_u.length - 1) % Q_u.length = prev := by
      change (iv + Q_u.length - 1) % Q_u.length = (iv + (usOf u).length - 1) % (usOf u).length
      rw [hlen]
    have hnext_eq : (iQ'.val + 1) % Q_u.length = next := by
      change (iv + 1) % Q_u.length = (iv + 1) % (usOf u).length
      rw [hlen]
    have hA : Q_u[(iQ'.val + Q_u.length - 1) % Q_u.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt iQ'.isLt)) = A := by
      dsimp only [A]; congr 1
    have hB : Q_u[iQ'.val]'iQ'.isLt = B := rfl
    have hC : Q_u[(iQ'.val + 1) % Q_u.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt iQ'.isLt)) = C := by
      dsimp only [C]; congr 1
    change (let prev' := (iQ'.val + Q_u.length - 1) % Q_u.length
      let next' := (iQ'.val + 1) % Q_u.length
      let A' := Q_u[prev']'(Nat.mod_lt _ (Nat.zero_lt_of_lt iQ'.isLt))
      let B' := Q_u[iQ'.val]'iQ'.isLt
      let C' := Q_u[next']'(Nat.mod_lt _ (Nat.zero_lt_of_lt iQ'.isLt))
      segment ℝ ((1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • A' + (1 / 3 : ℝ) • B')
        ((1 / 2 : ℝ) • pFund u + (1 / 2 : ℝ) • B') ∪
      segment ℝ ((1 / 2 : ℝ) • pFund u + (1 / 2 : ℝ) • B')
        ((1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • B' + (1 / 3 : ℝ) • C')) =
      segment ℝ c_R m_B ∪ segment ℝ m_B c_L
    dsimp only
    rw [hA, hB, hC]

  have hTriHull3 : ∀ (A₀ A₁ A₂ q : ℝ × ℝ),
      q ∈ triHull2D (A₀, A₁, A₂) ↔
        ∃ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧
          α₀ + α₁ + α₂ = 1 ∧ q = α₀ • A₀ + α₁ • A₁ + α₂ • A₂ := by
    intro A₀ A₁ A₂ q
    let H : Set (ℝ × ℝ) := {p | ∃ α₀ α₁ α₂ : ℝ,
      0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧ p = α₀ • A₀ + α₁ • A₁ + α₂ • A₂}
    constructor
    · intro hq
      have hSub : ({A₀, A₁, A₂} : Set (ℝ × ℝ)) ⊆ H := by
        intro p hp
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with rfl | rfl | rfl
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      have hConv : Convex ℝ H := by
        rintro x ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hαs, rfl⟩
               y ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβs, rfl⟩ a b ha hb hab
        refine ⟨a * α₀ + b * β₀, a * α₁ + b * β₁, a * α₂ + b * β₂,
          add_nonneg (mul_nonneg ha hα₀) (mul_nonneg hb hβ₀),
          add_nonneg (mul_nonneg ha hα₁) (mul_nonneg hb hβ₁),
          add_nonneg (mul_nonneg ha hα₂) (mul_nonneg hb hβ₂),
          by nlinarith, ?_⟩
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
      exact convexHull_min hSub hConv hq
    · rintro ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hαs, rfl⟩
      have hA₀ : A₀ ∈ triHull2D (A₀, A₁, A₂) := subset_convexHull ℝ _ (by simp)
      have hA₁ : A₁ ∈ triHull2D (A₀, A₁, A₂) := subset_convexHull ℝ _ (by simp)
      have hA₂ : A₂ ∈ triHull2D (A₀, A₁, A₂) := subset_convexHull ℝ _ (by simp)
      have hC : Convex ℝ (triHull2D (A₀, A₁, A₂)) := convex_convexHull ℝ _
      by_cases h12 : α₁ + α₂ = 0
      · have h1 : α₁ = 0 := by linarith
        have h2 : α₂ = 0 := by linarith
        have h0 : α₀ = 1 := by linarith
        rw [h0, h1, h2]
        simpa using hA₀
      · have h12_pos : 0 < α₁ + α₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12)
        have h12_ne : α₁ + α₂ ≠ 0 := ne_of_gt h12_pos
        let p : ℝ × ℝ := (α₁ / (α₁ + α₂)) • A₁ + (α₂ / (α₁ + α₂)) • A₂
        have hp : p ∈ triHull2D (A₀, A₁, A₂) :=
          hC hA₁ hA₂ (div_nonneg hα₁ (le_of_lt h12_pos)) (div_nonneg hα₂ (le_of_lt h12_pos))
            (by rw [← add_div, div_self h12_ne])
        have hq_mem : α₀ • A₀ + (α₁ + α₂) • p ∈ triHull2D (A₀, A₁, A₂) :=
          hC hA₀ hp hα₀ (le_of_lt h12_pos) (by linarith)
        have hq_eq : α₀ • A₀ + (α₁ + α₂) • p = α₀ • A₀ + α₁ • A₁ + α₂ • A₂ := by
          ext <;> simp only [p, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
            field_simp <;> ring
        rwa [hq_eq] at hq_mem

  have hBarySingle : ∀ (v j : Fin K'.n),
      simpBarycenter K'.n {v} j = if j = v then 1 else 0 := by
    intro v j
    simp [simpBarycenter]

  have hBaryOne : ∀ (S : Finset (Fin K'.n)), vMap u ∈ S →
      ∀ j : Fin K'.n,
        0 ≤ simpBarycenter K'.n S j ∧
        simpBarycenter K'.n S j ≤ simpBarycenter K'.n S (vMap u) ∧
        (0 < simpBarycenter K'.n S j ↔ j ∈ S) ∧
        (simpBarycenter K'.n S j = simpBarycenter K'.n S (vMap u) ↔ j ∈ S) := by
    intro S hvu j
    have hpos_nat : 0 < S.card := Finset.Nonempty.card_pos ⟨vMap u, hvu⟩
    have hpos_real : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hpos_nat
    have hinv_pos : (0 : ℝ) < 1 / (S.card : ℝ) := div_pos zero_lt_one hpos_real
    have hvu_val : simpBarycenter K'.n S (vMap u) = 1 / (S.card : ℝ) := by
      simp [simpBarycenter, hvu]
    rw [hvu_val]
    by_cases hj : j ∈ S
    · have hj_val : simpBarycenter K'.n S j = 1 / (S.card : ℝ) := by simp [simpBarycenter, hj]
      rw [hj_val]
      exact ⟨le_of_lt hinv_pos, le_refl _, ⟨fun _ => hj, fun _ => hinv_pos⟩,
        ⟨fun _ => hj, fun _ => rfl⟩⟩
    · have hj_val : simpBarycenter K'.n S j = 0 := by simp [simpBarycenter, hj]
      rw [hj_val]
      exact ⟨le_refl 0, le_of_lt hinv_pos,
        ⟨fun h => absurd h (lt_irrefl 0), fun h => absurd h hj⟩,
        ⟨fun h => absurd h (ne_of_lt hinv_pos), fun h => absurd h hj⟩⟩

  have hBary4Props : ∀ (S₀ S₁ S₂ S₃ : Finset (Fin K'.n)) (γ₀ γ₁ γ₂ γ₃ : ℝ),
      vMap u ∈ S₀ → vMap u ∈ S₁ → vMap u ∈ S₂ → vMap u ∈ S₃ →
      0 ≤ γ₀ → 0 ≤ γ₁ → 0 ≤ γ₂ → 0 ≤ γ₃ →
      let y : Fin K'.n → ℝ :=
        γ₀ • simpBarycenter K'.n S₀ + γ₁ • simpBarycenter K'.n S₁ +
        γ₂ • simpBarycenter K'.n S₂ + γ₃ • simpBarycenter K'.n S₃
      (∀ j : Fin K'.n, y j ≤ y (vMap u)) ∧
      (∀ j : Fin K'.n, 0 < y j ↔
        (0 < γ₀ ∧ j ∈ S₀) ∨ (0 < γ₁ ∧ j ∈ S₁) ∨ (0 < γ₂ ∧ j ∈ S₂) ∨ (0 < γ₃ ∧ j ∈ S₃)) ∧
      (∀ j : Fin K'.n, y j = y (vMap u) →
        (0 < γ₀ → j ∈ S₀) ∧ (0 < γ₁ → j ∈ S₁) ∧ (0 < γ₂ → j ∈ S₂) ∧ (0 < γ₃ → j ∈ S₃)) := by
    intro S₀ S₁ S₂ S₃ γ₀ γ₁ γ₂ γ₃ hv₀ hv₁ hv₂ hv₃ hγ₀ hγ₁ hγ₂ hγ₃ y
    have hTerm : ∀ (S : Finset (Fin K'.n)) (γ : ℝ) (j : Fin K'.n),
        vMap u ∈ S → 0 ≤ γ →
        0 ≤ γ * simpBarycenter K'.n S j ∧
        γ * simpBarycenter K'.n S j ≤ γ * simpBarycenter K'.n S (vMap u) ∧
        (0 < γ * simpBarycenter K'.n S j ↔ 0 < γ ∧ j ∈ S) ∧
        (γ * (simpBarycenter K'.n S (vMap u) - simpBarycenter K'.n S j) = 0 → 0 < γ → j ∈ S) := by
      intro S γ j hvu hγ
      obtain ⟨hnn, hle, hpos_iff, heq_iff⟩ := hBaryOne S hvu j
      refine ⟨mul_nonneg hγ hnn, mul_le_mul_of_nonneg_left hle hγ, ?_, ?_⟩
      · constructor
        · intro hp
          have hγ_pos : 0 < γ := by
            rcases eq_or_lt_of_le hγ with rfl | hlt
            · simp at hp
            · exact hlt
          have hb_pos : 0 < simpBarycenter K'.n S j := by
            rcases eq_or_lt_of_le hnn with heq | hlt
            · rw [← heq] at hp; simp at hp
            · exact hlt
          exact ⟨hγ_pos, hpos_iff.mp hb_pos⟩
        · rintro ⟨hγ_pos, hj_in⟩
          exact mul_pos hγ_pos (hpos_iff.mpr hj_in)
      · intro hmul hγ_pos
        rcases mul_eq_zero.mp hmul with h0 | hsub
        · linarith
        · exact heq_iff.mp (sub_eq_zero.mp hsub).symm
    refine ⟨fun j => ?_, fun j => ?_, fun j hj_eq => ?_⟩
    · simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h0 := (hTerm S₀ γ₀ j hv₀ hγ₀).2.1
      have h1 := (hTerm S₁ γ₁ j hv₁ hγ₁).2.1
      have h2 := (hTerm S₂ γ₂ j hv₂ hγ₂).2.1
      have h3 := (hTerm S₃ γ₃ j hv₃ hγ₃).2.1
      linarith
    · simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      obtain ⟨h0_nn, _, h0_p, _⟩ := hTerm S₀ γ₀ j hv₀ hγ₀
      obtain ⟨h1_nn, _, h1_p, _⟩ := hTerm S₁ γ₁ j hv₁ hγ₁
      obtain ⟨h2_nn, _, h2_p, _⟩ := hTerm S₂ γ₂ j hv₂ hγ₂
      obtain ⟨h3_nn, _, h3_p, _⟩ := hTerm S₃ γ₃ j hv₃ hγ₃
      constructor
      · intro hy_pos
        by_contra h_none
        push_neg at h_none
        have np0 : ¬ (0 < γ₀ * simpBarycenter K'.n S₀ j) :=
          fun hp => h_none.1 (h0_p.mp hp).1 (h0_p.mp hp).2
        have np1 : ¬ (0 < γ₁ * simpBarycenter K'.n S₁ j) :=
          fun hp => h_none.2.1 (h1_p.mp hp).1 (h1_p.mp hp).2
        have np2 : ¬ (0 < γ₂ * simpBarycenter K'.n S₂ j) :=
          fun hp => h_none.2.2.1 (h2_p.mp hp).1 (h2_p.mp hp).2
        have np3 : ¬ (0 < γ₃ * simpBarycenter K'.n S₃ j) :=
          fun hp => h_none.2.2.2 (h3_p.mp hp).1 (h3_p.mp hp).2
        linarith
      · intro h_or
        rcases h_or with h0 | h1 | h2 | h3
        · have := h0_p.mpr h0; linarith
        · have := h1_p.mpr h1; linarith
        · have := h2_p.mpr h2; linarith
        · have := h3_p.mpr h3; linarith
    · simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj_eq
      obtain ⟨_, h0_le, _, h0_tie⟩ := hTerm S₀ γ₀ j hv₀ hγ₀
      obtain ⟨_, h1_le, _, h1_tie⟩ := hTerm S₁ γ₁ j hv₁ hγ₁
      obtain ⟨_, h2_le, _, h2_tie⟩ := hTerm S₂ γ₂ j hv₂ hγ₂
      obtain ⟨_, h3_le, _, h3_tie⟩ := hTerm S₃ γ₃ j hv₃ hγ₃
      have hd0 : γ₀ * (simpBarycenter K'.n S₀ (vMap u) - simpBarycenter K'.n S₀ j) = 0 := by linarith
      have hd1 : γ₁ * (simpBarycenter K'.n S₁ (vMap u) - simpBarycenter K'.n S₁ j) = 0 := by linarith
      have hd2 : γ₂ * (simpBarycenter K'.n S₂ (vMap u) - simpBarycenter K'.n S₂ j) = 0 := by linarith
      have hd3 : γ₃ * (simpBarycenter K'.n S₃ (vMap u) - simpBarycenter K'.n S₃ j) = 0 := by linarith
      exact ⟨h0_tie hd0, h1_tie hd1, h2_tie hd2, h3_tie hd3⟩

  have hWallHalfCone : ∀ (idx idx_end : Fin (usOf u).length) (isRight : Bool) (r t s : ℝ),
      0 < t → t < r → r ≤ 1 → s ∈ Set.Icc (0 : ℝ) 1 →
      let v := (usOf u)[idx.val]'idx.isLt
      let y_end := (usOf u)[idx_end.val]'idx_end.isLt
      let fullRim := fc1cEdgeRimSimps (vMap u) (vMap v) (tChainOf v) (wChainOf v)
      let m_cnt := (wChainOf v).length
      let rimHalf := if isRight then (fullRim.take (m_cnt + 1)).reverse else fullRim.drop m_cnt
      (∃ τ_end ∈ tris₂,
        (if isRight then (v, u) else (u, v)) ∈
          [(τ_end.1, τ_end.2.1), (τ_end.2.1, τ_end.2.2), (τ_end.2.2, τ_end.1)] ∧
        ({vMap τ_end.1, vMap τ_end.2.1, vMap τ_end.2.2} : Finset (Fin K'.n)) =
          {vMap u, vMap v, vMap y_end}) →
      let z := (1 - r) • simpBarycenter K'.n {vMap u} +
        r • fc1cEvalWallHalf {vMap u, vMap v} {vMap u, vMap v, vMap y_end} rimHalf (t / r) s
      (∀ j : Fin K'.n, z j ≤ z (vMap u)) ∧
      ((∃ w : Fin K'.n, w ∉ C'₁ ∧ 0 < z w) ∧
        (∀ w : Fin K'.n, w ∉ C'₁ → 0 < z w → σ'_side w = sgn)) ∧
      (∀ u' : Fin N₂, u' ≠ u → z (vMap u') = z (vMap u) →
        r = 1 ∧ (u' = v ∨ (u' = y_end ∧ s = 1))) := by
    intro idx idx_end isRight r t s ht_pos htr hr1 hs_mem
      v y_end fullRim m_cnt rimHalf hτ_end z
    have hr_pos : 0 < r := lt_trans ht_pos htr
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    have hv_mem : v ∈ usOf u := List.getElem_mem idx.isLt
    have hCh := hEdgeChains v hv_mem
    let tC := tChainOf v
    let wC := wChainOf v
    have htC_len_def : (tChainOf v).length = tC.length := rfl
    have hwC_len_def : (wChainOf v).length = m_cnt := rfl
    have hwC_len_def2 : wC.length = m_cnt := rfl
    have htC_len2 : 2 ≤ tC.length := hCh.2.1
    have hmt : m_cnt + 1 = tC.length := hCh.2.2.1
    have hm1 : 1 ≤ m_cnt := by omega
    have hWC : ∀ w ∈ wC, w ∉ C'₁ ∧ σ'_side w = sgn := hCh.2.2.2.2.2.1
    have hTC_mem : ∀ t_a ∈ tC,
        t_a ∈ K'.tets ∧ ({vMap u, vMap v} : Finset (Fin K'.n)) ⊆ zhTetFinset t_a ∧
        ∃ z₀ ∈ zhTetFinset t_a \ C'₁, σ'_side z₀ = sgn :=
      fun t_a ht_a => (hCh.2.2.2.2.2.2.1 t_a).mpr ht_a
    have hCh_R := hCh.2.2.2.2.2.2.2.1
    have hCh_mid := hCh.2.2.2.2.2.2.2.2.1
    have hCh_L := hCh.2.2.2.2.2.2.2.2.2
    have hTC_sgn : ∀ t_a ∈ tC, ∀ w ∈ zhTetFinset t_a \ C'₁, σ'_side w = sgn := by
      intro t_a ht_a w hw
      rcases Finset.mem_sdiff.mp hw with ⟨hw_tet, hw_notC⟩
      obtain ⟨ht_tet, huv_sub, z₀, hz₀_sdiff, hz₀_sgn⟩ := hTC_mem t_a ht_a
      have hvu_tet : vMap u ∈ zhTetFinset t_a := huv_sub (by simp)
      have hz₀_tet : z₀ ∈ zhTetFinset t_a := (Finset.mem_sdiff.mp hz₀_sdiff).1
      have hne : (zhTetFinset t_a ∩ C'₁).Nonempty := ⟨vMap u, Finset.mem_inter.mpr ⟨hvu_tet, hvu_C⟩⟩
      rcases hsgn_pm with hs1 | hsm1
      · rcases hSigPM t_a ht_tet hne w hw_tet hw_notC with hw_neg | hw_pos
        · exfalso
          exact hNoMix t_a ht_tet hne ⟨⟨w, hw_tet, hw_neg⟩, ⟨z₀, hz₀_tet, hz₀_sgn.trans hs1⟩⟩
        · exact hw_pos.trans hs1.symm
      · rcases hSigPM t_a ht_tet hne w hw_tet hw_notC with hw_neg | hw_pos
        · exact hw_neg.trans hsm1.symm
        · exfalso
          exact hNoMix t_a ht_tet hne ⟨⟨z₀, hz₀_tet, hz₀_sgn.trans hsm1⟩, ⟨w, hw_tet, hw_pos⟩⟩
    obtain ⟨hFR_len, hFR_even, hFR_odd⟩ := hFullRimGet (vMap u) (vMap v) tC wC hmt
    have hFR_len' : fullRim.length = 2 * m_cnt + 1 := hFR_len
    have hvv_C : vMap v ∈ C'₁ := Finset.mem_image_of_mem vMap (Finset.mem_univ v)
    have hvy_C : vMap y_end ∈ C'₁ := Finset.mem_image_of_mem vMap (Finset.mem_univ y_end)
    have hFR_base : ∀ j : ℕ, ∀ hj : j < fullRim.length,
        vMap u ∈ fullRim[j]'hj ∧ ∀ w ∈ (fullRim[j]'hj) \ C'₁, σ'_side w = sgn := by
      intro j hj
      have hpar : ∃ a, j = 2 * a ∨ j = 2 * a + 1 := ⟨j / 2, by omega⟩
      rcases hpar with ⟨a, rfl | rfl⟩
      · have ha : a < tC.length := by omega
        rw [hFR_even a ha hj]
        have ht_mem : tC[a]'ha ∈ tC := List.getElem_mem ha
        exact ⟨(hTC_mem _ ht_mem).2.1 (by simp), hTC_sgn _ ht_mem⟩
      · have ha : a < wC.length := by omega
        rw [hFR_odd a ha hj]
        refine ⟨by simp, ?_⟩
        intro w hw
        rcases Finset.mem_sdiff.mp hw with ⟨hw_in, hw_notC⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
        rcases hw_in with rfl | rfl | rfl
        · exact absurd hvu_C hw_notC
        · exact absurd hvv_C hw_notC
        · exact (hWC _ (List.getElem_mem ha)).2
    have hLastDOfPos : ∀ (L : List (Finset (Fin K'.n))) (d : Finset (Fin K'.n)) (h : 0 < L.length),
        L.getLastD d = L[L.length - 1]'(by omega) := by
      intro L d h
      have hne : L ≠ [] := List.ne_nil_of_length_pos h
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne,
        Option.getD_some, List.getLast_eq_getElem hne]
    have hRH_pkg :
        rimHalf.length = m_cnt + 1 ∧
        (∃ w_end : Fin K'.n, w_end ∉ C'₁ ∧ σ'_side w_end = sgn ∧
          rimHalf.getLastD {vMap u, vMap v, vMap y_end} = {vMap u, vMap v, vMap y_end, w_end}) ∧
        (∀ k_ch : ℕ, ∀ hk0 : k_ch < rimHalf.length, ∀ hk1 : k_ch + 1 < rimHalf.length,
          vMap u ∈ rimHalf[k_ch]'hk0 ∧
          vMap u ∈ rimHalf[k_ch + 1]'hk1 ∧
          (∀ w ∈ (rimHalf[k_ch]'hk0) \ C'₁, σ'_side w = sgn) ∧
          (∀ w ∈ (rimHalf[k_ch + 1]'hk1) \ C'₁, σ'_side w = sgn) ∧
          (∃ w_a : Fin K'.n, w_a ∉ C'₁ ∧ w_a ∈ rimHalf[k_ch]'hk0 ∧ w_a ∈ rimHalf[k_ch + 1]'hk1)) := by
      dsimp only [rimHalf]
      rcases hτ_end with ⟨τ_end, hτ_mem, hτ_edge, hτ_set⟩
      cases isRight
      · simp only [Bool.false_eq_true, ↓reduceIte] at hτ_edge ⊢
        have hlen_d : (fullRim.drop m_cnt).length = m_cnt + 1 := by
          rw [List.length_drop, hFR_len']; omega
        refine ⟨hlen_d, ?_, ?_⟩
        · have hwL : wC.length - 1 < wC.length := by omega
          have htL : tC.length - 1 < tC.length := by omega
          let w_end := wC[wC.length - 1]'hwL
          obtain ⟨hwe_notC, hwe_sgn⟩ := hWC w_end (List.getElem_mem hwL)
          refine ⟨w_end, hwe_notC, hwe_sgn, ?_⟩
          rw [hLastDOfPos _ _ (by omega), List.getElem_drop]
          have h2m_lt : 2 * m_cnt < fullRim.length := by omega
          have hget_eq : fullRim[m_cnt + ((fullRim.drop m_cnt).length - 1)]'(by omega) =
              fullRim[2 * m_cnt]'h2m_lt := by congr 1; omega
          rw [hget_eq, hFR_even m_cnt (by omega) h2m_lt]
          have ht_eq : tC[m_cnt]'(by omega) = tC[tC.length - 1]'htL := by congr 1; omega
          rw [ht_eq, hCh_L τ_end hτ_mem hτ_edge htL hwL]
          exact hFinset4Of3 _ _ _ _ _ _ w_end hτ_set
        · intro k_ch hk0 hk1
          rw [List.getElem_drop, List.getElem_drop]
          have hj0 : m_cnt + k_ch < fullRim.length := by omega
          have hj1 : m_cnt + (k_ch + 1) < fullRim.length := by omega
          refine ⟨(hFR_base _ hj0).1, (hFR_base _ hj1).1, (hFR_base _ hj0).2, (hFR_base _ hj1).2, ?_⟩
          have hpar : ∃ a, m_cnt + k_ch = 2 * a ∨ m_cnt + k_ch = 2 * a + 1 :=
            ⟨(m_cnt + k_ch) / 2, by omega⟩
          rcases hpar with ⟨a, hev | hodd⟩
          · have ha_lo : 1 ≤ a := by omega
            have ha_hi : a < wC.length := by omega
            let w_a := wC[a]'ha_hi
            refine ⟨w_a, (hWC w_a (List.getElem_mem ha_hi)).1, ?_, ?_⟩
            · have h_eq : fullRim[m_cnt + k_ch]'hj0 = fullRim[2 * a]'(by omega) := by congr 1
              rw [h_eq, hFR_even a (by omega) (by omega)]
              have hr_lt : (a - 1) + 1 < (wChainOf v).length := by omega
              have htr_lt : (a - 1) + 1 < (tChainOf v).length := by omega
              have ht_idx : tC[a]'(by omega) = (tChainOf v)[(a - 1) + 1]'htr_lt := by
                dsimp only [tC]; congr 1; omega
              rw [ht_idx, hCh_mid (a - 1) hr_lt htr_lt]
              have hw_idx : w_a = (wChainOf v)[(a - 1) + 1]'hr_lt := by
                dsimp only [w_a, wC]; congr 1; omega
              rw [hw_idx]; simp
            · have h_eq : fullRim[m_cnt + (k_ch + 1)]'hj1 = fullRim[2 * a + 1]'(by omega) := by
                congr 1; omega
              rw [h_eq, hFR_odd a ha_hi (by omega)]
              simp [w_a]
          · have ha_hi : a < wC.length := by omega
            let w_a := wC[a]'ha_hi
            refine ⟨w_a, (hWC w_a (List.getElem_mem ha_hi)).1, ?_, ?_⟩
            · have h_eq : fullRim[m_cnt + k_ch]'hj0 = fullRim[2 * a + 1]'(by omega) := by congr 1
              rw [h_eq, hFR_odd a ha_hi (by omega)]
              simp [w_a]
            · have h_eq : fullRim[m_cnt + (k_ch + 1)]'hj1 = fullRim[2 * (a + 1)]'(by omega) := by
                congr 1; omega
              rw [h_eq, hFR_even (a + 1) (by omega) (by omega)]
              by_cases ha1 : a + 1 < m_cnt
              · have hr_lt : a + 1 < (wChainOf v).length := ha1
                have htr_lt : a + 1 < (tChainOf v).length := by omega
                rw [show tC[a + 1]'(by omega) = (tChainOf v)[a + 1]'htr_lt from rfl,
                  hCh_mid a hr_lt htr_lt]
                simp [w_a, wC]
              · have ha1_eq : a + 1 = m_cnt := by omega
                have htL : (tChainOf v).length - 1 < (tChainOf v).length := by omega
                have hwL : (wChainOf v).length - 1 < (wChainOf v).length := by omega
                have ht_idx : tC[a + 1]'(by omega) = (tChainOf v)[(tChainOf v).length - 1]'htL := by
                  dsimp only [tC]; congr 1; omega
                rw [ht_idx, hCh_L τ_end hτ_mem hτ_edge htL hwL]
                have hw_idx : w_a = (wChainOf v)[(wChainOf v).length - 1]'hwL := by
                  dsimp only [w_a, wC]; congr 1; omega
                rw [hw_idx]; simp
      · simp only [↓reduceIte] at hτ_edge ⊢
        have htake_len : (fullRim.take (m_cnt + 1)).length = m_cnt + 1 := by
          rw [List.length_take, hFR_len']; omega
        have hlen_r : (fullRim.take (m_cnt + 1)).reverse.length = m_cnt + 1 := by
          rw [List.length_reverse, htake_len]
        refine ⟨hlen_r, ?_, ?_⟩
        · have hw0 : 0 < (wChainOf v).length := by omega
          have ht0 : 0 < (tChainOf v).length := by omega
          let w_end := (wChainOf v)[0]'hw0
          obtain ⟨hwe_notC, hwe_sgn⟩ := hWC w_end (List.getElem_mem hw0)
          refine ⟨w_end, hwe_notC, hwe_sgn, ?_⟩
          rw [hLastDOfPos _ _ (by omega), List.getElem_reverse, List.getElem_take]
          have h0_lt : 0 < fullRim.length := by omega
          have hget_eq : fullRim[(fullRim.take (m_cnt + 1)).length - 1 -
              ((fullRim.take (m_cnt + 1)).reverse.length - 1)]'(by omega) =
              fullRim[0]'h0_lt := by congr 1; omega
          have h0_ev : fullRim[0]'h0_lt = zhTetFinset ((tChainOf v)[0]'ht0) :=
            hFR_even 0 ht0 h0_lt
          rw [hget_eq, h0_ev, hCh_R τ_end hτ_mem hτ_edge ht0 hw0]
          exact hFinset4Of3 _ _ _ _ _ _ w_end hτ_set
        · intro k_ch hk0 hk1
          rw [List.getElem_reverse, List.getElem_take, List.getElem_reverse, List.getElem_take]
          have hj1_lt : (m_cnt - 1 - k_ch) + 1 < fullRim.length := by omega
          have hj0_lt : m_cnt - 1 - k_ch < fullRim.length := by omega
          have h_eq0 : fullRim[(fullRim.take (m_cnt + 1)).length - 1 - k_ch]'(by omega) =
              fullRim[(m_cnt - 1 - k_ch) + 1]'hj1_lt := by congr 1; omega
          have h_eq1 : fullRim[(fullRim.take (m_cnt + 1)).length - 1 - (k_ch + 1)]'(by omega) =
              fullRim[m_cnt - 1 - k_ch]'hj0_lt := by congr 1; omega
          rw [h_eq0, h_eq1]
          refine ⟨(hFR_base _ hj1_lt).1, (hFR_base _ hj0_lt).1,
            (hFR_base _ hj1_lt).2, (hFR_base _ hj0_lt).2, ?_⟩
          have hpar : ∃ a, m_cnt - 1 - k_ch = 2 * a ∨ m_cnt - 1 - k_ch = 2 * a + 1 :=
            ⟨(m_cnt - 1 - k_ch) / 2, by omega⟩
          rcases hpar with ⟨a, hev | hodd⟩
          · have ha_hi : a < wC.length := by omega
            let w_a := wC[a]'ha_hi
            refine ⟨w_a, (hWC w_a (List.getElem_mem ha_hi)).1, ?_, ?_⟩
            · have h_o : fullRim[(m_cnt - 1 - k_ch) + 1]'hj1_lt = fullRim[2 * a + 1]'(by omega) := by
                congr 1; omega
              rw [h_o, hFR_odd a ha_hi (by omega)]
              simp [w_a]
            · have h_e : fullRim[m_cnt - 1 - k_ch]'hj0_lt = fullRim[2 * a]'(by omega) := by congr 1
              rw [h_e, hFR_even a (by omega) (by omega)]
              by_cases ha0 : a = 0
              · have hw0 : 0 < (wChainOf v).length := by omega
                have ht0 : 0 < (tChainOf v).length := by omega
                have ht_idx : tC[a]'(by omega) = (tChainOf v)[0]'ht0 := by
                  dsimp only [tC]; congr 1
                rw [ht_idx, hCh_R τ_end hτ_mem hτ_edge ht0 hw0]
                have hw_idx : w_a = (wChainOf v)[0]'hw0 := by dsimp only [w_a, wC]; congr 1
                rw [hw_idx]; simp
              · have hr_lt : (a - 1) + 1 < (wChainOf v).length := by omega
                have htr_lt : (a - 1) + 1 < (tChainOf v).length := by omega
                have ht_idx : tC[a]'(by omega) = (tChainOf v)[(a - 1) + 1]'htr_lt := by
                  dsimp only [tC]; congr 1; omega
                rw [ht_idx, hCh_mid (a - 1) hr_lt htr_lt]
                have hw_idx : w_a = (wChainOf v)[(a - 1) + 1]'hr_lt := by
                  dsimp only [w_a, wC]; congr 1; omega
                rw [hw_idx]; simp
          · have ha1_hi : a + 1 < m_cnt := by omega
            have ha_hi : a < wC.length := by omega
            let w_a := wC[a]'ha_hi
            refine ⟨w_a, (hWC w_a (List.getElem_mem ha_hi)).1, ?_, ?_⟩
            · have h_e : fullRim[(m_cnt - 1 - k_ch) + 1]'hj1_lt = fullRim[2 * (a + 1)]'(by omega) := by
                congr 1; omega
              rw [h_e, hFR_even (a + 1) (by omega) (by omega)]
              have hr_lt : a + 1 < (wChainOf v).length := ha1_hi
              have htr_lt : a + 1 < (tChainOf v).length := by omega
              rw [show tC[a + 1]'(by omega) = (tChainOf v)[a + 1]'htr_lt from rfl,
                hCh_mid a hr_lt htr_lt]
              simp [w_a, wC]
            · have h_o : fullRim[m_cnt - 1 - k_ch]'hj0_lt = fullRim[2 * a + 1]'(by omega) := by congr 1
              rw [h_o, hFR_odd a ha_hi (by omega)]
              simp [w_a]
    rcases hRH_pkg with ⟨hRH_len, ⟨w_end, hwe_notC, hwe_sgn, hRH_last⟩, hRH_adj⟩
    let τ := t / r
    have hτ_pos : 0 < τ := div_pos ht_pos hr_pos
    have hnot_max0 : ¬ (max τ s ≤ 0) := not_le.mpr (lt_of_lt_of_le hτ_pos (le_max_left τ s))
    have hrτ : r * τ = t := mul_div_cancel₀ t hr_ne
    by_cases hs_le_τ : s ≤ τ
    · have hsτ_mem : s / τ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hs_mem.1 (le_of_lt hτ_pos), (div_le_one hτ_pos).mpr hs_le_τ⟩
      let rimVecs := rimHalf.map (simpBarycenter K'.n)
      have hRV_len : rimVecs.length = m_cnt + 1 := by rw [List.length_map, hRH_len]
      obtain ⟨k_ch, hk_ch, α, hα_mem, _, hInterp_eq⟩ :=
        (hInterpSeg rimVecs (by omega)).2 (s / τ) hsτ_mem
      have hk0 : k_ch < rimHalf.length := by omega
      have hk1 : k_ch + 1 < rimHalf.length := by omega
      have hEval_eq : fc1cEvalWallHalf {vMap u, vMap v} {vMap u, vMap v, vMap y_end} rimHalf τ s =
          (1 - τ) • simpBarycenter K'.n {vMap u, vMap v} +
          τ • ((1 - α) • simpBarycenter K'.n (rimHalf[k_ch]'hk0) +
               α • simpBarycenter K'.n (rimHalf[k_ch + 1]'hk1)) := by
        unfold fc1cEvalWallHalf
        dsimp only
        simp only [hnot_max0, hs_le_τ, ↓reduceIte]
        change (1 - τ) • simpBarycenter K'.n {vMap u, vMap v} +
          τ • fc1cInterpChain rimVecs (s / τ) = _
        rw [hInterp_eq, List.getElem_map, List.getElem_map]
      have hz_eq4 : z =
          (1 - r) • simpBarycenter K'.n {vMap u} +
          (r - t) • simpBarycenter K'.n {vMap u, vMap v} +
          (t * (1 - α)) • simpBarycenter K'.n (rimHalf[k_ch]'hk0) +
          (t * α) • simpBarycenter K'.n (rimHalf[k_ch + 1]'hk1) := by
        change (1 - r) • simpBarycenter K'.n {vMap u} +
          r • fc1cEvalWallHalf {vMap u, vMap v} {vMap u, vMap v, vMap y_end} rimHalf τ s = _
        rw [hEval_eq]
        ext j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination (simpBarycenter K'.n {vMap u, vMap v} j
          - (1 - α) * simpBarycenter K'.n (rimHalf[k_ch]'hk0) j
          - α * simpBarycenter K'.n (rimHalf[k_ch + 1]'hk1) j) * (-hrτ)
      obtain ⟨hvu_k0, hvu_k1, hsgn_k0, hsgn_k1, w_a, hwa_notC, hwa_k0, hwa_k1⟩ :=
        hRH_adj k_ch hk0 hk1
      have hγ₀ : 0 ≤ 1 - r := by linarith
      have hγ₁_pos : 0 < r - t := by linarith
      have hγ₂ : 0 ≤ t * (1 - α) := mul_nonneg (le_of_lt ht_pos) (by linarith [hα_mem.2])
      have hγ₃ : 0 ≤ t * α := mul_nonneg (le_of_lt ht_pos) hα_mem.1
      obtain ⟨hDom4, hPos4, hTie4⟩ := hBary4Props
        {vMap u} {vMap u, vMap v} (rimHalf[k_ch]'hk0) (rimHalf[k_ch + 1]'hk1)
        (1 - r) (r - t) (t * (1 - α)) (t * α)
        (by simp) (by simp) hvu_k0 hvu_k1 hγ₀ (le_of_lt hγ₁_pos) hγ₂ hγ₃
      rw [hz_eq4]
      refine ⟨hDom4, ⟨?_, ?_⟩, ?_⟩
      · refine ⟨w_a, hwa_notC, (hPos4 w_a).mpr ?_⟩
        have hsum_pos : 0 < t * (1 - α) + t * α := by ring_nf; exact ht_pos
        by_cases h2p : 0 < t * (1 - α)
        · exact Or.inr (Or.inr (Or.inl ⟨h2p, hwa_k0⟩))
        · have h3p : 0 < t * α := by linarith
          exact Or.inr (Or.inr (Or.inr ⟨h3p, hwa_k1⟩))
      · intro w hw_notC hw_pos
        rcases (hPos4 w).mp hw_pos with ⟨_, hw0⟩ | ⟨_, hw1⟩ | ⟨_, hw2⟩ | ⟨_, hw3⟩
        · simp only [Finset.mem_singleton] at hw0
          exact absurd (hw0 ▸ hvu_C) hw_notC
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hw1
          rcases hw1 with rfl | rfl
          · exact absurd hvu_C hw_notC
          · exact absurd hvv_C hw_notC
        · exact hsgn_k0 w (Finset.mem_sdiff.mpr ⟨hw2, hw_notC⟩)
        · exact hsgn_k1 w (Finset.mem_sdiff.mpr ⟨hw3, hw_notC⟩)
      · intro u' hu' hz_tie
        have hvu' : vMap u' ≠ vMap u := fun heq => hu' (hv_inj heq)
        obtain ⟨ht0, ht1, _, _⟩ := hTie4 (vMap u') hz_tie
        have hr_eq1 : r = 1 := by
          by_contra hne1
          have hlt1 : 0 < 1 - r := by linarith [lt_of_le_of_ne hr1 hne1]
          exact hvu' (Finset.mem_singleton.mp (ht0 hlt1))
        have hin1 : vMap u' ∈ ({vMap u, vMap v} : Finset (Fin K'.n)) := ht1 hγ₁_pos
        simp only [Finset.mem_insert, Finset.mem_singleton] at hin1
        rcases hin1 with heq | heq
        · exact absurd heq hvu'
        · exact ⟨hr_eq1, Or.inl (hv_inj heq)⟩
    · have hτ_lt_s : τ < s := not_le.mp hs_le_τ
      have hEval_eq : fc1cEvalWallHalf {vMap u, vMap v} {vMap u, vMap v, vMap y_end} rimHalf τ s =
          (1 - s) • simpBarycenter K'.n {vMap u, vMap v} +
          (s - τ) • simpBarycenter K'.n {vMap u, vMap v, vMap y_end} +
          τ • simpBarycenter K'.n {vMap u, vMap v, vMap y_end, w_end} := by
        unfold fc1cEvalWallHalf
        dsimp only
        simp only [hnot_max0, hs_le_τ, ↓reduceIte, hRH_last]
      have hz_eq4 : z =
          (1 - r) • simpBarycenter K'.n {vMap u} +
          (r * (1 - s)) • simpBarycenter K'.n {vMap u, vMap v} +
          (r * (s - τ)) • simpBarycenter K'.n {vMap u, vMap v, vMap y_end} +
          t • simpBarycenter K'.n {vMap u, vMap v, vMap y_end, w_end} := by
        change (1 - r) • simpBarycenter K'.n {vMap u} +
          r • fc1cEvalWallHalf {vMap u, vMap v} {vMap u, vMap v, vMap y_end} rimHalf τ s = _
        rw [hEval_eq]
        ext j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination (simpBarycenter K'.n {vMap u, vMap v, vMap y_end, w_end} j) * hrτ
      have hγ₀ : 0 ≤ 1 - r := by linarith
      have hγ₁ : 0 ≤ r * (1 - s) := mul_nonneg (le_of_lt hr_pos) (by linarith [hs_mem.2])
      have hγ₂_pos : 0 < r * (s - τ) := mul_pos hr_pos (by linarith)
      obtain ⟨hDom4, hPos4, hTie4⟩ := hBary4Props
        {vMap u} {vMap u, vMap v} {vMap u, vMap v, vMap y_end} {vMap u, vMap v, vMap y_end, w_end}
        (1 - r) (r * (1 - s)) (r * (s - τ)) t
        (by simp) (by simp) (by simp) (by simp) hγ₀ hγ₁ (le_of_lt hγ₂_pos) (le_of_lt ht_pos)
      rw [hz_eq4]
      refine ⟨hDom4, ⟨?_, ?_⟩, ?_⟩
      · exact ⟨w_end, hwe_notC, (hPos4 w_end).mpr (Or.inr (Or.inr (Or.inr ⟨ht_pos, by simp⟩)))⟩
      · intro w hw_notC hw_pos
        rcases (hPos4 w).mp hw_pos with ⟨_, hw0⟩ | ⟨_, hw1⟩ | ⟨_, hw2⟩ | ⟨_, hw3⟩
        · simp only [Finset.mem_singleton] at hw0
          exact absurd (hw0 ▸ hvu_C) hw_notC
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hw1
          rcases hw1 with rfl | rfl
          · exact absurd hvu_C hw_notC
          · exact absurd hvv_C hw_notC
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hw2
          rcases hw2 with rfl | rfl | rfl
          · exact absurd hvu_C hw_notC
          · exact absurd hvv_C hw_notC
          · exact absurd hvy_C hw_notC
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hw3
          rcases hw3 with rfl | rfl | rfl | rfl
          · exact absurd hvu_C hw_notC
          · exact absurd hvv_C hw_notC
          · exact absurd hvy_C hw_notC
          · exact hwe_sgn
      · intro u' hu' hz_tie
        have hvu' : vMap u' ≠ vMap u := fun heq => hu' (hv_inj heq)
        obtain ⟨ht0, ht1, ht2, _⟩ := hTie4 (vMap u') hz_tie
        have hr_eq1 : r = 1 := by
          by_contra hne1
          have hlt1 : 0 < 1 - r := by linarith [lt_of_le_of_ne hr1 hne1]
          exact hvu' (Finset.mem_singleton.mp (ht0 hlt1))
        refine ⟨hr_eq1, ?_⟩
        by_cases huv' : u' = v
        · exact Or.inl huv'
        · right
          have hin2 : vMap u' ∈ ({vMap u, vMap v, vMap y_end} : Finset (Fin K'.n)) := ht2 hγ₂_pos
          simp only [Finset.mem_insert, Finset.mem_singleton] at hin2
          have huy : u' = y_end := by
            rcases hin2 with h1 | h2 | h3
            · exact absurd h1 hvu'
            · exact absurd (hv_inj h2) huv'
            · exact hv_inj h3
          have hs_eq1 : s = 1 := by
            by_contra hs_ne1
            have hs_lt1 : 0 < 1 - s := by linarith [lt_of_le_of_ne hs_mem.2 hs_ne1]
            have hin1 := ht1 (mul_pos hr_pos hs_lt1)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hin1
            rcases hin1 with h1 | h2
            · exact hvu' h1
            · exact huv' (hv_inj h2)
          exact ⟨huy, hs_eq1⟩

  have hCoreBase : ∀ (i : Fin (usOf u).length) (α₀ α₁ α₂ : ℝ) (q : ℝ × ℝ),
      0 < α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₁ ≤ α₀ → α₂ ≤ α₀ → α₀ + α₁ + α₂ = 1 →
      let hiQ : i.val < Q_u.length := Nat.lt_of_lt_of_eq i.isLt List.length_ofFn.symm
      let hjQ : (i.val + 1) % (usOf u).length < Q_u.length :=
        Nat.lt_of_lt_of_eq (Nat.mod_lt _ hk_pos) List.length_ofFn.symm
      q = α₀ • pFund u + α₁ • (Q_u[i.val]'hiQ) + α₂ • (Q_u[(i.val + 1) % (usOf u).length]'hjQ) →
      q ∈ D_u →
      let z := Ψ_cup (fc1cMkSlabPt 0 q)
      let v_B := (usOf u)[i.val]'i.isLt
      let v_C := (usOf u)[(i.val + 1) % (usOf u).length]'(Nat.mod_lt _ hk_pos)
      (∀ j : Fin K'.n, z j ≤ z (vMap u)) ∧
      (∀ w : Fin K'.n, w ∉ C'₁ → z w = 0) ∧
      (∀ u' : Fin N₂, u' ≠ u → z (vMap u') = z (vMap u) →
        (u' = v_B ∧ α₁ = α₀) ∨ (u' = v_C ∧ α₂ = α₀)) := by
    intro i α₀ α₁ α₂ q hα₀_pos hα₁ hα₂ h10 h20 hαs hiQ hjQ hq_eq hq_in z v_B v_C
    have hz_core : z =
        α₀ • simpBarycenter K'.n {vMap u} +
        α₁ • simpBarycenter K'.n {vMap v_B} +
        α₂ • simpBarycenter K'.n {vMap v_C} := by
      dsimp only [z]
      rw [hq_eq]
      exact hCupCore i hiQ hjQ α₀ α₁ α₂ (le_of_lt hα₀_pos) hα₁ hα₂ hαs (hq_eq ▸ hq_in)
    have hNotU : ∀ x_v ∈ usOf u, u ≠ x_v := by
      intro x_v hx_v h; subst h; exact hu_not_us hx_v
    have hu_ne_B : u ≠ v_B := hNotU v_B (List.getElem_mem i.isLt)
    have hu_ne_C : u ≠ v_C := hNotU v_C (List.getElem_mem _)
    have hBC_ne : v_B ≠ v_C := by
      intro h
      exact hNeSelfNext i.val (usOf u).length hus3 i.isLt
        ((hus_nd.getElem_inj_iff).mp h)
    have hvu_ne_B : vMap u ≠ vMap v_B := fun h => hu_ne_B (hv_inj h)
    have hvu_ne_C : vMap u ≠ vMap v_C := fun h => hu_ne_C (hv_inj h)
    have hvBC_ne : vMap v_B ≠ vMap v_C := fun h => hBC_ne (hv_inj h)
    have hz_eval : ∀ j : Fin K'.n,
        z j = α₀ * (if j = vMap u then 1 else 0) +
              α₁ * (if j = vMap v_B then 1 else 0) +
              α₂ * (if j = vMap v_C then 1 else 0) := by
      intro j
      rw [hz_core]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hBarySingle]
    have hz_u : z (vMap u) = α₀ := by
      rw [hz_eval]; simp [hvu_ne_B, hvu_ne_C]
    refine ⟨fun j => ?_, fun w hw_notC => ?_, fun u' hu' htie => ?_⟩
    · rw [hz_u, hz_eval j]
      by_cases hj0 : j = vMap u
      · subst hj0; simp [hvu_ne_B, hvu_ne_C]
      · by_cases hj1 : j = vMap v_B
        · subst hj1; simp [hj0, hvBC_ne, h10]
        · by_cases hj2 : j = vMap v_C
          · subst hj2; simp [hj0, hj1, h20]
          · simp [hj0, hj1, hj2]; linarith
    · rw [hz_eval w]
      have hw0 : w ≠ vMap u := fun h => hw_notC (h ▸ hvu_C)
      have hw1 : w ≠ vMap v_B := fun h => hw_notC (h ▸ Finset.mem_image_of_mem vMap (Finset.mem_univ v_B))
      have hw2 : w ≠ vMap v_C := fun h => hw_notC (h ▸ Finset.mem_image_of_mem vMap (Finset.mem_univ v_C))
      simp [hw0, hw1, hw2]
    · rw [hz_u, hz_eval (vMap u')] at htie
      have h0 : vMap u' ≠ vMap u := fun h => hu' (hv_inj h)
      by_cases h1 : u' = v_B
      · subst h1
        simp only [h0, ↓reduceIte, hvBC_ne, mul_zero, mul_one, zero_add, add_zero] at htie
        exact Or.inl ⟨rfl, htie⟩
      · have hv1 : vMap u' ≠ vMap v_B := fun h => h1 (hv_inj h)
        by_cases h2 : u' = v_C
        · subst h2
          simp only [h0, hv1, ↓reduceIte, mul_zero, mul_one, add_zero, zero_add] at htie
          exact Or.inr ⟨rfl, htie⟩
        · have hv2 : vMap u' ≠ vMap v_C := fun h => h2 (hv_inj h)
          simp only [h0, hv1, hv2, ↓reduceIte, mul_zero, add_zero] at htie
          linarith

  intro x hx
  change (∀ j : Fin K'.n, Ψ_cup x j ≤ Ψ_cup x (vMap u)) ∧
    (x 0 = 0 ↔ ∀ w : Fin K'.n, w ∉ C'₁ → Ψ_cup x w = 0) ∧
    (0 < x 0 → (∃ w : Fin K'.n, w ∉ C'₁ ∧ 0 < Ψ_cup x w) ∧
      (∀ w : Fin K'.n, w ∉ C'₁ → 0 < Ψ_cup x w → σ'_side w = sgn)) ∧
    (∀ u' : Fin N₂, u' ≠ u → Ψ_cup x (vMap u') = Ψ_cup x (vMap u) →
      (x 0 = 1 ∧ Ψ_lid (x 1, x 2) (vMap u') = Ψ_lid (x 1, x 2) (vMap u)) ∨
      (∀ hlen : Q_u.length = (usOf u).length,
        ∃ i : Fin (usOf u).length,
          (usOf u)[i.val]'i.isLt = u' ∧
          (x 1, x 2) ∈ fc1cDualWallArc (pFund u) Q_u ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hlen.symm⟩))
  let t : ℝ := x 0
  let q : ℝ × ℝ := (x 1, x 2)
  let r : ℝ := fc1cDualGauge (pFund u) Q_u q
  have ht0 : 0 ≤ t := hx.1.1
  have ht1 : t ≤ 1 := hx.1.2
  have hq : q ∈ D_u := hx.2
  rcases Set.mem_iUnion₂.mp hq with ⟨S, hS_mem, hqS⟩
  have hS_fst : S.1 = pFund u := by
    rcases List.mem_flatMap.mp hS_mem with ⟨_, _, htwo⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at htwo
    rcases htwo with rfl | rfl <;> rfl
  have hS_eta : S = (pFund u, S.2.1, S.2.2) := by
    cases S with
    | mk a bc =>
      cases bc with
      | mk b1 b2 =>
        dsimp only at hS_fst
        rw [hS_fst]
  rw [hS_eta] at hqS
  obtain ⟨μ₀, μ₁, μ₂, hμ₀, hμ₁, hμ₂, hμs, hq_mu⟩ := (hTriHull3 (pFund u) S.2.1 S.2.2 q).mp hqS
  have hr_eq : r = μ₁ + μ₂ := by
    change fc1cDualGauge (pFund u) Q_u q = μ₁ + μ₂
    rw [hq_mu]
    exact hSecGauge S hS_mem μ₀ μ₁ μ₂ hμ₀ hμ₁ hμ₂ hμs
  have hr_le1 : r ≤ 1 := by linarith

  rcases eq_or_lt_of_le ht0 with ht_zero | ht_pos
  · 
    have hx0_zero : x 0 = 0 := ht_zero.symm
    have hx_eq0 : x = fc1cMkSlabPt 0 q := by
      calc x = fc1cMkSlabPt (x 0) (x 1, x 2) := (hSlabCoords 0 (0, 0) x).2.2.symm
        _ = fc1cMkSlabPt 0 q := by rw [hx0_zero]
    have hz_at0 : Ψ_cup x = Ψ_cup (fc1cMkSlabPt 0 q) := congrArg Ψ_cup hx_eq0
    rcases List.mem_flatMap.mp hS_mem with ⟨iQ, _, hS_two⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hS_two
    let i_base : Fin (usOf u).length := ⟨iQ.val, Nat.lt_of_lt_of_eq iQ.isLt hQ_len⟩
    let next_base : ℕ := (i_base.val + 1) % (usOf u).length
    let nextFin : Fin (usOf u).length := ⟨next_base, Nat.mod_lt _ hk_pos⟩
    have hiQ_b : i_base.val < Q_u.length := Nat.lt_of_lt_of_eq i_base.isLt List.length_ofFn.symm
    have hjQ_b : next_base < Q_u.length := Nat.lt_of_lt_of_eq nextFin.isLt List.length_ofFn.symm
    let B_b := Q_u[i_base.val]'hiQ_b
    let C_b := Q_u[next_base]'hjQ_b
    let m₁_b := (1 / 2 : ℝ) • pFund u + (1 / 2 : ℝ) • B_b
    let c_b := (1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • B_b + (1 / 3 : ℝ) • C_b
    let m₂_b := (1 / 2 : ℝ) • pFund u + (1 / 2 : ℝ) • C_b
    have hB_eq : Q_u[iQ.val]'iQ.isLt = B_b := rfl
    have hC_eq : Q_u[(iQ.val + 1) % Q_u.length]'(Nat.mod_lt _ hQ_pos) = C_b := by
      let iv : ℕ := iQ.val
      have hmod : (iv + 1) % Q_u.length = next_base := by
        change (iv + 1) % Q_u.length = (iv + 1) % (usOf u).length
        rw [hQ_len]
      dsimp only [C_b]
      congr 1
    have hprev_next : (nextFin.val + (usOf u).length - 1) % (usOf u).length = i_base.val :=
      hPrevOfNext i_base.val (usOf u).length hk_pos i_base.isLt
    have hcR_eq : (1 / 3 : ℝ) • pFund u +
        (1 / 3 : ℝ) • (Q_u[(nextFin.val + (usOf u).length - 1) % (usOf u).length]'
          (Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt nextFin.isLt)) List.length_ofFn.symm)) +
        (1 / 3 : ℝ) • C_b = c_b := by
      dsimp only [c_b, B_b]
      congr 3
      congr 1
    rcases hS_two with hS_ev | hS_od
    · 
      have hS21 : S.2.1 = m₁_b := by rw [hS_ev]
      have hS22 : S.2.2 = c_b := by rw [hS_ev]; dsimp only [c_b]; rw [hB_eq, hC_eq]
      rw [hS21, hS22] at hq_mu
      let α₀ := μ₀ + (1 / 2) * μ₁ + (1 / 3) * μ₂
      let α₁ := (1 / 2) * μ₁ + (1 / 3) * μ₂
      let α₂ := (1 / 3) * μ₂
      have hα₀_def : α₀ = μ₀ + (1 / 2) * μ₁ + (1 / 3) * μ₂ := rfl
      have hα₁_def : α₁ = (1 / 2) * μ₁ + (1 / 3) * μ₂ := rfl
      have hα₂_def : α₂ = (1 / 3) * μ₂ := rfl
      have hq_bary : q = α₀ • pFund u + α₁ • B_b + α₂ • C_b := by
        rw [hq_mu]
        ext <;> simp only [α₀, α₁, α₂, m₁_b, c_b,
          Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
      obtain ⟨hDom, hZeroOut, hTie⟩ := hCoreBase i_base α₀ α₁ α₂ q
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        hq_bary hq
      rw [hz_at0]
      refine ⟨hDom, ⟨fun _ => hZeroOut, fun _ => hx0_zero⟩,
        fun h0 => absurd hx0_zero (ne_of_gt h0), ?_⟩
      intro u' hu' htie
      right
      intro hlen
      rcases hTie u' hu' htie with ⟨rfl, h10⟩ | ⟨rfl, h20⟩
      · refine ⟨i_base, rfl, ?_⟩
        rw [hWallArcEq i_base hlen]
        right
        have hμ₀_0 : μ₀ = 0 := by linarith
        have hμ₁_eq : μ₁ = 1 - μ₂ := by linarith
        have hq_seg : (x 1, x 2) = (1 - μ₂) • m₁_b + μ₂ • c_b := by
          change q = _
          rw [hq_mu, hμ₀_0, hμ₁_eq]; simp
        rw [hq_seg]
        exact hSegMem m₁_b c_b μ₂ hμ₂ (by linarith)
      · refine ⟨nextFin, rfl, ?_⟩
        rw [hWallArcEq nextFin hlen]
        left
        have hμ₂_1 : μ₂ = 1 := by linarith
        have hμ₀_0 : μ₀ = 0 := by linarith
        have hμ₁_0 : μ₁ = 0 := by linarith
        have hq_c : (x 1, x 2) = c_b := by
          change q = c_b
          rw [hq_mu, hμ₀_0, hμ₁_0, hμ₂_1]; simp
        rw [hq_c, ← hcR_eq]
        exact left_mem_segment ℝ _ _
    · 
      have hS21 : S.2.1 = c_b := by rw [hS_od]; dsimp only [c_b]; rw [hB_eq, hC_eq]
      have hS22 : S.2.2 = m₂_b := by rw [hS_od]; dsimp only [m₂_b]; rw [hC_eq]
      rw [hS21, hS22] at hq_mu
      let α₀ := μ₀ + (1 / 3) * μ₁ + (1 / 2) * μ₂
      let α₁ := (1 / 3) * μ₁
      let α₂ := (1 / 3) * μ₁ + (1 / 2) * μ₂
      have hα₀_def : α₀ = μ₀ + (1 / 3) * μ₁ + (1 / 2) * μ₂ := rfl
      have hα₁_def : α₁ = (1 / 3) * μ₁ := rfl
      have hα₂_def : α₂ = (1 / 3) * μ₁ + (1 / 2) * μ₂ := rfl
      have hq_bary : q = α₀ • pFund u + α₁ • B_b + α₂ • C_b := by
        rw [hq_mu]
        ext <;> simp only [α₀, α₁, α₂, c_b, m₂_b,
          Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
      obtain ⟨hDom, hZeroOut, hTie⟩ := hCoreBase i_base α₀ α₁ α₂ q
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        hq_bary hq
      rw [hz_at0]
      refine ⟨hDom, ⟨fun _ => hZeroOut, fun _ => hx0_zero⟩,
        fun h0 => absurd hx0_zero (ne_of_gt h0), ?_⟩
      intro u' hu' htie
      right
      intro hlen
      rcases hTie u' hu' htie with ⟨rfl, h10⟩ | ⟨rfl, h20⟩
      · refine ⟨i_base, rfl, ?_⟩
        rw [hWallArcEq i_base hlen]
        right
        have hμ₁_1 : μ₁ = 1 := by linarith
        have hμ₀_0 : μ₀ = 0 := by linarith
        have hμ₂_0 : μ₂ = 0 := by linarith
        have hq_c : (x 1, x 2) = c_b := by
          change q = c_b
          rw [hq_mu, hμ₀_0, hμ₁_1, hμ₂_0]; simp
        rw [hq_c]
        exact right_mem_segment ℝ m₁_b c_b
      · refine ⟨nextFin, rfl, ?_⟩
        rw [hWallArcEq nextFin hlen]
        left
        have hμ₀_0 : μ₀ = 0 := by linarith
        have hμ₁_eq : μ₁ = 1 - μ₂ := by linarith
        have hq_seg : (x 1, x 2) = (1 - μ₂) • c_b + μ₂ • m₂_b := by
          change q = _
          rw [hq_mu, hμ₀_0, hμ₁_eq]; simp
        rw [hq_seg, ← hcR_eq]
        exact hSegMem _ m₂_b μ₂ hμ₂ (by linarith)
  · 
    have ht_ne : x 0 ≠ 0 := ne_of_gt ht_pos
    rcases le_or_gt r t with hrt | htr
    · 
      let q_lid : ℝ × ℝ := pFund u + t⁻¹ • (q - pFund u)
      have hq_lid : q_lid ∈ D_u := by
        refine Set.mem_iUnion₂.mpr ⟨S, hS_mem, ?_⟩
        rw [hS_eta]
        refine (hTriHull3 (pFund u) S.2.1 S.2.2 q_lid).mpr
          ⟨(t - r) / t, μ₁ / t, μ₂ / t,
            div_nonneg (by linarith) (le_of_lt ht_pos),
            div_nonneg hμ₁ (le_of_lt ht_pos),
            div_nonneg hμ₂ (le_of_lt ht_pos),
            by rw [hr_eq]; field_simp; ring, ?_⟩
        have hμ₀_eq : μ₀ = 1 - r := by linarith
        ext <;> simp only [q_lid, hq_mu, hμ₀_eq, hr_eq, inv_eq_one_div,
          Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp <;> ring
      have hz_lid_cone : Ψ_cup x = (1 - t) • simpBarycenter K'.n {vMap u} + t • Ψ_lid q_lid := by
        change fc1cwCupMap (vMap u) (pFund u) vMap (usOf u) Q_u tChainOf wChainOf Ψ_lid x = _
        unfold fc1cwCupMap
        dsimp only
        have hnot0 : ¬ (max (x 0) (fc1cDualGauge (pFund u) Q_u (x 1, x 2)) ≤ 0) :=
          not_le.mpr (lt_of_lt_of_le ht_pos (le_max_left t r))
        have hrt' : fc1cDualGauge (pFund u) Q_u (x 1, x 2) ≤ x 0 := hrt
        simp only [hnot0, hrt', ↓reduceIte]
        rfl
      obtain ⟨w₀, s₂, t_tet, c₁, c₂, c₃,
        _ht_tet, hw₀_notC, hSgnOut, _hss01, hss12, hss23, hc₁, hc₂, hc₃, hcsum, hLid_eq⟩ :=
        hLidFlags q_lid hq_lid
      have hz_eq4 : Ψ_cup x =
          (1 - t) • simpBarycenter K'.n {vMap u} +
          (t * c₁) • simpBarycenter K'.n {vMap u, w₀} +
          (t * c₂) • simpBarycenter K'.n s₂ +
          (t * c₃) • simpBarycenter K'.n (zhTetFinset t_tet) := by
        rw [hz_lid_cone, hLid_eq]
        ext j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hvu_s2 : vMap u ∈ s₂ := hss12.subset (by simp)
      have hvu_tet : vMap u ∈ zhTetFinset t_tet := (hss12.trans hss23).subset (by simp)
      have hw₀_s2 : w₀ ∈ s₂ := hss12.subset (by simp)
      have hw₀_tet : w₀ ∈ zhTetFinset t_tet := (hss12.trans hss23).subset (by simp)
      obtain ⟨hDom4, hPos4, hTie4⟩ := hBary4Props
        {vMap u} {vMap u, w₀} s₂ (zhTetFinset t_tet)
        (1 - t) (t * c₁) (t * c₂) (t * c₃)
        (by simp) (by simp) hvu_s2 hvu_tet
        (by linarith) (mul_nonneg (le_of_lt ht_pos) hc₁)
        (mul_nonneg (le_of_lt ht_pos) hc₂) (mul_nonneg (le_of_lt ht_pos) hc₃)
      have hw₀_pos : 0 < Ψ_cup x w₀ := by
        rw [hz_eq4]
        refine (hPos4 w₀).mpr ?_
        have hsum_pos : 0 < t * c₁ + t * c₂ + t * c₃ := by
          calc (0 : ℝ) < t * 1 := by linarith
            _ = t * (c₁ + c₂ + c₃) := by rw [hcsum]
            _ = t * c₁ + t * c₂ + t * c₃ := by ring
        by_cases hp1 : 0 < t * c₁
        · exact Or.inr (Or.inl ⟨hp1, by simp⟩)
        · by_cases hp2 : 0 < t * c₂
          · exact Or.inr (Or.inr (Or.inl ⟨hp2, hw₀_s2⟩))
          · have hp3 : 0 < t * c₃ := by linarith
            exact Or.inr (Or.inr (Or.inr ⟨hp3, hw₀_tet⟩))
      refine ⟨fun j => by rw [hz_eq4]; exact hDom4 j,
        ⟨fun hx0 => absurd hx0 ht_ne,
         fun hAll0 => absurd (hAll0 w₀ hw₀_notC) (ne_of_gt hw₀_pos)⟩,
        fun _ => ⟨⟨w₀, hw₀_notC, hw₀_pos⟩, ?_⟩, ?_⟩
      · intro w hw_notC hw_pos
        rw [hz_eq4] at hw_pos
        have hw_tet : w ∈ zhTetFinset t_tet := by
          rcases (hPos4 w).mp hw_pos with ⟨_, h0⟩ | ⟨_, h1⟩ | ⟨_, h2⟩ | ⟨_, h3⟩
          · simp only [Finset.mem_singleton] at h0; exact h0 ▸ hvu_tet
          · exact (hss12.trans hss23).subset h1
          · exact hss23.subset h2
          · exact h3
        exact hSgnOut w (Finset.mem_sdiff.mpr ⟨hw_tet, hw_notC⟩)
      · intro u' hu' htie
        left
        have hvu' : vMap u' ≠ vMap u := fun heq => hu' (hv_inj heq)
        have htie4 : (let y := (1 - t) • simpBarycenter K'.n {vMap u} +
            (t * c₁) • simpBarycenter K'.n {vMap u, w₀} +
            (t * c₂) • simpBarycenter K'.n s₂ +
            (t * c₃) • simpBarycenter K'.n (zhTetFinset t_tet);
            y (vMap u') = y (vMap u)) := by
          rwa [← hz_eq4]
        obtain ⟨ht0_tie, _, _, _⟩ := hTie4 (vMap u') htie4
        have ht_eq1 : t = 1 := by
          by_contra hne1
          have hlt1 : 0 < 1 - t := by linarith [lt_of_le_of_ne ht1 hne1]
          exact hvu' (Finset.mem_singleton.mp (ht0_tie hlt1))
        refine ⟨ht_eq1, ?_⟩
        have hq_lid_eq : q_lid = q := by
          dsimp only [q_lid]
          rw [ht_eq1]
          ext <;> simp
        have hz_eq_lid : Ψ_cup x = Ψ_lid q := by
          rw [hz_lid_cone, ht_eq1, hq_lid_eq, sub_self, zero_smul, one_smul, zero_add]
        rwa [hz_eq_lid] at htie
    · 
      have hr_pos : 0 < r := lt_trans ht_pos htr
      have hr_ne : r ≠ 0 := ne_of_gt hr_pos
      let q_rim : ℝ × ℝ := pFund u + r⁻¹ • (q - pFund u)
      have hq_rim_bary : q_rim = (0 : ℝ) • pFund u + (μ₁ / r) • S.2.1 + (μ₂ / r) • S.2.2 := by
        have hμ₀_eq : μ₀ = 1 - r := by linarith
        ext <;> simp only [q_rim, hq_mu, hμ₀_eq, inv_eq_one_div,
          Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul, zero_mul, zero_add] <;> field_simp [hr_ne] <;> ring
      have hr_rim : fc1cDualGauge (pFund u) Q_u q_rim = 1 := by
        rw [hq_rim_bary, hSecGauge S hS_mem 0 (μ₁ / r) (μ₂ / r) (le_refl 0)
          (div_nonneg hμ₁ (le_of_lt hr_pos)) (div_nonneg hμ₂ (le_of_lt hr_pos))
          (by rw [zero_add, ← add_div, ← hr_eq, div_self hr_ne])]
        rw [← add_div, ← hr_eq, div_self hr_ne]
      have hx_cup : Ψ_cup x = (1 - r) • simpBarycenter K'.n {vMap u} +
          r • fc1cwWallEval (vMap u) (pFund u) vMap (usOf u) Q_u tChainOf wChainOf (t / r) q_rim := by
        change fc1cwCupMap (vMap u) (pFund u) vMap (usOf u) Q_u tChainOf wChainOf Ψ_lid x = _
        unfold fc1cwCupMap
        dsimp only
        have hnot0 : ¬ (max (x 0) (fc1cDualGauge (pFund u) Q_u (x 1, x 2)) ≤ 0) :=
          not_le.mpr (lt_of_lt_of_le ht_pos (le_max_left t r))
        have hnot_le : ¬ (fc1cDualGauge (pFund u) Q_u (x 1, x 2) ≤ x 0) := not_le.mpr htr
        simp only [hnot0, hnot_le, ↓reduceIte]
        rfl
      have hrim_cup : Ψ_cup (fc1cMkSlabPt (t / r) q_rim) =
          fc1cwWallEval (vMap u) (pFund u) vMap (usOf u) Q_u tChainOf wChainOf (t / r) q_rim := by
        have h0 : (fc1cMkSlabPt (t / r) q_rim) 0 = t / r := (hSlabCoords (t / r) q_rim 0).1
        have hyz : ((fc1cMkSlabPt (t / r) q_rim) 1, (fc1cMkSlabPt (t / r) q_rim) 2) = q_rim :=
          (hSlabCoords (t / r) q_rim 0).2.1
        change fc1cwCupMap (vMap u) (pFund u) vMap (usOf u) Q_u tChainOf wChainOf Ψ_lid
          (fc1cMkSlabPt (t / r) q_rim) = _
        unfold fc1cwCupMap
        dsimp only
        rw [h0, hyz, hr_rim]
        have hnot0 : ¬ (max (t / r) 1 ≤ 0) :=
          not_le.mpr (lt_of_lt_of_le zero_lt_one (le_max_right (t / r) 1))
        have htr_lt1 : t / r < 1 := (div_lt_one hr_pos).mpr htr
        have hnot_le : ¬ ((1 : ℝ) ≤ t / r) := not_le.mpr htr_lt1
        simp only [hnot0, hnot_le, ↓reduceIte]
        have harg : pFund u + (1 : ℝ)⁻¹ • (q_rim - pFund u) = q_rim := by ext <;> simp
        rw [harg, div_one, sub_self, zero_smul, one_smul, zero_add]
      rw [← hrim_cup] at hx_cup
      have hτ_mem : t / r ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (le_of_lt ht_pos) (le_of_lt hr_pos), le_of_lt ((div_lt_one hr_pos).mpr htr)⟩
      rcases List.mem_flatMap.mp hS_mem with ⟨iQ, _, hS_two⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hS_two
      let i_base : Fin (usOf u).length := ⟨iQ.val, Nat.lt_of_lt_of_eq iQ.isLt hQ_len⟩
      let next_base : ℕ := (i_base.val + 1) % (usOf u).length
      let nextFin : Fin (usOf u).length := ⟨next_base, Nat.mod_lt _ hk_pos⟩
      have hiQ_b : i_base.val < Q_u.length := Nat.lt_of_lt_of_eq i_base.isLt List.length_ofFn.symm
      have hjQ_b : next_base < Q_u.length := Nat.lt_of_lt_of_eq nextFin.isLt List.length_ofFn.symm
      let B_b := Q_u[i_base.val]'hiQ_b
      let C_b := Q_u[next_base]'hjQ_b
      let m₁_b := (1 / 2 : ℝ) • pFund u + (1 / 2 : ℝ) • B_b
      let c_b := (1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • B_b + (1 / 3 : ℝ) • C_b
      let m₂_b := (1 / 2 : ℝ) • pFund u + (1 / 2 : ℝ) • C_b
      have hB_eq : Q_u[iQ.val]'iQ.isLt = B_b := rfl
      have hC_eq : Q_u[(iQ.val + 1) % Q_u.length]'(Nat.mod_lt _ hQ_pos) = C_b := by
        let iv : ℕ := iQ.val
        have hmod : (iv + 1) % Q_u.length = next_base := by
          change (iv + 1) % Q_u.length = (iv + 1) % (usOf u).length
          rw [hQ_len]
        dsimp only [C_b]
        congr 1
      let u_B := (usOf u)[i_base.val]'i_base.isLt
      let u_C := (usOf u)[next_base]'nextFin.isLt
      obtain ⟨τ₀, hτ₀_mem, _, hτ₀_cyc, _⟩ := (hPrimalFan i_base hiQ_b hjQ_b).2.2.2
      change (u, u_B, u_C) ∈
        [(τ₀.1, τ₀.2.1, τ₀.2.2), (τ₀.2.1, τ₀.2.2, τ₀.1), (τ₀.2.2, τ₀.1, τ₀.2.1)] at hτ₀_cyc
      have hprev_next : (nextFin.val + (usOf u).length - 1) % (usOf u).length = i_base.val :=
        hPrevOfNext i_base.val (usOf u).length hk_pos i_base.isLt
      have hcR_next : (1 / 3 : ℝ) • pFund u +
          (1 / 3 : ℝ) • (Q_u[(nextFin.val + (usOf u).length - 1) % (usOf u).length]'
            (Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt nextFin.isLt)) List.length_ofFn.symm)) +
          (1 / 3 : ℝ) • C_b = c_b := by
        dsimp only [c_b, B_b]; congr 3; congr 1
      rcases hS_two with hS_ev | hS_od
      · 
        have hS21 : S.2.1 = m₁_b := by rw [hS_ev]
        have hS22 : S.2.2 = c_b := by rw [hS_ev]; dsimp only [c_b]; rw [hB_eq, hC_eq]
        let s : ℝ := μ₂ / r
        have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg hμ₂ (le_of_lt hr_pos), (div_le_one hr_pos).mpr (by linarith)⟩
        have h1s : 1 - s = μ₁ / r := by
          dsimp only [s]; field_simp [hr_ne]; linarith
        have hq_rim_eq : q_rim = (1 - s) • m₁_b + s • c_b := by
          rw [hq_rim_bary, zero_smul, zero_add, hS21, hS22, h1s]
        have hWall_eval := (hCupWalls i_base (t / r) hτ_mem s hs_mem).2
        rw [hq_rim_eq, hWall_eval] at hx_cup
        have hτ_end : ∃ τ_end ∈ tris₂,
            (u, u_B) ∈ [(τ_end.1, τ_end.2.1), (τ_end.2.1, τ_end.2.2), (τ_end.2.2, τ_end.1)] ∧
            ({vMap τ_end.1, vMap τ_end.2.1, vMap τ_end.2.2} : Finset (Fin K'.n)) =
              {vMap u, vMap u_B, vMap u_C} :=
          ⟨τ₀, hτ₀_mem, (hCycTriProps u u_B u_C τ₀ hτ₀_cyc).1⟩
        obtain ⟨hDom, ⟨⟨w_ex, hw_ex_notC, hw_ex_pos⟩, hSgn⟩, hTie⟩ :=
          hWallHalfCone i_base nextFin false r t s ht_pos htr hr_le1 hs_mem hτ_end
        rw [hx_cup]
        refine ⟨hDom,
          ⟨fun hx0 => absurd hx0 ht_ne,
           fun hAll0 => absurd (hAll0 w_ex hw_ex_notC) (ne_of_gt hw_ex_pos)⟩,
          fun _ => ⟨⟨w_ex, hw_ex_notC, hw_ex_pos⟩, hSgn⟩, ?_⟩
        intro u' hu' htie
        right
        intro hlen
        obtain ⟨hr_eq1, huv_or⟩ := hTie u' hu' htie
        have hq_eq_rim : q = q_rim := by
          dsimp only [q_rim]; rw [hr_eq1]; ext <;> simp
        rcases huv_or with rfl | ⟨rfl, hs1⟩
        · refine ⟨i_base, rfl, ?_⟩
          rw [hWallArcEq i_base hlen]
          right
          rw [show (x 1, x 2) = q from rfl, hq_eq_rim, hq_rim_eq]
          exact hSegMem m₁_b c_b s hs_mem.1 hs_mem.2
        · refine ⟨nextFin, rfl, ?_⟩
          rw [hWallArcEq nextFin hlen]
          left
          have hq_c : (x 1, x 2) = c_b := by
            change q = c_b
            rw [hq_eq_rim, hq_rim_eq, hs1]; simp
          rw [hq_c, ← hcR_next]
          exact left_mem_segment ℝ _ _
      · 
        have hS21 : S.2.1 = c_b := by rw [hS_od]; dsimp only [c_b]; rw [hB_eq, hC_eq]
        have hS22 : S.2.2 = m₂_b := by rw [hS_od]; dsimp only [m₂_b]; rw [hC_eq]
        let s : ℝ := μ₁ / r
        have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg hμ₁ (le_of_lt hr_pos), (div_le_one hr_pos).mpr (by linarith)⟩
        have h1s : 1 - s = μ₂ / r := by
          dsimp only [s]; field_simp [hr_ne]; linarith
        have hq_rim_eq : q_rim = (1 - s) • m₂_b + s • c_b := by
          rw [hq_rim_bary, zero_smul, zero_add, hS21, hS22, h1s, add_comm]
        have hyR_eq : (usOf u)[(nextFin.val + (usOf u).length - 1) % (usOf u).length]'
            (Nat.mod_lt _ (Nat.zero_lt_of_lt nextFin.isLt)) = u_B := by
          dsimp only [u_B]; congr 1
        have hWall_eval' : Ψ_cup (fc1cMkSlabPt (t / r) q_rim) =
            fc1cEvalWallHalf {vMap u, vMap u_C} {vMap u, vMap u_C, vMap u_B}
              (((fc1cEdgeRimSimps (vMap u) (vMap u_C) (tChainOf u_C) (wChainOf u_C)).take
                ((wChainOf u_C).length + 1)).reverse) (t / r) s := by
          rw [hq_rim_eq, ← hcR_next, ← hyR_eq]
          exact (hCupWalls nextFin (t / r) hτ_mem s hs_mem).1
        rw [hWall_eval'] at hx_cup
        have hτ_end : ∃ τ_end ∈ tris₂,
            (u_C, u) ∈ [(τ_end.1, τ_end.2.1), (τ_end.2.1, τ_end.2.2), (τ_end.2.2, τ_end.1)] ∧
            ({vMap τ_end.1, vMap τ_end.2.1, vMap τ_end.2.2} : Finset (Fin K'.n)) =
              {vMap u, vMap u_C, vMap u_B} :=
          ⟨τ₀, hτ₀_mem, (hCycTriProps u u_B u_C τ₀ hτ₀_cyc).2⟩
        obtain ⟨hDom, ⟨⟨w_ex, hw_ex_notC, hw_ex_pos⟩, hSgn⟩, hTie⟩ :=
          hWallHalfCone nextFin i_base true r t s ht_pos htr hr_le1 hs_mem hτ_end
        rw [hx_cup]
        refine ⟨hDom,
          ⟨fun hx0 => absurd hx0 ht_ne,
           fun hAll0 => absurd (hAll0 w_ex hw_ex_notC) (ne_of_gt hw_ex_pos)⟩,
          fun _ => ⟨⟨w_ex, hw_ex_notC, hw_ex_pos⟩, hSgn⟩, ?_⟩
        intro u' hu' htie
        right
        intro hlen
        obtain ⟨hr_eq1, huv_or⟩ := hTie u' hu' htie
        have hq_eq_rim : q = q_rim := by
          dsimp only [q_rim]; rw [hr_eq1]; ext <;> simp
        rcases huv_or with rfl | ⟨rfl, hs1⟩
        · refine ⟨nextFin, rfl, ?_⟩
          rw [hWallArcEq nextFin hlen]
          left
          have hseg_eq : (x 1, x 2) = (1 - (1 - s)) • c_b + (1 - s) • m₂_b := by
            change q = _
            rw [hq_eq_rim, hq_rim_eq, sub_sub_cancel, add_comm]
          rw [hseg_eq, ← hcR_next]
          exact hSegMem _ m₂_b (1 - s) (by linarith [hs_mem.2]) (by linarith [hs_mem.1])
        · refine ⟨i_base, rfl, ?_⟩
          rw [hWallArcEq i_base hlen]
          right
          have hq_c : (x 1, x 2) = c_b := by
            change q = c_b
            rw [hq_eq_rim, hq_rim_eq, hs1]; simp
          rw [hq_c]
          exact right_mem_segment ℝ m₁_b c_b

