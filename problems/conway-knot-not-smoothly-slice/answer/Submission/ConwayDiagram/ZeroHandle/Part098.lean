import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part096
import Submission.ConwayDiagram.ZeroHandle.Part097

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem fc1c_tor_ext_sep_and_cup_inj {n_amb : ℕ} (K' : ZHCombMan3)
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
    (∀ (F₁ F₂ : List (Finset (Fin K'.n))) (α β : Finset (Fin K'.n) → ℝ),
      (∀ s ∈ F₁, s.Nonempty ∧ 0 < α s) →
      (∀ s ∈ F₂, s.Nonempty ∧ 0 < β s) →
      (∀ a ∈ F₁, ∀ b ∈ F₁, a ⊆ b ∨ b ⊆ a) →
      (∀ a ∈ F₂, ∀ b ∈ F₂, a ⊆ b ∨ b ⊆ a) →
      (∑ s ∈ F₁.toFinset, α s • simpBarycenter K'.n s) =
        (∑ s ∈ F₂.toFinset, β s • simpBarycenter K'.n s) →
      F₁.toFinset = F₂.toFinset ∧ ∀ s ∈ F₁.toFinset, α s = β s) →
    (∀ v ∈ usOf u, IsFC1CEdgeLinkChain K' σ'_side N₂ tris₂ vMap u v b (tChainOf v) (wChainOf v)) →
    Set.InjOn Ψ_lid D_u →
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
    Set.InjOn Ψ_cup Cyl_u :=
by
  intro Q_u D_u Cyl_u Ψ_cup C'₁ sgn
    hTwoSided hStarSys hFlagUniq hEdgeChains hPsiLidInj hLidFlags
    hInterpSeg hFullRimGet hCupCore hCupWalls
  classical

  have hvMap_inj : Function.Injective vMap := hTwoSided.2.2.1
  have hTetCard : ∀ t ∈ K'.tets, (zhTetFinset t).card = 4 := hTwoSided.1.2.2.1
  rcases hStarSys.2.1 u with
    ⟨hus3, hus_nd, hu_not_mem, _, _, hPrimalFan, _, _, _, _, hSecGauge, hStarIff, _⟩
  have hQ_len : Q_u.length = (usOf u).length := List.length_ofFn
  have hk_pos : 0 < (usOf u).length := by omega
  have hQ_pos : 0 < Q_u.length := by omega

  have hSlabCoords : ∀ (t : ℝ) (q : ℝ × ℝ) (x : R3),
      (fc1cMkSlabPt t q) 0 = t ∧
      ((fc1cMkSlabPt t q) 1, (fc1cMkSlabPt t q) 2) = q ∧
      fc1cMkSlabPt (x 0) (x 1, x 2) = x := by
    intro t q x
    refine ⟨?_, ?_, ?_⟩
    · simp [fc1cMkSlabPt, BraidClosure.mkR3]
    · ext <;> simp [fc1cMkSlabPt, BraidClosure.mkR3]
    · ext i; fin_cases i <;> simp [fc1cMkSlabPt, BraidClosure.mkR3]

  have hBaryLe : ∀ (s : Finset (Fin K'.n)) (j : Fin K'.n),
      0 ≤ simpBarycenter K'.n s j ∧ simpBarycenter K'.n s j ≤ 1 / (s.card : ℝ) := by
    intro s j
    unfold simpBarycenter
    split_ifs
    · exact ⟨by positivity, le_rfl⟩
    · exact ⟨le_rfl, by positivity⟩

  have hTriHullBary : ∀ (A B C q : ℝ × ℝ),
      q ∈ triHull2D (A, B, C) ↔
        ∃ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧
          q = α₀ • A + α₁ • B + α₂ • C := by
    intro A B C q
    constructor
    · intro hq
      let M : Set (ℝ × ℝ) := {p | ∃ α₀ α₁ α₂ : ℝ,
        0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧ p = α₀ • A + α₁ • B + α₂ • C}
      have hSub : ({A, B, C} : Set (ℝ × ℝ)) ⊆ M := by
        rintro p (rfl | rfl | rfl)
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      have hConv : Convex ℝ M := by
        rintro p₁ ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hαs, rfl⟩
               p₂ ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβs, rfl⟩ a c ha hc hac
        refine ⟨a * α₀ + c * β₀, a * α₁ + c * β₁, a * α₂ + c * β₂,
          by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_⟩
        ext <;> simp <;> ring
      exact convexHull_min hSub hConv hq
    · rintro ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hsum, rfl⟩
      have hA : A ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (by simp)
      have hB : B ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (by simp)
      have hC : C ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (by simp)
      by_cases h12 : α₁ + α₂ = 0
      · have h1 : α₁ = 0 := by linarith
        have h2 : α₂ = 0 := by linarith
        have h0 : α₀ = 1 := by linarith
        subst h0 h1 h2; simpa using hA
      · have h12_pos : 0 < α₁ + α₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12)
        let w : ℝ × ℝ := (α₁ / (α₁ + α₂)) • B + (α₂ / (α₁ + α₂)) • C
        have hw : w ∈ triHull2D (A, B, C) :=
          (convex_convexHull ℝ _) hB hC (div_nonneg hα₁ h12_pos.le)
            (div_nonneg hα₂ h12_pos.le) (by field_simp)
        have hcomb : α₀ • A + (α₁ + α₂) • w ∈ triHull2D (A, B, C) :=
          (convex_convexHull ℝ _) hA hw hα₀ h12_pos.le (by linarith)
        have heq : α₀ • A + α₁ • B + α₂ • C = α₀ • A + (α₁ + α₂) • w := by
          dsimp [w]; ext <;> simp <;> field_simp <;> ring
        rwa [heq]

  
  have hGraded4 : ∀ (S₀ S₁ S₂ S₃ T₀ T₁ T₂ T₃ : Finset (Fin K'.n))
      (w₀ w₁ w₂ w₃ w'₀ w'₁ w'₂ w'₃ : ℝ),
      S₀ ⊆ S₁ → S₁ ⊆ S₂ → S₂ ⊆ S₃ →
      T₀ ⊆ T₁ → T₁ ⊆ T₂ → T₂ ⊆ T₃ →
      S₀.card = 1 → S₁.card = 2 → S₂.card = 3 → S₃.card = 4 →
      T₀.card = 1 → T₁.card = 2 → T₂.card = 3 → T₃.card = 4 →
      0 ≤ w₀ → 0 ≤ w₁ → 0 ≤ w₂ → 0 ≤ w₃ →
      0 ≤ w'₀ → 0 ≤ w'₁ → 0 ≤ w'₂ → 0 ≤ w'₃ →
      w₀ • simpBarycenter K'.n S₀ + w₁ • simpBarycenter K'.n S₁ +
        w₂ • simpBarycenter K'.n S₂ + w₃ • simpBarycenter K'.n S₃ =
      w'₀ • simpBarycenter K'.n T₀ + w'₁ • simpBarycenter K'.n T₁ +
        w'₂ • simpBarycenter K'.n T₂ + w'₃ • simpBarycenter K'.n T₃ →
      (w₀ = w'₀ ∧ w₁ = w'₁ ∧ w₂ = w'₂ ∧ w₃ = w'₃) ∧
      (0 < w₀ → S₀ = T₀) ∧ (0 < w₁ → S₁ = T₁) ∧
      (0 < w₂ → S₂ = T₂) ∧ (0 < w₃ → S₃ = T₃) := by
    intro S₀ S₁ S₂ S₃ T₀ T₁ T₂ T₃ w₀ w₁ w₂ w₃ w'₀ w'₁ w'₂ w'₃
      hS01 hS12 hS23 hT01 hT12 hT23
      hSc0 hSc1 hSc2 hSc3 hTc0 hTc1 hTc2 hTc3
      hw0 hw1 hw2 hw3 hw'0 hw'1 hw'2 hw'3 hVecEq
    let S : Fin 4 → Finset (Fin K'.n) := ![S₀, S₁, S₂, S₃]
    let T : Fin 4 → Finset (Fin K'.n) := ![T₀, T₁, T₂, T₃]
    let w : Fin 4 → ℝ := ![w₀, w₁, w₂, w₃]
    let w' : Fin 4 → ℝ := ![w'₀, w'₁, w'₂, w'₃]
    have hScard : ∀ m : Fin 4, (S m).card = m.val + 1 := by
      intro m; fin_cases m <;> simpa [S]
    have hTcard : ∀ m : Fin 4, (T m).card = m.val + 1 := by
      intro m; fin_cases m <;> simpa [T]
    have hwnn : ∀ m : Fin 4, 0 ≤ w m := by
      intro m; fin_cases m <;> simpa [w]
    have hw'nn : ∀ m : Fin 4, 0 ≤ w' m := by
      intro m; fin_cases m <;> simpa [w']
    have hSmono : ∀ a b : Fin 4, a ≤ b → S a ⊆ S b := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> dsimp [S] at *
      all_goals first
        | exact Finset.Subset.rfl
        | assumption
        | exact Finset.Subset.trans ‹_› ‹_›
        | exact Finset.Subset.trans ‹_› (Finset.Subset.trans ‹_› ‹_›)
        | omega
    have hTmono : ∀ a b : Fin 4, a ≤ b → T a ⊆ T b := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> dsimp [T] at *
      all_goals first
        | exact Finset.Subset.rfl
        | assumption
        | exact Finset.Subset.trans ‹_› ‹_›
        | exact Finset.Subset.trans ‹_› (Finset.Subset.trans ‹_› ‹_›)
        | omega
    have hInjS : Function.Injective S := by
      intro a b hab
      have hc := congrArg Finset.card hab
      rw [hScard, hScard] at hc
      exact Fin.ext (by omega)
    have hInjT : Function.Injective T := by
      intro a b hab
      have hc := congrArg Finset.card hab
      rw [hTcard, hTcard] at hc
      exact Fin.ext (by omega)
    let α : Finset (Fin K'.n) → ℝ := fun s =>
      if s.card = 1 then w₀ else if s.card = 2 then w₁ else if s.card = 3 then w₂ else w₃
    let β : Finset (Fin K'.n) → ℝ := fun s =>
      if s.card = 1 then w'₀ else if s.card = 2 then w'₁ else if s.card = 3 then w'₂ else w'₃
    have hαS : ∀ m : Fin 4, α (S m) = w m := by
      intro m; fin_cases m <;> simp [α, S, w, hSc0, hSc1, hSc2, hSc3]
    have hβT : ∀ m : Fin 4, β (T m) = w' m := by
      intro m; fin_cases m <;> simp [β, T, w', hTc0, hTc1, hTc2, hTc3]
    let F₁ : List (Finset (Fin K'.n)) :=
      ((List.finRange 4).filter (fun m => decide (0 < w m))).map S
    let F₂ : List (Finset (Fin K'.n)) :=
      ((List.finRange 4).filter (fun m => decide (0 < w' m))).map T
    have hF₁_set : F₁.toFinset = (Finset.univ.filter (fun m : Fin 4 => 0 < w m)).image S := by
      ext s; simp [F₁]
    have hF₂_set : F₂.toFinset = (Finset.univ.filter (fun m : Fin 4 => 0 < w' m)).image T := by
      ext s; simp [F₂]
    have hSum₁ : (∑ s ∈ F₁.toFinset, α s • simpBarycenter K'.n s) =
        w₀ • simpBarycenter K'.n S₀ + w₁ • simpBarycenter K'.n S₁ +
          w₂ • simpBarycenter K'.n S₂ + w₃ • simpBarycenter K'.n S₃ := by
      rw [hF₁_set, Finset.sum_image (fun a _ b _ h => hInjS h), Finset.sum_filter]
      have hterm : ∀ m : Fin 4,
          (if 0 < w m then α (S m) • simpBarycenter K'.n (S m) else 0) =
            w m • simpBarycenter K'.n (S m) := by
        intro m
        rw [hαS m]
        split_ifs with hpos
        · rfl
        · have hz : w m = 0 := le_antisymm (not_lt.mp hpos) (hwnn m)
          simp [hz]
      simp_rw [hterm]
      rw [Fin.sum_univ_four]
      simp [S, w, add_assoc]
    have hSum₂ : (∑ s ∈ F₂.toFinset, β s • simpBarycenter K'.n s) =
        w'₀ • simpBarycenter K'.n T₀ + w'₁ • simpBarycenter K'.n T₁ +
          w'₂ • simpBarycenter K'.n T₂ + w'₃ • simpBarycenter K'.n T₃ := by
      rw [hF₂_set, Finset.sum_image (fun a _ b _ h => hInjT h), Finset.sum_filter]
      have hterm : ∀ m : Fin 4,
          (if 0 < w' m then β (T m) • simpBarycenter K'.n (T m) else 0) =
            w' m • simpBarycenter K'.n (T m) := by
        intro m
        rw [hβT m]
        split_ifs with hpos
        · rfl
        · have hz : w' m = 0 := le_antisymm (not_lt.mp hpos) (hw'nn m)
          simp [hz]
      simp_rw [hterm]
      rw [Fin.sum_univ_four]
      simp [T, w', add_assoc]
    obtain ⟨hSetEq, hWtEq⟩ := hFlagUniq F₁ F₂ α β
      (by
        intro s hs
        rcases List.mem_map.mp hs with ⟨m, hm, rfl⟩
        have hpos : 0 < w m := of_decide_eq_true (List.mem_filter.mp hm).2
        exact ⟨Finset.card_pos.mp (by rw [hScard]; omega), by rwa [hαS]⟩)
      (by
        intro s hs
        rcases List.mem_map.mp hs with ⟨m, hm, rfl⟩
        have hpos : 0 < w' m := of_decide_eq_true (List.mem_filter.mp hm).2
        exact ⟨Finset.card_pos.mp (by rw [hTcard]; omega), by rwa [hβT]⟩)
      (by
        intro a ha b hb
        rcases List.mem_map.mp ha with ⟨ma, _, rfl⟩
        rcases List.mem_map.mp hb with ⟨mb, _, rfl⟩
        rcases le_total ma mb with h | h
        · exact Or.inl (hSmono ma mb h)
        · exact Or.inr (hSmono mb ma h))
      (by
        intro a ha b hb
        rcases List.mem_map.mp ha with ⟨ma, _, rfl⟩
        rcases List.mem_map.mp hb with ⟨mb, _, rfl⟩
        rcases le_total ma mb with h | h
        · exact Or.inl (hTmono ma mb h)
        · exact Or.inr (hTmono mb ma h))
      (by rw [hSum₁, hSum₂, hVecEq])
    have hPosFwd : ∀ m : Fin 4, 0 < w m → S m = T m ∧ w m = w' m := by
      intro m hm
      have hmem₁ : S m ∈ F₁.toFinset := by
        rw [hF₁_set]
        exact Finset.mem_image_of_mem S (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩)
      have hmem₂ : S m ∈ F₂.toFinset := hSetEq ▸ hmem₁
      rw [hF₂_set] at hmem₂
      rcases Finset.mem_image.mp hmem₂ with ⟨k, _, hTk⟩
      have hkm : k = m := by
        have hc := congrArg Finset.card hTk
        rw [hTcard, hScard] at hc
        exact Fin.ext (by omega)
      subst k
      have hw_eq : w m = w' m := by
        calc w m = α (S m) := (hαS m).symm
          _ = β (S m) := hWtEq (S m) hmem₁
          _ = β (T m) := by rw [hTk]
          _ = w' m := hβT m
      exact ⟨hTk.symm, hw_eq⟩
    have hPosRev : ∀ m : Fin 4, 0 < w' m → 0 < w m := by
      intro m hm'
      have hmem₂ : T m ∈ F₂.toFinset := by
        rw [hF₂_set]
        exact Finset.mem_image_of_mem T (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm'⟩)
      have hmem₁ : T m ∈ F₁.toFinset := hSetEq.symm ▸ hmem₂
      rw [hF₁_set] at hmem₁
      rcases Finset.mem_image.mp hmem₁ with ⟨k, hk, hSk⟩
      have hkm : k = m := by
        have hc := congrArg Finset.card hSk
        rw [hScard, hTcard] at hc
        exact Fin.ext (by omega)
      subst k
      exact (Finset.mem_filter.mp hk).2
    have hAllWt : ∀ m : Fin 4, w m = w' m := by
      intro m
      by_cases hm : 0 < w m
      · exact (hPosFwd m hm).2
      · have hm0 : w m = 0 := le_antisymm (not_lt.mp hm) (hwnn m)
        have hm' : ¬ (0 < w' m) := fun h => hm (hPosRev m h)
        have hm'0 : w' m = 0 := le_antisymm (not_lt.mp hm') (hw'nn m)
        rw [hm0, hm'0]
    exact ⟨⟨hAllWt 0, hAllWt 1, hAllWt 2, hAllWt 3⟩,
      fun h => (hPosFwd 0 h).1,
      fun h => (hPosFwd 1 h).1,
      fun h => (hPosFwd 2 h).1,
      fun h => (hPosFwd 3 h).1⟩

  
  have hNotEqU : ∀ y : Fin N₂, y ∈ usOf u → vMap y ≠ vMap u := by
    intro y hy h
    have hyu : y = u := hvMap_inj h
    rw [hyu] at hy
    exact hu_not_mem hy
  let S_tor : Finset (Fin K'.n) := C'₁ \ {vMap u}
  let S_ext : Finset (Fin K'.n) := Finset.univ \ C'₁
  have hTorNe : S_tor.Nonempty := by
    let v₀ := (usOf u)[0]'hk_pos
    have hv₀_ne : vMap v₀ ≠ vMap u := hNotEqU v₀ (List.getElem_mem _)
    exact ⟨vMap v₀, Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem vMap (Finset.mem_univ v₀),
      Finset.notMem_singleton.mpr hv₀_ne⟩⟩
  have hExtNe : S_ext.Nonempty := by
    let v₀ := (usOf u)[0]'hk_pos
    have hch := hEdgeChains v₀ (List.getElem_mem _)
    have hw_pos : 0 < (wChainOf v₀).length := by have := hch.2.1; have := hch.2.2.1; omega
    let w₀ := (wChainOf v₀)[0]'hw_pos
    have hw₀_notC : w₀ ∉ C'₁ := (hch.2.2.2.2.2.1 w₀ (List.getElem_mem _)).1
    exact ⟨w₀, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w₀, hw₀_notC⟩⟩
  let M_tor : (Fin K'.n → ℝ) → ℝ := fun z => S_tor.sup' hTorNe z
  let M_ext : (Fin K'.n → ℝ) → ℝ := fun z => S_ext.sup' hExtNe z

  have hPrevSucc : ∀ idx : ℕ, idx < (usOf u).length →
      ((idx + (usOf u).length - 1) % (usOf u).length + 1) % (usOf u).length = idx := by
    intro idx hidx
    by_cases h0 : idx = 0
    · subst h0
      have hm : ((usOf u).length - 1) % (usOf u).length = (usOf u).length - 1 :=
        Nat.mod_eq_of_lt (by omega)
      rw [Nat.zero_add, hm, show (usOf u).length - 1 + 1 = (usOf u).length by omega, Nat.mod_self]
    · have h1 : idx + (usOf u).length - 1 = (idx - 1) + (usOf u).length := by omega
      have hm : (idx - 1) % (usOf u).length = idx - 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1, Nat.add_mod_right, hm, show idx - 1 + 1 = idx by omega, Nat.mod_eq_of_lt hidx]

  have hPrevOfNext : ∀ idx : ℕ, idx < (usOf u).length →
      ((idx + 1) % (usOf u).length + (usOf u).length - 1) % (usOf u).length = idx := by
    intro idx hidx
    by_cases hlt : idx + 1 < (usOf u).length
    · rw [Nat.mod_eq_of_lt hlt]
      have h1 : idx + 1 + (usOf u).length - 1 = idx + (usOf u).length := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hidx]
    · have heq : idx + 1 = (usOf u).length := by omega
      rw [heq, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      omega

  have hNeSelfNext : ∀ idx : Fin (usOf u).length,
      idx.val ≠ (idx.val + 1) % (usOf u).length := by
    intro idx
    by_cases hlt : idx.val + 1 < (usOf u).length
    · rw [Nat.mod_eq_of_lt hlt]; omega
    · have heq : idx.val + 1 = (usOf u).length := by omega
      rw [heq, Nat.mod_self]; omega

  have hNeSelfPrev : ∀ idx : Fin (usOf u).length,
      idx.val ≠ (idx.val + (usOf u).length - 1) % (usOf u).length := by
    intro idx heq
    have h : (idx.val + 1) % (usOf u).length =
        ((idx.val + (usOf u).length - 1) % (usOf u).length + 1) % (usOf u).length :=
      congrArg (fun x => (x + 1) % (usOf u).length) heq
    rw [hPrevSucc idx.val idx.isLt] at h
    exact hNeSelfNext idx h.symm

  have hPrevNeNext : ∀ idx : Fin (usOf u).length,
      (idx.val + (usOf u).length - 1) % (usOf u).length ≠ (idx.val + 1) % (usOf u).length := by
    intro idx heq
    have h : ((idx.val + (usOf u).length - 1) % (usOf u).length + 1) % (usOf u).length =
        ((idx.val + 1) % (usOf u).length + 1) % (usOf u).length :=
      congrArg (fun x => (x + 1) % (usOf u).length) heq
    rw [hPrevSucc idx.val idx.isLt] at h
    by_cases h1 : idx.val + 1 < (usOf u).length
    · rw [Nat.mod_eq_of_lt h1] at h
      by_cases h2 : idx.val + 2 < (usOf u).length
      · rw [show idx.val + 1 + 1 = idx.val + 2 by omega, Nat.mod_eq_of_lt h2] at h
        omega
      · rw [show idx.val + 1 + 1 = (usOf u).length by omega, Nat.mod_self] at h
        omega
    · rw [show idx.val + 1 = (usOf u).length by omega, Nat.mod_self, Nat.zero_add,
        Nat.mod_eq_of_lt (by omega)] at h
      omega

  have hNotBothAdj : ∀ a₁ a₂ : Fin (usOf u).length,
      ¬ ((a₁.val + 1) % (usOf u).length = a₂.val ∧ (a₂.val + 1) % (usOf u).length = a₁.val) := by
    intro a₁ a₂ ⟨h1, h2⟩
    by_cases ha1 : a₁.val + 1 < (usOf u).length
    · rw [Nat.mod_eq_of_lt ha1] at h1
      by_cases ha2 : a₂.val + 1 < (usOf u).length
      · rw [Nat.mod_eq_of_lt ha2] at h2; omega
      · have heq2 : a₂.val + 1 = (usOf u).length := by omega
        rw [heq2, Nat.mod_self] at h2; omega
    · have heq1 : a₁.val + 1 = (usOf u).length := by omega
      rw [heq1, Nat.mod_self] at h1
      have ha2 : a₂.val + 1 < (usOf u).length := by omega
      rw [Nat.mod_eq_of_lt ha2] at h2; omega

  
  have hSectorDecomp : ∀ q ∈ D_u,
      ∃ (i : Fin (usOf u).length) (μ₀ μ₁ μ₂ : ℝ),
        0 ≤ μ₀ ∧ 0 ≤ μ₁ ∧ 0 ≤ μ₂ ∧ μ₀ + μ₁ + μ₂ = 1 ∧
        let hiQ : i.val < Q_u.length := Nat.lt_of_lt_of_eq i.isLt hQ_len.symm
        let hjQ : (i.val + 1) % (usOf u).length < Q_u.length :=
          Nat.lt_of_lt_of_eq (Nat.mod_lt _ hk_pos) hQ_len.symm
        let B := Q_u[i.val]'hiQ
        let C := Q_u[(i.val + 1) % (usOf u).length]'hjQ
        let m₁ := (1 / 2 : ℝ) • pFund u + (1 / 2 : ℝ) • B
        let c  := (1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
        let m₂ := (1 / 2 : ℝ) • pFund u + (1 / 2 : ℝ) • C
        ((pFund u, m₁, c) ∈ fc1cDualSectors (pFund u) Q_u ∧
           q = μ₀ • pFund u + μ₁ • m₁ + μ₂ • c ∧
           fc1cDualGauge (pFund u) Q_u q = μ₁ + μ₂) ∨
        ((pFund u, c, m₂) ∈ fc1cDualSectors (pFund u) Q_u ∧
           q = μ₀ • pFund u + μ₁ • c + μ₂ • m₂ ∧
           fc1cDualGauge (pFund u) Q_u q = μ₁ + μ₂) := by
    intro q hq
    rcases Set.mem_iUnion₂.mp hq with ⟨S, hS_mem, hq_hull⟩
    unfold fc1cDualSectors at hS_mem
    rcases List.mem_flatMap.mp hS_mem with ⟨iQ, _, hS_pair⟩
    let i : Fin (usOf u).length := ⟨iQ.val, Nat.lt_of_lt_of_eq iQ.isLt hQ_len⟩
    have hC_eq : Q_u[(iQ.val + 1) % Q_u.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt iQ.isLt)) =
        Q_u[(i.val + 1) % (usOf u).length]'
          (Nat.lt_of_lt_of_eq (Nat.mod_lt _ hk_pos) hQ_len.symm) := by
      congr 1
      dsimp [i]
      rw [← hQ_len]
    have hB_eq : Q_u[iQ.val]'iQ.isLt = Q_u[i.val]'(Nat.lt_of_lt_of_eq i.isLt hQ_len.symm) := rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hS_pair
    rcases hS_pair with rfl | rfl
    · obtain ⟨μ₀, μ₁, μ₂, hμ₀, hμ₁, hμ₂, hμsum, hq_eq⟩ := (hTriHullBary _ _ _ q).mp hq_hull
      have hS_in : (pFund u,
          (1 / 2 : ℝ) • pFund u + (1 / 2 : ℝ) • (Q_u[iQ.val]'iQ.isLt),
          (1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • (Q_u[iQ.val]'iQ.isLt) +
            (1 / 3 : ℝ) • (Q_u[(iQ.val + 1) % Q_u.length]'
              (Nat.mod_lt _ (Nat.zero_lt_of_lt iQ.isLt)))) ∈
          fc1cDualSectors (pFund u) Q_u := by
        unfold fc1cDualSectors
        exact List.mem_flatMap.mpr ⟨iQ, List.mem_finRange iQ, by simp⟩
      have hg := hSecGauge _ hS_in μ₀ μ₁ μ₂ hμ₀ hμ₁ hμ₂ hμsum
      rw [← hq_eq] at hg
      refine ⟨i, μ₀, μ₁, μ₂, hμ₀, hμ₁, hμ₂, hμsum, Or.inl ?_⟩
      rw [hB_eq, hC_eq] at hS_in hq_eq
      exact ⟨hS_in, hq_eq, hg⟩
    · obtain ⟨μ₀, μ₁, μ₂, hμ₀, hμ₁, hμ₂, hμsum, hq_eq⟩ := (hTriHullBary _ _ _ q).mp hq_hull
      have hS_in : (pFund u,
          (1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • (Q_u[iQ.val]'iQ.isLt) +
            (1 / 3 : ℝ) • (Q_u[(iQ.val + 1) % Q_u.length]'
              (Nat.mod_lt _ (Nat.zero_lt_of_lt iQ.isLt))),
          (1 / 2 : ℝ) • pFund u +
            (1 / 2 : ℝ) • (Q_u[(iQ.val + 1) % Q_u.length]'
              (Nat.mod_lt _ (Nat.zero_lt_of_lt iQ.isLt)))) ∈
          fc1cDualSectors (pFund u) Q_u := by
        unfold fc1cDualSectors
        exact List.mem_flatMap.mpr ⟨iQ, List.mem_finRange iQ, by simp⟩
      have hg := hSecGauge _ hS_in μ₀ μ₁ μ₂ hμ₀ hμ₁ hμ₂ hμsum
      rw [← hq_eq] at hg
      refine ⟨i, μ₀, μ₁, μ₂, hμ₀, hμ₁, hμ₂, hμsum, Or.inr ?_⟩
      rw [hB_eq, hC_eq] at hS_in hq_eq
      exact ⟨hS_in, hq_eq, hg⟩

  
  have hCoreProp : ∀ x ∈ Cyl_u, x 0 = 0 →
      M_ext (Ψ_cup x) = 0 ∧
      (x 1, x 2) = Ψ_cup x (vMap u) • pFund u +
        ∑ r : Fin (usOf u).length,
          Ψ_cup x (vMap ((usOf u)[r.val]'r.isLt)) •
            (Q_u[r.val]'(Nat.lt_of_lt_of_eq r.isLt hQ_len.symm)) := by
    intro x hx hx0
    let q : ℝ × ℝ := (x 1, x 2)
    have hq : q ∈ D_u := hx.2
    have hx_eq : x = fc1cMkSlabPt 0 q := by
      calc x = fc1cMkSlabPt (x 0) q := (hSlabCoords 0 (0, 0) x).2.2.symm
        _ = fc1cMkSlabPt 0 q := by rw [hx0]
    obtain ⟨i, μ₀, μ₁, μ₂, hμ₀, hμ₁, hμ₂, hμsum, hSec⟩ := hSectorDecomp q hq
    let hiQ : i.val < Q_u.length := Nat.lt_of_lt_of_eq i.isLt hQ_len.symm
    let hjQ : (i.val + 1) % (usOf u).length < Q_u.length :=
      Nat.lt_of_lt_of_eq (Nat.mod_lt _ hk_pos) hQ_len.symm
    have hPrimal : ∃ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧
        q = α₀ • pFund u + α₁ • (Q_u[i.val]'hiQ) +
              α₂ • (Q_u[(i.val + 1) % (usOf u).length]'hjQ) := by
      rcases hSec with ⟨_, hq_eq, _⟩ | ⟨_, hq_eq, _⟩
      · refine ⟨μ₀ + (1 / 2) * μ₁ + (1 / 3) * μ₂, (1 / 2) * μ₁ + (1 / 3) * μ₂, (1 / 3) * μ₂,
          by linarith, by linarith, by linarith, by linarith, ?_⟩
        rw [hq_eq]; ext <;> simp <;> ring
      · refine ⟨μ₀ + (1 / 3) * μ₁ + (1 / 2) * μ₂, (1 / 3) * μ₁, (1 / 3) * μ₁ + (1 / 2) * μ₂,
          by linarith, by linarith, by linarith, by linarith, ?_⟩
        rw [hq_eq]; ext <;> simp <;> ring
    obtain ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hαsum, hq_primal⟩ := hPrimal
    have hz_eq : Ψ_cup x =
        α₀ • simpBarycenter K'.n {vMap u} +
        α₁ • simpBarycenter K'.n {vMap ((usOf u)[i.val]'i.isLt)} +
        α₂ • simpBarycenter K'.n
          {vMap ((usOf u)[(i.val + 1) % (usOf u).length]'(Nat.mod_lt _ hk_pos))} := by
      rw [hx_eq]
      have hq' : α₀ • pFund u + α₁ • (Q_u[i.val]'hiQ) +
          α₂ • (Q_u[(i.val + 1) % (usOf u).length]'hjQ) ∈ D_u := hq_primal ▸ hq
      simpa [ ← hq_primal ] using hCupCore i hiQ hjQ α₀ α₁ α₂ hα₀ hα₁ hα₂ hαsum hq'
    have hExtZero : ∀ w ∈ S_ext, Ψ_cup x w = 0 := by
      intro w hw
      have hw_notC : w ∉ C'₁ := (Finset.mem_sdiff.mp hw).2
      have hne : ∀ y : Fin N₂, w ≠ vMap y :=
        fun y hy => hw_notC (hy ▸ Finset.mem_image_of_mem vMap (Finset.mem_univ y))
      rw [hz_eq]
      simp [simpBarycenter, hne]
    have hMext : M_ext (Ψ_cup x) = 0 := by
      have hle0 : M_ext (Ψ_cup x) ≤ 0 :=
        Finset.sup'_le hExtNe _ (fun w hw => le_of_eq (hExtZero w hw))
      have hne := hExtNe
      rcases hne with ⟨w₀, hw₀⟩
      exact le_antisymm hle0 (by simpa [hExtZero w₀ hw₀] using Finset.le_sup' (Ψ_cup x) hw₀)
    refine ⟨hMext, ?_⟩
    let nextFin : Fin (usOf u).length := ⟨(i.val + 1) % (usOf u).length, Nat.mod_lt _ hk_pos⟩
    have hne_u : ∀ r : Fin (usOf u).length, vMap u ≠ vMap ((usOf u)[r.val]'r.isLt) :=
      fun r => (hNotEqU _ (List.getElem_mem _)).symm
    have hAtU : Ψ_cup x (vMap u) = α₀ := by
      rw [hz_eq]
      have h1 := hne_u i
      have h2 := hne_u nextFin
      dsimp [nextFin] at h2
      simp [simpBarycenter, h1, h2]
    have hAtR : ∀ r : Fin (usOf u).length,
        Ψ_cup x (vMap ((usOf u)[r.val]'r.isLt)) =
          (if r = i then α₁ else 0) + (if r = nextFin then α₂ else 0) := by
      intro r
      rw [hz_eq]
      have h0 : vMap ((usOf u)[r.val]'r.isLt) ≠ vMap u := (hne_u r).symm
      have hiff : ∀ m : Fin (usOf u).length,
          vMap ((usOf u)[r.val]'r.isLt) = vMap ((usOf u)[m.val]'m.isLt) ↔ r = m := by
        intro m
        rw [hvMap_inj.eq_iff, List.Nodup.getElem_inj_iff hus_nd, Fin.ext_iff]
      have hi_iff := hiff i
      have hn_iff := hiff nextFin
      dsimp [nextFin] at hn_iff
      simp [simpBarycenter, h0, hi_iff, hn_iff, nextFin]
    rw [hAtU]
    simp_rw [hAtR, add_smul, ite_smul, zero_smul]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, nextFin]
    change q = _
    rw [hq_primal, add_assoc]

  
  have hLidProp : ∀ x ∈ Cyl_u, 0 < x 0 →
      fc1cDualGauge (pFund u) Q_u (x 1, x 2) ≤ x 0 →
      0 < M_ext (Ψ_cup x) ∧
      M_tor (Ψ_cup x) ≤ M_ext (Ψ_cup x) ∧
      x 0 = 1 - Ψ_cup x (vMap u) + M_ext (Ψ_cup x) ∧
      let q_lid := pFund u + (x 0)⁻¹ • ((x 1, x 2) - pFund u)
      q_lid ∈ D_u ∧
      Ψ_cup x = (1 - x 0) • simpBarycenter K'.n {vMap u} + (x 0) • Ψ_lid q_lid := by
    intro x hx ht hr_le
    let t := x 0
    let q := (x 1, x 2)
    let r := fc1cDualGauge (pFund u) Q_u q
    let q_lid := pFund u + t⁻¹ • (q - pFund u)
    have hnot_max : ¬ (max (x 0) (fc1cDualGauge (pFund u) Q_u (x 1, x 2)) ≤ 0) :=
      not_le.mpr (lt_of_lt_of_le ht (le_max_left _ _))
    have hz_cup : Ψ_cup x = (1 - t) • simpBarycenter K'.n {vMap u} + t • Ψ_lid q_lid := by
      change fc1cwCupMap (vMap u) (pFund u) vMap (usOf u) Q_u tChainOf wChainOf Ψ_lid x = _
      unfold fc1cwCupMap
      simp only [hnot_max, hr_le, ↓reduceIte]
      rfl
    have hq_lid_in : q_lid ∈ D_u := by
      obtain ⟨i, μ₀, μ₁, μ₂, hμ₀, hμ₁, hμ₂, hμsum, hSec⟩ := hSectorDecomp q hx.2
      have hScale : ∀ (P₁ P₂ : ℝ × ℝ),
          (pFund u, P₁, P₂) ∈ fc1cDualSectors (pFund u) Q_u →
          q = μ₀ • pFund u + μ₁ • P₁ + μ₂ • P₂ →
          r = μ₁ + μ₂ →
          q_lid ∈ D_u := by
        intro P₁ P₂ hS_in hq_eq hr_eq
        have ht_ne : t ≠ 0 := ne_of_gt ht
        have hsum_le : (μ₁ + μ₂) / t ≤ 1 := div_le_one_of_le₀ (hr_eq ▸ hr_le) ht.le
        have hdiv_add : μ₁ / t + μ₂ / t = (μ₁ + μ₂) / t := (add_div μ₁ μ₂ t).symm
        have hhull : q_lid ∈ triHull2D (pFund u, P₁, P₂) := by
          rw [hTriHullBary]
          refine ⟨1 - μ₁ / t - μ₂ / t, μ₁ / t, μ₂ / t,
            by linarith, div_nonneg hμ₁ ht.le, div_nonneg hμ₂ ht.le, by ring, ?_⟩
          have hμ₀_eq : μ₀ = 1 - μ₁ - μ₂ := by linarith
          dsimp [q_lid]
          rw [hq_eq, hμ₀_eq]
          ext <;> simp <;> field_simp [ht_ne] <;> ring
        exact Set.mem_iUnion₂.mpr ⟨(pFund u, P₁, P₂), hS_in, hhull⟩
      rcases hSec with ⟨hS_in, hq_eq, hr_eq⟩ | ⟨hS_in, hq_eq, hr_eq⟩
      · exact hScale _ _ hS_in hq_eq hr_eq
      · exact hScale _ _ hS_in hq_eq hr_eq
    obtain ⟨w₀, s₂, t_tet, c₁, c₂, c₃, ht_tet, hw₀_notC, _, hss01, hss12, hss23,
      hc₁, hc₂, hc₃, hcsum, hLidEq⟩ := hLidFlags q_lid hq_lid_in
    have hcard0 : ({vMap u} : Finset (Fin K'.n)).card = 1 := Finset.card_singleton _
    have hcard3 : (zhTetFinset t_tet).card = 4 := hTetCard t_tet ht_tet
    have hlt01 : 1 < ({vMap u, w₀} : Finset (Fin K'.n)).card := hcard0 ▸ Finset.card_lt_card hss01
    have hlt12 : ({vMap u, w₀} : Finset (Fin K'.n)).card < s₂.card := Finset.card_lt_card hss12
    have hlt23 : s₂.card < 4 := hcard3 ▸ Finset.card_lt_card hss23
    have hcard1 : ({vMap u, w₀} : Finset (Fin K'.n)).card = 2 := by omega
    have hcard2 : s₂.card = 3 := by omega
    let lam : ℝ := t * (c₁ * (1 / 2) + c₂ * (1 / 3) + c₃ * (1 / 4))
    have hlam_pos : 0 < lam := by
      have hcomb_pos : 0 < c₁ * (1 / 2) + c₂ * (1 / 3) + c₃ * (1 / 4) := by linarith
      exact mul_pos ht hcomb_pos
    have hvu_C : vMap u ∈ C'₁ := Finset.mem_image_of_mem vMap (Finset.mem_univ u)
    have hw₀_ne_vu : w₀ ≠ vMap u := fun h => hw₀_notC (h ▸ hvu_C)
    have hw₀_in1 : w₀ ∈ ({vMap u, w₀} : Finset (Fin K'.n)) := by simp
    have hw₀_in2 : w₀ ∈ s₂ := hss12.subset hw₀_in1
    have hw₀_in3 : w₀ ∈ zhTetFinset t_tet := hss23.subset hw₀_in2
    have hzw₀ : Ψ_cup x w₀ = lam := by
      rw [hz_cup, hLidEq]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      unfold simpBarycenter
      simp only [Finset.mem_singleton, hw₀_ne_vu, ↓reduceIte, mul_zero, zero_add,
        hw₀_in1, hw₀_in2, hw₀_in3, hcard1, hcard2, hcard3]
      norm_num [lam]
    have hExtLe : ∀ w ∈ S_ext, Ψ_cup x w ≤ lam := by
      intro w hw
      have hw_notC : w ∉ C'₁ := (Finset.mem_sdiff.mp hw).2
      have hw_ne_vu : w ≠ vMap u := fun h => hw_notC (h ▸ hvu_C)
      have hb1 := (hBaryLe {vMap u, w₀} w).2
      have hb2 := (hBaryLe s₂ w).2
      have hb3 := (hBaryLe (zhTetFinset t_tet) w).2
      rw [hcard1] at hb1; rw [hcard2] at hb2; rw [hcard3] at hb3
      norm_num at hb1 hb2 hb3
      rw [hz_cup, hLidEq]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hb0 : simpBarycenter K'.n {vMap u} w = 0 := by simp [simpBarycenter, hw_ne_vu]
      rw [hb0, mul_zero, zero_add]
      have ht_nn : 0 ≤ t := ht.le
      have hc1b := mul_le_mul_of_nonneg_left hb1 hc₁
      have hc2b := mul_le_mul_of_nonneg_left hb2 hc₂
      have hc3b := mul_le_mul_of_nonneg_left hb3 hc₃
      have hsum_le : c₁ * simpBarycenter K'.n {vMap u, w₀} w +
          c₂ * simpBarycenter K'.n s₂ w +
          c₃ * simpBarycenter K'.n (zhTetFinset t_tet) w ≤
          c₁ * (1 / 2) + c₂ * (1 / 3) + c₃ * (1 / 4) := by linarith
      exact mul_le_mul_of_nonneg_left hsum_le ht_nn
    have hw₀_ext : w₀ ∈ S_ext := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w₀, hw₀_notC⟩
    have hMext_eq : M_ext (Ψ_cup x) = lam :=
      le_antisymm (Finset.sup'_le hExtNe _ hExtLe)
        (hzw₀ ▸ Finset.le_sup' (Ψ_cup x) hw₀_ext)
    have hvu_in1 : vMap u ∈ ({vMap u, w₀} : Finset (Fin K'.n)) := by simp
    have hvu_in2 : vMap u ∈ s₂ := hss12.subset hvu_in1
    have hvu_in3 : vMap u ∈ zhTetFinset t_tet := hss23.subset hvu_in2
    have hz_vu : Ψ_cup x (vMap u) = 1 - t + lam := by
      rw [hz_cup, hLidEq]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      unfold simpBarycenter
      simp only [Finset.mem_singleton, ↓reduceIte, hcard0, hvu_in1, hvu_in2, hvu_in3,
        hcard1, hcard2, hcard3]
      norm_num [lam]
    have hTorLe : ∀ v' ∈ S_tor, Ψ_cup x v' ≤ lam := by
      intro v' hv'
      rcases Finset.mem_sdiff.mp hv' with ⟨hv'_C, hv'_ne⟩
      have hv'_ne_vu : v' ≠ vMap u := Finset.notMem_singleton.mp hv'_ne
      have hv'_ne_w0 : v' ≠ w₀ := fun h => hw₀_notC (h ▸ hv'_C)
      have hb0 : simpBarycenter K'.n {vMap u} v' = 0 := by simp [simpBarycenter, hv'_ne_vu]
      have hb1 : simpBarycenter K'.n {vMap u, w₀} v' = 0 := by
        simp [simpBarycenter, hv'_ne_vu, hv'_ne_w0]
      have hb2 := (hBaryLe s₂ v').2
      have hb3 := (hBaryLe (zhTetFinset t_tet) v').2
      rw [hcard2] at hb2; rw [hcard3] at hb3
      norm_num at hb2 hb3
      rw [hz_cup, hLidEq]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hb0, hb1, mul_zero, zero_add]
      have ht_nn : 0 ≤ t := ht.le
      have hc2b := mul_le_mul_of_nonneg_left hb2 hc₂
      have hc3b := mul_le_mul_of_nonneg_left hb3 hc₃
      have hsum_le : c₂ * simpBarycenter K'.n s₂ v' +
          c₃ * simpBarycenter K'.n (zhTetFinset t_tet) v' ≤
          c₁ * (1 / 2) + c₂ * (1 / 3) + c₃ * (1 / 4) := by linarith
      exact mul_le_mul_of_nonneg_left hsum_le ht_nn
    have hMtor_le : M_tor (Ψ_cup x) ≤ lam := Finset.sup'_le hTorNe _ hTorLe
    refine ⟨hMext_eq ▸ hlam_pos, hMext_eq ▸ hMtor_le, ?_, hq_lid_in, hz_cup⟩
    rw [hMext_eq, hz_vu]
    ring

  
  have hGetLastD : ∀ (l : List (Finset (Fin K'.n))) (d : Finset (Fin K'.n)) (hl : 0 < l.length),
      l.getLastD d = l[l.length - 1]'(by omega) := by
    intro l d hl
    have hne : l ≠ [] := List.ne_nil_of_length_pos hl
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne, Option.getD_some,
      List.getLast_eq_getElem]

  have hWallProp : ∀ x ∈ Cyl_u, 0 < x 0 →
      x 0 < fc1cDualGauge (pFund u) Q_u (x 1, x 2) →
      let t := x 0
      let q := (x 1, x 2)
      let r := fc1cDualGauge (pFund u) Q_u q
      let z := Ψ_cup x
      0 < M_ext z ∧ M_ext z < M_tor z ∧
      ∃ (idx : Fin (usOf u).length) (isRight : Bool) (s : ℝ),
        let prev := (idx.val + (usOf u).length - 1) % (usOf u).length
        let next := (idx.val + 1) % (usOf u).length
        let v := (usOf u)[idx.val]'idx.isLt
        let y_R := (usOf u)[prev]'(Nat.mod_lt _ hk_pos)
        let y_L := (usOf u)[next]'(Nat.mod_lt _ hk_pos)
        let A := Q_u[prev]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ hk_pos) hQ_len.symm)
        let B := Q_u[idx.val]'(Nat.lt_of_lt_of_eq idx.isLt hQ_len.symm)
        let C := Q_u[next]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ hk_pos) hQ_len.symm)
        let c_R := (1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B
        let m_B := (1 / 2 : ℝ) • pFund u + (1 / 2 : ℝ) • B
        let c_L := (1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
        let y_end := if isRight then y_R else y_L
        let c_end := if isRight then c_R else c_L
        let tC := tChainOf v
        let wC := wChainOf v
        let m_cnt := wC.length
        s ∈ Set.Icc (0 : ℝ) 1 ∧
        q = (1 - r) • pFund u + r • ((1 - s) • m_B + s • c_end) ∧
        ((t / r < s ∧
          ∃ S₃ : Finset (Fin K'.n),
            ({vMap u, vMap v, vMap y_end} : Finset (Fin K'.n)) ⊆ S₃ ∧
            S₃.card = 4 ∧
            z = (1 - r) • simpBarycenter K'.n {vMap u} +
                (r * (1 - s)) • simpBarycenter K'.n {vMap u, vMap v} +
                (r * s - t) • simpBarycenter K'.n {vMap u, vMap v, vMap y_end} +
                t • simpBarycenter K'.n S₃) ∨
         (s ≤ t / r ∧
          ∃ (j r₂ r₃ : ℕ) (hr₂ : r₂ < m_cnt) (hr₃ : r₃ < tC.length)
            (β d₂ d₃ : ℝ),
            β ∈ Set.Icc (0 : ℝ) 1 ∧
            (if isRight then
              (j : ℝ) + β ≤ (m_cnt : ℝ) ∧
                s = (t / r) * (((m_cnt : ℝ) - ((j : ℝ) + β)) / (m_cnt : ℝ))
             else
              (m_cnt : ℝ) ≤ (j : ℝ) + β ∧
                s = (t / r) * ((((j : ℝ) + β) - (m_cnt : ℝ)) / (m_cnt : ℝ))) ∧
            ({vMap u, vMap v, wC[r₂]'hr₂} : Finset (Fin K'.n)) ⊆ zhTetFinset (tC[r₃]'hr₃) ∧
            0 ≤ d₂ ∧ 0 ≤ d₃ ∧ d₂ + d₃ = t ∧
            t * ((j : ℝ) + β) = ((2 * r₂ + 1 : ℕ) : ℝ) * d₂ + ((2 * r₃ : ℕ) : ℝ) * d₃ ∧
            z = (1 - r) • simpBarycenter K'.n {vMap u} +
                (r - t) • simpBarycenter K'.n {vMap u, vMap v} +
                d₂ • simpBarycenter K'.n {vMap u, vMap v, wC[r₂]'hr₂} +
                d₃ • simpBarycenter K'.n (zhTetFinset (tC[r₃]'hr₃)))) := by
    intro x hx ht htr
    let t := x 0
    let q := (x 1, x 2)
    let r := fc1cDualGauge (pFund u) Q_u q
    have hr_pos : 0 < r := lt_trans ht htr
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    have hr_le1 : r ≤ 1 := ((hStarIff q).mp hx.2).2
    let τ : ℝ := t / r
    have hτ_pos : 0 < τ := div_pos ht hr_pos
    have hτ_lt1 : τ < 1 := (div_lt_one hr_pos).mpr htr
    have hτ_mem : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨hτ_pos.le, hτ_lt1.le⟩

    
    have hRimParam : ∃ (idx : Fin (usOf u).length) (isRight : Bool) (s : ℝ),
        let prev := (idx.val + (usOf u).length - 1) % (usOf u).length
        let next := (idx.val + 1) % (usOf u).length
        let A := Q_u[prev]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ hk_pos) hQ_len.symm)
        let B := Q_u[idx.val]'(Nat.lt_of_lt_of_eq idx.isLt hQ_len.symm)
        let C := Q_u[next]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ hk_pos) hQ_len.symm)
        let c_R := (1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B
        let m_B := (1 / 2 : ℝ) • pFund u + (1 / 2 : ℝ) • B
        let c_L := (1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
        let c_end := if isRight then c_R else c_L
        let q_rim := (1 - s) • m_B + s • c_end
        s ∈ Set.Icc (0 : ℝ) 1 ∧
        q = (1 - r) • pFund u + r • q_rim ∧
        pFund u + r⁻¹ • (q - pFund u) = q_rim ∧
        fc1cDualGauge (pFund u) Q_u q_rim = 1 := by
      obtain ⟨i, μ₀, μ₁, μ₂, hμ₀, hμ₁, hμ₂, hμsum, hSec⟩ := hSectorDecomp q hx.2
      rcases hSec with ⟨hS_in, hq_eq, hr_eq⟩ | ⟨hS_in, hq_eq, hr_eq⟩
      · have hr_sum : r = μ₁ + μ₂ := hr_eq
        let s : ℝ := μ₂ / r
        have hs0 : 0 ≤ s := div_nonneg hμ₂ hr_pos.le
        have hs1 : s ≤ 1 := div_le_one_of_le₀ (by linarith [hr_sum]) hr_pos.le
        have h1s : 1 - s = μ₁ / r := by
          dsimp [s]; field_simp [hr_ne]; linarith [hr_sum]
        refine ⟨i, false, s, ⟨hs0, hs1⟩, ?_, ?_, ?_⟩
        · have hμ₀_eq : μ₀ = 1 - r := by linarith [hr_sum]
          rw [hq_eq, hμ₀_eq, h1s]
          dsimp [s]; ext <;> simp <;> field_simp [hr_ne] <;> ring
        · have hμ₀_eq : μ₀ = 1 - r := by linarith [hr_sum]
          dsimp [q] at *
          rw [hq_eq, hμ₀_eq, h1s]
          dsimp [s]; ext <;> simp <;> field_simp [hr_ne] <;> ring
        · have hg := hSecGauge _ hS_in 0 (1 - s) s le_rfl (by linarith) hs0 (by ring)
          simpa using hg
      · have hr_sum : r = μ₁ + μ₂ := hr_eq
        let idx : Fin (usOf u).length := ⟨(i.val + 1) % (usOf u).length, Nat.mod_lt _ hk_pos⟩
        have hprev_eq : (idx.val + (usOf u).length - 1) % (usOf u).length = i.val :=
          hPrevOfNext i.val i.isLt
        have hA_eq : Q_u[(idx.val + (usOf u).length - 1) % (usOf u).length]'
            (Nat.lt_of_lt_of_eq (Nat.mod_lt _ hk_pos) hQ_len.symm) =
            Q_u[i.val]'(Nat.lt_of_lt_of_eq i.isLt hQ_len.symm) := by
          congr 1
        let s : ℝ := μ₁ / r
        have hs0 : 0 ≤ s := div_nonneg hμ₁ hr_pos.le
        have hs1 : s ≤ 1 := div_le_one_of_le₀ (by linarith [hr_sum]) hr_pos.le
        have h1s : 1 - s = μ₂ / r := by
          dsimp [s]; field_simp [hr_ne]; linarith [hr_sum]
        refine ⟨idx, true, s, ⟨hs0, hs1⟩, ?_, ?_, ?_⟩
        · have hμ₀_eq : μ₀ = 1 - r := by linarith [hr_sum]
          dsimp only [↓reduceIte]
          rw [hA_eq, hq_eq, hμ₀_eq, h1s]
          dsimp [idx, s]; ext <;> simp <;> field_simp [hr_ne] <;> ring
        · have hμ₀_eq : μ₀ = 1 - r := by linarith [hr_sum]
          dsimp only [↓reduceIte]
          dsimp [q] at *
          rw [hA_eq, hq_eq, hμ₀_eq, h1s]
          dsimp [idx, s]; ext <;> simp <;> field_simp [hr_ne] <;> ring
        · simp only [↓reduceIte]
          rw [hA_eq]
          have harg : (1 - s) • ((1 / 2 : ℝ) • pFund u +
                (1 / 2 : ℝ) • (Q_u[idx.val]'(Nat.lt_of_lt_of_eq idx.isLt hQ_len.symm))) +
              s • ((1 / 3 : ℝ) • pFund u +
                (1 / 3 : ℝ) • (Q_u[i.val]'(Nat.lt_of_lt_of_eq i.isLt hQ_len.symm)) +
                (1 / 3 : ℝ) • (Q_u[idx.val]'(Nat.lt_of_lt_of_eq idx.isLt hQ_len.symm))) =
              (0 : ℝ) • pFund u +
              s • ((1 / 3 : ℝ) • pFund u +
                (1 / 3 : ℝ) • (Q_u[i.val]'(Nat.lt_of_lt_of_eq i.isLt hQ_len.symm)) +
                (1 / 3 : ℝ) • (Q_u[(i.val + 1) % (usOf u).length]'
                  (Nat.lt_of_lt_of_eq (Nat.mod_lt _ hk_pos) hQ_len.symm))) +
              (1 - s) • ((1 / 2 : ℝ) • pFund u +
                (1 / 2 : ℝ) • (Q_u[(i.val + 1) % (usOf u).length]'
                  (Nat.lt_of_lt_of_eq (Nat.mod_lt _ hk_pos) hQ_len.symm))) := by
            dsimp [idx]; ext <;> simp <;> ring
          rw [harg, hSecGauge _ hS_in 0 s (1 - s) le_rfl hs0 (by linarith) (by ring)]
          ring

    obtain ⟨idx, isRight, s, hs_mem, hq_cone, hq_rim_eq, hq_rim_gauge⟩ := hRimParam
    let prev := (idx.val + (usOf u).length - 1) % (usOf u).length
    let next := (idx.val + 1) % (usOf u).length
    let v := (usOf u)[idx.val]'idx.isLt
    let y_R := (usOf u)[prev]'(Nat.mod_lt _ hk_pos)
    let y_L := (usOf u)[next]'(Nat.mod_lt _ hk_pos)
    let A := Q_u[prev]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ hk_pos) hQ_len.symm)
    let B := Q_u[idx.val]'(Nat.lt_of_lt_of_eq idx.isLt hQ_len.symm)
    let C := Q_u[next]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ hk_pos) hQ_len.symm)
    let c_R := (1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B
    let m_B := (1 / 2 : ℝ) • pFund u + (1 / 2 : ℝ) • B
    let c_L := (1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
    let y_end := if isRight then y_R else y_L
    let c_end := if isRight then c_R else c_L
    let q_rim := (1 - s) • m_B + s • c_end
    let tC := tChainOf v
    let wC := wChainOf v
    let m_cnt := wC.length
    let fullRim := fc1cEdgeRimSimps (vMap u) (vMap v) tC wC
    let rimHalf := if isRight then (fullRim.take (m_cnt + 1)).reverse else fullRim.drop m_cnt

    
    have hz_wall : Ψ_cup x = (1 - r) • simpBarycenter K'.n {vMap u} +
        r • fc1cEvalWallHalf {vMap u, vMap v} {vMap u, vMap v, vMap y_end} rimHalf τ s := by
      have hnot_xr : ¬ (max (x 0) (fc1cDualGauge (pFund u) Q_u (x 1, x 2)) ≤ 0) :=
        not_le.mpr (lt_of_lt_of_le ht (le_max_left _ _))
      have hnot_rle : ¬ (fc1cDualGauge (pFund u) Q_u (x 1, x 2) ≤ x 0) := not_le.mpr htr
      have hx_cup : Ψ_cup x = (1 - r) • simpBarycenter K'.n {vMap u} +
          r • fc1cwWallEval (vMap u) (pFund u) vMap (usOf u) Q_u tChainOf wChainOf τ q_rim := by
        change fc1cwCupMap (vMap u) (pFund u) vMap (usOf u) Q_u tChainOf wChainOf Ψ_lid x = _
        unfold fc1cwCupMap
        simp only [hnot_xr, hnot_rle, ↓reduceIte]
        change (1 - r) • simpBarycenter K'.n {vMap u} +
          r • fc1cwWallEval (vMap u) (pFund u) vMap (usOf u) Q_u tChainOf wChainOf
            τ (pFund u + r⁻¹ • (q - pFund u)) = _
        rw [hq_rim_eq]
      have hrim_cup : Ψ_cup (fc1cMkSlabPt τ q_rim) =
          fc1cwWallEval (vMap u) (pFund u) vMap (usOf u) Q_u tChainOf wChainOf τ q_rim := by
        have h0 := (hSlabCoords τ q_rim 0).1
        have hyz := (hSlabCoords τ q_rim 0).2.1
        change fc1cwCupMap (vMap u) (pFund u) vMap (usOf u) Q_u tChainOf wChainOf Ψ_lid
          (fc1cMkSlabPt τ q_rim) = _
        unfold fc1cwCupMap
        dsimp only
        rw [h0, hyz, hq_rim_gauge]
        have hnot0 : ¬ (max τ 1 ≤ 0) := not_le.mpr (lt_of_lt_of_le zero_lt_one (le_max_right τ 1))
        have hnot1 : ¬ ((1 : ℝ) ≤ τ) := not_le.mpr hτ_lt1
        simp only [hnot0, hnot1, ↓reduceIte]
        have hdiv1 : τ / (1 : ℝ) = τ := div_one τ
        have harg1 : pFund u + (1 : ℝ)⁻¹ • (q_rim - pFund u) = q_rim := by ext <;> simp
        rw [hdiv1, harg1]
        simp
      rw [hx_cup, ← hrim_cup]
      have hwalls := hCupWalls idx τ hτ_mem s hs_mem
      cases isRight
      · dsimp [q_rim, c_end, y_end, rimHalf]
        rw [hwalls.2]
      · dsimp [q_rim, c_end, y_end, rimHalf]
        rw [hwalls.1]

    
    have hv_mem : v ∈ usOf u := List.getElem_mem _
    rcases hEdgeChains v hv_mem with
      ⟨_, htC_ge2, hwC_len, htC_nd, hwC_nd, hwC_out, htC_iff, hTet0, hTetMid, hTetLast⟩
    have hwC_raw : (wChainOf v).length = m_cnt := rfl
    have htC_raw : (tChainOf v).length = m_cnt + 1 := hwC_len.symm
    have htC_len : tC.length = m_cnt + 1 := hwC_len.symm
    have hm_eq : wC.length = m_cnt := rfl
    have hm_pos : 0 < m_cnt := by omega
    have ht0_lt : 0 < tC.length := by omega
    have htL_lt : m_cnt < tC.length := by omega
    obtain ⟨hRimLen, hRimEven, hRimOdd⟩ := hFullRimGet (vMap u) (vMap v) tC wC hwC_len
    have hfull_len : fullRim.length = 2 * m_cnt + 1 := hRimLen

    have hvu_C : vMap u ∈ C'₁ := Finset.mem_image_of_mem vMap (Finset.mem_univ u)
    have hvv_C : vMap v ∈ C'₁ := Finset.mem_image_of_mem vMap (Finset.mem_univ v)
    have hvv_ne_vu : vMap v ≠ vMap u := hNotEqU v hv_mem
    have hvv_tor : vMap v ∈ S_tor :=
      Finset.mem_sdiff.mpr ⟨hvv_C, Finset.notMem_singleton.mpr hvv_ne_vu⟩

    have hTet0_eq : zhTetFinset (tC[0]'ht0_lt) =
        {vMap u, vMap v, vMap y_R, wC[0]'hm_pos} := by
      let prevFin : Fin (usOf u).length := ⟨prev, Nat.mod_lt _ hk_pos⟩
      have hps : (prevFin.val + 1) % (usOf u).length = idx.val := hPrevSucc idx.val idx.isLt
      obtain ⟨_, _, _, τ_R, hτ_R, _, hcyc_R, _⟩ :=
        hPrimalFan prevFin (Nat.lt_of_lt_of_eq prevFin.isLt hQ_len.symm)
          (Nat.lt_of_lt_of_eq (Nat.mod_lt _ hk_pos) hQ_len.symm)
      have hv_eq : (usOf u)[(prevFin.val + 1) % (usOf u).length]'(Nat.mod_lt _ hk_pos) = v := by
        dsimp [v]; congr 1
      rw [hv_eq] at hcyc_R
      change (u, y_R, v) ∈ _ at hcyc_R
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hcyc_R
      rcases hcyc_R with ⟨hu_eq, hy_eq, hv_eq'⟩ | ⟨hu_eq, hy_eq, hv_eq'⟩ | ⟨hu_eq, hy_eq, hv_eq'⟩
      · have h_arrow : (v, u) ∈ [(τ_R.1, τ_R.2.1), (τ_R.2.1, τ_R.2.2), (τ_R.2.2, τ_R.1)] := by
          rw [hu_eq, hv_eq']; simp
        rw [hTet0 τ_R hτ_R h_arrow ht0_lt hm_pos, ← hu_eq, ← hy_eq, ← hv_eq']
        ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · have h_arrow : (v, u) ∈ [(τ_R.1, τ_R.2.1), (τ_R.2.1, τ_R.2.2), (τ_R.2.2, τ_R.1)] := by
          rw [hu_eq, hv_eq']; simp
        rw [hTet0 τ_R hτ_R h_arrow ht0_lt hm_pos, ← hu_eq, ← hy_eq, ← hv_eq']
        ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · have h_arrow : (v, u) ∈ [(τ_R.1, τ_R.2.1), (τ_R.2.1, τ_R.2.2), (τ_R.2.2, τ_R.1)] := by
          rw [hu_eq, hv_eq']; simp
        rw [hTet0 τ_R hτ_R h_arrow ht0_lt hm_pos, ← hu_eq, ← hy_eq, ← hv_eq']
        ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

    have hTetLast_eq : zhTetFinset (tC[m_cnt]'htL_lt) =
        {vMap u, vMap v, vMap y_L, wC[m_cnt - 1]'(by omega)} := by
      obtain ⟨_, _, _, τ_L, hτ_L, _, hcyc_L, _⟩ :=
        hPrimalFan idx (Nat.lt_of_lt_of_eq idx.isLt hQ_len.symm)
          (Nat.lt_of_lt_of_eq (Nat.mod_lt _ hk_pos) hQ_len.symm)
      change (u, v, y_L) ∈ _ at hcyc_L
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hcyc_L
      have hidx_L : tC.length - 1 = m_cnt := by omega
      have hget_L : tC[m_cnt]'htL_lt = tC[tC.length - 1]'(by omega) := by congr 1; omega
      rw [hget_L]
      rcases hcyc_L with ⟨hu_eq, hv_eq', hy_eq⟩ | ⟨hu_eq, hv_eq', hy_eq⟩ | ⟨hu_eq, hv_eq', hy_eq⟩
      · have h_arrow : (u, v) ∈ [(τ_L.1, τ_L.2.1), (τ_L.2.1, τ_L.2.2), (τ_L.2.2, τ_L.1)] := by
          rw [hu_eq, hv_eq']; simp
        rw [hTetLast τ_L hτ_L h_arrow (by omega) (by omega), ← hu_eq, ← hv_eq', ← hy_eq]
      · have h_arrow : (u, v) ∈ [(τ_L.1, τ_L.2.1), (τ_L.2.1, τ_L.2.2), (τ_L.2.2, τ_L.1)] := by
          rw [hu_eq, hv_eq']; simp
        rw [hTetLast τ_L hτ_L h_arrow (by omega) (by omega), ← hu_eq, ← hv_eq', ← hy_eq]
        ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · have h_arrow : (u, v) ∈ [(τ_L.1, τ_L.2.1), (τ_L.2.1, τ_L.2.2), (τ_L.2.2, τ_L.1)] := by
          rw [hu_eq, hv_eq']; simp
        rw [hTetLast τ_L hτ_L h_arrow (by omega) (by omega), ← hu_eq, ← hv_eq', ← hy_eq]
        ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

    have hSubLeft : ∀ (p : ℕ) (hp : p < m_cnt),
        ({vMap u, vMap v, wC[p]'hp} : Finset (Fin K'.n)) ⊆
          zhTetFinset (tC[p]'(by omega)) := by
      intro p hp
      cases p with
      | zero =>
        rw [hTet0_eq]
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
      | succ p' =>
        rw [hTetMid p' hp (by omega)]
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto

    have hSubRight : ∀ (p : ℕ) (hp : p < m_cnt),
        ({vMap u, vMap v, wC[p]'hp} : Finset (Fin K'.n)) ⊆
          zhTetFinset (tC[p + 1]'(by omega)) := by
      intro p hp
      by_cases hp1 : p + 1 < m_cnt
      · rw [hTetMid p hp1 (by omega)]
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
      · have hp_eq : p + 1 = m_cnt := by omega
        have hp_sub : p = m_cnt - 1 := by omega
        have ht_eq : tC[p + 1]'(by omega) = tC[m_cnt]'htL_lt := by congr 1
        have hw_eq : wC[p]'hp = wC[m_cnt - 1]'(by omega) := by congr 1
        rw [ht_eq, hw_eq, hTetLast_eq]
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto

    
    have hnot_max_τs : ¬ (max τ s ≤ 0) :=
      not_le.mpr (lt_of_lt_of_le hτ_pos (le_max_left τ s))
    by_cases hsτ : s ≤ τ
    · 
      have heval : fc1cEvalWallHalf {vMap u, vMap v} {vMap u, vMap v, vMap y_end} rimHalf τ s =
          (1 - τ) • simpBarycenter K'.n {vMap u, vMap v} +
            τ • fc1cInterpChain (rimHalf.map (simpBarycenter K'.n)) (s / τ) := by
        unfold fc1cEvalWallHalf
        simp only [hnot_max_τs, hsτ, ↓reduceIte]
      have hrimHalf_len : rimHalf.length = m_cnt + 1 := by
        dsimp [rimHalf]
        split_ifs
        · rw [List.length_reverse, List.length_take, Nat.min_eq_left (by omega)]
        · rw [List.length_drop, hfull_len]; omega
      let pts := rimHalf.map (simpBarycenter K'.n)
      have hpts_len : pts.length = m_cnt + 1 := by simp [pts, hrimHalf_len]
      have hu_ch_mem : s / τ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hs_mem.1 hτ_pos.le, div_le_one_of_le₀ hsτ hτ_pos.le⟩
      obtain ⟨k_ch, hk_ch, α, hα_mem, hmul_ch, hinterp_eq⟩ :=
        (hInterpSeg pts (by omega)).2 (s / τ) hu_ch_mem
      have hk_lt_m : k_ch < m_cnt := by omega
      have hpts_get0 : pts[k_ch]'(by omega) =
          simpBarycenter K'.n (rimHalf[k_ch]'(by omega)) := by simp [pts]
      have hpts_get1 : pts[k_ch + 1]'(by omega) =
          simpBarycenter K'.n (rimHalf[k_ch + 1]'(by omega)) := by simp [pts]
      rw [hpts_get0, hpts_get1] at hinterp_eq
      have hm_rpos : (0 : ℝ) < (m_cnt : ℝ) := Nat.cast_pos.mpr hm_pos
      have hm_rne : (m_cnt : ℝ) ≠ 0 := ne_of_gt hm_rpos
      have hτ_ne : τ ≠ 0 := ne_of_gt hτ_pos
      have hmul_m : (m_cnt : ℝ) * (s / τ) = (k_ch : ℝ) + α := by
        have hlen_sub : pts.length - 1 = m_cnt := by omega
        simpa [hlen_sub] using hmul_ch

      have hUnifyRim : ∃ (j : ℕ) (hj0 : j < fullRim.length) (hj1 : j + 1 < fullRim.length)
          (β : ℝ),
          j < 2 * m_cnt ∧
          β ∈ Set.Icc (0 : ℝ) 1 ∧
          (if isRight then
            (j : ℝ) + β ≤ (m_cnt : ℝ) ∧
              s = τ * (((m_cnt : ℝ) - ((j : ℝ) + β)) / (m_cnt : ℝ))
           else
            (m_cnt : ℝ) ≤ (j : ℝ) + β ∧
              s = τ * ((((j : ℝ) + β) - (m_cnt : ℝ)) / (m_cnt : ℝ))) ∧
          (1 - α) • simpBarycenter K'.n (rimHalf[k_ch]'(by omega)) +
            α • simpBarycenter K'.n (rimHalf[k_ch + 1]'(by omega)) =
          (1 - β) • simpBarycenter K'.n (fullRim[j]'hj0) +
            β • simpBarycenter K'.n (fullRim[j + 1]'hj1) := by
        cases isRight
        · 
          let j := m_cnt + k_ch
          have hj_def : j = m_cnt + k_ch := rfl
          have hj_lt : j < 2 * m_cnt := by omega
          have hj0 : j < fullRim.length := by omega
          have hj1 : j + 1 < fullRim.length := by omega
          refine ⟨j, hj0, hj1, α, hj_lt, hα_mem, ?_, ?_⟩
          · have hjb : (j : ℝ) + α = (m_cnt : ℝ) + ((k_ch : ℝ) + α) := by
              dsimp [j]; push_cast; ring
            have hge : (m_cnt : ℝ) ≤ (j : ℝ) + α := by
              have : (0 : ℝ) ≤ (k_ch : ℝ) := Nat.cast_nonneg _
              linarith [hα_mem.1]
            have hs_eq : s = τ * ((((j : ℝ) + α) - (m_cnt : ℝ)) / (m_cnt : ℝ)) := by
              rw [hjb, add_sub_cancel_left, ← hmul_m]
              field_simp [hm_rne, hτ_ne]
            exact ⟨hge, hs_eq⟩
          · have hg0 : rimHalf[k_ch]'(by omega) = fullRim[j]'hj0 := by
              dsimp [rimHalf, j]; rw [List.getElem_drop]
            have hg1 : rimHalf[k_ch + 1]'(by omega) = fullRim[j + 1]'hj1 := by
              dsimp [rimHalf, j]; rw [List.getElem_drop]
              congr 1
            rw [hg0, hg1]
        · 
          let j := m_cnt - 1 - k_ch
          have hj_def : j = m_cnt - 1 - k_ch := rfl
          have hj_lt : j < 2 * m_cnt := by omega
          have hj0 : j < fullRim.length := by omega
          have hj1 : j + 1 < fullRim.length := by omega
          refine ⟨j, hj0, hj1, 1 - α, hj_lt, ⟨by linarith [hα_mem.2], by linarith [hα_mem.1]⟩,
            ?_, ?_⟩
          · have hj_nat : j + 1 + k_ch = m_cnt := by omega
            have hj_cast : (j : ℝ) + 1 + (k_ch : ℝ) = (m_cnt : ℝ) := by exact_mod_cast hj_nat
            have hjb : (j : ℝ) + (1 - α) = (m_cnt : ℝ) - ((k_ch : ℝ) + α) := by linarith
            have hle : (j : ℝ) + (1 - α) ≤ (m_cnt : ℝ) := by
              have : (0 : ℝ) ≤ (k_ch : ℝ) := Nat.cast_nonneg _
              linarith [hα_mem.1]
            have hs_eq : s = τ * (((m_cnt : ℝ) - ((j : ℝ) + (1 - α))) / (m_cnt : ℝ)) := by
              rw [hjb, sub_sub_cancel, ← hmul_m]
              field_simp [hm_rne, hτ_ne]
            exact ⟨hle, hs_eq⟩
          · have hlen_take : (fullRim.take (m_cnt + 1)).length = m_cnt + 1 :=
              List.length_take_of_le (by omega)
            have hg0 : rimHalf[k_ch]'(by omega) = fullRim[j + 1]'hj1 := by
              dsimp [rimHalf]
              rw [List.getElem_reverse, List.getElem_take]
              congr 1; rw [hlen_take]; omega
            have hg1 : rimHalf[k_ch + 1]'(by omega) = fullRim[j]'hj0 := by
              dsimp [rimHalf]
              rw [List.getElem_reverse, List.getElem_take]
              congr 1; rw [hlen_take]; omega
            rw [hg0, hg1, sub_sub_cancel, add_comm]

      obtain ⟨j, hj0, hj1, β, hj_lt2m, hβ_mem, hs_formula, hseg_eq⟩ := hUnifyRim
      have hrτ : r * τ = t := mul_div_cancel₀ t hr_ne
      have hr1τ : r * (1 - τ) = r - t := by linarith
      have hz_seg : Ψ_cup x =
          (1 - r) • simpBarycenter K'.n {vMap u} +
          (r - t) • simpBarycenter K'.n {vMap u, vMap v} +
          t • ((1 - β) • simpBarycenter K'.n (fullRim[j]'hj0) +
                β • simpBarycenter K'.n (fullRim[j + 1]'hj1)) := by
        rw [hz_wall, heval, hinterp_eq, hseg_eq, smul_add, ← mul_smul, ← mul_smul, hrτ, hr1τ,
          ← add_assoc]

      
      let p := j / 2
      have hp_lt : p < m_cnt := by omega
      have hParity : ∃ (r₂ r₃ : ℕ) (hr₂ : r₂ < m_cnt) (hr₃ : r₃ < tC.length) (d₂ d₃ : ℝ),
          ({vMap u, vMap v, wC[r₂]'hr₂} : Finset (Fin K'.n)) ⊆ zhTetFinset (tC[r₃]'hr₃) ∧
          0 ≤ d₂ ∧ 0 ≤ d₃ ∧ d₂ + d₃ = t ∧
          t * ((j : ℝ) + β) = ((2 * r₂ + 1 : ℕ) : ℝ) * d₂ + ((2 * r₃ : ℕ) : ℝ) * d₃ ∧
          t • ((1 - β) • simpBarycenter K'.n (fullRim[j]'hj0) +
                β • simpBarycenter K'.n (fullRim[j + 1]'hj1)) =
            d₂ • simpBarycenter K'.n {vMap u, vMap v, wC[r₂]'hr₂} +
            d₃ • simpBarycenter K'.n (zhTetFinset (tC[r₃]'hr₃)) := by
        by_cases hmod : j % 2 = 0
        · have hj_eq : j = 2 * p := by omega
          have hj1_eq : j + 1 = 2 * p + 1 := by omega
          refine ⟨p, p, hp_lt, by omega, t * β, t * (1 - β), hSubLeft p hp_lt,
            mul_nonneg ht.le hβ_mem.1, mul_nonneg ht.le (by linarith [hβ_mem.2]), by ring,
            ?_, ?_⟩
          · rw [hj_eq]; push_cast; ring
          · have h0_eq : fullRim[j]'hj0 = zhTetFinset (tC[p]'(by omega)) := by
              have hidx : fullRim[j]'hj0 = fullRim[2 * p]'(by omega) := by congr 1
              rw [hidx, hRimEven p (by omega) (by omega)]
            have h1_eq : fullRim[j + 1]'hj1 = {vMap u, vMap v, wC[p]'hp_lt} := by
              have hidx : fullRim[j + 1]'hj1 = fullRim[2 * p + 1]'(by omega) := by congr 1
              rw [hidx, hRimOdd p hp_lt (by omega)]
            rw [h0_eq, h1_eq, smul_add, mul_smul, mul_smul, add_comm]
        · have hj_eq : j = 2 * p + 1 := by omega
          have hj1_eq : j + 1 = 2 * (p + 1) := by omega
          refine ⟨p, p + 1, hp_lt, by omega, t * (1 - β), t * β, hSubRight p hp_lt,
            mul_nonneg ht.le (by linarith [hβ_mem.2]), mul_nonneg ht.le hβ_mem.1, by ring,
            ?_, ?_⟩
          · rw [hj_eq]; push_cast; ring
          · have h0_eq : fullRim[j]'hj0 = {vMap u, vMap v, wC[p]'hp_lt} := by
              have hidx : fullRim[j]'hj0 = fullRim[2 * p + 1]'(by omega) := by congr 1
              rw [hidx, hRimOdd p hp_lt (by omega)]
            have h1_eq : fullRim[j + 1]'hj1 = zhTetFinset (tC[p + 1]'(by omega)) := by
              have hidx : fullRim[j + 1]'hj1 = fullRim[2 * (p + 1)]'(by omega) := by congr 1
              rw [hidx, hRimEven (p + 1) (by omega) (by omega)]
            rw [h0_eq, h1_eq, smul_add, mul_smul, mul_smul]

      obtain ⟨r₂, r₃, hr₂, hr₃, d₂, d₃, hS23_sub, hd₂_nn, hd₃_nn, hd_sum, hpoly, hseg_bary⟩ :=
        hParity
      let w_a := wC[r₂]'hr₂
      let S₂ : Finset (Fin K'.n) := {vMap u, vMap v, w_a}
      let S₃ : Finset (Fin K'.n) := zhTetFinset (tC[r₃]'hr₃)
      have hz_final : Ψ_cup x =
          (1 - r) • simpBarycenter K'.n {vMap u} +
          (r - t) • simpBarycenter K'.n {vMap u, vMap v} +
          d₂ • simpBarycenter K'.n S₂ +
          d₃ • simpBarycenter K'.n S₃ := by
        rw [hz_seg, hseg_bary, ← add_assoc]

      have hw_a_notC : w_a ∉ C'₁ := (hwC_out w_a (List.getElem_mem _)).1
      have hw_a_ne_vu : w_a ≠ vMap u := fun h => hw_a_notC (h ▸ hvu_C)
      have hw_a_ne_vv : w_a ≠ vMap v := fun h => hw_a_notC (h ▸ hvv_C)
      have hS1_card : ({vMap u, vMap v} : Finset (Fin K'.n)).card = 2 :=
        Finset.card_pair hvv_ne_vu.symm
      have hS2_card : S₂.card = 3 := by
        dsimp [S₂]
        rw [Finset.card_insert_of_notMem (by simp [hvv_ne_vu.symm, hw_a_ne_vu.symm]),
          Finset.card_pair hw_a_ne_vv.symm]
      have hS3_card : S₃.card = 4 :=
        hTetCard (tC[r₃]'hr₃) ((htC_iff _).mpr (List.getElem_mem _)).1
      let lam_w : ℝ := d₂ * (1 / 3) + d₃ * (1 / 4)
      have hlam_w_pos : 0 < lam_w := by dsimp [lam_w]; linarith
      have hw_a_in2 : w_a ∈ S₂ := by simp [S₂]
      have hw_a_in3 : w_a ∈ S₃ := hS23_sub hw_a_in2
      have hzw_a : Ψ_cup x w_a = lam_w := by
        rw [hz_final]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        unfold simpBarycenter
        simp only [Finset.mem_singleton, Finset.mem_insert, hw_a_ne_vu, hw_a_ne_vv, or_self,
          ↓reduceIte, mul_zero, add_zero, zero_add, hw_a_in2, hw_a_in3, hS2_card, hS3_card]
        norm_num [lam_w]
      have hExtLe : ∀ w ∈ S_ext, Ψ_cup x w ≤ lam_w := by
        intro w hw
        have hw_notC : w ∉ C'₁ := (Finset.mem_sdiff.mp hw).2
        have hw_ne_vu : w ≠ vMap u := fun h => hw_notC (h ▸ hvu_C)
        have hw_ne_vv : w ≠ vMap v := fun h => hw_notC (h ▸ hvv_C)
        have hb2 := (hBaryLe S₂ w).2
        have hb3 := (hBaryLe S₃ w).2
        rw [hS2_card] at hb2; rw [hS3_card] at hb3
        norm_num at hb2 hb3
        rw [hz_final]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hb0 : simpBarycenter K'.n {vMap u} w = 0 := by simp [simpBarycenter, hw_ne_vu]
        have hb1 : simpBarycenter K'.n {vMap u, vMap v} w = 0 := by
          simp [simpBarycenter, hw_ne_vu, hw_ne_vv]
        rw [hb0, hb1]
        dsimp [lam_w]
        nlinarith
      have hw_a_ext : w_a ∈ S_ext := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w_a, hw_a_notC⟩
      have hMext_eq : M_ext (Ψ_cup x) = lam_w :=
        le_antisymm (Finset.sup'_le hExtNe _ hExtLe)
          (hzw_a ▸ Finset.le_sup' (Ψ_cup x) hw_a_ext)
      have hvv_in2 : vMap v ∈ S₂ := by simp [S₂]
      have hvv_in3 : vMap v ∈ S₃ := hS23_sub hvv_in2
      have hz_vv : Ψ_cup x (vMap v) = (r - t) * (1 / 2) + lam_w := by
        rw [hz_final]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        unfold simpBarycenter
        simp only [Finset.mem_singleton, Finset.mem_insert, hvv_ne_vu, false_or,
          ↓reduceIte, mul_zero, zero_add, hvv_in2, hvv_in3, hS1_card, hS2_card, hS3_card]
        dsimp [lam_w]; norm_num; ring
      have hMext_lt_Mtor : M_ext (Ψ_cup x) < M_tor (Ψ_cup x) := by
        calc M_ext (Ψ_cup x) = lam_w := hMext_eq
          _ < (r - t) * (1 / 2) + lam_w := by linarith
          _ = Ψ_cup x (vMap v) := hz_vv.symm
          _ ≤ M_tor (Ψ_cup x) := Finset.le_sup' (Ψ_cup x) hvv_tor
      exact ⟨hMext_eq ▸ hlam_w_pos, hMext_lt_Mtor, idx, isRight, s, hs_mem, hq_cone,
        Or.inr ⟨hsτ, j, r₂, r₃, hr₂, hr₃, β, d₂, d₃, hβ_mem, hs_formula,
          hS23_sub, hd₂_nn, hd₃_nn, hd_sum, hpoly, hz_final⟩⟩
    · 
      have hτ_lt_s : τ < s := not_le.mp hsτ
      let S₃ : Finset (Fin K'.n) := rimHalf.getLastD {vMap u, vMap v, vMap y_end}
      have heval : fc1cEvalWallHalf {vMap u, vMap v} {vMap u, vMap v, vMap y_end} rimHalf τ s =
          (1 - s) • simpBarycenter K'.n {vMap u, vMap v} +
          (s - τ) • simpBarycenter K'.n {vMap u, vMap v, vMap y_end} +
          τ • simpBarycenter K'.n S₃ := by
        unfold fc1cEvalWallHalf
        simp only [hnot_max_τs, hsτ, ↓reduceIte]
        rfl
      have hrτ : r * τ = t := mul_div_cancel₀ t hr_ne
      have hrsτ : r * (s - τ) = r * s - t := by linarith
      have hz_final : Ψ_cup x =
          (1 - r) • simpBarycenter K'.n {vMap u} +
          (r * (1 - s)) • simpBarycenter K'.n {vMap u, vMap v} +
          (r * s - t) • simpBarycenter K'.n {vMap u, vMap v, vMap y_end} +
          t • simpBarycenter K'.n S₃ := by
        rw [hz_wall, heval, smul_add, smul_add, ← mul_smul, ← mul_smul, ← mul_smul, hrτ, hrsτ,
          ← add_assoc, ← add_assoc]

      have hS3_char : ∃ w_end ∈ S_ext,
          S₃ = {vMap u, vMap v, vMap y_end, w_end} ∧ S₃.card = 4 := by
        cases isRight
        · 
          have hlen_drop : (fullRim.drop m_cnt).length = m_cnt + 1 := by
            rw [List.length_drop, hfull_len]; omega
          have hlast : S₃ = fullRim[2 * m_cnt]'(by omega) := by
            dsimp [S₃, rimHalf]
            rw [hGetLastD _ _ (by rw [hlen_drop]; omega), List.getElem_drop]
            congr 1; omega
          rw [hRimEven m_cnt htL_lt (by omega)] at hlast
          let w_end := wC[m_cnt - 1]'(by omega)
          have hw_notC : w_end ∉ C'₁ := (hwC_out w_end (List.getElem_mem _)).1
          refine ⟨w_end, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w_end, hw_notC⟩, ?_, ?_⟩
          · rw [hlast, hTetLast_eq]; rfl
          · rw [hlast]
            exact hTetCard (tC[m_cnt]'htL_lt) ((htC_iff _).mpr (List.getElem_mem _)).1
        · 
          have hlen_take : (fullRim.take (m_cnt + 1)).length = m_cnt + 1 :=
            List.length_take_of_le (by omega)
          have hlen_rev : ((fullRim.take (m_cnt + 1)).reverse).length = m_cnt + 1 := by
            rw [List.length_reverse, hlen_take]
          have hlast : S₃ = fullRim[0]'(by omega) := by
            dsimp [S₃, rimHalf]
            rw [hGetLastD _ _ (by rw [hlen_rev]; omega), List.getElem_reverse, List.getElem_take]
            congr 1; rw [hlen_rev, hlen_take]; omega
          have h0_eq : fullRim[0]'(by omega) = zhTetFinset (tC[0]'ht0_lt) :=
            hRimEven 0 ht0_lt (by omega)
          rw [h0_eq] at hlast
          let w_end := wC[0]'hm_pos
          have hw_notC : w_end ∉ C'₁ := (hwC_out w_end (List.getElem_mem _)).1
          refine ⟨w_end, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w_end, hw_notC⟩, ?_, ?_⟩
          · rw [hlast, hTet0_eq]; rfl
          · rw [hlast]
            exact hTetCard (tC[0]'ht0_lt) ((htC_iff _).mpr (List.getElem_mem _)).1

      obtain ⟨w_end, hw_end_ext, hS3_eq, hS3_card⟩ := hS3_char
      have hy_C : vMap y_end ∈ C'₁ := Finset.mem_image_of_mem vMap (Finset.mem_univ y_end)
      have hy_mem_us : y_end ∈ usOf u := by
        dsimp [y_end]; split_ifs <;> exact List.getElem_mem _
      have hy_ne_vu : vMap y_end ≠ vMap u := hNotEqU y_end hy_mem_us
      have hy_ne_vv : vMap y_end ≠ vMap v := by
        intro h
        have hy_eq : y_end = v := hvMap_inj h
        cases isRight
        · dsimp [y_end, y_L, v] at hy_eq
          exact hNeSelfNext idx ((List.Nodup.getElem_inj_iff hus_nd).mp hy_eq.symm)
        · dsimp [y_end, y_R, v] at hy_eq
          exact hNeSelfPrev idx ((List.Nodup.getElem_inj_iff hus_nd).mp hy_eq.symm)
      have hS1_card : ({vMap u, vMap v} : Finset (Fin K'.n)).card = 2 :=
        Finset.card_pair hvv_ne_vu.symm
      have hS2_card : ({vMap u, vMap v, vMap y_end} : Finset (Fin K'.n)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hvv_ne_vu.symm, hy_ne_vu.symm]),
          Finset.card_pair hy_ne_vv.symm]
      have hw_end_notC : w_end ∉ C'₁ := (Finset.mem_sdiff.mp hw_end_ext).2
      have hw_ne_vu : w_end ≠ vMap u := fun h => hw_end_notC (h ▸ hvu_C)
      have hw_ne_vv : w_end ≠ vMap v := fun h => hw_end_notC (h ▸ hvv_C)
      have hw_ne_vy : w_end ≠ vMap y_end := fun h => hw_end_notC (h ▸ hy_C)
      have hw_in3 : w_end ∈ S₃ := by rw [hS3_eq]; simp
      have hzw_end : Ψ_cup x w_end = t * (1 / 4) := by
        rw [hz_final]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        unfold simpBarycenter
        simp only [Finset.mem_singleton, Finset.mem_insert, hw_ne_vu, hw_ne_vv, hw_ne_vy,
          or_self, ↓reduceIte, mul_zero, add_zero, zero_add, hw_in3, hS3_card]
        norm_num
      have hExtLe : ∀ w ∈ S_ext, Ψ_cup x w ≤ t * (1 / 4) := by
        intro w hw
        have hw_notC : w ∉ C'₁ := (Finset.mem_sdiff.mp hw).2
        have hne0 : w ≠ vMap u := fun h => hw_notC (h ▸ hvu_C)
        have hne1 : w ≠ vMap v := fun h => hw_notC (h ▸ hvv_C)
        have hne2 : w ≠ vMap y_end := fun h => hw_notC (h ▸ hy_C)
        have hb3 := (hBaryLe S₃ w).2
        rw [hS3_card] at hb3
        norm_num at hb3
        rw [hz_final]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hb0 : simpBarycenter K'.n {vMap u} w = 0 := by simp [simpBarycenter, hne0]
        have hb1 : simpBarycenter K'.n {vMap u, vMap v} w = 0 := by
          simp [simpBarycenter, hne0, hne1]
        have hb2 : simpBarycenter K'.n {vMap u, vMap v, vMap y_end} w = 0 := by
          simp [simpBarycenter, hne0, hne1, hne2]
        rw [hb0, hb1, hb2]
        nlinarith
      have hMext_eq : M_ext (Ψ_cup x) = t * (1 / 4) :=
        le_antisymm (Finset.sup'_le hExtNe _ hExtLe)
          (hzw_end ▸ Finset.le_sup' (Ψ_cup x) hw_end_ext)
      have hvv_in3 : vMap v ∈ S₃ := by rw [hS3_eq]; simp
      have hz_vv : Ψ_cup x (vMap v) =
          (r * (1 - s)) * (1 / 2) + (r * s - t) * (1 / 3) + t * (1 / 4) := by
        rw [hz_final]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        unfold simpBarycenter
        simp only [Finset.mem_singleton, Finset.mem_insert, hvv_ne_vu, false_or, true_or,
          ↓reduceIte, mul_zero, zero_add, hvv_in3, hS1_card, hS2_card, hS3_card]
        norm_num
      have hrs_gt_t : 0 < r * s - t := by
        have : r * τ < r * s := mul_lt_mul_of_pos_left hτ_lt_s hr_pos
        linarith [hrτ]
      have hr1s_nn : 0 ≤ r * (1 - s) := mul_nonneg hr_pos.le (by linarith [hs_mem.2])
      have hMext_lt_Mtor : M_ext (Ψ_cup x) < M_tor (Ψ_cup x) := by
        calc M_ext (Ψ_cup x) = t * (1 / 4) := hMext_eq
          _ < (r * (1 - s)) * (1 / 2) + (r * s - t) * (1 / 3) + t * (1 / 4) := by linarith
          _ = Ψ_cup x (vMap v) := hz_vv.symm
          _ ≤ M_tor (Ψ_cup x) := Finset.le_sup' (Ψ_cup x) hvv_tor
      have hS2_sub_S3 : ({vMap u, vMap v, vMap y_end} : Finset (Fin K'.n)) ⊆ S₃ := by
        rw [hS3_eq]
        intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢; tauto
      exact ⟨by rw [hMext_eq]; linarith, hMext_lt_Mtor, idx, isRight, s, hs_mem, hq_cone,
        Or.inl ⟨hτ_lt_s, S₃, hS2_sub_S3, hS3_card, hz_final⟩⟩

  
  intro x₁ hx₁ x₂ hx₂ hEq
  let t₁ := x₁ 0
  let t₂ := x₂ 0
  let q₁ := (x₁ 1, x₁ 2)
  let q₂ := (x₂ 1, x₂ 2)
  let r₁ := fc1cDualGauge (pFund u) Q_u q₁
  let r₂ := fc1cDualGauge (pFund u) Q_u q₂
  have hMkEq : ∀ {a₁ a₂ : R3}, a₁ 0 = a₂ 0 → (a₁ 1, a₁ 2) = (a₂ 1, a₂ 2) → a₁ = a₂ := by
    intro a₁ a₂ h0 hyz
    calc a₁ = fc1cMkSlabPt (a₁ 0) (a₁ 1, a₁ 2) := (hSlabCoords 0 (0, 0) a₁).2.2.symm
      _ = fc1cMkSlabPt (a₂ 0) (a₂ 1, a₂ 2) := by rw [h0, hyz]
      _ = a₂ := (hSlabCoords 0 (0, 0) a₂).2.2

  rcases eq_or_lt_of_le hx₁.1.1 with ht₁0 | ht₁_pos
  · 
    have h1 := hCoreProp x₁ hx₁ ht₁0.symm
    rcases eq_or_lt_of_le hx₂.1.1 with ht₂0 | ht₂_pos
    · have h2 := hCoreProp x₂ hx₂ ht₂0.symm
      refine hMkEq (ht₁0.symm.trans ht₂0) ?_
      rw [h1.2, h2.2, hEq]
    · exfalso
      have hpos₂ : 0 < M_ext (Ψ_cup x₂) := by
        rcases le_or_gt r₂ t₂ with hr₂ | hr₂
        · exact (hLidProp x₂ hx₂ ht₂_pos hr₂).1
        · exact (hWallProp x₂ hx₂ ht₂_pos hr₂).1
      rw [← hEq, h1.1] at hpos₂
      exact lt_irrefl 0 hpos₂
  · rcases eq_or_lt_of_le hx₂.1.1 with ht₂0 | ht₂_pos
    · 
      exfalso
      have h2 := hCoreProp x₂ hx₂ ht₂0.symm
      have hpos₁ : 0 < M_ext (Ψ_cup x₁) := by
        rcases le_or_gt r₁ t₁ with hr₁ | hr₁
        · exact (hLidProp x₁ hx₁ ht₁_pos hr₁).1
        · exact (hWallProp x₁ hx₁ ht₁_pos hr₁).1
      rw [hEq, h2.1] at hpos₁
      exact lt_irrefl 0 hpos₁
    · 
      rcases le_or_gt r₁ t₁ with hr₁_le | hr₁_gt
      · 
        obtain ⟨_, hTorLe₁, ht₁_rec, hqlid₁_in, hz₁_lid⟩ := hLidProp x₁ hx₁ ht₁_pos hr₁_le
        rcases le_or_gt r₂ t₂ with hr₂_le | hr₂_gt
        · 
          obtain ⟨_, _, ht₂_rec, hqlid₂_in, hz₂_lid⟩ := hLidProp x₂ hx₂ ht₂_pos hr₂_le
          have ht_eq : t₁ = t₂ := by
            dsimp [t₁, t₂]
            rw [ht₁_rec, ht₂_rec, hEq]
          have hEq_lid : (1 - t₁) • simpBarycenter K'.n {vMap u} +
              t₁ • Ψ_lid (pFund u + t₁⁻¹ • (q₁ - pFund u)) =
              (1 - t₁) • simpBarycenter K'.n {vMap u} +
              t₁ • Ψ_lid (pFund u + t₂⁻¹ • (q₂ - pFund u)) := by
            calc _ = Ψ_cup x₁ := hz₁_lid.symm
              _ = Ψ_cup x₂ := hEq
              _ = _ := by rw [hz₂_lid]; dsimp [t₁, t₂, q₂] at ht_eq ⊢; rw [← ht_eq]
          have hPsi_eq : Ψ_lid (pFund u + t₁⁻¹ • (q₁ - pFund u)) =
              Ψ_lid (pFund u + t₂⁻¹ • (q₂ - pFund u)) :=
            smul_right_injective _ (ne_of_gt ht₁_pos) (add_left_cancel hEq_lid)
          have harg_eq := hPsiLidInj hqlid₁_in hqlid₂_in hPsi_eq
          dsimp [t₁, t₂, q₁, q₂] at harg_eq ht_eq ⊢
          rw [← ht_eq] at harg_eq
          have hsub_eq : q₁ - pFund u = q₂ - pFund u :=
            smul_right_injective _ (inv_ne_zero (ne_of_gt ht₁_pos)) (add_left_cancel harg_eq)
          have hq_eq : q₁ = q₂ := sub_left_inj.mp hsub_eq
          exact hMkEq ht_eq hq_eq
        · 
          exfalso
          have hlt₂ := (hWallProp x₂ hx₂ ht₂_pos hr₂_gt).2.1
          rw [← hEq] at hlt₂
          linarith
      · rcases le_or_gt r₂ t₂ with hr₂_le | hr₂_gt
        · 
          exfalso
          have hlt₁ := (hWallProp x₁ hx₁ ht₁_pos hr₁_gt).2.1
          have hle₂ := (hLidProp x₂ hx₂ ht₂_pos hr₂_le).2.1
          rw [hEq] at hlt₁
          linarith
        · 
          have hr₁_le1 : r₁ ≤ 1 := ((hStarIff q₁).mp hx₁.2).2
          have hr₂_le1 : r₂ ≤ 1 := ((hStarIff q₂).mp hx₂.2).2
          have hr₁_pos : 0 < r₁ := lt_trans ht₁_pos hr₁_gt
          have hr₂_pos : 0 < r₂ := lt_trans ht₂_pos hr₂_gt
          obtain ⟨_, _, idx₁, isRight₁, s₁, hs₁, hq₁_cone, hSub₁⟩ :=
            hWallProp x₁ hx₁ ht₁_pos hr₁_gt
          obtain ⟨_, _, idx₂, isRight₂, s₂, hs₂, hq₂_cone, hSub₂⟩ :=
            hWallProp x₂ hx₂ ht₂_pos hr₂_gt
          change q₁ = (1 - r₁) • pFund u + r₁ • _ at hq₁_cone
          change q₂ = (1 - r₂) • pFund u + r₂ • _ at hq₂_cone

          have hvu_C : vMap u ∈ C'₁ := Finset.mem_image_of_mem vMap (Finset.mem_univ u)
          have hEdgeCard : ∀ idx : Fin (usOf u).length,
              ({vMap u} : Finset (Fin K'.n)) ⊆ {vMap u, vMap ((usOf u)[idx.val]'idx.isLt)} ∧
              ({vMap u, vMap ((usOf u)[idx.val]'idx.isLt)} : Finset (Fin K'.n)).card = 2 := by
            intro idx
            have hne : vMap u ≠ vMap ((usOf u)[idx.val]'idx.isLt) :=
              (hNotEqU _ (List.getElem_mem _)).symm
            exact ⟨by intro a ha; simp at ha; subst ha; simp, Finset.card_pair hne⟩

          have hPairToIdx : ∀ i₁ i₂ : Fin (usOf u).length,
              ({vMap u, vMap ((usOf u)[i₁.val]'i₁.isLt)} : Finset (Fin K'.n)) =
                {vMap u, vMap ((usOf u)[i₂.val]'i₂.isLt)} →
              i₁ = i₂ := by
            intro i₁ i₂ hp
            have hmem : vMap ((usOf u)[i₁.val]'i₁.isLt) ∈
                ({vMap u, vMap ((usOf u)[i₂.val]'i₂.isLt)} : Finset (Fin K'.n)) := by
              rw [← hp]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with heq_u | heq_v
            · exact absurd heq_u (hNotEqU _ (List.getElem_mem _))
            · exact Fin.ext ((List.Nodup.getElem_inj_iff hus_nd).mp (hvMap_inj heq_v))

          have h2aCard : ∀ (idx : Fin (usOf u).length) (isRight : Bool),
              let prev := (idx.val + (usOf u).length - 1) % (usOf u).length
              let next := (idx.val + 1) % (usOf u).length
              let v := (usOf u)[idx.val]'idx.isLt
              let y_end := if isRight then (usOf u)[prev]'(Nat.mod_lt _ hk_pos)
                           else (usOf u)[next]'(Nat.mod_lt _ hk_pos)
              ({vMap u, vMap v} : Finset (Fin K'.n)) ⊆ {vMap u, vMap v, vMap y_end} ∧
              ({vMap u, vMap v, vMap y_end} : Finset (Fin K'.n)).card = 3 ∧
              ({vMap u, vMap v, vMap y_end} : Finset (Fin K'.n)) ⊆ C'₁ := by
            intro idx isRight prev next v y_end
            have hsub12 : ({vMap u, vMap v} : Finset (Fin K'.n)) ⊆
                {vMap u, vMap v, vMap y_end} := by
              intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢; tauto
            have hy_mem : y_end ∈ usOf u := by
              dsimp [y_end]; split_ifs <;> exact List.getElem_mem _
            have hvu_ne_vv : vMap u ≠ vMap v := (hNotEqU v (List.getElem_mem _)).symm
            have hvu_ne_vy : vMap u ≠ vMap y_end := (hNotEqU y_end hy_mem).symm
            have hvv_ne_vy : vMap v ≠ vMap y_end := by
              intro h
              have hy_eq : v = y_end := hvMap_inj h
              cases isRight
              · dsimp [y_end, next, v] at hy_eq
                exact hNeSelfNext idx ((List.Nodup.getElem_inj_iff hus_nd).mp hy_eq)
              · dsimp [y_end, prev, v] at hy_eq
                exact hNeSelfPrev idx ((List.Nodup.getElem_inj_iff hus_nd).mp hy_eq)
            have hcard : ({vMap u, vMap v, vMap y_end} : Finset (Fin K'.n)).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hvu_ne_vv, hvu_ne_vy]),
                Finset.card_pair hvv_ne_vy]
            have hsubC : ({vMap u, vMap v, vMap y_end} : Finset (Fin K'.n)) ⊆ C'₁ := by
              intro a ha
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha
              rcases ha with rfl | rfl | rfl <;>
                exact Finset.mem_image_of_mem vMap (Finset.mem_univ _)
            exact ⟨hsub12, hcard, hsubC⟩

          have h2bCard : ∀ (idx : Fin (usOf u).length) (r₂ r₃ : ℕ)
              (hr₂ : r₂ < (wChainOf ((usOf u)[idx.val]'idx.isLt)).length)
              (hr₃ : r₃ < (tChainOf ((usOf u)[idx.val]'idx.isLt)).length),
              let v := (usOf u)[idx.val]'idx.isLt
              let w_a := (wChainOf v)[r₂]'hr₂
              let S₂ : Finset (Fin K'.n) := {vMap u, vMap v, w_a}
              let S₃ : Finset (Fin K'.n) := zhTetFinset ((tChainOf v)[r₃]'hr₃)
              ({vMap u, vMap v} : Finset (Fin K'.n)) ⊆ S₂ ∧
              S₂.card = 3 ∧
              S₃.card = 4 ∧
              ¬ (S₂ ⊆ C'₁) := by
            intro idx r₂ r₃ hr₂ hr₃ v w_a S₂ S₃
            rcases hEdgeChains v (List.getElem_mem _) with
              ⟨_, _, _, _, _, hw_out, ht_iff, _, _, _⟩
            have hw_notC : w_a ∉ C'₁ := (hw_out w_a (List.getElem_mem _)).1
            have hvu_ne_vv : vMap u ≠ vMap v := (hNotEqU v (List.getElem_mem _)).symm
            have hvu_ne_wa : vMap u ≠ w_a := fun h => hw_notC (h ▸ hvu_C)
            have hvv_ne_wa : vMap v ≠ w_a :=
              fun h => hw_notC (h ▸ Finset.mem_image_of_mem vMap (Finset.mem_univ v))
            refine ⟨?_, ?_, ?_, ?_⟩
            · intro a ha; simp only [S₂, Finset.mem_insert, Finset.mem_singleton] at ha ⊢; tauto
            · dsimp [S₂]
              rw [Finset.card_insert_of_notMem (by simp [hvu_ne_vv, hvu_ne_wa]),
                Finset.card_pair hvv_ne_wa]
            · exact hTetCard _ ((ht_iff _).mpr (List.getElem_mem _)).1
            · intro hsub
              exact hw_notC (hsub (by simp [S₂]))

          rcases hSub₁ with ⟨hτ_lt_s₁, S₃_1, hS23_1, hS3c_1, hz₁⟩ |
            ⟨hs₁_le, j₁, r₂_1, r₃_1, hr₂_1, hr₃_1, β₁, d₂_1, d₃_1, hβ₁, hs₁_form,
             hS23_1, hd₂_1_nn, hd₃_1_nn, hd₁_sum, hpoly₁, hz₁⟩
          · rcases hSub₂ with ⟨hτ_lt_s₂, S₃_2, hS23_2, hS3c_2, hz₂⟩ |
              ⟨hs₂_le, j₂, r₂_2, r₃_2, hr₂_2, hr₃_2, β₂, d₂_2, d₃_2, hβ₂, hs₂_form,
               hS23_2, hd₂_2_nn, hd₃_2_nn, hd₂_sum, hpoly₂, hz₂⟩
            · 
              have hw₂_1_pos : 0 < r₁ * s₁ - t₁ := by
                have := (div_lt_iff₀ hr₁_pos).mp hτ_lt_s₁; linarith
              have hw₂_2_pos : 0 < r₂ * s₂ - t₂ := by
                have := (div_lt_iff₀ hr₂_pos).mp hτ_lt_s₂; linarith
              obtain ⟨he1_sub, he1_card⟩ := hEdgeCard idx₁
              obtain ⟨he2_sub, he2_card⟩ := hEdgeCard idx₂
              obtain ⟨hf1_sub, hf1_card, _⟩ := h2aCard idx₁ isRight₁
              obtain ⟨hf2_sub, hf2_card, _⟩ := h2aCard idx₂ isRight₂
              obtain ⟨⟨hw0_eq, hw1_eq, hw2_eq, ht_eq⟩, _, hS1_imp, hS2_imp, _⟩ :=
                hGraded4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                  he1_sub hf1_sub hS23_1 he2_sub hf2_sub hS23_2
                  (Finset.card_singleton _) he1_card hf1_card hS3c_1
                  (Finset.card_singleton _) he2_card hf2_card hS3c_2
                  (by linarith) (mul_nonneg hr₁_pos.le (by linarith [hs₁.2])) hw₂_1_pos.le ht₁_pos.le
                  (by linarith) (mul_nonneg hr₂_pos.le (by linarith [hs₂.2])) hw₂_2_pos.le ht₂_pos.le
                  (hz₁.symm.trans (hEq.trans hz₂))
              have hr_eq : r₁ = r₂ := by linarith
              have hs_eq : s₁ = s₂ := by
                rw [hr_eq] at hw1_eq
                have h1s_eq : 1 - s₁ = 1 - s₂ :=
                  mul_left_cancel₀ (ne_of_gt hr₂_pos) hw1_eq
                linarith
              have hS2_eq := hS2_imp hw₂_1_pos
              rcases lt_or_eq_of_le hs₁.2 with hs₁_lt1 | hs₁_eq1
              · 
                have hw1_pos : 0 < r₁ * (1 - s₁) := mul_pos hr₁_pos (by linarith)
                have hidx_eq : idx₁ = idx₂ := hPairToIdx idx₁ idx₂ (hS1_imp hw1_pos)
                subst hidx_eq
                have hisR_eq : isRight₁ = isRight₂ := by
                  let prev := (idx₁.val + (usOf u).length - 1) % (usOf u).length
                  let next := (idx₁.val + 1) % (usOf u).length
                  let v := (usOf u)[idx₁.val]'idx₁.isLt
                  let y₁ := if isRight₁ then (usOf u)[prev]'(Nat.mod_lt _ hk_pos)
                            else (usOf u)[next]'(Nat.mod_lt _ hk_pos)
                  let y₂ := if isRight₂ then (usOf u)[prev]'(Nat.mod_lt _ hk_pos)
                            else (usOf u)[next]'(Nat.mod_lt _ hk_pos)
                  have hy₁_in : vMap y₁ ∈ ({vMap u, vMap v, vMap y₂} : Finset (Fin K'.n)) := by
                    dsimp [y₁, y₂, v, prev, next]
                    rw [← hS2_eq]
                    simp
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hy₁_in
                  have hy₁_mem : y₁ ∈ usOf u := by dsimp [y₁]; split_ifs <;> exact List.getElem_mem _
                  have hy₁_ne_u : vMap y₁ ≠ vMap u := hNotEqU y₁ hy₁_mem
                  have hy₁_ne_v : vMap y₁ ≠ vMap v := by
                    intro h
                    have heq := hvMap_inj h
                    cases isRight₁
                    · dsimp [y₁, next, v] at heq
                      exact hNeSelfNext idx₁ ((List.Nodup.getElem_inj_iff hus_nd).mp heq.symm)
                    · dsimp [y₁, prev, v] at heq
                      exact hNeSelfPrev idx₁ ((List.Nodup.getElem_inj_iff hus_nd).mp heq.symm)
                  have hy_eq : y₁ = y₂ := by
                    rcases hy₁_in with h | h | h
                    · exact absurd h hy₁_ne_u
                    · exact absurd h hy₁_ne_v
                    · exact hvMap_inj h
                  cases isRight₁ <;> cases isRight₂
                  · rfl
                  · exfalso
                    dsimp [y₁, y₂, prev, next] at hy_eq
                    exact hPrevNeNext idx₁ ((List.Nodup.getElem_inj_iff hus_nd).mp hy_eq.symm)
                  · exfalso
                    dsimp [y₁, y₂, prev, next] at hy_eq
                    exact hPrevNeNext idx₁ ((List.Nodup.getElem_inj_iff hus_nd).mp hy_eq)
                  · rfl
                subst hisR_eq
                refine hMkEq ht_eq ?_
                change q₁ = q₂
                rw [hq₁_cone, hq₂_cone, hr_eq, hs_eq]
              · 
                have hs₂_eq1 : s₂ = 1 := hs_eq ▸ hs₁_eq1
                let aOf : Fin (usOf u).length → Bool → Fin (usOf u).length := fun idx isR =>
                  if isR then ⟨(idx.val + (usOf u).length - 1) % (usOf u).length, Nat.mod_lt _ hk_pos⟩
                  else idx
                have hCentroidUnif : ∀ (idx : Fin (usOf u).length) (isR : Bool),
                    let prev := (idx.val + (usOf u).length - 1) % (usOf u).length
                    let next := (idx.val + 1) % (usOf u).length
                    let v := (usOf u)[idx.val]'idx.isLt
                    let y_end := if isR then (usOf u)[prev]'(Nat.mod_lt _ hk_pos)
                                 else (usOf u)[next]'(Nat.mod_lt _ hk_pos)
                    let A := Q_u[prev]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ hk_pos) hQ_len.symm)
                    let B := Q_u[idx.val]'(Nat.lt_of_lt_of_eq idx.isLt hQ_len.symm)
                    let C := Q_u[next]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ hk_pos) hQ_len.symm)
                    let c_end := if isR then (1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B
                                 else (1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
                    let a := aOf idx isR
                    let a' : Fin (usOf u).length := ⟨(a.val + 1) % (usOf u).length, Nat.mod_lt _ hk_pos⟩
                    c_end = (1 / 3 : ℝ) • pFund u +
                      (1 / 3 : ℝ) • (Q_u[a.val]'(Nat.lt_of_lt_of_eq a.isLt hQ_len.symm)) +
                      (1 / 3 : ℝ) • (Q_u[a'.val]'(Nat.lt_of_lt_of_eq a'.isLt hQ_len.symm)) ∧
                    ({vMap u, vMap v, vMap y_end} : Finset (Fin K'.n)) =
                      {vMap u, vMap ((usOf u)[a.val]'a.isLt), vMap ((usOf u)[a'.val]'a'.isLt)} := by
                  intro idx isR prev next v y_end A B C c_end a a'
                  cases isR
                  · refine ⟨rfl, ?_⟩
                    dsimp [a, a', aOf, y_end, v, next]
                  · have ha'_val : a'.val = idx.val := hPrevSucc idx.val idx.isLt
                    have hQa' : Q_u[a'.val]'(Nat.lt_of_lt_of_eq a'.isLt hQ_len.symm) = B := by
                      dsimp [B]; congr 1
                    have hUa' : (usOf u)[a'.val]'a'.isLt = v := by
                      dsimp [v]; congr 1
                    refine ⟨?_, ?_⟩
                    · dsimp [c_end, a, aOf, A]; rw [hQa']
                    · dsimp [y_end, a, aOf, prev]; rw [hUa']
                      ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
                obtain ⟨hc₁_eq, hS2_a₁⟩ := hCentroidUnif idx₁ isRight₁
                obtain ⟨hc₂_eq, hS2_a₂⟩ := hCentroidUnif idx₂ isRight₂
                let a₁ := aOf idx₁ isRight₁
                let a'₁ : Fin (usOf u).length := ⟨(a₁.val + 1) % (usOf u).length, Nat.mod_lt _ hk_pos⟩
                let a₂ := aOf idx₂ isRight₂
                let a'₂ : Fin (usOf u).length := ⟨(a₂.val + 1) % (usOf u).length, Nat.mod_lt _ hk_pos⟩
                rw [hS2_a₁, hS2_a₂] at hS2_eq
                change ({vMap u, vMap ((usOf u)[a₁.val]'a₁.isLt),
                    vMap ((usOf u)[a'₁.val]'a'₁.isLt)} : Finset (Fin K'.n)) =
                  {vMap u, vMap ((usOf u)[a₂.val]'a₂.isLt),
                    vMap ((usOf u)[a'₂.val]'a'₂.isLt)} at hS2_eq
                have hMemPair : ∀ b : Fin (usOf u).length,
                    vMap ((usOf u)[b.val]'b.isLt) ∈
                      ({vMap u, vMap ((usOf u)[a₂.val]'a₂.isLt),
                        vMap ((usOf u)[a'₂.val]'a'₂.isLt)} : Finset (Fin K'.n)) →
                    b = a₂ ∨ b = a'₂ := by
                  intro b hmem
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
                  rcases hmem with hu_eq | h2 | h2'
                  · exact absurd hu_eq (hNotEqU _ (List.getElem_mem _))
                  · exact Or.inl (Fin.ext ((List.Nodup.getElem_inj_iff hus_nd).mp (hvMap_inj h2)))
                  · exact Or.inr (Fin.ext ((List.Nodup.getElem_inj_iff hus_nd).mp (hvMap_inj h2')))
                have ha₁_in : a₁ = a₂ ∨ a₁ = a'₂ :=
                  hMemPair a₁ (by rw [← hS2_eq]; simp)
                have ha'₁_in : a'₁ = a₂ ∨ a'₁ = a'₂ :=
                  hMemPair a'₁ (by rw [← hS2_eq]; simp)
                have ha_eq : a₁ = a₂ := by
                  rcases ha₁_in with h | h12'
                  · exact h
                  · exfalso
                    have hne1 : a'₁ ≠ a₁ := fun h => hNeSelfNext a₁ (congrArg Fin.val h).symm
                    rcases ha'₁_in with h1'2 | h1'2'
                    · exact hNotBothAdj a₁ a₂ ⟨congrArg Fin.val h1'2, (congrArg Fin.val h12').symm⟩
                    · exact hne1 (h1'2'.trans h12'.symm)
                refine hMkEq ht_eq ?_
                change q₁ = q₂
                rw [hq₁_cone, hq₂_cone, hs₁_eq1, hs₂_eq1, hr_eq]
                simp only [sub_self, zero_smul, zero_add, one_smul]
                rw [hc₁_eq, hc₂_eq]
                dsimp [a₁, a₂] at ha_eq
                rw [ha_eq]
            · 
              exfalso
              have hw₂_1_pos : 0 < r₁ * s₁ - t₁ := by
                have := (div_lt_iff₀ hr₁_pos).mp hτ_lt_s₁; linarith
              obtain ⟨he1_sub, he1_card⟩ := hEdgeCard idx₁
              obtain ⟨he2_sub, he2_card⟩ := hEdgeCard idx₂
              obtain ⟨hf1_sub, hf1_card, hf1_subC⟩ := h2aCard idx₁ isRight₁
              obtain ⟨hf2_sub, hf2_card, hS3c_2, hf2_notC⟩ := h2bCard idx₂ r₂_2 r₃_2 hr₂_2 hr₃_2
              obtain ⟨_, _, _, hS2_imp, _⟩ :=
                hGraded4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                  he1_sub hf1_sub hS23_1 he2_sub hf2_sub hS23_2
                  (Finset.card_singleton _) he1_card hf1_card hS3c_1
                  (Finset.card_singleton _) he2_card hf2_card hS3c_2
                  (by linarith) (mul_nonneg hr₁_pos.le (by linarith [hs₁.2])) hw₂_1_pos.le ht₁_pos.le
                  (by linarith) (by linarith) hd₂_2_nn hd₃_2_nn
                  (hz₁.symm.trans (hEq.trans hz₂))
              exact hf2_notC (hS2_imp hw₂_1_pos ▸ hf1_subC)
          · rcases hSub₂ with ⟨hτ_lt_s₂, S₃_2, hS23_2, hS3c_2, hz₂⟩ |
              ⟨hs₂_le, j₂, r₂_2, r₃_2, hr₂_2, hr₃_2, β₂, d₂_2, d₃_2, hβ₂, hs₂_form,
               hS23_2, hd₂_2_nn, hd₃_2_nn, hd₂_sum, hpoly₂, hz₂⟩
            · 
              exfalso
              have hw₂_2_pos : 0 < r₂ * s₂ - t₂ := by
                have := (div_lt_iff₀ hr₂_pos).mp hτ_lt_s₂; linarith
              obtain ⟨he1_sub, he1_card⟩ := hEdgeCard idx₁
              obtain ⟨he2_sub, he2_card⟩ := hEdgeCard idx₂
              obtain ⟨hf1_sub, hf1_card, hS3c_1, hf1_notC⟩ := h2bCard idx₁ r₂_1 r₃_1 hr₂_1 hr₃_1
              obtain ⟨hf2_sub, hf2_card, hf2_subC⟩ := h2aCard idx₂ isRight₂
              obtain ⟨_, _, _, hS2_imp, _⟩ :=
                hGraded4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                  he2_sub hf2_sub hS23_2 he1_sub hf1_sub hS23_1
                  (Finset.card_singleton _) he2_card hf2_card hS3c_2
                  (Finset.card_singleton _) he1_card hf1_card hS3c_1
                  (by linarith) (mul_nonneg hr₂_pos.le (by linarith [hs₂.2])) hw₂_2_pos.le ht₂_pos.le
                  (by linarith) (by linarith) hd₂_1_nn hd₃_1_nn
                  (hz₂.symm.trans (hEq.symm.trans hz₁))
              exact hf1_notC (hS2_imp hw₂_2_pos ▸ hf2_subC)
            · 
              obtain ⟨he1_sub, he1_card⟩ := hEdgeCard idx₁
              obtain ⟨he2_sub, he2_card⟩ := hEdgeCard idx₂
              obtain ⟨hf1_sub, hf1_card, hS3c_1, _⟩ := h2bCard idx₁ r₂_1 r₃_1 hr₂_1 hr₃_1
              obtain ⟨hf2_sub, hf2_card, hS3c_2, _⟩ := h2bCard idx₂ r₂_2 r₃_2 hr₂_2 hr₃_2
              obtain ⟨⟨hw0_eq, hw1_eq, hd₂_eq, hd₃_eq⟩, _, hS1_imp, hS2_imp, hS3_imp⟩ :=
                hGraded4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                  he1_sub hf1_sub hS23_1 he2_sub hf2_sub hS23_2
                  (Finset.card_singleton _) he1_card hf1_card hS3c_1
                  (Finset.card_singleton _) he2_card hf2_card hS3c_2
                  (by linarith) (by linarith) hd₂_1_nn hd₃_1_nn
                  (by linarith) (by linarith) hd₂_2_nn hd₃_2_nn
                  (hz₁.symm.trans (hEq.trans hz₂))
              have hr_eq : r₁ = r₂ := by linarith
              have ht_eq : t₁ = t₂ := by linarith
              have hw1_pos : 0 < r₁ - t₁ := by linarith
              have hidx_eq : idx₁ = idx₂ := hPairToIdx idx₁ idx₂ (hS1_imp hw1_pos)
              subst hidx_eq
              let v := (usOf u)[idx₁.val]'idx₁.isLt
              rcases hEdgeChains v (List.getElem_mem _) with
                ⟨_, _, _, htC_nd, hwC_nd, hwC_out, _, _, _, _⟩
              have hvv_C : vMap v ∈ C'₁ := Finset.mem_image_of_mem vMap (Finset.mem_univ v)
              have hTerm2Eq : ((2 * r₂_1 + 1 : ℕ) : ℝ) * d₂_1 =
                  ((2 * r₂_2 + 1 : ℕ) : ℝ) * d₂_2 := by
                rcases eq_or_lt_of_le hd₂_1_nn with hd0 | hd_pos
                · rw [← hd0, ← hd₂_eq, ← hd0, mul_zero, mul_zero]
                · have hS2_eq := hS2_imp hd_pos
                  have hw_in : (wChainOf v)[r₂_1]'hr₂_1 ∈
                      ({vMap u, vMap v, (wChainOf v)[r₂_2]'hr₂_2} : Finset (Fin K'.n)) := by
                    rw [← hS2_eq]; simp [v]
                  have hw_notC : (wChainOf v)[r₂_1]'hr₂_1 ∉ C'₁ :=
                    (hwC_out _ (List.getElem_mem _)).1
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
                  have hw_eq : (wChainOf v)[r₂_1]'hr₂_1 = (wChainOf v)[r₂_2]'hr₂_2 := by
                    rcases hw_in with h | h | h
                    · exfalso; exact hw_notC (h ▸ hvu_C)
                    · exfalso; exact hw_notC (h ▸ hvv_C)
                    · exact h
                  have hr2_eq : r₂_1 = r₂_2 :=
                    (List.Nodup.getElem_inj_iff hwC_nd).mp hw_eq
                  rw [hr2_eq, hd₂_eq]
              have hTerm3Eq : ((2 * r₃_1 : ℕ) : ℝ) * d₃_1 =
                  ((2 * r₃_2 : ℕ) : ℝ) * d₃_2 := by
                rcases eq_or_lt_of_le hd₃_1_nn with hd0 | hd_pos
                · rw [← hd0, ← hd₃_eq, ← hd0, mul_zero, mul_zero]
                · have hS3_eq := hS3_imp hd_pos
                  have hr₃_1v : r₃_1 < ((tChainOf v).map zhTetFinset).length := by
                    simpa [v] using hr₃_1
                  have hr₃_2v : r₃_2 < ((tChainOf v).map zhTetFinset).length := by
                    simpa [v] using hr₃_2
                  have hmap_eq : ((tChainOf v).map zhTetFinset)[r₃_1]'hr₃_1v =
                      ((tChainOf v).map zhTetFinset)[r₃_2]'hr₃_2v := by
                    simpa [v] using hS3_eq
                  have hr3_eq : r₃_1 = r₃_2 :=
                    (List.Nodup.getElem_inj_iff htC_nd).mp hmap_eq
                  rw [hr3_eq, hd₃_eq]
              have ht_uarc_eq : t₁ * ((j₁ : ℝ) + β₁) = t₁ * ((j₂ : ℝ) + β₂) := by
                calc t₁ * ((j₁ : ℝ) + β₁)
                    = ((2 * r₂_1 + 1 : ℕ) : ℝ) * d₂_1 + ((2 * r₃_1 : ℕ) : ℝ) * d₃_1 := hpoly₁
                  _ = ((2 * r₂_2 + 1 : ℕ) : ℝ) * d₂_2 + ((2 * r₃_2 : ℕ) : ℝ) * d₃_2 := by
                        rw [hTerm2Eq, hTerm3Eq]
                  _ = t₂ * ((j₂ : ℝ) + β₂) := hpoly₂.symm
                  _ = t₁ * ((j₂ : ℝ) + β₂) := by rw [ht_eq]
              have hu_arc_eq : (j₁ : ℝ) + β₁ = (j₂ : ℝ) + β₂ :=
                mul_left_cancel₀ (ne_of_gt ht₁_pos) ht_uarc_eq
              let m_cnt := (wChainOf v).length
              refine hMkEq ht_eq ?_
              change q₁ = q₂
              rw [hq₁_cone, hq₂_cone, hr_eq]
              congr 2
              rcases lt_trichotomy ((j₁ : ℝ) + β₁) (m_cnt : ℝ) with hlt_m | heq_m | hgt_m
              · 
                have hisR₁ : isRight₁ = true := by
                  cases isRight₁
                  · exfalso; dsimp only [Bool.false_eq_true, ↓reduceIte] at hs₁_form
                    change (m_cnt : ℝ) ≤ _ ∧ _ at hs₁_form; linarith [hs₁_form.1]
                  · rfl
                have hisR₂ : isRight₂ = true := by
                  cases isRight₂
                  · exfalso; dsimp only [Bool.false_eq_true, ↓reduceIte] at hs₂_form
                    change (m_cnt : ℝ) ≤ _ ∧ _ at hs₂_form; linarith [hs₂_form.1, hu_arc_eq]
                  · rfl
                subst hisR₁ hisR₂
                dsimp only [↓reduceIte] at hs₁_form hs₂_form ⊢
                have hs_eq : s₁ = s₂ := by
                  rw [hs₁_form.2, hs₂_form.2]
                  dsimp [t₁, t₂, r₁, r₂, m_cnt, v] at ht_eq hr_eq hu_arc_eq ⊢
                  rw [ht_eq, hr_eq, hu_arc_eq]
                rw [hs_eq]
              · 
                have hs₁_0 : s₁ = 0 := by
                  have hm1 : (j₁ : ℝ) + β₁ = ((wChainOf ((usOf u)[idx₁.val]'idx₁.isLt)).length : ℝ) :=
                    heq_m
                  cases isRight₁ <;> dsimp only [Bool.false_eq_true, ↓reduceIte] at hs₁_form <;>
                    rw [hs₁_form.2, hm1] <;> simp
                have hs₂_0 : s₂ = 0 := by
                  have hm2 : (j₂ : ℝ) + β₂ = ((wChainOf ((usOf u)[idx₁.val]'idx₁.isLt)).length : ℝ) :=
                    hu_arc_eq.symm.trans heq_m
                  cases isRight₂ <;> dsimp only [Bool.false_eq_true, ↓reduceIte] at hs₂_form <;>
                    rw [hs₂_form.2, hm2] <;> simp
                rw [hs₁_0, hs₂_0]
                simp
              · 
                have hisR₁ : isRight₁ = false := by
                  cases isRight₁
                  · rfl
                  · exfalso; dsimp only [↓reduceIte] at hs₁_form
                    change _ ≤ (m_cnt : ℝ) ∧ _ at hs₁_form; linarith [hs₁_form.1]
                have hisR₂ : isRight₂ = false := by
                  cases isRight₂
                  · rfl
                  · exfalso; dsimp only [↓reduceIte] at hs₂_form
                    change _ ≤ (m_cnt : ℝ) ∧ _ at hs₂_form; linarith [hs₂_form.1, hu_arc_eq]
                subst hisR₁ hisR₂
                dsimp only [Bool.false_eq_true, ↓reduceIte] at hs₁_form hs₂_form ⊢
                have hs_eq : s₁ = s₂ := by
                  rw [hs₁_form.2, hs₂_form.2]
                  dsimp [t₁, t₂, r₁, r₂, m_cnt, v] at ht_eq hr_eq hu_arc_eq ⊢
                  rw [ht_eq, hr_eq, hu_arc_eq]
                rw [hs_eq]


theorem fc1c_cup_bijection_and_tie_invariants {n_amb : ℕ} (K' : ZHCombMan3)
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
    let Cyl_u : Set R3 := {x : R3 | x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ (x 1, x 2) ∈ D_u}
    let Ψ_lid : ℝ × ℝ → (Fin K'.n → ℝ) := fun q => fc1cSdBaryIncl K' (Φ_star q)
    let Ψ_cup := fc1cwCupMap (vMap u) (pFund u) vMap (usOf u) Q_u tChainOf wChainOf Ψ_lid
    let cupTets := fc1cwCupTets (pFund u) Q_u mOf lidTris2D
    IsFC1TTwoSidedTorusInMan3 K' ι_K' σ'_side N₂ tris₂ vMap →
    IsFC1TPeriodicSqGeom tris₂ pFund sh₁ sh₂ →
    IsFC1CPeriodicDualStarSys tris₂ pFund sh₁ sh₂ usOf shOf →
    (∀ (F₁ F₂ : List (Finset (Fin K'.n))) (α β : Finset (Fin K'.n) → ℝ),
      (∀ s ∈ F₁, s.Nonempty ∧ 0 < α s) →
      (∀ s ∈ F₂, s.Nonempty ∧ 0 < β s) →
      (∀ a ∈ F₁, ∀ b ∈ F₁, a ⊆ b ∨ b ⊆ a) →
      (∀ a ∈ F₂, ∀ b ∈ F₂, a ⊆ b ∨ b ⊆ a) →
      (∑ s ∈ F₁.toFinset, α s • simpBarycenter K'.n s) =
        (∑ s ∈ F₂.toFinset, β s • simpBarycenter K'.n s) →
      F₁.toFinset = F₂.toFinset ∧ ∀ s ∈ F₁.toFinset, α s = β s) →
    (∀ v ∈ usOf u, IsFC1CEdgeLinkChain K' σ'_side N₂ tris₂ vMap u v b (tChainOf v) (wChainOf v)) →
    (∀ i : Fin (usOf u).length,
      ∀ hL : (tChainOf ((usOf u)[i.val]'i.isLt)).length - 1 <
             (tChainOf ((usOf u)[i.val]'i.isLt)).length,
      ∀ h0 : 0 < (tChainOf ((usOf u)[(i.val + 1) % (usOf u).length]'
        (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))).length,
      zhTetFinset ((tChainOf ((usOf u)[i.val]'i.isLt))[(tChainOf ((usOf u)[i.val]'i.isLt)).length - 1]'hL) =
        zhTetFinset ((tChainOf ((usOf u)[(i.val + 1) % (usOf u).length]'
          (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))[0]'h0)) →
    IsCombDisk2 (fc1cSdCard K') (fc1cLidTris K' σ'_side vMap u b) →
    IsBdryCycleWalk2 (fc1cSdCard K') (fc1cLidTris K' σ'_side vMap u b) cyc_lid →
    (cyc_lid.map (fun j => ((fc1cSdEquiv K').symm j).1)) =
      (List.finRange (usOf u).length).flatMap (fun i =>
        let v := (usOf u)[i.val]'i.isLt
        (fc1cEdgeRimSimps (vMap u) (vMap v) (tChainOf v) (wChainOf v)).dropLast) →
    fc1cSdBaryIncl K' '' surf2Carrier (fc1cSdCard K') (fc1cLidTris K' σ'_side vMap u b) =
      fc1cLocalLidSet K' σ'_side vMap u b →
    Set.InjOn (fc1cSdBaryIncl K')
      (surf2Carrier (fc1cSdCard K') (fc1cLidTris K' σ'_side vMap u b)) →
    D_u = {q : ℝ × ℝ | ∃ d ∈ lidTris2D, q ∈ triHull2D d} →
    (∃ hlenP : P_rim.length = cyc_lid.length,
      Set.InjOn Φ_star D_u ∧
      Φ_star '' D_u = surf2Carrier (fc1cSdCard K') (fc1cLidTris K' σ'_side vMap u b) ∧
      (∀ q ∈ D_u,
        Φ_star q ∈ surf2BdryCarrier (fc1cSdCard K') (fc1cLidTris K' σ'_side vMap u b) ↔
          fc1cDualGauge (pFund u) Q_u q = 1) ∧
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
    Cyl_u = {x : R3 | ∃ T ∈ cupTets, x ∈ polyCellSet (tetCell T)} →
    (∀ T ∈ cupTets,
      0 < tetDet T ∧
      ∀ x ∈ polyCellSet (tetCell T),
        Ψ_cup x = tetBary0 T x • Ψ_cup T.1 + tetBary1 T x • Ψ_cup T.2.1 +
                  tetBary2 T x • Ψ_cup T.2.2.1 + tetBary3 T x • Ψ_cup T.2.2.2) →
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
    Set.InjOn Ψ_cup Cyl_u ∧
    Ψ_cup '' Cyl_u = fc1cLocalHalfCupSet K' σ'_side vMap u b ∧
    Ψ_cup '' {x : R3 | x 0 = 1 ∧ (x 1, x 2) ∈ D_u} = fc1cLocalLidSet K' σ'_side vMap u b ∧
    (∀ x ∈ Cyl_u,
      let z := Ψ_cup x
      let C'₁ : Finset (Fin K'.n) := Finset.univ.image vMap
      let sgn : ℤ := if b then 1 else -1
      (∀ j : Fin K'.n, z j ≤ z (vMap u)) ∧
      (x 0 = 0 ↔ ∀ w : Fin K'.n, w ∉ C'₁ → z w = 0) ∧
      (0 < x 0 → (∃ w : Fin K'.n, w ∉ C'₁ ∧ 0 < z w) ∧
        (∀ w : Fin K'.n, w ∉ C'₁ → 0 < z w → σ'_side w = sgn)) ∧
      (∀ u' : Fin N₂, u' ≠ u → z (vMap u') = z (vMap u) →
        ∀ hlen : Q_u.length = (usOf u).length,
        ∃ i : Fin (usOf u).length,
          (usOf u)[i.val]'i.isLt = u' ∧
          (x 1, x 2) ∈ fc1cDualWallArc (pFund u) Q_u ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hlen.symm⟩)) :=
by
  intro Q_u mOf P_rim D_u Cyl_u Ψ_lid Ψ_cup cupTets
    hTwoSided _hPerGeom hStarSys hFlagUniq hEdgeChains hCornerTet
    _hDisk_lid _hCyc_lid hCyc_map hBary_img hBary_inj
    hLidCover hPhiPkg _hCupCover _hCupTetsBary hCupCore hCupWalls
  rcases hPhiPkg with ⟨hlenP, hPhiInj, hPhiImg, _hPhiBdry, hPhiTri, hPhiRim⟩
  let C'₁ : Finset (Fin K'.n) := Finset.univ.image vMap
  let sgn : ℤ := if b then 1 else -1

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

  have hStarIff : ∀ q : ℝ × ℝ,
      q ∈ D_u ↔ (0 ≤ fc1cDualGauge (pFund u) Q_u q ∧ fc1cDualGauge (pFund u) Q_u q ≤ 1) :=
    (hStarSys.2.1 u).2.2.2.2.2.2.2.2.2.2.2.1

  have hCupAtOne : ∀ q ∈ D_u, Ψ_cup (fc1cMkSlabPt 1 q) = Ψ_lid q := by
    intro q hq
    have hr_le : fc1cDualGauge (pFund u) Q_u q ≤ 1 := ((hStarIff q).mp hq).2
    have h0 : (fc1cMkSlabPt 1 q) 0 = 1 := (hSlabCoords 1 q 0).1
    have hyz : ((fc1cMkSlabPt 1 q) 1, (fc1cMkSlabPt 1 q) 2) = q := (hSlabCoords 1 q 0).2.1
    change fc1cwCupMap (vMap u) (pFund u) vMap (usOf u) Q_u tChainOf wChainOf Ψ_lid
      (fc1cMkSlabPt 1 q) = Ψ_lid q
    unfold fc1cwCupMap
    dsimp only
    rw [h0, hyz]
    have hnot0 : ¬ (max (1 : ℝ) (fc1cDualGauge (pFund u) Q_u q) ≤ 0) :=
      not_le.mpr (lt_of_lt_of_le zero_lt_one (le_max_left 1 _))
    simp only [hnot0, hr_le, ↓reduceIte]
    have harg : pFund u + (1 : ℝ)⁻¹ • (q - pFund u) = q := by ext <;> simp
    rw [harg]
    simp

  have hLidImg : Ψ_lid '' D_u = fc1cLocalLidSet K' σ'_side vMap u b := by
    change ((fc1cSdBaryIncl K') ∘ Φ_star) '' D_u = _
    rw [Set.image_comp, hPhiImg, hBary_img]

  have hCupImgLid :
      Ψ_cup '' {x : R3 | x 0 = 1 ∧ (x 1, x 2) ∈ D_u} = fc1cLocalLidSet K' σ'_side vMap u b := by
    rw [← hLidImg]
    ext z
    constructor
    · rintro ⟨x, ⟨hx0, hx_in⟩, rfl⟩
      refine ⟨(x 1, x 2), hx_in, ?_⟩
      have hx_eq : x = fc1cMkSlabPt 1 (x 1, x 2) := by
        calc x = fc1cMkSlabPt (x 0) (x 1, x 2) := (hSlabCoords 0 (0, 0) x).2.2.symm
          _ = fc1cMkSlabPt 1 (x 1, x 2) := by rw [hx0]
      calc Ψ_lid (x 1, x 2)
          = Ψ_cup (fc1cMkSlabPt 1 (x 1, x 2)) := (hCupAtOne (x 1, x 2) hx_in).symm
        _ = Ψ_cup x := by rw [← hx_eq]
    · rintro ⟨q, hq, rfl⟩
      refine ⟨fc1cMkSlabPt 1 q, ⟨(hSlabCoords 1 q 0).1, ?_⟩, hCupAtOne q hq⟩
      rw [(hSlabCoords 1 q 0).2.1]
      exact hq

  have hPsiLidInj : Set.InjOn Ψ_lid D_u := by
    intro q₁ hq₁ q₂ hq₂ hEq
    have hmem₁ : Φ_star q₁ ∈ surf2Carrier (fc1cSdCard K') (fc1cLidTris K' σ'_side vMap u b) := by
      rw [← hPhiImg]; exact Set.mem_image_of_mem Φ_star hq₁
    have hmem₂ : Φ_star q₂ ∈ surf2Carrier (fc1cSdCard K') (fc1cLidTris K' σ'_side vMap u b) := by
      rw [← hPhiImg]; exact Set.mem_image_of_mem Φ_star hq₂
    exact hPhiInj hq₁ hq₂ (hBary_inj hmem₁ hmem₂ hEq)

  have hThreeSum : ∀ {N : ℕ} (w : Fin N → ℝ) (j₁ j₂ j₃ : Fin N)
      (F : Fin N → (Fin K'.n → ℝ)),
      j₁ ≠ j₂ → j₂ ≠ j₃ → j₁ ≠ j₃ →
      w ∈ simplexCarrier N {j₁, j₂, j₃} →
      0 ≤ w j₁ ∧ 0 ≤ w j₂ ∧ 0 ≤ w j₃ ∧
      w j₁ + w j₂ + w j₃ = 1 ∧
      (∑ j : Fin N, w j • F j) = w j₁ • F j₁ + w j₂ • F j₂ + w j₃ • F j₃ := by
    intro N w j₁ j₂ j₃ F h12 h23 h13 hcarr
    rcases hcarr with ⟨hnn, hsum, hzero⟩
    have h1_not : j₁ ∉ ({j₂, j₃} : Finset (Fin N)) := by simp [h12, h13]
    have h2_not : j₂ ∉ ({j₃} : Finset (Fin N)) := by simp [h23]
    have hsum3 : (∑ j ∈ ({j₁, j₂, j₃} : Finset (Fin N)), w j) = w j₁ + w j₂ + w j₃ := by
      rw [Finset.sum_insert h1_not, Finset.sum_insert h2_not, Finset.sum_singleton, add_assoc]
    have hsum_eq : (∑ j ∈ ({j₁, j₂, j₃} : Finset (Fin N)), w j) = ∑ j : Fin N, w j := by
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro x _ hx
      exact hzero x hx
    have hvec3 : (∑ j ∈ ({j₁, j₂, j₃} : Finset (Fin N)), w j • F j) =
        w j₁ • F j₁ + w j₂ • F j₂ + w j₃ • F j₃ := by
      rw [Finset.sum_insert h1_not, Finset.sum_insert h2_not, Finset.sum_singleton, add_assoc]
    have hvec_eq : (∑ j ∈ ({j₁, j₂, j₃} : Finset (Fin N)), w j • F j) =
        ∑ j : Fin N, w j • F j := by
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro x _ hx
      rw [hzero x hx, zero_smul]
    exact ⟨hnn j₁, hnn j₂, hnn j₃, by rw [← hsum3, hsum_eq, hsum], by rw [← hvec_eq, hvec3]⟩

  have hLidFlags : ∀ q ∈ D_u,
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
          c₃ • simpBarycenter K'.n (zhTetFinset t_tet) := by
    intro q hq
    have hq' : q ∈ {p : ℝ × ℝ | ∃ d ∈ lidTris2D, p ∈ triHull2D d} := by rwa [← hLidCover]
    rcases hq' with ⟨d, hd_mem, hqd⟩
    obtain ⟨f, hf_mem, hf_sub⟩ := hPhiTri d hd_mem
    have hq_carr : Φ_star q ∈ simplexCarrier (fc1cSdCard K') f :=
      hf_sub (Set.mem_image_of_mem Φ_star hqd)
    have hSigZero := hTwoSided.2.2.2.2.2.2.2.2.1
    have hSigPM := hTwoSided.2.2.2.2.2.2.2.2.2.1
    have hNoMix := hTwoSided.2.2.2.2.2.2.2.2.2.2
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
    have hvu_ne_w0 : vMap u ≠ w₀ := fun h => hw₀_notC (h ▸ hvu_C)
    have hpair_sub : ({vMap u, w₀} : Finset (Fin K'.n)) ⊆ fl.1 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hpair_card : ({vMap u, w₀} : Finset (Fin K'.n)).card = 2 := Finset.card_pair hvu_ne_w0
    have hs1_eq : ({vMap u, w₀} : Finset (Fin K'.n)) = fl.1 :=
      (Finset.subset_iff_eq_of_card_le (by omega)).mp hpair_sub
    have hssub01 : ({vMap u} : Finset (Fin K'.n)) ⊂ {vMap u, w₀} := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro x hx; simp only [Finset.mem_singleton] at hx; subst hx; simp
      · intro heq
        have : w₀ ∈ ({vMap u} : Finset (Fin K'.n)) := by rw [heq]; simp
        exact hvu_ne_w0 (Finset.mem_singleton.mp this).symm
    let j₁ := fc1cSdEquiv K' ⟨fl.1, hs1⟩
    let j₂ := fc1cSdEquiv K' ⟨fl.2.1, hs2⟩
    let j₃ := fc1cSdEquiv K' ⟨fl.2.2, hs3⟩
    have hj12 : j₁ ≠ j₂ := by
      intro h
      exact hs12.ne (congrArg Subtype.val ((fc1cSdEquiv K').injective h))
    have hj23 : j₂ ≠ j₃ := by
      intro h
      exact hs23_sub.ne (congrArg Subtype.val ((fc1cSdEquiv K').injective h))
    have hj13 : j₁ ≠ j₃ := by
      intro h
      exact (hs12.trans hs23_sub).ne (congrArg Subtype.val ((fc1cSdEquiv K').injective h))
    have hf_eq' : f = {j₁, j₂, j₃} := hf_eq.symm
    rw [hf_eq'] at hq_carr
    obtain ⟨hc1, hc2, hc3, hcsum, hvec⟩ := hThreeSum (Φ_star q) j₁ j₂ j₃
      (fun j => simpBarycenter K'.n ((fc1cSdEquiv K').symm j).1) hj12 hj23 hj13 hq_carr
    have hsym1 : ((fc1cSdEquiv K').symm j₁).1 = {vMap u, w₀} := by
      dsimp [j₁]; rw [Equiv.symm_apply_apply]; exact hs1_eq.symm
    have hsym2 : ((fc1cSdEquiv K').symm j₂).1 = fl.2.1 := by
      dsimp [j₂]; rw [Equiv.symm_apply_apply]
    have hsym3 : ((fc1cSdEquiv K').symm j₃).1 = zhTetFinset t_tet := by
      dsimp [j₃]; rw [Equiv.symm_apply_apply]; exact hs3_eq
    have hSgnOut : ∀ w ∈ zhTetFinset t_tet \ C'₁, σ'_side w = sgn := by
      intro w hw
      rcases Finset.mem_sdiff.mp hw with ⟨hw_tet, hw_notC⟩
      have hvu_tet : vMap u ∈ zhTetFinset t_tet := by
        rw [← hs3_eq]; exact (hs12.trans hs23_sub).subset hvu_in
      have hw0_tet : w₀ ∈ zhTetFinset t_tet := by
        rw [← hs3_eq]; exact (hs12.trans hs23_sub).subset hw₀_in
      have hne_inter : (zhTetFinset t_tet ∩ C'₁).Nonempty :=
        ⟨vMap u, Finset.mem_inter.mpr ⟨hvu_tet, hvu_C⟩⟩
      rcases hSigPM t_tet ht_tet hne_inter w hw_tet hw_notC with hw_neg | hw_pos
      · cases b
        · exact hw_neg
        · exfalso
          exact hNoMix t_tet ht_tet hne_inter ⟨⟨w, hw_tet, hw_neg⟩, ⟨w₀, hw0_tet, hw₀_sgn⟩⟩
      · cases b
        · exfalso
          exact hNoMix t_tet ht_tet hne_inter ⟨⟨w₀, hw0_tet, hw₀_sgn⟩, ⟨w, hw_tet, hw_pos⟩⟩
        · exact hw_pos
    refine ⟨w₀, fl.2.1, t_tet, Φ_star q j₁, Φ_star q j₂, Φ_star q j₃,
      ht_tet, hw₀_notC, hSgnOut, hssub01, ?_, ?_, hc1, hc2, hc3, hcsum, ?_⟩
    · rwa [hs1_eq]
    · rwa [← hs3_eq]
    · change (∑ j : Fin (fc1cSdCard K'), Φ_star q j •
          simpBarycenter K'.n ((fc1cSdEquiv K').symm j).1) = _
      rw [hvec, hsym1, hsym2, hsym3]

  have hInterpSeg : ∀ pts : List (Fin K'.n → ℝ), 2 ≤ pts.length →
      (∀ (k : ℕ) (hk : k < pts.length - 1) (α : ℝ), α ∈ Set.Icc (0 : ℝ) 1 →
        fc1cInterpChain pts (((k : ℝ) + α) / ((pts.length - 1 : ℕ) : ℝ)) =
          (1 - α) • (pts[k]'(by omega)) + α • (pts[k + 1]'(by omega))) ∧
      (∀ u_ch ∈ Set.Icc (0 : ℝ) 1,
        ∃ (k : ℕ) (hk : k < pts.length - 1) (α : ℝ),
          α ∈ Set.Icc (0 : ℝ) 1 ∧
          ((pts.length - 1 : ℕ) : ℝ) * u_ch = (k : ℝ) + α ∧
          fc1cInterpChain pts u_ch =
            (1 - α) • (pts[k]'(by omega)) + α • (pts[k + 1]'(by omega))) := by
    intro pts hpts
    have hInterpAt : ∀ (u_val s : ℝ) (k : ℕ) (hk : k < pts.length - 1),
        max (0 : ℝ) (min ((pts.length - 1 : ℕ) : ℝ) (((pts.length - 1 : ℕ) : ℝ) * u_val)) = s →
        min (pts.length - 1 - 1) (Int.floor s).toNat = k →
        fc1cInterpChain pts u_val =
          (1 - (s - (k : ℝ))) • (pts[k]'(by omega)) + (s - (k : ℝ)) • (pts[k + 1]'(by omega)) := by
      intro u_val s k hk hs hk_eq
      have hn : ¬ (pts.length ≤ 1) := by omega
      unfold fc1cInterpChain
      simp only [hn, ↓reduceDIte]
      subst hs
      subst hk_eq
      rfl
    let n_seg : ℕ := pts.length - 1
    have hn_pos : 0 < n_seg := by omega
    have hn_rpos : (0 : ℝ) < (n_seg : ℝ) := Nat.cast_pos.mpr hn_pos
    have hn_ne : (n_seg : ℝ) ≠ 0 := ne_of_gt hn_rpos
    constructor
    · intro k hk α ⟨hα0, hα1⟩
      let u_val : ℝ := ((k : ℝ) + α) / (n_seg : ℝ)
      have hmul : (n_seg : ℝ) * u_val = (k : ℝ) + α := mul_div_cancel₀ _ hn_ne
      have hk_le_n : (k : ℝ) + 1 ≤ (n_seg : ℝ) := by exact_mod_cast (show k + 1 ≤ n_seg by omega)
      have hs_nn : 0 ≤ (k : ℝ) + α := by
        have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith
      have hs_le : (k : ℝ) + α ≤ (n_seg : ℝ) := by linarith
      have hs_eq : max (0 : ℝ) (min ((pts.length - 1 : ℕ) : ℝ) (((pts.length - 1 : ℕ) : ℝ) * u_val)) =
          (k : ℝ) + α := by
        change max (0 : ℝ) (min (n_seg : ℝ) ((n_seg : ℝ) * u_val)) = (k : ℝ) + α
        rw [hmul, min_eq_right hs_le, max_eq_right hs_nn]
      rcases lt_or_eq_of_le hα1 with hα_lt | rfl
      · have hfl : Int.floor ((k : ℝ) + α) = (k : ℤ) := by
          rw [Int.floor_eq_iff]
          exact ⟨by push_cast; linarith, by push_cast; linarith⟩
        have htoNat : (Int.floor ((k : ℝ) + α)).toNat = k := by
          rw [hfl]; exact Int.toNat_natCast k
        have hk_min : min (pts.length - 1 - 1) ((Int.floor ((k : ℝ) + α)).toNat) = k := by
          rw [htoNat]; omega
        rw [hInterpAt u_val ((k : ℝ) + α) k hk hs_eq hk_min]
        have hsub : (k : ℝ) + α - (k : ℝ) = α := by ring
        rw [hsub]
      · by_cases hk1 : k + 1 < n_seg
        · have hfl : Int.floor ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℤ) := by
            rw [Int.floor_eq_iff]
            exact ⟨by push_cast; linarith, by push_cast; linarith⟩
          have htoNat : (Int.floor ((k : ℝ) + 1)).toNat = k + 1 := by
            rw [hfl]; exact Int.toNat_natCast (k + 1)
          have hk_min : min (pts.length - 1 - 1) ((Int.floor ((k : ℝ) + 1)).toNat) = k + 1 := by
            rw [htoNat]; omega
          rw [hInterpAt u_val ((k : ℝ) + 1) (k + 1) (by omega) hs_eq hk_min]
          have hsub : (k : ℝ) + 1 - ((k + 1 : ℕ) : ℝ) = 0 := by push_cast; ring
          rw [hsub]
          simp
        · have hs_n : (k : ℝ) + 1 = (n_seg : ℝ) := by
            have : k + 1 = n_seg := by omega
            exact_mod_cast this
          have hfl : Int.floor ((n_seg : ℝ)) = (n_seg : ℤ) := by
            rw [Int.floor_eq_iff]
            exact ⟨by push_cast; linarith, by push_cast; linarith⟩
          have htoNat : (Int.floor ((n_seg : ℝ))).toNat = n_seg := by
            rw [hfl]; exact Int.toNat_natCast n_seg
          have hk_min : min (pts.length - 1 - 1) ((Int.floor ((k : ℝ) + 1)).toNat) = k := by
            rw [hs_n, htoNat]; omega
          rw [hInterpAt u_val ((k : ℝ) + 1) k hk hs_eq hk_min]
          have hsub : (k : ℝ) + 1 - (k : ℝ) = 1 := by ring
          rw [hsub]
    · intro u_ch ⟨hu0, hu1⟩
      have hs0 : 0 ≤ (n_seg : ℝ) * u_ch := mul_nonneg (le_of_lt hn_rpos) hu0
      have hs1 : (n_seg : ℝ) * u_ch ≤ (n_seg : ℝ) := by
        calc (n_seg : ℝ) * u_ch ≤ (n_seg : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hu1 (le_of_lt hn_rpos)
        _ = (n_seg : ℝ) := mul_one _
      let s : ℝ := (n_seg : ℝ) * u_ch
      have hs_eq : max (0 : ℝ) (min ((pts.length - 1 : ℕ) : ℝ) (((pts.length - 1 : ℕ) : ℝ) * u_ch)) = s := by
        change max (0 : ℝ) (min (n_seg : ℝ) ((n_seg : ℝ) * u_ch)) = s
        rw [min_eq_right hs1, max_eq_right hs0]
      let k' : ℕ := min (pts.length - 1 - 1) (Int.floor s).toNat
      let α' : ℝ := s - (k' : ℝ)
      have hk'_lt : k' < pts.length - 1 := by omega
      have hfl_nn : 0 ≤ Int.floor s := Int.floor_nonneg.mpr hs0
      have htoNat_cast : (((Int.floor s).toNat : ℕ) : ℝ) = (Int.floor s : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hfl_nn
      have hk'_le_fl : (k' : ℝ) ≤ (Int.floor s : ℝ) := by
        rw [← htoNat_cast]
        exact_mod_cast Nat.min_le_right (pts.length - 1 - 1) (Int.floor s).toNat
      have hα'0 : 0 ≤ α' := by
        dsimp only [α']
        linarith [Int.floor_le s]
      have hα'1 : α' ≤ 1 := by
        dsimp only [α']
        by_cases hle : (Int.floor s).toNat ≤ pts.length - 1 - 1
        · have hk'_eq : k' = (Int.floor s).toNat := Nat.min_eq_right hle
          rw [hk'_eq, htoNat_cast]
          linarith [Int.lt_floor_add_one s]
        · have hk'_eq : k' = pts.length - 1 - 1 := Nat.min_eq_left (by omega)
          have hk'_real : (k' : ℝ) + 1 = (n_seg : ℝ) := by
            have : k' + 1 = n_seg := by omega
            exact_mod_cast this
          linarith [hs1]
      refine ⟨k', hk'_lt, α', ⟨hα'0, hα'1⟩, ?_, ?_⟩
      · dsimp only [α', s, n_seg]; ring
      · exact hInterpAt u_ch s k' hk'_lt hs_eq rfl

  have hFullRimGet : ∀ (v_u v_v : Fin K'.n)
      (tC : List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n))
      (wC : List (Fin K'.n)), wC.length + 1 = tC.length →
      let R := fc1cEdgeRimSimps v_u v_v tC wC
      R.length = 2 * wC.length + 1 ∧
      (∀ r : ℕ, ∀ hr : r < tC.length, ∀ h2r : 2 * r < R.length,
        R[2 * r]'h2r = zhTetFinset (tC[r]'hr)) ∧
      (∀ r : ℕ, ∀ hr : r < wC.length, ∀ h2r1 : 2 * r + 1 < R.length,
        R[2 * r + 1]'h2r1 = ({v_u, v_v, wC[r]'hr} : Finset (Fin K'.n))) := by
    intro v_u v_v tC wC hlen R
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
        | succ i =>
          simp only [List.getElem?_cons_succ] at hL
          obtain ⟨hbd, heq⟩ := ih i hL
          simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatMap_cons]
          have hlen' : ((g x).length + ((xs.take i).map (fun y => (g y).length)).sum) + j <
              (g x ++ xs.flatMap g).length := by
            rw [List.length_append]; omega
          refine ⟨hlen', ?_⟩
          have hge : (g x).length ≤ ((g x).length + ((xs.take i).map (fun y => (g y).length)).sum) + j := by
            omega
          have hsub : (((g x).length + ((xs.take i).map (fun y => (g y).length)).sum) + j) - (g x).length =
              ((xs.take i).map (fun y => (g y).length)).sum + j := by omega
          rw [List.getElem?_eq_getElem hlen', List.getElem_append_right hge,
            ← List.getElem?_eq_getElem (by omega), hsub, heq]
    have hSumConst2 : ∀ {α : Type} (L : List α),
        (L.map (fun _ => 2)).sum = 2 * L.length := by
      intro α L
      induction L with
      | nil => simp
      | cons _ xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring
    have htC_ne : tC ≠ [] := List.ne_nil_of_length_pos (by omega)
    let g_r : Fin wC.length → List (Finset (Fin K'.n)) := fun r =>
      [zhTetFinset (tC.getD r.val (v_u, v_u, v_u, v_u)),
       ({v_u, v_v, wC[r.val]'r.isLt} : Finset (Fin K'.n))]
    let pre := (List.finRange wC.length).flatMap g_r
    have hpre_len : pre.length = 2 * wC.length := by
      dsimp only [pre, g_r]
      rw [List.length_flatMap]
      simp only [List.length_cons, List.length_nil]
      rw [hSumConst2, List.length_finRange]
    have hLast : tC.getLast? = some (tC[tC.length - 1]'(by omega)) := by
      rw [List.getLast?_eq_some_getLast htC_ne, List.getLast_eq_getElem htC_ne]
    let lastSimp := zhTetFinset (tC[tC.length - 1]'(by omega))
    have hR_eq : R = pre ++ [lastSimp] := by
      dsimp only [R, fc1cEdgeRimSimps, pre, g_r, lastSimp]
      rw [hLast]
    have hR_len : R.length = 2 * wC.length + 1 := by
      rw [hR_eq, List.length_append, hpre_len, List.length_singleton]
    refine ⟨hR_len, ?_, ?_⟩
    · intro r hr h2r
      by_cases hr_w : r < wC.length
      · have hFR : (List.finRange wC.length)[r]? = some ⟨r, hr_w⟩ := by
          rw [List.getElem?_eq_getElem (by simp [hr_w])]; simp
        have hOff : (((List.finRange wC.length).take r).map (fun x => (g_r x).length)).sum = 2 * r := by
          simp only [g_r, List.length_cons, List.length_nil]
          rw [hSumConst2, List.length_take, List.length_finRange, Nat.min_eq_left hr_w.le]
        have h0 := (hFlatMapGet? (List.finRange wC.length) g_r r ⟨r, hr_w⟩ 0 hFR (by simp [g_r])).2
        rw [hOff, Nat.add_zero] at h0
        have h2r_pre : 2 * r < pre.length := by omega
        have hpre_get : pre[2 * r]'h2r_pre = zhTetFinset (tC[r]'hr) := by
          rw [List.getElem?_eq_getElem h2r_pre] at h0
          dsimp only [g_r] at h0
          simp only [List.getElem?_cons_zero, Option.some.injEq, List.getD,
            List.getElem?_eq_getElem hr, Option.getD_some] at h0
          exact h0
        have hR_get : R[2 * r]'h2r = (pre ++ [lastSimp])[2 * r]'(by rw [← hR_eq]; exact h2r) := by
          congr 1
        rw [hR_get, List.getElem_append_left h2r_pre, hpre_get]
      · have hr_last : r = tC.length - 1 := by omega
        have hR_get : R[2 * r]'h2r = (pre ++ [lastSimp])[2 * r]'(by rw [← hR_eq]; exact h2r) := by
          congr 1
        rw [hR_get, List.getElem_append_right (by omega)]
        have hidx : 2 * r - pre.length = 0 := by omega
        simp only [hidx, List.getElem_cons_zero, lastSimp]
        congr 2
        exact hr_last.symm
    · intro r hr h2r1
      have hFR : (List.finRange wC.length)[r]? = some ⟨r, hr⟩ := by
        rw [List.getElem?_eq_getElem (by simp [hr])]; simp
      have hOff : (((List.finRange wC.length).take r).map (fun x => (g_r x).length)).sum = 2 * r := by
        simp only [g_r, List.length_cons, List.length_nil]
        rw [hSumConst2, List.length_take, List.length_finRange, Nat.min_eq_left hr.le]
      have h1 := (hFlatMapGet? (List.finRange wC.length) g_r r ⟨r, hr⟩ 1 hFR (by simp [g_r])).2
      rw [hOff] at h1
      have h2r1_pre : 2 * r + 1 < pre.length := by omega
      have hpre_get : pre[2 * r + 1]'h2r1_pre = ({v_u, v_v, wC[r]'hr} : Finset (Fin K'.n)) := by
        rw [List.getElem?_eq_getElem h2r1_pre] at h1
        dsimp only [g_r] at h1
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h1
        exact h1
      have hR_get : R[2 * r + 1]'h2r1 = (pre ++ [lastSimp])[2 * r + 1]'(by rw [← hR_eq]; exact h2r1) := by
        congr 1
      rw [hR_get, List.getElem_append_left h2r1_pre, hpre_get]

  have hCupImgHalf : Ψ_cup '' Cyl_u = fc1cLocalHalfCupSet K' σ'_side vMap u b :=
    fc1c_half_cup_surj_and_flag_trichotomy K' ι_K' σ'_side N₂ tris₂ vMap pFund sh₁ sh₂
      usOf shOf u b tChainOf wChainOf Ψ_lid
      hTwoSided hStarSys hEdgeChains hLidImg hLidFlags hInterpSeg hFullRimGet
      hCupCore hCupWalls

  have hLidTieArc :=
    fc1c_lid_tie_arc_of_rim_param K' ι_K' σ'_side N₂ tris₂ vMap pFund sh₁ sh₂
      usOf shOf u b tChainOf wChainOf cyc_lid lidTris2D Φ_star
      hTwoSided hStarSys hEdgeChains hCornerTet hCyc_map hLidCover
      ⟨hlenP, hPhiInj, hPhiTri, hPhiRim⟩ hFullRimGet

  have hConeBounds :=
    fc1c_cup_coord_bounds_and_cone_ties K' ι_K' σ'_side N₂ tris₂ vMap pFund sh₁ sh₂
      usOf shOf u b tChainOf wChainOf Ψ_lid
      hTwoSided hStarSys hEdgeChains hLidFlags hInterpSeg hFullRimGet
      hCupCore hCupWalls

  have hCupInj : Set.InjOn Ψ_cup Cyl_u :=
    fc1c_tor_ext_sep_and_cup_inj K' ι_K' σ'_side N₂ tris₂ vMap pFund sh₁ sh₂
      usOf shOf u b tChainOf wChainOf Ψ_lid
      hTwoSided hStarSys hFlagUniq hEdgeChains hPsiLidInj hLidFlags hInterpSeg hFullRimGet
      hCupCore hCupWalls

  refine ⟨hCupInj, hCupImgHalf, hCupImgLid, ?_⟩
  intro x hx
  obtain ⟨hDom, hZeroIff, hPosOut, hTieOr⟩ := hConeBounds x hx
  refine ⟨hDom, hZeroIff, hPosOut, ?_⟩
  intro u' hu' hz_eq hlen
  rcases hTieOr u' hu' hz_eq with ⟨_hx1, hLidEq⟩ | hArc
  · exact hLidTieArc (x 1, x 2) hx.2 u' hu' hLidEq hlen
  · exact hArc hlen


theorem fc1c_star_coned_lid_and_wall_cup_bijection : CombDisk2SquareParamProp →
    ∀ {n_amb : ℕ} (K' : ZHCombMan3)
      (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin n_amb → ℝ))
      (σ'_side : Fin K'.n → ℤ)
      (N₂ : ℕ) (tris₂ : List (CombTri N₂))
      (vMap : Fin N₂ → Fin K'.n)
      (pFund : Fin N₂ → ℝ × ℝ) (sh₁ sh₂ : CombTri N₂ → ℤ × ℤ)
      (usOf : Fin N₂ → List (Fin N₂))
      (shOf : (u : Fin N₂) → Fin (usOf u).length → ℤ × ℤ)
      (tChainOf : Fin N₂ → Fin N₂ → Bool → List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n))
      (wChainOf : Fin N₂ → Fin N₂ → Bool → List (Fin K'.n)),
      IsFC1TTwoSidedTorusInMan3 K' ι_K' σ'_side N₂ tris₂ vMap →
      IsFC1TPeriodicSqGeom tris₂ pFund sh₁ sh₂ →
      IsFC1CPeriodicDualStarSys tris₂ pFund sh₁ sh₂ usOf shOf →
      (∀ (F₁ F₂ : List (Finset (Fin K'.n))) (α β : Finset (Fin K'.n) → ℝ),
        (∀ s ∈ F₁, s.Nonempty ∧ 0 < α s) →
        (∀ s ∈ F₂, s.Nonempty ∧ 0 < β s) →
        (∀ a ∈ F₁, ∀ b ∈ F₁, a ⊆ b ∨ b ⊆ a) →
        (∀ a ∈ F₂, ∀ b ∈ F₂, a ⊆ b ∨ b ⊆ a) →
        (∑ s ∈ F₁.toFinset, α s • simpBarycenter K'.n s) =
          (∑ s ∈ F₂.toFinset, β s • simpBarycenter K'.n s) →
        F₁.toFinset = F₂.toFinset ∧ ∀ s ∈ F₁.toFinset, α s = β s) →
      (∀ u : Fin N₂, ∀ b : Bool,
        (∀ v ∈ usOf u, IsFC1CEdgeLinkChain K' σ'_side N₂ tris₂ vMap u v b (tChainOf u v b) (wChainOf u v b)) ∧
        ∃ cyc_lid : List (Fin (fc1cSdCard K')),
          IsCombDisk2 (fc1cSdCard K') (fc1cLidTris K' σ'_side vMap u b) ∧
          IsBdryCycleWalk2 (fc1cSdCard K') (fc1cLidTris K' σ'_side vMap u b) cyc_lid ∧
          (cyc_lid.map (fun j => ((fc1cSdEquiv K').symm j).1)) =
            (List.finRange (usOf u).length).flatMap (fun i =>
              let v := (usOf u)[i.val]'i.isLt
              (fc1cEdgeRimSimps (vMap u) (vMap v) (tChainOf u v b) (wChainOf u v b)).dropLast) ∧
          fc1cSdBaryIncl K' '' surf2Carrier (fc1cSdCard K') (fc1cLidTris K' σ'_side vMap u b) =
            fc1cLocalLidSet K' σ'_side vMap u b ∧
          Set.InjOn (fc1cSdBaryIncl K')
            (surf2Carrier (fc1cSdCard K') (fc1cLidTris K' σ'_side vMap u b))) →
      ∀ (u : Fin N₂) (b : Bool),
        let Q_u := List.ofFn (fun i : Fin (usOf u).length =>
          fc1tAddZ2 (pFund ((usOf u)[i.val]'i.isLt)) (shOf u i))
        ∃ (Ψ_cup : R3 → (Fin K'.n → ℝ)) (cupTets : List Tet3),
          IsFC1CCupWitness K' σ'_side N₂ tris₂ vMap pFund (usOf u) Q_u
            (fun v => tChainOf u v b) (fun v => wChainOf u v b) u b Ψ_cup cupTets :=
by
  intro hDiskParam n_amb K' ι_K' σ'_side N₂ tris₂ vMap pFund sh₁ sh₂ usOf shOf
    tChainOf wChainOf hTwoSided hPerGeom hStarSys hFlagUniq hChainsAndLid u b
  dsimp only
  let Q_u : List (ℝ × ℝ) := List.ofFn (fun i : Fin (usOf u).length =>
    fc1tAddZ2 (pFund ((usOf u)[i.val]'i.isLt)) (shOf u i))
  have hLiftInj := hStarSys.1
  have hFanU := hStarSys.2.1 u
  rcases hFanU with ⟨hus3, hus_nd, hu_not_mem, _hQ_len_dup, _hLinkPerm,
    hPrimalFan, _hSymShift, hSecDet, hSecDisj, _hGaugeCont, hSecGauge, _hStarIff, _hRimIff⟩
  rcases hChainsAndLid u b with ⟨hEdgeChains_u, cyc_lid, hDisk_lid, hCyc_lid,
    hCyc_map, hBary_img, hBary_inj⟩
  have hTwoSided_copy := hTwoSided
  rcases hTwoSided_copy with ⟨hCombMan, _hInjIota, hvMap_inj, _hNotSubC, _hEdgeFull,
    _hFaceFull, hTriSides, _hIntStar, _hSigZero, _hSigPM, _hNoMix⟩
  have hQ_len : Q_u.length = (usOf u).length := List.length_ofFn
  have hk_pos : 0 < (usOf u).length := by omega
  have hQ3 : 3 ≤ Q_u.length := by omega
  have hQ_pos : 0 < Q_u.length := by omega

  
  have hOfGetElem? : ∀ {α : Type} {xs : List α} {i : ℕ} {v : α} (hi : i < xs.length),
      xs[i]? = some v → xs[i]'hi = v := by
    intro α xs i v hi h
    rw [List.getElem?_eq_getElem hi] at h
    exact Option.some.inj h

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
        have hlen : j < (g x ++ xs.flatMap g).length := by rw [List.length_append]; omega
        refine ⟨hlen, ?_⟩
        rw [List.getElem?_eq_getElem hlen, List.getElem?_eq_getElem hj, List.getElem_append_left hj]
      | succ i =>
        simp only [List.getElem?_cons_succ] at hL
        obtain ⟨hbd, heq⟩ := ih i hL
        simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatMap_cons]
        have hlen : ((g x).length + ((xs.take i).map (fun y => (g y).length)).sum) + j <
            (g x ++ xs.flatMap g).length := by
          rw [List.length_append]; omega
        refine ⟨hlen, ?_⟩
        have hge : (g x).length ≤ ((g x).length + ((xs.take i).map (fun y => (g y).length)).sum) + j := by
          omega
        have hsub : (((g x).length + ((xs.take i).map (fun y => (g y).length)).sum) + j) - (g x).length =
            ((xs.take i).map (fun y => (g y).length)).sum + j := by omega
        rw [List.getElem?_eq_getElem hlen, List.getElem_append_right hge,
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
      | succ i =>
        simp only [List.getElem?_cons_succ] at hL
        simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
        rw [ih i hL, Nat.add_assoc]

  have hSumConst : ∀ {α : Type} (L : List α) (c : ℕ),
      (L.map (fun _ => c)).sum = c * L.length := by
    intro α L c
    induction L with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring

  
  have hv_ne : ∀ v ∈ usOf u, vMap v ≠ vMap u := by
    intro v hv heq
    exact hu_not_mem (hvMap_inj heq ▸ hv)
  have hv_inj : Set.InjOn vMap {v | v ∈ usOf u} := hvMap_inj.injOn
  have hAddZ2_zero : ∀ p : ℝ × ℝ, fc1tAddZ2 p (0, 0) = p := by
    intro p; ext <;> simp [fc1tAddZ2]
  have hQu_get : ∀ (i : ℕ) (hi : i < Q_u.length),
      Q_u[i]'hi = fc1tAddZ2 (pFund ((usOf u)[i]'(Nat.lt_of_lt_of_eq hi hQ_len)))
        (shOf u ⟨i, Nat.lt_of_lt_of_eq hi hQ_len⟩) := by
    intro i hi; simp [Q_u]
  have hQu_ne_p0 : ∀ (i : ℕ) (hi : i < Q_u.length), Q_u[i]'hi ≠ pFund u := by
    intro i hi heq
    rw [hQu_get i hi, ← hAddZ2_zero (pFund u)] at heq
    have hu_eq := (hLiftInj _ _ _ _ heq).1
    have hmem : (usOf u)[i]'(Nat.lt_of_lt_of_eq hi hQ_len) ∈ usOf u := List.getElem_mem _
    rw [hu_eq] at hmem
    exact hu_not_mem hmem
  have hQu_inj : ∀ (i j : ℕ) (hi : i < Q_u.length) (hj : j < Q_u.length),
      Q_u[i]'hi = Q_u[j]'hj → i = j := by
    intro i j hi hj heq
    rw [hQu_get i hi, hQu_get j hj] at heq
    have hij := (hLiftInj _ _ _ _ heq).1
    exact (List.Nodup.getElem_inj_iff hus_nd).mp hij

  
  have hBaryUniq2D : ∀ {A B C : ℝ × ℝ}, det2D (B - A) (C - A) ≠ 0 →
      ∀ {α₀ α₁ α₂ β₀ β₁ β₂ : ℝ}, α₀ + α₁ + α₂ = 1 → β₀ + β₁ + β₂ = 1 →
      α₀ • A + α₁ • B + α₂ • C = β₀ • A + β₁ • B + β₂ • C →
      α₀ = β₀ ∧ α₁ = β₁ ∧ α₂ = β₂ := by
    intro A B C hD α₀ α₁ α₂ β₀ β₁ β₂ hα hβ hEq
    have h1 := congrArg Prod.fst hEq
    have h2 := congrArg Prod.snd hEq
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
    dsimp [det2D] at hD
    have hc1 : (α₁ - β₁) * ((B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1)) = 0 := by
      linear_combination (C.2 - A.2) * h1 - (C.1 - A.1) * h2 -
        ((C.2 - A.2) * A.1 - (C.1 - A.1) * A.2) * hα +
        ((C.2 - A.2) * A.1 - (C.1 - A.1) * A.2) * hβ
    have hc2 : (α₂ - β₂) * ((B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1)) = 0 := by
      linear_combination -(B.2 - A.2) * h1 + (B.1 - A.1) * h2 +
        ((B.2 - A.2) * A.1 - (B.1 - A.1) * A.2) * hα -
        ((B.2 - A.2) * A.1 - (B.1 - A.1) * A.2) * hβ
    have hα₁ : α₁ = β₁ := sub_eq_zero.mp ((mul_eq_zero.mp hc1).resolve_right hD)
    have hα₂ : α₂ = β₂ := sub_eq_zero.mp ((mul_eq_zero.mp hc2).resolve_right hD)
    exact ⟨by linarith, hα₁, hα₂⟩

  have hTriHullBary : ∀ (A B C q : ℝ × ℝ),
      q ∈ triHull2D (A, B, C) ↔
        ∃ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧
          q = α₀ • A + α₁ • B + α₂ • C := by
    intro A B C q
    constructor
    · intro hq
      let M : Set (ℝ × ℝ) := {p | ∃ α₀ α₁ α₂ : ℝ,
        0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧ p = α₀ • A + α₁ • B + α₂ • C}
      have hSub : ({A, B, C} : Set (ℝ × ℝ)) ⊆ M := by
        rintro p (rfl | rfl | rfl)
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      have hConv : Convex ℝ M := by
        rintro p₁ ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hαs, rfl⟩
               p₂ ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβs, rfl⟩ a c ha hc hac
        refine ⟨a * α₀ + c * β₀, a * α₁ + c * β₁, a * α₂ + c * β₂,
          by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_⟩
        ext <;> simp <;> ring
      exact convexHull_min hSub hConv hq
    · rintro ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hsum, rfl⟩
      have hA : A ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (by simp)
      have hB : B ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (by simp)
      have hC : C ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (by simp)
      by_cases h12 : α₁ + α₂ = 0
      · have h1 : α₁ = 0 := by linarith
        have h2 : α₂ = 0 := by linarith
        have h0 : α₀ = 1 := by linarith
        subst h0 h1 h2; simpa using hA
      · have h12_pos : 0 < α₁ + α₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12)
        let w : ℝ × ℝ := (α₁ / (α₁ + α₂)) • B + (α₂ / (α₁ + α₂)) • C
        have hw : w ∈ triHull2D (A, B, C) :=
          (convex_convexHull ℝ _) hB hC (div_nonneg hα₁ h12_pos.le)
            (div_nonneg hα₂ h12_pos.le) (by field_simp)
        have hcomb : α₀ • A + (α₁ + α₂) • w ∈ triHull2D (A, B, C) :=
          (convex_convexHull ℝ _) hA hw hα₀ h12_pos.le (by linarith)
        have heq : α₀ • A + α₁ • B + α₂ • C = α₀ • A + (α₁ + α₂) • w := by
          dsimp [w]; ext <;> simp <;> field_simp <;> ring
        rwa [heq]

  have hSegIff : ∀ (A B q : ℝ × ℝ),
      q ∈ segment ℝ A B ↔ ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ q = (1 - s) • A + s • B := by
    intro A B q
    constructor
    · rintro ⟨a, c, ha, hc, hac, rfl⟩
      refine ⟨c, hc, by linarith, ?_⟩
      have ha_eq : a = 1 - c := by linarith
      subst ha_eq; rfl
    · rintro ⟨s, hs0, hs1, rfl⟩
      exact ⟨1 - s, s, by linarith, hs0, by ring, rfl⟩

  
  have hNeSelfNext : ∀ i : Fin (usOf u).length, i.val ≠ (i.val + 1) % (usOf u).length := by
    intro i
    by_cases hi1 : i.val + 1 < (usOf u).length
    · rw [Nat.mod_eq_of_lt hi1]; omega
    · have hi_eq : i.val + 1 = (usOf u).length := by omega
      rw [hi_eq, Nat.mod_self]; omega

  have hNotBothAdj : ∀ i j : Fin (usOf u).length,
      ¬ ((i.val + 1) % (usOf u).length = j.val ∧ (j.val + 1) % (usOf u).length = i.val) := by
    intro i j ⟨h1, h2⟩
    by_cases hi1 : i.val + 1 < (usOf u).length
    · rw [Nat.mod_eq_of_lt hi1] at h1
      by_cases hj1 : j.val + 1 < (usOf u).length
      · rw [Nat.mod_eq_of_lt hj1] at h2; omega
      · have hj_eq : j.val + 1 = (usOf u).length := by omega
        rw [hj_eq, Nat.mod_self] at h2; omega
    · have hi_eq : i.val + 1 = (usOf u).length := by omega
      rw [hi_eq, Nat.mod_self] at h1
      have hj1 : j.val + 1 < (usOf u).length := by omega
      rw [Nat.mod_eq_of_lt hj1] at h2; omega

  have hPrimalInter : ∀ (i j : Fin (usOf u).length), i ≠ j →
      let hiQ : i.val < Q_u.length := Nat.lt_of_lt_of_eq i.isLt hQ_len.symm
      let hi1Q : (i.val + 1) % (usOf u).length < Q_u.length :=
        Nat.lt_of_lt_of_eq (Nat.mod_lt _ hk_pos) hQ_len.symm
      let hjQ : j.val < Q_u.length := Nat.lt_of_lt_of_eq j.isLt hQ_len.symm
      let hj1Q : (j.val + 1) % (usOf u).length < Q_u.length :=
        Nat.lt_of_lt_of_eq (Nat.mod_lt _ hk_pos) hQ_len.symm
      let T_i := (pFund u, Q_u[i.val]'hiQ, Q_u[(i.val + 1) % (usOf u).length]'hi1Q)
      let T_j := (pFund u, Q_u[j.val]'hjQ, Q_u[(j.val + 1) % (usOf u).length]'hj1Q)
      ∀ q ∈ triHull2D T_i ∩ triHull2D T_j,
        q = pFund u ∨
        ((i.val + 1) % (usOf u).length = j.val ∧ q ∈ segment ℝ (pFund u) (Q_u[j.val]'hjQ)) ∨
        ((j.val + 1) % (usOf u).length = i.val ∧ q ∈ segment ℝ (pFund u) (Q_u[i.val]'hiQ)) := by
    intro i j hij hiQ hi1Q hjQ hj1Q T_i T_j q hq
    obtain ⟨_, _, _, τ_i, hτ_i, μ_i, _, hverts_i⟩ := hPrimalFan i hiQ hi1Q
    obtain ⟨_, _, _, τ_j, hτ_j, μ_j, _, hverts_j⟩ := hPrimalFan j hjQ hj1Q
    have hHull_i : triHull2D T_i = triHull2D (fc1tLiftTri2D pFund sh₁ sh₂ τ_i μ_i) := by
      show convexHull ℝ (tri2Verts T_i) = convexHull ℝ (tri2Verts _)
      rw [hverts_i]; rfl
    have hHull_j : triHull2D T_j = triHull2D (fc1tLiftTri2D pFund sh₁ sh₂ τ_j μ_j) := by
      show convexHull ℝ (tri2Verts T_j) = convexHull ℝ (tri2Verts _)
      rw [hverts_j]; rfl
    have hInterEq := (hPerGeom.2.2.2.2.2.1 τ_i hτ_i μ_i τ_j hτ_j μ_j).2
    rw [hHull_i, hHull_j, hInterEq, hverts_i, hverts_j] at hq
    have hij_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
    by_cases hij_adj : (i.val + 1) % (usOf u).length = j.val
    · have hnot_ji : (j.val + 1) % (usOf u).length ≠ i.val :=
        fun h2 => hNotBothAdj i j ⟨hij_adj, h2⟩
      have hSetEq : ({pFund u, Q_u[i.val]'hiQ, Q_u[(i.val + 1) % (usOf u).length]'hi1Q} : Set (ℝ × ℝ)) ∩
          {pFund u, Q_u[j.val]'hjQ, Q_u[(j.val + 1) % (usOf u).length]'hj1Q} =
          {pFund u, Q_u[j.val]'hjQ} := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨rfl | rfl | hx, h2⟩
          · exact Or.inl rfl
          · rcases h2 with h2 | h2 | h2
            · exact absurd h2 (hQu_ne_p0 i.val hiQ)
            · exact absurd (hQu_inj i.val j.val hiQ hjQ h2) hij_val
            · exact absurd (hQu_inj i.val _ hiQ hj1Q h2).symm hnot_ji
          · right
            have hidx : Q_u[(i.val + 1) % (usOf u).length]'hi1Q = Q_u[j.val]'hjQ := by
              congr 1
            rwa [← hidx]
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, Or.inl rfl⟩
          · refine ⟨Or.inr (Or.inr ?_), Or.inr (Or.inl rfl)⟩
            congr 1; exact hij_adj.symm
      rw [hSetEq, convexHull_pair] at hq
      exact Or.inr (Or.inl ⟨hij_adj, hq⟩)
    · by_cases hji_adj : (j.val + 1) % (usOf u).length = i.val
      · have hSetEq : ({pFund u, Q_u[i.val]'hiQ, Q_u[(i.val + 1) % (usOf u).length]'hi1Q} : Set (ℝ × ℝ)) ∩
            {pFund u, Q_u[j.val]'hjQ, Q_u[(j.val + 1) % (usOf u).length]'hj1Q} =
            {pFund u, Q_u[i.val]'hiQ} := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | rfl | hx, h2⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
            · subst hx
              rcases h2 with h2 | h2 | h2
              · exact absurd h2 (hQu_ne_p0 _ hi1Q)
              · exact absurd (hQu_inj _ j.val hi1Q hjQ h2) hij_adj
              · have heq1 := hQu_inj _ _ hi1Q hj1Q h2
                rw [hji_adj] at heq1
                exact absurd heq1.symm (hNeSelfNext i)
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, Or.inl rfl⟩
            · refine ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr ?_)⟩
              congr 1; exact hji_adj.symm
        rw [hSetEq, convexHull_pair] at hq
        exact Or.inr (Or.inr ⟨hji_adj, hq⟩)
      · have hSetEq : ({pFund u, Q_u[i.val]'hiQ, Q_u[(i.val + 1) % (usOf u).length]'hi1Q} : Set (ℝ × ℝ)) ∩
            {pFund u, Q_u[j.val]'hjQ, Q_u[(j.val + 1) % (usOf u).length]'hj1Q} =
            {pFund u} := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | rfl | rfl, h2⟩
            · rfl
            · rcases h2 with h2 | h2 | h2
              · exact absurd h2 (hQu_ne_p0 i.val hiQ)
              · exact absurd (hQu_inj i.val j.val hiQ hjQ h2) hij_val
              · exact absurd (hQu_inj i.val _ hiQ hj1Q h2).symm hji_adj
            · rcases h2 with h2 | h2 | h2
              · exact absurd h2 (hQu_ne_p0 _ hi1Q)
              · exact absurd (hQu_inj _ j.val hi1Q hjQ h2) hij_adj
              · have heq1 := hQu_inj _ _ hi1Q hj1Q h2
                by_cases hi1 : i.val + 1 < (usOf u).length <;>
                  by_cases hj1 : j.val + 1 < (usOf u).length
                · rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hj1] at heq1; omega
                · have hjeq : j.val + 1 = (usOf u).length := by omega
                  rw [Nat.mod_eq_of_lt hi1, hjeq, Nat.mod_self] at heq1; omega
                · have hieq : i.val + 1 = (usOf u).length := by omega
                  rw [hieq, Nat.mod_self, Nat.mod_eq_of_lt hj1] at heq1; omega
                · omega
          · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
        rw [hSetEq, convexHull_singleton] at hq
        exact Or.inl hq

  
  let S_list := fc1cDualSectors (pFund u) Q_u
  have hS_len : S_list.length = 2 * Q_u.length := by
    dsimp only [S_list, fc1cDualSectors]
    rw [List.length_flatMap]
    simp only [List.length_cons, List.length_nil]
    rw [hSumConst, List.length_finRange]

  have hS_get : ∀ (i : ℕ) (hi : i < Q_u.length),
      let B := Q_u[i]'hi
      let C := Q_u[(i + 1) % Q_u.length]'(Nat.mod_lt _ hQ_pos)
      let m₁ := (1 / 2 : ℝ) • pFund u + (1 / 2 : ℝ) • B
      let c  := (1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
      let m₂ := (1 / 2 : ℝ) • pFund u + (1 / 2 : ℝ) • C
      S_list[2 * i]'(by omega) = (pFund u, m₁, c) ∧
      S_list[2 * i + 1]'(by omega) = (pFund u, c, m₂) := by
    intro i hi B C m₁ c m₂
    let g_sec : Fin Q_u.length → List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) := fun idx =>
      let B' := Q_u[idx.val]'idx.isLt
      let C' := Q_u[(idx.val + 1) % Q_u.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt))
      let m₁' := (1 / 2 : ℝ) • pFund u + (1 / 2 : ℝ) • B'
      let c'  := (1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • B' + (1 / 3 : ℝ) • C'
      let m₂' := (1 / 2 : ℝ) • pFund u + (1 / 2 : ℝ) • C'
      [(pFund u, m₁', c'), (pFund u, c', m₂')]
    have hFR : (List.finRange Q_u.length)[i]? = some ⟨i, hi⟩ := by
      rw [List.getElem?_eq_getElem (by simp [hi])]
      simp
    have hOff : (((List.finRange Q_u.length).take i).map (fun x => (g_sec x).length)).sum = 2 * i := by
      simp only [g_sec, List.length_cons, List.length_nil]
      rw [hSumConst, List.length_take, List.length_finRange, Nat.min_eq_left hi.le]
    have h0 := (hFlatMapGet? (List.finRange Q_u.length) g_sec i ⟨i, hi⟩ 0 hFR (by simp [g_sec])).2
    have h1 := (hFlatMapGet? (List.finRange Q_u.length) g_sec i ⟨i, hi⟩ 1 hFR (by simp [g_sec])).2
    rw [hOff, Nat.add_zero] at h0
    rw [hOff] at h1
    exact ⟨hOfGetElem? (by omega) h0, hOfGetElem? (by omega) h1⟩

  have hSectorBary : ∀ (a : Fin S_list.length) (q : ℝ × ℝ),
      q ∈ triHull2D (S_list[a.val]'a.isLt) →
      let i := a.val / 2
      have hiQ : i < Q_u.length := by omega
      have hi1Q : (i + 1) % (usOf u).length < Q_u.length := by
        exact Nat.lt_of_lt_of_eq (Nat.mod_lt _ hk_pos) hQ_len.symm
      let B := Q_u[i]'hiQ
      let C := Q_u[(i + 1) % (usOf u).length]'hi1Q
      ∃ β₀ β₁ β₂ : ℝ,
        0 ≤ β₀ ∧ 0 ≤ β₁ ∧ 0 ≤ β₂ ∧ β₀ + β₁ + β₂ = 1 ∧
        q = β₀ • pFund u + β₁ • B + β₂ • C ∧
        ((a.val = 2 * i ∧ β₂ ≤ β₁ ∧ β₁ ≤ β₀ ∧
            (β₁ = β₂ → q ∈ segment ℝ (pFund u) (S_list[a.val]'a.isLt).2.2)) ∨
         (a.val = 2 * i + 1 ∧ β₁ ≤ β₂ ∧ β₂ ≤ β₀ ∧
            (β₁ = β₂ → q ∈ segment ℝ (pFund u) (S_list[2 * i]'(by omega)).2.2) ∧
            (β₁ = 0 → q ∈ segment ℝ (pFund u) (S_list[a.val]'a.isLt).2.2))) := by
    intro a q hq i hiQ hi1Q B C
    obtain ⟨hS0, hS1⟩ := hS_get i hiQ
    have hC_eq : Q_u[(i + 1) % Q_u.length]'(Nat.mod_lt _ hQ_pos) = C := by
      dsimp only [C]; congr 1; rw [hQ_len]
    by_cases hrem : a.val % 2 = 0
    · have ha_eq : a.val = 2 * i := by omega
      have hSa : S_list[a.val]'a.isLt =
          (pFund u,
           (1 / 2 : ℝ) • pFund u + (1 / 2 : ℝ) • B,
           (1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C) := by
        have htmp : S_list[a.val]'a.isLt = S_list[2 * i]'(by omega) := by congr 1
        rw [htmp, hS0, hC_eq]
      rw [hSa] at hq
      obtain ⟨μ₀, μ₁, μ₂, hμ₀, hμ₁, hμ₂, hμs, hq_eq⟩ := (hTriHullBary _ _ _ q).mp hq
      refine ⟨μ₀ + μ₁ / 2 + μ₂ / 3, μ₁ / 2 + μ₂ / 3, μ₂ / 3,
        by linarith, by linarith, by linarith, by linarith, ?_, Or.inl ⟨ha_eq, by linarith, by linarith, ?_⟩⟩
      · rw [hq_eq]; ext <;> simp <;> ring
      · intro h12
        have hμ₁0 : μ₁ = 0 := by linarith
        rw [hSa, hSegIff]
        refine ⟨μ₂, hμ₂, by linarith, ?_⟩
        have hμ₀_eq : μ₀ = 1 - μ₂ := by linarith
        rw [hq_eq, hμ₁0, hμ₀_eq]; simp
    · have ha_eq : a.val = 2 * i + 1 := by omega
      have hSa : S_list[a.val]'a.isLt =
          (pFund u,
           (1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C,
           (1 / 2 : ℝ) • pFund u + (1 / 2 : ℝ) • C) := by
        have htmp : S_list[a.val]'a.isLt = S_list[2 * i + 1]'(by omega) := by congr 1
        rw [htmp, hS1, hC_eq]
      rw [hSa] at hq
      obtain ⟨μ₀, μ₁, μ₂, hμ₀, hμ₁, hμ₂, hμs, hq_eq⟩ := (hTriHullBary _ _ _ q).mp hq
      refine ⟨μ₀ + μ₁ / 3 + μ₂ / 2, μ₁ / 3, μ₁ / 3 + μ₂ / 2,
        by linarith, by linarith, by linarith, by linarith, ?_,
        Or.inr ⟨ha_eq, by linarith, by linarith, ?_, ?_⟩⟩
      · rw [hq_eq]; ext <;> simp <;> ring
      · intro h12
        have hμ₂0 : μ₂ = 0 := by linarith
        rw [hS0, hC_eq, hSegIff]
        refine ⟨μ₁, hμ₁, by linarith, ?_⟩
        have hμ₀_eq : μ₀ = 1 - μ₁ := by linarith
        rw [hq_eq, hμ₂0, hμ₀_eq]; dsimp only [B]; simp
      · intro h10
        have hμ₁0 : μ₁ = 0 := by linarith
        rw [hSa, hSegIff]
        refine ⟨μ₂, hμ₂, by linarith, ?_⟩
        have hμ₀_eq : μ₀ = 1 - μ₂ := by linarith
        rw [hq_eq, hμ₁0, hμ₀_eq]; simp

  have hCoreDom : ∀ i : Fin (usOf u).length, ∀ hiQ : i.val < Q_u.length,
      ∀ hjQ : (i.val + 1) % (usOf u).length < Q_u.length,
      ∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
      α₀ • pFund u + α₁ • (Q_u[i.val]'hiQ) + α₂ • (Q_u[(i.val + 1) % (usOf u).length]'hjQ) ∈
        fc1cDualStarSet (pFund u) Q_u →
      α₁ ≤ α₀ ∧ α₂ ≤ α₀ := by
    intro i hiQ hjQ α₀ α₁ α₂ hα₀ hα₁ hα₂ hαs hmem
    let q := α₀ • pFund u + α₁ • (Q_u[i.val]'hiQ) + α₂ • (Q_u[(i.val + 1) % (usOf u).length]'hjQ)
    change q ∈ fc1cDualStarSet (pFund u) Q_u at hmem
    simp only [fc1cDualStarSet, Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨S, hS_mem, hqS⟩ := hmem
    obtain ⟨a_val, ha_lt, rfl⟩ := List.mem_iff_getElem.mp hS_mem
    let a : Fin S_list.length := ⟨a_val, ha_lt⟩
    obtain ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβs, hq_β, hbr⟩ := hSectorBary a q hqS
    have hβ_le : β₁ ≤ β₀ ∧ β₂ ≤ β₀ := by
      rcases hbr with ⟨_, h1, h2, _⟩ | ⟨_, h1, h2, _, _⟩ <;> exact ⟨by linarith, by linarith⟩
    let j : Fin (usOf u).length := ⟨a.val / 2, by omega⟩
    have hj0Q : j.val < Q_u.length := by omega
    have hj1Q : (j.val + 1) % (usOf u).length < Q_u.length :=
      Nat.lt_of_lt_of_eq (Nat.mod_lt _ hk_pos) hQ_len.symm
    have hDet_i : det2D (Q_u[i.val]'hiQ - pFund u)
        (Q_u[(i.val + 1) % (usOf u).length]'hjQ - pFund u) ≠ 0 :=
      ne_of_gt (hPrimalFan i hiQ hjQ).1
    have hDet_j : det2D (Q_u[j.val]'hj0Q - pFund u)
        (Q_u[(j.val + 1) % (usOf u).length]'hj1Q - pFund u) ≠ 0 :=
      ne_of_gt (hPrimalFan j hj0Q hj1Q).1
    by_cases hij : i = j
    · have hij_val : i.val = j.val := congrArg Fin.val hij
      have hB_eq : Q_u[j.val]'hj0Q = Q_u[i.val]'hiQ := by congr 1; exact hij_val.symm
      have hC_eq : Q_u[(j.val + 1) % (usOf u).length]'hj1Q =
          Q_u[(i.val + 1) % (usOf u).length]'hjQ := by
        congr 1; dsimp only [j] at hij_val ⊢; rw [← hij_val]
      have hq_β' : q = β₀ • pFund u + β₁ • (Q_u[i.val]'hiQ) +
          β₂ • (Q_u[(i.val + 1) % (usOf u).length]'hjQ) := by
        dsimp only [j] at hB_eq hC_eq
        rw [hq_β, hB_eq, hC_eq]
      obtain ⟨rfl, rfl, rfl⟩ := hBaryUniq2D hDet_i hαs hβs hq_β'
      exact hβ_le
    · have hqTi : q ∈ triHull2D (pFund u, Q_u[i.val]'hiQ, Q_u[(i.val + 1) % (usOf u).length]'hjQ) :=
        (hTriHullBary _ _ _ q).mpr ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hαs, rfl⟩
      have hqTj : q ∈ triHull2D (pFund u, Q_u[j.val]'hj0Q, Q_u[(j.val + 1) % (usOf u).length]'hj1Q) :=
        (hTriHullBary _ _ _ q).mpr ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβs, hq_β⟩
      rcases hPrimalInter i j hij q ⟨hqTi, hqTj⟩ with hqp0 | ⟨hij_adj, hseg⟩ | ⟨hji_adj, hseg⟩
      · have hq1 : q = (1 : ℝ) • pFund u + (0 : ℝ) • (Q_u[i.val]'hiQ) +
            (0 : ℝ) • (Q_u[(i.val + 1) % (usOf u).length]'hjQ) := by
          rw [hqp0]; simp
        obtain ⟨rfl, rfl, rfl⟩ := hBaryUniq2D hDet_i hαs (by norm_num) hq1
        exact ⟨by norm_num, by norm_num⟩
      · obtain ⟨s, hs0, hs1, hqs⟩ := (hSegIff _ _ q).mp hseg
        have hC_eq : Q_u[(i.val + 1) % (usOf u).length]'hjQ = Q_u[j.val]'hj0Q := by
          congr 1
        have hqTi_s : q = (1 - s) • pFund u + (0 : ℝ) • (Q_u[i.val]'hiQ) +
            s • (Q_u[(i.val + 1) % (usOf u).length]'hjQ) := by
          rw [hqs, hC_eq]; simp
        have hqTj_s : β₀ • pFund u + β₁ • (Q_u[j.val]'hj0Q) +
            β₂ • (Q_u[(j.val + 1) % (usOf u).length]'hj1Q) =
            (1 - s) • pFund u + s • (Q_u[j.val]'hj0Q) +
              (0 : ℝ) • (Q_u[(j.val + 1) % (usOf u).length]'hj1Q) := by
          rw [← hq_β, hqs]; simp
        obtain ⟨rfl, rfl, rfl⟩ := hBaryUniq2D hDet_i hαs (by ring) hqTi_s
        obtain ⟨hβ0, hβ1, _⟩ := hBaryUniq2D hDet_j hβs (by ring) hqTj_s
        exact ⟨by linarith, by linarith [hβ_le.1]⟩
      · obtain ⟨s, hs0, hs1, hqs⟩ := (hSegIff _ _ q).mp hseg
        have hC_eq : Q_u[(j.val + 1) % (usOf u).length]'hj1Q = Q_u[i.val]'hiQ := by
          congr 1
        have hqTi_s : q = (1 - s) • pFund u + s • (Q_u[i.val]'hiQ) +
            (0 : ℝ) • (Q_u[(i.val + 1) % (usOf u).length]'hjQ) := by
          rw [hqs]; simp
        have hqTj_s : β₀ • pFund u + β₁ • (Q_u[j.val]'hj0Q) +
            β₂ • (Q_u[(j.val + 1) % (usOf u).length]'hj1Q) =
            (1 - s) • pFund u + (0 : ℝ) • (Q_u[j.val]'hj0Q) +
              s • (Q_u[(j.val + 1) % (usOf u).length]'hj1Q) := by
          rw [← hq_β, hqs, hC_eq]; simp
        obtain ⟨rfl, rfl, rfl⟩ := hBaryUniq2D hDet_i hαs (by ring) hqTi_s
        obtain ⟨hβ0, _, hβ2⟩ := hBaryUniq2D hDet_j hβs (by ring) hqTj_s
        exact ⟨by linarith [hβ_le.2], by linarith⟩

  have hAdjSecHelper : ∀ (a b : Fin S_list.length) (q : ℝ × ℝ),
      q ≠ pFund u →
      q ∈ triHull2D (S_list[a.val]'a.isLt) →
      q ∈ triHull2D (S_list[b.val]'b.isLt) →
      (a.val / 2 + 1) % (usOf u).length = b.val / 2 →
      q ∈ segment ℝ (pFund u) (Q_u[b.val / 2]'(by omega)) →
      (a.val + 1) % S_list.length = b.val ∧
        q ∈ segment ℝ (pFund u) (S_list[a.val]'a.isLt).2.2 := by
    intro a b q hq_ne hqa hqb hadj hseg
    obtain ⟨α₀, α₁, α₂, _, _, _, hαs, hq_α, hbr_a⟩ := hSectorBary a q hqa
    obtain ⟨β₀, β₁, β₂, _, _, _, hβs, hq_β, hbr_b⟩ := hSectorBary b q hqb
    let i : Fin (usOf u).length := ⟨a.val / 2, by omega⟩
    let j : Fin (usOf u).length := ⟨b.val / 2, by omega⟩
    have hiQ : i.val < Q_u.length := by omega
    have hi1Q : (i.val + 1) % (usOf u).length < Q_u.length :=
      Nat.lt_of_lt_of_eq (Nat.mod_lt _ hk_pos) hQ_len.symm
    have hjQ : j.val < Q_u.length := by omega
    have hj1Q : (j.val + 1) % (usOf u).length < Q_u.length :=
      Nat.lt_of_lt_of_eq (Nat.mod_lt _ hk_pos) hQ_len.symm
    have hDet_i : det2D (Q_u[i.val]'hiQ - pFund u)
        (Q_u[(i.val + 1) % (usOf u).length]'hi1Q - pFund u) ≠ 0 :=
      ne_of_gt (hPrimalFan i hiQ hi1Q).1
    have hDet_j : det2D (Q_u[j.val]'hjQ - pFund u)
        (Q_u[(j.val + 1) % (usOf u).length]'hj1Q - pFund u) ≠ 0 :=
      ne_of_gt (hPrimalFan j hjQ hj1Q).1
    obtain ⟨s, hs0, _, hqs⟩ := (hSegIff _ _ q).mp hseg
    have hs_pos : 0 < s := by
      rcases lt_or_eq_of_le hs0 with hlt | rfl
      · exact hlt
      · exfalso; apply hq_ne; rw [hqs]; simp
    have hC_eq : Q_u[(i.val + 1) % (usOf u).length]'hi1Q = Q_u[j.val]'hjQ := by
      congr 1
    have hqTi_s : α₀ • pFund u + α₁ • (Q_u[i.val]'hiQ) +
        α₂ • (Q_u[(i.val + 1) % (usOf u).length]'hi1Q) =
        (1 - s) • pFund u + (0 : ℝ) • (Q_u[i.val]'hiQ) +
          s • (Q_u[(i.val + 1) % (usOf u).length]'hi1Q) := by
      rw [← hq_α, hqs, hC_eq]; dsimp only [j]; simp
    have hqTj_s : β₀ • pFund u + β₁ • (Q_u[j.val]'hjQ) +
        β₂ • (Q_u[(j.val + 1) % (usOf u).length]'hj1Q) =
        (1 - s) • pFund u + s • (Q_u[j.val]'hjQ) +
          (0 : ℝ) • (Q_u[(j.val + 1) % (usOf u).length]'hj1Q) := by
      rw [← hq_β, hqs]; dsimp only [j]; simp
    obtain ⟨_, hα1, hα2⟩ := hBaryUniq2D hDet_i hαs (by ring) hqTi_s
    obtain ⟨_, hβ1, hβ2⟩ := hBaryUniq2D hDet_j hβs (by ring) hqTj_s
    have ha_odd : a.val = 2 * i.val + 1 ∧ q ∈ segment ℝ (pFund u) (S_list[a.val]'a.isLt).2.2 := by
      rcases hbr_a with ⟨_, hle, _, _⟩ | ⟨ha_eq, _, _, _, hray⟩
      · linarith
      · exact ⟨ha_eq, hray hα1⟩
    have hb_even : b.val = 2 * j.val := by
      rcases hbr_b with ⟨hb_eq, _, _, _⟩ | ⟨_, hle, _, _, _⟩
      · exact hb_eq
      · linarith
    refine ⟨?_, ha_odd.2⟩
    rw [ha_odd.1, hb_even, hS_len, hQ_len]
    by_cases hi1 : i.val + 1 < (usOf u).length
    · rw [Nat.mod_eq_of_lt hi1] at hadj
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    · have hi_eq : i.val + 1 = (usOf u).length := by omega
      have hj_zero : j.val = 0 := by
        dsimp only [i] at hi_eq
        rw [hi_eq, Nat.mod_self] at hadj
        exact hadj.symm
      have h2eq : 2 * i.val + 1 + 1 = 2 * (usOf u).length := by omega
      rw [h2eq, Nat.mod_self, hj_zero]

  have hSecInter : ∀ a b : Fin S_list.length, a ≠ b →
      ∀ q ∈ triHull2D (S_list[a.val]'a.isLt) ∩ triHull2D (S_list[b.val]'b.isLt),
        q = pFund u ∨
        ((a.val + 1) % S_list.length = b.val ∧
          q ∈ segment ℝ (pFund u) (S_list[a.val]'a.isLt).2.2) ∨
        ((b.val + 1) % S_list.length = a.val ∧
          q ∈ segment ℝ (pFund u) (S_list[b.val]'b.isLt).2.2) := by
    intro a b hab q ⟨hqa, hqb⟩
    have hab_val : a.val ≠ b.val := fun h => hab (Fin.ext h)
    let i : Fin (usOf u).length := ⟨a.val / 2, by omega⟩
    let j : Fin (usOf u).length := ⟨b.val / 2, by omega⟩
    have hiQ : i.val < Q_u.length := by omega
    have hi1Q : (i.val + 1) % (usOf u).length < Q_u.length :=
      Nat.lt_of_lt_of_eq (Nat.mod_lt _ hk_pos) hQ_len.symm
    have hjQ : j.val < Q_u.length := by omega
    have hj1Q : (j.val + 1) % (usOf u).length < Q_u.length :=
      Nat.lt_of_lt_of_eq (Nat.mod_lt _ hk_pos) hQ_len.symm
    obtain ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hαs, hq_α, hbr_a⟩ := hSectorBary a q hqa
    obtain ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβs, hq_β, hbr_b⟩ := hSectorBary b q hqb
    by_cases hij : i = j
    · have hij_val : a.val / 2 = b.val / 2 := congrArg Fin.val hij
      have hDet_i : det2D (Q_u[i.val]'hiQ - pFund u)
          (Q_u[(i.val + 1) % (usOf u).length]'hi1Q - pFund u) ≠ 0 :=
        ne_of_gt (hPrimalFan i hiQ hi1Q).1
      have hq_eq : α₀ • pFund u + α₁ • (Q_u[i.val]'hiQ) +
          α₂ • (Q_u[(i.val + 1) % (usOf u).length]'hi1Q) =
          β₀ • pFund u + β₁ • (Q_u[i.val]'hiQ) +
            β₂ • (Q_u[(i.val + 1) % (usOf u).length]'hi1Q) := by
        have hB : Q_u[j.val]'hjQ = Q_u[i.val]'hiQ := by congr 1; exact hij_val.symm
        have hC : Q_u[(j.val + 1) % (usOf u).length]'hj1Q =
            Q_u[(i.val + 1) % (usOf u).length]'hi1Q := by
          congr 1; dsimp only [i, j]; rw [hij_val]
        rw [← hq_α, hq_β, hB, hC]
      obtain ⟨_, rfl, rfl⟩ := hBaryUniq2D hDet_i hαs hβs hq_eq
      rcases hbr_a with ⟨ha_eq, h21, _, hray_a⟩ | ⟨ha_eq, h12, _, _, _⟩
      · rcases hbr_b with ⟨hb_eq, _, _, _⟩ | ⟨hb_eq, h12, _, _, _⟩
        · omega
        · have h12_eq : α₁ = α₂ := by linarith
          refine Or.inr (Or.inl ⟨?_, hray_a h12_eq⟩)
          rw [Nat.mod_eq_of_lt (by omega)]; omega
      · rcases hbr_b with ⟨hb_eq, h21, _, hray_b⟩ | ⟨hb_eq, _, _, _, _⟩
        · have h12_eq : α₁ = α₂ := by linarith
          refine Or.inr (Or.inr ⟨?_, hray_b h12_eq⟩)
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        · omega
    · by_cases hqp0 : q = pFund u
      · exact Or.inl hqp0
      · have hqTi : q ∈ triHull2D (pFund u, Q_u[i.val]'hiQ, Q_u[(i.val + 1) % (usOf u).length]'hi1Q) :=
          (hTriHullBary _ _ _ q).mpr ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hαs, hq_α⟩
        have hqTj : q ∈ triHull2D (pFund u, Q_u[j.val]'hjQ, Q_u[(j.val + 1) % (usOf u).length]'hj1Q) :=
          (hTriHullBary _ _ _ q).mpr ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβs, hq_β⟩
        rcases hPrimalInter i j hij q ⟨hqTi, hqTj⟩ with hq0 | ⟨hadj, hseg⟩ | ⟨hadj, hseg⟩
        · exact Or.inl hq0
        · exact Or.inr (Or.inl (hAdjSecHelper a b q hqp0 hqa hqb hadj hseg))
        · exact Or.inr (Or.inr (hAdjSecHelper b a q hqp0 hqb hqa hadj hseg))

  
  have hTets_nd : K'.tets.Nodup := by
    suffices ∀ L : List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n),
        (L.map zhTetFinset).Nodup → L.Nodup from this K'.tets hCombMan.2.1
    intro L h
    induction L with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons, List.nodup_cons] at h
      rw [List.nodup_cons]
      exact ⟨fun hx => h.1 (List.mem_map.mpr ⟨x, hx, rfl⟩), ih h.2⟩

  have hCornerTet : ∀ i : Fin (usOf u).length,
      ∀ hL : (tChainOf u ((usOf u)[i.val]'i.isLt) b).length - 1 <
             (tChainOf u ((usOf u)[i.val]'i.isLt) b).length,
      ∀ h0 : 0 < (tChainOf u ((usOf u)[(i.val + 1) % (usOf u).length]'
        (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) b).length,
      zhTetFinset ((tChainOf u ((usOf u)[i.val]'i.isLt) b)[
        (tChainOf u ((usOf u)[i.val]'i.isLt) b).length - 1]'hL) =
      zhTetFinset ((tChainOf u ((usOf u)[(i.val + 1) % (usOf u).length]'
        (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) b)[0]'h0) := by
    intro i hL h0
    let next := (i.val + 1) % (usOf u).length
    have hnext : next < (usOf u).length := Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)
    let v := (usOf u)[i.val]'i.isLt
    let y := (usOf u)[next]'hnext
    have hv_mem : v ∈ usOf u := List.getElem_mem _
    have hy_mem : y ∈ usOf u := List.getElem_mem _
    have hiQ : i.val < Q_u.length := Nat.lt_of_lt_of_eq i.isLt hQ_len.symm
    have hnextQ : next < Q_u.length := Nat.lt_of_lt_of_eq hnext hQ_len.symm
    obtain ⟨_, _, _, τ, hτ, _, hcyc_τ, _⟩ := hPrimalFan i hiQ hnextQ
    let f : Finset (Fin K'.n) := {vMap τ.1, vMap τ.2.1, vMap τ.2.2}
    have hτ_props :
        (u, v) ∈ [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)] ∧
        (y, u) ∈ [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)] ∧
        f = {vMap u, vMap v, vMap y} := by
      dsimp only [f, v, y, next]
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hcyc_τ
      rcases hcyc_τ with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · refine ⟨by simp [← h1, ← h2], by simp [← h3, ← h1], ?_⟩
        rw [← h1, ← h2, ← h3]
      · refine ⟨by simp [← h1, ← h2], by simp [← h3, ← h1], ?_⟩
        rw [← h1, ← h2, ← h3]; ext x; simp; tauto
      · refine ⟨by simp [← h1, ← h2], by simp [← h3, ← h1], ?_⟩
        rw [← h1, ← h2, ← h3]; ext x; simp; tauto
    obtain ⟨h_uv, h_yu, hf_eq⟩ := hτ_props
    have hvy_ne : v ≠ y := by
      intro heq
      exact hNeSelfNext i ((List.Nodup.getElem_inj_iff hus_nd).mp heq)
    have hf_card : f.card = 3 := by
      have huv_ne : vMap u ≠ vMap v := (hv_ne v hv_mem).symm
      have huy_ne : vMap u ≠ vMap y := (hv_ne y hy_mem).symm
      have hvMap_vy : vMap v ≠ vMap y := fun h => hvy_ne (hvMap_inj h)
      rw [hf_eq]
      simp [huv_ne, huy_ne, hvMap_vy]
    let C'₁ : Finset (Fin K'.n) := Finset.univ.image vMap
    let sgn : ℤ := if b then 1 else -1
    have hf_sub_C1 : f ⊆ C'₁ := by
      intro x hx
      simp only [f, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact Finset.mem_image_of_mem vMap (Finset.mem_univ _)
    have hCh_v := hEdgeChains_u v hv_mem
    have hCh_y := hEdgeChains_u y hy_mem
    let t_a := (tChainOf u v b)[(tChainOf u v b).length - 1]'hL
    let t_c := (tChainOf u y b)[0]'h0
    have ht_a_mem : t_a ∈ K'.tets :=
      ((hCh_v.2.2.2.2.2.2.1 t_a).mpr (List.getElem_mem hL)).1
    have ht_c_mem : t_c ∈ K'.tets :=
      ((hCh_y.2.2.2.2.2.2.1 t_c).mpr (List.getElem_mem h0)).1
    have hwL_v : (wChainOf u v b).length - 1 < (wChainOf u v b).length := by
      have h1 := hCh_v.2.1; have h2 := hCh_v.2.2.1; omega
    have hw0_y : 0 < (wChainOf u y b).length := by
      have h1 := hCh_y.2.1; have h2 := hCh_y.2.2.1; omega
    let w_a := (wChainOf u v b)[(wChainOf u v b).length - 1]'hwL_v
    have hta_set : zhTetFinset t_a = {vMap τ.1, vMap τ.2.1, vMap τ.2.2, w_a} :=
      hCh_v.2.2.2.2.2.2.2.2.2 τ hτ h_uv hL hwL_v
    have hwa_props := hCh_v.2.2.2.2.2.1 w_a (List.getElem_mem _)
    let w_c := (wChainOf u y b)[0]'hw0_y
    have htc_set : zhTetFinset t_c = {vMap τ.1, vMap τ.2.1, vMap τ.2.2, w_c} :=
      hCh_y.2.2.2.2.2.2.2.1 τ hτ h_yu h0 hw0_y
    have hwc_props := hCh_y.2.2.2.2.2.1 w_c (List.getElem_mem _)
    have hf_sub_a : f ⊆ zhTetFinset t_a := by
      rw [hta_set]; intro x hx
      simp only [f, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
    have hf_sub_c : f ⊆ zhTetFinset t_c := by
      rw [htc_set]; intro x hx
      simp only [f, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
    obtain ⟨⟨t_neg, ht_neg_mem, hf_neg, h_neg_sgn⟩, ⟨t_pos, ht_pos_mem, hf_pos, h_pos_sgn, _⟩⟩ :=
      hTriSides τ hτ
    have hOpp : ∃ t_opp ∈ K'.tets, f ⊆ zhTetFinset t_opp ∧
        (∀ w ∈ zhTetFinset t_opp \ f, σ'_side w = -sgn) := by
      cases b
      · exact ⟨t_pos, ht_pos_mem, hf_pos, fun w hw => by simpa [sgn] using h_pos_sgn w hw⟩
      · exact ⟨t_neg, ht_neg_mem, hf_neg, fun w hw => by simpa [sgn] using h_neg_sgn w hw⟩
    obtain ⟨t_opp, ht_opp_mem, hf_sub_opp, hopp_sgn⟩ := hOpp
    have hsgn_ne : sgn ≠ -sgn := by dsimp [sgn]; cases b <;> decide
    have hta_ne_opp : t_a ≠ t_opp := by
      intro heq
      have hw_in : w_a ∈ zhTetFinset t_opp \ f := by
        rw [← heq, Finset.mem_sdiff]
        refine ⟨?_, fun hwf => hwa_props.1 (hf_sub_C1 hwf)⟩
        rw [hta_set]; simp
      exact hsgn_ne (hwa_props.2.symm.trans (hopp_sgn w_a hw_in))
    have htc_ne_opp : t_c ≠ t_opp := by
      intro heq
      have hw_in : w_c ∈ zhTetFinset t_opp \ f := by
        rw [← heq, Finset.mem_sdiff]
        refine ⟨?_, fun hwf => hwc_props.1 (hf_sub_C1 hwf)⟩
        rw [htc_set]; simp
      exact hsgn_ne (hwc_props.2.symm.trans (hopp_sgn w_c hw_in))
    let L_f := K'.tets.filter (fun t => decide (f ⊆ zhTetFinset t))
    have hLf_nd : L_f.Nodup := List.Nodup.filter _ hTets_nd
    have hLf_len : L_f.length ≤ 2 := by
      dsimp only [L_f]
      rcases hCombMan.2.2.2.2.1 f hf_card ⟨t_a, ht_a_mem, hf_sub_a⟩ with h1 | h2 <;> omega
    have hta_Lf : t_a ∈ L_f.toFinset := by
      rw [List.mem_toFinset, List.mem_filter]
      exact ⟨ht_a_mem, decide_eq_true hf_sub_a⟩
    have htc_Lf : t_c ∈ L_f.toFinset := by
      rw [List.mem_toFinset, List.mem_filter]
      exact ⟨ht_c_mem, decide_eq_true hf_sub_c⟩
    have htopp_Lf : t_opp ∈ L_f.toFinset := by
      rw [List.mem_toFinset, List.mem_filter]
      exact ⟨ht_opp_mem, decide_eq_true hf_sub_opp⟩
    have hta_eq_tc : t_a = t_c := by
      by_contra hne
      have hSub3 : ({t_a, t_c, t_opp} : Finset _) ⊆ L_f.toFinset := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hCard3 : ({t_a, t_c, t_opp} : Finset _).card = 3 := by
        simp [hne, hta_ne_opp, htc_ne_opp]
      have hLe := Finset.card_le_card hSub3
      rw [hCard3, List.toFinset_card_of_nodup hLf_nd] at hLe
      omega
    exact congrArg zhTetFinset hta_eq_tc

  
  let mOf : Fin Q_u.length → ℕ := fun i =>
    (wChainOf u ((usOf u)[i.val]'(Nat.lt_of_lt_of_eq i.isLt hQ_len)) b).length
  let P_rim := fc1cwRimVerts2D (pFund u) Q_u mOf

  have hChainLen : ∀ i : Fin (usOf u).length,
      1 ≤ (wChainOf u ((usOf u)[i.val]'i.isLt) b).length ∧
      (wChainOf u ((usOf u)[i.val]'i.isLt) b).length + 1 =
        (tChainOf u ((usOf u)[i.val]'i.isLt) b).length := by
    intro i
    have hCh := hEdgeChains_u ((usOf u)[i.val]'i.isLt) (List.getElem_mem _)
    have h1 := hCh.2.1; have h2 := hCh.2.2.1
    exact ⟨by omega, h2⟩

  have hmPos : ∀ i : Fin Q_u.length, 1 ≤ mOf i := by
    intro i
    exact (hChainLen ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hQ_len⟩).1

  have hDropLastConcat : ∀ {α : Type} (l : List α) (a : α), (l ++ [a]).dropLast = l := by
    intro α l a
    induction l with
    | nil => rfl
    | cons x xs ih =>
      cases xs with
      | nil => rfl
      | cons y ys =>
        show (x :: y :: (ys ++ [a])).dropLast = x :: y :: ys
        rw [List.dropLast_cons_of_ne_nil (by simp)]
        exact congrArg (List.cons x) ih

  have hFullRimProps : ∀ (i : Fin (usOf u).length),
      let v := (usOf u)[i.val]'i.isLt
      let tC := tChainOf u v b
      let wC := wChainOf u v b
      let m := wC.length
      let fR := fc1cEdgeRimSimps (vMap u) (vMap v) tC wC
      fR.length = 2 * m + 1 ∧
      fR.dropLast.length = 2 * m ∧
      (∀ (j : ℕ), j < 2 * m → fR.dropLast[j]? = fR[j]?) ∧
      (∀ h0 : 0 < tC.length, fR[0]? = some (zhTetFinset (tC[0]'h0))) ∧
      (∀ hL : tC.length - 1 < tC.length,
        fR[2 * m]? = some (zhTetFinset (tC[tC.length - 1]'hL))) := by
    intro i v tC wC m fR
    obtain ⟨hm1, hmt⟩ := hChainLen i
    have hm_def : (wChainOf u ((usOf u)[i.val]'i.isLt) b).length = m := rfl
    have ht_def : (tChainOf u ((usOf u)[i.val]'i.isLt) b).length = tC.length := rfl
    rw [hm_def] at hm1 hmt
    rw [ht_def] at hmt
    have htC_ne : tC ≠ [] := List.ne_nil_of_length_pos (by omega)
    let g_r : Fin m → List (Finset (Fin K'.n)) := fun r =>
      [zhTetFinset (tC.getD r.val (vMap u, vMap u, vMap u, vMap u)),
       ({vMap u, vMap v, wC[r.val]'r.isLt} : Finset (Fin K'.n))]
    let pre := (List.finRange m).flatMap g_r
    have hpre_len : pre.length = 2 * m := by
      dsimp only [pre, g_r]
      rw [List.length_flatMap]
      simp only [List.length_cons, List.length_nil]
      rw [hSumConst, List.length_finRange]
    have hLast : tC.getLast? = some (tC[tC.length - 1]'(by omega)) := by
      rw [List.getLast?_eq_some_getLast htC_ne, List.getLast_eq_getElem htC_ne]
    let lastSimp := zhTetFinset (tC[tC.length - 1]'(by omega))
    have hfR_eq : fR = pre ++ [lastSimp] := by
      dsimp only [fR, fc1cEdgeRimSimps, pre, g_r, lastSimp]
      rw [hLast]
    have hfR_len : fR.length = 2 * m + 1 := by
      rw [hfR_eq, List.length_append, hpre_len, List.length_singleton]
    have hdrop_eq : fR.dropLast = pre := by
      rw [hfR_eq, hDropLastConcat]
    refine ⟨hfR_len, by rw [hdrop_eq, hpre_len], ?_, ?_, ?_⟩
    · intro j hj
      have hj_pre : j < pre.length := by omega
      have hj_fR : j < (pre ++ [lastSimp]).length := by rw [List.length_append]; omega
      rw [hdrop_eq, hfR_eq, List.getElem?_eq_getElem hj_pre,
        List.getElem?_eq_getElem hj_fR, List.getElem_append_left hj_pre]
    · intro h0
      have hFR0 : (List.finRange m)[0]? = some ⟨0, by omega⟩ := by
        rw [List.getElem?_eq_getElem (by simp; omega)]; simp
      have hpre0 := (hFlatMapGet? (List.finRange m) g_r 0 ⟨0, by omega⟩ 0 hFR0 (by simp [g_r])).2
      simp only [List.take_zero, List.map_nil, List.sum_nil, zero_add] at hpre0
      have h0_fR : 0 < (pre ++ [lastSimp]).length := by rw [List.length_append]; omega
      have h0_pre : 0 < pre.length := by omega
      rw [hfR_eq, List.getElem?_eq_getElem h0_fR, List.getElem_append_left h0_pre,
        ← List.getElem?_eq_getElem h0_pre]
      change pre[0]? = _
      rw [hpre0]
      dsimp only [g_r]
      simp [List.getD, List.getElem?_eq_getElem h0]
    · intro hL
      have h2m_fR : 2 * m < (pre ++ [lastSimp]).length := by
        rw [List.length_append, hpre_len, List.length_singleton]; omega
      rw [hfR_eq, List.getElem?_eq_getElem h2m_fR, List.getElem_append_right (by omega)]
      have hidx : 2 * m - pre.length = 0 := by omega
      simp [hidx, lastSimp]

  let g_prim : Fin Q_u.length → List (ℝ × ℝ) := fun i =>
    let prev := (i.val + Q_u.length - 1) % Q_u.length
    let next := (i.val + 1) % Q_u.length
    let A := Q_u[prev]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
    let B := Q_u[i.val]'i.isLt
    let C := Q_u[next]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
    let c_R := (1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B
    let m_B := (1 / 2 : ℝ) • pFund u + (1 / 2 : ℝ) • B
    let c_L := (1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
    let m := mOf i
    (List.finRange m).map (fun r =>
      let α : ℝ := (r.val : ℝ) / (m : ℝ)
      (1 - α) • c_R + α • m_B) ++
    (List.finRange m).map (fun r =>
      let α : ℝ := (r.val : ℝ) / (m : ℝ)
      (1 - α) • m_B + α • c_L)

  let g_drop : Fin (usOf u).length → List (Finset (Fin K'.n)) := fun i =>
    let v := (usOf u)[i.val]'i.isLt
    (fc1cEdgeRimSimps (vMap u) (vMap v) (tChainOf u v b) (wChainOf u v b)).dropLast

  have hg_prim_len : ∀ i : Fin Q_u.length, (g_prim i).length = 2 * mOf i := by
    intro i
    dsimp only [g_prim]
    rw [List.length_append, List.length_map, List.length_map, List.length_finRange]
    omega

  have hg_drop_len : ∀ i : Fin (usOf u).length,
      (g_drop i).length = 2 * (wChainOf u ((usOf u)[i.val]'i.isLt) b).length := by
    intro i
    exact (hFullRimProps i).2.1

  have hLenListsEq :
      (List.finRange Q_u.length).map (fun i => (g_prim i).length) =
      (List.finRange (usOf u).length).map (fun i => (g_drop i).length) := by
    apply List.ext_getElem
    · simp [hQ_len]
    · intro idx h1 h2
      simp only [List.getElem_map, List.getElem_finRange]
      rw [hg_prim_len, hg_drop_len]
      rfl

  have hLenP : P_rim.length = cyc_lid.length := by
    have h1 : P_rim.length = ((List.finRange Q_u.length).map (fun i => (g_prim i).length)).sum := by
      show ((List.finRange Q_u.length).flatMap g_prim).length = _
      rw [List.length_flatMap]
    have h2 : cyc_lid.length =
        ((List.finRange (usOf u).length).map (fun i => (g_drop i).length)).sum := by
      have hm := congrArg List.length hCyc_map
      rw [List.length_map, List.length_flatMap] at hm
      exact hm
    rw [h1, h2, hLenListsEq]

  
  obtain ⟨lidTris2D, Φ_star, hLidDet, hLidDisj, hLidCover, hLidTriProps,
    _hPhiCont, hPhiInj, hPhiImg, hPhiBdry, hPhiRim⟩ :=
    fc1c_star_lid_param_and_triangulation hDiskParam fc1c_common_tri_refinement_2d
      (fc1cSdCard K') (fc1cLidTris K' σ'_side vMap u b) cyc_lid
      (pFund u) Q_u mOf hDisk_lid hCyc_lid hQ3 hmPos hLenP
      hSecDet hSecDisj hSecInter hSecGauge

  let Ψ_lid : ℝ × ℝ → (Fin K'.n → ℝ) := fun q => fc1cSdBaryIncl K' (Φ_star q)

  have hLidProps : ∀ d ∈ lidTris2D,
      0 < det2D (d.2.1 - d.1) (d.2.2 - d.1) ∧
      (∃ S ∈ fc1cDualSectors (pFund u) Q_u, triHull2D d ⊆ triHull2D S) ∧
      (∃ A : (ℝ × ℝ) →ᵃ[ℝ] (Fin K'.n → ℝ), Set.EqOn Ψ_lid A (triHull2D d)) ∧
      (∀ q ∈ interior (triHull2D d), fc1cDualGauge (pFund u) Q_u q < 1) := by
    intro d hd
    obtain ⟨hS, ⟨A₀, hA₀⟩, hGaugeLt, _⟩ := hLidTriProps d hd
    refine ⟨hLidDet d hd, hS, ⟨(fc1cSdBaryIncl K').toAffineMap.comp A₀, ?_⟩, hGaugeLt⟩
    intro q hq
    show fc1cSdBaryIncl K' (Φ_star q) = fc1cSdBaryIncl K' (A₀ q)
    rw [hA₀ hq]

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

  have hLidRimSegs : ∀ i : Fin (usOf u).length,
      let prev := (i.val + (usOf u).length - 1) % (usOf u).length
      let next := (i.val + 1) % (usOf u).length
      let v := (usOf u)[i.val]'i.isLt
      let A := Q_u[prev]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hQ_len.symm)
      let B := Q_u[i.val]'(Nat.lt_of_lt_of_eq i.isLt hQ_len.symm)
      let C := Q_u[next]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hQ_len.symm)
      let c_R := (1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B
      let m_B := (1 / 2 : ℝ) • pFund u + (1 / 2 : ℝ) • B
      let c_L := (1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
      let fullRim := fc1cEdgeRimSimps (vMap u) (vMap v) (tChainOf u v b) (wChainOf u v b)
      let m := (wChainOf u v b).length
      ∀ (r' : Fin m) (β : ℝ), β ∈ Set.Icc (0 : ℝ) 1 →
        ∀ (hr0 : r'.val < fullRim.length) (hr1 : r'.val + 1 < fullRim.length)
          (hm0 : m + r'.val < fullRim.length) (hm1 : m + r'.val + 1 < fullRim.length),
          let α₀ : ℝ := (r'.val : ℝ) / (m : ℝ)
          let α₁ : ℝ := ((r'.val + 1 : ℕ) : ℝ) / (m : ℝ)
          Ψ_lid ((1 - β) • ((1 - α₀) • c_R + α₀ • m_B) + β • ((1 - α₁) • c_R + α₁ • m_B)) =
            (1 - β) • simpBarycenter K'.n (fullRim[r'.val]'hr0) +
            β • simpBarycenter K'.n (fullRim[r'.val + 1]'hr1) ∧
          Ψ_lid ((1 - β) • ((1 - α₀) • m_B + α₀ • c_L) + β • ((1 - α₁) • m_B + α₁ • c_L)) =
            (1 - β) • simpBarycenter K'.n (fullRim[m + r'.val]'hm0) +
            β • simpBarycenter K'.n (fullRim[m + r'.val + 1]'hm1) := by
    intro i prev next v A B C c_R m_B c_L fullRim m r' β hβ hr0 hr1 hm0 hm1 α₀ α₁
    obtain ⟨hm1_le, hmt⟩ := hChainLen i
    have hm_def : (wChainOf u ((usOf u)[i.val]'i.isLt) b).length = m := rfl
    have ht_def : (tChainOf u ((usOf u)[i.val]'i.isLt) b).length = (tChainOf u v b).length := rfl
    rw [hm_def] at hm1_le hmt
    rw [ht_def] at hmt
    have hm_ne0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hiQ : i.val < Q_u.length := Nat.lt_of_lt_of_eq i.isLt hQ_len.symm
    let iQ : Fin Q_u.length := ⟨i.val, hiQ⟩
    have hm_eq : mOf iQ = m := rfl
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
    have hBlockP : ∀ (idx : Fin Q_u.length) (j : ℕ) (hj : j < 2 * mOf idx),
        offOf idx.val + j < M ∧
        P_rim[offOf idx.val + j]? = (g_prim idx)[j]? := by
      intro idx j hj
      have hj' : j < (g_prim idx).length := by rw [hg_prim_len]; exact hj
      obtain ⟨hbd, heq⟩ := hFlatMapGet? (List.finRange Q_u.length) g_prim idx.val idx j
        (hFR_P idx.val idx.isLt) hj'
      rw [hOffP] at hbd heq
      exact ⟨hbd, heq⟩
    have hCyc_len_gdrop : cyc_lid.length = ((List.finRange (usOf u).length).flatMap g_drop).length := by
      have hm_len := congrArg List.length hCyc_map
      rw [List.length_map] at hm_len
      exact hm_len
    have hBlockC_bd : ∀ (idx : Fin (usOf u).length) (j : ℕ),
        j < 2 * (wChainOf u ((usOf u)[idx.val]'idx.isLt) b).length →
        offOf idx.val + j < cyc_lid.length := by
      intro idx j hj
      have hj' : j < (g_drop idx).length := by rw [hg_drop_len]; exact hj
      have hbd := (hFlatMapGet? (List.finRange (usOf u).length) g_drop idx.val idx j
        (hFR_C idx.val idx.isLt) hj').1
      rw [hOffC, ← hCyc_len_gdrop] at hbd
      exact hbd
    have hBlockC : ∀ (idx : Fin (usOf u).length) (j : ℕ)
        (hj : j < 2 * (wChainOf u ((usOf u)[idx.val]'idx.isLt) b).length),
        let fR_idx := fc1cEdgeRimSimps (vMap u) (vMap ((usOf u)[idx.val]'idx.isLt))
          (tChainOf u ((usOf u)[idx.val]'idx.isLt) b)
          (wChainOf u ((usOf u)[idx.val]'idx.isLt) b)
        fR_idx[j]? = some ((fc1cSdEquiv K').symm
          (cyc_lid[offOf idx.val + j]'(hBlockC_bd idx j hj))).1 := by
      intro idx j hj fR_idx
      have hj' : j < (g_drop idx).length := by rw [hg_drop_len]; exact hj
      obtain ⟨_, heq⟩ := hFlatMapGet? (List.finRange (usOf u).length) g_drop idx.val idx j
        (hFR_C idx.val idx.isLt) hj'
      rw [hOffC] at heq
      have hbd_cyc := hBlockC_bd idx j hj
      have hmap_get : (cyc_lid.map (fun q => ((fc1cSdEquiv K').symm q).1))[offOf idx.val + j]? =
          some ((fc1cSdEquiv K').symm (cyc_lid[offOf idx.val + j]'hbd_cyc)).1 := by
        rw [List.getElem?_eq_getElem (by simp [hbd_cyc]), List.getElem_map]
      have hc_eq : cyc_lid.map (fun q => ((fc1cSdEquiv K').symm q).1) =
          (List.finRange (usOf u).length).flatMap g_drop := hCyc_map
      rw [hc_eq, heq, (hFullRimProps idx).2.2.1 j hj] at hmap_get
      exact hmap_get

    
    have hEvalAt : ∀ (r_idx : ℕ) (hrM : r_idx < M),
        Ψ_lid ((1 - β) • (P_rim[r_idx]'hrM) +
               β • (P_rim[(r_idx + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hrM)))) =
        (1 - β) • simpBarycenter K'.n
            ((fc1cSdEquiv K').symm (cyc_lid[r_idx]'(Nat.lt_of_lt_of_eq hrM hLenP))).1 +
          β • simpBarycenter K'.n
            ((fc1cSdEquiv K').symm (cyc_lid[(r_idx + 1) % cyc_lid.length]'
              (Nat.mod_lt _ (Nat.zero_lt_of_lt (Nat.lt_of_lt_of_eq hrM hLenP))))).1 := by
      intro r_idx hrM
      dsimp only [Ψ_lid]
      rw [hPhiRim ⟨r_idx, hrM⟩ β hβ, map_add, map_smul, map_smul, hBarySingle, hBarySingle]

    
    have hg_prim_eval1 : ∀ (k : ℕ) (hk : k < m),
        (g_prim iQ)[k]? = some ((1 - (k : ℝ) / (m : ℝ)) • c_R + ((k : ℝ) / (m : ℝ)) • m_B) := by
      intro k hk
      dsimp only [g_prim]
      have htot : k < (g_prim iQ).length := by rw [hg_prim_len, hm_eq]; omega
      have hprev_eq : (iQ.val + Q_u.length - 1) % Q_u.length = prev := by
        dsimp only [iQ, prev]; rw [hQ_len]
      have hA_eq : Q_u[(iQ.val + Q_u.length - 1) % Q_u.length]'(Nat.mod_lt _ hQ_pos) = A := by
        dsimp only [A]; congr 1
      dsimp only [g_prim] at htot
      rw [List.getElem?_eq_getElem htot]
      simp only [Option.some.injEq]
      rw [List.getElem_append_left (by simp [hm_eq]; omega)]
      simp only [List.getElem_map, List.getElem_finRange, hm_eq, hA_eq]
      rfl

    have hg_prim_eval2 : ∀ (k : ℕ) (hk : k < m),
        (g_prim iQ)[m + k]? = some ((1 - (k : ℝ) / (m : ℝ)) • m_B + ((k : ℝ) / (m : ℝ)) • c_L) := by
      intro k hk
      have htot : m + k < (g_prim iQ).length := by rw [hg_prim_len, hm_eq]; omega
      have hnext_eq : (iQ.val + 1) % Q_u.length = next := by
        dsimp only [iQ, next]; rw [hQ_len]
      have hC_eq : Q_u[(iQ.val + 1) % Q_u.length]'(Nat.mod_lt _ hQ_pos) = C := by
        dsimp only [C]; congr 1
      dsimp only [g_prim] at htot ⊢
      rw [List.getElem?_eq_getElem htot]
      simp only [Option.some.injEq]
      rw [List.getElem_append_right (by simp [hm_eq])]
      simp only [List.getElem_map, List.getElem_finRange, List.length_map, List.length_finRange,
        hm_eq, Nat.add_sub_cancel_left, Fin.val_cast, hC_eq]
      rfl

    
    have hPart1 : Ψ_lid ((1 - β) • ((1 - α₀) • c_R + α₀ • m_B) + β • ((1 - α₁) • c_R + α₁ • m_B)) =
        (1 - β) • simpBarycenter K'.n (fullRim[r'.val]'hr0) +
        β • simpBarycenter K'.n (fullRim[r'.val + 1]'hr1) := by
      obtain ⟨hbd0, hP0⟩ := hBlockP iQ r'.val (by rw [hm_eq]; omega)
      obtain ⟨hbd1, hP1⟩ := hBlockP iQ (r'.val + 1) (by rw [hm_eq]; omega)
      have hmod1 : (offOf i.val + r'.val + 1) % M = offOf i.val + (r'.val + 1) := by
        have hlt : offOf i.val + r'.val + 1 < M := by omega
        rw [Nat.mod_eq_of_lt hlt]; omega
      have hP0_val : P_rim[offOf i.val + r'.val]'hbd0 = (1 - α₀) • c_R + α₀ • m_B := by
        rw [hg_prim_eval1 r'.val r'.isLt] at hP0
        exact hOfGetElem? hbd0 hP0
      have hP1_val : P_rim[(offOf i.val + r'.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hbd0)) =
          (1 - α₁) • c_R + α₁ • m_B := by
        have hidx_eq : P_rim[(offOf i.val + r'.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hbd0)) =
            P_rim[offOf i.val + (r'.val + 1)]'hbd1 := by
          congr 1
        rw [hidx_eq]
        by_cases hr1_lt : r'.val + 1 < m
        · rw [hg_prim_eval1 (r'.val + 1) hr1_lt] at hP1
          exact hOfGetElem? hbd1 hP1
        · have hr1_eq : r'.val + 1 = m := by omega
          have hg_m : (g_prim iQ)[r'.val + 1]? =
              some ((1 - ((0 : ℕ) : ℝ) / (m : ℝ)) • m_B + (((0 : ℕ) : ℝ) / (m : ℝ)) • c_L) := by
            rw [hr1_eq, ← Nat.add_zero m]
            exact hg_prim_eval2 0 (by omega)
          rw [hg_m] at hP1
          rw [hOfGetElem? hbd1 hP1]
          have hα₁_one : α₁ = 1 := by
            dsimp only [α₁]; rw [hr1_eq, div_self hm_ne0]
          rw [hα₁_one]; simp
      have hj0 : r'.val < 2 * (wChainOf u ((usOf u)[i.val]'i.isLt) b).length := by
        rw [hm_def]; omega
      have hj1 : r'.val + 1 < 2 * (wChainOf u ((usOf u)[i.val]'i.isLt) b).length := by
        rw [hm_def]; omega
      have hC0 : ((fc1cSdEquiv K').symm (cyc_lid[offOf i.val + r'.val]'(hBlockC_bd i r'.val hj0))).1 =
          fullRim[r'.val]'hr0 :=
        (hOfGetElem? hr0 (hBlockC i r'.val hj0)).symm
      have hC1 : ((fc1cSdEquiv K').symm
          (cyc_lid[offOf i.val + (r'.val + 1)]'(hBlockC_bd i (r'.val + 1) hj1))).1 =
          fullRim[r'.val + 1]'hr1 :=
        (hOfGetElem? hr1 (hBlockC i (r'.val + 1) hj1)).symm
      have hmod1_cyc : (offOf i.val + r'.val + 1) % cyc_lid.length = offOf i.val + (r'.val + 1) := by
        rw [← hLenP]; exact hmod1
      have hEv := hEvalAt (offOf i.val + r'.val) hbd0
      rw [hP0_val, hP1_val] at hEv
      rw [hEv, hC0]
      congr 2
      have hcyc_idx : cyc_lid[(offOf i.val + r'.val + 1) % cyc_lid.length]'
          (Nat.mod_lt _ (Nat.zero_lt_of_lt (Nat.lt_of_lt_of_eq hbd0 hLenP))) =
          cyc_lid[offOf i.val + (r'.val + 1)]'(hBlockC_bd i (r'.val + 1) hj1) := by
        congr 1
      rw [hcyc_idx, hC1]

    
    have hPart2 : Ψ_lid ((1 - β) • ((1 - α₀) • m_B + α₀ • c_L) + β • ((1 - α₁) • m_B + α₁ • c_L)) =
        (1 - β) • simpBarycenter K'.n (fullRim[m + r'.val]'hm0) +
        β • simpBarycenter K'.n (fullRim[m + r'.val + 1]'hm1) := by
      obtain ⟨hbd0, hP0⟩ := hBlockP iQ (m + r'.val) (by rw [hm_eq]; omega)
      have hP0_val : P_rim[offOf i.val + (m + r'.val)]'hbd0 = (1 - α₀) • m_B + α₀ • c_L := by
        rw [hg_prim_eval2 r'.val r'.isLt] at hP0
        exact hOfGetElem? hbd0 hP0
      have hjm0 : m + r'.val < 2 * (wChainOf u ((usOf u)[i.val]'i.isLt) b).length := by
        rw [hm_def]; omega
      have hC0 : ((fc1cSdEquiv K').symm
          (cyc_lid[offOf i.val + (m + r'.val)]'(hBlockC_bd i (m + r'.val) hjm0))).1 =
          fullRim[m + r'.val]'hm0 :=
        (hOfGetElem? hm0 (hBlockC i (m + r'.val) hjm0)).symm
      by_cases hr1_lt : r'.val + 1 < m
      · obtain ⟨hbd1, hP1⟩ := hBlockP iQ (m + (r'.val + 1)) (by rw [hm_eq]; omega)
        have hmod1 : (offOf i.val + (m + r'.val) + 1) % M = offOf i.val + (m + (r'.val + 1)) := by
          have hlt : offOf i.val + (m + r'.val) + 1 < M := by omega
          rw [Nat.mod_eq_of_lt hlt]; omega
        have hP1_val : P_rim[(offOf i.val + (m + r'.val) + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hbd0)) =
            (1 - α₁) • m_B + α₁ • c_L := by
          have hidx_eq : P_rim[(offOf i.val + (m + r'.val) + 1) % M]'
              (Nat.mod_lt _ (Nat.zero_lt_of_lt hbd0)) =
              P_rim[offOf i.val + (m + (r'.val + 1))]'hbd1 := by
            congr 1
          rw [hidx_eq]
          rw [hg_prim_eval2 (r'.val + 1) hr1_lt] at hP1
          exact hOfGetElem? hbd1 hP1
        have hjm1 : m + (r'.val + 1) < 2 * (wChainOf u ((usOf u)[i.val]'i.isLt) b).length := by
          rw [hm_def]; omega
        have hC1 : ((fc1cSdEquiv K').symm
            (cyc_lid[offOf i.val + (m + (r'.val + 1))]'(hBlockC_bd i (m + (r'.val + 1)) hjm1))).1 =
            fullRim[m + r'.val + 1]'hm1 := by
          have htmp := hBlockC i (m + (r'.val + 1)) hjm1
          exact (hOfGetElem? hm1 htmp).symm
        have hEv := hEvalAt (offOf i.val + (m + r'.val)) hbd0
        rw [hP0_val, hP1_val] at hEv
        rw [hEv, hC0]
        congr 2
        have hmod1_cyc : (offOf i.val + (m + r'.val) + 1) % cyc_lid.length =
            offOf i.val + (m + (r'.val + 1)) := by
          rw [← hLenP]; exact hmod1
        have hcyc_idx : cyc_lid[(offOf i.val + (m + r'.val) + 1) % cyc_lid.length]'
            (Nat.mod_lt _ (Nat.zero_lt_of_lt (Nat.lt_of_lt_of_eq hbd0 hLenP))) =
            cyc_lid[offOf i.val + (m + (r'.val + 1))]'(hBlockC_bd i (m + (r'.val + 1)) hjm1) := by
          congr 1
        rw [hcyc_idx, hC1]
      · 
        have hr1_eq : r'.val + 1 = m := by omega
        have hsum_eq : offOf i.val + (m + r'.val) + 1 = offOf (i.val + 1) := by
          have hstep := hOffSucc (List.finRange (usOf u).length) g_drop i.val i (hFR_C i.val i.isLt)
          rw [hOffC, hOffC, hg_drop_len, hm_def] at hstep
          omega
        let nextFin : Fin (usOf u).length := ⟨next, Nat.mod_lt _ hk_pos⟩
        let nextQ : Fin Q_u.length := ⟨next, Nat.lt_of_lt_of_eq nextFin.isLt hQ_len.symm⟩
        obtain ⟨hbd_nextP, hP_next0⟩ := hBlockP nextQ 0 (by have := hmPos nextQ; omega)
        have hWrapMod : (offOf i.val + (m + r'.val) + 1) % M = offOf next := by
          rw [hsum_eq]
          by_cases hi1 : i.val + 1 < (usOf u).length
          · have heq_next : next = i.val + 1 := Nat.mod_eq_of_lt hi1
            rw [← heq_next]
            exact Nat.mod_eq_of_lt (by omega)
          · have hi1_eq : i.val + 1 = (usOf u).length := by omega
            have hnext0 : next = 0 := by
              dsimp only [next]; rw [hi1_eq, Nat.mod_self]
            have hoff_full : offOf (i.val + 1) = M := by
              dsimp only [offOf]
              have hlenL : L_len.length = (usOf u).length := by simp [L_len]
              rw [hi1_eq, ← hlenL, List.take_length, hM_eq]
            rw [hoff_full, Nat.mod_self, hnext0]
            simp [offOf]
        
        have hP1_val : P_rim[(offOf i.val + (m + r'.val) + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hbd0)) =
            (1 - α₁) • m_B + α₁ • c_L := by
          have hidx_eq : P_rim[(offOf i.val + (m + r'.val) + 1) % M]'
              (Nat.mod_lt _ (Nat.zero_lt_of_lt hbd0)) =
              P_rim[offOf next + 0]'hbd_nextP := by
            congr 1
          rw [hidx_eq]
          have hnext_prev : (nextQ.val + Q_u.length - 1) % Q_u.length = i.val := by
            dsimp only [nextQ, next]
            rw [hQ_len]
            exact hPrevOfNext i.val (usOf u).length hk_pos i.isLt
          have hg0 : (g_prim nextQ)[0]? = some c_L := by
            have htot0 : 0 < (g_prim nextQ).length := by
              rw [hg_prim_len]; have := hmPos nextQ; omega
            dsimp only [g_prim] at htot0 ⊢
            rw [List.getElem?_eq_getElem htot0, Option.some.injEq]
            rw [List.getElem_append_left (by simp; exact hmPos nextQ)]
            simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast,
              Nat.cast_zero, zero_div, sub_zero, one_smul, zero_smul, add_zero]
            have hA_next : Q_u[(nextQ.val + Q_u.length - 1) % Q_u.length]'(Nat.mod_lt _ hQ_pos) = B := by
              dsimp only [B]; congr 1
            have hB_next : Q_u[nextQ.val]'nextQ.isLt = C := rfl
            rw [hA_next, hB_next]
          rw [hg0] at hP_next0
          rw [hOfGetElem? hbd_nextP hP_next0]
          have hα₁_one : α₁ = 1 := by
            dsimp only [α₁]; rw [hr1_eq, div_self hm_ne0]
          rw [hα₁_one]; simp
        
        have hm_next_pos : 0 < 2 * (wChainOf u ((usOf u)[nextFin.val]'nextFin.isLt) b).length := by
          have := (hChainLen nextFin).1; omega
        have hbd_nextC := hBlockC_bd nextFin 0 hm_next_pos
        have hC_next0 := hBlockC nextFin 0 hm_next_pos
        have hEv := hEvalAt (offOf i.val + (m + r'.val)) hbd0
        rw [hP0_val, hP1_val] at hEv
        rw [hEv, hC0]
        congr 2
        have hmod1_cyc : (offOf i.val + (m + r'.val) + 1) % cyc_lid.length = offOf next + 0 := by
          rw [← hLenP, hWrapMod, Nat.add_zero]
        have hcyc_idx : cyc_lid[(offOf i.val + (m + r'.val) + 1) % cyc_lid.length]'
            (Nat.mod_lt _ (Nat.zero_lt_of_lt (Nat.lt_of_lt_of_eq hbd0 hLenP))) =
            cyc_lid[offOf next + 0]'hbd_nextC := by
          congr 1
        rw [hcyc_idx]
        have ht0_next : 0 < (tChainOf u ((usOf u)[nextFin.val]'nextFin.isLt) b).length := by
          have h := (hChainLen nextFin); omega
        have htL_i : (tChainOf u ((usOf u)[i.val]'i.isLt) b).length - 1 <
            (tChainOf u ((usOf u)[i.val]'i.isLt) b).length := by
          rw [ht_def]; omega
        have hFirstNext := (hFullRimProps nextFin).2.2.2.1 ht0_next
        have hLastI := (hFullRimProps i).2.2.2.2 htL_i
        have hNextEq : ((fc1cSdEquiv K').symm (cyc_lid[offOf next + 0]'hbd_nextC)).1 =
            zhTetFinset ((tChainOf u ((usOf u)[nextFin.val]'nextFin.isLt) b)[0]'ht0_next) := by
          dsimp only at hC_next0 hFirstNext
          rw [hFirstNext] at hC_next0
          exact (Option.some.inj hC_next0).symm
        have h2m_eq : m + r'.val + 1 = 2 * (wChainOf u ((usOf u)[i.val]'i.isLt) b).length := by
          rw [hm_def]; omega
        have hLastEq : fullRim[m + r'.val + 1]'hm1 =
            zhTetFinset ((tChainOf u ((usOf u)[i.val]'i.isLt) b)[
              (tChainOf u ((usOf u)[i.val]'i.isLt) b).length - 1]'htL_i) := by
          change fullRim[2 * (wChainOf u ((usOf u)[i.val]'i.isLt) b).length]? = _ at hLastI
          rw [← h2m_eq] at hLastI
          exact hOfGetElem? hm1 hLastI
        rw [hNextEq, ← hCornerTet i htL_i ht0_next, ← hLastEq]
    exact ⟨hPart1, hPart2⟩

  
  obtain ⟨hCupDet, hCupDisj, hCupCover, hCupCont, hCupAffAndBary, hCupCore, hCupWalls⟩ :=
    fc1c_cup_cone_tets_and_wall_affinity (vMap u) (pFund u) vMap (usOf u) Q_u
      (fun v => tChainOf u v b) (fun v => wChainOf u v b) hQ_len lidTris2D Ψ_lid
      hus3 hus_nd hv_ne hv_inj hChainLen hCornerTet
      hSecDet hSecDisj hSecInter hSecGauge hCoreDom
      hLidProps hLidDisj hLidCover hLidRimSegs

  obtain ⟨hCupInj, hCupImgHalf, hCupImgLid, hCupTies⟩ :=
    fc1c_cup_bijection_and_tie_invariants K' ι_K' σ'_side N₂ tris₂ vMap pFund sh₁ sh₂
      usOf shOf u b (fun v => tChainOf u v b) (fun v => wChainOf u v b)
      cyc_lid lidTris2D Φ_star
      hTwoSided hPerGeom hStarSys hFlagUniq hEdgeChains_u hCornerTet
      hDisk_lid hCyc_lid hCyc_map hBary_img hBary_inj
      hLidCover
      ⟨hLenP, hPhiInj, hPhiImg, hPhiBdry, fun d hd => (hLidTriProps d hd).2.2.2, hPhiRim⟩
      hCupCover
      (fun T hT => ⟨hCupDet T hT, (hCupAffAndBary T hT).2⟩)
      hCupCore hCupWalls

  let Ψ_cup := fc1cwCupMap (vMap u) (pFund u) vMap (usOf u) Q_u
    (fun v => tChainOf u v b) (fun v => wChainOf u v b) Ψ_lid
  let cupTets := fc1cwCupTets (pFund u) Q_u mOf lidTris2D
  refine ⟨Ψ_cup, cupTets, hCupDet, hCupDisj, hCupCover, hCupCont, hCupInj,
    fun T hT => (hCupAffAndBary T hT).1,
    hCupImgHalf, hCupImgLid, hCupCore, ?_, hCupTies⟩
  intro i _hlen
  exact hCupWalls i


theorem fc1c_box_clipped_pa_chart_of_periodic_cones : ∀ {n_amb : ℕ} (F_neg F_pos : R3 → (Fin n_amb → ℝ)) (tets_neg tets_pos : List Tet3),
      let B_slab_neg := closedBox3 (BraidClosure.mkR3 (-1 / 2) (-1 / 2) (-1 / 2))
        (BraidClosure.mkR3 (-1 / 8) (1 / 2) (1 / 2))
      let B_slab_pos := closedBox3 (BraidClosure.mkR3 (1 / 8) (-1 / 2) (-1 / 2))
        (BraidClosure.mkR3 (1 / 2) (1 / 2) (1 / 2))
      ContinuousOn F_neg fc1cBStd →
      (∀ T ∈ tets_neg, 0 < tetDet T) →
      (∀ i j : Fin tets_neg.length, i ≠ j →
        Disjoint (interior (polyCellSet (tetCell (tets_neg[i.val]'i.isLt))))
                 (interior (polyCellSet (tetCell (tets_neg[j.val]'j.isLt))))) →
      (∀ u ∈ fc1cBStd, ∃ T ∈ tets_neg, u ∈ polyCellSet (tetCell T)) →
      (∀ T ∈ tets_neg, ∃ A : R3 →ᵃ[ℝ] (Fin n_amb → ℝ),
        Set.EqOn F_neg A (fc1cBStd ∩ polyCellSet (tetCell T))) →
      ContinuousOn F_pos fc1cBStd →
      (∀ T ∈ tets_pos, 0 < tetDet T) →
      (∀ i j : Fin tets_pos.length, i ≠ j →
        Disjoint (interior (polyCellSet (tetCell (tets_pos[i.val]'i.isLt))))
                 (interior (polyCellSet (tetCell (tets_pos[j.val]'j.isLt))))) →
      (∀ u ∈ fc1cBStd, ∃ T ∈ tets_pos, u ∈ polyCellSet (tetCell T)) →
      (∀ T ∈ tets_pos, ∃ A : R3 →ᵃ[ℝ] (Fin n_amb → ℝ),
        Set.EqOn F_pos A (fc1cBStd ∩ polyCellSet (tetCell T))) →
      IsZHChartPAOn B_slab_neg (F_neg ∘ fc1cAffNeg) ∧
      IsZHChartPAOn B_slab_pos (F_pos ∘ fc1cAffPos) :=
by
  intro n_amb F_neg F_pos tets_neg tets_pos B_slab_neg B_slab_pos
    hCont_neg _hDet_neg hDisj_neg hCover_neg hAff_neg
    hCont_pos _hDet_pos hDisj_pos hCover_pos hAff_pos
  have hMkR3_0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := by
    intro a b c; simp [BraidClosure.mkR3]
  have hMkR3_1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := by
    intro a b c; simp [BraidClosure.mkR3]
  have hMkR3_2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := by
    intro a b c; simp [BraidClosure.mkR3]
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hInnerMkR3 : ∀ (c₀ c₁ c₂ : ℝ) (x : R3),
      inner ℝ (BraidClosure.mkR3 c₀ c₁ c₂) x = c₀ * x 0 + c₁ * x 1 + c₂ * x 2 := by
    intro c₀ c₁ c₂ x
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [BraidClosure.mkR3]
    ring
  have hBoxPolyCellSet : ∀ a b : R3,
      polyCellSet (boxPolyCell a b) = closedBox3 a b := by
    intro a b
    ext x
    change (∀ p ∈ boxPolyCell a b, inner ℝ p.1 x ≤ p.2) ↔
      (∀ i : Fin 3, a i ≤ x i ∧ x i ≤ b i)
    simp only [boxPolyCell, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
    rw [hInnerMkR3, hInnerMkR3, hInnerMkR3, hInnerMkR3, hInnerMkR3, hInnerMkR3]
    constructor
    · rintro ⟨hb0, ha0, hb1, ha1, hb2, ha2⟩ i
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        exact ⟨by linarith, by linarith⟩
    · intro h
      have h0 := h 0; have h1 := h 1; have h2 := h 2
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hAppendCell : ∀ H₁ H₂ : PolyCell3,
      polyCellSet (H₁ ++ H₂) = polyCellSet H₁ ∩ polyCellSet H₂ := by
    intro H₁ H₂
    ext x
    change (∀ p ∈ H₁ ++ H₂, inner ℝ p.1 x ≤ p.2) ↔
      (∀ p ∈ H₁, inner ℝ p.1 x ≤ p.2) ∧ (∀ p ∈ H₂, inner ℝ p.1 x ≤ p.2)
    simp only [List.mem_append]
    exact ⟨fun h => ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩,
      fun ⟨h1, h2⟩ p hp => hp.elim (h1 p) (h2 p)⟩
  have hClosedCell : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    have hEq : polyCellSet H = ⋂ p ∈ H, {x : R3 | inner ℝ p.1 x ≤ p.2} := by
      ext x; simp [polyCellSet]
    rw [hEq]
    exact isClosed_biInter fun p _ =>
      isClosed_le (continuous_const.inner continuous_id) continuous_const
  have hClosedUnion : ∀ L : List PolyCell3,
      IsClosed {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} := by
    intro L
    induction L with
    | nil =>
      have hEq : {x : R3 | ∃ H ∈ ([] : List PolyCell3), x ∈ polyCellSet H} = ∅ := by
        ext x; simp
      rw [hEq]; exact isClosed_empty
    | cons H rest ih =>
      have hEq : {x : R3 | ∃ H' ∈ H :: rest, x ∈ polyCellSet H'} =
          polyCellSet H ∪ {x : R3 | ∃ H' ∈ rest, x ∈ polyCellSet H'} := by
        ext x
        constructor
        · rintro ⟨H', hmem, hx⟩
          rcases List.mem_cons.mp hmem with rfl | hrest
          · exact Or.inl hx
          · exact Or.inr ⟨H', hrest, hx⟩
        · rintro (hx | ⟨H', hrest, hx⟩)
          · exact ⟨H, by simp, hx⟩
          · exact ⟨H', by simp [hrest], hx⟩
      rw [hEq]
      exact (hClosedCell H).union ih
  have hOpenBox : ∀ a b : R3, IsOpen (openBox3 a b) := by
    intro a b
    have hEq : openBox3 a b = ⋂ i : Fin 3, {x : R3 | a i < x i ∧ x i < b i} := by
      ext x; simp [openBox3]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i =>
      (isOpen_lt continuous_const (hCont_coord i)).inter
        (isOpen_lt (hCont_coord i) continuous_const)
  have hBoxClosure : ∀ a b : R3, (∀ i : Fin 3, a i < b i) →
      closedBox3 a b ⊆ closure (openBox3 a b) := by
    intro a b hab u hu
    rw [Metric.mem_closure_iff]
    intro ε hε
    let c_mid : R3 := (1 / 2 : ℝ) • (a + b)
    have hcmid : ∀ i : Fin 3, a i < c_mid i ∧ c_mid i < b i := by
      intro i
      have hci : c_mid i = (1 / 2 : ℝ) * (a i + b i) := by
        simp [c_mid, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring
      rw [hci]
      have hi := hab i
      exact ⟨by linarith, by linarith⟩
    let D : ℝ := 2 * (‖u - c_mid‖ + 1)
    have hnorm_nn : 0 ≤ ‖u - c_mid‖ := norm_nonneg _
    have hD_pos : 0 < D := by dsimp [D]; linarith
    let θ : ℝ := min (1 / 2 : ℝ) (ε / D)
    have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos hε hD_pos)
    have hθ_half : θ ≤ 1 / 2 := min_le_left _ _
    have hθ_div : θ ≤ ε / D := min_le_right _ _
    have hθD : θ * D ≤ ε := (le_div_iff₀ hD_pos).mp hθ_div
    have h1θ_pos : 0 < 1 - θ := by linarith
    let y : R3 := (1 - θ) • u + θ • c_mid
    refine ⟨y, ?_, ?_⟩
    · intro i
      have hyi : y i = (1 - θ) * u i + θ * c_mid i := by
        simp [y, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [hyi]
      obtain ⟨hua, hub⟩ := hu i
      obtain ⟨hca, hcb⟩ := hcmid i
      have hlo1 : (1 - θ) * a i ≤ (1 - θ) * u i :=
        mul_le_mul_of_nonneg_left hua (le_of_lt h1θ_pos)
      have hlo2 : θ * a i < θ * c_mid i :=
        mul_lt_mul_of_pos_left hca hθ_pos
      have hhi1 : (1 - θ) * u i ≤ (1 - θ) * b i :=
        mul_le_mul_of_nonneg_left hub (le_of_lt h1θ_pos)
      have hhi2 : θ * c_mid i < θ * b i :=
        mul_lt_mul_of_pos_left hcb hθ_pos
      exact ⟨by linarith, by linarith⟩
    · have hsub : u - y = θ • (u - c_mid) := by
        ext i
        simp [y, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (le_of_lt hθ_pos)]
      have hstrict : θ * ‖u - c_mid‖ < θ * (‖u - c_mid‖ + 1) := by linarith
      dsimp [D] at hθD
      linarith
  have hEmptyIntUnion : ∀ {A B : Set R3},
      IsClosed A → interior A = ∅ → interior B = ∅ → interior (A ∪ B) = ∅ := by
    intro A B hClA hIntA hIntB
    have hDiffSubB : interior (A ∪ B) \ A ⊆ B := by
      intro x ⟨hxU, hnxA⟩
      rcases interior_subset hxU with hxA | hxB
      · exact absurd hxA hnxA
      · exact hxB
    have hDiffEmpty : interior (A ∪ B) \ A ⊆ ∅ := by
      rw [← hIntB]
      exact interior_maximal hDiffSubB (isOpen_interior.sdiff hClA)
    have hSubA : interior (A ∪ B) ⊆ A := by
      intro x hxU
      by_contra hnxA
      exact hDiffEmpty ⟨hxU, hnxA⟩
    have hSubEmpty : interior (A ∪ B) ⊆ ∅ := by
      rw [← hIntA]
      exact interior_maximal hSubA isOpen_interior
    exact Set.subset_empty_iff.mp hSubEmpty
  have hEmptyIntList : ∀ L : List PolyCell3,
      (∀ H ∈ L, interior (polyCellSet H) = ∅) →
      interior {x : R3 | ∃ H ∈ L, x ∈ polyCellSet H} = ∅ := by
    intro L
    induction L with
    | nil =>
      intro _
      have hEq : {x : R3 | ∃ H ∈ ([] : List PolyCell3), x ∈ polyCellSet H} = ∅ := by
        ext x; simp
      rw [hEq, interior_empty]
    | cons H rest ih =>
      intro hL
      have hEq : {x : R3 | ∃ H' ∈ H :: rest, x ∈ polyCellSet H'} =
          polyCellSet H ∪ {x : R3 | ∃ H' ∈ rest, x ∈ polyCellSet H'} := by
        ext x
        constructor
        · rintro ⟨H', hmem, hx⟩
          rcases List.mem_cons.mp hmem with rfl | hrest
          · exact Or.inl hx
          · exact Or.inr ⟨H', hrest, hx⟩
        · rintro (hx | ⟨H', hrest, hx⟩)
          · exact ⟨H, by simp, hx⟩
          · exact ⟨H', by simp [hrest], hx⟩
      rw [hEq]
      exact hEmptyIntUnion (hClosedCell H) (hL H (by simp))
        (ih (fun H' hH' => hL H' (by simp [hH'])))
  have hStdPA : ∀ (F : R3 → (Fin n_amb → ℝ)) (tets : List Tet3),
      ContinuousOn F fc1cBStd →
      (∀ i j : Fin tets.length, i ≠ j →
        Disjoint (interior (polyCellSet (tetCell (tets[i.val]'i.isLt))))
                 (interior (polyCellSet (tetCell (tets[j.val]'j.isLt))))) →
      (∀ u ∈ fc1cBStd, ∃ T ∈ tets, u ∈ polyCellSet (tetCell T)) →
      (∀ T ∈ tets, ∃ A : R3 →ᵃ[ℝ] (Fin n_amb → ℝ),
        Set.EqOn F A (fc1cBStd ∩ polyCellSet (tetCell T))) →
      IsZHChartPAOn fc1cBStd F := by
    intro F tets hCont hDisj hCover hAff
    let a_std : R3 := BraidClosure.mkR3 0 (-1 / 2) (-1 / 2)
    let b_std : R3 := BraidClosure.mkR3 1 (1 / 2) (1 / 2)
    have hab_std : ∀ i : Fin 3, a_std i < b_std i := by
      intro i
      fin_cases i
      · simp [a_std, b_std, hMkR3_0]
      · simp [a_std, b_std, hMkR3_1]; norm_num
      · simp [a_std, b_std, hMkR3_2]; norm_num
    let clipCell : Tet3 → PolyCell3 := fun T => boxPolyCell a_std b_std ++ tetCell T
    have hClipSet : ∀ T : Tet3,
        polyCellSet (clipCell T) = fc1cBStd ∩ polyCellSet (tetCell T) := by
      intro T
      dsimp only [clipCell]
      rw [hAppendCell, hBoxPolyCellSet]
      rfl
    let rawCells : List PolyCell3 := tets.map clipCell
    let isGood : PolyCell3 → Bool := fun H =>
      @decide ((interior (polyCellSet H)).Nonempty) (Classical.propDecidable _)
    let goodCells : List PolyCell3 := rawCells.filter isGood
    let badCells : List PolyCell3 := rawCells.filter (fun H => !isGood H)
    let R_disj : PolyCell3 → PolyCell3 → Prop := fun H₁ H₂ =>
      Disjoint (interior (polyCellSet H₁)) (interior (polyCellSet H₂))
    have hPairRaw : List.Pairwise R_disj rawCells := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      have hi_t : i < tets.length := by simpa [rawCells] using hi
      have hj_t : j < tets.length := by simpa [rawCells] using hj
      have hne : (⟨i, hi_t⟩ : Fin tets.length) ≠ ⟨j, hj_t⟩ :=
        fun heq => Nat.ne_of_lt hij (congrArg (fun k : Fin tets.length => k.val) heq)
      have h1 : interior (polyCellSet (rawCells[i]'hi)) ⊆
          interior (polyCellSet (tetCell (tets[i]'hi_t))) := by
        simp only [rawCells, List.getElem_map]
        refine interior_mono ?_
        rw [hClipSet]
        exact Set.inter_subset_right
      have h2 : interior (polyCellSet (rawCells[j]'hj)) ⊆
          interior (polyCellSet (tetCell (tets[j]'hj_t))) := by
        simp only [rawCells, List.getElem_map]
        refine interior_mono ?_
        rw [hClipSet]
        exact Set.inter_subset_right
      exact Disjoint.mono h1 h2 (hDisj ⟨i, hi_t⟩ ⟨j, hj_t⟩ hne)
    have hPairGood : List.Pairwise R_disj goodCells :=
      List.Pairwise.filter isGood hPairRaw
    have hGoodNonempty : ∀ H ∈ goodCells, (interior (polyCellSet H)).Nonempty := by
      intro H hH
      have hg : isGood H = true := (List.mem_filter.mp hH).2
      dsimp only [isGood] at hg
      exact @of_decide_eq_true _ (Classical.propDecidable _) hg
    have hGoodDisj : ∀ i j : Fin goodCells.length, i ≠ j →
        Disjoint (interior (polyCellSet goodCells[i]))
                 (interior (polyCellSet goodCells[j])) := by
      intro i j hij
      rcases lt_trichotomy i.val j.val with hlt | heq | hgt
      · simpa using List.pairwise_iff_getElem.mp hPairGood i.val j.val i.isLt j.isLt hlt
      · exact absurd (Fin.ext heq) hij
      · simpa using (List.pairwise_iff_getElem.mp hPairGood j.val i.val j.isLt i.isLt hgt).symm
    have hBadEmpty : interior {x : R3 | ∃ H ∈ badCells, x ∈ polyCellSet H} = ∅ := by
      refine hEmptyIntList badCells (fun H hH => ?_)
      have hb : (!isGood H) = true := (List.mem_filter.mp hH).2
      have hfalse : isGood H = false := by cases h : isGood H <;> simp_all
      have hnot : ¬ (interior (polyCellSet H)).Nonempty := by
        intro hne
        have htrue : isGood H = true := by
          dsimp only [isGood]
          exact @decide_eq_true _ (Classical.propDecidable _) hne
        rw [htrue] at hfalse
        contradiction
      exact Set.not_nonempty_iff_eq_empty.mp hnot
    let O_std : Set R3 := openBox3 a_std b_std
    let F_good : Set R3 := {x : R3 | ∃ H ∈ goodCells, x ∈ polyCellSet H}
    let F_bad : Set R3 := {x : R3 | ∃ H ∈ badCells, x ∈ polyCellSet H}
    have hO_sub_B : O_std ⊆ fc1cBStd :=
      fun _ hx i => ⟨le_of_lt (hx i).1, le_of_lt (hx i).2⟩
    have hB_sub_union : fc1cBStd ⊆ F_good ∪ F_bad := by
      intro u hu
      obtain ⟨T, hT, huT⟩ := hCover u hu
      have hmem_raw : clipCell T ∈ rawCells := List.mem_map.mpr ⟨T, hT, rfl⟩
      have hu_clip : u ∈ polyCellSet (clipCell T) := by
        rw [hClipSet]; exact ⟨hu, huT⟩
      cases hg : isGood (clipCell T)
      · right
        exact ⟨clipCell T, List.mem_filter.mpr ⟨hmem_raw, by simp [hg]⟩, hu_clip⟩
      · left
        exact ⟨clipCell T, List.mem_filter.mpr ⟨hmem_raw, hg⟩, hu_clip⟩
    have hO_diff_bad : O_std \ F_good ⊆ F_bad := by
      intro x ⟨hxO, hnxG⟩
      rcases hB_sub_union (hO_sub_B hxO) with hxG | hxB
      · exact absurd hxG hnxG
      · exact hxB
    have hO_diff_empty : O_std \ F_good ⊆ ∅ := by
      rw [← hBadEmpty]
      exact interior_maximal hO_diff_bad ((hOpenBox a_std b_std).sdiff (hClosedUnion goodCells))
    have hO_sub_good : O_std ⊆ F_good := by
      intro x hxO
      by_contra hnxG
      exact hO_diff_empty ⟨hxO, hnxG⟩
    have hB_sub_good : fc1cBStd ⊆ F_good :=
      (hBoxClosure a_std b_std hab_std).trans
        (closure_minimal hO_sub_good (hClosedUnion goodCells))
    have hGood_sub_B : F_good ⊆ fc1cBStd := by
      rintro x ⟨H, hH, hxH⟩
      have hH_raw : H ∈ rawCells := (List.mem_filter.mp hH).1
      obtain ⟨T, _, rfl⟩ := List.mem_map.mp hH_raw
      rw [hClipSet] at hxH
      exact hxH.1
    have hB_eq_good : fc1cBStd = F_good :=
      Set.Subset.antisymm hB_sub_good hGood_sub_B
    refine ⟨hCont, goodCells, ⟨hGoodNonempty, hGoodDisj, hB_eq_good⟩, fun H hH => ?_⟩
    have hH_raw : H ∈ rawCells := (List.mem_filter.mp hH).1
    obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hH_raw
    obtain ⟨A, hA⟩ := hAff T hT
    refine ⟨A, ?_⟩
    rw [hClipSet]
    exact hA
  have hPullbackPA : ∀ (F : R3 → (Fin n_amb → ℝ)) (D : Set R3)
      (M : R3 →ᵃ[ℝ] R3) (M_inv : R3 → R3),
      IsZHChartPAOn fc1cBStd F →
      Continuous M_inv →
      (∀ x : R3, M_inv (M x) = x) →
      (∀ u : R3, M (M_inv u) = u) →
      M ⁻¹' fc1cBStd = D →
      IsZHChartPAOn D (F ∘ M) := by
    intro F D M M_inv ⟨hContF, cells, hPart, hAffF⟩ hContMinv hLeft hRight hPreD
    have hContM : Continuous M := M.continuous_of_finiteDimensional
    have hM_decomp : ∀ x : R3, M x = M.linear x + M 0 := by
      intro x
      have h := M.map_vadd 0 x
      simpa [vadd_eq_add] using h
    have hPlanePre : ∀ (p : R3 × ℝ) (x : R3),
        inner ℝ (pullbackPlane3 M p).1 x ≤ (pullbackPlane3 M p).2 ↔
          inner ℝ p.1 (M x) ≤ p.2 := by
      intro p x
      dsimp only [pullbackPlane3]
      rw [LinearMap.adjoint_inner_left M.linear x p.1, hM_decomp x, inner_add_right]
      exact ⟨fun h => by linarith, fun h => by linarith⟩
    have hCellPre : ∀ H : PolyCell3,
        polyCellSet (H.map (pullbackPlane3 M)) = M ⁻¹' polyCellSet H := by
      intro H
      ext x
      change (∀ q ∈ H.map (pullbackPlane3 M), inner ℝ q.1 x ≤ q.2) ↔
        (∀ p ∈ H, inner ℝ p.1 (M x) ≤ p.2)
      simp only [List.mem_map]
      constructor
      · intro h p hp
        exact (hPlanePre p x).mp (h (pullbackPlane3 M p) ⟨p, hp, rfl⟩)
      · rintro h _ ⟨p, hp, rfl⟩
        exact (hPlanePre p x).mpr (h p hp)
    let eM : R3 ≃ₜ R3 := {
      toFun := M
      invFun := M_inv
      left_inv := hLeft
      right_inv := hRight
      continuous_toFun := hContM
      continuous_invFun := hContMinv
    }
    have hIntPre : ∀ H : PolyCell3,
        interior (polyCellSet (H.map (pullbackPlane3 M))) =
          M ⁻¹' interior (polyCellSet H) := by
      intro H
      rw [hCellPre H]
      exact (eM.preimage_interior (polyCellSet H)).symm
    let cells_D : List PolyCell3 := cells.map (fun H => H.map (pullbackPlane3 M))
    have hMapsM : Set.MapsTo M D fc1cBStd := by
      intro x hx
      rw [← hPreD] at hx
      exact hx
    have hContFM : ContinuousOn (F ∘ M) D :=
      hContF.comp hContM.continuousOn hMapsM
    have hNonemptyD : ∀ H' ∈ cells_D, (interior (polyCellSet H')).Nonempty := by
      intro H' hH'
      obtain ⟨H, hH, rfl⟩ := List.mem_map.mp hH'
      obtain ⟨u₀, hu₀⟩ := hPart.1 H hH
      refine ⟨M_inv u₀, ?_⟩
      rw [hIntPre H, Set.mem_preimage, hRight u₀]
      exact hu₀
    have hDisjD : ∀ i j : Fin cells_D.length, i ≠ j →
        Disjoint (interior (polyCellSet cells_D[i]))
                 (interior (polyCellSet cells_D[j])) := by
      intro i j hij
      have hi_c : i.val < cells.length := by simpa [cells_D] using i.isLt
      have hj_c : j.val < cells.length := by simpa [cells_D] using j.isLt
      let i' : Fin cells.length := ⟨i.val, hi_c⟩
      let j' : Fin cells.length := ⟨j.val, hj_c⟩
      have hne : i' ≠ j' :=
        fun heq => hij (Fin.ext (congrArg (fun k : Fin cells.length => k.val) heq))
      have hci : cells_D[i] = (cells[i']).map (pullbackPlane3 M) := by
        simp [cells_D, i']
      have hcj : cells_D[j] = (cells[j']).map (pullbackPlane3 M) := by
        simp [cells_D, j']
      rw [hci, hcj, hIntPre, hIntPre]
      exact (hPart.2.1 i' j' hne).preimage M
    have hCoverD : D = {x : R3 | ∃ H' ∈ cells_D, x ∈ polyCellSet H'} := by
      ext x
      rw [← hPreD]
      change M x ∈ fc1cBStd ↔ ∃ H' ∈ cells_D, x ∈ polyCellSet H'
      rw [hPart.2.2]
      simp only [cells_D, List.mem_map]
      constructor
      · rintro ⟨H, hH, hxH⟩
        refine ⟨H.map (pullbackPlane3 M), ⟨H, hH, rfl⟩, ?_⟩
        rw [hCellPre H]
        exact hxH
      · rintro ⟨_, ⟨H, hH, rfl⟩, hxH⟩
        rw [hCellPre H] at hxH
        exact ⟨H, hH, hxH⟩
    refine ⟨hContFM, cells_D, ⟨hNonemptyD, hDisjD, hCoverD⟩, fun H' hH' => ?_⟩
    obtain ⟨H, hH, rfl⟩ := List.mem_map.mp hH'
    obtain ⟨A, hA⟩ := hAffF H hH
    refine ⟨A.comp M, ?_⟩
    intro x hx
    rw [hCellPre H, Set.mem_preimage] at hx
    change F (M x) = A (M x)
    exact hA hx
  let fc1cAffNegInv : R3 → R3 := fun u =>
    BraidClosure.mkR3 (-1 / 2 + (3 / 8 : ℝ) * u 0) (u 1) (u 2)
  let fc1cAffPosInv : R3 → R3 := fun u =>
    BraidClosure.mkR3 (1 / 2 - (3 / 8 : ℝ) * u 0) (u 1) (u 2)
  have hContNegInv : Continuous fc1cAffNegInv := by
    change Continuous (fun u : R3 =>
      WithLp.toLp 2 (fun i : Fin 3 =>
        if i.val = 0 then -1 / 2 + (3 / 8 : ℝ) * u 0 else if i.val = 1 then u 1 else u 2))
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · dsimp; exact continuous_const.add (continuous_const.mul (hCont_coord 0))
    · dsimp; exact hCont_coord 1
    · dsimp; exact hCont_coord 2
  have hContPosInv : Continuous fc1cAffPosInv := by
    change Continuous (fun u : R3 =>
      WithLp.toLp 2 (fun i : Fin 3 =>
        if i.val = 0 then 1 / 2 - (3 / 8 : ℝ) * u 0 else if i.val = 1 then u 1 else u 2))
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · dsimp; exact continuous_const.sub (continuous_const.mul (hCont_coord 0))
    · dsimp; exact hCont_coord 1
    · dsimp; exact hCont_coord 2
  have hAffNeg_eq : ∀ x : R3,
      fc1cAffNeg x = BraidClosure.mkR3 ((4 + 8 * x 0) / 3) (x 1) (x 2) := fun _ => rfl
  have hAffPos_eq : ∀ x : R3,
      fc1cAffPos x = BraidClosure.mkR3 ((4 - 8 * x 0) / 3) (x 1) (x 2) := fun _ => rfl
  have hLeftNeg : ∀ x : R3, fc1cAffNegInv (fc1cAffNeg x) = x := by
    intro x; rw [hAffNeg_eq]
    ext i; fin_cases i <;> simp [fc1cAffNegInv, BraidClosure.mkR3]; ring
  have hRightNeg : ∀ u : R3, fc1cAffNeg (fc1cAffNegInv u) = u := by
    intro u; rw [hAffNeg_eq]
    ext i; fin_cases i <;> simp [fc1cAffNegInv, BraidClosure.mkR3]; ring
  have hLeftPos : ∀ x : R3, fc1cAffPosInv (fc1cAffPos x) = x := by
    intro x; rw [hAffPos_eq]
    ext i; fin_cases i <;> simp [fc1cAffPosInv, BraidClosure.mkR3]; ring
  have hRightPos : ∀ u : R3, fc1cAffPos (fc1cAffPosInv u) = u := by
    intro u; rw [hAffPos_eq]
    ext i; fin_cases i <;> simp [fc1cAffPosInv, BraidClosure.mkR3]; ring
  have hPreNeg : fc1cAffNeg ⁻¹' fc1cBStd = B_slab_neg := by
    ext x
    change (∀ i : Fin 3,
        (BraidClosure.mkR3 0 (-1 / 2) (-1 / 2)) i ≤ (fc1cAffNeg x) i ∧
          (fc1cAffNeg x) i ≤ (BraidClosure.mkR3 1 (1 / 2) (1 / 2)) i) ↔
      (∀ i : Fin 3,
        (BraidClosure.mkR3 (-1 / 2) (-1 / 2) (-1 / 2)) i ≤ x i ∧
          x i ≤ (BraidClosure.mkR3 (-1 / 8) (1 / 2) (1 / 2)) i)
    constructor
    · intro h i
      have h0 := h 0; have h1 := h 1; have h2 := h 2
      simp only [hAffNeg_eq, hMkR3_0, hMkR3_1, hMkR3_2] at h0 h1 h2
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        hMkR3_0, hMkR3_1, hMkR3_2] <;> exact ⟨by linarith, by linarith⟩
    · intro h i
      have h0 := h 0; have h1 := h 1; have h2 := h 2
      simp only [hMkR3_0, hMkR3_1, hMkR3_2] at h0 h1 h2
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        hAffNeg_eq, hMkR3_0, hMkR3_1, hMkR3_2] <;> exact ⟨by linarith, by linarith⟩
  have hPrePos : fc1cAffPos ⁻¹' fc1cBStd = B_slab_pos := by
    ext x
    change (∀ i : Fin 3,
        (BraidClosure.mkR3 0 (-1 / 2) (-1 / 2)) i ≤ (fc1cAffPos x) i ∧
          (fc1cAffPos x) i ≤ (BraidClosure.mkR3 1 (1 / 2) (1 / 2)) i) ↔
      (∀ i : Fin 3,
        (BraidClosure.mkR3 (1 / 8) (-1 / 2) (-1 / 2)) i ≤ x i ∧
          x i ≤ (BraidClosure.mkR3 (1 / 2) (1 / 2) (1 / 2)) i)
    constructor
    · intro h i
      have h0 := h 0; have h1 := h 1; have h2 := h 2
      simp only [hAffPos_eq, hMkR3_0, hMkR3_1, hMkR3_2] at h0 h1 h2
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        hMkR3_0, hMkR3_1, hMkR3_2] <;> exact ⟨by linarith, by linarith⟩
    · intro h i
      have h0 := h 0; have h1 := h 1; have h2 := h 2
      simp only [hMkR3_0, hMkR3_1, hMkR3_2] at h0 h1 h2
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        hAffPos_eq, hMkR3_0, hMkR3_1, hMkR3_2] <;> exact ⟨by linarith, by linarith⟩
  exact ⟨hPullbackPA F_neg B_slab_neg fc1cAffNeg fc1cAffNegInv
      (hStdPA F_neg tets_neg hCont_neg hDisj_neg hCover_neg hAff_neg)
      hContNegInv hLeftNeg hRightNeg hPreNeg,
    hPullbackPA F_pos B_slab_pos fc1cAffPos fc1cAffPosInv
      (hStdPA F_pos tets_pos hCont_pos hDisj_pos hCover_pos hAff_pos)
      hContPosInv hLeftPos hRightPos hPrePos⟩

