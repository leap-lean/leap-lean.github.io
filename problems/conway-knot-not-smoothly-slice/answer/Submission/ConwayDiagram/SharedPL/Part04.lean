import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part03

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem convex_disk_param_collinear_ear_median_split : ∀ (N : ℕ) (tris : List (Finset (Fin N))) (cyc : List (Fin N))
      (Q : List (ℝ × ℝ)) (i : Fin cyc.length) (f₀ : Finset (Fin N))
      (lam : ℝ) (hQLen : Q.length = cyc.length),
      let M : ℕ := cyc.length
      let Q_sub : List (ℝ × ℝ) := Q.take i.val ++ Q.drop (i.val + 1)
      let cyc_sub : List (Fin N) := cyc.take i.val ++ cyc.drop (i.val + 1)
      let q_prev : ℝ × ℝ := Q[(i.val + M - 1) % M]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hQLen.symm)
      let q_cur : ℝ × ℝ := Q[i.val]'(Nat.lt_of_lt_of_eq i.isLt hQLen.symm)
      let q_next : ℝ × ℝ := Q[(i.val + 1) % M]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hQLen.symm)
      let C : Set (ℝ × ℝ) := convexHull ℝ {q : ℝ × ℝ | q ∈ Q}
      let C_sub : Set (ℝ × ℝ) := convexHull ℝ {q : ℝ × ℝ | q ∈ Q_sub}
      IsCombDisk2 N tris →
      IsBdryCycleWalk2 N tris cyc →
      IsWeakConvexCCW Q →
      IsEarPeel N tris cyc i f₀ →
      lam ∈ Set.Ioo (0 : ℝ) 1 →
      q_cur = (1 - lam) • q_prev + lam • q_next →
      C_sub = C →
      polyEdgeSet2D Q_sub = polyEdgeSet2D Q →
      ∀ (pTris' : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (Φ' : ℝ × ℝ → (Fin N → ℝ)),
        ConvexDiskParamData N (tris.erase f₀) cyc_sub Q_sub pTris' Φ' →
        ∃ (pTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (Φ : ℝ × ℝ → (Fin N → ℝ)),
          ConvexDiskParamData N tris cyc Q pTris Φ :=
by
  classical
  have hTriBary : ∀ (a b c : ℝ × ℝ), 0 < det2D (b - a) (c - a) →
      let D := det2D (b - a) (c - a)
      let β : ℝ × ℝ → ℝ := fun p => det2D (p - a) (c - a) / D
      let γ : ℝ × ℝ → ℝ := fun p => det2D (b - a) (p - a) / D
      let α : ℝ × ℝ → ℝ := fun p => 1 - β p - γ p
      (∀ p : ℝ × ℝ, p = α p • a + β p • b + γ p • c) ∧
      (∀ (w₁ w₂ w₃ : ℝ), w₁ + w₂ + w₃ = 1 →
        let p := w₁ • a + w₂ • b + w₃ • c
        α p = w₁ ∧ β p = w₂ ∧ γ p = w₃) ∧
      (∀ p : ℝ × ℝ, p ∈ triHull2D (a, b, c) ↔ 0 ≤ α p ∧ 0 ≤ β p ∧ 0 ≤ γ p) ∧
      (∀ p : ℝ × ℝ, p ∈ interior (triHull2D (a, b, c)) ↔ 0 < α p ∧ 0 < β p ∧ 0 < γ p) := by
    intro a b c hD D β γ α
    have hD_ne : D ≠ 0 := ne_of_gt hD
    have hRec : ∀ p : ℝ × ℝ, p = α p • a + β p • b + γ p • c := by
      intro p
      ext
      · dsimp only [α, β, γ]
        have hEqD : D = (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) := rfl
        unfold det2D
        simp only [Prod.smul_fst, Prod.fst_add, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
        field_simp [hD_ne]
        rw [hEqD]
        ring
      · dsimp only [α, β, γ]
        have hEqD : D = (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) := rfl
        unfold det2D
        simp only [Prod.smul_snd, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
        field_simp [hD_ne]
        rw [hEqD]
        ring
    have hUniq : ∀ (w₁ w₂ w₃ : ℝ), w₁ + w₂ + w₃ = 1 →
        let p := w₁ • a + w₂ • b + w₃ • c
        α p = w₁ ∧ β p = w₂ ∧ γ p = w₃ := by
      intro w₁ w₂ w₃ hw p
      have hw₁ : w₁ = 1 - w₂ - w₃ := by linarith
      have hβ : β p = w₂ := by
        have hdet : det2D (p - a) (c - a) = w₂ * D := by
          dsimp only [p, D, det2D]
          rw [hw₁]
          simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
            Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
          ring
        dsimp only [β]
        rw [hdet, mul_div_cancel_right₀ w₂ hD_ne]
      have hγ : γ p = w₃ := by
        have hdet : det2D (b - a) (p - a) = w₃ * D := by
          dsimp only [p, D, det2D]
          rw [hw₁]
          simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
            Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
          ring
        dsimp only [γ]
        rw [hdet, mul_div_cancel_right₀ w₃ hD_ne]
      refine ⟨?_, hβ, hγ⟩
      dsimp only [α]
      rw [hβ, hγ, hw₁]
    have hHull : ∀ p : ℝ × ℝ, p ∈ triHull2D (a, b, c) ↔ 0 ≤ α p ∧ 0 ≤ β p ∧ 0 ≤ γ p := by
      intro p
      constructor
      · intro hp
        let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 ≤ α q ∧ 0 ≤ β q ∧ 0 ≤ γ q}
        have hSub : ({a, b, c} : Set (ℝ × ℝ)) ⊆ S := by
          intro q hq
          rcases hq with hqa | hqb | hqc
          · rw [hqa]
            have h := hUniq 1 0 0 (by ring)
            dsimp only at h
            have hp0 : (1 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • c = a := by simp
            rw [hp0] at h
            exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2]⟩
          · rw [hqb]
            have h := hUniq 0 1 0 (by ring)
            dsimp only at h
            have hp0 : (0 : ℝ) • a + (1 : ℝ) • b + (0 : ℝ) • c = b := by simp
            rw [hp0] at h
            exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2]⟩
          · rw [hqc]
            have h := hUniq 0 0 1 (by ring)
            dsimp only at h
            have hp0 : (0 : ℝ) • a + (0 : ℝ) • b + (1 : ℝ) • c = c := by simp
            rw [hp0] at h
            exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2]⟩
        have hConv : Convex ℝ S := by
          intro x hx y hy u v hu hv huv
          have hx_eq := hRec x
          have hy_eq := hRec y
          have hcomb : u • x + v • y =
              (u * α x + v * α y) • a + (u * β x + v * β y) • b + (u * γ x + v * γ y) • c := by
            nth_rw 1 [hx_eq, hy_eq]
            ext <;> simp [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
          have hw_sum : (u * α x + v * α y) + (u * β x + v * β y) + (u * γ x + v * γ y) = 1 := by
            have h1 : α x + β x + γ x = 1 := by dsimp only [α]; ring
            have h2 : α y + β y + γ y = 1 := by dsimp only [α]; ring
            calc (u * α x + v * α y) + (u * β x + v * β y) + (u * γ x + v * γ y)
                = u * (α x + β x + γ x) + v * (α y + β y + γ y) := by ring
              _ = u * 1 + v * 1 := by rw [h1, h2]
              _ = 1 := by linarith
          have hU := hUniq _ _ _ hw_sum
          rw [← hcomb] at hU
          rcases hx with ⟨hx1, hx2, hx3⟩
          rcases hy with ⟨hy1, hy2, hy3⟩
          refine ⟨?_, ?_, ?_⟩
          · rw [hU.1]; exact add_nonneg (mul_nonneg hu hx1) (mul_nonneg hv hy1)
          · rw [hU.2.1]; exact add_nonneg (mul_nonneg hu hx2) (mul_nonneg hv hy2)
          · rw [hU.2.2]; exact add_nonneg (mul_nonneg hu hx3) (mul_nonneg hv hy3)
        exact convexHull_min hSub hConv hp
      · rintro ⟨hα, hβ, hγ⟩
        have ha_mem : a ∈ triHull2D (a, b, c) := subset_convexHull ℝ _ (by simp)
        have hb_mem : b ∈ triHull2D (a, b, c) := subset_convexHull ℝ _ (by simp)
        have hc_mem : c ∈ triHull2D (a, b, c) := subset_convexHull ℝ _ (by simp)
        have hsum : α p + β p + γ p = 1 := by dsimp only [α]; ring
        rw [hRec p]
        by_cases hs0 : β p + γ p = 0
        · have hβ0 : β p = 0 := by linarith
          have hγ0 : γ p = 0 := by linarith
          have hα1 : α p = 1 := by linarith
          rw [hα1, hβ0, hγ0]
          simpa using ha_mem
        · have hs_pos : 0 < β p + γ p := lt_of_le_of_ne (add_nonneg hβ hγ) (Ne.symm hs0)
          have hs_ne : β p + γ p ≠ 0 := ne_of_gt hs_pos
          let q := (β p / (β p + γ p)) • b + (γ p / (β p + γ p)) • c
          have hq_mem : q ∈ triHull2D (a, b, c) :=
            (convex_convexHull ℝ _ ) hb_mem hc_mem
              (div_nonneg hβ (le_of_lt hs_pos))
              (div_nonneg hγ (le_of_lt hs_pos))
              (by rw [← add_div, div_self hs_ne])
          have hp_eq : α p • a + β p • b + γ p • c = α p • a + (β p + γ p) • q := by
            dsimp only [q]
            ext <;> simp [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp [hs_ne] <;> ring
          rw [hp_eq]
          exact (convex_convexHull ℝ _) ha_mem hq_mem hα (le_of_lt hs_pos) (by linarith)
    refine ⟨hRec, hUniq, hHull, ?_⟩
    intro p
    have hCont_β : Continuous β := by
      change Continuous (fun q : ℝ × ℝ =>
        ((q.1 - a.1) * (c.2 - a.2) - (q.2 - a.2) * (c.1 - a.1)) / D)
      exact ((((continuous_fst.sub continuous_const).mul continuous_const).sub
        ((continuous_snd.sub continuous_const).mul continuous_const)).div_const D)
    have hCont_γ : Continuous γ := by
      change Continuous (fun q : ℝ × ℝ =>
        ((b.1 - a.1) * (q.2 - a.2) - (b.2 - a.2) * (q.1 - a.1)) / D)
      exact ((((continuous_const.mul (continuous_snd.sub continuous_const))).sub
        (continuous_const.mul (continuous_fst.sub continuous_const))).div_const D)
    have hCont_α : Continuous α := (continuous_const.sub hCont_β).sub hCont_γ
    constructor
    · intro hp_int
      have hpos1 : 0 < α p := by
        let g₁ : ℝ → ℝ × ℝ := fun t => (α p - 2 * t) • a + (β p + t) • b + (γ p + t) • c
        have hg₁_cont : Continuous g₁ := by
          refine (((continuous_const.sub (continuous_const.mul continuous_id)).smul continuous_const).add
            ((continuous_const.add continuous_id).smul continuous_const)).add
            ((continuous_const.add continuous_id).smul continuous_const)
        have hg₁_0 : g₁ 0 = p := by
          dsimp only [g₁]
          simp only [mul_zero, sub_zero, add_zero]
          exact (hRec p).symm
        have hOpen1 : IsOpen (g₁ ⁻¹' interior (triHull2D (a, b, c))) :=
          isOpen_interior.preimage hg₁_cont
        have h0_mem : (0 : ℝ) ∈ g₁ ⁻¹' interior (triHull2D (a, b, c)) := by
          change g₁ 0 ∈ interior (triHull2D (a, b, c))
          rwa [hg₁_0]
        obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp hOpen1 0 h0_mem
        have hInBall : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
          linarith
        have hMemHull : g₁ (ε / 2) ∈ triHull2D (a, b, c) := interior_subset (hBall hInBall)
        have hw_sum : (α p - 2 * (ε / 2)) + (β p + ε / 2) + (γ p + ε / 2) = 1 := by
          dsimp only [α]; ring
        have hU := (hUniq _ _ _ hw_sum).1
        have hGe := (hHull (g₁ (ε / 2))).mp hMemHull
        dsimp only [g₁] at hGe
        rw [hU] at hGe
        linarith [hGe.1]
      have hpos2 : 0 < β p := by
        let g₂ : ℝ → ℝ × ℝ := fun t => (α p + t) • a + (β p - 2 * t) • b + (γ p + t) • c
        have hg₂_cont : Continuous g₂ := by
          refine (((continuous_const.add continuous_id).smul continuous_const).add
            ((continuous_const.sub (continuous_const.mul continuous_id)).smul continuous_const)).add
            ((continuous_const.add continuous_id).smul continuous_const)
        have hg₂_0 : g₂ 0 = p := by
          dsimp only [g₂]
          simp only [mul_zero, sub_zero, add_zero]
          exact (hRec p).symm
        obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp (isOpen_interior.preimage hg₂_cont) 0
          (show g₂ 0 ∈ interior (triHull2D (a, b, c)) by rwa [hg₂_0])
        have hInBall : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
          linarith
        have hMemHull : g₂ (ε / 2) ∈ triHull2D (a, b, c) := interior_subset (hBall hInBall)
        have hw_sum : (α p + ε / 2) + (β p - 2 * (ε / 2)) + (γ p + ε / 2) = 1 := by
          dsimp only [α]; ring
        have hU := (hUniq _ _ _ hw_sum).2.1
        have hGe := (hHull (g₂ (ε / 2))).mp hMemHull
        dsimp only [g₂] at hGe
        rw [hU] at hGe
        linarith [hGe.2.1]
      have hpos3 : 0 < γ p := by
        let g₃ : ℝ → ℝ × ℝ := fun t => (α p + t) • a + (β p + t) • b + (γ p - 2 * t) • c
        have hg₃_cont : Continuous g₃ := by
          refine (((continuous_const.add continuous_id).smul continuous_const).add
            ((continuous_const.add continuous_id).smul continuous_const)).add
            ((continuous_const.sub (continuous_const.mul continuous_id)).smul continuous_const)
        have hg₃_0 : g₃ 0 = p := by
          dsimp only [g₃]
          simp only [mul_zero, sub_zero, add_zero]
          exact (hRec p).symm
        obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp (isOpen_interior.preimage hg₃_cont) 0
          (show g₃ 0 ∈ interior (triHull2D (a, b, c)) by rwa [hg₃_0])
        have hInBall : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
          linarith
        have hMemHull : g₃ (ε / 2) ∈ triHull2D (a, b, c) := interior_subset (hBall hInBall)
        have hw_sum : (α p + ε / 2) + (β p + ε / 2) + (γ p - 2 * (ε / 2)) = 1 := by
          dsimp only [α]; ring
        have hU := (hUniq _ _ _ hw_sum).2.2
        have hGe := (hHull (g₃ (ε / 2))).mp hMemHull
        dsimp only [g₃] at hGe
        rw [hU] at hGe
        linarith [hGe.2.2]
      exact ⟨hpos1, hpos2, hpos3⟩
    · intro hp_pos
      let U : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < α q ∧ 0 < β q ∧ 0 < γ q}
      have hOpenU : IsOpen U :=
        (isOpen_lt continuous_const hCont_α).inter
          ((isOpen_lt continuous_const hCont_β).inter (isOpen_lt continuous_const hCont_γ))
      have hSubU : U ⊆ triHull2D (a, b, c) := fun q hq =>
        (hHull q).mpr ⟨le_of_lt hq.1, le_of_lt hq.2.1, le_of_lt hq.2.2⟩
      exact interior_maximal hSubU hOpenU hp_pos

  have hS3 : ∀ (N : ℕ) (tris : List (Finset (Fin N))) (cyc : List (Fin N))
       (i : Fin cyc.length) (f₀ : Finset (Fin N)),
      let M : ℕ := cyc.length
      let b_prev : Fin N := cyc[(i.val + M - 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
      let b_cur : Fin N := cyc[i.val]'i.isLt
      let b_next : Fin N := cyc[(i.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
      let tris' : List (Finset (Fin N)) := tris.erase f₀
      IsCombDisk2 N tris →
      IsBdryCycleWalk2 N tris cyc →
      IsEarPeel N tris cyc i f₀ →
      b_prev ≠ b_cur ∧ b_cur ≠ b_next ∧ b_prev ≠ b_next ∧
      (∀ w ∈ surf2Carrier N tris',
        w ∈ surf2BdryCarrier N tris ↔
          (w ∈ surf2BdryCarrier N tris' ∧ ¬ (0 < w b_prev ∧ 0 < w b_next))) ∧
      (∀ w ∈ simplexCarrier N f₀,
        w ∈ surf2BdryCarrier N tris ↔ (w b_next = 0 ∨ w b_prev = 0)) := by
    intro N tris cyc i f₀ M b_prev b_cur b_next tris' _hDisk hWalk hEar
    have hM4 : 4 ≤ M := hEar.1
    have hi_lt : i.val < M := i.isLt
    have hPrevMod : (i.val + M - 1) % M = if i.val = 0 then M - 1 else i.val - 1 := by
      by_cases h0 : i.val = 0
      · simp only [h0, ↓reduceIte, zero_add]
        exact Nat.mod_eq_of_lt (by omega)
      · simp only [h0, ↓reduceIte]
        rw [show i.val + M - 1 = (i.val - 1) + M by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
    have hSuccMod : ∀ {n x : ℕ}, 1 ≤ n → x < n → (x + 1) % n = if x + 1 = n then 0 else x + 1 := by
      intro n x _ hx
      by_cases h : x + 1 = n
      · simp only [h, ↓reduceIte, Nat.mod_self]
      · simp only [h, ↓reduceIte]; exact Nat.mod_eq_of_lt (by omega)
    have hip_lt : (i.val + M - 1) % M < M := Nat.mod_lt _ (by omega)
    have hin_lt : (i.val + 1) % M < M := Nat.mod_lt _ (by omega)
    have hip_ne_i : (i.val + M - 1) % M ≠ i.val := by
      rw [hPrevMod]; split_ifs <;> omega
    have hi_ne_in : i.val ≠ (i.val + 1) % M := by
      rw [hSuccMod (by omega) hi_lt]; split_ifs <;> omega
    have hip_ne_in : (i.val + M - 1) % M ≠ (i.val + 1) % M := by
      rw [hPrevMod, hSuccMod (by omega) hi_lt]; split_ifs <;> omega
    have hip_succ : ((i.val + M - 1) % M + 1) % M = i.val := by
      rw [hSuccMod (by omega) hip_lt, hPrevMod]; split_ifs <;> omega
    have hb_pc : b_prev ≠ b_cur := fun h =>
      hip_ne_i ((List.Nodup.getElem_inj_iff hWalk.2.1).mp h)
    have hb_cn : b_cur ≠ b_next := fun h =>
      hi_ne_in ((List.Nodup.getElem_inj_iff hWalk.2.1).mp h)
    have hb_pn : b_prev ≠ b_next := fun h =>
      hip_ne_in ((List.Nodup.getElem_inj_iff hWalk.2.1).mp h)
    rcases hEar with ⟨_, hf₀_mem, hf₀_eq, hb_cur_not_vert, he_ch_not_bdry,
      _, _, _, _, _, hBdryEdges_eq⟩
    let e_prev : Finset (Fin N) := {b_prev, b_cur}
    let e_cur : Finset (Fin N) := {b_cur, b_next}
    let e_ch : Finset (Fin N) := {b_prev, b_next}
    change f₀ = {b_prev, b_cur, b_next} at hf₀_eq
    change b_cur ∉ surf2Verts N tris' at hb_cur_not_vert
    change e_ch ∉ surf2BdryEdges N tris at he_ch_not_bdry
    change surf2BdryEdges N tris' =
      (((surf2BdryEdges N tris).erase e_prev).erase e_cur) ∪ {e_ch} at hBdryEdges_eq
    have he_prev_bdry : e_prev ∈ surf2BdryEdges N tris := by
      have h := hWalk.2.2.2 ⟨(i.val + M - 1) % M, hip_lt⟩
      change ({b_prev, cyc[((i.val + M - 1) % M + 1) % cyc.length]'(Nat.mod_lt _ (by omega))} :
        Finset (Fin N)) ∈ surf2BdryEdges N tris at h
      have hIdx : cyc[((i.val + M - 1) % M + 1) % cyc.length]'(Nat.mod_lt _ (by omega)) = b_cur := by
        dsimp only [b_cur]
        congr 1
      rwa [hIdx] at h
    have he_cur_bdry : e_cur ∈ surf2BdryEdges N tris := hWalk.2.2.2 i
    have he_ch_bdry' : e_ch ∈ surf2BdryEdges N tris' := by
      rw [hBdryEdges_eq]
      exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
    have hNotBothPos : ∀ (e : Finset (Fin N)) (w : Fin N → ℝ),
        e ∈ surf2BdryEdges N tris → w ∈ simplexCarrier N e →
        ¬ (0 < w b_prev ∧ 0 < w b_next) := by
      rintro e w he_bdry hw ⟨hpos_p, hpos_n⟩
      have he_card : e.card = 2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he_bdry).1).2.1
      have hbp_in : b_prev ∈ e := by
        by_contra hnot
        linarith [hw.2.2 b_prev hnot]
      have hbn_in : b_next ∈ e := by
        by_contra hnot
        linarith [hw.2.2 b_next hnot]
      have hsub : e_ch ⊆ e := by
        intro x hx
        simp only [e_ch, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hcard_ch : e_ch.card = 2 := Finset.card_pair hb_pn
      have heq : e_ch = e := Finset.eq_of_subset_of_card_le hsub (by omega)
      exact he_ch_not_bdry (heq ▸ he_bdry)
    refine ⟨hb_pc, hb_cn, hb_pn, ?_, ?_⟩
    · intro w hw_car
      rcases hw_car with ⟨f', hf'_mem, hwf'⟩
      have hw_cur0 : w b_cur = 0 := by
        refine hwf'.2.2 b_cur (fun h_in => hb_cur_not_vert ?_)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, f', hf'_mem, h_in⟩
      constructor
      · intro hw_bdry
        rcases hw_bdry with ⟨e, he_bdry, hwe⟩
        have hnb := hNotBothPos e w he_bdry hwe
        refine ⟨?_, hnb⟩
        by_cases he1 : e = e_prev
        · refine ⟨e_ch, he_ch_bdry', hwe.1, hwe.2.1, ?_⟩
          intro j hj
          by_cases hjc : j = b_cur
          · rwa [hjc]
          · refine hwe.2.2 j (fun hje => ?_)
            rw [he1] at hje
            simp only [e_prev, Finset.mem_insert, Finset.mem_singleton] at hje
            rcases hje with rfl | rfl
            · exact hj (by simp [e_ch])
            · exact hjc rfl
        · by_cases he2 : e = e_cur
          · refine ⟨e_ch, he_ch_bdry', hwe.1, hwe.2.1, ?_⟩
            intro j hj
            by_cases hjc : j = b_cur
            · rwa [hjc]
            · refine hwe.2.2 j (fun hje => ?_)
              rw [he2] at hje
              simp only [e_cur, Finset.mem_insert, Finset.mem_singleton] at hje
              rcases hje with rfl | rfl
              · exact hjc rfl
              · exact hj (by simp [e_ch])
          · refine ⟨e, ?_, hwe⟩
            rw [hBdryEdges_eq]
            exact Finset.mem_union_left _
              (Finset.mem_erase.mpr ⟨he2, Finset.mem_erase.mpr ⟨he1, he_bdry⟩⟩)
      · rintro ⟨⟨e', he'_bdry, hwe'⟩, hnb⟩
        rw [hBdryEdges_eq, Finset.mem_union, Finset.mem_singleton] at he'_bdry
        rcases he'_bdry with he'_old | rfl
        · have he_orig : e' ∈ surf2BdryEdges N tris :=
            Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he'_old)
          exact ⟨e', he_orig, hwe'⟩
        · have h0_or : w b_prev = 0 ∨ w b_next = 0 := by
            by_contra hnot
            push Not at hnot
            exact hnb ⟨lt_of_le_of_ne (hwe'.1 b_prev) hnot.1.symm,
              lt_of_le_of_ne (hwe'.1 b_next) hnot.2.symm⟩
          rcases h0_or with hp0 | hn0
          · refine ⟨e_cur, he_cur_bdry, hwe'.1, hwe'.2.1, ?_⟩
            intro j hj
            by_cases hjp : j = b_prev
            · rwa [hjp]
            · refine hwe'.2.2 j (fun hje => ?_)
              simp only [e_ch, Finset.mem_insert, Finset.mem_singleton] at hje
              rcases hje with rfl | rfl
              · exact hjp rfl
              · exact hj (by simp [e_cur])
          · refine ⟨e_prev, he_prev_bdry, hwe'.1, hwe'.2.1, ?_⟩
            intro j hj
            by_cases hjn : j = b_next
            · rwa [hjn]
            · refine hwe'.2.2 j (fun hje => ?_)
              simp only [e_ch, Finset.mem_insert, Finset.mem_singleton] at hje
              rcases hje with rfl | rfl
              · exact hj (by simp [e_prev])
              · exact hjn rfl
    · intro w hwf₀
      constructor
      · rintro ⟨e, he_bdry, hwe⟩
        have hnb := hNotBothPos e w he_bdry hwe
        by_contra hnot
        push Not at hnot
        exact hnb ⟨lt_of_le_of_ne (hwf₀.1 b_prev) hnot.2.symm,
          lt_of_le_of_ne (hwf₀.1 b_next) hnot.1.symm⟩
      · rintro (hn0 | hp0)
        · refine ⟨e_prev, he_prev_bdry, hwf₀.1, hwf₀.2.1, ?_⟩
          intro j hj
          by_cases hjn : j = b_next
          · rwa [hjn]
          · refine hwf₀.2.2 j (fun hjf => ?_)
            rw [hf₀_eq] at hjf
            simp only [Finset.mem_insert, Finset.mem_singleton] at hjf
            rcases hjf with rfl | rfl | rfl
            · exact hj (by simp [e_prev])
            · exact hj (by simp [e_prev])
            · exact hjn rfl
        · refine ⟨e_cur, he_cur_bdry, hwf₀.1, hwf₀.2.1, ?_⟩
          intro j hj
          by_cases hjp : j = b_prev
          · rwa [hjp]
          · refine hwf₀.2.2 j (fun hjf => ?_)
            rw [hf₀_eq] at hjf
            simp only [Finset.mem_insert, Finset.mem_singleton] at hjf
            rcases hjf with rfl | rfl | rfl
            · exact hjp rfl
            · exact hj (by simp [e_cur])
            · exact hj (by simp [e_cur])

  have hS2 : ∀ (N : ℕ) (b_prev b_cur b_next : Fin N) (q_prev q_cur q_next u₀ : ℝ × ℝ)
       (lam : ℝ) (A₀ : (ℝ × ℝ) →ᵃ[ℝ] (Fin N → ℝ)),
      let m₀ : ℝ × ℝ := (1 / 2 : ℝ) • (q_cur + u₀)
      let T_std : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := (q_prev, q_next, u₀)
      let t₁ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := (q_prev, q_cur, m₀)
      let t₂ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := (q_cur, q_next, m₀)
      let t₃ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := (q_next, u₀, m₀)
      let t₄ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := (u₀, q_prev, m₀)
      b_prev ≠ b_cur → b_cur ≠ b_next → b_prev ≠ b_next →
      lam ∈ Set.Ioo (0 : ℝ) 1 →
      0 < det2D (q_next - q_prev) (u₀ - q_prev) →
      q_cur = (1 - lam) • q_prev + lam • q_next →
      A₀ q_prev = stdSimplexVert N b_prev →
      A₀ q_next = stdSimplexVert N b_next →
      ∃ (ψ : ℝ × ℝ → ℝ × ℝ) (Φ_loc : ℝ × ℝ → (Fin N → ℝ))
        (A₁ A₂ A₃ A₄ : (ℝ × ℝ) →ᵃ[ℝ] (Fin N → ℝ)),
        triHull2D T_std = (triHull2D t₁ ∪ triHull2D t₂) ∪ (triHull2D t₃ ∪ triHull2D t₄) ∧
        Set.EqOn Φ_loc A₁ (triHull2D t₁) ∧
        Set.EqOn Φ_loc A₂ (triHull2D t₂) ∧
        Set.EqOn Φ_loc A₃ (triHull2D t₃) ∧
        Set.EqOn Φ_loc A₄ (triHull2D t₄) ∧
        Set.BijOn Φ_loc (triHull2D t₁ ∪ triHull2D t₂)
          (simplexCarrier N ({b_prev, b_cur, b_next} : Finset (Fin N))) ∧
        Set.BijOn ψ (triHull2D t₃ ∪ triHull2D t₄) (triHull2D T_std) ∧
        (∀ p ∈ triHull2D t₃ ∪ triHull2D t₄, Φ_loc p = A₀ (ψ p)) ∧
        (∀ p ∈ segment ℝ q_next u₀ ∪ segment ℝ u₀ q_prev,
          p ∈ triHull2D t₃ ∪ triHull2D t₄ ∧ ψ p = p ∧ Φ_loc p = A₀ p) ∧
        (∀ p ∈ triHull2D t₁ ∪ triHull2D t₂,
          (Φ_loc p b_cur = 0 → p ∈ triHull2D t₃ ∪ triHull2D t₄) ∧
          ((Φ_loc p b_next = 0 ∨ Φ_loc p b_prev = 0) ↔
            p ∈ segment ℝ q_prev q_cur ∪ segment ℝ q_cur q_next)) ∧
        (∀ α ∈ Set.Icc (0 : ℝ) 1,
          Φ_loc ((1 - α) • q_prev + α • q_cur) =
            (1 - α) • stdSimplexVert N b_prev + α • stdSimplexVert N b_cur ∧
          Φ_loc ((1 - α) • q_cur + α • q_next) =
            (1 - α) • stdSimplexVert N b_cur + α • stdSimplexVert N b_next) := by
    intro N b_prev b_cur b_next q_prev q_cur q_next u₀ lam A₀
      m₀ T_std t₁ t₂ t₃ t₄
      hb_pc hb_cn hb_pn hLam hD₀ hQcur hAq_prev hAq_next
    rcases hLam with ⟨hlam0, hlam1⟩
    have hlam_ne : lam ≠ 0 := ne_of_gt hlam0
    have h1lam0 : 0 < 1 - lam := by linarith
    have h1lam_ne : 1 - lam ≠ 0 := ne_of_gt h1lam0
    set D₀ : ℝ := det2D (q_next - q_prev) (u₀ - q_prev)
    have hD₀_ne : D₀ ≠ 0 := ne_of_gt hD₀
    obtain ⟨hRec0, hUniq0, hHull0, _⟩ := hTriBary q_prev q_next u₀ hD₀
    have hDet1 : 0 < det2D (t₁.2.1 - t₁.1) (t₁.2.2 - t₁.1) := by
      have hEq : det2D (t₁.2.1 - t₁.1) (t₁.2.2 - t₁.1) = (lam / 2) * D₀ := by
        dsimp only [t₁, m₀, D₀, det2D]
        rw [hQcur]
        simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
          Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
        ring
      rw [hEq]; exact mul_pos (by linarith) hD₀
    have hDet2 : 0 < det2D (t₂.2.1 - t₂.1) (t₂.2.2 - t₂.1) := by
      have hEq : det2D (t₂.2.1 - t₂.1) (t₂.2.2 - t₂.1) = ((1 - lam) / 2) * D₀ := by
        dsimp only [t₂, m₀, D₀, det2D]
        rw [hQcur]
        simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
          Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
        ring
      rw [hEq]; exact mul_pos (by linarith) hD₀
    have hDet3 : 0 < det2D (t₃.2.1 - t₃.1) (t₃.2.2 - t₃.1) := by
      have hEq : det2D (t₃.2.1 - t₃.1) (t₃.2.2 - t₃.1) = ((1 - lam) / 2) * D₀ := by
        dsimp only [t₃, m₀, D₀, det2D]
        rw [hQcur]
        simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
          Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
        ring
      rw [hEq]; exact mul_pos (by linarith) hD₀
    have hDet4 : 0 < det2D (t₄.2.1 - t₄.1) (t₄.2.2 - t₄.1) := by
      have hEq : det2D (t₄.2.1 - t₄.1) (t₄.2.2 - t₄.1) = (lam / 2) * D₀ := by
        dsimp only [t₄, m₀, D₀, det2D]
        rw [hQcur]
        simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
          Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
        ring
      rw [hEq]; exact mul_pos (by linarith) hD₀
    obtain ⟨_, hUniq1, hHull1, _⟩ := hTriBary q_prev q_cur m₀ hDet1
    obtain ⟨_, hUniq2, hHull2, _⟩ := hTriBary q_cur q_next m₀ hDet2
    obtain ⟨_, hUniq3, hHull3, _⟩ := hTriBary q_next u₀ m₀ hDet3
    obtain ⟨_, hUniq4, hHull4, _⟩ := hTriBary u₀ q_prev m₀ hDet4

    let fstA : (ℝ × ℝ) →ᵃ[ℝ] ℝ := (LinearMap.fst ℝ ℝ ℝ).toAffineMap
    let sndA : (ℝ × ℝ) →ᵃ[ℝ] ℝ := (LinearMap.snd ℝ ℝ ℝ).toAffineMap
    let cstR : ℝ → ((ℝ × ℝ) →ᵃ[ℝ] ℝ) := AffineMap.const ℝ (ℝ × ℝ)
    let β₀ : (ℝ × ℝ) →ᵃ[ℝ] ℝ :=
      ((u₀.2 - q_prev.2) / D₀) • (fstA - cstR q_prev.1) -
      ((u₀.1 - q_prev.1) / D₀) • (sndA - cstR q_prev.2)
    let γ₀ : (ℝ × ℝ) →ᵃ[ℝ] ℝ :=
      ((q_next.1 - q_prev.1) / D₀) • (sndA - cstR q_prev.2) -
      ((q_next.2 - q_prev.2) / D₀) • (fstA - cstR q_prev.1)
    let α₀ : (ℝ × ℝ) →ᵃ[ℝ] ℝ := cstR 1 - β₀ - γ₀
    have hβ₀_eq : ∀ p : ℝ × ℝ, β₀ p = det2D (p - q_prev) (u₀ - q_prev) / D₀ := by
      intro p
      simp [β₀, fstA, sndA, cstR, det2D]
      ring
    have hγ₀_eq : ∀ p : ℝ × ℝ, γ₀ p = det2D (q_next - q_prev) (p - q_prev) / D₀ := by
      intro p
      simp [γ₀, fstA, sndA, cstR, det2D]
      ring
    have hα₀_eq : ∀ p : ℝ × ℝ, α₀ p = 1 - β₀ p - γ₀ p := fun _ => rfl
    have hSum0 : ∀ p : ℝ × ℝ, α₀ p + β₀ p + γ₀ p = 1 := fun p => by
      rw [hα₀_eq p]; ring
    have hHull0' : ∀ p : ℝ × ℝ, p ∈ triHull2D T_std ↔ 0 ≤ α₀ p ∧ 0 ≤ β₀ p ∧ 0 ≤ γ₀ p := by
      intro p
      simpa only [hα₀_eq p, hβ₀_eq p, hγ₀_eq p] using hHull0 p
    have hRec0' : ∀ p : ℝ × ℝ, p = α₀ p • q_prev + β₀ p • q_next + γ₀ p • u₀ := by
      intro p
      simpa only [hα₀_eq p, hβ₀_eq p, hγ₀_eq p] using hRec0 p
    have hUniq0' : ∀ (w₁ w₂ w₃ : ℝ), w₁ + w₂ + w₃ = 1 →
        let p := w₁ • q_prev + w₂ • q_next + w₃ • u₀
        α₀ p = w₁ ∧ β₀ p = w₂ ∧ γ₀ p = w₃ := by
      intro w₁ w₂ w₃ hw
      simpa only [hα₀_eq, hβ₀_eq, hγ₀_eq] using hUniq0 w₁ w₂ w₃ hw

    let L_A : (ℝ × ℝ) →ᵃ[ℝ] ℝ := lam • α₀ - (1 - lam) • β₀
    let L_L : (ℝ × ℝ) →ᵃ[ℝ] ℝ := β₀ - lam • γ₀
    let L_R : (ℝ × ℝ) →ᵃ[ℝ] ℝ := α₀ - (1 - lam) • γ₀
    have hLA_eq : ∀ p, L_A p = lam * α₀ p - (1 - lam) * β₀ p := fun _ => rfl
    have hLL_eq : ∀ p, L_L p = β₀ p - lam * γ₀ p := fun _ => rfl
    have hLR_eq : ∀ p, L_R p = α₀ p - (1 - lam) * γ₀ p := fun _ => rfl
    have hSyz : ∀ p : ℝ × ℝ, L_A p = lam * L_R p - (1 - lam) * L_L p := fun p => by
      rw [hLA_eq, hLR_eq, hLL_eq]; ring

    let c₁₁ : (ℝ × ℝ) →ᵃ[ℝ] ℝ := (1 / lam) • L_A
    let c₁₂ : (ℝ × ℝ) →ᵃ[ℝ] ℝ := (1 / lam) • L_L
    let c₁₃ : (ℝ × ℝ) →ᵃ[ℝ] ℝ := (2 : ℝ) • γ₀
    let c₂₁ : (ℝ × ℝ) →ᵃ[ℝ] ℝ := (1 / (1 - lam)) • L_R
    let c₂₂ : (ℝ × ℝ) →ᵃ[ℝ] ℝ := (-1 / (1 - lam)) • L_A
    let c₂₃ : (ℝ × ℝ) →ᵃ[ℝ] ℝ := (2 : ℝ) • γ₀
    let c₃₁ : (ℝ × ℝ) →ᵃ[ℝ] ℝ := (-1 / (1 - lam)) • L_A
    let c₃₂ : (ℝ × ℝ) →ᵃ[ℝ] ℝ := (-1 / (1 - lam)) • L_R
    let c₃₃ : (ℝ × ℝ) →ᵃ[ℝ] ℝ := (2 / (1 - lam)) • α₀
    let c₄₁ : (ℝ × ℝ) →ᵃ[ℝ] ℝ := (-1 / lam) • L_L
    let c₄₂ : (ℝ × ℝ) →ᵃ[ℝ] ℝ := (1 / lam) • L_A
    let c₄₃ : (ℝ × ℝ) →ᵃ[ℝ] ℝ := (2 / lam) • β₀

    have hc1_eval : ∀ p, c₁₁ p = L_A p / lam ∧ c₁₂ p = L_L p / lam ∧ c₁₃ p = 2 * γ₀ p :=
      fun p => ⟨by change (1 / lam) * L_A p = _; ring, by change (1 / lam) * L_L p = _; ring, rfl⟩
    have hc2_eval : ∀ p, c₂₁ p = L_R p / (1 - lam) ∧ c₂₂ p = -L_A p / (1 - lam) ∧ c₂₃ p = 2 * γ₀ p :=
      fun p => ⟨by change (1 / (1 - lam)) * L_R p = _; ring,
        by change (-1 / (1 - lam)) * L_A p = _; ring, rfl⟩
    have hc3_eval : ∀ p, c₃₁ p = -L_A p / (1 - lam) ∧ c₃₂ p = -L_R p / (1 - lam) ∧
        c₃₃ p = 2 * α₀ p / (1 - lam) :=
      fun p => ⟨by change (-1 / (1 - lam)) * L_A p = _; ring,
        by change (-1 / (1 - lam)) * L_R p = _; ring,
        by change (2 / (1 - lam)) * α₀ p = _; ring⟩
    have hc4_eval : ∀ p, c₄₁ p = -L_L p / lam ∧ c₄₂ p = L_A p / lam ∧ c₄₃ p = 2 * β₀ p / lam :=
      fun p => ⟨by change (-1 / lam) * L_L p = _; ring,
        by change (1 / lam) * L_A p = _; ring,
        by change (2 / lam) * β₀ p = _; ring⟩

    have hc1_sum : ∀ p, c₁₁ p + c₁₂ p + c₁₃ p = 1 := fun p => by
      obtain ⟨e1, e2, e3⟩ := hc1_eval p
      rw [e1, e2, e3, hLA_eq, hLL_eq, hα₀_eq]; field_simp [hlam_ne]; ring
    have hc2_sum : ∀ p, c₂₁ p + c₂₂ p + c₂₃ p = 1 := fun p => by
      obtain ⟨e1, e2, e3⟩ := hc2_eval p
      rw [e1, e2, e3, hLA_eq, hLR_eq, hα₀_eq]; field_simp [h1lam_ne]; ring
    have hc3_sum : ∀ p, c₃₁ p + c₃₂ p + c₃₃ p = 1 := fun p => by
      obtain ⟨e1, e2, e3⟩ := hc3_eval p
      rw [e1, e2, e3, hLA_eq, hLR_eq, hα₀_eq]; field_simp [h1lam_ne]; ring
    have hc4_sum : ∀ p, c₄₁ p + c₄₂ p + c₄₃ p = 1 := fun p => by
      obtain ⟨e1, e2, e3⟩ := hc4_eval p
      rw [e1, e2, e3, hLA_eq, hLL_eq, hα₀_eq]; field_simp [hlam_ne]; ring

    have hc1_rec : ∀ p, p = c₁₁ p • q_prev + c₁₂ p • q_cur + c₁₃ p • m₀ := fun p => by
      obtain ⟨e1, e2, e3⟩ := hc1_eval p
      nth_rw 1 [hRec0' p]
      dsimp only [m₀]; rw [hQcur, e1, e2, e3, hLA_eq, hLL_eq]
      ext <;> simp [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp [hlam_ne] <;> ring
    have hc2_rec : ∀ p, p = c₂₁ p • q_cur + c₂₂ p • q_next + c₂₃ p • m₀ := fun p => by
      obtain ⟨e1, e2, e3⟩ := hc2_eval p
      nth_rw 1 [hRec0' p]
      dsimp only [m₀]; rw [hQcur, e1, e2, e3, hLA_eq, hLR_eq]
      ext <;> simp [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp [h1lam_ne] <;> ring
    have hc3_rec : ∀ p, p = c₃₁ p • q_next + c₃₂ p • u₀ + c₃₃ p • m₀ := fun p => by
      obtain ⟨e1, e2, e3⟩ := hc3_eval p
      nth_rw 1 [hRec0' p]
      dsimp only [m₀]; rw [hQcur, e1, e2, e3, hLA_eq, hLR_eq]
      ext <;> simp [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp [h1lam_ne] <;> ring
    have hc4_rec : ∀ p, p = c₄₁ p • u₀ + c₄₂ p • q_prev + c₄₃ p • m₀ := fun p => by
      obtain ⟨e1, e2, e3⟩ := hc4_eval p
      nth_rw 1 [hRec0' p]
      dsimp only [m₀]; rw [hQcur, e1, e2, e3, hLA_eq, hLL_eq]
      ext <;> simp [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp [hlam_ne] <;> ring

    have ht1_iff : ∀ p, p ∈ triHull2D t₁ ↔ p ∈ triHull2D T_std ∧ 0 ≤ L_A p ∧ 0 ≤ L_L p := by
      intro p
      have hU := hUniq1 (c₁₁ p) (c₁₂ p) (c₁₃ p) (hc1_sum p)
      dsimp only at hU
      rw [← hc1_rec p] at hU
      rw [hHull1 p]; dsimp only
      rw [hU.1, hU.2.1, hU.2.2, (hc1_eval p).1, (hc1_eval p).2.1, (hc1_eval p).2.2, hHull0' p]
      constructor
      · rintro ⟨hc1, hc2, hc3⟩
        have hLA : 0 ≤ L_A p := by
          have := mul_nonneg hc1 (le_of_lt hlam0)
          rwa [div_mul_cancel₀ _ hlam_ne] at this
        have hLL : 0 ≤ L_L p := by
          have := mul_nonneg hc2 (le_of_lt hlam0)
          rwa [div_mul_cancel₀ _ hlam_ne] at this
        have hγ : 0 ≤ γ₀ p := by linarith
        have hβ : 0 ≤ β₀ p := by
          have := hLL_eq p
          linarith [mul_nonneg (le_of_lt hlam0) hγ]
        have hα : 0 ≤ α₀ p := by
          have h1 : 0 ≤ lam * α₀ p := by
            have := hLA_eq p
            linarith [mul_nonneg (le_of_lt h1lam0) hβ]
          exact nonneg_of_mul_nonneg_right h1 hlam0
        exact ⟨⟨hα, hβ, hγ⟩, hLA, hLL⟩
      · rintro ⟨⟨_, _, hγ⟩, hLA, hLL⟩
        exact ⟨div_nonneg hLA (le_of_lt hlam0), div_nonneg hLL (le_of_lt hlam0), by linarith⟩

    have ht2_iff : ∀ p, p ∈ triHull2D t₂ ↔ p ∈ triHull2D T_std ∧ L_A p ≤ 0 ∧ 0 ≤ L_R p := by
      intro p
      have hU := hUniq2 (c₂₁ p) (c₂₂ p) (c₂₃ p) (hc2_sum p)
      dsimp only at hU
      rw [← hc2_rec p] at hU
      rw [hHull2 p]; dsimp only
      rw [hU.1, hU.2.1, hU.2.2, (hc2_eval p).1, (hc2_eval p).2.1, (hc2_eval p).2.2, hHull0' p]
      constructor
      · rintro ⟨hc1, hc2, hc3⟩
        have hLR : 0 ≤ L_R p := by
          have := mul_nonneg hc1 (le_of_lt h1lam0)
          rwa [div_mul_cancel₀ _ h1lam_ne] at this
        have hLA : L_A p ≤ 0 := by
          have := mul_nonneg hc2 (le_of_lt h1lam0)
          rw [div_mul_cancel₀ _ h1lam_ne] at this
          linarith
        have hγ : 0 ≤ γ₀ p := by linarith
        have hα : 0 ≤ α₀ p := by
          have := hLR_eq p
          linarith [mul_nonneg (le_of_lt h1lam0) hγ]
        have hβ : 0 ≤ β₀ p := by
          have h1 : 0 ≤ (1 - lam) * β₀ p := by
            have := hLA_eq p
            linarith [mul_nonneg (le_of_lt hlam0) hα]
          exact nonneg_of_mul_nonneg_right h1 h1lam0
        exact ⟨⟨hα, hβ, hγ⟩, hLA, hLR⟩
      · rintro ⟨⟨_, _, hγ⟩, hLA, hLR⟩
        exact ⟨div_nonneg hLR (le_of_lt h1lam0), div_nonneg (by linarith) (le_of_lt h1lam0), by linarith⟩

    have ht3_iff : ∀ p, p ∈ triHull2D t₃ ↔ p ∈ triHull2D T_std ∧ L_A p ≤ 0 ∧ L_R p ≤ 0 := by
      intro p
      have hU := hUniq3 (c₃₁ p) (c₃₂ p) (c₃₃ p) (hc3_sum p)
      dsimp only at hU
      rw [← hc3_rec p] at hU
      rw [hHull3 p]; dsimp only
      rw [hU.1, hU.2.1, hU.2.2, (hc3_eval p).1, (hc3_eval p).2.1, (hc3_eval p).2.2, hHull0' p]
      constructor
      · rintro ⟨hc1, hc2, hc3⟩
        have hLA : L_A p ≤ 0 := by
          have := mul_nonneg hc1 (le_of_lt h1lam0)
          rw [div_mul_cancel₀ _ h1lam_ne] at this; linarith
        have hLR : L_R p ≤ 0 := by
          have := mul_nonneg hc2 (le_of_lt h1lam0)
          rw [div_mul_cancel₀ _ h1lam_ne] at this; linarith
        have hα : 0 ≤ α₀ p := by
          have := mul_nonneg hc3 (le_of_lt h1lam0)
          rw [div_mul_cancel₀ _ h1lam_ne] at this; linarith
        have hγ : 0 ≤ γ₀ p := by
          have h1 : 0 ≤ (1 - lam) * γ₀ p := by have := hLR_eq p; linarith
          exact nonneg_of_mul_nonneg_right h1 h1lam0
        have hβ : 0 ≤ β₀ p := by
          have h1 : 0 ≤ (1 - lam) * β₀ p := by
            have := hLA_eq p; linarith [mul_nonneg (le_of_lt hlam0) hα]
          exact nonneg_of_mul_nonneg_right h1 h1lam0
        exact ⟨⟨hα, hβ, hγ⟩, hLA, hLR⟩
      · rintro ⟨⟨hα, _, _⟩, hLA, hLR⟩
        exact ⟨div_nonneg (by linarith) (le_of_lt h1lam0),
          div_nonneg (by linarith) (le_of_lt h1lam0),
          div_nonneg (by linarith) (le_of_lt h1lam0)⟩

    have ht4_iff : ∀ p, p ∈ triHull2D t₄ ↔ p ∈ triHull2D T_std ∧ 0 ≤ L_A p ∧ L_L p ≤ 0 := by
      intro p
      have hU := hUniq4 (c₄₁ p) (c₄₂ p) (c₄₃ p) (hc4_sum p)
      dsimp only at hU
      rw [← hc4_rec p] at hU
      rw [hHull4 p]; dsimp only
      rw [hU.1, hU.2.1, hU.2.2, (hc4_eval p).1, (hc4_eval p).2.1, (hc4_eval p).2.2, hHull0' p]
      constructor
      · rintro ⟨hc1, hc2, hc3⟩
        have hLL : L_L p ≤ 0 := by
          have := mul_nonneg hc1 (le_of_lt hlam0)
          rw [div_mul_cancel₀ _ hlam_ne] at this; linarith
        have hLA : 0 ≤ L_A p := by
          have := mul_nonneg hc2 (le_of_lt hlam0)
          rwa [div_mul_cancel₀ _ hlam_ne] at this
        have hβ : 0 ≤ β₀ p := by
          have := mul_nonneg hc3 (le_of_lt hlam0)
          rw [div_mul_cancel₀ _ hlam_ne] at this; linarith
        have hγ : 0 ≤ γ₀ p := by
          have h1 : 0 ≤ lam * γ₀ p := by have := hLL_eq p; linarith
          exact nonneg_of_mul_nonneg_right h1 hlam0
        have hα : 0 ≤ α₀ p := by
          have h1 : 0 ≤ lam * α₀ p := by
            have := hLA_eq p; linarith [mul_nonneg (le_of_lt h1lam0) hβ]
          exact nonneg_of_mul_nonneg_right h1 hlam0
        exact ⟨⟨hα, hβ, hγ⟩, hLA, hLL⟩
      · rintro ⟨⟨_, hβ, _⟩, hLA, hLL⟩
        exact ⟨div_nonneg (by linarith) (le_of_lt hlam0),
          div_nonneg hLA (le_of_lt hlam0),
          div_nonneg (by linarith) (le_of_lt hlam0)⟩

    have hUnion4 : triHull2D T_std = (triHull2D t₁ ∪ triHull2D t₂) ∪ (triHull2D t₃ ∪ triHull2D t₄) := by
      ext p
      simp only [Set.mem_union, ht1_iff, ht2_iff, ht3_iff, ht4_iff]
      constructor
      · intro hp
        rcases le_total 0 (L_A p) with hLA | hLA
        · rcases le_total 0 (L_L p) with hLL | hLL
          · exact Or.inl (Or.inl ⟨hp, hLA, hLL⟩)
          · exact Or.inr (Or.inr ⟨hp, hLA, hLL⟩)
        · rcases le_total 0 (L_R p) with hLR | hLR
          · exact Or.inl (Or.inr ⟨hp, hLA, hLR⟩)
          · exact Or.inr (Or.inl ⟨hp, hLA, hLR⟩)
      · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | (⟨hp, _⟩ | ⟨hp, _⟩)) <;> exact hp

    let sm2 : ((ℝ × ℝ) →ᵃ[ℝ] ℝ) → (ℝ × ℝ) → ((ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ)) :=
      fun φ v => (LinearMap.smulRight (1 : ℝ →ₗ[ℝ] ℝ) v).toAffineMap.comp φ
    let smN : ((ℝ × ℝ) →ᵃ[ℝ] ℝ) → (Fin N → ℝ) → ((ℝ × ℝ) →ᵃ[ℝ] (Fin N → ℝ)) :=
      fun φ v => (LinearMap.smulRight (1 : ℝ →ₗ[ℝ] ℝ) v).toAffineMap.comp φ
    let q_mid : ℝ × ℝ := (1 / 2 : ℝ) • q_prev + (1 / 2 : ℝ) • q_next
    let e_prev : Fin N → ℝ := stdSimplexVert N b_prev
    let e_cur : Fin N → ℝ := stdSimplexVert N b_cur
    let e_next : Fin N → ℝ := stdSimplexVert N b_next
    let y_mid : Fin N → ℝ := (1 / 2 : ℝ) • e_prev + (1 / 2 : ℝ) • e_next

    have hAq_mid : A₀ q_mid = y_mid := by
      dsimp only [q_mid, y_mid]
      rw [Convex.combo_affine_apply (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1), hAq_prev, hAq_next]

    have hAff3 : ∀ (B : (ℝ × ℝ) →ᵃ[ℝ] (Fin N → ℝ)) (x₁ x₂ x₃ : ℝ × ℝ) (w₁ w₂ w₃ : ℝ),
        w₁ + w₂ + w₃ = 1 →
        B (w₁ • x₁ + w₂ • x₂ + w₃ • x₃) = w₁ • B x₁ + w₂ • B x₂ + w₃ • B x₃ := by
      intro B x₁ x₂ x₃ w₁ w₂ w₃ hw
      have hdec : ∀ v : ℝ × ℝ, B v = B.linear v + B 0 := fun v => by
        simpa [vadd_eq_add, add_comm] using B.map_vadd (0 : ℝ × ℝ) v
      rw [hdec, hdec x₁, hdec x₂, hdec x₃]
      simp only [map_add, map_smul, smul_add]
      nth_rw 1 [← one_smul ℝ (B 0)]
      rw [← hw, add_smul, add_smul]
      abel

    let ψ₃ : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) := sm2 c₃₁ q_next + sm2 c₃₂ u₀ + sm2 c₃₃ q_mid
    let ψ₄ : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) := sm2 c₄₁ u₀ + sm2 c₄₂ q_prev + sm2 c₄₃ q_mid
    let A₁ : (ℝ × ℝ) →ᵃ[ℝ] (Fin N → ℝ) := smN c₁₁ e_prev + smN c₁₂ e_cur + smN c₁₃ y_mid
    let A₂ : (ℝ × ℝ) →ᵃ[ℝ] (Fin N → ℝ) := smN c₂₁ e_cur + smN c₂₂ e_next + smN c₂₃ y_mid
    let A₃ : (ℝ × ℝ) →ᵃ[ℝ] (Fin N → ℝ) := A₀.comp ψ₃
    let A₄ : (ℝ × ℝ) →ᵃ[ℝ] (Fin N → ℝ) := A₀.comp ψ₄

    have hψ3_eval : ∀ p, ψ₃ p = c₃₁ p • q_next + c₃₂ p • u₀ + c₃₃ p • q_mid := fun _ => rfl
    have hψ4_eval : ∀ p, ψ₄ p = c₄₁ p • u₀ + c₄₂ p • q_prev + c₄₃ p • q_mid := fun _ => rfl
    have hA1_eval : ∀ p, A₁ p = c₁₁ p • e_prev + c₁₂ p • e_cur + c₁₃ p • y_mid := fun _ => rfl
    have hA2_eval : ∀ p, A₂ p = c₂₁ p • e_cur + c₂₂ p • e_next + c₂₃ p • y_mid := fun _ => rfl
    have hA3_eval : ∀ p, A₃ p = c₃₁ p • e_next + c₃₂ p • A₀ u₀ + c₃₃ p • y_mid := fun p => by
      change A₀ (ψ₃ p) = _
      rw [hψ3_eval p, hAff3 A₀ q_next u₀ q_mid _ _ _ (hc3_sum p), hAq_next, hAq_mid]
    have hA4_eval : ∀ p, A₄ p = c₄₁ p • A₀ u₀ + c₄₂ p • e_prev + c₄₃ p • y_mid := fun p => by
      change A₀ (ψ₄ p) = _
      rw [hψ4_eval p, hAff3 A₀ u₀ q_prev q_mid _ _ _ (hc4_sum p), hAq_prev, hAq_mid]

    
    have hSeam_LA_ψ : ∀ p, L_A p = 0 → ψ₃ p = ψ₄ p := by
      intro p h0
      rw [hψ3_eval, hψ4_eval]
      obtain ⟨e31, e32, e33⟩ := hc3_eval p
      obtain ⟨e41, e42, e43⟩ := hc4_eval p
      have hαβ : lam * α₀ p = (1 - lam) * β₀ p := by have := hLA_eq p; linarith
      have hc31 : c₃₁ p = 0 := by rw [e31, h0]; simp
      have hc42 : c₄₂ p = 0 := by rw [e42, h0]; simp
      have hc33_43 : c₃₃ p = c₄₃ p := by
        rw [e33, e43]; field_simp [h1lam_ne, hlam_ne]; linarith
      have hc32_41 : c₃₂ p = c₄₁ p := by
        have s3 := hc3_sum p; have s4 := hc4_sum p
        rw [hc31, hc33_43] at s3; rw [hc42] at s4; linarith
      rw [hc31, hc42, hc33_43, hc32_41]; simp
    have hSeam_LA_A34 : ∀ p, L_A p = 0 → A₃ p = A₄ p := fun p h0 =>
      congrArg A₀ (hSeam_LA_ψ p h0)
    have hSeam_LA_A12 : ∀ p, L_A p = 0 → A₁ p = A₂ p := by
      intro p h0
      rw [hA1_eval, hA2_eval]
      obtain ⟨e11, _, _⟩ := hc1_eval p
      obtain ⟨_, e22, _⟩ := hc2_eval p
      have hc11 : c₁₁ p = 0 := by rw [e11, h0]; simp
      have hc22 : c₂₂ p = 0 := by rw [e22, h0]; simp
      have hc13_23 : c₁₃ p = c₂₃ p := rfl
      have hc12_21 : c₁₂ p = c₂₁ p := by
        have s1 := hc1_sum p; have s2 := hc2_sum p
        rw [hc11, hc13_23] at s1; rw [hc22] at s2; linarith
      rw [hc11, hc22, hc13_23, hc12_21]; simp
    have hSeam_LL_A14 : ∀ p, L_L p = 0 → A₁ p = A₄ p := by
      intro p h0
      rw [hA1_eval, hA4_eval]
      obtain ⟨_, e12, _⟩ := hc1_eval p
      obtain ⟨e41, _, _⟩ := hc4_eval p
      have hc12 : c₁₂ p = 0 := by rw [e12, h0]; simp
      have hc41 : c₄₁ p = 0 := by rw [e41, h0]; simp
      have hc11_42 : c₁₁ p = c₄₂ p := rfl
      have hc13_43 : c₁₃ p = c₄₃ p := by
        have s1 := hc1_sum p; have s4 := hc4_sum p
        rw [hc12, hc11_42] at s1; rw [hc41] at s4; linarith
      rw [hc12, hc41, hc11_42, hc13_43]; simp
    have hSeam_LR_A23 : ∀ p, L_R p = 0 → A₂ p = A₃ p := by
      intro p h0
      rw [hA2_eval, hA3_eval]
      obtain ⟨e21, _, _⟩ := hc2_eval p
      obtain ⟨_, e32, _⟩ := hc3_eval p
      have hc21 : c₂₁ p = 0 := by rw [e21, h0]; simp
      have hc32 : c₃₂ p = 0 := by rw [e32, h0]; simp
      have hc22_31 : c₂₂ p = c₃₁ p := rfl
      have hc23_33 : c₂₃ p = c₃₃ p := by
        have s2 := hc2_sum p; have s3 := hc3_sum p
        rw [hc21, hc22_31] at s2; rw [hc32] at s3; linarith
      rw [hc21, hc32, hc22_31, hc23_33]; simp

    let ψ : ℝ × ℝ → ℝ × ℝ := fun p => if 0 ≤ L_A p then ψ₄ p else ψ₃ p
    let Φ_loc : ℝ × ℝ → (Fin N → ℝ) := fun p =>
      if 0 ≤ L_A p then (if 0 ≤ L_L p then A₁ p else A₄ p)
      else (if 0 ≤ L_R p then A₂ p else A₃ p)

    have hEq_ψ3 : Set.EqOn ψ ψ₃ (triHull2D t₃) := by
      intro p hp
      obtain ⟨_, hLA, _⟩ := (ht3_iff p).mp hp
      dsimp only [ψ]
      split_ifs with h
      · exact (hSeam_LA_ψ p (le_antisymm hLA h)).symm
      · rfl
    have hEq_ψ4 : Set.EqOn ψ ψ₄ (triHull2D t₄) := by
      intro p hp
      obtain ⟨_, hLA, _⟩ := (ht4_iff p).mp hp
      dsimp only [ψ]
      simp only [hLA, ↓reduceIte]
    have hEq_Φ1 : Set.EqOn Φ_loc A₁ (triHull2D t₁) := by
      intro p hp
      obtain ⟨_, hLA, hLL⟩ := (ht1_iff p).mp hp
      dsimp only [Φ_loc]
      simp only [hLA, hLL, ↓reduceIte]
    have hEq_Φ2 : Set.EqOn Φ_loc A₂ (triHull2D t₂) := by
      intro p hp
      obtain ⟨_, hLA, hLR⟩ := (ht2_iff p).mp hp
      dsimp only [Φ_loc]
      by_cases h1 : 0 ≤ L_A p
      · have hLA0 : L_A p = 0 := le_antisymm hLA h1
        have hLL : 0 ≤ L_L p := by
          have hs := hSyz p
          have hmul : 0 ≤ (1 - lam) * L_L p := by
            linarith [mul_nonneg (le_of_lt hlam0) hLR]
          exact nonneg_of_mul_nonneg_right hmul h1lam0
        simp only [h1, hLL, ↓reduceIte]
        exact hSeam_LA_A12 p hLA0
      · simp only [h1, hLR, ↓reduceIte]
    have hEq_Φ3 : Set.EqOn Φ_loc A₃ (triHull2D t₃) := by
      intro p hp
      obtain ⟨_, hLA, hLR⟩ := (ht3_iff p).mp hp
      dsimp only [Φ_loc]
      by_cases h1 : 0 ≤ L_A p
      · have hLA0 : L_A p = 0 := le_antisymm hLA h1
        by_cases h2 : 0 ≤ L_L p
        · have hLL0 : L_L p = 0 := by
            have hs := hSyz p
            have hle1 : lam * L_R p ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hlam0) hLR
            have hge2 : 0 ≤ (1 - lam) * L_L p := mul_nonneg (le_of_lt h1lam0) h2
            have hmul0 : (1 - lam) * L_L p = 0 := by linarith
            exact (mul_eq_zero.mp hmul0).resolve_left h1lam_ne
          simp only [h1, h2, ↓reduceIte]
          rw [hSeam_LL_A14 p hLL0, ← hSeam_LA_A34 p hLA0]
        · simp only [h1, h2, ↓reduceIte]
          exact (hSeam_LA_A34 p hLA0).symm
      · by_cases h2 : 0 ≤ L_R p
        · simp only [h1, h2, ↓reduceIte]
          exact hSeam_LR_A23 p (le_antisymm hLR h2)
        · simp only [h1, h2, ↓reduceIte]
    have hEq_Φ4 : Set.EqOn Φ_loc A₄ (triHull2D t₄) := by
      intro p hp
      obtain ⟨_, hLA, hLL⟩ := (ht4_iff p).mp hp
      dsimp only [Φ_loc]
      simp only [hLA, ↓reduceIte]
      by_cases h2 : 0 ≤ L_L p
      · simp only [h2, ↓reduceIte]
        exact hSeam_LL_A14 p (le_antisymm hLL h2)
      · simp only [h2, ↓reduceIte]

    have hΦ_eq_A0ψ : ∀ p ∈ triHull2D t₃ ∪ triHull2D t₄, Φ_loc p = A₀ (ψ p) := by
      rintro p (hp3 | hp4)
      · rw [hEq_Φ3 hp3, hEq_ψ3 hp3]; rfl
      · rw [hEq_Φ4 hp4, hEq_ψ4 hp4]; rfl

    
    have hψ3_bary : ∀ p : ℝ × ℝ,
        α₀ (ψ₃ p) = α₀ p / (1 - lam) ∧
        β₀ (ψ₃ p) = α₀ p + β₀ p ∧
        γ₀ (ψ₃ p) = γ₀ p - α₀ p / (1 - lam) := by
      intro p
      obtain ⟨e31, e32, e33⟩ := hc3_eval p
      have hComb : ψ₃ p =
          (α₀ p / (1 - lam)) • q_prev + (α₀ p + β₀ p) • q_next +
          (γ₀ p - α₀ p / (1 - lam)) • u₀ := by
        rw [hψ3_eval p]; dsimp only [q_mid]
        rw [e31, e32, e33, hLA_eq, hLR_eq]
        ext <;> simp [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp [h1lam_ne] <;> ring
      have hSum : (α₀ p / (1 - lam)) + (α₀ p + β₀ p) + (γ₀ p - α₀ p / (1 - lam)) = 1 := by
        have := hSum0 p; linarith
      have hU := hUniq0' _ _ _ hSum
      dsimp only at hU
      rwa [← hComb] at hU

    have hψ4_bary : ∀ p : ℝ × ℝ,
        α₀ (ψ₄ p) = α₀ p + β₀ p ∧
        β₀ (ψ₄ p) = β₀ p / lam ∧
        γ₀ (ψ₄ p) = γ₀ p - β₀ p / lam := by
      intro p
      obtain ⟨e41, e42, e43⟩ := hc4_eval p
      have hComb : ψ₄ p =
          (α₀ p + β₀ p) • q_prev + (β₀ p / lam) • q_next +
          (γ₀ p - β₀ p / lam) • u₀ := by
        rw [hψ4_eval p]; dsimp only [q_mid]
        rw [e41, e42, e43, hLA_eq, hLL_eq]
        ext <;> simp [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp [hlam_ne] <;> ring
      have hSum : (α₀ p + β₀ p) + (β₀ p / lam) + (γ₀ p - β₀ p / lam) = 1 := by
        have := hSum0 p; linarith
      have hU := hUniq0' _ _ _ hSum
      dsimp only at hU
      rwa [← hComb] at hU

    have hBij_ψ : Set.BijOn ψ (triHull2D t₃ ∪ triHull2D t₄) (triHull2D T_std) := by
      refine ⟨?_, ?_, ?_⟩
      · rintro p (hp3 | hp4)
        · rw [hEq_ψ3 hp3, hHull0']
          obtain ⟨hp0, _, hLR⟩ := (ht3_iff p).mp hp3
          obtain ⟨hα, hβ, _⟩ := (hHull0' p).mp hp0
          obtain ⟨b1, b2, b3⟩ := hψ3_bary p
          rw [b1, b2, b3]
          have hγ_ge : α₀ p / (1 - lam) ≤ γ₀ p := by
            rw [div_le_iff₀ h1lam0]; have := hLR_eq p; linarith
          exact ⟨div_nonneg hα (le_of_lt h1lam0), add_nonneg hα hβ, by linarith⟩
        · rw [hEq_ψ4 hp4, hHull0']
          obtain ⟨hp0, _, hLL⟩ := (ht4_iff p).mp hp4
          obtain ⟨hα, hβ, _⟩ := (hHull0' p).mp hp0
          obtain ⟨b1, b2, b3⟩ := hψ4_bary p
          rw [b1, b2, b3]
          have hγ_ge : β₀ p / lam ≤ γ₀ p := by
            rw [div_le_iff₀ hlam0]; have := hLL_eq p; linarith
          exact ⟨add_nonneg hα hβ, div_nonneg hβ (le_of_lt hlam0), by linarith⟩
      · 
        have hInv3 : ∀ p ∈ triHull2D t₃,
            α₀ p = (1 - lam) * α₀ (ψ p) ∧
            β₀ p = β₀ (ψ p) - (1 - lam) * α₀ (ψ p) ∧
            γ₀ p = γ₀ (ψ p) + α₀ (ψ p) ∧
            α₀ (ψ p) ≤ β₀ (ψ p) := by
          intro p hp3
          rw [hEq_ψ3 hp3]
          obtain ⟨_, hLA, _⟩ := (ht3_iff p).mp hp3
          obtain ⟨b1, b2, b3⟩ := hψ3_bary p
          rw [b1, b2, b3]
          have h1 : (1 - lam) * (α₀ p / (1 - lam)) = α₀ p := mul_div_cancel₀ _ h1lam_ne
          have hle : α₀ p / (1 - lam) ≤ α₀ p + β₀ p := by
            rw [div_le_iff₀ h1lam0]; have := hLA_eq p; linarith
          exact ⟨h1.symm, by linarith, by linarith, hle⟩
        have hInv4 : ∀ p ∈ triHull2D t₄,
            α₀ p = α₀ (ψ p) - lam * β₀ (ψ p) ∧
            β₀ p = lam * β₀ (ψ p) ∧
            γ₀ p = γ₀ (ψ p) + β₀ (ψ p) ∧
            β₀ (ψ p) ≤ α₀ (ψ p) := by
          intro p hp4
          rw [hEq_ψ4 hp4]
          obtain ⟨_, hLA, _⟩ := (ht4_iff p).mp hp4
          obtain ⟨b1, b2, b3⟩ := hψ4_bary p
          rw [b1, b2, b3]
          have h1 : lam * (β₀ p / lam) = β₀ p := mul_div_cancel₀ _ hlam_ne
          have hle : β₀ p / lam ≤ α₀ p + β₀ p := by
            rw [div_le_iff₀ hlam0]; have := hLA_eq p; linarith
          exact ⟨by linarith, h1.symm, by linarith, hle⟩
        intro p₁ hp₁ p₂ hp₂ hEq
        have hEqCoords : α₀ p₁ = α₀ p₂ ∧ β₀ p₁ = β₀ p₂ ∧ γ₀ p₁ = γ₀ p₂ := by
          rcases hp₁ with h3_1 | h4_1 <;> rcases hp₂ with h3_2 | h4_2
          · obtain ⟨a1, b1, g1, _⟩ := hInv3 p₁ h3_1
            obtain ⟨a2, b2, g2, _⟩ := hInv3 p₂ h3_2
            rw [hEq] at a1 b1 g1
            exact ⟨a1.trans a2.symm, b1.trans b2.symm, g1.trans g2.symm⟩
          · obtain ⟨a1, b1, g1, hle1⟩ := hInv3 p₁ h3_1
            obtain ⟨a2, b2, g2, hle2⟩ := hInv4 p₂ h4_2
            rw [hEq] at a1 b1 g1 hle1
            have hab : α₀ (ψ p₂) = β₀ (ψ p₂) := le_antisymm hle1 hle2
            exact ⟨by rw [a1, a2, hab]; ring, by rw [b1, b2, hab]; ring, by rw [g1, g2, hab]⟩
          · obtain ⟨a1, b1, g1, hle1⟩ := hInv4 p₁ h4_1
            obtain ⟨a2, b2, g2, hle2⟩ := hInv3 p₂ h3_2
            rw [hEq] at a1 b1 g1 hle1
            have hab : α₀ (ψ p₂) = β₀ (ψ p₂) := le_antisymm hle2 hle1
            exact ⟨by rw [a1, a2, hab]; ring, by rw [b1, b2, hab]; ring, by rw [g1, g2, hab]⟩
          · obtain ⟨a1, b1, g1, _⟩ := hInv4 p₁ h4_1
            obtain ⟨a2, b2, g2, _⟩ := hInv4 p₂ h4_2
            rw [hEq] at a1 b1 g1
            exact ⟨a1.trans a2.symm, b1.trans b2.symm, g1.trans g2.symm⟩
        rw [hRec0' p₁, hRec0' p₂, hEqCoords.1, hEqCoords.2.1, hEqCoords.2.2]
      · 
        intro q hq
        obtain ⟨hqα, hqβ, hqγ⟩ := (hHull0' q).mp hq
        have hqSum := hSum0 q
        rcases le_total (α₀ q) (β₀ q) with hle | hle
        · let a3 := (1 - lam) * α₀ q
          let b3 := β₀ q - (1 - lam) * α₀ q
          let g3 := γ₀ q + α₀ q
          let p := a3 • q_prev + b3 • q_next + g3 • u₀
          have hpSum : a3 + b3 + g3 = 1 := by dsimp only [a3, b3, g3]; linarith
          obtain ⟨ha, hb, hg⟩ := hUniq0' a3 b3 g3 hpSum
          have hp_t3 : p ∈ triHull2D t₃ := by
            rw [ht3_iff, hHull0']
            have hb_nn : 0 ≤ b3 := by
              dsimp only [b3]
              have : (1 - lam) * α₀ q ≤ 1 * α₀ q :=
                mul_le_mul_of_nonneg_right (by linarith) hqα
              linarith
            have hLA : L_A p ≤ 0 := by
              rw [hLA_eq, ha, hb]; dsimp only [a3, b3]
              have : lam * ((1 - lam) * α₀ q) - (1 - lam) * (β₀ q - (1 - lam) * α₀ q) =
                  (1 - lam) * (α₀ q - β₀ q) := by ring
              rw [this]
              exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt h1lam0) (by linarith)
            have hLR : L_R p ≤ 0 := by
              rw [hLR_eq, ha, hg]; dsimp only [a3, g3]
              have : (1 - lam) * α₀ q - (1 - lam) * (γ₀ q + α₀ q) = -(1 - lam) * γ₀ q := by ring
              rw [this]
              linarith [mul_nonneg (le_of_lt h1lam0) hqγ]
            exact ⟨⟨by rw [ha]; exact mul_nonneg (le_of_lt h1lam0) hqα,
              by rwa [hb], by rw [hg]; exact add_nonneg hqγ hqα⟩, hLA, hLR⟩
          refine ⟨p, Or.inl hp_t3, ?_⟩
          rw [hEq_ψ3 hp_t3]
          obtain ⟨b1, b2, b3'⟩ := hψ3_bary p
          rw [ha] at b1
          rw [ha, hb] at b2
          rw [ha, hg] at b3'
          have hdiv : a3 / (1 - lam) = α₀ q := by
            dsimp only [a3]; exact mul_div_cancel_left₀ _ h1lam_ne
          rw [hdiv] at b1 b3'
          have hb2 : a3 + b3 = β₀ q := by dsimp only [a3, b3]; ring
          have hb3 : g3 - α₀ q = γ₀ q := by dsimp only [g3]; ring
          rw [hb2] at b2; rw [hb3] at b3'
          rw [hRec0' (ψ₃ p), hRec0' q, b1, b2, b3']
        · let a4 := α₀ q - lam * β₀ q
          let b4 := lam * β₀ q
          let g4 := γ₀ q + β₀ q
          let p := a4 • q_prev + b4 • q_next + g4 • u₀
          have hpSum : a4 + b4 + g4 = 1 := by dsimp only [a4, b4, g4]; linarith
          obtain ⟨ha, hb, hg⟩ := hUniq0' a4 b4 g4 hpSum
          have hp_t4 : p ∈ triHull2D t₄ := by
            rw [ht4_iff, hHull0']
            have ha_nn : 0 ≤ a4 := by
              dsimp only [a4]
              have : lam * β₀ q ≤ 1 * β₀ q :=
                mul_le_mul_of_nonneg_right (by linarith) hqβ
              linarith
            have hLA : 0 ≤ L_A p := by
              rw [hLA_eq, ha, hb]; dsimp only [a4, b4]
              have : lam * (α₀ q - lam * β₀ q) - (1 - lam) * (lam * β₀ q) =
                  lam * (α₀ q - β₀ q) := by ring
              rw [this]
              exact mul_nonneg (le_of_lt hlam0) (by linarith)
            have hLL : L_L p ≤ 0 := by
              rw [hLL_eq, hb, hg]; dsimp only [b4, g4]
              have : lam * β₀ q - lam * (γ₀ q + β₀ q) = -lam * γ₀ q := by ring
              rw [this]
              linarith [mul_nonneg (le_of_lt hlam0) hqγ]
            exact ⟨⟨by rwa [ha], by rw [hb]; exact mul_nonneg (le_of_lt hlam0) hqβ,
              by rw [hg]; exact add_nonneg hqγ hqβ⟩, hLA, hLL⟩
          refine ⟨p, Or.inr hp_t4, ?_⟩
          rw [hEq_ψ4 hp_t4]
          obtain ⟨b1, b2, b3'⟩ := hψ4_bary p
          rw [ha, hb] at b1
          rw [hb] at b2
          rw [hb, hg] at b3'
          have hdiv : b4 / lam = β₀ q := by
            dsimp only [b4]; exact mul_div_cancel_left₀ _ hlam_ne
          rw [hdiv] at b2 b3'
          have hb1 : a4 + b4 = α₀ q := by dsimp only [a4, b4]; ring
          have hb3 : g4 - β₀ q = γ₀ q := by dsimp only [g4]; ring
          rw [hb1] at b1; rw [hb3] at b3'
          rw [hRec0' (ψ₄ p), hRec0' q, b1, b2, b3']

    
    have hLatFix : ∀ p ∈ segment ℝ q_next u₀ ∪ segment ℝ u₀ q_prev,
        p ∈ triHull2D t₃ ∪ triHull2D t₄ ∧ ψ p = p ∧ Φ_loc p = A₀ p := by
      rintro p (hp_nu | hp_up)
      · rw [segment_eq_image] at hp_nu
        rcases hp_nu with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
        dsimp only
        set p := (1 - θ) • q_next + θ • u₀
        have hEqP : p = (0 : ℝ) • q_prev + (1 - θ) • q_next + θ • u₀ := by simp [p]
        obtain ⟨ha, hb, hg⟩ := hUniq0' 0 (1 - θ) θ (by ring)
        rw [← hEqP] at ha hb hg
        have hp3 : p ∈ triHull2D t₃ := by
          rw [ht3_iff, hHull0', hLA_eq, hLR_eq, ha, hb, hg]
          exact ⟨⟨le_rfl, by linarith, hθ0⟩,
            by linarith [mul_nonneg (le_of_lt h1lam0) (show 0 ≤ 1 - θ by linarith)],
            by linarith [mul_nonneg (le_of_lt h1lam0) hθ0]⟩
        have hψp : ψ p = p := by
          rw [hEq_ψ3 hp3]
          obtain ⟨b1, b2, b3⟩ := hψ3_bary p
          rw [ha] at b1
          rw [ha, hb] at b2
          rw [ha, hg] at b3
          simp only [zero_div, zero_add, sub_zero] at b1 b2 b3
          nth_rw 1 [hRec0' (ψ₃ p)]
          rw [b1, b2, b3, ← hEqP]
        exact ⟨Or.inl hp3, hψp, by rw [hΦ_eq_A0ψ p (Or.inl hp3), hψp]⟩
      · rw [segment_eq_image] at hp_up
        rcases hp_up with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
        dsimp only
        set p := (1 - θ) • u₀ + θ • q_prev
        have hEqP : p = θ • q_prev + (0 : ℝ) • q_next + (1 - θ) • u₀ := by
          dsimp only [p]
          simp only [zero_smul, add_zero]
          exact add_comm _ _
        obtain ⟨ha, hb, hg⟩ := hUniq0' θ 0 (1 - θ) (by ring)
        rw [← hEqP] at ha hb hg
        have hp4 : p ∈ triHull2D t₄ := by
          rw [ht4_iff, hHull0', hLA_eq, hLL_eq, ha, hb, hg]
          exact ⟨⟨hθ0, le_rfl, by linarith⟩,
            by linarith [mul_nonneg (le_of_lt hlam0) hθ0],
            by linarith [mul_nonneg (le_of_lt hlam0) (show 0 ≤ 1 - θ by linarith)]⟩
        have hψp : ψ p = p := by
          rw [hEq_ψ4 hp4]
          obtain ⟨b1, b2, b3⟩ := hψ4_bary p
          rw [ha, hb] at b1
          rw [hb] at b2
          rw [hb, hg] at b3
          simp only [zero_div, add_zero, sub_zero] at b1 b2 b3
          nth_rw 1 [hRec0' (ψ₄ p)]
          rw [b1, b2, b3, ← hEqP]
        exact ⟨Or.inr hp4, hψp, by rw [hΦ_eq_A0ψ p (Or.inr hp4), hψp]⟩

    
    let S_ear : Finset (Fin N) := {b_prev, b_cur, b_next}
    have hSumEar : ∀ w ∈ simplexCarrier N S_ear,
        w b_prev + w b_cur + w b_next = 1 := by
      intro w hw
      have hsub : S_ear ⊆ Finset.univ := Finset.subset_univ _
      have hzero : ∀ x ∈ Finset.univ, x ∉ S_ear → w x = 0 := fun x _ hx => hw.2.2 x hx
      have h1 : ∑ i ∈ S_ear, w i = 1 := by
        rw [Finset.sum_subset hsub hzero]
        exact hw.2.1
      have hbn : b_cur ∉ ({b_next} : Finset (Fin N)) := by simp [hb_cn]
      have hbp : b_prev ∉ ({b_cur, b_next} : Finset (Fin N)) := by simp [hb_pc, hb_pn]
      dsimp only [S_ear] at h1
      rw [Finset.sum_insert hbp, Finset.sum_insert hbn, Finset.sum_singleton] at h1
      linarith

    have hA1_coords : ∀ p : ℝ × ℝ,
        A₁ p b_prev = c₁₁ p + c₁₃ p / 2 ∧
        A₁ p b_cur = c₁₂ p ∧
        A₁ p b_next = c₁₃ p / 2 ∧
        (∀ j : Fin N, j ∉ S_ear → A₁ p j = 0) := by
      intro p
      rw [hA1_eval]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [y_mid, e_prev, e_cur, e_next, stdSimplexVert, hb_pc, hb_pn]; ring
      · simp [y_mid, e_prev, e_cur, e_next, stdSimplexVert, hb_pc.symm, hb_cn]
      · simp [y_mid, e_prev, e_cur, e_next, stdSimplexVert, hb_pn.symm, hb_cn.symm]; ring
      · intro j hj
        simp only [S_ear, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        simp [y_mid, e_prev, e_cur, e_next, stdSimplexVert, hj.1, hj.2.1, hj.2.2]

    have hA2_coords : ∀ p : ℝ × ℝ,
        A₂ p b_prev = c₂₃ p / 2 ∧
        A₂ p b_cur = c₂₁ p ∧
        A₂ p b_next = c₂₂ p + c₂₃ p / 2 ∧
        (∀ j : Fin N, j ∉ S_ear → A₂ p j = 0) := by
      intro p
      rw [hA2_eval]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [y_mid, e_prev, e_cur, e_next, stdSimplexVert, hb_pc, hb_pn]; ring
      · simp [y_mid, e_prev, e_cur, e_next, stdSimplexVert, hb_pc.symm, hb_cn]
      · simp [y_mid, e_prev, e_cur, e_next, stdSimplexVert, hb_pn.symm, hb_cn.symm]; ring
      · intro j hj
        simp only [S_ear, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        simp [y_mid, e_prev, e_cur, e_next, stdSimplexVert, hj.1, hj.2.1, hj.2.2]

    have hMakeSimplex : ∀ w : Fin N → ℝ,
        0 ≤ w b_prev → 0 ≤ w b_cur → 0 ≤ w b_next →
        w b_prev + w b_cur + w b_next = 1 →
        (∀ j : Fin N, j ∉ S_ear → w j = 0) →
        w ∈ simplexCarrier N S_ear := by
      intro w hp hc hn hsum hzero
      refine ⟨?_, ?_, hzero⟩
      · intro j
        by_cases hj : j ∈ S_ear
        · simp only [S_ear, Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl | rfl <;> assumption
        · rw [hzero j hj]
      · rw [← Finset.sum_subset (Finset.subset_univ S_ear) (fun x _ hx => hzero x hx)]
        have hbn : b_cur ∉ ({b_next} : Finset (Fin N)) := by simp [hb_cn]
        have hbp : b_prev ∉ ({b_cur, b_next} : Finset (Fin N)) := by simp [hb_pc, hb_pn]
        dsimp only [S_ear]
        rw [Finset.sum_insert hbp, Finset.sum_insert hbn, Finset.sum_singleton]
        linarith

    have hBij_Φ : Set.BijOn Φ_loc (triHull2D t₁ ∪ triHull2D t₂) (simplexCarrier N S_ear) := by
      refine ⟨?_, ?_, ?_⟩
      · rintro p (hp1 | hp2)
        · rw [hEq_Φ1 hp1]
          obtain ⟨_, hLA, hLL⟩ := (ht1_iff p).mp hp1
          obtain ⟨_, _, hγ⟩ := (hHull0' p).mp ((ht1_iff p).mp hp1).1
          have hc11_nn : 0 ≤ c₁₁ p := by rw [(hc1_eval p).1]; exact div_nonneg hLA (le_of_lt hlam0)
          have hc12_nn : 0 ≤ c₁₂ p := by rw [(hc1_eval p).2.1]; exact div_nonneg hLL (le_of_lt hlam0)
          have hc13_nn : 0 ≤ c₁₃ p := by rw [(hc1_eval p).2.2]; linarith
          obtain ⟨v1, v2, v3, vz⟩ := hA1_coords p
          refine hMakeSimplex (A₁ p) ?_ ?_ ?_ ?_ vz
          · rw [v1]; linarith
          · rw [v2]; exact hc12_nn
          · rw [v3]; linarith
          · rw [v1, v2, v3]; linarith [hc1_sum p]
        · rw [hEq_Φ2 hp2]
          obtain ⟨_, hLA, hLR⟩ := (ht2_iff p).mp hp2
          obtain ⟨_, _, hγ⟩ := (hHull0' p).mp ((ht2_iff p).mp hp2).1
          have hc21_nn : 0 ≤ c₂₁ p := by rw [(hc2_eval p).1]; exact div_nonneg hLR (le_of_lt h1lam0)
          have hc22_nn : 0 ≤ c₂₂ p := by
            rw [(hc2_eval p).2.1]; exact div_nonneg (by linarith) (le_of_lt h1lam0)
          have hc23_nn : 0 ≤ c₂₃ p := by rw [(hc2_eval p).2.2]; linarith
          obtain ⟨v1, v2, v3, vz⟩ := hA2_coords p
          refine hMakeSimplex (A₂ p) ?_ ?_ ?_ ?_ vz
          · rw [v1]; linarith
          · rw [v2]; exact hc21_nn
          · rw [v3]; linarith
          · rw [v1, v2, v3]; linarith [hc2_sum p]
      · 
        intro p₁ hp₁ p₂ hp₂ hEq
        have hRec1_from_w : ∀ p ∈ triHull2D t₁,
            p = (Φ_loc p b_prev - Φ_loc p b_next) • q_prev +
                (Φ_loc p b_cur) • q_cur +
                (2 * Φ_loc p b_next) • m₀ ∧
            Φ_loc p b_next ≤ Φ_loc p b_prev := by
          intro p hp1
          have hLA : 0 ≤ L_A p := ((ht1_iff p).mp hp1).2.1
          have hc11_nn : 0 ≤ c₁₁ p := by rw [(hc1_eval p).1]; exact div_nonneg hLA (le_of_lt hlam0)
          obtain ⟨v1, v2, v3, _⟩ := hA1_coords p
          have e1 : Φ_loc p b_prev = c₁₁ p + c₁₃ p / 2 := by rw [hEq_Φ1 hp1, v1]
          have e2 : Φ_loc p b_cur = c₁₂ p := by rw [hEq_Φ1 hp1, v2]
          have e3 : Φ_loc p b_next = c₁₃ p / 2 := by rw [hEq_Φ1 hp1, v3]
          refine ⟨?_, by linarith⟩
          rw [show Φ_loc p b_prev - Φ_loc p b_next = c₁₁ p by linarith,
              e2,
              show 2 * Φ_loc p b_next = c₁₃ p by linarith]
          exact hc1_rec p
        have hRec2_from_w : ∀ p ∈ triHull2D t₂,
            p = (Φ_loc p b_cur) • q_cur +
                (Φ_loc p b_next - Φ_loc p b_prev) • q_next +
                (2 * Φ_loc p b_prev) • m₀ ∧
            Φ_loc p b_prev ≤ Φ_loc p b_next := by
          intro p hp2
          have hLA : L_A p ≤ 0 := ((ht2_iff p).mp hp2).2.1
          have hc22_nn : 0 ≤ c₂₂ p := by
            rw [(hc2_eval p).2.1]; exact div_nonneg (by linarith) (le_of_lt h1lam0)
          obtain ⟨v1, v2, v3, _⟩ := hA2_coords p
          have e1 : Φ_loc p b_prev = c₂₃ p / 2 := by rw [hEq_Φ2 hp2, v1]
          have e2 : Φ_loc p b_cur = c₂₁ p := by rw [hEq_Φ2 hp2, v2]
          have e3 : Φ_loc p b_next = c₂₂ p + c₂₃ p / 2 := by rw [hEq_Φ2 hp2, v3]
          refine ⟨?_, by linarith⟩
          rw [e2,
              show Φ_loc p b_next - Φ_loc p b_prev = c₂₂ p by linarith,
              show 2 * Φ_loc p b_prev = c₂₃ p by linarith]
          exact hc2_rec p
        rcases hp₁ with h1_1 | h2_1 <;> rcases hp₂ with h1_2 | h2_2
        · obtain ⟨r1, _⟩ := hRec1_from_w p₁ h1_1
          obtain ⟨r2, _⟩ := hRec1_from_w p₂ h1_2
          rw [r1, r2, hEq]
        · obtain ⟨r1, hle1⟩ := hRec1_from_w p₁ h1_1
          obtain ⟨r2, hle2⟩ := hRec2_from_w p₂ h2_2
          rw [hEq] at r1 hle1
          have heq_pn : Φ_loc p₂ b_prev = Φ_loc p₂ b_next := le_antisymm hle2 hle1
          calc p₁ = (Φ_loc p₂ b_prev - Φ_loc p₂ b_next) • q_prev + Φ_loc p₂ b_cur • q_cur +
                (2 * Φ_loc p₂ b_next) • m₀ := r1
            _ = Φ_loc p₂ b_cur • q_cur + (Φ_loc p₂ b_next - Φ_loc p₂ b_prev) • q_next +
                (2 * Φ_loc p₂ b_prev) • m₀ := by rw [heq_pn]; simp
            _ = p₂ := r2.symm
        · obtain ⟨r1, hle1⟩ := hRec2_from_w p₁ h2_1
          obtain ⟨r2, hle2⟩ := hRec1_from_w p₂ h1_2
          rw [hEq] at r1 hle1
          have heq_pn : Φ_loc p₂ b_prev = Φ_loc p₂ b_next := le_antisymm hle1 hle2
          calc p₁ = Φ_loc p₂ b_cur • q_cur + (Φ_loc p₂ b_next - Φ_loc p₂ b_prev) • q_next +
                (2 * Φ_loc p₂ b_prev) • m₀ := r1
            _ = (Φ_loc p₂ b_prev - Φ_loc p₂ b_next) • q_prev + Φ_loc p₂ b_cur • q_cur +
                (2 * Φ_loc p₂ b_next) • m₀ := by rw [heq_pn]; simp
            _ = p₂ := r2.symm
        · obtain ⟨r1, _⟩ := hRec2_from_w p₁ h2_1
          obtain ⟨r2, _⟩ := hRec2_from_w p₂ h2_2
          rw [r1, r2, hEq]
      · 
        intro w hw
        have hwSum := hSumEar w hw
        have hwp := hw.1 b_prev
        have hwc := hw.1 b_cur
        have hwn := hw.1 b_next
        rcases le_total (w b_next) (w b_prev) with hle | hle
        · let u1 := w b_prev - w b_next
          let u2 := w b_cur
          let u3 := 2 * w b_next
          let p := u1 • q_prev + u2 • q_cur + u3 • m₀
          have huSum : u1 + u2 + u3 = 1 := by dsimp only [u1, u2, u3]; linarith
          have hU := hUniq1 u1 u2 u3 huSum
          dsimp only at hU
          have hU' := hUniq1 (c₁₁ p) (c₁₂ p) (c₁₃ p) (hc1_sum p)
          dsimp only at hU'
          rw [← hc1_rec p] at hU'
          have hc_eq : c₁₁ p = u1 ∧ c₁₂ p = u2 ∧ c₁₃ p = u3 :=
            ⟨(hU'.1).symm.trans hU.1, (hU'.2.1).symm.trans hU.2.1, (hU'.2.2).symm.trans hU.2.2⟩
          have hp_t1 : p ∈ triHull2D t₁ := by
            rw [hHull1 p]; dsimp only
            rw [hU.1, hU.2.1, hU.2.2]
            exact ⟨by dsimp [u1]; linarith, hwc, by dsimp [u3]; linarith⟩
          refine ⟨p, Or.inl hp_t1, ?_⟩
          rw [hEq_Φ1 hp_t1]
          obtain ⟨v1, v2, v3, vz⟩ := hA1_coords p
          rw [hc_eq.1, hc_eq.2.2] at v1
          rw [hc_eq.2.1] at v2
          rw [hc_eq.2.2] at v3
          ext j
          by_cases hj : j ∈ S_ear
          · simp only [S_ear, Finset.mem_insert, Finset.mem_singleton] at hj
            rcases hj with rfl | rfl | rfl
            · rw [v1]; dsimp [u1, u3]; ring
            · rw [v2]
            · rw [v3]; dsimp [u3]; ring
          · rw [vz j hj, hw.2.2 j hj]
        · let u1 := w b_cur
          let u2 := w b_next - w b_prev
          let u3 := 2 * w b_prev
          let p := u1 • q_cur + u2 • q_next + u3 • m₀
          have huSum : u1 + u2 + u3 = 1 := by dsimp only [u1, u2, u3]; linarith
          have hU := hUniq2 u1 u2 u3 huSum
          dsimp only at hU
          have hU' := hUniq2 (c₂₁ p) (c₂₂ p) (c₂₃ p) (hc2_sum p)
          dsimp only at hU'
          rw [← hc2_rec p] at hU'
          have hc_eq : c₂₁ p = u1 ∧ c₂₂ p = u2 ∧ c₂₃ p = u3 :=
            ⟨(hU'.1).symm.trans hU.1, (hU'.2.1).symm.trans hU.2.1, (hU'.2.2).symm.trans hU.2.2⟩
          have hp_t2 : p ∈ triHull2D t₂ := by
            rw [hHull2 p]; dsimp only
            rw [hU.1, hU.2.1, hU.2.2]
            exact ⟨hwc, by dsimp [u2]; linarith, by dsimp [u3]; linarith⟩
          refine ⟨p, Or.inr hp_t2, ?_⟩
          rw [hEq_Φ2 hp_t2]
          obtain ⟨v1, v2, v3, vz⟩ := hA2_coords p
          rw [hc_eq.2.2] at v1
          rw [hc_eq.1] at v2
          rw [hc_eq.2.1, hc_eq.2.2] at v3
          ext j
          by_cases hj : j ∈ S_ear
          · simp only [S_ear, Finset.mem_insert, Finset.mem_singleton] at hj
            rcases hj with rfl | rfl | rfl
            · rw [v1]; dsimp [u3]; ring
            · rw [v2]
            · rw [v3]; dsimp [u2, u3]; ring
          · rw [vz j hj, hw.2.2 j hj]

    
    have hEdgeParam : ∀ α ∈ Set.Icc (0 : ℝ) 1,
        Φ_loc ((1 - α) • q_prev + α • q_cur) = (1 - α) • e_prev + α • e_cur ∧
        Φ_loc ((1 - α) • q_cur + α • q_next) = (1 - α) • e_cur + α • e_next := by
      rintro α ⟨hα0, hα1⟩
      refine ⟨?_, ?_⟩
      · set p := (1 - α) • q_prev + α • q_cur
        have hp_eq : p = (1 - α) • q_prev + α • q_cur + (0 : ℝ) • m₀ := by simp [p]
        have hU := hUniq1 (1 - α) α 0 (by ring)
        dsimp only at hU; rw [← hp_eq] at hU
        have hp_t1 : p ∈ triHull2D t₁ := by
          rw [hHull1 p]; dsimp only
          rw [hU.1, hU.2.1, hU.2.2]; exact ⟨by linarith, hα0, le_rfl⟩
        have hU' := hUniq1 (c₁₁ p) (c₁₂ p) (c₁₃ p) (hc1_sum p)
        dsimp only at hU'; rw [← hc1_rec p] at hU'
        have hc1 : c₁₁ p = 1 - α := (hU'.1).symm.trans hU.1
        have hc2 : c₁₂ p = α := (hU'.2.1).symm.trans hU.2.1
        have hc3 : c₁₃ p = 0 := (hU'.2.2).symm.trans hU.2.2
        rw [hEq_Φ1 hp_t1, hA1_eval p, hc1, hc2, hc3]; simp
      · set p := (1 - α) • q_cur + α • q_next
        have hp_eq : p = (1 - α) • q_cur + α • q_next + (0 : ℝ) • m₀ := by simp [p]
        have hU := hUniq2 (1 - α) α 0 (by ring)
        dsimp only at hU; rw [← hp_eq] at hU
        have hp_t2 : p ∈ triHull2D t₂ := by
          rw [hHull2 p]; dsimp only
          rw [hU.1, hU.2.1, hU.2.2]; exact ⟨by linarith, hα0, le_rfl⟩
        have hU' := hUniq2 (c₂₁ p) (c₂₂ p) (c₂₃ p) (hc2_sum p)
        dsimp only at hU'; rw [← hc2_rec p] at hU'
        have hc1 : c₂₁ p = 1 - α := (hU'.1).symm.trans hU.1
        have hc2 : c₂₂ p = α := (hU'.2.1).symm.trans hU.2.1
        have hc3 : c₂₃ p = 0 := (hU'.2.2).symm.trans hU.2.2
        rw [hEq_Φ2 hp_t2, hA2_eval p, hc1, hc2, hc3]; simp

    
    have hEarBdry : ∀ p ∈ triHull2D t₁ ∪ triHull2D t₂,
        (Φ_loc p b_cur = 0 → p ∈ triHull2D t₃ ∪ triHull2D t₄) ∧
        ((Φ_loc p b_next = 0 ∨ Φ_loc p b_prev = 0) ↔
          p ∈ segment ℝ q_prev q_cur ∪ segment ℝ q_cur q_next) := by
      intro p hp12
      refine ⟨?_, ?_⟩
      · intro hcur0
        rcases hp12 with hp1 | hp2
        · obtain ⟨hp0, hLA, _⟩ := (ht1_iff p).mp hp1
          rw [hEq_Φ1 hp1, (hA1_coords p).2.1, (hc1_eval p).2.1] at hcur0
          have hLL0 : L_L p = 0 := by
            have hmul : (L_L p / lam) * lam = 0 * lam := congrArg (· * lam) hcur0
            rwa [div_mul_cancel₀ _ hlam_ne, zero_mul] at hmul
          exact Or.inr ((ht4_iff p).mpr ⟨hp0, hLA, le_of_eq hLL0⟩)
        · obtain ⟨hp0, hLA, _⟩ := (ht2_iff p).mp hp2
          rw [hEq_Φ2 hp2, (hA2_coords p).2.1, (hc2_eval p).1] at hcur0
          have hLR0 : L_R p = 0 := by
            have hmul : (L_R p / (1 - lam)) * (1 - lam) = 0 * (1 - lam) :=
              congrArg (· * (1 - lam)) hcur0
            rwa [div_mul_cancel₀ _ h1lam_ne, zero_mul] at hmul
          exact Or.inl ((ht3_iff p).mpr ⟨hp0, hLA, le_of_eq hLR0⟩)
      · constructor
        · intro hpn0
          rcases hp12 with hp1 | hp2
          · obtain ⟨hp0, hLA, _⟩ := (ht1_iff p).mp hp1
            have hc11_nn : 0 ≤ c₁₁ p := by
              rw [(hc1_eval p).1]; exact div_nonneg hLA (le_of_lt hlam0)
            have hc13_nn : 0 ≤ c₁₃ p := by
              rw [(hc1_eval p).2.2]; linarith [((hHull0' p).mp hp0).2.2]
            rw [hEq_Φ1 hp1, (hA1_coords p).1, (hA1_coords p).2.2.1] at hpn0
            have hc13_0 : c₁₃ p = 0 := by rcases hpn0 with h | h <;> linarith
            have hc12_nn : 0 ≤ c₁₂ p := by
              rw [(hc1_eval p).2.1]
              exact div_nonneg ((ht1_iff p).mp hp1).2.2 (le_of_lt hlam0)
            have hc12_le1 : c₁₂ p ≤ 1 := by have := hc1_sum p; linarith
            have hc11_eq : c₁₁ p = 1 - c₁₂ p := by have := hc1_sum p; linarith
            left
            rw [segment_eq_image]
            refine ⟨c₁₂ p, ⟨hc12_nn, hc12_le1⟩, ?_⟩
            dsimp only
            calc (1 - c₁₂ p) • q_prev + c₁₂ p • q_cur
                = c₁₁ p • q_prev + c₁₂ p • q_cur + c₁₃ p • m₀ := by rw [hc11_eq, hc13_0]; simp
              _ = p := (hc1_rec p).symm
          · obtain ⟨hp0, hLA, hLR⟩ := (ht2_iff p).mp hp2
            have hc22_nn : 0 ≤ c₂₂ p := by
              rw [(hc2_eval p).2.1]; exact div_nonneg (by linarith) (le_of_lt h1lam0)
            have hc23_nn : 0 ≤ c₂₃ p := by
              rw [(hc2_eval p).2.2]; linarith [((hHull0' p).mp hp0).2.2]
            rw [hEq_Φ2 hp2, (hA2_coords p).1, (hA2_coords p).2.2.1] at hpn0
            have hc23_0 : c₂₃ p = 0 := by rcases hpn0 with h | h <;> linarith
            have hc21_nn : 0 ≤ c₂₁ p := by
              rw [(hc2_eval p).1]; exact div_nonneg hLR (le_of_lt h1lam0)
            have hc22_le1 : c₂₂ p ≤ 1 := by have := hc2_sum p; linarith
            have hc21_eq : c₂₁ p = 1 - c₂₂ p := by have := hc2_sum p; linarith
            right
            rw [segment_eq_image]
            refine ⟨c₂₂ p, ⟨hc22_nn, hc22_le1⟩, ?_⟩
            dsimp only
            calc (1 - c₂₂ p) • q_cur + c₂₂ p • q_next
                = c₂₁ p • q_cur + c₂₂ p • q_next + c₂₃ p • m₀ := by rw [hc21_eq, hc23_0]; simp
              _ = p := (hc2_rec p).symm
        · rintro (hp_pc | hp_cn)
          · rw [segment_eq_image] at hp_pc
            rcases hp_pc with ⟨α, hα, rfl⟩
            dsimp only
            rw [(hEdgeParam α hα).1]
            left
            simp [e_prev, e_cur, stdSimplexVert, hb_pn.symm, hb_cn.symm]
          · rw [segment_eq_image] at hp_cn
            rcases hp_cn with ⟨α, hα, rfl⟩
            dsimp only
            rw [(hEdgeParam α hα).2]
            right
            simp [e_cur, e_next, stdSimplexVert, hb_pc, hb_pn]

    exact ⟨ψ, Φ_loc, A₁, A₂, A₃, A₄, hUnion4, hEq_Φ1, hEq_Φ2, hEq_Φ3, hEq_Φ4,
      hBij_Φ, hBij_ψ, hΦ_eq_A0ψ, hLatFix, hEarBdry, hEdgeParam⟩

  intro N tris cyc Q i f₀ lam hQLen M Q_sub cyc_sub q_prev q_cur q_next C C_sub
    hDisk hWalk hWeak hEar hLam hQcur hCEq hEdgeEq pTris' Φ' hData'
  rcases hLam with ⟨hlam0, hlam1⟩
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam0
  have h1lam0 : 0 < 1 - lam := by linarith
  have h1lam_ne : 1 - lam ≠ 0 := ne_of_gt h1lam0
  have hM4 : 4 ≤ M := hEar.1
  have hi_lt : i.val < M := i.isLt
  have hIdxEq : ∀ {α : Type} (xs : List α) (a b : ℕ) (ha : a < xs.length) (hb : b < xs.length),
      a = b → xs[a]'ha = xs[b]'hb := by
    rintro _ xs a _ ha _ rfl; rfl

  
  have hPrevMod : (i.val + M - 1) % M = if i.val = 0 then M - 1 else i.val - 1 := by
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceIte, zero_add]; exact Nat.mod_eq_of_lt (by omega)
    · simp only [h0, ↓reduceIte]
      rw [show i.val + M - 1 = (i.val - 1) + M by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
  have hSuccMod : ∀ {n x : ℕ}, 1 ≤ n → x < n → (x + 1) % n = if x + 1 = n then 0 else x + 1 := by
    intro n x _ hx
    by_cases h : x + 1 = n
    · simp only [h, ↓reduceIte, Nat.mod_self]
    · simp only [h, ↓reduceIte]; exact Nat.mod_eq_of_lt (by omega)
  have hip_lt : (i.val + M - 1) % M < M := Nat.mod_lt _ (by omega)
  have hin_lt : (i.val + 1) % M < M := Nat.mod_lt _ (by omega)
  have hip_ne_i : (i.val + M - 1) % M ≠ i.val := by rw [hPrevMod]; split_ifs <;> omega
  have hi_ne_in : i.val ≠ (i.val + 1) % M := by rw [hSuccMod (by omega) hi_lt]; split_ifs <;> omega
  have hip_ne_in : (i.val + M - 1) % M ≠ (i.val + 1) % M := by
    rw [hPrevMod, hSuccMod (by omega) hi_lt]; split_ifs <;> omega
  have hip_succ : ((i.val + M - 1) % M + 1) % M = i.val := by
    rw [hSuccMod (by omega) hip_lt, hPrevMod]; split_ifs <;> omega
  have hin_succ_ne_ip : (((i.val + 1) % M) + 1) % M ≠ (i.val + M - 1) % M := by
    rw [hSuccMod (by omega) hin_lt, hSuccMod (by omega) hi_lt, hPrevMod]; split_ifs <;> omega

  let skipIdx : ℕ → ℕ := fun r => if r < i.val then r else r + 1
  let unskipIdx : ℕ → ℕ := fun k => if k < i.val then k else k - 1
  let k_new_val : ℕ := if i.val = 0 then M - 2 else i.val - 1

  have hSkipLt : ∀ {r : ℕ}, r < M - 1 → skipIdx r < M := by
    intro r hr; dsimp only [skipIdx]; split_ifs <;> omega
  have hSkipNeI : ∀ {r : ℕ}, skipIdx r ≠ i.val := by
    intro r; dsimp only [skipIdx]; split_ifs <;> omega
  have hSkipInj : ∀ {r₁ r₂ : ℕ}, skipIdx r₁ = skipIdx r₂ → r₁ = r₂ := by
    intro r₁ r₂ h; dsimp only [skipIdx] at h; split_ifs at h <;> omega
  have hk_new_lt : k_new_val < M - 1 := by dsimp only [k_new_val]; split_ifs <;> omega
  have hk_new_skip0 : skipIdx k_new_val = (i.val + M - 1) % M := by
    rw [hPrevMod]; dsimp only [skipIdx, k_new_val]; split_ifs <;> omega
  have hk_new_skip1 : skipIdx ((k_new_val + 1) % (M - 1)) = (i.val + 1) % M := by
    rw [hSuccMod (by omega) hk_new_lt, hSuccMod (by omega) hi_lt]
    dsimp only [skipIdx, k_new_val]; split_ifs <;> omega
  have hSkipSurv : ∀ {r : ℕ}, r < M - 1 → r ≠ k_new_val →
      skipIdx r ≠ i.val ∧
      skipIdx r ≠ (i.val + M - 1) % M ∧
      skipIdx ((r + 1) % (M - 1)) = (skipIdx r + 1) % M := by
    intro r hr hne
    refine ⟨hSkipNeI, fun h => hne (hSkipInj (h.trans hk_new_skip0.symm)), ?_⟩
    rw [hSuccMod (by omega) hr, hSuccMod (by omega) (hSkipLt hr)]
    dsimp only [skipIdx, k_new_val] at hne ⊢
    split_ifs at hne ⊢ <;> omega
  have hUnskipProps : ∀ {k : ℕ}, k < M → k ≠ i.val → k ≠ (i.val + M - 1) % M →
      unskipIdx k < M - 1 ∧
      unskipIdx k ≠ k_new_val ∧
      skipIdx (unskipIdx k) = k ∧
      skipIdx ((unskipIdx k + 1) % (M - 1)) = (k + 1) % M := by
    intro k hk hnei hneip
    have hlt : unskipIdx k < M - 1 := by dsimp only [unskipIdx]; split_ifs <;> omega
    have hsk : skipIdx (unskipIdx k) = k := by
      dsimp only [skipIdx, unskipIdx]; split_ifs <;> omega
    have hnek : unskipIdx k ≠ k_new_val := fun h =>
      hneip (by rw [← hsk, h, hk_new_skip0])
    exact ⟨hlt, hnek, hsk, by rw [(hSkipSurv hlt hnek).2.2, hsk]⟩

  have hSubList : ∀ {α : Type} (L : List α), L.length = M →
      (L.take i.val ++ L.drop (i.val + 1)).length = M - 1 ∧
      ∀ (r : ℕ) (hr : r < (L.take i.val ++ L.drop (i.val + 1)).length)
        (hs : skipIdx r < L.length),
        (L.take i.val ++ L.drop (i.val + 1))[r]'hr = L[skipIdx r]'hs := by
    intro α L hLen
    have hSubLen : (L.take i.val ++ L.drop (i.val + 1)).length = M - 1 := by
      simp only [List.length_append, List.length_take, List.length_drop, hLen]; omega
    refine ⟨hSubLen, ?_⟩
    intro r hr hs
    have hTakeLen : (L.take i.val).length = i.val := by
      rw [List.length_take, hLen]; omega
    by_cases hlt : r < i.val
    · have hrT : r < (L.take i.val).length := by omega
      rw [List.getElem_append_left hrT, List.getElem_take]
      exact hIdxEq L r (skipIdx r) _ hs (by dsimp only [skipIdx]; simp [hlt])
    · have hrT : (L.take i.val).length ≤ r := by omega
      rw [List.getElem_append_right hrT, List.getElem_drop]
      exact hIdxEq L (i.val + 1 + (r - (L.take i.val).length)) (skipIdx r) _ hs
        (by dsimp only [skipIdx]; simp [hlt]; omega)

  obtain ⟨hQsub_len, hQsub_get⟩ := hSubList Q hQLen
  obtain ⟨hCycsub_len, hCycsub_get⟩ := hSubList cyc rfl
  change Q_sub.length = M - 1 at hQsub_len
  change cyc_sub.length = M - 1 at hCycsub_len

  
  rcases hData' with ⟨hQsub_eq_cycsub, hDet', hVertsNe', hInter', hDisjInt',
    hUnion', hBdryW'_raw, hPerm', hCont_Φ', hInj_Φ', hImg_Φ', hPiece', hProper', hEdgeParam'⟩
  change C_sub = {p : ℝ × ℝ | ∃ T ∈ pTris', p ∈ triHull2D T} at hUnion'
  change ContinuousOn Φ' C_sub at hCont_Φ'
  change Set.InjOn Φ' C_sub at hInj_Φ'
  change Φ' '' C_sub = surf2Carrier N (tris.erase f₀) at hImg_Φ'
  change ∀ p ∈ C_sub, Φ' p ∈ surf2BdryCarrier N (tris.erase f₀) ↔ p ∈ polyEdgeSet2D Q_sub at hProper'

  have hBdryW' : ∀ k : Fin Q_sub.length,
      ∃ T ∈ pTris',
        Q_sub[k.val]'k.isLt ∈ tri2Verts T ∧
        Q_sub[(k.val + 1) % Q_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) ∈ tri2Verts T := by
    intro k
    have hk_cyc : k.val < cyc_sub.length := by omega
    have hj_cyc : (k.val + 1) % cyc_sub.length < Q_sub.length := by
      rw [← hQsub_eq_cycsub]; exact Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)
    obtain ⟨T, hT_mem, h1, h2⟩ := hBdryW'_raw ⟨k.val, hk_cyc⟩ k.isLt hj_cyc
    refine ⟨T, hT_mem, h1, ?_⟩
    have hEqIdx : (k.val + 1) % cyc_sub.length = (k.val + 1) % Q_sub.length :=
      congrArg ((k.val + 1) % ·) hQsub_eq_cycsub.symm
    rwa [hIdxEq Q_sub _ _ hj_cyc (Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) hEqIdx] at h2

  
  have hQInj : ∀ u v : Fin Q.length, u ≠ v → Q[u.val]'u.isLt ≠ Q[v.val]'v.isLt := by
    intro u v huv hEq
    have huv_val : u.val ≠ v.val := fun h => huv (Fin.ext h)
    by_cases h1 : (u.val + 1) % Q.length = v.val
    · have hNextEq : Q[(u.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt u.isLt)) =
          Q[v.val]'v.isLt := hIdxEq Q _ _ _ _ h1
      exact hWeak.1.2.1 u (hEq.trans hNextEq.symm)
    · by_cases h2 : (v.val + 1) % Q.length = u.val
      · have hNextEq : Q[(v.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt v.isLt)) =
            Q[u.val]'u.isLt := hIdxEq Q _ _ _ _ h2
        exact hWeak.1.2.1 v (hEq.symm.trans hNextEq.symm)
      · have hDisj := hWeak.1.2.2.2 u v huv_val h1 h2
        have hmem_u : Q[u.val]'u.isLt ∈
            segment ℝ (Q[u.val]'u.isLt)
              (Q[(u.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt u.isLt))) :=
          left_mem_segment ℝ _ _
        have hmem_v : Q[u.val]'u.isLt ∈
            segment ℝ (Q[v.val]'v.isLt)
              (Q[(v.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt v.isLt))) := by
          rw [hEq]; exact left_mem_segment ℝ _ _
        exact Set.disjoint_left.mp hDisj hmem_u hmem_v

  have hqp_ltQ : (i.val + M - 1) % M < Q.length := by omega
  have hqc_ltQ : i.val < Q.length := by omega
  have hqn_ltQ : (i.val + 1) % M < Q.length := by omega
  have hq_pc : q_prev ≠ q_cur :=
    hQInj ⟨(i.val + M - 1) % M, hqp_ltQ⟩ ⟨i.val, hqc_ltQ⟩ (fun h => hip_ne_i (Fin.mk.inj h))
  have hq_cn : q_cur ≠ q_next :=
    hQInj ⟨i.val, hqc_ltQ⟩ ⟨(i.val + 1) % M, hqn_ltQ⟩ (fun h => hi_ne_in (Fin.mk.inj h))
  have hq_pn : q_prev ≠ q_next :=
    hQInj ⟨(i.val + M - 1) % M, hqp_ltQ⟩ ⟨(i.val + 1) % M, hqn_ltQ⟩
      (fun h => hip_ne_in (Fin.mk.inj h))

  let k_new : Fin Q_sub.length := ⟨k_new_val, by omega⟩
  have hQsub_knew0 : Q_sub[k_new.val]'k_new.isLt = q_prev := by
    have hs : skipIdx k_new.val < Q.length := by rw [hQLen]; exact hSkipLt hk_new_lt
    rw [hQsub_get k_new.val k_new.isLt hs]
    exact hIdxEq Q _ _ hs _ hk_new_skip0
  have hQsub_knew1 :
      Q_sub[(k_new.val + 1) % Q_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_new.isLt)) =
      q_next := by
    have hmod_eq : (k_new.val + 1) % Q_sub.length = (k_new_val + 1) % (M - 1) := by
      dsimp only [k_new]; rw [hQsub_len]
    have hr : (k_new.val + 1) % Q_sub.length < Q_sub.length :=
      Nat.mod_lt _ (Nat.zero_lt_of_lt k_new.isLt)
    have hs : skipIdx ((k_new.val + 1) % Q_sub.length) < Q.length := by
      rw [hmod_eq, hQLen]; exact hSkipLt (Nat.mod_lt _ (by omega))
    rw [hQsub_get _ hr hs]
    exact hIdxEq Q _ _ hs _ (by rw [hmod_eq, hk_new_skip1])

  let f_sub : Fin Q_sub.length → (ℝ × ℝ) × (ℝ × ℝ) := fun r =>
    (Q_sub[r.val]'r.isLt,
     Q_sub[(r.val + 1) % Q_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)))
  let survEdges : List ((ℝ × ℝ) × (ℝ × ℝ)) :=
    ((List.finRange Q_sub.length).erase k_new).map f_sub
  have hP_fin_sub : (List.finRange Q_sub.length).Perm
      (k_new :: (List.finRange Q_sub.length).erase k_new) :=
    List.perm_cons_erase (List.mem_finRange k_new)
  have hNodup_erase_sub :=
    List.nodup_cons.mp (hP_fin_sub.nodup_iff.mp (List.nodup_finRange Q_sub.length))
  have hf_sub_knew : f_sub k_new = (q_prev, q_next) := by
    dsimp only [f_sub]; rw [hQsub_knew0, hQsub_knew1]
  have hPerm_Qsub : (polyDirEdges Q_sub).Perm ((q_prev, q_next) :: survEdges) := by
    have hm := hP_fin_sub.map f_sub
    simpa only [polyDirEdges, List.map_cons, hf_sub_knew] using hm

  let f_Q : Fin Q.length → (ℝ × ℝ) × (ℝ × ℝ) := fun r =>
    (Q[r.val]'r.isLt,
     Q[(r.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)))
  let j_prev : Fin Q.length := ⟨(i.val + M - 1) % M, hqp_ltQ⟩
  let j_cur : Fin Q.length := ⟨i.val, hqc_ltQ⟩
  have hj_cur_ne_prev : j_cur ≠ j_prev := fun h => hip_ne_i.symm (Fin.mk.inj h)
  have hP_fin_Q1 : (List.finRange Q.length).Perm
      (j_prev :: (List.finRange Q.length).erase j_prev) :=
    List.perm_cons_erase (List.mem_finRange j_prev)
  have hj_cur_mem_er : j_cur ∈ (List.finRange Q.length).erase j_prev :=
    (List.mem_erase_of_ne hj_cur_ne_prev).mpr (List.mem_finRange j_cur)
  have hP_fin_Q2 : ((List.finRange Q.length).erase j_prev).Perm
      (j_cur :: ((List.finRange Q.length).erase j_prev).erase j_cur) :=
    List.perm_cons_erase hj_cur_mem_er
  let L_rem₂ : List (Fin Q.length) := ((List.finRange Q.length).erase j_prev).erase j_cur
  have hP_fin_Q : (List.finRange Q.length).Perm (j_prev :: j_cur :: L_rem₂) :=
    hP_fin_Q1.trans (hP_fin_Q2.cons j_prev)
  have hNodup_Q1 := List.nodup_cons.mp (hP_fin_Q.nodup_iff.mp (List.nodup_finRange Q.length))
  have hNodup_Q2 := List.nodup_cons.mp hNodup_Q1.2
  let emb : Fin Q_sub.length → Fin Q.length := fun r =>
    ⟨skipIdx r.val, by rw [hQLen]; exact hSkipLt (by omega)⟩
  have hemb_inj : Function.Injective emb := fun r₁ r₂ h =>
    Fin.ext (hSkipInj (Fin.mk.inj h))
  let L_rem₁ : List (Fin Q.length) := ((List.finRange Q_sub.length).erase k_new).map emb
  have hNodup_rem₁ : L_rem₁.Nodup := hNodup_erase_sub.2.map hemb_inj
  have hRemToFinset : L_rem₁.toFinset = L_rem₂.toFinset := by
    ext x
    simp only [List.mem_toFinset, L_rem₁, List.mem_map]
    constructor
    · rintro ⟨r, hr, rfl⟩
      have hr_ne : r ≠ k_new := fun h => hNodup_erase_sub.1 (h ▸ hr)
      have hr_val_ne : r.val ≠ k_new_val := fun h => hr_ne (Fin.ext h)
      have hr_lt : r.val < M - 1 := by omega
      obtain ⟨hne1, hne2, _⟩ := hSkipSurv hr_lt hr_val_ne
      have hx_ne_cur : emb r ≠ j_cur := fun h => hne1 (Fin.mk.inj h)
      have hx_ne_prev : emb r ≠ j_prev := fun h => hne2 (Fin.mk.inj h)
      exact (List.mem_erase_of_ne hx_ne_cur).mpr
        ((List.mem_erase_of_ne hx_ne_prev).mpr (List.mem_finRange _))
    · intro hx
      have hx_ne_cur : x ≠ j_cur := fun h => hNodup_Q2.1 (h ▸ hx)
      have hx_ne_prev : x ≠ j_prev := fun h => hNodup_Q1.1 (List.mem_cons_of_mem j_cur (h ▸ hx))
      have hx_lt : x.val < M := by omega
      obtain ⟨hu_lt, hu_ne, hu_sk, _⟩ := hUnskipProps hx_lt
        (fun h => hx_ne_cur (Fin.ext h)) (fun h => hx_ne_prev (Fin.ext h))
      let r : Fin Q_sub.length := ⟨unskipIdx x.val, by omega⟩
      have hr_ne : r ≠ k_new := fun h => hu_ne (Fin.mk.inj h)
      refine ⟨r, (List.mem_erase_of_ne hr_ne).mpr (List.mem_finRange r), ?_⟩
      exact Fin.ext hu_sk
  have hPerm_rem : L_rem₁.Perm L_rem₂ :=
    List.perm_of_nodup_nodup_toFinset_eq hNodup_rem₁ hNodup_Q2.2 hRemToFinset
  have hMap_rem_eq : L_rem₁.map f_Q = survEdges := by
    dsimp only [L_rem₁, survEdges]
    rw [List.map_map]
    refine List.map_congr_left ?_
    intro r hr
    have hr_ne : r ≠ k_new := fun h => hNodup_erase_sub.1 (h ▸ hr)
    have hr_lt : r.val < M - 1 := by omega
    obtain ⟨_, _, hmod_sk⟩ := hSkipSurv hr_lt (fun h => hr_ne (Fin.ext h))
    dsimp only [Function.comp_apply, f_Q, f_sub, emb]
    have hs0 : skipIdx r.val < Q.length := by rw [hQLen]; exact hSkipLt hr_lt
    have hr1 : (r.val + 1) % Q_sub.length < Q_sub.length :=
      Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)
    have hmod_r : (r.val + 1) % Q_sub.length = (r.val + 1) % (M - 1) :=
      congrArg ((r.val + 1) % ·) hQsub_len
    have hs1 : skipIdx ((r.val + 1) % Q_sub.length) < Q.length := by
      rw [hmod_r, hQLen]; exact hSkipLt (Nat.mod_lt _ (by omega))
    have hEqIdx : (skipIdx r.val + 1) % Q.length = skipIdx ((r.val + 1) % Q_sub.length) := by
      rw [hQLen, hmod_r, hmod_sk]
    refine Prod.ext ?_ ?_ <;> dsimp only
    · exact (hQsub_get r.val r.isLt hs0).symm
    · rw [hQsub_get _ hr1 hs1]
      exact hIdxEq Q _ _ (Nat.mod_lt _ (Nat.zero_lt_of_lt hs0)) hs1 hEqIdx
  have hf_Q_prev : f_Q j_prev = (q_prev, q_cur) := by
    dsimp only [f_Q, j_prev]
    have hEqIdx : ((i.val + M - 1) % M + 1) % Q.length = i.val := by
      rw [hQLen]; exact hip_succ
    refine Prod.ext rfl ?_
    dsimp only
    exact hIdxEq Q _ _ (Nat.mod_lt _ (Nat.zero_lt_of_lt hqp_ltQ)) hqc_ltQ hEqIdx
  have hf_Q_cur : f_Q j_cur = (q_cur, q_next) := by
    dsimp only [f_Q, j_cur]
    have hEqIdx : (i.val + 1) % Q.length = (i.val + 1) % M :=
      congrArg ((i.val + 1) % ·) hQLen
    refine Prod.ext rfl ?_
    dsimp only
    exact hIdxEq Q _ _ (Nat.mod_lt _ (Nat.zero_lt_of_lt hqc_ltQ)) hqn_ltQ hEqIdx
  have hPerm_Q : (polyDirEdges Q).Perm ((q_prev, q_cur) :: (q_cur, q_next) :: survEdges) := by
    have hm1 := hP_fin_Q.map f_Q
    simp only [List.map_cons, hf_Q_prev, hf_Q_cur] at hm1
    have hm2 : (L_rem₂.map f_Q).Perm survEdges := by
      rw [← hMap_rem_eq]; exact hPerm_rem.symm.map f_Q
    exact hm1.trans ((hm2.cons (q_cur, q_next)).cons (q_prev, q_cur))

  
  have hOrientTri : ∀ T' ∈ pTris',
      q_prev ∈ tri2Verts T' → q_next ∈ tri2Verts T' →
      ∃ u' : ℝ × ℝ,
        0 < det2D (q_next - q_prev) (u' - q_prev) ∧
        (T' = (q_prev, q_next, u') ∨ T' = (q_next, u', q_prev) ∨ T' = (u', q_prev, q_next)) := by
    intro T' hT'_mem hqp_in hqn_in
    have hDetT' : 0 < det2D (T'.2.1 - T'.1) (T'.2.2 - T'.1) := hDet' T' hT'_mem
    have hHalf : ∀ u' : ℝ × ℝ, u' ∈ tri2Verts T' →
        0 ≤ det2D (q_next - q_prev) (u' - q_prev) := by
      intro u' hu'_v
      have hu'_hull : u' ∈ triHull2D T' := subset_convexHull ℝ _ hu'_v
      have hu'_Csub : u' ∈ C_sub := by rw [hUnion']; exact ⟨T', hT'_mem, hu'_hull⟩
      have hu'_C : u' ∈ C := hCEq ▸ hu'_Csub
      have hw := hWeak.2.1 j_prev u' hu'_C
      have hNextEq : Q[(j_prev.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j_prev.isLt)) =
          q_cur := by
        dsimp only [j_prev]
        exact hIdxEq Q _ _ _ hqc_ltQ (by rw [hQLen]; exact hip_succ)
      have hPrevEq : Q[j_prev.val]'j_prev.isLt = q_prev := rfl
      rw [hNextEq, hPrevEq] at hw
      have hScale : det2D (q_cur - q_prev) (u' - q_prev) =
          lam * det2D (q_next - q_prev) (u' - q_prev) := by
        rw [hQcur]; unfold det2D
        simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
          Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
        ring
      rw [hScale] at hw
      exact nonneg_of_mul_nonneg_right hw hlam0
    simp only [tri2Verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hqp_in hqn_in
    rcases T' with ⟨a, b, c⟩
    dsimp only at hDetT' hqp_in hqn_in
    rcases hqp_in with hp1 | hp2 | hp3 <;> rcases hqn_in with hn1 | hn2 | hn3
    · exact absurd (hp1.trans hn1.symm) hq_pn
    · refine ⟨c, ?_, Or.inl (by rw [hp1, hn2])⟩
      simpa only [hp1, hn2] using hDetT'
    · exfalso
      have hge := hHalf b (by simp [tri2Verts])
      have hneg : det2D (b - a) (c - a) = -det2D (q_next - q_prev) (b - q_prev) := by
        rw [← hp1, ← hn3]; unfold det2D; simp only [Prod.fst_sub, Prod.snd_sub]; ring
      linarith
    · exfalso
      have hge := hHalf c (by simp [tri2Verts])
      have hneg : det2D (b - a) (c - a) = -det2D (q_next - q_prev) (c - q_prev) := by
        rw [← hp2, ← hn1]; unfold det2D; simp only [Prod.fst_sub, Prod.snd_sub]; ring
      linarith
    · exact absurd (hp2.trans hn2.symm) hq_pn
    · refine ⟨a, ?_, Or.inr (Or.inr (by rw [hp2, hn3]))⟩
      have heq : det2D (b - a) (c - a) = det2D (q_next - q_prev) (a - q_prev) := by
        rw [← hp2, ← hn3]; unfold det2D; simp only [Prod.fst_sub, Prod.snd_sub]; ring
      linarith
    · refine ⟨b, ?_, Or.inr (Or.inl (by rw [hp3, hn1]))⟩
      have heq : det2D (b - a) (c - a) = det2D (q_next - q_prev) (b - q_prev) := by
        rw [← hp3, ← hn1]; unfold det2D; simp only [Prod.fst_sub, Prod.snd_sub]; ring
      linarith
    · exfalso
      have hge := hHalf a (by simp [tri2Verts])
      have hneg : det2D (b - a) (c - a) = -det2D (q_next - q_prev) (a - q_prev) := by
        rw [← hp3, ← hn2]; unfold det2D; simp only [Prod.fst_sub, Prod.snd_sub]; ring
      linarith
    · exact absurd (hp3.trans hn3.symm) hq_pn

  obtain ⟨T₀, hT₀_mem, hqp_T₀, hqn_T₀⟩ := hBdryW' k_new
  rw [hQsub_knew0] at hqp_T₀
  rw [hQsub_knew1] at hqn_T₀
  obtain ⟨l₁, l₂, hpTris'_eq⟩ := List.append_of_mem hT₀_mem
  obtain ⟨u₀, hD₀, hT₀_cyc⟩ := hOrientTri T₀ hT₀_mem hqp_T₀ hqn_T₀
  set D₀ : ℝ := det2D (q_next - q_prev) (u₀ - q_prev)
  set T_std : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := (q_prev, q_next, u₀)
  have hVerts_T₀ : tri2Verts T₀ = {q_prev, q_next, u₀} := by
    ext x
    rcases hT₀_cyc with h | h | h <;> rw [h] <;>
      simp only [tri2Verts, Set.mem_insert_iff, Set.mem_singleton_iff] <;> tauto
  have hHull_T₀ : triHull2D T₀ = triHull2D T_std := by
    dsimp only [triHull2D, T_std]; rw [← hVerts_T₀]; rfl
  have hT₀_sub_Csub : triHull2D T₀ ⊆ C_sub := by
    intro p hp; rw [hUnion']; exact ⟨T₀, hT₀_mem, hp⟩

  have hUniq_T₀ : ∀ T' ∈ l₁ ++ l₂, ¬ (q_prev ∈ tri2Verts T' ∧ q_next ∈ tri2Verts T') := by
    rintro T' hT'_l ⟨hqp', hqn'⟩
    have hT'_mem : T' ∈ pTris' := by
      rw [hpTris'_eq]
      rcases List.mem_append.mp hT'_l with h1 | h2
      · exact List.mem_append_left _ h1
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
    obtain ⟨u', hD', hT'_cyc⟩ := hOrientTri T' hT'_mem hqp' hqn'
    have hHull_T' : triHull2D T' = triHull2D (q_prev, q_next, u') := by
      have hv : tri2Verts T' = {q_prev, q_next, u'} := by
        ext x
        rcases hT'_cyc with h | h | h <;> rw [h] <;>
          simp only [tri2Verts, Set.mem_insert_iff, Set.mem_singleton_iff] <;> tauto
      dsimp only [triHull2D]; rw [← hv]; rfl
    have hIdx_T' : ∃ idx' : Fin pTris'.length,
        idx'.val ≠ l₁.length ∧ pTris'[idx'.val]'idx'.isLt = T' := by
      rcases List.mem_append.mp hT'_l with h1 | h2
      · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp h1
        have hk_lt : k < pTris'.length := by
          rw [hpTris'_eq, List.length_append, List.length_cons]; omega
        refine ⟨⟨k, hk_lt⟩, by dsimp only; omega, ?_⟩
        simp only [hpTris'_eq, List.getElem_append_left hk]
      · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp h2
        have hk_lt : l₁.length + 1 + k < pTris'.length := by
          rw [hpTris'_eq, List.length_append, List.length_cons]; omega
        refine ⟨⟨l₁.length + 1 + k, hk_lt⟩, by dsimp only; omega, ?_⟩
        have hge : l₁.length ≤ l₁.length + 1 + k := by omega
        simp only [hpTris'_eq, List.getElem_append_right hge]
        have hsub : l₁.length + 1 + k - l₁.length = k + 1 := by omega
        simp only [hsub, List.getElem_cons_succ]
    obtain ⟨idx', hidx'_ne, hidx'_eq⟩ := hIdx_T'
    have hidx₀_lt : l₁.length < pTris'.length := by
      rw [hpTris'_eq, List.length_append, List.length_cons]; omega
    let idx₀ : Fin pTris'.length := ⟨l₁.length, hidx₀_lt⟩
    have hidx₀_eq : pTris'[idx₀.val]'idx₀.isLt = T₀ := by
      dsimp only [idx₀]
      simp only [hpTris'_eq, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
    have hDisj := hDisjInt' idx₀ idx' (fun h => hidx'_ne (Fin.mk.inj h).symm)
    rw [hidx₀_eq, hidx'_eq, hHull_T₀, hHull_T'] at hDisj
    let v : ℝ × ℝ := q_next - q_prev
    let S : ℝ := v.1 ^ 2 + v.2 ^ 2
    have hS_pos : 0 < S := by
      by_contra hle
      have hv1 : v.1 = 0 := by dsimp only [S] at hle; nlinarith [sq_nonneg v.1, sq_nonneg v.2]
      have hv2 : v.2 = 0 := by dsimp only [S] at hle; nlinarith [sq_nonneg v.1, sq_nonneg v.2]
      apply hq_pn
      ext
      · dsimp only [v] at hv1; simp only [Prod.fst_sub] at hv1; linarith
      · dsimp only [v] at hv2; simp only [Prod.snd_sub] at hv2; linarith
    let n_in : ℝ × ℝ := (-v.2, v.1)
    have hPushInt : ∀ (u : ℝ × ℝ) (hDu : 0 < det2D (q_next - q_prev) (u - q_prev)),
        let Du := det2D (q_next - q_prev) (u - q_prev)
        let K := |det2D n_in (u - q_prev) / Du| + |(det2D n_in (u - q_prev) + S) / Du| + 1
        0 < K ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / (4 * K) →
          (1 / 2 : ℝ) • q_prev + (1 / 2 : ℝ) • q_next + δ • n_in ∈
            interior (triHull2D (q_prev, q_next, u)) := by
      intro u hDu
      dsimp only
      set Du := det2D (q_next - q_prev) (u - q_prev)
      have hDu_ne : Du ≠ 0 := ne_of_gt hDu
      let K := |det2D n_in (u - q_prev) / Du| + |(det2D n_in (u - q_prev) + S) / Du| + 1
      have hK_pos : 0 < K := by
        dsimp only [K]
        linarith [abs_nonneg (det2D n_in (u - q_prev) / Du),
          abs_nonneg ((det2D n_in (u - q_prev) + S) / Du)]
      refine ⟨hK_pos, ?_⟩
      intro δ hδ_pos hδ_le
      obtain ⟨_, _, _, hIntU⟩ := hTriBary q_prev q_next u hDu
      rw [hIntU]; dsimp only
      set p_δ := (1 / 2 : ℝ) • q_prev + (1 / 2 : ℝ) • q_next + δ • n_in
      have hβ_val : det2D (p_δ - q_prev) (u - q_prev) / Du =
          1 / 2 + δ * (det2D n_in (u - q_prev) / Du) := by
        have hdet : det2D (p_δ - q_prev) (u - q_prev) =
            (1 / 2) * Du + δ * det2D n_in (u - q_prev) := by
          dsimp only [p_δ, Du, n_in, v, det2D]
          simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
            Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
          ring
        rw [hdet]; field_simp [hDu_ne]
      have hγ_val : det2D (q_next - q_prev) (p_δ - q_prev) / Du = δ * S / Du := by
        have hdet : det2D (q_next - q_prev) (p_δ - q_prev) = δ * S := by
          dsimp only [p_δ, S, n_in, v, det2D]
          simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
            Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
          ring
        rw [hdet]
      have hα_val : 1 - det2D (p_δ - q_prev) (u - q_prev) / Du -
          det2D (q_next - q_prev) (p_δ - q_prev) / Du =
          1 / 2 - δ * ((det2D n_in (u - q_prev) + S) / Du) := by
        rw [hβ_val, hγ_val]; field_simp [hDu_ne]; ring
      have hδK : δ * K ≤ 1 / 4 := by
        have := mul_le_mul_of_nonneg_right hδ_le (le_of_lt hK_pos)
        rwa [show 1 / (4 * K) * K = 1 / 4 by field_simp [ne_of_gt hK_pos]] at this
      have hb1 : δ * |det2D n_in (u - q_prev) / Du| ≤ 1 / 4 := by
        have hleK : |det2D n_in (u - q_prev) / Du| ≤ K := by
          dsimp only [K]; linarith [abs_nonneg ((det2D n_in (u - q_prev) + S) / Du)]
        exact le_trans (mul_le_mul_of_nonneg_left hleK (le_of_lt hδ_pos)) hδK
      have hb2 : δ * |(det2D n_in (u - q_prev) + S) / Du| ≤ 1 / 4 := by
        have hleK : |(det2D n_in (u - q_prev) + S) / Du| ≤ K := by
          dsimp only [K]; linarith [abs_nonneg (det2D n_in (u - q_prev) / Du)]
        exact le_trans (mul_le_mul_of_nonneg_left hleK (le_of_lt hδ_pos)) hδK
      have h1 : -(1 / 4) ≤ δ * (det2D n_in (u - q_prev) / Du) := by
        have := mul_le_mul_of_nonneg_left (neg_abs_le (det2D n_in (u - q_prev) / Du)) (le_of_lt hδ_pos)
        linarith
      have h2 : δ * ((det2D n_in (u - q_prev) + S) / Du) ≤ 1 / 4 := by
        have := mul_le_mul_of_nonneg_left
          (le_abs_self ((det2D n_in (u - q_prev) + S) / Du)) (le_of_lt hδ_pos)
        linarith
      rw [hα_val, hβ_val, hγ_val]
      exact ⟨by linarith, by linarith, div_pos (mul_pos hδ_pos hS_pos) hDu⟩
    obtain ⟨hK0, hPush0⟩ := hPushInt u₀ hD₀
    obtain ⟨hK', hPush'⟩ := hPushInt u' hD'
    set K₀ := |det2D n_in (u₀ - q_prev) / D₀| + |(det2D n_in (u₀ - q_prev) + S) / D₀| + 1
    set K' := |det2D n_in (u' - q_prev) / det2D (q_next - q_prev) (u' - q_prev)| +
      |(det2D n_in (u' - q_prev) + S) / det2D (q_next - q_prev) (u' - q_prev)| + 1
    let δ : ℝ := min (1 / (4 * K₀)) (1 / (4 * K'))
    have hδ_pos : 0 < δ := lt_min (div_pos one_pos (by linarith)) (div_pos one_pos (by linarith))
    exact Set.disjoint_left.mp hDisj
      (hPush0 δ hδ_pos (min_le_left _ _))
      (hPush' δ hδ_pos (min_le_right _ _))

  have hSubSegHelper : ∀ (V : Set (ℝ × ℝ)),
      V ⊆ ({q_prev, q_next, u₀} : Set (ℝ × ℝ)) →
      ¬ (q_prev ∈ V ∧ q_next ∈ V) →
      convexHull ℝ V ⊆ segment ℝ q_next u₀ ∪ segment ℝ u₀ q_prev := by
    intro V hV_sub hnot_both
    by_cases hqpV : q_prev ∈ V
    · have hqnV : q_next ∉ V := fun h => hnot_both ⟨hqpV, h⟩
      have hSub2 : V ⊆ ({u₀, q_prev} : Set (ℝ × ℝ)) := by
        intro x hx
        rcases hV_sub hx with rfl | rfl | rfl
        · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
        · exact absurd hx hqnV
        · exact Set.mem_insert _ _
      exact Set.Subset.trans (convexHull_mono hSub2)
        (by rw [convexHull_pair]; exact Set.subset_union_right)
    · have hSub1 : V ⊆ ({q_next, u₀} : Set (ℝ × ℝ)) := by
        intro x hx
        rcases hV_sub hx with rfl | rfl | rfl
        · exact absurd hx hqpV
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
      exact Set.Subset.trans (convexHull_mono hSub1)
        (by rw [convexHull_pair]; exact Set.subset_union_left)

  have hLat_ext : ∀ T ∈ l₁ ++ l₂,
      triHull2D T ∩ triHull2D T₀ ⊆ segment ℝ q_next u₀ ∪ segment ℝ u₀ q_prev := by
    intro T hT_l
    have hT_mem : T ∈ pTris' := by
      rw [hpTris'_eq]
      rcases List.mem_append.mp hT_l with h1 | h2
      · exact List.mem_append_left _ h1
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
    rw [hInter' T hT_mem T₀ hT₀_mem, hVerts_T₀]
    refine hSubSegHelper _ Set.inter_subset_right ?_
    rintro ⟨h1, h2⟩
    exact hUniq_T₀ T hT_l ⟨h1.1, h2.1⟩

  have hLat_surv : ∀ k : Fin Q_sub.length, k ≠ k_new →
      segment ℝ (Q_sub[k.val]'k.isLt)
        (Q_sub[(k.val + 1) % Q_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) ∩
        triHull2D T₀ ⊆ segment ℝ q_next u₀ ∪ segment ℝ u₀ q_prev := by
    intro k hk_ne
    set a_k := Q_sub[k.val]'k.isLt
    set b_k := Q_sub[(k.val + 1) % Q_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
    obtain ⟨T_k, hTk_mem, hak_in, hbk_in⟩ := hBdryW' k
    have hSeg_sub : segment ℝ a_k b_k ⊆ triHull2D T_k :=
      (convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ hak_in) (subset_convexHull ℝ _ hbk_in)
    rw [hpTris'_eq] at hTk_mem
    rcases List.mem_append.mp hTk_mem with h1 | h2
    · exact Set.Subset.trans (Set.inter_subset_inter_left _ hSeg_sub)
        (hLat_ext T_k (List.mem_append_left _ h1))
    · rcases List.mem_cons.mp h2 with rfl | h2'
      · rw [hVerts_T₀] at hak_in hbk_in
        have hk_lt : k.val < M - 1 := by omega
        have hk_val_ne : k.val ≠ k_new_val := fun h => hk_ne (Fin.ext h)
        obtain ⟨_, hsk_ne_ip, hsk_mod⟩ := hSkipSurv hk_lt hk_val_ne
        have hs0 : skipIdx k.val < Q.length := by rw [hQLen]; exact hSkipLt hk_lt
        have hr1 : (k.val + 1) % Q_sub.length < Q_sub.length :=
          Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)
        have hmod_k : (k.val + 1) % Q_sub.length = (k.val + 1) % (M - 1) :=
          congrArg ((k.val + 1) % ·) hQsub_len
        have hs1 : skipIdx ((k.val + 1) % Q_sub.length) < Q.length := by
          rw [hmod_k, hQLen]; exact hSkipLt (Nat.mod_lt _ (by omega))
        have hak_eq : a_k = Q[skipIdx k.val]'hs0 := hQsub_get k.val k.isLt hs0
        have hbk_eq : b_k = Q[(skipIdx k.val + 1) % M]'(Nat.lt_of_lt_of_eq
            (Nat.mod_lt _ (by omega)) hQLen.symm) := by
          dsimp only [b_k]
          rw [hQsub_get _ hr1 hs1]
          exact hIdxEq Q _ _ hs1 _ (by rw [hmod_k, hsk_mod])
        have hak_ne_qp : a_k ≠ q_prev := by
          rw [hak_eq]
          exact hQInj ⟨skipIdx k.val, hs0⟩ ⟨(i.val + M - 1) % M, hqp_ltQ⟩
            (fun h => hsk_ne_ip (Fin.mk.inj h))
        have hNotBoth : ¬ (q_prev ∈ ({a_k, b_k} : Set (ℝ × ℝ)) ∧
            q_next ∈ ({a_k, b_k} : Set (ℝ × ℝ))) := by
          rintro ⟨h1, h2⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
          have hqp_bk : q_prev = b_k := h1.resolve_left (Ne.symm hak_ne_qp)
          have hqn_ak : q_next = a_k := by
            rcases h2 with h2a | h2b
            · exact h2a
            · exact absurd (hqp_bk.trans h2b.symm) hq_pn
          have hIdx1 : skipIdx k.val = (i.val + 1) % M := by
            by_contra hne
            exact hQInj ⟨skipIdx k.val, hs0⟩ ⟨(i.val + 1) % M, hqn_ltQ⟩
              (fun h => hne (Fin.mk.inj h)) (hak_eq.symm.trans hqn_ak.symm)
          have hIdx2 : (skipIdx k.val + 1) % M = (i.val + M - 1) % M := by
            by_contra hne
            have hlt_sk1 : (skipIdx k.val + 1) % M < Q.length :=
              Nat.lt_of_lt_of_eq (Nat.mod_lt _ (by omega)) hQLen.symm
            exact hQInj ⟨(skipIdx k.val + 1) % M, hlt_sk1⟩ ⟨(i.val + M - 1) % M, hqp_ltQ⟩
              (fun h => hne (Fin.mk.inj h)) (hbk_eq.symm.trans hqp_bk.symm)
          rw [hIdx1] at hIdx2
          exact hin_succ_ne_ip hIdx2
        have hSubPair : ({a_k, b_k} : Set (ℝ × ℝ)) ⊆ {q_prev, q_next, u₀} := by
          intro x hx
          rcases hx with rfl | rfl <;> assumption
        refine Set.Subset.trans Set.inter_subset_left ?_
        rw [← convexHull_pair]
        exact hSubSegHelper _ hSubPair hNotBoth
      · exact Set.Subset.trans (Set.inter_subset_inter_left _ hSeg_sub)
          (hLat_ext T_k (List.mem_append_right _ h2'))

  
  set b_prev : Fin N := cyc[(i.val + M - 1) % M]'hip_lt
  set b_cur : Fin N := cyc[i.val]'hi_lt
  set b_next : Fin N := cyc[(i.val + 1) % M]'hin_lt
  set tris' : List (Finset (Fin N)) := tris.erase f₀
  obtain ⟨hb_pc, hb_cn, hb_pn, hFactA, hFactB⟩ := hS3 N tris cyc i f₀ hDisk hWalk hEar
  change b_prev ≠ b_cur at hb_pc
  change b_cur ≠ b_next at hb_cn
  change b_prev ≠ b_next at hb_pn
  change ∀ w ∈ surf2Carrier N tris',
    w ∈ surf2BdryCarrier N tris ↔ w ∈ surf2BdryCarrier N tris' ∧ ¬ (0 < w b_prev ∧ 0 < w b_next) at hFactA
  change ∀ w ∈ simplexCarrier N f₀,
    w ∈ surf2BdryCarrier N tris ↔ w b_next = 0 ∨ w b_prev = 0 at hFactB

  obtain ⟨⟨A₀, hEq_A₀⟩, ⟨f_T₀, hf_T₀_erase, hSub_fT₀⟩⟩ := hPiece' T₀ hT₀_mem
  have hf_T₀_mem : f_T₀ ∈ tris := List.mem_of_mem_erase hf_T₀_erase

  have hΦ'_endpoints : Φ' q_prev = stdSimplexVert N b_prev ∧ Φ' q_next = stdSimplexVert N b_next := by
    have hk_cyc : k_new.val < cyc_sub.length := by omega
    have hj_cyc : (k_new.val + 1) % cyc_sub.length < Q_sub.length := by
      rw [← hQsub_eq_cycsub]; exact Nat.mod_lt _ (Nat.zero_lt_of_lt k_new.isLt)
    have hEqMod : (k_new.val + 1) % cyc_sub.length = (k_new.val + 1) % Q_sub.length :=
      congrArg ((k_new.val + 1) % ·) hQsub_eq_cycsub.symm
    have hCyc0 : cyc_sub[k_new.val]'hk_cyc = b_prev := by
      have hs : skipIdx k_new.val < cyc.length := hSkipLt hk_new_lt
      rw [hCycsub_get k_new.val hk_cyc hs]
      exact hIdxEq cyc _ _ hs hip_lt hk_new_skip0
    have hCyc1 : cyc_sub[(k_new.val + 1) % cyc_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk_cyc)) =
        b_next := by
      have hmod' : (k_new.val + 1) % cyc_sub.length = (k_new_val + 1) % (M - 1) := by
        dsimp only [k_new]; rw [hCycsub_len]
      have hr : (k_new.val + 1) % cyc_sub.length < cyc_sub.length :=
        Nat.mod_lt _ (Nat.zero_lt_of_lt hk_cyc)
      have hs : skipIdx ((k_new.val + 1) % cyc_sub.length) < cyc.length := by
        rw [hmod']; exact hSkipLt (Nat.mod_lt _ (by omega))
      rw [hCycsub_get _ hr hs]
      exact hIdxEq cyc _ _ hs hin_lt (by rw [hmod', hk_new_skip1])
    have hQ1 : Q_sub[(k_new.val + 1) % cyc_sub.length]'hj_cyc = q_next := by
      rw [hIdxEq Q_sub _ _ hj_cyc (Nat.mod_lt _ (Nat.zero_lt_of_lt k_new.isLt)) hEqMod, hQsub_knew1]
    have h0 := hEdgeParam' ⟨k_new.val, hk_cyc⟩ k_new.isLt hj_cyc 0 ⟨le_rfl, zero_le_one⟩
    have h1 := hEdgeParam' ⟨k_new.val, hk_cyc⟩ k_new.isLt hj_cyc 1 ⟨zero_le_one, le_rfl⟩
    dsimp only at h0 h1
    rw [hQsub_knew0, hQ1, hCyc0, hCyc1] at h0 h1
    simp only [sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add] at h0 h1
    exact ⟨h0, h1⟩

  have hqp_in_T₀ : q_prev ∈ triHull2D T₀ := subset_convexHull ℝ _ hqp_T₀
  have hqn_in_T₀ : q_next ∈ triHull2D T₀ := subset_convexHull ℝ _ hqn_T₀
  have hAq_prev : A₀ q_prev = stdSimplexVert N b_prev :=
    (hEq_A₀ hqp_in_T₀).symm.trans hΦ'_endpoints.1
  have hAq_next : A₀ q_next = stdSimplexVert N b_next :=
    (hEq_A₀ hqn_in_T₀).symm.trans hΦ'_endpoints.2

  set m₀ : ℝ × ℝ := (1 / 2 : ℝ) • (q_cur + u₀)
  set t₁ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := (q_prev, q_cur, m₀)
  set t₂ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := (q_cur, q_next, m₀)
  set t₃ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := (q_next, u₀, m₀)
  set t₄ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := (u₀, q_prev, m₀)
  set pTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) := l₁ ++ [t₁, t₂, t₃, t₄] ++ l₂

  obtain ⟨ψ, Φ_loc, A₁, A₂, A₃, A₄, hUnion4, hEq_Φ1, hEq_Φ2, hEq_Φ3, hEq_Φ4,
    hBij_Φ, hBij_ψ, hΦ_eq_A0ψ, hLatFix, hEarBdry, hEdgeParam_loc⟩ :=
    hS2 N b_prev b_cur b_next q_prev q_cur q_next u₀ lam A₀
      hb_pc hb_cn hb_pn ⟨hlam0, hlam1⟩ hD₀ hQcur hAq_prev hAq_next

  
  obtain ⟨hRec0, hUniq0, hHull0, hInt0⟩ := hTriBary q_prev q_next u₀ hD₀
  let β₀ : ℝ × ℝ → ℝ := fun p => det2D (p - q_prev) (u₀ - q_prev) / D₀
  let γ₀ : ℝ × ℝ → ℝ := fun p => det2D (q_next - q_prev) (p - q_prev) / D₀
  let α₀ : ℝ × ℝ → ℝ := fun p => 1 - β₀ p - γ₀ p
  change ∀ p : ℝ × ℝ, p = α₀ p • q_prev + β₀ p • q_next + γ₀ p • u₀ at hRec0
  let L_A : ℝ × ℝ → ℝ := fun p => lam * α₀ p - (1 - lam) * β₀ p
  let L_L : ℝ × ℝ → ℝ := fun p => β₀ p - lam * γ₀ p
  let L_R : ℝ × ℝ → ℝ := fun p => α₀ p - (1 - lam) * γ₀ p
  have hSyz : ∀ p : ℝ × ℝ, L_A p = lam * L_R p - (1 - lam) * L_L p := fun p => by
    dsimp only [L_A, L_R, L_L]; ring
  have hSum0 : ∀ p : ℝ × ℝ, α₀ p + β₀ p + γ₀ p = 1 := fun p => by
    dsimp only [α₀]; ring

  have hDet1 : 0 < det2D (t₁.2.1 - t₁.1) (t₁.2.2 - t₁.1) := by
    have hEq : det2D (t₁.2.1 - t₁.1) (t₁.2.2 - t₁.1) = (lam / 2) * D₀ := by
      dsimp only [t₁, m₀, D₀, det2D]; rw [hQcur]
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub, smul_eq_mul]; ring
    rw [hEq]; exact mul_pos (by linarith) hD₀
  have hDet2 : 0 < det2D (t₂.2.1 - t₂.1) (t₂.2.2 - t₂.1) := by
    have hEq : det2D (t₂.2.1 - t₂.1) (t₂.2.2 - t₂.1) = ((1 - lam) / 2) * D₀ := by
      dsimp only [t₂, m₀, D₀, det2D]; rw [hQcur]
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub, smul_eq_mul]; ring
    rw [hEq]; exact mul_pos (by linarith) hD₀
  have hDet3 : 0 < det2D (t₃.2.1 - t₃.1) (t₃.2.2 - t₃.1) := by
    have hEq : det2D (t₃.2.1 - t₃.1) (t₃.2.2 - t₃.1) = ((1 - lam) / 2) * D₀ := by
      dsimp only [t₃, m₀, D₀, det2D]; rw [hQcur]
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub, smul_eq_mul]; ring
    rw [hEq]; exact mul_pos (by linarith) hD₀
  have hDet4 : 0 < det2D (t₄.2.1 - t₄.1) (t₄.2.2 - t₄.1) := by
    have hEq : det2D (t₄.2.1 - t₄.1) (t₄.2.2 - t₄.1) = (lam / 2) * D₀ := by
      dsimp only [t₄, m₀, D₀, det2D]; rw [hQcur]
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub, smul_eq_mul]; ring
    rw [hEq]; exact mul_pos (by linarith) hD₀

  obtain ⟨_, hUniq1, hHull1, hInt1⟩ := hTriBary q_prev q_cur m₀ hDet1
  obtain ⟨_, hUniq2, hHull2, hInt2⟩ := hTriBary q_cur q_next m₀ hDet2
  obtain ⟨_, hUniq3, hHull3, hInt3⟩ := hTriBary q_next u₀ m₀ hDet3
  obtain ⟨_, hUniq4, hHull4, hInt4⟩ := hTriBary u₀ q_prev m₀ hDet4

  
  have hc1_bary : ∀ p : ℝ × ℝ,
      let w1 := L_A p / lam; let w2 := L_L p / lam; let w3 := 2 * γ₀ p
      w1 + w2 + w3 = 1 ∧ p = w1 • q_prev + w2 • q_cur + w3 • m₀ := by
    intro p; dsimp only
    refine ⟨by dsimp only [L_A, L_L, α₀]; field_simp [hlam_ne]; ring, ?_⟩
    nth_rw 1 [hRec0 p]
    dsimp only [L_A, L_L, α₀, m₀]; rw [hQcur]
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;>
      field_simp [hlam_ne] <;> ring
  have hc2_bary : ∀ p : ℝ × ℝ,
      let w1 := L_R p / (1 - lam); let w2 := -L_A p / (1 - lam); let w3 := 2 * γ₀ p
      w1 + w2 + w3 = 1 ∧ p = w1 • q_cur + w2 • q_next + w3 • m₀ := by
    intro p; dsimp only
    refine ⟨by dsimp only [L_A, L_R, α₀]; field_simp [h1lam_ne]; ring, ?_⟩
    nth_rw 1 [hRec0 p]
    dsimp only [L_A, L_R, α₀, m₀]; rw [hQcur]
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;>
      field_simp [h1lam_ne] <;> ring
  have hc3_bary : ∀ p : ℝ × ℝ,
      let w1 := -L_A p / (1 - lam); let w2 := -L_R p / (1 - lam); let w3 := 2 * α₀ p / (1 - lam)
      w1 + w2 + w3 = 1 ∧ p = w1 • q_next + w2 • u₀ + w3 • m₀ := by
    intro p; dsimp only
    refine ⟨by dsimp only [L_A, L_R, α₀]; field_simp [h1lam_ne]; ring, ?_⟩
    nth_rw 1 [hRec0 p]
    dsimp only [L_A, L_R, α₀, m₀]; rw [hQcur]
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;>
      field_simp [h1lam_ne] <;> ring
  have hc4_bary : ∀ p : ℝ × ℝ,
      let w1 := -L_L p / lam; let w2 := L_A p / lam; let w3 := 2 * β₀ p / lam
      w1 + w2 + w3 = 1 ∧ p = w1 • u₀ + w2 • q_prev + w3 • m₀ := by
    intro p; dsimp only
    refine ⟨by dsimp only [L_A, L_L, α₀]; field_simp [hlam_ne]; ring, ?_⟩
    nth_rw 1 [hRec0 p]
    dsimp only [L_A, L_L, α₀, m₀]; rw [hQcur]
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;>
      field_simp [hlam_ne] <;> ring

  have ht1_char : ∀ p : ℝ × ℝ,
      (p ∈ triHull2D t₁ ↔ 0 ≤ L_A p ∧ 0 ≤ L_L p ∧ 0 ≤ γ₀ p) ∧
      (p ∈ interior (triHull2D t₁) → 0 < L_A p ∧ 0 < L_L p) := by
    intro p
    obtain ⟨hs, hrec⟩ := hc1_bary p
    have hU := hUniq1 _ _ _ hs; dsimp only at hU; rw [← hrec] at hU
    refine ⟨?_, ?_⟩
    · rw [hHull1 p]; dsimp only; rw [hU.1, hU.2.1, hU.2.2]
      constructor
      · rintro ⟨h1, h2, h3⟩
        have hLA := mul_nonneg h1 (le_of_lt hlam0); rw [div_mul_cancel₀ _ hlam_ne] at hLA
        have hLL := mul_nonneg h2 (le_of_lt hlam0); rw [div_mul_cancel₀ _ hlam_ne] at hLL
        exact ⟨hLA, hLL, by linarith⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨div_nonneg h1 (le_of_lt hlam0), div_nonneg h2 (le_of_lt hlam0), by linarith⟩
    · intro hp_int
      rw [hInt1 p] at hp_int; dsimp only at hp_int; rw [hU.1, hU.2.1] at hp_int
      have hLA := mul_pos hp_int.1 hlam0; rw [div_mul_cancel₀ _ hlam_ne] at hLA
      have hLL := mul_pos hp_int.2.1 hlam0; rw [div_mul_cancel₀ _ hlam_ne] at hLL
      exact ⟨hLA, hLL⟩

  have ht2_char : ∀ p : ℝ × ℝ,
      (p ∈ triHull2D t₂ ↔ L_A p ≤ 0 ∧ 0 ≤ L_R p ∧ 0 ≤ γ₀ p) ∧
      (p ∈ interior (triHull2D t₂) → L_A p < 0 ∧ 0 < L_R p) := by
    intro p
    obtain ⟨hs, hrec⟩ := hc2_bary p
    have hU := hUniq2 _ _ _ hs; dsimp only at hU; rw [← hrec] at hU
    refine ⟨?_, ?_⟩
    · rw [hHull2 p]; dsimp only; rw [hU.1, hU.2.1, hU.2.2]
      constructor
      · rintro ⟨h1, h2, h3⟩
        have hLR := mul_nonneg h1 (le_of_lt h1lam0); rw [div_mul_cancel₀ _ h1lam_ne] at hLR
        have hLA := mul_nonneg h2 (le_of_lt h1lam0); rw [div_mul_cancel₀ _ h1lam_ne] at hLA
        exact ⟨by linarith, hLR, by linarith⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨div_nonneg h2 (le_of_lt h1lam0), div_nonneg (by linarith) (le_of_lt h1lam0), by linarith⟩
    · intro hp_int
      rw [hInt2 p] at hp_int; dsimp only at hp_int; rw [hU.1, hU.2.1] at hp_int
      have hLR := mul_pos hp_int.1 h1lam0; rw [div_mul_cancel₀ _ h1lam_ne] at hLR
      have hLA := mul_pos hp_int.2.1 h1lam0; rw [div_mul_cancel₀ _ h1lam_ne] at hLA
      exact ⟨by linarith, hLR⟩

  have ht3_char : ∀ p : ℝ × ℝ,
      (p ∈ triHull2D t₃ ↔ L_A p ≤ 0 ∧ L_R p ≤ 0 ∧ 0 ≤ α₀ p) ∧
      (p ∈ interior (triHull2D t₃) → L_A p < 0 ∧ L_R p < 0) := by
    intro p
    obtain ⟨hs, hrec⟩ := hc3_bary p
    have hU := hUniq3 _ _ _ hs; dsimp only at hU; rw [← hrec] at hU
    refine ⟨?_, ?_⟩
    · rw [hHull3 p]; dsimp only; rw [hU.1, hU.2.1, hU.2.2]
      constructor
      · rintro ⟨h1, h2, h3⟩
        have hLA := mul_nonneg h1 (le_of_lt h1lam0); rw [div_mul_cancel₀ _ h1lam_ne] at hLA
        have hLR := mul_nonneg h2 (le_of_lt h1lam0); rw [div_mul_cancel₀ _ h1lam_ne] at hLR
        have hα := mul_nonneg h3 (le_of_lt h1lam0); rw [div_mul_cancel₀ _ h1lam_ne] at hα
        exact ⟨by linarith, by linarith, by linarith⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨div_nonneg (by linarith) (le_of_lt h1lam0),
          div_nonneg (by linarith) (le_of_lt h1lam0),
          div_nonneg (by linarith) (le_of_lt h1lam0)⟩
    · intro hp_int
      rw [hInt3 p] at hp_int; dsimp only at hp_int; rw [hU.1, hU.2.1] at hp_int
      have hLA := mul_pos hp_int.1 h1lam0; rw [div_mul_cancel₀ _ h1lam_ne] at hLA
      have hLR := mul_pos hp_int.2.1 h1lam0; rw [div_mul_cancel₀ _ h1lam_ne] at hLR
      exact ⟨by linarith, by linarith⟩

  have ht4_char : ∀ p : ℝ × ℝ,
      (p ∈ triHull2D t₄ ↔ 0 ≤ L_A p ∧ L_L p ≤ 0 ∧ 0 ≤ β₀ p) ∧
      (p ∈ interior (triHull2D t₄) → 0 < L_A p ∧ L_L p < 0) := by
    intro p
    obtain ⟨hs, hrec⟩ := hc4_bary p
    have hU := hUniq4 _ _ _ hs; dsimp only at hU; rw [← hrec] at hU
    refine ⟨?_, ?_⟩
    · rw [hHull4 p]; dsimp only; rw [hU.1, hU.2.1, hU.2.2]
      constructor
      · rintro ⟨h1, h2, h3⟩
        have hLL := mul_nonneg h1 (le_of_lt hlam0); rw [div_mul_cancel₀ _ hlam_ne] at hLL
        have hLA := mul_nonneg h2 (le_of_lt hlam0); rw [div_mul_cancel₀ _ hlam_ne] at hLA
        have hβ := mul_nonneg h3 (le_of_lt hlam0); rw [div_mul_cancel₀ _ hlam_ne] at hβ
        exact ⟨hLA, by linarith, by linarith⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨div_nonneg (by linarith) (le_of_lt hlam0),
          div_nonneg h1 (le_of_lt hlam0),
          div_nonneg (by linarith) (le_of_lt hlam0)⟩
    · intro hp_int
      rw [hInt4 p] at hp_int; dsimp only at hp_int; rw [hU.1, hU.2.1] at hp_int
      have hLL := mul_pos hp_int.1 hlam0; rw [div_mul_cancel₀ _ hlam_ne] at hLL
      have hLA := mul_pos hp_int.2.1 hlam0; rw [div_mul_cancel₀ _ hlam_ne] at hLA
      exact ⟨hLA, by linarith⟩

  have ht_sub_T₀ : ∀ T ∈ ([t₁, t₂, t₃, t₄] : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
      triHull2D T ⊆ triHull2D T₀ := by
    intro T hT p hp
    rw [hHull_T₀, hUnion4]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl hp)
    · exact Or.inl (Or.inr hp)
    · exact Or.inr (Or.inl hp)
    · exact Or.inr (Or.inr hp)

  
  have hv_qp : α₀ q_prev = 1 ∧ β₀ q_prev = 0 ∧ γ₀ q_prev = 0 := by
    have h := hUniq0 1 0 0 (by ring); dsimp only at h
    have heq : (1 : ℝ) • q_prev + (0 : ℝ) • q_next + (0 : ℝ) • u₀ = q_prev := by simp
    rwa [heq] at h
  have hv_qn : α₀ q_next = 0 ∧ β₀ q_next = 1 ∧ γ₀ q_next = 0 := by
    have h := hUniq0 0 1 0 (by ring); dsimp only at h
    have heq : (0 : ℝ) • q_prev + (1 : ℝ) • q_next + (0 : ℝ) • u₀ = q_next := by simp
    rwa [heq] at h
  have hv_u0 : α₀ u₀ = 0 ∧ β₀ u₀ = 0 ∧ γ₀ u₀ = 1 := by
    have h := hUniq0 0 0 1 (by ring); dsimp only at h
    have heq : (0 : ℝ) • q_prev + (0 : ℝ) • q_next + (1 : ℝ) • u₀ = u₀ := by simp
    rwa [heq] at h
  have hv_qc : α₀ q_cur = 1 - lam ∧ β₀ q_cur = lam ∧ γ₀ q_cur = 0 := by
    have h := hUniq0 (1 - lam) lam 0 (by ring); dsimp only at h
    have heq : (1 - lam) • q_prev + lam • q_next + (0 : ℝ) • u₀ = q_cur := by
      rw [hQcur]; simp
    rwa [heq] at h
  have hv_m0 : α₀ m₀ = (1 - lam) / 2 ∧ β₀ m₀ = lam / 2 ∧ γ₀ m₀ = 1 / 2 := by
    have h := hUniq0 ((1 - lam) / 2) (lam / 2) (1 / 2) (by ring); dsimp only at h
    have heq : ((1 - lam) / 2) • q_prev + (lam / 2) • q_next + (1 / 2 : ℝ) • u₀ = m₀ := by
      dsimp only [m₀]; rw [hQcur]
      ext <;> simp [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
    rwa [heq] at h

  have hqp_ne_u0 : q_prev ≠ u₀ := fun h => by have := hv_qp.1; rw [h, hv_u0.1] at this; norm_num at this
  have hqn_ne_u0 : q_next ≠ u₀ := fun h => by have := hv_qn.2.1; rw [h, hv_u0.2.1] at this; norm_num at this

  have hm0_not_ext : ∀ T ∈ l₁ ++ l₂, m₀ ∉ tri2Verts T := by
    intro T hT hm_in
    have hm_T₀ : m₀ ∈ triHull2D T₀ := by
      rw [hHull_T₀, hHull0 m₀]; dsimp only
      change 0 ≤ α₀ m₀ ∧ 0 ≤ β₀ m₀ ∧ 0 ≤ γ₀ m₀
      rw [hv_m0.1, hv_m0.2.1, hv_m0.2.2]
      exact ⟨by linarith, by linarith, by norm_num⟩
    have hm_lat := hLat_ext T hT ⟨subset_convexHull ℝ _ hm_in, hm_T₀⟩
    rcases hm_lat with hnu | hup
    · rw [segment_eq_image] at hnu
      rcases hnu with ⟨θ, _, hθ_eq⟩; dsimp only at hθ_eq
      have heq : (0 : ℝ) • q_prev + (1 - θ) • q_next + θ • u₀ = m₀ := by simp [hθ_eq]
      have hU := hUniq0 0 (1 - θ) θ (by ring); dsimp only at hU; rw [heq] at hU
      have hα : α₀ m₀ = 0 := hU.1
      linarith [hv_m0.1]
    · rw [segment_eq_image] at hup
      rcases hup with ⟨θ, _, hθ_eq⟩; dsimp only at hθ_eq
      have heq : θ • q_prev + (0 : ℝ) • q_next + (1 - θ) • u₀ = m₀ := by
        rw [← hθ_eq]; simp [add_comm]
      have hU := hUniq0 θ 0 (1 - θ) (by ring); dsimp only at hU; rw [heq] at hU
      have hβ : β₀ m₀ = 0 := hU.2.1
      linarith [hv_m0.2.1]

  
  have hClause2 : ∀ T ∈ pTris, 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) := by
    intro T hT
    dsimp only [pTris] at hT
    rcases List.mem_append.mp hT with hL14 | hL2
    · rcases List.mem_append.mp hL14 with hL1 | h4
      · exact hDet' T (by rw [hpTris'_eq]; exact List.mem_append_left _ hL1)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h4
        rcases h4 with rfl | rfl | rfl | rfl
        · exact hDet1
        · exact hDet2
        · exact hDet3
        · exact hDet4
    · exact hDet' T (by rw [hpTris'_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hL2))

  
  have hpTris_len : pTris.length = l₁.length + 4 + l₂.length := by
    simp [pTris]; omega
  have hpTris'_len : pTris'.length = l₁.length + 1 + l₂.length := by
    simp [hpTris'_eq]; omega

  have hGetMid4 : ∀ (r : Fin pTris.length)
      (_hlo : l₁.length ≤ r.val) (_hhi : r.val < l₁.length + 4),
      pTris[r.val]'r.isLt = ([t₁, t₂, t₃, t₄])[r.val - l₁.length]'(by
        simp only [List.length_cons, List.length_nil]; omega) := by
    intro r hlo hhi
    dsimp only [pTris]
    have hlt14 : r.val < (l₁ ++ [t₁, t₂, t₃, t₄]).length := by simp; omega
    rw [List.getElem_append_left hlt14, List.getElem_append_right hlo]

  have hGetExt : ∀ (r : Fin pTris.length),
      ¬ (l₁.length ≤ r.val ∧ r.val < l₁.length + 4) →
      ∃ r' : Fin pTris'.length,
        r'.val = (if r.val < l₁.length then r.val else r.val - 3) ∧
        r'.val ≠ l₁.length ∧
        pTris[r.val]'r.isLt = pTris'[r'.val]'r'.isLt ∧
        pTris[r.val]'r.isLt ∈ l₁ ++ l₂ := by
    intro r hnot
    by_cases hlt : r.val < l₁.length
    · have hr'_lt : r.val < pTris'.length := by omega
      refine ⟨⟨r.val, hr'_lt⟩, by simp [hlt], by dsimp only; omega, ?_, ?_⟩
      · dsimp only [pTris]
        have hlt14 : r.val < (l₁ ++ [t₁, t₂, t₃, t₄]).length := by simp; omega
        rw [List.getElem_append_left hlt14, List.getElem_append_left hlt]
        simp only [hpTris'_eq, List.getElem_append_left hlt]
      · dsimp only [pTris]
        have hlt14 : r.val < (l₁ ++ [t₁, t₂, t₃, t₄]).length := by simp; omega
        rw [List.getElem_append_left hlt14, List.getElem_append_left hlt]
        exact List.mem_append_left _ (List.getElem_mem _)
    · have hge4 : l₁.length + 4 ≤ r.val := by omega
      have hr'_lt : r.val - 3 < pTris'.length := by omega
      refine ⟨⟨r.val - 3, hr'_lt⟩, by simp [hlt], by dsimp only; omega, ?_, ?_⟩
      · dsimp only [pTris]
        have hlen14 : (l₁ ++ [t₁, t₂, t₃, t₄]).length = l₁.length + 4 := by simp
        have hge14 : (l₁ ++ [t₁, t₂, t₃, t₄]).length ≤ r.val := by omega
        rw [List.getElem_append_right hge14]
        have hge1 : l₁.length ≤ r.val - 3 := by omega
        simp only [hpTris'_eq, List.getElem_append_right hge1]
        have hsub : r.val - 3 - l₁.length = (r.val - (l₁ ++ [t₁, t₂, t₃, t₄]).length) + 1 := by
          rw [hlen14]; omega
        simp only [hsub, List.getElem_cons_succ]
      · dsimp only [pTris]
        have hlen14 : (l₁ ++ [t₁, t₂, t₃, t₄]).length = l₁.length + 4 := by simp
        have hge14 : (l₁ ++ [t₁, t₂, t₃, t₄]).length ≤ r.val := by omega
        rw [List.getElem_append_right hge14]
        exact List.mem_append_right _ (List.getElem_mem _)

  
  have hVerts4_ne : ∀ (a b : Fin 4), a ≠ b →
      tri2Verts (([t₁, t₂, t₃, t₄])[a.val]'a.isLt) ≠
      tri2Verts (([t₁, t₂, t₃, t₄])[b.val]'b.isLt) := by
    have hqp_not_t2 : q_prev ∉ tri2Verts t₂ := by
      simp only [t₂, tri2Verts, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      refine ⟨hq_pc, hq_pn, fun h => ?_⟩
      have := hv_qp.2.2; rw [h, hv_m0.2.2] at this; norm_num at this
    have hqp_not_t3 : q_prev ∉ tri2Verts t₃ := by
      simp only [t₃, tri2Verts, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      refine ⟨hq_pn, hqp_ne_u0, fun h => ?_⟩
      have := hv_qp.2.2; rw [h, hv_m0.2.2] at this; norm_num at this
    have hu0_not_t1 : u₀ ∉ tri2Verts t₁ := by
      simp only [t₁, tri2Verts, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      refine ⟨hqp_ne_u0.symm, fun h => ?_, fun h => ?_⟩
      · have := hv_u0.2.2; rw [h, hv_qc.2.2] at this; norm_num at this
      · have := hv_u0.2.2; rw [h, hv_m0.2.2] at this; norm_num at this
    have hu0_not_t2 : u₀ ∉ tri2Verts t₂ := by
      simp only [t₂, tri2Verts, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      refine ⟨fun h => ?_, hqn_ne_u0.symm, fun h => ?_⟩
      · have := hv_u0.2.2; rw [h, hv_qc.2.2] at this; norm_num at this
      · have := hv_u0.2.2; rw [h, hv_m0.2.2] at this; norm_num at this
    have hqn_not_t4 : q_next ∉ tri2Verts t₄ := by
      simp only [t₄, tri2Verts, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      refine ⟨hqn_ne_u0, hq_pn.symm, fun h => ?_⟩
      have := hv_qn.2.2; rw [h, hv_m0.2.2] at this; norm_num at this
    intro a b hab hEq
    fin_cases a <;> fin_cases b
    · exact hab rfl
    · exact hqp_not_t2 (hEq ▸ by simp [t₁, tri2Verts])
    · exact hqp_not_t3 (hEq ▸ by simp [t₁, tri2Verts])
    · exact hu0_not_t1 (hEq.symm ▸ by simp [t₄, tri2Verts])
    · exact hqp_not_t2 (hEq.symm ▸ by simp [t₁, tri2Verts])
    · exact hab rfl
    · exact hu0_not_t2 (hEq.symm ▸ by simp [t₃, tri2Verts])
    · exact hu0_not_t2 (hEq.symm ▸ by simp [t₄, tri2Verts])
    · exact hqp_not_t3 (hEq.symm ▸ by simp [t₁, tri2Verts])
    · exact hu0_not_t2 (hEq ▸ by simp [t₃, tri2Verts])
    · exact hab rfl
    · exact hqn_not_t4 (hEq ▸ by simp [t₃, tri2Verts])
    · exact hu0_not_t1 (hEq ▸ by simp [t₄, tri2Verts])
    · exact hu0_not_t2 (hEq ▸ by simp [t₄, tri2Verts])
    · exact hqn_not_t4 (hEq.symm ▸ by simp [t₃, tri2Verts])
    · exact hab rfl

  have hm0_in_mid4 : ∀ (a : Fin 4), m₀ ∈ tri2Verts (([t₁, t₂, t₃, t₄])[a.val]'a.isLt) := by
    intro a; fin_cases a <;> simp [t₁, t₂, t₃, t₄, tri2Verts]

  have hClause3 : ∀ r s : Fin pTris.length, r ≠ s →
      tri2Verts (pTris[r.val]'r.isLt) ≠ tri2Verts (pTris[s.val]'s.isLt) := by
    intro r s hrs hEq
    by_cases hr_mid : l₁.length ≤ r.val ∧ r.val < l₁.length + 4 <;>
      by_cases hs_mid : l₁.length ≤ s.val ∧ s.val < l₁.length + 4
    · rw [hGetMid4 r hr_mid.1 hr_mid.2, hGetMid4 s hs_mid.1 hs_mid.2] at hEq
      exact hVerts4_ne ⟨r.val - l₁.length, by omega⟩ ⟨s.val - l₁.length, by omega⟩
        (fun h => hrs (Fin.ext (by have := Fin.mk.inj h; omega))) hEq
    · obtain ⟨_, _, _, _, hs_mem⟩ := hGetExt s hs_mid
      rw [hGetMid4 r hr_mid.1 hr_mid.2] at hEq
      exact hm0_not_ext _ hs_mem (hEq ▸ hm0_in_mid4 ⟨r.val - l₁.length, by omega⟩)
    · obtain ⟨_, _, _, _, hr_mem⟩ := hGetExt r hr_mid
      rw [hGetMid4 s hs_mid.1 hs_mid.2] at hEq
      exact hm0_not_ext _ hr_mem (hEq.symm ▸ hm0_in_mid4 ⟨s.val - l₁.length, by omega⟩)
    · obtain ⟨r', hr'_val, _, hr'_eq, _⟩ := hGetExt r hr_mid
      obtain ⟨s', hs'_val, _, hs'_eq, _⟩ := hGetExt s hs_mid
      rw [hr'_eq, hs'_eq] at hEq
      refine hVertsNe' r' s' (fun h => hrs (Fin.ext ?_)) hEq
      have hval : r'.val = s'.val := Fin.mk.inj h
      rw [hr'_val, hs'_val] at hval
      split_ifs at hval <;> omega

  
  have hClause4 : ∀ T₁ ∈ pTris, ∀ T₂ ∈ pTris,
      triHull2D T₁ ∩ triHull2D T₂ = convexHull ℝ (tri2Verts T₁ ∩ tri2Verts T₂) := by
    have hPairSub : ∀ (a b : ℝ × ℝ) {T₁ T₂ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)},
        a ∈ tri2Verts T₁ ∩ tri2Verts T₂ → b ∈ tri2Verts T₁ ∩ tri2Verts T₂ →
        ∀ {p : ℝ × ℝ} (u v : ℝ), 0 ≤ u → 0 ≤ v → u + v = 1 → p = u • a + v • b →
        p ∈ convexHull ℝ (tri2Verts T₁ ∩ tri2Verts T₂) := by
      intro a b T₁ T₂ ha hb p u v hu hv huv hp
      rw [hp]
      exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ ha) (subset_convexHull ℝ _ hb) hu hv huv
    have hInternal4 : ∀ T₁ ∈ ([t₁, t₂, t₃, t₄] : List _), ∀ T₂ ∈ ([t₁, t₂, t₃, t₄] : List _),
        triHull2D T₁ ∩ triHull2D T₂ ⊆ convexHull ℝ (tri2Verts T₁ ∩ tri2Verts T₂) := by
      intro T₁ h1 T₂ h2 p ⟨hp1, hp2⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl
      · rw [Set.inter_self]; exact hp1
      · 
        have hLA0 : L_A p = 0 := le_antisymm ((ht2_char p).1.mp hp2).1 ((ht1_char p).1.mp hp1).1
        obtain ⟨hLL, hγ⟩ := ((ht1_char p).1.mp hp1).2
        obtain ⟨hs, hrec⟩ := hc1_bary p
        simp only [hLA0, zero_div, zero_smul, zero_add] at hs hrec
        exact hPairSub q_cur m₀ (by simp [t₁, t₂, tri2Verts]) (by simp [t₁, t₂, tri2Verts])
          (L_L p / lam) (2 * γ₀ p) (div_nonneg hLL (le_of_lt hlam0)) (by linarith) hs hrec
      · 
        have hLA0 : L_A p = 0 := le_antisymm ((ht3_char p).1.mp hp2).1 ((ht1_char p).1.mp hp1).1
        have hLL : 0 ≤ L_L p := ((ht1_char p).1.mp hp1).2.1
        have hLR : L_R p ≤ 0 := ((ht3_char p).1.mp hp2).2.1
        have hLL0 : L_L p = 0 := by
          have hs := hSyz p
          have h1 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hlam0) hLR
          have h2 := mul_nonneg (le_of_lt h1lam0) hLL
          have hm0 : (1 - lam) * L_L p = 0 := by linarith
          exact (mul_eq_zero.mp hm0).resolve_left h1lam_ne
        obtain ⟨hs, hrec⟩ := hc1_bary p
        simp only [hLA0, hLL0, zero_div, zero_smul, add_zero, zero_add] at hs hrec
        rw [hrec, hs, one_smul]
        exact subset_convexHull ℝ _ (by simp [t₁, t₃, tri2Verts])
      · 
        have hLL0 : L_L p = 0 := le_antisymm ((ht4_char p).1.mp hp2).2.1 ((ht1_char p).1.mp hp1).2.1
        have hLA : 0 ≤ L_A p := ((ht1_char p).1.mp hp1).1
        have hγ : 0 ≤ γ₀ p := ((ht1_char p).1.mp hp1).2.2
        obtain ⟨hs, hrec⟩ := hc1_bary p
        simp only [hLL0, zero_div, zero_smul, add_zero] at hs hrec
        exact hPairSub q_prev m₀ (by simp [t₁, t₄, tri2Verts]) (by simp [t₁, t₄, tri2Verts])
          (L_A p / lam) (2 * γ₀ p) (div_nonneg hLA (le_of_lt hlam0)) (by linarith) hs hrec
      · 
        have hLA0 : L_A p = 0 := le_antisymm ((ht2_char p).1.mp hp1).1 ((ht1_char p).1.mp hp2).1
        obtain ⟨hLL, hγ⟩ := ((ht1_char p).1.mp hp2).2
        obtain ⟨hs, hrec⟩ := hc1_bary p
        simp only [hLA0, zero_div, zero_smul, zero_add] at hs hrec
        exact hPairSub q_cur m₀ (by simp [t₁, t₂, tri2Verts]) (by simp [t₁, t₂, tri2Verts])
          (L_L p / lam) (2 * γ₀ p) (div_nonneg hLL (le_of_lt hlam0)) (by linarith) hs hrec
      · rw [Set.inter_self]; exact hp1
      · 
        have hLR0 : L_R p = 0 := le_antisymm ((ht3_char p).1.mp hp2).2.1 ((ht2_char p).1.mp hp1).2.1
        have hLA : L_A p ≤ 0 := ((ht2_char p).1.mp hp1).1
        have hγ : 0 ≤ γ₀ p := ((ht2_char p).1.mp hp1).2.2
        obtain ⟨hs, hrec⟩ := hc2_bary p
        simp only [hLR0, zero_div, zero_smul, zero_add] at hs hrec
        exact hPairSub q_next m₀ (by simp [t₂, t₃, tri2Verts]) (by simp [t₂, t₃, tri2Verts])
          (-L_A p / (1 - lam)) (2 * γ₀ p)
          (div_nonneg (by linarith) (le_of_lt h1lam0)) (by linarith) hs hrec
      · 
        have hLA0 : L_A p = 0 := le_antisymm ((ht2_char p).1.mp hp1).1 ((ht4_char p).1.mp hp2).1
        have hLR : 0 ≤ L_R p := ((ht2_char p).1.mp hp1).2.1
        have hLL : L_L p ≤ 0 := ((ht4_char p).1.mp hp2).2.1
        have hLR0 : L_R p = 0 := by
          have hs := hSyz p
          have h1 := mul_nonneg (le_of_lt hlam0) hLR
          have h2 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt h1lam0) hLL
          have hm0 : lam * L_R p = 0 := by linarith
          exact (mul_eq_zero.mp hm0).resolve_left hlam_ne
        obtain ⟨hs, hrec⟩ := hc2_bary p
        simp only [hLR0, hLA0, neg_zero, zero_div, zero_smul, add_zero, zero_add] at hs hrec
        rw [hrec, hs, one_smul]
        exact subset_convexHull ℝ _ (by simp [t₂, t₄, tri2Verts])
      · 
        have hLA0 : L_A p = 0 := le_antisymm ((ht3_char p).1.mp hp1).1 ((ht1_char p).1.mp hp2).1
        have hLL : 0 ≤ L_L p := ((ht1_char p).1.mp hp2).2.1
        have hLR : L_R p ≤ 0 := ((ht3_char p).1.mp hp1).2.1
        have hLL0 : L_L p = 0 := by
          have hs := hSyz p
          have h1 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hlam0) hLR
          have h2 := mul_nonneg (le_of_lt h1lam0) hLL
          have hm0 : (1 - lam) * L_L p = 0 := by linarith
          exact (mul_eq_zero.mp hm0).resolve_left h1lam_ne
        obtain ⟨hs, hrec⟩ := hc1_bary p
        simp only [hLA0, hLL0, zero_div, zero_smul, add_zero, zero_add] at hs hrec
        rw [hrec, hs, one_smul]
        exact subset_convexHull ℝ _ (by simp [t₁, t₃, tri2Verts])
      · 
        have hLR0 : L_R p = 0 := le_antisymm ((ht3_char p).1.mp hp1).2.1 ((ht2_char p).1.mp hp2).2.1
        have hLA : L_A p ≤ 0 := ((ht2_char p).1.mp hp2).1
        have hγ : 0 ≤ γ₀ p := ((ht2_char p).1.mp hp2).2.2
        obtain ⟨hs, hrec⟩ := hc2_bary p
        simp only [hLR0, zero_div, zero_smul, zero_add] at hs hrec
        exact hPairSub q_next m₀ (by simp [t₂, t₃, tri2Verts]) (by simp [t₂, t₃, tri2Verts])
          (-L_A p / (1 - lam)) (2 * γ₀ p)
          (div_nonneg (by linarith) (le_of_lt h1lam0)) (by linarith) hs hrec
      · rw [Set.inter_self]; exact hp1
      · 
        have hLA0 : L_A p = 0 := le_antisymm ((ht3_char p).1.mp hp1).1 ((ht4_char p).1.mp hp2).1
        obtain ⟨hLR, hα⟩ := ((ht3_char p).1.mp hp1).2
        obtain ⟨hs, hrec⟩ := hc3_bary p
        simp only [hLA0, neg_zero, zero_div, zero_smul, zero_add] at hs hrec
        exact hPairSub u₀ m₀ (by simp [t₃, t₄, tri2Verts]) (by simp [t₃, t₄, tri2Verts])
          (-L_R p / (1 - lam)) (2 * α₀ p / (1 - lam))
          (div_nonneg (by linarith) (le_of_lt h1lam0))
          (div_nonneg (by linarith) (le_of_lt h1lam0)) hs hrec
      · 
        have hLL0 : L_L p = 0 := le_antisymm ((ht4_char p).1.mp hp1).2.1 ((ht1_char p).1.mp hp2).2.1
        have hLA : 0 ≤ L_A p := ((ht1_char p).1.mp hp2).1
        have hγ : 0 ≤ γ₀ p := ((ht1_char p).1.mp hp2).2.2
        obtain ⟨hs, hrec⟩ := hc1_bary p
        simp only [hLL0, zero_div, zero_smul, add_zero] at hs hrec
        exact hPairSub q_prev m₀ (by simp [t₁, t₄, tri2Verts]) (by simp [t₁, t₄, tri2Verts])
          (L_A p / lam) (2 * γ₀ p) (div_nonneg hLA (le_of_lt hlam0)) (by linarith) hs hrec
      · 
        have hLA0 : L_A p = 0 := le_antisymm ((ht2_char p).1.mp hp2).1 ((ht4_char p).1.mp hp1).1
        have hLR : 0 ≤ L_R p := ((ht2_char p).1.mp hp2).2.1
        have hLL : L_L p ≤ 0 := ((ht4_char p).1.mp hp1).2.1
        have hLR0 : L_R p = 0 := by
          have hs := hSyz p
          have h1 := mul_nonneg (le_of_lt hlam0) hLR
          have h2 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt h1lam0) hLL
          have hm0 : lam * L_R p = 0 := by linarith
          exact (mul_eq_zero.mp hm0).resolve_left hlam_ne
        obtain ⟨hs, hrec⟩ := hc2_bary p
        simp only [hLR0, hLA0, neg_zero, zero_div, zero_smul, add_zero, zero_add] at hs hrec
        rw [hrec, hs, one_smul]
        exact subset_convexHull ℝ _ (by simp [t₂, t₄, tri2Verts])
      · 
        have hLA0 : L_A p = 0 := le_antisymm ((ht3_char p).1.mp hp2).1 ((ht4_char p).1.mp hp1).1
        obtain ⟨hLR, hα⟩ := ((ht3_char p).1.mp hp2).2
        obtain ⟨hs, hrec⟩ := hc3_bary p
        simp only [hLA0, neg_zero, zero_div, zero_smul, zero_add] at hs hrec
        exact hPairSub u₀ m₀ (by simp [t₃, t₄, tri2Verts]) (by simp [t₃, t₄, tri2Verts])
          (-L_R p / (1 - lam)) (2 * α₀ p / (1 - lam))
          (div_nonneg (by linarith) (le_of_lt h1lam0))
          (div_nonneg (by linarith) (le_of_lt h1lam0)) hs hrec
      · rw [Set.inter_self]; exact hp1

    have hMixed : ∀ T ∈ l₁ ++ l₂, ∀ t_r ∈ ([t₁, t₂, t₃, t₄] : List _),
        triHull2D T ∩ triHull2D t_r ⊆ convexHull ℝ (tri2Verts T ∩ tri2Verts t_r) := by
      intro T hT_l t_r htr p ⟨hpT, hptr⟩
      have hT_mem : T ∈ pTris' := by
        rw [hpTris'_eq]
        rcases List.mem_append.mp hT_l with h1 | h2
        · exact List.mem_append_left _ h1
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
      have hpT₀ : p ∈ triHull2D T₀ := ht_sub_T₀ t_r htr hptr
      have hpCap : p ∈ convexHull ℝ (tri2Verts T ∩ {q_prev, q_next, u₀}) := by
        rw [← hVerts_T₀, ← hInter' T hT_mem T₀ hT₀_mem]; exact ⟨hpT, hpT₀⟩
      let V_cap := tri2Verts T ∩ {q_prev, q_next, u₀}
      have hNotBoth := hUniq_T₀ T hT_l
      have hSingleMem : ∀ (x y : ℝ × ℝ), x ≠ y → V_cap ⊆ {x, y} → x ∈ convexHull ℝ V_cap → x ∈ V_cap := by
        intro x y hxy hsub hx_in
        by_contra hx_not
        have hsub_y : V_cap ⊆ {y} := by
          intro z hz
          rcases hsub hz with rfl | rfl
          · exact absurd hz hx_not
          · exact rfl
        have hxy_eq : x ∈ ({y} : Set (ℝ × ℝ)) := by
          have h1 : x ∈ convexHull ℝ ({y} : Set (ℝ × ℝ)) := convexHull_mono hsub_y hx_in
          rwa [convexHull_singleton] at h1
        exact hxy hxy_eq
      by_cases hqp_in : q_prev ∈ tri2Verts T
      · 
        have hqn_not : q_next ∉ tri2Verts T := fun h => hNotBoth ⟨hqp_in, h⟩
        have hV_sub : V_cap ⊆ {u₀, q_prev} := by
          rintro z ⟨hzT, hzv⟩
          rcases hzv with rfl | rfl | rfl
          · exact Or.inr rfl
          · exact absurd hzT hqn_not
          · exact Or.inl rfl
        have hp_seg : p ∈ segment ℝ u₀ q_prev := by
          rw [← convexHull_pair]; exact convexHull_mono hV_sub hpCap
        rw [segment_eq_image] at hp_seg
        rcases hp_seg with ⟨θ, ⟨hθ0, hθ1⟩, hθ_eq⟩; dsimp only at hθ_eq
        have heq0 : θ • q_prev + (0 : ℝ) • q_next + (1 - θ) • u₀ = p := by
          rw [← hθ_eq]; simp [add_comm]
        have hU := hUniq0 θ 0 (1 - θ) (by ring); dsimp only at hU; rw [heq0] at hU
        have hα : α₀ p = θ := hU.1
        have hβ : β₀ p = 0 := hU.2.1
        have hγ : γ₀ p = 1 - θ := hU.2.2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at htr
        rcases htr with rfl | rfl | rfl | rfl
        · 
          have hLL : 0 ≤ L_L p := ((ht1_char p).1.mp hptr).2.1
          dsimp only [L_L] at hLL; rw [hβ, hγ] at hLL
          have h1θ0 : 1 - θ = 0 := by
            have := mul_nonneg (le_of_lt hlam0) (show 0 ≤ 1 - θ by linarith)
            have hm : lam * (1 - θ) = 0 := by linarith
            exact (mul_eq_zero.mp hm).resolve_left hlam_ne
          have hp_eq : p = q_prev := by rw [← hθ_eq, h1θ0, show θ = 1 by linarith]; simp
          rw [hp_eq]
          exact subset_convexHull ℝ _ ⟨hqp_in, by simp [t₁, tri2Verts]⟩
        · 
          obtain ⟨hLA, hLR, _⟩ := (ht2_char p).1.mp hptr
          dsimp only [L_A, L_R] at hLA hLR; rw [hα, hβ] at hLA; rw [hα, hγ] at hLR
          have hθ_z : θ = 0 := by
            have := mul_nonneg (le_of_lt hlam0) hθ0
            have hm : lam * θ = 0 := by linarith
            exact (mul_eq_zero.mp hm).resolve_left hlam_ne
          have h1θ_z : 1 - θ = 0 := by
            have := mul_nonneg (le_of_lt h1lam0) (show 0 ≤ 1 - θ by linarith)
            have hm : (1 - lam) * (1 - θ) = 0 := by linarith
            exact (mul_eq_zero.mp hm).resolve_left h1lam_ne
          linarith
        · 
          have hLA : L_A p ≤ 0 := ((ht3_char p).1.mp hptr).1
          dsimp only [L_A] at hLA; rw [hα, hβ] at hLA
          have hθ_z : θ = 0 := by
            have := mul_nonneg (le_of_lt hlam0) hθ0
            have hm : lam * θ = 0 := by linarith
            exact (mul_eq_zero.mp hm).resolve_left hlam_ne
          have hp_eq : p = u₀ := by rw [← hθ_eq, hθ_z]; simp
          have hu0_cap : u₀ ∈ V_cap := hSingleMem u₀ q_prev hqp_ne_u0.symm hV_sub (hp_eq ▸ hpCap)
          rw [hp_eq]
          exact subset_convexHull ℝ _ ⟨hu0_cap.1, by simp [t₃, tri2Verts]⟩
        · 
          refine convexHull_mono ?_ hpCap
          intro z hz
          refine ⟨hz.1, ?_⟩
          rcases hV_sub hz with rfl | rfl <;> simp [t₄, tri2Verts]
      · 
        have hV_sub : V_cap ⊆ {q_next, u₀} := by
          rintro z ⟨hzT, hzv⟩
          rcases hzv with rfl | rfl | rfl
          · exact absurd hzT hqp_in
          · exact Or.inl rfl
          · exact Or.inr rfl
        have hp_seg : p ∈ segment ℝ q_next u₀ := by
          rw [← convexHull_pair]; exact convexHull_mono hV_sub hpCap
        rw [segment_eq_image] at hp_seg
        rcases hp_seg with ⟨θ, ⟨hθ0, hθ1⟩, hθ_eq⟩; dsimp only at hθ_eq
        have heq0 : (0 : ℝ) • q_prev + (1 - θ) • q_next + θ • u₀ = p := by simp [hθ_eq]
        have hU := hUniq0 0 (1 - θ) θ (by ring); dsimp only at hU; rw [heq0] at hU
        have hα : α₀ p = 0 := hU.1
        have hβ : β₀ p = 1 - θ := hU.2.1
        have hγ : γ₀ p = θ := hU.2.2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at htr
        rcases htr with rfl | rfl | rfl | rfl
        · 
          obtain ⟨hLA, hLL, _⟩ := (ht1_char p).1.mp hptr
          dsimp only [L_A, L_L] at hLA hLL; rw [hα, hβ] at hLA; rw [hβ, hγ] at hLL
          have h1θ_z : 1 - θ = 0 := by
            have := mul_nonneg (le_of_lt h1lam0) (show 0 ≤ 1 - θ by linarith)
            have hm : (1 - lam) * (1 - θ) = 0 := by linarith
            exact (mul_eq_zero.mp hm).resolve_left h1lam_ne
          have hθ_z : θ = 0 := by
            have := mul_nonneg (le_of_lt hlam0) hθ0
            have hm : lam * θ = 0 := by linarith
            exact (mul_eq_zero.mp hm).resolve_left hlam_ne
          linarith
        · 
          have hLR : 0 ≤ L_R p := ((ht2_char p).1.mp hptr).2.1
          dsimp only [L_R] at hLR; rw [hα, hγ] at hLR
          have hθ_z : θ = 0 := by
            have := mul_nonneg (le_of_lt h1lam0) hθ0
            have hm : (1 - lam) * θ = 0 := by linarith
            exact (mul_eq_zero.mp hm).resolve_left h1lam_ne
          have hp_eq : p = q_next := by rw [← hθ_eq, hθ_z]; simp
          have hqn_cap : q_next ∈ V_cap := hSingleMem q_next u₀ hqn_ne_u0 hV_sub (hp_eq ▸ hpCap)
          rw [hp_eq]
          exact subset_convexHull ℝ _ ⟨hqn_cap.1, by simp [t₂, tri2Verts]⟩
        · 
          refine convexHull_mono ?_ hpCap
          intro z hz
          refine ⟨hz.1, ?_⟩
          rcases hV_sub hz with rfl | rfl <;> simp [t₃, tri2Verts]
        · 
          have hLA : 0 ≤ L_A p := ((ht4_char p).1.mp hptr).1
          dsimp only [L_A] at hLA; rw [hα, hβ] at hLA
          have h1θ_z : 1 - θ = 0 := by
            have := mul_nonneg (le_of_lt h1lam0) (show 0 ≤ 1 - θ by linarith)
            have hm : (1 - lam) * (1 - θ) = 0 := by linarith
            exact (mul_eq_zero.mp hm).resolve_left h1lam_ne
          have hp_eq : p = u₀ := by rw [← hθ_eq, h1θ_z, show θ = 1 by linarith]; simp
          have hu0_cap : u₀ ∈ V_cap := by
            have hV_sub' : V_cap ⊆ {u₀, q_next} := fun z hz => (hV_sub hz).symm
            exact hSingleMem u₀ q_next hqn_ne_u0.symm hV_sub' (hp_eq ▸ hpCap)
          rw [hp_eq]
          exact subset_convexHull ℝ _ ⟨hu0_cap.1, by simp [t₄, tri2Verts]⟩

    have hSplitMem : ∀ T ∈ pTris, T ∈ l₁ ++ l₂ ∨ T ∈ ([t₁, t₂, t₃, t₄] : List _) := by
      intro T hT
      dsimp only [pTris] at hT
      rcases List.mem_append.mp hT with hL14 | hL2
      · rcases List.mem_append.mp hL14 with hL1 | h4
        · exact Or.inl (List.mem_append_left _ hL1)
        · exact Or.inr h4
      · exact Or.inl (List.mem_append_right _ hL2)

    intro T₁ hT₁ T₂ hT₂
    refine Set.Subset.antisymm ?_
      (Set.subset_inter (convexHull_mono Set.inter_subset_left)
        (convexHull_mono Set.inter_subset_right))
    rcases hSplitMem T₁ hT₁ with h1_ext | h1_mid <;>
      rcases hSplitMem T₂ hT₂ with h2_ext | h2_mid
    · have hm1 : T₁ ∈ pTris' := by
        rw [hpTris'_eq]
        rcases List.mem_append.mp h1_ext with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
      have hm2 : T₂ ∈ pTris' := by
        rw [hpTris'_eq]
        rcases List.mem_append.mp h2_ext with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
      rw [hInter' T₁ hm1 T₂ hm2]
    · exact hMixed T₁ h1_ext T₂ h2_mid
    · rw [Set.inter_comm (triHull2D T₁), Set.inter_comm (tri2Verts T₁)]
      exact hMixed T₂ h2_ext T₁ h1_mid
    · exact hInternal4 T₁ h1_mid T₂ h2_mid

  
  have hDisj4 : ∀ (a b : Fin 4), a ≠ b →
      Disjoint (interior (triHull2D (([t₁, t₂, t₃, t₄])[a.val]'a.isLt)))
               (interior (triHull2D (([t₁, t₂, t₃, t₄])[b.val]'b.isLt))) := by
    intro a b hab
    rw [Set.disjoint_left]
    intro p hpa hpb
    fin_cases a <;> fin_cases b
    · exact hab rfl
    · linarith [((ht1_char p).2 hpa).1, ((ht2_char p).2 hpb).1]
    · linarith [((ht1_char p).2 hpa).1, ((ht3_char p).2 hpb).1]
    · linarith [((ht1_char p).2 hpa).2, ((ht4_char p).2 hpb).2]
    · linarith [((ht2_char p).2 hpa).1, ((ht1_char p).2 hpb).1]
    · exact hab rfl
    · linarith [((ht2_char p).2 hpa).2, ((ht3_char p).2 hpb).2]
    · linarith [((ht2_char p).2 hpa).1, ((ht4_char p).2 hpb).1]
    · linarith [((ht3_char p).2 hpa).1, ((ht1_char p).2 hpb).1]
    · linarith [((ht3_char p).2 hpa).2, ((ht2_char p).2 hpb).2]
    · exact hab rfl
    · linarith [((ht3_char p).2 hpa).1, ((ht4_char p).2 hpb).1]
    · linarith [((ht4_char p).2 hpa).2, ((ht1_char p).2 hpb).2]
    · linarith [((ht4_char p).2 hpa).1, ((ht2_char p).2 hpb).1]
    · linarith [((ht4_char p).2 hpa).1, ((ht3_char p).2 hpb).1]
    · exact hab rfl

  have hClause5 : ∀ r s : Fin pTris.length, r ≠ s →
      Disjoint (interior (triHull2D (pTris[r.val]'r.isLt)))
               (interior (triHull2D (pTris[s.val]'s.isLt))) := by
    have hidx₀_lt : l₁.length < pTris'.length := by omega
    let idx₀ : Fin pTris'.length := ⟨l₁.length, hidx₀_lt⟩
    have hidx₀_eq : pTris'[idx₀.val]'idx₀.isLt = T₀ := by
      dsimp only [idx₀]
      simp only [hpTris'_eq, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
    intro r s hrs
    by_cases hr_mid : l₁.length ≤ r.val ∧ r.val < l₁.length + 4 <;>
      by_cases hs_mid : l₁.length ≤ s.val ∧ s.val < l₁.length + 4
    · rw [hGetMid4 r hr_mid.1 hr_mid.2, hGetMid4 s hs_mid.1 hs_mid.2]
      exact hDisj4 ⟨r.val - l₁.length, by omega⟩ ⟨s.val - l₁.length, by omega⟩
        (fun h => hrs (Fin.ext (by have := Fin.mk.inj h; omega)))
    · obtain ⟨s', _, hs'_ne0, hs'_eq, _⟩ := hGetExt s hs_mid
      rw [hGetMid4 r hr_mid.1 hr_mid.2, hs'_eq]
      have hsub : triHull2D (([t₁, t₂, t₃, t₄])[r.val - l₁.length]'(by
          simp only [List.length_cons, List.length_nil]; omega)) ⊆ triHull2D T₀ :=
        ht_sub_T₀ _ (List.getElem_mem _)
      have hDisj0 := hDisjInt' idx₀ s' (fun h => hs'_ne0 (Fin.mk.inj h).symm)
      rw [hidx₀_eq] at hDisj0
      exact hDisj0.mono_left (interior_mono hsub)
    · obtain ⟨r', _, hr'_ne0, hr'_eq, _⟩ := hGetExt r hr_mid
      rw [hr'_eq, hGetMid4 s hs_mid.1 hs_mid.2]
      have hsub : triHull2D (([t₁, t₂, t₃, t₄])[s.val - l₁.length]'(by
          simp only [List.length_cons, List.length_nil]; omega)) ⊆ triHull2D T₀ :=
        ht_sub_T₀ _ (List.getElem_mem _)
      have hDisj0 := hDisjInt' r' idx₀ (fun h => hr'_ne0 (Fin.mk.inj h))
      rw [hidx₀_eq] at hDisj0
      exact hDisj0.mono_right (interior_mono hsub)
    · obtain ⟨r', hr'_val, _, hr'_eq, _⟩ := hGetExt r hr_mid
      obtain ⟨s', hs'_val, _, hs'_eq, _⟩ := hGetExt s hs_mid
      rw [hr'_eq, hs'_eq]
      refine hDisjInt' r' s' (fun h => hrs (Fin.ext ?_))
      have hval : r'.val = s'.val := Fin.mk.inj h
      rw [hr'_val, hs'_val] at hval
      split_ifs at hval <;> omega

  
  have hClause6 : C = {p : ℝ × ℝ | ∃ T ∈ pTris, p ∈ triHull2D T} := by
    rw [← hCEq, hUnion']
    ext p
    simp only [Set.mem_ofPred_eq, hpTris'_eq, pTris, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false]
    constructor
    · rintro ⟨T, hL1 | (rfl | hL2), hp⟩
      · exact ⟨T, Or.inl (Or.inl hL1), hp⟩
      · rw [hHull_T₀, hUnion4] at hp
        rcases hp with (h1 | h2) | (h3 | h4)
        · exact ⟨t₁, Or.inl (Or.inr (Or.inl rfl)), h1⟩
        · exact ⟨t₂, Or.inl (Or.inr (Or.inr (Or.inl rfl))), h2⟩
        · exact ⟨t₃, Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), h3⟩
        · exact ⟨t₄, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), h4⟩
      · exact ⟨T, Or.inr hL2, hp⟩
    · rintro ⟨T, (hL1 | (rfl | rfl | rfl | rfl)) | hL2, hp⟩
      · exact ⟨T, Or.inl hL1, hp⟩
      · exact ⟨T₀, Or.inr (Or.inl rfl), ht_sub_T₀ t₁ (by simp) hp⟩
      · exact ⟨T₀, Or.inr (Or.inl rfl), ht_sub_T₀ t₂ (by simp) hp⟩
      · exact ⟨T₀, Or.inr (Or.inl rfl), ht_sub_T₀ t₃ (by simp) hp⟩
      · exact ⟨T₀, Or.inr (Or.inl rfl), ht_sub_T₀ t₄ (by simp) hp⟩
      · exact ⟨T, Or.inr (Or.inr hL2), hp⟩

  
  have hClause7 : ∀ k : Fin M, ∀ hkQ : k.val < Q.length, ∀ hjQ : (k.val + 1) % M < Q.length,
      ∃ T ∈ pTris, Q[k.val]'hkQ ∈ tri2Verts T ∧ Q[(k.val + 1) % M]'hjQ ∈ tri2Verts T := by
    intro k hkQ hjQ
    by_cases hk_cur : k.val = i.val
    · refine ⟨t₂, by simp [pTris], ?_, ?_⟩
      · rw [hIdxEq Q _ _ hkQ hqc_ltQ hk_cur]
        exact Set.mem_insert q_cur _
      · rw [hIdxEq Q _ _ hjQ hqn_ltQ (by rw [hk_cur])]
        exact Set.mem_insert_of_mem q_cur (Set.mem_insert q_next _)
    · by_cases hk_prev : k.val = (i.val + M - 1) % M
      · refine ⟨t₁, by simp [pTris], ?_, ?_⟩
        · rw [hIdxEq Q _ _ hkQ hqp_ltQ hk_prev]
          exact Set.mem_insert q_prev _
        · have hEqNext : (k.val + 1) % M = i.val := by rw [hk_prev, hip_succ]
          rw [hIdxEq Q _ _ hjQ hqc_ltQ hEqNext]
          exact Set.mem_insert_of_mem q_prev (Set.mem_insert q_cur _)
      · obtain ⟨hu_lt, hu_nek, hu_sk0, hu_sk1⟩ := hUnskipProps k.isLt hk_cur hk_prev
        let k_sub : Fin Q_sub.length := ⟨unskipIdx k.val, by omega⟩
        have hk_sub_ne : k_sub ≠ k_new := fun h => hu_nek (Fin.mk.inj h)
        have ha_eq : Q_sub[k_sub.val]'k_sub.isLt = Q[k.val]'hkQ := by
          have hs : skipIdx k_sub.val < Q.length := by rw [hQLen]; exact hSkipLt hu_lt
          rw [hQsub_get k_sub.val k_sub.isLt hs]
          exact hIdxEq Q _ _ hs hkQ hu_sk0
        have hb_eq : Q_sub[(k_sub.val + 1) % Q_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_sub.isLt)) =
            Q[(k.val + 1) % M]'hjQ := by
          have hmod_eq : (k_sub.val + 1) % Q_sub.length = (unskipIdx k.val + 1) % (M - 1) := by
            dsimp only [k_sub]; rw [hQsub_len]
          have hr : (k_sub.val + 1) % Q_sub.length < Q_sub.length :=
            Nat.mod_lt _ (Nat.zero_lt_of_lt k_sub.isLt)
          have hs : skipIdx ((k_sub.val + 1) % Q_sub.length) < Q.length := by
            rw [hmod_eq, hQLen]; exact hSkipLt (Nat.mod_lt _ (by omega))
          rw [hQsub_get _ hr hs]
          exact hIdxEq Q _ _ hs hjQ (by rw [hmod_eq, hu_sk1])
        obtain ⟨T_k, hTk_mem, h1, h2⟩ := hBdryW' k_sub
        rw [ha_eq] at h1; rw [hb_eq] at h2
        rw [hpTris'_eq] at hTk_mem
        rcases List.mem_append.mp hTk_mem with hL1 | hCons
        · exact ⟨T_k, by dsimp [pTris]; exact List.mem_append_left _ (List.mem_append_left _ hL1), h1, h2⟩
        · rcases List.mem_cons.mp hCons with rfl | hL2
          · have hLat := hLat_surv k_sub hk_sub_ne
            have hqp_not_or : q_prev ∉ ({Q[k.val]'hkQ, Q[(k.val + 1) % M]'hjQ} : Set (ℝ × ℝ)) ∨
                q_next ∉ ({Q[k.val]'hkQ, Q[(k.val + 1) % M]'hjQ} : Set (ℝ × ℝ)) := by
              by_contra hboth
              push Not at hboth
              have hak_ne_qp : Q[k.val]'hkQ ≠ q_prev :=
                hQInj ⟨k.val, hkQ⟩ ⟨(i.val + M - 1) % M, hqp_ltQ⟩ (fun h => hk_prev (Fin.mk.inj h))
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hboth
              have hqp_b : q_prev = Q[(k.val + 1) % M]'hjQ :=
                hboth.1.resolve_left (Ne.symm hak_ne_qp)
              have hqn_a : q_next = Q[k.val]'hkQ :=
                hboth.2.resolve_right (fun h => hq_pn (hqp_b.trans h.symm))
              have hk_in : k.val = (i.val + 1) % M := by
                by_contra hne
                exact hQInj ⟨k.val, hkQ⟩ ⟨(i.val + 1) % M, hqn_ltQ⟩
                  (fun h => hne (Fin.mk.inj h)) hqn_a.symm
              have hk1_ip : (k.val + 1) % M = (i.val + M - 1) % M := by
                by_contra hne
                exact hQInj ⟨(k.val + 1) % M, hjQ⟩ ⟨(i.val + M - 1) % M, hqp_ltQ⟩
                  (fun h => hne (Fin.mk.inj h)) hqp_b.symm
              rw [hk_in] at hk1_ip
              exact hin_succ_ne_ip hk1_ip
            rw [hVerts_T₀] at h1 h2
            rcases hqp_not_or with hno_p | hno_n
            · refine ⟨t₃, by simp [pTris], ?_, ?_⟩
              · rcases h1 with h | h | h
                · exact absurd (Set.mem_insert _ _) (h ▸ hno_p)
                · rw [h]; simp [t₃, tri2Verts]
                · rw [h]; simp [t₃, tri2Verts]
              · rcases h2 with h | h | h
                · exact absurd (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ hno_p)
                · rw [h]; simp [t₃, tri2Verts]
                · rw [h]; simp [t₃, tri2Verts]
            · refine ⟨t₄, by simp [pTris], ?_, ?_⟩
              · rcases h1 with h | h | h
                · rw [h]; simp [t₄, tri2Verts]
                · exact absurd (Set.mem_insert _ _) (h ▸ hno_n)
                · rw [h]; simp [t₄, tri2Verts]
              · rcases h2 with h | h | h
                · rw [h]; simp [t₄, tri2Verts]
                · exact absurd (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (h ▸ hno_n)
                · rw [h]; simp [t₄, tri2Verts]
          · exact ⟨T_k, by dsimp [pTris]; exact List.mem_append_right _ hL2, h1, h2⟩

  
  have hClause8 : ∃ intEdges : List ((ℝ × ℝ) × (ℝ × ℝ)),
      (triDirEdges pTris).Perm (polyDirEdges Q ++ intEdges ++ intEdges.map Prod.swap) := by
    obtain ⟨intEdges', hP_old⟩ := hPerm'
    let e3 : Fin 3 → (ℝ × ℝ) × (ℝ × ℝ) := fun k =>
      match k.val with
      | 0 => (q_prev, q_next)
      | 1 => (q_next, u₀)
      | _ => (u₀, q_prev)
    have hT₀_edges_perm :
        ([(T₀.1, T₀.2.1), (T₀.2.1, T₀.2.2), (T₀.2.2, T₀.1)]).Perm
        [(q_prev, q_next), (q_next, u₀), (u₀, q_prev)] := by
      rcases hT₀_cyc with h | h | h
      · rw [h]
      · rw [h]
        exact List.Perm.map e3 (show ([1, 2, 0] : List (Fin 3)).Perm [0, 1, 2] by decide)
      · rw [h]
        exact List.Perm.map e3 (show ([2, 0, 1] : List (Fin 3)).Perm [0, 1, 2] by decide)
    have hOldDecomp : (triDirEdges pTris').Perm
        ((q_prev, q_next) :: ([(q_next, u₀), (u₀, q_prev)] ++ (triDirEdges l₁ ++ triDirEdges l₂))) := by
      have hEq : triDirEdges pTris' =
          (triDirEdges l₁ ++ [(T₀.1, T₀.2.1), (T₀.2.1, T₀.2.2), (T₀.2.2, T₀.1)]) ++ triDirEdges l₂ := by
        simp [hpTris'_eq, triDirEdges, List.append_assoc]
      rw [hEq]
      have hp1 : ((triDirEdges l₁ ++ [(T₀.1, T₀.2.1), (T₀.2.1, T₀.2.2), (T₀.2.2, T₀.1)]) ++
          triDirEdges l₂).Perm
          ([(T₀.1, T₀.2.1), (T₀.2.1, T₀.2.2), (T₀.2.2, T₀.1)] ++ (triDirEdges l₁ ++ triDirEdges l₂)) := by
        rw [← List.append_assoc]
        exact (List.perm_append_comm).append_right (triDirEdges l₂)
      exact hp1.trans (hT₀_edges_perm.append_right _)
    have hOldRhs : (polyDirEdges Q_sub ++ intEdges' ++ intEdges'.map Prod.swap).Perm
        ((q_prev, q_next) :: (survEdges ++ intEdges' ++ intEdges'.map Prod.swap)) := by
      rw [List.append_assoc, List.append_assoc]
      exact hPerm_Qsub.append_right (intEdges' ++ intEdges'.map Prod.swap)
    have hCorePerm :
        ([(q_next, u₀), (u₀, q_prev)] ++ (triDirEdges l₁ ++ triDirEdges l₂)).Perm
        (survEdges ++ intEdges' ++ intEdges'.map Prod.swap) :=
      List.Perm.cons_inv ((hOldDecomp.symm.trans hP_old).trans hOldRhs)

    let newSpokes : List ((ℝ × ℝ) × (ℝ × ℝ)) :=
      [(q_prev, m₀), (q_cur, m₀), (q_next, m₀), (u₀, m₀)]
    let intEdges : List ((ℝ × ℝ) × (ℝ × ℝ)) := newSpokes ++ intEdges'
    refine ⟨intEdges, ?_⟩
    let e12 : Fin 12 → (ℝ × ℝ) × (ℝ × ℝ) := fun k =>
      match k.val with
      | 0 => (q_prev, q_cur)
      | 1 => (q_cur, m₀)
      | 2 => (m₀, q_prev)
      | 3 => (q_cur, q_next)
      | 4 => (q_next, m₀)
      | 5 => (m₀, q_cur)
      | 6 => (q_next, u₀)
      | 7 => (u₀, m₀)
      | 8 => (m₀, q_next)
      | 9 => (u₀, q_prev)
      | 10 => (q_prev, m₀)
      | _ => (m₀, u₀)
    have h4Perm : (triDirEdges [t₁, t₂, t₃, t₄]).Perm
        (([(q_prev, q_cur), (q_cur, q_next)] ++ (newSpokes ++ newSpokes.map Prod.swap)) ++
          [(q_next, u₀), (u₀, q_prev)]) :=
      List.Perm.map e12 (show
        ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] : List (Fin 12)).Perm
        [0, 3, 10, 1, 4, 7, 2, 5, 8, 11, 6, 9] by decide)
    have hNewDecomp : (triDirEdges pTris).Perm
        (triDirEdges [t₁, t₂, t₃, t₄] ++ (triDirEdges l₁ ++ triDirEdges l₂)) := by
      have hEq : triDirEdges pTris =
          (triDirEdges l₁ ++ triDirEdges [t₁, t₂, t₃, t₄]) ++ triDirEdges l₂ := by
        simp [pTris, triDirEdges, List.append_assoc]
      rw [hEq, ← List.append_assoc]
      exact (List.perm_append_comm).append_right (triDirEdges l₂)
    have hStep1 : (triDirEdges pTris).Perm
        (([(q_prev, q_cur), (q_cur, q_next)] ++ (newSpokes ++ newSpokes.map Prod.swap)) ++
          (survEdges ++ intEdges' ++ intEdges'.map Prod.swap)) := by
      refine hNewDecomp.trans ?_
      refine (h4Perm.append_right (triDirEdges l₁ ++ triDirEdges l₂)).trans ?_
      rw [List.append_assoc ((([(q_prev, q_cur), (q_cur, q_next)] ++
        (newSpokes ++ newSpokes.map Prod.swap))))]
      exact hCorePerm.append_left _
    have hStep2 :
        (([(q_prev, q_cur), (q_cur, q_next)] ++ (newSpokes ++ newSpokes.map Prod.swap)) ++
          (survEdges ++ intEdges' ++ intEdges'.map Prod.swap)).Perm
        (([(q_prev, q_cur), (q_cur, q_next)] ++ survEdges) ++
          ((newSpokes ++ newSpokes.map Prod.swap) ++ (intEdges' ++ intEdges'.map Prod.swap))) := by
      let hd := [(q_prev, q_cur), (q_cur, q_next)]
      let sp := newSpokes ++ newSpokes.map Prod.swap
      let op := intEdges' ++ intEdges'.map Prod.swap
      change ((hd ++ sp) ++ (survEdges ++ intEdges' ++ intEdges'.map Prod.swap)).Perm
        ((hd ++ survEdges) ++ (sp ++ op))
      have heq1 : survEdges ++ intEdges' ++ intEdges'.map Prod.swap = survEdges ++ op :=
        List.append_assoc survEdges intEdges' _
      rw [heq1, List.append_assoc hd sp (survEdges ++ op), List.append_assoc hd survEdges (sp ++ op)]
      refine List.Perm.append_left hd ?_
      rw [← List.append_assoc sp survEdges op, ← List.append_assoc survEdges sp op]
      exact (List.perm_append_comm).append_right op
    have hStep3 :
        ((newSpokes ++ newSpokes.map Prod.swap) ++ (intEdges' ++ intEdges'.map Prod.swap)).Perm
        (intEdges ++ intEdges.map Prod.swap) := by
      dsimp only [intEdges]
      rw [List.map_append]
      simp only [List.append_assoc]
      refine List.Perm.append_left newSpokes ?_
      rw [← List.append_assoc (newSpokes.map Prod.swap) intEdges',
          ← List.append_assoc intEdges' (newSpokes.map Prod.swap)]
      exact (List.perm_append_comm).append_right (intEdges'.map Prod.swap)
    have hStep4 :
        (([(q_prev, q_cur), (q_cur, q_next)] ++ survEdges) ++
          (intEdges ++ intEdges.map Prod.swap)).Perm
        (polyDirEdges Q ++ intEdges ++ intEdges.map Prod.swap) := by
      rw [List.append_assoc (polyDirEdges Q)]
      exact hPerm_Q.symm.append_right (intEdges ++ intEdges.map Prod.swap)
    exact ((hStep1.trans hStep2).trans (hStep3.append_left _)).trans hStep4

  
  let Φ : ℝ × ℝ → (Fin N → ℝ) := fun p => if p ∈ triHull2D T₀ then Φ_loc p else Φ' p

  have hEq_Φ_mid : Set.EqOn Φ Φ_loc (triHull2D T₀) := by
    intro p hp; dsimp only [Φ]; simp only [hp, ↓reduceIte]
  have hEq_Φ_ext : ∀ T ∈ l₁ ++ l₂, Set.EqOn Φ Φ' (triHull2D T) := by
    intro T hT_l p hpT
    dsimp only [Φ]
    by_cases hp0 : p ∈ triHull2D T₀
    · simp only [hp0, ↓reduceIte]
      have hp_lat := hLat_ext T hT_l ⟨hpT, hp0⟩
      rw [(hLatFix p hp_lat).2.2, (hEq_A₀ hp0).symm]
    · simp only [hp0, ↓reduceIte]

  
  have hf₀_mem : f₀ ∈ tris := hEar.2.1
  have hf₀_eq : f₀ = {b_prev, b_cur, b_next} := hEar.2.2.1
  have hClause12 : ∀ T ∈ pTris,
      (∃ A : (ℝ × ℝ) →ᵃ[ℝ] (Fin N → ℝ), Set.EqOn Φ A (triHull2D T)) ∧
      (∃ f ∈ tris, Φ '' (triHull2D T) ⊆ simplexCarrier N f) := by
    intro T hT
    dsimp only [pTris] at hT
    rcases List.mem_append.mp hT with hL14 | hL2
    · rcases List.mem_append.mp hL14 with hL1 | h4
      · have hT_mem : T ∈ pTris' := by rw [hpTris'_eq]; exact List.mem_append_left _ hL1
        obtain ⟨⟨A_T, hEqA⟩, ⟨f_T, hf_er, hSubf⟩⟩ := hPiece' T hT_mem
        have hEqΦ := hEq_Φ_ext T (List.mem_append_left _ hL1)
        exact ⟨⟨A_T, hEqΦ.trans hEqA⟩,
          ⟨f_T, List.mem_of_mem_erase hf_er, by rw [hEqΦ.image_eq]; exact hSubf⟩⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h4
        rcases h4 with rfl | rfl | rfl | rfl
        · have hsub1 : triHull2D t₁ ⊆ triHull2D T₀ := ht_sub_T₀ t₁ (by simp)
          refine ⟨⟨A₁, (hEq_Φ_mid.mono hsub1).trans hEq_Φ1⟩, ⟨f₀, hf₀_mem, ?_⟩⟩
          rintro _ ⟨p, hp, rfl⟩
          rw [hEq_Φ_mid (hsub1 hp), hf₀_eq]
          exact hBij_Φ.mapsTo (Or.inl hp)
        · have hsub2 : triHull2D t₂ ⊆ triHull2D T₀ := ht_sub_T₀ t₂ (by simp)
          refine ⟨⟨A₂, (hEq_Φ_mid.mono hsub2).trans hEq_Φ2⟩, ⟨f₀, hf₀_mem, ?_⟩⟩
          rintro _ ⟨p, hp, rfl⟩
          rw [hEq_Φ_mid (hsub2 hp), hf₀_eq]
          exact hBij_Φ.mapsTo (Or.inr hp)
        · have hsub3 : triHull2D t₃ ⊆ triHull2D T₀ := ht_sub_T₀ t₃ (by simp)
          refine ⟨⟨A₃, (hEq_Φ_mid.mono hsub3).trans hEq_Φ3⟩, ⟨f_T₀, hf_T₀_mem, ?_⟩⟩
          rintro _ ⟨p, hp, rfl⟩
          have hψ_T₀ : ψ p ∈ triHull2D T₀ := by
            rw [hHull_T₀]; exact hBij_ψ.mapsTo (Or.inl hp)
          rw [hEq_Φ_mid (hsub3 hp), hΦ_eq_A0ψ p (Or.inl hp), ← hEq_A₀ hψ_T₀]
          exact hSub_fT₀ (Set.mem_image_of_mem _ hψ_T₀)
        · have hsub4 : triHull2D t₄ ⊆ triHull2D T₀ := ht_sub_T₀ t₄ (by simp)
          refine ⟨⟨A₄, (hEq_Φ_mid.mono hsub4).trans hEq_Φ4⟩, ⟨f_T₀, hf_T₀_mem, ?_⟩⟩
          rintro _ ⟨p, hp, rfl⟩
          have hψ_T₀ : ψ p ∈ triHull2D T₀ := by
            rw [hHull_T₀]; exact hBij_ψ.mapsTo (Or.inr hp)
          rw [hEq_Φ_mid (hsub4 hp), hΦ_eq_A0ψ p (Or.inr hp), ← hEq_A₀ hψ_T₀]
          exact hSub_fT₀ (Set.mem_image_of_mem _ hψ_T₀)
    · have hT_mem : T ∈ pTris' := by
        rw [hpTris'_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hL2)
      obtain ⟨⟨A_T, hEqA⟩, ⟨f_T, hf_er, hSubf⟩⟩ := hPiece' T hT_mem
      have hEqΦ := hEq_Φ_ext T (List.mem_append_right _ hL2)
      exact ⟨⟨A_T, hEqΦ.trans hEqA⟩,
        ⟨f_T, List.mem_of_mem_erase hf_er, by rw [hEqΦ.image_eq]; exact hSubf⟩⟩

  
  have hClause9 : ContinuousOn Φ C := by
    have hContDetL : ∀ (a v : ℝ × ℝ), Continuous (fun p : ℝ × ℝ => det2D (p - a) v) := fun a v => by
      have h1 : (fun p : ℝ × ℝ => det2D (p - a) v) =
          fun p => (p.1 - a.1) * v.2 - (p.2 - a.2) * v.1 := by
        ext p; unfold det2D; simp only [Prod.fst_sub, Prod.snd_sub]
      rw [h1]
      exact ((continuous_fst.sub continuous_const).mul continuous_const).sub
        ((continuous_snd.sub continuous_const).mul continuous_const)
    have hContDetR : ∀ (v a : ℝ × ℝ), Continuous (fun p : ℝ × ℝ => det2D v (p - a)) := fun v a => by
      have h1 : (fun p : ℝ × ℝ => det2D v (p - a)) =
          fun p => v.1 * (p.2 - a.2) - v.2 * (p.1 - a.1) := by
        ext p; unfold det2D; simp only [Prod.fst_sub, Prod.snd_sub]
      rw [h1]
      exact (continuous_const.mul (continuous_snd.sub continuous_const)).sub
        (continuous_const.mul (continuous_fst.sub continuous_const))
    have hClosedOfDet : ∀ T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
        0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) → IsClosed (triHull2D T) := by
      intro T hDetT
      obtain ⟨_, _, hHullT, _⟩ := hTriBary T.1 T.2.1 T.2.2 hDetT
      let D := det2D (T.2.1 - T.1) (T.2.2 - T.1)
      let βT : ℝ × ℝ → ℝ := fun p => det2D (p - T.1) (T.2.2 - T.1) / D
      let γT : ℝ × ℝ → ℝ := fun p => det2D (T.2.1 - T.1) (p - T.1) / D
      let αT : ℝ × ℝ → ℝ := fun p => 1 - βT p - γT p
      have hβ_c : Continuous βT := (hContDetL T.1 (T.2.2 - T.1)).div_const D
      have hγ_c : Continuous γT := (hContDetR (T.2.1 - T.1) T.1).div_const D
      have hα_c : Continuous αT := (continuous_const.sub hβ_c).sub hγ_c
      have hEqSet : triHull2D T = {p | 0 ≤ αT p} ∩ ({p | 0 ≤ βT p} ∩ {p | 0 ≤ γT p}) := by
        ext p
        have h := hHullT p
        dsimp only at h
        exact h
      rw [hEqSet]
      exact (isClosed_le continuous_const hα_c).inter
        ((isClosed_le continuous_const hβ_c).inter (isClosed_le continuous_const hγ_c))
    have hListPaste : ∀ L : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        (∀ T ∈ L, IsClosed (triHull2D T) ∧ ContinuousOn Φ (triHull2D T)) →
        IsClosed {p : ℝ × ℝ | ∃ T ∈ L, p ∈ triHull2D T} ∧
        ContinuousOn Φ {p : ℝ × ℝ | ∃ T ∈ L, p ∈ triHull2D T} := by
      intro L
      induction L with
      | nil =>
        intro _
        have hEmpty : {p : ℝ × ℝ | ∃ T ∈ ([] : List _), p ∈ triHull2D T} = ∅ := by
          ext p; simp
        rw [hEmpty]
        exact ⟨isClosed_empty, continuousOn_empty Φ⟩
      | cons T rest ih =>
        intro hL
        obtain ⟨hClRest, hContRest⟩ := ih (fun T' hT' => hL T' (List.mem_cons_of_mem _ hT'))
        obtain ⟨hClT, hContT⟩ := hL T List.mem_cons_self
        have hSetEq : {p : ℝ × ℝ | ∃ T' ∈ T :: rest, p ∈ triHull2D T'} =
            triHull2D T ∪ {p : ℝ × ℝ | ∃ T' ∈ rest, p ∈ triHull2D T'} := by
          ext p; simp only [Set.mem_ofPred_eq, List.mem_cons, Set.mem_union, exists_eq_or_imp]
        rw [hSetEq]
        exact ⟨hClT.union hClRest, hContT.union_of_isClosed hContRest hClT hClRest⟩
    rw [hClause6]
    refine (hListPaste pTris ?_).2
    intro T hT
    obtain ⟨A_T, hEqA⟩ := (hClause12 T hT).1
    exact ⟨hClosedOfDet T (hClause2 T hT), A_T.continuous_of_finiteDimensional.continuousOn.congr hEqA⟩

  
  let X_sub : Set (ℝ × ℝ) := (C \ triHull2D T₀) ∪ (triHull2D t₃ ∪ triHull2D t₄)
  let Y_ear : Set (ℝ × ℝ) := triHull2D t₁ ∪ triHull2D t₂
  have hC_split : C = X_sub ∪ Y_ear := by
    ext p
    simp only [X_sub, Y_ear, Set.mem_union, Set.mem_sdiff]
    constructor
    · intro hpC
      by_cases hp0 : p ∈ triHull2D T₀
      · rw [hHull_T₀, hUnion4] at hp0
        rcases hp0 with h12 | h34
        · exact Or.inr h12
        · exact Or.inl (Or.inr h34)
      · exact Or.inl (Or.inl ⟨hpC, hp0⟩)
    · rintro ((⟨hpC, _⟩ | h34) | h12)
      · exact hpC
      · rw [← hCEq]
        refine hT₀_sub_Csub ?_
        rw [hHull_T₀, hUnion4]; exact Or.inr h34
      · rw [← hCEq]
        refine hT₀_sub_Csub ?_
        rw [hHull_T₀, hUnion4]; exact Or.inl h12

  let Ψ_glob : ℝ × ℝ → ℝ × ℝ := fun p => if p ∈ triHull2D T₀ then ψ p else p
  have hBij_Ψglob : Set.BijOn Ψ_glob X_sub C_sub := by
    refine ⟨?_, ?_, ?_⟩
    · rintro p (⟨hpC, hp_not0⟩ | h34)
      · dsimp only [Ψ_glob]; simp only [hp_not0, ↓reduceIte]; rwa [hCEq]
      · have hp0 : p ∈ triHull2D T₀ := by rw [hHull_T₀, hUnion4]; exact Or.inr h34
        dsimp only [Ψ_glob]; simp only [hp0, ↓reduceIte]
        exact hT₀_sub_Csub (by rw [hHull_T₀]; exact hBij_ψ.mapsTo h34)
    · rintro p₁ (⟨_, hn1⟩ | h34_1) p₂ (⟨_, hn2⟩ | h34_2) hEq
      · dsimp only [Ψ_glob] at hEq; simpa only [hn1, hn2, ↓reduceIte] using hEq
      · exfalso
        have hp2_0 : p₂ ∈ triHull2D T₀ := by rw [hHull_T₀, hUnion4]; exact Or.inr h34_2
        dsimp only [Ψ_glob] at hEq; simp only [hn1, hp2_0, ↓reduceIte] at hEq
        exact hn1 (hEq ▸ (by rw [hHull_T₀]; exact hBij_ψ.mapsTo h34_2))
      · exfalso
        have hp1_0 : p₁ ∈ triHull2D T₀ := by rw [hHull_T₀, hUnion4]; exact Or.inr h34_1
        dsimp only [Ψ_glob] at hEq; simp only [hp1_0, hn2, ↓reduceIte] at hEq
        exact hn2 (hEq.symm ▸ (by rw [hHull_T₀]; exact hBij_ψ.mapsTo h34_1))
      · have hp1_0 : p₁ ∈ triHull2D T₀ := by rw [hHull_T₀, hUnion4]; exact Or.inr h34_1
        have hp2_0 : p₂ ∈ triHull2D T₀ := by rw [hHull_T₀, hUnion4]; exact Or.inr h34_2
        dsimp only [Ψ_glob] at hEq; simp only [hp1_0, hp2_0, ↓reduceIte] at hEq
        exact hBij_ψ.injOn h34_1 h34_2 hEq
    · intro q hq
      by_cases hq0 : q ∈ triHull2D T₀
      · rw [hHull_T₀] at hq0
        obtain ⟨p, hp34, hp_eq⟩ := hBij_ψ.surjOn hq0
        have hp0 : p ∈ triHull2D T₀ := by rw [hHull_T₀, hUnion4]; exact Or.inr hp34
        refine ⟨p, Or.inr hp34, ?_⟩
        dsimp only [Ψ_glob]; simp only [hp0, ↓reduceIte, hp_eq]
      · refine ⟨q, Or.inl ⟨hCEq ▸ hq, hq0⟩, ?_⟩
        dsimp only [Ψ_glob]; simp only [hq0, ↓reduceIte]

  have hΦ_eq_comp : ∀ p ∈ X_sub, Φ p = Φ' (Ψ_glob p) := by
    rintro p (⟨_, hn0⟩ | h34)
    · dsimp only [Φ, Ψ_glob]; simp only [hn0, ↓reduceIte]
    · have hp0 : p ∈ triHull2D T₀ := by rw [hHull_T₀, hUnion4]; exact Or.inr h34
      have hψ0 : ψ p ∈ triHull2D T₀ := by rw [hHull_T₀]; exact hBij_ψ.mapsTo h34
      dsimp only [Φ, Ψ_glob]; simp only [hp0, ↓reduceIte]
      rw [hΦ_eq_A0ψ p h34, ← hEq_A₀ hψ0]

  have hInj_Xsub : Set.InjOn Φ X_sub := by
    intro p₁ hp₁ p₂ hp₂ hEq
    rw [hΦ_eq_comp p₁ hp₁, hΦ_eq_comp p₂ hp₂] at hEq
    exact hBij_Ψglob.injOn hp₁ hp₂
      (hInj_Φ' (hBij_Ψglob.mapsTo hp₁) (hBij_Ψglob.mapsTo hp₂) hEq)

  have hImg_Xsub : Φ '' X_sub = surf2Carrier N tris' := by
    have hCongr : Φ '' X_sub = (fun p => Φ' (Ψ_glob p)) '' X_sub :=
      Set.image_congr hΦ_eq_comp
    rw [hCongr, ← Set.image_image, hBij_Ψglob.image_eq, hImg_Φ']

  have hEq_Year : Set.EqOn Φ Φ_loc Y_ear := by
    intro p hp
    have hp0 : p ∈ triHull2D T₀ := by rw [hHull_T₀, hUnion4]; exact Or.inl hp
    exact hEq_Φ_mid hp0

  have hInj_Year : Set.InjOn Φ Y_ear := by
    intro p₁ hp₁ p₂ hp₂ hEq
    rw [hEq_Year hp₁, hEq_Year hp₂] at hEq
    exact hBij_Φ.injOn hp₁ hp₂ hEq

  have hImg_Year : Φ '' Y_ear = simplexCarrier N f₀ := by
    rw [hEq_Year.image_eq, hf₀_eq, hBij_Φ.image_eq]

  have hClause11 : Φ '' C = surf2Carrier N tris := by
    rw [hC_split, Set.image_union, hImg_Xsub, hImg_Year, hEar.2.2.2.2.2.2.2.2.1]

  have hClause10 : Set.InjOn Φ C := by
    have hCross : ∀ p_x ∈ X_sub, ∀ p_y ∈ Y_ear, Φ p_x = Φ p_y → p_x = p_y := by
      intro p_x hpx p_y hpy hEq
      have hw_in_sub : Φ p_y ∈ surf2Carrier N tris' := by
        rw [← hImg_Xsub, ← hEq]; exact Set.mem_image_of_mem Φ hpx
      have hw_in_ear : Φ p_y ∈ simplexCarrier N f₀ := by
        rw [← hImg_Year]; exact Set.mem_image_of_mem Φ hpy
      have hw_inter : Φ p_y ∈ surf2Carrier N tris' ∩ simplexCarrier N f₀ := ⟨hw_in_sub, hw_in_ear⟩
      have hInterCarrier := hEar.2.2.2.2.2.2.2.2.2.1
      change surf2Carrier N tris' ∩ simplexCarrier N f₀ =
        simplexCarrier N ({b_prev, b_next} : Finset (Fin N)) at hInterCarrier
      rw [hInterCarrier] at hw_inter
      have hb_cur_not : b_cur ∉ ({b_prev, b_next} : Finset (Fin N)) := by
        simp [hb_pc.symm, hb_cn]
      have hcur0 : Φ_loc p_y b_cur = 0 := by
        rw [← hEq_Year hpy]
        exact hw_inter.2.2 b_cur hb_cur_not
      have hpy_34 : p_y ∈ triHull2D t₃ ∪ triHull2D t₄ := (hEarBdry p_y hpy).1 hcur0
      exact hInj_Xsub hpx (Or.inr hpy_34) hEq
    intro p₁ hp₁ p₂ hp₂ hEq
    rw [hC_split] at hp₁ hp₂
    rcases hp₁ with hx1 | hy1 <;> rcases hp₂ with hx2 | hy2
    · exact hInj_Xsub hx1 hx2 hEq
    · exact hCross p₁ hx1 p₂ hy2 hEq
    · exact (hCross p₂ hx2 p₁ hy1 hEq.symm).symm
    · exact hInj_Year hy1 hy2 hEq

  
  have hClause14 : ∀ k : Fin M, ∀ hkQ : k.val < Q.length, ∀ hjQ : (k.val + 1) % M < Q.length,
      ∀ α ∈ Set.Icc (0 : ℝ) 1,
        Φ ((1 - α) • (Q[k.val]'hkQ) + α • (Q[(k.val + 1) % M]'hjQ)) =
          (1 - α) • stdSimplexVert N (cyc[k.val]'k.isLt) +
          α • stdSimplexVert N (cyc[(k.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) := by
    intro k hkQ hjQ α hα
    by_cases hk_cur : k.val = i.val
    · have hQ0 : Q[k.val]'hkQ = q_cur := hIdxEq Q _ _ hkQ _ hk_cur
      have hQ1 : Q[(k.val + 1) % M]'hjQ = q_next := hIdxEq Q _ _ hjQ _ (by rw [hk_cur])
      have hC0 : cyc[k.val]'k.isLt = b_cur := hIdxEq cyc _ _ k.isLt hi_lt hk_cur
      have hC1 : cyc[(k.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) = b_next :=
        hIdxEq cyc _ _ _ hin_lt (by rw [hk_cur])
      rw [hQ0, hQ1, hC0, hC1]
      have hp_t2 : (1 - α) • q_cur + α • q_next ∈ triHull2D t₂ :=
        (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp [t₂]))
          (subset_convexHull ℝ _ (by simp [t₂])) (by linarith [hα.2]) hα.1 (by ring)
      rw [hEq_Φ_mid (ht_sub_T₀ t₂ (by simp) hp_t2), (hEdgeParam_loc α hα).2]
    · by_cases hk_prev : k.val = (i.val + M - 1) % M
      · have hNextEq : (k.val + 1) % M = i.val := by rw [hk_prev, hip_succ]
        have hQ0 : Q[k.val]'hkQ = q_prev := hIdxEq Q _ _ hkQ _ hk_prev
        have hQ1 : Q[(k.val + 1) % M]'hjQ = q_cur := hIdxEq Q _ _ hjQ _ hNextEq
        have hC0 : cyc[k.val]'k.isLt = b_prev := hIdxEq cyc _ _ k.isLt hip_lt hk_prev
        have hC1 : cyc[(k.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) = b_cur :=
          hIdxEq cyc _ _ _ hi_lt hNextEq
        rw [hQ0, hQ1, hC0, hC1]
        have hp_t1 : (1 - α) • q_prev + α • q_cur ∈ triHull2D t₁ :=
          (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp [t₁]))
            (subset_convexHull ℝ _ (by simp [t₁])) (by linarith [hα.2]) hα.1 (by ring)
        rw [hEq_Φ_mid (ht_sub_T₀ t₁ (by simp) hp_t1), (hEdgeParam_loc α hα).1]
      · obtain ⟨hu_lt, hu_nek, hu_sk0, hu_sk1⟩ := hUnskipProps k.isLt hk_cur hk_prev
        let k_sub : Fin Q_sub.length := ⟨unskipIdx k.val, by omega⟩
        have hk_sub_ne : k_sub ≠ k_new := fun h => hu_nek (Fin.mk.inj h)
        have hk_cyc : k_sub.val < cyc_sub.length := by omega
        have hj_cyc : (k_sub.val + 1) % cyc_sub.length < Q_sub.length := by
          rw [← hQsub_eq_cycsub]; exact Nat.mod_lt _ (Nat.zero_lt_of_lt k_sub.isLt)
        have hmodQ : (k_sub.val + 1) % Q_sub.length = (unskipIdx k.val + 1) % (M - 1) := by
          dsimp only [k_sub]; rw [hQsub_len]
        have hmodC : (k_sub.val + 1) % cyc_sub.length = (unskipIdx k.val + 1) % (M - 1) := by
          dsimp only [k_sub]; rw [hCycsub_len]
        have hQ0 : Q_sub[k_sub.val]'k_sub.isLt = Q[k.val]'hkQ := by
          have hs : skipIdx k_sub.val < Q.length := by rw [hQLen]; exact hSkipLt hu_lt
          rw [hQsub_get k_sub.val k_sub.isLt hs]
          exact hIdxEq Q _ _ hs hkQ hu_sk0
        have hQ1 : Q_sub[(k_sub.val + 1) % cyc_sub.length]'hj_cyc = Q[(k.val + 1) % M]'hjQ := by
          have hs : skipIdx ((k_sub.val + 1) % cyc_sub.length) < Q.length := by
            rw [hmodC, hQLen]; exact hSkipLt (Nat.mod_lt _ (by omega))
          rw [hQsub_get _ hj_cyc hs]
          exact hIdxEq Q _ _ hs hjQ (by rw [hmodC, hu_sk1])
        have hC0 : cyc_sub[k_sub.val]'hk_cyc = cyc[k.val]'k.isLt := by
          have hs : skipIdx k_sub.val < cyc.length := hSkipLt hu_lt
          rw [hCycsub_get k_sub.val hk_cyc hs]
          exact hIdxEq cyc _ _ hs k.isLt hu_sk0
        have hC1 : cyc_sub[(k_sub.val + 1) % cyc_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk_cyc)) =
            cyc[(k.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) := by
          have hr : (k_sub.val + 1) % cyc_sub.length < cyc_sub.length :=
            Nat.mod_lt _ (Nat.zero_lt_of_lt hk_cyc)
          have hs : skipIdx ((k_sub.val + 1) % cyc_sub.length) < cyc.length := by
            rw [hmodC]; exact hSkipLt (Nat.mod_lt _ (by omega))
          rw [hCycsub_get _ hr hs]
          exact hIdxEq cyc _ _ hs _ (by rw [hmodC, hu_sk1])
        set p := (1 - α) • (Q[k.val]'hkQ) + α • (Q[(k.val + 1) % M]'hjQ)
        have hp_seg : p ∈ segment ℝ (Q_sub[k_sub.val]'k_sub.isLt)
            (Q_sub[(k_sub.val + 1) % Q_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_sub.isLt))) := by
          have hQ1' : Q_sub[(k_sub.val + 1) % Q_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_sub.isLt)) =
              Q[(k.val + 1) % M]'hjQ := by
            rw [hIdxEq Q_sub _ _ _ hj_cyc (hmodQ.trans hmodC.symm), hQ1]
          rw [hQ0, hQ1', segment_eq_image]
          exact ⟨α, hα, rfl⟩
        have hp_Φ_eq : Φ p = Φ' p := by
          dsimp only [Φ]
          by_cases hp0 : p ∈ triHull2D T₀
          · simp only [hp0, ↓reduceIte]
            have hp_lat := hLat_surv k_sub hk_sub_ne ⟨hp_seg, hp0⟩
            rw [(hLatFix p hp_lat).2.2, (hEq_A₀ hp0).symm]
          · simp only [hp0, ↓reduceIte]
        rw [hp_Φ_eq]
        have hOld := hEdgeParam' ⟨k_sub.val, hk_cyc⟩ k_sub.isLt hj_cyc α hα
        dsimp only at hOld
        rw [hQ0, hQ1, hC0, hC1] at hOld
        exact hOld

  
  have hClause13 : ∀ p ∈ C, Φ p ∈ surf2BdryCarrier N tris ↔ p ∈ polyEdgeSet2D Q := by
    intro p hpC
    constructor
    · intro hBdry
      rw [hC_split] at hpC
      rcases hpC with (⟨hpC', hn0⟩ | h34) | h12
      · 
        have hpCsub : p ∈ C_sub := hCEq ▸ hpC'
        have hΦeq : Φ p = Φ' p := by dsimp only [Φ]; simp only [hn0, ↓reduceIte]
        rw [hΦeq] at hBdry
        have hw_car : Φ' p ∈ surf2Carrier N tris' := by
          rw [← hImg_Φ']; exact Set.mem_image_of_mem Φ' hpCsub
        have hBdry' : Φ' p ∈ surf2BdryCarrier N tris' := ((hFactA (Φ' p) hw_car).mp hBdry).1
        rw [← hEdgeEq]
        exact (hProper' p hpCsub).mp hBdry'
      · 
        have hp0 : p ∈ triHull2D T₀ := by rw [hHull_T₀, hUnion4]; exact Or.inr h34
        set q := ψ p
        have hq0 : q ∈ triHull2D T₀ := by rw [hHull_T₀]; exact hBij_ψ.mapsTo h34
        have hqCsub : q ∈ C_sub := hT₀_sub_Csub hq0
        have hΦp_eq_Φ'q : Φ p = Φ' q := by
          rw [hEq_Φ_mid hp0, hΦ_eq_A0ψ p h34, ← hEq_A₀ hq0]
        rw [hΦp_eq_Φ'q] at hBdry
        have hq_car : Φ' q ∈ surf2Carrier N tris' := by
          rw [← hImg_Φ']; exact Set.mem_image_of_mem Φ' hqCsub
        obtain ⟨hq_bdry', hq_not_both⟩ := (hFactA (Φ' q) hq_car).mp hBdry
        have hq_edge : q ∈ polyEdgeSet2D Q_sub := (hProper' q hqCsub).mp hq_bdry'
        have hq_lat : q ∈ segment ℝ q_next u₀ ∪ segment ℝ u₀ q_prev := by
          unfold polyEdgeSet2D at hq_edge
          rw [Set.mem_iUnion] at hq_edge
          rcases hq_edge with ⟨k_s, hq_seg⟩
          by_cases hks : k_s = k_new
          · rw [hks, hQsub_knew0, hQsub_knew1, segment_eq_image] at hq_seg
            rcases hq_seg with ⟨α, ⟨hα0, hα1⟩, hq_α⟩; dsimp only at hq_α
            have hk_cyc : k_new.val < cyc_sub.length := by omega
            have hj_cyc : (k_new.val + 1) % cyc_sub.length < Q_sub.length := by
              rw [← hQsub_eq_cycsub]; exact Nat.mod_lt _ (Nat.zero_lt_of_lt k_new.isLt)
            have hEqMod : (k_new.val + 1) % cyc_sub.length = (k_new.val + 1) % Q_sub.length :=
              congrArg ((k_new.val + 1) % ·) hQsub_eq_cycsub.symm
            have hCyc0 : cyc_sub[k_new.val]'hk_cyc = b_prev := by
              have hs : skipIdx k_new.val < cyc.length := hSkipLt hk_new_lt
              rw [hCycsub_get k_new.val hk_cyc hs]
              exact hIdxEq cyc _ _ hs hip_lt hk_new_skip0
            have hCyc1 : cyc_sub[(k_new.val + 1) % cyc_sub.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk_cyc)) =
                b_next := by
              have hmod' : (k_new.val + 1) % cyc_sub.length = (k_new_val + 1) % (M - 1) := by
                dsimp only [k_new]; rw [hCycsub_len]
              have hr : (k_new.val + 1) % cyc_sub.length < cyc_sub.length :=
                Nat.mod_lt _ (Nat.zero_lt_of_lt hk_cyc)
              have hs : skipIdx ((k_new.val + 1) % cyc_sub.length) < cyc.length := by
                rw [hmod']; exact hSkipLt (Nat.mod_lt _ (by omega))
              rw [hCycsub_get _ hr hs]
              exact hIdxEq cyc _ _ hs hin_lt (by rw [hmod', hk_new_skip1])
            have hQ1 : Q_sub[(k_new.val + 1) % cyc_sub.length]'hj_cyc = q_next := by
              rw [hIdxEq Q_sub _ _ hj_cyc (Nat.mod_lt _ (Nat.zero_lt_of_lt k_new.isLt)) hEqMod,
                hQsub_knew1]
            have hOld := hEdgeParam' ⟨k_new.val, hk_cyc⟩ k_new.isLt hj_cyc α ⟨hα0, hα1⟩
            dsimp only at hOld
            rw [hQsub_knew0, hQ1, hCyc0, hCyc1, hq_α] at hOld
            have hval_p : Φ' q b_prev = 1 - α := by
              rw [hOld]; simp [stdSimplexVert, hb_pn]
            have hval_n : Φ' q b_next = α := by
              rw [hOld]; simp [stdSimplexVert, hb_pn.symm]
            rw [hval_p, hval_n] at hq_not_both
            have hα_end : α = 0 ∨ α = 1 := by
              by_contra hne
              push Not at hne
              exact hq_not_both ⟨by linarith [lt_of_le_of_ne hα1 hne.2],
                lt_of_le_of_ne hα0 hne.1.symm⟩
            rcases hα_end with rfl | rfl
            · simp only [sub_zero, one_smul, zero_smul, add_zero] at hq_α
              rw [← hq_α]; exact Or.inr (right_mem_segment ℝ u₀ q_prev)
            · simp only [sub_self, zero_smul, one_smul, zero_add] at hq_α
              rw [← hq_α]; exact Or.inl (left_mem_segment ℝ q_next u₀)
          · exact hLat_surv k_s hks ⟨hq_seg, hq0⟩
        obtain ⟨hq34, hψq, _⟩ := hLatFix q hq_lat
        have hp_eq_q : p = q := hBij_ψ.injOn h34 hq34 hψq.symm
        rw [hp_eq_q, ← hEdgeEq]
        exact hq_edge
      · 
        rw [hEq_Year h12] at hBdry
        have hw_f0 : Φ_loc p ∈ simplexCarrier N f₀ := by
          rw [hf₀_eq]; exact hBij_Φ.mapsTo h12
        have hpn0 := (hFactB (Φ_loc p) hw_f0).mp hBdry
        have hp_segs := (hEarBdry p h12).2.mp hpn0
        unfold polyEdgeSet2D
        rw [Set.mem_iUnion]
        rcases hp_segs with hp_pc | hp_cn
        · refine ⟨j_prev, ?_⟩
          have hNextEq : Q[(j_prev.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j_prev.isLt)) =
              q_cur := by
            dsimp only [j_prev]
            exact hIdxEq Q _ _ _ hqc_ltQ (by rw [hQLen]; exact hip_succ)
          simpa only [hNextEq] using hp_pc
        · refine ⟨j_cur, ?_⟩
          have hNextEq : Q[(j_cur.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j_cur.isLt)) =
              q_next := by
            dsimp only [j_cur]
            exact hIdxEq Q _ _ _ hqn_ltQ (by rw [hQLen])
          simpa only [hNextEq] using hp_cn
    · intro hp_edge
      unfold polyEdgeSet2D at hp_edge
      rw [Set.mem_iUnion] at hp_edge
      rcases hp_edge with ⟨k_q, hp_seg⟩
      rw [segment_eq_image] at hp_seg
      rcases hp_seg with ⟨α, hα, rfl⟩; dsimp only
      let k : Fin M := ⟨k_q.val, by omega⟩
      have hjQ : (k.val + 1) % M < Q.length := by rw [hQLen]; exact Nat.mod_lt _ (by omega)
      have hNextEq : Q[(k_q.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_q.isLt)) =
          Q[(k.val + 1) % M]'hjQ :=
        hIdxEq Q _ _ (Nat.mod_lt _ (Nat.zero_lt_of_lt k_q.isLt)) hjQ
          (congrArg ((k_q.val + 1) % ·) hQLen)
      have hCurEq : Q[k_q.val]'k_q.isLt = Q[k.val]'k_q.isLt := rfl
      rw [hCurEq, hNextEq, hClause14 k k_q.isLt hjQ α hα]
      set v₀ := cyc[k.val]'k.isLt
      set v₁ := cyc[(k.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))
      have hv_ne : v₀ ≠ v₁ := by
        intro hEq
        have hk_ne_k1 : k.val ≠ (k.val + 1) % M := by
          rw [hSuccMod (by omega) k.isLt]; split_ifs <;> omega
        exact hk_ne_k1 ((List.Nodup.getElem_inj_iff hWalk.2.1).mp hEq)
      refine ⟨{v₀, v₁}, hWalk.2.2.2 k, ?_, ?_, ?_⟩
      · intro j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdSimplexVert]
        refine add_nonneg (mul_nonneg (by linarith [hα.2]) ?_) (mul_nonneg hα.1 ?_)
        · split_ifs <;> norm_num
        · split_ifs <;> norm_num
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdSimplexVert,
          Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      · intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        simp [stdSimplexVert, hj.1, hj.2]

  exact ⟨pTris, Φ, hQLen, hClause2, hClause3, hClause4, hClause5, hClause6, hClause7,
    hClause8, hClause9, hClause10, hClause11, hClause12, hClause13, hClause14⟩


theorem convex_poly_ear_chop_and_median_step : WindingEngineSpec →
    ∀ (N : ℕ) (tris : List (Finset (Fin N))) (cyc : List (Fin N))
      (Q : List (ℝ × ℝ)) (i₁ i₂ : Fin cyc.length) (f₁ f₂ : Finset (Fin N)),
      IsCombDisk2 N tris →
      IsBdryCycleWalk2 N tris cyc →
      IsWeakConvexCCW Q →
      Q.length = cyc.length →
      i₁ ≠ i₂ →
      IsEarPeel N tris cyc i₁ f₁ →
      IsEarPeel N tris cyc i₂ f₂ →
      ∃ (i : Fin cyc.length) (f₀ : Finset (Fin N)),
        ((i = i₁ ∧ f₀ = f₁) ∨ (i = i₂ ∧ f₀ = f₂)) ∧
        IsWeakConvexCCW (Q.take i.val ++ Q.drop (i.val + 1)) ∧
        ∀ (pTris' : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (Φ' : ℝ × ℝ → (Fin N → ℝ)),
          ConvexDiskParamData N (tris.erase f₀)
            (cyc.take i.val ++ cyc.drop (i.val + 1))
            (Q.take i.val ++ Q.drop (i.val + 1)) pTris' Φ' →
          ∃ (pTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (Φ : ℝ × ℝ → (Fin N → ℝ)),
            ConvexDiskParamData N tris cyc Q pTris Φ :=
by
  intro hWind N tris cyc Q i₁ i₂ f₁ f₂ hDisk hWalk hWeak hQLen hne hEar₁ hEar₂
  have hM4 : 4 ≤ cyc.length := hEar₁.1
  have hQ4 : 4 ≤ Q.length := by omega
  let j₁ : Fin Q.length := ⟨i₁.val, by omega⟩
  let j₂ : Fin Q.length := ⟨i₂.val, by omega⟩
  have hj_ne : j₁ ≠ j₂ := by
    intro h
    exact hne (Fin.ext (Fin.mk.inj h))
  obtain ⟨j, hj_or, hRest⟩ :=
    weak_convex_two_ears_select_and_chop_geom hWind Q j₁ j₂ hQ4 hWeak hj_ne
  dsimp only at hRest
  rcases hRest with ⟨hWeak_sub, hBranch⟩
  have hIdxEq : ∀ (k₁ k₂ : ℕ) (h₁ : k₁ < Q.length) (h₂ : k₂ < Q.length),
      k₁ = k₂ → Q[k₁]'h₁ = Q[k₂]'h₂ := by
    rintro k₁ _ h₁ _ rfl
    rfl
  have hFinish : ∀ (i : Fin cyc.length) (f₀ : Finset (Fin N)),
      ((i = i₁ ∧ f₀ = f₁) ∨ (i = i₂ ∧ f₀ = f₂)) →
      IsEarPeel N tris cyc i f₀ →
      j.val = i.val →
      ∃ (i_out : Fin cyc.length) (f_out : Finset (Fin N)),
        ((i_out = i₁ ∧ f_out = f₁) ∨ (i_out = i₂ ∧ f_out = f₂)) ∧
        IsWeakConvexCCW (Q.take i_out.val ++ Q.drop (i_out.val + 1)) ∧
        ∀ (pTris' : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (Φ' : ℝ × ℝ → (Fin N → ℝ)),
          ConvexDiskParamData N (tris.erase f_out)
            (cyc.take i_out.val ++ cyc.drop (i_out.val + 1))
            (Q.take i_out.val ++ Q.drop (i_out.val + 1)) pTris' Φ' →
          ∃ (pTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (Φ : ℝ × ℝ → (Fin N → ℝ)),
            ConvexDiskParamData N tris cyc Q pTris Φ := by
    intro i f₀ hChoice hEar hji
    have hWeak_i : IsWeakConvexCCW (Q.take i.val ++ Q.drop (i.val + 1)) := by
      simpa only [hji] using hWeak_sub
    have hPrevLt : (i.val + cyc.length - 1) % cyc.length < Q.length :=
      Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hQLen.symm
    have hCurLt : i.val < Q.length :=
      Nat.lt_of_lt_of_eq i.isLt hQLen.symm
    have hNextLt : (i.val + 1) % cyc.length < Q.length :=
      Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hQLen.symm
    have hPrevEq :
        Q[(j.val + Q.length - 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) =
        Q[(i.val + cyc.length - 1) % cyc.length]'hPrevLt :=
      hIdxEq _ _ _ _ (by simp only [hji, hQLen])
    have hCurEq :
        Q[j.val]'j.isLt = Q[i.val]'hCurLt :=
      hIdxEq _ _ _ _ hji
    have hNextEq :
        Q[(j.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) =
        Q[(i.val + 1) % cyc.length]'hNextLt :=
      hIdxEq _ _ _ _ (by simp only [hji, hQLen])
    have hCsubEq :
        convexHull ℝ {q : ℝ × ℝ | q ∈ Q.take j.val ++ Q.drop (j.val + 1)} =
        convexHull ℝ {q : ℝ × ℝ | q ∈ Q.take i.val ++ Q.drop (i.val + 1)} := by
      simp only [hji]
    refine ⟨i, f₀, hChoice, hWeak_i, ?_⟩
    rcases hBranch with ⟨hDetPos, hNonneg, hUnion, hInter, hDisj⟩ | ⟨_, ⟨lam, hLam, hQcur⟩, hCEq, hEdgeEq⟩
    · rw [hPrevEq, hCurEq, hNextEq] at hDetPos hUnion hInter
      rw [hPrevEq, hNextEq] at hDisj
      rw [hCsubEq] at hUnion hInter
      have hNonneg' : ∀ p ∈ convexHull ℝ {q : ℝ × ℝ | q ∈ Q.take i.val ++ Q.drop (i.val + 1)},
          0 ≤ det2D
            (Q[(i.val + 1) % cyc.length]'hNextLt -
              Q[(i.val + cyc.length - 1) % cyc.length]'hPrevLt)
            (p - Q[(i.val + cyc.length - 1) % cyc.length]'hPrevLt) := by
        intro p hp
        rw [← hPrevEq, ← hNextEq]
        exact hNonneg p (hCsubEq.symm ▸ hp)
      exact convex_disk_param_strict_ear_paste N tris cyc Q i f₀ hQLen
        hDisk hWalk hWeak hEar hDetPos hNonneg' hUnion hInter hDisj
    · rw [hPrevEq, hCurEq, hNextEq] at hQcur
      rw [hCsubEq] at hCEq
      have hEdgeEq' : polyEdgeSet2D (Q.take i.val ++ Q.drop (i.val + 1)) = polyEdgeSet2D Q := by
        simpa only [hji] using hEdgeEq
      exact convex_disk_param_collinear_ear_median_split N tris cyc Q i f₀ lam hQLen
        hDisk hWalk hWeak hEar hLam hQcur hCEq hEdgeEq'
  rcases hj_or with rfl | rfl
  · exact hFinish i₁ f₁ (Or.inl ⟨rfl, rfl⟩) hEar₁ rfl
  · exact hFinish i₂ f₂ (Or.inr ⟨rfl, rfl⟩) hEar₂ rfl

