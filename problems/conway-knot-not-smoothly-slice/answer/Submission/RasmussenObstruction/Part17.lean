import ChallengeDeps
import Mathlib
import Submission.Defs.RasmussenObstruction.Part

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem r2_corner_bwd_to_bigon_event_sync (polys₁ polys₂ : List (List R3)) (scs : List ℕ) (q : ℕ)
    (i : Fin polys₁.length) (L₁ : List R3) (A B C : R3) (L₂ : List R3)
    (c_v k_v : ℕ)
    (hCom : CommonTriRegular polys₁ polys₂ i L₁ A B C L₂)
    (hSync : TriCommonSync polys₁ polys₂ scs q i L₁ A B C L₂)
    (hBase : IsR2TriCornerBase polys₁ i L₁ A B C c_v k_v)
    (hSideAC :
      let T_ac := openSegment ℝ (projXY A) (projXY C)
      let Pv := polys₁.getD c_v []
      let k_in := (k_v + Pv.length - 1) % Pv.length
      (polyEdgeSeg2D polys₁ c_v k_in ∩ T_ac).Nonempty ∧
      (polyEdgeSeg2D polys₁ c_v k_v ∩ T_ac).Nonempty) :
    R2BigonEventSync polys₂ polys₁ :=
by
  have h_catalog :
      let m := L₁.length
      let crs_s := rawPolyCrossings polys₂
      let n := crs_s.length
      let crs_b := rawPolyCrossings polys₁
      let Pv := polys₁.getD c_v []
      let N₁ := Pv.length
      let k_in := (k_v + N₁ - 1) % N₁
      3 ≤ N₁ ∧
      (c_v = i.val → m + 2 ≤ N₁) ∧
      ∃ (s_in t_in s_out t_out : ℝ)
        (triUnder inIsPos : Bool)
        (h_cr : crs_b.length = n + 2)
        (σ_cr : Equiv.Perm (Fin crs_b.length)),
        0 < s_in ∧ s_in < 1 ∧
        0 < t_in ∧ t_in < 1 ∧
        0 < s_out ∧ s_out < 1 ∧
        0 < t_out ∧ t_out < 1 ∧
        t_in ≠ t_out ∧
        (∀ r : Fin n,
          let idx_b := σ_cr ⟨r.val, by omega⟩
          let cr_s := crs_s[r.val]'r.isLt
          let cr_b := crs_b[idx_b.val]'idx_b.isLt
          (cr_b.cU, cr_b.kU) ≠ (i.val, m) ∧
          (cr_b.cO, cr_b.kO) ≠ (i.val, m) ∧
          cr_s = { cr_b with kU := shiftTriEdge i.val m cr_b.cU cr_b.kU,
                             kO := shiftTriEdge i.val m cr_b.cO cr_b.kO } ∧
          CrossingCornerBlock polys₁ cr_b = CrossingCornerBlock polys₂ cr_s ∧
          (cr_b.cU = c_v ∧ cr_b.kU = k_in → cr_b.sU < s_in) ∧
          (cr_b.cO = c_v ∧ cr_b.kO = k_in → cr_b.sO < s_in) ∧
          (cr_b.cU = c_v ∧ cr_b.kU = k_v → s_out < cr_b.sU) ∧
          (cr_b.cO = c_v ∧ cr_b.kO = k_v → s_out < cr_b.sO)) ∧
        (let idx_pos := σ_cr ⟨n, by omega⟩
         let idx_neg := σ_cr ⟨n + 1, by omega⟩
         let cr_pos := crs_b[idx_pos.val]'idx_pos.isLt
         let cr_neg := crs_b[idx_neg.val]'idx_neg.isLt
         let cr_in := if inIsPos then cr_pos else cr_neg
         let cr_out := if inIsPos then cr_neg else cr_pos
         cr_pos.isPos = true ∧
         cr_neg.isPos = false ∧
         (if triUnder then
            (cr_in.cU, cr_in.kU, cr_in.sU) = (i.val, m, t_in) ∧
            (cr_in.cO, cr_in.kO, cr_in.sO) = (c_v, k_in, s_in) ∧
            (cr_out.cU, cr_out.kU, cr_out.sU) = (i.val, m, t_out) ∧
            (cr_out.cO, cr_out.kO, cr_out.sO) = (c_v, k_v, s_out)
          else
            (cr_in.cU, cr_in.kU, cr_in.sU) = (c_v, k_in, s_in) ∧
            (cr_in.cO, cr_in.kO, cr_in.sO) = (i.val, m, t_in) ∧
            (cr_out.cU, cr_out.kU, cr_out.sU) = (c_v, k_v, s_out) ∧
            (cr_out.cO, cr_out.kO, cr_out.sO) = (i.val, m, t_out))) := by
    intro m crs_s n crs_b Pv N₁ k_in
    let a := projXY A
    let b := projXY B
    let c := projXY C
    let T2D := triHull2D (a, b, c)
    let D := det2XY A B C

    rcases hCom with ⟨hReg₁, hReg₂, hm_ge1, hD, ⟨hlen₁₂, hOtherPolys, hP₁_eq, hP₂_eq⟩, _, _, _⟩
    rcases hSync with ⟨_, _, hCat₁, hCat₂, _, _, _, _, hEdgeSync, hEdgeCases₂, hDisj3D, hExt₁₂, hExt₂₁⟩
    rcases hBase with ⟨hPrev, hNext, hc_v, hk_v, hv_int, hBg_in, hBg_out, hp_in_out, hp_out_out, hOtherDisj⟩

    have hPv_eq : Pv = polys₁[c_v]'hc_v := List.getD_eq_getElem polys₁ [] hc_v
    have hPv_mem : Pv ∈ polys₁ := hPv_eq ▸ List.getElem_mem hc_v
    have hN₁_ge3 : 3 ≤ N₁ := (hReg₁.1.2.1 Pv hPv_mem).1
    have hm_N₁ : c_v = i.val → m + 2 ≤ N₁ := by
      intro hsame
      have h1 : Pv = polys₁[i.val]'i.isLt := by subst hsame; exact hPv_eq
      dsimp only [N₁]
      rw [h1, hP₁_eq]
      simp [m]

    have hk_v_N₁ : k_v < N₁ := hk_v
    have hkin_lt : k_in < N₁ := Nat.mod_lt _ (by omega)
    have hkin_succ : (k_in + 1) % N₁ = k_v := by
      have hkin_val : k_in = if k_v = 0 then N₁ - 1 else k_v - 1 := by
        dsimp only [k_in]
        split_ifs with hkv0
        · rw [hkv0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        · rw [show k_v + N₁ - 1 = (k_v - 1) + N₁ by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hkin_val]
      split_ifs with hkv0
      · rw [show N₁ - 1 + 1 = N₁ by omega, Nat.mod_self, hkv0]
      · rw [show k_v - 1 + 1 = k_v by omega, Nat.mod_eq_of_lt hk_v_N₁]

    let Q_in := Pv.getD k_in 0
    let V := Pv.getD k_v 0
    let Q_out := Pv.getD ((k_v + 1) % N₁) 0
    let p_in := projXY Q_in
    let v := projXY V
    let p_out := projXY Q_out

    have hv_T2D : v ∈ T2D := hv_int.1
    have hkin_ne_kv : k_in ≠ k_v := by
      intro heq
      apply hp_in_out
      dsimp only [Pv, k_in] at heq ⊢
      rw [heq]
      exact hv_T2D

    let bary := r2TriBary a b c
    let D₀ := det2D (b.1 - a.1, b.2 - a.2) (c.1 - a.1, c.2 - a.2)
    have hD₀ : D₀ ≠ 0 := hD
    have hD₀_def : D₀ = (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) := rfl

    have hbary_sum : ∀ x : ℝ × ℝ, (bary x).1 + (bary x).2.1 + (bary x).2.2 = 1 := by
      intro x; dsimp only [bary, r2TriBary]; ring

    have hbary_rec : ∀ x : ℝ × ℝ, (bary x).1 • a + (bary x).2.1 • b + (bary x).2.2 • c = x := by
      intro x
      have h1 : (bary x).1 = 1 - (bary x).2.1 - (bary x).2.2 := rfl
      have h2 : (bary x).2.1 * D₀ = (x.1 - a.1) * (c.2 - a.2) - (x.2 - a.2) * (c.1 - a.1) :=
        div_mul_cancel₀ _ hD₀
      have h3 : (bary x).2.2 * D₀ = (b.1 - a.1) * (x.2 - a.2) - (b.2 - a.2) * (x.1 - a.1) :=
        div_mul_cancel₀ _ hD₀
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        have hmul : ((bary x).1 * a.1 + (bary x).2.1 * b.1 + (bary x).2.2 * c.1 - x.1) * D₀ = 0 := by
          calc ((bary x).1 * a.1 + (bary x).2.1 * b.1 + (bary x).2.2 * c.1 - x.1) * D₀
              = (a.1 - x.1) * D₀ + ((bary x).2.1 * D₀) * (b.1 - a.1) + ((bary x).2.2 * D₀) * (c.1 - a.1) := by
                  rw [h1]; ring
            _ = 0 := by rw [h2, h3, hD₀_def]; ring
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hD₀)
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        have hmul : ((bary x).1 * a.2 + (bary x).2.1 * b.2 + (bary x).2.2 * c.2 - x.2) * D₀ = 0 := by
          calc ((bary x).1 * a.2 + (bary x).2.1 * b.2 + (bary x).2.2 * c.2 - x.2) * D₀
              = (a.2 - x.2) * D₀ + ((bary x).2.1 * D₀) * (b.2 - a.2) + ((bary x).2.2 * D₀) * (c.2 - a.2) := by
                  rw [h1]; ring
            _ = 0 := by rw [h2, h3, hD₀_def]; ring
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hD₀)

    have hbary_aff : ∀ (x y : ℝ × ℝ) (θ : ℝ),
        let z := (1 - θ) • x + θ • y
        (bary z).1 = (1 - θ) * (bary x).1 + θ * (bary y).1 ∧
        (bary z).2.1 = (1 - θ) * (bary x).2.1 + θ * (bary y).2.1 ∧
        (bary z).2.2 = (1 - θ) * (bary x).2.2 + θ * (bary y).2.2 := by
      intro x y θ
      have h2 : (bary ((1 - θ) • x + θ • y)).2.1 = (1 - θ) * (bary x).2.1 + θ * (bary y).2.1 := by
        change det2D (((1 - θ) • x + θ • y).1 - a.1, ((1 - θ) • x + θ • y).2 - a.2) (c.1 - a.1, c.2 - a.2) / D₀ =
          (1 - θ) * (det2D (x.1 - a.1, x.2 - a.2) (c.1 - a.1, c.2 - a.2) / D₀) +
          θ * (det2D (y.1 - a.1, y.2 - a.2) (c.1 - a.1, c.2 - a.2) / D₀)
        simp only [det2D, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        field_simp [hD₀]
        ring
      have h3 : (bary ((1 - θ) • x + θ • y)).2.2 = (1 - θ) * (bary x).2.2 + θ * (bary y).2.2 := by
        change det2D (b.1 - a.1, b.2 - a.2) (((1 - θ) • x + θ • y).1 - a.1, ((1 - θ) • x + θ • y).2 - a.2) / D₀ =
          (1 - θ) * (det2D (b.1 - a.1, b.2 - a.2) (x.1 - a.1, x.2 - a.2) / D₀) +
          θ * (det2D (b.1 - a.1, b.2 - a.2) (y.1 - a.1, y.2 - a.2) / D₀)
        simp only [det2D, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        field_simp [hD₀]
        ring
      refine ⟨?_, h2, h3⟩
      change 1 - (bary ((1 - θ) • x + θ • y)).2.1 - (bary ((1 - θ) • x + θ • y)).2.2 =
        (1 - θ) * (1 - (bary x).2.1 - (bary x).2.2) + θ * (1 - (bary y).2.1 - (bary y).2.2)
      rw [h2, h3]
      ring

    have hbary_uniq : ∀ (x : ℝ × ℝ) (w₁ w₂ w₃ : ℝ),
        w₁ + w₂ + w₃ = 1 →
        w₁ • a + w₂ • b + w₃ • c = x →
        w₁ = (bary x).1 ∧ w₂ = (bary x).2.1 ∧ w₃ = (bary x).2.2 := by
      intro x w₁ w₂ w₃ hsum hx
      have hx1 : w₁ * a.1 + w₂ * b.1 + w₃ * c.1 = x.1 := by
        simpa [Prod.smul_fst, smul_eq_mul, add_assoc] using congrArg Prod.fst hx
      have hx2 : w₁ * a.2 + w₂ * b.2 + w₃ * c.2 = x.2 := by
        simpa [Prod.smul_snd, smul_eq_mul, add_assoc] using congrArg Prod.snd hx
      have hw1 : w₁ = 1 - w₂ - w₃ := by linarith
      have hw2 : w₂ = (bary x).2.1 := by
        change w₂ = ((x.1 - a.1) * (c.2 - a.2) - (x.2 - a.2) * (c.1 - a.1)) / D₀
        rw [eq_div_iff hD₀, ← hx1, ← hx2, hw1, hD₀_def]
        ring
      have hw3 : w₃ = (bary x).2.2 := by
        change w₃ = ((b.1 - a.1) * (x.2 - a.2) - (b.2 - a.2) * (x.1 - a.1)) / D₀
        rw [eq_div_iff hD₀, ← hx1, ← hx2, hw1, hD₀_def]
        ring
      exact ⟨by rw [hw1, hw2, hw3]; rfl, hw2, hw3⟩

    have hbary_a : bary a = (1, 0, 0) := by
      obtain ⟨h1, h2, h3⟩ := hbary_uniq a 1 0 0 (by ring) (by simp)
      exact Prod.ext h1.symm (Prod.ext h2.symm h3.symm)
    have hbary_b : bary b = (0, 1, 0) := by
      obtain ⟨h1, h2, h3⟩ := hbary_uniq b 0 1 0 (by ring) (by simp)
      exact Prod.ext h1.symm (Prod.ext h2.symm h3.symm)
    have hbary_c : bary c = (0, 0, 1) := by
      obtain ⟨h1, h2, h3⟩ := hbary_uniq c 0 0 1 (by ring) (by simp)
      exact Prod.ext h1.symm (Prod.ext h2.symm h3.symm)

    have hT2D_iff : ∀ x : ℝ × ℝ,
        x ∈ T2D ↔ 0 ≤ (bary x).1 ∧ 0 ≤ (bary x).2.1 ∧ 0 ≤ (bary x).2.2 := by
      intro x
      constructor
      · intro hx
        have hsub : T2D ⊆ {z : ℝ × ℝ | 0 ≤ (bary z).1 ∧ 0 ≤ (bary z).2.1 ∧ 0 ≤ (bary z).2.2} := by
          apply convexHull_min
          · intro z hz
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
            rcases hz with rfl | rfl | rfl
            · simp [hbary_a]
            · simp [hbary_b]
            · simp [hbary_c]
          · intro p hp q hq u w hu hw huw
            have hu_eq : u = 1 - w := by linarith
            change 0 ≤ (bary (u • p + w • q)).1 ∧ _
            rw [hu_eq]
            obtain ⟨h1, h2, h3⟩ := hbary_aff p q w
            refine ⟨?_, ?_, ?_⟩
            · rw [h1]; exact add_nonneg (mul_nonneg (by linarith) hp.1) (mul_nonneg hw hq.1)
            · rw [h2]; exact add_nonneg (mul_nonneg (by linarith) hp.2.1) (mul_nonneg hw hq.2.1)
            · rw [h3]; exact add_nonneg (mul_nonneg (by linarith) hp.2.2) (mul_nonneg hw hq.2.2)
        exact hsub hx
      · rintro ⟨hα, hβ, hγ⟩
        have ha_mem : a ∈ T2D := subset_convexHull ℝ _ (by simp)
        have hb_mem : b ∈ T2D := subset_convexHull ℝ _ (by simp)
        have hc_mem : c ∈ T2D := subset_convexHull ℝ _ (by simp)
        have hconv : Convex ℝ T2D := convex_convexHull ℝ _
        have hsum := hbary_sum x
        have hrec := hbary_rec x
        by_cases hs0 : (bary x).2.1 + (bary x).2.2 = 0
        · have hβ0 : (bary x).2.1 = 0 := by linarith
          have hγ0 : (bary x).2.2 = 0 := by linarith
          have hα1 : (bary x).1 = 1 := by linarith
          rw [← hrec, hα1, hβ0, hγ0]
          simpa using ha_mem
        · have hs_pos : 0 < (bary x).2.1 + (bary x).2.2 :=
            lt_of_le_of_ne (by linarith) (Ne.symm hs0)
          let s := (bary x).2.1 + (bary x).2.2
          let y := ((bary x).2.1 / s) • b + ((bary x).2.2 / s) • c
          have hy_mem : y ∈ T2D := hconv hb_mem hc_mem
            (div_nonneg hβ (le_of_lt hs_pos)) (div_nonneg hγ (le_of_lt hs_pos))
            (by dsimp [s]; field_simp [ne_of_gt hs_pos])
          have hx_eq : (bary x).1 • a + s • y = x := by
            conv_rhs => rw [← hrec]
            dsimp only [y, s]
            ext <;> {
              simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
              field_simp [ne_of_gt hs_pos]
              ring
            }
          rw [← hx_eq]
          exact hconv ha_mem hy_mem hα (le_of_lt hs_pos) (by dsimp [s]; linarith)

    have hseg_ab : ∀ x ∈ segment ℝ a b, (bary x).2.2 = 0 ∧ 0 ≤ (bary x).1 ∧ 0 ≤ (bary x).2.1 := by
      intro x hx
      rw [segment_eq_image] at hx
      rcases hx with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      obtain ⟨h1, h2, h3⟩ := hbary_uniq ((1 - θ) • a + θ • b) (1 - θ) θ 0 (by ring) (by simp)
      exact ⟨h3.symm, by linarith, by linarith⟩

    have hseg_bc : ∀ x ∈ segment ℝ b c, (bary x).1 = 0 ∧ 0 ≤ (bary x).2.1 ∧ 0 ≤ (bary x).2.2 := by
      intro x hx
      rw [segment_eq_image] at hx
      rcases hx with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      obtain ⟨h1, h2, h3⟩ := hbary_uniq ((1 - θ) • b + θ • c) 0 (1 - θ) θ (by ring) (by simp)
      exact ⟨h1.symm, by linarith, by linarith⟩

    have hopen_ac : ∀ x ∈ openSegment ℝ a c,
        0 < (bary x).1 ∧ (bary x).2.1 = 0 ∧ 0 < (bary x).2.2 ∧
        x = (1 - (bary x).2.2) • a + (bary x).2.2 • c := by
      intro x hx
      rw [openSegment_eq_image] at hx
      rcases hx with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      obtain ⟨h1, h2, h3⟩ := hbary_uniq ((1 - θ) • a + θ • c) (1 - θ) 0 θ (by ring) (by simp)
      refine ⟨by linarith, h2.symm, by linarith, ?_⟩
      rw [← h3]

    have hv_bary_pos : 0 < (bary v).1 ∧ 0 < (bary v).2.1 ∧ 0 < (bary v).2.2 := by
      obtain ⟨hv_hull, hv_not_ed⟩ := hv_int
      obtain ⟨hα0, hβ0, hγ0⟩ := (hT2D_iff v).mp hv_hull
      have hrec := hbary_rec v
      have hsum := hbary_sum v
      have hα_ne : (bary v).1 ≠ 0 := by
        intro h0
        apply hv_not_ed
        left; right
        rw [segment_eq_image]
        refine ⟨(bary v).2.2, ⟨hγ0, by linarith⟩, ?_⟩
        change (1 - (bary v).2.2) • b + (bary v).2.2 • c = v
        conv_rhs => rw [← hrec]
        rw [h0, show 1 - (bary v).2.2 = (bary v).2.1 by linarith]
        ext <;> simp <;> ring
      have hβ_ne : (bary v).2.1 ≠ 0 := by
        intro h0
        apply hv_not_ed
        right
        rw [segment_eq_image]
        refine ⟨(bary v).1, ⟨hα0, by linarith⟩, ?_⟩
        change (1 - (bary v).1) • c + (bary v).1 • a = v
        conv_rhs => rw [← hrec]
        rw [h0, show 1 - (bary v).1 = (bary v).2.2 by linarith]
        ext <;> simp <;> ring
      have hγ_ne : (bary v).2.2 ≠ 0 := by
        intro h0
        apply hv_not_ed
        left; left
        rw [segment_eq_image]
        refine ⟨(bary v).2.1, ⟨hβ0, by linarith⟩, ?_⟩
        change (1 - (bary v).2.1) • a + (bary v).2.1 • b = v
        conv_rhs => rw [← hrec]
        rw [h0, show 1 - (bary v).2.1 = (bary v).1 by linarith]
        ext <;> simp <;> ring
      exact ⟨lt_of_le_of_ne hα0 (Ne.symm hα_ne),
             lt_of_le_of_ne hβ0 (Ne.symm hβ_ne),
             lt_of_le_of_ne hγ0 (Ne.symm hγ_ne)⟩

    have hhgap_aff : ∀ (P Q : R3) (θ : ℝ),
        r2TriHeightGap A B C ((1 - θ) • P + θ • Q) =
          (1 - θ) * r2TriHeightGap A B C P + θ * r2TriHeightGap A B C Q := by
      intro P Q θ
      have hxy : projXY ((1 - θ) • P + θ • Q) = (1 - θ) • projXY P + θ • projXY Q := by
        ext <;> simp [projXY]
      have hz : projZ ((1 - θ) • P + θ • Q) = (1 - θ) * projZ P + θ * projZ Q := by
        simp [projZ]
      obtain ⟨h1, h2, h3⟩ := hbary_aff (projXY P) (projXY Q) θ
      unfold r2TriHeightGap
      rw [hxy, hz]
      change (1 - θ) * projZ P + θ * projZ Q -
        ((bary ((1 - θ) • projXY P + θ • projXY Q)).1 * projZ A +
         (bary ((1 - θ) • projXY P + θ • projXY Q)).2.1 * projZ B +
         (bary ((1 - θ) • projXY P + θ • projXY Q)).2.2 * projZ C) = _
      rw [h1, h2, h3]
      ring

    have hhgap_zero_mem : ∀ X : R3,
        projXY X ∈ T2D → r2TriHeightGap A B C X = 0 →
        X ∈ convexHull ℝ ({A, B, C} : Set R3) := by
      intro X hxy hgap
      obtain ⟨hα, hβ, hγ⟩ := (hT2D_iff (projXY X)).mp hxy
      have hsum := hbary_sum (projXY X)
      have hrec := hbary_rec (projXY X)
      have hA_mem : A ∈ convexHull ℝ ({A, B, C} : Set R3) := subset_convexHull ℝ _ (by simp)
      have hB_mem : B ∈ convexHull ℝ ({A, B, C} : Set R3) := subset_convexHull ℝ _ (by simp)
      have hC_mem : C ∈ convexHull ℝ ({A, B, C} : Set R3) := subset_convexHull ℝ _ (by simp)
      have hconv3 : Convex ℝ (convexHull ℝ ({A, B, C} : Set R3)) := convex_convexHull ℝ _
      let w := bary (projXY X)
      let Y : R3 := w.1 • A + w.2.1 • B + w.2.2 • C
      have hY_mem : Y ∈ convexHull ℝ ({A, B, C} : Set R3) := by
        by_cases hs0 : w.2.1 + w.2.2 = 0
        · have hβ0 : w.2.1 = 0 := by dsimp [w] at *; linarith
          have hγ0 : w.2.2 = 0 := by dsimp [w] at *; linarith
          have hα1 : w.1 = 1 := by dsimp [w] at *; linarith
          dsimp only [Y]; rw [hα1, hβ0, hγ0]; simpa using hA_mem
        · have hs_pos : 0 < w.2.1 + w.2.2 := lt_of_le_of_ne (by dsimp [w] at *; linarith) (Ne.symm hs0)
          let s := w.2.1 + w.2.2
          let Z : R3 := (w.2.1 / s) • B + (w.2.2 / s) • C
          have hZ_mem : Z ∈ convexHull ℝ ({A, B, C} : Set R3) := hconv3 hB_mem hC_mem
            (div_nonneg hβ (le_of_lt hs_pos)) (div_nonneg hγ (le_of_lt hs_pos))
            (by dsimp [s]; field_simp [ne_of_gt hs_pos])
          have hY_eq : w.1 • A + s • Z = Y := by
            dsimp only [Y, Z, s]
            ext j; simp; field_simp [ne_of_gt hs_pos]; ring
          rw [← hY_eq]
          exact hconv3 hA_mem hZ_mem hα (le_of_lt hs_pos) (by dsimp [s, w] at *; linarith)
      have hXY : X = Y := by
        ext j
        fin_cases j
        · have h0 := congrArg Prod.fst hrec
          simpa [Y, w, a, b, c, projXY, add_assoc] using h0.symm
        · have h1 := congrArg Prod.snd hrec
          simpa [Y, w, a, b, c, projXY, add_assoc] using h1.symm
        · unfold r2TriHeightGap at hgap
          have h2 : X 2 = w.1 * A 2 + w.2.1 * B 2 + w.2.2 * C 2 := by
            dsimp [projZ, w, bary, a, b, c] at hgap ⊢; linarith
          simpa [Y, add_assoc] using h2
      exact hXY ▸ hY_mem

    have hray_exit : ∀ p : ℝ × ℝ,
        p ∉ T2D →
        (segment ℝ v p ∩ openSegment ℝ a c).Nonempty →
        ∃ τ_star ∈ Set.Ioo (0 : ℝ) 1, ∃ t_star ∈ Set.Ioo (0 : ℝ) 1,
          let q_star := (1 - τ_star) • v + τ_star • p
          q_star = (1 - t_star) • a + t_star • c ∧
          q_star ∈ T2D ∧
          (∀ τ ∈ Set.Icc (0 : ℝ) 1,
            (1 - τ) • v + τ • p ∉ segment ℝ a b ∪ segment ℝ b c) ∧
          (∀ τ ∈ Set.Icc (0 : ℝ) 1,
            (1 - τ) • v + τ • p ∈ T2D ↔ τ ≤ τ_star) ∧
          det2D (c - a) (p - v) = ((bary v).2.1 / τ_star) * D := by
      intro p hp_out ⟨q_star, hq_seg, hq_ac⟩
      rw [segment_eq_image] at hq_seg
      rcases hq_seg with ⟨τ_star, ⟨hτ0, hτ1⟩, hq_eq⟩
      dsimp only at hq_eq
      obtain ⟨hq_α, hq_β, hq_γ, hq_ac_eq⟩ := hopen_ac q_star hq_ac
      have hq_T2D : q_star ∈ T2D :=
        (hT2D_iff q_star).mpr ⟨le_of_lt hq_α, le_of_eq hq_β.symm, le_of_lt hq_γ⟩
      have hτ_ne0 : τ_star ≠ 0 := by
        intro h0; rw [h0] at hq_eq; simp at hq_eq; subst hq_eq
        linarith [hv_bary_pos.2.1, hq_β]
      have hτ_ne1 : τ_star ≠ 1 := by
        intro h1; rw [h1] at hq_eq; simp at hq_eq; subst hq_eq
        exact hp_out hq_T2D
      have hτ_pos : 0 < τ_star := lt_of_le_of_ne hτ0 (Ne.symm hτ_ne0)
      have hτ_lt1 : τ_star < 1 := lt_of_le_of_ne hτ1 hτ_ne1
      let t_star := (bary q_star).2.2
      have ht_pos : 0 < t_star := hq_γ
      have ht_lt1 : t_star < 1 := by
        have hs := hbary_sum q_star
        dsimp [t_star]; linarith
      have hβ_q : (1 - τ_star) * (bary v).2.1 + τ_star * (bary p).2.1 = 0 := by
        have h := (hbary_aff v p τ_star).2.1
        rw [hq_eq, hq_β] at h
        exact h.symm
      have hβ_ray : ∀ τ : ℝ,
          (bary ((1 - τ) • v + τ • p)).2.1 = (bary v).2.1 * (1 - τ / τ_star) := by
        intro τ
        rw [(hbary_aff v p τ).2.1]
        have hsub : (bary p).2.1 - (bary v).2.1 = -(bary v).2.1 / τ_star := by
          field_simp [ne_of_gt hτ_pos]; linarith
        have hlin : (1 - τ) * (bary v).2.1 + τ * (bary p).2.1 =
            (bary v).2.1 + τ * ((bary p).2.1 - (bary v).2.1) := by ring
        rw [hlin, hsub]
        field_simp [ne_of_gt hτ_pos]; ring
      refine ⟨τ_star, ⟨hτ_pos, hτ_lt1⟩, t_star, ⟨ht_pos, ht_lt1⟩, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hq_eq]; exact hq_ac_eq
      · rw [hq_eq]; exact hq_T2D
      · intro τ ⟨h0, h1⟩ hmem_ed
        by_cases hlt : τ < τ_star
        · let θ := τ / τ_star
          have hθ0 : 0 ≤ θ := div_nonneg h0 (le_of_lt hτ_pos)
          have hθ1 : θ < 1 := (div_lt_one hτ_pos).mpr hlt
          have hr_eq : (1 - τ) • v + τ • p = (1 - θ) • v + θ • q_star := by
            rw [← hq_eq]
            dsimp only [θ]
            ext <;> {
              simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
              field_simp [ne_of_gt hτ_pos]
              ring
            }
          obtain ⟨hα_r, _, hγ_r⟩ := hbary_aff v q_star θ
          have hα_pos : 0 < (bary ((1 - τ) • v + τ • p)).1 := by
            rw [hr_eq, hα_r]
            exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) hv_bary_pos.1) (mul_nonneg hθ0 (le_of_lt hq_α))
          have hγ_pos : 0 < (bary ((1 - τ) • v + τ • p)).2.2 := by
            rw [hr_eq, hγ_r]
            exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) hv_bary_pos.2.2) (mul_nonneg hθ0 (le_of_lt hq_γ))
          rcases hmem_ed with hab | hbc
          · linarith [(hseg_ab _ hab).1, hγ_pos]
          · linarith [(hseg_bc _ hbc).1, hα_pos]
        · by_cases heq : τ = τ_star
          · rw [heq, hq_eq] at hmem_ed
            rcases hmem_ed with hab | hbc
            · linarith [(hseg_ab _ hab).1, hq_γ]
            · linarith [(hseg_bc _ hbc).1, hq_α]
          · have hgt : τ_star < τ := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
            have hdiv_gt : 1 < τ / τ_star := (one_lt_div hτ_pos).mpr hgt
            have hβ_neg : (bary ((1 - τ) • v + τ • p)).2.1 < 0 := by
              rw [hβ_ray τ]
              exact mul_neg_of_pos_of_neg hv_bary_pos.2.1 (by linarith)
            rcases hmem_ed with hab | hbc
            · linarith [(hseg_ab _ hab).2.2, hβ_neg]
            · linarith [(hseg_bc _ hbc).2.1, hβ_neg]
      · intro τ ⟨h0, h1⟩
        constructor
        · intro hmem_T
          by_contra hgt
          have hgt' : τ_star < τ := not_le.mp hgt
          have hdiv_gt : 1 < τ / τ_star := (one_lt_div hτ_pos).mpr hgt'
          have hβ_neg : (bary ((1 - τ) • v + τ • p)).2.1 < 0 := by
            rw [hβ_ray τ]
            exact mul_neg_of_pos_of_neg hv_bary_pos.2.1 (by linarith)
          linarith [((hT2D_iff _).mp hmem_T).2.1, hβ_neg]
        · intro hle
          have hconv : Convex ℝ T2D := convex_convexHull ℝ _
          let θ := τ / τ_star
          have hθ0 : 0 ≤ θ := div_nonneg h0 (le_of_lt hτ_pos)
          have hθ1 : θ ≤ 1 := (div_le_one hτ_pos).mpr hle
          have hr_eq : (1 - τ) • v + τ • p = (1 - θ) • v + θ • q_star := by
            rw [← hq_eq]
            dsimp only [θ]
            ext <;> {
              simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
              field_simp [ne_of_gt hτ_pos]
              ring
            }
          rw [hr_eq]
          exact hconv hv_T2D hq_T2D (by linarith) hθ0 (by ring)
      · have hrec_v := hbary_rec v
        have hsum_v := hbary_sum v
        let α_v := (bary v).1
        let β_v := (bary v).2.1
        let γ_v := (bary v).2.2
        have hv1 : v.1 = α_v * a.1 + β_v * b.1 + γ_v * c.1 := by
          simpa [α_v, β_v, γ_v, Prod.fst_add, Prod.smul_fst, smul_eq_mul, add_assoc] using (congrArg Prod.fst hrec_v).symm
        have hv2 : v.2 = α_v * a.2 + β_v * b.2 + γ_v * c.2 := by
          simpa [α_v, β_v, γ_v, Prod.snd_add, Prod.smul_snd, smul_eq_mul, add_assoc] using (congrArg Prod.snd hrec_v).symm
        have hq1 : q_star.1 = (1 - t_star) * a.1 + t_star * c.1 := by
          simpa [t_star, Prod.fst_add, Prod.smul_fst, smul_eq_mul] using congrArg Prod.fst hq_ac_eq
        have hq2 : q_star.2 = (1 - t_star) * a.2 + t_star * c.2 := by
          simpa [t_star, Prod.snd_add, Prod.smul_snd, smul_eq_mul] using congrArg Prod.snd hq_ac_eq
        have hp1 : p.1 - v.1 = (q_star.1 - v.1) / τ_star := by
          have h := congrArg Prod.fst hq_eq
          simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h
          field_simp [ne_of_gt hτ_pos]; linarith
        have hp2 : p.2 - v.2 = (q_star.2 - v.2) / τ_star := by
          have h := congrArg Prod.snd hq_eq
          simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at h
          field_simp [ne_of_gt hτ_pos]; linarith
        have hα_v : α_v = 1 - β_v - γ_v := by dsimp [α_v, β_v, γ_v] at *; linarith
        have hD_eq : D = (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) := rfl
        change (c.1 - a.1) * (p.2 - v.2) - (c.2 - a.2) * (p.1 - v.1) = (β_v / τ_star) * D
        rw [hp1, hp2, hq1, hq2, hv1, hv2, hα_v, hD_eq]
        field_simp [ne_of_gt hτ_pos]
        ring

    have hseg_in_eq : polyEdgeSeg2D polys₁ c_v k_in = segment ℝ v p_in := by
      dsimp only [polyEdgeSeg2D, p_in, v, Q_in, V, Pv, N₁]
      rw [hkin_succ, segment_symm]
    have hseg_out_eq : polyEdgeSeg2D polys₁ c_v k_v = segment ℝ v p_out := rfl

    have hSide_in : (segment ℝ v p_in ∩ openSegment ℝ a c).Nonempty := by
      rw [← hseg_in_eq]; exact hSideAC.1
    have hSide_out : (segment ℝ v p_out ∩ openSegment ℝ a c).Nonempty := by
      rw [← hseg_out_eq]; exact hSideAC.2

    obtain ⟨τ_in, ⟨hτ_in0, hτ_in1⟩, t_in, ⟨htin0, htin1⟩,
      hq_in_eq, hq_in_T2D, hin_avoid_ab_bc, hin_T2D_iff, hdet_pin⟩ :=
      hray_exit p_in hp_in_out hSide_in

    obtain ⟨τ_out, ⟨hτ_out0, hτ_out1⟩, t_out, ⟨htout0, htout1⟩,
      hq_out_eq, hq_out_T2D, hout_avoid_ab_bc, hout_T2D_iff, hdet_pout⟩ :=
      hray_exit p_out hp_out_out hSide_out

    let s_in := 1 - τ_in
    let s_out := τ_out
    have hsin0 : 0 < s_in := by dsimp [s_in]; linarith
    have hsin1 : s_in < 1 := by dsimp [s_in]; linarith
    have hsout0 : 0 < s_out := hτ_out0
    have hsout1 : s_out < 1 := hτ_out1

    let q_in := (1 - s_in) • p_in + s_in • v
    let q_out := (1 - s_out) • v + s_out • p_out

    have hqin_ac : q_in = (1 - t_in) • a + t_in • c := by
      have h : q_in = (1 - τ_in) • v + τ_in • p_in := by
        dsimp only [q_in, s_in]; ext <;> simp <;> ring
      rw [h]; exact hq_in_eq

    have hqout_ac : q_out = (1 - t_out) • a + t_out • c := hq_out_eq

    have hsin_slab : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        (1 - s) • p_in + s • v ∈ T2D ↔ s_in ≤ s := by
      intro s ⟨hs0, hs1⟩
      have heq : (1 - s) • p_in + s • v = (1 - (1 - s)) • v + (1 - s) • p_in := by
        ext <;> simp <;> ring
      rw [heq, hin_T2D_iff (1 - s) ⟨by linarith, by linarith⟩]
      dsimp only [s_in]
      constructor <;> intro h <;> linarith

    have hsout_slab : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        (1 - s) • v + s • p_out ∈ T2D ↔ s ≤ s_out :=
      hout_T2D_iff

    have hdet_din : det2D (c - a) (v - p_in) = -(((bary v).2.1 / τ_in) * D) := by
      have h : det2D (c - a) (v - p_in) = -det2D (c - a) (p_in - v) := by
        dsimp [det2D]; ring
      rw [h, hdet_pin]

    have hdet_dout : det2D (c - a) (p_out - v) = ((bary v).2.1 / τ_out) * D := hdet_pout

    let P₁ := polys₁[i.val]'i.isLt
    have hP₁_getD : polys₁.getD i.val [] = P₁ := List.getD_eq_getElem polys₁ [] i.isLt
    have hP₁_len : P₁.length = m + 2 + L₂.length := by
      dsimp only [P₁]; rw [hP₁_eq]; simp [m]; omega
    have hP₁_mem : P₁ ∈ polys₁ := List.getElem_mem i.isLt

    have hP₁_m : P₁.getD m 0 = A := by
      have hm_lt : m < P₁.length := by omega
      rw [List.getD_eq_getElem P₁ 0 hm_lt]
      dsimp only [P₁]
      simp [hP₁_eq, m]

    have hP₁_m1 : P₁.getD (m + 1) 0 = C := by
      have hm1_lt : m + 1 < P₁.length := by omega
      rw [List.getD_eq_getElem P₁ 0 hm1_lt]
      dsimp only [P₁]
      have h_app : L₁ ++ [A, C] ++ L₂ = L₁ ++ (A :: C :: L₂) := by simp
      simp only [hP₁_eq, h_app]
      rw [List.getElem_append_right (by omega)]
      simp [m]

    have hprev_int_out : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
        let a1 := projXY (P₁.getD (m - 1) 0)
        let a2 := projXY (P₁.getD ((m - 1 + 1) % P₁.length) 0)
        (1 - s) • a1 + s • a2 ∉ T2D := by
      intro s ⟨hs0, hs1⟩ a1 a2 hmem_T
      have hm_mod : (m - 1 + 1) % P₁.length = m := by
        rw [show m - 1 + 1 = m by omega, Nat.mod_eq_of_lt (by omega)]
      have ha2_eq : a2 = a := by dsimp only [a2, a]; rw [hm_mod, hP₁_m]
      have ha1_ne : a1 ≠ a := by
        have hk_lt : m - 1 < P₁.length := by omega
        have hne := hReg₁.2.1 P₁ hP₁_mem ⟨m - 1, hk_lt⟩
        dsimp only [a1, a]
        rw [List.getD_eq_getElem P₁ 0 hk_lt]
        intro heq
        apply hne
        simpa only [hm_mod, ← List.getD_eq_getElem P₁ 0 (show m < P₁.length by omega), hP₁_m] using heq.symm
      have hmem_seg : (1 - s) • a1 + s • a2 ∈ polyEdgeSeg2D polys₁ i.val (m - 1) := by
        dsimp only [polyEdgeSeg2D]; rw [hP₁_getD, segment_eq_image]
        exact ⟨s, ⟨le_of_lt hs0, le_of_lt hs1⟩, rfl⟩
      have hmem_inter : (1 - s) • a1 + s • a2 ∈ polyEdgeSeg2D polys₁ i.val (m - 1) ∩ T2D :=
        ⟨hmem_seg, hmem_T⟩
      rw [hPrev, Set.mem_singleton_iff, ha2_eq] at hmem_inter
      apply ha1_ne
      ext
      · have h1 := congrArg Prod.fst hmem_inter
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h1
        have hsub : (1 - s) * (a1.1 - a.1) = 0 := by linarith
        rcases mul_eq_zero.mp hsub with h | h <;> linarith
      · have h2 := congrArg Prod.snd hmem_inter
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at h2
        have hsub : (1 - s) * (a1.2 - a.2) = 0 := by linarith
        rcases mul_eq_zero.mp hsub with h | h <;> linarith

    have hnext_int_out : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
        let a1 := projXY (P₁.getD (m + 1) 0)
        let a2 := projXY (P₁.getD ((m + 1 + 1) % P₁.length) 0)
        (1 - s) • a1 + s • a2 ∉ T2D := by
      intro s ⟨hs0, hs1⟩ a1 a2 hmem_T
      have ha1_eq : a1 = c := by dsimp only [a1, c]; rw [hP₁_m1]
      have ha2_ne : a2 ≠ c := by
        have hk_lt : m + 1 < P₁.length := by omega
        have hne := hReg₁.2.1 P₁ hP₁_mem ⟨m + 1, hk_lt⟩
        dsimp only [a2, c]
        rw [List.getD_eq_getElem P₁ 0 (Nat.mod_lt _ (by omega))]
        intro heq
        apply hne
        simpa only [← List.getD_eq_getElem P₁ 0 hk_lt, hP₁_m1] using heq
      have hmem_seg : (1 - s) • a1 + s • a2 ∈ polyEdgeSeg2D polys₁ i.val (m + 1) := by
        dsimp only [polyEdgeSeg2D]; rw [hP₁_getD, segment_eq_image]
        exact ⟨s, ⟨le_of_lt hs0, le_of_lt hs1⟩, rfl⟩
      have hmem_inter : (1 - s) • a1 + s • a2 ∈ polyEdgeSeg2D polys₁ i.val (m + 1) ∩ T2D :=
        ⟨hmem_seg, hmem_T⟩
      rw [hNext, Set.mem_singleton_iff, ha1_eq] at hmem_inter
      apply ha2_ne
      ext
      · have h1 := congrArg Prod.fst hmem_inter
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h1
        have hsub : s * (a2.1 - c.1) = 0 := by linarith
        rcases mul_eq_zero.mp hsub with h | h <;> linarith
      · have h2 := congrArg Prod.snd hmem_inter
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at h2
        have hsub : s * (a2.2 - c.2) = 0 := by linarith
        rcases mul_eq_zero.mp hsub with h | h <;> linarith

    have hnon_tri_in_T2D : ∀ (c₀ k₀ : ℕ) (s : ℝ),
        c₀ < polys₁.length →
        k₀ < (polys₁.getD c₀ []).length →
        (c₀, k₀) ≠ (i.val, m) →
        s ∈ Set.Ioo (0 : ℝ) 1 →
        let P₀ := polys₁.getD c₀ []
        (1 - s) • projXY (P₀.getD k₀ 0) + s • projXY (P₀.getD ((k₀ + 1) % P₀.length) 0) ∈ T2D →
        (c₀, k₀) = (c_v, k_in) ∨ (c₀, k₀) = (c_v, k_v) := by
      intro c₀ k₀ s hc₀ hk₀ hne_m hs P₀ hmem_T
      by_cases hprev_eq : (c₀, k₀) = (i.val, m - 1)
      · injection hprev_eq with hc_eq hk_eq
        subst hc_eq hk_eq
        exfalso
        exact hprev_int_out s hs (by simpa only [P₀, hP₁_getD] using hmem_T)
      · by_cases hnext_eq : (c₀, k₀) = (i.val, m + 1)
        · injection hnext_eq with hc_eq hk_eq
          subst hc_eq hk_eq
          exfalso
          exact hnext_int_out s hs (by simpa only [P₀, hP₁_getD] using hmem_T)
        · have hbg : IsNonIncBgEdgeIdx polys₁ i m c₀ k₀ :=
            ⟨hc₀, hk₀, hprev_eq, hne_m, hnext_eq⟩
          by_contra hnot
          push_neg at hnot
          have hdisj := hOtherDisj c₀ k₀ hbg hnot.1 hnot.2
          have hmem_seg : (1 - s) • projXY (P₀.getD k₀ 0) +
              s • projXY (P₀.getD ((k₀ + 1) % P₀.length) 0) ∈
              polyEdgeSeg2D polys₁ c₀ k₀ := by
            dsimp only [polyEdgeSeg2D, P₀]; rw [segment_eq_image]
            exact ⟨s, ⟨le_of_lt hs.1, le_of_lt hs.2⟩, rfl⟩
          exact Set.disjoint_left.mp hdisj hmem_seg hmem_T

    have hedgeOpt_some : ∀ (polys : List (List R3)) (cU kU cO kO : ℕ) (cr : RawPolyCrossing),
        edgePairCrossingOpt polys cU kU cO kO = some cr →
        let PU := polys.getD cU []
        let PO := polys.getD cO []
        let a1 := projXY (PU.getD kU 0)
        let a2 := projXY (PU.getD ((kU + 1) % PU.length) 0)
        let b1 := projXY (PO.getD kO 0)
        let b2 := projXY (PO.getD ((kO + 1) % PO.length) 0)
        cr.cU = cU ∧ cr.kU = kU ∧ cr.cO = cO ∧ cr.kO = kO ∧
        cr.du = a2 - a1 ∧ cr.doVec = b2 - b1 ∧
        det2D cr.du cr.doVec ≠ 0 ∧
        cr.pt = (1 - cr.sU) • a1 + cr.sU • a2 ∧
        cr.pt = (1 - cr.sO) • b1 + cr.sO • b2 := by
      intro polys cU kU cO kO cr hopt
      unfold edgePairCrossingOpt at hopt
      dsimp only at hopt
      split_ifs at hopt with hdet0 hcond
      have hdet_ne : ¬ ((projXY ((polys.getD cU []).getD ((kU + 1) % (polys.getD cU []).length) 0)).1 -
          (projXY ((polys.getD cU []).getD kU 0)).1) *
          ((projXY ((polys.getD cO []).getD ((kO + 1) % (polys.getD cO []).length) 0)).2 -
          (projXY ((polys.getD cO []).getD kO 0)).2) -
          ((projXY ((polys.getD cU []).getD ((kU + 1) % (polys.getD cU []).length) 0)).2 -
          (projXY ((polys.getD cU []).getD kU 0)).2) *
          ((projXY ((polys.getD cO []).getD ((kO + 1) % (polys.getD cO []).length) 0)).1 -
          (projXY ((polys.getD cO []).getD kO 0)).1) = 0 := by
        intro hz
        exact hdet0 (@decide_eq_true _ (Classical.propDecidable _) hz)
      injection hopt with hcr
      subst hcr
      let PU := polys.getD cU []
      let PO := polys.getD cO []
      let a1 := projXY (PU.getD kU 0)
      let a2 := projXY (PU.getD ((kU + 1) % PU.length) 0)
      let b1 := projXY (PO.getD kO 0)
      let b2 := projXY (PO.getD ((kO + 1) % PO.length) 0)
      let dx1 := a2.1 - a1.1
      let dy1 := a2.2 - a1.2
      let dx2 := b2.1 - b1.1
      let dy2 := b2.2 - b1.2
      let det := dx1 * dy2 - dy1 * dx2
      let rx := b1.1 - a1.1
      let ry := b1.2 - a1.2
      let s := (rx * dy2 - ry * dx2) / det
      let t := (rx * dy1 - ry * dx1) / det
      have hdet_ne' : det ≠ 0 := hdet_ne
      have hs_mul : s * det = rx * dy2 - ry * dx2 := div_mul_cancel₀ _ hdet_ne'
      have ht_mul : t * det = rx * dy1 - ry * dx1 := div_mul_cancel₀ _ hdet_ne'
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, hdet_ne, ?_, ?_⟩
      · ext <;> simp <;> ring
      · ext
        · change a1.1 + s * dx1 = (1 - t) * b1.1 + t * b2.1
          have hmul : ((a1.1 + s * dx1) - ((1 - t) * b1.1 + t * b2.1)) * det = 0 := by
            calc ((a1.1 + s * dx1) - ((1 - t) * b1.1 + t * b2.1)) * det
                = (s * det) * dx1 - (t * det) * dx2 - rx * det := by dsimp [dx2, rx]; ring
              _ = 0 := by rw [hs_mul, ht_mul]; dsimp [det, dx1, dy1, dx2, dy2, rx, ry]; ring
          exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hdet_ne')
        · change a1.2 + s * dy1 = (1 - t) * b1.2 + t * b2.2
          have hmul : ((a1.2 + s * dy1) - ((1 - t) * b1.2 + t * b2.2)) * det = 0 := by
            calc ((a1.2 + s * dy1) - ((1 - t) * b1.2 + t * b2.2)) * det
                = (s * det) * dy1 - (t * det) * dy2 - ry * det := by dsimp [dy2, ry]; ring
              _ = 0 := by rw [hs_mul, ht_mul]; dsimp [det, dx1, dy1, dx2, dy2, rx, ry]; ring
          exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hdet_ne')

    have hcorner_no_cross : ∀ (s₁ s₂ : ℝ) (du doVec : ℝ × ℝ),
        0 < s₁ → s₁ < 1 →
        (1 - s₁) • p_in + s₁ • v = (1 - s₂) • v + s₂ • p_out →
        ((du = v - p_in ∧ doVec = p_out - v) ∨ (du = p_out - v ∧ doVec = v - p_in)) →
        det2D du doVec = 0 := by
      intro s₁ s₂ du doVec _ hs₁_lt heq hdirs
      have hx1 := congrArg Prod.fst heq
      have hx2 := congrArg Prod.snd heq
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hx1 hx2
      have hdet0 : det2D (v - p_in) (p_out - v) = 0 := by
        have hmul : (1 - s₁) * det2D (v - p_in) (p_out - v) = 0 := by
          dsimp only [det2D, Prod.fst_sub, Prod.snd_sub]
          have r1 : (1 - s₁) * (v.1 - p_in.1) = -s₂ * (p_out.1 - v.1) := by linarith
          have r2 : (1 - s₁) * (v.2 - p_in.2) = -s₂ * (p_out.2 - v.2) := by linarith
          calc (1 - s₁) * ((v.1 - p_in.1) * (p_out.2 - v.2) - (v.2 - p_in.2) * (p_out.1 - v.1))
              = ((1 - s₁) * (v.1 - p_in.1)) * (p_out.2 - v.2) -
                ((1 - s₁) * (v.2 - p_in.2)) * (p_out.1 - v.1) := by ring
            _ = (-s₂ * (p_out.1 - v.1)) * (p_out.2 - v.2) -
                (-s₂ * (p_out.2 - v.2)) * (p_out.1 - v.1) := by rw [r1, r2]
            _ = 0 := by ring
        rcases mul_eq_zero.mp hmul with h | h
        · linarith
        · exact h
      rcases hdirs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hdet0
      · dsimp [det2D] at hdet0 ⊢; linarith

    let P₂ := polys₂[i.val]'(hlen₁₂ ▸ i.isLt)
    have hP₂_getD : polys₂.getD i.val [] = P₂ := List.getD_eq_getElem polys₂ [] (hlen₁₂ ▸ i.isLt)
    have hP₂_len : P₂.length = m + 3 + L₂.length := by
      dsimp only [P₂]; rw [hP₂_eq]; simp [m]; omega
    have hP₂_m : P₂.getD m 0 = A := by
      rw [List.getD_eq_getElem P₂ 0 (by omega)]; dsimp only [P₂]; simp [hP₂_eq, m]
    have hP₂_m1 : P₂.getD (m + 1) 0 = B := by
      rw [List.getD_eq_getElem P₂ 0 (by omega)]; dsimp only [P₂]
      have h_app : L₁ ++ [A, B, C] ++ L₂ = L₁ ++ (A :: B :: C :: L₂) := by simp
      simp only [hP₂_eq, h_app]; rw [List.getElem_append_right (by omega)]; simp [m]
    have hP₂_m2 : P₂.getD (m + 2) 0 = C := by
      rw [List.getD_eq_getElem P₂ 0 (by omega)]; dsimp only [P₂]
      have h_app : L₁ ++ [A, B, C] ++ L₂ = L₁ ++ (A :: B :: C :: L₂) := by simp
      simp only [hP₂_eq, h_app]; rw [List.getElem_append_right (by omega)]; simp [m]

    have hcrs₂_outside : ∀ cr₂ ∈ crs_s, cr₂.pt ∉ T2D := by
      intro cr₂ hmem₂ hpt_T
      obtain ⟨hcU, hkU, hcO, hkO, hsU0, hsU1, hsO0, hsO1, hdet_ne, hopt⟩ := hCat₂.2.1 cr₂ hmem₂
      obtain ⟨_, _, _, _, hdu_eq, hdo_eq, _, hptU, hptO⟩ :=
        hedgeOpt_some polys₂ cr₂.cU cr₂.kU cr₂.cO cr₂.kO cr₂ hopt
      have h_edge₂ : ∀ (c₂ k₂ : ℕ) (s : ℝ),
          c₂ < polys₂.length → k₂ < (polys₂.getD c₂ []).length →
          0 < s → s < 1 →
          let Q := polys₂.getD c₂ []
          let a1 := projXY (Q.getD k₂ 0)
          let a2 := projXY (Q.getD ((k₂ + 1) % Q.length) 0)
          cr₂.pt = (1 - s) • a1 + s • a2 →
          (c₂ = i.val ∧ k₂ = m ∧ cr₂.pt ∈ segment ℝ a b ∧ 0 < (bary cr₂.pt).1 ∧ (bary cr₂.pt).2.2 = 0) ∨
          (c₂ = i.val ∧ k₂ = m + 1 ∧ cr₂.pt ∈ segment ℝ b c ∧ (bary cr₂.pt).1 = 0 ∧ 0 < (bary cr₂.pt).2.2) ∨
          (c₂ = c_v ∧ k₂ = shiftTriEdge i.val m c_v k_in ∧ a1 = p_in ∧ a2 = v ∧
            cr₂.pt ∉ segment ℝ a b ∪ segment ℝ b c) ∨
          (c₂ = c_v ∧ k₂ = shiftTriEdge i.val m c_v k_v ∧ a1 = v ∧ a2 = p_out ∧
            cr₂.pt ∉ segment ℝ a b ∪ segment ℝ b c) := by
        intro c₂ k₂ s hc₂ hk₂ hs0 hs1 Q a1 a2 hpt_s
        rcases hEdgeCases₂ c₂ hc₂ k₂ hk₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨k₁, hk₁, hne_m, rfl⟩
        · left
          have ha1 : a1 = a := by
            dsimp only [a1, Q, a]; rw [hP₂_getD, hP₂_m]
          have ha2 : a2 = b := by
            dsimp only [a2, Q, b]; rw [hP₂_getD, Nat.mod_eq_of_lt (show m + 1 < P₂.length by omega), hP₂_m1]
          rw [ha1, ha2] at hpt_s
          have hseg : cr₂.pt ∈ segment ℝ a b := by
            rw [hpt_s, segment_eq_image]; exact ⟨s, ⟨le_of_lt hs0, le_of_lt hs1⟩, rfl⟩
          obtain ⟨h1, _, h3⟩ := hbary_uniq cr₂.pt (1 - s) s 0 (by ring) (by simpa using hpt_s.symm)
          exact ⟨rfl, rfl, hseg, by linarith, h3.symm⟩
        · right; left
          have ha1 : a1 = b := by
            dsimp only [a1, Q, b]; rw [hP₂_getD, hP₂_m1]
          have ha2 : a2 = c := by
            dsimp only [a2, Q, c]; rw [hP₂_getD, Nat.mod_eq_of_lt (show m + 1 + 1 < P₂.length by omega), hP₂_m2]
          rw [ha1, ha2] at hpt_s
          have hseg : cr₂.pt ∈ segment ℝ b c := by
            rw [hpt_s, segment_eq_image]; exact ⟨s, ⟨le_of_lt hs0, le_of_lt hs1⟩, rfl⟩
          obtain ⟨h1, _, h3⟩ := hbary_uniq cr₂.pt 0 (1 - s) s (by ring) (by simpa using hpt_s.symm)
          exact ⟨rfl, rfl, hseg, h1.symm, by linarith⟩
        · have hc₂_1 : c₂ < polys₁.length := hlen₁₂.symm ▸ hc₂
          obtain ⟨_, hv0, hv1, _⟩ := hEdgeSync c₂ hc₂_1 k₁ hk₁ hne_m
          have ha1_eq : a1 = projXY ((polys₁.getD c₂ []).getD k₁ 0) := by
            dsimp only [a1, Q]; rw [hv0]
          have ha2_eq : a2 = projXY ((polys₁.getD c₂ []).getD ((k₁ + 1) % (polys₁.getD c₂ []).length) 0) := by
            dsimp only [a2, Q]; rw [hv1]
          have hmem1 : (1 - s) • projXY ((polys₁.getD c₂ []).getD k₁ 0) +
              s • projXY ((polys₁.getD c₂ []).getD ((k₁ + 1) % (polys₁.getD c₂ []).length) 0) ∈ T2D := by
            rw [← ha1_eq, ← ha2_eq, ← hpt_s]; exact hpt_T
          rcases hnon_tri_in_T2D c₂ k₁ s hc₂_1 hk₁ hne_m ⟨hs0, hs1⟩ hmem1 with h_in | h_out
          · injection h_in with hc_eq hk_eq
            subst hc_eq hk_eq
            right; right; left
            have ha1' : a1 = p_in := ha1_eq
            have ha2' : a2 = v := by
              rw [ha2_eq]; dsimp only [v, V, Pv, N₁] at hkin_succ ⊢; rw [hkin_succ]
            refine ⟨rfl, rfl, ha1', ha2', ?_⟩
            rw [hpt_s, ha1', ha2']
            have hrev : (1 - s) • p_in + s • v = (1 - (1 - s)) • v + (1 - s) • p_in := by
              ext <;> simp <;> ring
            rw [hrev]
            exact hin_avoid_ab_bc (1 - s) ⟨by linarith, by linarith⟩
          · injection h_out with hc_eq hk_eq
            subst hc_eq hk_eq
            right; right; right
            exact ⟨rfl, rfl, ha1_eq, ha2_eq, by
              rw [hpt_s, ha1_eq, ha2_eq]
              exact hout_avoid_ab_bc s ⟨le_of_lt hs0, le_of_lt hs1⟩⟩
      have hU := h_edge₂ cr₂.cU cr₂.kU cr₂.sU hcU hkU hsU0 hsU1 hptU
      have hO := h_edge₂ cr₂.cO cr₂.kO cr₂.sO hcO hkO hsO0 hsO1 hptO
      have hne_UO : (cr₂.cU, cr₂.kU) ≠ (cr₂.cO, cr₂.kO) := by
        intro heq
        injection heq with hc_eq hk_eq
        rw [hc_eq, hk_eq, ← hdo_eq] at hdu_eq
        apply hdet_ne
        rw [hdu_eq]; ring
      rcases hU with ⟨hc1, hk1, hseg1, hα1, hγ1⟩ | ⟨hc1, hk1, hseg1, hα1, hγ1⟩ |
          ⟨hc1, hk1, ha1_u, ha2_u, havoid1⟩ | ⟨hc1, hk1, ha1_u, ha2_u, havoid1⟩
      · rcases hO with ⟨hc2, hk2, _, _, _⟩ | ⟨_, _, _, hα2, _⟩ | ⟨_, _, _, _, hav2⟩ | ⟨_, _, _, _, hav2⟩
        · exact hne_UO (Prod.ext (hc1.trans hc2.symm) (hk1.trans hk2.symm))
        · linarith
        · exact hav2 (Or.inl hseg1)
        · exact hav2 (Or.inl hseg1)
      · rcases hO with ⟨_, _, _, hα2, _⟩ | ⟨hc2, hk2, _, _, _⟩ | ⟨_, _, _, _, hav2⟩ | ⟨_, _, _, _, hav2⟩
        · linarith
        · exact hne_UO (Prod.ext (hc1.trans hc2.symm) (hk1.trans hk2.symm))
        · exact hav2 (Or.inr hseg1)
        · exact hav2 (Or.inr hseg1)
      · rcases hO with ⟨_, _, hseg2, _, _⟩ | ⟨_, _, hseg2, _, _⟩ |
            ⟨hc2, hk2, _, _, _⟩ | ⟨_, _, ha1_o, ha2_o, _⟩
        · exact havoid1 (Or.inl hseg2)
        · exact havoid1 (Or.inr hseg2)
        · exact hne_UO (Prod.ext (hc1.trans hc2.symm) (hk1.trans hk2.symm))
        · rw [ha1_u, ha2_u] at hdu_eq hptU
          rw [ha1_o, ha2_o] at hdo_eq hptO
          exact hdet_ne (hcorner_no_cross cr₂.sU cr₂.sO cr₂.du cr₂.doVec hsU0 hsU1
            (hptU.symm.trans hptO) (Or.inl ⟨hdu_eq, hdo_eq⟩))
      · rcases hO with ⟨_, _, hseg2, _, _⟩ | ⟨_, _, hseg2, _, _⟩ |
            ⟨_, _, ha1_o, ha2_o, _⟩ | ⟨hc2, hk2, _, _, _⟩
        · exact havoid1 (Or.inl hseg2)
        · exact havoid1 (Or.inr hseg2)
        · rw [ha1_u, ha2_u] at hdu_eq hptU
          rw [ha1_o, ha2_o] at hdo_eq hptO
          exact hdet_ne (hcorner_no_cross cr₂.sO cr₂.sU cr₂.du cr₂.doVec hsO0 hsO1
            (hptO.symm.trans hptU) (Or.inr ⟨hdu_eq, hdo_eq⟩))
        · exact hne_UO (Prod.ext (hc1.trans hc2.symm) (hk1.trans hk2.symm))

    let X_in : R3 := (1 - s_in) • Q_in + s_in • V
    let X_out : R3 := (1 - s_out) • V + s_out • Q_out

    have hsubseg_same_sign : ∀ (P₀ P₁' X₀ X₁ : R3),
        X₀ ∈ segment ℝ P₀ P₁' →
        X₁ ∈ segment ℝ P₀ P₁' →
        projXY X₀ ∈ T2D →
        projXY X₁ ∈ T2D →
        Disjoint (segment ℝ P₀ P₁') (convexHull ℝ ({A, B, C} : Set R3)) →
        r2TriHeightGap A B C X₀ ≠ 0 ∧
        r2TriHeightGap A B C X₁ ≠ 0 ∧
        0 < r2TriHeightGap A B C X₀ * r2TriHeightGap A B C X₁ := by
      intro P₀ P₁' X₀ X₁ hX₀_seg hX₁_seg hX₀_T hX₁_T hdisj
      have h_nonvan : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
          r2TriHeightGap A B C ((1 - θ) • X₀ + θ • X₁) ≠ 0 := by
        intro θ ⟨hθ0, hθ1⟩ hgap0
        have hseg_mem : (1 - θ) • X₀ + θ • X₁ ∈ segment ℝ P₀ P₁' :=
          (convex_segment P₀ P₁') hX₀_seg hX₁_seg (by linarith) hθ0 (by ring)
        have hxy_mem : projXY ((1 - θ) • X₀ + θ • X₁) ∈ T2D := by
          have hxy_eq : projXY ((1 - θ) • X₀ + θ • X₁) = (1 - θ) • projXY X₀ + θ • projXY X₁ := by
            ext <;> simp [projXY]
          rw [hxy_eq]
          exact (convex_convexHull ℝ _) hX₀_T hX₁_T (by linarith) hθ0 (by ring)
        exact Set.disjoint_left.mp hdisj hseg_mem (hhgap_zero_mem _ hxy_mem hgap0)
      have h0_ne : r2TriHeightGap A B C X₀ ≠ 0 := by
        simpa using h_nonvan 0 ⟨le_rfl, zero_le_one⟩
      have h1_ne : r2TriHeightGap A B C X₁ ≠ 0 := by
        simpa using h_nonvan 1 ⟨zero_le_one, le_rfl⟩
      refine ⟨h0_ne, h1_ne, ?_⟩
      by_contra hle
      have hneg : r2TriHeightGap A B C X₀ * r2TriHeightGap A B C X₁ < 0 :=
        lt_of_le_of_ne (not_lt.mp hle) (mul_ne_zero h0_ne h1_ne)
      let g₀ := r2TriHeightGap A B C X₀
      let g₁ := r2TriHeightGap A B C X₁
      have hdiff_ne : g₀ - g₁ ≠ 0 := by
        intro heq
        have hsq : g₀ * g₁ = g₀ * g₀ := by dsimp [g₀, g₁] at *; rw [← sub_eq_zero.mp heq]
        linarith [mul_self_nonneg g₀]
      let θ_star := g₀ / (g₀ - g₁)
      have hθ_mem : θ_star ∈ Set.Icc (0 : ℝ) 1 := by
        dsimp only [θ_star]
        rcases lt_or_gt_of_ne h0_ne with hg₀_neg | hg₀_pos
        · have hg₁_pos : 0 < g₁ := by nlinarith
          have hden_neg : g₀ - g₁ < 0 := by linarith
          exact ⟨div_nonneg_of_nonpos (le_of_lt hg₀_neg) (le_of_lt hden_neg),
                 (div_le_one_of_neg hden_neg).mpr (by linarith)⟩
        · have hg₁_neg : g₁ < 0 := by nlinarith
          have hden_pos : 0 < g₀ - g₁ := by linarith
          exact ⟨div_nonneg (le_of_lt hg₀_pos) (le_of_lt hden_pos),
                 (div_le_one hden_pos).mpr (by linarith)⟩
      apply h_nonvan θ_star hθ_mem
      rw [hhgap_aff X₀ X₁ θ_star]
      change (1 - θ_star) * g₀ + θ_star * g₁ = 0
      dsimp only [θ_star]
      field_simp [hdiff_ne]
      ring

    have hXin_seg : X_in ∈ segment ℝ Q_in V := by
      rw [segment_eq_image]; exact ⟨s_in, ⟨le_of_lt hsin0, le_of_lt hsin1⟩, rfl⟩
    have hXout_seg : X_out ∈ segment ℝ V Q_out := by
      rw [segment_eq_image]; exact ⟨s_out, ⟨le_of_lt hsout0, le_of_lt hsout1⟩, rfl⟩
    have hXin_xy : projXY X_in = q_in := by ext <;> simp [X_in, q_in, p_in, v, projXY]
    have hXout_xy : projXY X_out = q_out := by ext <;> simp [X_out, q_out, v, p_out, projXY]

    have hdisj_in : Disjoint (segment ℝ Q_in V) (convexHull ℝ ({A, B, C} : Set R3)) := by
      have hd := hDisj3D c_v k_in hBg_in
      dsimp only [Q_in, V, Pv, N₁] at hkin_succ ⊢
      simpa only [hkin_succ] using hd
    have hdisj_out : Disjoint (segment ℝ V Q_out) (convexHull ℝ ({A, B, C} : Set R3)) :=
      hDisj3D c_v k_v hBg_out

    obtain ⟨hgap_in_ne, hgap_V_ne, hprod_in⟩ := hsubseg_same_sign Q_in V X_in V
      hXin_seg (right_mem_segment ℝ Q_in V) (hXin_xy ▸ (hsin_slab s_in ⟨le_of_lt hsin0, le_of_lt hsin1⟩).mpr le_rfl)
      hv_T2D hdisj_in
    obtain ⟨_, hgap_out_ne, hprod_out⟩ := hsubseg_same_sign V Q_out V X_out
      (left_mem_segment ℝ V Q_out) hXout_seg hv_T2D
      (hXout_xy ▸ (hsout_slab s_out ⟨le_of_lt hsout0, le_of_lt hsout1⟩).mpr le_rfl) hdisj_out

    have hgap_in_formula : r2TriHeightGap A B C X_in =
        (projZ Q_in + s_in * (projZ V - projZ Q_in)) - (projZ A + t_in * (projZ C - projZ A)) := by
      unfold r2TriHeightGap
      rw [hXin_xy]
      obtain ⟨h1, h2, h3⟩ := hbary_uniq q_in (1 - t_in) 0 t_in (by ring) (by simpa using hqin_ac.symm)
      change projZ X_in - ((bary q_in).1 * projZ A + (bary q_in).2.1 * projZ B + (bary q_in).2.2 * projZ C) = _
      rw [← h1, ← h2, ← h3]
      dsimp only [X_in, projZ]
      simp; ring

    have hgap_out_formula : r2TriHeightGap A B C X_out =
        (projZ V + s_out * (projZ Q_out - projZ V)) - (projZ A + t_out * (projZ C - projZ A)) := by
      unfold r2TriHeightGap
      rw [hXout_xy]
      obtain ⟨h1, h2, h3⟩ := hbary_uniq q_out (1 - t_out) 0 t_out (by ring) (by simpa using hqout_ac.symm)
      change projZ X_out - ((bary q_out).1 * projZ A + (bary q_out).2.1 * projZ B + (bary q_out).2.2 * projZ C) = _
      rw [← h1, ← h2, ← h3]
      dsimp only [X_out, projZ]
      simp; ring

    have heval_edgeOpt : ∀ (cU kU cO kO : ℕ) (s₀ t₀ : ℝ),
        let PU := polys₁.getD cU []
        let PO := polys₁.getD cO []
        let p1 := PU.getD kU 0
        let p2 := PU.getD ((kU + 1) % PU.length) 0
        let q1 := PO.getD kO 0
        let q2 := PO.getD ((kO + 1) % PO.length) 0
        let a1 := projXY p1
        let a2 := projXY p2
        let b1 := projXY q1
        let b2 := projXY q2
        let du := (a2.1 - a1.1, a2.2 - a1.2)
        let doVec := (b2.1 - b1.1, b2.2 - b1.2)
        det2D du doVec ≠ 0 →
        0 < s₀ → s₀ < 1 → 0 < t₀ → t₀ < 1 →
        (1 - s₀) • a1 + s₀ • a2 = (1 - t₀) • b1 + t₀ • b2 →
        ((projZ p1 + s₀ * (projZ p2 - projZ p1) < projZ q1 + t₀ * (projZ q2 - projZ q1) →
           edgePairCrossingOpt polys₁ cU kU cO kO = some {
             cU := cU, kU := kU, sU := s₀,
             cO := cO, kO := kO, sO := t₀,
             pt := (a1.1 + s₀ * du.1, a1.2 + s₀ * du.2),
             du := du, doVec := doVec,
             isPos := @decide (0 < doVec.1 * du.2 - doVec.2 * du.1) (Classical.propDecidable _)
           }) ∧
         (projZ q1 + t₀ * (projZ q2 - projZ q1) < projZ p1 + s₀ * (projZ p2 - projZ p1) →
           edgePairCrossingOpt polys₁ cU kU cO kO = none)) := by
      intro cU kU cO kO s₀ t₀ PU PO p1 p2 q1 q2 a1 a2 b1 b2 du doVec hdet_ne hs₀0 hs₀1 ht₀0 ht₀1 hxy_eq
      have hx1 := congrArg Prod.fst hxy_eq
      have hx2 := congrArg Prod.snd hxy_eq
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hx1 hx2
      have hrx : b1.1 - a1.1 = s₀ * du.1 - t₀ * doVec.1 := by dsimp [du, doVec]; linarith
      have hry : b1.2 - a1.2 = s₀ * du.2 - t₀ * doVec.2 := by dsimp [du, doVec]; linarith
      have hdet_raw : (a2.1 - a1.1) * (b2.2 - b1.2) - (a2.2 - a1.2) * (b2.1 - b1.1) ≠ 0 := hdet_ne
      have hs_calc : ((b1.1 - a1.1) * (b2.2 - b1.2) - (b1.2 - a1.2) * (b2.1 - b1.1)) /
          ((a2.1 - a1.1) * (b2.2 - b1.2) - (a2.2 - a1.2) * (b2.1 - b1.1)) = s₀ := by
        rw [div_eq_iff hdet_raw]
        change (b1.1 - a1.1) * doVec.2 - (b1.2 - a1.2) * doVec.1 = s₀ * (du.1 * doVec.2 - du.2 * doVec.1)
        rw [hrx, hry]; ring
      have ht_calc : ((b1.1 - a1.1) * (a2.2 - a1.2) - (b1.2 - a1.2) * (a2.1 - a1.1)) /
          ((a2.1 - a1.1) * (b2.2 - b1.2) - (a2.2 - a1.2) * (b2.1 - b1.1)) = t₀ := by
        rw [div_eq_iff hdet_raw]
        change (b1.1 - a1.1) * du.2 - (b1.2 - a1.2) * du.1 = t₀ * (du.1 * doVec.2 - du.2 * doVec.1)
        rw [hrx, hry]; ring
      have hd0 : @decide (((projXY ((polys₁.getD cU []).getD ((kU + 1) % (polys₁.getD cU []).length) 0)).1 -
          (projXY ((polys₁.getD cU []).getD kU 0)).1) *
          ((projXY ((polys₁.getD cO []).getD ((kO + 1) % (polys₁.getD cO []).length) 0)).2 -
          (projXY ((polys₁.getD cO []).getD kO 0)).2) -
          ((projXY ((polys₁.getD cU []).getD ((kU + 1) % (polys₁.getD cU []).length) 0)).2 -
          (projXY ((polys₁.getD cU []).getD kU 0)).2) *
          ((projXY ((polys₁.getD cO []).getD ((kO + 1) % (polys₁.getD cO []).length) 0)).1 -
          (projXY ((polys₁.getD cO []).getD kO 0)).1) = 0) (Classical.propDecidable _) = false :=
        @decide_eq_false _ (Classical.propDecidable _) hdet_raw
      unfold edgePairCrossingOpt
      dsimp only
      rw [if_neg (by rw [hd0]; decide), hs_calc, ht_calc]
      constructor
      · intro hzlt
        have hcond : @decide (0 < s₀ ∧ s₀ < 1 ∧ 0 < t₀ ∧ t₀ < 1 ∧
            projZ ((polys₁.getD cU []).getD kU 0) + s₀ * (projZ ((polys₁.getD cU []).getD ((kU + 1) % (polys₁.getD cU []).length) 0) - projZ ((polys₁.getD cU []).getD kU 0)) <
            projZ ((polys₁.getD cO []).getD kO 0) + t₀ * (projZ ((polys₁.getD cO []).getD ((kO + 1) % (polys₁.getD cO []).length) 0) - projZ ((polys₁.getD cO []).getD kO 0)))
            (Classical.propDecidable _) = true :=
          @decide_eq_true _ (Classical.propDecidable _) ⟨hs₀0, hs₀1, ht₀0, ht₀1, hzlt⟩
        rw [if_pos hcond]
      · intro hzgt
        rw [if_neg]
        intro hd
        have h5 := (@of_decide_eq_true _ (Classical.propDecidable _) hd).2.2.2.2
        dsimp only [p1, p2, q1, q2, PU, PO] at hzgt
        linarith

    let triUnder : Bool := @decide (0 < r2TriHeightGap A B C V) (Classical.propDecidable _)

    have hdet_in_ne : det2D (c - a) (v - p_in) ≠ 0 := by
      rw [hdet_din]
      exact neg_ne_zero.mpr (mul_ne_zero (div_ne_zero (ne_of_gt hv_bary_pos.2.1) (ne_of_gt hτ_in0)) hD)
    have hdet_out_ne : det2D (c - a) (p_out - v) ≠ 0 := by
      rw [hdet_dout]
      exact mul_ne_zero (div_ne_zero (ne_of_gt hv_bary_pos.2.1) (ne_of_gt hτ_out0)) hD

    have hm_mod1 : (m + 1) % P₁.length = m + 1 := Nat.mod_eq_of_lt (by omega)

    have hlocal_crs : ∃ cr_in cr_out : RawPolyCrossing,
        cr_in ∈ crs_b ∧ cr_out ∈ crs_b ∧
        cr_in.pt = q_in ∧ cr_out.pt = q_out ∧
        cr_out.isPos = !cr_in.isPos ∧
        (∀ cr₁ ∈ crs_b, cr₁.pt ∈ T2D → cr₁ = cr_in ∨ cr₁ = cr_out) ∧
        (if triUnder then
           (cr_in.cU, cr_in.kU, cr_in.sU) = (i.val, m, t_in) ∧
           (cr_in.cO, cr_in.kO, cr_in.sO) = (c_v, k_in, s_in) ∧
           (cr_out.cU, cr_out.kU, cr_out.sU) = (i.val, m, t_out) ∧
           (cr_out.cO, cr_out.kO, cr_out.sO) = (c_v, k_v, s_out)
         else
           (cr_in.cU, cr_in.kU, cr_in.sU) = (c_v, k_in, s_in) ∧
           (cr_in.cO, cr_in.kO, cr_in.sO) = (i.val, m, t_in) ∧
           (cr_out.cU, cr_out.kU, cr_out.sU) = (c_v, k_v, s_out) ∧
           (cr_out.cO, cr_out.kO, cr_out.sO) = (i.val, m, t_out)) := by
      by_cases hV_pos : 0 < r2TriHeightGap A B C V
      · have htu_eq : triUnder = true := decide_eq_true hV_pos
        have hin_pos : 0 < r2TriHeightGap A B C X_in := by nlinarith
        have hout_pos : 0 < r2TriHeightGap A B C X_out := by nlinarith
        have hz_in : projZ A + t_in * (projZ C - projZ A) < projZ Q_in + s_in * (projZ V - projZ Q_in) := by
          linarith [hgap_in_formula]
        have hz_out : projZ A + t_out * (projZ C - projZ A) < projZ V + s_out * (projZ Q_out - projZ V) := by
          linarith [hgap_out_formula]
        have hxy_in' : (1 - t_in) • projXY ((polys₁.getD i.val []).getD m 0) +
            t_in • projXY ((polys₁.getD i.val []).getD ((m + 1) % (polys₁.getD i.val []).length) 0) =
            (1 - s_in) • projXY ((polys₁.getD c_v []).getD k_in 0) +
            s_in • projXY ((polys₁.getD c_v []).getD ((k_in + 1) % (polys₁.getD c_v []).length) 0) := by
          rw [hP₁_getD, hm_mod1, hP₁_m, hP₁_m1]
          dsimp only [Pv, N₁] at hkin_succ
          rw [hkin_succ]
          exact hqin_ac.symm
        have hxy_out' : (1 - t_out) • projXY ((polys₁.getD i.val []).getD m 0) +
            t_out • projXY ((polys₁.getD i.val []).getD ((m + 1) % (polys₁.getD i.val []).length) 0) =
            (1 - s_out) • projXY ((polys₁.getD c_v []).getD k_v 0) +
            s_out • projXY ((polys₁.getD c_v []).getD ((k_v + 1) % (polys₁.getD c_v []).length) 0) := by
          rw [hP₁_getD, hm_mod1, hP₁_m, hP₁_m1]
          exact hqout_ac.symm
        have hdet_in1 : det2D
            ((projXY ((polys₁.getD i.val []).getD ((m + 1) % (polys₁.getD i.val []).length) 0)).1 -
             (projXY ((polys₁.getD i.val []).getD m 0)).1,
             (projXY ((polys₁.getD i.val []).getD ((m + 1) % (polys₁.getD i.val []).length) 0)).2 -
             (projXY ((polys₁.getD i.val []).getD m 0)).2)
            ((projXY ((polys₁.getD c_v []).getD ((k_in + 1) % (polys₁.getD c_v []).length) 0)).1 -
             (projXY ((polys₁.getD c_v []).getD k_in 0)).1,
             (projXY ((polys₁.getD c_v []).getD ((k_in + 1) % (polys₁.getD c_v []).length) 0)).2 -
             (projXY ((polys₁.getD c_v []).getD k_in 0)).2) ≠ 0 := by
          rw [hP₁_getD, hm_mod1, hP₁_m, hP₁_m1]
          dsimp only [Pv, N₁] at hkin_succ; rw [hkin_succ]
          exact hdet_in_ne
        have hdet_out1 : det2D
            ((projXY ((polys₁.getD i.val []).getD ((m + 1) % (polys₁.getD i.val []).length) 0)).1 -
             (projXY ((polys₁.getD i.val []).getD m 0)).1,
             (projXY ((polys₁.getD i.val []).getD ((m + 1) % (polys₁.getD i.val []).length) 0)).2 -
             (projXY ((polys₁.getD i.val []).getD m 0)).2)
            ((projXY ((polys₁.getD c_v []).getD ((k_v + 1) % (polys₁.getD c_v []).length) 0)).1 -
             (projXY ((polys₁.getD c_v []).getD k_v 0)).1,
             (projXY ((polys₁.getD c_v []).getD ((k_v + 1) % (polys₁.getD c_v []).length) 0)).2 -
             (projXY ((polys₁.getD c_v []).getD k_v 0)).2) ≠ 0 := by
          rw [hP₁_getD, hm_mod1, hP₁_m, hP₁_m1]
          exact hdet_out_ne
        have hopt_in := (heval_edgeOpt i.val m c_v k_in t_in s_in hdet_in1 htin0 htin1 hsin0 hsin1 hxy_in').1
          (by rw [hP₁_getD, hm_mod1, hP₁_m, hP₁_m1]; dsimp only [Pv, N₁] at hkin_succ; rw [hkin_succ]; exact hz_in)
        have hopt_out := (heval_edgeOpt i.val m c_v k_v t_out s_out hdet_out1 htout0 htout1 hsout0 hsout1 hxy_out').1
          (by rw [hP₁_getD, hm_mod1, hP₁_m, hP₁_m1]; exact hz_out)
        have hopt_in_rev := (heval_edgeOpt c_v k_in i.val m s_in t_in
          (by dsimp [det2D] at hdet_in1 ⊢; intro h; apply hdet_in1; linarith)
          hsin0 hsin1 htin0 htin1 hxy_in'.symm).2
          (by rw [hP₁_getD, hm_mod1, hP₁_m, hP₁_m1]; dsimp only [Pv, N₁] at hkin_succ; rw [hkin_succ]; exact hz_in)
        have hopt_out_rev := (heval_edgeOpt c_v k_v i.val m s_out t_out
          (by dsimp [det2D] at hdet_out1 ⊢; intro h; apply hdet_out1; linarith)
          hsout0 hsout1 htout0 htout1 hxy_out'.symm).2
          (by rw [hP₁_getD, hm_mod1, hP₁_m, hP₁_m1]; exact hz_out)
        cases h_some_in : edgePairCrossingOpt polys₁ i.val m c_v k_in with
        | none => rw [h_some_in] at hopt_in; cases hopt_in
        | some cr_in =>
          cases h_some_out : edgePairCrossingOpt polys₁ i.val m c_v k_v with
          | none => rw [h_some_out] at hopt_out; cases hopt_out
          | some cr_out =>
            rw [h_some_in] at hopt_in
            rw [h_some_out] at hopt_out
            injection hopt_in with hcr_in_def
            injection hopt_out with hcr_out_def
            have hmem_in : cr_in ∈ crs_b := hCat₁.2.2.1 i.val i.isLt m (by rw [hP₁_getD]; omega) c_v hc_v k_in hkin_lt cr_in h_some_in
            have hmem_out : cr_out ∈ crs_b := hCat₁.2.2.1 i.val i.isLt m (by rw [hP₁_getD]; omega) c_v hc_v k_v hk_v cr_out h_some_out
            refine ⟨cr_in, cr_out, hmem_in, hmem_out, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hcr_in_def]; dsimp only
              rw [hP₁_getD, hm_mod1, hP₁_m, hP₁_m1, hqin_ac]
              ext <;> simp [a, c] <;> ring
            · rw [hcr_out_def]; dsimp only
              rw [hP₁_getD, hm_mod1, hP₁_m, hP₁_m1, hqout_ac]
              ext <;> simp [a, c] <;> ring
            · rw [hcr_in_def, hcr_out_def]; dsimp only
              rw [hP₁_getD, hm_mod1, hP₁_m, hP₁_m1]
              dsimp only [Pv, N₁] at hkin_succ; rw [hkin_succ]
              have hd1 : (v.1 - p_in.1) * (c.2 - a.2) - (v.2 - p_in.2) * (c.1 - a.1) =
                  ((bary v).2.1 / τ_in) * D := by
                have := hdet_din; dsimp [det2D] at this; linarith
              have hd2 : (p_out.1 - v.1) * (c.2 - a.2) - (p_out.2 - v.2) * (c.1 - a.1) =
                  -(((bary v).2.1 / τ_out) * D) := by
                have := hdet_dout; dsimp [det2D] at this; linarith
              change @decide (0 < (p_out.1 - v.1) * (c.2 - a.2) - (p_out.2 - v.2) * (c.1 - a.1)) _ =
                !@decide (0 < (v.1 - p_in.1) * (c.2 - a.2) - (v.2 - p_in.2) * (c.1 - a.1)) _
              rw [hd1, hd2]
              have hk_pos : 0 < (bary v).2.1 / τ_in := div_pos hv_bary_pos.2.1 hτ_in0
              have hk_pos2 : 0 < (bary v).2.1 / τ_out := div_pos hv_bary_pos.2.1 hτ_out0
              rcases lt_or_gt_of_ne hD with hD_neg | hD_pos
              · have hp1 : ¬ 0 < ((bary v).2.1 / τ_in) * D := not_lt.mpr (le_of_lt (mul_neg_of_pos_of_neg hk_pos hD_neg))
                have hp2 : 0 < -(((bary v).2.1 / τ_out) * D) := neg_pos.mpr (mul_neg_of_pos_of_neg hk_pos2 hD_neg)
                rw [decide_eq_false hp1, decide_eq_true hp2]; rfl
              · have hp1 : 0 < ((bary v).2.1 / τ_in) * D := mul_pos hk_pos hD_pos
                have hp2 : ¬ 0 < -(((bary v).2.1 / τ_out) * D) := not_lt.mpr (neg_nonpos.mpr (le_of_lt (mul_pos hk_pos2 hD_pos)))
                rw [decide_eq_true hp1, decide_eq_false hp2]; rfl
            · intro cr₁ hmem₁ hpt_T
              obtain ⟨hcU, hkU, hcO, hkO, hsU0, hsU1, hsO0, hsO1, hdet1, hopt1⟩ := hCat₁.2.1 cr₁ hmem₁
              obtain ⟨_, _, _, _, hdu1, hdo1, _, hptU, hptO⟩ := hedgeOpt_some polys₁ cr₁.cU cr₁.kU cr₁.cO cr₁.kO cr₁ hopt1
              have hne_UO : (cr₁.cU, cr₁.kU) ≠ (cr₁.cO, cr₁.kO) := by
                intro heq; injection heq with h1 h2
                rw [h1, h2, ← hdo1] at hdu1; apply hdet1; rw [hdu1]; ring
              by_cases hUm : (cr₁.cU, cr₁.kU) = (i.val, m)
              · injection hUm with hcU_eq hkU_eq
                rcases hnon_tri_in_T2D cr₁.cO cr₁.kO cr₁.sO hcO hkO (by intro h; exact hne_UO (Eq.trans (Prod.ext hcU_eq hkU_eq) (Eq.symm h))) ⟨hsO0, hsO1⟩
                    (hptO ▸ hpt_T) with hO_in | hO_out
                · injection hO_in with h1 h2
                  rw [hcU_eq, hkU_eq, h1, h2, h_some_in] at hopt1; injection hopt1 with h; exact Or.inl h.symm
                · injection hO_out with h1 h2
                  rw [hcU_eq, hkU_eq, h1, h2, h_some_out] at hopt1; injection hopt1 with h; exact Or.inr h.symm
              · by_cases hOm : (cr₁.cO, cr₁.kO) = (i.val, m)
                · injection hOm with hcO_eq hkO_eq
                  rcases hnon_tri_in_T2D cr₁.cU cr₁.kU cr₁.sU hcU hkU hUm ⟨hsU0, hsU1⟩
                      (hptU ▸ hpt_T) with hU_in | hU_out
                  · injection hU_in with h1 h2
                    rw [h1, h2, hcO_eq, hkO_eq, hopt_in_rev] at hopt1; cases hopt1
                  · injection hU_out with h1 h2
                    rw [h1, h2, hcO_eq, hkO_eq, hopt_out_rev] at hopt1; cases hopt1
                · exfalso
                  rcases hnon_tri_in_T2D cr₁.cU cr₁.kU cr₁.sU hcU hkU hUm ⟨hsU0, hsU1⟩ (hptU ▸ hpt_T) with hU_in | hU_out <;>
                  rcases hnon_tri_in_T2D cr₁.cO cr₁.kO cr₁.sO hcO hkO hOm ⟨hsO0, hsO1⟩ (hptO ▸ hpt_T) with hO_in | hO_out
                  · exact hne_UO (hU_in.trans hO_in.symm)
                  · injection hU_in with h1 h2
                    injection hO_out with h3 h4
                    rw [h1, h2] at hdu1 hptU
                    rw [h3, h4] at hdo1 hptO
                    dsimp only [Pv, N₁] at hkin_succ
                    rw [hkin_succ] at hdu1 hptU
                    exact hdet1 (hcorner_no_cross cr₁.sU cr₁.sO cr₁.du cr₁.doVec hsU0 hsU1
                      (hptU.symm.trans hptO) (Or.inl ⟨hdu1, hdo1⟩))
                  · injection hU_out with h1 h2
                    injection hO_in with h3 h4
                    rw [h1, h2] at hdu1 hptU
                    rw [h3, h4] at hdo1 hptO
                    dsimp only [Pv, N₁] at hkin_succ
                    rw [hkin_succ] at hdo1 hptO
                    exact hdet1 (hcorner_no_cross cr₁.sO cr₁.sU cr₁.du cr₁.doVec hsO0 hsO1
                      (hptO.symm.trans hptU) (Or.inr ⟨hdu1, hdo1⟩))
                  · exact hne_UO (hU_out.trans hO_out.symm)
            · rw [if_pos htu_eq, hcr_in_def, hcr_out_def]
              exact ⟨rfl, rfl, rfl, rfl⟩
      · have htu_eq : triUnder = false := decide_eq_false hV_pos
        have hV_neg : r2TriHeightGap A B C V < 0 := lt_of_le_of_ne (not_lt.mp hV_pos) hgap_V_ne
        have hin_neg : r2TriHeightGap A B C X_in < 0 := by nlinarith
        have hout_neg : r2TriHeightGap A B C X_out < 0 := by nlinarith
        have hz_in : projZ Q_in + s_in * (projZ V - projZ Q_in) < projZ A + t_in * (projZ C - projZ A) := by
          linarith [hgap_in_formula]
        have hz_out : projZ V + s_out * (projZ Q_out - projZ V) < projZ A + t_out * (projZ C - projZ A) := by
          linarith [hgap_out_formula]
        have hxy_in' : (1 - s_in) • projXY ((polys₁.getD c_v []).getD k_in 0) +
            s_in • projXY ((polys₁.getD c_v []).getD ((k_in + 1) % (polys₁.getD c_v []).length) 0) =
            (1 - t_in) • projXY ((polys₁.getD i.val []).getD m 0) +
            t_in • projXY ((polys₁.getD i.val []).getD ((m + 1) % (polys₁.getD i.val []).length) 0) := by
          rw [hP₁_getD, hm_mod1, hP₁_m, hP₁_m1]
          dsimp only [Pv, N₁] at hkin_succ; rw [hkin_succ]
          exact hqin_ac
        have hxy_out' : (1 - s_out) • projXY ((polys₁.getD c_v []).getD k_v 0) +
            s_out • projXY ((polys₁.getD c_v []).getD ((k_v + 1) % (polys₁.getD c_v []).length) 0) =
            (1 - t_out) • projXY ((polys₁.getD i.val []).getD m 0) +
            t_out • projXY ((polys₁.getD i.val []).getD ((m + 1) % (polys₁.getD i.val []).length) 0) := by
          rw [hP₁_getD, hm_mod1, hP₁_m, hP₁_m1]
          exact hqout_ac
        have hdet_in1 : det2D
            ((projXY ((polys₁.getD c_v []).getD ((k_in + 1) % (polys₁.getD c_v []).length) 0)).1 -
             (projXY ((polys₁.getD c_v []).getD k_in 0)).1,
             (projXY ((polys₁.getD c_v []).getD ((k_in + 1) % (polys₁.getD c_v []).length) 0)).2 -
             (projXY ((polys₁.getD c_v []).getD k_in 0)).2)
            ((projXY ((polys₁.getD i.val []).getD ((m + 1) % (polys₁.getD i.val []).length) 0)).1 -
             (projXY ((polys₁.getD i.val []).getD m 0)).1,
             (projXY ((polys₁.getD i.val []).getD ((m + 1) % (polys₁.getD i.val []).length) 0)).2 -
             (projXY ((polys₁.getD i.val []).getD m 0)).2) ≠ 0 := by
          rw [hP₁_getD, hm_mod1, hP₁_m, hP₁_m1]
          dsimp only [Pv, N₁] at hkin_succ; rw [hkin_succ]
          dsimp [det2D] at hdet_in_ne ⊢; intro h; apply hdet_in_ne; linarith
        have hdet_out1 : det2D
            ((projXY ((polys₁.getD c_v []).getD ((k_v + 1) % (polys₁.getD c_v []).length) 0)).1 -
             (projXY ((polys₁.getD c_v []).getD k_v 0)).1,
             (projXY ((polys₁.getD c_v []).getD ((k_v + 1) % (polys₁.getD c_v []).length) 0)).2 -
             (projXY ((polys₁.getD c_v []).getD k_v 0)).2)
            ((projXY ((polys₁.getD i.val []).getD ((m + 1) % (polys₁.getD i.val []).length) 0)).1 -
             (projXY ((polys₁.getD i.val []).getD m 0)).1,
             (projXY ((polys₁.getD i.val []).getD ((m + 1) % (polys₁.getD i.val []).length) 0)).2 -
             (projXY ((polys₁.getD i.val []).getD m 0)).2) ≠ 0 := by
          rw [hP₁_getD, hm_mod1, hP₁_m, hP₁_m1]
          dsimp [det2D] at hdet_out_ne ⊢; intro h; apply hdet_out_ne; linarith
        have hopt_in := (heval_edgeOpt c_v k_in i.val m s_in t_in hdet_in1 hsin0 hsin1 htin0 htin1 hxy_in').1
          (by rw [hP₁_getD, hm_mod1, hP₁_m, hP₁_m1]; dsimp only [Pv, N₁] at hkin_succ; rw [hkin_succ]; exact hz_in)
        have hopt_out := (heval_edgeOpt c_v k_v i.val m s_out t_out hdet_out1 hsout0 hsout1 htout0 htout1 hxy_out').1
          (by rw [hP₁_getD, hm_mod1, hP₁_m, hP₁_m1]; exact hz_out)
        have hopt_in_rev := (heval_edgeOpt i.val m c_v k_in t_in s_in
          (by dsimp [det2D] at hdet_in1 ⊢; intro h; apply hdet_in1; linarith)
          htin0 htin1 hsin0 hsin1 hxy_in'.symm).2
          (by rw [hP₁_getD, hm_mod1, hP₁_m, hP₁_m1]; dsimp only [Pv, N₁] at hkin_succ; rw [hkin_succ]; exact hz_in)
        have hopt_out_rev := (heval_edgeOpt i.val m c_v k_v t_out s_out
          (by dsimp [det2D] at hdet_out1 ⊢; intro h; apply hdet_out1; linarith)
          htout0 htout1 hsout0 hsout1 hxy_out'.symm).2
          (by rw [hP₁_getD, hm_mod1, hP₁_m, hP₁_m1]; exact hz_out)
        cases h_some_in : edgePairCrossingOpt polys₁ c_v k_in i.val m with
        | none => rw [h_some_in] at hopt_in; cases hopt_in
        | some cr_in =>
          cases h_some_out : edgePairCrossingOpt polys₁ c_v k_v i.val m with
          | none => rw [h_some_out] at hopt_out; cases hopt_out
          | some cr_out =>
            rw [h_some_in] at hopt_in
            rw [h_some_out] at hopt_out
            injection hopt_in with hcr_in_def
            injection hopt_out with hcr_out_def
            have hmem_in : cr_in ∈ crs_b := hCat₁.2.2.1 c_v hc_v k_in hkin_lt i.val i.isLt m (by rw [hP₁_getD]; omega) cr_in h_some_in
            have hmem_out : cr_out ∈ crs_b := hCat₁.2.2.1 c_v hc_v k_v hk_v i.val i.isLt m (by rw [hP₁_getD]; omega) cr_out h_some_out
            refine ⟨cr_in, cr_out, hmem_in, hmem_out, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hcr_in_def]; dsimp only
              dsimp only [Pv, N₁] at hkin_succ; rw [hkin_succ]
              ext <;> {
                simp only [q_in, p_in, v, Q_in, V, Pv, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
                ring
              }
            · rw [hcr_out_def]; dsimp only
              ext <;> {
                simp only [q_out, v, p_out, V, Q_out, Pv, N₁, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
                ring
              }
            · rw [hcr_in_def, hcr_out_def]; dsimp only
              rw [hP₁_getD, hm_mod1, hP₁_m, hP₁_m1]
              dsimp only [Pv, N₁] at hkin_succ; rw [hkin_succ]
              have hd1 : (c.1 - a.1) * (v.2 - p_in.2) - (c.2 - a.2) * (v.1 - p_in.1) =
                  -(((bary v).2.1 / τ_in) * D) := hdet_din
              have hd2 : (c.1 - a.1) * (p_out.2 - v.2) - (c.2 - a.2) * (p_out.1 - v.1) =
                  ((bary v).2.1 / τ_out) * D := hdet_dout
              change @decide (0 < (c.1 - a.1) * (p_out.2 - v.2) - (c.2 - a.2) * (p_out.1 - v.1)) _ =
                !@decide (0 < (c.1 - a.1) * (v.2 - p_in.2) - (c.2 - a.2) * (v.1 - p_in.1)) _
              rw [hd1, hd2]
              have hk_pos : 0 < (bary v).2.1 / τ_in := div_pos hv_bary_pos.2.1 hτ_in0
              have hk_pos2 : 0 < (bary v).2.1 / τ_out := div_pos hv_bary_pos.2.1 hτ_out0
              rcases lt_or_gt_of_ne hD with hD_neg | hD_pos
              · have hp1 : 0 < -(((bary v).2.1 / τ_in) * D) := neg_pos.mpr (mul_neg_of_pos_of_neg hk_pos hD_neg)
                have hp2 : ¬ 0 < ((bary v).2.1 / τ_out) * D := not_lt.mpr (le_of_lt (mul_neg_of_pos_of_neg hk_pos2 hD_neg))
                rw [decide_eq_true hp1, decide_eq_false hp2]; rfl
              · have hp1 : ¬ 0 < -(((bary v).2.1 / τ_in) * D) := not_lt.mpr (neg_nonpos.mpr (le_of_lt (mul_pos hk_pos hD_pos)))
                have hp2 : 0 < ((bary v).2.1 / τ_out) * D := mul_pos hk_pos2 hD_pos
                rw [decide_eq_false hp1, decide_eq_true hp2]; rfl
            · intro cr₁ hmem₁ hpt_T
              obtain ⟨hcU, hkU, hcO, hkO, hsU0, hsU1, hsO0, hsO1, hdet1, hopt1⟩ := hCat₁.2.1 cr₁ hmem₁
              obtain ⟨_, _, _, _, hdu1, hdo1, _, hptU, hptO⟩ := hedgeOpt_some polys₁ cr₁.cU cr₁.kU cr₁.cO cr₁.kO cr₁ hopt1
              have hne_UO : (cr₁.cU, cr₁.kU) ≠ (cr₁.cO, cr₁.kO) := by
                intro heq; injection heq with h1 h2
                rw [h1, h2, ← hdo1] at hdu1; apply hdet1; rw [hdu1]; ring
              by_cases hOm : (cr₁.cO, cr₁.kO) = (i.val, m)
              · injection hOm with hcO_eq hkO_eq
                rcases hnon_tri_in_T2D cr₁.cU cr₁.kU cr₁.sU hcU hkU (by intro h; exact hne_UO (Eq.trans h (Eq.symm (Prod.ext hcO_eq hkO_eq)))) ⟨hsU0, hsU1⟩
                    (hptU ▸ hpt_T) with hU_in | hU_out
                · injection hU_in with h1 h2
                  rw [h1, h2, hcO_eq, hkO_eq, h_some_in] at hopt1; injection hopt1 with h; exact Or.inl h.symm
                · injection hU_out with h1 h2
                  rw [h1, h2, hcO_eq, hkO_eq, h_some_out] at hopt1; injection hopt1 with h; exact Or.inr h.symm
              · by_cases hUm : (cr₁.cU, cr₁.kU) = (i.val, m)
                · injection hUm with hcU_eq hkU_eq
                  rcases hnon_tri_in_T2D cr₁.cO cr₁.kO cr₁.sO hcO hkO hOm ⟨hsO0, hsO1⟩
                      (hptO ▸ hpt_T) with hO_in | hO_out
                  · injection hO_in with h1 h2
                    rw [hcU_eq, hkU_eq, h1, h2, hopt_in_rev] at hopt1; cases hopt1
                  · injection hO_out with h1 h2
                    rw [hcU_eq, hkU_eq, h1, h2, hopt_out_rev] at hopt1; cases hopt1
                · exfalso
                  rcases hnon_tri_in_T2D cr₁.cU cr₁.kU cr₁.sU hcU hkU hUm ⟨hsU0, hsU1⟩ (hptU ▸ hpt_T) with hU_in | hU_out <;>
                  rcases hnon_tri_in_T2D cr₁.cO cr₁.kO cr₁.sO hcO hkO hOm ⟨hsO0, hsO1⟩ (hptO ▸ hpt_T) with hO_in | hO_out
                  · exact hne_UO (hU_in.trans hO_in.symm)
                  · injection hU_in with h1 h2
                    injection hO_out with h3 h4
                    rw [h1, h2] at hdu1 hptU
                    rw [h3, h4] at hdo1 hptO
                    dsimp only [Pv, N₁] at hkin_succ; rw [hkin_succ] at hdu1 hptU
                    exact hdet1 (hcorner_no_cross cr₁.sU cr₁.sO cr₁.du cr₁.doVec hsU0 hsU1
                      (hptU.symm.trans hptO) (Or.inl ⟨hdu1, hdo1⟩))
                  · injection hU_out with h1 h2
                    injection hO_in with h3 h4
                    rw [h1, h2] at hdu1 hptU
                    rw [h3, h4] at hdo1 hptO
                    dsimp only [Pv, N₁] at hkin_succ; rw [hkin_succ] at hdo1 hptO
                    exact hdet1 (hcorner_no_cross cr₁.sO cr₁.sU cr₁.du cr₁.doVec hsO0 hsO1
                      (hptO.symm.trans hptU) (Or.inr ⟨hdu1, hdo1⟩))
                  · exact hne_UO (hU_out.trans hO_out.symm)
            · rw [if_neg (by simp [htu_eq]), hcr_in_def, hcr_out_def]
              exact ⟨rfl, rfl, rfl, rfl⟩

    obtain ⟨cr_in₀, cr_out₀, hmem_in₀, hmem_out₀, hpt_in₀, hpt_out₀,
      hsign_opp₀, honly_two, hcoords₀⟩ := hlocal_crs

    obtain ⟨i_in, hi_in_lt, hget_in⟩ := List.mem_iff_getElem.mp hmem_in₀
    obtain ⟨i_out, hi_out_lt, hget_out⟩ := List.mem_iff_getElem.mp hmem_out₀

    have hcr_in_ne_out : cr_in₀ ≠ cr_out₀ := by
      intro heq
      apply hkin_ne_kv
      cases htu : triUnder
      · rw [if_neg (by simp [htu])] at hcoords₀
        have h1 := congrArg (fun p : ℕ × ℕ × ℝ => p.2.1) hcoords₀.1
        have h2 := congrArg (fun p : ℕ × ℕ × ℝ => p.2.1) hcoords₀.2.2.1
        dsimp only at h1 h2
        rw [← h1, ← h2, heq]
      · rw [if_pos htu] at hcoords₀
        have h1 := congrArg (fun p : ℕ × ℕ × ℝ => p.2.1) hcoords₀.2.1
        have h2 := congrArg (fun p : ℕ × ℕ × ℝ => p.2.1) hcoords₀.2.2.2
        dsimp only at h1 h2
        rw [← h1, ← h2, heq]

    have hqin_ne_qout : q_in ≠ q_out := by
      intro hpt_eq
      apply hcr_in_ne_out
      have hidx_eq := hCat₁.2.2.2.1 ⟨i_in, hi_in_lt⟩ ⟨i_out, hi_out_lt⟩
        (by dsimp only; rw [hget_in, hget_out, hpt_in₀, hpt_out₀, hpt_eq])
      have hv_eq : i_in = i_out := Fin.mk.inj hidx_eq
      rw [← hget_in, ← hget_out]; subst hv_eq; rfl

    have ht_ne : t_in ≠ t_out := by
      intro ht_eq
      apply hqin_ne_qout
      rw [hqin_ac, hqout_ac, ht_eq]

    let inIsPos := cr_in₀.isPos
    let idx_pos₀ : Fin crs_b.length := if inIsPos then ⟨i_in, hi_in_lt⟩ else ⟨i_out, hi_out_lt⟩
    let idx_neg₀ : Fin crs_b.length := if inIsPos then ⟨i_out, hi_out_lt⟩ else ⟨i_in, hi_in_lt⟩

    have hpos₀_sign : (crs_b[idx_pos₀.val]'idx_pos₀.isLt).isPos = true := by
      by_cases hb : inIsPos = true
      · have hidx : idx_pos₀ = ⟨i_in, hi_in_lt⟩ := if_pos hb
        rw [hidx]; dsimp only; rw [hget_in]; exact hb
      · have hb' : cr_in₀.isPos = false := Bool.eq_false_iff.mpr hb
        have hidx : idx_pos₀ = ⟨i_out, hi_out_lt⟩ := if_neg hb
        rw [hidx]; dsimp only; rw [hget_out, hsign_opp₀, hb']; rfl
    have hneg₀_sign : (crs_b[idx_neg₀.val]'idx_neg₀.isLt).isPos = false := by
      by_cases hb : inIsPos = true
      · have hidx : idx_neg₀ = ⟨i_out, hi_out_lt⟩ := if_pos hb
        rw [hidx]; dsimp only; rw [hget_out, hsign_opp₀, show cr_in₀.isPos = true from hb]; rfl
      · have hb' : cr_in₀.isPos = false := Bool.eq_false_iff.mpr hb
        have hidx : idx_neg₀ = ⟨i_in, hi_in_lt⟩ := if_neg hb
        rw [hidx]; dsimp only; rw [hget_in, hb']
    have hpos₀_T2D : (crs_b[idx_pos₀.val]'idx_pos₀.isLt).pt ∈ T2D := by
      have hqin_T : q_in ∈ T2D := (hsin_slab s_in ⟨le_of_lt hsin0, le_of_lt hsin1⟩).mpr le_rfl
      have hqout_T : q_out ∈ T2D := (hsout_slab s_out ⟨le_of_lt hsout0, le_of_lt hsout1⟩).mpr le_rfl
      by_cases hb : inIsPos = true
      · have hidx : idx_pos₀ = ⟨i_in, hi_in_lt⟩ := if_pos hb
        rw [hidx]; dsimp only; rw [hget_in, hpt_in₀]; exact hqin_T
      · have hidx : idx_pos₀ = ⟨i_out, hi_out_lt⟩ := if_neg hb
        rw [hidx]; dsimp only; rw [hget_out, hpt_out₀]; exact hqout_T
    have hneg₀_T2D : (crs_b[idx_neg₀.val]'idx_neg₀.isLt).pt ∈ T2D := by
      have hqin_T : q_in ∈ T2D := (hsin_slab s_in ⟨le_of_lt hsin0, le_of_lt hsin1⟩).mpr le_rfl
      have hqout_T : q_out ∈ T2D := (hsout_slab s_out ⟨le_of_lt hsout0, le_of_lt hsout1⟩).mpr le_rfl
      by_cases hb : inIsPos = true
      · have hidx : idx_neg₀ = ⟨i_out, hi_out_lt⟩ := if_pos hb
        rw [hidx]; dsimp only; rw [hget_out, hpt_out₀]; exact hqout_T
      · have hidx : idx_neg₀ = ⟨i_in, hi_in_lt⟩ := if_neg hb
        rw [hidx]; dsimp only; rw [hget_in, hpt_in₀]; exact hqin_T

    have hext_ex : ∀ r : Fin n, ∃ idx₁ : Fin crs_b.length,
        (crs_b[idx₁.val]'idx₁.isLt).pt ∉ T2D ∧
        crs_s[r.val]'r.isLt =
          { (crs_b[idx₁.val]'idx₁.isLt) with
            kU := shiftTriEdge i.val m (crs_b[idx₁.val]'idx₁.isLt).cU (crs_b[idx₁.val]'idx₁.isLt).kU,
            kO := shiftTriEdge i.val m (crs_b[idx₁.val]'idx₁.isLt).cO (crs_b[idx₁.val]'idx₁.isLt).kO } := by
      intro r
      have hmem_s : crs_s[r.val]'r.isLt ∈ crs_s := List.getElem_mem r.isLt
      obtain ⟨cr₁, hmem₁, hout₁, heq₁⟩ := hExt₂₁ _ hmem_s (hcrs₂_outside _ hmem_s)
      obtain ⟨j, hj, hget_j⟩ := List.mem_iff_getElem.mp hmem₁
      exact ⟨⟨j, hj⟩, by rw [hget_j]; exact hout₁, by rw [hget_j]; exact heq₁⟩

    let extIdx : Fin n → Fin crs_b.length := fun r => Classical.choose (hext_ex r)
    have hextIdx_spec : ∀ r : Fin n,
        (crs_b[(extIdx r).val]'(extIdx r).isLt).pt ∉ T2D ∧
        (crs_s[r.val]'r.isLt =
          { (crs_b[(extIdx r).val]'(extIdx r).isLt) with
            kU := shiftTriEdge i.val m (crs_b[(extIdx r).val]'(extIdx r).isLt).cU (crs_b[(extIdx r).val]'(extIdx r).isLt).kU,
            kO := shiftTriEdge i.val m (crs_b[(extIdx r).val]'(extIdx r).isLt).cO (crs_b[(extIdx r).val]'(extIdx r).isLt).kO }) :=
      fun r => Classical.choose_spec (hext_ex r)

    let f_bij : Fin (n + 2) → Fin crs_b.length := fun x =>
      if hx : x.val < n then extIdx ⟨x.val, hx⟩
      else if x.val = n then idx_pos₀
      else idx_neg₀

    have hf_bij : Function.Bijective f_bij := by
      refine ⟨?_, ?_⟩
      · intro x y hxy
        by_cases hx : x.val < n
        · by_cases hy : y.val < n
          · simp only [f_bij, dif_pos hx, dif_pos hy] at hxy
            have h1 := (hextIdx_spec ⟨x.val, hx⟩).2
            have h2 := (hextIdx_spec ⟨y.val, hy⟩).2
            have hcrs_eq : crs_s[x.val]'hx = crs_s[y.val]'hy := by
              rw [h1, h2, hxy]
            have hidx_eq : x.val = y.val :=
              (List.Nodup.getElem_inj_iff hCat₂.1).mp hcrs_eq
            exact Fin.ext hidx_eq
          · exfalso
            have hout_x := (hextIdx_spec ⟨x.val, hx⟩).1
            have hin_y : (crs_b[(f_bij y).val]'(f_bij y).isLt).pt ∈ T2D := by
              have hfy : f_bij y = if y.val = n then idx_pos₀ else idx_neg₀ := dif_neg hy
              rw [hfy]
              by_cases hyn : y.val = n
              · rw [if_pos hyn]; exact hpos₀_T2D
              · rw [if_neg hyn]; exact hneg₀_T2D
            rw [← hxy] at hin_y
            simp only [f_bij, dif_pos hx] at hin_y
            exact hout_x hin_y
        · by_cases hy : y.val < n
          · exfalso
            have hout_y := (hextIdx_spec ⟨y.val, hy⟩).1
            have hin_x : (crs_b[(f_bij x).val]'(f_bij x).isLt).pt ∈ T2D := by
              have hfx : f_bij x = if x.val = n then idx_pos₀ else idx_neg₀ := dif_neg hx
              rw [hfx]
              by_cases hxn : x.val = n
              · rw [if_pos hxn]; exact hpos₀_T2D
              · rw [if_neg hxn]; exact hneg₀_T2D
            rw [hxy] at hin_x
            simp only [f_bij, dif_pos hy] at hin_x
            exact hout_y hin_x
          · dsimp only [f_bij] at hxy
            rw [dif_neg hx, dif_neg hy] at hxy
            by_cases hxn : x.val = n <;> by_cases hyn : y.val = n
            · exact Fin.ext (hxn.trans hyn.symm)
            · exfalso
              rw [if_pos hxn, if_neg hyn] at hxy
              have hs1 := hpos₀_sign; rw [hxy] at hs1; rw [hneg₀_sign] at hs1; cases hs1
            · exfalso
              rw [if_neg hxn, if_pos hyn] at hxy
              have hs1 := hneg₀_sign; rw [hxy] at hs1; rw [hpos₀_sign] at hs1; cases hs1
            · have hx1 : x.val = n + 1 := by omega
              have hy1 : y.val = n + 1 := by omega
              exact Fin.ext (hx1.trans hy1.symm)
      · intro j
        have hmem_j : crs_b[j.val]'j.isLt ∈ crs_b := List.getElem_mem j.isLt
        by_cases hpt_T : (crs_b[j.val]'j.isLt).pt ∈ T2D
        · rcases honly_two _ hmem_j hpt_T with h_in | h_out
          · rw [← hget_in] at h_in
            have hj_eq : j = ⟨i_in, hi_in_lt⟩ := Fin.ext ((List.Nodup.getElem_inj_iff hCat₁.1).mp h_in)
            by_cases hb : inIsPos = true
            · refine ⟨⟨n, by omega⟩, ?_⟩
              dsimp only [f_bij, idx_pos₀]; rw [dif_neg (by omega), if_pos rfl, if_pos hb]; exact hj_eq.symm
            · refine ⟨⟨n + 1, by omega⟩, ?_⟩
              dsimp only [f_bij, idx_neg₀]; rw [dif_neg (by omega), if_neg (by omega), if_neg hb]; exact hj_eq.symm
          · rw [← hget_out] at h_out
            have hj_eq : j = ⟨i_out, hi_out_lt⟩ := Fin.ext ((List.Nodup.getElem_inj_iff hCat₁.1).mp h_out)
            by_cases hb : inIsPos = true
            · refine ⟨⟨n + 1, by omega⟩, ?_⟩
              dsimp only [f_bij, idx_neg₀]; rw [dif_neg (by omega), if_neg (by omega), if_pos hb]; exact hj_eq.symm
            · refine ⟨⟨n, by omega⟩, ?_⟩
              dsimp only [f_bij, idx_pos₀]; rw [dif_neg (by omega), if_pos rfl, if_neg hb]; exact hj_eq.symm
        · obtain ⟨_, _, hmem_s, _⟩ := hExt₁₂ _ hmem_j hpt_T
          obtain ⟨r₀, hr₀, hget_r₀⟩ := List.mem_iff_getElem.mp hmem_s
          let r : Fin n := ⟨r₀, hr₀⟩
          have hpt_eq : (crs_b[(extIdx r).val]'(extIdx r).isLt).pt = (crs_b[j.val]'j.isLt).pt := by
            have h1 := congrArg RawPolyCrossing.pt (hextIdx_spec r).2
            have h2 := congrArg RawPolyCrossing.pt hget_r₀
            dsimp only at h1 h2
            exact h1.symm.trans h2
          have hj_eq : extIdx r = j := hCat₁.2.2.2.1 (extIdx r) j hpt_eq
          refine ⟨⟨r.val, by omega⟩, ?_⟩
          dsimp only [f_bij]; rw [dif_pos r.isLt]; exact hj_eq

    let e_bij : Fin (n + 2) ≃ Fin crs_b.length := Equiv.ofBijective f_bij hf_bij
    have h_cr : crs_b.length = n + 2 := by
      have hc := Fintype.card_congr e_bij.symm
      simpa only [Fintype.card_fin] using hc
    let σ_cr : Equiv.Perm (Fin crs_b.length) := (finCongr h_cr).trans e_bij

    refine ⟨hN₁_ge3, hm_N₁, s_in, t_in, s_out, t_out, triUnder, inIsPos, h_cr, σ_cr,
      hsin0, hsin1, htin0, htin1, hsout0, hsout1, htout0, htout1, ht_ne, ?_, ?_⟩
    · intro r
      have hσ_r : σ_cr ⟨r.val, by omega⟩ = extIdx r := by
        change f_bij ⟨r.val, by omega⟩ = extIdx r
        dsimp only [f_bij]; rw [dif_pos r.isLt]
      dsimp only
      rw [hσ_r]
      let cr_b := crs_b[(extIdx r).val]'(extIdx r).isLt
      have hmem_b : cr_b ∈ crs_b := List.getElem_mem (extIdx r).isLt
      obtain ⟨hout_b, hsh_eq⟩ := hextIdx_spec r
      obtain ⟨hneU, hneO, _, hcc_eq⟩ := hExt₁₂ cr_b hmem_b hout_b
      obtain ⟨_, _, _, _, hsU0, hsU1, hsO0, hsO1, _, hopt_b⟩ := hCat₁.2.1 cr_b hmem_b
      obtain ⟨_, _, _, _, _, _, _, hptU, hptO⟩ :=
        hedgeOpt_some polys₁ cr_b.cU cr_b.kU cr_b.cO cr_b.kO cr_b hopt_b
      refine ⟨hneU, hneO, hsh_eq, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hsh_eq]; exact hcc_eq.symm
      · rintro ⟨hcU, hkU⟩
        by_contra hge
        apply hout_b
        rw [hptU, hcU, hkU]
        dsimp only [Pv, N₁] at hkin_succ; rw [hkin_succ]
        exact (hsin_slab cr_b.sU ⟨le_of_lt hsU0, le_of_lt hsU1⟩).mpr (not_lt.mp hge)
      · rintro ⟨hcO, hkO⟩
        by_contra hge
        apply hout_b
        rw [hptO, hcO, hkO]
        dsimp only [Pv, N₁] at hkin_succ; rw [hkin_succ]
        exact (hsin_slab cr_b.sO ⟨le_of_lt hsO0, le_of_lt hsO1⟩).mpr (not_lt.mp hge)
      · rintro ⟨hcU, hkU⟩
        by_contra hle
        apply hout_b
        rw [hptU, hcU, hkU]
        exact (hsout_slab cr_b.sU ⟨le_of_lt hsU0, le_of_lt hsU1⟩).mpr (not_lt.mp hle)
      · rintro ⟨hcO, hkO⟩
        by_contra hle
        apply hout_b
        rw [hptO, hcO, hkO]
        exact (hsout_slab cr_b.sO ⟨le_of_lt hsO0, le_of_lt hsO1⟩).mpr (not_lt.mp hle)
    · have hσ_pos : σ_cr ⟨n, by omega⟩ = idx_pos₀ := by
        change f_bij ⟨n, by omega⟩ = idx_pos₀
        dsimp only [f_bij]; rw [dif_neg (by omega), if_pos rfl]
      have hσ_neg : σ_cr ⟨n + 1, by omega⟩ = idx_neg₀ := by
        change f_bij ⟨n + 1, by omega⟩ = idx_neg₀
        dsimp only [f_bij]; rw [dif_neg (by omega), if_neg (by omega)]
      dsimp only
      rw [hσ_pos, hσ_neg]
      refine ⟨hpos₀_sign, hneg₀_sign, ?_⟩
      have hin_eq : (if inIsPos then crs_b[idx_pos₀.val]'idx_pos₀.isLt
                     else crs_b[idx_neg₀.val]'idx_neg₀.isLt) = cr_in₀ := by
        by_cases hb : inIsPos = true
        · have hidx : idx_pos₀ = ⟨i_in, hi_in_lt⟩ := if_pos hb
          rw [if_pos hb, hidx]; dsimp only; exact hget_in
        · have hidx : idx_neg₀ = ⟨i_in, hi_in_lt⟩ := if_neg hb
          rw [if_neg hb, hidx]; dsimp only; exact hget_in
      have hout_eq : (if inIsPos then crs_b[idx_neg₀.val]'idx_neg₀.isLt
                      else crs_b[idx_pos₀.val]'idx_pos₀.isLt) = cr_out₀ := by
        by_cases hb : inIsPos = true
        · have hidx : idx_neg₀ = ⟨i_out, hi_out_lt⟩ := if_pos hb
          rw [if_pos hb, hidx]; dsimp only; exact hget_out
        · have hidx : idx_pos₀ = ⟨i_out, hi_out_lt⟩ := if_neg hb
          rw [if_neg hb, hidx]; dsimp only; exact hget_out
      rw [hin_eq, hout_eq]
      exact hcoords₀

  have h_events : ∀ (numComps : ℕ) (crs_s crs_b : List RawPolyCrossing)
      (i_val m c_v N₁ k_v : ℕ)
      (s_in t_in s_out t_out : ℝ)
      (triUnder inIsPos : Bool)
      (h_cr : crs_b.length = crs_s.length + 2)
      (σ_cr : Equiv.Perm (Fin crs_b.length))
      (hi_lt : i_val < numComps)
      (hcv_lt : c_v < numComps)
      (hm_ge1 : 1 ≤ m)
      (hN₁_ge3 : 3 ≤ N₁)
      (hm_N₁ : c_v = i_val → m + 2 ≤ N₁)
      (hkv_lt : k_v < N₁)
      (hNonInc : c_v = i_val →
        let k_in := (k_v + N₁ - 1) % N₁
        k_in ≠ m - 1 ∧ k_in ≠ m ∧ k_in ≠ m + 1 ∧
        k_v ≠ m - 1 ∧ k_v ≠ m ∧ k_v ≠ m + 1)
      (hsin0 : 0 < s_in) (hsin1 : s_in < 1)
      (htin0 : 0 < t_in) (htin1 : t_in < 1)
      (hsout0 : 0 < s_out) (hsout1 : s_out < 1)
      (htout0 : 0 < t_out) (htout1 : t_out < 1)
      (ht_ne : t_in ≠ t_out)
      (hCrsB : ∀ cr ∈ crs_b,
        0 < cr.sU ∧ cr.sU < 1 ∧ 0 < cr.sO ∧ cr.sO < 1 ∧
        (cr.cU = c_v → cr.kU < N₁) ∧ (cr.cO = c_v → cr.kO < N₁))
      (hSort : ∀ c < numComps,
        List.Pairwise (fun e₁ e₂ => e₁.1 < e₂.1) (compCrossingEvents crs_s c) ∧
        List.Pairwise (fun e₁ e₂ => e₁.1 < e₂.1) (compCrossingEvents crs_b c))
      (hExt : ∀ r : Fin crs_s.length,
        let idx_b := σ_cr ⟨r.val, by omega⟩
        let cr_s := crs_s[r.val]'r.isLt
        let cr_b := crs_b[idx_b.val]'idx_b.isLt
        let k_in := (k_v + N₁ - 1) % N₁
        (cr_b.cU, cr_b.kU) ≠ (i_val, m) ∧
        (cr_b.cO, cr_b.kO) ≠ (i_val, m) ∧
        cr_s = { cr_b with kU := shiftTriEdge i_val m cr_b.cU cr_b.kU,
                           kO := shiftTriEdge i_val m cr_b.cO cr_b.kO } ∧
        (cr_b.cU = c_v ∧ cr_b.kU = k_in → cr_b.sU < s_in) ∧
        (cr_b.cO = c_v ∧ cr_b.kO = k_in → cr_b.sO < s_in) ∧
        (cr_b.cU = c_v ∧ cr_b.kU = k_v → s_out < cr_b.sU) ∧
        (cr_b.cO = c_v ∧ cr_b.kO = k_v → s_out < cr_b.sO))
      (hLoc :
        let n := crs_s.length
        let k_in := (k_v + N₁ - 1) % N₁
        let idx_pos := σ_cr ⟨n, by omega⟩
        let idx_neg := σ_cr ⟨n + 1, by omega⟩
        let cr_pos := crs_b[idx_pos.val]'idx_pos.isLt
        let cr_neg := crs_b[idx_neg.val]'idx_neg.isLt
        let cr_in := if inIsPos then cr_pos else cr_neg
        let cr_out := if inIsPos then cr_neg else cr_pos
        cr_pos.isPos = true ∧
        cr_neg.isPos = false ∧
        (if triUnder then
           (cr_in.cU, cr_in.kU, cr_in.sU) = (i_val, m, t_in) ∧
           (cr_in.cO, cr_in.kO, cr_in.sO) = (c_v, k_in, s_in) ∧
           (cr_out.cU, cr_out.kU, cr_out.sU) = (i_val, m, t_out) ∧
           (cr_out.cO, cr_out.kO, cr_out.sO) = (c_v, k_v, s_out)
         else
           (cr_in.cU, cr_in.kU, cr_in.sU) = (c_v, k_in, s_in) ∧
           (cr_in.cO, cr_in.kO, cr_in.sO) = (i_val, m, t_in) ∧
           (cr_out.cU, cr_out.kU, cr_out.sU) = (c_v, k_v, s_out) ∧
           (cr_out.cO, cr_out.kO, cr_out.sO) = (i_val, m, t_out))),
      let n := crs_s.length
      let cU := if triUnder then i_val else c_v
      let cO := if triUnder then c_v else i_val
      let triPosFirst := if inIsPos then @decide (t_in < t_out) (Classical.propDecidable _)
                         else @decide (t_out < t_in) (Classical.propDecidable _)
      let oPosFirst := if triUnder then inIsPos else triPosFirst
      let uPosFirst := if triUnder then triPosFirst else inIsPos
      let rMap : ℕ → ℕ := fun r =>
        if hr : r < crs_b.length then (σ_cr.symm ⟨r, hr⟩).val else r
      let ports_s : ℕ → List (ℕ × ℕ) := fun c =>
        (compCrossingEvents crs_s c).map (r2EventPortPair id)
      let ports_b : ℕ → List (ℕ × ℕ) := fun c =>
        (compCrossingEvents crs_b c).map (r2EventPortPair rMap)
      let pO := bigonPortO n oPosFirst
      let pU := bigonPortU n uPosFirst
      let passO : List (ℕ × ℕ) := [(pO.1, pO.2.1), (pO.2.2.1, pO.2.2.2)]
      let passU : List (ℕ × ℕ) := [(pU.1, pU.2.1), (pU.2.2.1, pU.2.2.2)]
      (∀ c < numComps, c ≠ cO → c ≠ cU → ports_b c = ports_s c) ∧
      ((cO ≠ cU ∧
        (∃ A B : List (ℕ × ℕ), ports_s cO = A ++ B ∧ IsCyclicPortRot (A ++ passO ++ B) (ports_b cO)) ∧
        (∃ A B : List (ℕ × ℕ), ports_s cU = A ++ B ∧ IsCyclicPortRot (A ++ passU ++ B) (ports_b cU))) ∨
       (cO = cU ∧
        ∃ A B C : List (ℕ × ℕ), ports_s cO = A ++ B ++ C ∧
          (IsCyclicPortRot (A ++ passO ++ B ++ passU ++ C) (ports_b cO) ∨
           IsCyclicPortRot (A ++ passU ++ B ++ passO ++ C) (ports_b cO)))) := by
    intro numComps crs_s crs_b i_val m c_v N₁ k_v s_in t_in s_out t_out triUnder inIsPos
      h_cr σ_cr hi_lt hcv_lt hm_ge1 hN₁_ge3 hm_N₁ hkv_lt hNonInc
      hsin0 hsin1 htin0 htin1 hsout0 hsout1 htout0 htout1 ht_ne hCrsB hSort hExt hLoc
      n cU cO triPosFirst oPosFirst uPosFirst rMap ports_s ports_b pO pU passO passU
    let k_in := (k_v + N₁ - 1) % N₁
    let idx_pos := σ_cr ⟨n, by omega⟩
    let idx_neg := σ_cr ⟨n + 1, by omega⟩
    let cr_pos := crs_b[idx_pos.val]'idx_pos.isLt
    let cr_neg := crs_b[idx_neg.val]'idx_neg.isLt

    have perm_flatMap : ∀ {α β : Type} (g : α → List β) {l₁ l₂ : List α},
        l₁.Perm l₂ → (l₁.flatMap g).Perm (l₂.flatMap g) := by
      intro α β g l₁ l₂ hp
      induction hp with
      | nil => exact List.Perm.nil
      | cons x _ ih => simpa only [List.flatMap_cons] using ih.append_left (g x)
      | swap x y l =>
          simp only [List.flatMap_cons, ← List.append_assoc]
          exact (List.perm_append_comm).append_right (l.flatMap g)
      | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

    have pairwise_key_split : ∀ {α : Type} (key : α → ℝ) (θ : ℝ) (xs : List α),
        List.Pairwise (fun a b => key a < key b) xs →
        xs = xs.filter (fun a => @decide (key a < θ) (Classical.propDecidable _)) ++
             xs.filter (fun a => !@decide (key a < θ) (Classical.propDecidable _)) := by
      intro α key θ xs hpw
      induction xs with
      | nil => rfl
      | cons x rest ih =>
          rw [List.pairwise_cons] at hpw
          rcases hpw with ⟨h_hd, h_tl⟩
          by_cases hx : key x < θ
          · have hd : @decide (key x < θ) (Classical.propDecidable _) = true := decide_eq_true hx
            simp only [List.filter_cons, hd, ↓reduceIte, Bool.not_true, Bool.false_eq_true, List.cons_append]
            exact congrArg (x :: ·) (ih h_tl)
          · have hd : @decide (key x < θ) (Classical.propDecidable _) = false := decide_eq_false hx
            have h_none : rest.filter (fun a => @decide (key a < θ) (Classical.propDecidable _)) = [] := by
              rw [List.filter_eq_nil_iff]
              intro y hy
              have hlt : key x < key y := h_hd y hy
              have hy_nlt : ¬ key y < θ := by linarith
              simp [decide_eq_false hy_nlt]
            have h_all : rest.filter (fun a => !@decide (key a < θ) (Classical.propDecidable _)) = rest := by
              rw [List.filter_eq_self]
              intro y hy
              have hlt : key x < key y := h_hd y hy
              have hy_nlt : ¬ key y < θ := by linarith
              simp [decide_eq_false hy_nlt]
            simp [hd, h_none, h_all]

    have eq_of_pw_perm : ∀ {l₁ l₂ : List (ℝ × ℕ × ℕ × ℕ)},
        List.Pairwise (fun e₁ e₂ => e₁.1 < e₂.1) l₁ →
        List.Pairwise (fun e₁ e₂ => e₁.1 < e₂.1) l₂ →
        l₁.Perm l₂ → l₁ = l₂ := by
      intro l₁ l₂ h₁ h₂ hp
      exact List.Perm.eq_of_pairwise (fun _ _ _ _ ha hb => False.elim (lt_asymm ha hb)) h₁ h₂ hp

    let emitEv : List RawPolyCrossing → ℕ → ℕ → List (ℝ × ℕ × ℕ × ℕ) := fun crs c r =>
      match crs[r]? with
      | none => []
      | some cr =>
          (if cr.cU == c then [((cr.kU : ℝ) + cr.sU, r, 0, 2)] else []) ++
          (if cr.cO == c then
            [((cr.kO : ℝ) + cr.sO, r,
              if cr.isPos then 3 else 1,
              if cr.isPos then 1 else 3)]
           else [])

    let unshiftParam : ℕ → ℝ → ℝ := fun c t =>
      if c = i_val then
        if @decide ((m : ℝ) + 2 ≤ t) (Classical.propDecidable _) then t - 1 else t
      else t

    let mapIdx : ℕ → ℕ := fun r =>
      if hr : r < n then (σ_cr ⟨r, by omega⟩).val else 0

    let unliftEv : ℕ → (ℝ × ℕ × ℕ × ℕ) → (ℝ × ℕ × ℕ × ℕ) := fun c ev =>
      (unshiftParam c ev.1, mapIdx ev.2.1, ev.2.2.1, ev.2.2.2)

    have hunshift_edge : ∀ (c k : ℕ) (s : ℝ),
        (c, k) ≠ (i_val, m) → 0 < s → s < 1 →
        unshiftParam c ((shiftTriEdge i_val m c k : ℝ) + s) = (k : ℝ) + s := by
      intro c k s hne hs0 hs1
      by_cases hc : c = i_val
      · subst hc
        have hkm : k ≠ m := fun hk => hne (by rw [hk])
        by_cases hmk : m < k
        · have hsh : shiftTriEdge c m c k = k + 1 := if_pos ⟨rfl, hmk⟩
          rw [hsh]
          dsimp only [unshiftParam]
          rw [if_pos rfl]
          have hge : (m : ℝ) + 2 ≤ ((k + 1 : ℕ) : ℝ) + s := by
            have hk_cast : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hmk
            push_cast; linarith
          rw [if_pos (decide_eq_true hge)]
          push_cast; ring
        · have hsh : shiftTriEdge c m c k = k := if_neg (fun h => hmk h.2)
          rw [hsh]
          dsimp only [unshiftParam]
          rw [if_pos rfl]
          have hlt : ¬ (m : ℝ) + 2 ≤ (k : ℝ) + s := by
            have hk_lt : (k : ℝ) < (m : ℝ) := by exact_mod_cast (show k < m by omega)
            linarith
          rw [if_neg (by simp [decide_eq_false hlt])]
      · have hsh : shiftTriEdge i_val m c k = k := if_neg (fun h => hc h.1)
        rw [hsh]
        dsimp only [unshiftParam]
        rw [if_neg hc]

    have hemit_map : ∀ (c : ℕ) (r : Fin n),
        (emitEv crs_s c r.val).map (unliftEv c) = emitEv crs_b c (mapIdx r.val) := by
      intro c r
      have hmap : mapIdx r.val = (σ_cr ⟨r.val, by omega⟩).val := dif_pos r.isLt
      have hE := hExt r
      dsimp only at hE
      rcases hE with ⟨hneU, hneO, hcr_eq, _, _, _, _⟩
      let cr_b := crs_b[(σ_cr ⟨r.val, by omega⟩).val]'(σ_cr ⟨r.val, by omega⟩).isLt
      have hmem_b : cr_b ∈ crs_b := List.getElem_mem _
      obtain ⟨hsU0, hsU1, hsO0, hsO1, _, _⟩ := hCrsB cr_b hmem_b
      dsimp only [emitEv]
      rw [List.getElem?_eq_getElem r.isLt, hmap,
          List.getElem?_eq_getElem (σ_cr ⟨r.val, by omega⟩).isLt, hcr_eq]
      simp only [List.map_append]
      congr 1
      · by_cases hU : (cr_b.cU == c) = true
        · change (if (cr_b.cU == c) = true then _ else []).map (unliftEv c) =
                 (if (cr_b.cU == c) = true then _ else [])
          rw [if_pos hU, if_pos hU]
          simp only [List.map_cons, List.map_nil, unliftEv, hmap]
          have hc_eq : cr_b.cU = c := eq_of_beq hU
          subst hc_eq
          rw [hunshift_edge _ _ _ hneU hsU0 hsU1]
        · change (if (cr_b.cU == c) = true then _ else []).map (unliftEv c) =
                 (if (cr_b.cU == c) = true then _ else [])
          rw [if_neg hU, if_neg hU, List.map_nil]
      · by_cases hO : (cr_b.cO == c) = true
        · change (if (cr_b.cO == c) = true then _ else []).map (unliftEv c) =
                 (if (cr_b.cO == c) = true then _ else [])
          rw [if_pos hO, if_pos hO]
          simp only [List.map_cons, List.map_nil, unliftEv, hmap]
          have hc_eq : cr_b.cO = c := eq_of_beq hO
          subst hc_eq
          rw [hunshift_edge _ _ _ hneO hsO0 hsO1]
        · change (if (cr_b.cO == c) = true then _ else []).map (unliftEv c) =
                 (if (cr_b.cO == c) = true then _ else [])
          rw [if_neg hO, if_neg hO, List.map_nil]

    have hrMap_ext : ∀ r : Fin n, rMap (mapIdx r.val) = r.val := by
      intro r
      have hm : mapIdx r.val = (σ_cr ⟨r.val, by omega⟩).val := dif_pos r.isLt
      dsimp only [rMap]
      rw [hm, dif_pos (σ_cr ⟨r.val, by omega⟩).isLt]
      simp

    have hrMap_pos : rMap idx_pos.val = n := by
      dsimp only [rMap, idx_pos]
      rw [dif_pos (σ_cr ⟨n, by omega⟩).isLt]
      simp

    have hrMap_neg : rMap idx_neg.val = n + 1 := by
      dsimp only [rMap, idx_neg]
      rw [dif_pos (σ_cr ⟨n + 1, by omega⟩).isLt]
      simp

    have hevs_s_spec : ∀ (c : ℕ) (ev : ℝ × ℕ × ℕ × ℕ),
        ev ∈ compCrossingEvents crs_s c →
        ∃ r : Fin n,
          let idx_b := σ_cr ⟨r.val, by omega⟩
          let cr_b := crs_b[idx_b.val]'idx_b.isLt
          ev.2.1 = r.val ∧
          ((cr_b.cU = c ∧ ev.1 = (shiftTriEdge i_val m c cr_b.kU : ℝ) + cr_b.sU ∧
            (unliftEv c ev).1 = (cr_b.kU : ℝ) + cr_b.sU) ∨
           (cr_b.cO = c ∧ ev.1 = (shiftTriEdge i_val m c cr_b.kO : ℝ) + cr_b.sO ∧
            (unliftEv c ev).1 = (cr_b.kO : ℝ) + cr_b.sO)) := by
      intro c ev hmem
      unfold compCrossingEvents at hmem
      rw [List.mem_mergeSort, List.mem_flatMap] at hmem
      rcases hmem with ⟨r₀, hr₀_mem, hev_mem⟩
      rw [List.mem_range] at hr₀_mem
      let r : Fin n := ⟨r₀, hr₀_mem⟩
      have hE := hExt r
      dsimp only at hE
      rcases hE with ⟨hneU, hneO, hcr_eq, _, _, _, _⟩
      let cr_b := crs_b[(σ_cr ⟨r.val, by omega⟩).val]'(σ_cr ⟨r.val, by omega⟩).isLt
      have hmem_b : cr_b ∈ crs_b := List.getElem_mem _
      obtain ⟨hsU0, hsU1, hsO0, hsO1, _, _⟩ := hCrsB cr_b hmem_b
      rw [List.getElem?_eq_getElem hr₀_mem, hcr_eq, List.mem_append] at hev_mem
      refine ⟨r, ?_, ?_⟩
      · rcases hev_mem with hU | hO
        · by_cases hcU : (cr_b.cU == c) = true
          · change ev ∈ (if (cr_b.cU == c) = true then _ else []) at hU
            rw [if_pos hcU, List.mem_singleton] at hU
            rw [hU]
          · change ev ∈ (if (cr_b.cU == c) = true then _ else []) at hU
            rw [if_neg hcU] at hU; cases hU
        · by_cases hcO : (cr_b.cO == c) = true
          · change ev ∈ (if (cr_b.cO == c) = true then _ else []) at hO
            rw [if_pos hcO, List.mem_singleton] at hO
            rw [hO]
          · change ev ∈ (if (cr_b.cO == c) = true then _ else []) at hO
            rw [if_neg hcO] at hO; cases hO
      · rcases hev_mem with hU | hO
        · by_cases hcU : (cr_b.cU == c) = true
          · change ev ∈ (if (cr_b.cU == c) = true then _ else []) at hU
            rw [if_pos hcU, List.mem_singleton] at hU
            have hcU' : cr_b.cU = c := eq_of_beq hcU
            left
            rw [hU, ← hcU']
            exact ⟨rfl, rfl, hunshift_edge _ _ _ hneU hsU0 hsU1⟩
          · change ev ∈ (if (cr_b.cU == c) = true then _ else []) at hU
            rw [if_neg hcU] at hU; cases hU
        · by_cases hcO : (cr_b.cO == c) = true
          · change ev ∈ (if (cr_b.cO == c) = true then _ else []) at hO
            rw [if_pos hcO, List.mem_singleton] at hO
            have hcO' : cr_b.cO = c := eq_of_beq hcO
            right
            rw [hO, ← hcO']
            exact ⟨rfl, rfl, hunshift_edge _ _ _ hneO hsO0 hsO1⟩
          · change ev ∈ (if (cr_b.cO == c) = true then _ else []) at hO
            rw [if_neg hcO] at hO; cases hO

    have hport_unlift : ∀ (c : ℕ) (ev : ℝ × ℕ × ℕ × ℕ),
        ev ∈ compCrossingEvents crs_s c →
        r2EventPortPair rMap (unliftEv c ev) = r2EventPortPair id ev := by
      intro c ev hmem
      obtain ⟨r, hr_eq, _⟩ := hevs_s_spec c ev hmem
      dsimp only [r2EventPortPair, unliftEv, id]
      rw [hr_eq, hrMap_ext r]

    have hports_map_unlift : ∀ (c : ℕ) (S : List (ℝ × ℕ × ℕ × ℕ)),
        (∀ ev ∈ S, ev ∈ compCrossingEvents crs_s c) →
        (S.map (unliftEv c)).map (r2EventPortPair rMap) = S.map (r2EventPortPair id) := by
      intro c S hsub
      rw [List.map_map]
      apply List.map_congr_left
      intro ev hev
      exact hport_unlift c ev (hsub ev hev)

    have hunlift_bounds : ∀ (c : ℕ) (ev : ℝ × ℕ × ℕ × ℕ),
        ev ∈ compCrossingEvents crs_s c →
        let t' := (unliftEv c ev).1
        (c = i_val → (ev.1 < (m : ℝ) ∧ t' = ev.1) ∨ ((m : ℝ) + 2 < ev.1 ∧ t' = ev.1 - 1 ∧ (m : ℝ) + 1 < t')) ∧
        (c = c_v →
          (0 < k_v → t' < (k_in : ℝ) + s_in ∨ (k_v : ℝ) + s_out < t') ∧
          (k_v = 0 → s_out < t' ∧ t' < (k_in : ℝ) + s_in)) := by
      intro c ev hmem
      obtain ⟨r, _, hbranch⟩ := hevs_s_spec c ev hmem
      let idx_b := σ_cr ⟨r.val, by omega⟩
      let cr_b := crs_b[idx_b.val]'idx_b.isLt
      have hE := hExt r
      rcases hE with ⟨hneU, hneO, _, hkinU, hkinO, hkvU, hkvO⟩
      have hmem_b : cr_b ∈ crs_b := List.getElem_mem idx_b.isLt
      obtain ⟨hsU0, hsU1, hsO0, hsO1, hkU_lt, hkO_lt⟩ := hCrsB cr_b hmem_b
      have h_common : ∀ (k : ℕ) (s : ℝ),
          0 < s → s < 1 →
          (c, k) ≠ (i_val, m) →
          (c = c_v → k < N₁) →
          (c = c_v ∧ k = k_in → s < s_in) →
          (c = c_v ∧ k = k_v → s_out < s) →
          ev.1 = (shiftTriEdge i_val m c k : ℝ) + s →
          (unliftEv c ev).1 = (k : ℝ) + s →
          (c = i_val → (ev.1 < (m : ℝ) ∧ (unliftEv c ev).1 = ev.1) ∨
            ((m : ℝ) + 2 < ev.1 ∧ (unliftEv c ev).1 = ev.1 - 1 ∧ (m : ℝ) + 1 < (unliftEv c ev).1)) ∧
          (c = c_v →
            (0 < k_v → (unliftEv c ev).1 < (k_in : ℝ) + s_in ∨ (k_v : ℝ) + s_out < (unliftEv c ev).1) ∧
            (k_v = 0 → s_out < (unliftEv c ev).1 ∧ (unliftEv c ev).1 < (k_in : ℝ) + s_in)) := by
        intro k s hs0 hs1 hne hkN h_in h_out hev1 hun1
        refine ⟨?_, ?_⟩
        · intro hci
          subst hci
          have hkm : k ≠ m := fun hk => hne (by rw [hk])
          by_cases hmk : m < k
          · right
            have hsh : shiftTriEdge c m c k = k + 1 := if_pos ⟨rfl, hmk⟩
            rw [hsh] at hev1
            have hk_ge : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hmk
            refine ⟨?_, ?_, ?_⟩
            · rw [hev1]; push_cast; linarith
            · rw [hun1, hev1]; push_cast; ring
            · rw [hun1]; linarith
          · left
            have hsh : shiftTriEdge c m c k = k := if_neg (fun h => hmk h.2)
            rw [hsh] at hev1
            have hk_le : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show k + 1 ≤ m by omega)
            exact ⟨by rw [hev1]; linarith, by rw [hun1, hev1]⟩
        · intro hcv
          have hk_lt_N₁ : k < N₁ := hkN hcv
          refine ⟨?_, ?_⟩
          · intro hkv_pos
            have hkin_eq : k_in = k_v - 1 := by
              dsimp only [k_in]
              have h1 : k_v + N₁ - 1 = (k_v - 1) + N₁ := by omega
              rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            by_cases hk1 : k < k_v - 1
            · left
              have hle : (k : ℝ) + 1 ≤ (k_in : ℝ) := by
                rw [hkin_eq]; exact_mod_cast (show k + 1 ≤ k_v - 1 by omega)
              rw [hun1]; linarith
            · by_cases hk2 : k = k_v - 1
              · left
                have hs_lt : s < s_in := h_in ⟨hcv, by rw [hkin_eq]; exact hk2⟩
                rw [hun1, hkin_eq, hk2]; linarith
              · by_cases hk3 : k = k_v
                · right
                  have hs_gt : s_out < s := h_out ⟨hcv, hk3⟩
                  rw [hun1, hk3]; linarith
                · right
                  have hge : (k_v : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show k_v + 1 ≤ k by omega)
                  rw [hun1]; linarith
          · intro hkv0
            have hkin_eq : k_in = N₁ - 1 := by
              dsimp only [k_in]
              rw [hkv0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
            refine ⟨?_, ?_⟩
            · by_cases hk0 : k = 0
              · have hs_gt : s_out < s := h_out ⟨hcv, by rw [hkv0]; exact hk0⟩
                rw [hun1, hk0]; simp; linarith
              · have hge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
                rw [hun1]; linarith
            · by_cases hklast : k = N₁ - 1
              · have hs_lt : s < s_in := h_in ⟨hcv, by rw [hkin_eq]; exact hklast⟩
                rw [hun1, hkin_eq, hklast]; linarith
              · have hle : (k : ℝ) + 1 ≤ (k_in : ℝ) := by
                  rw [hkin_eq]; exact_mod_cast (show k + 1 ≤ N₁ - 1 by omega)
                rw [hun1]; linarith
      rcases hbranch with ⟨hcU, hev1, hun1⟩ | ⟨hcO, hev1, hun1⟩
      · subst hcU
        exact h_common cr_b.kU cr_b.sU hsU0 hsU1 hneU hkU_lt
          (fun h => hkinU ⟨h.1, h.2⟩) (fun h => hkvU ⟨h.1, h.2⟩) hev1 hun1
      · subst hcO
        exact h_common cr_b.kO cr_b.sO hsO0 hsO1 hneO hkO_lt
          (fun h => hkinO ⟨h.1, h.2⟩) (fun h => hkvO ⟨h.1, h.2⟩) hev1 hun1

    have hpw_key_s : ∀ c < numComps,
        List.Pairwise (fun a b => (unliftEv c a).1 < (unliftEv c b).1) (compCrossingEvents crs_s c) := by
      intro c hc
      apply List.Pairwise.imp_of_mem _ (hSort c hc).1
      intro a b ha hb hlt
      by_cases hci : c = i_val
      · have ha_b := (hunlift_bounds c a ha).1 hci
        have hb_b := (hunlift_bounds c b hb).1 hci
        rcases ha_b with ⟨ha1, ha2⟩ | ⟨ha1, ha2, _⟩ <;>
        rcases hb_b with ⟨hb1, hb2⟩ | ⟨hb1, hb2, hb3⟩
        · linarith
        · linarith
        · linarith
        · linarith
      · have ha_eq : (unliftEv c a).1 = a.1 := by dsimp only [unliftEv, unshiftParam]; rw [if_neg hci]
        have hb_eq : (unliftEv c b).1 = b.1 := by dsimp only [unliftEv, unshiftParam]; rw [if_neg hci]
        linarith

    have hpw_unlift : ∀ c < numComps,
        List.Pairwise (fun e₁ e₂ => e₁.1 < e₂.1) ((compCrossingEvents crs_s c).map (unliftEv c)) := by
      intro c hc
      rw [List.pairwise_map]
      exact hpw_key_s c hc

    let L_idx : List ℕ := (List.range n).map mapIdx ++ [idx_pos.val, idx_neg.val]
    have hL_idx_perm : L_idx.Perm (List.range crs_b.length) := by
      have hL_eq : L_idx = (List.range crs_b.length).map (fun x =>
          if hx : x < crs_b.length then (σ_cr ⟨x, hx⟩).val else 0) := by
        apply List.ext_getElem (by simp [L_idx, h_cr, n])
        intro k hk1 hk2
        simp only [List.getElem_map, List.getElem_range]
        have hk_b : k < crs_b.length := by simpa using hk2
        rw [dif_pos hk_b]
        dsimp only [L_idx]
        by_cases hkn : k < n
        · rw [List.getElem_append_left (by simp [hkn])]
          simp only [List.getElem_map, List.getElem_range, mapIdx, dif_pos hkn]
        · rw [List.getElem_append_right (by simp; omega)]
          have hk_cases : k = n ∨ k = n + 1 := by omega
          rcases hk_cases with rfl | rfl
          · simp [idx_pos]
          · simp [idx_neg]
      have hnodup_L : L_idx.Nodup := by
        rw [hL_eq]
        rw [List.nodup_map_iff_inj_on List.nodup_range]
        intro x hx y hy heq
        rw [List.mem_range] at hx hy
        rw [dif_pos hx, dif_pos hy] at heq
        have hfin : σ_cr ⟨x, hx⟩ = σ_cr ⟨y, hy⟩ := Fin.ext heq
        exact Fin.mk.inj (σ_cr.injective hfin)
      rw [List.perm_ext_iff_of_nodup hnodup_L List.nodup_range]
      intro y
      rw [hL_eq, List.mem_map]
      simp only [List.mem_range]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [dif_pos hx]
        exact (σ_cr ⟨x, hx⟩).isLt
      · intro hy
        let x := σ_cr.symm ⟨y, hy⟩
        refine ⟨x.val, x.isLt, ?_⟩
        rw [dif_pos x.isLt]
        exact congrArg Fin.val (σ_cr.apply_symm_apply ⟨y, hy⟩)

    have hevs_perm_master : ∀ c : ℕ,
        (((compCrossingEvents crs_s c).map (unliftEv c)) ++
          emitEv crs_b c idx_pos.val ++ emitEv crs_b c idx_neg.val).Perm
          (compCrossingEvents crs_b c) := by
      intro c
      have hp1 : (((List.range n).map mapIdx).flatMap (emitEv crs_b c)) =
          ((List.range n).flatMap (emitEv crs_s c)).map (unliftEv c) := by
        rw [List.flatMap_map, List.map_flatMap]
        apply List.flatMap_congr
        intro r hr
        rw [List.mem_range] at hr
        exact (hemit_map c ⟨r, hr⟩).symm
      have hp_sort : (((List.range n).flatMap (emitEv crs_s c)).map (unliftEv c)).Perm
          ((compCrossingEvents crs_s c).map (unliftEv c)) :=
        (List.mergeSort_perm _ polyEventLe).symm.map (unliftEv c)
      have hp_lhs : (L_idx.flatMap (emitEv crs_b c)) =
          (((List.range n).map mapIdx).flatMap (emitEv crs_b c)) ++
            emitEv crs_b c idx_pos.val ++ emitEv crs_b c idx_neg.val := by
        dsimp only [L_idx]
        simp [List.flatMap_append, List.append_assoc]
      have hp_raw : (L_idx.flatMap (emitEv crs_b c)).Perm
          ((List.range crs_b.length).flatMap (emitEv crs_b c)) :=
        perm_flatMap (emitEv crs_b c) hL_idx_perm
      rw [hp_lhs, hp1] at hp_raw
      have hp2 : (((compCrossingEvents crs_s c).map (unliftEv c)) ++
          emitEv crs_b c idx_pos.val ++ emitEv crs_b c idx_neg.val).Perm
          (((List.range n).flatMap (emitEv crs_s c)).map (unliftEv c) ++
            emitEv crs_b c idx_pos.val ++ emitEv crs_b c idx_neg.val) :=
        (hp_sort.symm.append_right _).append_right _
      exact (hp2.trans hp_raw).trans (List.mergeSort_perm _ polyEventLe).symm

    rcases hLoc with ⟨hpos_sign, hneg_sign, hLoc_coords⟩
    let idx_in := if inIsPos then idx_pos else idx_neg
    let idx_out := if inIsPos then idx_neg else idx_pos
    let cr_in := if inIsPos then cr_pos else cr_neg
    let cr_out := if inIsPos then cr_neg else cr_pos

    have hcr_in_eq : crs_b[idx_in.val]'idx_in.isLt = cr_in := by
      cases inIsPos <;> rfl
    have hcr_out_eq : crs_b[idx_out.val]'idx_out.isLt = cr_out := by
      cases inIsPos <;> rfl
    have hin_sign : cr_in.isPos = inIsPos := by
      dsimp only [cr_in, cr_pos, cr_neg, idx_pos, idx_neg, n]
      cases inIsPos
      · exact hneg_sign
      · exact hpos_sign
    have hout_sign : cr_out.isPos = !inIsPos := by
      dsimp only [cr_out, cr_pos, cr_neg, idx_pos, idx_neg, n]
      cases inIsPos
      · exact hpos_sign
      · exact hneg_sign

    have hcoords_unpack :
        (triUnder = true →
          cr_in.cU = i_val ∧ cr_in.kU = m ∧ cr_in.sU = t_in ∧
          cr_in.cO = c_v ∧ cr_in.kO = k_in ∧ cr_in.sO = s_in ∧
          cr_out.cU = i_val ∧ cr_out.kU = m ∧ cr_out.sU = t_out ∧
          cr_out.cO = c_v ∧ cr_out.kO = k_v ∧ cr_out.sO = s_out) ∧
        (triUnder = false →
          cr_in.cU = c_v ∧ cr_in.kU = k_in ∧ cr_in.sU = s_in ∧
          cr_in.cO = i_val ∧ cr_in.kO = m ∧ cr_in.sO = t_in ∧
          cr_out.cU = c_v ∧ cr_out.kU = k_v ∧ cr_out.sU = s_out ∧
          cr_out.cO = i_val ∧ cr_out.kO = m ∧ cr_out.sO = t_out) := by
      change (if triUnder then
         (cr_in.cU, cr_in.kU, cr_in.sU) = (i_val, m, t_in) ∧
         (cr_in.cO, cr_in.kO, cr_in.sO) = (c_v, k_in, s_in) ∧
         (cr_out.cU, cr_out.kU, cr_out.sU) = (i_val, m, t_out) ∧
         (cr_out.cO, cr_out.kO, cr_out.sO) = (c_v, k_v, s_out)
       else
         (cr_in.cU, cr_in.kU, cr_in.sU) = (c_v, k_in, s_in) ∧
         (cr_in.cO, cr_in.kO, cr_in.sO) = (i_val, m, t_in) ∧
         (cr_out.cU, cr_out.kU, cr_out.sU) = (c_v, k_v, s_out) ∧
         (cr_out.cO, cr_out.kO, cr_out.sO) = (i_val, m, t_out)) at hLoc_coords
      constructor
      · intro htu
        rw [if_pos htu] at hLoc_coords
        rcases hLoc_coords with ⟨h1, h2, h3, h4⟩
        simp only [Prod.mk.injEq] at h1 h2 h3 h4
        exact ⟨h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2,
               h3.1, h3.2.1, h3.2.2, h4.1, h4.2.1, h4.2.2⟩
      · intro htu
        rw [if_neg (by simp [htu])] at hLoc_coords
        rcases hLoc_coords with ⟨h1, h2, h3, h4⟩
        simp only [Prod.mk.injEq] at h1 h2 h3 h4
        exact ⟨h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2,
               h3.1, h3.2.1, h3.2.2, h4.1, h4.2.1, h4.2.2⟩

    let T_in : ℝ × ℕ × ℕ × ℕ :=
      if triUnder then ((m : ℝ) + t_in, idx_in.val, 0, 2)
      else ((m : ℝ) + t_in, idx_in.val, if inIsPos then 3 else 1, if inIsPos then 1 else 3)
    let T_out : ℝ × ℕ × ℕ × ℕ :=
      if triUnder then ((m : ℝ) + t_out, idx_out.val, 0, 2)
      else ((m : ℝ) + t_out, idx_out.val, if !inIsPos then 3 else 1, if !inIsPos then 1 else 3)
    let E_in : ℝ × ℕ × ℕ × ℕ :=
      if triUnder then ((k_in : ℝ) + s_in, idx_in.val, if inIsPos then 3 else 1, if inIsPos then 1 else 3)
      else ((k_in : ℝ) + s_in, idx_in.val, 0, 2)
    let E_out : ℝ × ℕ × ℕ × ℕ :=
      if triUnder then ((k_v : ℝ) + s_out, idx_out.val, if !inIsPos then 3 else 1, if !inIsPos then 1 else 3)
      else ((k_v : ℝ) + s_out, idx_out.val, 0, 2)

    let loc_tri : List (ℝ × ℕ × ℕ × ℕ) :=
      if @decide (t_in < t_out) (Classical.propDecidable _) then [T_in, T_out] else [T_out, T_in]
    let pass_tri : List (ℕ × ℕ) := if triUnder then passU else passO
    let pass_cor : List (ℕ × ℕ) := if triUnder then passO else passU

    have hTin1 : T_in.1 = (m : ℝ) + t_in := by cases triUnder <;> rfl
    have hTout1 : T_out.1 = (m : ℝ) + t_out := by cases triUnder <;> rfl
    have hEin1 : E_in.1 = (k_in : ℝ) + s_in := by cases triUnder <;> rfl
    have hEout1 : E_out.1 = (k_v : ℝ) + s_out := by cases triUnder <;> rfl

    have hloc_tri_pw : List.Pairwise (fun e₁ e₂ => e₁.1 < e₂.1) loc_tri := by
      dsimp only [loc_tri]
      by_cases hlt : t_in < t_out
      · rw [if_pos (decide_eq_true hlt)]
        simp [hTin1, hTout1, hlt]
      · rw [if_neg (by simp [decide_eq_false hlt])]
        have hgt : t_out < t_in := lt_of_le_of_ne (not_lt.mp hlt) ht_ne.symm
        simp [hTin1, hTout1, hgt]

    have hloc_tri_range : ∀ e ∈ loc_tri, (m : ℝ) < e.1 ∧ e.1 < (m : ℝ) + 1 := by
      intro e he
      dsimp only [loc_tri] at he
      split_ifs at he
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> simp only [hTin1, hTout1] <;> constructor <;> linarith
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> simp only [hTin1, hTout1] <;> constructor <;> linarith

    have hloc_tri_ports : loc_tri.map (r2EventPortPair rMap) = pass_tri := by
      dsimp only [loc_tri, pass_tri, passO, passU, pO, pU, bigonPortO, bigonPortU,
        oPosFirst, uPosFirst, triPosFirst, T_in, T_out, idx_in, idx_out]
      by_cases hlt : t_in < t_out
      · have hd1 : @decide (t_in < t_out) (Classical.propDecidable _) = true := decide_eq_true hlt
        have hd2 : @decide (t_out < t_in) (Classical.propDecidable _) = false :=
          decide_eq_false (not_lt.mpr (le_of_lt hlt))
        rw [hd1, hd2]
        cases triUnder <;> cases inIsPos <;>
          simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false,
            List.map_cons, List.map_nil, r2EventPortPair, hrMap_pos, hrMap_neg,
            List.cons.injEq, Prod.mk.injEq, and_true] <;>
          constructor <;> constructor <;> omega
      · have hgt : t_out < t_in := lt_of_le_of_ne (not_lt.mp hlt) ht_ne.symm
        have hd1 : @decide (t_in < t_out) (Classical.propDecidable _) = false := decide_eq_false hlt
        have hd2 : @decide (t_out < t_in) (Classical.propDecidable _) = true := decide_eq_true hgt
        rw [hd1, hd2]
        cases triUnder <;> cases inIsPos <;>
          simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false,
            List.map_cons, List.map_nil, r2EventPortPair, hrMap_pos, hrMap_neg,
            List.cons.injEq, Prod.mk.injEq, and_true] <;>
          constructor <;> constructor <;> omega

    have hcor_ports : [E_in, E_out].map (r2EventPortPair rMap) = pass_cor := by
      dsimp only [pass_cor, passO, passU, pO, pU, bigonPortO, bigonPortU,
        oPosFirst, uPosFirst, E_in, E_out, idx_in, idx_out]
      cases triUnder <;> cases inIsPos <;>
        simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false,
          List.map_cons, List.map_nil, r2EventPortPair, hrMap_pos, hrMap_neg,
          List.cons.injEq, Prod.mk.injEq, and_true] <;>
        constructor <;> constructor <;> omega

    have hemit_in : ∀ c : ℕ,
        emitEv crs_b c idx_in.val =
          (if triUnder then
             (if i_val == c then [T_in] else []) ++ (if c_v == c then [E_in] else [])
           else
             (if c_v == c then [E_in] else []) ++ (if i_val == c then [T_in] else [])) := by
      intro c
      dsimp only [emitEv]
      rw [List.getElem?_eq_getElem idx_in.isLt, hcr_in_eq]
      cases htu : triUnder
      · obtain ⟨h1, h2, h3, h4, h5, h6, _, _, _, _, _, _⟩ := hcoords_unpack.2 htu
        simp [h1, h2, h3, h4, h5, h6, hin_sign, T_in, E_in, htu]
      · obtain ⟨h1, h2, h3, h4, h5, h6, _, _, _, _, _, _⟩ := hcoords_unpack.1 htu
        simp [h1, h2, h3, h4, h5, h6, hin_sign, T_in, E_in, htu]

    have hemit_out : ∀ c : ℕ,
        emitEv crs_b c idx_out.val =
          (if triUnder then
             (if i_val == c then [T_out] else []) ++ (if c_v == c then [E_out] else [])
           else
             (if c_v == c then [E_out] else []) ++ (if i_val == c then [T_out] else [])) := by
      intro c
      dsimp only [emitEv]
      rw [List.getElem?_eq_getElem idx_out.isLt, hcr_out_eq]
      cases htu : triUnder
      · obtain ⟨_, _, _, _, _, _, h1, h2, h3, h4, h5, h6⟩ := hcoords_unpack.2 htu
        simp [h1, h2, h3, h4, h5, h6, hout_sign, T_out, E_out, htu]
      · obtain ⟨_, _, _, _, _, _, h1, h2, h3, h4, h5, h6⟩ := hcoords_unpack.1 htu
        simp [h1, h2, h3, h4, h5, h6, hout_sign, T_out, E_out, htu]

    have hemit_pos_neg_perm : ∀ c : ℕ,
        (emitEv crs_b c idx_pos.val ++ emitEv crs_b c idx_neg.val).Perm
          (emitEv crs_b c idx_in.val ++ emitEv crs_b c idx_out.val) := by
      intro c
      dsimp only [idx_in, idx_out]
      cases inIsPos
      · exact List.perm_append_comm
      · exact List.Perm.refl _

    have hother_comps : ∀ c < numComps, c ≠ cO → c ≠ cU → ports_b c = ports_s c := by
      intro c hc hneO hneU
      have hne_i : i_val ≠ c := by
        intro heq; subst heq
        dsimp only [cO, cU] at hneO hneU
        cases triUnder <;> contradiction
      have hne_v : c_v ≠ c := by
        intro heq; subst heq
        dsimp only [cO, cU] at hneO hneU
        cases triUnder <;> contradiction
      have hin_nil : emitEv crs_b c idx_in.val = [] := by
        rw [hemit_in c]; cases triUnder <;> simp [beq_false_of_ne hne_i, beq_false_of_ne hne_v]
      have hout_nil : emitEv crs_b c idx_out.val = [] := by
        rw [hemit_out c]; cases triUnder <;> simp [beq_false_of_ne hne_i, beq_false_of_ne hne_v]
      have hpn_nil : emitEv crs_b c idx_pos.val ++ emitEv crs_b c idx_neg.val = [] := by
        have hp := hemit_pos_neg_perm c
        rw [hin_nil, hout_nil] at hp
        exact (List.Perm.nil_eq hp.symm).symm
      have hp_ev : ((compCrossingEvents crs_s c).map (unliftEv c)).Perm (compCrossingEvents crs_b c) := by
        have hm := hevs_perm_master c
        simpa only [List.append_assoc, hpn_nil, List.append_nil] using hm
      have heq_ev : (compCrossingEvents crs_s c).map (unliftEv c) = compCrossingEvents crs_b c :=
        eq_of_pw_perm (hpw_unlift c hc) (hSort c hc).2 hp_ev
      dsimp only [ports_b, ports_s]
      rw [← heq_ev]
      exact hports_map_unlift c _ (fun _ h => h)

    refine ⟨hother_comps, ?_⟩
    by_cases h_same : c_v = i_val
    · right
      have hcO_eq : cO = i_val := by dsimp only [cO]; rw [h_same]; cases triUnder <;> rfl
      have hcU_eq : cU = i_val := by dsimp only [cU]; rw [h_same]; cases triUnder <;> rfl
      refine ⟨hcO_eq.trans hcU_eq.symm, ?_⟩
      rw [hcO_eq]
      have hm_le_N₁ : m + 2 ≤ N₁ := hm_N₁ h_same
      obtain ⟨hkin_m1, hkin_m, hkin_m2, hkv_m1, hkv_m, hkv_m2⟩ := hNonInc h_same

      have h4_perm : (emitEv crs_b i_val idx_pos.val ++ emitEv crs_b i_val idx_neg.val).Perm
          (loc_tri ++ [E_in, E_out]) := by
        have hp0 := hemit_pos_neg_perm i_val
        have hin_eq : emitEv crs_b i_val idx_in.val =
            (if triUnder then [T_in, E_in] else [E_in, T_in]) := by
          rw [hemit_in i_val, h_same]; cases triUnder <;> simp
        have hout_eq : emitEv crs_b i_val idx_out.val =
            (if triUnder then [T_out, E_out] else [E_out, T_out]) := by
          rw [hemit_out i_val, h_same]; cases triUnder <;> simp
        rw [hin_eq, hout_eq] at hp0
        have hp1 : ((if triUnder then [T_in, E_in] else [E_in, T_in]) ++
            (if triUnder then [T_out, E_out] else [E_out, T_out])).Perm
            ([T_in, T_out] ++ [E_in, E_out]) := by
          cases triUnder
          · change [E_in, T_in, E_out, T_out].Perm [T_in, T_out, E_in, E_out]
            exact (List.Perm.swap T_in E_in [E_out, T_out]).trans
              (List.Perm.cons T_in ((List.Perm.cons E_in (List.Perm.swap T_out E_out [])).trans
                (List.Perm.swap T_out E_in [E_out])))
          · change [T_in, E_in, T_out, E_out].Perm [T_in, T_out, E_in, E_out]
            exact List.Perm.cons T_in (List.Perm.swap T_out E_in [E_out])
        have hp2 : [T_in, T_out].Perm loc_tri := by
          dsimp only [loc_tri]
          split_ifs
          · exact List.Perm.refl _
          · exact List.Perm.swap T_out T_in []
        exact hp0.trans (hp1.trans (hp2.append_right [E_in, E_out]))

      let evs_s := compCrossingEvents crs_s i_val
      let key := fun ev : ℝ × ℕ × ℕ × ℕ => (unliftEv i_val ev).1
      have hpw_s_key : List.Pairwise (fun a b => key a < key b) evs_s := hpw_key_s i_val hi_lt

      by_cases hkv0 : k_v = 0
      · have hkin_eq : k_in = N₁ - 1 := by
          dsimp only [k_in]; rw [hkv0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        have hkin_ge : m + 2 ≤ k_in := by omega
        let S₁ := evs_s.filter (fun a => @decide (key a < (m : ℝ)) (Classical.propDecidable _))
        let S₂ := evs_s.filter (fun a => !@decide (key a < (m : ℝ)) (Classical.propDecidable _))
        have hevs_split : evs_s = S₁ ++ S₂ := pairwise_key_split key (m : ℝ) evs_s hpw_s_key
        let U₁ := S₁.map (unliftEv i_val)
        let U₂ := S₂.map (unliftEv i_val)
        have hU₁_pw : List.Pairwise (fun e₁ e₂ => e₁.1 < e₂.1) U₁ := by
          rw [List.pairwise_map]; exact hpw_s_key.filter _
        have hU₂_pw : List.Pairwise (fun e₁ e₂ => e₁.1 < e₂.1) U₂ := by
          rw [List.pairwise_map]; exact hpw_s_key.filter _
        have hU₁_rng : ∀ e ∈ U₁, s_out < e.1 ∧ e.1 < (m : ℝ) := by
          intro e he
          rw [List.mem_map] at he
          rcases he with ⟨a, ha, rfl⟩
          rw [List.mem_filter] at ha
          have ha_lt : key a < (m : ℝ) := of_decide_eq_true ha.2
          have hb := ((hunlift_bounds i_val a ha.1).2 h_same.symm).2 hkv0
          exact ⟨hb.1, ha_lt⟩
        have hU₂_rng : ∀ e ∈ U₂, (m : ℝ) + 1 < e.1 ∧ e.1 < (k_in : ℝ) + s_in := by
          intro e he
          rw [List.mem_map] at he
          rcases he with ⟨a, ha, rfl⟩
          rw [List.mem_filter] at ha
          have ha_nlt : ¬ key a < (m : ℝ) := by
            intro hlt; rw [decide_eq_true hlt] at ha; simp at ha
          have hb1 := (hunlift_bounds i_val a ha.1).1 rfl
          have hb2 := ((hunlift_bounds i_val a ha.1).2 h_same.symm).2 hkv0
          have hgt : (m : ℝ) + 1 < (unliftEv i_val a).1 := by
            rcases hb1 with ⟨h1, h2⟩ | ⟨_, _, h3⟩
            · exfalso; exact ha_nlt (by dsimp [key]; linarith)
            · exact h3
          exact ⟨hgt, hb2.2⟩
        have hEout_val : E_out.1 = s_out := by rw [hEout1, hkv0]; simp
        have hm_cast : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge1
        have hkin_cast : (m : ℝ) + 2 ≤ (k_in : ℝ) := by exact_mod_cast hkin_ge
        let cand := [E_out] ++ U₁ ++ loc_tri ++ U₂ ++ [E_in]
        have hcand_pw : List.Pairwise (fun e₁ e₂ => e₁.1 < e₂.1) cand := by
          have h12 : List.Pairwise (fun e₁ e₂ => e₁.1 < e₂.1) ([E_out] ++ U₁) := by
            rw [List.pairwise_append]
            refine ⟨List.pairwise_singleton _ _, hU₁_pw, ?_⟩
            intro x hx y hy; simp at hx; subst hx
            have := (hU₁_rng y hy).1; linarith
          have h123 : List.Pairwise (fun e₁ e₂ => e₁.1 < e₂.1) ([E_out] ++ U₁ ++ loc_tri) := by
            rw [List.pairwise_append]
            refine ⟨h12, hloc_tri_pw, ?_⟩
            intro x hx y hy
            have hy_lo := (hloc_tri_range y hy).1
            rw [List.mem_append] at hx
            rcases hx with hx | hx
            · simp at hx; subst hx; linarith
            · have := (hU₁_rng x hx).2; linarith
          have h1234 : List.Pairwise (fun e₁ e₂ => e₁.1 < e₂.1) ([E_out] ++ U₁ ++ loc_tri ++ U₂) := by
            rw [List.pairwise_append]
            refine ⟨h123, hU₂_pw, ?_⟩
            intro x hx y hy
            have hy_lo := (hU₂_rng y hy).1
            simp only [List.mem_append] at hx
            rcases hx with (hx | hx) | hx
            · simp at hx; subst hx; linarith
            · have := (hU₁_rng x hx).2; linarith
            · have := (hloc_tri_range x hx).2; linarith
          rw [List.pairwise_append]
          refine ⟨h1234, List.pairwise_singleton _ _, ?_⟩
          intro x hx y hy
          simp at hy; subst hy
          simp only [List.mem_append] at hx
          rcases hx with ((hx | hx) | hx) | hx
          · simp at hx; subst hx; linarith
          · have := (hU₁_rng x hx).2; linarith
          · have := (hloc_tri_range x hx).2; linarith
          · have := (hU₂_rng x hx).2; linarith
        have hcand_perm : cand.Perm (compCrossingEvents crs_b i_val) := by
          have hp_un : (evs_s.map (unliftEv i_val) ++ (loc_tri ++ [E_in, E_out])).Perm
              (compCrossingEvents crs_b i_val) := by
            have hm := hevs_perm_master i_val
            rw [List.append_assoc] at hm
            exact (h4_perm.symm.append_left _).trans hm
          have hevs_map : evs_s.map (unliftEv i_val) = U₁ ++ U₂ := by
            dsimp only [U₁, U₂]; rw [← List.map_append, ← hevs_split]
          rw [hevs_map] at hp_un
          have hreord : cand.Perm ((U₁ ++ U₂) ++ (loc_tri ++ [E_in, E_out])) := by
            dsimp only [cand]
            have hA : ([E_out] ++ U₁ ++ loc_tri ++ U₂ ++ [E_in]).Perm
                ((U₁ ++ loc_tri ++ U₂ ++ [E_in]) ++ [E_out]) := by
              simpa only [List.append_assoc] using
                (List.perm_append_comm (l₁ := [E_out]) (l₂ := U₁ ++ loc_tri ++ U₂ ++ [E_in]))
            have hB : (U₁ ++ loc_tri ++ U₂ ++ [E_in] ++ [E_out]).Perm
                (U₁ ++ (loc_tri ++ U₂) ++ [E_in, E_out]) := by
              simp [List.append_assoc]
            have hC : (loc_tri ++ U₂).Perm (U₂ ++ loc_tri) := List.perm_append_comm
            have hD : (U₁ ++ (U₂ ++ loc_tri) ++ [E_in, E_out]) =
                (U₁ ++ U₂) ++ (loc_tri ++ [E_in, E_out]) := by simp [List.append_assoc]
            exact (hA.trans hB).trans (by rw [← hD]; exact (hC.append_left U₁).append_right [E_in, E_out])
          exact hreord.trans hp_un
        have hcand_eq : cand = compCrossingEvents crs_b i_val :=
          eq_of_pw_perm hcand_pw (hSort i_val hi_lt).2 hcand_perm
        let A := S₁.map (r2EventPortPair id)
        let B := S₂.map (r2EventPortPair id)
        refine ⟨A, B, [], ?_, ?_⟩
        · change evs_s.map (r2EventPortPair id) = _
          rw [hevs_split, List.map_append, List.append_nil]
        · have hpb_eq : ports_b i_val =
              [r2EventPortPair rMap E_out] ++ A ++ pass_tri ++ B ++ [r2EventPortPair rMap E_in] := by
            dsimp only [ports_b]
            rw [← hcand_eq]
            dsimp only [cand]
            simp only [List.map_append, List.map_cons, List.map_nil]
            rw [hports_map_unlift i_val S₁ (fun _ h => (List.mem_filter.mp h).1),
                hports_map_unlift i_val S₂ (fun _ h => (List.mem_filter.mp h).1),
                hloc_tri_ports]
          have hrot : IsCyclicPortRot (A ++ pass_tri ++ B ++ pass_cor ++ []) (ports_b i_val) := by
            refine ⟨A ++ pass_tri ++ B ++ [r2EventPortPair rMap E_in], [r2EventPortPair rMap E_out], ?_, ?_⟩
            · rw [List.append_nil, ← hcor_ports]
              simp [List.append_assoc]
            · rw [hpb_eq]
              simp [List.append_assoc]
          cases htu : triUnder
          · left; simpa [pass_tri, pass_cor, htu] using hrot
          · right; simpa [pass_tri, pass_cor, htu] using hrot
      · have hkv_pos : 0 < k_v := Nat.pos_of_ne_zero hkv0
        have hkin_eq : k_in = k_v - 1 := by
          dsimp only [k_in]
          have h1 : k_v + N₁ - 1 = (k_v - 1) + N₁ := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hcor_pw : List.Pairwise (fun e₁ e₂ => e₁.1 < e₂.1) [E_in, E_out] := by
          have hlt : (k_in : ℝ) + s_in < (k_v : ℝ) + s_out := by
            rw [hkin_eq]
            have h1 : ((k_v - 1 : ℕ) : ℝ) + 1 = (k_v : ℝ) := by exact_mod_cast (show k_v - 1 + 1 = k_v by omega)
            linarith
          simp [hEin1, hEout1, hlt]
        have hkv_cases : k_v < m - 1 ∨ m + 1 < k_v := by omega
        rcases hkv_cases with hkv_lt_m | hkv_gt_m
        · let θ₁ := (k_in : ℝ) + s_in
          let θ₂ := (m : ℝ)
          let S₁ := evs_s.filter (fun a => @decide (key a < θ₁) (Classical.propDecidable _))
          let S₂₃ := evs_s.filter (fun a => !@decide (key a < θ₁) (Classical.propDecidable _))
          let S₂ := S₂₃.filter (fun a => @decide (key a < θ₂) (Classical.propDecidable _))
          let S₃ := S₂₃.filter (fun a => !@decide (key a < θ₂) (Classical.propDecidable _))
          have hsp1 : evs_s = S₁ ++ S₂₃ := pairwise_key_split key θ₁ evs_s hpw_s_key
          have hsp2 : S₂₃ = S₂ ++ S₃ := pairwise_key_split key θ₂ S₂₃ (hpw_s_key.filter _)
          let U₁ := S₁.map (unliftEv i_val)
          let U₂ := S₂.map (unliftEv i_val)
          let U₃ := S₃.map (unliftEv i_val)
          have hU₁_pw : List.Pairwise (fun e₁ e₂ => e₁.1 < e₂.1) U₁ := by
            rw [List.pairwise_map]; exact hpw_s_key.filter _
          have hU₂_pw : List.Pairwise (fun e₁ e₂ => e₁.1 < e₂.1) U₂ := by
            rw [List.pairwise_map]; exact (hpw_s_key.filter _).filter _
          have hU₃_pw : List.Pairwise (fun e₁ e₂ => e₁.1 < e₂.1) U₃ := by
            rw [List.pairwise_map]; exact (hpw_s_key.filter _).filter _
          have hU₁_hi : ∀ e ∈ U₁, e.1 < θ₁ := by
            intro e he; rw [List.mem_map] at he; rcases he with ⟨a, ha, rfl⟩
            exact of_decide_eq_true (List.mem_filter.mp ha).2
          have hU₂_rng : ∀ e ∈ U₂, (k_v : ℝ) + s_out < e.1 ∧ e.1 < θ₂ := by
            intro e he; rw [List.mem_map] at he; rcases he with ⟨a, ha, rfl⟩
            obtain ⟨ha23, ha_lt2⟩ := List.mem_filter.mp ha
            obtain ⟨ha_mem, ha_nlt1⟩ := List.mem_filter.mp ha23
            have hn1 : ¬ key a < θ₁ := by intro h; rw [decide_eq_true h] at ha_nlt1; simp at ha_nlt1
            have hb := ((hunlift_bounds i_val a ha_mem).2 h_same.symm).1 hkv_pos
            rcases hb with hb | hb
            · exact False.elim (hn1 hb)
            · exact ⟨hb, of_decide_eq_true ha_lt2⟩
          have hU₃_lo : ∀ e ∈ U₃, (m : ℝ) + 1 < e.1 := by
            intro e he; rw [List.mem_map] at he; rcases he with ⟨a, ha, rfl⟩
            obtain ⟨ha23, ha_nlt2⟩ := List.mem_filter.mp ha
            obtain ⟨ha_mem, _⟩ := List.mem_filter.mp ha23
            have hn2 : ¬ key a < θ₂ := by intro h; rw [decide_eq_true h] at ha_nlt2; simp at ha_nlt2
            rcases (hunlift_bounds i_val a ha_mem).1 rfl with ⟨h1, h2⟩ | ⟨_, _, h3⟩
            · exfalso; exact hn2 (by dsimp [key, θ₂]; linarith)
            · exact h3
          have hcor_lt_m : (k_v : ℝ) + s_out < (m : ℝ) := by
            have hle : (k_v : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show k_v + 1 ≤ m by omega)
            linarith
          have hcor_in_lt_out : θ₁ < (k_v : ℝ) + s_out := by
            dsimp only [θ₁]; rw [hkin_eq]
            have h1 : ((k_v - 1 : ℕ) : ℝ) + 1 = (k_v : ℝ) := by exact_mod_cast (show k_v - 1 + 1 = k_v by omega)
            linarith
          let cand := U₁ ++ [E_in, E_out] ++ U₂ ++ loc_tri ++ U₃
          have hcand_pw : List.Pairwise (fun e₁ e₂ => e₁.1 < e₂.1) cand := by
            have h12 : List.Pairwise (fun e₁ e₂ => e₁.1 < e₂.1) (U₁ ++ [E_in, E_out]) := by
              rw [List.pairwise_append]
              refine ⟨hU₁_pw, hcor_pw, fun x hx y hy => ?_⟩
              have hx1 := hU₁_hi x hx
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
              rcases hy with rfl | rfl <;> [rw [hEin1]; rw [hEout1]] <;> dsimp [θ₁] at hx1 <;> linarith
            have h123 : List.Pairwise (fun e₁ e₂ => e₁.1 < e₂.1) (U₁ ++ [E_in, E_out] ++ U₂) := by
              rw [List.pairwise_append]
              refine ⟨h12, hU₂_pw, fun x hx y hy => ?_⟩
              have hy1 := (hU₂_rng y hy).1
              rw [List.mem_append] at hx
              rcases hx with hx | hx
              · have hx1 := hU₁_hi x hx; linarith
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl <;> [rw [hEin1]; rw [hEout1]] <;> linarith
            have h1234 : List.Pairwise (fun e₁ e₂ => e₁.1 < e₂.1) (U₁ ++ [E_in, E_out] ++ U₂ ++ loc_tri) := by
              rw [List.pairwise_append]
              refine ⟨h123, hloc_tri_pw, fun x hx y hy => ?_⟩
              have hy1 := (hloc_tri_range y hy).1
              simp only [List.mem_append] at hx
              rcases hx with (hx | hx) | hx
              · have hx1 := hU₁_hi x hx; linarith
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl <;> [rw [hEin1]; rw [hEout1]] <;> linarith
              · have hx1 := (hU₂_rng x hx).2; dsimp [θ₂] at hx1; linarith
            rw [List.pairwise_append]
            refine ⟨h1234, hU₃_pw, fun x hx y hy => ?_⟩
            have hy1 := hU₃_lo y hy
            simp only [List.mem_append] at hx
            rcases hx with ((hx | hx) | hx) | hx
            · have hx1 := hU₁_hi x hx; linarith
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl <;> [rw [hEin1]; rw [hEout1]] <;> linarith
            · have hx1 := (hU₂_rng x hx).2; dsimp [θ₂] at hx1; linarith
            · have hx1 := (hloc_tri_range x hx).2; linarith
          have hcand_perm : cand.Perm (compCrossingEvents crs_b i_val) := by
            have hp_un : (evs_s.map (unliftEv i_val) ++ (loc_tri ++ [E_in, E_out])).Perm
                (compCrossingEvents crs_b i_val) := by
              have hm := hevs_perm_master i_val
              rw [List.append_assoc] at hm
              exact (h4_perm.symm.append_left _).trans hm
            have hevs_map : evs_s.map (unliftEv i_val) = U₁ ++ U₂ ++ U₃ := by
              dsimp only [U₁, U₂, U₃]; rw [hsp1, hsp2]; simp [List.map_append, List.append_assoc]
            rw [hevs_map] at hp_un
            have hreord : cand.Perm ((U₁ ++ U₂ ++ U₃) ++ (loc_tri ++ [E_in, E_out])) := by
              dsimp only [cand]
              have h1 : ([E_in, E_out] ++ U₂).Perm (U₂ ++ [E_in, E_out]) := List.perm_append_comm
              have h2 : (U₁ ++ [E_in, E_out] ++ U₂ ++ loc_tri ++ U₃).Perm
                  ((U₁ ++ U₂) ++ ([E_in, E_out] ++ loc_tri) ++ U₃) := by
                simpa [List.append_assoc] using ((h1.append_left U₁).append_right loc_tri).append_right U₃
              have h3 : ([E_in, E_out] ++ loc_tri).Perm (loc_tri ++ [E_in, E_out]) := List.perm_append_comm
              have h4 : (((loc_tri ++ [E_in, E_out]) ++ U₃)).Perm (U₃ ++ (loc_tri ++ [E_in, E_out])) :=
                List.perm_append_comm
              exact (h2.trans (by simpa [List.append_assoc] using (h3.append_left (U₁ ++ U₂)).append_right U₃)).trans
                (by simpa [List.append_assoc] using h4.append_left (U₁ ++ U₂))
            exact hreord.trans hp_un
          have hcand_eq : cand = compCrossingEvents crs_b i_val :=
            eq_of_pw_perm hcand_pw (hSort i_val hi_lt).2 hcand_perm
          let A := S₁.map (r2EventPortPair id)
          let B := S₂.map (r2EventPortPair id)
          let C := S₃.map (r2EventPortPair id)
          refine ⟨A, B, C, ?_, ?_⟩
          · change evs_s.map (r2EventPortPair id) = _
            rw [hsp1, hsp2]; simp [List.map_append, List.append_assoc, A, B, C]
          · have hpb_eq : ports_b i_val = A ++ pass_cor ++ B ++ pass_tri ++ C := by
              dsimp only [ports_b]; rw [← hcand_eq]; dsimp only [cand]
              simp only [List.map_append]
              rw [hports_map_unlift i_val S₁ (fun _ h => (List.mem_filter.mp h).1),
                  hports_map_unlift i_val S₂ (fun _ h => (List.mem_filter.mp (List.mem_filter.mp h).1).1),
                  hports_map_unlift i_val S₃ (fun _ h => (List.mem_filter.mp (List.mem_filter.mp h).1).1),
                  hcor_ports, hloc_tri_ports]
            have hrot : IsCyclicPortRot (A ++ pass_cor ++ B ++ pass_tri ++ C) (ports_b i_val) :=
              ⟨[], ports_b i_val, by simp [hpb_eq], by simp⟩
            cases htu : triUnder
            · right; simpa [pass_cor, pass_tri, htu] using hrot
            · left; simpa [pass_cor, pass_tri, htu] using hrot
        · have hkin_ge : m + 2 ≤ k_in := by omega
          let θ₁ := (m : ℝ)
          let θ₂ := (k_in : ℝ) + s_in
          let S₁ := evs_s.filter (fun a => @decide (key a < θ₁) (Classical.propDecidable _))
          let S₂₃ := evs_s.filter (fun a => !@decide (key a < θ₁) (Classical.propDecidable _))
          let S₂ := S₂₃.filter (fun a => @decide (key a < θ₂) (Classical.propDecidable _))
          let S₃ := S₂₃.filter (fun a => !@decide (key a < θ₂) (Classical.propDecidable _))
          have hsp1 : evs_s = S₁ ++ S₂₃ := pairwise_key_split key θ₁ evs_s hpw_s_key
          have hsp2 : S₂₃ = S₂ ++ S₃ := pairwise_key_split key θ₂ S₂₃ (hpw_s_key.filter _)
          let U₁ := S₁.map (unliftEv i_val)
          let U₂ := S₂.map (unliftEv i_val)
          let U₃ := S₃.map (unliftEv i_val)
          have hU₁_pw : List.Pairwise (fun e₁ e₂ => e₁.1 < e₂.1) U₁ := by
            rw [List.pairwise_map]; exact hpw_s_key.filter _
          have hU₂_pw : List.Pairwise (fun e₁ e₂ => e₁.1 < e₂.1) U₂ := by
            rw [List.pairwise_map]; exact (hpw_s_key.filter _).filter _
          have hU₃_pw : List.Pairwise (fun e₁ e₂ => e₁.1 < e₂.1) U₃ := by
            rw [List.pairwise_map]; exact (hpw_s_key.filter _).filter _
          have hU₁_hi : ∀ e ∈ U₁, e.1 < θ₁ := by
            intro e he; rw [List.mem_map] at he; rcases he with ⟨a, ha, rfl⟩
            exact of_decide_eq_true (List.mem_filter.mp ha).2
          have hU₂_rng : ∀ e ∈ U₂, (m : ℝ) + 1 < e.1 ∧ e.1 < θ₂ := by
            intro e he; rw [List.mem_map] at he; rcases he with ⟨a, ha, rfl⟩
            obtain ⟨ha23, ha_lt2⟩ := List.mem_filter.mp ha
            obtain ⟨ha_mem, ha_nlt1⟩ := List.mem_filter.mp ha23
            have hn1 : ¬ key a < θ₁ := by intro h; rw [decide_eq_true h] at ha_nlt1; simp at ha_nlt1
            rcases (hunlift_bounds i_val a ha_mem).1 rfl with ⟨h1, h2⟩ | ⟨_, _, h3⟩
            · exfalso; exact hn1 (by dsimp [key, θ₁]; linarith)
            · exact ⟨h3, of_decide_eq_true ha_lt2⟩
          have hU₃_lo : ∀ e ∈ U₃, (k_v : ℝ) + s_out < e.1 := by
            intro e he; rw [List.mem_map] at he; rcases he with ⟨a, ha, rfl⟩
            obtain ⟨ha23, ha_nlt2⟩ := List.mem_filter.mp ha
            obtain ⟨ha_mem, _⟩ := List.mem_filter.mp ha23
            have hn2 : ¬ key a < θ₂ := by intro h; rw [decide_eq_true h] at ha_nlt2; simp at ha_nlt2
            rcases ((hunlift_bounds i_val a ha_mem).2 h_same.symm).1 hkv_pos with hb | hb
            · exact False.elim (hn2 hb)
            · exact hb
          have hm_lt_cor : (m : ℝ) + 1 < θ₂ := by
            dsimp only [θ₂]
            have hge : (m : ℝ) + 2 ≤ (k_in : ℝ) := by exact_mod_cast hkin_ge
            linarith
          have hcor_in_lt_out : θ₂ < (k_v : ℝ) + s_out := by
            dsimp only [θ₂]; rw [hkin_eq]
            have h1 : ((k_v - 1 : ℕ) : ℝ) + 1 = (k_v : ℝ) := by exact_mod_cast (show k_v - 1 + 1 = k_v by omega)
            linarith
          let cand := U₁ ++ loc_tri ++ U₂ ++ [E_in, E_out] ++ U₃
          have hcand_pw : List.Pairwise (fun e₁ e₂ => e₁.1 < e₂.1) cand := by
            have h12 : List.Pairwise (fun e₁ e₂ => e₁.1 < e₂.1) (U₁ ++ loc_tri) := by
              rw [List.pairwise_append]
              refine ⟨hU₁_pw, hloc_tri_pw, fun x hx y hy => ?_⟩
              have hx1 := hU₁_hi x hx; have hy1 := (hloc_tri_range y hy).1; dsimp [θ₁] at hx1; linarith
            have h123 : List.Pairwise (fun e₁ e₂ => e₁.1 < e₂.1) (U₁ ++ loc_tri ++ U₂) := by
              rw [List.pairwise_append]
              refine ⟨h12, hU₂_pw, fun x hx y hy => ?_⟩
              have hy1 := (hU₂_rng y hy).1
              rw [List.mem_append] at hx
              rcases hx with hx | hx
              · have hx1 := hU₁_hi x hx; dsimp [θ₁] at hx1; linarith
              · have hx1 := (hloc_tri_range x hx).2; linarith
            have h1234 : List.Pairwise (fun e₁ e₂ => e₁.1 < e₂.1) (U₁ ++ loc_tri ++ U₂ ++ [E_in, E_out]) := by
              rw [List.pairwise_append]
              refine ⟨h123, hcor_pw, fun x hx y hy => ?_⟩
              have hy_ge : θ₂ ≤ y.1 := by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
                rcases hy with rfl | rfl <;> [rw [hEin1]; rw [hEout1]] <;> dsimp [θ₂] <;> linarith
              simp only [List.mem_append] at hx
              rcases hx with (hx | hx) | hx
              · have hx1 := hU₁_hi x hx; dsimp [θ₁] at hx1; linarith
              · have hx1 := (hloc_tri_range x hx).2; linarith
              · have hx1 := (hU₂_rng x hx).2; linarith
            rw [List.pairwise_append]
            refine ⟨h1234, hU₃_pw, fun x hx y hy => ?_⟩
            have hy1 := hU₃_lo y hy
            simp only [List.mem_append] at hx
            rcases hx with ((hx | hx) | hx) | hx
            · have hx1 := hU₁_hi x hx; dsimp [θ₁] at hx1; linarith
            · have hx1 := (hloc_tri_range x hx).2; linarith
            · have hx1 := (hU₂_rng x hx).2; linarith
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl <;> [rw [hEin1]; rw [hEout1]] <;> dsimp [θ₂] at hcor_in_lt_out <;> linarith
          have hcand_perm : cand.Perm (compCrossingEvents crs_b i_val) := by
            have hp_un : (evs_s.map (unliftEv i_val) ++ (loc_tri ++ [E_in, E_out])).Perm
                (compCrossingEvents crs_b i_val) := by
              have hm := hevs_perm_master i_val
              rw [List.append_assoc] at hm
              exact (h4_perm.symm.append_left _).trans hm
            have hevs_map : evs_s.map (unliftEv i_val) = U₁ ++ U₂ ++ U₃ := by
              dsimp only [U₁, U₂, U₃]; rw [hsp1, hsp2]; simp [List.map_append, List.append_assoc]
            rw [hevs_map] at hp_un
            have hreord : cand.Perm ((U₁ ++ U₂ ++ U₃) ++ (loc_tri ++ [E_in, E_out])) := by
              dsimp only [cand]
              have h1 : (loc_tri ++ U₂).Perm (U₂ ++ loc_tri) := List.perm_append_comm
              have h2 : (U₁ ++ loc_tri ++ U₂ ++ [E_in, E_out] ++ U₃).Perm
                  ((U₁ ++ U₂) ++ ((loc_tri ++ [E_in, E_out]) ++ U₃)) := by
                simpa [List.append_assoc] using ((h1.append_left U₁).append_right [E_in, E_out]).append_right U₃
              have h3 : ((loc_tri ++ [E_in, E_out]) ++ U₃).Perm (U₃ ++ (loc_tri ++ [E_in, E_out])) :=
                List.perm_append_comm
              exact h2.trans (by simpa [List.append_assoc] using h3.append_left (U₁ ++ U₂))
            exact hreord.trans hp_un
          have hcand_eq : cand = compCrossingEvents crs_b i_val :=
            eq_of_pw_perm hcand_pw (hSort i_val hi_lt).2 hcand_perm
          let A := S₁.map (r2EventPortPair id)
          let B := S₂.map (r2EventPortPair id)
          let C := S₃.map (r2EventPortPair id)
          refine ⟨A, B, C, ?_, ?_⟩
          · change evs_s.map (r2EventPortPair id) = _
            rw [hsp1, hsp2]; simp [List.map_append, List.append_assoc, A, B, C]
          · have hpb_eq : ports_b i_val = A ++ pass_tri ++ B ++ pass_cor ++ C := by
              dsimp only [ports_b]; rw [← hcand_eq]; dsimp only [cand]
              simp only [List.map_append]
              rw [hports_map_unlift i_val S₁ (fun _ h => (List.mem_filter.mp h).1),
                  hports_map_unlift i_val S₂ (fun _ h => (List.mem_filter.mp (List.mem_filter.mp h).1).1),
                  hports_map_unlift i_val S₃ (fun _ h => (List.mem_filter.mp (List.mem_filter.mp h).1).1),
                  hloc_tri_ports, hcor_ports]
            have hrot : IsCyclicPortRot (A ++ pass_tri ++ B ++ pass_cor ++ C) (ports_b i_val) :=
              ⟨[], ports_b i_val, by simp [hpb_eq], by simp⟩
            cases htu : triUnder
            · left; simpa [pass_cor, pass_tri, htu] using hrot
            · right; simpa [pass_cor, pass_tri, htu] using hrot
    · left
      have hcO_ne_cU : cO ≠ cU := by
        dsimp only [cO, cU]
        cases triUnder
        · exact Ne.symm h_same
        · exact h_same
      refine ⟨hcO_ne_cU, ?_⟩

      have hi_rot : ∃ A B : List (ℕ × ℕ),
          ports_s i_val = A ++ B ∧ IsCyclicPortRot (A ++ pass_tri ++ B) (ports_b i_val) := by
        have hp_loc_i : (emitEv crs_b i_val idx_pos.val ++ emitEv crs_b i_val idx_neg.val).Perm loc_tri := by
          have hp0 := hemit_pos_neg_perm i_val
          have hin_eq : emitEv crs_b i_val idx_in.val = [T_in] := by
            rw [hemit_in i_val]; cases triUnder <;> simp [beq_false_of_ne h_same]
          have hout_eq : emitEv crs_b i_val idx_out.val = [T_out] := by
            rw [hemit_out i_val]; cases triUnder <;> simp [beq_false_of_ne h_same]
          rw [hin_eq, hout_eq] at hp0
          have hp2 : ([T_in] ++ [T_out]).Perm loc_tri := by
            dsimp only [loc_tri]
            split_ifs
            · exact List.Perm.refl _
            · exact List.Perm.swap T_out T_in []
          exact hp0.trans hp2
        let evs_s := compCrossingEvents crs_s i_val
        let key := fun ev : ℝ × ℕ × ℕ × ℕ => (unliftEv i_val ev).1
        have hpw_s_key : List.Pairwise (fun a b => key a < key b) evs_s := hpw_key_s i_val hi_lt
        let S₁ := evs_s.filter (fun a => @decide (key a < (m : ℝ)) (Classical.propDecidable _))
        let S₂ := evs_s.filter (fun a => !@decide (key a < (m : ℝ)) (Classical.propDecidable _))
        have hsp : evs_s = S₁ ++ S₂ := pairwise_key_split key (m : ℝ) evs_s hpw_s_key
        let U₁ := S₁.map (unliftEv i_val)
        let U₂ := S₂.map (unliftEv i_val)
        have hU₁_pw : List.Pairwise (fun e₁ e₂ => e₁.1 < e₂.1) U₁ := by
          rw [List.pairwise_map]; exact hpw_s_key.filter _
        have hU₂_pw : List.Pairwise (fun e₁ e₂ => e₁.1 < e₂.1) U₂ := by
          rw [List.pairwise_map]; exact hpw_s_key.filter _
        have hU₁_hi : ∀ e ∈ U₁, e.1 < (m : ℝ) := by
          intro e he; rw [List.mem_map] at he; rcases he with ⟨a, ha, rfl⟩
          exact of_decide_eq_true (List.mem_filter.mp ha).2
        have hU₂_lo : ∀ e ∈ U₂, (m : ℝ) + 1 < e.1 := by
          intro e he; rw [List.mem_map] at he; rcases he with ⟨a, ha, rfl⟩
          obtain ⟨ha_mem, ha_nlt⟩ := List.mem_filter.mp ha
          have hn : ¬ key a < (m : ℝ) := by intro h; rw [decide_eq_true h] at ha_nlt; simp at ha_nlt
          rcases (hunlift_bounds i_val a ha_mem).1 rfl with ⟨h1, h2⟩ | ⟨_, _, h3⟩
          · exfalso; exact hn (by dsimp [key]; linarith)
          · exact h3
        let cand := U₁ ++ loc_tri ++ U₂
        have hcand_pw : List.Pairwise (fun e₁ e₂ => e₁.1 < e₂.1) cand := by
          have h12 : List.Pairwise (fun e₁ e₂ => e₁.1 < e₂.1) (U₁ ++ loc_tri) := by
            rw [List.pairwise_append]
            refine ⟨hU₁_pw, hloc_tri_pw, fun x hx y hy => ?_⟩
            have hx1 := hU₁_hi x hx; have hy1 := (hloc_tri_range y hy).1; linarith
          rw [List.pairwise_append]
          refine ⟨h12, hU₂_pw, fun x hx y hy => ?_⟩
          have hy1 := hU₂_lo y hy
          rw [List.mem_append] at hx
          rcases hx with hx | hx
          · have hx1 := hU₁_hi x hx; linarith
          · have hx1 := (hloc_tri_range x hx).2; linarith
        have hcand_perm : cand.Perm (compCrossingEvents crs_b i_val) := by
          have hp_un : (evs_s.map (unliftEv i_val) ++ loc_tri).Perm (compCrossingEvents crs_b i_val) := by
            have hm := hevs_perm_master i_val
            rw [List.append_assoc] at hm
            exact (hp_loc_i.symm.append_left _).trans hm
          have hevs_map : evs_s.map (unliftEv i_val) = U₁ ++ U₂ := by
            dsimp only [U₁, U₂]; rw [hsp, List.map_append]
          rw [hevs_map] at hp_un
          have hreord : cand.Perm ((U₁ ++ U₂) ++ loc_tri) := by
            dsimp only [cand]
            simpa [List.append_assoc] using (List.perm_append_comm (l₁ := loc_tri) (l₂ := U₂)).append_left U₁
          exact hreord.trans hp_un
        have hcand_eq : cand = compCrossingEvents crs_b i_val :=
          eq_of_pw_perm hcand_pw (hSort i_val hi_lt).2 hcand_perm
        refine ⟨S₁.map (r2EventPortPair id), S₂.map (r2EventPortPair id), ?_, ?_⟩
        · change evs_s.map (r2EventPortPair id) = _
          rw [hsp, List.map_append]
        · have hpb_eq : ports_b i_val =
              S₁.map (r2EventPortPair id) ++ pass_tri ++ S₂.map (r2EventPortPair id) := by
            dsimp only [ports_b]; rw [← hcand_eq]; dsimp only [cand]
            simp only [List.map_append]
            rw [hports_map_unlift i_val S₁ (fun _ h => (List.mem_filter.mp h).1),
                hports_map_unlift i_val S₂ (fun _ h => (List.mem_filter.mp h).1),
                hloc_tri_ports]
          exact ⟨[], ports_b i_val, by simp [hpb_eq], by simp⟩

      have hv_rot : ∃ A B : List (ℕ × ℕ),
          ports_s c_v = A ++ B ∧ IsCyclicPortRot (A ++ pass_cor ++ B) (ports_b c_v) := by
        have hp_loc_v : (emitEv crs_b c_v idx_pos.val ++ emitEv crs_b c_v idx_neg.val).Perm [E_in, E_out] := by
          have hp0 := hemit_pos_neg_perm c_v
          have hin_eq : emitEv crs_b c_v idx_in.val = [E_in] := by
            rw [hemit_in c_v]; cases triUnder <;> simp [beq_false_of_ne (Ne.symm h_same)]
          have hout_eq : emitEv crs_b c_v idx_out.val = [E_out] := by
            rw [hemit_out c_v]; cases triUnder <;> simp [beq_false_of_ne (Ne.symm h_same)]
          rw [hin_eq, hout_eq] at hp0
          exact hp0
        let evs_s := compCrossingEvents crs_s c_v
        let key := fun ev : ℝ × ℕ × ℕ × ℕ => (unliftEv c_v ev).1
        have hpw_s_key : List.Pairwise (fun a b => key a < key b) evs_s := hpw_key_s c_v hcv_lt
        by_cases hkv0 : k_v = 0
        · have hkin_eq : k_in = N₁ - 1 := by
            dsimp only [k_in]; rw [hkv0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
          let U := evs_s.map (unliftEv c_v)
          have hU_pw : List.Pairwise (fun e₁ e₂ => e₁.1 < e₂.1) U := hpw_unlift c_v hcv_lt
          have hU_rng : ∀ e ∈ U, s_out < e.1 ∧ e.1 < (k_in : ℝ) + s_in := by
            intro e he; rw [List.mem_map] at he; rcases he with ⟨a, ha, rfl⟩
            exact ((hunlift_bounds c_v a ha).2 rfl).2 hkv0
          have hEout_val : E_out.1 = s_out := by rw [hEout1, hkv0]; simp
          have hkin_ge2 : (2 : ℝ) ≤ (k_in : ℝ) := by
            rw [hkin_eq]; exact_mod_cast (show 2 ≤ N₁ - 1 by omega)
          let cand := [E_out] ++ U ++ [E_in]
          have hcand_pw : List.Pairwise (fun e₁ e₂ => e₁.1 < e₂.1) cand := by
            have h12 : List.Pairwise (fun e₁ e₂ => e₁.1 < e₂.1) ([E_out] ++ U) := by
              rw [List.pairwise_append]
              refine ⟨List.pairwise_singleton _ _, hU_pw, fun x hx y hy => ?_⟩
              simp at hx; subst hx; have := (hU_rng y hy).1; linarith
            rw [List.pairwise_append]
            refine ⟨h12, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
            simp at hy; subst hy
            rw [List.mem_append] at hx
            rcases hx with hx | hx
            · simp at hx; subst hx; linarith
            · have := (hU_rng x hx).2; linarith
          have hcand_perm : cand.Perm (compCrossingEvents crs_b c_v) := by
            have hp_un : (U ++ [E_in, E_out]).Perm (compCrossingEvents crs_b c_v) := by
              have hm := hevs_perm_master c_v
              rw [List.append_assoc] at hm
              exact (hp_loc_v.symm.append_left _).trans hm
            have hreord : cand.Perm (U ++ [E_in, E_out]) := by
              dsimp only [cand]
              have h1 : ([E_out] ++ U ++ [E_in]).Perm ((U ++ [E_in]) ++ [E_out]) := by
                simpa [List.append_assoc] using List.perm_append_comm (l₁ := [E_out]) (l₂ := U ++ [E_in])
              simpa [List.append_assoc] using h1
            exact hreord.trans hp_un
          have hcand_eq : cand = compCrossingEvents crs_b c_v :=
            eq_of_pw_perm hcand_pw (hSort c_v hcv_lt).2 hcand_perm
          refine ⟨ports_s c_v, [], by simp, ?_⟩
          refine ⟨ports_s c_v ++ [r2EventPortPair rMap E_in], [r2EventPortPair rMap E_out], ?_, ?_⟩
          · rw [List.append_nil, ← hcor_ports]
            simp [List.append_assoc]
          · dsimp only [ports_b]
            rw [← hcand_eq]; dsimp only [cand]
            simp only [List.map_append, List.map_cons, List.map_nil]
            rw [hports_map_unlift c_v evs_s (fun _ h => h)]
            dsimp only [ports_s, evs_s]
            simp
        · have hkv_pos : 0 < k_v := Nat.pos_of_ne_zero hkv0
          have hkin_eq : k_in = k_v - 1 := by
            dsimp only [k_in]
            have h1 : k_v + N₁ - 1 = (k_v - 1) + N₁ := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hcor_in_lt_out : (k_in : ℝ) + s_in < (k_v : ℝ) + s_out := by
            rw [hkin_eq]
            have h1 : ((k_v - 1 : ℕ) : ℝ) + 1 = (k_v : ℝ) := by exact_mod_cast (show k_v - 1 + 1 = k_v by omega)
            linarith
          have hcor_pw : List.Pairwise (fun e₁ e₂ => e₁.1 < e₂.1) [E_in, E_out] := by
            simp [hEin1, hEout1, hcor_in_lt_out]
          let θ := (k_in : ℝ) + s_in
          let S₁ := evs_s.filter (fun a => @decide (key a < θ) (Classical.propDecidable _))
          let S₂ := evs_s.filter (fun a => !@decide (key a < θ) (Classical.propDecidable _))
          have hsp : evs_s = S₁ ++ S₂ := pairwise_key_split key θ evs_s hpw_s_key
          let U₁ := S₁.map (unliftEv c_v)
          let U₂ := S₂.map (unliftEv c_v)
          have hU₁_pw : List.Pairwise (fun e₁ e₂ => e₁.1 < e₂.1) U₁ := by
            rw [List.pairwise_map]; exact hpw_s_key.filter _
          have hU₂_pw : List.Pairwise (fun e₁ e₂ => e₁.1 < e₂.1) U₂ := by
            rw [List.pairwise_map]; exact hpw_s_key.filter _
          have hU₁_hi : ∀ e ∈ U₁, e.1 < θ := by
            intro e he; rw [List.mem_map] at he; rcases he with ⟨a, ha, rfl⟩
            exact of_decide_eq_true (List.mem_filter.mp ha).2
          have hU₂_lo : ∀ e ∈ U₂, (k_v : ℝ) + s_out < e.1 := by
            intro e he; rw [List.mem_map] at he; rcases he with ⟨a, ha, rfl⟩
            obtain ⟨ha_mem, ha_nlt⟩ := List.mem_filter.mp ha
            have hn : ¬ key a < θ := by intro h; rw [decide_eq_true h] at ha_nlt; simp at ha_nlt
            rcases ((hunlift_bounds c_v a ha_mem).2 rfl).1 hkv_pos with hb | hb
            · exact False.elim (hn hb)
            · exact hb
          let cand := U₁ ++ [E_in, E_out] ++ U₂
          have hcand_pw : List.Pairwise (fun e₁ e₂ => e₁.1 < e₂.1) cand := by
            have h12 : List.Pairwise (fun e₁ e₂ => e₁.1 < e₂.1) (U₁ ++ [E_in, E_out]) := by
              rw [List.pairwise_append]
              refine ⟨hU₁_pw, hcor_pw, fun x hx y hy => ?_⟩
              have hx1 := hU₁_hi x hx
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
              rcases hy with rfl | rfl <;> [rw [hEin1]; rw [hEout1]] <;> dsimp [θ] at hx1 <;> linarith
            rw [List.pairwise_append]
            refine ⟨h12, hU₂_pw, fun x hx y hy => ?_⟩
            have hy1 := hU₂_lo y hy
            rw [List.mem_append] at hx
            rcases hx with hx | hx
            · have hx1 := hU₁_hi x hx; dsimp [θ] at hx1; linarith
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl <;> [rw [hEin1]; rw [hEout1]] <;> linarith
          have hcand_perm : cand.Perm (compCrossingEvents crs_b c_v) := by
            have hp_un : (evs_s.map (unliftEv c_v) ++ [E_in, E_out]).Perm (compCrossingEvents crs_b c_v) := by
              have hm := hevs_perm_master c_v
              rw [List.append_assoc] at hm
              exact (hp_loc_v.symm.append_left _).trans hm
            have hevs_map : evs_s.map (unliftEv c_v) = U₁ ++ U₂ := by
              dsimp only [U₁, U₂]; rw [hsp, List.map_append]
            rw [hevs_map] at hp_un
            have hreord : cand.Perm ((U₁ ++ U₂) ++ [E_in, E_out]) := by
              dsimp only [cand]
              simpa [List.append_assoc] using (List.perm_append_comm (l₁ := [E_in, E_out]) (l₂ := U₂)).append_left U₁
            exact hreord.trans hp_un
          have hcand_eq : cand = compCrossingEvents crs_b c_v :=
            eq_of_pw_perm hcand_pw (hSort c_v hcv_lt).2 hcand_perm
          refine ⟨S₁.map (r2EventPortPair id), S₂.map (r2EventPortPair id), ?_, ?_⟩
          · change evs_s.map (r2EventPortPair id) = _
            rw [hsp, List.map_append]
          · have hpb_eq : ports_b c_v =
                S₁.map (r2EventPortPair id) ++ pass_cor ++ S₂.map (r2EventPortPair id) := by
              dsimp only [ports_b]; rw [← hcand_eq]; dsimp only [cand]
              simp only [List.map_append]
              rw [hports_map_unlift c_v S₁ (fun _ h => (List.mem_filter.mp h).1),
                  hports_map_unlift c_v S₂ (fun _ h => (List.mem_filter.mp h).1),
                  hcor_ports]
            exact ⟨[], ports_b c_v, by simp [hpb_eq], by simp⟩

      cases htu : triUnder
      · exact ⟨by simpa [cO, pass_tri, htu] using hi_rot,
               by simpa [cU, pass_cor, htu] using hv_rot⟩
      · exact ⟨by simpa [cO, pass_cor, htu] using hv_rot,
               by simpa [cU, pass_tri, htu] using hi_rot⟩

  let m := L₁.length
  let crs_s := rawPolyCrossings polys₂
  let n := crs_s.length
  let crs_b := rawPolyCrossings polys₁
  let Pv := polys₁.getD c_v []
  let N₁ := Pv.length
  let k_in := (k_v + N₁ - 1) % N₁
  obtain ⟨hN₁_ge3, hm_N₁, s_in, t_in, s_out, t_out, triUnder, inIsPos, h_cr, σ_cr,
    hsin0, hsin1, htin0, htin1, hsout0, hsout1, htout0, htout1, ht_ne, hExt_full, hLoc⟩ := h_catalog
  rcases hCom with ⟨_, hReg₂, hm_ge1, _, _, _, _, _⟩
  rcases hSync with ⟨hlen₁₂, _, hCat₁, hCat₂, _, _, _, hGerm₀, _, _, _, _, _⟩
  rcases hBase with ⟨_, _, hc_v₁, hk_v₁, _, hBg_in, hBg_out, _, _, _⟩
  have h1_le_s : 1 ≤ polys₂.length := hReg₂.1.1
  have hi_lt₂ : i.val < polys₂.length := hlen₁₂ ▸ i.isLt
  have hcv_lt₂ : c_v < polys₂.length := hlen₁₂ ▸ hc_v₁
  have hGerm : ∀ c < polys₂.length, FreeEdge0RightGerm polys₁ c = FreeEdge0RightGerm polys₂ c := by
    intro c hc
    exact (hGerm₀ c (hlen₁₂.symm ▸ hc)).symm
  have hNonInc : c_v = i.val →
      k_in ≠ m - 1 ∧ k_in ≠ m ∧ k_in ≠ m + 1 ∧
      k_v ≠ m - 1 ∧ k_v ≠ m ∧ k_v ≠ m + 1 := by
    intro hsame
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; exact hBg_in.2.2.1 (Prod.ext hsame h)
    · intro h; exact hBg_in.2.2.2.1 (Prod.ext hsame h)
    · intro h; exact hBg_in.2.2.2.2 (Prod.ext hsame h)
    · intro h; exact hBg_out.2.2.1 (Prod.ext hsame h)
    · intro h; exact hBg_out.2.2.2.1 (Prod.ext hsame h)
    · intro h; exact hBg_out.2.2.2.2 (Prod.ext hsame h)
  have hCrsB : ∀ cr ∈ crs_b,
      0 < cr.sU ∧ cr.sU < 1 ∧ 0 < cr.sO ∧ cr.sO < 1 ∧
      (cr.cU = c_v → cr.kU < N₁) ∧ (cr.cO = c_v → cr.kO < N₁) := by
    intro cr hmem
    obtain ⟨_, hkU, _, hkO, hsU0, hsU1, hsO0, hsO1, _, _⟩ := hCat₁.2.1 cr hmem
    refine ⟨hsU0, hsU1, hsO0, hsO1, ?_, ?_⟩
    · intro h; dsimp only [N₁, Pv]; rw [← h]; exact hkU
    · intro h; dsimp only [N₁, Pv]; rw [← h]; exact hkO
  have hSort : ∀ c < polys₂.length,
      List.Pairwise (fun e₁ e₂ => e₁.1 < e₂.1) (compCrossingEvents crs_s c) ∧
      List.Pairwise (fun e₁ e₂ => e₁.1 < e₂.1) (compCrossingEvents crs_b c) := by
    intro c hc
    exact ⟨hCat₂.2.2.2.2 c hc, hCat₁.2.2.2.2 c (hlen₁₂.symm ▸ hc)⟩
  have hExt_ev : ∀ r : Fin n,
      let idx_b := σ_cr ⟨r.val, Nat.lt_of_lt_of_eq (Nat.lt_add_right 2 r.isLt) h_cr.symm⟩
      let cr_s := crs_s[r.val]'r.isLt
      let cr_b := crs_b[idx_b.val]'idx_b.isLt
      (cr_b.cU, cr_b.kU) ≠ (i.val, m) ∧
      (cr_b.cO, cr_b.kO) ≠ (i.val, m) ∧
      cr_s = { cr_b with kU := shiftTriEdge i.val m cr_b.cU cr_b.kU,
                         kO := shiftTriEdge i.val m cr_b.cO cr_b.kO } ∧
      (cr_b.cU = c_v ∧ cr_b.kU = k_in → cr_b.sU < s_in) ∧
      (cr_b.cO = c_v ∧ cr_b.kO = k_in → cr_b.sO < s_in) ∧
      (cr_b.cU = c_v ∧ cr_b.kU = k_v → s_out < cr_b.sU) ∧
      (cr_b.cO = c_v ∧ cr_b.kO = k_v → s_out < cr_b.sO) := by
    intro r
    obtain ⟨h1, h2, h3, _, h5, h6, h7, h8⟩ := hExt_full r
    exact ⟨h1, h2, h3, h5, h6, h7, h8⟩
  let cU := if triUnder then i.val else c_v
  let cO := if triUnder then c_v else i.val
  let triPosFirst := if inIsPos then @decide (t_in < t_out) (Classical.propDecidable _)
                     else @decide (t_out < t_in) (Classical.propDecidable _)
  let oPosFirst := if triUnder then inIsPos else triPosFirst
  let uPosFirst := if triUnder then triPosFirst else inIsPos
  have hcO_lt : cO < polys₂.length := by
    dsimp only [cO]; split_ifs <;> [exact hcv_lt₂; exact hi_lt₂]
  have hcU_lt : cU < polys₂.length := by
    dsimp only [cU]; split_ifs <;> [exact hi_lt₂; exact hcv_lt₂]
  have hEvSync := h_events polys₂.length crs_s crs_b i.val m c_v N₁ k_v
    s_in t_in s_out t_out triUnder inIsPos h_cr σ_cr
    hi_lt₂ hcv_lt₂ hm_ge1 hN₁_ge3 hm_N₁ hk_v₁ hNonInc
    hsin0 hsin1 htin0 htin1 hsout0 hsout1 htout0 htout1 ht_ne hCrsB hSort hExt_ev hLoc
  let idx_pos := σ_cr ⟨n, Nat.lt_of_lt_of_eq (Nat.lt_add_of_pos_right Nat.zero_lt_two) h_cr.symm⟩
  let idx_neg := σ_cr ⟨n + 1, Nat.lt_of_lt_of_eq (Nat.lt_succ_self (n + 1)) h_cr.symm⟩
  let cr_pos := crs_b[idx_pos.val]'idx_pos.isLt
  let cr_neg := crs_b[idx_neg.val]'idx_neg.isLt
  obtain ⟨hpos_sign, hneg_sign, hLoc_if⟩ := hLoc
  have hpos_neg_comps : (cr_pos.cU = cU ∧ cr_pos.cO = cO) ∧ (cr_neg.cU = cU ∧ cr_neg.cO = cO) := by
    let cr_in := if inIsPos then cr_pos else cr_neg
    let cr_out := if inIsPos then cr_neg else cr_pos
    have hin_out : (cr_in.cU = cU ∧ cr_in.cO = cO) ∧ (cr_out.cU = cU ∧ cr_out.cO = cO) := by
      change (if triUnder then
         (cr_in.cU, cr_in.kU, cr_in.sU) = (i.val, m, t_in) ∧
         (cr_in.cO, cr_in.kO, cr_in.sO) = (c_v, k_in, s_in) ∧
         (cr_out.cU, cr_out.kU, cr_out.sU) = (i.val, m, t_out) ∧
         (cr_out.cO, cr_out.kO, cr_out.sO) = (c_v, k_v, s_out)
       else
         (cr_in.cU, cr_in.kU, cr_in.sU) = (c_v, k_in, s_in) ∧
         (cr_in.cO, cr_in.kO, cr_in.sO) = (i.val, m, t_in) ∧
         (cr_out.cU, cr_out.kU, cr_out.sU) = (c_v, k_v, s_out) ∧
         (cr_out.cO, cr_out.kO, cr_out.sO) = (i.val, m, t_out)) at hLoc_if
      by_cases htu : triUnder = true
      · rw [if_pos htu] at hLoc_if
        rcases hLoc_if with ⟨h1, h2, h3, h4⟩
        dsimp only [cU, cO]; rw [if_pos htu, if_pos htu]
        exact ⟨⟨congrArg Prod.fst h1, congrArg Prod.fst h2⟩,
               ⟨congrArg Prod.fst h3, congrArg Prod.fst h4⟩⟩
      · rw [if_neg htu] at hLoc_if
        rcases hLoc_if with ⟨h1, h2, h3, h4⟩
        dsimp only [cU, cO]; rw [if_neg htu, if_neg htu]
        exact ⟨⟨congrArg Prod.fst h1, congrArg Prod.fst h2⟩,
               ⟨congrArg Prod.fst h3, congrArg Prod.fst h4⟩⟩
    by_cases hb : inIsPos = true
    · have hp : cr_in = cr_pos := if_pos hb
      have hn : cr_out = cr_neg := if_pos hb
      rw [← hp, ← hn]; exact hin_out
    · have hp : cr_out = cr_pos := if_neg hb
      have hn : cr_in = cr_neg := if_neg hb
      rw [← hp, ← hn]; exact ⟨hin_out.2, hin_out.1⟩
  refine ⟨h1_le_s, hlen₁₂, hCat₂, hCat₁, hGerm,
    h_cr, σ_cr, cO, cU, oPosFirst, uPosFirst, hcO_lt, hcU_lt, ?_, ?_, ?_, hEvSync⟩
  · intro r
    obtain ⟨_, _, hcr_eq, hcc_eq, _, _, _, _⟩ := hExt_full r
    refine ⟨?_, ?_, ?_, hcc_eq⟩
    · rw [hcr_eq]
    · rw [hcr_eq]
    · rw [hcr_eq]
  · exact ⟨hpos_sign, hpos_neg_comps.1.1, hpos_neg_comps.1.2⟩
  · exact ⟨hneg_sign, hpos_neg_comps.2.1, hpos_neg_comps.2.2⟩

