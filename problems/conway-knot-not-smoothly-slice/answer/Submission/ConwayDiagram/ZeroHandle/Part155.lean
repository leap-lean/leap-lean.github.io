import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part05

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem torus3_meridian_collar_chart_and_1d_band_traces : ∀ (e_rim : R3 → Torus3) (f_band : ℝ × ℝ → ℝ × ℝ),
      Set.MapsTo e_rim {u : R3 | max (|u 0|) (|u 1|) = 1 ∧ |u 2| ≤ 1 / 2} wtCutTmerModel →
      Set.InjOn e_rim {u : R3 | max (|u 0|) (|u 1|) = 1 ∧ |u 2| ≤ 1 / 2} →
      wtIsValidPAWaistBand2D e_rim f_band →
      ∃ σ₀ : ℝ,
        (σ₀ = 1 ∨ σ₀ = -1) ∧
        (let F_raw : ℝ × ℝ → ℝ × ℝ := fun p => f_band (wt2TauTheta σ₀ p.1, p.2)
         Continuous F_raw ∧
         (∀ θ s : ℝ, F_raw (θ + 1, s) = ((F_raw (θ, s)).1 + 1, (F_raw (θ, s)).2)) ∧
         (∀ p₁ p₂ : ℝ × ℝ,
           p₁.2 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) →
           p₂.2 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) →
           ∀ k n : ℤ,
             F_raw p₁ = ((F_raw p₂).1 + (k : ℝ), (F_raw p₂).2 + (n : ℝ)) →
             p₁ = (p₂.1 + (k : ℝ), p₂.2) ∧ n = 0) ∧
         wt2Is1DPAOn 0 1 (fun θ => F_raw (θ, 0)) ∧
         wt2Is1DPAOn 0 1 (fun θ => F_raw (θ, -1 / 2)) ∧
         wt2Is1DPAOn 0 1 (fun θ => F_raw (θ, 1 / 2)) ∧
         wt2Is1DPAOn (-1 / 2) (1 / 2) (fun s => F_raw (0, s)) ∧
         (∀ (σ₂ : ℝ) (Φ : ℝ × ℝ → ℝ × ℝ),
           (σ₂ = 1 ∨ σ₂ = -1) →
           wt2IsZ2EquivIsotopicToId Φ →
           (∀ θ : ℝ, ∀ z ∈ Set.Icc (1 / 8 : ℝ) (7 / 8), Φ (θ, z) = F_raw (θ, wt2TauS σ₂ z)) →
           ∃ Ψ_col Ψ_col_inv : Torus3 → Torus3,
             ContinuousOn Ψ_col wtCutRcol ∧
             ContinuousOn Ψ_col_inv wtCutRcol ∧
             Set.MapsTo Ψ_col wtCutRcol wtCutRcol ∧
             Set.MapsTo Ψ_col_inv wtCutRcol wtCutRcol ∧
             Set.MapsTo Ψ_col wtCutTmerModel wtCutTmerModel ∧
             Set.MapsTo Ψ_col_inv wtCutTmerModel wtCutTmerModel ∧
             (∀ q ∈ wtCutRcol, Ψ_col_inv (Ψ_col q) = q) ∧
             (∀ q ∈ wtCutRcol, Ψ_col (Ψ_col_inv q) = q) ∧
             (∀ x : R3, x ∈ closedCube3 (1 / 2) → max (|x 0|) (|x 1|) = 1 / 4 →
               Ψ_col (torus3Proj x) = torus3Proj x ∧ Ψ_col_inv (torus3Proj x) = torus3Proj x) ∧
             (∀ x : R3, x ∈ closedCube3 (1 / 2) → max (|x 0|) (|x 1|) = 1 / 8 → 1 / 8 ≤ |x 2| →
               Ψ_col_inv (torus3Proj x) = e_rim (wtP3MapU σ₀ σ₂ x)))) :=
by
  classical
  have hSlice : ∀ (f : ℝ × ℝ → ℝ × ℝ) (bTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
      Continuous f →
      (∀ T ∈ bTris, 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1)) →
      (∀ T ∈ bTris, ∃ A : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ), Set.EqOn f A (triHull2D T)) →
      ∀ (a b : ℝ) (P_a P_b : ℝ × ℝ), a < b →
      segment ℝ P_a P_b ⊆ {p : ℝ × ℝ | ∃ T ∈ bTris, p ∈ triHull2D T} →
      wt2Is1DPAOn a b (fun t =>
        f ((1 - (t - a) / (b - a)) • P_a + ((t - a) / (b - a)) • P_b)) := by
    intro f bTris hCont hDet hAff a b P_a P_b hab hSeg
    have hTri_iff : ∀ T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
        0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
        ∀ p : ℝ × ℝ, p ∈ triHull2D T ↔
          0 ≤ det2D (T.2.1 - T.1) (p - T.1) ∧
          0 ≤ det2D (T.2.2 - T.2.1) (p - T.2.1) ∧
          0 ≤ det2D (T.1 - T.2.2) (p - T.2.2) := by
      rintro ⟨A, B, C⟩ hD p
      have hHalfConv : ∀ e v₀ : ℝ × ℝ, Convex ℝ {q : ℝ × ℝ | 0 ≤ det2D e (q - v₀)} := by
        intro e v₀ x hx y hy α β hα hβ hαβ
        have hlin : det2D e ((α • x + β • y) - v₀) =
            α * det2D e (x - v₀) + β * det2D e (y - v₀) := by
          calc det2D e ((α • x + β • y) - v₀)
              = det2D e ((α • x + β • y) - (α + β) • v₀) := by rw [hαβ, one_smul]
            _ = α * det2D e (x - v₀) + β * det2D e (y - v₀) := by
                dsimp [det2D]; ring
        change 0 ≤ det2D e ((α • x + β • y) - v₀)
        rw [hlin]
        exact add_nonneg (mul_nonneg hα hx) (mul_nonneg hβ hy)
      constructor
      · intro hp
        have hSub1 : ({A, B, C} : Set (ℝ × ℝ)) ⊆ {q | 0 ≤ det2D (B - A) (q - A)} := by
          rintro q (hq | hq | hq) <;> rw [hq]
          · change 0 ≤ det2D (B - A) (A - A); dsimp [det2D]; linarith
          · change 0 ≤ det2D (B - A) (B - A); dsimp [det2D]; linarith
          · change 0 ≤ det2D (B - A) (C - A); exact le_of_lt hD
        have hSub2 : ({A, B, C} : Set (ℝ × ℝ)) ⊆ {q | 0 ≤ det2D (C - B) (q - B)} := by
          rintro q (hq | hq | hq) <;> rw [hq]
          · change 0 ≤ det2D (C - B) (A - B)
            have hEq : det2D (C - B) (A - B) = det2D (B - A) (C - A) := by dsimp [det2D]; ring
            rw [hEq]; exact le_of_lt hD
          · change 0 ≤ det2D (C - B) (B - B); dsimp [det2D]; linarith
          · change 0 ≤ det2D (C - B) (C - B); dsimp [det2D]; linarith
        have hSub3 : ({A, B, C} : Set (ℝ × ℝ)) ⊆ {q | 0 ≤ det2D (A - C) (q - C)} := by
          rintro q (hq | hq | hq) <;> rw [hq]
          · change 0 ≤ det2D (A - C) (A - C); dsimp [det2D]; linarith
          · change 0 ≤ det2D (A - C) (B - C)
            have hEq : det2D (A - C) (B - C) = det2D (B - A) (C - A) := by dsimp [det2D]; ring
            rw [hEq]; exact le_of_lt hD
          · change 0 ≤ det2D (A - C) (C - C); dsimp [det2D]; linarith
        exact ⟨convexHull_min hSub1 (hHalfConv _ _) hp,
               convexHull_min hSub2 (hHalfConv _ _) hp,
               convexHull_min hSub3 (hHalfConv _ _) hp⟩
      · rintro ⟨hh1, hh2, hh3⟩
        let D := det2D (B - A) (C - A)
        have hD_pos : 0 < D := hD
        have hD_ne : D ≠ 0 := ne_of_gt hD_pos
        let w : Fin 3 → ℝ :=
          ![det2D (C - B) (p - B) / D, det2D (A - C) (p - C) / D, det2D (B - A) (p - A) / D]
        let z : Fin 3 → ℝ × ℝ := ![A, B, C]
        have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := by
          intro i _
          fin_cases i
          · exact div_nonneg hh2 (le_of_lt hD_pos)
          · exact div_nonneg hh3 (le_of_lt hD_pos)
          · exact div_nonneg hh1 (le_of_lt hD_pos)
        have hw_sum : ∑ i ∈ (Finset.univ : Finset (Fin 3)), w i = 1 := by
          rw [Fin.sum_univ_three]
          dsimp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          field_simp [hD_ne]
          dsimp [D, det2D]
          ring
        have hz_mem : ∀ i ∈ (Finset.univ : Finset (Fin 3)), z i ∈ ({A, B, C} : Set (ℝ × ℝ)) := by
          intro i _
          fin_cases i <;> simp [z]
        have hcm_mem : (Finset.univ : Finset (Fin 3)).centerMass w z ∈ triHull2D (A, B, C) :=
          Finset.centerMass_mem_convexHull Finset.univ hw0 (by rw [hw_sum]; exact one_pos) hz_mem
        have hcm_eq : (Finset.univ : Finset (Fin 3)).centerMass w z = p := by
          rw [Finset.centerMass_eq_of_sum_1 Finset.univ z hw_sum, Fin.sum_univ_three]
          ext <;> dsimp only [w, z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
            field_simp [hD_ne] <;> dsimp [D, det2D] <;> ring
        rwa [hcm_eq] at hcm_mem

    have hAff_combo : ∀ (A : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ)) (u v : ℝ × ℝ) (α : ℝ),
        A ((1 - α) • u + α • v) = (1 - α) • A u + α • A v := by
      intro A u v α
      have h1 : (1 - α) • u + α • v = α • (v - u) +ᵥ u := by
        rw [vadd_eq_add]; ext <;> simp <;> ring
      have h2 : (1 - α) • A u + α • A v = α • (A v - A u) +ᵥ A u := by
        rw [vadd_eq_add]; ext <;> simp <;> ring
      rw [h1, h2, AffineMap.map_vadd, LinearMap.map_smul]
      have h3 : A.linear (v - u) = A v - A u := by
        have hv : v = (v - u) +ᵥ u := by rw [vadd_eq_add]; abel
        conv_rhs => rw [hv, AffineMap.map_vadd, vadd_eq_add, add_sub_cancel_right]
      rw [h3]

    let L : ℝ → ℝ × ℝ := fun t =>
      (1 - (t - a) / (b - a)) • P_a + ((t - a) / (b - a)) • P_b
    have hba_pos : 0 < b - a := sub_pos.mpr hab
    have hba_ne : b - a ≠ 0 := ne_of_gt hba_pos
    have hCont_L : Continuous L := by
      dsimp [L]
      have hc : Continuous (fun t : ℝ => (t - a) / (b - a)) :=
        (continuous_id.sub continuous_const).div_const (b - a)
      exact ((continuous_const.sub hc).smul continuous_const).add (hc.smul continuous_const)

    let s_edge : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun v₀ v₁ =>
      det2D (v₁ - v₀) (P_b - P_a) / (b - a)
    let c_edge : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun v₀ v₁ =>
      det2D (v₁ - v₀) (P_a - v₀) - a * s_edge v₀ v₁
    have hEdge_lin : ∀ (v₀ v₁ : ℝ × ℝ) (t : ℝ),
        det2D (v₁ - v₀) (L t - v₀) = c_edge v₀ v₁ + s_edge v₀ v₁ * t := by
      intro v₀ v₁ t
      dsimp [L, c_edge, s_edge, det2D]
      field_simp [hba_ne]
      ring

    let allEdges : List ((ℝ × ℝ) × (ℝ × ℝ)) :=
      bTris.flatMap (fun T => [(T.1, T.2.1), (T.2.1, T.2.2), (T.2.2, T.1)])
    let rootList : List ℝ :=
      allEdges.filterMap (fun e =>
        let s₀ := s_edge e.1 e.2
        let r := -c_edge e.1 e.2 / s₀
        if s₀ ≠ 0 ∧ a < r ∧ r < b then some r else none)
    let S_pts : Finset ℝ := insert a (insert b rootList.toFinset)
    let ts : List ℝ := S_pts.sort (· ≤ ·)

    have hS_bounds : ∀ x ∈ S_pts, a ≤ x ∧ x ≤ b := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact ⟨le_rfl, le_of_lt hab⟩
      · rcases Finset.mem_insert.mp hx1 with rfl | hx2
        · exact ⟨le_of_lt hab, le_rfl⟩
        · rcases List.mem_filterMap.mp (List.mem_toFinset.mp hx2) with ⟨e, _, he_eq⟩
          dsimp only at he_eq
          split_ifs at he_eq with hcond
          injection he_eq with hr
          rw [← hr]
          exact ⟨le_of_lt hcond.2.1, le_of_lt hcond.2.2⟩

    have ha_S : a ∈ S_pts := Finset.mem_insert_self a _
    have hb_S : b ∈ S_pts := Finset.mem_insert_of_mem (Finset.mem_insert_self b _)
    have ha_ts : a ∈ ts := (Finset.mem_sort (· ≤ ·)).mpr ha_S
    have hb_ts : b ∈ ts := (Finset.mem_sort (· ≤ ·)).mpr hb_S

    have hpw : List.Pairwise (· < ·) ts := by
      have hle := S_pts.pairwise_sort (· ≤ ·)
      have hnd : List.Pairwise (· ≠ ·) ts := S_pts.sort_nodup (· ≤ ·)
      exact List.Pairwise.imp₂ (fun x y hxy hne => lt_of_le_of_ne hxy hne) hle hnd

    have hlen2 : 2 ≤ ts.length := by
      rcases hts_eq : ts with _ | ⟨x₀, _ | ⟨x₁, tl⟩⟩
      · rw [hts_eq] at ha_ts; cases ha_ts
      · rw [hts_eq] at ha_ts hb_ts
        simp only [List.mem_singleton] at ha_ts hb_ts
        linarith [hab]
      · simp

    have hhead : ts.head? = some a := by
      rcases hts_eq : ts with _ | ⟨hd, tl⟩
      · rw [hts_eq] at ha_ts; cases ha_ts
      · simp only [List.head?_cons, Option.some.injEq]
        have hhd_ts : hd ∈ ts := by rw [hts_eq]; simp
        have hhd_S : hd ∈ S_pts := (Finset.mem_sort (· ≤ ·)).mp hhd_ts
        have ha_le : a ≤ hd := (hS_bounds hd hhd_S).1
        rw [hts_eq] at ha_ts hpw
        rcases List.mem_cons.mp ha_ts with rfl | ha_tl
        · rfl
        · exfalso
          have hlt := (List.pairwise_cons.mp hpw).1 a ha_tl
          linarith

    have hlast : ts.getLast? = some b := by
      have hne : ts ≠ [] := List.ne_nil_of_mem ha_ts
      let lst := ts.getLast hne
      rw [List.getLast?_eq_some_getLast hne, Option.some.injEq]
      have hlst_mem : lst ∈ ts := List.getLast_mem hne
      have hlst_le : lst ≤ b := (hS_bounds lst ((Finset.mem_sort (· ≤ ·)).mp hlst_mem)).2
      have hsplit : ts = ts.dropLast ++ [lst] := (List.dropLast_append_getLast hne).symm
      have hb_mem' : b ∈ ts.dropLast ++ [lst] := hsplit ▸ hb_ts
      have hpw' : List.Pairwise (· < ·) (ts.dropLast ++ [lst]) := hsplit ▸ hpw
      rcases List.mem_append.mp hb_mem' with hb_dl | hb_eq
      · exfalso
        have hlt := (List.pairwise_append.mp hpw').2.2 b hb_dl lst (List.mem_singleton_self lst)
        linarith
      · exact (List.mem_singleton.mp hb_eq).symm

    refine ⟨(hCont.comp hCont_L).continuousOn, ts, hlen2, hpw, hhead, hlast, ?_⟩
    intro i hi
    dsimp only
    intro α hα
    let t₀ := ts[i]'(Nat.lt_of_succ_lt hi)
    let t₁ := ts[i + 1]'hi
    have ht0_lt_t1 : t₀ < t₁ := List.pairwise_iff_getElem.mp hpw i (i + 1)
      (Nat.lt_of_succ_lt hi) hi (Nat.lt_succ_self i)
    have ht0_bds : a ≤ t₀ ∧ t₀ ≤ b :=
      hS_bounds t₀ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))
    have ht1_bds : a ≤ t₁ ∧ t₁ ≤ b :=
      hS_bounds t₁ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))

    have hNo_root_in : ∀ x ∈ S_pts, ¬ (t₀ < x ∧ x < t₁) := by
      intro x hx ⟨h1, h2⟩
      have hx_ts : x ∈ ts := (Finset.mem_sort (· ≤ ·)).mpr hx
      obtain ⟨k, hk, hxk⟩ := List.mem_iff_getElem.mp hx_ts
      by_cases hki : k ≤ i
      · rcases eq_or_lt_of_le hki with rfl | hk_lt
        · change ts[k] < x at h1; rw [hxk] at h1; exact lt_irrefl x h1
        · have hlt := List.pairwise_iff_getElem.mp hpw k i hk (Nat.lt_of_succ_lt hi) hk_lt
          rw [hxk] at hlt; linarith
      · have hik : i + 1 ≤ k := by omega
        rcases eq_or_lt_of_le hik with rfl | hk_gt
        · change x < ts[i + 1] at h2; rw [← hxk] at h2; exact lt_irrefl _ h2
        · have hlt := List.pairwise_iff_getElem.mp hpw (i + 1) k hi hk hk_gt
          rw [hxk] at hlt; linarith

    let t_m : ℝ := (t₀ + t₁) / 2
    have htm_in : t₀ < t_m ∧ t_m < t₁ := ⟨by dsimp [t_m]; linarith, by dsimp [t_m]; linarith⟩
    have hL_in_seg : ∀ t ∈ Set.Icc a b, L t ∈ segment ℝ P_a P_b := by
      rintro t ⟨hta, htb⟩
      rw [segment_eq_image]
      refine ⟨(t - a) / (b - a), ⟨div_nonneg (sub_nonneg.mpr hta) (le_of_lt hba_pos),
        (div_le_one hba_pos).mpr (sub_le_sub_right htb a)⟩, rfl⟩
    have htm_ab : t_m ∈ Set.Icc a b := ⟨by linarith [ht0_bds.1, htm_in.1], by linarith [ht1_bds.2, htm_in.2]⟩
    obtain ⟨T_i, hTi_mem, hLtm_hull⟩ := hSeg (hL_in_seg t_m htm_ab)
    have hDi : 0 < det2D (T_i.2.1 - T_i.1) (T_i.2.2 - T_i.1) := hDet T_i hTi_mem

    have hEdge_stay : ∀ v₀ v₁ : ℝ × ℝ,
        (v₀, v₁) ∈ ([(T_i.1, T_i.2.1), (T_i.2.1, T_i.2.2), (T_i.2.2, T_i.1)] :
          List ((ℝ × ℝ) × (ℝ × ℝ))) →
        0 ≤ det2D (v₁ - v₀) (L t_m - v₀) →
        ∀ t ∈ Set.Icc t₀ t₁, 0 ≤ det2D (v₁ - v₀) (L t - v₀) := by
      intro v₀ v₁ he_mem h_mid t ⟨ht_lo, ht_hi⟩
      rw [hEdge_lin] at h_mid ⊢
      let s₀ := s_edge v₀ v₁
      let c₀ := c_edge v₀ v₁
      change 0 ≤ c₀ + s₀ * t_m at h_mid
      change 0 ≤ c₀ + s₀ * t
      rcases lt_trichotomy s₀ 0 with hs_neg | hs_zero | hs_pos
      · have hs_ne : s₀ ≠ 0 := ne_of_lt hs_neg
        let r := -c₀ / s₀
        have hr_not_in : ¬ (t₀ < r ∧ r < t₁) := by
          rintro ⟨hr0, hr1⟩
          have hr_ab : a < r ∧ r < b := ⟨lt_of_le_of_lt ht0_bds.1 hr0, lt_of_lt_of_le hr1 ht1_bds.2⟩
          have he_all : (v₀, v₁) ∈ allEdges := List.mem_flatMap.mpr ⟨T_i, hTi_mem, he_mem⟩
          have hr_list : r ∈ rootList := List.mem_filterMap.mpr ⟨(v₀, v₁), he_all, by
            dsimp only [s₀, c₀, r]
            rw [if_pos ⟨hs_ne, hr_ab.1, hr_ab.2⟩]⟩
          exact hNo_root_in r (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (List.mem_toFinset.mpr hr_list))) ⟨hr0, hr1⟩
        have htm_le_r : t_m ≤ r := by
          have hpos_neg : 0 < -s₀ := neg_pos.mpr hs_neg
          have h1 : t_m * (-s₀) ≤ c₀ := by linarith
          have h2 : t_m ≤ c₀ / (-s₀) := (le_div_iff₀ hpos_neg).mpr h1
          have h3 : c₀ / (-s₀) = r := by dsimp [r]; ring
          linarith
        have ht1_le_r : t₁ ≤ r := by
          by_contra hlt; push_neg at hlt
          exact hr_not_in ⟨lt_of_lt_of_le htm_in.1 htm_le_r, hlt⟩
        have hcr : c₀ = -s₀ * r := by dsimp [r]; field_simp [hs_ne]
        nlinarith
      · rw [hs_zero, zero_mul] at h_mid ⊢
        exact h_mid
      · have hs_ne : s₀ ≠ 0 := ne_of_gt hs_pos
        let r := -c₀ / s₀
        have hr_not_in : ¬ (t₀ < r ∧ r < t₁) := by
          rintro ⟨hr0, hr1⟩
          have hr_ab : a < r ∧ r < b := ⟨lt_of_le_of_lt ht0_bds.1 hr0, lt_of_lt_of_le hr1 ht1_bds.2⟩
          have he_all : (v₀, v₁) ∈ allEdges := List.mem_flatMap.mpr ⟨T_i, hTi_mem, he_mem⟩
          have hr_list : r ∈ rootList := List.mem_filterMap.mpr ⟨(v₀, v₁), he_all, by
            dsimp only [s₀, c₀, r]
            rw [if_pos ⟨hs_ne, hr_ab.1, hr_ab.2⟩]⟩
          exact hNo_root_in r (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (List.mem_toFinset.mpr hr_list))) ⟨hr0, hr1⟩
        have hr_le_tm : r ≤ t_m := by
          dsimp [r]
          exact (div_le_iff₀ hs_pos).mpr (by linarith)
        have hr_le_t0 : r ≤ t₀ := by
          by_contra hgt; push_neg at hgt
          exact hr_not_in ⟨hgt, lt_of_le_of_lt hr_le_tm htm_in.2⟩
        have hcr : c₀ = -s₀ * r := by dsimp [r]; field_simp [hs_ne]
        nlinarith

    obtain ⟨hm1, hm2, hm3⟩ := (hTri_iff T_i hDi (L t_m)).mp hLtm_hull
    have hSub_hull : ∀ t ∈ Set.Icc t₀ t₁, L t ∈ triHull2D T_i := fun t ht =>
      (hTri_iff T_i hDi (L t)).mpr
        ⟨hEdge_stay T_i.1 T_i.2.1 (by simp) hm1 t ht,
         hEdge_stay T_i.2.1 T_i.2.2 (by simp) hm2 t ht,
         hEdge_stay T_i.2.2 T_i.1 (by simp) hm3 t ht⟩

    obtain ⟨A_i, hEq_Ai⟩ := hAff T_i hTi_mem
    have ht0_in : t₀ ∈ Set.Icc t₀ t₁ := ⟨le_rfl, le_of_lt ht0_lt_t1⟩
    have ht1_in : t₁ ∈ Set.Icc t₀ t₁ := ⟨le_of_lt ht0_lt_t1, le_rfl⟩
    let t_α := (1 - α) * t₀ + α * t₁
    have htα_in : t_α ∈ Set.Icc t₀ t₁ := by
      rcases hα with ⟨hα0, hα1⟩
      have h1 : 0 ≤ 1 - α := by linarith
      exact ⟨by dsimp [t_α]; nlinarith, by dsimp [t_α]; nlinarith⟩
    have hL_combo : L t_α = (1 - α) • L t₀ + α • L t₁ := by
      ext <;> dsimp [L, t_α] <;> field_simp [hba_ne] <;> ring
    change f (L t_α) = (1 - α) • f (L t₀) + α • f (L t₁)
    rw [hEq_Ai (htα_in |> hSub_hull t_α), hEq_Ai (hSub_hull t₀ ht0_in),
        hEq_Ai (hSub_hull t₁ ht1_in), hL_combo, hAff_combo]

  have hChart :
      (∀ u : ℝ, sqPerimParam 1 (8 * (u + 1)) = sqPerimParam 1 (8 * u)) ∧
      (∀ (p : ℝ × ℝ) (k : ℤ), wtMerTorusProj (p.1 + (k : ℝ), p.2) = wtMerTorusProj p) ∧
      ∃ (e_col : ℝ × wtTorus2 → Torus3) (r_inv : Torus3 → ℝ) (q_inv : Torus3 → wtTorus2),
        ContinuousOn e_col (Set.Icc (1 / 8 : ℝ) (1 / 4) ×ˢ Set.univ) ∧
        ContinuousOn r_inv wtCutRcol ∧
        ContinuousOn q_inv wtCutRcol ∧
        Set.MapsTo e_col (Set.Icc (1 / 8 : ℝ) (1 / 4) ×ˢ Set.univ) wtCutRcol ∧
        Set.MapsTo r_inv wtCutRcol (Set.Icc (1 / 8 : ℝ) (1 / 4)) ∧
        (∀ r ∈ Set.Icc (1 / 8 : ℝ) (1 / 4), ∀ q : wtTorus2,
          r_inv (e_col (r, q)) = r ∧ q_inv (e_col (r, q)) = q) ∧
        (∀ p ∈ wtCutRcol, e_col (r_inv p, q_inv p) = p) ∧
        (∀ q : wtTorus2, e_col (1 / 8, q) ∈ wtCutTmerModel) ∧
        (∀ p ∈ wtCutTmerModel, p ∈ wtCutRcol ∧ r_inv p = 1 / 8) ∧
        (∀ x : R3, x ∈ closedCube3 (1 / 2) → max (|x 0|) (|x 1|) = 1 / 4 →
          torus3Proj x ∈ wtCutRcol ∧ r_inv (torus3Proj x) = 1 / 4) ∧
        (∀ p : ℝ × ℝ,
          e_col (1 / 8, (QuotientAddGroup.mk p.1, QuotientAddGroup.mk p.2)) = wtMerTorusProj p) ∧
        (∀ (σ₀ σ₂ : ℝ) (x : R3),
          (σ₀ = 1 ∨ σ₀ = -1) → (σ₂ = 1 ∨ σ₂ = -1) →
          x ∈ closedCube3 (1 / 2) → max (|x 0|) (|x 1|) = 1 / 8 → 1 / 8 ≤ |x 2| →
          ∃ θ : ℝ, ∃ z ∈ Set.Icc (1 / 8 : ℝ) (7 / 8),
            torus3Proj x = wtMerTorusProj (θ, z) ∧
            wt2TauS σ₂ z ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ∧
            BraidClosure.mkR3 (sqPerimParam 1 (8 * wt2TauTheta σ₀ θ)).1
                 (sqPerimParam 1 (8 * wt2TauTheta σ₀ θ)).2
                 (wt2TauS σ₂ z) = wtP3MapU σ₀ σ₂ x) := by
    haveI : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
    let q1 : ℝ → AddCircle (1 : ℝ) := QuotientAddGroup.mk
    have hCont_q1 : Continuous q1 := continuous_quot_mk
    have hq1_zero_iff : ∀ a : ℝ, q1 a = 0 ↔ ∃ k : ℤ, (k : ℝ) = a := by
      intro a; rw [AddCircle.coe_eq_zero_iff (1 : ℝ)]; simp
    have hq1_int : ∀ k : ℤ, q1 (k : ℝ) = 0 := fun k => (hq1_zero_iff (k : ℝ)).mpr ⟨k, rfl⟩
    have hq1_sub_int : ∀ (a : ℝ) (k : ℤ), q1 (a - (k : ℝ)) = q1 a := by
      intro a k
      change QuotientAddGroup.mk (a - (k : ℝ)) = QuotientAddGroup.mk a
      rw [QuotientAddGroup.mk_sub, show (QuotientAddGroup.mk (k : ℝ) : AddCircle (1 : ℝ)) = 0
        from hq1_int k, sub_zero]
    have hmk0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := fun _ _ _ => rfl
    have hmk1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := fun _ _ _ => rfl
    have hmk2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := fun _ _ _ => rfl
    have hFin3 : ∀ {P : Fin 3 → Prop}, P 0 → P 1 → P 2 → ∀ i : Fin 3, P i := by
      intro P h0 h1 h2 i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2

    have hFloor_add_int : ∀ (x : ℝ) (k : ℤ), Int.floor (x + (k : ℝ)) = Int.floor x + k := by
      intro x k
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x]

    have hSqPer_gen : ∀ (r s : ℝ) (k : ℤ), 0 < r →
        sqPerimParam r (s + 8 * r * (k : ℝ)) = sqPerimParam r s := by
      intro r s k hr
      have hr_nle : ¬ (r ≤ 0) := not_le.mpr hr
      have hp_ne : 8 * r ≠ 0 := by linarith
      have hdiv : (s + 8 * r * (k : ℝ)) / (8 * r) = s / (8 * r) + (k : ℝ) := by
        field_simp [hp_ne]
      have hu_eq : (s + 8 * r * (k : ℝ)) - 8 * r * (Int.floor ((s + 8 * r * (k : ℝ)) / (8 * r)) : ℝ) =
          s - 8 * r * (Int.floor (s / (8 * r)) : ℝ) := by
        rw [hdiv, hFloor_add_int]
        push_cast
        ring
      unfold sqPerimParam
      simp only [hr_nle, ↓reduceIte, hu_eq]

    have hSqPer1_int : ∀ (u : ℝ) (k : ℤ), sqPerimParam 1 (8 * (u + (k : ℝ))) = sqPerimParam 1 (8 * u) := by
      intro u k
      have h1 : 8 * (u + (k : ℝ)) = 8 * u + 8 * 1 * (k : ℝ) := by ring
      rw [h1]
      exact hSqPer_gen 1 (8 * u) k one_pos

    have hSqPer1 : ∀ u : ℝ, sqPerimParam 1 (8 * (u + 1)) = sqPerimParam 1 (8 * u) := by
      intro u
      simpa using hSqPer1_int u 1

    have hMerPer : ∀ (p : ℝ × ℝ) (k : ℤ), wtMerTorusProj (p.1 + (k : ℝ), p.2) = wtMerTorusProj p := by
      intro p k
      have h1 : sqPerimParam (1 / 8) (p.1 + (k : ℝ)) = sqPerimParam (1 / 8) p.1 := by
        have heq : p.1 + (k : ℝ) = p.1 + 8 * (1 / 8 : ℝ) * (k : ℝ) := by ring
        rw [heq]
        exact hSqPer_gen (1 / 8) p.1 k (by norm_num)
      dsimp [wtMerTorusProj]
      rw [h1]

    have hSqScale : ∀ s : ℝ,
        sqPerimParam (1 / 8) s =
          ((1 / 8 : ℝ) * (sqPerimParam 1 (8 * s)).1, (1 / 8 : ℝ) * (sqPerimParam 1 (8 * s)).2) := by
      intro s
      have h18_nle : ¬ ((1 / 8 : ℝ) ≤ 0) := by norm_num
      have h1_nle : ¬ ((1 : ℝ) ≤ 0) := by norm_num
      have hd18 : (8 : ℝ) * (1 / 8) = 1 := by norm_num
      have hd8 : (8 * s) / (8 * (1 : ℝ)) = s := by ring
      let u := s - (Int.floor s : ℝ)
      have hu18 : s - (8 * (1 / 8 : ℝ)) * (Int.floor (s / (8 * (1 / 8 : ℝ))) : ℝ) = u := by
        rw [hd18, div_one, one_mul]
      have hu1 : 8 * s - (8 * (1 : ℝ)) * (Int.floor ((8 * s) / (8 * (1 : ℝ))) : ℝ) = 8 * u := by
        rw [hd8]; dsimp only [u]; ring
      unfold sqPerimParam
      simp only [h18_nle, h1_nle, ↓reduceIte, hu18, hu1]
      by_cases hc1 : u < 1 / 4
      · have hc1' : 8 * u < 2 * 1 := by linarith
        have hc1'' : u < 2 * (1 / 8 : ℝ) := by linarith
        simp only [hc1'', hc1', ↓reduceIte]; ext <;> dsimp <;> ring
      · have hnc1' : ¬ (8 * u < 2 * 1) := by linarith
        have hnc1'' : ¬ (u < 2 * (1 / 8 : ℝ)) := by linarith
        by_cases hc2 : u < 1 / 2
        · have hc2' : 8 * u < 4 * 1 := by linarith
          have hc2'' : u < 4 * (1 / 8 : ℝ) := by linarith
          simp only [hnc1'', hnc1', hc2'', hc2', ↓reduceIte]; ext <;> dsimp <;> ring
        · have hnc2' : ¬ (8 * u < 4 * 1) := by linarith
          have hnc2'' : ¬ (u < 4 * (1 / 8 : ℝ)) := by linarith
          by_cases hc3 : u < 3 / 4
          · have hc3' : 8 * u < 6 * 1 := by linarith
            have hc3'' : u < 6 * (1 / 8 : ℝ) := by linarith
            simp only [hnc1'', hnc1', hnc2'', hnc2', hc3'', hc3', ↓reduceIte]; ext <;> dsimp <;> ring
          · have hnc3' : ¬ (8 * u < 6 * 1) := by linarith
            have hnc3'' : ¬ (u < 6 * (1 / 8 : ℝ)) := by linarith
            simp only [hnc1'', hnc1', hnc2'', hnc2', hnc3'', hnc3', ↓reduceIte]; ext <;> dsimp <;> ring

    have hSq1_Ico : ∀ u ∈ Set.Ico (0 : ℝ) 8,
        sqPerimParam 1 u =
          if u < 2 then (1, -1 + u)
          else if u < 4 then (3 - u, 1)
          else if u < 6 then (-1, 5 - u)
          else (-7 + u, -1) := by
      rintro u ⟨hu0, hu8⟩
      have hfl : Int.floor (u / 8) = 0 := by
        rw [Int.floor_eq_iff]; simp; constructor <;> linarith
      unfold sqPerimParam
      have h1 : ¬ ((1 : ℝ) ≤ 0) := by norm_num
      simp only [h1, ↓reduceIte, mul_one, hfl, Int.cast_zero, mul_zero, sub_zero]

    let g_perim : ℝ → ℝ × ℝ := fun s =>
      (max (-1) (min 1 (8 * |s - 5 / 8| - 2)),
       max (-1) (min 1 (2 - 8 * |s - 3 / 8|)))
    have hCont_gperim : Continuous g_perim := by
      refine (continuous_const.max (continuous_const.min
        ((continuous_const.mul (continuous_id.sub continuous_const).abs).sub continuous_const))).prodMk ?_
      exact continuous_const.max (continuous_const.min
        (continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const).abs)))

    have hEq_gperim : ∀ s ∈ Set.Icc (0 : ℝ) 1, sqPerimParam 1 (8 * s) = g_perim s := by
      rintro s ⟨hs0, hs1⟩
      rcases eq_or_lt_of_le hs1 with rfl | hs_lt
      · unfold sqPerimParam
        have hfl : Int.floor ((8 * (1 : ℝ)) / (8 * (1 : ℝ))) = 1 := by norm_num
        simp only [show ¬ ((1 : ℝ) ≤ 0) by norm_num, ↓reduceIte, hfl]
        dsimp [g_perim]
        norm_num
      · rw [hSq1_Ico (8 * s) ⟨by linarith, by linarith⟩]
        dsimp [g_perim]
        by_cases hc1 : 8 * s < 2
        · simp only [hc1, ↓reduceIte]
          have ha1 : |s - 5 / 8| = 5 / 8 - s := by
            rw [abs_of_nonpos (by linarith)]; ring
          have ha2 : |s - 3 / 8| = 3 / 8 - s := by
            rw [abs_of_nonpos (by linarith)]; ring
          rw [ha1, ha2]
          have hm1 : min 1 (8 * (5 / 8 - s) - 2) = 1 := min_eq_left (by linarith)
          have hm2 : min 1 (2 - 8 * (3 / 8 - s)) = -1 + 8 * s := by
            rw [min_eq_right (by linarith)]; ring
          rw [hm1, hm2, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1), max_eq_right (by linarith)]
        · simp only [hc1, ↓reduceIte]
          by_cases hc2 : 8 * s < 4
          · simp only [hc2, ↓reduceIte]
            have ha1 : |s - 5 / 8| = 5 / 8 - s := by
              rw [abs_of_nonpos (by linarith)]; ring
            rw [ha1]
            have hm1 : min 1 (8 * (5 / 8 - s) - 2) = 3 - 8 * s := by
              rw [min_eq_right (by linarith)]; ring
            have hb2 : |s - 3 / 8| ≤ 1 / 8 := abs_le.mpr ⟨by linarith, by linarith⟩
            have hm2 : min 1 (2 - 8 * |s - 3 / 8|) = 1 := min_eq_left (by linarith [hb2])
            rw [hm1, hm2, max_eq_right (by linarith), max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
          · simp only [hc2, ↓reduceIte]
            by_cases hc3 : 8 * s < 6
            · simp only [hc3, ↓reduceIte]
              have ha2 : |s - 3 / 8| = s - 3 / 8 := abs_of_nonneg (by linarith)
              rw [ha2]
              have hb1 : |s - 5 / 8| ≤ 1 / 8 := abs_le.mpr ⟨by linarith, by linarith⟩
              have hle1 : 8 * |s - 5 / 8| - 2 ≤ -1 := by linarith [hb1]
              have hm1 : max (-1) (min 1 (8 * |s - 5 / 8| - 2)) = -1 :=
                max_eq_left (le_trans (min_le_right _ _) hle1)
              have hm2 : min 1 (2 - 8 * (s - 3 / 8)) = 5 - 8 * s := by
                rw [min_eq_right (by linarith)]; ring
              rw [hm1, hm2, max_eq_right (by linarith)]
            · simp only [hc3, ↓reduceIte]
              have ha1 : |s - 5 / 8| = s - 5 / 8 := abs_of_nonneg (by linarith)
              have ha2 : |s - 3 / 8| = s - 3 / 8 := abs_of_nonneg (by linarith)
              rw [ha1, ha2]
              have hm1 : min 1 (8 * (s - 5 / 8) - 2) = -7 + 8 * s := by
                rw [min_eq_right (by linarith)]; ring
              have hm2 : max (-1) (min 1 (2 - 8 * (s - 3 / 8))) = -1 :=
                max_eq_left (le_trans (min_le_right _ _) (by linarith))
              rw [hm1, hm2, max_eq_right (by linarith)]

    have hCont_sqCircle : Continuous sqCircleMap := by
      unfold sqCircleMap
      refine AddCircle.liftIco_zero_continuous ?_ ?_
      · rw [hEq_gperim 0 ⟨le_rfl, zero_le_one⟩, hEq_gperim 1 ⟨zero_le_one, le_rfl⟩]
        dsimp [g_perim]; norm_num
      · exact hCont_gperim.continuousOn.congr (fun s hs => hEq_gperim s hs)

    have hSqCircle_coe : ∀ s : ℝ, sqCircleMap (q1 s) = sqPerimParam 1 (8 * s) := by
      intro s
      let m : ℤ := Int.floor s
      let r₀ : ℝ := s - (m : ℝ)
      have hr₀ : r₀ ∈ Set.Ico (0 : ℝ) 1 :=
        ⟨by dsimp only [r₀, m]; linarith [Int.floor_le s],
         by dsimp only [r₀, m]; linarith [Int.lt_floor_add_one s]⟩
      have hq_eq : q1 s = q1 r₀ := (hq1_sub_int s m).symm
      rw [hq_eq]
      have happ : sqCircleMap (q1 r₀) = sqPerimParam 1 (8 * r₀) := by
        unfold sqCircleMap
        exact AddCircle.liftIco_zero_coe_apply (p := (1 : ℝ))
          (f := fun t : ℝ => sqPerimParam 1 (8 * t)) hr₀
      rw [happ]
      have hs_eq : s = r₀ + (m : ℝ) := by dsimp [r₀]; ring
      conv_rhs => rw [hs_eq, hSqPer1_int r₀ m]

    have hCoord_of_param : ∀ u ∈ Set.Ico (0 : ℝ) 8,
        let w := sqPerimParam 1 u
        max (|w.1|) (|w.2|) = 1 ∧ (sqPerimCoord w.1 w.2).2 = u := by
      rintro u ⟨hu0, hu8⟩
      dsimp only
      rw [hSq1_Ico u ⟨hu0, hu8⟩]
      by_cases hc1 : u < 2
      · simp only [hc1, ↓reduceIte]
        have hmax : max (|(1 : ℝ)|) (|-1 + u|) = 1 := by
          rw [abs_of_pos one_pos]
          exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
        refine ⟨hmax, ?_⟩
        unfold sqPerimCoord
        simp only [hmax, one_ne_zero, ↓reduceIte, show -1 + u < 1 by linarith, and_self]
        ring
      · simp only [hc1, ↓reduceIte]
        by_cases hc2 : u < 4
        · simp only [hc2, ↓reduceIte]
          have hmax : max (|3 - u|) (|(1 : ℝ)|) = 1 := by
            rw [abs_of_pos one_pos]
            exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)
          refine ⟨hmax, ?_⟩
          unfold sqPerimCoord
          have hnb1 : ¬ (3 - u = 1 ∧ (1 : ℝ) < 1) := fun h => lt_irrefl 1 h.2
          simp only [hmax, one_ne_zero, hnb1, ↓reduceIte, show (-1 : ℝ) < 3 - u by linarith, and_self]
          ring
        · simp only [hc2, ↓reduceIte]
          by_cases hc3 : u < 6
          · simp only [hc3, ↓reduceIte]
            have hmax : max (|(-1 : ℝ)|) (|5 - u|) = 1 := by
              rw [abs_neg, abs_one]
              exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
            refine ⟨hmax, ?_⟩
            unfold sqPerimCoord
            have hnb1 : ¬ ((-1 : ℝ) = 1 ∧ 5 - u < 1) := by norm_num
            have hnb2 : ¬ (5 - u = 1 ∧ (-1 : ℝ) < -1) := fun h => lt_irrefl (-1) h.2
            simp only [hmax, one_ne_zero, hnb1, hnb2, ↓reduceIte,
              show (-1 : ℝ) < 5 - u by linarith, and_self]
            ring
          · simp only [hc3, ↓reduceIte]
            have hmax : max (|-7 + u|) (|(-1 : ℝ)|) = 1 := by
              rw [abs_neg, abs_one]
              exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)
            refine ⟨hmax, ?_⟩
            unfold sqPerimCoord
            have hnb1 : ¬ (-7 + u = 1 ∧ (-1 : ℝ) < 1) := by intro h; linarith
            have hnb2 : ¬ ((-1 : ℝ) = 1 ∧ -1 < -7 + u) := by norm_num
            have hnb3 : ¬ (-7 + u = -1 ∧ (-1 : ℝ) < -1) := fun h => lt_irrefl (-1) h.2
            simp only [hmax, one_ne_zero, hnb1, hnb2, hnb3, ↓reduceIte]
            ring

    have hParam_of_coord : ∀ w : ℝ × ℝ, max (|w.1|) (|w.2|) = 1 →
        sqPerimParam 1 (sqPerimCoord w.1 w.2).2 = w := by
      intro w hmax
      have hw1_le : |w.1| ≤ 1 := le_trans (le_max_left _ _) (le_of_eq hmax)
      have hw2_le : |w.2| ≤ 1 := le_trans (le_max_right _ _) (le_of_eq hmax)
      rcases abs_le.mp hw1_le with ⟨hw1a, hw1b⟩
      rcases abs_le.mp hw2_le with ⟨hw2a, hw2b⟩
      unfold sqPerimCoord
      simp only [hmax, one_ne_zero, ↓reduceIte, mul_one]
      by_cases hb1 : w.1 = 1 ∧ w.2 < 1
      · rw [if_pos hb1]
        dsimp only
        rw [hSq1_Ico (1 + w.2) ⟨by linarith, by linarith⟩,
            if_pos (show 1 + w.2 < 2 by linarith)]
        ext <;> dsimp <;> linarith [hb1.1]
      · rw [if_neg hb1]
        by_cases hb2 : w.2 = 1 ∧ -1 < w.1
        · rw [if_pos hb2]
          dsimp only
          rw [hSq1_Ico (3 - w.1) ⟨by linarith, by linarith⟩,
              if_neg (show ¬ (3 - w.1 < 2) by linarith),
              if_pos (show 3 - w.1 < 4 by linarith)]
          ext <;> dsimp <;> linarith [hb2.1]
        · rw [if_neg hb2]
          by_cases hb3 : w.1 = -1 ∧ -1 < w.2
          · rw [if_pos hb3]
            dsimp only
            rw [hSq1_Ico (5 - w.2) ⟨by linarith, by linarith⟩,
                if_neg (show ¬ (5 - w.2 < 2) by linarith),
                if_neg (show ¬ (5 - w.2 < 4) by linarith),
                if_pos (show 5 - w.2 < 6 by linarith)]
            ext <;> dsimp <;> linarith [hb3.1]
          · rw [if_neg hb3]
            dsimp only
            have hw_south : w.2 = -1 ∧ w.1 < 1 := by
              have hor : |w.1| = 1 ∨ |w.2| = 1 := by
                rcases max_choice (|w.1|) (|w.2|) with h | h <;> [left; right] <;> linarith
              rcases hor with hw1_eq | hw2_eq
              · rcases (abs_eq zero_le_one).mp hw1_eq with h1 | h1
                · have hw2_eq1 : w.2 = 1 := by
                    by_contra hne; exact hb1 ⟨h1, lt_of_le_of_ne hw2b hne⟩
                  exact False.elim (hb2 ⟨hw2_eq1, by linarith⟩)
                · have hw2_eqm1 : w.2 = -1 := by
                    by_contra hne; exact hb3 ⟨h1, lt_of_le_of_ne hw2a (Ne.symm hne)⟩
                  exact ⟨hw2_eqm1, by linarith⟩
              · rcases (abs_eq zero_le_one).mp hw2_eq with h2 | h2
                · have hw1_eqm1 : w.1 = -1 := by
                    by_contra hne; exact hb2 ⟨h2, lt_of_le_of_ne hw1a (Ne.symm hne)⟩
                  exact False.elim (hb3 ⟨hw1_eqm1, by linarith⟩)
                · refine ⟨h2, ?_⟩
                  by_contra hge; push_neg at hge
                  exact hb1 ⟨le_antisymm hw1b hge, by linarith⟩
            rw [hSq1_Ico (7 + w.1) ⟨by linarith, by linarith [hw_south.2]⟩,
                if_neg (show ¬ (7 + w.1 < 2) by linarith),
                if_neg (show ¬ (7 + w.1 < 4) by linarith),
                if_neg (show ¬ (7 + w.1 < 6) by linarith)]
            ext <;> dsimp <;> linarith [hw_south.1]

    have hSqCircle_left : ∀ q : AddCircle (1 : ℝ),
        max (|(sqCircleMap q).1|) (|(sqCircleMap q).2|) = 1 ∧
        sqCircleInv (sqCircleMap q) = q := by
      intro q
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q
      let m : ℤ := Int.floor a
      let r₀ : ℝ := a - (m : ℝ)
      have hr₀ : r₀ ∈ Set.Ico (0 : ℝ) 1 :=
        ⟨by dsimp only [r₀, m]; linarith [Int.floor_le a],
         by dsimp only [r₀, m]; linarith [Int.lt_floor_add_one a]⟩
      have hq_eq : (QuotientAddGroup.mk a : AddCircle (1 : ℝ)) = q1 r₀ :=
        (hq1_sub_int a m).symm
      rw [hq_eq, hSqCircle_coe r₀]
      obtain ⟨hm, hc⟩ := hCoord_of_param (8 * r₀) ⟨by linarith [hr₀.1], by linarith [hr₀.2]⟩
      refine ⟨hm, ?_⟩
      unfold sqCircleInv
      rw [hc, show 8 * r₀ / 8 = r₀ by ring]

    have hSqCircle_right : ∀ w : ℝ × ℝ, max (|w.1|) (|w.2|) = 1 →
        sqCircleMap (sqCircleInv w) = w := by
      intro w hmax
      unfold sqCircleInv
      change sqCircleMap (q1 ((sqPerimCoord w.1 w.2).2 / 8)) = w
      rw [hSqCircle_coe, show 8 * ((sqPerimCoord w.1 w.2).2 / 8) = (sqPerimCoord w.1 w.2).2 by ring]
      exact hParam_of_coord w hmax

    have hSqRefl : ∀ (σ₀ θ : ℝ), (σ₀ = 1 ∨ σ₀ = -1) →
        sqPerimParam 1 (8 * wt2TauTheta σ₀ θ) =
          (σ₀ * (sqPerimParam 1 (8 * θ)).1, (sqPerimParam 1 (8 * θ)).2) := by
      intro σ₀ θ hσ₀
      rcases hσ₀ with rfl | rfl
      · unfold wt2TauTheta
        rw [if_pos zero_le_one]
        ext <;> simp
      · unfold wt2TauTheta
        rw [if_neg (by norm_num : ¬ (0 ≤ (-1 : ℝ)))]
        let m : ℤ := Int.floor θ
        let θ₀ : ℝ := θ - (m : ℝ)
        have hθ₀ : θ₀ ∈ Set.Ico (0 : ℝ) 1 :=
          ⟨by dsimp only [θ₀, m]; linarith [Int.floor_le θ],
           by dsimp only [θ₀, m]; linarith [Int.lt_floor_add_one θ]⟩
        have hθ_eq : θ = θ₀ + (m : ℝ) := by dsimp only [θ₀]; ring
        have h34_eq : 3 / 4 - θ = (3 / 4 - θ₀) + ((-m : ℤ) : ℝ) := by
          push_cast; dsimp only [θ₀]; ring
        rw [h34_eq, hSqPer1_int (3 / 4 - θ₀) (-m), hθ_eq, hSqPer1_int θ₀ m]
        let u : ℝ := 8 * θ₀
        have hu : u ∈ Set.Ico (0 : ℝ) 8 :=
          ⟨by dsimp only [u]; linarith [hθ₀.1], by dsimp only [u]; linarith [hθ₀.2]⟩
        have h8_lhs : 8 * (3 / 4 - θ₀) = 6 - u := by dsimp only [u]; ring
        change sqPerimParam 1 (8 * (3 / 4 - θ₀)) =
          ((-1 : ℝ) * (sqPerimParam 1 u).1, (sqPerimParam 1 u).2)
        rw [h8_lhs, hSq1_Ico u hu]
        by_cases hle6 : u ≤ 6
        · rw [hSq1_Ico (6 - u) ⟨by linarith, by linarith [hu.1]⟩]
          rcases eq_or_lt_of_le hu.1 with hu_eq0 | hu_pos
          · rw [← hu_eq0]; norm_num
          · by_cases hc1 : u < 2
            · simp only [hc1, show ¬ (6 - u < 2) by linarith, show ¬ (6 - u < 4) by linarith,
                show 6 - u < 6 by linarith, ↓reduceIte]
              ext <;> dsimp <;> ring
            · rcases eq_or_lt_of_le (not_lt.mp hc1) with hu_eq2 | hu_gt2
              · rw [← hu_eq2]; norm_num
              · by_cases hc2 : u < 4
                · simp only [hc1, hc2, show ¬ (6 - u < 2) by linarith,
                    show 6 - u < 4 by linarith, ↓reduceIte]
                  ext <;> dsimp <;> ring
                · rcases eq_or_lt_of_le (not_lt.mp hc2) with hu_eq4 | hu_gt4
                  · rw [← hu_eq4]; norm_num
                  · rcases eq_or_lt_of_le hle6 with hu_eq6 | hu_lt6
                    · rw [hu_eq6]; norm_num
                    · simp only [hc1, hc2, hu_lt6, show 6 - u < 2 by linarith, ↓reduceIte]
                      ext <;> dsimp <;> ring
        · push_neg at hle6
          have hfl_neg : Int.floor ((6 - u) / (8 * (1 : ℝ))) = -1 := by
            rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith [hu.2]
          have h_rhs_branch : ¬ (u < 2) ∧ ¬ (u < 4) ∧ ¬ (u < 6) :=
            ⟨by linarith, by linarith, by linarith⟩
          simp only [h_rhs_branch.1, h_rhs_branch.2.1, h_rhs_branch.2.2, ↓reduceIte]
          unfold sqPerimParam
          simp only [show ¬ ((1 : ℝ) ≤ 0) by norm_num, ↓reduceIte, hfl_neg, Int.cast_neg, Int.cast_one]
          have hred : 6 - u - 8 * 1 * (-1 : ℝ) = 14 - u := by ring
          rw [hred, if_neg (by linarith [hu.2]), if_neg (by linarith [hu.2]),
              if_neg (by linarith [hu.2])]
          ext <;> dsimp <;> ring

    let e_col : ℝ × wtTorus2 → Torus3 := fun rq =>
      (q1 (rq.1 * (sqCircleMap rq.2.1).1), q1 (rq.1 * (sqCircleMap rq.2.1).2), rq.2.2)
    have hCont_ecol : Continuous e_col := by
      have hc_map : Continuous (fun rq : ℝ × wtTorus2 => sqCircleMap rq.2.1) :=
        hCont_sqCircle.comp (continuous_fst.comp continuous_snd)
      exact (hCont_q1.comp (continuous_fst.mul (continuous_fst.comp hc_map))).prodMk
        ((hCont_q1.comp (continuous_fst.mul (continuous_snd.comp hc_map))).prodMk
          (continuous_snd.comp continuous_snd))

    have hRep_half : ∀ c : AddCircle (1 : ℝ), ∃ z : ℝ, |z| ≤ 1 / 2 ∧ q1 z = c := by
      intro c
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective c
      let k : ℤ := Int.floor (a + 1 / 2)
      refine ⟨a - (k : ℝ), ?_, hq1_sub_int a k⟩
      rw [abs_le]; dsimp only [k]
      constructor <;> linarith [Int.floor_le (a + 1 / 2), Int.lt_floor_add_one (a + 1 / 2)]

    let I_col : Set ℝ := Set.Icc (1 / 8 : ℝ) (1 / 4)
    have he_witness : ∀ (r : ℝ) (hr : r ∈ I_col) (q : wtTorus2),
        ∃ x : R3, x ∈ closedCube3 (1 / 2) ∧ max (|x 0|) (|x 1|) = r ∧
          torus3Proj x = e_col (r, q) := by
      intro r hr q
      obtain ⟨x₂, hx₂_le, hx₂_q⟩ := hRep_half q.2
      let w := sqCircleMap q.1
      have hw_max : max (|w.1|) (|w.2|) = 1 := (hSqCircle_left q.1).1
      have hr_nn : 0 ≤ r := by linarith [hr.1]
      let x : R3 := BraidClosure.mkR3 (r * w.1) (r * w.2) x₂
      have hmax_x : max (|x 0|) (|x 1|) = r := by
        rw [hmk0, hmk1, abs_mul, abs_mul, abs_of_nonneg hr_nn,
            ← mul_max_of_nonneg _ _ hr_nn, hw_max, mul_one]
      refine ⟨x, ?_, hmax_x, ?_⟩
      · refine hFin3 ?_ ?_ ?_
        · exact le_trans (le_max_left _ (|x 1|)) (by rw [hmax_x]; linarith [hr.2])
        · exact le_trans (le_max_right (|x 0|) _) (by rw [hmax_x]; linarith [hr.2])
        · rw [hmk2]; exact hx₂_le
      · dsimp only [torus3Proj, e_col, x, w]
        rw [hmk0, hmk1, hmk2]
        exact Prod.ext rfl (Prod.ext rfl hx₂_q)

    have he_maps : Set.MapsTo e_col (I_col ×ˢ Set.univ) wtCutRcol := by
      rintro ⟨r, q⟩ ⟨hr, _⟩
      obtain ⟨x, hx_cl, hmx, hproj⟩ := he_witness r hr q
      exact ⟨x, ⟨hx_cl, hmx ▸ hr.1, hmx ▸ hr.2⟩, hproj⟩

    have he_tmer : ∀ q : wtTorus2, e_col (1 / 8, q) ∈ wtCutTmerModel := by
      intro q
      obtain ⟨x, hx_cl, hmx, hproj⟩ := he_witness (1 / 8) ⟨le_rfl, by norm_num⟩ q
      exact ⟨x, ⟨hx_cl, hmx⟩, hproj⟩

    have he_from_R3 : ∀ x : R3, x ∈ closedCube3 (1 / 2) →
        let r₀ := max (|x 0|) (|x 1|)
        r₀ ∈ I_col →
        e_col (r₀, (sqCircleInv (x 0 / r₀, x 1 / r₀), q1 (x 2))) = torus3Proj x := by
      intro x _ r₀ hr₀
      have hr₀_pos : 0 < r₀ := by linarith [hr₀.1]
      have hr₀_ne : r₀ ≠ 0 := ne_of_gt hr₀_pos
      let w : ℝ × ℝ := (x 0 / r₀, x 1 / r₀)
      have hw_max : max (|w.1|) (|w.2|) = 1 := by
        dsimp [w]
        rw [abs_div, abs_div, abs_of_pos hr₀_pos, div_eq_mul_inv, div_eq_mul_inv,
            ← max_mul_of_nonneg _ _ (inv_nonneg.mpr (le_of_lt hr₀_pos))]
        exact mul_inv_cancel₀ hr₀_ne
      have hw_eq : sqCircleMap (sqCircleInv w) = w := hSqCircle_right w hw_max
      dsimp [e_col, torus3Proj]
      rw [hw_eq]
      dsimp [w]
      rw [mul_div_cancel₀ _ hr₀_ne, mul_div_cancel₀ _ hr₀_ne]

    have he_inj : ∀ r₁ ∈ I_col, ∀ r₂ ∈ I_col, ∀ q₁ q₂ : wtTorus2,
        e_col (r₁, q₁) = e_col (r₂, q₂) → r₁ = r₂ ∧ q₁ = q₂ := by
      intro r₁ hr₁ r₂ hr₂ q₁ q₂ hEq
      rcases Prod.mk.inj hEq with ⟨he0, he12⟩
      rcases Prod.mk.inj he12 with ⟨he1, he2⟩
      let w₁ := sqCircleMap q₁.1
      let w₂ := sqCircleMap q₂.1
      have hw₁_max : max (|w₁.1|) (|w₁.2|) = 1 := (hSqCircle_left q₁.1).1
      have hw₂_max : max (|w₂.1|) (|w₂.2|) = 1 := (hSqCircle_left q₂.1).1
      have hSmallEq : ∀ a b : ℝ, |a| ≤ 1 / 4 → |b| ≤ 1 / 4 → q1 a = q1 b → a = b := by
        intro a b ha hb hq
        have hsub : q1 (a - b) = 0 := by
          change QuotientAddGroup.mk (a - b) = (0 : AddCircle (1 : ℝ))
          rw [QuotientAddGroup.mk_sub, sub_eq_zero]; exact hq
        obtain ⟨k, hk⟩ := (hq1_zero_iff (a - b)).mp hsub
        rcases abs_le.mp ha with ⟨haa, hab⟩
        rcases abs_le.mp hb with ⟨hba, hbb⟩
        have hk_lo : (-1 : ℝ) < (k : ℝ) := by linarith
        have hk_hi : (k : ℝ) < (1 : ℝ) := by linarith
        have hk_zlo : (-1 : ℤ) < k := by exact_mod_cast hk_lo
        have hk_zhi : k < (1 : ℤ) := by exact_mod_cast hk_hi
        have hk0 : k = 0 := by omega
        rw [hk0, Int.cast_zero] at hk
        linarith
      have hr₁_nn : 0 ≤ r₁ := by linarith [hr₁.1]
      have hr₂_nn : 0 ≤ r₂ := by linarith [hr₂.1]
      have hbd : ∀ (r : ℝ) (hr : r ∈ I_col) (c : ℝ), |c| ≤ 1 → |r * c| ≤ 1 / 4 := by
        intro r hr c hc
        rw [abs_mul, abs_of_nonneg (by linarith [hr.1])]
        calc r * |c| ≤ (1 / 4 : ℝ) * 1 :=
            mul_le_mul hr.2 hc (abs_nonneg c) (by norm_num)
          _ = 1 / 4 := mul_one _
      have hx0_eq : r₁ * w₁.1 = r₂ * w₂.1 :=
        hSmallEq _ _ (hbd r₁ hr₁ w₁.1 (le_trans (le_max_left _ _) (le_of_eq hw₁_max)))
                     (hbd r₂ hr₂ w₂.1 (le_trans (le_max_left _ _) (le_of_eq hw₂_max))) he0
      have hx1_eq : r₁ * w₁.2 = r₂ * w₂.2 :=
        hSmallEq _ _ (hbd r₁ hr₁ w₁.2 (le_trans (le_max_right _ _) (le_of_eq hw₁_max)))
                     (hbd r₂ hr₂ w₂.2 (le_trans (le_max_right _ _) (le_of_eq hw₂_max))) he1
      have hr_eq : r₁ = r₂ := by
        calc r₁ = r₁ * max (|w₁.1|) (|w₁.2|) := by rw [hw₁_max, mul_one]
          _ = max (|r₁ * w₁.1|) (|r₁ * w₁.2|) := by
              rw [mul_max_of_nonneg _ _ hr₁_nn, abs_mul, abs_mul, abs_of_nonneg hr₁_nn]
          _ = max (|r₂ * w₂.1|) (|r₂ * w₂.2|) := by rw [hx0_eq, hx1_eq]
          _ = r₂ * max (|w₂.1|) (|w₂.2|) := by
              rw [mul_max_of_nonneg _ _ hr₂_nn, abs_mul, abs_mul, abs_of_nonneg hr₂_nn]
          _ = r₂ := by rw [hw₂_max, mul_one]
      subst hr_eq
      have hr₁_ne : r₁ ≠ 0 := by linarith [hr₁.1]
      have hw_eq : w₁ = w₂ := Prod.ext (mul_left_cancel₀ hr₁_ne hx0_eq) (mul_left_cancel₀ hr₁_ne hx1_eq)
      have hq1_eq : q₁.1 = q₂.1 := by
        calc q₁.1 = sqCircleInv w₁ := ((hSqCircle_left q₁.1).2).symm
          _ = sqCircleInv w₂ := by rw [hw_eq]
          _ = q₂.1 := (hSqCircle_left q₂.1).2
      exact ⟨rfl, Prod.ext hq1_eq he2⟩

    haveI : CompactSpace ↥I_col := isCompact_iff_compactSpace.mp isCompact_Icc
    let C_col : Type := ↥I_col × wtTorus2
    let E_equiv : C_col ≃ ↥wtCutRcol :=
      Equiv.ofBijective
        (fun rq => ⟨e_col (rq.1.1, rq.2), he_maps ⟨rq.1.2, trivial⟩⟩)
        ⟨fun ⟨r₁, q₁⟩ ⟨r₂, q₂⟩ h => by
           obtain ⟨hr, hq⟩ := he_inj r₁.1 r₁.2 r₂.1 r₂.2 q₁ q₂ (Subtype.ext_iff.mp h)
           exact Prod.ext (Subtype.ext hr) hq,
         fun ⟨p, x, ⟨hx_cl, hm_lo, hm_hi⟩, hxp⟩ => by
           let r₀ := max (|x 0|) (|x 1|)
           have hr₀ : r₀ ∈ I_col := ⟨hm_lo, hm_hi⟩
           refine ⟨(⟨r₀, hr₀⟩, (sqCircleInv (x 0 / r₀, x 1 / r₀), q1 (x 2))), Subtype.ext ?_⟩
           dsimp only
           rw [he_from_R3 x hx_cl hr₀, hxp]⟩

    have hCont_E : Continuous ⇑E_equiv :=
      (hCont_ecol.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).subtype_mk _
    have hCont_E_symm : Continuous ⇑E_equiv.symm :=
      hCont_E.continuous_symm_of_equiv_compact_to_t2

    let r_inv : Torus3 → ℝ := fun p =>
      if hp : p ∈ wtCutRcol then (E_equiv.symm ⟨p, hp⟩).1.1 else 1 / 8
    let q_inv : Torus3 → wtTorus2 := fun p =>
      if hp : p ∈ wtCutRcol then (E_equiv.symm ⟨p, hp⟩).2 else 0

    have hContOn_rinv : ContinuousOn r_inv wtCutRcol := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hEq : wtCutRcol.domRestrict r_inv = fun p : ↥wtCutRcol => (E_equiv.symm p).1.1 := by
        funext ⟨p, hp⟩; dsimp [r_inv]; exact dif_pos hp
      rw [hEq]
      exact continuous_subtype_val.comp (continuous_fst.comp hCont_E_symm)

    have hContOn_qinv : ContinuousOn q_inv wtCutRcol := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hEq : wtCutRcol.domRestrict q_inv = fun p : ↥wtCutRcol => (E_equiv.symm p).2 := by
        funext ⟨p, hp⟩; dsimp [q_inv]; exact dif_pos hp
      rw [hEq]
      exact continuous_snd.comp hCont_E_symm

    have hr_maps : Set.MapsTo r_inv wtCutRcol I_col := by
      intro p hp; dsimp [r_inv]; rw [dif_pos hp]; exact (E_equiv.symm ⟨p, hp⟩).1.2

    have h_erq : ∀ r ∈ I_col, ∀ q : wtTorus2,
        r_inv (e_col (r, q)) = r ∧ q_inv (e_col (r, q)) = q := by
      intro r hr q
      have hp : e_col (r, q) ∈ wtCutRcol := he_maps ⟨hr, trivial⟩
      have hSymm : E_equiv.symm ⟨e_col (r, q), hp⟩ = (⟨r, hr⟩, q) :=
        E_equiv.symm_apply_apply (⟨r, hr⟩, q)
      constructor
      · dsimp only [r_inv]; rw [dif_pos hp, hSymm]
      · dsimp only [q_inv]; rw [dif_pos hp, hSymm]

    have h_re : ∀ p ∈ wtCutRcol, e_col (r_inv p, q_inv p) = p := by
      intro p hp
      dsimp only [r_inv, q_inv]
      rw [dif_pos hp, dif_pos hp]
      exact Subtype.ext_iff.mp (E_equiv.apply_symm_apply ⟨p, hp⟩)

    have h_tmer_r : ∀ p ∈ wtCutTmerModel, p ∈ wtCutRcol ∧ r_inv p = 1 / 8 := by
      rintro _ ⟨x, ⟨hx_cl, hm_eq⟩, rfl⟩
      have hr₀ : max (|x 0|) (|x 1|) ∈ I_col := ⟨by linarith, by linarith⟩
      have hproj_eq := he_from_R3 x hx_cl hr₀
      have hp_rcol : torus3Proj x ∈ wtCutRcol := ⟨x, ⟨hx_cl, hr₀.1, hr₀.2⟩, rfl⟩
      refine ⟨hp_rcol, ?_⟩
      rw [← hproj_eq, (h_erq _ hr₀ _).1]
      exact hm_eq

    have h_outer_r : ∀ x : R3, x ∈ closedCube3 (1 / 2) → max (|x 0|) (|x 1|) = 1 / 4 →
        torus3Proj x ∈ wtCutRcol ∧ r_inv (torus3Proj x) = 1 / 4 := by
      intro x hx_cl hm_eq
      have hr₀ : max (|x 0|) (|x 1|) ∈ I_col := ⟨by linarith, by linarith⟩
      have hproj_eq := he_from_R3 x hx_cl hr₀
      refine ⟨⟨x, ⟨hx_cl, hr₀.1, hr₀.2⟩, rfl⟩, ?_⟩
      rw [← hproj_eq, (h_erq _ hr₀ _).1]
      exact hm_eq

    have he_mer : ∀ p : ℝ × ℝ,
        e_col (1 / 8, (QuotientAddGroup.mk p.1, QuotientAddGroup.mk p.2)) = wtMerTorusProj p := by
      intro p
      dsimp only [e_col, wtMerTorusProj, torus3Proj]
      rw [hmk0, hmk1, hmk2]
      change (q1 ((1 / 8 : ℝ) * (sqCircleMap (q1 p.1)).1),
              q1 ((1 / 8 : ℝ) * (sqCircleMap (q1 p.1)).2), q1 p.2) =
             (q1 (sqPerimParam (1 / 8) p.1).1, q1 (sqPerimParam (1 / 8) p.1).2, q1 p.2)
      rw [hSqCircle_coe p.1, hSqScale p.1]

    have h_waist : ∀ (σ₀ σ₂ : ℝ) (x : R3),
        (σ₀ = 1 ∨ σ₀ = -1) → (σ₂ = 1 ∨ σ₂ = -1) →
        x ∈ closedCube3 (1 / 2) → max (|x 0|) (|x 1|) = 1 / 8 → 1 / 8 ≤ |x 2| →
        ∃ θ : ℝ, ∃ z ∈ Set.Icc (1 / 8 : ℝ) (7 / 8),
          torus3Proj x = wtMerTorusProj (θ, z) ∧
          wt2TauS σ₂ z ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ∧
          BraidClosure.mkR3 (sqPerimParam 1 (8 * wt2TauTheta σ₀ θ)).1
               (sqPerimParam 1 (8 * wt2TauTheta σ₀ θ)).2
               (wt2TauS σ₂ z) = wtP3MapU σ₀ σ₂ x := by
      intro σ₀ σ₂ x hσ₀ hσ₂ hx_cl hm_eq hx2_ge
      let w : ℝ × ℝ := (8 * x 0, 8 * x 1)
      have hw_max : max (|w.1|) (|w.2|) = 1 := by
        dsimp [w]
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8),
            ← mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 8), hm_eq]
        norm_num
      let θ : ℝ := (sqPerimCoord w.1 w.2).2 / 8
      have hθ_sq1 : sqPerimParam 1 (8 * θ) = w := by
        dsimp [θ]
        rw [show 8 * ((sqPerimCoord w.1 w.2).2 / 8) = (sqPerimCoord w.1 w.2).2 by ring]
        exact hParam_of_coord w hw_max
      have hθ_sq18 : sqPerimParam (1 / 8) θ = (x 0, x 1) := by
        rw [hSqScale θ, hθ_sq1]
        dsimp [w]
        ext <;> dsimp <;> ring
      let z : ℝ := if x 2 ≤ 0 then x 2 + 1 else x 2
      rcases abs_le.mp (hx_cl 2) with ⟨hx2_lo, hx2_hi⟩
      have hz_props : z ∈ Set.Icc (1 / 8 : ℝ) (7 / 8) ∧
          q1 z = q1 (x 2) ∧
          wt2TauS σ₂ z ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ∧
          wt2TauS σ₂ z = (wtP3MapU σ₀ σ₂ x) 2 := by
        by_cases hle0 : x 2 ≤ 0
        · have hx2_le18 : x 2 ≤ -(1 / 8 : ℝ) := by
            rcases le_abs.mp hx2_ge with hp | hn <;> linarith
          have hz_eq : z = x 2 + 1 := if_pos hle0
          rw [hz_eq]
          refine ⟨⟨by linarith, by linarith⟩, ?_, ?_, ?_⟩
          · rw [show x 2 + 1 = x 2 - ((-1 : ℤ) : ℝ) by norm_num]
            exact hq1_sub_int (x 2) (-1)
          · unfold wt2TauS
            rcases hσ₂ with rfl | rfl <;> constructor <;> linarith
          · unfold wt2TauS wtP3MapU
            rw [hmk2, if_pos hle0]
            ring
        · push_neg at hle0
          have hx2_ge18 : 1 / 8 ≤ x 2 := by
            rcases le_abs.mp hx2_ge with hp | hn <;> linarith
          have hz_eq : z = x 2 := if_neg (not_le.mpr hle0)
          rw [hz_eq]
          refine ⟨⟨by linarith, by linarith⟩, rfl, ?_, ?_⟩
          · unfold wt2TauS
            rcases hσ₂ with rfl | rfl <;> constructor <;> linarith
          · unfold wt2TauS wtP3MapU
            rw [hmk2, if_neg (not_le.mpr hle0)]
            ring
      refine ⟨θ, z, hz_props.1, ?_, hz_props.2.2.1, ?_⟩
      · dsimp [wtMerTorusProj, torus3Proj]
        rw [hθ_sq18, hmk0, hmk1, hmk2]
        exact Prod.ext rfl (Prod.ext rfl hz_props.2.1.symm)
      · rw [hSqRefl σ₀ θ hσ₀, hθ_sq1, hz_props.2.2.2]
        ext i
        fin_cases i
        · rfl
        · rfl
        · rfl

    exact ⟨hSqPer1, hMerPer, e_col, r_inv, q_inv,
      hCont_ecol.continuousOn, hContOn_rinv, hContOn_qinv,
      he_maps, hr_maps, h_erq, h_re, he_tmer, h_tmer_r, h_outer_r, he_mer, h_waist⟩

  have hSusp : ∀ Φ : ℝ × ℝ → ℝ × ℝ, wt2IsZ2EquivIsotopicToId Φ →
      ∃ G_fwd G_inv : ℝ × wtTorus2 → wtTorus2,
        ContinuousOn G_fwd (Set.Icc (1 / 8 : ℝ) (1 / 4) ×ˢ Set.univ) ∧
        ContinuousOn G_inv (Set.Icc (1 / 8 : ℝ) (1 / 4) ×ˢ Set.univ) ∧
        (∀ r ∈ Set.Icc (1 / 8 : ℝ) (1 / 4), ∀ q : wtTorus2,
          G_inv (r, G_fwd (r, q)) = q ∧ G_fwd (r, G_inv (r, q)) = q) ∧
        (∀ q : wtTorus2, G_fwd (1 / 4, q) = q ∧ G_inv (1 / 4, q) = q) ∧
        (∀ p : ℝ × ℝ,
          G_inv (1 / 8, (QuotientAddGroup.mk p.1, QuotientAddGroup.mk p.2)) =
            (QuotientAddGroup.mk (Φ p).1, QuotientAddGroup.mk (Φ p).2)) := by
    intro Φ hIso
    haveI : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
    obtain ⟨H, hCont_H, hBij_H, hEq_H, hH0, hH1⟩ := hIso
    let q1 : ℝ → AddCircle (1 : ℝ) := QuotientAddGroup.mk
    have hCont_q1 : Continuous q1 := continuous_quot_mk
    have hq1_zero_iff : ∀ a : ℝ, q1 a = 0 ↔ ∃ k : ℤ, (k : ℝ) = a := by
      intro a; rw [AddCircle.coe_eq_zero_iff (1 : ℝ)]; simp
    have hq1_int : ∀ k : ℤ, q1 (k : ℝ) = 0 := fun k => (hq1_zero_iff (k : ℝ)).mpr ⟨k, rfl⟩
    let pi2 : ℝ × ℝ → wtTorus2 := Prod.map q1 q1
    have hCont_pi2 : Continuous pi2 := hCont_q1.prodMap hCont_q1
    let sec1 : AddCircle (1 : ℝ) → ℝ := fun c => Classical.choose (QuotientAddGroup.mk_surjective c)
    have hsec1 : ∀ c : AddCircle (1 : ℝ), q1 (sec1 c) = c :=
      fun c => Classical.choose_spec (QuotientAddGroup.mk_surjective c)

    let I_unit : Set ℝ := Set.Icc (0 : ℝ) 1
    let H_mod : ↥I_unit × wtTorus2 → wtTorus2 :=
      fun tq => pi2 (H (tq.1.1, (sec1 tq.2.1, sec1 tq.2.2)))

    have hH_mod_lift : ∀ (t : ↥I_unit) (p : ℝ × ℝ),
        H_mod (t, pi2 p) = pi2 (H (t.1, p)) := by
      intro t p
      have hdiff1 : q1 (sec1 (q1 p.1) - p.1) = 0 := by
        change QuotientAddGroup.mk (sec1 (q1 p.1) - p.1) = (0 : AddCircle (1 : ℝ))
        rw [QuotientAddGroup.mk_sub, show (QuotientAddGroup.mk (sec1 (q1 p.1)) : AddCircle (1 : ℝ)) = q1 p.1
          from hsec1 (q1 p.1), sub_self]
      have hdiff2 : q1 (sec1 (q1 p.2) - p.2) = 0 := by
        change QuotientAddGroup.mk (sec1 (q1 p.2) - p.2) = (0 : AddCircle (1 : ℝ))
        rw [QuotientAddGroup.mk_sub, show (QuotientAddGroup.mk (sec1 (q1 p.2)) : AddCircle (1 : ℝ)) = q1 p.2
          from hsec1 (q1 p.2), sub_self]
      obtain ⟨k, hk⟩ := (hq1_zero_iff _).mp hdiff1
      obtain ⟨n, hn⟩ := (hq1_zero_iff _).mp hdiff2
      have hsec_eq : (sec1 (q1 p.1), sec1 (q1 p.2)) = (p.1 + (k : ℝ), p.2 + (n : ℝ)) := by
        ext <;> dsimp <;> linarith
      dsimp [H_mod, pi2]
      rw [hsec_eq, hEq_H t.1 t.2 p k n]
      ext
      · change QuotientAddGroup.mk ((H (t.1, p)).1 + (k : ℝ)) = QuotientAddGroup.mk (H (t.1, p)).1
        rw [QuotientAddGroup.mk_add, show (QuotientAddGroup.mk (k : ℝ) : AddCircle (1 : ℝ)) = 0
          from hq1_int k, add_zero]
      · change QuotientAddGroup.mk ((H (t.1, p)).2 + (n : ℝ)) = QuotientAddGroup.mk (H (t.1, p)).2
        rw [QuotientAddGroup.mk_add, show (QuotientAddGroup.mk (n : ℝ) : AddCircle (1 : ℝ)) = 0
          from hq1_int n, add_zero]

    have hCont_Hmod : Continuous H_mod := by
      have hq1_open : IsOpenQuotientMap q1 := QuotientAddGroup.isOpenQuotientMap_mk
      have hPi_open : IsOpenQuotientMap (Prod.map (id : ↥I_unit → ↥I_unit) pi2) :=
        IsOpenQuotientMap.id.prodMap (hq1_open.prodMap hq1_open)
      rw [hPi_open.isQuotientMap.continuous_iff]
      have hEqComp : (H_mod ∘ Prod.map (id : ↥I_unit → ↥I_unit) pi2) =
          fun tp : ↥I_unit × (ℝ × ℝ) => pi2 (H (tp.1.1, tp.2)) := by
        funext ⟨t, p⟩
        exact hH_mod_lift t p
      rw [hEqComp]
      have hDom : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => pi2 (H x)) (I_unit ×ˢ Set.univ) :=
        hCont_pi2.comp_continuousOn hCont_H
      rw [continuousOn_iff_continuous_domRestrict] at hDom
      let emb : ↥I_unit × (ℝ × ℝ) → ↥(I_unit ×ˢ (Set.univ : Set (ℝ × ℝ))) :=
        fun tp => ⟨(tp.1.1, tp.2), ⟨tp.1.2, trivial⟩⟩
      have hCont_emb : Continuous emb :=
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).subtype_mk _
      exact hDom.comp hCont_emb

    have hBij_Hmod : ∀ t : ↥I_unit, Function.Bijective (fun q : wtTorus2 => H_mod (t, q)) := by
      intro t
      constructor
      · intro q₁ q₂ hEq
        dsimp only at hEq
        have hq1_rep : pi2 (sec1 q₁.1, sec1 q₁.2) = q₁ := Prod.ext (hsec1 q₁.1) (hsec1 q₁.2)
        have hq2_rep : pi2 (sec1 q₂.1, sec1 q₂.2) = q₂ := Prod.ext (hsec1 q₂.1) (hsec1 q₂.2)
        let p₁ : ℝ × ℝ := (sec1 q₁.1, sec1 q₁.2)
        let p₂ : ℝ × ℝ := (sec1 q₂.1, sec1 q₂.2)
        rw [← hq1_rep, ← hq2_rep, hH_mod_lift, hH_mod_lift] at hEq
        rcases Prod.mk.inj hEq with ⟨he1, he2⟩
        have hd1 : q1 ((H (t.1, p₁)).1 - (H (t.1, p₂)).1) = 0 := by
          change QuotientAddGroup.mk _ = (0 : AddCircle (1 : ℝ))
          rw [QuotientAddGroup.mk_sub, sub_eq_zero]; exact he1
        have hd2 : q1 ((H (t.1, p₁)).2 - (H (t.1, p₂)).2) = 0 := by
          change QuotientAddGroup.mk _ = (0 : AddCircle (1 : ℝ))
          rw [QuotientAddGroup.mk_sub, sub_eq_zero]; exact he2
        obtain ⟨k, hk⟩ := (hq1_zero_iff _).mp hd1
        obtain ⟨n, hn⟩ := (hq1_zero_iff _).mp hd2
        have hH_eq : H (t.1, p₁) = H (t.1, (p₂.1 + (k : ℝ), p₂.2 + (n : ℝ))) := by
          rw [hEq_H t.1 t.2 p₂ k n]
          ext <;> dsimp <;> linarith
        have hp_eq := (hBij_H t.1 t.2).1 hH_eq
        rw [← hq1_rep, ← hq2_rep]
        change pi2 p₁ = pi2 p₂
        rw [hp_eq]
        dsimp only [pi2, Prod.map_apply]
        ext
        · change QuotientAddGroup.mk (p₂.1 + (k : ℝ)) = QuotientAddGroup.mk p₂.1
          rw [QuotientAddGroup.mk_add, show (QuotientAddGroup.mk (k : ℝ) : AddCircle (1 : ℝ)) = 0
            from hq1_int k, add_zero]
        · change QuotientAddGroup.mk (p₂.2 + (n : ℝ)) = QuotientAddGroup.mk p₂.2
          rw [QuotientAddGroup.mk_add, show (QuotientAddGroup.mk (n : ℝ) : AddCircle (1 : ℝ)) = 0
            from hq1_int n, add_zero]
      · intro w
        let y : ℝ × ℝ := (sec1 w.1, sec1 w.2)
        have hy : pi2 y = w := Prod.ext (hsec1 w.1) (hsec1 w.2)
        obtain ⟨p, hp⟩ := (hBij_H t.1 t.2).2 y
        dsimp only at hp
        refine ⟨pi2 p, ?_⟩
        dsimp only
        rw [hH_mod_lift, hp, hy]

    let I_col : Set ℝ := Set.Icc (1 / 8 : ℝ) (1 / 4)
    haveI : CompactSpace ↥I_col := isCompact_iff_compactSpace.mp isCompact_Icc
    let C_col : Type := ↥I_col × wtTorus2
    let τ_col : ↥I_col → ↥I_unit := fun r =>
      ⟨8 * (1 / 4 - r.1), ⟨by linarith [r.2.2], by linarith [r.2.1]⟩⟩
    have hCont_τ : Continuous τ_col :=
      (continuous_const.mul (continuous_const.sub continuous_subtype_val)).subtype_mk _

    let Φ_cyl : C_col → C_col := fun rq => (rq.1, H_mod (τ_col rq.1, rq.2))
    have hCont_cyl : Continuous Φ_cyl :=
      continuous_fst.prodMk (hCont_Hmod.comp ((hCont_τ.comp continuous_fst).prodMk continuous_snd))
    have hBij_cyl : Function.Bijective Φ_cyl := by
      constructor
      · rintro ⟨r₁, q₁⟩ ⟨r₂, q₂⟩ hEq
        rcases Prod.mk.inj hEq with ⟨rfl, hq⟩
        exact Prod.ext rfl ((hBij_Hmod (τ_col r₁)).1 hq)
      · rintro ⟨r, w⟩
        obtain ⟨q, hq⟩ := (hBij_Hmod (τ_col r)).2 w
        exact ⟨(r, q), Prod.ext rfl hq⟩

    let e_cyl : C_col ≃ C_col := Equiv.ofBijective Φ_cyl hBij_cyl
    have hCont_ecyl : Continuous ⇑e_cyl := hCont_cyl
    have hCont_ecyl_symm : Continuous ⇑e_cyl.symm :=
      hCont_ecyl.continuous_symm_of_equiv_compact_to_t2

    have he_fst : ∀ (r : ↥I_col) (w : wtTorus2), (e_cyl.symm (r, w)).1 = r := by
      intro r w
      have h := e_cyl.apply_symm_apply (r, w)
      exact congrArg Prod.fst h

    let G_inv : ℝ × wtTorus2 → wtTorus2 := fun rq =>
      if hr : rq.1 ∈ I_col then H_mod (τ_col ⟨rq.1, hr⟩, rq.2) else rq.2
    let G_fwd : ℝ × wtTorus2 → wtTorus2 := fun rw =>
      if hr : rw.1 ∈ I_col then (e_cyl.symm (⟨rw.1, hr⟩, rw.2)).2 else rw.2

    let S_col : Set (ℝ × wtTorus2) := I_col ×ˢ Set.univ
    let toCcol : ↥S_col → C_col := fun x => (⟨x.1.1, x.2.1⟩, x.1.2)
    have hCont_toCcol : Continuous toCcol :=
      ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
        (continuous_snd.comp continuous_subtype_val)

    have hContOn_Gf : ContinuousOn G_fwd S_col := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hEq : S_col.domRestrict G_fwd = fun x : ↥S_col => (e_cyl.symm (toCcol x)).2 := by
        funext x; dsimp [G_fwd, toCcol]; exact dif_pos x.2.1
      rw [hEq]
      exact continuous_snd.comp (hCont_ecyl_symm.comp hCont_toCcol)

    have hContOn_Gi : ContinuousOn G_inv S_col := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hEq : S_col.domRestrict G_inv = fun x : ↥S_col => H_mod (τ_col (toCcol x).1, (toCcol x).2) := by
        funext x; dsimp [G_inv, toCcol]; exact dif_pos x.2.1
      rw [hEq]
      exact hCont_Hmod.comp ((hCont_τ.comp (continuous_fst.comp hCont_toCcol)).prodMk
        (continuous_snd.comp hCont_toCcol))

    refine ⟨G_fwd, G_inv, hContOn_Gf, hContOn_Gi, ?_, ?_, ?_⟩
    · intro r hr q
      constructor
      · dsimp [G_inv, G_fwd]
        rw [dif_pos hr, dif_pos hr]
        let u := e_cyl.symm (⟨r, hr⟩, q)
        have hu1 : u.1 = ⟨r, hr⟩ := he_fst ⟨r, hr⟩ q
        have hApp : e_cyl u = (⟨r, hr⟩, q) := e_cyl.apply_symm_apply (⟨r, hr⟩, q)
        change H_mod (τ_col ⟨r, hr⟩, u.2) = q
        rw [← hu1]
        exact congrArg Prod.snd hApp
      · dsimp [G_inv, G_fwd]
        rw [dif_pos hr, dif_pos hr]
        have hSymm := e_cyl.symm_apply_apply (⟨r, hr⟩, q)
        exact congrArg Prod.snd hSymm
    · intro q
      have hr14 : (1 / 4 : ℝ) ∈ I_col := ⟨by norm_num, le_rfl⟩
      have hGi_14 : G_inv (1 / 4, q) = q := by
        dsimp [G_inv]
        rw [dif_pos hr14]
        have hτ0 : τ_col ⟨1 / 4, hr14⟩ = ⟨0, ⟨le_rfl, zero_le_one⟩⟩ := by
          ext; dsimp [τ_col]; norm_num
        rw [hτ0]
        let p : ℝ × ℝ := (sec1 q.1, sec1 q.2)
        have hp : pi2 p = q := Prod.ext (hsec1 q.1) (hsec1 q.2)
        rw [← hp, hH_mod_lift, hH0 p]
      refine ⟨?_, hGi_14⟩
      have hSymm := e_cyl.symm_apply_apply (⟨1 / 4, hr14⟩, q)
      have hGf_eq : G_fwd (1 / 4, G_inv (1 / 4, q)) = q := by
        dsimp [G_fwd, G_inv]
        rw [dif_pos hr14, dif_pos hr14]
        exact congrArg Prod.snd hSymm
      rwa [hGi_14] at hGf_eq
    · intro p
      have hr18 : (1 / 8 : ℝ) ∈ I_col := ⟨le_rfl, by norm_num⟩
      dsimp [G_inv]
      rw [dif_pos hr18]
      have hτ1 : τ_col ⟨1 / 8, hr18⟩ = ⟨1, ⟨zero_le_one, le_rfl⟩⟩ := by
        ext; dsimp [τ_col]; norm_num
      rw [hτ1]
      change H_mod (⟨1, _⟩, pi2 p) = pi2 (Φ p)
      rw [hH_mod_lift, hH1 p]

  intro e_rim f_band _hMaps_rim _hInj_rim hValid
  obtain ⟨hCont_f, ⟨ε_m, hε_m, hPer_f⟩, hInj_f, hRim_f, ⟨bTris, hDet_b, _hDisj_b, hCover_b, hAff_b⟩⟩ := hValid
  let σ₀ : ℝ := (ε_m : ℝ)
  have hσ₀ : σ₀ = 1 ∨ σ₀ = -1 := by
    dsimp only [σ₀]
    rcases hε_m with rfl | rfl <;> simp
  have hσ₀_sq : σ₀ * σ₀ = 1 := by rcases hσ₀ with h1 | h1 <;> rw [h1] <;> norm_num

  have hf_shift : ∀ (u s : ℝ) (m : ℤ),
      f_band (u + (m : ℝ), s) = ((f_band (u, s)).1 + (m : ℝ) * σ₀, (f_band (u, s)).2) := by
    intro u s m
    induction m using Int.induction_on with
    | zero => simp
    | succ n ih =>
        push_cast at ih ⊢
        have heq : u + ((n : ℝ) + 1) = (u + (n : ℝ)) + 1 := by ring
        rw [heq, hPer_f (u + (n : ℝ)) s, ih]
        dsimp only [σ₀]
        ext <;> dsimp <;> ring
    | pred n ih =>
        push_cast at ih ⊢
        have hstep := hPer_f (u + (-(n : ℝ) - 1)) s
        have heq : u + (-(n : ℝ) - 1) + 1 = u - (n : ℝ) := by ring
        rw [heq] at hstep
        have heq_ih : u + -(n : ℝ) = u - (n : ℝ) := by ring
        rw [heq_ih] at ih
        rw [ih] at hstep
        have h1 := congrArg Prod.fst hstep
        have h2 := congrArg Prod.snd hstep
        dsimp only [σ₀] at h1 h2 ⊢
        ext <;> dsimp <;> linarith

  let F_raw : ℝ × ℝ → ℝ × ℝ := fun p => f_band (wt2TauTheta σ₀ p.1, p.2)

  have hCont_tau0 : Continuous (wt2TauTheta σ₀) := by
    unfold wt2TauTheta
    rcases hσ₀ with h1 | h1 <;> rw [h1]
    · simp only [zero_le_one, ↓reduceIte]; exact continuous_id
    · simp only [show ¬ (0 ≤ (-1 : ℝ)) by norm_num, ↓reduceIte]
      exact continuous_const.sub continuous_id

  have hCont_F : Continuous F_raw :=
    hCont_f.comp ((hCont_tau0.comp continuous_fst).prodMk continuous_snd)

  have hPer_F : ∀ θ s : ℝ, F_raw (θ + 1, s) = ((F_raw (θ, s)).1 + 1, (F_raw (θ, s)).2) := by
    intro θ s
    have htau_sh : wt2TauTheta σ₀ (θ + 1) = wt2TauTheta σ₀ θ + (ε_m : ℝ) := by
      dsimp only [wt2TauTheta, σ₀]
      rcases hε_m with rfl | rfl
      · simp
      · simp only [Int.cast_neg, Int.cast_one, show ¬ (0 ≤ (-1 : ℝ)) by norm_num, ↓reduceIte]
        ring
    change f_band (wt2TauTheta σ₀ (θ + 1), s) = _
    rw [htau_sh, hf_shift (wt2TauTheta σ₀ θ) s ε_m]
    change ((F_raw (θ, s)).1 + σ₀ * σ₀, (F_raw (θ, s)).2) = _
    rw [hσ₀_sq]

  have hq1_zero_iff : ∀ a : ℝ, (QuotientAddGroup.mk a : AddCircle (1 : ℝ)) = 0 ↔ ∃ k : ℤ, (k : ℝ) = a := by
    intro a; rw [AddCircle.coe_eq_zero_iff (1 : ℝ)]; simp
  have hq1_int : ∀ k : ℤ, (QuotientAddGroup.mk (k : ℝ) : AddCircle (1 : ℝ)) = 0 :=
    fun k => (hq1_zero_iff (k : ℝ)).mpr ⟨k, rfl⟩

  have hInj_F : ∀ p₁ p₂ : ℝ × ℝ,
      p₁.2 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) →
      p₂.2 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) →
      ∀ k n : ℤ,
        F_raw p₁ = ((F_raw p₂).1 + (k : ℝ), (F_raw p₂).2 + (n : ℝ)) →
        p₁ = (p₂.1 + (k : ℝ), p₂.2) ∧ n = 0 := by
    rintro ⟨θ₁, s₁⟩ ⟨θ₂, s₂⟩ hs₁ hs₂ k n hEq
    let u₁ := wt2TauTheta σ₀ θ₁
    let u₂ := wt2TauTheta σ₀ θ₂
    let m₁ : ℤ := Int.floor u₁
    let m₂ : ℤ := Int.floor u₂
    let r₁ : ℝ := u₁ - (m₁ : ℝ)
    let r₂ : ℝ := u₂ - (m₂ : ℝ)
    have hr₁ : r₁ ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨by dsimp only [r₁, m₁]; linarith [Int.floor_le u₁],
       by dsimp only [r₁, m₁]; linarith [Int.lt_floor_add_one u₁]⟩
    have hr₂ : r₂ ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨by dsimp only [r₂, m₂]; linarith [Int.floor_le u₂],
       by dsimp only [r₂, m₂]; linarith [Int.lt_floor_add_one u₂]⟩
    have hu₁_eq : u₁ = r₁ + (m₁ : ℝ) := by dsimp only [r₁]; ring
    have hu₂_eq : u₂ = r₂ + (m₂ : ℝ) := by dsimp only [r₂]; ring
    have hF1 : F_raw (θ₁, s₁) = ((f_band (r₁, s₁)).1 + (m₁ : ℝ) * σ₀, (f_band (r₁, s₁)).2) := by
      change f_band (u₁, s₁) = _
      rw [hu₁_eq, hf_shift r₁ s₁ m₁]
    have hF2 : F_raw (θ₂, s₂) = ((f_band (r₂, s₂)).1 + (m₂ : ℝ) * σ₀, (f_band (r₂, s₂)).2) := by
      change f_band (u₂, s₂) = _
      rw [hu₂_eq, hf_shift r₂ s₂ m₂]
    rw [hF1, hF2] at hEq
    rcases Prod.mk.inj hEq with ⟨hEq1, hEq2⟩
    dsimp only at hEq1 hEq2
    let K_int : ℤ := k + m₂ * ε_m - m₁ * ε_m
    have hdiff1 : (f_band (r₁, s₁)).1 = (f_band (r₂, s₂)).1 + (K_int : ℝ) := by
      dsimp only [K_int, σ₀] at hEq1 ⊢
      push_cast
      linarith
    have hproj_eq : ((QuotientAddGroup.mk (f_band (r₁, s₁)).1,
        QuotientAddGroup.mk (f_band (r₁, s₁)).2) : wtTorus2) =
        (QuotientAddGroup.mk (f_band (r₂, s₂)).1, QuotientAddGroup.mk (f_band (r₂, s₂)).2) := by
      rw [hdiff1, hEq2]
      ext
      · change QuotientAddGroup.mk ((f_band (r₂, s₂)).1 + (K_int : ℝ)) =
            QuotientAddGroup.mk (f_band (r₂, s₂)).1
        rw [QuotientAddGroup.mk_add, hq1_int K_int, add_zero]
      · change QuotientAddGroup.mk ((f_band (r₂, s₂)).2 + (n : ℝ)) =
            QuotientAddGroup.mk (f_band (r₂, s₂)).2
        rw [QuotientAddGroup.mk_add, hq1_int n, add_zero]
    have hrs_eq := @hInj_f (r₁, s₁) ⟨hr₁, hs₁⟩ (r₂, s₂) ⟨hr₂, hs₂⟩ hproj_eq
    rcases Prod.mk.inj hrs_eq with ⟨hr_eq, hs_eq⟩
    subst hs_eq
    have hf_eq : f_band (r₁, s₁) = f_band (r₂, s₁) := by rw [hr_eq]
    rw [hf_eq] at hEq1 hEq2
    have hn_r : (n : ℝ) = 0 := by linarith
    have hn0 : n = 0 := Int.cast_eq_zero.mp hn_r
    have hm_k : ((m₁ : ℝ) - (m₂ : ℝ)) * σ₀ = (k : ℝ) := by linarith
    have hu_diff : u₁ - u₂ = (m₁ : ℝ) - (m₂ : ℝ) := by dsimp only [r₁, r₂] at hr_eq; linarith
    have hθ_diff : (u₁ - u₂) * σ₀ = θ₁ - θ₂ := by
      dsimp only [u₁, u₂, wt2TauTheta]
      rcases hσ₀ with h1 | h1 <;> rw [h1]
      · simp [zero_le_one]
      · simp only [show ¬ (0 ≤ (-1 : ℝ)) by norm_num, ↓reduceIte]; ring
    rw [hu_diff, hm_k] at hθ_diff
    have hθ_eq : θ₁ = θ₂ + (k : ℝ) := by linarith
    exact ⟨Prod.ext hθ_eq rfl, hn0⟩

  have hPA_shift_x : ∀ (a b c : ℝ) (γ : ℝ → ℝ × ℝ),
      wt2Is1DPAOn a b γ → wt2Is1DPAOn a b (fun t => ((γ t).1 + c, (γ t).2)) := by
    rintro a b c γ ⟨hCont, ts, hlen, hpw, hhead, hlast, haff⟩
    have hS : Continuous (fun p : ℝ × ℝ => (p.1 + c, p.2)) :=
      (continuous_fst.add continuous_const).prodMk continuous_snd
    refine ⟨hS.comp_continuousOn hCont, ts, hlen, hpw, hhead, hlast, ?_⟩
    intro i hi
    dsimp only
    intro α hα
    rw [haff i hi α hα]
    ext <;> simp <;> ring

  have hPA_concat : ∀ (a m b : ℝ) (γ : ℝ → ℝ × ℝ),
      a < m → m < b → wt2Is1DPAOn a m γ → wt2Is1DPAOn m b γ → wt2Is1DPAOn a b γ := by
    rintro a m b γ ham hmb ⟨hC1, ts₁, hlen1, hpw1, hhead1, hlast1, haff1⟩
      ⟨hC2, ts₂, hlen2, hpw2, hhead2, hlast2, haff2⟩
    have hIcc_union : Set.Icc a b = Set.Icc a m ∪ Set.Icc m b := by
      ext x; simp only [Set.mem_Icc, Set.mem_union]
      constructor
      · rintro ⟨hxa, hxb⟩
        rcases le_total x m with hxm | hmx
        · exact Or.inl ⟨hxa, hxm⟩
        · exact Or.inr ⟨hmx, hxb⟩
      · rintro (⟨hxa, hxm⟩ | ⟨hmx, hxb⟩) <;> constructor <;> linarith
    have hCont_ab : ContinuousOn γ (Set.Icc a b) := by
      rw [hIcc_union]
      exact ContinuousOn.union_of_isClosed hC1 hC2 isClosed_Icc isClosed_Icc
    rcases hts2_eq : ts₂ with _ | ⟨x₀, _ | ⟨x₁, tl₂⟩⟩
    · rw [hts2_eq] at hlen2; simp at hlen2
    · rw [hts2_eq] at hlen2; simp at hlen2
    have hx₀_eq : m = x₀ := by
      rw [hts2_eq, List.head?_cons, Option.some.injEq] at hhead2
      exact hhead2.symm
    subst x₀
    let rest₂ : List ℝ := x₁ :: tl₂
    have hrest2_ne : rest₂ ≠ [] := List.cons_ne_nil x₁ tl₂
    have hne1 : ts₁ ≠ [] := by intro h; rw [h] at hlen1; simp at hlen1
    have hts1_last : ts₁.getLast hne1 = m := by
      rw [List.getLast?_eq_some_getLast hne1, Option.some.injEq] at hlast1
      exact hlast1
    have hts1_le_m : ∀ x ∈ ts₁, x ≤ m := by
      intro x hx
      have hsp : ts₁ = ts₁.dropLast ++ [ts₁.getLast hne1] := (List.dropLast_append_getLast hne1).symm
      have hx' : x ∈ ts₁.dropLast ++ [ts₁.getLast hne1] := hsp ▸ hx
      have hpw1' : List.Pairwise (· < ·) (ts₁.dropLast ++ [ts₁.getLast hne1]) := hsp ▸ hpw1
      rcases List.mem_append.mp hx' with hdl | heq
      · have hlt := (List.pairwise_append.mp hpw1').2.2 x hdl _ (List.mem_singleton_self _)
        rw [hts1_last] at hlt; exact le_of_lt hlt
      · rw [List.mem_singleton.mp heq, hts1_last]
    have hpw2_cons := List.pairwise_cons.mp (hts2_eq ▸ hpw2)
    let ts : List ℝ := ts₁ ++ rest₂
    refine ⟨hCont_ab, ts, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp [ts, rest₂]; simp; omega
    · exact List.pairwise_append.mpr ⟨hpw1, hpw2_cons.2,
        fun x hx y hy => lt_of_le_of_lt (hts1_le_m x hx) (hpw2_cons.1 y hy)⟩
    · rcases hts1_eq : ts₁ with _ | ⟨hd₁, tl₁⟩
      · exact False.elim (hne1 hts1_eq)
      · dsimp [ts]
        rw [hts1_eq] at hhead1 ⊢
        exact hhead1
    · dsimp [ts]
      rw [List.getLast?_append_of_ne_nil ts₁ hrest2_ne]
      rw [hts2_eq] at hlast2
      exact hlast2
    · intro i hi
      dsimp only
      intro α hα
      have hi_len : i + 1 < ts₁.length + rest₂.length := by simpa [ts] using hi
      by_cases hi1 : i + 1 < ts₁.length
      · have hi0 : i < ts₁.length := Nat.lt_of_succ_lt hi1
        have he0 : ts[i]'(Nat.lt_of_succ_lt hi) = ts₁[i]'hi0 := List.getElem_append_left hi0
        have he1 : ts[i + 1]'hi = ts₁[i + 1]'hi1 := List.getElem_append_left hi1
        rw [he0, he1]
        exact haff1 i hi1 α hα
      · rcases eq_or_lt_of_le (not_lt.mp hi1) with hi_mid | hi_right
        · have hi0 : i < ts₁.length := by omega
          have he0 : ts[i]'(Nat.lt_of_succ_lt hi) = m := by
            rw [List.getElem_append_left hi0]
            have hidx : i = ts₁.length - 1 := by omega
            have hgl : ts₁[ts₁.length - 1]'(by omega) = ts₁.getLast hne1 :=
              (List.getLast_eq_getElem hne1).symm
            simp only [hidx, hgl, hts1_last]
          have he1 : ts[i + 1]'hi = x₁ := by
            have hidx : i + 1 = ts₁.length := hi_mid.symm
            have hge : ts[i + 1]'hi = rest₂[i + 1 - ts₁.length]'(by omega) :=
              List.getElem_append_right (by omega)
            rw [hge]
            simp [hidx, rest₂]
          have h2_0 : 0 + 1 < ts₂.length := by rw [hts2_eq]; simp
          have h2_e0 : ts₂[0]'(Nat.lt_of_succ_lt h2_0) = m := by simp [hts2_eq]
          have h2_e1 : ts₂[1]'h2_0 = x₁ := by simp [hts2_eq]
          rw [he0, he1, ← h2_e0, ← h2_e1]
          exact haff2 0 h2_0 α hα
        · let j : ℕ := i - ts₁.length
          have hj1 : j + 1 < rest₂.length := by omega
          have hj0 : j < rest₂.length := Nat.lt_of_succ_lt hj1
          have he0 : ts[i]'(Nat.lt_of_succ_lt hi) = rest₂[j]'hj0 := by
            rw [List.getElem_append_right (by omega)]
          have he1 : ts[i + 1]'hi = rest₂[j + 1]'hj1 := by
            rw [List.getElem_append_right (by omega)]
            congr 1; omega
          have hts2_j : (j + 1) + 1 < ts₂.length := by rw [hts2_eq]; dsimp [rest₂] at hj1; simp; omega
          have h2_e0 : ts₂[j + 1]'(Nat.lt_of_succ_lt hts2_j) = rest₂[j]'hj0 := by simp [hts2_eq, rest₂]
          have h2_e1 : ts₂[(j + 1) + 1]'hts2_j = rest₂[j + 1]'hj1 := by simp [hts2_eq, rest₂]
          rw [he0, he1, ← h2_e0, ← h2_e1]
          exact haff2 (j + 1) hts2_j α hα

  let R₀ : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)
  have hConv_R₀ : Convex ℝ R₀ := (convex_Icc 0 1).prod (convex_Icc (-1 / 2) (1 / 2))
  have hSeg_in_tris : ∀ P_a ∈ R₀, ∀ P_b ∈ R₀,
      segment ℝ P_a P_b ⊆ {p : ℝ × ℝ | ∃ T ∈ bTris, p ∈ triHull2D T} := by
    intro P_a hPa P_b hPb
    rw [← hCover_b]
    exact hConv_R₀.segment_subset hPa hPb

  have hHoriz_PA : ∀ s₀ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      wt2Is1DPAOn 0 1 (fun θ => F_raw (θ, s₀)) := by
    intro s₀ hs₀
    rcases hε_m with hpos | hneg
    · have hσ1 : σ₀ = 1 := by dsimp [σ₀]; rw [hpos]; norm_num
      have hEq_fn : (fun θ => F_raw (θ, s₀)) =
          (fun t => f_band ((1 - (t - 0) / (1 - 0)) • ((0 : ℝ), s₀) +
                            ((t - 0) / (1 - 0)) • ((1 : ℝ), s₀))) := by
        funext θ
        dsimp only [F_raw, wt2TauTheta]
        rw [hσ1, if_pos zero_le_one]
        congr 1
        ext <;> simp <;> ring
      rw [hEq_fn]
      exact hSlice f_band bTris hCont_f hDet_b hAff_b 0 1 (0, s₀) (1, s₀) zero_lt_one
        (hSeg_in_tris (0, s₀) ⟨⟨le_rfl, zero_le_one⟩, hs₀⟩ (1, s₀) ⟨⟨zero_le_one, le_rfl⟩, hs₀⟩)
    · have hσm1 : σ₀ = -1 := by dsimp [σ₀]; rw [hneg]; norm_num
      have hPart1 : wt2Is1DPAOn 0 (3 / 4) (fun θ => F_raw (θ, s₀)) := by
        have hEq1 : (fun θ => F_raw (θ, s₀)) =
            (fun t => f_band ((1 - (t - 0) / (3 / 4 - 0)) • ((3 / 4 : ℝ), s₀) +
                              ((t - 0) / (3 / 4 - 0)) • ((0 : ℝ), s₀))) := by
          funext θ
          dsimp only [F_raw, wt2TauTheta]
          rw [hσm1, if_neg (by norm_num : ¬ (0 ≤ (-1 : ℝ)))]
          congr 1
          ext <;> simp <;> ring
        rw [hEq1]
        exact hSlice f_band bTris hCont_f hDet_b hAff_b 0 (3 / 4) (3 / 4, s₀) (0, s₀) (by norm_num)
          (hSeg_in_tris (3 / 4, s₀) ⟨⟨by norm_num, by norm_num⟩, hs₀⟩
                        (0, s₀) ⟨⟨le_rfl, zero_le_one⟩, hs₀⟩)
      have hPart2_raw : wt2Is1DPAOn (3 / 4) 1
          (fun t => f_band ((1 - (t - 3 / 4) / (1 - 3 / 4)) • ((1 : ℝ), s₀) +
                            ((t - 3 / 4) / (1 - 3 / 4)) • ((3 / 4 : ℝ), s₀))) :=
        hSlice f_band bTris hCont_f hDet_b hAff_b (3 / 4) 1 (1, s₀) (3 / 4, s₀) (by norm_num)
          (hSeg_in_tris (1, s₀) ⟨⟨zero_le_one, le_rfl⟩, hs₀⟩
                        (3 / 4, s₀) ⟨⟨by norm_num, by norm_num⟩, hs₀⟩)
      have hPart2 : wt2Is1DPAOn (3 / 4) 1 (fun θ => F_raw (θ, s₀)) := by
        have hSh := hPA_shift_x (3 / 4) 1 1 _ hPart2_raw
        have hEq2 : (fun θ => F_raw (θ, s₀)) =
            (fun t => ((f_band ((1 - (t - 3 / 4) / (1 - 3 / 4)) • ((1 : ℝ), s₀) +
                                ((t - 3 / 4) / (1 - 3 / 4)) • ((3 / 4 : ℝ), s₀))).1 + 1,
                       (f_band ((1 - (t - 3 / 4) / (1 - 3 / 4)) • ((1 : ℝ), s₀) +
                                ((t - 3 / 4) / (1 - 3 / 4)) • ((3 / 4 : ℝ), s₀))).2)) := by
          funext θ
          have hlin : (1 - (θ - 3 / 4) / (1 - 3 / 4)) • ((1 : ℝ), s₀) +
              ((θ - 3 / 4) / (1 - 3 / 4)) • ((3 / 4 : ℝ), s₀) = ((3 / 4 - θ) + 1, s₀) := by
            ext <;> simp <;> ring
          rw [hlin, hPer_f (3 / 4 - θ) s₀, hneg]
          dsimp only [F_raw, wt2TauTheta]
          rw [hσm1, if_neg (by norm_num : ¬ (0 ≤ (-1 : ℝ)))]
          ext <;> simp
        rwa [← hEq2] at hSh
      exact hPA_concat 0 (3 / 4) 1 _ (by norm_num) (by norm_num) hPart1 hPart2

  have hVert_PA : wt2Is1DPAOn (-1 / 2) (1 / 2) (fun s => F_raw (0, s)) := by
    let x₀ : ℝ := wt2TauTheta σ₀ 0
    have hx₀_in : x₀ ∈ Set.Icc (0 : ℝ) 1 := by
      dsimp only [x₀, wt2TauTheta]
      rcases hσ₀ with h1 | h1 <;> rw [h1]
      · simp [zero_le_one]
      · norm_num
    have hEq_v : (fun s => F_raw (0, s)) =
        (fun t => f_band ((1 - (t - (-1 / 2)) / (1 / 2 - (-1 / 2))) • (x₀, (-1 / 2 : ℝ)) +
                          ((t - (-1 / 2)) / (1 / 2 - (-1 / 2))) • (x₀, (1 / 2 : ℝ)))) := by
      funext s
      dsimp only [F_raw, x₀]
      congr 1
      ext <;> simp <;> ring
    rw [hEq_v]
    exact hSlice f_band bTris hCont_f hDet_b hAff_b (-1 / 2) (1 / 2) (x₀, -1 / 2) (x₀, 1 / 2)
      (by norm_num)
      (hSeg_in_tris (x₀, -1 / 2) ⟨hx₀_in, ⟨le_rfl, by norm_num⟩⟩
                    (x₀, 1 / 2) ⟨hx₀_in, ⟨by norm_num, le_rfl⟩⟩)

  obtain ⟨hSqPer1, hMerPer, e_col, r_inv, q_inv,
    he_cont, hr_cont, hq_cont, he_maps, hr_maps,
    h_erq, h_re, he_tmer, h_tmer_r, h_outer_r, he_mer, h_waist⟩ := hChart

  have hSqPer1_int : ∀ (u : ℝ) (m : ℤ), sqPerimParam 1 (8 * (u + (m : ℝ))) = sqPerimParam 1 (8 * u) := by
    intro u m
    induction m using Int.induction_on with
    | zero => simp
    | succ n ih =>
        push_cast at ih ⊢
        have heq : u + ((n : ℝ) + 1) = (u + (n : ℝ)) + 1 := by ring
        rw [heq, hSqPer1 (u + (n : ℝ)), ih]
    | pred n ih =>
        push_cast at ih ⊢
        have heq : u + -(n : ℝ) = (u + (-(n : ℝ) - 1)) + 1 := by ring
        have hst := hSqPer1 (u + (-(n : ℝ) - 1))
        rw [← heq, ih] at hst
        exact hst.symm

  have hRim_global : ∀ (u : ℝ) (s : ℝ), s ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) →
      let xy := sqPerimParam 1 (8 * u)
      wtMerTorusProj (f_band (u, s)) = e_rim (BraidClosure.mkR3 xy.1 xy.2 s) := by
    intro u s hs
    dsimp only
    let m : ℤ := Int.floor u
    let r₀ : ℝ := u - (m : ℝ)
    have hr₀ : r₀ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by dsimp only [r₀, m]; linarith [Int.floor_le u],
       by dsimp only [r₀, m]; linarith [Int.lt_floor_add_one u]⟩
    have hu_eq : u = r₀ + (m : ℝ) := by dsimp only [r₀]; ring
    have h1 : wtMerTorusProj (f_band (u, s)) = wtMerTorusProj (f_band (r₀, s)) := by
      rw [hu_eq, hf_shift r₀ s m]
      have hcast : (m : ℝ) * σ₀ = ((m * ε_m : ℤ) : ℝ) := by dsimp only [σ₀]; push_cast; rfl
      rw [hcast]
      exact hMerPer (f_band (r₀, s)) (m * ε_m)
    rw [h1, hRim_f r₀ hr₀ s hs]
    have hsq : sqPerimParam 1 (8 * u) = sqPerimParam 1 (8 * r₀) := by
      rw [hu_eq, hSqPer1_int r₀ m]
    rw [hsq]

  refine ⟨σ₀, hσ₀, hCont_F, hPer_F, hInj_F,
    hHoriz_PA 0 ⟨by norm_num, by norm_num⟩,
    hHoriz_PA (-1 / 2) ⟨le_rfl, by norm_num⟩,
    hHoriz_PA (1 / 2) ⟨by norm_num, le_rfl⟩,
    hVert_PA, ?_⟩

  intro σ₂ Φ hσ₂ hIso_Φ hΦ_band
  obtain ⟨G_fwd, G_inv, hGf_cont, hGi_cont, hG_inv, hG_outer, hG_inner⟩ := hSusp Φ hIso_Φ

  let Ψ_col : Torus3 → Torus3 := fun p =>
    if p ∈ wtCutRcol then e_col (r_inv p, G_fwd (r_inv p, q_inv p)) else p
  let Ψ_col_inv : Torus3 → Torus3 := fun p =>
    if p ∈ wtCutRcol then e_col (r_inv p, G_inv (r_inv p, q_inv p)) else p

  let S_col : Set (ℝ × wtTorus2) := Set.Icc (1 / 8 : ℝ) (1 / 4) ×ˢ Set.univ
  have hMaps_rq : Set.MapsTo (fun p : Torus3 => (r_inv p, q_inv p)) wtCutRcol S_col :=
    fun p hp => ⟨hr_maps hp, trivial⟩
  have hCont_rq : ContinuousOn (fun p : Torus3 => (r_inv p, q_inv p)) wtCutRcol :=
    hr_cont.prodMk hq_cont

  have hCont_Ψ : ContinuousOn Ψ_col wtCutRcol := by
    have hCompG : ContinuousOn (fun p => G_fwd (r_inv p, q_inv p)) wtCutRcol :=
      hGf_cont.comp hCont_rq hMaps_rq
    have hMapsE : Set.MapsTo (fun p => (r_inv p, G_fwd (r_inv p, q_inv p))) wtCutRcol S_col :=
      fun p hp => ⟨hr_maps hp, trivial⟩
    refine (he_cont.comp (hr_cont.prodMk hCompG) hMapsE).congr ?_
    intro p hp; dsimp [Ψ_col]; exact if_pos hp

  have hCont_Ψ_inv : ContinuousOn Ψ_col_inv wtCutRcol := by
    have hCompG : ContinuousOn (fun p => G_inv (r_inv p, q_inv p)) wtCutRcol :=
      hGi_cont.comp hCont_rq hMaps_rq
    have hMapsE : Set.MapsTo (fun p => (r_inv p, G_inv (r_inv p, q_inv p))) wtCutRcol S_col :=
      fun p hp => ⟨hr_maps hp, trivial⟩
    refine (he_cont.comp (hr_cont.prodMk hCompG) hMapsE).congr ?_
    intro p hp; dsimp [Ψ_col_inv]; exact if_pos hp

  have hMaps_Ψ_rcol : Set.MapsTo Ψ_col wtCutRcol wtCutRcol := by
    intro p hp; dsimp [Ψ_col]; rw [if_pos hp]; exact he_maps ⟨hr_maps hp, trivial⟩

  have hMaps_Ψinv_rcol : Set.MapsTo Ψ_col_inv wtCutRcol wtCutRcol := by
    intro p hp; dsimp [Ψ_col_inv]; rw [if_pos hp]; exact he_maps ⟨hr_maps hp, trivial⟩

  have hMaps_Ψ_tmer : Set.MapsTo Ψ_col wtCutTmerModel wtCutTmerModel := by
    intro p hp
    obtain ⟨hp_rcol, hr_eq⟩ := h_tmer_r p hp
    dsimp [Ψ_col]; rw [if_pos hp_rcol, hr_eq]
    exact he_tmer _

  have hMaps_Ψinv_tmer : Set.MapsTo Ψ_col_inv wtCutTmerModel wtCutTmerModel := by
    intro p hp
    obtain ⟨hp_rcol, hr_eq⟩ := h_tmer_r p hp
    dsimp [Ψ_col_inv]; rw [if_pos hp_rcol, hr_eq]
    exact he_tmer _

  refine ⟨Ψ_col, Ψ_col_inv, hCont_Ψ, hCont_Ψ_inv, hMaps_Ψ_rcol, hMaps_Ψinv_rcol,
    hMaps_Ψ_tmer, hMaps_Ψinv_tmer, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hp' : Ψ_col p ∈ wtCutRcol := hMaps_Ψ_rcol hp
    have hr_in : r_inv p ∈ Set.Icc (1 / 8 : ℝ) (1 / 4) := hr_maps hp
    have hΨ_eq : Ψ_col p = e_col (r_inv p, G_fwd (r_inv p, q_inv p)) := if_pos hp
    dsimp [Ψ_col_inv]
    rw [if_pos hp', hΨ_eq]
    obtain ⟨her, heq⟩ := h_erq (r_inv p) hr_in (G_fwd (r_inv p, q_inv p))
    rw [her, heq, (hG_inv (r_inv p) hr_in (q_inv p)).1]
    exact h_re p hp
  · intro p hp
    have hp' : Ψ_col_inv p ∈ wtCutRcol := hMaps_Ψinv_rcol hp
    have hr_in : r_inv p ∈ Set.Icc (1 / 8 : ℝ) (1 / 4) := hr_maps hp
    have hΨ_eq : Ψ_col_inv p = e_col (r_inv p, G_inv (r_inv p, q_inv p)) := if_pos hp
    dsimp [Ψ_col]
    rw [if_pos hp', hΨ_eq]
    obtain ⟨her, heq⟩ := h_erq (r_inv p) hr_in (G_inv (r_inv p, q_inv p))
    rw [her, heq, (hG_inv (r_inv p) hr_in (q_inv p)).2]
    exact h_re p hp
  · intro x hx_cl hm_eq
    obtain ⟨hp_rcol, hr_eq⟩ := h_outer_r x hx_cl hm_eq
    constructor
    · dsimp [Ψ_col]
      rw [if_pos hp_rcol, hr_eq, (hG_outer (q_inv (torus3Proj x))).1, ← hr_eq]
      exact h_re (torus3Proj x) hp_rcol
    · dsimp [Ψ_col_inv]
      rw [if_pos hp_rcol, hr_eq, (hG_outer (q_inv (torus3Proj x))).2, ← hr_eq]
      exact h_re (torus3Proj x) hp_rcol
  · intro x hx_cl hm_eq hx2_ge
    obtain ⟨θ, z, hz, hproj_eq, hs_mem, hP3_eq⟩ := h_waist σ₀ σ₂ x hσ₀ hσ₂ hx_cl hm_eq hx2_ge
    have hr18 : (1 / 8 : ℝ) ∈ Set.Icc (1 / 8 : ℝ) (1 / 4) := ⟨le_rfl, by norm_num⟩
    let q_θz : wtTorus2 := (QuotientAddGroup.mk θ, QuotientAddGroup.mk z)
    have h_ecol_θz : torus3Proj x = e_col (1 / 8, q_θz) := by
      rw [hproj_eq, ← he_mer (θ, z)]
    have hp_rcol : torus3Proj x ∈ wtCutRcol := by
      rw [h_ecol_θz]; exact he_maps ⟨hr18, trivial⟩
    dsimp [Ψ_col_inv]
    rw [if_pos hp_rcol, h_ecol_θz]
    obtain ⟨her, heq⟩ := h_erq (1 / 8) hr18 q_θz
    rw [her, heq, hG_inner (θ, z), he_mer (Φ (θ, z)), hΦ_band θ z hz]
    change wtMerTorusProj (f_band (wt2TauTheta σ₀ θ, wt2TauS σ₂ z)) = e_rim (wtP3MapU σ₀ σ₂ x)
    rw [hRim_global (wt2TauTheta σ₀ θ) (wt2TauS σ₂ z) hs_mem, hP3_eq]


theorem periodic_strip_sector_degree_and_double_rim_extension : (∀ G₀ : ℝ × ℝ → ℝ × ℝ,
      Continuous G₀ →
      (∀ θ s : ℝ, G₀ (θ + 1, s) = ((G₀ (θ, s)).1 + 1, (G₀ (θ, s)).2)) →
      (∀ p₁ p₂ : ℝ × ℝ,
        p₁.2 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) →
        p₂.2 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) →
        ∀ k n : ℤ,
          G₀ p₁ = ((G₀ p₂).1 + (k : ℝ), (G₀ p₂).2 + (n : ℝ)) →
          p₁ = (p₂.1 + (k : ℝ), p₂.2) ∧ n = 0) →
      (∀ θ : ℝ, G₀ (θ, 0) = (θ, 1 / 2)) →
      ∃ σ₂ : ℝ,
        (σ₂ = 1 ∨ σ₂ = -1) ∧
        (let G₁ : ℝ × ℝ → ℝ × ℝ := fun p => G₀ (p.1, wt2TauS σ₂ p.2)
         (∀ θ : ℝ, G₁ (θ, 1 / 2) = (θ, 1 / 2)) ∧
         (∀ θ : ℝ, ∀ z ∈ Set.Ico (1 / 8 : ℝ) (1 / 2), (G₁ (θ, z)).2 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) ∧
         (∀ θ : ℝ, ∀ z ∈ Set.Ioc (1 / 2 : ℝ) (7 / 8), (G₁ (θ, z)).2 ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2)))) ∧
    (∀ G₂ : ℝ × ℝ → ℝ × ℝ,
      Continuous G₂ →
      (∀ θ z : ℝ, G₂ (θ + 1, z) = ((G₂ (θ, z)).1 + 1, (G₂ (θ, z)).2)) →
      (∀ p₁ p₂ : ℝ × ℝ,
        p₁.2 ∈ Set.Icc (1 / 8 : ℝ) (7 / 8) →
        p₂.2 ∈ Set.Icc (1 / 8 : ℝ) (7 / 8) →
        ∀ k n : ℤ,
          G₂ p₁ = ((G₂ p₂).1 + (k : ℝ), (G₂ p₂).2 + (n : ℝ)) →
          p₁ = (p₂.1 + (k : ℝ), p₂.2) ∧ n = 0) →
      (∀ θ : ℝ, G₂ (θ, 1 / 8) = (θ, 1 / 8)) →
      (∀ θ : ℝ, G₂ (θ, 1 / 2) = (θ, 1 / 2)) →
      (∀ θ : ℝ, ∀ z ∈ Set.Ioo (1 / 8 : ℝ) (1 / 2), (G₂ (θ, z)).2 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) →
      (∀ θ : ℝ, ∀ z ∈ Set.Ioc (1 / 2 : ℝ) (7 / 8), (G₂ (θ, z)).2 ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2)) →
      (∀ θ : ℝ, ∀ z ∈ Set.Icc (1 / 8 : ℝ) (1 / 2), (G₂ (θ, z)).2 ∈ Set.Icc (1 / 8 : ℝ) (1 / 2)) ∧
      (∀ θ : ℝ, ∀ z ∈ Set.Ioc (1 / 2 : ℝ) (7 / 8), (G₂ (θ, z)).2 - 1 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 8))) ∧
    (∀ G₃ : ℝ × ℝ → ℝ × ℝ,
      Continuous G₃ →
      (∀ θ z : ℝ, G₃ (θ + 1, z) = ((G₃ (θ, z)).1 + 1, (G₃ (θ, z)).2)) →
      (∀ p₁ p₂ : ℝ × ℝ,
        p₁.2 ∈ Set.Icc (1 / 8 : ℝ) (7 / 8) →
        p₂.2 ∈ Set.Icc (1 / 8 : ℝ) (7 / 8) →
        ∀ k n : ℤ,
          G₃ p₁ = ((G₃ p₂).1 + (k : ℝ), (G₃ p₂).2 + (n : ℝ)) →
          p₁ = (p₂.1 + (k : ℝ), p₂.2) ∧ n = 0) →
      (∀ θ : ℝ, G₃ (θ, 1 / 8) = (θ, 1 / 8)) →
      (∀ θ : ℝ, G₃ (θ, 7 / 8) = (θ, 7 / 8)) →
      (∀ θ : ℝ, ∀ z ∈ Set.Ioo (1 / 8 : ℝ) (7 / 8), (G₃ (θ, z)).2 ∈ Set.Ioo (1 / 8 : ℝ) (7 / 8)) →
      wt2Is1DPAOn (1 / 8) (7 / 8) (fun z => G₃ (0, z)) →
      ∃ Φ₃ Φ₃_inv : ℝ × ℝ → ℝ × ℝ,
        wt2IsZ2EquivBij Φ₃ Φ₃_inv ∧
        (∀ θ : ℝ, ∀ z ∈ Set.Icc (1 / 8 : ℝ) (7 / 8), Φ₃ (θ, z) = G₃ (θ, z)) ∧
        (∀ θ : ℝ, ∀ n : ℤ, Φ₃ (θ, 1 / 8 + (n : ℝ)) = (θ, 1 / 8 + (n : ℝ))) ∧
        wt2Is1DPAOn (1 / 8) (9 / 8) (fun z => Φ₃ (0, z))) :=
by
  classical
  
  have hShift1 : ∀ (F : ℝ × ℝ → ℝ × ℝ),
      (∀ θ s : ℝ, F (θ + 1, s) = ((F (θ, s)).1 + 1, (F (θ, s)).2)) →
      ∀ (k : ℤ) (θ s : ℝ), F (θ + (k : ℝ), s) = ((F (θ, s)).1 + (k : ℝ), (F (θ, s)).2) := by
    intro F hPer k
    refine Int.induction_on k ?_ ?_ ?_
    · intro θ s
      simp
    · intro i ih θ s
      push_cast at ih ⊢
      rw [← add_assoc, hPer (θ + (i : ℝ)) s, ih θ s]
      ext
      · dsimp; ring
      · rfl
    · intro i ih θ s
      push_cast at ih ⊢
      have h1 := hPer (θ + (-(i : ℝ) - 1)) s
      have h2 : θ + (-(i : ℝ) - 1) + 1 = θ + -(i : ℝ) := by ring
      rw [h2, ih θ s] at h1
      have hf1 := congrArg Prod.fst h1
      have hf2 := congrArg Prod.snd h1
      dsimp at hf1 hf2
      ext <;> dsimp <;> linarith

  
  let Ω₀ : Set (ℝ × ℝ) := {q : ℝ × ℝ | q ≠ (0, 0)}
  let ψ₀ : ℝ × ℝ → AddCircle (1 : ℝ) := fun q =>
    if |q.1| ≤ q.2 then QuotientAddGroup.mk ((1 / 2 : ℝ) - q.1 / (2 * q.2)) else 0
  let ψ_til₀ : ℝ × ℝ → ℝ := fun q =>
    max 0 (min 1 ((1 / 2 : ℝ) - q.1 / (2 * q.2)))

  have hCoe_one : (QuotientAddGroup.mk (1 : ℝ) : AddCircle (1 : ℝ)) = 0 :=
    AddCircle.coe_period (1 : ℝ)
  have hCoe_zero : (QuotientAddGroup.mk (0 : ℝ) : AddCircle (1 : ℝ)) = 0 := rfl

  have hCont_ψ₀ : ContinuousOn ψ₀ Ω₀ := by
    rw [continuousOn_iff_continuous_domRestrict]
    let A_pos : Set ↥Ω₀ := {q : ↥Ω₀ | |q.1.1| ≤ q.1.2}
    let A_neg : Set ↥Ω₀ := {q : ↥Ω₀ | q.1.2 ≤ |q.1.1|}
    have hCl_pos : IsClosed A_pos :=
      isClosed_le ((continuous_fst.comp continuous_subtype_val).abs)
        (continuous_snd.comp continuous_subtype_val)
    have hCl_neg : IsClosed A_neg :=
      isClosed_le (continuous_snd.comp continuous_subtype_val)
        ((continuous_fst.comp continuous_subtype_val).abs)
    have hPos_y : ∀ q ∈ A_pos, 0 < q.1.2 := by
      intro q hq
      have hq_le : |q.1.1| ≤ q.1.2 := hq
      have hnn : 0 ≤ q.1.2 := le_trans (abs_nonneg q.1.1) hq_le
      rcases eq_or_lt_of_le hnn with hy0 | hy_pos
      · exfalso
        have hx0 : |q.1.1| ≤ 0 := by linarith
        have hqx : q.1.1 = 0 := abs_eq_zero.mp (le_antisymm hx0 (abs_nonneg _))
        exact q.2 (Prod.ext hqx hy0.symm)
      · exact hy_pos
    let g_pos : ↥Ω₀ → AddCircle (1 : ℝ) := fun q =>
      QuotientAddGroup.mk ((1 / 2 : ℝ) - q.1.1 / (2 * q.1.2))
    have hCont_gpos : ContinuousOn g_pos A_pos := by
      refine QuotientAddGroup.continuous_mk.comp_continuousOn ?_
      refine continuousOn_const.sub ?_
      refine ContinuousOn.div (continuous_fst.comp continuous_subtype_val).continuousOn
        (continuousOn_const.mul (continuous_snd.comp continuous_subtype_val).continuousOn) ?_
      intro q hq
      have hy := hPos_y q hq
      linarith
    have hCont_on_pos : ContinuousOn (Ω₀.domRestrict ψ₀) A_pos := by
      refine hCont_gpos.congr ?_
      intro q hq
      dsimp only [Set.domRestrict, ψ₀, g_pos]
      exact ite_eq_left hq
    have hZero_neg : ∀ q ∈ A_neg, Ω₀.domRestrict ψ₀ q = 0 := by
      intro q hq
      dsimp only [Set.domRestrict, ψ₀]
      by_cases hle : |q.1.1| ≤ q.1.2
      · rw [ite_eq_left hle]
        have hy_pos : 0 < q.1.2 := hPos_y q hle
        have habs_eq : |q.1.1| = q.1.2 := le_antisymm hle hq
        rcases (abs_eq (le_of_lt hy_pos)).mp habs_eq with hx_eq | hx_eq
        · have hw : (1 / 2 : ℝ) - q.1.1 / (2 * q.1.2) = 0 := by
            rw [hx_eq]
            field_simp [ne_of_gt hy_pos]
            ring
          rw [hw, hCoe_zero]
        · have hw : (1 / 2 : ℝ) - q.1.1 / (2 * q.1.2) = 1 := by
            rw [hx_eq]
            field_simp [ne_of_gt hy_pos]
            ring
          rw [hw, hCoe_one]
      · exact ite_eq_right hle
    have hCont_on_neg : ContinuousOn (Ω₀.domRestrict ψ₀) A_neg :=
      continuousOn_const.congr (fun q hq => hZero_neg q hq)
    have hUnion : A_pos ∪ A_neg = Set.univ := by
      ext q
      simp only [Set.mem_union, Set.mem_univ, iff_true, A_pos, A_neg, Set.mem_ofPred_eq]
      exact le_total |q.1.1| q.1.2
    rw [← continuousOn_univ, ← hUnion]
    exact hCont_on_pos.union_of_isClosed hCont_on_neg hCl_pos hCl_neg

  have hCont_ψtil : ContinuousOn ψ_til₀ {q : ℝ × ℝ | 0 < q.2} := by
    change ContinuousOn ((fun w : ℝ => max 0 (min 1 w)) ∘
      (fun q : ℝ × ℝ => (1 / 2 : ℝ) - q.1 / (2 * q.2))) {q : ℝ × ℝ | 0 < q.2}
    refine (continuous_const.max (continuous_const.min continuous_id)).comp_continuousOn ?_
    refine continuousOn_const.sub ?_
    refine ContinuousOn.div continuous_fst.continuousOn
      (continuousOn_const.mul continuous_snd.continuousOn) ?_
    intro q hq
    change 0 < q.2 at hq
    linarith

  have hLift_ψtil : ∀ q : ℝ × ℝ, 0 < q.2 →
      (QuotientAddGroup.mk (ψ_til₀ q) : AddCircle (1 : ℝ)) = ψ₀ q := by
    intro q hq
    dsimp only [ψ_til₀, ψ₀]
    have h2q : (0 : ℝ) < 2 * q.2 := by linarith
    by_cases hle : |q.1| ≤ q.2
    · rw [ite_eq_left hle]
      rcases abs_le.mp hle with ⟨hq_lo, hq_hi⟩
      have hw0 : 0 ≤ (1 / 2 : ℝ) - q.1 / (2 * q.2) := by
        have hEq : (1 / 2 : ℝ) - q.1 / (2 * q.2) = (q.2 - q.1) / (2 * q.2) := by
          field_simp [ne_of_gt hq]
        rw [hEq]
        exact div_nonneg (by linarith) (le_of_lt h2q)
      have hw1 : (1 / 2 : ℝ) - q.1 / (2 * q.2) ≤ 1 := by
        have hEq : 1 - ((1 / 2 : ℝ) - q.1 / (2 * q.2)) = (q.2 + q.1) / (2 * q.2) := by
          field_simp [ne_of_gt hq]
          ring
        have hnn : 0 ≤ 1 - ((1 / 2 : ℝ) - q.1 / (2 * q.2)) := by
          rw [hEq]
          exact div_nonneg (by linarith) (le_of_lt h2q)
        linarith
      rw [min_eq_right hw1, max_eq_right hw0]
    · rw [ite_eq_right hle]
      have hgt : q.2 < |q.1| := not_le.mp hle
      rcases lt_abs.mp hgt with hq_pos | hq_neg
      · have hw_neg : (1 / 2 : ℝ) - q.1 / (2 * q.2) < 0 := by
          have hEq : (1 / 2 : ℝ) - q.1 / (2 * q.2) = (q.2 - q.1) / (2 * q.2) := by
            field_simp [ne_of_gt hq]
          rw [hEq]
          exact div_neg_of_neg_of_pos (by linarith) h2q
        rw [min_eq_right (by linarith), max_eq_left (le_of_lt hw_neg), hCoe_zero]
      · have hw_gt1 : 1 < (1 / 2 : ℝ) - q.1 / (2 * q.2) := by
          have hEq : ((1 / 2 : ℝ) - q.1 / (2 * q.2)) - 1 = (-q.1 - q.2) / (2 * q.2) := by
            field_simp [ne_of_gt hq]
            ring
          have hpos : 0 < ((1 / 2 : ℝ) - q.1 / (2 * q.2)) - 1 := by
            rw [hEq]
            exact div_pos (by linarith) h2q
          linarith
        rw [min_eq_left (le_of_lt hw_gt1), max_eq_right zero_le_one, hCoe_one]

  have hSurf : ∀ (a b x_star y_star : ℝ) (F : ℝ × ℝ → ℝ × ℝ),
      a < b →
      Continuous F →
      (∀ θ s : ℝ, F (θ + 1, s) = ((F (θ, s)).1 + 1, (F (θ, s)).2)) →
      (∀ θ : ℝ, (F (θ, a)).2 < y_star) →
      (∀ θ : ℝ, y_star < (F (θ, b)).2) →
      ∃ θ : ℝ, ∃ s ∈ Set.Ioo a b, F (θ, s) = (x_star, y_star) := by
    intro a b x_star y_star F hab hCont hPer hBot hTop
    by_contra hNoHit
    let F₀ : ℝ × ℝ → ℝ × ℝ := fun p => ((F p).1 - x_star, (F p).2 - y_star)
    have hCont₀ : Continuous F₀ :=
      ((continuous_fst.comp hCont).sub continuous_const).prodMk
        ((continuous_snd.comp hCont).sub continuous_const)
    have hPer₀ : ∀ θ s : ℝ, F₀ (θ + 1, s) = ((F₀ (θ, s)).1 + 1, (F₀ (θ, s)).2) := by
      intro θ s
      dsimp only [F₀]
      rw [hPer θ s]
      ext
      · dsimp; ring
      · rfl
    have hBot₀ : ∀ θ : ℝ, (F₀ (θ, a)).2 < 0 := fun θ => sub_neg.mpr (hBot θ)
    have hTop₀ : ∀ θ : ℝ, 0 < (F₀ (θ, b)).2 := fun θ => sub_pos.mpr (hTop θ)
    have hMiss : ∀ θ : ℝ, ∀ s ∈ Set.Icc a b, F₀ (θ, s) ≠ (0, 0) := by
      intro θ s ⟨hsa, hsb⟩ hZero
      have hx : (F (θ, s)).1 = x_star := by
        have h1 := congrArg Prod.fst hZero
        dsimp only [F₀] at h1
        linarith
      have hy : (F (θ, s)).2 = y_star := by
        have h2 := congrArg Prod.snd hZero
        dsimp only [F₀] at h2
        linarith
      have hne_a : s ≠ a := by
        rintro rfl
        have := hBot θ
        linarith
      have hne_b : s ≠ b := by
        rintro rfl
        have := hTop θ
        linarith
      exact hNoHit ⟨θ, s, ⟨lt_of_le_of_ne hsa hne_a.symm, lt_of_le_of_ne hsb hne_b⟩,
        Prod.ext hx hy⟩
    let K_unit : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc a b
    have hComp_K : IsCompact K_unit := isCompact_Icc.prod isCompact_Icc
    have hNe_K : K_unit.Nonempty := ⟨(0, a), ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, le_of_lt hab⟩⟩
    let g_bnd : ℝ × ℝ → ℝ := fun p => |(F₀ p).1 - p.1| + |(F₀ p).2|
    have hCont_gbnd : Continuous g_bnd :=
      (((continuous_fst.comp hCont₀).sub continuous_fst).abs).add
        ((continuous_snd.comp hCont₀).abs)
    obtain ⟨p_max, _, hp_max⟩ := hComp_K.exists_isMaxOn hNe_K hCont_gbnd.continuousOn
    have hp_max' : ∀ p ∈ K_unit, g_bnd p ≤ g_bnd p_max := isMaxOn_iff.mp hp_max
    let M : ℝ := g_bnd p_max
    have hM_nonneg : 0 ≤ M :=
      add_nonneg (abs_nonneg _) (abs_nonneg _)
    have hBnd_all : ∀ θ : ℝ, ∀ s ∈ Set.Icc a b,
        |(F₀ (θ, s)).1 - θ| ≤ M ∧ |(F₀ (θ, s)).2| ≤ M := by
      intro θ s hs
      let k : ℤ := Int.floor θ
      let θ₀ : ℝ := θ - (k : ℝ)
      have hθ₀_mem : θ₀ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by dsimp only [θ₀, k]; linarith [Int.floor_le θ],
         by dsimp only [θ₀, k]; linarith [Int.lt_floor_add_one θ]⟩
      have hsh : F₀ (θ, s) = ((F₀ (θ₀, s)).1 + (k : ℝ), (F₀ (θ₀, s)).2) := by
        have hθ_eq : (θ, s) = (θ₀ + (k : ℝ), s) := by
          dsimp only [θ₀]
          ext <;> simp
        rw [hθ_eq, hShift1 F₀ hPer₀ k θ₀ s]
      have hsum : |(F₀ (θ, s)).1 - θ| + |(F₀ (θ, s)).2| ≤ M := by
        have h1 : (F₀ (θ, s)).1 - θ = (F₀ (θ₀, s)).1 - θ₀ := by
          rw [hsh]
          dsimp only [θ₀]
          ring
        have h2 : (F₀ (θ, s)).2 = (F₀ (θ₀, s)).2 := by rw [hsh]
        rw [h1, h2]
        exact hp_max' (θ₀, s) ⟨hθ₀_mem, hs⟩
      exact ⟨by linarith [abs_nonneg ((F₀ (θ, s)).2)],
             by linarith [abs_nonneg ((F₀ (θ, s)).1 - θ)]⟩
    let N : ℝ := 2 * M + 1
    have hN_pos : 0 < N := by dsimp only [N]; linarith
    let A_dom := ↥(Set.Icc (-N) N)
    have : PreconnectedSpace A_dom := Subtype.preconnectedSpace isPreconnected_Icc
    have : PreconnectedSpace ↑unitInterval := Subtype.preconnectedSpace isPreconnected_Icc
    let s_of : ↑unitInterval → ℝ := fun t => (1 - t.1) * a + t.1 * b
    have hs_mem : ∀ t : ↑unitInterval, s_of t ∈ Set.Icc a b := by
      intro t
      rcases t.2 with ⟨ht0, ht1⟩
      dsimp only [s_of]
      exact ⟨by nlinarith, by nlinarith⟩
    let Φ_rect : ↑unitInterval × A_dom → ℝ × ℝ := fun p => F₀ (p.2.1, s_of p.1)
    have hCont_s : Continuous s_of :=
      ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
        (continuous_subtype_val.mul continuous_const)
    have hCont_rect : Continuous Φ_rect :=
      hCont₀.comp ((continuous_subtype_val.comp continuous_snd).prodMk
        (hCont_s.comp continuous_fst))
    let H_map : C(↑unitInterval × A_dom, AddCircle (1 : ℝ)) :=
      ⟨ψ₀ ∘ Φ_rect, hCont_ψ₀.comp_continuous hCont_rect (fun p => hMiss p.2.1 (s_of p.1) (hs_mem p.1))⟩
    let f₀_lift : C(A_dom, ℝ) := ContinuousMap.const A_dom 0
    have hH0 : ∀ θ : A_dom, H_map (0, θ) = QuotientAddGroup.mk (f₀_lift θ) := by
      intro θ
      change ψ₀ (F₀ (θ.1, s_of 0)) = QuotientAddGroup.mk (0 : ℝ)
      have hs0 : s_of 0 = a := by
        dsimp only [s_of]
        simp
      rw [hs0, hCoe_zero]
      dsimp only [ψ₀]
      have hlt := hBot₀ θ.1
      have hnn := abs_nonneg ((F₀ (θ.1, a)).1)
      exact ite_eq_right (fun h => by linarith)
    let cov := AddCircle.isCoveringMap_coe (1 : ℝ)
    let H_til : C(↑unitInterval × A_dom, ℝ) := cov.liftHomotopy H_map f₀_lift hH0
    have hHtil_lifts : ∀ p : ↑unitInterval × A_dom,
        (QuotientAddGroup.mk (H_til p) : AddCircle (1 : ℝ)) = H_map p :=
      fun p => congrFun (cov.liftHomotopy_lifts H_map f₀_lift hH0) p
    have hHtil_zero : ∀ θ : A_dom, H_til (0, θ) = 0 :=
      fun θ => cov.liftHomotopy_zero H_map f₀_lift hH0 θ
    let θ_L : A_dom := ⟨-N, ⟨le_rfl, by linarith⟩⟩
    let θ_R : A_dom := ⟨N, ⟨by linarith, le_rfl⟩⟩
    have hSide_L : ∀ s ∈ Set.Icc a b,
        (F₀ (-N, s)).1 ≤ -(M + 1) ∧ (F₀ (-N, s)).2 ≤ M := by
      intro s hs
      obtain ⟨hx, hy⟩ := hBnd_all (-N) s hs
      exact ⟨by dsimp only [N] at hx; linarith [(abs_le.mp hx).2],
             (abs_le.mp hy).2⟩
    have hSide_R : ∀ s ∈ Set.Icc a b,
        M + 1 ≤ (F₀ (N, s)).1 ∧ (F₀ (N, s)).2 ≤ M := by
      intro s hs
      obtain ⟨hx, hy⟩ := hBnd_all N s hs
      exact ⟨by dsimp only [N] at hx; linarith [(abs_le.mp hx).1],
             (abs_le.mp hy).2⟩
    have hHtil_L1 : H_til (1, θ_L) = 0 := by
      let γ_L : ↑unitInterval → ℝ := fun t => H_til (t, θ_L)
      have hCont_γL : Continuous γ_L := H_til.continuous.comp (continuous_id.prodMk continuous_const)
      have hComp_L : (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) ∘ γ_L =
          (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) ∘ (fun _ : ↑unitInterval => (0 : ℝ)) := by
        funext t
        change (QuotientAddGroup.mk (H_til (t, θ_L)) : AddCircle (1 : ℝ)) = QuotientAddGroup.mk 0
        rw [hHtil_lifts (t, θ_L), hCoe_zero]
        change ψ₀ (F₀ (-N, s_of t)) = 0
        obtain ⟨hx, hy⟩ := hSide_L (s_of t) (hs_mem t)
        dsimp only [ψ₀]
        have habs : M + 1 ≤ |(F₀ (-N, s_of t)).1| := by linarith [neg_le_abs ((F₀ (-N, s_of t)).1)]
        exact ite_eq_right (fun h => by linarith)
      have hEq_L := cov.eq_of_comp_eq hCont_γL continuous_const hComp_L 0 (hHtil_zero θ_L)
      exact congrFun hEq_L 1
    have hHtil_R1 : H_til (1, θ_R) = 0 := by
      let γ_R : ↑unitInterval → ℝ := fun t => H_til (t, θ_R)
      have hCont_γR : Continuous γ_R := H_til.continuous.comp (continuous_id.prodMk continuous_const)
      have hComp_R : (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) ∘ γ_R =
          (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) ∘ (fun _ : ↑unitInterval => (0 : ℝ)) := by
        funext t
        change (QuotientAddGroup.mk (H_til (t, θ_R)) : AddCircle (1 : ℝ)) = QuotientAddGroup.mk 0
        rw [hHtil_lifts (t, θ_R), hCoe_zero]
        change ψ₀ (F₀ (N, s_of t)) = 0
        obtain ⟨hx, hy⟩ := hSide_R (s_of t) (hs_mem t)
        dsimp only [ψ₀]
        have habs : M + 1 ≤ |(F₀ (N, s_of t)).1| := by linarith [le_abs_self ((F₀ (N, s_of t)).1)]
        exact ite_eq_right (fun h => by linarith)
      have hEq_R := cov.eq_of_comp_eq hCont_γR continuous_const hComp_R 0 (hHtil_zero θ_R)
      exact congrFun hEq_R 1
    let h₁ : A_dom → ℝ := fun θ => H_til (1, θ)
    let h₂ : A_dom → ℝ := fun θ => ψ_til₀ (F₀ (θ.1, b)) - 1
    have hCont_h₁ : Continuous h₁ := H_til.continuous.comp (continuous_const.prodMk continuous_id)
    have hCont_h₂ : Continuous h₂ :=
      (hCont_ψtil.comp_continuous (hCont₀.comp (continuous_subtype_val.prodMk continuous_const))
        (fun θ => hTop₀ θ.1)).sub continuous_const
    have hComp_top : (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) ∘ h₁ =
        (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) ∘ h₂ := by
      funext θ
      change (QuotientAddGroup.mk (H_til (1, θ)) : AddCircle (1 : ℝ)) =
        QuotientAddGroup.mk (ψ_til₀ (F₀ (θ.1, b)) - 1)
      rw [hHtil_lifts (1, θ)]
      have hs1 : s_of 1 = b := by
        dsimp only [s_of]
        simp
      change ψ₀ (F₀ (θ.1, s_of 1)) = _
      rw [hs1, QuotientAddGroup.mk_sub, hLift_ψtil (F₀ (θ.1, b)) (hTop₀ θ.1), hCoe_one, sub_zero]
    have hb_mem : b ∈ Set.Icc a b := ⟨le_of_lt hab, le_rfl⟩
    have hψtil_L : ψ_til₀ (F₀ (-N, b)) = 1 := by
      obtain ⟨hx, hy⟩ := hSide_L b hb_mem
      have hy_pos : 0 < (F₀ (-N, b)).2 := hTop₀ (-N)
      have h2y : 0 < 2 * (F₀ (-N, b)).2 := by linarith
      have hw_gt1 : 1 < (1 / 2 : ℝ) - (F₀ (-N, b)).1 / (2 * (F₀ (-N, b)).2) := by
        have hEq : ((1 / 2 : ℝ) - (F₀ (-N, b)).1 / (2 * (F₀ (-N, b)).2)) - 1 =
            (-(F₀ (-N, b)).1 - (F₀ (-N, b)).2) / (2 * (F₀ (-N, b)).2) := by
          field_simp [ne_of_gt hy_pos]
          ring
        have hpos : 0 < ((1 / 2 : ℝ) - (F₀ (-N, b)).1 / (2 * (F₀ (-N, b)).2)) - 1 := by
          rw [hEq]
          exact div_pos (by linarith) h2y
        linarith
      dsimp only [ψ_til₀]
      rw [min_eq_left (le_of_lt hw_gt1), max_eq_right zero_le_one]
    have hψtil_R : ψ_til₀ (F₀ (N, b)) = 0 := by
      obtain ⟨hx, hy⟩ := hSide_R b hb_mem
      have hy_pos : 0 < (F₀ (N, b)).2 := hTop₀ N
      have h2y : 0 < 2 * (F₀ (N, b)).2 := by linarith
      have hw_neg : (1 / 2 : ℝ) - (F₀ (N, b)).1 / (2 * (F₀ (N, b)).2) < 0 := by
        have hEq : (1 / 2 : ℝ) - (F₀ (N, b)).1 / (2 * (F₀ (N, b)).2) =
            ((F₀ (N, b)).2 - (F₀ (N, b)).1) / (2 * (F₀ (N, b)).2) := by
          field_simp [ne_of_gt hy_pos]
        rw [hEq]
        exact div_neg_of_neg_of_pos (by linarith) h2y
      dsimp only [ψ_til₀]
      rw [min_eq_right (by linarith), max_eq_left (le_of_lt hw_neg)]
    have hBase_top : h₁ θ_L = h₂ θ_L := by
      dsimp only [h₁, h₂, θ_L]
      rw [hHtil_L1, hψtil_L, sub_self]
    have hEq_top := cov.eq_of_comp_eq hCont_h₁ hCont_h₂ hComp_top θ_L hBase_top
    have hAt_R : h₁ θ_R = h₂ θ_R := congrFun hEq_top θ_R
    dsimp only [h₁, h₂, θ_R] at hAt_R
    rw [hHtil_R1, hψtil_R] at hAt_R
    linarith

  
  have hPosHalf : ∀ (G : ℝ × ℝ → ℝ × ℝ),
      Continuous G →
      (∀ θ s : ℝ, G (θ + 1, s) = ((G (θ, s)).1 + 1, (G (θ, s)).2)) →
      (∀ p₁ p₂ : ℝ × ℝ,
        p₁.2 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) →
        p₂.2 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) →
        ∀ k n : ℤ,
          G p₁ = ((G p₂).1 + (k : ℝ), (G p₂).2 + (n : ℝ)) →
          p₁ = (p₂.1 + (k : ℝ), p₂.2) ∧ n = 0) →
      (∀ θ : ℝ, G (θ, 0) = (θ, 1 / 2)) →
      (∃ h : ℝ, 0 < h ∧
        (∀ θ : ℝ, ∀ s ∈ Set.Ioc (0 : ℝ) (1 / 2), (G (θ, s)).2 ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2)) ∧
        (∀ θ : ℝ, 1 / 2 + h ≤ (G (θ, 1 / 2)).2)) ∨
      (∃ h : ℝ, 0 < h ∧
        (∀ θ : ℝ, ∀ s ∈ Set.Ioc (0 : ℝ) (1 / 2), (G (θ, s)).2 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) ∧
        (∀ θ : ℝ, (G (θ, 1 / 2)).2 ≤ 1 / 2 - h)) := by
    intro G hCont hPer hInj hCen
    have hAvoid : ∀ θ : ℝ, ∀ t ∈ Set.Ioc (0 : ℝ) (1 / 2), ∀ n : ℤ,
        (G (θ, t)).2 ≠ 1 / 2 + (n : ℝ) := by
      intro θ t ⟨ht0, ht1⟩ n hEq_y
      let x' : ℝ := (G (θ, t)).1
      have hEq_pt : G (θ, t) = ((G (x', 0)).1 + ((0 : ℤ) : ℝ), (G (x', 0)).2 + (n : ℝ)) := by
        rw [hCen x']
        ext <;> simp [x', hEq_y]
      obtain ⟨hp, _⟩ := hInj (θ, t) (x', 0) ⟨by linarith, ht1⟩ (by norm_num) 0 n hEq_pt
      have ht_zero : t = 0 := congrArg Prod.snd hp
      linarith
    have hTrap : ∀ θ : ℝ, ∀ s ∈ Set.Ioc (0 : ℝ) (1 / 2),
        (G (θ, s)).2 ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2) ∪ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := by
      intro θ s ⟨hs0, hs1⟩
      let g : ℝ → ℝ := fun t => (G (θ, t)).2
      have hg_cont : Continuous g :=
        continuous_snd.comp (hCont.comp (continuous_const.prodMk continuous_id))
      have hg0 : g 0 = 1 / 2 := by
        dsimp only [g]
        rw [hCen θ]
      have h_gt_neg : -1 / 2 < g s := by
        by_contra hle_not
        have hle : g s ≤ -1 / 2 := not_lt.mp hle_not
        have hmem : (-1 / 2 : ℝ) ∈ Set.Icc (g s) (g 0) := ⟨hle, by rw [hg0]; norm_num⟩
        obtain ⟨t', ⟨ht'0, ht's⟩, ht'_eq⟩ :=
          intermediate_value_Icc' (le_of_lt hs0) hg_cont.continuousOn hmem
        have ht'_pos : 0 < t' := by
          rcases eq_or_lt_of_le ht'0 with rfl | hpos
          · linarith [hg0, ht'_eq]
          · exact hpos
        exact hAvoid θ t' ⟨ht'_pos, le_trans ht's hs1⟩ (-1) (by
          dsimp only [g] at ht'_eq
          push_cast
          linarith)
      have h_lt_three : g s < 3 / 2 := by
        by_contra hge_not
        have hge : 3 / 2 ≤ g s := not_lt.mp hge_not
        have hmem : (3 / 2 : ℝ) ∈ Set.Icc (g 0) (g s) := ⟨by rw [hg0]; norm_num, hge⟩
        obtain ⟨t', ⟨ht'0, ht's⟩, ht'_eq⟩ :=
          intermediate_value_Icc (le_of_lt hs0) hg_cont.continuousOn hmem
        have ht'_pos : 0 < t' := by
          rcases eq_or_lt_of_le ht'0 with rfl | hpos
          · linarith [hg0, ht'_eq]
          · exact hpos
        exact hAvoid θ t' ⟨ht'_pos, le_trans ht's hs1⟩ 1 (by
          dsimp only [g] at ht'_eq
          push_cast
          linarith)
      have h_ne_half : g s ≠ 1 / 2 := by
        intro heq
        exact hAvoid θ s ⟨hs0, hs1⟩ 0 (by
          dsimp only [g] at heq
          push_cast
          linarith)
      rcases lt_or_gt_of_ne h_ne_half with hlt | hgt
      · exact Or.inr ⟨h_gt_neg, hlt⟩
      · exact Or.inl ⟨hgt, h_lt_three⟩
    let D_pos : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ioc (0 : ℝ) (1 / 2)
    let Y_pos : Set ℝ := (fun p : ℝ × ℝ => (G p).2) '' D_pos
    have hPre_Y : IsPreconnected Y_pos :=
      (isPreconnected_univ.prod isPreconnected_Ioc).image _ (continuous_snd.comp hCont).continuousOn
    let U_hi : Set ℝ := Set.Ioo (1 / 2 : ℝ) (3 / 2)
    let U_lo : Set ℝ := Set.Ioo (-1 / 2 : ℝ) (1 / 2)
    have hDisj_U : Disjoint U_hi U_lo := by
      rw [Set.disjoint_left]
      intro y hy1 hy2
      linarith [hy1.1, hy2.2]
    have hSub_Y : Y_pos ⊆ U_hi ∪ U_lo := by
      rintro y ⟨⟨θ, s⟩, ⟨_, hs⟩, rfl⟩
      exact hTrap θ s hs
    have hy₀_mem : (G (0, 1 / 2)).2 ∈ Y_pos :=
      ⟨(0, 1 / 2), ⟨trivial, ⟨by norm_num, le_rfl⟩⟩, rfl⟩
    have hCont_rim : Continuous (fun θ : ℝ => (G (θ, 1 / 2)).2) :=
      continuous_snd.comp (hCont.comp (continuous_id.prodMk continuous_const))
    have hRim_per : ∀ θ : ℝ, ∃ θ₀ ∈ Set.Icc (0 : ℝ) 1, (G (θ, 1 / 2)).2 = (G (θ₀, 1 / 2)).2 := by
      intro θ
      let k : ℤ := Int.floor θ
      refine ⟨θ - (k : ℝ), ⟨by linarith [Int.floor_le θ], by linarith [Int.lt_floor_add_one θ]⟩, ?_⟩
      have hsh := hShift1 G hPer k (θ - (k : ℝ)) (1 / 2)
      have heq : (θ - (k : ℝ)) + (k : ℝ) = θ := sub_add_cancel θ (k : ℝ)
      rw [heq] at hsh
      rw [hsh]
    rcases hSub_Y hy₀_mem with hy₀_hi | hy₀_lo
    · left
      have hAll_hi : Y_pos ⊆ U_hi :=
        hPre_Y.subset_left_of_subset_union isOpen_Ioo isOpen_Ioo hDisj_U hSub_Y
          ⟨(G (0, 1 / 2)).2, hy₀_mem, hy₀_hi⟩
      have hPt_hi : ∀ θ : ℝ, ∀ s ∈ Set.Ioc (0 : ℝ) (1 / 2), (G (θ, s)).2 ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2) :=
        fun θ s hs => hAll_hi ⟨(θ, s), ⟨trivial, hs⟩, rfl⟩
      obtain ⟨θ_min, _, hMin⟩ := isCompact_Icc.exists_isMinOn
        (⟨0, le_rfl, zero_le_one⟩ : (Set.Icc (0 : ℝ) 1).Nonempty) hCont_rim.continuousOn
      have hMin' : ∀ θ₀ ∈ Set.Icc (0 : ℝ) 1, (G (θ_min, 1 / 2)).2 ≤ (G (θ₀, 1 / 2)).2 :=
        isMinOn_iff.mp hMin
      have hmin_gt : 1 / 2 < (G (θ_min, 1 / 2)).2 := (hPt_hi θ_min (1 / 2) ⟨by norm_num, le_rfl⟩).1
      refine ⟨(G (θ_min, 1 / 2)).2 - 1 / 2, by linarith, hPt_hi, ?_⟩
      intro θ
      obtain ⟨θ₀, hθ₀, hEq_rim⟩ := hRim_per θ
      have hle := hMin' θ₀ hθ₀
      linarith
    · right
      have hSub_Y' : Y_pos ⊆ U_lo ∪ U_hi := by
        rw [Set.union_comm]
        exact hSub_Y
      have hAll_lo : Y_pos ⊆ U_lo :=
        hPre_Y.subset_left_of_subset_union isOpen_Ioo isOpen_Ioo hDisj_U.symm hSub_Y'
          ⟨(G (0, 1 / 2)).2, hy₀_mem, hy₀_lo⟩
      have hPt_lo : ∀ θ : ℝ, ∀ s ∈ Set.Ioc (0 : ℝ) (1 / 2), (G (θ, s)).2 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) :=
        fun θ s hs => hAll_lo ⟨(θ, s), ⟨trivial, hs⟩, rfl⟩
      obtain ⟨θ_max, _, hMax⟩ := isCompact_Icc.exists_isMaxOn
        (⟨0, le_rfl, zero_le_one⟩ : (Set.Icc (0 : ℝ) 1).Nonempty) hCont_rim.continuousOn
      have hMax' : ∀ θ₀ ∈ Set.Icc (0 : ℝ) 1, (G (θ₀, 1 / 2)).2 ≤ (G (θ_max, 1 / 2)).2 :=
        isMaxOn_iff.mp hMax
      have hmax_lt : (G (θ_max, 1 / 2)).2 < 1 / 2 := (hPt_lo θ_max (1 / 2) ⟨by norm_num, le_rfl⟩).2
      refine ⟨1 / 2 - (G (θ_max, 1 / 2)).2, by linarith, hPt_lo, ?_⟩
      intro θ
      obtain ⟨θ₀, hθ₀, hEq_rim⟩ := hRim_per θ
      have hle := hMax' θ₀ hθ₀
      linarith

  refine ⟨?_, ?_, ?_⟩
  
  
  
  · intro G₀ hG₀_cont hG₀_per hG₀_inj hG₀_cen
    let G₀_rev : ℝ × ℝ → ℝ × ℝ := fun p => G₀ (p.1, -p.2)
    have hRev_cont : Continuous G₀_rev :=
      hG₀_cont.comp (continuous_fst.prodMk continuous_snd.neg)
    have hRev_per : ∀ θ s : ℝ, G₀_rev (θ + 1, s) = ((G₀_rev (θ, s)).1 + 1, (G₀_rev (θ, s)).2) :=
      fun θ s => hG₀_per θ (-s)
    have hRev_inj : ∀ p₁ p₂ : ℝ × ℝ,
        p₁.2 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) →
        p₂.2 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) →
        ∀ k n : ℤ,
          G₀_rev p₁ = ((G₀_rev p₂).1 + (k : ℝ), (G₀_rev p₂).2 + (n : ℝ)) →
          p₁ = (p₂.1 + (k : ℝ), p₂.2) ∧ n = 0 := by
      rintro ⟨θ₁, s₁⟩ ⟨θ₂, s₂⟩ ⟨hs₁a, hs₁b⟩ ⟨hs₂a, hs₂b⟩ k n hEq
      obtain ⟨hp, hn⟩ := hG₀_inj (θ₁, -s₁) (θ₂, -s₂)
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ k n hEq
      have h1 : θ₁ = θ₂ + (k : ℝ) := congrArg Prod.fst hp
      have h2 : -s₁ = -s₂ := congrArg Prod.snd hp
      exact ⟨Prod.ext h1 (by linarith), hn⟩
    have hRev_cen : ∀ θ : ℝ, G₀_rev (θ, 0) = (θ, 1 / 2) := by
      intro θ
      change G₀ (θ, -(0 : ℝ)) = (θ, 1 / 2)
      rw [neg_zero]
      exact hG₀_cen θ
    rcases hPosHalf G₀ hG₀_cont hG₀_per hG₀_inj hG₀_cen with
        ⟨h_pos, hh_pos, hPos_hi, hPos_rim⟩ | ⟨h_pos, hh_pos, hPos_lo, hPos_rim⟩ <;>
      rcases hPosHalf G₀_rev hRev_cont hRev_per hRev_inj hRev_cen with
        ⟨h_neg, hh_neg, hNeg_hi, hNeg_rim⟩ | ⟨h_neg, hh_neg, hNeg_lo, hNeg_rim⟩
    · 
      exfalso
      let h : ℝ := min h_pos h_neg
      have hh : 0 < h := lt_min hh_pos hh_neg
      let y_star : ℝ := 1 / 2 + h / 2
      obtain ⟨θ₁, s₁, ⟨hs₁0, hs₁1⟩, hHit₁⟩ :=
        hSurf 0 (1 / 2) 0 y_star G₀ (by norm_num) hG₀_cont hG₀_per
          (fun θ => by rw [hG₀_cen θ]; dsimp only [y_star]; linarith)
          (fun θ => by
            have hr := hPos_rim θ
            have hm : h ≤ h_pos := min_le_left _ _
            dsimp only [y_star]
            linarith)
      obtain ⟨θ₂, s₂, ⟨hs₂0, hs₂1⟩, hHit₂⟩ :=
        hSurf 0 (1 / 2) 0 y_star G₀_rev (by norm_num) hRev_cont hRev_per
          (fun θ => by rw [hRev_cen θ]; dsimp only [y_star]; linarith)
          (fun θ => by
            have hr := hNeg_rim θ
            have hm : h ≤ h_neg := min_le_right _ _
            dsimp only [y_star]
            linarith)
      have hEq : G₀ (θ₁, s₁) = ((G₀ (θ₂, -s₂)).1 + ((0 : ℤ) : ℝ), (G₀ (θ₂, -s₂)).2 + ((0 : ℤ) : ℝ)) := by
        change G₀ (θ₂, -s₂) = _ at hHit₂
        rw [hHit₁, hHit₂]
        simp
      obtain ⟨hp, _⟩ := hG₀_inj (θ₁, s₁) (θ₂, -s₂)
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ 0 0 hEq
      have hs_eq : s₁ = -s₂ := congrArg Prod.snd hp
      linarith
    · 
      refine ⟨-1, Or.inr rfl, ?_, ?_, ?_⟩
      · intro θ
        change G₀ (θ, wt2TauS (-1) (1 / 2)) = (θ, 1 / 2)
        have h0 : wt2TauS (-1) (1 / 2) = 0 := by unfold wt2TauS; ring
        rw [h0, hG₀_cen θ]
      · intro θ z ⟨hz1, hz2⟩
        change (G₀ (θ, wt2TauS (-1) z)).2 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)
        let s : ℝ := -wt2TauS (-1) z
        have hs_mem : s ∈ Set.Ioc (0 : ℝ) (1 / 2) := by
          dsimp only [s, wt2TauS]
          exact ⟨by linarith, by linarith⟩
        have hEq_z : wt2TauS (-1) z = -s := by dsimp only [s]; ring
        rw [hEq_z]
        exact hNeg_lo θ s hs_mem
      · intro θ z ⟨hz1, hz2⟩
        change (G₀ (θ, wt2TauS (-1) z)).2 ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2)
        have hs_mem : wt2TauS (-1) z ∈ Set.Ioc (0 : ℝ) (1 / 2) := by
          unfold wt2TauS
          exact ⟨by linarith, by linarith⟩
        exact hPos_hi θ (wt2TauS (-1) z) hs_mem
    · 
      refine ⟨1, Or.inl rfl, ?_, ?_, ?_⟩
      · intro θ
        change G₀ (θ, wt2TauS 1 (1 / 2)) = (θ, 1 / 2)
        have h0 : wt2TauS 1 (1 / 2) = 0 := by unfold wt2TauS; ring
        rw [h0, hG₀_cen θ]
      · intro θ z ⟨hz1, hz2⟩
        change (G₀ (θ, wt2TauS 1 z)).2 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)
        have hs_mem : wt2TauS 1 z ∈ Set.Ioc (0 : ℝ) (1 / 2) := by
          unfold wt2TauS
          exact ⟨by linarith, by linarith⟩
        exact hPos_lo θ (wt2TauS 1 z) hs_mem
      · intro θ z ⟨hz1, hz2⟩
        change (G₀ (θ, wt2TauS 1 z)).2 ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2)
        let s : ℝ := -wt2TauS 1 z
        have hs_mem : s ∈ Set.Ioc (0 : ℝ) (1 / 2) := by
          dsimp only [s, wt2TauS]
          exact ⟨by linarith, by linarith⟩
        have hEq_z : wt2TauS 1 z = -s := by dsimp only [s]; ring
        rw [hEq_z]
        exact hNeg_hi θ s hs_mem
    · 
      exfalso
      let h : ℝ := min h_pos h_neg
      have hh : 0 < h := lt_min hh_pos hh_neg
      let y_star : ℝ := 1 / 2 - h / 2
      let F_top : ℝ × ℝ → ℝ × ℝ := fun p => G₀ (p.1, 1 / 2 - p.2)
      let F_bot : ℝ × ℝ → ℝ × ℝ := fun p => G₀ (p.1, -1 / 2 + p.2)
      have hCont_Ftop : Continuous F_top :=
        hG₀_cont.comp (continuous_fst.prodMk (continuous_const.sub continuous_snd))
      have hCont_Fbot : Continuous F_bot :=
        hG₀_cont.comp (continuous_fst.prodMk (continuous_const.add continuous_snd))
      obtain ⟨θ₁, s₁, ⟨hs₁0, hs₁1⟩, hHit₁⟩ :=
        hSurf 0 (1 / 2) 0 y_star F_top (by norm_num) hCont_Ftop
          (fun θ s => hG₀_per θ (1 / 2 - s))
          (fun θ => by
            change (G₀ (θ, 1 / 2 - 0)).2 < y_star
            rw [sub_zero]
            have hr := hPos_rim θ
            have hm : h ≤ h_pos := min_le_left _ _
            dsimp only [y_star]
            linarith)
          (fun θ => by
            change y_star < (G₀ (θ, 1 / 2 - 1 / 2)).2
            rw [sub_self, hG₀_cen θ]
            dsimp only [y_star]
            linarith)
      obtain ⟨θ₂, s₂, ⟨hs₂0, hs₂1⟩, hHit₂⟩ :=
        hSurf 0 (1 / 2) 0 y_star F_bot (by norm_num) hCont_Fbot
          (fun θ s => hG₀_per θ (-1 / 2 + s))
          (fun θ => by
            change (G₀ (θ, -1 / 2 + 0)).2 < y_star
            have hEq0 : (-1 / 2 : ℝ) + 0 = -(1 / 2 : ℝ) := by ring
            rw [hEq0]
            have hr : (G₀ (θ, -(1 / 2 : ℝ))).2 ≤ 1 / 2 - h_neg := hNeg_rim θ
            have hm : h ≤ h_neg := min_le_right _ _
            dsimp only [y_star]
            linarith)
          (fun θ => by
            change y_star < (G₀ (θ, -1 / 2 + 1 / 2)).2
            have hEq0 : (-1 / 2 : ℝ) + 1 / 2 = 0 := by ring
            rw [hEq0, hG₀_cen θ]
            dsimp only [y_star]
            linarith)
      have hEq : G₀ (θ₁, 1 / 2 - s₁) =
          ((G₀ (θ₂, -1 / 2 + s₂)).1 + ((0 : ℤ) : ℝ), (G₀ (θ₂, -1 / 2 + s₂)).2 + ((0 : ℤ) : ℝ)) := by
        change G₀ (θ₁, 1 / 2 - s₁) = _ at hHit₁
        change G₀ (θ₂, -1 / 2 + s₂) = _ at hHit₂
        rw [hHit₁, hHit₂]
        simp
      obtain ⟨hp, _⟩ := hG₀_inj (θ₁, 1 / 2 - s₁) (θ₂, -1 / 2 + s₂)
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ 0 0 hEq
      have hs_eq : 1 / 2 - s₁ = -1 / 2 + s₂ := congrArg Prod.snd hp
      linarith

  
  
  
  · intro G₂ hG₂_cont hG₂_per hG₂_inj hG₂_bot hG₂_cen hG₂_lo hG₂_hi
    refine ⟨?_, ?_⟩
    · intro θ z ⟨hz_lo, hz_hi⟩
      rcases eq_or_lt_of_le hz_lo with rfl | hz_gt
      · rw [hG₂_bot θ]
        norm_num
      · rcases eq_or_lt_of_le hz_hi with rfl | hz_lt
        · rw [hG₂_cen θ]
          norm_num
        · have h_lt_half : (G₂ (θ, z)).2 < 1 / 2 := (hG₂_lo θ z ⟨hz_gt, hz_lt⟩).2
          refine ⟨?_, le_of_lt h_lt_half⟩
          by_contra h_lt_bot_not
          have h_lt_bot : (G₂ (θ, z)).2 < 1 / 8 := not_le.mp h_lt_bot_not
          let g : ℝ → ℝ := fun t => (G₂ (θ, t)).2
          have hg_cont : Continuous g :=
            continuous_snd.comp (hG₂_cont.comp (continuous_const.prodMk continuous_id))
          have hmem : (1 / 8 : ℝ) ∈ Set.Icc (g z) (g (1 / 2)) := by
            refine ⟨le_of_lt h_lt_bot, ?_⟩
            dsimp only [g]
            rw [hG₂_cen θ]
            norm_num
          obtain ⟨z', ⟨hz'1, hz'2⟩, hz'_eq⟩ :=
            intermediate_value_Icc (le_of_lt hz_lt) hg_cont.continuousOn hmem
          let x' : ℝ := (G₂ (θ, z')).1
          have hEq : G₂ (θ, z') =
              ((G₂ (x', 1 / 8)).1 + ((0 : ℤ) : ℝ), (G₂ (x', 1 / 8)).2 + ((0 : ℤ) : ℝ)) := by
            rw [hG₂_bot x']
            dsimp only [g] at hz'_eq
            ext <;> dsimp [x'] <;> push_cast <;> linarith
          obtain ⟨hp, _⟩ := hG₂_inj (θ, z') (x', 1 / 8)
            ⟨by linarith, by linarith⟩ (by norm_num) 0 0 hEq
          have hz'_bot : z' = 1 / 8 := congrArg Prod.snd hp
          linarith
    · intro θ z ⟨hz_lo, hz_hi⟩
      obtain ⟨hy_gt, hy_lt⟩ := hG₂_hi θ z ⟨hz_lo, hz_hi⟩
      refine ⟨by linarith, ?_⟩
      by_contra hge_not
      have hge : 1 / 8 ≤ (G₂ (θ, z)).2 - 1 := not_lt.mp hge_not
      let x_star : ℝ := (G₂ (θ, z)).1
      let y_star : ℝ := (G₂ (θ, z)).2 - 1
      rcases eq_or_lt_of_le hge with hy_eq | hy_gt_bot
      · have hEq : G₂ (θ, z) =
            ((G₂ (x_star, 1 / 8)).1 + ((0 : ℤ) : ℝ), (G₂ (x_star, 1 / 8)).2 + ((1 : ℤ) : ℝ)) := by
          rw [hG₂_bot x_star]
          ext <;> dsimp [x_star] <;> push_cast <;> linarith [hy_eq]
        obtain ⟨_, hn⟩ := hG₂_inj (θ, z) (x_star, 1 / 8)
          ⟨by linarith, hz_hi⟩ (by norm_num) 0 1 hEq
        omega
      · obtain ⟨θ', z', ⟨hz'1, hz'2⟩, hHit⟩ :=
          hSurf (1 / 8) (1 / 2) x_star y_star G₂ (by norm_num) hG₂_cont hG₂_per
            (fun u => by rw [hG₂_bot u]; exact hy_gt_bot)
            (fun u => by rw [hG₂_cen u]; dsimp only [y_star]; linarith)
        have hEq : G₂ (θ, z) =
            ((G₂ (θ', z')).1 + ((0 : ℤ) : ℝ), (G₂ (θ', z')).2 + ((1 : ℤ) : ℝ)) := by
          rw [hHit]
          ext <;> dsimp [x_star, y_star] <;> ring
        obtain ⟨_, hn⟩ := hG₂_inj (θ, z) (θ', z')
          ⟨by linarith, hz_hi⟩ ⟨by linarith, by linarith⟩ 0 1 hEq
        omega

  
  
  
  · intro G₃ hG₃_cont hG₃_per hG₃_inj hG₃_bot hG₃_top hG₃_open hG₃_pa
    have hG₃_inj_strip : ∀ p₁ p₂ : ℝ × ℝ,
        p₁.2 ∈ Set.Icc (1 / 8 : ℝ) (7 / 8) →
        p₂.2 ∈ Set.Icc (1 / 8 : ℝ) (7 / 8) →
        G₃ p₁ = G₃ p₂ → p₁ = p₂ := by
      intro p₁ p₂ hp₁ hp₂ hEq
      obtain ⟨hp, _⟩ := hG₃_inj p₁ p₂ hp₁ hp₂ 0 0 (by simpa using hEq)
      have h1 := congrArg Prod.fst hp
      have h2 := congrArg Prod.snd hp
      dsimp at h1 h2
      push_cast at h1
      exact Prod.ext (by linarith) h2
    have hG₃_surj_open : ∀ q : ℝ × ℝ, q.2 ∈ Set.Ioo (1 / 8 : ℝ) (7 / 8) →
        ∃ θ : ℝ, ∃ z ∈ Set.Ioo (1 / 8 : ℝ) (7 / 8), G₃ (θ, z) = q := by
      intro q ⟨hq1, hq2⟩
      exact hSurf (1 / 8) (7 / 8) q.1 q.2 G₃ (by norm_num) hG₃_cont hG₃_per
        (fun θ => by rw [hG₃_bot θ]; exact hq1)
        (fun θ => by rw [hG₃_top θ]; exact hq2)
    
    let F_fund : ℝ × ℝ → ℝ × ℝ := fun p => if p.2 ≤ 7 / 8 then G₃ p else p
    have hCont_Ffund : Continuous F_fund := by
      let H_le : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ 7 / 8}
      let H_ge : Set (ℝ × ℝ) := {p : ℝ × ℝ | 7 / 8 ≤ p.2}
      have hCl_le : IsClosed H_le := isClosed_le continuous_snd continuous_const
      have hCl_ge : IsClosed H_ge := isClosed_le continuous_const continuous_snd
      have hOn_le : ContinuousOn F_fund H_le :=
        hG₃_cont.continuousOn.congr (fun p hp => ite_eq_left hp)
      have hOn_ge : ContinuousOn F_fund H_ge := by
        refine continuousOn_id.congr ?_
        rintro ⟨θ, z⟩ hz
        change (if z ≤ 7 / 8 then G₃ (θ, z) else (θ, z)) = (θ, z)
        by_cases hle : z ≤ 7 / 8
        · have hz_eq : z = 7 / 8 := le_antisymm hle hz
          rw [ite_eq_left hle, hz_eq, hG₃_top θ]
        · exact ite_eq_right hle
      have hUnion : H_le ∪ H_ge = Set.univ := by
        ext p
        simp only [Set.mem_union, Set.mem_univ, iff_true, H_le, H_ge, Set.mem_ofPred_eq]
        exact le_total p.2 (7 / 8)
      rw [← continuousOn_univ, ← hUnion]
      exact hOn_le.union_of_isClosed hOn_ge hCl_le hCl_ge
    have hPer_Ffund : ∀ θ z : ℝ, F_fund (θ + 1, z) = ((F_fund (θ, z)).1 + 1, (F_fund (θ, z)).2) := by
      intro θ z
      dsimp only [F_fund]
      by_cases hz : z ≤ 7 / 8
      · simp only [hz, ↓reduceIte]
        exact hG₃_per θ z
      · simp only [hz, ↓reduceIte]
    have hFfund_bot : ∀ θ : ℝ, F_fund (θ, 1 / 8) = (θ, 1 / 8) := by
      intro θ
      dsimp only [F_fund]
      rw [ite_eq_left (by norm_num : (1 / 8 : ℝ) ≤ 7 / 8), hG₃_bot θ]
    have hFfund_top98 : ∀ θ : ℝ, F_fund (θ, 9 / 8) = (θ, 9 / 8) := by
      intro θ
      dsimp only [F_fund]
      exact ite_eq_right (by norm_num)
    have hFfund_le78 : ∀ θ : ℝ, ∀ z ∈ Set.Icc (1 / 8 : ℝ) (7 / 8),
        (F_fund (θ, z)).2 ∈ Set.Icc (1 / 8 : ℝ) (7 / 8) := by
      intro θ z ⟨hz1, hz2⟩
      dsimp only [F_fund]
      rw [ite_eq_left hz2]
      rcases eq_or_lt_of_le hz1 with rfl | hgt
      · rw [hG₃_bot θ]; norm_num
      · rcases eq_or_lt_of_le hz2 with rfl | hlt
        · rw [hG₃_top θ]; norm_num
        · obtain ⟨h1, h2⟩ := hG₃_open θ z ⟨hgt, hlt⟩
          exact ⟨le_of_lt h1, le_of_lt h2⟩
    have hFfund_Ico : ∀ θ : ℝ, ∀ z ∈ Set.Ico (1 / 8 : ℝ) (9 / 8),
        (F_fund (θ, z)).2 ∈ Set.Ico (1 / 8 : ℝ) (9 / 8) := by
      intro θ z ⟨hz1, hz2⟩
      by_cases hle : z ≤ 7 / 8
      · obtain ⟨h1, h2⟩ := hFfund_le78 θ z ⟨hz1, hle⟩
        exact ⟨h1, by linarith⟩
      · dsimp only [F_fund]
        rw [ite_eq_right hle]
        exact ⟨hz1, hz2⟩
    have hFfund_inj : ∀ θ₁ z₁ θ₂ z₂ : ℝ,
        z₁ ∈ Set.Ico (1 / 8 : ℝ) (9 / 8) →
        z₂ ∈ Set.Ico (1 / 8 : ℝ) (9 / 8) →
        F_fund (θ₁, z₁) = F_fund (θ₂, z₂) →
        θ₁ = θ₂ ∧ z₁ = z₂ := by
      intro θ₁ z₁ θ₂ z₂ ⟨hz₁a, hz₁b⟩ ⟨hz₂a, hz₂b⟩ hEq
      by_cases h1 : z₁ ≤ 7 / 8 <;> by_cases h2 : z₂ ≤ 7 / 8
      · dsimp only [F_fund] at hEq
        rw [ite_eq_left h1, ite_eq_left h2] at hEq
        have hp := hG₃_inj_strip (θ₁, z₁) (θ₂, z₂) ⟨hz₁a, h1⟩ ⟨hz₂a, h2⟩ hEq
        exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
      · exfalso
        have hy₁ : (F_fund (θ₁, z₁)).2 ≤ 7 / 8 := (hFfund_le78 θ₁ z₁ ⟨hz₁a, h1⟩).2
        have hy₂ : (F_fund (θ₂, z₂)).2 = z₂ := by
          dsimp only [F_fund]
          rw [ite_eq_right h2]
        rw [hEq, hy₂] at hy₁
        exact h2 hy₁
      · exfalso
        have hy₂ : (F_fund (θ₂, z₂)).2 ≤ 7 / 8 := (hFfund_le78 θ₂ z₂ ⟨hz₂a, h2⟩).2
        have hy₁ : (F_fund (θ₁, z₁)).2 = z₁ := by
          dsimp only [F_fund]
          rw [ite_eq_right h1]
        rw [← hEq, hy₁] at hy₂
        exact h1 hy₂
      · dsimp only [F_fund] at hEq
        rw [ite_eq_right h1, ite_eq_right h2] at hEq
        exact ⟨congrArg Prod.fst hEq, congrArg Prod.snd hEq⟩
    have hFfund_surj : ∀ q : ℝ × ℝ, q.2 ∈ Set.Ico (1 / 8 : ℝ) (9 / 8) →
        ∃ θ : ℝ, ∃ z ∈ Set.Ico (1 / 8 : ℝ) (9 / 8), F_fund (θ, z) = q := by
      rintro ⟨x, y⟩ ⟨hy1, hy2⟩
      rcases eq_or_lt_of_le hy1 with rfl | hy_gt18
      · exact ⟨x, 1 / 8, ⟨le_rfl, by norm_num⟩, hFfund_bot x⟩
      · rcases lt_trichotomy y (7 / 8) with hy_lt78 | rfl | hy_gt78
        · obtain ⟨θ, z, ⟨hz1, hz2⟩, hHit⟩ := hG₃_surj_open (x, y) ⟨hy_gt18, hy_lt78⟩
          refine ⟨θ, z, ⟨le_of_lt hz1, by linarith⟩, ?_⟩
          dsimp only [F_fund]
          rw [ite_eq_left (le_of_lt hz2)]
          exact hHit
        · refine ⟨x, 7 / 8, ⟨by norm_num, by norm_num⟩, ?_⟩
          dsimp only [F_fund]
          rw [ite_eq_left le_rfl, hG₃_top x]
        · refine ⟨x, y, ⟨le_of_lt hy_gt18, hy2⟩, ?_⟩
          dsimp only [F_fund]
          exact ite_eq_right (not_le.mpr hy_gt78)
    
    let Φ₃ : ℝ × ℝ → ℝ × ℝ := fun p =>
      let n : ℤ := Int.floor (p.2 - 1 / 8)
      ((F_fund (p.1, p.2 - (n : ℝ))).1, (F_fund (p.1, p.2 - (n : ℝ))).2 + (n : ℝ))
    have hΦ₃_band : ∀ θ : ℝ, ∀ z ∈ Set.Icc (1 / 8 : ℝ) (7 / 8), Φ₃ (θ, z) = G₃ (θ, z) := by
      intro θ z ⟨hz1, hz2⟩
      have hfl : Int.floor (z - 1 / 8) = 0 := by
        rw [Int.floor_eq_iff]
        norm_num
        exact ⟨by linarith, by linarith⟩
      dsimp only [Φ₃]
      rw [hfl]
      simp only [Int.cast_zero, sub_zero, add_zero]
      dsimp only [F_fund]
      exact ite_eq_left hz2
    have hΦ₃_lines : ∀ θ : ℝ, ∀ n : ℤ, Φ₃ (θ, 1 / 8 + (n : ℝ)) = (θ, 1 / 8 + (n : ℝ)) := by
      intro θ n
      have hsub : (1 / 8 + (n : ℝ)) - 1 / 8 = (n : ℝ) := by ring
      have hsub2 : (1 / 8 + (n : ℝ)) - (n : ℝ) = 1 / 8 := by ring
      dsimp only [Φ₃]
      rw [hsub, Int.floor_intCast, hsub2, hFfund_bot θ]
    have hΦ₃_equiv : ∀ (p : ℝ × ℝ) (k m : ℤ),
        Φ₃ (p.1 + (k : ℝ), p.2 + (m : ℝ)) = ((Φ₃ p).1 + (k : ℝ), (Φ₃ p).2 + (m : ℝ)) := by
      rintro ⟨x, y⟩ k m
      have hfl : Int.floor ((y + (m : ℝ)) - 1 / 8) = Int.floor (y - 1 / 8) + m := by
        have hEq : (y + (m : ℝ)) - 1 / 8 = (y - 1 / 8) + (m : ℝ) := by ring
        rw [hEq, Int.floor_add_intCast]
      dsimp only [Φ₃]
      rw [hfl]
      push_cast
      have hy_sub : y + (m : ℝ) - ((Int.floor (y - 1 / 8) : ℝ) + (m : ℝ)) =
          y - (Int.floor (y - 1 / 8) : ℝ) := by ring
      rw [hy_sub, hShift1 F_fund hPer_Ffund k x (y - (Int.floor (y - 1 / 8) : ℝ))]
      ext
      · rfl
      · dsimp; ring
    let g_band : ℤ → ℝ × ℝ → ℝ × ℝ := fun m p =>
      ((F_fund (p.1, p.2 - (m : ℝ))).1, (F_fund (p.1, p.2 - (m : ℝ))).2 + (m : ℝ))
    have hCont_gband : ∀ m : ℤ, Continuous (g_band m) := by
      intro m
      have hinner : Continuous (fun p : ℝ × ℝ => F_fund (p.1, p.2 - (m : ℝ))) :=
        hCont_Ffund.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const))
      exact (continuous_fst.comp hinner).prodMk
        ((continuous_snd.comp hinner).add continuous_const)
    have hEqOn_band : ∀ m : ℤ,
        Set.EqOn Φ₃ (g_band m) {p : ℝ × ℝ | 1 / 8 + (m : ℝ) ≤ p.2 ∧ p.2 ≤ 1 / 8 + (m : ℝ) + 1} := by
      rintro m ⟨θ, z⟩ ⟨hz_lo, hz_hi⟩
      dsimp only at hz_lo hz_hi
      rcases eq_or_lt_of_le hz_hi with rfl | hz_lt
      · have hz_line : (1 / 8 : ℝ) + (m : ℝ) + 1 = 1 / 8 + ((m + 1 : ℤ) : ℝ) := by
          push_cast
          ring
        rw [hz_line, hΦ₃_lines θ (m + 1)]
        dsimp only [g_band]
        have hsub : 1 / 8 + ((m + 1 : ℤ) : ℝ) - (m : ℝ) = 9 / 8 := by
          push_cast
          ring
        rw [hsub, hFfund_top98 θ]
        ext <;> dsimp
        push_cast
        ring
      · have hfl : Int.floor (z - 1 / 8) = m := by
          rw [Int.floor_eq_iff]
          exact ⟨by linarith, by linarith⟩
        dsimp only [Φ₃, g_band]
        rw [hfl]
    have hCont_Φ₃ : Continuous Φ₃ := by
      rw [continuous_iff_continuousAt]
      intro p₀
      let M : ℤ := Int.floor (p₀.2 - 1 / 8)
      let C_lo : Set (ℝ × ℝ) :=
        {p : ℝ × ℝ | 1 / 8 + ((M - 1 : ℤ) : ℝ) ≤ p.2 ∧ p.2 ≤ 1 / 8 + ((M - 1 : ℤ) : ℝ) + 1}
      let C_hi : Set (ℝ × ℝ) :=
        {p : ℝ × ℝ | 1 / 8 + (M : ℝ) ≤ p.2 ∧ p.2 ≤ 1 / 8 + (M : ℝ) + 1}
      have hCl_lo : IsClosed C_lo :=
        (isClosed_le continuous_const continuous_snd).inter
          (isClosed_le continuous_snd continuous_const)
      have hCl_hi : IsClosed C_hi :=
        (isClosed_le continuous_const continuous_snd).inter
          (isClosed_le continuous_snd continuous_const)
      have hOn_union : ContinuousOn Φ₃ (C_lo ∪ C_hi) :=
        ((hCont_gband (M - 1)).continuousOn.congr (hEqOn_band (M - 1))).union_of_isClosed
          ((hCont_gband M).continuousOn.congr (hEqOn_band M)) hCl_lo hCl_hi
      have hp₀_lo : 1 / 8 + (M : ℝ) - 1 < p₀.2 := by
        dsimp only [M]
        linarith [Int.floor_le (p₀.2 - 1 / 8)]
      have hp₀_hi : p₀.2 < 1 / 8 + (M : ℝ) + 1 := by
        dsimp only [M]
        linarith [Int.lt_floor_add_one (p₀.2 - 1 / 8)]
      have hNhds_box : Set.univ ×ˢ Set.Icc (1 / 8 + (M : ℝ) - 1) (1 / 8 + (M : ℝ) + 1) ∈ nhds p₀ :=
        prod_mem_nhds Filter.univ_mem (Icc_mem_nhds hp₀_lo hp₀_hi)
      have hSub_union :
          Set.univ ×ˢ Set.Icc (1 / 8 + (M : ℝ) - 1) (1 / 8 + (M : ℝ) + 1) ⊆ C_lo ∪ C_hi := by
        rintro ⟨x, y⟩ ⟨_, ⟨hy1, hy2⟩⟩
        rcases le_total y (1 / 8 + (M : ℝ)) with hle | hge
        · left
          refine ⟨?_, ?_⟩ <;> push_cast <;> linarith
        · exact Or.inr ⟨hge, hy2⟩
      exact hOn_union.continuousAt (Filter.mem_of_superset hNhds_box hSub_union)
    have hFloor_Φ₃ : ∀ p : ℝ × ℝ, Int.floor ((Φ₃ p).2 - 1 / 8) = Int.floor (p.2 - 1 / 8) := by
      rintro ⟨x, y⟩
      let n : ℤ := Int.floor (y - 1 / 8)
      have hy0 : y - (n : ℝ) ∈ Set.Ico (1 / 8 : ℝ) (9 / 8) :=
        ⟨by dsimp only [n]; linarith [Int.floor_le (y - 1 / 8)],
         by dsimp only [n]; linarith [Int.lt_floor_add_one (y - 1 / 8)]⟩
      obtain ⟨h1, h2⟩ := hFfund_Ico x (y - (n : ℝ)) hy0
      rw [Int.floor_eq_iff]
      change (n : ℝ) ≤ (F_fund (x, y - (n : ℝ))).2 + (n : ℝ) - 1 / 8 ∧
        (F_fund (x, y - (n : ℝ))).2 + (n : ℝ) - 1 / 8 < (n : ℝ) + 1
      exact ⟨by linarith, by linarith⟩
    have hBij_Φ₃ : Function.Bijective Φ₃ := by
      refine ⟨?_, ?_⟩
      · rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hEq
        have hn : Int.floor (y₁ - 1 / 8) = Int.floor (y₂ - 1 / 8) := by
          calc Int.floor (y₁ - 1 / 8)
              = Int.floor ((Φ₃ (x₁, y₁)).2 - 1 / 8) := (hFloor_Φ₃ (x₁, y₁)).symm
            _ = Int.floor ((Φ₃ (x₂, y₂)).2 - 1 / 8) := by rw [hEq]
            _ = Int.floor (y₂ - 1 / 8) := hFloor_Φ₃ (x₂, y₂)
        let n : ℤ := Int.floor (y₁ - 1 / 8)
        have hn₂ : Int.floor (y₂ - 1 / 8) = n := hn.symm
        have hEq_fund : F_fund (x₁, y₁ - (n : ℝ)) = F_fund (x₂, y₂ - (n : ℝ)) := by
          have hf1 := congrArg Prod.fst hEq
          have hf2 := congrArg Prod.snd hEq
          dsimp only [Φ₃] at hf1 hf2
          rw [hn₂] at hf1 hf2
          ext
          · exact hf1
          · linarith
        have hz₁ : y₁ - (n : ℝ) ∈ Set.Ico (1 / 8 : ℝ) (9 / 8) :=
          ⟨by dsimp only [n]; linarith [Int.floor_le (y₁ - 1 / 8)],
           by dsimp only [n]; linarith [Int.lt_floor_add_one (y₁ - 1 / 8)]⟩
        have hz₂ : y₂ - (n : ℝ) ∈ Set.Ico (1 / 8 : ℝ) (9 / 8) :=
          ⟨by rw [← hn₂]; linarith [Int.floor_le (y₂ - 1 / 8)],
           by rw [← hn₂]; linarith [Int.lt_floor_add_one (y₂ - 1 / 8)]⟩
        obtain ⟨hx_eq, hz_eq⟩ := hFfund_inj x₁ (y₁ - (n : ℝ)) x₂ (y₂ - (n : ℝ)) hz₁ hz₂ hEq_fund
        exact Prod.ext hx_eq (by linarith)
      · rintro ⟨u, v⟩
        let n : ℤ := Int.floor (v - 1 / 8)
        have hv0 : v - (n : ℝ) ∈ Set.Ico (1 / 8 : ℝ) (9 / 8) :=
          ⟨by dsimp only [n]; linarith [Int.floor_le (v - 1 / 8)],
           by dsimp only [n]; linarith [Int.lt_floor_add_one (v - 1 / 8)]⟩
        obtain ⟨θ, z₀, ⟨hz₀1, hz₀2⟩, hHit⟩ := hFfund_surj (u, v - (n : ℝ)) hv0
        refine ⟨(θ, z₀ + (n : ℝ)), ?_⟩
        have hfl : Int.floor ((z₀ + (n : ℝ)) - 1 / 8) = n := by
          rw [Int.floor_eq_iff]
          exact ⟨by linarith, by linarith⟩
        dsimp only [Φ₃]
        rw [hfl, add_sub_cancel_right, hHit]
        ext <;> simp
    
    let e_Φ₃ : (ℝ × ℝ) ≃ (ℝ × ℝ) := Equiv.ofBijective Φ₃ hBij_Φ₃
    let Φ₃_inv : ℝ × ℝ → ℝ × ℝ := e_Φ₃.symm
    have hLeft_Φ₃ : ∀ p : ℝ × ℝ, Φ₃_inv (Φ₃ p) = p := fun p => e_Φ₃.symm_apply_apply p
    have hRight_Φ₃ : ∀ q : ℝ × ℝ, Φ₃ (Φ₃_inv q) = q := fun q => e_Φ₃.apply_symm_apply q
    let K₀ : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (1 / 8 : ℝ) (9 / 8)
    have hComp_K₀ : IsCompact K₀ := isCompact_Icc.prod isCompact_Icc
    have hNe_K₀ : K₀.Nonempty := ⟨(0, 1 / 8), ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, by norm_num⟩⟩
    let d_disp : ℝ × ℝ → ℝ := fun p => |(Φ₃ p).1 - p.1| + |(Φ₃ p).2 - p.2|
    have hCont_disp : Continuous d_disp :=
      (((continuous_fst.comp hCont_Φ₃).sub continuous_fst).abs).add
        (((continuous_snd.comp hCont_Φ₃).sub continuous_snd).abs)
    obtain ⟨p_dmax, _, hp_dmax⟩ := hComp_K₀.exists_isMaxOn hNe_K₀ hCont_disp.continuousOn
    have hp_dmax' : ∀ p ∈ K₀, d_disp p ≤ d_disp p_dmax := isMaxOn_iff.mp hp_dmax
    let C : ℝ := d_disp p_dmax
    have hC_nonneg : 0 ≤ C := add_nonneg (abs_nonneg _) (abs_nonneg _)
    have hDisp_all : ∀ p : ℝ × ℝ, |(Φ₃ p).1 - p.1| ≤ C ∧ |(Φ₃ p).2 - p.2| ≤ C := by
      rintro ⟨x, y⟩
      let k : ℤ := Int.floor x
      let n : ℤ := Int.floor (y - 1 / 8)
      let x₀ : ℝ := x - (k : ℝ)
      let y₀ : ℝ := y - (n : ℝ)
      have hp₀_mem : (x₀, y₀) ∈ K₀ :=
        ⟨⟨by dsimp only [x₀, k]; linarith [Int.floor_le x],
          by dsimp only [x₀, k]; linarith [Int.lt_floor_add_one x]⟩,
         ⟨by dsimp only [y₀, n]; linarith [Int.floor_le (y - 1 / 8)],
          by dsimp only [y₀, n]; linarith [Int.lt_floor_add_one (y - 1 / 8)]⟩⟩
      have hsh : Φ₃ (x, y) = ((Φ₃ (x₀, y₀)).1 + (k : ℝ), (Φ₃ (x₀, y₀)).2 + (n : ℝ)) := by
        have hxy : (x, y) = (x₀ + (k : ℝ), y₀ + (n : ℝ)) := by
          dsimp only [x₀, y₀]
          ext <;> simp
        rw [hxy, hΦ₃_equiv (x₀, y₀) k n]
      have hsum : |(Φ₃ (x, y)).1 - x| + |(Φ₃ (x, y)).2 - y| ≤ C := by
        have h1 : (Φ₃ (x, y)).1 - x = (Φ₃ (x₀, y₀)).1 - x₀ := by
          rw [hsh]; dsimp only [x₀]; ring
        have h2 : (Φ₃ (x, y)).2 - y = (Φ₃ (x₀, y₀)).2 - y₀ := by
          rw [hsh]; dsimp only [y₀]; ring
        rw [h1, h2]
        exact hp_dmax' (x₀, y₀) hp₀_mem
      exact ⟨by linarith [abs_nonneg ((Φ₃ (x, y)).2 - y)],
             by linarith [abs_nonneg ((Φ₃ (x, y)).1 - x)]⟩
    have hCont_Φ₃_inv : Continuous Φ₃_inv := by
      rw [continuous_iff_continuousAt]
      intro q₀
      let K_dom : Set (ℝ × ℝ) :=
        Set.Icc (q₀.1 - C - 1) (q₀.1 + C + 1) ×ˢ Set.Icc (q₀.2 - C - 1) (q₀.2 + C + 1)
      have hComp_dom : IsCompact K_dom := isCompact_Icc.prod isCompact_Icc
      have : CompactSpace ↥K_dom := isCompact_iff_compactSpace.mp hComp_dom
      let e_sub : ↥K_dom ≃ ↥(Φ₃ '' K_dom) := {
        toFun := fun x => ⟨Φ₃ x.1, ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y => ⟨Φ₃_inv y.1, by
          rcases y.2 with ⟨x, hx, hxy⟩
          rw [← hxy, hLeft_Φ₃ x]
          exact hx⟩
        left_inv := fun x => Subtype.ext (hLeft_Φ₃ x.1)
        right_inv := fun y => Subtype.ext (hRight_Φ₃ y.1)
      }
      have hCont_esub : Continuous e_sub :=
        (hCont_Φ₃.comp continuous_subtype_val).subtype_mk _
      have hCont_esub_symm : Continuous e_sub.symm :=
        Continuous.continuous_symm_of_equiv_compact_to_t2 hCont_esub
      have hContOn_img : ContinuousOn Φ₃_inv (Φ₃ '' K_dom) := by
        rw [continuousOn_iff_continuous_domRestrict]
        exact continuous_subtype_val.comp hCont_esub_symm
      let B_nhds : Set (ℝ × ℝ) :=
        Set.Icc (q₀.1 - 1) (q₀.1 + 1) ×ˢ Set.Icc (q₀.2 - 1) (q₀.2 + 1)
      have hB_mem : B_nhds ∈ nhds q₀ :=
        prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith))
          (Icc_mem_nhds (by linarith) (by linarith))
      have hB_sub : B_nhds ⊆ Φ₃ '' K_dom := by
        rintro q ⟨⟨hqx1, hqx2⟩, ⟨hqy1, hqy2⟩⟩
        let p : ℝ × ℝ := Φ₃_inv q
        have hpq : Φ₃ p = q := hRight_Φ₃ q
        obtain ⟨hdx, hdy⟩ := hDisp_all p
        rw [hpq] at hdx hdy
        refine ⟨p, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, hpq⟩
        · linarith [(abs_le.mp hdx).2]
        · linarith [(abs_le.mp hdx).1]
        · linarith [(abs_le.mp hdy).2]
        · linarith [(abs_le.mp hdy).1]
      exact hContOn_img.continuousAt (Filter.mem_of_superset hB_mem hB_sub)
    
    have hΦ₃_id_hi : ∀ z ∈ Set.Icc (7 / 8 : ℝ) (9 / 8), Φ₃ (0, z) = (0, z) := by
      intro z ⟨hz1, hz2⟩
      have hband := hEqOn_band 0 (show ((0 : ℝ), z) ∈
        {p : ℝ × ℝ | 1 / 8 + ((0 : ℤ) : ℝ) ≤ p.2 ∧ p.2 ≤ 1 / 8 + ((0 : ℤ) : ℝ) + 1} by
        dsimp
        exact ⟨by linarith, by linarith⟩)
      rw [hband]
      dsimp only [g_band, F_fund]
      simp only [Int.cast_zero, sub_zero, add_zero]
      rcases eq_or_lt_of_le hz1 with rfl | hgt
      · rw [ite_eq_left le_rfl, hG₃_top 0]
      · exact ite_eq_right (not_le.mpr hgt)
    obtain ⟨_, ts, hlen, hpw, hhead, hlast, haff⟩ := hG₃_pa
    have hts_ne : ts ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hts_pos : 0 < ts.length := by omega
    have hts_0 : ts[0]'hts_pos = 1 / 8 := by
      rcases List.head?_eq_some_iff.mp hhead with ⟨ys, h_eq⟩
      simp [h_eq]
    have hts_last : ts[ts.length - 1]'(by omega) = 7 / 8 := by
      rcases List.getLast?_eq_some_iff.mp hlast with ⟨ys, h_eq⟩
      have hidx : ts.length - 1 = ys.length := by simp [h_eq]
      simp [h_eq, List.getElem_append_right]
    have hpw_idx := List.pairwise_iff_getElem.mp hpw
    have hts_bounds : ∀ (j : ℕ) (hj : j < ts.length),
        ts[j]'hj ∈ Set.Icc (1 / 8 : ℝ) (7 / 8) := by
      intro j hj
      refine ⟨?_, ?_⟩
      · rcases Nat.eq_zero_or_pos j with rfl | hj_pos
        · exact le_of_eq hts_0.symm
        · exact le_of_lt (hts_0 ▸ hpw_idx 0 j hts_pos hj hj_pos)
      · rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hj) with hj_eq | hj_lt
        · have h_eq : ts[j]'hj = ts[ts.length - 1]'(by omega) := by simp [hj_eq]
          rw [h_eq, hts_last]
        · exact le_of_lt (hts_last ▸ hpw_idx j (ts.length - 1) hj (by omega) hj_lt)
    let ts' : List ℝ := ts ++ [9 / 8]
    have hPA_Φ₃ : wt2Is1DPAOn (1 / 8) (9 / 8) (fun z => Φ₃ (0, z)) := by
      refine ⟨(hCont_Φ₃.comp (continuous_const.prodMk continuous_id)).continuousOn,
        ts', ?_, ?_, ?_, ?_, ?_⟩
      · simp only [ts', List.length_append, List.length_singleton]
        omega
      · rw [List.pairwise_append]
        refine ⟨hpw, List.pairwise_singleton _ _, ?_⟩
        intro a ha b hb
        have hb_eq : b = 9 / 8 := List.mem_singleton.mp hb
        rcases List.mem_iff_getElem.mp ha with ⟨j, hj, rfl⟩
        have hhi := (hts_bounds j hj).2
        linarith
      · dsimp only [ts']
        rw [List.head?_append_of_ne_nil ts hts_ne]
        exact hhead
      · dsimp only [ts']
        rw [List.getLast?_append_of_ne_nil ts (List.cons_ne_nil _ _)]
        rfl
      · intro i hi
        dsimp only
        intro α ⟨hα0, hα1⟩
        have hlen' : ts'.length = ts.length + 1 := by simp [ts']
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ (by omega : i + 1 < ts.length + 1)) with hi_lt | hi_eq
        · have ht₀_eq : ts'[i]'(Nat.lt_of_succ_lt hi) = ts[i]'(Nat.lt_of_succ_lt hi_lt) :=
            List.getElem_append_left (Nat.lt_of_succ_lt hi_lt)
          have ht₁_eq : ts'[i + 1]'hi = ts[i + 1]'hi_lt :=
            List.getElem_append_left hi_lt
          rw [ht₀_eq, ht₁_eq]
          obtain ⟨ht₀_lo, ht₀_hi⟩ := hts_bounds i (Nat.lt_of_succ_lt hi_lt)
          obtain ⟨ht₁_lo, ht₁_hi⟩ := hts_bounds (i + 1) hi_lt
          have hcomb_mem : (1 - α) * ts[i]'(Nat.lt_of_succ_lt hi_lt) + α * ts[i + 1]'hi_lt ∈
              Set.Icc (1 / 8 : ℝ) (7 / 8) :=
            ⟨by nlinarith, by nlinarith⟩
          rw [hΦ₃_band 0 _ hcomb_mem,
              hΦ₃_band 0 _ ⟨ht₀_lo, ht₀_hi⟩,
              hΦ₃_band 0 _ ⟨ht₁_lo, ht₁_hi⟩]
          exact haff i hi_lt α ⟨hα0, hα1⟩
        · have hi_idx : i = ts.length - 1 := by omega
          have ht₀_eq : ts'[i]'(Nat.lt_of_succ_lt hi) = 7 / 8 := by
            have h1 : ts'[i]'(Nat.lt_of_succ_lt hi) = ts[i]'(by omega) :=
              List.getElem_append_left (by omega)
            rw [h1]
            simpa [hi_idx] using hts_last
          have ht₁_eq : ts'[i + 1]'hi = 9 / 8 := by
            have h1 : ts'[i + 1]'hi = ([9 / 8] : List ℝ)[(i + 1) - ts.length]'(by simp; omega) :=
              List.getElem_append_right (by omega)
            rw [h1]
            have h0 : (i + 1) - ts.length = 0 := by omega
            simp [h0]
          rw [ht₀_eq, ht₁_eq]
          have hcomb_mem : (1 - α) * (7 / 8 : ℝ) + α * (9 / 8 : ℝ) ∈ Set.Icc (7 / 8 : ℝ) (9 / 8) :=
            ⟨by nlinarith, by nlinarith⟩
          rw [hΦ₃_id_hi _ hcomb_mem,
              hΦ₃_id_hi (7 / 8) ⟨le_rfl, by norm_num⟩,
              hΦ₃_id_hi (9 / 8) ⟨by norm_num, le_rfl⟩]
          ext <;> simp
    exact ⟨Φ₃, Φ₃_inv, ⟨hCont_Φ₃, hCont_Φ₃_inv, hLeft_Φ₃, hRight_Φ₃, hΦ₃_equiv⟩,
      hΦ₃_band, hΦ₃_lines, hPA_Φ₃⟩


theorem miter_core_target_polys_and_clearance : WindingEngineSpec → MeistersParabolaProp →
    ∀ (A : List (ℝ × ℝ)) (E_in E_out : ℝ × ℝ) (δ : ℝ) (W_open : Set (ℝ × ℝ)),
      3 ≤ A.length →
      0 < δ → δ < 1 / 8 →
      (∀ h0 : 0 < A.length, ∀ hL : A.length - 1 < A.length,
        let p₀ := A[0]'h0
        let p_L := A[A.length - 1]'hL
        let K_base := jordanDisk2D A ∪ convexHull ℝ ({E_in, p₀, p_L, E_out} : Set (ℝ × ℝ))
        p₀.1 = 0 ∧ p_L.1 = 0 ∧ p₀.2 < p_L.2 ∧
        p_L.2 - p₀.2 < 1 ∧ E_out.2 - E_in.2 < 1 ∧
        E_in.1 = -2 * δ ∧ E_out.1 = -2 * δ ∧
        E_in.2 < E_out.2 ∧
        IsSimplePoly2D A ∧
        (∀ i : ℕ, ∀ hi : i + 1 < A.length, ∀ α ∈ Set.Icc (0 : ℝ) 1,
          let q := (1 - α) • (A[i]'(Nat.lt_of_succ_lt hi)) + α • (A[i + 1]'hi)
          ((i = 0 ∧ α = 0) ∨ (i + 1 = A.length - 1 ∧ α = 1)) ∨ (0 < q.1 ∧ q.1 < 1 - 4 * δ)) ∧
        Disjoint (segment ℝ E_in p₀) (segment ℝ p_L E_out) ∧
        (∀ k n : ℤ, (k ≠ 0 ∨ n ≠ 0) →
          Disjoint K_base ((fun p : ℝ × ℝ => (p.1 + (k : ℝ), p.2 + (n : ℝ))) '' K_base)) ∧
        IsOpen W_open ∧
        K_base ⊆ W_open) →
      ∀ (h0 : 0 < A.length) (hL : A.length - 1 < A.length),
        let p₀ := A[0]'h0
        let p_L := A[A.length - 1]'hL
        let M_in : ℝ × ℝ := (1 / 2 : ℝ) • (E_in + p₀)
        let M_out : ℝ × ℝ := (1 / 2 : ℝ) • (E_out + p_L)
        let K_base := jordanDisk2D A ∪ convexHull ℝ ({E_in, p₀, p_L, E_out} : Set (ℝ × ℝ))
        let C_dom := cmCoreDom A E_in E_out
        let C_tgt := cmCoreTgt A E_in E_out
        let chainSet :=
          segment ℝ E_in p₀ ∪
            (⋃ i : Fin (A.length - 1),
              segment ℝ (A[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))
                (A[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt))) ∪
            segment ℝ p_L E_out
        C_dom.length = A.length + 2 ∧
        C_tgt.length = A.length + 2 ∧
        IsSimplePoly2D C_dom ∧
        IsSimplePoly2D C_tgt ∧
        jordanDisk2D C_dom = K_base ∧
        jordanDisk2D C_tgt ⊆ K_base ∧
        (∀ z ∈ jordanDisk2D C_tgt,
          -2 * δ ≤ z.1 ∧ z.1 ≤ -δ ∧
          0 ≤ det2D (p₀ - E_in) (z - E_in) ∧
          0 ≤ det2D (E_out - p_L) (z - p_L) ∧
          (-2 * δ = z.1 → z ∈ segment ℝ E_in E_out)) ∧
        cmOpenChainSet C_dom = chainSet ∧
        cmOpenChainSet C_tgt =
          segment ℝ E_in M_in ∪ segment ℝ M_in M_out ∪ segment ℝ M_out E_out ∧
        (∀ p ∈ cmOpenChainSet C_dom, p = E_in ∨ p = E_out ∨ -2 * δ < p.1) ∧
        (∀ p ∈ cmOpenChainSet C_tgt, p = E_in ∨ p = E_out ∨ -2 * δ < p.1) ∧
        ∃ r_clear : ℝ, 0 < r_clear ∧ r_clear ≤ δ / 2 ∧
          ∀ K : Set (ℝ × ℝ), IsCompact K →
            (∀ p ∈ K, -2 * δ ≤ p.1 ∧
              (p ∈ K_base ∨ ∃ q ∈ cmOpenChainSet C_dom, ‖p - q‖ ≤ r_clear)) →
            K ⊆ W_open ∧
            K ⊆ {p : ℝ × ℝ | -2 * δ ≤ p.1 ∧ p.1 ≤ 1 - 3 * δ} ∧
            (∀ k n : ℤ, (k ≠ 0 ∨ n ≠ 0) →
              Disjoint K ((fun p : ℝ × ℝ => (p.1 + (k : ℝ), p.2 + (n : ℝ))) '' K)) :=
by
  intro hWind hMeisters A E_in E_out δ W_open hLen3 hδ_pos hδ_lt hProps h0 hL
  obtain ⟨hp₀_x, hpL_x, hp_lt, hp_diff, hE_diff, hEin_x, hEout_x, hE_lt,
      hSimpleA, hIntA, hDisj_seg, hDisj_Z2, hOpenW, hSubW⟩ := hProps h0 hL
  let p₀ := A[0]'h0
  let p_L := A[A.length - 1]'hL
  change p₀.1 = 0 at hp₀_x
  change p_L.1 = 0 at hpL_x
  change p₀.2 < p_L.2 at hp_lt
  let M_in : ℝ × ℝ := (1 / 2 : ℝ) • (E_in + p₀)
  let M_out : ℝ × ℝ := (1 / 2 : ℝ) • (E_out + p_L)
  let T_trap : Set (ℝ × ℝ) := convexHull ℝ ({E_in, p₀, p_L, E_out} : Set (ℝ × ℝ))
  let K_base : Set (ℝ × ℝ) := jordanDisk2D A ∪ T_trap
  let C_dom := cmCoreDom A E_in E_out
  let C_tgt := cmCoreTgt A E_in E_out
  let chainSet :=
    segment ℝ E_in p₀ ∪
      (⋃ i : Fin (A.length - 1),
        segment ℝ (A[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)))
          (A[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt))) ∪
      segment ℝ p_L E_out

  have hGetEq : ∀ (L : List (ℝ × ℝ)) (a b : ℕ) (ha : a < L.length) (hb : b < L.length),
      a = b → L[a]'ha = L[b]'hb := by
    rintro _ _ _ _ _ rfl
    rfl

  have hVertA : ∀ v ∈ A, 0 ≤ v.1 ∧ v.1 ≤ 1 - 4 * δ := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    by_cases hi0 : i = 0
    · rw [hGetEq A i 0 hi h0 hi0]
      exact ⟨by linarith [hp₀_x], by linarith [hp₀_x, hδ_lt]⟩
    · by_cases hiL : i = A.length - 1
      · rw [hGetEq A i (A.length - 1) hi hL hiL]
        exact ⟨by linarith [hpL_x], by linarith [hpL_x, hδ_lt]⟩
      · have hj : (i - 1) + 1 < A.length := by omega
        rcases hIntA (i - 1) hj 1 ⟨zero_le_one, le_rfl⟩ with (⟨_, h10⟩ | ⟨hjL, _⟩) | hq
        · norm_num at h10
        · omega
        · have hEq : (1 - (1 : ℝ)) • (A[i - 1]'(Nat.lt_of_succ_lt hj)) +
              (1 : ℝ) • (A[(i - 1) + 1]'hj) = A[i]'hi := by
            rw [sub_self, zero_smul, zero_add, one_smul]
            exact hGetEq A ((i - 1) + 1) i hj hi (by omega)
          rw [hEq] at hq
          exact ⟨le_of_lt hq.1, le_of_lt hq.2⟩

  
  
  
  have hLen_dom : C_dom.length = A.length + 2 := by
    simp [C_dom, cmCoreDom]

  have hCdom_0 : ∀ h : 0 < C_dom.length, C_dom[0]'h = E_in := fun _ => rfl

  have hCdom_mid : ∀ (i : ℕ) (hi : i < A.length) (hm : i + 1 < C_dom.length),
      C_dom[i + 1]'hm = A[i]'hi := by
    intro i hi hm
    change (A ++ [E_out])[i]'(by simp; omega) = A[i]'hi
    exact List.getElem_append_left hi

  have hCdom_last : ∀ h : A.length + 1 < C_dom.length,
      C_dom[A.length + 1]'h = E_out := by
    intro h
    change (A ++ [E_out])[A.length]'(by simp) = E_out
    rw [List.getElem_append_right le_rfl]
    simp

  have hCdom_1 : ∀ h : 1 < C_dom.length, C_dom[1]'h = p₀ :=
    fun h => hCdom_mid 0 h0 h

  have hCdom_A : ∀ h : A.length < C_dom.length, C_dom[A.length]'h = p_L := by
    intro h
    have hIdx : A.length = (A.length - 1) + 1 := by omega
    have hm : (A.length - 1) + 1 < C_dom.length := by omega
    exact (hGetEq C_dom A.length ((A.length - 1) + 1) h hm hIdx).trans
      (hCdom_mid (A.length - 1) hL hm)

  have hChain_dom : cmOpenChainSet C_dom = chainSet := by
    ext x
    unfold cmOpenChainSet
    simp only [chainSet, Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro ⟨m, hx⟩
      have hm_lt : m.val < A.length + 1 := by have := m.isLt; omega
      by_cases hm0 : m.val = 0
      · left; left
        have h1 : C_dom[m.val]'(Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _)) = E_in :=
          (hGetEq C_dom m.val 0 _ (by omega) hm0).trans (hCdom_0 (by omega))
        have h2 : C_dom[m.val + 1]'(Nat.add_lt_of_lt_sub m.isLt) = p₀ :=
          (hGetEq C_dom (m.val + 1) 1 _ (by omega) (by omega)).trans (hCdom_1 (by omega))
        rwa [h1, h2] at hx
      · by_cases hmL : m.val = A.length
        · right
          have h1 : C_dom[m.val]'(Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _)) = p_L :=
            (hGetEq C_dom m.val A.length _ (by omega) hmL).trans (hCdom_A (by omega))
          have h2 : C_dom[m.val + 1]'(Nat.add_lt_of_lt_sub m.isLt) = E_out :=
            (hGetEq C_dom (m.val + 1) (A.length + 1) _ (by omega) (by omega)).trans
              (hCdom_last (by omega))
          rwa [h1, h2] at hx
        · left; right
          let idx : Fin (A.length - 1) := ⟨m.val - 1, by omega⟩
          refine ⟨idx, ?_⟩
          have hi0 : idx.val < A.length := by dsimp [idx]; omega
          have hi1 : idx.val + 1 < A.length := by dsimp [idx]; omega
          have h1 : C_dom[m.val]'(Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _)) = A[idx.val]'hi0 :=
            (hGetEq C_dom m.val (idx.val + 1) _ (by dsimp [idx]; omega) (by dsimp [idx]; omega)).trans
              (hCdom_mid idx.val hi0 (by dsimp [idx]; omega))
          have h2 : C_dom[m.val + 1]'(Nat.add_lt_of_lt_sub m.isLt) = A[idx.val + 1]'hi1 :=
            (hGetEq C_dom (m.val + 1) ((idx.val + 1) + 1) _ (by dsimp [idx]; omega) (by dsimp [idx]; omega)).trans
              (hCdom_mid (idx.val + 1) hi1 (by dsimp [idx]; omega))
          rwa [h1, h2] at hx
    · rintro ((hx | ⟨i, hx⟩) | hx)
      · refine ⟨⟨0, by omega⟩, ?_⟩
        dsimp only
        rwa [hCdom_0 (by omega), hCdom_1 (by omega)]
      · refine ⟨⟨i.val + 1, by have := i.isLt; omega⟩, ?_⟩
        dsimp only
        have hi0 : i.val < A.length := Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)
        have hi1 : i.val + 1 < A.length := Nat.add_lt_of_lt_sub i.isLt
        rwa [hCdom_mid i.val hi0 (by omega), hCdom_mid (i.val + 1) hi1 (by omega)]
      · refine ⟨⟨A.length, by omega⟩, ?_⟩
        dsimp only
        rwa [hCdom_A (by omega), hCdom_last (by omega)]

  have hSeg_Ein_p0 : ∀ q ∈ segment ℝ E_in p₀,
      -2 * δ ≤ q.1 ∧ q.1 ≤ 0 ∧ (q.1 = -2 * δ → q = E_in) ∧ (q.1 = 0 → q = p₀) := by
    intro q hq
    rw [segment_eq_image] at hq
    rcases hq with ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hqx : ((1 - t) • E_in + t • p₀).1 = (1 - t) * (-2 * δ) := by
      simp [hEin_x, hp₀_x]
    refine ⟨by rw [hqx]; nlinarith, by rw [hqx]; nlinarith, ?_, ?_⟩
    · intro hEq
      have ht_zero : t = 0 := by rw [hqx] at hEq; nlinarith
      subst ht_zero; simp
    · intro hEq
      have ht_one : t = 1 := by rw [hqx] at hEq; nlinarith
      subst ht_one; simp

  have hSeg_pL_Eout : ∀ q ∈ segment ℝ p_L E_out,
      -2 * δ ≤ q.1 ∧ q.1 ≤ 0 ∧ (q.1 = 0 → q = p_L) ∧ (q.1 = -2 * δ → q = E_out) := by
    intro q hq
    rw [segment_eq_image] at hq
    rcases hq with ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hqx : ((1 - t) • p_L + t • E_out).1 = t * (-2 * δ) := by
      simp [hpL_x, hEout_x]
    refine ⟨by rw [hqx]; nlinarith, by rw [hqx]; nlinarith, ?_, ?_⟩
    · intro hEq
      have ht_zero : t = 0 := by rw [hqx] at hEq; nlinarith
      subst ht_zero; simp
    · intro hEq
      have ht_one : t = 1 := by rw [hqx] at hEq; nlinarith
      subst ht_one; simp

  have hSeg_A : ∀ (i : ℕ) (hi : i + 1 < A.length)
      (q : ℝ × ℝ), q ∈ segment ℝ (A[i]'(Nat.lt_of_succ_lt hi)) (A[i + 1]'hi) →
      0 ≤ q.1 ∧ (q.1 = 0 → (i = 0 ∧ q = p₀) ∨ (i + 1 = A.length - 1 ∧ q = p_L)) := by
    intro i hi q hq
    rw [segment_eq_image] at hq
    rcases hq with ⟨t, ht, rfl⟩
    rcases hIntA i hi t ht with (⟨hi0, ht0⟩ | ⟨hiL, ht1⟩) | hq_pos
    · subst hi0; subst ht0
      dsimp only
      rw [sub_zero, one_smul, zero_smul, add_zero]
      exact ⟨by linarith [hp₀_x], fun _ => Or.inl ⟨rfl, rfl⟩⟩
    · subst ht1
      dsimp only
      rw [sub_self, zero_smul, one_smul, zero_add]
      have hEq : A[i + 1]'hi = p_L := hGetEq A (i + 1) (A.length - 1) hi hL hiL
      rw [hEq]
      exact ⟨by linarith [hpL_x], fun _ => Or.inr ⟨hiL, rfl⟩⟩
    · exact ⟨le_of_lt hq_pos.1, fun h0x => False.elim (by linarith [hq_pos.1])⟩

  have hWall_dom : ∀ p ∈ cmOpenChainSet C_dom, p = E_in ∨ p = E_out ∨ -2 * δ < p.1 := by
    rw [hChain_dom]
    rintro p ((hp | hp) | hp)
    · obtain ⟨hlo, _, hEqIn, _⟩ := hSeg_Ein_p0 p hp
      rcases eq_or_lt_of_le hlo with hEq | hlt
      · exact Or.inl (hEqIn hEq.symm)
      · exact Or.inr (Or.inr hlt)
    · obtain ⟨i, hp⟩ := Set.mem_iUnion.mp hp
      have hi : i.val + 1 < A.length := Nat.add_lt_of_lt_sub i.isLt
      have h0le := (hSeg_A i.val hi p hp).1
      exact Or.inr (Or.inr (by linarith))
    · obtain ⟨hlo, _, _, hEqOut⟩ := hSeg_pL_Eout p hp
      rcases eq_or_lt_of_le hlo with hEq | hlt
      · exact Or.inr (Or.inl (hEqOut hEq.symm))
      · exact Or.inr (Or.inr hlt)

  have hEdgeDom_eq : ∀ (m : ℕ) (hm : m < C_dom.length),
      let seg := segment ℝ (C_dom[m]'hm)
        (C_dom[(m + 1) % C_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hm)))
      (m = 0 → seg = segment ℝ E_in p₀) ∧
      (∀ hi : m < A.length, 0 < m →
        seg = segment ℝ (A[m - 1]'(by omega)) (A[m]'hi)) ∧
      (m = A.length → seg = segment ℝ p_L E_out) ∧
      (m = A.length + 1 → seg = segment ℝ E_out E_in) := by
    intro m hm
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hm0
      have hmod : (m + 1) % C_dom.length = 1 := by
        rw [hm0]; exact Nat.mod_eq_of_lt (by omega)
      rw [(hGetEq C_dom m 0 hm (by omega) hm0).trans (hCdom_0 (by omega)),
          (hGetEq C_dom _ 1 _ (by omega) hmod).trans (hCdom_1 (by omega))]
    · intro hmA hm_pos
      have hmod : (m + 1) % C_dom.length = m + 1 := Nat.mod_eq_of_lt (by omega)
      have h1 : C_dom[m]'hm = A[m - 1]'(by omega) :=
        (hGetEq C_dom m ((m - 1) + 1) hm (by omega) (by omega)).trans
          (hCdom_mid (m - 1) (by omega) (by omega))
      have h2 : C_dom[(m + 1) % C_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hm)) = A[m]'hmA :=
        (hGetEq C_dom _ (m + 1) _ (by omega) hmod).trans (hCdom_mid m hmA (by omega))
      rw [h1, h2]
    · intro hmL
      have hmod : (m + 1) % C_dom.length = A.length + 1 := by
        rw [hmL]; exact Nat.mod_eq_of_lt (by omega)
      rw [(hGetEq C_dom m A.length hm (by omega) hmL).trans (hCdom_A (by omega)),
          (hGetEq C_dom _ (A.length + 1) _ (by omega) hmod).trans (hCdom_last (by omega))]
    · intro hmLast
      have hmod : (m + 1) % C_dom.length = 0 := by
        rw [hmLast, show A.length + 1 + 1 = C_dom.length by omega, Nat.mod_self]
      rw [(hGetEq C_dom m (A.length + 1) hm (by omega) hmLast).trans (hCdom_last (by omega)),
          (hGetEq C_dom _ 0 _ (by omega) hmod).trans (hCdom_0 (by omega))]

  have hSimple_dom : IsSimplePoly2D C_dom := by
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro i
      by_cases hi0 : i.val = 0
      · have hmod : (i.val + 1) % C_dom.length = 1 := by
          rw [hi0]; exact Nat.mod_eq_of_lt (by omega)
        rw [(hGetEq C_dom i.val 0 i.isLt (by omega) hi0).trans (hCdom_0 (by omega)),
            (hGetEq C_dom _ 1 _ (by omega) hmod).trans (hCdom_1 (by omega))]
        intro hEq; have := congrArg Prod.fst hEq; linarith [hEin_x, hp₀_x]
      · by_cases hiA : i.val < A.length
        · have hmod : (i.val + 1) % C_dom.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          have h1 : C_dom[i.val]'i.isLt = A[i.val - 1]'(by omega) :=
            (hGetEq C_dom i.val ((i.val - 1) + 1) i.isLt (by omega) (by omega)).trans
              (hCdom_mid (i.val - 1) (by omega) (by omega))
          have h2 : C_dom[(i.val + 1) % C_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
              A[i.val]'hiA :=
            (hGetEq C_dom _ (i.val + 1) _ (by omega) hmod).trans (hCdom_mid i.val hiA (by omega))
          rw [h1, h2]
          have hA_neq := hSimpleA.2.1 ⟨i.val - 1, by omega⟩
          dsimp only at hA_neq
          have hmodA : (i.val - 1 + 1) % A.length = i.val := by
            rw [show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hiA]
          rwa [hGetEq A _ i.val _ hiA hmodA] at hA_neq
        · by_cases hiL : i.val = A.length
          · have hmod : (i.val + 1) % C_dom.length = A.length + 1 := by
              rw [hiL]; exact Nat.mod_eq_of_lt (by omega)
            rw [(hGetEq C_dom i.val A.length i.isLt (by omega) hiL).trans (hCdom_A (by omega)),
                (hGetEq C_dom _ (A.length + 1) _ (by omega) hmod).trans (hCdom_last (by omega))]
            intro hEq; have := congrArg Prod.fst hEq; linarith [hpL_x, hEout_x]
          · have hiLast : i.val = A.length + 1 := by have := i.isLt; omega
            have hmod : (i.val + 1) % C_dom.length = 0 := by
              rw [hiLast, show A.length + 1 + 1 = C_dom.length by omega, Nat.mod_self]
            rw [(hGetEq C_dom i.val (A.length + 1) i.isLt (by omega) hiLast).trans
                  (hCdom_last (by omega)),
                (hGetEq C_dom _ 0 _ (by omega) hmod).trans (hCdom_0 (by omega))]
            intro hEq; have := congrArg Prod.snd hEq; linarith [hE_lt]
    · intro i q ⟨hq1, hq2⟩
      have hNxt2 : segment ℝ
            (C_dom[(i.val + 1) % C_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
            (C_dom[(i.val + 2) % C_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
          segment ℝ
            (C_dom[(i.val + 1) % C_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
            (C_dom[((i.val + 1) % C_dom.length + 1) % C_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) := by
        have hmod2 : (i.val + 2) % C_dom.length = ((i.val + 1) % C_dom.length + 1) % C_dom.length := by
          rw [Nat.mod_add_mod, show i.val + 1 + 1 = i.val + 2 by omega]
        rw [hGetEq C_dom _ _ _ _ hmod2]
      rw [hNxt2] at hq2
      by_cases hi0 : i.val = 0
      · have hmod1 : (i.val + 1) % C_dom.length = 1 := by
          rw [hi0]; exact Nat.mod_eq_of_lt (by omega)
        rw [(hEdgeDom_eq i.val i.isLt).1 hi0] at hq1
        have hE1 : segment ℝ
              (C_dom[(i.val + 1) % C_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
              (C_dom[((i.val + 1) % C_dom.length + 1) % C_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
            segment ℝ (A[0]'h0) (A[1]'(by omega)) := by
          simpa [hmod1] using (hEdgeDom_eq 1 (by omega)).2.1 (by omega) (by omega)
        rw [hE1] at hq2
        have hqx : q.1 = 0 := le_antisymm (hSeg_Ein_p0 q hq1).2.1 (hSeg_A 0 (by omega) q hq2).1
        rw [Set.mem_singleton_iff, (hSeg_Ein_p0 q hq1).2.2.2 hqx,
            (hGetEq C_dom _ 1 _ (by omega) hmod1).trans (hCdom_1 (by omega))]
      · by_cases hi_mid : i.val + 1 < A.length
        · have hmod1 : (i.val + 1) % C_dom.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          rw [(hEdgeDom_eq i.val i.isLt).2.1 (by omega) (by omega)] at hq1
          have hE2 : segment ℝ
                (C_dom[(i.val + 1) % C_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
                (C_dom[((i.val + 1) % C_dom.length + 1) % C_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
              segment ℝ (A[i.val]'(by omega)) (A[i.val + 1]'hi_mid) := by
            have h := (hEdgeDom_eq (i.val + 1) (by omega)).2.1 hi_mid (by omega)
            rw [hGetEq C_dom _ (i.val + 1) _ (by omega) hmod1]
            have hmod2 : ((i.val + 1) % C_dom.length + 1) % C_dom.length =
                (i.val + 1 + 1) % C_dom.length := by rw [hmod1]
            rw [hGetEq C_dom _ _ _ _ hmod2]
            simpa using h
          rw [hE2] at hq2
          have hConsecA := hSimpleA.2.2.1 ⟨i.val - 1, by omega⟩
          dsimp only at hConsecA
          have hm1 : (i.val - 1 + 1) % A.length = i.val := by
            rw [show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt (by omega)]
          have hm2 : (i.val - 1 + 2) % A.length = i.val + 1 := by
            rw [show i.val - 1 + 2 = i.val + 1 by omega, Nat.mod_eq_of_lt hi_mid]
          rw [hGetEq A _ i.val _ (by omega) hm1, hGetEq A _ (i.val + 1) _ hi_mid hm2] at hConsecA
          have hq_eq : q = A[i.val]'(by omega) := hConsecA ⟨hq1, hq2⟩
          rw [Set.mem_singleton_iff, hq_eq,
              (hGetEq C_dom _ (i.val + 1) _ (by omega) hmod1).trans
                (hCdom_mid i.val (by omega) (by omega))]
        · by_cases hiLm1 : i.val = A.length - 1
          · have hmod1 : (i.val + 1) % C_dom.length = A.length := by
              rw [hiLm1, show A.length - 1 + 1 = A.length by omega]
              exact Nat.mod_eq_of_lt (by omega)
            rw [(hEdgeDom_eq i.val i.isLt).2.1 (by omega) (by omega)] at hq1
            have hEL : segment ℝ
                  (C_dom[(i.val + 1) % C_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
                  (C_dom[((i.val + 1) % C_dom.length + 1) % C_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
                segment ℝ p_L E_out := by
              have h := (hEdgeDom_eq A.length (by omega)).2.2.1 rfl
              rw [hGetEq C_dom _ A.length _ (by omega) hmod1]
              have hmod2 : ((i.val + 1) % C_dom.length + 1) % C_dom.length =
                  (A.length + 1) % C_dom.length := by rw [hmod1]
              rw [hGetEq C_dom _ _ _ _ hmod2]
              exact h
            rw [hEL] at hq2
            have hqx : q.1 = 0 := le_antisymm (hSeg_pL_Eout q hq2).2.1
              (hSeg_A (i.val - 1) (by omega) q (by convert hq1 using 2; exact hGetEq A _ _ _ _ (by omega))).1
            rw [Set.mem_singleton_iff, (hSeg_pL_Eout q hq2).2.2.1 hqx,
                (hGetEq C_dom _ A.length _ (by omega) hmod1).trans (hCdom_A (by omega))]
          · by_cases hiL : i.val = A.length
            · have hmod1 : (i.val + 1) % C_dom.length = A.length + 1 := by
                rw [hiL]; exact Nat.mod_eq_of_lt (by omega)
              rw [(hEdgeDom_eq i.val i.isLt).2.2.1 hiL] at hq1
              have hELast : segment ℝ
                    (C_dom[(i.val + 1) % C_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
                    (C_dom[((i.val + 1) % C_dom.length + 1) % C_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
                  segment ℝ E_out E_in := by
                have h := (hEdgeDom_eq (A.length + 1) (by omega)).2.2.2 rfl
                rw [hGetEq C_dom _ (A.length + 1) _ (by omega) hmod1]
                have hmod2 : ((i.val + 1) % C_dom.length + 1) % C_dom.length =
                    (A.length + 1 + 1) % C_dom.length := by rw [hmod1]
                rw [hGetEq C_dom _ _ _ _ hmod2]
                exact h
              rw [hELast, segment_eq_image] at hq2
              rcases hq2 with ⟨t, _, hqt⟩
              have hqx : q.1 = -2 * δ := by
                have := congrArg Prod.fst hqt
                simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hEout_x, hEin_x] at this
                linarith
              rw [Set.mem_singleton_iff, (hSeg_pL_Eout q hq1).2.2.2 hqx,
                  (hGetEq C_dom _ (A.length + 1) _ (by omega) hmod1).trans (hCdom_last (by omega))]
            · have hiLast : i.val = A.length + 1 := by have := i.isLt; omega
              have hmod1 : (i.val + 1) % C_dom.length = 0 := by
                rw [hiLast, show A.length + 1 + 1 = C_dom.length by omega, Nat.mod_self]
              rw [(hEdgeDom_eq i.val i.isLt).2.2.2 hiLast, segment_eq_image] at hq1
              rcases hq1 with ⟨t, _, hqt⟩
              have hqx : q.1 = -2 * δ := by
                have := congrArg Prod.fst hqt
                simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hEout_x, hEin_x] at this
                linarith
              have hE0 : segment ℝ
                    (C_dom[(i.val + 1) % C_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
                    (C_dom[((i.val + 1) % C_dom.length + 1) % C_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
                  segment ℝ E_in p₀ := by
                have h := (hEdgeDom_eq 0 (by omega)).1 rfl
                rw [hGetEq C_dom _ 0 _ (by omega) hmod1]
                have hmod2 : ((i.val + 1) % C_dom.length + 1) % C_dom.length =
                    (0 + 1) % C_dom.length := by rw [hmod1]
                rw [hGetEq C_dom _ _ _ _ hmod2]
                exact h
              rw [hE0] at hq2
              rw [Set.mem_singleton_iff, (hSeg_Ein_p0 q hq2).2.2.1 hqx,
                  (hGetEq C_dom _ 0 _ (by omega) hmod1).trans (hCdom_0 (by omega))]
    · have hDisjOrd : ∀ (a b : ℕ) (ha : a < C_dom.length) (hb : b < C_dom.length),
          a < b → a + 1 ≠ b → ¬(a = 0 ∧ b = A.length + 1) →
          Disjoint
            (segment ℝ (C_dom[a]'ha)
              (C_dom[(a + 1) % C_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt ha))))
            (segment ℝ (C_dom[b]'hb)
              (C_dom[(b + 1) % C_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hb)))) := by
        intro a b ha hb hab hne1 hnotWrap
        by_cases ha0 : a = 0
        · rw [(hEdgeDom_eq a ha).1 ha0]
          by_cases hbA : b < A.length
          · rw [(hEdgeDom_eq b hb).2.1 hbA (by omega), Set.disjoint_left]
            intro q hq1 hq2
            have h2 := hSeg_A (b - 1) (by omega) q
              (by convert hq2 using 2; exact hGetEq A _ _ _ _ (by omega))
            have hqx : q.1 = 0 := le_antisymm (hSeg_Ein_p0 q hq1).2.1 h2.1
            have hqp0 : q = p₀ := (hSeg_Ein_p0 q hq1).2.2.2 hqx
            rcases h2.2 hqx with ⟨hb1, _⟩ | ⟨_, hqpL⟩
            · omega
            · have : p₀.2 = p_L.2 := by rw [← hqp0, hqpL]
              linarith [hp_lt]
          · have hbL : b = A.length := by omega
            rw [(hEdgeDom_eq b hb).2.2.1 hbL]
            exact hDisj_seg
        · have haA : a < A.length := by omega
          rw [(hEdgeDom_eq a ha).2.1 haA (by omega)]
          by_cases hbA : b < A.length
          · rw [(hEdgeDom_eq b hb).2.1 hbA (by omega)]
            have hDisjA := hSimpleA.2.2.2 ⟨a - 1, by omega⟩ ⟨b - 1, by omega⟩
              (by dsimp; omega)
              (by dsimp; rw [show a - 1 + 1 = a by omega, Nat.mod_eq_of_lt haA]; omega)
              (by dsimp; rw [show b - 1 + 1 = b by omega, Nat.mod_eq_of_lt hbA]; omega)
            dsimp only at hDisjA
            have hm1 : (a - 1 + 1) % A.length = a := by
              rw [show a - 1 + 1 = a by omega, Nat.mod_eq_of_lt haA]
            have hm2 : (b - 1 + 1) % A.length = b := by
              rw [show b - 1 + 1 = b by omega, Nat.mod_eq_of_lt hbA]
            rwa [hGetEq A _ a _ haA hm1, hGetEq A _ b _ hbA hm2] at hDisjA
          · by_cases hbL : b = A.length
            · rw [(hEdgeDom_eq b hb).2.2.1 hbL, Set.disjoint_left]
              intro q hq1 hq2
              have h1 := hSeg_A (a - 1) (by omega) q
                (by convert hq1 using 2; exact hGetEq A _ _ _ _ (by omega))
              have hqx : q.1 = 0 := le_antisymm (hSeg_pL_Eout q hq2).2.1 h1.1
              have hqpL : q = p_L := (hSeg_pL_Eout q hq2).2.2.1 hqx
              rcases h1.2 hqx with ⟨_, hqp0⟩ | ⟨haL, _⟩
              · have : p₀.2 = p_L.2 := by rw [← hqp0, hqpL]
                linarith [hp_lt]
              · omega
            · have hbLast : b = A.length + 1 := by omega
              rw [(hEdgeDom_eq b hb).2.2.2 hbLast, Set.disjoint_left]
              intro q hq1 hq2
              have h1 := (hSeg_A (a - 1) (by omega) q
                (by convert hq1 using 2; exact hGetEq A _ _ _ _ (by omega))).1
              rw [segment_eq_image] at hq2
              rcases hq2 with ⟨t, _, hqt⟩
              have hqx : q.1 = -2 * δ := by
                have := congrArg Prod.fst hqt
                simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hEout_x, hEin_x] at this
                linarith
              linarith
      intro i j hne h12 h21
      rcases lt_trichotomy i.val j.val with hlt | heq | hgt
      · refine hDisjOrd i.val j.val i.isLt j.isLt hlt ?_ ?_
        · intro hEq; apply h12; rw [hEq, Nat.mod_eq_of_lt j.isLt]
        · rintro ⟨hi0, hjLast⟩; apply h21
          rw [hi0, hjLast, show A.length + 1 + 1 = C_dom.length by omega, Nat.mod_self]
      · exact False.elim (hne heq)
      · refine (hDisjOrd j.val i.val j.isLt i.isLt hgt ?_ ?_).symm
        · intro hEq; apply h21; rw [hEq, Nat.mod_eq_of_lt i.isLt]
        · rintro ⟨hj0, hiLast⟩; apply h12
          rw [hj0, hiLast, show A.length + 1 + 1 = C_dom.length by omega, Nat.mod_self]

  
  
  
  have hLen_tgt : C_tgt.length = A.length + 2 := by
    simp [C_tgt, cmCoreTgt]

  let K_num : ℕ := A.length - 1
  have hK_ge2 : 2 ≤ K_num := by omega
  have hK_pos : (0 : ℝ) < (K_num : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK_ne : (K_num : ℝ) ≠ 0 := ne_of_gt hK_pos

  have hMin_x : M_in.1 = -δ := by
    dsimp [M_in]; linarith [hEin_x, hp₀_x]
  have hMout_x : M_out.1 = -δ := by
    dsimp [M_out]; linarith [hEout_x, hpL_x]
  have hMin_lt_Mout : M_in.2 < M_out.2 := by
    dsimp [M_in, M_out]; linarith [hE_lt, hp_lt]
  have hMin_mem_seg : M_in ∈ segment ℝ E_in p₀ := by
    rw [segment_eq_image]
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    dsimp [M_in]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  have hMout_mem_seg : M_out ∈ segment ℝ p_L E_out := by
    rw [segment_eq_image]
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    dsimp [M_out]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

  let gPt : ℕ → ℝ × ℝ := fun j =>
    (1 - (j : ℝ) / (K_num : ℝ)) • M_in + ((j : ℝ) / (K_num : ℝ)) • M_out

  have hg0 : gPt 0 = M_in := by simp [gPt]
  have hgK : gPt K_num = M_out := by simp [gPt, div_self hK_ne]
  have hg_x : ∀ j : ℕ, (gPt j).1 = -δ := by
    intro j
    dsimp [gPt]
    rw [hMin_x, hMout_x]
    ring
  have hg_mono : ∀ {j₁ j₂ : ℕ}, j₁ < j₂ → (gPt j₁).2 < (gPt j₂).2 := by
    intro j₁ j₂ hj
    have hj_r : (j₁ : ℝ) < (j₂ : ℝ) := Nat.cast_lt.mpr hj
    have hdiv_lt : (j₁ : ℝ) / (K_num : ℝ) < (j₂ : ℝ) / (K_num : ℝ) :=
      div_lt_div_of_pos_right hj_r hK_pos
    have hdiff : 0 < M_out.2 - M_in.2 := by linarith
    dsimp [gPt]
    nlinarith
  have hg_mem_seg : ∀ j : ℕ, j ≤ K_num → gPt j ∈ segment ℝ M_in M_out := by
    intro j hj
    rw [segment_eq_image]
    have hj_r : (j : ℝ) ≤ (K_num : ℝ) := Nat.cast_le.mpr hj
    refine ⟨(j : ℝ) / (K_num : ℝ),
      ⟨div_nonneg (Nat.cast_nonneg j) (le_of_lt hK_pos), (div_le_one hK_pos).mpr hj_r⟩, rfl⟩

  have hCtgt_0 : ∀ h : 0 < C_tgt.length, C_tgt[0]'h = E_in := fun _ => rfl

  have hCtgt_mid : ∀ (j : ℕ) (hj : j < A.length) (hm : j + 1 < C_tgt.length),
      C_tgt[j + 1]'hm = gPt j := by
    intro j hj hm
    have hgd0 : A.getD 0 (0, 0) = p₀ := List.getD_eq_getElem A (0, 0) h0
    have hgdL : A.getD (A.length - 1) (0, 0) = p_L := List.getD_eq_getElem A (0, 0) hL
    let fn : Fin A.length → ℝ × ℝ := fun r =>
      (1 - (r.val : ℝ) / (K_num : ℝ)) •
        ((1 / 2 : ℝ) • (E_in + A.getD 0 (0, 0))) +
      ((r.val : ℝ) / (K_num : ℝ)) •
        ((1 / 2 : ℝ) • (E_out + A.getD (A.length - 1) (0, 0)))
    change (List.ofFn fn ++ [E_out])[j]'(by simp; omega) = gPt j
    rw [List.getElem_append_left (by simp; exact hj), List.getElem_ofFn]
    dsimp [fn, gPt, M_in, M_out]
    rw [hgd0, hgdL]

  have hCtgt_last : ∀ h : A.length + 1 < C_tgt.length,
      C_tgt[A.length + 1]'h = E_out := by
    intro h
    let fn : Fin A.length → ℝ × ℝ := fun r =>
      (1 - (r.val : ℝ) / (K_num : ℝ)) •
        ((1 / 2 : ℝ) • (E_in + A.getD 0 (0, 0))) +
      ((r.val : ℝ) / (K_num : ℝ)) •
        ((1 / 2 : ℝ) • (E_out + A.getD (A.length - 1) (0, 0)))
    change (List.ofFn fn ++ [E_out])[A.length]'(by simp) = E_out
    have hlen_fn : (List.ofFn fn).length ≤ A.length := by simp
    rw [List.getElem_append_right hlen_fn]
    simp

  have hCtgt_1 : ∀ h : 1 < C_tgt.length, C_tgt[1]'h = M_in :=
    fun h => (hCtgt_mid 0 h0 h).trans hg0

  have hCtgt_A : ∀ h : A.length < C_tgt.length, C_tgt[A.length]'h = M_out := by
    intro h
    have hIdx : A.length = K_num + 1 := by omega
    have hm : K_num + 1 < C_tgt.length := by omega
    exact ((hGetEq C_tgt A.length (K_num + 1) h hm hIdx).trans
      (hCtgt_mid K_num hL hm)).trans hgK

  have hSubdiv_union :
      (⋃ j : Fin K_num, segment ℝ (gPt j.val) (gPt (j.val + 1))) = segment ℝ M_in M_out := by
    ext q
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨j, hq⟩
      exact (convex_segment M_in M_out).segment_subset
        (hg_mem_seg j.val (by omega)) (hg_mem_seg (j.val + 1) (by omega)) hq
    · intro hq
      rw [segment_eq_image] at hq
      rcases hq with ⟨t, ⟨ht0, ht1⟩, rfl⟩
      rcases eq_or_lt_of_le ht1 with rfl | ht_lt1
      · refine ⟨⟨K_num - 1, by omega⟩, ?_⟩
        dsimp only
        rw [show K_num - 1 + 1 = K_num by omega, hgK, sub_self, zero_smul, one_smul, zero_add]
        exact right_mem_segment ℝ _ _
      · let s : ℝ := (K_num : ℝ) * t
        have hs0 : 0 ≤ s := mul_nonneg (le_of_lt hK_pos) ht0
        have hsK : s < (K_num : ℝ) := by
          calc (K_num : ℝ) * t < (K_num : ℝ) * 1 := mul_lt_mul_of_pos_left ht_lt1 hK_pos
            _ = (K_num : ℝ) := mul_one _
        have hf_nonneg : 0 ≤ Int.floor s := Int.floor_nonneg.mpr hs0
        have hf_lt : Int.floor s < (K_num : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hsK)
        let j : ℕ := (Int.floor s).toNat
        have hj_int : (j : ℤ) = Int.floor s := Int.toNat_of_nonneg hf_nonneg
        have hj_lt : j < K_num := by omega
        have hj_real : (j : ℝ) = (Int.floor s : ℝ) := by exact_mod_cast hj_int
        let β : ℝ := s - (j : ℝ)
        have hβ0 : 0 ≤ β := by dsimp [β]; rw [hj_real]; linarith [Int.floor_le s]
        have hβ1 : β ≤ 1 := by dsimp [β]; rw [hj_real]; linarith [Int.lt_floor_add_one s]
        refine ⟨⟨j, hj_lt⟩, ?_⟩
        rw [segment_eq_image]
        refine ⟨β, ⟨hβ0, hβ1⟩, ?_⟩
        dsimp only [gPt, β, s]
        push_cast
        ext <;> simp <;> field_simp <;> ring

  have hChain_tgt : cmOpenChainSet C_tgt =
      segment ℝ E_in M_in ∪ segment ℝ M_in M_out ∪ segment ℝ M_out E_out := by
    rw [← hSubdiv_union]
    ext x
    unfold cmOpenChainSet
    simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro ⟨m, hx⟩
      by_cases hm0 : m.val = 0
      · left; left
        have h1 : C_tgt[m.val]'(Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _)) = E_in :=
          (hGetEq C_tgt m.val 0 _ (by omega) hm0).trans (hCtgt_0 (by omega))
        have h2 : C_tgt[m.val + 1]'(Nat.add_lt_of_lt_sub m.isLt) = M_in :=
          (hGetEq C_tgt (m.val + 1) 1 _ (by omega) (by omega)).trans (hCtgt_1 (by omega))
        rwa [h1, h2] at hx
      · by_cases hmL : m.val = A.length
        · right
          have h1 : C_tgt[m.val]'(Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _)) = M_out :=
            (hGetEq C_tgt m.val A.length _ (by omega) hmL).trans (hCtgt_A (by omega))
          have h2 : C_tgt[m.val + 1]'(Nat.add_lt_of_lt_sub m.isLt) = E_out :=
            (hGetEq C_tgt (m.val + 1) (A.length + 1) _ (by omega) (by omega)).trans
              (hCtgt_last (by omega))
          rwa [h1, h2] at hx
        · left; right
          let idx : Fin K_num := ⟨m.val - 1, by have := m.isLt; omega⟩
          refine ⟨idx, ?_⟩
          have h1 : C_tgt[m.val]'(Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _)) = gPt idx.val :=
            (hGetEq C_tgt m.val (idx.val + 1) _ (by dsimp [idx]; omega) (by dsimp [idx]; omega)).trans
              (hCtgt_mid idx.val (by dsimp [idx]; omega) (by dsimp [idx]; omega))
          have h2 : C_tgt[m.val + 1]'(Nat.add_lt_of_lt_sub m.isLt) = gPt (idx.val + 1) :=
            (hGetEq C_tgt (m.val + 1) ((idx.val + 1) + 1) _ (by dsimp [idx]; omega) (by dsimp [idx]; omega)).trans
              (hCtgt_mid (idx.val + 1) (by dsimp [idx]; omega) (by dsimp [idx]; omega))
          rwa [h1, h2] at hx
    · rintro ((hx | ⟨j, hx⟩) | hx)
      · refine ⟨⟨0, by omega⟩, ?_⟩
        dsimp only
        rwa [hCtgt_0 (by omega), hCtgt_1 (by omega)]
      · refine ⟨⟨j.val + 1, by have := j.isLt; omega⟩, ?_⟩
        dsimp only
        rwa [hCtgt_mid j.val (by omega) (by omega), hCtgt_mid (j.val + 1) (by omega) (by omega)]
      · refine ⟨⟨A.length, by omega⟩, ?_⟩
        dsimp only
        rwa [hCtgt_A (by omega), hCtgt_last (by omega)]

  have hSeg_Ein_Min : ∀ q ∈ segment ℝ E_in M_in,
      -2 * δ ≤ q.1 ∧ q.1 ≤ -δ ∧ (q.1 = -2 * δ → q = E_in) ∧ (q.1 = -δ → q = M_in) := by
    intro q hq
    rw [segment_eq_image] at hq
    rcases hq with ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hqx : ((1 - t) • E_in + t • M_in).1 = (1 - t) * (-2 * δ) + t * (-δ) := by
      simp [hEin_x, hMin_x]
    refine ⟨by rw [hqx]; nlinarith, by rw [hqx]; nlinarith, ?_, ?_⟩
    · intro hEq; have ht_z : t = 0 := by rw [hqx] at hEq; nlinarith
      subst ht_z; simp
    · intro hEq; have ht_o : t = 1 := by rw [hqx] at hEq; nlinarith
      subst ht_o; simp

  have hSeg_Mout_Eout : ∀ q ∈ segment ℝ M_out E_out,
      -2 * δ ≤ q.1 ∧ q.1 ≤ -δ ∧ (q.1 = -δ → q = M_out) ∧ (q.1 = -2 * δ → q = E_out) := by
    intro q hq
    rw [segment_eq_image] at hq
    rcases hq with ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hqx : ((1 - t) • M_out + t • E_out).1 = (1 - t) * (-δ) + t * (-2 * δ) := by
      simp [hMout_x, hEout_x]
    refine ⟨by rw [hqx]; nlinarith, by rw [hqx]; nlinarith, ?_, ?_⟩
    · intro hEq; have ht_z : t = 0 := by rw [hqx] at hEq; nlinarith
      subst ht_z; simp
    · intro hEq; have ht_o : t = 1 := by rw [hqx] at hEq; nlinarith
      subst ht_o; simp

  have hSeg_g : ∀ (j : ℕ) (q : ℝ × ℝ), q ∈ segment ℝ (gPt j) (gPt (j + 1)) →
      q.1 = -δ ∧ (gPt j).2 ≤ q.2 ∧ q.2 ≤ (gPt (j + 1)).2 := by
    intro j q hq
    rw [segment_eq_image] at hq
    rcases hq with ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hmono := hg_mono (Nat.lt_succ_self j)
    refine ⟨?_, ?_, ?_⟩
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hg_x]; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; nlinarith
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; nlinarith

  have hWall_tgt : ∀ p ∈ cmOpenChainSet C_tgt, p = E_in ∨ p = E_out ∨ -2 * δ < p.1 := by
    rw [hChain_tgt]
    rintro p ((hp | hp) | hp)
    · obtain ⟨hlo, _, hEqIn, _⟩ := hSeg_Ein_Min p hp
      rcases eq_or_lt_of_le hlo with hEq | hlt
      · exact Or.inl (hEqIn hEq.symm)
      · exact Or.inr (Or.inr hlt)
    · rw [segment_eq_image] at hp
      rcases hp with ⟨t, _, rfl⟩
      right; right
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hMin_x, hMout_x]
      linarith
    · obtain ⟨hlo, _, _, hEqOut⟩ := hSeg_Mout_Eout p hp
      rcases eq_or_lt_of_le hlo with hEq | hlt
      · exact Or.inr (Or.inl (hEqOut hEq.symm))
      · exact Or.inr (Or.inr hlt)

  have hEdgeTgt_eq : ∀ (m : ℕ) (hm : m < C_tgt.length),
      let seg := segment ℝ (C_tgt[m]'hm)
        (C_tgt[(m + 1) % C_tgt.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hm)))
      (m = 0 → seg = segment ℝ E_in M_in) ∧
      (0 < m → m < A.length → seg = segment ℝ (gPt (m - 1)) (gPt m)) ∧
      (m = A.length → seg = segment ℝ M_out E_out) ∧
      (m = A.length + 1 → seg = segment ℝ E_out E_in) := by
    intro m hm
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hm0
      have hmod : (m + 1) % C_tgt.length = 1 := by
        rw [hm0]; exact Nat.mod_eq_of_lt (by omega)
      rw [(hGetEq C_tgt m 0 hm (by omega) hm0).trans (hCtgt_0 (by omega)),
          (hGetEq C_tgt _ 1 _ (by omega) hmod).trans (hCtgt_1 (by omega))]
    · intro hm_pos hmA
      have hmod : (m + 1) % C_tgt.length = m + 1 := Nat.mod_eq_of_lt (by omega)
      have h1 : C_tgt[m]'hm = gPt (m - 1) :=
        (hGetEq C_tgt m ((m - 1) + 1) hm (by omega) (by omega)).trans
          (hCtgt_mid (m - 1) (by omega) (by omega))
      have h2 : C_tgt[(m + 1) % C_tgt.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hm)) = gPt m :=
        (hGetEq C_tgt _ (m + 1) _ (by omega) hmod).trans (hCtgt_mid m hmA (by omega))
      rw [h1, h2]
    · intro hmL
      have hmod : (m + 1) % C_tgt.length = A.length + 1 := by
        rw [hmL]; exact Nat.mod_eq_of_lt (by omega)
      rw [(hGetEq C_tgt m A.length hm (by omega) hmL).trans (hCtgt_A (by omega)),
          (hGetEq C_tgt _ (A.length + 1) _ (by omega) hmod).trans (hCtgt_last (by omega))]
    · intro hmLast
      have hmod : (m + 1) % C_tgt.length = 0 := by
        rw [hmLast, show A.length + 1 + 1 = C_tgt.length by omega, Nat.mod_self]
      rw [(hGetEq C_tgt m (A.length + 1) hm (by omega) hmLast).trans (hCtgt_last (by omega)),
          (hGetEq C_tgt _ 0 _ (by omega) hmod).trans (hCtgt_0 (by omega))]

  have hSimple_tgt : IsSimplePoly2D C_tgt := by
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro i
      by_cases hi0 : i.val = 0
      · have hmod : (i.val + 1) % C_tgt.length = 1 := by
          rw [hi0]; exact Nat.mod_eq_of_lt (by omega)
        rw [(hGetEq C_tgt i.val 0 i.isLt (by omega) hi0).trans (hCtgt_0 (by omega)),
            (hGetEq C_tgt _ 1 _ (by omega) hmod).trans (hCtgt_1 (by omega))]
        intro hEq; have := congrArg Prod.fst hEq; linarith [hEin_x, hMin_x]
      · by_cases hiA : i.val < A.length
        · have hmod : (i.val + 1) % C_tgt.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          have h1 : C_tgt[i.val]'i.isLt = gPt (i.val - 1) :=
            (hGetEq C_tgt i.val ((i.val - 1) + 1) i.isLt (by omega) (by omega)).trans
              (hCtgt_mid (i.val - 1) (by omega) (by omega))
          have h2 : C_tgt[(i.val + 1) % C_tgt.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
              gPt i.val :=
            (hGetEq C_tgt _ (i.val + 1) _ (by omega) hmod).trans (hCtgt_mid i.val hiA (by omega))
          rw [h1, h2]
          intro hEq; have := congrArg Prod.snd hEq
          linarith [hg_mono (show i.val - 1 < i.val by omega)]
        · by_cases hiL : i.val = A.length
          · have hmod : (i.val + 1) % C_tgt.length = A.length + 1 := by
              rw [hiL]; exact Nat.mod_eq_of_lt (by omega)
            rw [(hGetEq C_tgt i.val A.length i.isLt (by omega) hiL).trans (hCtgt_A (by omega)),
                (hGetEq C_tgt _ (A.length + 1) _ (by omega) hmod).trans (hCtgt_last (by omega))]
            intro hEq; have := congrArg Prod.fst hEq; linarith [hMout_x, hEout_x]
          · have hiLast : i.val = A.length + 1 := by have := i.isLt; omega
            have hmod : (i.val + 1) % C_tgt.length = 0 := by
              rw [hiLast, show A.length + 1 + 1 = C_tgt.length by omega, Nat.mod_self]
            rw [(hGetEq C_tgt i.val (A.length + 1) i.isLt (by omega) hiLast).trans
                  (hCtgt_last (by omega)),
                (hGetEq C_tgt _ 0 _ (by omega) hmod).trans (hCtgt_0 (by omega))]
            intro hEq; have := congrArg Prod.snd hEq; linarith [hE_lt]
    · intro i q ⟨hq1, hq2⟩
      have hNxt2 : segment ℝ
            (C_tgt[(i.val + 1) % C_tgt.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
            (C_tgt[(i.val + 2) % C_tgt.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
          segment ℝ
            (C_tgt[(i.val + 1) % C_tgt.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
            (C_tgt[((i.val + 1) % C_tgt.length + 1) % C_tgt.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) := by
        have hmod2 : (i.val + 2) % C_tgt.length = ((i.val + 1) % C_tgt.length + 1) % C_tgt.length := by
          rw [Nat.mod_add_mod, show i.val + 1 + 1 = i.val + 2 by omega]
        rw [hGetEq C_tgt _ _ _ _ hmod2]
      rw [hNxt2] at hq2
      by_cases hi0 : i.val = 0
      · have hmod1 : (i.val + 1) % C_tgt.length = 1 := by
          rw [hi0]; exact Nat.mod_eq_of_lt (by omega)
        rw [(hEdgeTgt_eq i.val i.isLt).1 hi0] at hq1
        have hF1 : segment ℝ
              (C_tgt[(i.val + 1) % C_tgt.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
              (C_tgt[((i.val + 1) % C_tgt.length + 1) % C_tgt.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
            segment ℝ (gPt 0) (gPt 1) := by
          have h := (hEdgeTgt_eq 1 (by omega)).2.1 (by omega) (by omega)
          rw [hGetEq C_tgt _ 1 _ (by omega) hmod1]
          have hmod2 : ((i.val + 1) % C_tgt.length + 1) % C_tgt.length = (1 + 1) % C_tgt.length := by
            rw [hmod1]
          rw [hGetEq C_tgt _ _ _ _ hmod2]
          exact h
        rw [hF1] at hq2
        rw [Set.mem_singleton_iff, (hSeg_Ein_Min q hq1).2.2.2 (hSeg_g 0 q hq2).1,
            (hGetEq C_tgt _ 1 _ (by omega) hmod1).trans (hCtgt_1 (by omega))]
      · by_cases hi_mid : i.val + 1 < A.length
        · have hmod1 : (i.val + 1) % C_tgt.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          rw [(hEdgeTgt_eq i.val i.isLt).2.1 (by omega) (by omega)] at hq1
          have hF2 : segment ℝ
                (C_tgt[(i.val + 1) % C_tgt.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
                (C_tgt[((i.val + 1) % C_tgt.length + 1) % C_tgt.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
              segment ℝ (gPt i.val) (gPt (i.val + 1)) := by
            have h := (hEdgeTgt_eq (i.val + 1) (by omega)).2.1 (by omega) hi_mid
            rw [hGetEq C_tgt _ (i.val + 1) _ (by omega) hmod1]
            have hmod2 : ((i.val + 1) % C_tgt.length + 1) % C_tgt.length =
                (i.val + 1 + 1) % C_tgt.length := by rw [hmod1]
            rw [hGetEq C_tgt _ _ _ _ hmod2]
            simpa using h
          rw [hF2] at hq2
          have h1 := hSeg_g (i.val - 1) q (by rw [show i.val - 1 + 1 = i.val by omega]; exact hq1)
          have h2 := hSeg_g i.val q hq2
          have hq_eq : q = gPt i.val := by
            ext
            · rw [h2.1, hg_x]
            · exact le_antisymm (by simpa [show i.val - 1 + 1 = i.val by omega] using h1.2.2) h2.2.1
          rw [Set.mem_singleton_iff, hq_eq,
              (hGetEq C_tgt _ (i.val + 1) _ (by omega) hmod1).trans
                (hCtgt_mid i.val (by omega) (by omega))]
        · by_cases hiLm1 : i.val = A.length - 1
          · have hmod1 : (i.val + 1) % C_tgt.length = A.length := by
              rw [hiLm1, show A.length - 1 + 1 = A.length by omega]
              exact Nat.mod_eq_of_lt (by omega)
            rw [(hEdgeTgt_eq i.val i.isLt).2.1 (by omega) (by omega)] at hq1
            have hFL : segment ℝ
                  (C_tgt[(i.val + 1) % C_tgt.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
                  (C_tgt[((i.val + 1) % C_tgt.length + 1) % C_tgt.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
                segment ℝ M_out E_out := by
              have h := (hEdgeTgt_eq A.length (by omega)).2.2.1 rfl
              rw [hGetEq C_tgt _ A.length _ (by omega) hmod1]
              have hmod2 : ((i.val + 1) % C_tgt.length + 1) % C_tgt.length =
                  (A.length + 1) % C_tgt.length := by rw [hmod1]
              rw [hGetEq C_tgt _ _ _ _ hmod2]
              exact h
            rw [hFL] at hq2
            have h1 := hSeg_g (i.val - 1) q (by rw [show i.val - 1 + 1 = i.val by omega]; exact hq1)
            rw [Set.mem_singleton_iff, (hSeg_Mout_Eout q hq2).2.2.1 h1.1,
                (hGetEq C_tgt _ A.length _ (by omega) hmod1).trans (hCtgt_A (by omega))]
          · by_cases hiL : i.val = A.length
            · have hmod1 : (i.val + 1) % C_tgt.length = A.length + 1 := by
                rw [hiL]; exact Nat.mod_eq_of_lt (by omega)
              rw [(hEdgeTgt_eq i.val i.isLt).2.2.1 hiL] at hq1
              have hFLast : segment ℝ
                    (C_tgt[(i.val + 1) % C_tgt.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
                    (C_tgt[((i.val + 1) % C_tgt.length + 1) % C_tgt.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
                  segment ℝ E_out E_in := by
                have h := (hEdgeTgt_eq (A.length + 1) (by omega)).2.2.2 rfl
                rw [hGetEq C_tgt _ (A.length + 1) _ (by omega) hmod1]
                have hmod2 : ((i.val + 1) % C_tgt.length + 1) % C_tgt.length =
                    (A.length + 1 + 1) % C_tgt.length := by rw [hmod1]
                rw [hGetEq C_tgt _ _ _ _ hmod2]
                exact h
              rw [hFLast, segment_eq_image] at hq2
              rcases hq2 with ⟨t, _, hqt⟩
              have hqx : q.1 = -2 * δ := by
                have := congrArg Prod.fst hqt
                simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hEout_x, hEin_x] at this
                linarith
              rw [Set.mem_singleton_iff, (hSeg_Mout_Eout q hq1).2.2.2 hqx,
                  (hGetEq C_tgt _ (A.length + 1) _ (by omega) hmod1).trans (hCtgt_last (by omega))]
            · have hiLast : i.val = A.length + 1 := by have := i.isLt; omega
              have hmod1 : (i.val + 1) % C_tgt.length = 0 := by
                rw [hiLast, show A.length + 1 + 1 = C_tgt.length by omega, Nat.mod_self]
              rw [(hEdgeTgt_eq i.val i.isLt).2.2.2 hiLast, segment_eq_image] at hq1
              rcases hq1 with ⟨t, _, hqt⟩
              have hqx : q.1 = -2 * δ := by
                have := congrArg Prod.fst hqt
                simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hEout_x, hEin_x] at this
                linarith
              have hF0 : segment ℝ
                    (C_tgt[(i.val + 1) % C_tgt.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
                    (C_tgt[((i.val + 1) % C_tgt.length + 1) % C_tgt.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
                  segment ℝ E_in M_in := by
                have h := (hEdgeTgt_eq 0 (by omega)).1 rfl
                rw [hGetEq C_tgt _ 0 _ (by omega) hmod1]
                have hmod2 : ((i.val + 1) % C_tgt.length + 1) % C_tgt.length =
                    (0 + 1) % C_tgt.length := by rw [hmod1]
                rw [hGetEq C_tgt _ _ _ _ hmod2]
                exact h
              rw [hF0] at hq2
              rw [Set.mem_singleton_iff, (hSeg_Ein_Min q hq2).2.2.1 hqx,
                  (hGetEq C_tgt _ 0 _ (by omega) hmod1).trans (hCtgt_0 (by omega))]
    · have hDisjOrd : ∀ (a b : ℕ) (ha : a < C_tgt.length) (hb : b < C_tgt.length),
          a < b → a + 1 ≠ b → ¬(a = 0 ∧ b = A.length + 1) →
          Disjoint
            (segment ℝ (C_tgt[a]'ha)
              (C_tgt[(a + 1) % C_tgt.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt ha))))
            (segment ℝ (C_tgt[b]'hb)
              (C_tgt[(b + 1) % C_tgt.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hb)))) := by
        intro a b ha hb hab hne1 hnotWrap
        by_cases ha0 : a = 0
        · rw [(hEdgeTgt_eq a ha).1 ha0]
          by_cases hbA : b < A.length
          · rw [(hEdgeTgt_eq b hb).2.1 (by omega) hbA, Set.disjoint_left]
            intro q hq1 hq2
            have h2 := hSeg_g (b - 1) q (by rw [show b - 1 + 1 = b by omega]; exact hq2)
            have hqMin : q = M_in := (hSeg_Ein_Min q hq1).2.2.2 h2.1
            rw [← hg0] at hqMin
            have hlt_y : (gPt 0).2 < (gPt (b - 1)).2 := hg_mono (by omega)
            have hle_y : (gPt (b - 1)).2 ≤ q.2 := h2.2.1
            rw [hqMin] at hle_y
            linarith
          · have hbL : b = A.length := by omega
            rw [(hEdgeTgt_eq b hb).2.2.1 hbL]
            exact hDisj_seg.mono
              ((convex_segment E_in p₀).segment_subset (left_mem_segment ℝ _ _) hMin_mem_seg)
              ((convex_segment p_L E_out).segment_subset hMout_mem_seg (right_mem_segment ℝ _ _))
        · have haA : a < A.length := by omega
          rw [(hEdgeTgt_eq a ha).2.1 (by omega) haA]
          by_cases hbA : b < A.length
          · rw [(hEdgeTgt_eq b hb).2.1 (by omega) hbA, Set.disjoint_left]
            intro q hq1 hq2
            have h1 := hSeg_g (a - 1) q (by rw [show a - 1 + 1 = a by omega]; exact hq1)
            have h2 := hSeg_g (b - 1) q (by rw [show b - 1 + 1 = b by omega]; exact hq2)
            have hlt_y : (gPt a).2 < (gPt (b - 1)).2 := hg_mono (by omega)
            have h1_hi : q.2 ≤ (gPt a).2 := by simpa [show a - 1 + 1 = a by omega] using h1.2.2
            linarith [h2.2.1]
          · by_cases hbL : b = A.length
            · rw [(hEdgeTgt_eq b hb).2.2.1 hbL, Set.disjoint_left]
              intro q hq1 hq2
              have h1 := hSeg_g (a - 1) q (by rw [show a - 1 + 1 = a by omega]; exact hq1)
              have hqMout : q = M_out := (hSeg_Mout_Eout q hq2).2.2.1 h1.1
              rw [← hgK] at hqMout
              have hlt_y : (gPt a).2 < (gPt K_num).2 := hg_mono (by omega)
              have h1_hi : q.2 ≤ (gPt a).2 := by simpa [show a - 1 + 1 = a by omega] using h1.2.2
              rw [hqMout] at h1_hi
              linarith
            · have hbLast : b = A.length + 1 := by omega
              rw [(hEdgeTgt_eq b hb).2.2.2 hbLast, Set.disjoint_left]
              intro q hq1 hq2
              have h1 := (hSeg_g (a - 1) q (by rw [show a - 1 + 1 = a by omega]; exact hq1)).1
              rw [segment_eq_image] at hq2
              rcases hq2 with ⟨t, _, hqt⟩
              have hqx : q.1 = -2 * δ := by
                have := congrArg Prod.fst hqt
                simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hEout_x, hEin_x] at this
                linarith
              linarith
      intro i j hne h12 h21
      rcases lt_trichotomy i.val j.val with hlt | heq | hgt
      · refine hDisjOrd i.val j.val i.isLt j.isLt hlt ?_ ?_
        · intro hEq; apply h12; rw [hEq, Nat.mod_eq_of_lt j.isLt]
        · rintro ⟨hi0, hjLast⟩; apply h21
          rw [hi0, hjLast, show A.length + 1 + 1 = C_tgt.length by omega, Nat.mod_self]
      · exact False.elim (hne heq)
      · refine (hDisjOrd j.val i.val j.isLt i.isLt hgt ?_ ?_).symm
        · intro hEq; apply h21; rw [hEq, Nat.mod_eq_of_lt i.isLt]
        · rintro ⟨hj0, hiLast⟩; apply h12
          rw [hj0, hiLast, show A.length + 1 + 1 = C_tgt.length by omega, Nat.mod_self]

  have hTriDiskEq : ∀ (Q : List (ℝ × ℝ)) (ε : ℤ)
      (tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
      PolyTriangulationData Q ε tris →
      jordanDisk2D Q = ⋃ t ∈ tris, triHull2D t := by
    intro Q ε tris hTri
    ext x
    constructor
    · rintro (hxEdge | ⟨hxNEdge, hxRay⟩)
      · exact hTri.2.2.2.1 hxEdge
      · rcases (hTri.2.2.2.2.1 x hxNEdge).2 with h0_ray | hε_ray
        · exact False.elim (hxRay h0_ray)
        · exact (hTri.2.2.2.2.1 x hxNEdge).1.mpr hε_ray
    · intro hxD
      by_cases hxEdge : x ∈ polyEdgeSet2D Q
      · exact Or.inl hxEdge
      · right
        refine ⟨hxEdge, ?_⟩
        rw [(hTri.2.2.2.2.1 x hxEdge).1.mp hxD]
        rcases hTri.1 with rfl | rfl <;> norm_num

  have hEin_trap : E_in ∈ T_trap := subset_convexHull ℝ _ (by simp)
  have hp0_trap : p₀ ∈ T_trap := subset_convexHull ℝ _ (by simp)
  have hpL_trap : p_L ∈ T_trap := subset_convexHull ℝ _ (by simp)
  have hEout_trap : E_out ∈ T_trap := subset_convexHull ℝ _ (by simp)
  have hMin_trap : M_in ∈ T_trap :=
    (convex_convexHull ℝ _).segment_subset hEin_trap hp0_trap hMin_mem_seg
  have hMout_trap : M_out ∈ T_trap :=
    (convex_convexHull ℝ _).segment_subset hpL_trap hEout_trap hMout_mem_seg

  have hVert_tgt : ∀ v ∈ C_tgt, v ∈ T_trap ∧ -2 * δ ≤ v.1 ∧ v.1 ≤ -δ := by
    intro v hv
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hv
    by_cases hm0 : m = 0
    · rw [(hGetEq C_tgt m 0 hm (by omega) hm0).trans (hCtgt_0 (by omega))]
      exact ⟨hEin_trap, by linarith [hEin_x], by linarith [hEin_x]⟩
    · by_cases hmA : m < A.length
      · have hEq : C_tgt[m]'hm = gPt (m - 1) :=
          (hGetEq C_tgt m ((m - 1) + 1) hm (by omega) (by omega)).trans
            (hCtgt_mid (m - 1) (by omega) (by omega))
        rw [hEq]
        refine ⟨(convex_convexHull ℝ _).segment_subset hMin_trap hMout_trap
          (hg_mem_seg (m - 1) (by omega)), ?_, ?_⟩
        · rw [hg_x]; linarith
        · rw [hg_x]
      · by_cases hmL : m = A.length
        · rw [(hGetEq C_tgt m A.length hm (by omega) hmL).trans (hCtgt_A (by omega))]
          exact ⟨hMout_trap, by linarith [hMout_x], by linarith [hMout_x]⟩
        · have hmLast : m = A.length + 1 := by omega
          rw [(hGetEq C_tgt m (A.length + 1) hm (by omega) hmLast).trans (hCtgt_last (by omega))]
          exact ⟨hEout_trap, by linarith [hEout_x], by linarith [hEout_x]⟩

  have hSlab_conv : Convex ℝ {z : ℝ × ℝ | -2 * δ ≤ z.1 ∧ z.1 ≤ -δ} := by
    intro x hx y hy a b ha hb hab
    exact ⟨by dsimp at hx hy ⊢; nlinarith, by dsimp at hx hy ⊢; nlinarith⟩

  have hDisk_tgt_trap_slab : ∀ z ∈ jordanDisk2D C_tgt,
      z ∈ T_trap ∧ -2 * δ ≤ z.1 ∧ z.1 ≤ -δ := by
    obtain ⟨ε_t, tris_t, hTri_t, _⟩ := hMeisters C_tgt hSimple_tgt
    rw [hTriDiskEq C_tgt ε_t tris_t hTri_t]
    intro z hz
    obtain ⟨t, ht, hzt⟩ := Set.mem_iUnion₂.mp hz
    obtain ⟨ht1, ht2, ht3, _⟩ := hTri_t.2.1 t ht
    have hSub : ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)) ⊆
        T_trap ∩ {w : ℝ × ℝ | -2 * δ ≤ w.1 ∧ w.1 ≤ -δ} := by
      rintro w (rfl | rfl | rfl)
      · exact ⟨(hVert_tgt t.1 ht1).1, (hVert_tgt t.1 ht1).2⟩
      · exact ⟨(hVert_tgt t.2.1 ht2).1, (hVert_tgt t.2.1 ht2).2⟩
      · exact ⟨(hVert_tgt t.2.2 ht3).1, (hVert_tgt t.2.2 ht3).2⟩
    have hz_mem := convexHull_min hSub ((convex_convexHull ℝ _).inter hSlab_conv) hzt
    exact ⟨hz_mem.1, hz_mem.2.1, hz_mem.2.2⟩

  have hDisk_tgt_sub : jordanDisk2D C_tgt ⊆ K_base :=
    fun z hz => Or.inr (hDisk_tgt_trap_slab z hz).1

  let S4 : Set (ℝ × ℝ) :=
    {z | ∃ c₁ c₂ c₃ c₄ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ 0 ≤ c₃ ∧ 0 ≤ c₄ ∧
      c₁ + c₂ + c₃ + c₄ = 1 ∧ z = c₁ • E_in + c₂ • p₀ + c₃ • p_L + c₄ • E_out}

  have hTrap_sub_S4 : T_trap ⊆ S4 := by
    refine convexHull_min ?_ ?_
    · rintro w (rfl | rfl | rfl | rfl)
      · exact ⟨1, 0, 0, 0, zero_le_one, le_rfl, le_rfl, le_rfl, by norm_num, by simp⟩
      · exact ⟨0, 1, 0, 0, le_rfl, zero_le_one, le_rfl, le_rfl, by norm_num, by simp⟩
      · exact ⟨0, 0, 1, 0, le_rfl, le_rfl, zero_le_one, le_rfl, by norm_num, by simp⟩
      · exact ⟨0, 0, 0, 1, le_rfl, le_rfl, le_rfl, zero_le_one, by norm_num, by simp⟩
    · rintro x ⟨a₁, a₂, a₃, a₄, ha₁, ha₂, ha₃, ha₄, hsum_a, rfl⟩
             y ⟨b₁, b₂, b₃, b₄, hb₁, hb₂, hb₃, hb₄, hsum_b, rfl⟩ u v hu hv huv
      refine ⟨u * a₁ + v * b₁, u * a₂ + v * b₂, u * a₃ + v * b₃, u * a₄ + v * b₄,
        by positivity, by positivity, by positivity, by positivity, ?_, ?_⟩
      · nlinarith
      · ext <;> simp <;> ring

  have hHalfPlane_conv : ∀ u base : ℝ × ℝ, Convex ℝ {z : ℝ × ℝ | 0 ≤ det2D u (z - base)} := by
    intro u base x hx y hy a b ha hb hab
    change 0 ≤ det2D u (x - base) at hx
    change 0 ≤ det2D u (y - base) at hy
    change 0 ≤ det2D u ((a • x + b • y) - base)
    have hId : det2D u ((a • x + b • y) - base) =
        a * det2D u (x - base) + b * det2D u (y - base) := by
      have hsub : (a • x + b • y) - base = a • (x - base) + b • (y - base) := by
        calc (a • x + b • y) - base
            = (a • x + b • y) - (a + b) • base := by rw [hab, one_smul]
          _ = a • (x - base) + b • (y - base) := by
              ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
                Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
      rw [hsub]
      unfold det2D
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [hId]
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

  have hTrap_det1 : ∀ z ∈ T_trap, 0 ≤ det2D (p₀ - E_in) (z - E_in) := by
    refine convexHull_min ?_ (hHalfPlane_conv _ _)
    rintro w (rfl | rfl | rfl | rfl)
    · change 0 ≤ det2D _ _; unfold det2D; simp
    · change 0 ≤ det2D _ _; unfold det2D; simp; ring_nf; norm_num
    · change 0 ≤ det2D _ _; unfold det2D
      simp only [Prod.fst_sub, Prod.snd_sub, hp₀_x, hpL_x, hEin_x]
      nlinarith
    · change 0 ≤ det2D _ _; unfold det2D
      simp only [Prod.fst_sub, Prod.snd_sub, hp₀_x, hEin_x, hEout_x]
      nlinarith

  have hTrap_det2 : ∀ z ∈ T_trap, 0 ≤ det2D (E_out - p_L) (z - p_L) := by
    refine convexHull_min ?_ (hHalfPlane_conv _ _)
    rintro w (rfl | rfl | rfl | rfl)
    · change 0 ≤ det2D _ _; unfold det2D
      simp only [Prod.fst_sub, Prod.snd_sub, hpL_x, hEin_x, hEout_x]
      nlinarith
    · change 0 ≤ det2D _ _; unfold det2D
      simp only [Prod.fst_sub, Prod.snd_sub, hp₀_x, hpL_x, hEout_x]
      nlinarith
    · change 0 ≤ det2D _ _; unfold det2D; simp
    · change 0 ≤ det2D _ _; unfold det2D; simp; ring_nf; norm_num

  have hDisk_tgt_props : ∀ z ∈ jordanDisk2D C_tgt,
      -2 * δ ≤ z.1 ∧ z.1 ≤ -δ ∧
      0 ≤ det2D (p₀ - E_in) (z - E_in) ∧
      0 ≤ det2D (E_out - p_L) (z - p_L) ∧
      (-2 * δ = z.1 → z ∈ segment ℝ E_in E_out) := by
    intro z hz
    obtain ⟨hz_trap, hz_lo, hz_hi⟩ := hDisk_tgt_trap_slab z hz
    refine ⟨hz_lo, hz_hi, hTrap_det1 z hz_trap, hTrap_det2 z hz_trap, ?_⟩
    intro hz_wall
    obtain ⟨c₁, c₂, c₃, c₄, hc₁, hc₂, hc₃, hc₄, hcsum, rfl⟩ := hTrap_sub_S4 hz_trap
    have hzx : (c₁ • E_in + c₂ • p₀ + c₃ • p_L + c₄ • E_out).1 = (c₁ + c₄) * (-2 * δ) := by
      simp [hEin_x, hp₀_x, hpL_x, hEout_x]; ring
    have hc14 : c₁ + c₄ = 1 := by rw [hzx] at hz_wall; nlinarith
    have hc2_0 : c₂ = 0 := by linarith
    have hc3_0 : c₃ = 0 := by linarith
    have hc1_eq : c₁ = 1 - c₄ := by linarith
    rw [segment_eq_image]
    refine ⟨c₄, ⟨hc₄, by linarith⟩, ?_⟩
    rw [hc2_0, hc3_0, hc1_eq]
    simp

  
  
  
  have hTriListCompact : ∀ tris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      IsCompact (⋃ t ∈ tris, triHull2D t) := by
    intro tris
    have hFin : ({t | t ∈ tris} : Set ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))).Finite := by
      refine (Set.finite_range (fun i : Fin tris.length => tris[i.val]'i.isLt)).subset ?_
      intro t ht
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht
      exact ⟨⟨i, hi⟩, rfl⟩
    refine hFin.isCompact_biUnion (fun t _ => ?_)
    have hFin3 : ({t.1, t.2.1, t.2.2} : Set (ℝ × ℝ)).Finite :=
      ((Set.finite_singleton t.2.2).insert t.2.1).insert t.1
    exact Set.Finite.isCompact_convexHull ℝ hFin3

  obtain ⟨ε_C, tris_C, hTri_C, _⟩ := hMeisters C_dom hSimple_dom
  have hComp_Cdom : IsCompact (jordanDisk2D C_dom) := by
    rw [hTriDiskEq C_dom ε_C tris_C hTri_C]
    exact hTriListCompact tris_C
  have hClosed_Cdom : IsClosed (jordanDisk2D C_dom) := hComp_Cdom.isClosed

  obtain ⟨ε_A, tris_A, hTri_A, _⟩ := hMeisters A hSimpleA
  have hDiskA_eq : jordanDisk2D A = ⋃ t ∈ tris_A, triHull2D t :=
    hTriDiskEq A ε_A tris_A hTri_A

  have hDiskA_nonneg : ∀ q ∈ jordanDisk2D A, 0 ≤ q.1 := by
    rw [hDiskA_eq]
    intro q hq
    obtain ⟨t, ht, hqt⟩ := Set.mem_iUnion₂.mp hq
    obtain ⟨ht1, ht2, ht3, _⟩ := hTri_A.2.1 t ht
    have hConv0 : Convex ℝ {w : ℝ × ℝ | 0 ≤ w.1} := by
      intro x hx y hy a b ha hb _; dsimp at hx hy ⊢; nlinarith
    refine convexHull_min ?_ hConv0 hqt
    rintro w (rfl | rfl | rfl)
    · exact (hVertA t.1 ht1).1
    · exact (hVertA t.2.1 ht2).1
    · exact (hVertA t.2.2 ht3).1

  have hwRayA_01 : ∀ x : ℝ × ℝ, wRay A x = 0 ∨ wRay A x = 1 := by
    obtain ⟨δ₀, hδ₀_pos, hJump⟩ := hWind.2.2.2.1 A hSimpleA ⟨A.length - 1, hL⟩
    dsimp only at hJump
    have hmod0 : (A.length - 1 + 1) % A.length = 0 := by
      rw [show A.length - 1 + 1 = A.length by omega, Nat.mod_self]
    let δ' : ℝ := δ₀ / 2
    obtain ⟨hNEdge_p, hNEdge_m, hDiff⟩ := hJump δ' (by dsimp [δ']; linarith) (by dsimp [δ']; linarith)
    rw [hGetEq A _ 0 _ h0 hmod0] at hNEdge_p hNEdge_m hDiff
    let q_minus : ℝ × ℝ :=
      ((1 / 2 : ℝ) • p_L + (1 / 2 : ℝ) • p₀) - δ' • (-(p₀.2 - p_L.2), p₀.1 - p_L.1)
    have hqm_neg : q_minus.1 < 0 := by
      dsimp [q_minus]
      rw [hp₀_x, hpL_x]
      have : 0 < δ' := by dsimp [δ']; linarith
      nlinarith [hp_lt]
    have hqm_zero : wRay A q_minus = 0 := by
      by_contra hne0
      have hmem : q_minus ∈ jordanDisk2D A := Or.inr ⟨hNEdge_m, hne0⟩
      linarith [hDiskA_nonneg q_minus hmem]
    change wRay A (((1 / 2 : ℝ) • p_L + (1 / 2 : ℝ) • p₀) + δ' • (-(p₀.2 - p_L.2), p₀.1 - p_L.1)) -
      wRay A q_minus = 1 at hDiff
    have hqp_one :
        wRay A (((1 / 2 : ℝ) • p_L + (1 / 2 : ℝ) • p₀) + δ' • (-(p₀.2 - p_L.2), p₀.1 - p_L.1)) = 1 := by
      linarith
    dsimp only [p₀, p_L] at hqp_one
    have hεA_eq1 : ε_A = 1 := by
      rcases (hTri_A.2.2.2.2.1 _ hNEdge_p).2 with h0_r | hε_r
      · omega
      · omega
    exact hTri_A.2.2.2.2.2 hεA_eq1

  have hwRay_sum3 : ∀ x : ℝ × ℝ,
      wRay C_dom x = wRay [E_in, p₀, p_L] x + wRay [E_in, p_L, E_out] x + wRay A x := by
    intro x
    have hTri3 : ∀ u v w : ℝ × ℝ,
        wRay [u, v, w] x = edgeCrossInt u v x + edgeCrossInt v w x + edgeCrossInt w u x := by
      intro u v w
      unfold wRay
      rw [← Fin.sum_univ_def]
      simpa using Fin.sum_univ_three (fun i : Fin 3 =>
        edgeCrossInt ([u, v, w][i.val]'i.isLt)
          ([u, v, w][(i.val + 1) % 3]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) x)
    let eA : Fin (K_num + 1) ≃ Fin A.length := finCongr (by omega)
    have hwA : wRay A x =
        (∑ j : Fin K_num, edgeCrossInt
          (A[j.val]'(by have := j.isLt; omega))
          (A[j.val + 1]'(by have := j.isLt; omega)) x) +
        edgeCrossInt p_L p₀ x := by
      unfold wRay
      rw [← Fin.sum_univ_def, ← eA.sum_comp, Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl (fun j _ => ?_)
        have hj_mod : ((eA j.castSucc).val + 1) % A.length = j.val + 1 := by
          dsimp [eA]; exact Nat.mod_eq_of_lt (by have := j.isLt; omega)
        rw [hGetEq A (eA j.castSucc).val j.val _ _ rfl,
            hGetEq A _ (j.val + 1) _ _ hj_mod]
      · have hlast_mod : ((eA (Fin.last K_num)).val + 1) % A.length = 0 := by
          dsimp [eA]; rw [show K_num + 1 = A.length by omega, Nat.mod_self]
        have h1 : A[(eA (Fin.last K_num)).val]'(eA _).isLt = p_L :=
          hGetEq A _ (A.length - 1) _ hL rfl
        have h2 : A[((eA (Fin.last K_num)).val + 1) % A.length]'(Nat.mod_lt _ h0) = p₀ :=
          hGetEq A _ 0 (Nat.mod_lt _ h0) h0 hlast_mod
        rw [h1, h2]
    let eC : Fin (((K_num + 1) + 1) + 1) ≃ Fin C_dom.length := finCongr (by omega)
    have hCdom_pos : 0 < C_dom.length := by omega
    have hwC : wRay C_dom x =
        edgeCrossInt E_in p₀ x +
        (∑ j : Fin K_num, edgeCrossInt
          (A[j.val]'(by have := j.isLt; omega))
          (A[j.val + 1]'(by have := j.isLt; omega)) x) +
        edgeCrossInt p_L E_out x +
        edgeCrossInt E_out E_in x := by
      unfold wRay
      rw [← Fin.sum_univ_def, ← eC.sum_comp,
          Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
      congr 1
      · congr 1
        · congr 1
          · let z0 : Fin (((K_num + 1) + 1) + 1) := (0 : Fin (K_num + 1)).castSucc.castSucc
            have h1 : C_dom[(eC z0).val]'(eC z0).isLt = E_in :=
              (hGetEq C_dom _ 0 (eC z0).isLt (by omega) rfl).trans (hCdom_0 (by omega))
            have hm0 : ((eC z0).val + 1) % C_dom.length = 1 := by
              dsimp [eC, z0]; exact Nat.mod_eq_of_lt (by omega)
            have h2 : C_dom[((eC z0).val + 1) % C_dom.length]'(Nat.mod_lt _ hCdom_pos) = p₀ :=
              (hGetEq C_dom _ 1 (Nat.mod_lt _ hCdom_pos) (by omega) hm0).trans (hCdom_1 (by omega))
            exact congrArg₂ (fun a b => edgeCrossInt a b x) h1 h2
          · refine Finset.sum_congr rfl (fun j _ => ?_)
            have h1 : C_dom[(eC j.succ.castSucc.castSucc).val]'(eC _).isLt =
                A[j.val]'(by have := j.isLt; omega) :=
              (hGetEq C_dom _ (j.val + 1) (eC _).isLt (by omega) rfl).trans
                (hCdom_mid j.val (by have := j.isLt; omega) (by omega))
            have hm_succ : ((eC j.succ.castSucc.castSucc).val + 1) % C_dom.length = j.val + 2 := by
              dsimp [eC]; exact Nat.mod_eq_of_lt (by have := j.isLt; omega)
            have h2 : C_dom[((eC j.succ.castSucc.castSucc).val + 1) % C_dom.length]'(Nat.mod_lt _ hCdom_pos) =
                A[j.val + 1]'(by have := j.isLt; omega) :=
              (hGetEq C_dom _ ((j.val + 1) + 1) (Nat.mod_lt _ hCdom_pos) (by omega) hm_succ).trans
                (hCdom_mid (j.val + 1) (by have := j.isLt; omega) (by omega))
            rw [h1, h2]
        · have h1 : C_dom[(eC (Fin.last (K_num + 1)).castSucc).val]'(eC _).isLt = p_L :=
            (hGetEq C_dom _ A.length (eC _).isLt (by omega) (by dsimp [eC]; omega)).trans (hCdom_A (by omega))
          have hmL : ((eC (Fin.last (K_num + 1)).castSucc).val + 1) % C_dom.length =
              A.length + 1 := by
            dsimp [eC]
            rw [show K_num + 1 + 1 = A.length + 1 by omega]
            exact Nat.mod_eq_of_lt (by omega)
          have h2 : C_dom[((eC (Fin.last (K_num + 1)).castSucc).val + 1) % C_dom.length]'(Nat.mod_lt _ hCdom_pos) =
              E_out :=
            (hGetEq C_dom _ (A.length + 1) (Nat.mod_lt _ hCdom_pos) (by omega) hmL).trans (hCdom_last (by omega))
          rw [h1, h2]
      · have h1 : C_dom[(eC (Fin.last ((K_num + 1) + 1))).val]'(eC _).isLt = E_out :=
          (hGetEq C_dom _ (A.length + 1) (eC _).isLt (by omega) (by dsimp [eC]; omega)).trans
            (hCdom_last (by omega))
        have hmLast : ((eC (Fin.last ((K_num + 1) + 1))).val + 1) % C_dom.length = 0 := by
          dsimp [eC]
          rw [show K_num + 1 + 1 + 1 = C_dom.length by omega, Nat.mod_self]
        have h2 : C_dom[((eC (Fin.last ((K_num + 1) + 1))).val + 1) % C_dom.length]'(Nat.mod_lt _ hCdom_pos) =
            E_in :=
          (hGetEq C_dom _ 0 (Nat.mod_lt _ hCdom_pos) (by omega) hmLast).trans (hCdom_0 (by omega))
        rw [h1, h2]
    rw [hwC, hwA, hTri3 E_in p₀ p_L, hTri3 E_in p_L E_out]
    have hAnti1 := hWind.1 E_in p_L x
    have hAnti2 := hWind.1 p₀ p_L x
    omega

  let T₁ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := (E_in, p₀, p_L)
  let T₂ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := (E_in, p_L, E_out)

  have hDet_T1 : 0 < det2D (T₁.2.1 - T₁.1) (T₁.2.2 - T₁.1) := by
    dsimp [T₁]; unfold det2D
    simp only [Prod.fst_sub, Prod.snd_sub, hp₀_x, hpL_x, hEin_x]
    nlinarith [hp_lt]

  have hDet_T2 : 0 < det2D (T₂.2.1 - T₂.1) (T₂.2.2 - T₂.1) := by
    dsimp [T₂]; unfold det2D
    simp only [Prod.fst_sub, Prod.snd_sub, hpL_x, hEin_x, hEout_x]
    nlinarith [hE_lt]

  obtain ⟨hOut_T1, hInt_T1, h01_T1⟩ :=
    hWind.2.2.2.2.1 E_in p₀ p_L 1 (Or.inl rfl) (by simpa using hDet_T1)
  obtain ⟨hOut_T2, hInt_T2, h01_T2⟩ :=
    hWind.2.2.2.2.1 E_in p_L E_out 1 (Or.inl rfl) (by simpa using hDet_T2)

  have hMemTriHull : ∀ (u v w : ℝ × ℝ) (α β γ : ℝ),
      0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
      α • u + β • v + γ • w ∈ triHull2D (u, v, w) := by
    intro u v w α β γ hα hβ hγ hsum
    have hu : u ∈ triHull2D (u, v, w) := subset_convexHull ℝ _ (by simp)
    have hv : v ∈ triHull2D (u, v, w) := subset_convexHull ℝ _ (by simp)
    have hw : w ∈ triHull2D (u, v, w) := subset_convexHull ℝ _ (by simp)
    by_cases hβγ : β + γ = 0
    · have hβ0 : β = 0 := by linarith
      have hγ0 : γ = 0 := by linarith
      have hα1 : α = 1 := by linarith
      rw [hα1, hβ0, hγ0]; simpa using hu
    · have hβγ_pos : 0 < β + γ := lt_of_le_of_ne (by linarith) (Ne.symm hβγ)
      let q : ℝ × ℝ := (β / (β + γ)) • v + (γ / (β + γ)) • w
      have hq_mem : q ∈ triHull2D (u, v, w) :=
        (convex_convexHull ℝ _) hv hw (div_nonneg hβ (le_of_lt hβγ_pos))
          (div_nonneg hγ (le_of_lt hβγ_pos)) (by field_simp)
      have hcomb_mem : α • u + (β + γ) • q ∈ triHull2D (u, v, w) :=
        (convex_convexHull ℝ _) hu hq_mem hα (le_of_lt hβγ_pos) (by linarith)
      have hEq : α • u + (β + γ) • q = α • u + β • v + γ • w := by
        have hbg_ne : β + γ ≠ 0 := ne_of_gt hβγ_pos
        dsimp [q]
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
          field_simp [hbg_ne] <;> ring
      rwa [← hEq]

  have hTriHullBary : ∀ (u v w x : ℝ × ℝ), x ∈ triHull2D (u, v, w) →
      ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧ x = α • u + β • v + γ • w := by
    intro u v w x hx
    let S3 : Set (ℝ × ℝ) :=
      {z | ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧ z = α • u + β • v + γ • w}
    refine convexHull_min (t := S3) ?_ ?_ hx
    · rintro z (rfl | rfl | rfl)
      · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by norm_num, by simp⟩
      · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by norm_num, by simp⟩
      · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by norm_num, by simp⟩
    · rintro p ⟨a₁, b₁, c₁, ha₁, hb₁, hc₁, hs₁, rfl⟩
             q ⟨a₂, b₂, c₂, ha₂, hb₂, hc₂, hs₂, rfl⟩ r s hr hs hrs
      refine ⟨r * a₁ + s * a₂, r * b₁ + s * b₂, r * c₁ + s * c₂,
        by positivity, by positivity, by positivity, by nlinarith, ?_⟩
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

  have hRadon : T_trap = triHull2D T₁ ∪ triHull2D T₂ := by
    ext z
    constructor
    · intro hz
      obtain ⟨c₁, c₂, c₃, c₄, hc₁, hc₂, hc₃, hc₄, hcsum, rfl⟩ := hTrap_sub_S4 hz
      let a : ℝ := p_L.2 - p₀.2
      let b : ℝ := E_out.2 - E_in.2
      have ha : 0 < a := by dsimp [a]; linarith [hp_lt]
      have hb : 0 < b := by dsimp [b]; linarith [hE_lt]
      by_cases hcmp : a * c₂ ≤ b * c₄
      · right
        have hw3 : 0 ≤ c₄ - (a / b) * c₂ := by
          rw [div_mul_eq_mul_div, sub_nonneg, div_le_iff₀ hb]
          linarith
        have hEq : c₁ • E_in + c₂ • p₀ + c₃ • p_L + c₄ • E_out =
            (c₁ + (a / b) * c₂) • E_in + (c₃ + c₂) • p_L + (c₄ - (a / b) * c₂) • E_out := by
          have hb_ne : b ≠ 0 := ne_of_gt hb
          ext
          · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hEin_x, hp₀_x, hpL_x, hEout_x]
            ring
          · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
            field_simp [hb_ne]
            dsimp [a, b]
            ring
        rw [hEq]
        exact hMemTriHull E_in p_L E_out _ _ _
          (by positivity) (by linarith) hw3 (by linarith)
      · left
        have hcmp' : b * c₄ ≤ a * c₂ := le_of_not_ge hcmp
        have hw2 : 0 ≤ c₂ - (b / a) * c₄ := by
          rw [div_mul_eq_mul_div, sub_nonneg, div_le_iff₀ ha]
          linarith
        have hEq : c₁ • E_in + c₂ • p₀ + c₃ • p_L + c₄ • E_out =
            (c₁ + c₄) • E_in + (c₂ - (b / a) * c₄) • p₀ + (c₃ + (b / a) * c₄) • p_L := by
          have ha_ne : a ≠ 0 := ne_of_gt ha
          ext
          · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hEin_x, hp₀_x, hpL_x, hEout_x]
            ring
          · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
            field_simp [ha_ne]
            dsimp [a, b]
            ring
        rw [hEq]
        exact hMemTriHull E_in p₀ p_L _ _ _
          (by linarith) hw2 (by positivity) (by linarith)
    · rintro (hz1 | hz2)
      · exact convexHull_mono (by rintro w (hw | hw | hw) <;> simp [T₁] at hw <;> simp [hw]) hz1
      · exact convexHull_mono (by rintro w (hw | hw | hw) <;> simp [T₂] at hw <;> simp [hw]) hz2

  have hTriHull_sub_closureInt : ∀ T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
      triHull2D T ⊆ closure (triInt2D T) := by
    intro T hDet
    have hD_ne : det2D (T.2.1 - T.1) (T.2.2 - T.1) ≠ 0 := ne_of_gt hDet
    have hBaryEval : ∀ (α β γ : ℝ), α + β + γ = 1 →
        let x := α • T.1 + β • T.2.1 + γ • T.2.2
        pcr_bary0 T x = α ∧ pcr_bary1 T x = β ∧ pcr_bary2 T x = γ := by
      intro α β γ hsum
      have hα_eq : α = 1 - β - γ := by linarith
      have hb1 : pcr_bary1 T (α • T.1 + β • T.2.1 + γ • T.2.2) = β := by
        unfold pcr_bary1
        rw [div_eq_iff hD_ne, hα_eq]
        unfold det2D
        simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      have hb2 : pcr_bary2 T (α • T.1 + β • T.2.1 + γ • T.2.2) = γ := by
        unfold pcr_bary2
        rw [div_eq_iff hD_ne, hα_eq]
        unfold det2D
        simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      refine ⟨?_, hb1, hb2⟩
      unfold pcr_bary0
      rw [hb1, hb2, hα_eq]
    have hPosMemInt : ∀ (α β γ : ℝ), 0 < α → 0 < β → 0 < γ → α + β + γ = 1 →
        α • T.1 + β • T.2.1 + γ • T.2.2 ∈ triInt2D T := by
      intro α β γ hα hβ hγ hsum
      let x := α • T.1 + β • T.2.1 + γ • T.2.2
      obtain ⟨hx0, hx1, hx2⟩ := hBaryEval α β γ hsum
      refine ⟨hMemTriHull T.1 T.2.1 T.2.2 α β γ (le_of_lt hα) (le_of_lt hβ) (le_of_lt hγ) hsum, ?_⟩
      rintro ((he12 | he23) | he31)
      · rw [segment_eq_image] at he12
        rcases he12 with ⟨s, _, hs_eq⟩
        have hx_eq : x = (1 - s) • T.1 + s • T.2.1 + (0 : ℝ) • T.2.2 := by simpa using hs_eq.symm
        have h0_val : pcr_bary2 T x = 0 := by rw [hx_eq]; exact (hBaryEval (1 - s) s 0 (by ring)).2.2
        linarith
      · rw [segment_eq_image] at he23
        rcases he23 with ⟨s, _, hs_eq⟩
        have hx_eq : x = (0 : ℝ) • T.1 + (1 - s) • T.2.1 + s • T.2.2 := by simpa using hs_eq.symm
        have h0_val : pcr_bary0 T x = 0 := by rw [hx_eq]; exact (hBaryEval 0 (1 - s) s (by ring)).1
        linarith
      · rw [segment_eq_image] at he31
        rcases he31 with ⟨s, _, hs_eq⟩
        dsimp only at hs_eq
        have hx_eq : x = s • T.1 + (0 : ℝ) • T.2.1 + (1 - s) • T.2.2 := by
          change α • T.1 + β • T.2.1 + γ • T.2.2 = s • T.1 + (0 : ℝ) • T.2.1 + (1 - s) • T.2.2
          rw [← hs_eq]
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
        have h0_val : pcr_bary1 T x = 0 := by rw [hx_eq]; exact (hBaryEval s 0 (1 - s) (by ring)).2.1
        linarith
    intro q hq
    obtain ⟨α₀, β₀, γ₀, hα₀, hβ₀, hγ₀, hsum₀, rfl⟩ := hTriHullBary T.1 T.2.1 T.2.2 q hq
    let q₀ := α₀ • T.1 + β₀ • T.2.1 + γ₀ • T.2.2
    let c := (1 / 3 : ℝ) • T.1 + (1 / 3 : ℝ) • T.2.1 + (1 / 3 : ℝ) • T.2.2
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hden_pos : 0 < 2 * (‖c - q₀‖ + 1) := by positivity
    let t : ℝ := min (1 / 2) (ε / (2 * (‖c - q₀‖ + 1)))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε hden_pos)
    have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have h1t_pos : 0 < 1 - t := by linarith
    let z := ((1 - t) * α₀ + t / 3) • T.1 +
             ((1 - t) * β₀ + t / 3) • T.2.1 +
             ((1 - t) * γ₀ + t / 3) • T.2.2
    refine ⟨z, hPosMemInt _ _ _ (by positivity) (by positivity) (by positivity) (by nlinarith), ?_⟩
    have hz_diff : q₀ - z = (-t) • (c - q₀) := by
      dsimp [q₀, c, z]; ext <;> simp <;> ring
    rw [dist_eq_norm, hz_diff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos]
    have ht_le : t ≤ ε / (2 * (‖c - q₀‖ + 1)) := min_le_right _ _
    have hmul_le : t * ‖c - q₀‖ ≤ (ε / (2 * (‖c - q₀‖ + 1))) * ‖c - q₀‖ :=
      mul_le_mul_of_nonneg_right ht_le (norm_nonneg _)
    have hfrac_lt : (ε / (2 * (‖c - q₀‖ + 1))) * ‖c - q₀‖ < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hden_pos]
      have : 0 ≤ ‖c - q₀‖ := norm_nonneg _
      nlinarith
    exact lt_of_le_of_lt hmul_le hfrac_lt

  have hwRay_mem_disk : ∀ (Q : List (ℝ × ℝ)) (x : ℝ × ℝ), wRay Q x ≠ 0 → x ∈ jordanDisk2D Q := by
    intro Q x hx
    by_cases hE : x ∈ polyEdgeSet2D Q
    · exact Or.inl hE
    · exact Or.inr ⟨hE, hx⟩

  have hDisk_dom : jordanDisk2D C_dom = K_base := by
    ext x
    constructor
    · rintro (hxEdge | ⟨_, hxRay⟩)
      · obtain ⟨m, hxm⟩ := Set.mem_iUnion.mp hxEdge
        by_cases hm0 : m.val = 0
        · rw [(hEdgeDom_eq m.val m.isLt).1 hm0] at hxm
          exact Or.inr ((convex_convexHull ℝ _).segment_subset hEin_trap hp0_trap hxm)
        · by_cases hmA : m.val < A.length
          · rw [(hEdgeDom_eq m.val m.isLt).2.1 hmA (by omega)] at hxm
            left; left
            unfold polyEdgeSet2D
            refine Set.mem_iUnion.mpr ⟨⟨m.val - 1, by omega⟩, ?_⟩
            dsimp only
            have hmodA : (m.val - 1 + 1) % A.length = m.val := by
              rw [show m.val - 1 + 1 = m.val by omega, Nat.mod_eq_of_lt hmA]
            rwa [hGetEq A _ m.val _ hmA hmodA]
          · by_cases hmL : m.val = A.length
            · rw [(hEdgeDom_eq m.val m.isLt).2.2.1 hmL] at hxm
              exact Or.inr ((convex_convexHull ℝ _).segment_subset hpL_trap hEout_trap hxm)
            · have hmLast : m.val = A.length + 1 := by have := m.isLt; omega
              rw [(hEdgeDom_eq m.val m.isLt).2.2.2 hmLast] at hxm
              exact Or.inr ((convex_convexHull ℝ _).segment_subset hEout_trap hEin_trap hxm)
      · rw [hwRay_sum3 x] at hxRay
        by_cases h1 : wRay [E_in, p₀, p_L] x ≠ 0
        · have hxT1 : x ∈ triHull2D T₁ := by by_contra hn; exact h1 (hOut_T1 x hn)
          exact Or.inr (by rw [hRadon]; exact Or.inl hxT1)
        · rw [ne_eq, not_not] at h1
          by_cases h2 : wRay [E_in, p_L, E_out] x ≠ 0
          · have hxT2 : x ∈ triHull2D T₂ := by by_contra hn; exact h2 (hOut_T2 x hn)
            exact Or.inr (by rw [hRadon]; exact Or.inr hxT2)
          · rw [ne_eq, not_not] at h2
            have h3 : wRay A x ≠ 0 := by omega
            exact Or.inl (hwRay_mem_disk A x h3)
    · have hwT1_nonneg : ∀ z : ℝ × ℝ, 0 ≤ wRay [E_in, p₀, p_L] z := by
        intro z; rcases h01_T1 rfl z with h | h <;> omega
      have hwT2_nonneg : ∀ z : ℝ × ℝ, 0 ≤ wRay [E_in, p_L, E_out] z := by
        intro z; rcases h01_T2 rfl z with h | h <;> omega
      have hwA_nonneg : ∀ z : ℝ × ℝ, 0 ≤ wRay A z := by
        intro z; rcases hwRayA_01 z with h | h <;> omega
      have hT1_sub : triHull2D T₁ ⊆ jordanDisk2D C_dom := by
        refine (hTriHull_sub_closureInt T₁ hDet_T1).trans (hClosed_Cdom.closure_subset_iff.mpr ?_)
        intro z hz
        apply hwRay_mem_disk C_dom z
        rw [hwRay_sum3 z, hInt_T1 z hz]
        have := hwT2_nonneg z; have := hwA_nonneg z
        omega
      have hT2_sub : triHull2D T₂ ⊆ jordanDisk2D C_dom := by
        refine (hTriHull_sub_closureInt T₂ hDet_T2).trans (hClosed_Cdom.closure_subset_iff.mpr ?_)
        intro z hz
        apply hwRay_mem_disk C_dom z
        rw [hwRay_sum3 z, hInt_T2 z hz]
        have := hwT1_nonneg z; have := hwA_nonneg z
        omega
      have hTrap_sub_Cdom : T_trap ⊆ jordanDisk2D C_dom := by
        rw [hRadon]
        rintro z (hz1 | hz2)
        · exact hT1_sub hz1
        · exact hT2_sub hz2
      rintro (hxA | hxTrap)
      · rcases hxA with hxEdgeA | ⟨_, hxRayA⟩
        · obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hxEdgeA
          by_cases hiL : i.val = A.length - 1
          · have hmod0 : (i.val + 1) % A.length = 0 := by
              rw [hiL, show A.length - 1 + 1 = A.length by omega, Nat.mod_self]
            rw [hGetEq A i.val (A.length - 1) i.isLt hL hiL,
                hGetEq A _ 0 _ h0 hmod0] at hxi
            exact hTrap_sub_Cdom ((convex_convexHull ℝ _).segment_subset hpL_trap hp0_trap hxi)
          · left
            unfold polyEdgeSet2D
            refine Set.mem_iUnion.mpr ⟨⟨i.val + 1, by have := i.isLt; omega⟩, ?_⟩
            dsimp only
            rw [(hEdgeDom_eq (i.val + 1) (by have := i.isLt; omega)).2.1
              (by have := i.isLt; omega) (by omega)]
            have hmodA : (i.val + 1) % A.length = i.val + 1 :=
              Nat.mod_eq_of_lt (by have := i.isLt; omega)
            rw [hGetEq A _ (i.val + 1) _ (by have := i.isLt; omega) hmodA] at hxi
            simpa using hxi
        · have hxA1 : wRay A x = 1 := by
            rcases hwRayA_01 x with h0_r | h1_r
            · exact False.elim (hxRayA h0_r)
            · exact h1_r
          apply hwRay_mem_disk C_dom x
          rw [hwRay_sum3 x, hxA1]
          have := hwT1_nonneg x; have := hwT2_nonneg x
          omega
      · exact hTrap_sub_Cdom hxTrap

  have hComp_Kbase : IsCompact K_base := by rwa [← hDisk_dom]

  
  
  
  have hKbase_hi : ∀ q ∈ K_base, q.1 ≤ 1 - 4 * δ := by
    have hConvHi : Convex ℝ {w : ℝ × ℝ | w.1 ≤ 1 - 4 * δ} := by
      intro x hx y hy a b ha hb hab
      change x.1 ≤ 1 - 4 * δ at hx
      change y.1 ≤ 1 - 4 * δ at hy
      change a * x.1 + b * y.1 ≤ 1 - 4 * δ
      calc a * x.1 + b * y.1
          ≤ a * (1 - 4 * δ) + b * (1 - 4 * δ) :=
            add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
        _ = (a + b) * (1 - 4 * δ) := by ring
        _ = 1 - 4 * δ := by rw [hab, one_mul]
    rintro q (hqA | hqTrap)
    · rw [hDiskA_eq] at hqA
      obtain ⟨t, ht, hqt⟩ := Set.mem_iUnion₂.mp hqA
      obtain ⟨ht1, ht2, ht3, _⟩ := hTri_A.2.1 t ht
      refine convexHull_min ?_ hConvHi hqt
      rintro w (rfl | rfl | rfl)
      · exact (hVertA t.1 ht1).2
      · exact (hVertA t.2.1 ht2).2
      · exact (hVertA t.2.2 ht3).2
    · refine convexHull_min ?_ hConvHi hqTrap
      intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with hw | hw | hw | hw
      · change w.1 ≤ 1 - 4 * δ; rw [hw]; linarith [hEin_x, hδ_pos, hδ_lt]
      · change w.1 ≤ 1 - 4 * δ; rw [hw]; linarith [hp₀_x, hδ_lt]
      · change w.1 ≤ 1 - 4 * δ; rw [hw]; linarith [hpL_x, hδ_lt]
      · change w.1 ≤ 1 - 4 * δ; rw [hw]; linarith [hEout_x, hδ_pos, hδ_lt]

  have hOpenChain_sub_Kbase : cmOpenChainSet C_dom ⊆ K_base := by
    rw [← hDisk_dom]
    intro p hp
    left
    obtain ⟨m, hpm⟩ := Set.mem_iUnion.mp hp
    unfold polyEdgeSet2D
    refine Set.mem_iUnion.mpr ⟨⟨m.val, Nat.lt_of_lt_of_le m.isLt (Nat.sub_le _ _)⟩, ?_⟩
    dsimp only
    have hmod : (m.val + 1) % C_dom.length = m.val + 1 :=
      Nat.mod_eq_of_lt (Nat.add_lt_of_lt_sub m.isLt)
    rwa [hGetEq C_dom _ (m.val + 1) _ (Nat.add_lt_of_lt_sub m.isLt) hmod]

  have hNonempty_Kbase : K_base.Nonempty := ⟨E_in, Or.inr hEin_trap⟩

  obtain ⟨q_max, _, hMax_norm⟩ :=
    hComp_Kbase.exists_isMaxOn hNonempty_Kbase continuous_norm.continuousOn
  let M_b : ℝ := ‖q_max‖
  have hMb_nonneg : 0 ≤ M_b := norm_nonneg q_max
  have hNorm_Kbase : ∀ q ∈ K_base, ‖q‖ ≤ M_b := isMaxOn_iff.mp hMax_norm

  let B_bad : Set (ℝ × ℝ) := Metric.closedBall (0 : ℝ × ℝ) (M_b + 2) \ W_open
  have hComp_Bbad : IsCompact B_bad :=
    (isCompact_closedBall (0 : ℝ × ℝ) (M_b + 2)).diff hOpenW

  have hExists_rW : ∃ r_W : ℝ, 0 < r_W ∧ r_W ≤ 1 ∧
      ∀ p : ℝ × ℝ, ∀ q ∈ K_base, ‖p - q‖ ≤ r_W → p ∈ W_open := by
    by_cases hBad_ne : B_bad.Nonempty
    · have hCont_sub : Continuous (fun qz : (ℝ × ℝ) × (ℝ × ℝ) => ‖qz.1 - qz.2‖) :=
        (continuous_fst.sub continuous_snd).norm
      obtain ⟨⟨q₀, z₀⟩, ⟨hq₀, hz₀⟩, hMin_W⟩ :=
        (hComp_Kbase.prod hComp_Bbad).exists_isMinOn (hNonempty_Kbase.prod hBad_ne)
          hCont_sub.continuousOn
      have hMin_W' : ∀ qz ∈ K_base ×ˢ B_bad, ‖q₀ - z₀‖ ≤ ‖qz.1 - qz.2‖ :=
        isMinOn_iff.mp hMin_W
      have hqz_ne : q₀ ≠ z₀ := fun hEq => hz₀.2 (hEq ▸ hSubW hq₀)
      have hdW_pos : 0 < ‖q₀ - z₀‖ := norm_sub_pos_iff.mpr hqz_ne
      refine ⟨min (‖q₀ - z₀‖ / 2) 1, lt_min (by linarith) zero_lt_one, min_le_right _ _, ?_⟩
      intro p q hq hpq
      by_contra hp_notW
      have hpq1 : ‖p - q‖ ≤ 1 := le_trans hpq (min_le_right _ _)
      have hp_ball : p ∈ Metric.closedBall (0 : ℝ × ℝ) (M_b + 2) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have htri : ‖p‖ ≤ ‖p - q‖ + ‖q‖ := by
          simpa using norm_add_le (p - q) q
        linarith [hNorm_Kbase q hq]
      have hp_bad : p ∈ B_bad := ⟨hp_ball, hp_notW⟩
      have hle : ‖q₀ - z₀‖ ≤ ‖q - p‖ := hMin_W' (q, p) ⟨hq, hp_bad⟩
      rw [norm_sub_rev q p] at hle
      linarith [le_trans hpq (min_le_left _ _)]
    · rw [Set.not_nonempty_iff_eq_empty] at hBad_ne
      refine ⟨1, zero_lt_one, le_rfl, ?_⟩
      intro p q hq hpq
      by_contra hp_notW
      have hp_ball : p ∈ Metric.closedBall (0 : ℝ × ℝ) (M_b + 2) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have htri : ‖p‖ ≤ ‖p - q‖ + ‖q‖ := by
          simpa using norm_add_le (p - q) q
        linarith [hNorm_Kbase q hq]
      have hp_bad : p ∈ B_bad := ⟨hp_ball, hp_notW⟩
      rw [hBad_ne] at hp_bad
      exact hp_bad

  obtain ⟨r_W, hrW_pos, hrW_le1, hrW_spec⟩ := hExists_rW

  let N_box : ℤ := Int.ceil (2 * M_b + 3)
  have hNbox_real : 2 * M_b + 3 ≤ (N_box : ℝ) := Int.le_ceil (2 * M_b + 3)
  have hNbox_ge3 : (3 : ℤ) ≤ N_box := by
    have : ((3 : ℤ) : ℝ) ≤ (N_box : ℝ) := by push_cast; linarith
    exact Int.cast_le.mp this

  let shiftPt : ℤ × ℤ → ℝ × ℝ → ℝ × ℝ :=
    fun kn p => (p.1 + (kn.1 : ℝ), p.2 + (kn.2 : ℝ))
  let F_Z : Finset (ℤ × ℤ) :=
    (Finset.Icc (-N_box) N_box ×ˢ Finset.Icc (-N_box) N_box).erase (0, 0)
  let S_shift : Set (ℝ × ℝ) := ⋃ kn ∈ F_Z, shiftPt kn '' K_base

  have hComp_Sshift : IsCompact S_shift := by
    refine F_Z.finite_toSet.isCompact_biUnion (fun kn _ => ?_)
    exact hComp_Kbase.image
      ((continuous_fst.add continuous_const).prodMk (continuous_snd.add continuous_const))

  have h10_mem_FZ : ((1 : ℤ), (0 : ℤ)) ∈ F_Z := by
    simp only [F_Z, Finset.mem_erase, ne_eq, Prod.mk.injEq, one_ne_zero, false_and,
      not_false_eq_true, Finset.mem_product, Finset.mem_Icc, true_and]
    omega

  have hNonempty_Sshift : S_shift.Nonempty :=
    ⟨shiftPt (1, 0) E_in, Set.mem_biUnion h10_mem_FZ ⟨E_in, Or.inr hEin_trap, rfl⟩⟩

  have hCont_sub2 : Continuous (fun qz : (ℝ × ℝ) × (ℝ × ℝ) => ‖qz.1 - qz.2‖) :=
    (continuous_fst.sub continuous_snd).norm
  obtain ⟨⟨q_Z, z_Z⟩, ⟨hq_Z, hz_Z⟩, hMin_Z⟩ :=
    (hComp_Kbase.prod hComp_Sshift).exists_isMinOn (hNonempty_Kbase.prod hNonempty_Sshift)
      hCont_sub2.continuousOn
  have hMin_Z' : ∀ qz ∈ K_base ×ˢ S_shift, ‖q_Z - z_Z‖ ≤ ‖qz.1 - qz.2‖ :=
    isMinOn_iff.mp hMin_Z

  let d_Z : ℝ := ‖q_Z - z_Z‖
  have hdZ_pos : 0 < d_Z := by
    dsimp [d_Z]
    rw [norm_sub_pos_iff]
    intro hEq
    rw [← hEq] at hz_Z
    obtain ⟨kn, hkn_FZ, hz_kn⟩ := Set.mem_iUnion₂.mp hz_Z
    have hkn_ne : kn.1 ≠ 0 ∨ kn.2 ≠ 0 := by
      have hne : kn ≠ (0, 0) := (Finset.mem_erase.mp hkn_FZ).1
      by_contra hboth
      rw [not_or, not_not, not_not] at hboth
      exact hne (Prod.ext hboth.1 hboth.2)
    exact Set.disjoint_left.mp (hDisj_Z2 kn.1 kn.2 hkn_ne) hq_Z hz_kn

  let r_clear : ℝ := min (δ / 2) (min r_W (min 1 (d_Z / 3)))
  have hr_pos : 0 < r_clear :=
    lt_min (by linarith) (lt_min hrW_pos (lt_min zero_lt_one (by linarith)))
  have hr_le_half : r_clear ≤ δ / 2 := min_le_left _ _
  have hr_le_rW : r_clear ≤ r_W := le_trans (min_le_right _ _) (min_le_left _ _)
  have hr_le_1 : r_clear ≤ 1 :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hr_le_dZ3 : r_clear ≤ d_Z / 3 :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))

  refine ⟨hLen_dom, hLen_tgt, hSimple_dom, hSimple_tgt, hDisk_dom, hDisk_tgt_sub,
    hDisk_tgt_props, hChain_dom, hChain_tgt, hWall_dom, hWall_tgt,
    r_clear, hr_pos, hr_le_half, ?_⟩

  intro K _hCompK hK_pts
  have hK_near : ∀ p ∈ K, -2 * δ ≤ p.1 ∧ ∃ q ∈ K_base, ‖p - q‖ ≤ r_clear := by
    intro p hp
    obtain ⟨hlo, hcase⟩ := hK_pts p hp
    refine ⟨hlo, ?_⟩
    rcases hcase with hp_base | ⟨q, hq_ch, hpq⟩
    · exact ⟨p, hp_base, by simp [le_of_lt hr_pos]⟩
    · exact ⟨q, hOpenChain_sub_Kbase hq_ch, hpq⟩

  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨_, q, hq, hpq⟩ := hK_near p hp
    exact hrW_spec p q hq (le_trans hpq hr_le_rW)
  · intro p hp
    obtain ⟨hlo, q, hq, hpq⟩ := hK_near p hp
    refine ⟨hlo, ?_⟩
    have hdiff_x : |p.1 - q.1| ≤ ‖p - q‖ := by
      rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, Real.norm_eq_abs]
      exact le_max_left _ _
    have hpx_sub : p.1 - q.1 ≤ r_clear := le_trans (le_abs_self _) (le_trans hdiff_x hpq)
    have hqx_hi : q.1 ≤ 1 - 4 * δ := hKbase_hi q hq
    linarith
  · intro k n hkn
    rw [Set.disjoint_left]
    rintro p₁ hp₁ ⟨p₂, hp₂, hp_eq⟩
    dsimp only at hp_eq
    obtain ⟨_, q₁, hq₁, hpq₁⟩ := hK_near p₁ hp₁
    obtain ⟨_, q₂, hq₂, hpq₂⟩ := hK_near p₂ hp₂
    by_cases hBox : |k| ≤ N_box ∧ |n| ≤ N_box
    · have hk_Icc : k ∈ Finset.Icc (-N_box) N_box :=
        Finset.mem_Icc.mpr ⟨(abs_le.mp hBox.1).1, (abs_le.mp hBox.1).2⟩
      have hn_Icc : n ∈ Finset.Icc (-N_box) N_box :=
        Finset.mem_Icc.mpr ⟨(abs_le.mp hBox.2).1, (abs_le.mp hBox.2).2⟩
      have hkn_ne_pair : (k, n) ≠ (0, 0) := by
        intro hEq; rcases hkn with hk0 | hn0
        · exact hk0 (congrArg Prod.fst hEq)
        · exact hn0 (congrArg Prod.snd hEq)
      have hkn_FZ : (k, n) ∈ F_Z :=
        Finset.mem_erase.mpr ⟨hkn_ne_pair, Finset.mem_product.mpr ⟨hk_Icc, hn_Icc⟩⟩
      have hz_mem : shiftPt (k, n) q₂ ∈ S_shift :=
        Set.mem_biUnion hkn_FZ ⟨q₂, hq₂, rfl⟩
      have hle_dZ : d_Z ≤ ‖q₁ - shiftPt (k, n) q₂‖ :=
        hMin_Z' (q₁, shiftPt (k, n) q₂) ⟨hq₁, hz_mem⟩
      have hdiff_eq : q₁ - shiftPt (k, n) q₂ = (q₁ - p₁) + (p₂ - q₂) := by
        rw [← hp_eq]
        dsimp [shiftPt]
        ext <;> simp <;> ring
      have htri : ‖q₁ - shiftPt (k, n) q₂‖ ≤ ‖p₁ - q₁‖ + ‖p₂ - q₂‖ := by
        rw [hdiff_eq, norm_sub_rev p₁ q₁]
        exact norm_add_le _ _
      linarith
    · have hBig : (N_box : ℝ) < ‖((k : ℝ), (n : ℝ))‖ := by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
        rcases not_and_or.mp hBox with hk_gt | hn_gt
        · have hk_lt : N_box < |k| := lt_of_not_ge hk_gt
          have hk_r : (N_box : ℝ) < ((|k| : ℤ) : ℝ) := Int.cast_lt.mpr hk_lt
          rw [Int.cast_abs] at hk_r
          exact lt_of_lt_of_le hk_r (le_max_left _ _)
        · have hn_lt : N_box < |n| := lt_of_not_ge hn_gt
          have hn_r : (N_box : ℝ) < ((|n| : ℤ) : ℝ) := Int.cast_lt.mpr hn_lt
          rw [Int.cast_abs] at hn_r
          exact lt_of_lt_of_le hn_r (le_max_right _ _)
      have hkn_eq_diff : ((k : ℝ), (n : ℝ)) = (p₁ - q₁) + (q₁ - q₂) + (q₂ - p₂) := by
        rw [← hp_eq]
        ext <;> simp <;> ring
      have htri1 : ‖((k : ℝ), (n : ℝ))‖ ≤ ‖(p₁ - q₁) + (q₁ - q₂)‖ + ‖q₂ - p₂‖ := by
        rw [hkn_eq_diff]; exact norm_add_le _ _
      have htri2 : ‖(p₁ - q₁) + (q₁ - q₂)‖ ≤ ‖p₁ - q₁‖ + ‖q₁ - q₂‖ := norm_add_le _ _
      have htri3 : ‖q₁ - q₂‖ ≤ ‖q₁‖ + ‖q₂‖ := norm_sub_le q₁ q₂
      rw [norm_sub_rev q₂ p₂] at htri1
      linarith [hNorm_Kbase q₁ hq₁, hNorm_Kbase q₂ hq₂]

