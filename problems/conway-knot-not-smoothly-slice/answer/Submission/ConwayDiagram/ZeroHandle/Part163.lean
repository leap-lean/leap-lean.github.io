import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part056
import Submission.ConwayDiagram.ZeroHandle.Part162

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem mhe_frustum_and_shell12_graft_bijection : ∀ (r₂ r'_3 r_mid : ℝ) (N_keep : ℕ)
      (V_mid : Finset (Fin N_keep))
      (pos_V : Fin N_keep → R3)
      (topTris : Fin 4 → List (Fin N_keep × Fin N_keep × Fin N_keep)),
      0 < r₂ →
      r₂ < r'_3 →
      r'_3 < r_mid →
      r_mid < 1 →
      Set.InjOn pos_V (V_mid : Set (Fin N_keep)) →
      (∀ v ∈ V_mid, pos_V v ∈ wtBdryHomTet r_mid) →
      Set.InjOn (fun w : Fin N_keep → ℝ => ∑ u : Fin N_keep, w u • pos_V u)
        (⋃ i : Fin 4, ⋃ τ ∈ topTris i, zhSimplexCarrier N_keep {τ.1, τ.2.1, τ.2.2}) →
      (∀ i : Fin 4,
        (∀ τ ∈ topTris i,
          ({τ.1, τ.2.1, τ.2.2} : Finset (Fin N_keep)).card = 3 ∧
          ({τ.1, τ.2.1, τ.2.2} : Finset (Fin N_keep)) ⊆ V_mid) ∧
        (⋃ τ ∈ topTris i, convexHull ℝ {pos_V τ.1, pos_V τ.2.1, pos_V τ.2.2}) =
          {u : R3 | u ∈ wtClosedHomTet r_mid ∧ mheTetFaceCoord i u = (1 - r_mid) / 4}) →
      (∀ (i lo hi : Fin 4), lo ≠ i → hi ≠ i → lo < hi →
        let E_seg := segment ℝ (wtHomTetVert r_mid lo) (wtHomTetVert r_mid hi)
        let V_edge := @Finset.filter _ (fun v => pos_V v ∈ E_seg) (Classical.decPred _) V_mid
        (∃ v_lo ∈ V_edge, pos_V v_lo = wtHomTetVert r_mid lo) ∧
        (∃ v_hi ∈ V_edge, pos_V v_hi = wtHomTetVert r_mid hi) ∧
        (∀ a ∈ V_edge, ∀ b ∈ V_edge,
          mheTetFaceCoord hi (pos_V a) < mheTetFaceCoord hi (pos_V b) →
          (∀ c ∈ V_edge,
            ¬ (mheTetFaceCoord hi (pos_V a) < mheTetFaceCoord hi (pos_V c) ∧
               mheTetFaceCoord hi (pos_V c) < mheTetFaceCoord hi (pos_V b))) →
          ∃ τ ∈ topTris i, ({a, b} : Finset (Fin N_keep)) ⊆ {τ.1, τ.2.1, τ.2.2})) →
      ∃ (pos_graft : Fin (N_keep + 12) → R3)
        (graftTets : List (Fin (N_keep + 12) × Fin (N_keep + 12) ×
          Fin (N_keep + 12) × Fin (N_keep + 12))),
        let v_r3' : Fin 4 → Fin (N_keep + 12) := fun j => Fin.natAdd N_keep ⟨4 + j.val, by omega⟩
        let v_r2 : Fin 4 → Fin (N_keep + 12) := fun j => Fin.natAdd N_keep ⟨8 + j.val, by omega⟩
        let graftCarrier : Set (Fin (N_keep + 12) → ℝ) :=
          {w | ∃ t ∈ graftTets, w ∈ zhSimplexCarrier (N_keep + 12) (zhTetFinset t)}
        let graftMap : (Fin (N_keep + 12) → ℝ) →ₗ[ℝ] R3 := Fintype.linearCombination ℝ pos_graft
        (∀ u : Fin N_keep, pos_graft (Fin.castAdd 12 u) = pos_V u) ∧
        (∀ k : Fin 12, pos_graft (Fin.natAdd N_keep k) ∈ wtOpenHomTet r_mid) ∧
        (∀ k : Fin 8, pos_graft (Fin.natAdd N_keep ⟨k.val, by omega⟩) ∉ wtClosedHomTet r₂) ∧
        (∀ j : Fin 4,
          pos_graft (v_r3' j) = wtHomTetVert r'_3 j ∧
          pos_graft (v_r2 j) = wtHomTetVert r₂ j) ∧
        graftTets ≠ [] ∧
        (graftTets.map zhTetFinset).Nodup ∧
        (∀ t ∈ graftTets,
          (zhTetFinset t).card = 4 ∧
          (∃ k : Fin 12, Fin.natAdd N_keep k ∈ zhTetFinset t) ∧
          0 < det3Vec (pos_graft t.2.1 - pos_graft t.1)
                (pos_graft t.2.2.1 - pos_graft t.1) (pos_graft t.2.2.2 - pos_graft t.1)) ∧
        (∀ k : Fin 12, ∃ t ∈ graftTets, Fin.natAdd N_keep k ∈ zhTetFinset t) ∧
        (∀ t ∈ graftTets, ∀ u : Fin N_keep, Fin.castAdd 12 u ∈ zhTetFinset t → u ∈ V_mid) ∧
        (∀ t ∈ graftTets,
          (∃ u : Fin N_keep, Fin.castAdd 12 u ∈ zhTetFinset t) →
          ∃ (i : Fin 4) (τ : Fin N_keep × Fin N_keep × Fin N_keep),
            τ ∈ topTris i ∧
            ∀ u : Fin N_keep, Fin.castAdd 12 u ∈ zhTetFinset t →
              u ∈ ({τ.1, τ.2.1, τ.2.2} : Finset (Fin N_keep))) ∧
        (∀ pat ∈ wtShell12Pattern,
          let u0 := if pat.2.2.2.2.1 then v_r2 pat.1 else v_r3' pat.1
          let u1 := if pat.2.2.2.2.2.1 then v_r2 pat.2.1 else v_r3' pat.2.1
          let u2 := if pat.2.2.2.2.2.2.1 then v_r2 pat.2.2.1 else v_r3' pat.2.2.1
          let u3 := if pat.2.2.2.2.2.2.2 then v_r2 pat.2.2.2.1 else v_r3' pat.2.2.2.1
          (u0, u1, u2, u3) ∈ graftTets) ∧
        (∀ t ∈ graftTets, (∃ j : Fin 4, v_r2 j ∈ zhTetFinset t) →
          ∃ pat ∈ wtShell12Pattern,
            let u0 := if pat.2.2.2.2.1 then v_r2 pat.1 else v_r3' pat.1
            let u1 := if pat.2.2.2.2.2.1 then v_r2 pat.2.1 else v_r3' pat.2.1
            let u2 := if pat.2.2.2.2.2.2.1 then v_r2 pat.2.2.1 else v_r3' pat.2.2.1
            let u3 := if pat.2.2.2.2.2.2.2 then v_r2 pat.2.2.2.1 else v_r3' pat.2.2.2.1
            t = (u0, u1, u2, u3)) ∧
        Set.InjOn graftMap graftCarrier ∧
        graftMap '' graftCarrier = wtClosedHomTet r_mid \ wtOpenHomTet r₂ :=
by
  intro r₂ r'_3 r_mid N_keep V_mid pos_V topTris
    hr₂ hr'_3 hr_mid hr_mid1
    hInj_posV hBdry_Vmid hInj_topCarrier hTopTris hRidges
  have hr3p_pos : 0 < r'_3 := lt_trans hr₂ hr'_3
  have hrmid_pos : 0 < r_mid := lt_trans hr3p_pos hr_mid

  have hFin3 : ∀ {P : Fin 3 → Prop}, P 0 → P 1 → P 2 → ∀ j : Fin 3, P j := by
    intro P h0 h1 h2 j; fin_cases j <;> assumption

  have hClosedHom_iff : ∀ {α : ℝ}, 0 < α → ∀ u : R3,
      u ∈ wtClosedHomTet α ↔ ∀ m : Fin 4, (1 - α) / 4 ≤ mheTetFaceCoord m u := by
    intro α hα u
    constructor
    · rintro ⟨v, ⟨hv0, hv1, hv2, hvs⟩, rfl⟩ m
      fin_cases m <;>
        simp [mheTetFaceCoord, wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul] <;> nlinarith
    · intro hm
      have h0 := hm 0; have h1 := hm 1; have h2 := hm 2; have h3 := hm 3
      dsimp [mheTetFaceCoord] at h0 h1 h2 h3
      have hα_ne : α ≠ 0 := ne_of_gt hα
      let v : R3 := BraidClosure.mkR3
        ((u 0 - (1 - α) / 4) / α)
        ((u 1 - (1 - α) / 4) / α)
        ((u 2 - (1 - α) / 4) / α)
      refine ⟨v, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · simp [v, BraidClosure.mkR3]; exact div_nonneg (by linarith) (le_of_lt hα)
      · simp [v, BraidClosure.mkR3]; exact div_nonneg (by linarith) (le_of_lt hα)
      · simp [v, BraidClosure.mkR3]; exact div_nonneg (by linarith) (le_of_lt hα)
      · simp only [v, BraidClosure.mkR3]
        change (u 0 - (1 - α) / 4) / α + (u 1 - (1 - α) / 4) / α + (u 2 - (1 - α) / 4) / α ≤ 1
        rw [← add_div, ← add_div, div_le_one hα]
        linarith
      · ext i
        refine @hFin3 (fun j => u j = ((1 - α) • wtBary3 + α • v) j) ?_ ?_ ?_ i <;>
        · simp only [v, wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          dsimp
          field_simp [hα_ne]
          ring

  have hOpenHom_iff : ∀ {α : ℝ}, 0 < α → ∀ u : R3,
      u ∈ wtOpenHomTet α ↔ ∀ m : Fin 4, (1 - α) / 4 < mheTetFaceCoord m u := by
    intro α hα u
    constructor
    · rintro ⟨v, ⟨hv0, hv1, hv2, hvs⟩, rfl⟩ m
      fin_cases m <;>
        simp [mheTetFaceCoord, wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul] <;> nlinarith
    · intro hm
      have h0 := hm 0; have h1 := hm 1; have h2 := hm 2; have h3 := hm 3
      dsimp [mheTetFaceCoord] at h0 h1 h2 h3
      have hα_ne : α ≠ 0 := ne_of_gt hα
      let v : R3 := BraidClosure.mkR3
        ((u 0 - (1 - α) / 4) / α)
        ((u 1 - (1 - α) / 4) / α)
        ((u 2 - (1 - α) / 4) / α)
      refine ⟨v, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · simp [v, BraidClosure.mkR3]; exact div_pos (by linarith) hα
      · simp [v, BraidClosure.mkR3]; exact div_pos (by linarith) hα
      · simp [v, BraidClosure.mkR3]; exact div_pos (by linarith) hα
      · simp only [v, BraidClosure.mkR3]
        change (u 0 - (1 - α) / 4) / α + (u 1 - (1 - α) / 4) / α + (u 2 - (1 - α) / 4) / α < 1
        rw [← add_div, ← add_div, div_lt_one hα]
        linarith
      · ext i
        refine @hFin3 (fun j => u j = ((1 - α) • wtBary3 + α • v) j) ?_ ?_ ?_ i <;>
        · simp only [v, wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          dsimp
          field_simp [hα_ne]
          ring

  have hFaceCoord_comb : ∀ {k : ℕ} (m : Fin 4) (w : Fin k → ℝ) (p : Fin k → R3),
      (∑ i : Fin k, w i) = 1 →
      mheTetFaceCoord m (∑ i : Fin k, w i • p i) =
        ∑ i : Fin k, w i * mheTetFaceCoord m (p i) := by
    intro k m w p hw
    have hc : ∀ j : Fin 3, (∑ i : Fin k, w i • p i) j = ∑ i : Fin k, w i * (p i j) := by
      intro j
      change (∑ i : Fin k, w i • p i).ofLp j = _
      rw [WithLp.ofLp_sum, Finset.sum_apply]; rfl
    fin_cases m
    · dsimp [mheTetFaceCoord]
      rw [hc 0, hc 1, hc 2]
      calc 1 - (∑ i, w i * p i 0) - (∑ i, w i * p i 1) - (∑ i, w i * p i 2)
          = (∑ i, w i) - (∑ i, w i * p i 0) - (∑ i, w i * p i 1) - (∑ i, w i * p i 2) := by
              rw [hw]
        _ = ∑ i, (w i - w i * p i 0 - w i * p i 1 - w i * p i 2) := by
              simp only [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        _ = ∑ i, w i * (1 - p i 0 - p i 1 - p i 2) :=
              Finset.sum_congr rfl fun i _ => by ring
    · dsimp [mheTetFaceCoord]; exact hc 0
    · dsimp [mheTetFaceCoord]; exact hc 1
    · dsimp [mheTetFaceCoord]; exact hc 2

  have hFaceCoord_aff2 : ∀ (m : Fin 4) (a b : ℝ) (p q : R3),
      a + b = 1 →
      mheTetFaceCoord m (a • p + b • q) = a * mheTetFaceCoord m p + b * mheTetFaceCoord m q := by
    intro m a b p q hab
    have ha : a = 1 - b := by linarith
    subst ha
    fin_cases m <;> simp [mheTetFaceCoord, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

  have hHomVert_coord : ∀ (α : ℝ) (j m : Fin 4),
      mheTetFaceCoord m (wtHomTetVert α j) = (1 - α) / 4 + if m = j then α else 0 := by
    intro α j m
    fin_cases j <;> fin_cases m <;>
      simp [wtHomTetVert, wtBary3, mheTetFaceCoord, BraidClosure.mkR3,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

  have hCent_coord : ∀ (i m : Fin 4),
      mheTetFaceCoord m (mfgFrustCent r'_3 r_mid i) =
        if m = i then (2 - r'_3 - r_mid) / 8 else (6 + r'_3 + r_mid) / 24 := by
    intro i m
    fin_cases i <;> fin_cases m <;>
      simp [mfgFrustCent, mfgOther3, wtHomTetVert, wtBary3, mheTetFaceCoord,
        BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

  let pos_graft : Fin (N_keep + 12) → R3 := mfgPosGraft r₂ r'_3 r_mid pos_V

  have hC1 : ∀ u : Fin N_keep, pos_graft (Fin.castAdd 12 u) = pos_V u := by
    intro u
    exact Fin.addCases_left u

  have hC4 : ∀ j : Fin 4,
      pos_graft (mfgVr3Vert N_keep j) = wtHomTetVert r'_3 j ∧
      pos_graft (mfgVr2Vert N_keep j) = wtHomTetVert r₂ j := by
    intro j
    have hj_lt : j.val < 4 := j.isLt
    constructor
    · have h_add : pos_graft (mfgVr3Vert N_keep j) =
          mfgNewPos r₂ r'_3 r_mid ⟨4 + j.val, by omega⟩ :=
        Fin.addCases_right _
      rw [h_add]
      dsimp [mfgNewPos]
      have hnot4 : ¬ (4 + j.val < 4) := by omega
      have hlt8 : 4 + j.val < 8 := by omega
      rw [dif_neg hnot4, dif_pos hlt8]
      congr 1
      ext; dsimp; omega
    · have h_add : pos_graft (mfgVr2Vert N_keep j) =
          mfgNewPos r₂ r'_3 r_mid ⟨8 + j.val, by omega⟩ :=
        Fin.addCases_right _
      rw [h_add]
      dsimp [mfgNewPos]
      have hnot4 : ¬ (8 + j.val < 4) := by omega
      have hnot8 : ¬ (8 + j.val < 8) := by omega
      rw [dif_neg hnot4, dif_neg hnot8]
      congr 1
      ext; dsimp; omega

  have hC2 : ∀ k : Fin 12, pos_graft (Fin.natAdd N_keep k) ∈ wtOpenHomTet r_mid := by
    intro k
    rw [hOpenHom_iff hrmid_pos]
    intro m
    have h_add : pos_graft (Fin.natAdd N_keep k) = mfgNewPos r₂ r'_3 r_mid k :=
      Fin.addCases_right _
    rw [h_add]
    dsimp [mfgNewPos]
    by_cases h4 : k.val < 4
    · rw [dif_pos h4, hCent_coord]
      split_ifs <;> linarith
    · rw [dif_neg h4]
      by_cases h8 : k.val < 8
      · rw [dif_pos h8, hHomVert_coord]
        split_ifs <;> linarith
      · rw [dif_neg h8, hHomVert_coord]
        split_ifs <;> linarith

  have hC3 : ∀ k : Fin 8, pos_graft (Fin.natAdd N_keep ⟨k.val, by omega⟩) ∉ wtClosedHomTet r₂ := by
    intro k hmem
    have h_add : pos_graft (Fin.natAdd N_keep ⟨k.val, by omega⟩) =
        mfgNewPos r₂ r'_3 r_mid ⟨k.val, by omega⟩ :=
      Fin.addCases_right _
    rw [h_add] at hmem
    have hm_all := (hClosedHom_iff hr₂ _).mp hmem
    by_cases h4 : k.val < 4
    · have hi := hm_all ⟨k.val, h4⟩
      dsimp [mfgNewPos] at hi
      rw [dif_pos h4, hCent_coord, if_pos rfl] at hi
      linarith
    · have h8 : k.val < 8 := k.isLt
      let j : Fin 4 := ⟨k.val - 4, by omega⟩
      let m₀ : Fin 4 := if j = 0 then 1 else 0
      have hm₀_ne : m₀ ≠ j := by
        dsimp [m₀]
        by_cases hj0 : j = 0
        · rw [if_pos hj0, hj0]; decide
        · rw [if_neg hj0]; exact Ne.symm hj0
      have hm₀ := hm_all m₀
      dsimp [mfgNewPos] at hm₀
      rw [dif_neg h4, dif_pos h8, hHomVert_coord, if_neg hm₀_ne] at hm₀
      linarith

  
  let trisD : Fin 4 → List (Fin N_keep × Fin N_keep × Fin N_keep) :=
    fun i => mfgDedupByFinset mfgTriFinset (topTris i)
  let ridgeCh : Fin 4 → Fin 4 → List (Fin N_keep) :=
    mfgRidgeChain r_mid V_mid pos_V

  have hDedup : ∀ {α β : Type} [DecidableEq β] (f : α → β) (l : List α),
      ((mfgDedupByFinset f l).map f).Nodup ∧
      (∀ y ∈ mfgDedupByFinset f l, y ∈ l) ∧
      (∀ x ∈ l, ∃ y ∈ mfgDedupByFinset f l, f y = f x) := by
    intro α β _ f l
    induction l with
    | nil => simp [mfgDedupByFinset]
    | cons x xs ih =>
      obtain ⟨hNod, hSub, hCov⟩ := ih
      dsimp only [mfgDedupByFinset]
      by_cases hmem : f x ∈ (mfgDedupByFinset f xs).map f
      · rw [if_pos hmem]
        refine ⟨hNod, fun y hy => List.mem_cons_of_mem x (hSub y hy), ?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hzs
        · rcases List.mem_map.mp hmem with ⟨y, hy, hy_eq⟩
          exact ⟨y, hy, hy_eq⟩
        · exact hCov z hzs
      · rw [if_neg hmem]
        refine ⟨by rw [List.map_cons]; exact List.nodup_cons.mpr ⟨hmem, hNod⟩,
          fun y hy => ?_, fun z hz => ?_⟩
        · rcases List.mem_cons.mp hy with rfl | hys
          · exact List.mem_cons.mpr (Or.inl rfl)
          · exact List.mem_cons_of_mem x (hSub y hys)
        · rcases List.mem_cons.mp hz with rfl | hzs
          · exact ⟨z, List.mem_cons.mpr (Or.inl rfl), rfl⟩
          · obtain ⟨y, hy, hy_eq⟩ := hCov z hzs
            exact ⟨y, List.mem_cons_of_mem x hy, hy_eq⟩

  let L_V : (Fin N_keep → ℝ) →ₗ[ℝ] R3 := Fintype.linearCombination ℝ pos_V

  have hTriImg_eq : ∀ τ : Fin N_keep × Fin N_keep × Fin N_keep,
      pos_V '' (mfgTriFinset τ : Set (Fin N_keep)) = {pos_V τ.1, pos_V τ.2.1, pos_V τ.2.2} := by
    intro τ
    ext p
    simp only [mfgTriFinset, Set.mem_image, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, rfl | rfl | rfl, rfl⟩ <;> tauto
    · rintro (rfl | rfl | rfl)
      · exact ⟨τ.1, Or.inl rfl, rfl⟩
      · exact ⟨τ.2.1, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨τ.2.2, Or.inr (Or.inr rfl), rfl⟩

  have hSimp_eq_hull : ∀ τ : Fin N_keep × Fin N_keep × Fin N_keep,
      L_V '' zhSimplexCarrier N_keep (mfgTriFinset τ) =
        convexHull ℝ {pos_V τ.1, pos_V τ.2.1, pos_V τ.2.2} := by
    intro τ
    rw [← hTriImg_eq τ]
    let s := mfgTriFinset τ
    apply Set.Subset.antisymm
    · rintro _ ⟨w, hw, rfl⟩
      have hs_sum : ∑ u ∈ s, w u = 1 := by
        calc ∑ u ∈ s, w u
            = ∑ u ∈ Finset.univ, w u :=
                Finset.sum_subset (Finset.subset_univ s) (fun u _ hu => hw.2.2 u hu)
          _ = 1 := hw.2.1
      have hLV_eq : L_V w = s.centerMass w pos_V := by
        dsimp [L_V, Finset.centerMass]
        rw [Fintype.linearCombination_apply, hs_sum, inv_one, one_smul]
        exact (Finset.sum_subset (Finset.subset_univ s) (fun u _ hu => by
          rw [hw.2.2 u hu, zero_smul])).symm
      rw [hLV_eq]
      exact Finset.centerMass_mem_convexHull s (fun u _ => hw.1 u)
        (by rw [hs_sum]; exact zero_lt_one) (fun u hu => Set.mem_image_of_mem pos_V hu)
    · have hConv_simp : Convex ℝ (zhSimplexCarrier N_keep s) := by
        intro w₁ hw₁ w₂ hw₂ a b ha hb hab
        refine ⟨fun u => add_nonneg (mul_nonneg ha (hw₁.1 u)) (mul_nonneg hb (hw₂.1 u)), ?_, ?_⟩
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, hw₁.2.1, hw₂.2.1]
          linarith
        · intro u hu
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hw₁.2.2 u hu, hw₂.2.2 u hu,
            mul_zero, add_zero]
      refine convexHull_min ?_ (hConv_simp.linear_image L_V)
      rintro _ ⟨u, hu, rfl⟩
      refine ⟨Pi.single u 1, ⟨fun v => ?_, ?_, fun v hv => ?_⟩, ?_⟩
      · by_cases h : v = u <;> simp only [Pi.single_apply, h, ↓reduceIte, zero_le_one, le_refl]
      · simp only [Fintype.sum_pi_single', Finset.mem_univ, ↓reduceIte]
      · have hne : v ≠ u := fun h => hv (h ▸ hu)
        simp only [Pi.single_apply, hne, ↓reduceIte]
      · dsimp [L_V]
        rw [Fintype.linearCombination_apply_single, one_smul]

  have hSeam : IsMFGSeamSpec r_mid N_keep V_mid pos_V trisD ridgeCh := by
    refine ⟨hInj_posV, ?_, ?_, ?_⟩
    · have hLV_fun : (L_V : (Fin N_keep → ℝ) → R3) =
          fun w : Fin N_keep → ℝ => ∑ u : Fin N_keep, w u • pos_V u := by
        funext w
        exact Fintype.linearCombination_apply ℝ pos_V w
      rw [hLV_fun]
      refine hInj_topCarrier.mono ?_
      rintro w ⟨i, τ, hτD, hw⟩
      have hτ_top : τ ∈ topTris i := (hDedup mfgTriFinset (topTris i)).2.1 τ hτD
      exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion₂.mpr ⟨τ, hτ_top, hw⟩⟩
    · intro i
      have hDed_i := hDedup mfgTriFinset (topTris i)
      have hUnion_eq :
          (⋃ τ ∈ trisD i, L_V '' zhSimplexCarrier N_keep (mfgTriFinset τ)) =
            {u : R3 | u ∈ wtClosedHomTet r_mid ∧ mheTetFaceCoord i u = (1 - r_mid) / 4} := by
        rw [← (hTopTris i).2]
        apply Set.Subset.antisymm
        · intro x hx
          rcases Set.mem_iUnion₂.mp hx with ⟨τ, hτD, hxτ⟩
          rw [hSimp_eq_hull τ] at hxτ
          exact Set.mem_iUnion₂.mpr ⟨τ, hDed_i.2.1 τ hτD, hxτ⟩
        · intro x hx
          rcases Set.mem_iUnion₂.mp hx with ⟨τ₀, hτ₀, hx₀⟩
          obtain ⟨τ, hτD, hset_eq⟩ := hDed_i.2.2 τ₀ hτ₀
          refine Set.mem_iUnion₂.mpr ⟨τ, hτD, ?_⟩
          rw [hSimp_eq_hull τ, ← hTriImg_eq τ, hset_eq, hTriImg_eq τ₀]
          exact hx₀
      refine ⟨hDed_i.1, ?_, hUnion_eq⟩
      intro τ hτD
      have hτ_top := hDed_i.2.1 τ hτD
      obtain ⟨hcard, hsubV⟩ := (hTopTris i).1 τ hτ_top
      refine ⟨hcard, hsubV, ?_⟩
      intro u hu
      have hpos_mem : pos_V u ∈
          ⋃ τ' ∈ trisD i, L_V '' zhSimplexCarrier N_keep (mfgTriFinset τ') := by
        refine Set.mem_iUnion₂.mpr ⟨τ, hτD, ?_⟩
        rw [hSimp_eq_hull τ, ← hTriImg_eq τ]
        exact subset_convexHull ℝ _ (Set.mem_image_of_mem pos_V hu)
      rw [hUnion_eq] at hpos_mem
      exact hpos_mem
    · intro lo hi h_lt
      have h_ne : lo ≠ hi := ne_of_lt h_lt
      let E_seg := segment ℝ (wtHomTetVert r_mid lo) (wtHomTetVert r_mid hi)
      let V_edge := @Finset.filter _ (fun v => pos_V v ∈ E_seg) (Classical.decPred _) V_mid
      let ch := ridgeCh lo hi
      let f : Fin N_keep → ℝ := fun u => mheTetFaceCoord hi (pos_V u)
      have h_mem_ch : ∀ u : Fin N_keep, u ∈ ch ↔ u ∈ V_mid ∧ pos_V u ∈ E_seg := by
        intro u
        dsimp [ch, ridgeCh, mfgRidgeChain, E_seg]
        rw [(List.mergeSort_perm _ _).mem_iff, List.mem_filter]
        simp [List.mem_finRange]
      have h_mem_Vedge : ∀ u : Fin N_keep, u ∈ V_edge ↔ u ∈ ch := by
        intro u
        rw [@Finset.mem_filter _ _ (Classical.decPred _), h_mem_ch]
      have h_nodup_ch : ch.Nodup := by
        dsimp [ch, ridgeCh, mfgRidgeChain]
        exact List.nodup_mergeSort.mpr ((List.nodup_finRange N_keep).filter _)
      have hSeg_bounds : ∀ x ∈ E_seg,
          (1 - r_mid) / 4 ≤ mheTetFaceCoord hi x ∧
          mheTetFaceCoord hi x ≤ (1 - r_mid) / 4 + r_mid := by
        rintro x ⟨a, b, ha, hb, hab, rfl⟩
        rw [hFaceCoord_aff2 hi a b _ _ hab, hHomVert_coord r_mid lo hi,
          hHomVert_coord r_mid hi hi, if_neg h_ne.symm, if_pos rfl]
        have heq : a * ((1 - r_mid) / 4 + 0) + b * ((1 - r_mid) / 4 + r_mid) =
            (1 - r_mid) / 4 + b * r_mid := by
          calc a * ((1 - r_mid) / 4 + 0) + b * ((1 - r_mid) / 4 + r_mid)
              = (a + b) * ((1 - r_mid) / 4) + b * r_mid := by ring
            _ = (1 - r_mid) / 4 + b * r_mid := by rw [hab, one_mul]
        rw [heq]
        refine ⟨by linarith [mul_nonneg hb (le_of_lt hrmid_pos)], ?_⟩
        have hb1 : b ≤ 1 := by linarith
        linarith [mul_le_mul_of_nonneg_right hb1 (le_of_lt hrmid_pos)]
      have hSeg_inj : ∀ u₁ ∈ ch, ∀ u₂ ∈ ch, f u₁ = f u₂ → u₁ = u₂ := by
        intro u₁ hu₁ u₂ hu₂ hf_eq
        obtain ⟨hu₁V, a₁, b₁, _, _, hab₁, hp₁⟩ := (h_mem_ch u₁).mp hu₁
        obtain ⟨hu₂V, a₂, b₂, _, _, hab₂, hp₂⟩ := (h_mem_ch u₂).mp hu₂
        have hf₁ : f u₁ = (1 - r_mid) / 4 + b₁ * r_mid := by
          dsimp [f]
          rw [← hp₁, hFaceCoord_aff2 hi a₁ b₁ _ _ hab₁, hHomVert_coord r_mid lo hi,
            hHomVert_coord r_mid hi hi, if_neg h_ne.symm, if_pos rfl]
          calc a₁ * ((1 - r_mid) / 4 + 0) + b₁ * ((1 - r_mid) / 4 + r_mid)
              = (a₁ + b₁) * ((1 - r_mid) / 4) + b₁ * r_mid := by ring
            _ = (1 - r_mid) / 4 + b₁ * r_mid := by rw [hab₁, one_mul]
        have hf₂ : f u₂ = (1 - r_mid) / 4 + b₂ * r_mid := by
          dsimp [f]
          rw [← hp₂, hFaceCoord_aff2 hi a₂ b₂ _ _ hab₂, hHomVert_coord r_mid lo hi,
            hHomVert_coord r_mid hi hi, if_neg h_ne.symm, if_pos rfl]
          calc a₂ * ((1 - r_mid) / 4 + 0) + b₂ * ((1 - r_mid) / 4 + r_mid)
              = (a₂ + b₂) * ((1 - r_mid) / 4) + b₂ * r_mid := by ring
            _ = (1 - r_mid) / 4 + b₂ * r_mid := by rw [hab₂, one_mul]
        rw [hf₁, hf₂] at hf_eq
        have hb_eq : b₁ = b₂ := by
          have hmul : (b₁ - b₂) * r_mid = 0 := by linarith
          rcases mul_eq_zero.mp hmul with hsub | hr0
          · linarith
          · linarith
        have ha_eq : a₁ = a₂ := by linarith
        have hpos_eq : pos_V u₁ = pos_V u₂ := by rw [← hp₁, ← hp₂, ha_eq, hb_eq]
        exact hInj_posV hu₁V hu₂V hpos_eq
      let r_ord : Fin N_keep → Fin N_keep → Prop := fun u v => f u ≤ f v
      let instDecR : DecidableRel r_ord := fun u v => Classical.propDecidable _
      haveI : IsTrans (Fin N_keep) r_ord := ⟨fun _ _ _ => le_trans⟩
      haveI : Std.Total r_ord := ⟨fun u v => le_total _ _⟩
      have hPair_ch : List.Pairwise r_ord ch := by
        dsimp [ch, ridgeCh, mfgRidgeChain, r_ord, f]
        exact @List.pairwise_mergeSort' (Fin N_keep) r_ord instDecR _ _ _
      have hMono_lt : ∀ {a b : ℕ} (ha : a < ch.length) (hb : b < ch.length),
          a < b → f (ch[a]'ha) < f (ch[b]'hb) := by
        intro a b ha hb hab
        have hle : f (ch[a]'ha) ≤ f (ch[b]'hb) :=
          (List.pairwise_iff_getElem.mp hPair_ch) a b ha hb hab
        have hne_el : ch[a]'ha ≠ ch[b]'hb := by
          intro hEq
          have hInj_get := List.nodup_iff_injective_getElem.mp h_nodup_ch
          have hIdx : (⟨a, ha⟩ : Fin ch.length) = ⟨b, hb⟩ := hInj_get hEq
          have : a = b := Fin.ext_iff.mp hIdx
          omega
        have hne_f : f (ch[a]'ha) ≠ f (ch[b]'hb) :=
          fun hf_eq => hne_el (hSeg_inj _ (List.getElem_mem ha) _ (List.getElem_mem hb) hf_eq)
        exact lt_of_le_of_ne hle hne_f
      have hMono_le : ∀ {a b : ℕ} (ha : a < ch.length) (hb : b < ch.length),
          a ≤ b → f (ch[a]'ha) ≤ f (ch[b]'hb) := by
        intro a b ha hb hab
        rcases eq_or_lt_of_le hab with rfl | hlt
        · exact le_refl _
        · exact le_of_lt (hMono_lt ha hb hlt)
      let i₀ : Fin 4 := mfgMinOther lo hi
      have h_lo_i0 : lo ≠ i₀ := by revert h_lt; fin_cases lo <;> fin_cases hi <;> decide
      have h_hi_i0 : hi ≠ i₀ := by revert h_lt; fin_cases lo <;> fin_cases hi <;> decide
      obtain ⟨⟨v_lo, hv_lo_edge, hv_lo_pos⟩, ⟨v_hi, hv_hi_edge, hv_hi_pos⟩, _⟩ :=
        hRidges i₀ lo hi h_lo_i0 h_hi_i0 h_lt
      have hv_lo_ch : v_lo ∈ ch := (h_mem_Vedge v_lo).mp hv_lo_edge
      have hv_hi_ch : v_hi ∈ ch := (h_mem_Vedge v_hi).mp hv_hi_edge
      have hf_vlo : f v_lo = (1 - r_mid) / 4 := by
        dsimp [f]; rw [hv_lo_pos, hHomVert_coord, if_neg h_ne.symm, add_zero]
      have hf_vhi : f v_hi = (1 - r_mid) / 4 + r_mid := by
        dsimp [f]; rw [hv_hi_pos, hHomVert_coord, if_pos rfl]
      obtain ⟨k₀, hk₀, hget_lo⟩ := List.getElem_of_mem hv_lo_ch
      obtain ⟨k₁, hk₁, hget_hi⟩ := List.getElem_of_mem hv_hi_ch
      have hlen2 : 2 ≤ ch.length := by
        have hk_ne : k₀ ≠ k₁ := by
          intro hkeq
          subst hkeq
          have hv_eq : v_lo = v_hi := hget_lo.symm.trans hget_hi
          rw [hv_eq, hf_vhi] at hf_vlo
          linarith
        omega
      refine ⟨hlen2, h_nodup_ch, h_mem_ch, ?_, ?_, ?_⟩
      · intro h0
        have hlo_b := (hSeg_bounds _ ((h_mem_ch _).mp (List.getElem_mem h0)).2).1
        have hle_k0 : f (ch[0]'h0) ≤ f v_lo := by
          rw [← hget_lo]
          exact hMono_le h0 hk₀ (Nat.zero_le k₀)
        have hf_eq : f (ch[0]'h0) = f v_lo := le_antisymm hle_k0 (by rwa [hf_vlo])
        have hu_eq : ch[0]'h0 = v_lo := hSeg_inj _ (List.getElem_mem h0) _ hv_lo_ch hf_eq
        rw [hu_eq, hv_lo_pos]
      · intro hm
        have hhi_b := (hSeg_bounds _ ((h_mem_ch _).mp (List.getElem_mem hm)).2).2
        have hge_k1 : f v_hi ≤ f (ch[ch.length - 1]'hm) := by
          rw [← hget_hi]
          exact hMono_le hk₁ hm (Nat.le_sub_one_of_lt hk₁)
        have hf_eq : f (ch[ch.length - 1]'hm) = f v_hi := le_antisymm (by rwa [hf_vhi]) hge_k1
        have hu_eq : ch[ch.length - 1]'hm = v_hi :=
          hSeg_inj _ (List.getElem_mem hm) _ hv_hi_ch hf_eq
        rw [hu_eq, hv_hi_pos]
      · intro s hs
        have hs0 : s < ch.length := Nat.lt_of_succ_lt hs
        refine ⟨hMono_lt hs0 hs (Nat.lt_succ_self s), ?_⟩
        intro i h_lo_i h_hi_i
        have ha_edge : ch[s]'hs0 ∈ V_edge := (h_mem_Vedge _).mpr (List.getElem_mem hs0)
        have hb_edge : ch[s + 1]'hs ∈ V_edge := (h_mem_Vedge _).mpr (List.getElem_mem hs)
        have h_adj : ∀ c ∈ V_edge, ¬ (f (ch[s]'hs0) < f c ∧ f c < f (ch[s + 1]'hs)) := by
          intro c hc h_bet
          have hlt1 : f (ch[s]'hs0) < f c := h_bet.1
          have hlt2 : f c < f (ch[s + 1]'hs) := h_bet.2
          match List.getElem_of_mem ((h_mem_Vedge c).mp hc) with
          | ⟨k, hk, hk_eq⟩ =>
            rw [← hk_eq] at hlt1 hlt2
            by_cases hks : k ≤ s
            · linarith [hMono_le hk hs0 hks]
            · have hsk : s + 1 ≤ k := Nat.succ_le_of_lt (Nat.lt_of_not_ge hks)
              linarith [hMono_le hs hk hsk]
        obtain ⟨τ₀, hτ₀, hsub₀⟩ :=
          (hRidges i lo hi h_lo_i h_hi_i h_lt).2.2 _ ha_edge _ hb_edge
            (hMono_lt hs0 hs (Nat.lt_succ_self s)) h_adj
        obtain ⟨τ, hτD, hset_eq⟩ := (hDedup mfgTriFinset (topTris i)).2.2 τ₀ hτ₀
        exact ⟨τ, hτD, by rw [hset_eq]; exact hsub₀⟩

  
  obtain ⟨hSh_nodup, hSh_cov3, hSh_cov2, hSh_verts, hSh_det, hSh_inj, hSh_img⟩ :=
    mfg_shell12_dets_and_freudenthal_bijection r₂ r'_3 r_mid N_keep pos_V
      hr₂ hr'_3 hr_mid hr_mid1
  obtain ⟨hFr_nodup, hFr_covC, hFr_cent_noR2, hFr_cast_tri, hFr_r3_bnd⟩ :=
    mfg_frustum_cone_nodup_and_compat r₂ r'_3 r_mid N_keep V_mid pos_V trisD ridgeCh
      hr_mid hSeam
  have hFr_det :=
    mfg_frustum_cone_pos_det r₂ r'_3 r_mid N_keep V_mid pos_V trisD ridgeCh
      hr3p_pos hr_mid hSeam
  obtain ⟨hFr_inj, hFr_img⟩ :=
    mfg_frustum_sectors_gauge_and_trapezoid_bijection r₂ r'_3 r_mid N_keep V_mid pos_V trisD ridgeCh
      hr₂ hr'_3 hr_mid hr_mid1 hSeam

  let frustAll := mfgFrustAllTets r₂ r'_3 r_mid pos_V trisD ridgeCh
  let shell12Tets := mfgShell12Tets N_keep
  let graftTets := frustAll ++ shell12Tets
  let graftMap : (Fin (N_keep + 12) → ℝ) →ₗ[ℝ] R3 := Fintype.linearCombination ℝ pos_graft
  let frustCarrier : Set (Fin (N_keep + 12) → ℝ) :=
    {w | ∃ t ∈ frustAll, w ∈ zhSimplexCarrier (N_keep + 12) (zhTetFinset t)}
  let shell12Carrier : Set (Fin (N_keep + 12) → ℝ) :=
    {w | ∃ t ∈ shell12Tets, w ∈ zhSimplexCarrier (N_keep + 12) (zhTetFinset t)}
  let graftCarrier : Set (Fin (N_keep + 12) → ℝ) :=
    {w | ∃ t ∈ graftTets, w ∈ zhSimplexCarrier (N_keep + 12) (zhTetFinset t)}

  have hCard4_of_det : ∀ t : Fin (N_keep + 12) × Fin (N_keep + 12) ×
      Fin (N_keep + 12) × Fin (N_keep + 12),
      0 < det3Vec (pos_graft t.2.1 - pos_graft t.1)
            (pos_graft t.2.2.1 - pos_graft t.1) (pos_graft t.2.2.2 - pos_graft t.1) →
      (zhTetFinset t).card = 4 := by
    rintro ⟨a, b, c, d⟩ hdet
    rw [Finset.card_eq_four]
    refine ⟨a, b, c, d, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · intro h; subst h
      have h0 : det3Vec (pos_graft a - pos_graft a)
          (pos_graft c - pos_graft a) (pos_graft d - pos_graft a) = 0 := by
        simp [det3Vec] <;> ring
      linarith
    · intro h; subst h
      have h0 : det3Vec (pos_graft b - pos_graft a)
          (pos_graft a - pos_graft a) (pos_graft d - pos_graft a) = 0 := by
        simp [det3Vec] <;> ring
      linarith
    · intro h; subst h
      have h0 : det3Vec (pos_graft b - pos_graft a)
          (pos_graft c - pos_graft a) (pos_graft a - pos_graft a) = 0 := by
        simp [det3Vec] <;> ring
      linarith
    · intro h; subst h
      have h0 : det3Vec (pos_graft b - pos_graft a)
          (pos_graft b - pos_graft a) (pos_graft d - pos_graft a) = 0 := by
        simp [det3Vec] <;> ring
      linarith
    · intro h; subst h
      have h0 : det3Vec (pos_graft b - pos_graft a)
          (pos_graft c - pos_graft a) (pos_graft b - pos_graft a) = 0 := by
        simp [det3Vec] <;> ring
      linarith
    · intro h; subst h
      have h0 : det3Vec (pos_graft b - pos_graft a)
          (pos_graft c - pos_graft a) (pos_graft c - pos_graft a) = 0 := by
        simp [det3Vec] <;> ring
      linarith

  have hCast_not_shell : ∀ t ∈ shell12Tets, ∀ u : Fin N_keep,
      Fin.castAdd 12 u ∉ zhTetFinset t := by
    intro t ht u hu_in
    rcases hSh_verts t ht _ hu_in with ⟨j, hj⟩ | ⟨j, hj⟩
    · have hv := congrArg Fin.val hj
      simp only [mfgVr3Vert, Fin.coe_castAdd, Fin.coe_natAdd] at hv
      have := u.isLt; omega
    · have hv := congrArg Fin.val hj
      simp only [mfgVr2Vert, Fin.coe_castAdd, Fin.coe_natAdd] at hv
      have := u.isLt; omega

  have hCarrier_union : graftCarrier = frustCarrier ∪ shell12Carrier := by
    ext w
    simp only [graftCarrier, frustCarrier, shell12Carrier, graftTets,
      Set.mem_setOf_eq, Set.mem_union, List.mem_append]
    constructor
    · rintro ⟨t, ht1 | ht2, hw⟩
      · exact Or.inl ⟨t, ht1, hw⟩
      · exact Or.inr ⟨t, ht2, hw⟩
    · rintro (⟨t, ht1, hw⟩ | ⟨t, ht2, hw⟩)
      · exact ⟨t, Or.inl ht1, hw⟩
      · exact ⟨t, Or.inr ht2, hw⟩

  have hInj_vr3 : Function.Injective (mfgVr3Vert N_keep) := by
    intro j₁ j₂ h
    have hv := congrArg Fin.val h
    simp only [mfgVr3Vert, Fin.coe_natAdd] at hv
    exact Fin.ext (by omega)

  have hVr3_readout : ∀ (w : Fin (N_keep + 12) → ℝ),
      (∑ v : Fin (N_keep + 12), w v) = 1 →
      (∀ v : Fin (N_keep + 12), w v ≠ 0 → v ∈ Finset.univ.image (mfgVr3Vert N_keep)) →
      ∀ m : Fin 4,
        mheTetFaceCoord m (graftMap w) = (1 - r'_3) / 4 + r'_3 * w (mfgVr3Vert N_keep m) := by
    intro w hw_sum hw_supp m
    let S3 := Finset.univ.image (mfgVr3Vert N_keep)
    have hS3_sum : ∑ j : Fin 4, w (mfgVr3Vert N_keep j) = 1 := by
      calc ∑ j : Fin 4, w (mfgVr3Vert N_keep j)
          = ∑ v ∈ S3, w v := (Finset.sum_image (fun _ _ _ _ h => hInj_vr3 h)).symm
        _ = ∑ v ∈ Finset.univ, w v :=
              Finset.sum_subset (Finset.subset_univ S3)
                (fun v _ hv => by by_contra hne; exact hv (hw_supp v hne))
        _ = 1 := hw_sum
    dsimp [graftMap]
    rw [Fintype.linearCombination_apply, hFaceCoord_comb m w pos_graft hw_sum]
    calc ∑ v : Fin (N_keep + 12), w v * mheTetFaceCoord m (pos_graft v)
        = ∑ v ∈ S3, w v * mheTetFaceCoord m (pos_graft v) :=
            (Finset.sum_subset (Finset.subset_univ S3) (fun v _ hv => by
              have hw0 : w v = 0 := by by_contra hne; exact hv (hw_supp v hne)
              rw [hw0, zero_mul])).symm
      _ = ∑ j : Fin 4, w (mfgVr3Vert N_keep j) *
            mheTetFaceCoord m (pos_graft (mfgVr3Vert N_keep j)) :=
            Finset.sum_image (fun _ _ _ _ h => hInj_vr3 h)
      _ = ∑ j : Fin 4,
            (w (mfgVr3Vert N_keep j) * ((1 - r'_3) / 4) +
             if j = m then r'_3 * w (mfgVr3Vert N_keep j) else 0) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [(hC4 j).1, hHomVert_coord]
            by_cases hjm : j = m
            · subst hjm; simp; ring
            · have hmj : m ≠ j := Ne.symm hjm
              simp [hjm, hmj]
      _ = (∑ j : Fin 4, w (mfgVr3Vert N_keep j)) * ((1 - r'_3) / 4) +
            r'_3 * w (mfgVr3Vert N_keep m) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul]
            simp [Finset.sum_ite_eq']
      _ = (1 - r'_3) / 4 + r'_3 * w (mfgVr3Vert N_keep m) := by
            rw [hS3_sum, one_mul]

  have hMixed_inj : ∀ w₁ ∈ frustCarrier, ∀ w₂ ∈ shell12Carrier,
      graftMap w₁ = graftMap w₂ → w₁ = w₂ := by
    rintro w₁ ⟨t₁, ht₁, hwt₁⟩ w₂ ⟨t₂, ht₂, hwt₂⟩ hEq
    obtain ⟨i₁, hi₁_tet⟩ := hFr_r3_bnd t₁ ht₁
    let u := graftMap w₁
    have hu_shell : u ∈ wtClosedHomTet r'_3 \ wtOpenHomTet r₂ := by
      dsimp [u]
      rw [hEq, ← hSh_img]
      exact ⟨w₂, ⟨t₂, ht₂, hwt₂⟩, rfl⟩
    have hli1_lo : (1 - r'_3) / 4 ≤ mheTetFaceCoord i₁ u :=
      (hClosedHom_iff hr3p_pos u).mp hu_shell.1 i₁
    have hli1_w1 : mheTetFaceCoord i₁ u =
        ∑ v : Fin (N_keep + 12), w₁ v * mheTetFaceCoord i₁ (pos_graft v) := by
      dsimp [u, graftMap]
      rw [Fintype.linearCombination_apply]
      exact hFaceCoord_comb i₁ w₁ pos_graft hwt₁.2.1
    let g₁ : Fin (N_keep + 12) → ℝ :=
      fun v => w₁ v * ((1 - r'_3) / 4 - mheTetFaceCoord i₁ (pos_graft v))
    have hg₁_nn : ∀ v ∈ (Finset.univ : Finset (Fin (N_keep + 12))), 0 ≤ g₁ v := by
      intro v _
      dsimp [g₁]
      by_cases hwv : w₁ v = 0
      · rw [hwv, zero_mul]
      · have hvt : v ∈ zhTetFinset t₁ := by by_contra hn; exact hwv (hwt₁.2.2 v hn)
        exact mul_nonneg (hwt₁.1 v) (sub_nonneg.mpr (hi₁_tet v hvt).1)
    have hg₁_sum_eq : ∑ v : Fin (N_keep + 12), g₁ v = (1 - r'_3) / 4 - mheTetFaceCoord i₁ u := by
      dsimp [g₁]
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hwt₁.2.1, one_mul, hli1_w1]
    have hg₁_sum0 : ∑ v : Fin (N_keep + 12), g₁ v = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg hg₁_nn)
    have hli1_eq : mheTetFaceCoord i₁ u = (1 - r'_3) / 4 := by linarith
    have hg₁_zero := (Finset.sum_eq_zero_iff_of_nonneg hg₁_nn).mp hg₁_sum0
    have hw₁_supp : ∀ v : Fin (N_keep + 12),
        w₁ v ≠ 0 → v ∈ Finset.univ.image (mfgVr3Vert N_keep) := by
      intro v hwv
      have hvt : v ∈ zhTetFinset t₁ := by by_contra hn; exact hwv (hwt₁.2.2 v hn)
      have h0 := hg₁_zero v (Finset.mem_univ v)
      dsimp [g₁] at h0
      rcases mul_eq_zero.mp h0 with hw0 | hsub0
      · exact False.elim (hwv hw0)
      · obtain ⟨j, rfl⟩ := (hi₁_tet v hvt).2 (by linarith)
        exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    have hli1_w2 : mheTetFaceCoord i₁ u =
        ∑ v : Fin (N_keep + 12), w₂ v * mheTetFaceCoord i₁ (pos_graft v) := by
      dsimp [u]
      rw [hEq]
      dsimp [graftMap]
      rw [Fintype.linearCombination_apply]
      exact hFaceCoord_comb i₁ w₂ pos_graft hwt₂.2.1
    let g₂ : Fin (N_keep + 12) → ℝ :=
      fun v => w₂ v * (mheTetFaceCoord i₁ (pos_graft v) - (1 - r'_3) / 4)
    have hg₂_nn : ∀ v ∈ (Finset.univ : Finset (Fin (N_keep + 12))), 0 ≤ g₂ v := by
      intro v _
      dsimp [g₂]
      by_cases hwv : w₂ v = 0
      · rw [hwv, zero_mul]
      · have hvt : v ∈ zhTetFinset t₂ := by by_contra hn; exact hwv (hwt₂.2.2 v hn)
        refine mul_nonneg (hwt₂.1 v) (sub_nonneg.mpr ?_)
        rcases hSh_verts t₂ ht₂ v hvt with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · rw [(hC4 j).1, hHomVert_coord]
          split_ifs <;> linarith
        · rw [(hC4 j).2, hHomVert_coord]
          split_ifs <;> linarith
    have hg₂_sum0 : ∑ v : Fin (N_keep + 12), g₂ v = 0 := by
      dsimp [g₂]
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hwt₂.2.1, one_mul,
        ← hli1_w2, hli1_eq, sub_self]
    have hg₂_zero := (Finset.sum_eq_zero_iff_of_nonneg hg₂_nn).mp hg₂_sum0
    have hw₂_supp : ∀ v : Fin (N_keep + 12),
        w₂ v ≠ 0 → v ∈ Finset.univ.image (mfgVr3Vert N_keep) := by
      intro v hwv
      have hvt : v ∈ zhTetFinset t₂ := by by_contra hn; exact hwv (hwt₂.2.2 v hn)
      have h0 := hg₂_zero v (Finset.mem_univ v)
      dsimp [g₂] at h0
      rcases mul_eq_zero.mp h0 with hw0 | hsub0
      · exact False.elim (hwv hw0)
      · rcases hSh_verts t₂ ht₂ v hvt with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
        · exfalso
          have hcoord : (1 - r₂) / 4 ≤ mheTetFaceCoord i₁ (pos_graft (mfgVr2Vert N_keep j)) := by
            rw [(hC4 j).2, hHomVert_coord]
            split_ifs <;> linarith
          linarith
    ext v
    by_cases hv_in : v ∈ Finset.univ.image (mfgVr3Vert N_keep)
    · rcases Finset.mem_image.mp hv_in with ⟨m, _, rfl⟩
      have hr1 := hVr3_readout w₁ hwt₁.2.1 hw₁_supp m
      have hr2 := hVr3_readout w₂ hwt₂.2.1 hw₂_supp m
      rw [hEq] at hr1
      have hmul : r'_3 * (w₁ (mfgVr3Vert N_keep m) - w₂ (mfgVr3Vert N_keep m)) = 0 := by
        linarith
      rcases mul_eq_zero.mp hmul with hr0 | hsub
      · linarith
      · linarith
    · have hw1_0 : w₁ v = 0 := by by_contra hne; exact hv_in (hw₁_supp v hne)
      have hw2_0 : w₂ v = 0 := by by_contra hne; exact hv_in (hw₂_supp v hne)
      rw [hw1_0, hw2_0]

  refine ⟨pos_graft, graftTets,
    hC1, hC2, hC3, hC4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · 
    have hSh_ne : shell12Tets ≠ [] := by
      obtain ⟨t, ht, _⟩ := hSh_cov3 0
      exact List.ne_nil_of_mem ht
    exact List.append_ne_nil_of_right_ne_nil frustAll hSh_ne
  · 
    dsimp [graftTets]
    rw [List.map_append, List.nodup_append]
    refine ⟨hFr_nodup, hSh_nodup, ?_⟩
    intro s₁ hs₁ s₂ hs₂ hEq
    rcases List.mem_map.mp hs₁ with ⟨t₁, ht₁, rfl⟩
    rcases List.mem_map.mp hs₂ with ⟨t₂, ht₂, rfl⟩
    obtain ⟨i, hi_in⟩ := (hFr_cent_noR2 t₁ ht₁).1
    rw [hEq] at hi_in
    rcases hSh_verts t₂ ht₂ _ hi_in with ⟨j, hj⟩ | ⟨j, hj⟩
    · have hv := congrArg Fin.val hj
      simp only [mfgCentVert, mfgVr3Vert, Fin.coe_natAdd] at hv
      have := i.isLt; omega
    · have hv := congrArg Fin.val hj
      simp only [mfgCentVert, mfgVr2Vert, Fin.coe_natAdd] at hv
      have := i.isLt; omega
  · 
    intro t ht
    rcases List.mem_append.mp ht with ht_fr | ht_sh
    · have hdet := hFr_det t ht_fr
      obtain ⟨i, hi_in⟩ := (hFr_cent_noR2 t ht_fr).1
      exact ⟨hCard4_of_det t hdet, ⟨⟨i.val, by have := i.isLt; omega⟩, hi_in⟩, hdet⟩
    · have hdet := hSh_det t ht_sh
      have ht1_in : t.1 ∈ zhTetFinset t := by
        dsimp [zhTetFinset]; simp
      have hex_nat : ∃ k : Fin 12, Fin.natAdd N_keep k ∈ zhTetFinset t := by
        rcases hSh_verts t ht_sh t.1 ht1_in with ⟨j, hj⟩ | ⟨j, hj⟩
        · exact ⟨⟨4 + j.val, by have := j.isLt; omega⟩, hj ▸ ht1_in⟩
        · exact ⟨⟨8 + j.val, by have := j.isLt; omega⟩, hj ▸ ht1_in⟩
      exact ⟨hCard4_of_det t hdet, hex_nat, hdet⟩
  · 
    intro k
    by_cases h4 : k.val < 4
    · obtain ⟨t, ht, hk_in⟩ := hFr_covC ⟨k.val, h4⟩
      refine ⟨t, List.mem_append_left _ ht, ?_⟩
      have hk_eq : Fin.natAdd N_keep k = mfgCentVert N_keep ⟨k.val, h4⟩ := by
        ext; simp only [mfgCentVert, Fin.coe_natAdd]
      rwa [hk_eq]
    · by_cases h8 : k.val < 8
      · obtain ⟨t, ht, hk_in⟩ := hSh_cov3 ⟨k.val - 4, by omega⟩
        refine ⟨t, List.mem_append_right _ ht, ?_⟩
        have hk_eq : Fin.natAdd N_keep k = mfgVr3Vert N_keep ⟨k.val - 4, by omega⟩ := by
          ext; simp only [mfgVr3Vert, Fin.coe_natAdd]; omega
        rwa [hk_eq]
      · obtain ⟨t, ht, hk_in⟩ := hSh_cov2 ⟨k.val - 8, by have := k.isLt; omega⟩
        refine ⟨t, List.mem_append_right _ ht, ?_⟩
        have hk_eq : Fin.natAdd N_keep k =
            mfgVr2Vert N_keep ⟨k.val - 8, by have := k.isLt; omega⟩ := by
          ext; simp only [mfgVr2Vert, Fin.coe_natAdd]; have := k.isLt; omega
        rwa [hk_eq]
  · 
    intro t ht u hu_in
    rcases List.mem_append.mp ht with ht_fr | ht_sh
    · obtain ⟨i, τ, hτD, hsub⟩ := hFr_cast_tri t ht_fr ⟨u, hu_in⟩
      have hτ_top := (hDedup mfgTriFinset (topTris i)).2.1 τ hτD
      exact ((hTopTris i).1 τ hτ_top).2 (hsub u hu_in)
    · exact False.elim (hCast_not_shell t ht_sh u hu_in)
  · 
    intro t ht hex_u
    rcases List.mem_append.mp ht with ht_fr | ht_sh
    · obtain ⟨i, τ, hτD, hsub⟩ := hFr_cast_tri t ht_fr hex_u
      exact ⟨i, τ, (hDedup mfgTriFinset (topTris i)).2.1 τ hτD, hsub⟩
    · rcases hex_u with ⟨u, hu_in⟩
      exact False.elim (hCast_not_shell t ht_sh u hu_in)
  · 
    intro pat hpat
    exact List.mem_append_right _ (List.mem_map_of_mem hpat)
  · 
    intro t ht ⟨j, hj_in⟩
    rcases List.mem_append.mp ht with ht_fr | ht_sh
    · exact False.elim ((hFr_cent_noR2 t ht_fr).2 j hj_in)
    · rcases List.mem_map.mp ht_sh with ⟨pat, hpat, rfl⟩
      exact ⟨pat, hpat, rfl⟩
  · 
    intro w₁ hw₁ w₂ hw₂ hEq
    change w₁ ∈ graftCarrier at hw₁
    change w₂ ∈ graftCarrier at hw₂
    rw [hCarrier_union] at hw₁ hw₂
    rcases hw₁ with hw₁_fr | hw₁_sh <;> rcases hw₂ with hw₂_fr | hw₂_sh
    · exact hFr_inj hw₁_fr hw₂_fr hEq
    · exact hMixed_inj w₁ hw₁_fr w₂ hw₂_sh hEq
    · exact (hMixed_inj w₂ hw₂_fr w₁ hw₁_sh hEq.symm).symm
    · exact hSh_inj hw₁_sh hw₂_sh hEq
  · 
    change graftMap '' graftCarrier = wtClosedHomTet r_mid \ wtOpenHomTet r₂
    rw [hCarrier_union, Set.image_union, hFr_img, hSh_img]
    ext u
    simp only [Set.mem_union, Set.mem_diff]
    constructor
    · rintro (⟨hu_mid, hu_not_r3o⟩ | ⟨hu_r3c, hu_not_r2o⟩)
      · refine ⟨hu_mid, ?_⟩
        intro hu_r2o
        refine hu_not_r3o ((hOpenHom_iff hr3p_pos u).mpr fun m => ?_)
        have hm := (hOpenHom_iff hr₂ u).mp hu_r2o m
        linarith
      · refine ⟨(hClosedHom_iff hrmid_pos u).mpr fun m => ?_, hu_not_r2o⟩
        have hm := (hClosedHom_iff hr3p_pos u).mp hu_r3c m
        linarith
    · rintro ⟨hu_mid, hu_not_r2o⟩
      by_cases hu_r3c : u ∈ wtClosedHomTet r'_3
      · exact Or.inr ⟨hu_r3c, hu_not_r2o⟩
      · refine Or.inl ⟨hu_mid, fun hu_r3o => hu_r3c ?_⟩
        refine (hClosedHom_iff hr3p_pos u).mpr fun m => ?_
        exact le_of_lt ((hOpenHom_iff hr3p_pos u).mp hu_r3o m)


theorem mhe_shell12_inner_bdry_stellar_stars : ∀ (K : ZHCombMan3) (v_r2 v_r3' : Fin 4 → Fin K.n),
      Function.Injective v_r2 →
      Function.Injective v_r3' →
      (∀ i j : Fin 4, v_r2 i ≠ v_r3' j) →
      (∀ pat ∈ wtShell12Pattern,
        let u0 := if pat.2.2.2.2.1 then v_r2 pat.1 else v_r3' pat.1
        let u1 := if pat.2.2.2.2.2.1 then v_r2 pat.2.1 else v_r3' pat.2.1
        let u2 := if pat.2.2.2.2.2.2.1 then v_r2 pat.2.2.1 else v_r3' pat.2.2.1
        let u3 := if pat.2.2.2.2.2.2.2 then v_r2 pat.2.2.2.1 else v_r3' pat.2.2.2.1
        (u0, u1, u2, u3) ∈ K.tets) →
      (∀ t ∈ K.tets, (∃ j : Fin 4, v_r2 j ∈ zhTetFinset t) →
        ∃ pat ∈ wtShell12Pattern,
          let u0 := if pat.2.2.2.2.1 then v_r2 pat.1 else v_r3' pat.1
          let u1 := if pat.2.2.2.2.2.1 then v_r2 pat.2.1 else v_r3' pat.2.1
          let u2 := if pat.2.2.2.2.2.2.1 then v_r2 pat.2.2.1 else v_r3' pat.2.2.1
          let u3 := if pat.2.2.2.2.2.2.2 then v_r2 pat.2.2.2.1 else v_r3' pat.2.2.2.1
          t = (u0, u1, u2, u3)) →
      let S_mid : Set (Fin K.n → ℝ) :=
        ⋃ i : Fin 4, zhSimplexCarrier K.n ((Finset.univ.erase i).image v_r2)
      ∀ k : Fin 4,
        ∃ L_k : (Fin K.n → ℝ) →ₗ[ℝ] R3,
          L_k (Pi.single (v_r2 k) 1) = 0 ∧
          Set.InjOn L_k (K.closedStar (v_r2 k)) ∧
          (∀ w ∈ K.closedStar (v_r2 k), 0 ≤ (L_k w) 2 ∧ ((L_k w) 2 = 0 ↔ w ∈ S_mid)) ∧
          {x ∈ Metric.ball (0 : R3) (1 / 4) | 0 ≤ x 2} ⊆ L_k '' K.closedStar (v_r2 k) :=
by
  intro K v_r2 v_r3' hInj2 hInj3 hDisj hHasPat hOnlyPat S_mid
  let perm4 : Fin 4 → Fin 4 → Fin 4 := fun k m =>
    match k.val, m.val with
    | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, _ => 3
    | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 2 | 1, _ => 3
    | 2, 0 => 2 | 2, 1 => 0 | 2, 2 => 1 | 2, _ => 3
    | _, 0 => 3 | _, 1 => 0 | _, 2 => 1 | _, _ => 2
  let perm4Inv : Fin 4 → Fin 4 → Fin 4 := fun k j =>
    match k.val, j.val with
    | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, _ => 3
    | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 2 | 1, _ => 3
    | 2, 0 => 1 | 2, 1 => 2 | 2, 2 => 0 | 2, _ => 3
    | _, 0 => 1 | _, 1 => 2 | _, 2 => 3 | _, _ => 0
  have hPermLeft : ∀ k m : Fin 4, perm4Inv k (perm4 k m) = m := by decide
  have hPermRight : ∀ k j : Fin 4, perm4 k (perm4Inv k j) = j := by decide
  have hPermZero : ∀ k : Fin 4, perm4 k 0 = k := by decide

  let low4 : Fin 4 → Fin 8 := fun m => ⟨m.val, Nat.lt_trans m.isLt (by decide)⟩
  let high4 : Fin 4 → Fin 8 := fun j => ⟨4 + j.val, Nat.add_lt_add_left j.isLt 4⟩
  let inTet4 : Fin 8 → (Fin 8 × Fin 8 × Fin 8 × Fin 8) → Bool := fun x t =>
    (x == t.1) || (x == t.2.1) || (x == t.2.2.1) || (x == t.2.2.2)
  let sameTet4 : (Fin 8 × Fin 8 × Fin 8 × Fin 8) → (Fin 8 × Fin 8 × Fin 8 × Fin 8) → Bool :=
    fun t₁ t₂ => (List.finRange 8).all (fun x => inTet4 x t₁ == inTet4 x t₂)
  let stepList : Fin 8 → Fin 8 → Fin 8 → Fin 8 → Fin 8 →
      List (Fin 8 × Fin 8 × Fin 8 × Fin 8) → List (Fin 8 × Fin 8 × Fin 8 × Fin 8) :=
    fun r a b c m tail => (r, m, b, c) :: (r, a, m, c) :: (r, a, b, m) :: tail
  let baseTets8 : List (Fin 8 × Fin 8 × Fin 8 × Fin 8) := [(4, 1, 2, 3)]
  let tets0 : List (Fin 8 × Fin 8 × Fin 8 × Fin 8) := stepList 4 1 2 3 0 []
  let tets1 : List (Fin 8 × Fin 8 × Fin 8 × Fin 8) := stepList 0 2 4 3 5 tets0.tail
  let tets2 : List (Fin 8 × Fin 8 × Fin 8 × Fin 8) := stepList 0 3 5 4 6 tets1.tail
  let tets3 : List (Fin 8 × Fin 8 × Fin 8 × Fin 8) := stepList 0 6 5 4 7 tets2.tail
  let stellarTets8 : Fin 4 → List (Fin 8 × Fin 8 × Fin 8 × Fin 8) := fun k =>
    match k.val with
    | 0 => tets0
    | 1 => tets1
    | 2 => tets2
    | _ => tets3
  let canonSlot : Fin 4 → Fin 4 → Bool → Fin 8 := fun k j b =>
    if b then low4 (perm4Inv k j) else high4 j
  let canonPatTet : Fin 4 → (Fin 4 × Fin 4 × Fin 4 × Fin 4 × Bool × Bool × Bool × Bool) →
      (Fin 8 × Fin 8 × Fin 8 × Fin 8) := fun k pat =>
    (canonSlot k pat.1 pat.2.2.2.2.1,
     canonSlot k pat.2.1 pat.2.2.2.2.2.1,
     canonSlot k pat.2.2.1 pat.2.2.2.2.2.2.1,
     canonSlot k pat.2.2.2.1 pat.2.2.2.2.2.2.2)
  let validStepB : (Fin 8 × Fin 8 × Fin 8 × Fin 8) → List (Fin 8 × Fin 8 × Fin 8 × Fin 8) →
      Fin 8 → Fin 8 → Fin 8 → Fin 8 → Fin 8 → Bool :=
    fun t_head T_tail r a b c m =>
      (a != b) && (a != c) && (b != c) &&
      (r != a) && (r != b) && (r != c) &&
      sameTet4 t_head (r, a, b, c) &&
      !(inTet4 m t_head) &&
      T_tail.all (fun t =>
        !(inTet4 m t) &&
        !(inTet4 a t && inTet4 b t && inTet4 c t))

  have hInTet4_iff : ∀ (x : Fin 8) (t : Fin 8 × Fin 8 × Fin 8 × Fin 8),
      inTet4 x t = true ↔ x ∈ zhTetFinset t := by
    intro x t
    simp [inTet4, zhTetFinset, or_assoc]
  have hInTet4_false_iff : ∀ (x : Fin 8) (t : Fin 8 × Fin 8 × Fin 8 × Fin 8),
      inTet4 x t = false ↔ x ∉ zhTetFinset t := by
    intro x t
    rw [Bool.eq_false_iff, ne_eq, hInTet4_iff]
  have hSameTet4_iff : ∀ t₁ t₂ : Fin 8 × Fin 8 × Fin 8 × Fin 8,
      sameTet4 t₁ t₂ = true ↔ zhTetFinset t₁ = zhTetFinset t₂ := by
    intro t₁ t₂
    simp only [sameTet4, List.all_eq_true, List.mem_finRange, beq_iff_eq, true_implies]
    rw [Finset.ext_iff]
    refine forall_congr' fun x => ?_
    rw [← hInTet4_iff x t₁, ← hInTet4_iff x t₂]
    cases inTet4 x t₁ <;> cases inTet4 x t₂ <;> decide

  have hPatToStellarB : ∀ k : Fin 4,
      wtShell12Pattern.all (fun pat =>
        !(inTet4 0 (canonPatTet k pat)) ||
        (stellarTets8 k).any (sameTet4 (canonPatTet k pat))) = true := by decide
  have hPatToStellar : ∀ k : Fin 4, ∀ pat ∈ wtShell12Pattern,
      inTet4 0 (canonPatTet k pat) = true →
      ∃ s ∈ stellarTets8 k, sameTet4 (canonPatTet k pat) s = true := by
    intro k pat hpat h0
    have hall := List.all_eq_true.mp (hPatToStellarB k) pat hpat
    rw [h0] at hall
    exact List.any_eq_true.mp hall
  have hStellarToPatB : ∀ k : Fin 4,
      (stellarTets8 k).all (fun s =>
        wtShell12Pattern.any (fun pat =>
          inTet4 0 (canonPatTet k pat) && sameTet4 s (canonPatTet k pat))) = true := by decide
  have hStellarToPat : ∀ k : Fin 4, ∀ s ∈ stellarTets8 k,
      ∃ pat ∈ wtShell12Pattern,
        inTet4 0 (canonPatTet k pat) = true ∧ sameTet4 s (canonPatTet k pat) = true := by
    intro k s hs
    have hall := List.all_eq_true.mp (hStellarToPatB k) s hs
    rcases List.any_eq_true.mp hall with ⟨pat, hpat, hboth⟩
    exact ⟨pat, hpat, by simpa using hboth⟩
  have hOmitLow4B : ∀ k : Fin 4,
      (stellarTets8 k).all (fun t =>
        (List.finRange 4).any (fun m => !(inTet4 (low4 m) t))) = true := by decide
  have hOmitLow4 : ∀ k : Fin 4, ∀ t ∈ stellarTets8 k,
      ∃ m : Fin 4, inTet4 (low4 m) t = false := by
    intro k t ht
    have hall := List.all_eq_true.mp (hOmitLow4B k) t ht
    rcases List.any_eq_true.mp hall with ⟨m, _, hm⟩
    exact ⟨m, by simpa using hm⟩

  let listCarrier8 : List (Fin 8 × Fin 8 × Fin 8 × Fin 8) → Set (Fin 8 → ℝ) :=
    fun T => {u : Fin 8 → ℝ | ∃ t ∈ T, u ∈ zhSimplexCarrier 8 (zhTetFinset t)}
  let smidCanon8 : Set (Fin 8 → ℝ) :=
    ⋃ m : Fin 4, zhSimplexCarrier 8 ((Finset.univ.erase m).image low4)
  let stdPyrSet : Set R3 :=
    {x : R3 | 0 ≤ x 2 ∧ 0 ≤ 1 + x 0 - x 2 ∧ 0 ≤ 1 + x 1 - x 2 ∧ 0 ≤ 1 - x 0 - x 1 - x 2}
  let posCanon8 : Fin 8 → R3 := fun idx =>
    match idx.val with
    | 0 => BraidClosure.mkR3 0 0 0
    | 1 => BraidClosure.mkR3 2 (-1) 0
    | 2 => BraidClosure.mkR3 (-1) 2 0
    | 3 => BraidClosure.mkR3 (-1) (-1) 0
    | 4 => BraidClosure.mkR3 0 0 1
    | 5 => BraidClosure.mkR3 (-(2 / 3)) (1 / 3) (1 / 3)
    | 6 => BraidClosure.mkR3 (-(5 / 9)) (-(2 / 9)) (4 / 9)
    | _ => BraidClosure.mkR3 (-(11 / 27)) (1 / 27) (16 / 27)
  let linCanon8 : (Fin 8 → ℝ) →ₗ[ℝ] R3 := Fintype.linearCombination ℝ posCanon8
  let baseBary8 : R3 → (Fin 8 → ℝ) := fun x =>
    (x 2) • Pi.single 4 1 +
    ((1 + x 0 - x 2) / 3) • Pi.single 1 1 +
    ((1 + x 1 - x 2) / 3) • Pi.single 2 1 +
    ((1 - x 0 - x 1 - x 2) / 3) • Pi.single 3 1
  let stellarSplit8 : Fin 8 → Fin 8 → Fin 8 → Fin 8 → (Fin 8 → ℝ) → (Fin 8 → ℝ) :=
    fun a b c m u =>
      let μ : ℝ := min (u a) (min (u b) (u c))
      u - μ • Pi.single a 1 - μ • Pi.single b 1 - μ • Pi.single c 1 + (3 * μ) • Pi.single m 1
  let stellarCollapse8 : Fin 8 → Fin 8 → Fin 8 → Fin 8 → (Fin 8 → ℝ) → (Fin 8 → ℝ) :=
    fun a b c m u' =>
      let ν : ℝ := u' m / 3
      u' + ν • Pi.single a 1 + ν • Pi.single b 1 + ν • Pi.single c 1 - (u' m) • Pi.single m 1
  let isCanonPyrBij : List (Fin 8 × Fin 8 × Fin 8 × Fin 8) → (R3 → (Fin 8 → ℝ)) → Prop :=
    fun T Ψ =>
      (∀ x ∈ stdPyrSet, Ψ x ∈ listCarrier8 T ∧ linCanon8 (Ψ x) = x) ∧
      (∀ u ∈ listCarrier8 T, linCanon8 u ∈ stdPyrSet ∧ Ψ (linCanon8 u) = u)

  have hBijBase : isCanonPyrBij baseTets8 baseBary8 := by
    refine ⟨?_, ?_⟩
    · rintro x ⟨hx2, hx0, hx1, hxs⟩
      refine ⟨⟨(4, 1, 2, 3), List.mem_singleton_self _, ?_, ?_, ?_⟩, ?_⟩
      · intro idx
        fin_cases idx <;> simp [baseBary8] <;> linarith
      · rw [Fin.sum_univ_eight]
        simp [baseBary8]
        ring
      · intro idx hnot
        fin_cases idx <;> simp [zhTetFinset] at hnot <;> simp [baseBary8]
      · dsimp [linCanon8, baseBary8]
        rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
          Fintype.linearCombination_apply_single, Fintype.linearCombination_apply_single,
          Fintype.linearCombination_apply_single, Fintype.linearCombination_apply_single,
          one_smul, one_smul, one_smul, one_smul]
        ext i
        fin_cases i <;> simp [posCanon8, BraidClosure.mkR3] <;> ring
    · rintro u ⟨t, ht, hu_nn, hu_sum, hu_supp⟩
      rw [List.mem_singleton] at ht
      subst ht
      have hu0 : u 0 = 0 := hu_supp 0 (by decide)
      have hu5 : u 5 = 0 := hu_supp 5 (by decide)
      have hu6 : u 6 = 0 := hu_supp 6 (by decide)
      have hu7 : u 7 = 0 := hu_supp 7 (by decide)
      have hsum4 : u 1 + u 2 + u 3 + u 4 = 1 := by
        rw [Fin.sum_univ_eight] at hu_sum
        linarith
      have hx0 : (linCanon8 u) 0 = 2 * u 1 - u 2 - u 3 := by
        change (Fintype.linearCombination ℝ posCanon8 u) 0 = _
        rw [Fintype.linearCombination_apply, Fin.sum_univ_eight]
        simp [posCanon8, BraidClosure.mkR3, hu0, hu5, hu6, hu7]
        ring
      have hx1 : (linCanon8 u) 1 = -u 1 + 2 * u 2 - u 3 := by
        change (Fintype.linearCombination ℝ posCanon8 u) 1 = _
        rw [Fintype.linearCombination_apply, Fin.sum_univ_eight]
        simp [posCanon8, BraidClosure.mkR3, hu0, hu5, hu6, hu7]
        ring
      have hx2 : (linCanon8 u) 2 = u 4 := by
        change (Fintype.linearCombination ℝ posCanon8 u) 2 = _
        rw [Fintype.linearCombination_apply, Fin.sum_univ_eight]
        simp [posCanon8, BraidClosure.mkR3, hu0, hu5, hu6, hu7]
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · linarith [hu_nn 4]
      · linarith [hu_nn 1]
      · linarith [hu_nn 2]
      · linarith [hu_nn 3]
      · ext idx
        fin_cases idx <;> simp [baseBary8, hx0, hx1, hx2, hu0, hu5, hu6, hu7] <;> linarith

  have hHalfBall : {x ∈ Metric.ball (0 : R3) (1 / 4) | 0 ≤ x 2} ⊆ stdPyrSet := by
    rintro x ⟨hx_ball, hx2⟩
    rw [Metric.mem_ball, dist_zero_right] at hx_ball
    have hcoord : ∀ i : Fin 3, |x i| < 1 / 4 := by
      intro i
      have hle : |x i| ≤ ‖x‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
      exact lt_of_le_of_lt hle hx_ball
    rcases abs_lt.mp (hcoord 0) with ⟨hx0_lo, hx0_hi⟩
    rcases abs_lt.mp (hcoord 1) with ⟨hx1_lo, hx1_hi⟩
    rcases abs_lt.mp (hcoord 2) with ⟨hx2_lo, hx2_hi⟩
    exact ⟨hx2, by linarith, by linarith, by linarith⟩

  have hZSlice8 : ∀ (k : Fin 4) (u : Fin 8 → ℝ),
      u ∈ listCarrier8 (stellarTets8 k) →
      0 ≤ (linCanon8 u) 2 ∧ ((linCanon8 u) 2 = 0 ↔ u ∈ smidCanon8) := by
    intro k u ⟨t, ht, hu_nn, hu_sum, hu_supp⟩
    have hz_eq : (linCanon8 u) 2 =
        u 4 + (1 / 3 : ℝ) * u 5 + (4 / 9 : ℝ) * u 6 + (16 / 27 : ℝ) * u 7 := by
      change (Fintype.linearCombination ℝ posCanon8 u) 2 = _
      rw [Fintype.linearCombination_apply, Fin.sum_univ_eight]
      simp [posCanon8, BraidClosure.mkR3]
      ring
    have h4 := hu_nn 4; have h5 := hu_nn 5; have h6 := hu_nn 6; have h7 := hu_nn 7
    refine ⟨by linarith, ⟨?_, ?_⟩⟩
    · intro hz0
      have hu4 : u 4 = 0 := by linarith
      have hu5 : u 5 = 0 := by linarith
      have hu6 : u 6 = 0 := by linarith
      have hu7 : u 7 = 0 := by linarith
      obtain ⟨m₀, hm₀_false⟩ := hOmitLow4 k t ht
      have hm₀_not : low4 m₀ ∉ zhTetFinset t := (hInTet4_false_iff (low4 m₀) t).mp hm₀_false
      have hum₀ : u (low4 m₀) = 0 := hu_supp (low4 m₀) hm₀_not
      refine Set.mem_iUnion.mpr ⟨m₀, hu_nn, hu_sum, ?_⟩
      intro idx hidx_not
      by_cases hlt : idx.val < 4
      · let m' : Fin 4 := ⟨idx.val, hlt⟩
        have hidx_eq : idx = low4 m' := by ext; rfl
        by_cases hmeq : m' = m₀
        · rw [hidx_eq, hmeq, hum₀]
        · exfalso
          apply hidx_not
          exact Finset.mem_image.mpr ⟨m', Finset.mem_erase.mpr ⟨hmeq, Finset.mem_univ _⟩, hidx_eq.symm⟩
      · fin_cases idx
        · contradiction
        · contradiction
        · contradiction
        · contradiction
        · exact hu4
        · exact hu5
        · exact hu6
        · exact hu7
    · intro hmem
      rcases Set.mem_iUnion.mp hmem with ⟨m, _, _, hsupp_m⟩
      have hnot_high : ∀ idx : Fin 8, 4 ≤ idx.val → idx ∉ (Finset.univ.erase m).image low4 := by
        intro idx hge h_in
        rcases Finset.mem_image.mp h_in with ⟨m', _, hm'_eq⟩
        have hv : (low4 m').val = idx.val := congrArg Fin.val hm'_eq
        dsimp [low4] at hv
        have := m'.isLt
        omega
      have hu4 : u 4 = 0 := hsupp_m 4 (hnot_high 4 (by decide))
      have hu5 : u 5 = 0 := hsupp_m 5 (hnot_high 5 (by decide))
      have hu6 : u 6 = 0 := hsupp_m 6 (hnot_high 6 (by decide))
      have hu7 : u 7 = 0 := hsupp_m 7 (hnot_high 7 (by decide))
      linarith

  have hStellarStep : ∀ (t_head : Fin 8 × Fin 8 × Fin 8 × Fin 8)
      (T_tail : List (Fin 8 × Fin 8 × Fin 8 × Fin 8))
      (r a b c m : Fin 8) (Ψ : R3 → (Fin 8 → ℝ)),
      validStepB t_head T_tail r a b c m = true →
      (3 : ℝ) • posCanon8 m = posCanon8 a + posCanon8 b + posCanon8 c →
      isCanonPyrBij (t_head :: T_tail) Ψ →
      isCanonPyrBij (stepList r a b c m T_tail) (fun x => stellarSplit8 a b c m (Ψ x)) := by
    intro t_head T_tail r a b c m Ψ hValid hCent hBij
    simp only [validStepB, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, List.all_eq_true,
      hSameTet4_iff, hInTet4_false_iff] at hValid
    rcases hValid with ⟨⟨⟨⟨⟨⟨⟨⟨hab, hac⟩, hbc⟩, hra⟩, hrb⟩, hrc⟩, hHeadSet⟩, hmHead⟩, hTail⟩
    have hm_rabc : m ∉ zhTetFinset (r, a, b, c) := hHeadSet ▸ hmHead
    simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hm_rabc
    have hmr : m ≠ r := hm_rabc.1
    have hma : m ≠ a := hm_rabc.2.1
    have hmb : m ≠ b := hm_rabc.2.2.1
    have hmc : m ≠ c := hm_rabc.2.2.2

    have hSplitLin : ∀ u : Fin 8 → ℝ, linCanon8 (stellarSplit8 a b c m u) = linCanon8 u := by
      intro u
      let μ := min (u a) (min (u b) (u c))
      change linCanon8 (u - μ • Pi.single a 1 - μ • Pi.single b 1 - μ • Pi.single c 1 +
        (3 * μ) • Pi.single m 1) = linCanon8 u
      rw [map_add, map_sub, map_sub, map_sub, map_smul, map_smul, map_smul, map_smul]
      change linCanon8 u - μ • linCanon8 (Pi.single a 1) - μ • linCanon8 (Pi.single b 1) -
        μ • linCanon8 (Pi.single c 1) + (3 * μ) • linCanon8 (Pi.single m 1) = linCanon8 u
      dsimp only [linCanon8]
      rw [Fintype.linearCombination_apply_single, Fintype.linearCombination_apply_single,
        Fintype.linearCombination_apply_single, Fintype.linearCombination_apply_single,
        one_smul, one_smul, one_smul, one_smul]
      have h3m : (3 * μ) • posCanon8 m = μ • posCanon8 a + μ • posCanon8 b + μ • posCanon8 c := by
        rw [mul_comm 3 μ, mul_smul, hCent, smul_add, smul_add]
      rw [h3m]
      abel

    have hCollapseLin : ∀ u' : Fin 8 → ℝ,
        linCanon8 (stellarCollapse8 a b c m u') = linCanon8 u' := by
      intro u'
      let ν := u' m / 3
      change linCanon8 (u' + ν • Pi.single a 1 + ν • Pi.single b 1 + ν • Pi.single c 1 -
        (u' m) • Pi.single m 1) = linCanon8 u'
      rw [map_sub, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
      dsimp only [linCanon8]
      rw [Fintype.linearCombination_apply_single, Fintype.linearCombination_apply_single,
        Fintype.linearCombination_apply_single, Fintype.linearCombination_apply_single,
        one_smul, one_smul, one_smul, one_smul]
      have hνm : ν • posCanon8 a + ν • posCanon8 b + ν • posCanon8 c = (u' m) • posCanon8 m := by
        calc ν • posCanon8 a + ν • posCanon8 b + ν • posCanon8 c
            = ν • (posCanon8 a + posCanon8 b + posCanon8 c) := by rw [smul_add, smul_add]
          _ = ν • ((3 : ℝ) • posCanon8 m) := by rw [← hCent]
          _ = (ν * 3) • posCanon8 m := (mul_smul ν 3 _).symm
          _ = (u' m) • posCanon8 m := by congr 1; dsimp [ν]; ring
      have hassoc :
          Fintype.linearCombination ℝ posCanon8 u' + ν • posCanon8 a + ν • posCanon8 b +
            ν • posCanon8 c - u' m • posCanon8 m =
          Fintype.linearCombination ℝ posCanon8 u' +
            (ν • posCanon8 a + ν • posCanon8 b + ν • posCanon8 c) - u' m • posCanon8 m := by
        abel
      rw [hassoc, hνm]
      abel

    have hSplitEval : ∀ u : Fin 8 → ℝ,
        let μ := min (u a) (min (u b) (u c))
        stellarSplit8 a b c m u a = u a - μ ∧
        stellarSplit8 a b c m u b = u b - μ ∧
        stellarSplit8 a b c m u c = u c - μ ∧
        stellarSplit8 a b c m u m = u m + 3 * μ ∧
        (∀ idx : Fin 8, idx ≠ a → idx ≠ b → idx ≠ c → idx ≠ m →
          stellarSplit8 a b c m u idx = u idx) ∧
        (∑ idx : Fin 8, stellarSplit8 a b c m u idx) = ∑ idx : Fin 8, u idx := by
      intro u μ
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [stellarSplit8, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_eq_same, Pi.single_eq_of_ne hab, Pi.single_eq_of_ne hac,
          Pi.single_eq_of_ne hma.symm]; ring
      · simp only [stellarSplit8, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_eq_same, Pi.single_eq_of_ne hab.symm, Pi.single_eq_of_ne hbc,
          Pi.single_eq_of_ne hmb.symm]; ring
      · simp only [stellarSplit8, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_eq_same, Pi.single_eq_of_ne hac.symm, Pi.single_eq_of_ne hbc.symm,
          Pi.single_eq_of_ne hmc.symm]; ring
      · simp only [stellarSplit8, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_eq_same, Pi.single_eq_of_ne hma, Pi.single_eq_of_ne hmb,
          Pi.single_eq_of_ne hmc]; ring
      · intro idx hia hib hic him
        simp only [stellarSplit8, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_eq_of_ne hia, Pi.single_eq_of_ne hib, Pi.single_eq_of_ne hic,
          Pi.single_eq_of_ne him]; ring
      · simp only [stellarSplit8, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Fintype.sum_pi_single', mul_one]; ring

    have hCollapseEval : ∀ u' : Fin 8 → ℝ,
        let ν := u' m / 3
        stellarCollapse8 a b c m u' a = u' a + ν ∧
        stellarCollapse8 a b c m u' b = u' b + ν ∧
        stellarCollapse8 a b c m u' c = u' c + ν ∧
        stellarCollapse8 a b c m u' m = 0 ∧
        (∀ idx : Fin 8, idx ≠ a → idx ≠ b → idx ≠ c → idx ≠ m →
          stellarCollapse8 a b c m u' idx = u' idx) ∧
        (∑ idx : Fin 8, stellarCollapse8 a b c m u' idx) = ∑ idx : Fin 8, u' idx := by
      intro u' ν
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [stellarCollapse8, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_eq_same, Pi.single_eq_of_ne hab, Pi.single_eq_of_ne hac,
          Pi.single_eq_of_ne hma.symm]; ring
      · simp only [stellarCollapse8, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_eq_same, Pi.single_eq_of_ne hab.symm, Pi.single_eq_of_ne hbc,
          Pi.single_eq_of_ne hmb.symm]; ring
      · simp only [stellarCollapse8, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_eq_same, Pi.single_eq_of_ne hac.symm, Pi.single_eq_of_ne hbc.symm,
          Pi.single_eq_of_ne hmc.symm]; ring
      · simp only [stellarCollapse8, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_eq_same, Pi.single_eq_of_ne hma, Pi.single_eq_of_ne hmb,
          Pi.single_eq_of_ne hmc]; ring
      · intro idx hia hib hic him
        simp only [stellarCollapse8, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_eq_of_ne hia, Pi.single_eq_of_ne hib, Pi.single_eq_of_ne hic,
          Pi.single_eq_of_ne him]; ring
      · simp only [stellarCollapse8, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Fintype.sum_pi_single', mul_one]; ring

    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨⟨t, ht, hu_nn, hu_sum, hu_supp⟩, hLin_u⟩ := hBij.1 x hx
      let u := Ψ x
      let μ := min (u a) (min (u b) (u c))
      obtain ⟨he_a, he_b, he_c, he_m, he_oth, he_sum⟩ := hSplitEval u
      have hμ_nn : 0 ≤ μ := le_min (hu_nn a) (le_min (hu_nn b) (hu_nn c))
      have hμ_le_a : μ ≤ u a := min_le_left _ _
      have hμ_le_b : μ ≤ u b := le_trans (min_le_right _ _) (min_le_left _ _)
      have hμ_le_c : μ ≤ u c := le_trans (min_le_right _ _) (min_le_right _ _)
      have hum_zero : u m = 0 := by
        rcases List.mem_cons.mp ht with rfl | ht_tail
        · exact hu_supp m hmHead
        · exact hu_supp m (hTail t ht_tail).1
      have hu'_nn : ∀ idx : Fin 8, 0 ≤ stellarSplit8 a b c m u idx := by
        intro idx
        by_cases hia : idx = a
        · rw [hia, he_a]; linarith
        · by_cases hib : idx = b
          · rw [hib, he_b]; linarith
          · by_cases hic : idx = c
            · rw [hic, he_c]; linarith
            · by_cases him : idx = m
              · rw [him, he_m, hum_zero]; linarith
              · rw [he_oth idx hia hib hic him]; exact hu_nn idx
      have hu'_sum : (∑ idx : Fin 8, stellarSplit8 a b c m u idx) = 1 := by
        rw [he_sum]; exact hu_sum
      refine ⟨?_, by rw [hSplitLin u, hLin_u]⟩
      change stellarSplit8 a b c m u ∈ listCarrier8 (stepList r a b c m T_tail)
      rcases List.mem_cons.mp ht with rfl | ht_tail
      · have hu'_out5 : ∀ idx : Fin 8,
            idx ≠ r → idx ≠ a → idx ≠ b → idx ≠ c → idx ≠ m →
            stellarSplit8 a b c m u idx = 0 := by
          intro idx hir hia hib hic him
          rw [he_oth idx hia hib hic him]
          apply hu_supp idx
          rw [hHeadSet]
          simp [zhTetFinset, hir, hia, hib, hic]
        rcases min_choice (u a) (min (u b) (u c)) with hμa | hμbc
        · refine ⟨(r, m, b, c), List.mem_cons_self, hu'_nn, hu'_sum, ?_⟩
          intro idx hnot
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          rcases hnot with ⟨hir, him, hib, hic⟩
          by_cases hia : idx = a
          · rw [hia, he_a, hμa, sub_self]
          · exact hu'_out5 idx hir hia hib hic him
        · rcases min_choice (u b) (u c) with hμb | hμc
          · refine ⟨(r, a, m, c), List.mem_cons_of_mem _ List.mem_cons_self, hu'_nn, hu'_sum, ?_⟩
            intro idx hnot
            simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            rcases hnot with ⟨hir, hia, him, hic⟩
            by_cases hib : idx = b
            · rw [hib, he_b, hμbc, hμb, sub_self]
            · exact hu'_out5 idx hir hia hib hic him
          · refine ⟨(r, a, b, m),
              List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
              hu'_nn, hu'_sum, ?_⟩
            intro idx hnot
            simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            rcases hnot with ⟨hir, hia, hib, him⟩
            by_cases hic : idx = c
            · rw [hic, he_c, hμbc, hμc, sub_self]
            · exact hu'_out5 idx hir hia hib hic him
      · have hnot_abc := (hTail t ht_tail).2
        have hμ0 : μ = 0 := by
          by_cases ha_in : a ∈ zhTetFinset t
          · by_cases hb_in : b ∈ zhTetFinset t
            · by_cases hc_in : c ∈ zhTetFinset t
              · exfalso
                rw [(hInTet4_iff a t).mpr ha_in, (hInTet4_iff b t).mpr hb_in,
                  (hInTet4_iff c t).mpr hc_in] at hnot_abc
                exact Bool.noConfusion hnot_abc
              · have huc : u c = 0 := hu_supp c hc_in
                linarith
            · have hub : u b = 0 := hu_supp b hb_in
              linarith
          · have hua : u a = 0 := hu_supp a ha_in
            linarith
        have hu'_eq_u : stellarSplit8 a b c m u = u := by
          ext idx
          dsimp only [stellarSplit8]
          have hμ_unfold : min (u a) (min (u b) (u c)) = 0 := hμ0
          rw [hμ_unfold]
          simp
        rw [hu'_eq_u]
        exact ⟨t, List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht_tail)),
          hu_nn, hu_sum, hu_supp⟩
    · rintro u' ⟨t', ht', hu'_nn, hu'_sum, hu'_supp⟩
      let u := stellarCollapse8 a b c m u'
      let ν := u' m / 3
      obtain ⟨hc_a, hc_b, hc_c, hc_m, hc_oth, hc_sum⟩ := hCollapseEval u'
      have hν_nn : 0 ≤ ν := by dsimp [ν]; linarith [hu'_nn m]
      have hu_nn : ∀ idx : Fin 8, 0 ≤ u idx := by
        intro idx
        by_cases hia : idx = a
        · rw [hia]; dsimp [u]; rw [hc_a]; linarith [hu'_nn a, hu'_nn m]
        · by_cases hib : idx = b
          · rw [hib]; dsimp [u]; rw [hc_b]; linarith [hu'_nn b, hu'_nn m]
          · by_cases hic : idx = c
            · rw [hic]; dsimp [u]; rw [hc_c]; linarith [hu'_nn c, hu'_nn m]
            · by_cases him : idx = m
              · rw [him]; dsimp [u]; rw [hc_m]
              · dsimp [u]; rw [hc_oth idx hia hib hic him]; exact hu'_nn idx
      have hu_sum : (∑ idx : Fin 8, u idx) = 1 := by
        dsimp [u]; rw [hc_sum]; exact hu'_sum

      have hu_in_head : (∀ idx : Fin 8,
          idx ≠ r → idx ≠ a → idx ≠ b → idx ≠ c → idx ≠ m → u' idx = 0) →
          u ∈ listCarrier8 (t_head :: T_tail) := by
        intro hout5
        refine ⟨t_head, List.mem_cons_self, hu_nn, hu_sum, ?_⟩
        intro idx hnot
        rw [hHeadSet] at hnot
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        rcases hnot with ⟨hir, hia, hib, hic⟩
        by_cases him : idx = m
        · rw [him]; exact hc_m
        · dsimp [u]; rw [hc_oth idx hia hib hic him]; exact hout5 idx hir hia hib hic him

      have hCarrier_and_zero :
          u ∈ listCarrier8 (t_head :: T_tail) ∧ (u' a = 0 ∨ u' b = 0 ∨ u' c = 0) := by
        dsimp [stepList] at ht'
        rcases List.mem_cons.mp ht' with rfl | ht'1
        · refine ⟨hu_in_head fun idx hir _ hib hic him =>
            hu'_supp idx (by simp [zhTetFinset, hir, him, hib, hic]), Or.inl ?_⟩
          exact hu'_supp a (by simp [zhTetFinset, hra.symm, hma.symm, hab, hac])
        · rcases List.mem_cons.mp ht'1 with rfl | ht'2
          · refine ⟨hu_in_head fun idx hir hia _ hic him =>
              hu'_supp idx (by simp [zhTetFinset, hir, hia, him, hic]), Or.inr (Or.inl ?_)⟩
            exact hu'_supp b (by simp [zhTetFinset, hrb.symm, hab.symm, hmb.symm, hbc])
          · rcases List.mem_cons.mp ht'2 with rfl | ht'_tail
            · refine ⟨hu_in_head fun idx hir hia hib _ him =>
                hu'_supp idx (by simp [zhTetFinset, hir, hia, hib, him]), Or.inr (Or.inr ?_)⟩
              exact hu'_supp c (by simp [zhTetFinset, hrc.symm, hac.symm, hbc.symm, hmc.symm])
            · have hu'm0 : u' m = 0 := hu'_supp m (hTail t' ht'_tail).1
              have hu_eq_u' : u = u' := by
                ext idx
                dsimp [u, stellarCollapse8]
                rw [hu'm0]
                norm_num
              refine ⟨?_, ?_⟩
              · rw [hu_eq_u']
                exact ⟨t', List.mem_cons_of_mem _ ht'_tail, hu'_nn, hu'_sum, hu'_supp⟩
              · have hnot_abc := (hTail t' ht'_tail).2
                by_cases ha_in : a ∈ zhTetFinset t'
                · by_cases hb_in : b ∈ zhTetFinset t'
                  · by_cases hc_in : c ∈ zhTetFinset t'
                    · exfalso
                      rw [(hInTet4_iff a t').mpr ha_in, (hInTet4_iff b t').mpr hb_in,
                        (hInTet4_iff c t').mpr hc_in] at hnot_abc
                      exact Bool.noConfusion hnot_abc
                    · exact Or.inr (Or.inr (hu'_supp c hc_in))
                  · exact Or.inr (Or.inl (hu'_supp b hb_in))
                · exact Or.inl (hu'_supp a ha_in)

      obtain ⟨hu_mem, hzero_abc⟩ := hCarrier_and_zero
      have hmin_eq : min (u a) (min (u b) (u c)) = ν := by
        have hle_min : ν ≤ min (u a) (min (u b) (u c)) := by
          refine le_min ?_ (le_min ?_ ?_)
          · dsimp [u, ν]; rw [hc_a]; linarith [hu'_nn a]
          · dsimp [u, ν]; rw [hc_b]; linarith [hu'_nn b]
          · dsimp [u, ν]; rw [hc_c]; linarith [hu'_nn c]
        have hmin_le : min (u a) (min (u b) (u c)) ≤ ν := by
          rcases hzero_abc with hua0 | hub0 | huc0
          · refine le_trans (min_le_left _ _) ?_
            dsimp [u, ν]; rw [hc_a, hua0, zero_add]
          · refine le_trans (min_le_right _ _) (le_trans (min_le_left _ _) ?_)
            dsimp [u, ν]; rw [hc_b, hub0, zero_add]
          · refine le_trans (min_le_right _ _) (le_trans (min_le_right _ _) ?_)
            dsimp [u, ν]; rw [hc_c, huc0, zero_add]
        exact le_antisymm hmin_le hle_min

      have hSplitCollapse : stellarSplit8 a b c m u = u' := by
        ext idx
        dsimp only [stellarSplit8]
        rw [hmin_eq]
        dsimp only [u, stellarCollapse8, ν]
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring

      obtain ⟨hLin_in, hΨ_u⟩ := hBij.2 u hu_mem
      have hLin_eq : linCanon8 u = linCanon8 u' := hCollapseLin u'
      refine ⟨hLin_eq ▸ hLin_in, ?_⟩
      dsimp only
      rw [← hLin_eq, hΨ_u, hSplitCollapse]

  have hBij0 : isCanonPyrBij tets0 (fun x => stellarSplit8 1 2 3 0 (baseBary8 x)) := by
    refine hStellarStep (4, 1, 2, 3) [] 4 1 2 3 0 baseBary8 (by decide) ?_ hBijBase
    ext i; fin_cases i <;> simp [posCanon8, BraidClosure.mkR3] <;> ring
  let Ψ0 : R3 → (Fin 8 → ℝ) := fun x => stellarSplit8 1 2 3 0 (baseBary8 x)
  have hBij1 : isCanonPyrBij tets1 (fun x => stellarSplit8 2 4 3 5 (Ψ0 x)) := by
    refine hStellarStep (4, 0, 2, 3) [(4, 1, 0, 3), (4, 1, 2, 0)] 0 2 4 3 5 Ψ0 (by decide) ?_ hBij0
    ext i; fin_cases i <;> simp [posCanon8, BraidClosure.mkR3] <;> ring
  let Ψ1 : R3 → (Fin 8 → ℝ) := fun x => stellarSplit8 2 4 3 5 (Ψ0 x)
  have hBij2 : isCanonPyrBij tets2 (fun x => stellarSplit8 3 5 4 6 (Ψ1 x)) := by
    refine hStellarStep (0, 5, 4, 3) tets1.tail 0 3 5 4 6 Ψ1 (by decide) ?_ hBij1
    ext i; fin_cases i <;> simp [posCanon8, BraidClosure.mkR3] <;> ring
  let Ψ2 : R3 → (Fin 8 → ℝ) := fun x => stellarSplit8 3 5 4 6 (Ψ1 x)
  have hBij3 : isCanonPyrBij tets3 (fun x => stellarSplit8 6 5 4 7 (Ψ2 x)) := by
    refine hStellarStep (0, 6, 5, 4) tets2.tail 0 6 5 4 7 Ψ2 (by decide) ?_ hBij2
    ext i; fin_cases i <;> simp [posCanon8, BraidClosure.mkR3] <;> ring

  intro k
  have hExBij_k : ∃ Ψ_k : R3 → (Fin 8 → ℝ), isCanonPyrBij (stellarTets8 k) Ψ_k := by
    fin_cases k
    · exact ⟨Ψ0, hBij0⟩
    · exact ⟨Ψ1, hBij1⟩
    · exact ⟨Ψ2, hBij2⟩
    · exact ⟨fun x => stellarSplit8 6 5 4 7 (Ψ2 x), hBij3⟩
  obtain ⟨Ψ_k, hBij_k⟩ := hExBij_k

  let emb : Fin 8 → Fin K.n := fun idx =>
    if h : idx.val < 4 then v_r2 (perm4 k ⟨idx.val, h⟩)
    else v_r3' ⟨idx.val - 4, by omega⟩
  let π : (Fin K.n → ℝ) →ₗ[ℝ] (Fin 8 → ℝ) :=
    { toFun := fun w idx => w (emb idx)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let push : (Fin 8 → ℝ) → (Fin K.n → ℝ) := fun u =>
    ∑ idx : Fin 8, u idx • Pi.single (emb idx) (1 : ℝ)

  have hEmbLow : ∀ m : Fin 4, emb (low4 m) = v_r2 (perm4 k m) := by
    intro m
    simp only [emb, low4, m.isLt, ↓reduceDIte]
  have hEmbHigh : ∀ j : Fin 4, emb (high4 j) = v_r3' j := by
    intro j
    have hnot : ¬ (4 + j.val < 4) := by omega
    simp only [emb, high4, hnot, ↓reduceDIte]
    congr 1
    ext
    dsimp
    omega
  have hEmb0 : emb 0 = v_r2 k := by
    have h0 : (0 : Fin 8) = low4 0 := rfl
    rw [h0, hEmbLow 0, hPermZero k]

  have hInjEmb : Function.Injective emb := by
    intro x₁ x₂ hEq
    dsimp [emb] at hEq
    by_cases hx₁ : x₁.val < 4
    · simp only [hx₁, ↓reduceDIte] at hEq
      by_cases hx₂ : x₂.val < 4
      · simp only [hx₂, ↓reduceDIte] at hEq
        have hp := hInj2 hEq
        have hinv := congrArg (perm4Inv k) hp
        rw [hPermLeft, hPermLeft] at hinv
        exact Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) hinv)
      · simp only [hx₂, ↓reduceDIte] at hEq
        exact False.elim (hDisj _ _ hEq)
    · simp only [hx₁, ↓reduceDIte] at hEq
      by_cases hx₂ : x₂.val < 4
      · simp only [hx₂, ↓reduceDIte] at hEq
        exact False.elim (hDisj _ _ hEq.symm)
      · simp only [hx₂, ↓reduceDIte] at hEq
        have hj := congrArg Fin.val (hInj3 hEq)
        dsimp at hj
        exact Fin.ext (by omega)

  have hPushApplyEmb : ∀ (u : Fin 8 → ℝ) (j : Fin 8), push u (emb j) = u j := by
    intro u j
    simp only [push, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, hInjEmb.eq_iff]
    simp

  have hπPush : ∀ u : Fin 8 → ℝ, π (push u) = u := by
    intro u; ext j; exact hPushApplyEmb u j

  have hInjPush : Function.Injective push :=
    Function.LeftInverse.injective hπPush

  have hPushSum : ∀ u : Fin 8 → ℝ, (∑ q : Fin K.n, push u q) = ∑ idx : Fin 8, u idx := by
    intro u
    have h1 : ∀ q : Fin K.n,
        push u q = ∑ idx : Fin 8, u idx * (Pi.single (emb idx) (1 : ℝ) : Fin K.n → ℝ) q := by
      intro q
      simp only [push, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [← Finset.mul_sum, Fintype.sum_pi_single']
    simp

  have hSimpPush : ∀ s : Finset (Fin 8),
      push '' zhSimplexCarrier 8 s = zhSimplexCarrier K.n (s.image emb) := by
    intro s
    ext w
    constructor
    · rintro ⟨u, ⟨hu_nn, hu_sum, hu_supp⟩, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · intro q
        simp only [push, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_nonneg fun idx _ => mul_nonneg (hu_nn idx) ?_
        by_cases h : q = emb idx <;> simp [h]
      · rw [hPushSum u, hu_sum]
      · intro q hq_not
        simp only [push, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_eq_zero fun idx _ => ?_
        by_cases hidx : idx ∈ s
        · have hne : q ≠ emb idx := fun h => hq_not (h ▸ Finset.mem_image_of_mem emb hidx)
          simp [hne]
        · rw [hu_supp idx hidx, zero_mul]
    · rintro ⟨hw_nn, hw_sum, hw_supp⟩
      have hPushπw : push (π w) = w := by
        ext q
        by_cases hex : ∃ j : Fin 8, emb j = q
        · rcases hex with ⟨j, rfl⟩
          exact hPushApplyEmb (π w) j
        · have hex' : ∀ j : Fin 8, emb j ≠ q := fun j hj => hex ⟨j, hj⟩
          have hq_not : q ∉ s.image emb := by
            intro hmem
            rcases Finset.mem_image.mp hmem with ⟨j, _, hj_eq⟩
            exact hex' j hj_eq
          rw [hw_supp q hq_not]
          simp only [push, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_eq_zero fun idx _ => ?_
          have hne : q ≠ emb idx := (hex' idx).symm
          simp [hne]
      refine ⟨π w, ⟨?_, ?_, ?_⟩, hPushπw⟩
      · intro idx; exact hw_nn (emb idx)
      · rw [← hPushSum (π w), hPushπw, hw_sum]
      · intro idx hidx_not
        refine hw_supp (emb idx) ?_
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨idx', hidx'_s, hEq⟩
        exact hidx_not (hInjEmb hEq ▸ hidx'_s)

  have hSmidEq : S_mid = push '' smidCanon8 := by
    dsimp only [S_mid, smidCanon8]
    rw [Set.image_iUnion]
    have hFaceEq : ∀ m : Fin 4,
        ((Finset.univ.erase m).image low4).image emb =
          (Finset.univ.erase (perm4 k m)).image v_r2 := by
      intro m
      ext q
      simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨x, ⟨m', hm'_ne, rfl⟩, rfl⟩
        rw [hEmbLow m']
        refine ⟨perm4 k m', ?_, rfl⟩
        intro hp
        have := congrArg (perm4Inv k) hp
        rw [hPermLeft, hPermLeft] at this
        exact hm'_ne this
      · rintro ⟨i, hi_ne, rfl⟩
        refine ⟨low4 (perm4Inv k i), ⟨perm4Inv k i, ?_, rfl⟩, ?_⟩
        · intro hinv_eq
          exact hi_ne (by rw [← hPermRight k i, hinv_eq])
        · rw [hEmbLow, hPermRight]
    ext w
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hwi⟩
      refine ⟨perm4Inv k i, ?_⟩
      rw [hSimpPush, hFaceEq, hPermRight]
      exact hwi
    · rintro ⟨m, hwm⟩
      refine ⟨perm4 k m, ?_⟩
      rw [hSimpPush, hFaceEq] at hwm
      exact hwm

  have hEmbSlot : ∀ (j : Fin 4) (b : Bool),
      emb (canonSlot k j b) = if b then v_r2 j else v_r3' j := by
    intro j b
    cases b
    · dsimp [canonSlot]; exact hEmbHigh j
    · dsimp [canonSlot]; rw [hEmbLow, hPermRight]

  have hTetImage : ∀ s : Fin 8 × Fin 8 × Fin 8 × Fin 8,
      (zhTetFinset s).image emb = zhTetFinset (emb s.1, emb s.2.1, emb s.2.2.1, emb s.2.2.2) := by
    intro s
    simp [zhTetFinset]

  have hStarEq : K.closedStar (v_r2 k) = push '' listCarrier8 (stellarTets8 k) := by
    ext w
    constructor
    · rintro ⟨t, ht, hvk_in, hwt⟩
      obtain ⟨pat, hpat, hpat_eq⟩ := hOnlyPat t ht ⟨k, hvk_in⟩
      let ctet := canonPatTet k pat
      have ht_emb : t = (emb ctet.1, emb ctet.2.1, emb ctet.2.2.1, emb ctet.2.2.2) := by
        rw [hpat_eq]
        dsimp [ctet, canonPatTet]
        rw [hEmbSlot, hEmbSlot, hEmbSlot, hEmbSlot]
      have hFinset_t : zhTetFinset t = (zhTetFinset ctet).image emb := by
        rw [ht_emb, hTetImage]
      have h0_in : (0 : Fin 8) ∈ zhTetFinset ctet := by
        rw [← hEmb0, hFinset_t] at hvk_in
        rcases Finset.mem_image.mp hvk_in with ⟨idx, hidx, hEq⟩
        exact hInjEmb hEq ▸ hidx
      obtain ⟨s, hs_mem, hsame⟩ := hPatToStellar k pat hpat ((hInTet4_iff 0 ctet).mpr h0_in)
      have hSet_eq : zhTetFinset ctet = zhTetFinset s := (hSameTet4_iff ctet s).mp hsame
      rw [hFinset_t, hSet_eq, ← hSimpPush (zhTetFinset s)] at hwt
      rcases hwt with ⟨u, hus, rfl⟩
      exact ⟨u, ⟨s, hs_mem, hus⟩, rfl⟩
    · rintro ⟨u, ⟨s, hs_mem, hus⟩, rfl⟩
      obtain ⟨pat, hpat, h0_bool, hsame⟩ := hStellarToPat k s hs_mem
      let ctet := canonPatTet k pat
      have hSet_eq : zhTetFinset s = zhTetFinset ctet := (hSameTet4_iff s ctet).mp hsame
      let t_pat := (emb ctet.1, emb ctet.2.1, emb ctet.2.2.1, emb ctet.2.2.2)
      have ht_pat_mem : t_pat ∈ K.tets := by
        have hmem := hHasPat pat hpat
        dsimp only at hmem
        dsimp only [t_pat, ctet, canonPatTet]
        rw [hEmbSlot, hEmbSlot, hEmbSlot, hEmbSlot]
        exact hmem
      have hvk_in : v_r2 k ∈ zhTetFinset t_pat := by
        rw [← hTetImage, ← hEmb0]
        exact Finset.mem_image_of_mem emb ((hInTet4_iff 0 ctet).mp h0_bool)
      have hw_simp : push u ∈ zhSimplexCarrier K.n (zhTetFinset t_pat) := by
        rw [← hTetImage, ← hSet_eq, ← hSimpPush (zhTetFinset s)]
        exact ⟨u, hus, rfl⟩
      exact ⟨t_pat, ht_pat_mem, hvk_in, hw_simp⟩

  let L_k : (Fin K.n → ℝ) →ₗ[ℝ] R3 := linCanon8.comp π
  refine ⟨L_k, ?_, ?_, ?_, ?_⟩
  · have hπ0 : π (Pi.single (v_r2 k) 1) = Pi.single (0 : Fin 8) 1 := by
      ext idx
      dsimp [π]
      rw [← hEmb0]
      simp only [Pi.single_apply, hInjEmb.eq_iff]
    change linCanon8 (π (Pi.single (v_r2 k) 1)) = 0
    rw [hπ0]
    dsimp [linCanon8]
    rw [Fintype.linearCombination_apply_single, one_smul]
    ext i; fin_cases i <;> simp [posCanon8, BraidClosure.mkR3]
  · intro w₁ hw₁ w₂ hw₂ hEq
    rw [hStarEq] at hw₁ hw₂
    rcases hw₁ with ⟨u₁, hu₁, rfl⟩
    rcases hw₂ with ⟨u₂, hu₂, rfl⟩
    change linCanon8 (π (push u₁)) = linCanon8 (π (push u₂)) at hEq
    rw [hπPush u₁, hπPush u₂] at hEq
    have hu₁_eq : Ψ_k (linCanon8 u₁) = u₁ := (hBij_k.2 u₁ hu₁).2
    have hu₂_eq : Ψ_k (linCanon8 u₂) = u₂ := (hBij_k.2 u₂ hu₂).2
    rw [← hu₁_eq, hEq, hu₂_eq]
  · intro w hw
    rw [hStarEq] at hw
    rcases hw with ⟨u, hu, rfl⟩
    change 0 ≤ (linCanon8 (π (push u))) 2 ∧ ((linCanon8 (π (push u))) 2 = 0 ↔ push u ∈ S_mid)
    rw [hπPush u]
    obtain ⟨hz_nn, hz_iff⟩ := hZSlice8 k u hu
    refine ⟨hz_nn, hz_iff.trans ?_⟩
    rw [hSmidEq]
    exact ⟨fun hm => ⟨u, hm, rfl⟩, fun ⟨u', hu', hEq⟩ => hInjPush hEq ▸ hu'⟩
  · intro x hx
    have hx_pyr : x ∈ stdPyrSet := hHalfBall hx
    obtain ⟨hu_mem, hLin_eq⟩ := hBij_k.1 x hx_pyr
    refine ⟨push (Ψ_k x), ?_, ?_⟩
    · rw [hStarEq]
      exact ⟨Ψ_k x, hu_mem, rfl⟩
    · change linCanon8 (π (push (Ψ_k x))) = x
      rw [hπPush (Ψ_k x), hLin_eq]


theorem meridional_handle_excision_outer_manifold : ∀ (W₁₁ M₂_ext : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₂_ext : (Fin M₂_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (T_mer S_mid₂ : Set (Fin M₂_ext.n → ℝ))
      (v_r2₂ v_r3₂ : Fin 4 → Fin M₂_ext.n)
      (E_Δ : R3 → (Fin M₂_ext.n → ℝ))
      (r₂ r₃ : ℝ),
      3 / 8 < r₂ →
      r₂ < r₃ →
      r₃ < 1 / 2 →
      IsZHOrientablePLMan3 W₁₁ →
      t₀ ∈ W₁₁.tets →
      IsZHOrientablePLMan3 M₂_ext →
      IsPreconnected M₂_ext.carrier →
      Set.InjOn ι₂_ext M₂_ext.carrier →
      ι₂_ext '' M₂_ext.carrier ⊆ W₁₁.carrier →
      Disjoint (ι₂_ext '' M₂_ext.carrier) (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r₂) →
      Disjoint (ι₂_ext '' T_mer) (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r₃) →
      IsClosed T_mer →
      IsClosed S_mid₂ →
      Disjoint T_mer S_mid₂ →
      M₂_ext.bdryCarrier = T_mer ∪ S_mid₂ →
      wtHasOuterShell12 W₁₁ M₂_ext t₀ ι₂_ext S_mid₂ r₂ r₃ v_r2₂ v_r3₂ →
      IsZHChartPAOn (closedCube3 1) E_Δ →
      Set.InjOn E_Δ (closedCube3 1) →
      E_Δ '' closedCube3 1 ⊆ M₂_ext.carrier →
      (∀ u ∈ closedCube3 1, E_Δ u ∈ M₂_ext.bdryCarrier ↔ max (|u 0|) (|u 1|) = 1) →
      (∀ u ∈ closedCube3 1, max (|u 0|) (|u 1|) = 1 → E_Δ u ∈ T_mer) →
      ∃ (r'_3 : ℝ)
        (M₃_ext : ZHCombMan3)
        (ι₃_ext : (Fin M₃_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (S_bdry₃_ext S_mid₃ : Set (Fin M₃_ext.n → ℝ))
        (v_r2₃ v_r3'₃ : Fin 4 → Fin M₃_ext.n)
        (f_plus_neg_ext f_plus_pos_ext : Finset (Fin M₃_ext.n))
        (U_neg₀ U_neg₁ U_neg₂ U_pos₀ U_pos₁ U_pos₂ : R3),
        r₂ < r'_3 ∧
        r'_3 < r₃ ∧
        IsZHOrientablePLMan3 M₃_ext ∧
        Set.InjOn ι₃_ext M₃_ext.carrier ∧
        ι₃_ext '' M₃_ext.carrier =
          ι₂_ext '' (M₂_ext.carrier \ (E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| < 1 / 2})) ∧
        IsClosed S_bdry₃_ext ∧
        IsClosed S_mid₃ ∧
        Disjoint S_bdry₃_ext S_mid₃ ∧
        M₃_ext.bdryCarrier = S_bdry₃_ext ∪ S_mid₃ ∧
        wtHasOuterShell12 W₁₁ M₃_ext t₀ ι₃_ext S_mid₃ r₂ r'_3 v_r2₃ v_r3'₃ ∧
        ι₃_ext '' S_bdry₃_ext =
          (ι₂_ext '' (T_mer \ (E_Δ '' {u : R3 | max (|u 0|) (|u 1|) = 1 ∧ |u 2| < 1 / 2}))) ∪
            (ι₂_ext '' (E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| = 1 / 2})) ∧
        M₃_ext.isBdryFace f_plus_neg_ext ∧
        zhSimplexCarrier M₃_ext.n f_plus_neg_ext ⊆ S_bdry₃_ext ∧
        (∀ k : Fin 3,
          let U := ![U_neg₀, U_neg₁, U_neg₂] k
          |U 0| < 1 ∧ |U 1| < 1 ∧ U 2 = -(1 / 2 : ℝ)) ∧
        det2D (U_neg₁ 0 - U_neg₀ 0, U_neg₁ 1 - U_neg₀ 1)
          (U_neg₂ 0 - U_neg₀ 0, U_neg₂ 1 - U_neg₀ 1) ≠ 0 ∧
        ι₃_ext '' zhSimplexCarrier M₃_ext.n f_plus_neg_ext =
          (ι₂_ext ∘ E_Δ) '' convexHull ℝ {U_neg₀, U_neg₁, U_neg₂} ∧
        (∃ A_fn : R3 →ᵃ[ℝ] (Fin M₃_ext.n → ℝ),
          ∀ u ∈ convexHull ℝ {U_neg₀, U_neg₁, U_neg₂},
            A_fn u ∈ zhSimplexCarrier M₃_ext.n f_plus_neg_ext ∧
            ι₃_ext (A_fn u) = ι₂_ext (E_Δ u)) ∧
        M₃_ext.isBdryFace f_plus_pos_ext ∧
        zhSimplexCarrier M₃_ext.n f_plus_pos_ext ⊆ S_bdry₃_ext ∧
        (∀ k : Fin 3,
          let U := ![U_pos₀, U_pos₁, U_pos₂] k
          |U 0| < 1 ∧ |U 1| < 1 ∧ U 2 = (1 / 2 : ℝ)) ∧
        det2D (U_pos₁ 0 - U_pos₀ 0, U_pos₁ 1 - U_pos₀ 1)
          (U_pos₂ 0 - U_pos₀ 0, U_pos₂ 1 - U_pos₀ 1) ≠ 0 ∧
        ι₃_ext '' zhSimplexCarrier M₃_ext.n f_plus_pos_ext =
          (ι₂_ext ∘ E_Δ) '' convexHull ℝ {U_pos₀, U_pos₁, U_pos₂} ∧
        (∃ A_fp : R3 →ᵃ[ℝ] (Fin M₃_ext.n → ℝ),
          ∀ u ∈ convexHull ℝ {U_pos₀, U_pos₁, U_pos₂},
            A_fp u ∈ zhSimplexCarrier M₃_ext.n f_plus_pos_ext ∧
            ι₃_ext (A_fp u) = ι₂_ext (E_Δ u)) :=
by
  classical
  intro W₁₁ M₂_ext t₀ ι₂_ext T_mer S_mid₂ v_r2₂ v_r3₂ E_Δ r₂ r₃
    hr₂_gt hr₂_lt_r₃ hr₃_lt hMan_W ht₀
    hMan_M2ext hPre_M2ext hInj_ι2ext hM2_sub_W hDisj_M2ext_r2 hDisj_Tmer_r3
    hCl_Tmer hCl_Smid2 hDisj_TmerS2 hBdry_M2ext hOuterShell2
    hEΔ_pa hEΔ_inj hEΔ_sub hEΔ_bdry hEΔ_rim

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hFin3 : ∀ {P : Fin 3 → Prop}, P 0 → P 1 → P 2 → ∀ i : Fin 3, P i := by
    intro P h0 h1 h2 i; fin_cases i <;> assumption

  
  have hBuildRef :
      ∀ (M : ZHCombMan3)
        (T₀ : List (Fin M.n × Fin M.n × Fin M.n × Fin M.n))
        (C₀ : Set (Fin M.n → ℝ))
        (φ_star : Fin M.n → (Fin M.n → ℝ) → R3)
        (cells_vt : Fin M.n → (Fin M.n × Fin M.n × Fin M.n × Fin M.n) → List PolyCell3)
        (δ_mesh : ℝ),
        ZHClopenStarChartSpec M T₀ C₀ φ_star cells_vt →
        0 < δ_mesh →
        ZHRefLocalGlueSpec M T₀ φ_star cells_vt δ_mesh ∧
        ZHRawStarRefinementSpec M C₀ δ_mesh (zhRefBuildRaw M T₀ φ_star cells_vt δ_mesh) := by
    intro M T₀ C₀ φ_star cells_vt δ_mesh hSpec hδ
    have hGlue := zh_ref_local_chambers_and_bary_glue
      arrangement_face_poset_barycenters_and_carrier_bij M T₀ C₀ φ_star cells_vt δ_mesh hSpec hδ
    obtain ⟨hNe, hNod, hCard4, hVcov, hInjB, hImgB, hMesh⟩ :=
      zh_ref_tets_carrier_bij_and_mesh
        arrangement_face_poset_barycenters_and_carrier_bij
        M T₀ C₀ φ_star cells_vt δ_mesh hSpec hδ hGlue
    have hOri := zh_ref_coherent_face_orientation
      arrangement_face_poset_barycenters_and_carrier_bij
      M T₀ C₀ φ_star cells_vt δ_mesh hSpec hδ hGlue hNod
    have hStars := zh_ref_star_chart_affinity_and_balls
      arrangement_face_poset_barycenters_and_carrier_bij
      M T₀ C₀ φ_star cells_vt δ_mesh hSpec hδ hGlue hVcov hInjB hImgB
    exact ⟨hGlue, hNe, hNod, hCard4, hVcov, hOri, hInjB, hImgB, hMesh, hStars⟩

  
  obtain ⟨α_gap, d_buf, cells_E', hPrep⟩ :=
    mhe_handle_rel_open_and_cap_pyramid_cells pa_open_image_and_sub_partition
      W₁₁ M₂_ext t₀ ι₂_ext T_mer S_mid₂ v_r2₂ v_r3₂ E_Δ r₂ r₃
      hr₂_gt hr₂_lt_r₃ hr₃_lt hMan_W ht₀ hMan_M2ext hInj_ι2ext hM2_sub_W hDisj_M2ext_r2
      hCl_Tmer hCl_Smid2 hDisj_TmerS2 hBdry_M2ext hOuterShell2
      hEΔ_pa hEΔ_inj hEΔ_sub hEΔ_bdry hEΔ_rim

  have hr2_lt_α : r₂ < α_gap := hPrep.1
  have hα_lt_r3 : α_gap < r₃ := hPrep.2.1
  have hDisj_EΔ_α :
      Disjoint (ι₂_ext '' (E_Δ '' closedCube3 1)) (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_gap) :=
    hPrep.2.2.1
  have hCollar_in_M2 :
      zhStdTetEmbed W₁₁.n t₀ '' (wtClosedHomTet α_gap \ wtOpenHomTet r₂) ⊆
        ι₂_ext '' M₂_ext.carrier :=
    hPrep.2.2.2.1
  have hCl_Rexc :
      IsClosed (M₂_ext.carrier \ (E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| < 1 / 2})) :=
    hPrep.2.2.2.2.1

  let r'_3 : ℝ := r₂ + (α_gap - r₂) / 3
  let r_mid : ℝ := r₂ + 2 * (α_gap - r₂) / 3
  have hr2_pos : 0 < r₂ := by linarith
  have hr2_lt_r'3 : r₂ < r'_3 := by dsimp [r'_3]; linarith
  have hr'3_lt_rmid : r'_3 < r_mid := by dsimp [r'_3, r_mid]; linarith
  have hrmid_lt_α : r_mid < α_gap := by dsimp [r_mid]; linarith
  have hr'3_lt_r3 : r'_3 < r₃ := by linarith
  have hr2_lt_rmid : r₂ < r_mid := by linarith
  have hrmid_lt_1 : r_mid < 1 := by linarith
  have hrmid_pos : 0 < r_mid := by linarith
  have hα_pos : 0 < α_gap := by linarith

  
  obtain ⟨K_keep, ι_keep, V_mid, topTris, L_keep, f_neg_keep, f_pos_keep,
      U_neg₀, U_neg₁, U_neg₂, U_pos₀, U_pos₁, U_pos₂, A_fn_keep, A_fp_keep, hExc⟩ :=
    mhe_excised_outer_complex_and_lid_faces
      zh_clopen_component_and_star_chart_balls
      arrangement_face_poset_barycenters_and_carrier_bij
      hBuildRef
      W₁₁ M₂_ext t₀ ι₂_ext T_mer S_mid₂ v_r2₂ v_r3₂ E_Δ r₂ r₃ r_mid α_gap d_buf cells_E'
      hr₂_gt hr2_lt_rmid hrmid_lt_α hα_lt_r3 hr₃_lt hMan_W ht₀
      hMan_M2ext hPre_M2ext hInj_ι2ext hM2_sub_W hDisj_M2ext_r2 hDisj_Tmer_r3
      hCl_Tmer hCl_Smid2 hDisj_TmerS2 hBdry_M2ext hOuterShell2
      hEΔ_pa.1 hEΔ_inj hEΔ_sub hEΔ_bdry hEΔ_rim hPrep

  let O_band3 : Set (Fin M₂_ext.n → ℝ) :=
    E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| < 1 / 2}
  let R_exc : Set (Fin M₂_ext.n → ℝ) := M₂_ext.carrier \ O_band3
  let S_out_target : Set (Fin M₂_ext.n → ℝ) :=
    (T_mer \ (E_Δ '' {u : R3 | max (|u 0|) (|u 1|) = 1 ∧ |u 2| < 1 / 2})) ∪
      (E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| = 1 / 2})
  let pos_keep : Fin K_keep.n → R3 :=
    fun v => mheTetReadout t₀ (ι₂_ext (ι_keep (Pi.single v 1)))

  rcases hExc with ⟨hKeep_ne, hKeep_nodup, hKeep_card4, hKeep_vcov, hKeep_ori,
    hInj_ιkeep, hSub_ιkeep_Rexc, hImg_Kkeep, hNear_rmid, hVmid_iff, hSub_rmid_Vmid,
    hInj_pos_Vmid, hPos_Vmid, hInj_topTris, hTopTris_spec, hRidge_spec,
    hSat_Sout, hLkeep_spec,
    hf_neg_card, hf_neg_tet, hU_neg_mem, hU_neg_det, hf_neg_img, hA_fn_keep,
    hf_pos_card, hf_pos_tet, hU_pos_mem, hU_pos_det, hf_pos_img, hA_fp_keep⟩

  
  obtain ⟨pos_graft, graftTets,
      hPosGraft_cast, hPosGraft_nat_open, hPosGraft_nat8_not_r2, hPosGraft_shellV,
      hGraft_ne, hGraft_nodup, hGraft_tetProps, hGraft_vcov12,
      hGraft_cast_Vmid, hGraft_cast_topTri, hGraft_hasPat, hGraft_onlyPat,
      hInj_graftMap, hImg_graftMap⟩ :=
    mhe_frustum_and_shell12_graft_bijection
      r₂ r'_3 r_mid K_keep.n V_mid pos_keep topTris
      hr2_pos hr2_lt_r'3 hr'3_lt_rmid hrmid_lt_1
      hInj_pos_Vmid
      (fun v hv => (hPos_Vmid v hv).1)
      hInj_topTris
      (fun i => ⟨fun τ hτ => ⟨(hTopTris_spec i).1 τ hτ |>.1, (hTopTris_spec i).1 τ hτ |>.2.1⟩,
        (hTopTris_spec i).2⟩)
      hRidge_spec

  
  have hRead_emb : ∀ u : R3, mheTetReadout t₀ (zhStdTetEmbed W₁₁.n t₀ u) = u := by
    have ht₀_card : (zhTetFinset t₀).card = 4 := hMan_W.2.2.1 t₀ ht₀
    have hCard3 : ∀ (a b c : Fin W₁₁.n), ({a, b, c} : Finset (Fin W₁₁.n)).card ≤ 3 := by
      intro a b c
      exact le_trans (Finset.card_insert_le _ _)
        (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
    have hne10 : t₀.2.1 ≠ t₀.1 := by
      intro h; have hsub : zhTetFinset t₀ ⊆ {t₀.1, t₀.2.2.1, t₀.2.2.2} := by
        intro v hv; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
        rcases hv with rfl | rfl | rfl | rfl <;> simp [h]
      have := le_trans (Finset.card_le_card hsub) (hCard3 _ _ _); omega
    have hne12 : t₀.2.1 ≠ t₀.2.2.1 := by
      intro h; have hsub : zhTetFinset t₀ ⊆ {t₀.1, t₀.2.2.1, t₀.2.2.2} := by
        intro v hv; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
        rcases hv with rfl | rfl | rfl | rfl <;> simp [h]
      have := le_trans (Finset.card_le_card hsub) (hCard3 _ _ _); omega
    have hne13 : t₀.2.1 ≠ t₀.2.2.2 := by
      intro h; have hsub : zhTetFinset t₀ ⊆ {t₀.1, t₀.2.2.1, t₀.2.2.2} := by
        intro v hv; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
        rcases hv with rfl | rfl | rfl | rfl <;> simp [h]
      have := le_trans (Finset.card_le_card hsub) (hCard3 _ _ _); omega
    have hne20 : t₀.2.2.1 ≠ t₀.1 := by
      intro h; have hsub : zhTetFinset t₀ ⊆ {t₀.1, t₀.2.1, t₀.2.2.2} := by
        intro v hv; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
        rcases hv with rfl | rfl | rfl | rfl <;> simp [h]
      have := le_trans (Finset.card_le_card hsub) (hCard3 _ _ _); omega
    have hne23 : t₀.2.2.1 ≠ t₀.2.2.2 := by
      intro h; have hsub : zhTetFinset t₀ ⊆ {t₀.1, t₀.2.1, t₀.2.2.2} := by
        intro v hv; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
        rcases hv with rfl | rfl | rfl | rfl <;> simp [h]
      have := le_trans (Finset.card_le_card hsub) (hCard3 _ _ _); omega
    have hne30 : t₀.2.2.2 ≠ t₀.1 := by
      intro h; have hsub : zhTetFinset t₀ ⊆ {t₀.1, t₀.2.1, t₀.2.2.1} := by
        intro v hv; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
        rcases hv with rfl | rfl | rfl | rfl <;> simp [h]
      have := le_trans (Finset.card_le_card hsub) (hCard3 _ _ _); omega
    intro u
    ext i
    refine @hFin3 (fun j => (mheTetReadout t₀ (zhStdTetEmbed W₁₁.n t₀ u)) j = u j) ?_ ?_ ?_ i
    · simp [mheTetReadout, BraidClosure.mkR3, zhStdTetEmbed, zhTetBaryComb, hne10, hne12, hne13]
    · simp [mheTetReadout, BraidClosure.mkR3, zhStdTetEmbed, zhTetBaryComb,
        hne20, Ne.symm hne12, hne23]
    · simp [mheTetReadout, BraidClosure.mkR3, zhStdTetEmbed, zhTetBaryComb,
        hne30, Ne.symm hne13, Ne.symm hne23]

  have hInj_tetEmb : Function.Injective (zhStdTetEmbed W₁₁.n t₀) := by
    intro u₁ u₂ hEq
    rw [← hRead_emb u₁, ← hRead_emb u₂, hEq]

  have hEmb_comb : ∀ {m : ℕ} (w : Fin m → ℝ) (p : Fin m → R3),
      (∑ i : Fin m, w i) = 1 →
      (∑ i : Fin m, w i • zhStdTetEmbed W₁₁.n t₀ (p i)) =
        zhStdTetEmbed W₁₁.n t₀ (∑ i : Fin m, w i • p i) := by
    intro m w p hw
    ext j
    simp only [zhStdTetEmbed, zhTetBaryComb, Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    have h0 : (∑ i : Fin m, w i • p i) 0 = ∑ i : Fin m, w i * (p i 0) := by
      change (∑ i : Fin m, w i • p i).ofLp 0 = _
      rw [WithLp.ofLp_sum, Finset.sum_apply]; rfl
    have h1 : (∑ i : Fin m, w i • p i) 1 = ∑ i : Fin m, w i * (p i 1) := by
      change (∑ i : Fin m, w i • p i).ofLp 1 = _
      rw [WithLp.ofLp_sum, Finset.sum_apply]; rfl
    have h2 : (∑ i : Fin m, w i • p i) 2 = ∑ i : Fin m, w i * (p i 2) := by
      change (∑ i : Fin m, w i • p i).ofLp 2 = _
      rw [WithLp.ofLp_sum, Finset.sum_apply]; rfl
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, h0, h1, h2]
    have hrew : (1 - (∑ i : Fin m, w i * p i 0) - (∑ i : Fin m, w i * p i 1) -
        (∑ i : Fin m, w i * p i 2)) =
        ∑ i : Fin m, w i * (1 - p i 0 - p i 1 - p i 2) := by
      calc 1 - (∑ i, w i * p i 0) - (∑ i, w i * p i 1) - (∑ i, w i * p i 2)
          = (∑ i, w i) - (∑ i, w i * p i 0) - (∑ i, w i * p i 1) - (∑ i, w i * p i 2) := by
              rw [hw]
        _ = ∑ i, (w i - w i * p i 0 - w i * p i 1 - w i * p i 2) := by
              simp only [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        _ = ∑ i, w i * (1 - p i 0 - p i 1 - p i 2) := by
              refine Finset.sum_congr rfl fun i _ => by ring
    rw [hrew, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring

  have hClosedHom_iff : ∀ {α : ℝ}, 0 < α → ∀ u : R3,
      u ∈ wtClosedHomTet α ↔ ∀ m : Fin 4, (1 - α) / 4 ≤ mheTetFaceCoord m u := by
    intro α hα u
    constructor
    · rintro ⟨v, ⟨hv0, hv1, hv2, hvs⟩, rfl⟩ m
      fin_cases m <;>
        simp [mheTetFaceCoord, wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul] <;> nlinarith
    · intro hm
      have h0 := hm 0; have h1 := hm 1; have h2 := hm 2; have h3 := hm 3
      dsimp [mheTetFaceCoord] at h0 h1 h2 h3
      have hα_ne : α ≠ 0 := ne_of_gt hα
      let v : R3 := BraidClosure.mkR3
        ((u 0 - (1 - α) / 4) / α)
        ((u 1 - (1 - α) / 4) / α)
        ((u 2 - (1 - α) / 4) / α)
      refine ⟨v, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · simp [v, BraidClosure.mkR3]; exact div_nonneg (by linarith) (le_of_lt hα)
      · simp [v, BraidClosure.mkR3]; exact div_nonneg (by linarith) (le_of_lt hα)
      · simp [v, BraidClosure.mkR3]; exact div_nonneg (by linarith) (le_of_lt hα)
      · simp only [v, BraidClosure.mkR3]
        change (u 0 - (1 - α) / 4) / α + (u 1 - (1 - α) / 4) / α + (u 2 - (1 - α) / 4) / α ≤ 1
        rw [← add_div, ← add_div, div_le_one hα]
        linarith
      · ext i
        refine @hFin3 (fun j => u j = ((1 - α) • wtBary3 + α • v) j) ?_ ?_ ?_ i <;>
        · simp only [v, wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          dsimp
          field_simp [hα_ne]
          ring

  have hOpenHom_iff : ∀ {α : ℝ}, 0 < α → ∀ u : R3,
      u ∈ wtOpenHomTet α ↔ ∀ m : Fin 4, (1 - α) / 4 < mheTetFaceCoord m u := by
    intro α hα u
    constructor
    · rintro ⟨v, ⟨hv0, hv1, hv2, hvs⟩, rfl⟩ m
      fin_cases m <;>
        simp [mheTetFaceCoord, wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul] <;> nlinarith
    · intro hm
      have h0 := hm 0; have h1 := hm 1; have h2 := hm 2; have h3 := hm 3
      dsimp [mheTetFaceCoord] at h0 h1 h2 h3
      have hα_ne : α ≠ 0 := ne_of_gt hα
      let v : R3 := BraidClosure.mkR3
        ((u 0 - (1 - α) / 4) / α)
        ((u 1 - (1 - α) / 4) / α)
        ((u 2 - (1 - α) / 4) / α)
      refine ⟨v, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · simp [v, BraidClosure.mkR3]; exact div_pos (by linarith) hα
      · simp [v, BraidClosure.mkR3]; exact div_pos (by linarith) hα
      · simp [v, BraidClosure.mkR3]; exact div_pos (by linarith) hα
      · simp only [v, BraidClosure.mkR3]
        change (u 0 - (1 - α) / 4) / α + (u 1 - (1 - α) / 4) / α + (u 2 - (1 - α) / 4) / α < 1
        rw [← add_div, ← add_div, div_lt_one hα]
        linarith
      · ext i
        refine @hFin3 (fun j => u j = ((1 - α) • wtBary3 + α • v) j) ?_ ?_ ?_ i <;>
        · simp only [v, wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          dsimp
          field_simp [hα_ne]
          ring

  have hOpenSubClosedHom : ∀ α : ℝ, wtOpenHomTet α ⊆ wtClosedHomTet α := by
    rintro α _ ⟨v, ⟨hv0, hv1, hv2, hvs⟩, rfl⟩
    exact ⟨v, ⟨le_of_lt hv0, le_of_lt hv1, le_of_lt hv2, le_of_lt hvs⟩, rfl⟩

  have hClosedSubOpenHom : ∀ {α β : ℝ}, 0 < α → α < β →
      wtClosedHomTet α ⊆ wtOpenHomTet β := by
    intro α β hα hlt u hu
    rw [hOpenHom_iff (by linarith)]
    intro m
    have hm := (hClosedHom_iff hα u).mp hu m
    linarith

  have hClosedMonoHom : ∀ {α β : ℝ}, 0 < α → α ≤ β →
      wtClosedHomTet α ⊆ wtClosedHomTet β := by
    intro α β hα hle u hu
    rw [hClosedHom_iff (by linarith)]
    intro m
    have hm := (hClosedHom_iff hα u).mp hu m
    linarith

  have hFaceCoord_comb : ∀ {k : ℕ} (m : Fin 4) (w : Fin k → ℝ) (p : Fin k → R3),
      (∑ i : Fin k, w i) = 1 →
      mheTetFaceCoord m (∑ i : Fin k, w i • p i) =
        ∑ i : Fin k, w i * mheTetFaceCoord m (p i) := by
    intro k m w p hw
    have hc : ∀ j : Fin 3, (∑ i : Fin k, w i • p i) j = ∑ i : Fin k, w i * (p i j) := by
      intro j
      change (∑ i : Fin k, w i • p i).ofLp j = _
      rw [WithLp.ofLp_sum, Finset.sum_apply]; rfl
    fin_cases m
    · dsimp [mheTetFaceCoord]
      rw [hc 0, hc 1, hc 2]
      calc 1 - (∑ i, w i * p i 0) - (∑ i, w i * p i 1) - (∑ i, w i * p i 2)
          = (∑ i, w i) - (∑ i, w i * p i 0) - (∑ i, w i * p i 1) - (∑ i, w i * p i 2) := by
              rw [hw]
        _ = ∑ i, (w i - w i * p i 0 - w i * p i 1 - w i * p i 2) := by
              simp only [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        _ = ∑ i, w i * (1 - p i 0 - p i 1 - p i 2) :=
              Finset.sum_congr rfl fun i _ => by ring
    · dsimp [mheTetFaceCoord]; exact hc 0
    · dsimp [mheTetFaceCoord]; exact hc 1
    · dsimp [mheTetFaceCoord]; exact hc 2

  have hHomVert_mem : ∀ (α : ℝ) (j : Fin 4), wtHomTetVert α j ∈ wtClosedHomTet α := by
    intro α j
    refine ⟨![BraidClosure.mkR3 0 0 0, BraidClosure.mkR3 1 0 0,
      BraidClosure.mkR3 0 1 0, BraidClosure.mkR3 0 0 1] j, ?_, rfl⟩
    fin_cases j <;> simp [stdTetSet3, BraidClosure.mkR3]

  
  let mapTetKeep : (Fin K_keep.n × Fin K_keep.n × Fin K_keep.n × Fin K_keep.n) →
      (Fin (K_keep.n + 12) × Fin (K_keep.n + 12) × Fin (K_keep.n + 12) × Fin (K_keep.n + 12)) :=
    fun q => (Fin.castAdd 12 q.1, Fin.castAdd 12 q.2.1,
              Fin.castAdd 12 q.2.2.1, Fin.castAdd 12 q.2.2.2)

  let M₃_ext : ZHCombMan3 :=
    { n := K_keep.n + 12
      tets := K_keep.tets.map mapTetKeep ++ graftTets }

  let vertImg₃ : Fin M₃_ext.n → (Fin W₁₁.n → ℝ) :=
    Fin.addCases
      (fun u => ι₂_ext (ι_keep (Pi.single u 1)))
      (fun k => zhStdTetEmbed W₁₁.n t₀ (pos_graft (Fin.natAdd K_keep.n k)))

  let ι₃_ext : (Fin M₃_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ) :=
    Fintype.linearCombination ℝ vertImg₃

  let v_r3'₃ : Fin 4 → Fin M₃_ext.n := fun j => Fin.natAdd K_keep.n ⟨4 + j.val, by omega⟩
  let v_r2₃ : Fin 4 → Fin M₃_ext.n := fun j => Fin.natAdd K_keep.n ⟨8 + j.val, by omega⟩

  let S_mid₃ : Set (Fin M₃_ext.n → ℝ) :=
    ⋃ i : Fin 4, zhSimplexCarrier M₃_ext.n ((Finset.univ.erase i).image v_r2₃)
  let S_bdry₃_ext : Set (Fin M₃_ext.n → ℝ) :=
    {w ∈ M₃_ext.carrier | ι₃_ext w ∈ ι₂_ext '' S_out_target}

  let graftCarrier : Set (Fin (K_keep.n + 12) → ℝ) :=
    {w | ∃ t ∈ graftTets, w ∈ zhSimplexCarrier (K_keep.n + 12) (zhTetFinset t)}
  let graftMap : (Fin (K_keep.n + 12) → ℝ) →ₗ[ℝ] R3 :=
    Fintype.linearCombination ℝ pos_graft

  
  have hTetFinset_mapKeep : ∀ q : Fin K_keep.n × Fin K_keep.n × Fin K_keep.n × Fin K_keep.n,
      zhTetFinset (mapTetKeep q) = (zhTetFinset q).image (Fin.castAdd 12) := by
    intro q; ext v; simp [mapTetKeep, zhTetFinset]

  have hInj_cast12 : Function.Injective (Fin.castAdd 12 : Fin K_keep.n → Fin (K_keep.n + 12)) :=
    Fin.castAdd_injective K_keep.n 12
  have hInj_natAdd : Function.Injective (Fin.natAdd K_keep.n : Fin 12 → Fin (K_keep.n + 12)) :=
    Fin.natAdd_injective 12 K_keep.n
  have hCast_ne_nat : ∀ (u : Fin K_keep.n) (k : Fin 12),
      Fin.castAdd 12 u ≠ Fin.natAdd K_keep.n k := by
    intro u k h
    have hv := congrArg Fin.val h
    simp only [Fin.coe_castAdd, Fin.coe_natAdd] at hv
    omega

  have hM3_ne : M₃_ext.tets ≠ [] := by
    dsimp [M₃_ext]
    exact List.append_ne_nil_of_right_ne_nil _ hGraft_ne

  have hM3_nodup : (M₃_ext.tets.map zhTetFinset).Nodup := by
    dsimp [M₃_ext]
    rw [List.map_append, List.nodup_append]
    refine ⟨?_, hGraft_nodup, ?_⟩
    · rw [List.map_map]
      have hComp : (zhTetFinset ∘ mapTetKeep) =
          (Finset.image (Fin.castAdd 12)) ∘ zhTetFinset := by
        funext q; exact hTetFinset_mapKeep q
      rw [hComp, ← List.map_map]
      exact hKeep_nodup.map (Finset.image_injective hInj_cast12)
    · intro s₁ hs₁ s₂ hs₂ hEq
      rcases List.mem_map.mp hs₁ with ⟨t₁, ht₁, rfl⟩
      rcases List.mem_map.mp ht₁ with ⟨q₁, _, rfl⟩
      rcases List.mem_map.mp hs₂ with ⟨t₂, ht₂, rfl⟩
      obtain ⟨k, hk⟩ := (hGraft_tetProps t₂ ht₂).2.1
      rw [← hEq, hTetFinset_mapKeep] at hk
      rcases Finset.mem_image.mp hk with ⟨u, _, hu_eq⟩
      exact hCast_ne_nat u k hu_eq

  have hM3_card4 : ∀ t ∈ M₃_ext.tets, (zhTetFinset t).card = 4 := by
    intro t ht
    rcases List.mem_append.mp ht with ht_k | ht_g
    · rcases List.mem_map.mp ht_k with ⟨q, hq, rfl⟩
      rw [hTetFinset_mapKeep, Finset.card_image_of_injective _ hInj_cast12]
      exact hKeep_card4 q hq
    · exact (hGraft_tetProps t ht_g).1

  have hM3_vcov : ∀ v : Fin M₃_ext.n, ∃ t ∈ M₃_ext.tets, v ∈ zhTetFinset t := by
    intro v
    refine Fin.addCases (fun u => ?_) (fun k => ?_) v
    · obtain ⟨q, hq, hu⟩ := hKeep_vcov u
      refine ⟨mapTetKeep q, List.mem_append_left _ (List.mem_map_of_mem hq), ?_⟩
      rw [hTetFinset_mapKeep]
      exact Finset.mem_image_of_mem _ hu
    · obtain ⟨t, ht, hk⟩ := hGraft_vcov12 k
      exact ⟨t, List.mem_append_right _ ht, hk⟩

  
  have hPushSimp_eq : ∀ {n₁ n₂ : ℕ} (φ : Fin n₁ → Fin n₂) (f : Finset (Fin n₁)),
      Function.Injective φ →
      wtPushBaryLin φ '' zhSimplexCarrier n₁ f = zhSimplexCarrier n₂ (f.image φ) := by
    intro n₁ n₂ φ f hInj
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · intro j
        change 0 ≤ ∑ i ∈ Finset.univ.filter (fun i => φ i = j), x i
        exact Finset.sum_nonneg (fun i _ => hx.1 i)
      · change (∑ j : Fin n₂, ∑ i ∈ Finset.univ.filter (fun i => φ i = j), x i) = 1
        rw [← Finset.sum_biUnion]
        · have hUniv : (Finset.univ : Finset (Fin n₂)).biUnion
              (fun j => Finset.univ.filter (fun i => φ i = j)) = Finset.univ := by
            ext i; simp
          rw [hUniv]; exact hx.2.1
        · intro j₁ _ j₂ _ hne s hs₁ hs₂ i hi
          have h1 := (Finset.mem_filter.mp (hs₁ hi)).2
          have h2 := (Finset.mem_filter.mp (hs₂ hi)).2
          exact False.elim (hne (h1.symm.trans h2))
      · intro j hj
        change (∑ i ∈ Finset.univ.filter (fun i => φ i = j), x i) = 0
        refine Finset.sum_eq_zero fun i hi => hx.2.2 i (fun hif => ?_)
        have hij := (Finset.mem_filter.mp hi).2
        exact hj (hij ▸ Finset.mem_image_of_mem φ hif)
    · intro hz
      let x : Fin n₁ → ℝ := fun i => z (φ i)
      have hx_mem : x ∈ zhSimplexCarrier n₁ f := by
        refine ⟨fun i => hz.1 (φ i), ?_, ?_⟩
        · have hSum : ∑ i : Fin n₁, x i = ∑ j : Fin n₂, z j := by
            refine Fintype.sum_of_injective φ hInj x z (fun j hj => ?_) (fun _ => rfl)
            refine hz.2.2 j (fun hjf => ?_)
            rcases Finset.mem_image.mp hjf with ⟨i, _, rfl⟩
            exact hj ⟨i, rfl⟩
          exact hSum.trans hz.2.1
        · intro i hif
          exact hz.2.2 (φ i) (fun hmem => by
            rcases Finset.mem_image.mp hmem with ⟨i', hi'f, hEq⟩
            exact hif (hInj hEq ▸ hi'f))
      refine ⟨x, hx_mem, ?_⟩
      ext j
      change (∑ i ∈ Finset.univ.filter (fun i => φ i = j), z (φ i)) = z j
      by_cases hex : ∃ i₀ : Fin n₁, φ i₀ = j
      · obtain ⟨i₀, rfl⟩ := hex
        have hFilt : Finset.univ.filter (fun i => φ i = φ i₀) = {i₀} := by
          ext i; simp [hInj.eq_iff]
        rw [hFilt, Finset.sum_singleton]
      · push_neg at hex
        have hFilt : Finset.univ.filter (fun i => φ i = j) = ∅ := by
          ext i; simp [hex i]
        rw [hFilt, Finset.sum_empty]
        refine (hz.2.2 j (fun hjf => ?_)).symm
        rcases Finset.mem_image.mp hjf with ⟨i, _, hi_eq⟩
        exact hex i hi_eq

  
  have hι3_single_cast : ∀ u : Fin K_keep.n,
      ι₃_ext (Pi.single (Fin.castAdd 12 u) 1) = ι₂_ext (ι_keep (Pi.single u 1)) := by
    intro u
    dsimp [ι₃_ext, vertImg₃]
    rw [Fintype.linearCombination_apply_single, one_smul, Fin.addCases_left]

  have hι3_single_nat : ∀ k : Fin 12,
      ι₃_ext (Pi.single (Fin.natAdd K_keep.n k) 1) =
        zhStdTetEmbed W₁₁.n t₀ (pos_graft (Fin.natAdd K_keep.n k)) := by
    intro k
    dsimp [ι₃_ext, vertImg₃]
    rw [Fintype.linearCombination_apply_single, one_smul, Fin.addCases_right]

  have hRead_ι3_single : ∀ v : Fin M₃_ext.n,
      mheTetReadout t₀ (ι₃_ext (Pi.single v 1)) = pos_graft v := by
    intro v
    refine Fin.addCases (fun u => ?_) (fun k => ?_) v
    · rw [hι3_single_cast u, hPosGraft_cast u]
    · rw [hι3_single_nat k, hRead_emb]

  have hRead_ι3_eq_graftMap : ∀ w : Fin M₃_ext.n → ℝ,
      mheTetReadout t₀ (ι₃_ext w) = graftMap w := by
    intro w
    have hw_sum : w = ∑ v : Fin M₃_ext.n, w v • Pi.single v (1 : ℝ) := by
      ext v; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hw_sum]
    rw [map_sum, map_sum, Fintype.linearCombination_apply]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_smul, map_smul, hRead_ι3_single]

  have hPush_cast_apply : ∀ (x : Fin K_keep.n → ℝ) (u : Fin K_keep.n),
      wtPushBaryLin (Fin.castAdd 12) x (Fin.castAdd 12 u) = x u := by
    intro x u
    change (∑ i ∈ Finset.univ.filter (fun i => Fin.castAdd 12 i = Fin.castAdd 12 u), x i) = x u
    have hFilt : Finset.univ.filter (fun i => Fin.castAdd 12 i = Fin.castAdd 12 u) = {u} := by
      ext i; simp [hInj_cast12.eq_iff]
    rw [hFilt, Finset.sum_singleton]

  have hPush_nat_apply : ∀ (x : Fin K_keep.n → ℝ) (k : Fin 12),
      wtPushBaryLin (Fin.castAdd 12) x (Fin.natAdd K_keep.n k) = 0 := by
    intro x k
    change (∑ i ∈ Finset.univ.filter (fun i => Fin.castAdd 12 i = Fin.natAdd K_keep.n k), x i) = 0
    have hFilt : Finset.univ.filter (fun i => Fin.castAdd 12 i = Fin.natAdd K_keep.n k) = ∅ := by
      ext i; simp [hCast_ne_nat i k]
    rw [hFilt, Finset.sum_empty]

  have hι3_pushKeep : ∀ x : Fin K_keep.n → ℝ,
      ι₃_ext (wtPushBaryLin (Fin.castAdd 12) x) = ι₂_ext (ι_keep x) := by
    intro x
    have hx_sum : x = ∑ u : Fin K_keep.n, x u • Pi.single u (1 : ℝ) := by
      ext u; simp [Finset.sum_apply, Pi.single_apply]
    dsimp [ι₃_ext, vertImg₃]
    rw [Fintype.linearCombination_apply, Fin.sum_univ_add]
    simp only [hPush_cast_apply, hPush_nat_apply, Fin.addCases_left, zero_smul,
      Finset.sum_const_zero, add_zero]
    conv_rhs => rw [hx_sum]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun u _ => by rw [map_smul, map_smul]

  have hι3_on_graftTet : ∀ t ∈ graftTets,
      ∀ w ∈ zhSimplexCarrier M₃_ext.n (zhTetFinset t),
      ι₃_ext w = zhStdTetEmbed W₁₁.n t₀ (graftMap w) := by
    intro t ht w hw
    have hVert : ∀ v : Fin M₃_ext.n, w v • vertImg₃ v =
        w v • zhStdTetEmbed W₁₁.n t₀ (pos_graft v) := by
      intro v
      by_cases hwv : w v = 0
      · simp [hwv]
      · have hvt : v ∈ zhTetFinset t := by
          by_contra hnot; exact hwv (hw.2.2 v hnot)
        refine Fin.addCases (fun u hu_in => ?_) (fun k _ => ?_) v hvt
        · have hu_Vmid : u ∈ V_mid := hGraft_cast_Vmid t ht u hu_in
          dsimp [vertImg₃]
          rw [Fin.addCases_left, (hPos_Vmid u hu_Vmid).2, hPosGraft_cast u]
        · dsimp [vertImg₃]; rw [Fin.addCases_right]
    dsimp [ι₃_ext, graftMap]
    rw [Fintype.linearCombination_apply, Fintype.linearCombination_apply]
    calc ∑ v : Fin M₃_ext.n, w v • vertImg₃ v
        = ∑ v : Fin M₃_ext.n, w v • zhStdTetEmbed W₁₁.n t₀ (pos_graft v) :=
            Finset.sum_congr rfl fun v _ => hVert v
      _ = zhStdTetEmbed W₁₁.n t₀ (∑ v : Fin M₃_ext.n, w v • pos_graft v) :=
            hEmb_comb w pos_graft hw.2.1

  have hM3_carrier_split :
      M₃_ext.carrier = (wtPushBaryLin (Fin.castAdd 12) '' K_keep.carrier) ∪ graftCarrier := by
    ext w
    constructor
    · rintro ⟨t, ht, hwt⟩
      rcases List.mem_append.mp ht with ht_k | ht_g
      · rcases List.mem_map.mp ht_k with ⟨q, hq, rfl⟩
        rw [hTetFinset_mapKeep, ← hPushSimp_eq (Fin.castAdd 12) (zhTetFinset q) hInj_cast12] at hwt
        rcases hwt with ⟨x, hx, rfl⟩
        exact Or.inl ⟨x, ⟨q, hq, hx⟩, rfl⟩
      · exact Or.inr ⟨t, ht_g, hwt⟩
    · rintro (⟨x, ⟨q, hq, hx⟩, rfl⟩ | ⟨t, ht_g, hwt⟩)
      · refine ⟨mapTetKeep q, List.mem_append_left _ (List.mem_map_of_mem hq), ?_⟩
        rw [hTetFinset_mapKeep, ← hPushSimp_eq (Fin.castAdd 12) (zhTetFinset q) hInj_cast12]
        exact ⟨x, hx, rfl⟩
      · exact ⟨t, List.mem_append_right _ ht_g, hwt⟩

  
  have hCollar_α_in_Rexc :
      zhStdTetEmbed W₁₁.n t₀ '' (wtClosedHomTet α_gap \ wtOpenHomTet r₂) ⊆ ι₂_ext '' R_exc := by
    rintro _ ⟨u, hu, rfl⟩
    have hmem_M2 : zhStdTetEmbed W₁₁.n t₀ u ∈ ι₂_ext '' M₂_ext.carrier :=
      hCollar_in_M2 ⟨u, hu, rfl⟩
    rcases hmem_M2 with ⟨w, hwM, hw_eq⟩
    refine ⟨w, ⟨hwM, ?_⟩, hw_eq⟩
    rintro ⟨u_e, ⟨hu_e1, _⟩, rfl⟩
    have hmem_E : ι₂_ext (E_Δ u_e) ∈ ι₂_ext '' (E_Δ '' closedCube3 1) :=
      Set.mem_image_of_mem ι₂_ext ⟨u_e, hu_e1, rfl⟩
    have hmem_α : ι₂_ext (E_Δ u_e) ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_gap :=
      hw_eq ▸ ⟨u, hu.1, rfl⟩
    exact Set.disjoint_left.mp hDisj_EΔ_α hmem_E hmem_α

  have hImg_graftCarrier :
      ι₃_ext '' graftCarrier =
        zhStdTetEmbed W₁₁.n t₀ '' (wtClosedHomTet r_mid \ wtOpenHomTet r₂) := by
    rw [← hImg_graftMap, Set.image_image]
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      rcases hw with ⟨t, ht, hwt⟩
      exact ⟨w, ⟨t, ht, hwt⟩, (hι3_on_graftTet t ht w hwt).symm⟩
    · rintro ⟨w, hw, rfl⟩
      rcases hw with ⟨t, ht, hwt⟩
      exact ⟨w, ⟨t, ht, hwt⟩, hι3_on_graftTet t ht w hwt⟩

  have hImg_M3ext : ι₃_ext '' M₃_ext.carrier = ι₂_ext '' R_exc := by
    rw [hM3_carrier_split, Set.image_union, hImg_graftCarrier]
    have hImg_left :
        ι₃_ext '' (wtPushBaryLin (Fin.castAdd 12) '' K_keep.carrier) =
          (ι₂_ext '' R_exc) \ (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r_mid) := by
      rw [← Set.image_comp]
      have hComp : ι₃_ext ∘ wtPushBaryLin (Fin.castAdd 12) = ι₂_ext ∘ ι_keep :=
        funext hι3_pushKeep
      rw [hComp, Set.image_comp, hImg_Kkeep]
    rw [hImg_left]
    ext y
    constructor
    · rintro (hy | hy)
      · exact hy.1
      · refine hCollar_α_in_Rexc ?_
        rcases hy with ⟨u, ⟨hu_cl, hu_not_op⟩, rfl⟩
        exact ⟨u, ⟨hClosedMonoHom hrmid_pos (le_of_lt hrmid_lt_α) hu_cl, hu_not_op⟩, rfl⟩
    · intro hy
      by_cases hy_op : y ∈ zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r_mid
      · right
        rcases hy_op with ⟨u, hu_op, rfl⟩
        refine ⟨u, ⟨hOpenSubClosedHom r_mid hu_op, ?_⟩, rfl⟩
        intro hu_r2
        rcases hy with ⟨w, hwR, hw_eq⟩
        exact Set.disjoint_left.mp hDisj_M2ext_r2 ⟨w, hwR.1, hw_eq⟩ ⟨u, hu_r2, rfl⟩
      · exact Or.inl ⟨hy, hy_op⟩

  
  have hInj_on_Ckeep :
      Set.InjOn ι₃_ext (wtPushBaryLin (Fin.castAdd 12) '' K_keep.carrier) := by
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ hEq
    rw [hι3_pushKeep, hι3_pushKeep] at hEq
    have hx₁_M : ι_keep x₁ ∈ M₂_ext.carrier := (hSub_ιkeep_Rexc ⟨x₁, hx₁, rfl⟩).1
    have hx₂_M : ι_keep x₂ ∈ M₂_ext.carrier := (hSub_ιkeep_Rexc ⟨x₂, hx₂, rfl⟩).1
    have hEq_k : ι_keep x₁ = ι_keep x₂ := hInj_ι2ext hx₁_M hx₂_M hEq
    rw [hInj_ιkeep hx₁ hx₂ hEq_k]

  have hMixed_graft_in_Ckeep :
      ∀ w ∈ graftCarrier,
        ι₃_ext w ∉ zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r_mid →
        w ∈ wtPushBaryLin (Fin.castAdd 12) '' K_keep.carrier := by
    rintro w ⟨t, ht, hwt⟩ hnot_op
    have hι_eq := hι3_on_graftTet t ht w hwt
    have hu_not_op : graftMap w ∉ wtOpenHomTet r_mid :=
      fun hop => hnot_op ⟨graftMap w, hop, hι_eq.symm⟩
    have hVert_cl : ∀ v ∈ zhTetFinset t, pos_graft v ∈ wtClosedHomTet r_mid := by
      intro v hv
      refine Fin.addCases (fun u hu_in => ?_) (fun k _ => ?_) v hv
      · rw [hPosGraft_cast u]
        exact (hPos_Vmid u (hGraft_cast_Vmid t ht u hu_in)).1.1
      · exact hOpenSubClosedHom r_mid (hPosGraft_nat_open k)
    have hNat_zero : ∀ k : Fin 12, w (Fin.natAdd K_keep.n k) = 0 := by
      intro k
      by_contra hne
      have hpos_wk : 0 < w (Fin.natAdd K_keep.n k) :=
        lt_of_le_of_ne (hwt.1 _) (Ne.symm hne)
      refine hu_not_op ((hOpenHom_iff hrmid_pos (graftMap w)).mpr fun m => ?_)
      dsimp [graftMap]
      rw [Fintype.linearCombination_apply, hFaceCoord_comb m w pos_graft hwt.2.1]
      let v₀ := Fin.natAdd K_keep.n k
      have hv₀_op : (1 - r_mid) / 4 < mheTetFaceCoord m (pos_graft v₀) :=
        (hOpenHom_iff hrmid_pos _).mp (hPosGraft_nat_open k) m
      have hEach_ge : ∀ v : Fin M₃_ext.n,
          w v * ((1 - r_mid) / 4) ≤ w v * mheTetFaceCoord m (pos_graft v) := by
        intro v
        by_cases hwv : w v = 0
        · simp [hwv]
        · have hvt : v ∈ zhTetFinset t := by by_contra hn; exact hwv (hwt.2.2 v hn)
          exact mul_le_mul_of_nonneg_left
            ((hClosedHom_iff hrmid_pos _).mp (hVert_cl v hvt) m) (hwt.1 v)
      have hStrict_v₀ :
          w v₀ * ((1 - r_mid) / 4) < w v₀ * mheTetFaceCoord m (pos_graft v₀) :=
        mul_lt_mul_of_pos_left hv₀_op hpos_wk
      have hSum_lt :
          (∑ v : Fin M₃_ext.n, w v * ((1 - r_mid) / 4)) <
            ∑ v : Fin M₃_ext.n, w v * mheTetFaceCoord m (pos_graft v) :=
        Finset.sum_lt_sum (fun v _ => hEach_ge v) ⟨v₀, Finset.mem_univ v₀, hStrict_v₀⟩
      have hLhs : (∑ v : Fin M₃_ext.n, w v * ((1 - r_mid) / 4)) = (1 - r_mid) / 4 := by
        rw [← Finset.sum_mul, hwt.2.1, one_mul]
      linarith
    have hex_cast : ∃ u₀ : Fin K_keep.n, Fin.castAdd 12 u₀ ∈ zhTetFinset t := by
      by_contra hno
      push_neg at hno
      have hsum0 : (∑ v : Fin M₃_ext.n, w v) = 0 := by
        rw [Fin.sum_univ_add]
        have h1 : (∑ u : Fin K_keep.n, w (Fin.castAdd 12 u)) = 0 :=
          Finset.sum_eq_zero fun u _ => hwt.2.2 _ (hno u)
        have h2 : (∑ k : Fin 12, w (Fin.natAdd K_keep.n k)) = 0 :=
          Finset.sum_eq_zero fun k _ => hNat_zero k
        linarith
      linarith [hwt.2.1]
    obtain ⟨i, τ, hτ_in, hτ_sub⟩ := hGraft_cast_topTri t ht hex_cast
    obtain ⟨_, _, q, hq, hτ_q⟩ := (hTopTris_spec i).1 τ hτ_in
    let x : Fin K_keep.n → ℝ := fun u => w (Fin.castAdd 12 u)
    have hx_simp : x ∈ zhSimplexCarrier K_keep.n (zhTetFinset q) := by
      refine ⟨fun u => hwt.1 (Fin.castAdd 12 u), ?_, ?_⟩
      · have hsum := hwt.2.1
        rw [Fin.sum_univ_add] at hsum
        have h2 : (∑ k : Fin 12, w (Fin.natAdd K_keep.n k)) = 0 :=
          Finset.sum_eq_zero fun k _ => hNat_zero k
        dsimp [x]; linarith
      · intro u hu_not
        by_contra hne
        have hvt : Fin.castAdd 12 u ∈ zhTetFinset t := by
          by_contra hn; exact hne (hwt.2.2 _ hn)
        exact hu_not (hτ_q (hτ_sub u hvt))
    refine ⟨x, ⟨q, hq, hx_simp⟩, ?_⟩
    ext v
    refine Fin.addCases (fun u => hPush_cast_apply x u) (fun k => ?_) v
    rw [hPush_nat_apply, hNat_zero k]

  have hInj_ι3ext : Set.InjOn ι₃_ext M₃_ext.carrier := by
    intro w₁ hw₁ w₂ hw₂ hEq
    rw [hM3_carrier_split] at hw₁ hw₂
    rcases hw₁ with hw₁_k | hw₁_g <;> rcases hw₂ with hw₂_k | hw₂_g
    · exact hInj_on_Ckeep hw₁_k hw₂_k hEq
    · have hnot_op : ι₃_ext w₂ ∉ zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r_mid := by
        rw [← hEq]
        rcases hw₁_k with ⟨x₁, hx₁, rfl⟩
        rw [hι3_pushKeep]
        have hmem : ι₂_ext (ι_keep x₁) ∈ ι₂_ext '' (ι_keep '' K_keep.carrier) :=
          ⟨ι_keep x₁, ⟨x₁, hx₁, rfl⟩, rfl⟩
        rw [hImg_Kkeep] at hmem
        exact hmem.2
      exact hInj_on_Ckeep hw₁_k (hMixed_graft_in_Ckeep w₂ hw₂_g hnot_op) hEq
    · have hnot_op : ι₃_ext w₁ ∉ zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r_mid := by
        rw [hEq]
        rcases hw₂_k with ⟨x₂, hx₂, rfl⟩
        rw [hι3_pushKeep]
        have hmem : ι₂_ext (ι_keep x₂) ∈ ι₂_ext '' (ι_keep '' K_keep.carrier) :=
          ⟨ι_keep x₂, ⟨x₂, hx₂, rfl⟩, rfl⟩
        rw [hImg_Kkeep] at hmem
        exact hmem.2
      exact hInj_on_Ckeep (hMixed_graft_in_Ckeep w₁ hw₁_g hnot_op) hw₂_k hEq
    · rcases hw₁_g with ⟨t₁, ht₁, hwt₁⟩
      rcases hw₂_g with ⟨t₂, ht₂, hwt₂⟩
      rw [hι3_on_graftTet t₁ ht₁ w₁ hwt₁, hι3_on_graftTet t₂ ht₂ w₂ hwt₂] at hEq
      exact hInj_graftMap ⟨t₁, ht₁, hwt₁⟩ ⟨t₂, ht₂, hwt₂⟩ (hInj_tetEmb hEq)

  
  have hInner_coord3 : ∀ x y : R3, inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
    intro x y
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial]
    ring

  have hInner_cross_det : ∀ u v w : R3, inner ℝ (crossR3 u v) w = det3Vec u v w := by
    intro u v w
    rw [hInner_coord3]
    dsimp [crossR3, BraidClosure.mkR3, det3Vec]
    ring

  have hCramer_div_free : ∀ (u1 u2 u3 d : R3) (i : Fin 3),
      det3Vec d u2 u3 * u1 i + det3Vec u1 d u3 * u2 i + det3Vec u1 u2 d * u3 i =
        (d i) * det3Vec u1 u2 u3 := by
    intro u1 u2 u3 d i
    refine @hFin3 (fun j =>
      det3Vec d u2 u3 * u1 j + det3Vec u1 d u3 * u2 j + det3Vec u1 u2 d * u3 j =
        (d j) * det3Vec u1 u2 u3) ?_ ?_ ?_ i <;>
    · dsimp [det3Vec]; ring

  have hCramer_id : ∀ (p0 p1 p2 p3 x : R3),
      det3Vec (p1 - p0) (p2 - p0) (p3 - p0) ≠ 0 →
      let D := det3Vec (p1 - p0) (p2 - p0) (p3 - p0)
      let b1 := det3Vec (x - p0) (p2 - p0) (p3 - p0) / D
      let b2 := det3Vec (p1 - p0) (x - p0) (p3 - p0) / D
      let b3 := det3Vec (p1 - p0) (p2 - p0) (x - p0) / D
      let b0 := 1 - b1 - b2 - b3
      b0 • p0 + b1 • p1 + b2 • p2 + b3 • p3 = x := by
    intro p0 p1 p2 p3 x hD D b1 b2 b3 b0
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hlin := hCramer_div_free (p1 - p0) (p2 - p0) (p3 - p0) (x - p0) i
    simp only [PiLp.sub_apply] at hlin
    have hb : b1 * (p1 i - p0 i) + b2 * (p2 i - p0 i) + b3 * (p3 i - p0 i) = x i - p0 i := by
      dsimp only [b1, b2, b3, D]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← add_div]
      exact (div_eq_iff hD).mpr hlin
    have hb0 : b0 = 1 - b1 - b2 - b3 := rfl
    rw [hb0]
    linarith

  have hOriFace_fourth : ∀ (t : Fin M₃_ext.n × Fin M₃_ext.n × Fin M₃_ext.n × Fin M₃_ext.n)
      (a b c : Fin M₃_ext.n),
      zhTetHasOrientedFace t a b c = true →
      ∃ d : Fin M₃_ext.n,
        zhTetFinset t = {a, b, c, d} ∧
        det3Vec (pos_graft c - pos_graft a) (pos_graft b - pos_graft a)
          (pos_graft d - pos_graft a) =
          det3Vec (pos_graft t.2.1 - pos_graft t.1)
            (pos_graft t.2.2.1 - pos_graft t.1)
            (pos_graft t.2.2.2 - pos_graft t.1) := by
    intro t a b c hFace
    have hEven_set : ∀ {x y z : Fin M₃_ext.n},
        zhEvenCycle3 x y z a b c = true →
        ({a, b, c} : Finset (Fin M₃_ext.n)) = {x, y, z} ∧
        ∀ d : Fin M₃_ext.n,
          det3Vec (pos_graft c - pos_graft a) (pos_graft b - pos_graft a)
            (pos_graft d - pos_graft a) =
          det3Vec (pos_graft z - pos_graft x) (pos_graft y - pos_graft x)
            (pos_graft d - pos_graft x) := by
      intro x y z hEv
      simp only [zhEvenCycle3, decide_eq_true_eq] at hEv
      rcases hEv with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact ⟨rfl, fun _ => rfl⟩
      · refine ⟨by ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto, fun d => ?_⟩
        dsimp [det3Vec]; ring
      · refine ⟨by ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto, fun d => ?_⟩
        dsimp [det3Vec]; ring
    simp only [zhTetHasOrientedFace, Bool.or_eq_true] at hFace
    rcases hFace with ((h1 | h2) | h3) | h4
    · obtain ⟨hSet, hDet⟩ := hEven_set h1
      refine ⟨t.1, ?_, ?_⟩
      · ext u; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton]
        have hu : u ∈ ({a, b, c} : Finset _) ↔ u = t.2.1 ∨ u = t.2.2.1 ∨ u = t.2.2.2 := by
          rw [hSet]; simp only [Finset.mem_insert, Finset.mem_singleton]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu; tauto
      · rw [hDet t.1]; dsimp [det3Vec]; ring
    · obtain ⟨hSet, hDet⟩ := hEven_set h2
      refine ⟨t.2.1, ?_, ?_⟩
      · ext u; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton]
        have hu : u ∈ ({a, b, c} : Finset _) ↔ u = t.1 ∨ u = t.2.2.2 ∨ u = t.2.2.1 := by
          rw [hSet]; simp only [Finset.mem_insert, Finset.mem_singleton]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu; tauto
      · rw [hDet t.2.1]; dsimp [det3Vec]; ring
    · obtain ⟨hSet, hDet⟩ := hEven_set h3
      refine ⟨t.2.2.1, ?_, ?_⟩
      · ext u; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton]
        have hu : u ∈ ({a, b, c} : Finset _) ↔ u = t.1 ∨ u = t.2.1 ∨ u = t.2.2.2 := by
          rw [hSet]; simp only [Finset.mem_insert, Finset.mem_singleton]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu; tauto
      · rw [hDet t.2.2.1]; dsimp [det3Vec]; ring
    · obtain ⟨hSet, hDet⟩ := hEven_set h4
      refine ⟨t.2.2.2, ?_, ?_⟩
      · ext u; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton]
        have hu : u ∈ ({a, b, c} : Finset _) ↔ u = t.1 ∨ u = t.2.2.1 ∨ u = t.2.1 := by
          rw [hSet]; simp only [Finset.mem_insert, Finset.mem_singleton]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu; tauto
      · exact hDet t.2.2.2

  have hCollarTet_props : ∀ t ∈ M₃_ext.tets,
      (t ∈ graftTets ∨ ∃ u ∈ V_mid, Fin.castAdd 12 u ∈ zhTetFinset t) →
      0 < det3Vec (pos_graft t.2.1 - pos_graft t.1)
            (pos_graft t.2.2.1 - pos_graft t.1) (pos_graft t.2.2.2 - pos_graft t.1) ∧
      (∀ w ∈ zhSimplexCarrier M₃_ext.n (zhTetFinset t),
        ι₃_ext w = zhStdTetEmbed W₁₁.n t₀ (graftMap w)) := by
    intro t ht hCond
    rcases List.mem_append.mp ht with ht_k | ht_g
    · rcases List.mem_map.mp ht_k with ⟨q, hq, rfl⟩
      have hex_u : ∃ u ∈ V_mid, u ∈ zhTetFinset q := by
        rcases hCond with h_in_g | ⟨u, huV, hu_in⟩
        · obtain ⟨k, hk⟩ := (hGraft_tetProps (mapTetKeep q) h_in_g).2.1
          rw [hTetFinset_mapKeep] at hk
          rcases Finset.mem_image.mp hk with ⟨u', _, hu'_eq⟩
          exact False.elim (hCast_ne_nat u' k hu'_eq)
        · rw [hTetFinset_mapKeep] at hu_in
          rcases Finset.mem_image.mp hu_in with ⟨u', hu'q, hu'_eq⟩
          exact ⟨u, huV, hInj_cast12 hu'_eq ▸ hu'q⟩
      obtain ⟨u₀, hu₀V, hu₀q⟩ := hex_u
      have hNonempty_q :
          ((ι₂_ext '' (ι_keep '' zhSimplexCarrier K_keep.n (zhTetFinset q))) ∩
            (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r_mid)).Nonempty := by
        refine ⟨ι₂_ext (ι_keep (Pi.single u₀ 1)), ?_, ?_⟩
        · refine ⟨ι_keep (Pi.single u₀ 1), ⟨Pi.single u₀ 1, ?_, rfl⟩, rfl⟩
          refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
          · by_cases h : i = u₀ <;>
              simp only [Pi.single_apply, h, ↓reduceIte, zero_le_one, le_refl]
          · simp only [Fintype.sum_pi_single', Finset.mem_univ, ↓reduceIte]
          · have hne : i ≠ u₀ := fun h => hi (h ▸ hu₀q)
            simp only [Pi.single_apply, hne, ↓reduceIte]
        · rw [(hPos_Vmid u₀ hu₀V).2]
          exact ⟨pos_keep u₀, (hPos_Vmid u₀ hu₀V).1.1, rfl⟩
      obtain ⟨hSub_α, hDet_q⟩ := hNear_rmid q hq hNonempty_q
      refine ⟨?_, ?_⟩
      · dsimp [mapTetKeep]
        rw [hPosGraft_cast, hPosGraft_cast, hPosGraft_cast, hPosGraft_cast]
        exact hDet_q
      · intro w hw
        rw [hTetFinset_mapKeep, ← hPushSimp_eq (Fin.castAdd 12) (zhTetFinset q) hInj_cast12] at hw
        rcases hw with ⟨x, hxq, rfl⟩
        have hmem_α : ι₂_ext (ι_keep x) ∈ zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet α_gap :=
          hSub_α ⟨ι_keep x, ⟨x, hxq, rfl⟩, rfl⟩
        rcases hmem_α with ⟨u_x, _, hu_x_eq⟩
        rw [← hRead_ι3_eq_graftMap, hι3_pushKeep, ← hu_x_eq, hRead_emb]
    · exact ⟨(hGraft_tetProps t ht_g).2.2, hι3_on_graftTet t ht_g⟩

  have hM3_ori : ∀ t₁ ∈ M₃_ext.tets, ∀ t₂ ∈ M₃_ext.tets, t₁ ≠ t₂ →
      ∀ a b c : Fin M₃_ext.n,
        ¬ (zhTetHasOrientedFace t₁ a b c = true ∧ zhTetHasOrientedFace t₂ a b c = true) := by
    intro t₁ ht₁ t₂ ht₂ hne a b c ⟨hF₁, hF₂⟩
    have hSub_face : ∀ {t : Fin M₃_ext.n × Fin M₃_ext.n × Fin M₃_ext.n × Fin M₃_ext.n},
        zhTetHasOrientedFace t a b c = true →
        a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t ∧ c ∈ zhTetFinset t := by
      intro t hF
      obtain ⟨d, hd_set, _⟩ := hOriFace_fourth t a b c hF
      rw [hd_set]
      simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, and_self]
    by_cases hBothKeep : t₁ ∈ K_keep.tets.map mapTetKeep ∧ t₂ ∈ K_keep.tets.map mapTetKeep
    · rcases hBothKeep with ⟨ht₁_k, ht₂_k⟩
      rcases List.mem_map.mp ht₁_k with ⟨q₁, hq₁, rfl⟩
      rcases List.mem_map.mp ht₂_k with ⟨q₂, hq₂, rfl⟩
      have hq_ne : q₁ ≠ q₂ := fun h => hne (congrArg mapTetKeep h)
      obtain ⟨ha_in, hb_in, hc_in⟩ := hSub_face hF₁
      rw [hTetFinset_mapKeep] at ha_in hb_in hc_in
      rcases Finset.mem_image.mp ha_in with ⟨ua, _, rfl⟩
      rcases Finset.mem_image.mp hb_in with ⟨ub, _, rfl⟩
      rcases Finset.mem_image.mp hc_in with ⟨uc, _, rfl⟩
      have hLiftFace : ∀ q : Fin K_keep.n × Fin K_keep.n × Fin K_keep.n × Fin K_keep.n,
          zhTetHasOrientedFace (mapTetKeep q) (Fin.castAdd 12 ua) (Fin.castAdd 12 ub)
            (Fin.castAdd 12 uc) = zhTetHasOrientedFace q ua ub uc := by
        intro q
        simp only [mapTetKeep, zhTetHasOrientedFace, zhEvenCycle3, hInj_cast12.eq_iff]
      rw [hLiftFace q₁] at hF₁
      rw [hLiftFace q₂] at hF₂
      exact hKeep_ori q₁ hq₁ q₂ hq₂ hq_ne ua ub uc ⟨hF₁, hF₂⟩
    · have hCond₁ : t₁ ∈ graftTets ∨ ∃ u ∈ V_mid, Fin.castAdd 12 u ∈ zhTetFinset t₁ := by
        rcases List.mem_append.mp ht₁ with ht₁_k | ht₁_g
        · rcases List.mem_append.mp ht₂ with ht₂_k | ht₂_g
          · exact False.elim (hBothKeep ⟨ht₁_k, ht₂_k⟩)
          · right
            have ha₁ := (hSub_face hF₁).1
            have ha₂ := (hSub_face hF₂).1
            rcases List.mem_map.mp ht₁_k with ⟨q₁, _, hEq₁⟩
            have ha₁' : a ∈ zhTetFinset (mapTetKeep q₁) := hEq₁ ▸ ha₁
            rw [hTetFinset_mapKeep] at ha₁'
            rcases Finset.mem_image.mp ha₁' with ⟨ua, _, hua_eq⟩
            rw [← hua_eq] at ha₂
            exact ⟨ua, hGraft_cast_Vmid t₂ ht₂_g ua ha₂, hua_eq ▸ ha₁⟩
        · exact Or.inl ht₁_g
      have hCond₂ : t₂ ∈ graftTets ∨ ∃ u ∈ V_mid, Fin.castAdd 12 u ∈ zhTetFinset t₂ := by
        rcases List.mem_append.mp ht₂ with ht₂_k | ht₂_g
        · rcases List.mem_append.mp ht₁ with ht₁_k | ht₁_g
          · exact False.elim (hBothKeep ⟨ht₁_k, ht₂_k⟩)
          · right
            have ha₁ := (hSub_face hF₁).1
            have ha₂ := (hSub_face hF₂).1
            rcases List.mem_map.mp ht₂_k with ⟨q₂, _, hEq₂⟩
            have ha₂' : a ∈ zhTetFinset (mapTetKeep q₂) := hEq₂ ▸ ha₂
            rw [hTetFinset_mapKeep] at ha₂'
            rcases Finset.mem_image.mp ha₂' with ⟨ua, _, hua_eq⟩
            rw [← hua_eq] at ha₁
            exact ⟨ua, hGraft_cast_Vmid t₁ ht₁_g ua ha₁, hua_eq ▸ ha₂⟩
        · exact Or.inl ht₂_g
      obtain ⟨hDet₁_pos, hEmb₁⟩ := hCollarTet_props t₁ ht₁ hCond₁
      obtain ⟨hDet₂_pos, hEmb₂⟩ := hCollarTet_props t₂ ht₂ hCond₂
      obtain ⟨d₁, hSet₁, hDet₁_eq⟩ := hOriFace_fourth t₁ a b c hF₁
      obtain ⟨d₂, hSet₂, hDet₂_eq⟩ := hOriFace_fourth t₂ a b c hF₂
      have hSet_ne : zhTetFinset t₁ ≠ zhTetFinset t₂ := by
        intro hEqSet
        obtain ⟨i₁, hi₁, hget₁⟩ := List.getElem_of_mem ht₁
        obtain ⟨i₂, hi₂, hget₂⟩ := List.getElem_of_mem ht₂
        have hi_eq : i₁ = i₂ := by
          have hnod := List.nodup_iff_injective_get.mp hM3_nodup
          have hmap_eq : (M₃_ext.tets.map zhTetFinset)[i₁]'(by rw [List.length_map]; exact hi₁) =
              (M₃_ext.tets.map zhTetFinset)[i₂]'(by rw [List.length_map]; exact hi₂) := by
            simp only [List.getElem_map, hget₁, hget₂, hEqSet]
          exact Fin.ext_iff.mp (@hnod ⟨i₁, by rw [List.length_map]; exact hi₁⟩
            ⟨i₂, by rw [List.length_map]; exact hi₂⟩ hmap_eq)
        subst hi_eq
        exact hne (hget₁.symm.trans hget₂)
      have hd_ne : d₁ ≠ d₂ := fun hd_eq => hSet_ne (by rw [hSet₁, hSet₂, hd_eq])
      have hCard4_2 : ({a, b, c, d₂} : Finset (Fin M₃_ext.n)).card = 4 := by
        rw [← hSet₂]; exact hM3_card4 t₂ ht₂
      have hCard3_le : ∀ x y z : Fin M₃_ext.n, ({x, y, z} : Finset (Fin M₃_ext.n)).card ≤ 3 :=
        fun x y z => le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _)
            (Nat.succ_le_succ (Finset.card_singleton z).le)))
      have hd₂_ne_abc : d₂ ≠ a ∧ d₂ ≠ b ∧ d₂ ≠ c := by
        refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
        · have hsub : ({d₂, b, c, d₂} : Finset _) ⊆ {d₂, b, c} := fun x hx => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
          have := le_trans (Finset.card_le_card hsub) (hCard3_le _ _ _); omega
        · have hsub : ({a, d₂, c, d₂} : Finset _) ⊆ {a, d₂, c} := fun x hx => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
          have := le_trans (Finset.card_le_card hsub) (hCard3_le _ _ _); omega
        · have hsub : ({a, b, d₂, d₂} : Finset _) ⊆ {a, b, d₂} := fun x hx => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
          have := le_trans (Finset.card_le_card hsub) (hCard3_le _ _ _); omega
      have hd₂_not_1 : d₂ ∉ zhTetFinset t₁ := by
        rw [hSet₁]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hd₂_ne_abc.1, hd₂_ne_abc.2.1, hd₂_ne_abc.2.2, hd_ne.symm⟩
      let pa := pos_graft a; let pc := pos_graft c; let pb := pos_graft b
      let pd₁ := pos_graft d₁; let pd₂ := pos_graft d₂
      let D₁ := det3Vec (pc - pa) (pb - pa) (pd₁ - pa)
      let D₂ := det3Vec (pc - pa) (pb - pa) (pd₂ - pa)
      have hD₁ : 0 < D₁ := by dsimp [D₁, pa, pc, pb, pd₁]; linarith
      have hD₂ : 0 < D₂ := by dsimp [D₂, pa, pc, pb, pd₂]; linarith
      let nf := crossR3 (pc - pa) (pb - pa)
      have hnf_sq : 0 < det3Vec (pc - pa) (pb - pa) nf := by
        rw [← hInner_cross_det]
        by_cases hnf0 : nf = 0
        · exfalso
          have h0 : det3Vec (pc - pa) (pb - pa) (pd₁ - pa) = 0 := by
            rw [← hInner_cross_det]; change inner ℝ nf (pd₁ - pa) = 0; rw [hnf0, inner_zero_left]
          linarith
        · exact real_inner_self_pos.mpr hnf0
      let M_bound : ℝ := 1 +
        |det3Vec nf (pb - pa) (pd₁ - pa)| + |det3Vec (pc - pa) nf (pd₁ - pa)| +
        |det3Vec nf (pb - pa) (pd₂ - pa)| + |det3Vec (pc - pa) nf (pd₂ - pa)| +
        det3Vec (pc - pa) (pb - pa) nf
      have hM_pos : 0 < M_bound := by
        dsimp [M_bound]
        linarith [abs_nonneg (det3Vec nf (pb - pa) (pd₁ - pa)),
          abs_nonneg (det3Vec (pc - pa) nf (pd₁ - pa)),
          abs_nonneg (det3Vec nf (pb - pa) (pd₂ - pa)),
          abs_nonneg (det3Vec (pc - pa) nf (pd₂ - pa))]
      let ε : ℝ := min D₁ D₂ / (8 * M_bound)
      have hε_pos : 0 < ε := div_pos (lt_min hD₁ hD₂) (by linarith)
      have hε_bound₁ : ε * M_bound ≤ D₁ / 8 := by
        dsimp [ε]
        rw [div_mul_eq_mul_div, mul_comm]
        have h1 : M_bound * min D₁ D₂ / (8 * M_bound) = min D₁ D₂ / 8 := by
          field_simp [ne_of_gt hM_pos]
        rw [h1]; linarith [min_le_left D₁ D₂]
      have hε_bound₂ : ε * M_bound ≤ D₂ / 8 := by
        dsimp [ε]
        rw [div_mul_eq_mul_div, mul_comm]
        have h1 : M_bound * min D₁ D₂ / (8 * M_bound) = min D₁ D₂ / 8 := by
          field_simp [ne_of_gt hM_pos]
        rw [h1]; linarith [min_le_right D₁ D₂]
      let c₀ : R3 := (1 / 3 : ℝ) • pa + (1 / 3 : ℝ) • pc + (1 / 3 : ℝ) • pb
      let y_ε : R3 := c₀ + ε • nf
      have hBary_ex : ∀ (d_k : Fin M₃_ext.n) (t_k : Fin M₃_ext.n × Fin M₃_ext.n × Fin M₃_ext.n × Fin M₃_ext.n),
          zhTetFinset t_k = {a, b, c, d_k} →
          0 < det3Vec (pc - pa) (pb - pa) (pos_graft d_k - pa) →
          ε * (|det3Vec nf (pb - pa) (pos_graft d_k - pa)| +
               |det3Vec (pc - pa) nf (pos_graft d_k - pa)| +
               det3Vec (pc - pa) (pb - pa) nf) ≤
            det3Vec (pc - pa) (pb - pa) (pos_graft d_k - pa) / 8 →
          ∃ w_k ∈ zhSimplexCarrier M₃_ext.n (zhTetFinset t_k),
            graftMap w_k = y_ε ∧
            (d_k ≠ a → d_k ≠ b → d_k ≠ c → 0 < w_k d_k) := by
        intro d_k t_k hSet_k hDk_pos hBnd_k
        let pdk := pos_graft d_k
        let Dk := det3Vec (pc - pa) (pb - pa) (pdk - pa)
        let b1 := det3Vec (y_ε - pa) (pb - pa) (pdk - pa) / Dk
        let b2 := det3Vec (pc - pa) (y_ε - pa) (pdk - pa) / Dk
        let b3 := det3Vec (pc - pa) (pb - pa) (y_ε - pa) / Dk
        let b0 := 1 - b1 - b2 - b3
        have hb1_eq : det3Vec (y_ε - pa) (pb - pa) (pdk - pa) =
            (1 / 3) * Dk + ε * det3Vec nf (pb - pa) (pdk - pa) := by
          dsimp [y_ε, c₀, Dk, det3Vec]; ring
        have hb2_eq : det3Vec (pc - pa) (y_ε - pa) (pdk - pa) =
            (1 / 3) * Dk + ε * det3Vec (pc - pa) nf (pdk - pa) := by
          dsimp [y_ε, c₀, Dk, det3Vec]; ring
        have hb3_eq : det3Vec (pc - pa) (pb - pa) (y_ε - pa) =
            ε * det3Vec (pc - pa) (pb - pa) nf := by
          dsimp [y_ε, c₀, det3Vec]; ring
        have hDk_pos' : 0 < Dk := hDk_pos
        have hb1_lo : 1 / 6 < b1 := by
          dsimp [b1]; rw [lt_div_iff₀ hDk_pos', hb1_eq]
          have := neg_abs_le (det3Vec nf (pb - pa) (pdk - pa))
          nlinarith [abs_nonneg (det3Vec (pc - pa) nf (pdk - pa))]
        have hb2_lo : 1 / 6 < b2 := by
          dsimp [b2]; rw [lt_div_iff₀ hDk_pos', hb2_eq]
          have := neg_abs_le (det3Vec (pc - pa) nf (pdk - pa))
          nlinarith [abs_nonneg (det3Vec nf (pb - pa) (pdk - pa))]
        have hb3_pos : 0 < b3 := by
          dsimp [b3]; rw [hb3_eq]
          exact div_pos (mul_pos hε_pos hnf_sq) hDk_pos'
        have hb0_pos : 0 < b0 := by
          dsimp [b0, b1, b2, b3]
          rw [hb1_eq, hb2_eq, hb3_eq]
          have hsum_num :
              1 - ((1 / 3 * Dk + ε * det3Vec nf (pb - pa) (pdk - pa)) / Dk) -
                ((1 / 3 * Dk + ε * det3Vec (pc - pa) nf (pdk - pa)) / Dk) -
                (ε * det3Vec (pc - pa) (pb - pa) nf / Dk) =
              ((1 / 3) * Dk - ε * (det3Vec nf (pb - pa) (pdk - pa) +
                det3Vec (pc - pa) nf (pdk - pa) + det3Vec (pc - pa) (pb - pa) nf)) / Dk := by
            field_simp [ne_of_gt hDk_pos']; ring
          rw [hsum_num]
          refine div_pos ?_ hDk_pos'
          have hle1 := le_abs_self (det3Vec nf (pb - pa) (pdk - pa))
          have hle2 := le_abs_self (det3Vec (pc - pa) nf (pdk - pa))
          nlinarith
        let w_k : Fin M₃_ext.n → ℝ :=
          b0 • Pi.single a 1 + b1 • Pi.single c 1 + b2 • Pi.single b 1 + b3 • Pi.single d_k 1
        refine ⟨w_k, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
        · intro v
          simp only [w_k, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
          · exact mul_nonneg (le_of_lt hb0_pos)
              (by by_cases h : v = a <;> simp only [Pi.single_apply, h, ↓reduceIte, zero_le_one, le_refl])
          · exact mul_nonneg (by linarith)
              (by by_cases h : v = c <;> simp only [Pi.single_apply, h, ↓reduceIte, zero_le_one, le_refl])
          · exact mul_nonneg (by linarith)
              (by by_cases h : v = b <;> simp only [Pi.single_apply, h, ↓reduceIte, zero_le_one, le_refl])
          · exact mul_nonneg (le_of_lt hb3_pos)
              (by by_cases h : v = d_k <;> simp only [Pi.single_apply, h, ↓reduceIte, zero_le_one, le_refl])
        · simp only [w_k, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, Fintype.sum_pi_single', Finset.mem_univ, ↓reduceIte, mul_one]
          dsimp [b0]; ring
        · intro v hv_not
          rw [hSet_k] at hv_not
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv_not
          rcases hv_not with ⟨hva, hvb, hvc, hvd⟩
          simp only [w_k, Pi.add_apply, Pi.smul_apply, Pi.single_apply,
            hva, hvb, hvc, hvd, ↓reduceIte, smul_zero, add_zero]
        · dsimp [w_k, graftMap]
          rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
          simp only [Fintype.linearCombination_apply_single, one_smul]
          exact hCramer_id pa pc pb pdk y_ε (ne_of_gt hDk_pos')
        · intro hda hdb hdc
          simp only [w_k, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
            hda, hdb, hdc, ↓reduceIte, mul_zero, mul_one, zero_add, hb3_pos]
      obtain ⟨w₁, hw₁_mem, hw₁_map, _⟩ := hBary_ex d₁ t₁ hSet₁ hD₁ (by
        refine le_trans (mul_le_mul_of_nonneg_left ?_ (le_of_lt hε_pos)) hε_bound₁
        dsimp [M_bound, pd₁]
        linarith [abs_nonneg (det3Vec nf (pb - pa) (pd₂ - pa)),
          abs_nonneg (det3Vec (pc - pa) nf (pd₂ - pa))])
      obtain ⟨w₂, hw₂_mem, hw₂_map, hw₂_pos⟩ := hBary_ex d₂ t₂ hSet₂ hD₂ (by
        refine le_trans (mul_le_mul_of_nonneg_left ?_ (le_of_lt hε_pos)) hε_bound₂
        dsimp [M_bound, pd₂]
        linarith [abs_nonneg (det3Vec nf (pb - pa) (pd₁ - pa)),
          abs_nonneg (det3Vec (pc - pa) nf (pd₁ - pa))])
      have hEq_ι : ι₃_ext w₁ = ι₃_ext w₂ := by
        rw [hEmb₁ w₁ hw₁_mem, hEmb₂ w₂ hw₂_mem, hw₁_map, hw₂_map]
      have hw_eq : w₁ = w₂ :=
        hInj_ι3ext ⟨t₁, ht₁, hw₁_mem⟩ ⟨t₂, ht₂, hw₂_mem⟩ hEq_ι
      have hw₁_d2 : w₁ d₂ = 0 := hw₁_mem.2.2 d₂ hd₂_not_1
      have hw₂_d2 : 0 < w₂ d₂ := hw₂_pos hd₂_ne_abc.1 hd₂_ne_abc.2.1 hd₂_ne_abc.2.2
      rw [hw_eq] at hw₁_d2
      linarith

  
  have hComp_simp : ∀ (n : ℕ) (s : Finset (Fin n)), IsCompact (zhSimplexCarrier n s) := by
    intro n s
    let K_box : Set (Fin n → ℝ) := Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1)
    have hComp_box : IsCompact K_box := isCompact_univ_pi (fun _ => isCompact_Icc)
    have hCl_simp : IsClosed (zhSimplexCarrier n s) := by
      have hEq : zhSimplexCarrier n s =
          (⋂ i : Fin n, {w : Fin n → ℝ | 0 ≤ w i}) ∩
          {w : Fin n → ℝ | (∑ i : Fin n, w i) = 1} ∩
          (⋂ i : Fin n, {w : Fin n → ℝ | i ∉ s → w i = 0}) := by
        ext w; simp only [zhSimplexCarrier, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
        tauto
      rw [hEq]
      refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (continuous_finset_sum Finset.univ fun i _ => continuous_apply i)
          continuous_const)).inter
        (isClosed_iInter fun i => ?_)
      by_cases hi : i ∈ s
      · have hUniv : {w : Fin n → ℝ | i ∉ s → w i = 0} = Set.univ := by ext w; simp [hi]
        rw [hUniv]; exact isClosed_univ
      · have hZero : {w : Fin n → ℝ | i ∉ s → w i = 0} = {w : Fin n → ℝ | w i = 0} := by
          ext w; simp [hi]
        rw [hZero]; exact isClosed_eq (continuous_apply i) continuous_const
    refine IsCompact.of_isClosed_subset hComp_box hCl_simp ?_
    intro w hw i _
    exact ⟨hw.1 i, hw.2.1 ▸ Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)⟩

  have hComp_man : ∀ K : ZHCombMan3, IsCompact K.carrier := by
    intro K
    have hEq : K.carrier = ⋃ t ∈ K.tets.toFinset, zhSimplexCarrier K.n (zhTetFinset t) := by
      ext w; simp [ZHCombMan3.carrier]
    rw [hEq]
    exact K.tets.toFinset.isCompact_biUnion (fun t _ => hComp_simp K.n (zhTetFinset t))

  have hBdry_sub_carr : ∀ K : ZHCombMan3, K.bdryCarrier ⊆ K.carrier := by
    intro K w ⟨f, hf_bdry, hwf⟩
    have hlen_pos : 0 < (K.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length := by
      rw [hf_bdry.2]; decide
    obtain ⟨t, ht_filt⟩ := List.exists_mem_of_length_pos hlen_pos
    rcases List.mem_filter.mp ht_filt with ⟨ht_mem, hf_sub⟩
    have hf_sub' : f ⊆ zhTetFinset t := of_decide_eq_true hf_sub
    exact ⟨t, ht_mem, hwf.1, hwf.2.1, fun i hi => hwf.2.2 i (fun hif => hi (hf_sub' hif))⟩

  have hTmer_sub_bdry : T_mer ⊆ M₂_ext.bdryCarrier :=
    fun _ hw => hBdry_M2ext ▸ Or.inl hw
  have hTmer_sub_carr : T_mer ⊆ M₂_ext.carrier :=
    Set.Subset.trans hTmer_sub_bdry (hBdry_sub_carr M₂_ext)

  have hu_in_cube1 : ∀ u : R3, max (|u 0|) (|u 1|) = 1 → |u 2| ≤ 1 / 2 → u ∈ closedCube3 1 := by
    intro u hm h2
    refine hFin3 ?_ ?_ ?_
    · exact le_trans (le_max_left _ _) (le_of_eq hm)
    · exact le_trans (le_max_right _ _) (le_of_eq hm)
    · linarith

  have hTrem_eq_inter :
      T_mer \ (E_Δ '' {u : R3 | max (|u 0|) (|u 1|) = 1 ∧ |u 2| < 1 / 2}) = T_mer ∩ R_exc := by
    ext z
    simp only [R_exc, O_band3, Set.mem_diff, Set.mem_inter_iff, Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hzT, hzn⟩
      refine ⟨hzT, hTmer_sub_carr hzT, ?_⟩
      rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
      have hm : max (|u 0|) (|u 1|) = 1 := (hEΔ_bdry u hu1).mp (hTmer_sub_bdry hzT)
      exact hzn ⟨u, ⟨hm, hu2⟩, rfl⟩
    · rintro ⟨hzT, _, hzn⟩
      refine ⟨hzT, ?_⟩
      rintro ⟨u, ⟨hm, hu2⟩, rfl⟩
      exact hzn ⟨u, ⟨hu_in_cube1 u hm (le_of_lt hu2), hu2⟩, rfl⟩

  have hSout_sub_Rexc : S_out_target ⊆ R_exc := by
    rintro z (hzT | ⟨u, ⟨hu1, hu2⟩, rfl⟩)
    · rw [hTrem_eq_inter] at hzT; exact hzT.2
    · refine ⟨hEΔ_sub ⟨u, hu1, rfl⟩, ?_⟩
      rintro ⟨u', ⟨hu'1, hu'2⟩, hEq⟩
      have heq := hEΔ_inj hu'1 hu1 hEq
      rw [heq, hu2] at hu'2; linarith

  have hComp_cube1 : IsCompact (closedCube3 1) := by
    have hCl_c1 : IsClosed (closedCube3 1) := by
      have hEq : closedCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 1} := by
        ext x; simp [closedCube3]
      rw [hEq]
      exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) hCl_c1 ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0 : ‖x.ofLp 0‖ ^ 2 ≤ 1 := by
      have := hx 0; simp [Real.norm_eq_abs]; nlinarith [abs_nonneg (x 0)]
    have h1 : ‖x.ofLp 1‖ ^ 2 ≤ 1 := by
      have := hx 1; simp [Real.norm_eq_abs]; nlinarith [abs_nonneg (x 1)]
    have h2 : ‖x.ofLp 2‖ ^ 2 ≤ 1 := by
      have := hx 2; simp [Real.norm_eq_abs]; nlinarith [abs_nonneg (x 2)]
    nlinarith [norm_nonneg x]

  have hComp_Sout : IsCompact S_out_target := by
    dsimp [S_out_target]
    rw [hTrem_eq_inter]
    refine IsCompact.union ?_ ?_
    · exact IsCompact.of_isClosed_subset (hComp_man M₂_ext) (hCl_Tmer.inter hCl_Rexc)
        (fun _ hz => hz.2.1)
    · have hComp_lid : IsCompact {u : R3 | u ∈ closedCube3 1 ∧ |u 2| = 1 / 2} :=
        IsCompact.of_isClosed_subset hComp_cube1
          ((hComp_cube1.isClosed).inter (isClosed_eq (hCont_coord 2).abs continuous_const))
          (fun _ hu => hu.1)
      exact hComp_lid.image_of_continuousOn (hEΔ_pa.1.mono (fun _ hu => hu.1))

  have hCont_ι2ext : Continuous ι₂_ext := ι₂_ext.continuous_of_finiteDimensional
  have hCont_ι3ext : Continuous ι₃_ext := ι₃_ext.continuous_of_finiteDimensional

  have hCl_Sbdry3_ext : IsClosed S_bdry₃_ext :=
    (hComp_man M₃_ext).isClosed.inter
      ((hComp_Sout.image hCont_ι2ext).isClosed.preimage hCont_ι3ext)

  have hCl_Smid3 : IsClosed S_mid₃ := by
    have hEq : S_mid₃ =
        ⋃ i ∈ (Finset.univ : Finset (Fin 4)),
          zhSimplexCarrier M₃_ext.n ((Finset.univ.erase i).image v_r2₃) := by
      ext w; simp [S_mid₃]
    rw [hEq]
    exact (Finset.univ.isCompact_biUnion fun i _ =>
      hComp_simp M₃_ext.n ((Finset.univ.erase i).image v_r2₃)).isClosed

  have hImg_Sbdry3_eq_Sout : ι₃_ext '' S_bdry₃_ext = ι₂_ext '' S_out_target := by
    ext y
    constructor
    · rintro ⟨w, ⟨_, hw_in⟩, rfl⟩; exact hw_in
    · intro hy
      have hy_R : y ∈ ι₃_ext '' M₃_ext.carrier := by
        rw [hImg_M3ext]; exact Set.image_mono hSout_sub_Rexc hy
      rcases hy_R with ⟨w, hwM3, rfl⟩
      exact ⟨w, ⟨hwM3, hy⟩, rfl⟩

  have hImg_Sbdry3_ext :
      ι₃_ext '' S_bdry₃_ext =
        (ι₂_ext '' (T_mer \ (E_Δ '' {u : R3 | max (|u 0|) (|u 1|) = 1 ∧ |u 2| < 1 / 2}))) ∪
          (ι₂_ext '' (E_Δ '' {u : R3 | u ∈ closedCube3 1 ∧ |u 2| = 1 / 2})) := by
    rw [hImg_Sbdry3_eq_Sout]
    dsimp [S_out_target]
    exact Set.image_union _ _ _

  have hDisj_Sout_α :
      Disjoint (ι₂_ext '' S_out_target) (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_gap) := by
    have hSub : S_out_target ⊆ T_mer ∪ (E_Δ '' closedCube3 1) := by
      rintro z (hzT | ⟨u, ⟨hu1, _⟩, rfl⟩)
      · exact Or.inl hzT.1
      · exact Or.inr ⟨u, hu1, rfl⟩
    refine Disjoint.mono_left (Set.image_mono hSub) ?_
    rw [Set.image_union]
    exact Disjoint.union_left
      (hDisj_Tmer_r3.mono_right (Set.image_mono (hClosedMonoHom hα_pos (le_of_lt hα_lt_r3))))
      hDisj_EΔ_α

  have hOuterShell3 : wtHasOuterShell12 W₁₁ M₃_ext t₀ ι₃_ext S_mid₃ r₂ r'_3 v_r2₃ v_r3'₃ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_⟩
    · intro i j h
      have hv := congrArg Fin.val h
      simp only [v_r2₃, Fin.coe_natAdd] at hv
      exact Fin.ext (by omega)
    · intro i j h
      have hv := congrArg Fin.val h
      simp only [v_r3'₃, Fin.coe_natAdd] at hv
      exact Fin.ext (by omega)
    · intro i j h
      have hv := congrArg Fin.val h
      simp only [v_r2₃, v_r3'₃, Fin.coe_natAdd] at hv
      have hi := i.isLt; have hj := j.isLt; omega
    · intro j
      exact (hι3_single_nat ⟨8 + j.val, by omega⟩).trans
        (congrArg (zhStdTetEmbed W₁₁.n t₀) (hPosGraft_shellV j).2)
    · intro j
      exact (hι3_single_nat ⟨4 + j.val, by omega⟩).trans
        (congrArg (zhStdTetEmbed W₁₁.n t₀) (hPosGraft_shellV j).1)
    · intro pat hpat
      exact List.mem_append_right _ (hGraft_hasPat pat hpat)
    · intro t ht hex_j
      rcases List.mem_append.mp ht with ht_k | ht_g
      · exfalso
        rcases hex_j with ⟨j, hj⟩
        rcases List.mem_map.mp ht_k with ⟨q, _, rfl⟩
        rw [hTetFinset_mapKeep] at hj
        rcases Finset.mem_image.mp hj with ⟨u, _, hu_eq⟩
        exact hCast_ne_nat u ⟨8 + j.val, by omega⟩ hu_eq
      · exact hGraft_onlyPat t ht_g hex_j

  have hFin4 : ∀ {P : Fin 4 → Prop}, P 0 → P 1 → P 2 → P 3 → ∀ j : Fin 4, P j := by
    intro P h0 h1 h2 h3 j; fin_cases j <;> assumption

  have hSmid3_sub_carr : S_mid₃ ⊆ M₃_ext.carrier := by
    intro w hw
    rcases Set.mem_iUnion.mp hw with ⟨i, hwi⟩
    have hCase : ∀ (i' p0 p1 p2 p3 : Fin 4),
        w ∈ zhSimplexCarrier M₃_ext.n ((Finset.univ.erase i').image v_r2₃) →
        (p0, p1, p2, p3, false, true, true, true) ∈ wtShell12Pattern →
        (∀ m : Fin 4, m ≠ i' → m = p1 ∨ m = p2 ∨ m = p3) →
        w ∈ M₃_ext.carrier := by
      intro i' p0 p1 p2 p3 hwi' hpat hm_cov
      have ht_g := hGraft_hasPat (p0, p1, p2, p3, false, true, true, true) hpat
      dsimp only at ht_g
      rw [if_neg Bool.false_ne_true, if_pos rfl, if_pos rfl, if_pos rfl] at ht_g
      have ht_mem : (v_r3'₃ p0, v_r2₃ p1, v_r2₃ p2, v_r2₃ p3) ∈ M₃_ext.tets :=
        List.mem_append_right _ ht_g
      refine ⟨(v_r3'₃ p0, v_r2₃ p1, v_r2₃ p2, v_r2₃ p3), ht_mem, hwi'.1, hwi'.2.1, ?_⟩
      intro x hx
      refine hwi'.2.2 x (fun hxf => hx ?_)
      rcases Finset.mem_image.mp hxf with ⟨m, hm, rfl⟩
      have hmi : m ≠ i' := (Finset.mem_erase.mp hm).1
      dsimp only [zhTetFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hm_cov m hmi with rfl | rfl | rfl <;> tauto
    exact (@hFin4 (fun i' =>
      w ∈ zhSimplexCarrier M₃_ext.n ((Finset.univ.erase i').image v_r2₃) →
      w ∈ M₃_ext.carrier)
      (fun h => hCase 0 1 1 3 2 h (by decide) (by decide))
      (fun h => hCase 1 0 0 2 3 h (by decide) (by decide))
      (fun h => hCase 2 0 0 3 1 h (by decide) (by decide))
      (fun h => hCase 3 0 0 1 2 h (by decide) (by decide))
      i) hwi

  have hSmid3_img_sub_α :
      ι₃_ext '' S_mid₃ ⊆ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_gap := by
    rintro _ ⟨w, hw, rfl⟩
    rcases Set.mem_iUnion.mp hw with ⟨i, hwi⟩
    have hVert : ∀ v : Fin M₃_ext.n, w v • vertImg₃ v =
        w v • zhStdTetEmbed W₁₁.n t₀ (pos_graft v) := by
      intro v
      by_cases hwv : w v = 0
      · simp [hwv]
      · have hvf : v ∈ (Finset.univ.erase i).image v_r2₃ := by
          by_contra hn; exact hwv (hwi.2.2 v hn)
        rcases Finset.mem_image.mp hvf with ⟨j, _, rfl⟩
        dsimp only [v_r2₃, vertImg₃]
        rw [Fin.addCases_right]
    have hEq_w : ι₃_ext w = zhStdTetEmbed W₁₁.n t₀ (∑ v : Fin M₃_ext.n, w v • pos_graft v) := by
      dsimp [ι₃_ext]
      rw [Fintype.linearCombination_apply]
      exact (Finset.sum_congr rfl fun v _ => hVert v).trans (hEmb_comb w pos_graft hwi.2.1)
    rw [hEq_w]
    refine ⟨∑ v : Fin M₃_ext.n, w v • pos_graft v, (hClosedHom_iff hα_pos _).mpr fun m => ?_, rfl⟩
    rw [hFaceCoord_comb m w pos_graft hwi.2.1]
    have hEach : ∀ v : Fin M₃_ext.n,
        w v * ((1 - α_gap) / 4) ≤ w v * mheTetFaceCoord m (pos_graft v) := by
      intro v
      by_cases hwv : w v = 0
      · simp [hwv]
      · have hvf : v ∈ (Finset.univ.erase i).image v_r2₃ := by
          by_contra hn; exact hwv (hwi.2.2 v hn)
        rcases Finset.mem_image.mp hvf with ⟨j, _, rfl⟩
        have hj_cl : pos_graft (v_r2₃ j) ∈ wtClosedHomTet α_gap := by
          rw [(hPosGraft_shellV j).2]
          exact hClosedMonoHom hr2_pos (le_of_lt hr2_lt_α) (hHomVert_mem r₂ j)
        exact mul_le_mul_of_nonneg_left
          ((hClosedHom_iff hα_pos _).mp hj_cl m) (hwi.1 (v_r2₃ j))
    calc (1 - α_gap) / 4
        = (∑ v : Fin M₃_ext.n, w v) * ((1 - α_gap) / 4) := by rw [hwi.2.1, one_mul]
      _ = ∑ v : Fin M₃_ext.n, w v * ((1 - α_gap) / 4) := Finset.sum_mul _ _ _
      _ ≤ ∑ v : Fin M₃_ext.n, w v * mheTetFaceCoord m (pos_graft v) :=
            Finset.sum_le_sum fun v _ => hEach v

  have hDisj_S3ext_Smid3 : Disjoint S_bdry₃_ext S_mid₃ := by
    rw [Set.disjoint_left]
    intro w hw_bdry hw_mid
    exact Set.disjoint_left.mp hDisj_Sout_α hw_bdry.2 (hSmid3_img_sub_α ⟨w, hw_mid, rfl⟩)

  
  let hVr2_stars :=
    mhe_shell12_inner_bdry_stellar_stars M₃_ext v_r2₃ v_r3'₃
      hOuterShell3.1 hOuterShell3.2.1 hOuterShell3.2.2.1
      hOuterShell3.2.2.2.2.2.2.1 hOuterShell3.2.2.2.2.2.2.2

  let π_keep : (Fin M₃_ext.n → ℝ) →ₗ[ℝ] (Fin K_keep.n → ℝ) :=
    { toFun := fun w u => w (Fin.castAdd 12 u)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

  let L_col_of : Fin M₃_ext.n → ((Fin M₃_ext.n → ℝ) →ₗ[ℝ] R3) :=
    fun v => Fintype.linearCombination ℝ (fun x => pos_graft x - pos_graft v)

  let isBdryV : Fin M₃_ext.n → Prop :=
    fun v =>
      (∃ u : Fin K_keep.n, v = Fin.castAdd 12 u ∧ ι_keep (Pi.single u 1) ∈ S_out_target) ∨
      (∃ j : Fin 4, v = v_r2₃ j)

  let B_set : Set (Fin M₃_ext.n → ℝ) := S_bdry₃_ext ∪ S_mid₃

  let L_star : Fin M₃_ext.n → ((Fin M₃_ext.n → ℝ) →ₗ[ℝ] R3) :=
    Fin.addCases
      (fun u =>
        if u ∈ V_mid then L_col_of (Fin.castAdd 12 u)
        else (L_keep u).comp π_keep)
      (fun k =>
        if hk8 : k.val < 8 then L_col_of (Fin.natAdd K_keep.n k)
        else Classical.choose (hVr2_stars ⟨k.val - 8, by omega⟩))

  have hBset_sub_carr : B_set ⊆ M₃_ext.carrier := by
    rintro w (hw_b | hw_m)
    · exact hw_b.1
    · exact hSmid3_sub_carr hw_m

  have hBset_sat : ∀ w ∈ B_set, ∀ i : Fin M₃_ext.n, 0 < w i → isBdryV i := by
    rintro w (hw_b | hw_m) i hwi
    · have hw_carr : w ∈ M₃_ext.carrier := hw_b.1
      rw [hM3_carrier_split] at hw_carr
      rcases hw_carr with ⟨x, hx_k, rfl⟩ | hw_g
      · refine Fin.addCases (fun u => ?_) (fun k => ?_) i hwi
        · intro hpos_u
          rw [hPush_cast_apply] at hpos_u
          have hι_in : ι₂_ext (ι_keep x) ∈ ι₂_ext '' S_out_target := by
            rw [← hι3_pushKeep]; exact hw_b.2
          rcases hι_in with ⟨s, hs_out, hs_eq⟩
          have hx_M : ι_keep x ∈ M₂_ext.carrier := (hSub_ιkeep_Rexc ⟨x, hx_k, rfl⟩).1
          have hs_M : s ∈ M₂_ext.carrier := (hSout_sub_Rexc hs_out).1
          have hEq_s : ι_keep x = s := hInj_ι2ext hx_M hs_M hs_eq.symm
          exact Or.inl ⟨u, rfl, hSat_Sout x hx_k (hEq_s ▸ hs_out) u hpos_u⟩
        · intro hpos_k
          rw [hPush_nat_apply] at hpos_k
          linarith
      · exfalso
        have hmem_g : ι₃_ext w ∈ ι₃_ext '' graftCarrier := ⟨w, hw_g, rfl⟩
        rw [hImg_graftCarrier] at hmem_g
        rcases hmem_g with ⟨u_g, ⟨hu_cl, _⟩, hu_eq⟩
        have hmem_α : ι₃_ext w ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_gap :=
          hu_eq ▸ ⟨u_g, hClosedMonoHom hrmid_pos (le_of_lt hrmid_lt_α) hu_cl, rfl⟩
        exact Set.disjoint_left.mp hDisj_Sout_α hw_b.2 hmem_α
    · rcases Set.mem_iUnion.mp hw_m with ⟨j₀, hw_j₀⟩
      have hi_mem : i ∈ (Finset.univ.erase j₀).image v_r2₃ := by
        by_contra hn; have := hw_j₀.2.2 i hn; linarith
      rcases Finset.mem_image.mp hi_mem with ⟨j, _, rfl⟩
      exact Or.inr ⟨j, rfl⟩

  
  have hOpen_Ucol : IsOpen (wtOpenHomTet α_gap \ wtClosedHomTet r₂) := by
    have hCont_fc : ∀ m : Fin 4, Continuous (mheTetFaceCoord m) := by
      intro m
      fin_cases m <;> dsimp [mheTetFaceCoord]
      · exact (((continuous_const.sub (hCont_coord 0)).sub (hCont_coord 1)).sub (hCont_coord 2))
      · exact hCont_coord 0
      · exact hCont_coord 1
      · exact hCont_coord 2
    have hOpen_α : IsOpen (wtOpenHomTet α_gap) := by
      have hEq : wtOpenHomTet α_gap =
          ⋂ m : Fin 4, {u : R3 | (1 - α_gap) / 4 < mheTetFaceCoord m u} := by
        ext u; rw [hOpenHom_iff hα_pos]; simp
      rw [hEq]
      exact isOpen_iInter_of_finite fun m => isOpen_lt continuous_const (hCont_fc m)
    have hClosed_r2 : IsClosed (wtClosedHomTet r₂) := by
      have hEq : wtClosedHomTet r₂ =
          ⋂ m : Fin 4, {u : R3 | (1 - r₂) / 4 ≤ mheTetFaceCoord m u} := by
        ext u; rw [hClosedHom_iff hr2_pos]; simp
      rw [hEq]
      exact isClosed_iInter fun m => isClosed_le continuous_const (hCont_fc m)
    exact hOpen_α.sdiff hClosed_r2

  have hColStar_helper : ∀ v : Fin M₃_ext.n,
      pos_graft v ∈ wtOpenHomTet α_gap \ wtClosedHomTet r₂ →
      ι₃_ext (Pi.single v 1) = zhStdTetEmbed W₁₁.n t₀ (pos_graft v) →
      (∀ t ∈ M₃_ext.tets, v ∈ zhTetFinset t →
        t ∈ graftTets ∨ ∃ u ∈ V_mid, Fin.castAdd 12 u ∈ zhTetFinset t) →
      L_col_of v (Pi.single v 1) = 0 ∧
      Set.InjOn (L_col_of v) (M₃_ext.closedStar v) ∧
      ∃ r : ℝ, 0 < r ∧ Metric.ball (0 : R3) r ⊆ L_col_of v '' M₃_ext.closedStar v := by
    intro v hpos_in hι_v hInc_col
    have hL_eval : ∀ w : Fin M₃_ext.n → ℝ, (∑ x : Fin M₃_ext.n, w x) = 1 →
        L_col_of v w = graftMap w - pos_graft v := by
      intro w hw_sum
      dsimp [L_col_of, graftMap]
      rw [Fintype.linearCombination_apply, Fintype.linearCombination_apply]
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw_sum, one_smul]
      rfl
    refine ⟨?_, ?_, ?_⟩
    · dsimp [L_col_of]
      rw [Fintype.linearCombination_apply_single, sub_self, smul_zero]
    · rintro w₁ ⟨t₁, ht₁, hvt₁, hw₁⟩ w₂ ⟨t₂, ht₂, hvt₂, hw₂⟩ hEq
      rw [hL_eval w₁ hw₁.2.1, hL_eval w₂ hw₂.2.1] at hEq
      have hg_eq : graftMap w₁ = graftMap w₂ := sub_left_inj.mp hEq
      have hEmb₁ := (hCollarTet_props t₁ ht₁ (hInc_col t₁ ht₁ hvt₁)).2 w₁ hw₁
      have hEmb₂ := (hCollarTet_props t₂ ht₂ (hInc_col t₂ ht₂ hvt₂)).2 w₂ hw₂
      exact hInj_ι3ext ⟨t₁, ht₁, hw₁⟩ ⟨t₂, ht₂, hw₂⟩ (by rw [hEmb₁, hEmb₂, hg_eq])
    · let nonInc := M₃_ext.tets.toFinset.filter (fun t => v ∉ zhTetFinset t)
      let K_non_W : Set (Fin W₁₁.n → ℝ) :=
        ⋃ t ∈ nonInc, ι₃_ext '' zhSimplexCarrier M₃_ext.n (zhTetFinset t)
      have hCl_Knon : IsClosed K_non_W :=
        (nonInc.isCompact_biUnion fun t _ =>
          (hComp_simp M₃_ext.n (zhTetFinset t)).image hCont_ι3ext).isClosed
      have hCont_tetEmb : Continuous (zhStdTetEmbed W₁₁.n t₀) := by
        have hEq : zhStdTetEmbed W₁₁.n t₀ = fun u : R3 =>
            (1 - u 0 - u 1 - u 2) • Pi.single t₀.1 (1 : ℝ) +
            u 0 • Pi.single t₀.2.1 (1 : ℝ) +
            u 1 • Pi.single t₀.2.2.1 (1 : ℝ) +
            u 2 • Pi.single t₀.2.2.2 (1 : ℝ) := by
          funext u; simp [zhStdTetEmbed, zhTetBaryComb]
        rw [hEq]
        exact ((((((continuous_const.sub (hCont_coord 0)).sub (hCont_coord 1)).sub
          (hCont_coord 2)).smul continuous_const).add
          ((hCont_coord 0).smul continuous_const)).add
          ((hCont_coord 1).smul continuous_const)).add
          ((hCont_coord 2).smul continuous_const)
      let V_good : Set R3 :=
        (wtOpenHomTet α_gap \ wtClosedHomTet r₂) \ ((zhStdTetEmbed W₁₁.n t₀) ⁻¹' K_non_W)
      have hOpen_Vgood : IsOpen V_good :=
        hOpen_Ucol.sdiff (hCl_Knon.preimage hCont_tetEmb)
      have hpos_in_Vgood : pos_graft v ∈ V_good := by
        refine ⟨hpos_in, ?_⟩
        change zhStdTetEmbed W₁₁.n t₀ (pos_graft v) ∉ K_non_W
        rw [← hι_v]
        intro hmem_non
        rcases Set.mem_iUnion₂.mp hmem_non with ⟨t', ht'_filt, w', hw'_simp, hw'_eq⟩
        have ht'_in : t' ∈ M₃_ext.tets := List.mem_toFinset.mp (Finset.mem_filter.mp ht'_filt).1
        have hv_notin : v ∉ zhTetFinset t' := (Finset.mem_filter.mp ht'_filt).2
        obtain ⟨t_v, ht_v, hv_tv⟩ := hM3_vcov v
        have hsingle_carr : Pi.single v 1 ∈ M₃_ext.carrier := by
          refine ⟨t_v, ht_v, fun i => ?_, ?_, fun i hi => ?_⟩
          · by_cases h : i = v <;>
              simp only [Pi.single_apply, h, ↓reduceIte, zero_le_one, le_refl]
          · simp only [Fintype.sum_pi_single', Finset.mem_univ, ↓reduceIte]
          · have hne : i ≠ v := fun h => hi (h ▸ hv_tv)
            simp only [Pi.single_apply, hne, ↓reduceIte]
        have hw'_eq_single : w' = Pi.single v 1 :=
          hInj_ι3ext ⟨t', ht'_in, hw'_simp⟩ hsingle_carr hw'_eq
        have h0 : w' v = 0 := hw'_simp.2.2 v hv_notin
        rw [hw'_eq_single, Pi.single_eq_same] at h0
        norm_num at h0
      obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hOpen_Vgood (pos_graft v) hpos_in_Vgood
      refine ⟨r, hr_pos, fun d hd => ?_⟩
      let y : R3 := pos_graft v + d
      have hy_ball : y ∈ Metric.ball (pos_graft v) r := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hd_norm : ‖d‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hd
        simpa [y] using hd_norm
      have hy_good : y ∈ V_good := hr_ball hy_ball
      have hy_in_M3 : zhStdTetEmbed W₁₁.n t₀ y ∈ ι₃_ext '' M₃_ext.carrier := by
        rw [hImg_M3ext]
        exact hCollar_α_in_Rexc ⟨y, ⟨hOpenSubClosedHom α_gap hy_good.1.1,
          fun hr2_op => hy_good.1.2 (hOpenSubClosedHom r₂ hr2_op)⟩, rfl⟩
      rcases hy_in_M3 with ⟨w, ⟨t, ht, hwt⟩, hw_eq⟩
      have hv_in_t : v ∈ zhTetFinset t := by
        by_contra hv_not
        have hmem_non : zhStdTetEmbed W₁₁.n t₀ y ∈ K_non_W := by
          rw [← hw_eq]
          exact Set.mem_iUnion₂.mpr
            ⟨t, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ht, hv_not⟩, w, hwt, rfl⟩
        exact hy_good.2 hmem_non
      refine ⟨w, ⟨t, ht, hv_in_t, hwt⟩, ?_⟩
      rw [hL_eval w hwt.2.1, ← hRead_ι3_eq_graftMap, hw_eq, hRead_emb]
      dsimp [y]; abel

  have hLstar_all : ∀ v : Fin M₃_ext.n,
      L_star v (Pi.single v 1) = 0 ∧
      Set.InjOn (L_star v) (M₃_ext.closedStar v) ∧
      (¬ isBdryV v →
        ∃ r : ℝ, 0 < r ∧ Metric.ball (0 : R3) r ⊆ L_star v '' M₃_ext.closedStar v) ∧
      (isBdryV v →
        (∀ w ∈ M₃_ext.closedStar v, 0 ≤ (L_star v w) 2 ∧ ((L_star v w) 2 = 0 ↔ w ∈ B_set)) ∧
        ∃ r : ℝ, 0 < r ∧ {x ∈ Metric.ball (0 : R3) r | 0 ≤ x 2} ⊆ L_star v '' M₃_ext.closedStar v) := by
    intro v
    refine Fin.addCases (fun u => ?_) (fun k => ?_) v
    · dsimp [L_star]
      rw [Fin.addCases_left]
      by_cases hu_mid : u ∈ V_mid
      · rw [if_pos hu_mid]
        have hnot_bdry : ¬ isBdryV (Fin.castAdd 12 u) := by
          rintro (⟨u', hu'_eq, hu'_in⟩ | ⟨j, hj_eq⟩)
          · have : u' = u := hInj_cast12 hu'_eq.symm
            subst this
            have h1 : ι₂_ext (ι_keep (Pi.single u' 1)) ∈ ι₂_ext '' S_out_target :=
              ⟨_, hu'_in, rfl⟩
            have h2 : ι₂_ext (ι_keep (Pi.single u' 1)) ∈
                zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_gap := by
              rw [(hPos_Vmid u' hu_mid).2]
              exact ⟨pos_keep u',
                hClosedMonoHom hrmid_pos (le_of_lt hrmid_lt_α) (hPos_Vmid u' hu_mid).1.1, rfl⟩
            exact Set.disjoint_left.mp hDisj_Sout_α h1 h2
          · exact hCast_ne_nat u ⟨8 + j.val, by omega⟩ hj_eq
        have hpos_in : pos_graft (Fin.castAdd 12 u) ∈ wtOpenHomTet α_gap \ wtClosedHomTet r₂ := by
          rw [hPosGraft_cast u]
          refine ⟨hClosedSubOpenHom hrmid_pos hrmid_lt_α (hPos_Vmid u hu_mid).1.1, ?_⟩
          intro hr2
          exact (hPos_Vmid u hu_mid).1.2 (hClosedSubOpenHom hr2_pos hr2_lt_rmid hr2)
        have hι_v : ι₃_ext (Pi.single (Fin.castAdd 12 u) 1) =
            zhStdTetEmbed W₁₁.n t₀ (pos_graft (Fin.castAdd 12 u)) := by
          rw [hι3_single_cast u, (hPos_Vmid u hu_mid).2, hPosGraft_cast u]
        obtain ⟨h0, hInj, hBall⟩ := hColStar_helper (Fin.castAdd 12 u) hpos_in hι_v
          (fun t _ hvt => Or.inr ⟨u, hu_mid, hvt⟩)
        exact ⟨h0, hInj, fun _ => hBall, fun hb => False.elim (hnot_bdry hb)⟩
      · rw [if_neg hu_mid]
        obtain ⟨hL0, hL_inj, hL_int, hL_bdry⟩ := hLkeep_spec u hu_mid
        have hBdry_iff : isBdryV (Fin.castAdd 12 u) ↔ ι_keep (Pi.single u 1) ∈ S_out_target := by
          constructor
          · rintro (⟨u', hu'_eq, hu'_in⟩ | ⟨j, hj_eq⟩)
            · exact (hInj_cast12 hu'_eq.symm) ▸ hu'_in
            · exact False.elim (hCast_ne_nat u ⟨8 + j.val, by omega⟩ hj_eq)
          · exact fun h => Or.inl ⟨u, rfl, h⟩
        have hStar_eq : M₃_ext.closedStar (Fin.castAdd 12 u) =
            wtPushBaryLin (Fin.castAdd 12) '' K_keep.closedStar u := by
          ext w
          constructor
          · rintro ⟨t, ht, hvt, hwt⟩
            rcases List.mem_append.mp ht with ht_k | ht_g
            · rcases List.mem_map.mp ht_k with ⟨q, hq, rfl⟩
              rw [hTetFinset_mapKeep] at hvt
              rcases Finset.mem_image.mp hvt with ⟨u', hu'q, hu'_eq⟩
              have hu_q : u ∈ zhTetFinset q := (hInj_cast12 hu'_eq) ▸ hu'q
              rw [hTetFinset_mapKeep, ← hPushSimp_eq (Fin.castAdd 12) (zhTetFinset q) hInj_cast12] at hwt
              rcases hwt with ⟨x, hxq, rfl⟩
              exact ⟨x, ⟨q, hq, hu_q, hxq⟩, rfl⟩
            · exact False.elim (hu_mid (hGraft_cast_Vmid t ht_g u hvt))
          · rintro ⟨x, ⟨q, hq, huq, hxq⟩, rfl⟩
            refine ⟨mapTetKeep q, List.mem_append_left _ (List.mem_map_of_mem hq), ?_, ?_⟩
            · rw [hTetFinset_mapKeep]; exact Finset.mem_image_of_mem _ huq
            · rw [hTetFinset_mapKeep, ← hPushSimp_eq (Fin.castAdd 12) (zhTetFinset q) hInj_cast12]
              exact ⟨x, hxq, rfl⟩
        have hπ_push : ∀ x : Fin K_keep.n → ℝ, π_keep (wtPushBaryLin (Fin.castAdd 12) x) = x := by
          intro x; ext i; exact hPush_cast_apply x i
        have hImg_star :
            ((L_keep u).comp π_keep) '' M₃_ext.closedStar (Fin.castAdd 12 u) =
              L_keep u '' K_keep.closedStar u := by
          rw [hStar_eq, ← Set.image_comp]
          have hComp : ((L_keep u).comp π_keep) ∘ wtPushBaryLin (Fin.castAdd 12) = L_keep u := by
            funext x; dsimp; rw [hπ_push x]
          rw [hComp]
        refine ⟨?_, ?_, ?_, ?_⟩
        · have hsingle_eq : π_keep (Pi.single (Fin.castAdd 12 u) 1) = Pi.single u 1 := by
            ext i; dsimp [π_keep]; simp [Pi.single_apply, hInj_cast12.eq_iff]
          dsimp; rw [hsingle_eq, hL0]
        · intro w₁ hw₁ w₂ hw₂ hEq
          rw [hStar_eq] at hw₁ hw₂
          rcases hw₁ with ⟨x₁, hx₁, rfl⟩
          rcases hw₂ with ⟨x₂, hx₂, rfl⟩
          dsimp at hEq
          rw [hπ_push x₁, hπ_push x₂] at hEq
          rw [hL_inj hx₁ hx₂ hEq]
        · intro hnot_b
          rw [hImg_star]
          exact hL_int (mt hBdry_iff.mpr hnot_b)
        · intro hb
          have hb_u : ι_keep (Pi.single u 1) ∈ S_out_target := hBdry_iff.mp hb
          obtain ⟨hZ_iff, hHalf⟩ := hL_bdry hb_u
          refine ⟨fun w hw => ?_, by rwa [hImg_star]⟩
          have hw_star := hw
          rw [hStar_eq] at hw_star
          rcases hw_star with ⟨x, hx, rfl⟩
          dsimp
          rw [hπ_push x]
          obtain ⟨h_nn, h_zero⟩ := hZ_iff x hx
          refine ⟨h_nn, h_zero.trans ?_⟩
          have hx_carr : x ∈ K_keep.carrier := by
            rcases hx with ⟨q, hq, _, hxq⟩; exact ⟨q, hq, hxq⟩
          have hnot_mid : wtPushBaryLin (Fin.castAdd 12) x ∉ S_mid₃ := by
            intro hmid
            rcases Set.mem_iUnion.mp hmid with ⟨j₀, hj₀⟩
            have hsum0 : (∑ v : Fin M₃_ext.n, wtPushBaryLin (Fin.castAdd 12) x v) = 0 := by
              rw [Fin.sum_univ_add]
              have h1 : (∑ i : Fin K_keep.n,
                  wtPushBaryLin (Fin.castAdd 12) x (Fin.castAdd 12 i)) = 0 := by
                refine Finset.sum_eq_zero fun i _ => hj₀.2.2 _ ?_
                intro hmem
                rcases Finset.mem_image.mp hmem with ⟨j, _, hj_eq⟩
                exact hCast_ne_nat i ⟨8 + j.val, by omega⟩ hj_eq.symm
              have h2 : (∑ k : Fin 12,
                  wtPushBaryLin (Fin.castAdd 12) x (Fin.natAdd K_keep.n k)) = 0 :=
                Finset.sum_eq_zero fun k _ => hPush_nat_apply x k
              linarith
            linarith [hj₀.2.1]
          constructor
          · intro hx_out
            refine Or.inl ⟨?_, ?_⟩
            · rw [hM3_carrier_split]; exact Or.inl ⟨x, hx_carr, rfl⟩
            · rw [hι3_pushKeep]; exact ⟨ι_keep x, hx_out, rfl⟩
          · rintro (hw_b | hw_m)
            · rcases hw_b.2 with ⟨s, hs_out, hs_eq⟩
              rw [hι3_pushKeep] at hs_eq
              have hx_M : ι_keep x ∈ M₂_ext.carrier := (hSub_ιkeep_Rexc ⟨x, hx_carr, rfl⟩).1
              have hs_M : s ∈ M₂_ext.carrier := (hSout_sub_Rexc hs_out).1
              exact (hInj_ι2ext hx_M hs_M hs_eq.symm) ▸ hs_out
            · exact False.elim (hnot_mid hw_m)
    · dsimp [L_star]
      rw [Fin.addCases_right]
      by_cases hk8 : k.val < 8
      · rw [dif_pos hk8]
        have hnot_bdry : ¬ isBdryV (Fin.natAdd K_keep.n k) := by
          rintro (⟨u, hu_eq, _⟩ | ⟨j, hj_eq⟩)
          · exact hCast_ne_nat u k hu_eq.symm
          · have hv := congrArg Fin.val hj_eq
            simp only [v_r2₃, Fin.coe_natAdd] at hv
            omega
        have hpos_in : pos_graft (Fin.natAdd K_keep.n k) ∈
            wtOpenHomTet α_gap \ wtClosedHomTet r₂ := by
          refine ⟨Set.Subset.trans (hOpenSubClosedHom r_mid)
            (hClosedSubOpenHom hrmid_pos hrmid_lt_α) (hPosGraft_nat_open k), ?_⟩
          simpa using hPosGraft_nat8_not_r2 ⟨k.val, hk8⟩
        obtain ⟨h0, hInj, hBall⟩ := hColStar_helper (Fin.natAdd K_keep.n k) hpos_in
          (hι3_single_nat k)
          (fun t ht hvt => by
            rcases List.mem_append.mp ht with ht_k | ht_g
            · rcases List.mem_map.mp ht_k with ⟨q, _, rfl⟩
              rw [hTetFinset_mapKeep] at hvt
              rcases Finset.mem_image.mp hvt with ⟨u, _, hu_eq⟩
              exact False.elim (hCast_ne_nat u k hu_eq)
            · exact Or.inl ht_g)
        exact ⟨h0, hInj, fun _ => hBall, fun hb => False.elim (hnot_bdry hb)⟩
      · rw [dif_neg hk8]
        let j : Fin 4 := ⟨k.val - 8, by have := k.isLt; omega⟩
        have hk_eq : Fin.natAdd K_keep.n k = v_r2₃ j := by
          ext; simp only [v_r2₃, j, Fin.coe_natAdd]; have := k.isLt; omega
        have h_is_bdry : isBdryV (v_r2₃ j) := Or.inr ⟨j, rfl⟩
        obtain ⟨h0, hInj, hZ, hHalf⟩ := Classical.choose_spec (hVr2_stars j)
        rw [hk_eq]
        refine ⟨h0, hInj, fun hn => False.elim (hn h_is_bdry), fun _ => ⟨?_, 1 / 4, by norm_num, hHalf⟩⟩
        intro w hw
        obtain ⟨h_nn, h_iff⟩ := hZ w hw
        refine ⟨h_nn, h_iff.trans ?_⟩
        constructor
        · exact fun hm => Or.inr hm
        · rintro (hw_b | hm)
          · exfalso
            rcases hw with ⟨t, ht, hvt, hwt⟩
            obtain ⟨pat, hpat_mem, hpat_eq⟩ := hOuterShell3.2.2.2.2.2.2.2 t ht ⟨j, hvt⟩
            have ht_g : t ∈ graftTets := by
              rw [hpat_eq]; exact hGraft_hasPat pat hpat_mem
            have hEmb_w := hι3_on_graftTet t ht_g w hwt
            have hu_in_α : graftMap w ∈ wtClosedHomTet α_gap := by
              have hmem_g : graftMap w ∈ graftMap '' graftCarrier := ⟨w, ⟨t, ht_g, hwt⟩, rfl⟩
              rw [hImg_graftMap] at hmem_g
              exact hClosedMonoHom hrmid_pos (le_of_lt hrmid_lt_α) hmem_g.1
            exact Set.disjoint_left.mp hDisj_Sout_α hw_b.2
              (hEmb_w ▸ ⟨graftMap w, hu_in_α, rfl⟩)
          · exact hm

  
  obtain ⟨hMan_M3ext, hBdry_M3ext, hBdryFace_iff⟩ :=
    mhe_linear_star_man3_to_orientable_pl
      star_shaped_simplicial_cone_cube_and_halfcube_charts
      M₃_ext isBdryV B_set L_star
      hM3_ne hM3_nodup hM3_card4 hM3_vcov hM3_ori
      hBset_sub_carr hBset_sat hLstar_all

  
  let f_plus_neg_ext : Finset (Fin M₃_ext.n) := f_neg_keep.image (Fin.castAdd 12)
  let f_plus_pos_ext : Finset (Fin M₃_ext.n) := f_pos_keep.image (Fin.castAdd 12)

  have hConv_lid : ∀ {c : ℝ} {U₀ U₁ U₂ : R3},
      |c| = 1 / 2 →
      (∀ k : Fin 3, let U := ![U₀, U₁, U₂] k; |U 0| < 1 ∧ |U 1| < 1 ∧ U 2 = c) →
      convexHull ℝ ({U₀, U₁, U₂} : Set R3) ⊆ {u : R3 | u ∈ closedCube3 1 ∧ |u 2| = 1 / 2} := by
    intro c U₀ U₁ U₂ hc hU
    have hConv_set : Convex ℝ {u : R3 | u ∈ closedCube3 1 ∧ u 2 = c} := by
      intro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ a b ha hb hab
      refine ⟨fun i => ?_, ?_⟩
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        calc |a * x i + b * y i|
            ≤ |a * x i| + |b * y i| := abs_add_le _ _
          _ = a * |x i| + b * |y i| := by
              rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
          _ ≤ a * 1 + b * 1 :=
              add_le_add (mul_le_mul_of_nonneg_left (hx1 i) ha)
                (mul_le_mul_of_nonneg_left (hy1 i) hb)
          _ = 1 := by linarith
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx2, hy2]
        calc a * c + b * c = (a + b) * c := by ring
          _ = c := by rw [hab, one_mul]
    have hSub_verts : ({U₀, U₁, U₂} : Set R3) ⊆ {u : R3 | u ∈ closedCube3 1 ∧ u 2 = c} := by
      rintro u (rfl | rfl | rfl)
      · obtain ⟨h0, h1, h2⟩ := hU 0
        change |u 0| < 1 at h0; change |u 1| < 1 at h1; change u 2 = c at h2
        refine ⟨hFin3 (le_of_lt h0) (le_of_lt h1) (by rw [h2]; linarith [hc]), h2⟩
      · obtain ⟨h0, h1, h2⟩ := hU 1
        change |u 0| < 1 at h0; change |u 1| < 1 at h1; change u 2 = c at h2
        refine ⟨hFin3 (le_of_lt h0) (le_of_lt h1) (by rw [h2]; linarith [hc]), h2⟩
      · obtain ⟨h0, h1, h2⟩ := hU 2
        change |u 0| < 1 at h0; change |u 1| < 1 at h1; change u 2 = c at h2
        refine ⟨hFin3 (le_of_lt h0) (le_of_lt h1) (by rw [h2]; linarith [hc]), h2⟩
    exact Set.Subset.trans (convexHull_min hSub_verts hConv_set)
      (fun u ⟨hu1, hu2⟩ => ⟨hu1, by rw [hu2, hc]⟩)

  have hf_pn_img :
      ι₃_ext '' zhSimplexCarrier M₃_ext.n f_plus_neg_ext =
        (ι₂_ext ∘ E_Δ) '' convexHull ℝ {U_neg₀, U_neg₁, U_neg₂} := by
    dsimp [f_plus_neg_ext]
    rw [← hPushSimp_eq (Fin.castAdd 12) f_neg_keep hInj_cast12, ← Set.image_comp]
    have hComp : ι₃_ext ∘ wtPushBaryLin (Fin.castAdd 12) = ι₂_ext ∘ ι_keep :=
      funext hι3_pushKeep
    rw [hComp, Set.image_comp, hf_neg_img, ← Set.image_comp]

  have hf_pp_img :
      ι₃_ext '' zhSimplexCarrier M₃_ext.n f_plus_pos_ext =
        (ι₂_ext ∘ E_Δ) '' convexHull ℝ {U_pos₀, U_pos₁, U_pos₂} := by
    dsimp [f_plus_pos_ext]
    rw [← hPushSimp_eq (Fin.castAdd 12) f_pos_keep hInj_cast12, ← Set.image_comp]
    have hComp : ι₃_ext ∘ wtPushBaryLin (Fin.castAdd 12) = ι₂_ext ∘ ι_keep :=
      funext hι3_pushKeep
    rw [hComp, Set.image_comp, hf_pos_img, ← Set.image_comp]

  have hf_pn_tet_M3 : ∃ t ∈ M₃_ext.tets, f_plus_neg_ext ⊆ zhTetFinset t := by
    obtain ⟨q, hq, hsub⟩ := hf_neg_tet
    refine ⟨mapTetKeep q, List.mem_append_left _ (List.mem_map_of_mem hq), ?_⟩
    rw [hTetFinset_mapKeep]
    exact Finset.image_subset_image hsub

  have hf_pp_tet_M3 : ∃ t ∈ M₃_ext.tets, f_plus_pos_ext ⊆ zhTetFinset t := by
    obtain ⟨q, hq, hsub⟩ := hf_pos_tet
    refine ⟨mapTetKeep q, List.mem_append_left _ (List.mem_map_of_mem hq), ?_⟩
    rw [hTetFinset_mapKeep]
    exact Finset.image_subset_image hsub

  have hf_pn_sub : zhSimplexCarrier M₃_ext.n f_plus_neg_ext ⊆ S_bdry₃_ext := by
    obtain ⟨t, ht, hsub⟩ := hf_pn_tet_M3
    intro w hw
    refine ⟨⟨t, ht, hw.1, hw.2.1, fun i hi => hw.2.2 i (fun hif => hi (hsub hif))⟩, ?_⟩
    have hmem_img : ι₃_ext w ∈ ι₃_ext '' zhSimplexCarrier M₃_ext.n f_plus_neg_ext := ⟨w, hw, rfl⟩
    rw [hf_pn_img] at hmem_img
    rcases hmem_img with ⟨u, hu_conv, hu_eq⟩
    have hu_lid := hConv_lid (by norm_num : |(-(1 / 2 : ℝ))| = 1 / 2) hU_neg_mem hu_conv
    rw [← hu_eq]
    exact ⟨E_Δ u, Or.inr ⟨u, hu_lid, rfl⟩, rfl⟩

  have hf_pp_sub : zhSimplexCarrier M₃_ext.n f_plus_pos_ext ⊆ S_bdry₃_ext := by
    obtain ⟨t, ht, hsub⟩ := hf_pp_tet_M3
    intro w hw
    refine ⟨⟨t, ht, hw.1, hw.2.1, fun i hi => hw.2.2 i (fun hif => hi (hsub hif))⟩, ?_⟩
    have hmem_img : ι₃_ext w ∈ ι₃_ext '' zhSimplexCarrier M₃_ext.n f_plus_pos_ext := ⟨w, hw, rfl⟩
    rw [hf_pp_img] at hmem_img
    rcases hmem_img with ⟨u, hu_conv, hu_eq⟩
    have hu_lid := hConv_lid (by norm_num : |(1 / 2 : ℝ)| = 1 / 2) hU_pos_mem hu_conv
    rw [← hu_eq]
    exact ⟨E_Δ u, Or.inr ⟨u, hu_lid, rfl⟩, rfl⟩

  have hf_pn_bdry : M₃_ext.isBdryFace f_plus_neg_ext := by
    rw [hBdryFace_iff]
    refine ⟨?_, hf_pn_tet_M3, Set.Subset.trans hf_pn_sub Set.subset_union_left⟩
    dsimp [f_plus_neg_ext]
    rw [Finset.card_image_of_injective _ hInj_cast12]
    exact hf_neg_card

  have hf_pp_bdry : M₃_ext.isBdryFace f_plus_pos_ext := by
    rw [hBdryFace_iff]
    refine ⟨?_, hf_pp_tet_M3, Set.Subset.trans hf_pp_sub Set.subset_union_left⟩
    dsimp [f_plus_pos_ext]
    rw [Finset.card_image_of_injective _ hInj_cast12]
    exact hf_pos_card

  have hA_fn_ex :
      ∃ A_fn : R3 →ᵃ[ℝ] (Fin M₃_ext.n → ℝ),
        ∀ u ∈ convexHull ℝ {U_neg₀, U_neg₁, U_neg₂},
          A_fn u ∈ zhSimplexCarrier M₃_ext.n f_plus_neg_ext ∧
          ι₃_ext (A_fn u) = ι₂_ext (E_Δ u) := by
    refine ⟨(wtPushBaryLin (Fin.castAdd 12)).toAffineMap.comp A_fn_keep, fun u hu => ?_⟩
    obtain ⟨h1, h2⟩ := hA_fn_keep u hu
    refine ⟨?_, ?_⟩
    · dsimp [f_plus_neg_ext]
      rw [← hPushSimp_eq (Fin.castAdd 12) f_neg_keep hInj_cast12]
      exact ⟨A_fn_keep u, h1, rfl⟩
    · change ι₃_ext (wtPushBaryLin (Fin.castAdd 12) (A_fn_keep u)) = ι₂_ext (E_Δ u)
      rw [hι3_pushKeep, h2]

  have hA_fp_ex :
      ∃ A_fp : R3 →ᵃ[ℝ] (Fin M₃_ext.n → ℝ),
        ∀ u ∈ convexHull ℝ {U_pos₀, U_pos₁, U_pos₂},
          A_fp u ∈ zhSimplexCarrier M₃_ext.n f_plus_pos_ext ∧
          ι₃_ext (A_fp u) = ι₂_ext (E_Δ u) := by
    refine ⟨(wtPushBaryLin (Fin.castAdd 12)).toAffineMap.comp A_fp_keep, fun u hu => ?_⟩
    obtain ⟨h1, h2⟩ := hA_fp_keep u hu
    refine ⟨?_, ?_⟩
    · dsimp [f_plus_pos_ext]
      rw [← hPushSimp_eq (Fin.castAdd 12) f_pos_keep hInj_cast12]
      exact ⟨A_fp_keep u, h1, rfl⟩
    · change ι₃_ext (wtPushBaryLin (Fin.castAdd 12) (A_fp_keep u)) = ι₂_ext (E_Δ u)
      rw [hι3_pushKeep, h2]

  exact ⟨r'_3, M₃_ext, ι₃_ext, S_bdry₃_ext, S_mid₃, v_r2₃, v_r3'₃,
    f_plus_neg_ext, f_plus_pos_ext,
    U_neg₀, U_neg₁, U_neg₂, U_pos₀, U_pos₁, U_pos₂,
    hr2_lt_r'3, hr'3_lt_r3, hMan_M3ext, hInj_ι3ext, hImg_M3ext,
    hCl_Sbdry3_ext, hCl_Smid3, hDisj_S3ext_Smid3, hBdry_M3ext, hOuterShell3,
    hImg_Sbdry3_ext,
    hf_pn_bdry, hf_pn_sub, hU_neg_mem, hU_neg_det, hf_pn_img, hA_fn_ex,
    hf_pp_bdry, hf_pp_sub, hU_pos_mem, hU_pos_det, hf_pp_img, hA_fp_ex⟩


theorem oisg_carrier_inj_and_hom_tet_disjoint : ∀ (W₁₁ M_out M_col : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι_out : (Fin M_out.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (ι_col : (Fin M_col.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (S_out S_mid_out : Set (Fin M_out.n → ℝ))
      (S_mid_col B_in_col : Set (Fin M_col.n → ℝ))
      (v_r2 v_rout : Fin 4 → Fin M_out.n)
      (w_r2 w_r1 : Fin 4 → Fin M_col.n)
      (r₂ r_out : ℝ),
      5 / 16 < r₂ →
      (zhTetFinset t₀).card = 4 →
      Set.InjOn ι_out M_out.carrier →
      Disjoint (ι_out '' M_out.carrier) (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r₂) →
      IsClosed S_out →
      S_out ⊆ M_out.carrier →
      wtHasOuterShell12 W₁₁ M_out t₀ ι_out S_mid_out r₂ r_out v_r2 v_rout →
      Set.InjOn ι_col M_col.carrier →
      ι_col '' M_col.carrier =
        zhStdTetEmbed W₁₁.n t₀ '' (wtClosedHomTet r₂ \ wtOpenHomTet (1 / 4)) →
      IsClosed B_in_col →
      B_in_col ⊆ M_col.carrier →
      ι_col '' B_in_col = zhStdTetEmbed W₁₁.n t₀ '' wtBdryHomTet (1 / 4) →
      wtHasInnerShell12 W₁₁ M_col t₀ ι_col S_mid_col (5 / 16) r₂ w_r2 w_r1 →
      let φ_out := oisgPhiOut M_out.n M_col.n w_r2
      let φ_col := oisgPhiCol M_out.n M_col.n v_r2 w_r2
      let M₃ := oisgMan3 M_out M_col v_r2 w_r2
      let ι₃_m := oisgIota M_out M_col ι_out ι_col w_r2
      let S_bdry₃ := wtPushBaryLin φ_out '' S_out
      let B_in₃ := wtPushBaryLin φ_col '' B_in_col
      Function.Injective φ_out ∧
      Function.Injective φ_col ∧
      (∀ j : Fin 4, φ_col (w_r2 j) = φ_out (v_r2 j)) ∧
      (∀ u : Fin M_out.n, ∀ w : Fin M_col.n,
        φ_out u = φ_col w → ∃ j : Fin 4, u = v_r2 j ∧ w = w_r2 j) ∧
      (∀ x : Fin M_out.n → ℝ, ι₃_m (wtPushBaryLin φ_out x) = ι_out x) ∧
      (∀ y : Fin M_col.n → ℝ, ι₃_m (wtPushBaryLin φ_col y) = ι_col y) ∧
      M₃.carrier =
        (wtPushBaryLin φ_out '' M_out.carrier) ∪ (wtPushBaryLin φ_col '' M_col.carrier) ∧
      (∀ x ∈ M_out.carrier, ∀ y ∈ M_col.carrier,
        ι_out x = ι_col y →
        x ∈ S_mid_out ∧ y ∈ S_mid_col ∧ wtPushBaryLin φ_out x = wtPushBaryLin φ_col y) ∧
      Set.InjOn ι₃_m M₃.carrier ∧
      ι₃_m '' M₃.carrier = (ι_out '' M_out.carrier) ∪ (ι_col '' M_col.carrier) ∧
      Disjoint (ι₃_m '' M₃.carrier) (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet (1 / 4)) ∧
      IsClosed S_bdry₃ ∧
      IsClosed B_in₃ ∧
      Disjoint S_bdry₃ B_in₃ ∧
      ι₃_m '' S_bdry₃ = ι_out '' S_out ∧
      ι₃_m '' B_in₃ = zhStdTetEmbed W₁₁.n t₀ '' wtBdryHomTet (1 / 4) :=
by
  intro W₁₁ M_out M_col t₀ ι_out ι_col S_out S_mid_out S_mid_col B_in_col
    v_r2 v_rout w_r2 w_r1 r₂ r_out
    hr₂_lo hCard4 hInj_out hDisj_out_r2 hCl_Sout hSout_sub hSh_out
    hInj_col hImg_col hCl_Bin_col hBin_sub hImg_Bin_col hSh_col
    φ_out φ_col M₃ ι₃_m S_bdry₃ B_in₃

  
  have hInj_vr2 : Function.Injective v_r2 := hSh_out.1
  have hInj_wr2 : Function.Injective w_r2 := hSh_col.1
  have hInj_φout : Function.Injective φ_out :=
    Fin.castAdd_injective M_out.n (oisgRemCol w_r2).length
  have hφ_out_val : ∀ u : Fin M_out.n, (φ_out u).val = u.val :=
    fun u => Fin.val_castAdd (oisgRemCol w_r2).length u
  have hFindSome : ∀ j : Fin 4, oisgFindR2 w_r2 (w_r2 j) = some j := by
    intro j
    fin_cases j <;> simp [oisgFindR2, hInj_wr2.eq_iff]
  have hφ_r2 : ∀ j : Fin 4, φ_col (w_r2 j) = φ_out (v_r2 j) := by
    intro j
    dsimp only [φ_col, oisgPhiCol]
    rw [hFindSome j]
  have hNonR2_lt : ∀ w : Fin M_col.n, (∀ j : Fin 4, w ≠ w_r2 j) →
      (oisgRemCol w_r2).idxOf w < (oisgRemCol w_r2).length := by
    intro w hw
    refine List.idxOf_lt_length_of_mem ?_
    exact List.mem_filter.mpr ⟨List.mem_finRange w, decide_eq_true hw⟩
  have hNonR2_val : ∀ w : Fin M_col.n, (∀ j : Fin 4, w ≠ w_r2 j) →
      (φ_col w).val = M_out.n + (oisgRemCol w_r2).idxOf w := by
    intro w hw
    have hNone : oisgFindR2 w_r2 w = none := by
      simp [oisgFindR2, hw 0, hw 1, hw 2, hw 3]
    have hLt := hNonR2_lt w hw
    have hEq : φ_col w = Fin.natAdd M_out.n ⟨(oisgRemCol w_r2).idxOf w, hLt⟩ := by
      dsimp only [φ_col, oisgPhiCol]
      rw [hNone]
      simp only [hLt, ↓reduceDIte]
      rfl
    exact (congrArg Fin.val hEq).trans (Fin.val_natAdd M_out.n _)
  have hφ_overlap : ∀ u : Fin M_out.n, ∀ w : Fin M_col.n,
      φ_out u = φ_col w → ∃ j : Fin 4, u = v_r2 j ∧ w = w_r2 j := by
    intro u w hEq
    by_cases hex : ∃ j : Fin 4, w = w_r2 j
    · obtain ⟨j, rfl⟩ := hex
      rw [hφ_r2 j] at hEq
      exact ⟨j, hInj_φout hEq, rfl⟩
    · exfalso
      have hw : ∀ j : Fin 4, w ≠ w_r2 j := fun j hj => hex ⟨j, hj⟩
      have hval : u.val = M_out.n + (oisgRemCol w_r2).idxOf w := by
        rw [← hφ_out_val u, hEq, hNonR2_val w hw]
      have hu_lt := u.isLt
      omega
  have hInj_φcol : Function.Injective φ_col := by
    intro w₁ w₂ hEq
    by_cases hex₁ : ∃ j : Fin 4, w₁ = w_r2 j
    · obtain ⟨j₁, rfl⟩ := hex₁
      by_cases hex₂ : ∃ j : Fin 4, w₂ = w_r2 j
      · obtain ⟨j₂, rfl⟩ := hex₂
        rw [hφ_r2 j₁, hφ_r2 j₂] at hEq
        rw [hInj_vr2 (hInj_φout hEq)]
      · exfalso
        have hw₂ : ∀ j : Fin 4, w₂ ≠ w_r2 j := fun j hj => hex₂ ⟨j, hj⟩
        have hval : (v_r2 j₁).val = M_out.n + (oisgRemCol w_r2).idxOf w₂ := by
          rw [← hφ_out_val (v_r2 j₁), ← hφ_r2 j₁, hEq, hNonR2_val w₂ hw₂]
        have hlt := (v_r2 j₁).isLt
        omega
    · have hw₁ : ∀ j : Fin 4, w₁ ≠ w_r2 j := fun j hj => hex₁ ⟨j, hj⟩
      by_cases hex₂ : ∃ j : Fin 4, w₂ = w_r2 j
      · exfalso
        obtain ⟨j₂, rfl⟩ := hex₂
        have hval : (v_r2 j₂).val = M_out.n + (oisgRemCol w_r2).idxOf w₁ := by
          rw [← hφ_out_val (v_r2 j₂), ← hφ_r2 j₂, ← hEq, hNonR2_val w₁ hw₁]
        have hlt := (v_r2 j₂).isLt
        omega
      · have hw₂ : ∀ j : Fin 4, w₂ ≠ w_r2 j := fun j hj => hex₂ ⟨j, hj⟩
        have hval : M_out.n + (oisgRemCol w_r2).idxOf w₁ =
            M_out.n + (oisgRemCol w_r2).idxOf w₂ := by
          rw [← hNonR2_val w₁ hw₁, hEq, hNonR2_val w₂ hw₂]
        have hIdxEq : (oisgRemCol w_r2).idxOf w₁ = (oisgRemCol w_r2).idxOf w₂ := by omega
        have hLt₁ := hNonR2_lt w₁ hw₁
        have hLt₂ := hNonR2_lt w₂ hw₂
        have hGetEq :
            (oisgRemCol w_r2)[(oisgRemCol w_r2).idxOf w₁]'hLt₁ =
            (oisgRemCol w_r2)[(oisgRemCol w_r2).idxOf w₂]'hLt₂ := by
          simp only [hIdxEq]
        rwa [List.getElem_idxOf hLt₁, List.getElem_idxOf hLt₂] at hGetEq

  
  have hPushSingle : ∀ {n₁ n₂ : ℕ} (φ : Fin n₁ → Fin n₂) (i : Fin n₁),
      wtPushBaryLin φ (Pi.single i (1 : ℝ)) = Pi.single (φ i) (1 : ℝ) := by
    intro n₁ n₂ φ i
    ext j
    change (∑ k ∈ Finset.univ.filter (fun k => φ k = j),
      (Pi.single i (1 : ℝ) : Fin n₁ → ℝ) k) =
      (Pi.single (φ i) (1 : ℝ) : Fin n₂ → ℝ) j
    by_cases hj : φ i = j
    · rw [← hj, Pi.single_eq_same]
      refine (Finset.sum_eq_single i (fun k _ hki => ?_) (fun hni => ?_)).trans (by simp)
      · simp [hki]
      · exact False.elim (hni (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩))
    · have hj' : j ≠ φ i := Ne.symm hj
      simp only [Pi.single_apply, hj', ↓reduceIte]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hki : k ≠ i := fun hEq => hj (hEq ▸ (Finset.mem_filter.mp hk).2)
      simp [hki]
  have hIotaSingle : ∀ v : Fin (oisgNumVerts M_out.n M_col.n w_r2),
      ι₃_m (Pi.single v (1 : ℝ)) = oisgVertImg M_out M_col ι_out ι_col w_r2 v := by
    intro v
    dsimp only [ι₃_m, oisgIota]
    rw [Fintype.linearCombination_apply_single, one_smul]
  have hBasisOut : ∀ u : Fin M_out.n,
      ι₃_m (wtPushBaryLin φ_out (Pi.single u (1 : ℝ))) = ι_out (Pi.single u (1 : ℝ)) := by
    intro u
    rw [hPushSingle φ_out u, hIotaSingle (φ_out u)]
    have hv_lt : (φ_out u).val < M_out.n := by
      rw [hφ_out_val u]; exact u.isLt
    simp only [oisgVertImg, hv_lt, ↓reduceDIte]
    have hu_eq : (⟨(φ_out u).val, hv_lt⟩ : Fin M_out.n) = u := Fin.ext (hφ_out_val u)
    rw [hu_eq]
  have hι3_φout : ∀ x : Fin M_out.n → ℝ, ι₃_m (wtPushBaryLin φ_out x) = ι_out x := by
    intro x
    calc ι₃_m (wtPushBaryLin φ_out x)
        = ι₃_m (wtPushBaryLin φ_out (∑ u : Fin M_out.n, x u • Pi.single u (1 : ℝ))) := by
            rw [← pi_eq_sum_univ' x]
      _ = ∑ u : Fin M_out.n, x u • ι₃_m (wtPushBaryLin φ_out (Pi.single u (1 : ℝ))) := by
            simp only [map_sum, map_smul]
      _ = ∑ u : Fin M_out.n, x u • ι_out (Pi.single u (1 : ℝ)) := by
            simp only [hBasisOut]
      _ = ι_out (∑ u : Fin M_out.n, x u • Pi.single u (1 : ℝ)) := by
            simp only [map_sum, map_smul]
      _ = ι_out x := by
            rw [← pi_eq_sum_univ' x]
  have hBasisCol : ∀ w : Fin M_col.n,
      ι₃_m (wtPushBaryLin φ_col (Pi.single w (1 : ℝ))) = ι_col (Pi.single w (1 : ℝ)) := by
    intro w
    by_cases hex : ∃ j : Fin 4, w = w_r2 j
    · obtain ⟨j, rfl⟩ := hex
      rw [hPushSingle φ_col (w_r2 j), hφ_r2 j, ← hPushSingle φ_out (v_r2 j),
        hBasisOut (v_r2 j), hSh_out.2.2.2.1 j, ← hSh_col.2.2.2.1 j]
    · have hw : ∀ j : Fin 4, w ≠ w_r2 j := fun j hj => hex ⟨j, hj⟩
      rw [hPushSingle φ_col w, hIotaSingle (φ_col w)]
      have hval := hNonR2_val w hw
      have hNotLt : ¬ ((φ_col w).val < M_out.n) := by omega
      simp only [oisgVertImg, hNotLt, ↓reduceDIte]
      have hSubEq : (φ_col w).val - M_out.n = (oisgRemCol w_r2).idxOf w := by omega
      have hLt := hNonR2_lt w hw
      have hRemLt : (φ_col w).val - M_out.n < (oisgRemCol w_r2).length := by omega
      have hGetEq :
          (oisgRemCol w_r2)[(φ_col w).val - M_out.n]'hRemLt =
          (oisgRemCol w_r2)[(oisgRemCol w_r2).idxOf w]'hLt := by
        simp only [hSubEq]
      rw [hGetEq, List.getElem_idxOf hLt]
  have hι3_φcol : ∀ y : Fin M_col.n → ℝ, ι₃_m (wtPushBaryLin φ_col y) = ι_col y := by
    intro y
    calc ι₃_m (wtPushBaryLin φ_col y)
        = ι₃_m (wtPushBaryLin φ_col (∑ w : Fin M_col.n, y w • Pi.single w (1 : ℝ))) := by
            rw [← pi_eq_sum_univ' y]
      _ = ∑ w : Fin M_col.n, y w • ι₃_m (wtPushBaryLin φ_col (Pi.single w (1 : ℝ))) := by
            simp only [map_sum, map_smul]
      _ = ∑ w : Fin M_col.n, y w • ι_col (Pi.single w (1 : ℝ)) := by
            simp only [hBasisCol]
      _ = ι_col (∑ w : Fin M_col.n, y w • Pi.single w (1 : ℝ)) := by
            simp only [map_sum, map_smul]
      _ = ι_col y := by
            rw [← pi_eq_sum_univ' y]

  
  have hPushSimp_eq : ∀ {n₁ n₂ : ℕ} (φ : Fin n₁ → Fin n₂) (f : Finset (Fin n₁)),
      Function.Injective φ →
      wtPushBaryLin φ '' zhSimplexCarrier n₁ f = zhSimplexCarrier n₂ (f.image φ) := by
    intro n₁ n₂ φ f hInj
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · intro j
        change 0 ≤ ∑ i ∈ Finset.univ.filter (fun i => φ i = j), x i
        exact Finset.sum_nonneg (fun i _ => hx.1 i)
      · change (∑ j : Fin n₂, ∑ i ∈ Finset.univ.filter (fun i => φ i = j), x i) = 1
        rw [← Finset.sum_biUnion]
        · have hUniv : (Finset.univ : Finset (Fin n₂)).biUnion
              (fun j => Finset.univ.filter (fun i => φ i = j)) = Finset.univ := by
            ext i; simp
          rw [hUniv]; exact hx.2.1
        · intro j₁ _ j₂ _ hne s hs₁ hs₂ i hi
          have h1 := (Finset.mem_filter.mp (hs₁ hi)).2
          have h2 := (Finset.mem_filter.mp (hs₂ hi)).2
          exact False.elim (hne (h1.symm.trans h2))
      · intro j hj
        change (∑ i ∈ Finset.univ.filter (fun i => φ i = j), x i) = 0
        refine Finset.sum_eq_zero fun i hi => hx.2.2 i (fun hif => ?_)
        have hij := (Finset.mem_filter.mp hi).2
        exact hj (hij ▸ Finset.mem_image_of_mem φ hif)
    · intro hz
      let x : Fin n₁ → ℝ := fun i => z (φ i)
      have hx_mem : x ∈ zhSimplexCarrier n₁ f := by
        refine ⟨fun i => hz.1 (φ i), ?_, ?_⟩
        · have hSum : ∑ i : Fin n₁, x i = ∑ j : Fin n₂, z j := by
            refine Fintype.sum_of_injective φ hInj x z (fun j hj => ?_) (fun _ => rfl)
            refine hz.2.2 j (fun hjf => ?_)
            rcases Finset.mem_image.mp hjf with ⟨i, _, rfl⟩
            exact hj ⟨i, rfl⟩
          exact hSum.trans hz.2.1
        · intro i hif
          exact hz.2.2 (φ i) (fun hmem => by
            rcases Finset.mem_image.mp hmem with ⟨i', hi'f, hEq⟩
            exact hif (hInj hEq ▸ hi'f))
      refine ⟨x, hx_mem, ?_⟩
      ext j
      change (∑ i ∈ Finset.univ.filter (fun i => φ i = j), z (φ i)) = z j
      by_cases hex : ∃ i₀ : Fin n₁, φ i₀ = j
      · obtain ⟨i₀, rfl⟩ := hex
        have hFilt : Finset.univ.filter (fun i => φ i = φ i₀) = {i₀} := by
          ext i; simp [hInj.eq_iff]
        rw [hFilt, Finset.sum_singleton]
      · have hex' : ∀ i₀ : Fin n₁, φ i₀ ≠ j := fun i₀ hi₀ => hex ⟨i₀, hi₀⟩
        have hFilt : Finset.univ.filter (fun i => φ i = j) = ∅ := by
          ext i; simp [hex' i]
        rw [hFilt, Finset.sum_empty]
        refine (hz.2.2 j (fun hjf => ?_)).symm
        rcases Finset.mem_image.mp hjf with ⟨i, _, hi_eq⟩
        exact hex' i hi_eq
  have hMapTetFinset : ∀ {m₁ m₂ : ℕ} (φ : Fin m₁ → Fin m₂)
      (t : Fin m₁ × Fin m₁ × Fin m₁ × Fin m₁),
      zhTetFinset (oisgMapTet4 φ t) = (zhTetFinset t).image φ := by
    intro m₁ m₂ φ t
    ext x
    simp [oisgMapTet4, zhTetFinset]
  have hCarr_M3 :
      M₃.carrier =
        (wtPushBaryLin φ_out '' M_out.carrier) ∪ (wtPushBaryLin φ_col '' M_col.carrier) := by
    dsimp only [M₃, ZHCombMan3.carrier, oisgMan3, φ_out, φ_col]
    ext z
    constructor
    · rintro ⟨τ, hτ, hz⟩
      rcases List.mem_append.mp hτ with hOut | hCol
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hOut
        rw [hMapTetFinset _ t, ← hPushSimp_eq _ (zhTetFinset t) hInj_φout] at hz
        rcases hz with ⟨x, hx, rfl⟩
        exact Or.inl ⟨x, ⟨t, ht, hx⟩, rfl⟩
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hCol
        rw [hMapTetFinset _ t, ← hPushSimp_eq _ (zhTetFinset t) hInj_φcol] at hz
        rcases hz with ⟨y, hy, rfl⟩
        exact Or.inr ⟨y, ⟨t, ht, hy⟩, rfl⟩
    · rintro (⟨x, ⟨t, ht, hx⟩, rfl⟩ | ⟨y, ⟨t, ht, hy⟩, rfl⟩)
      · refine ⟨oisgMapTet4 _ t, List.mem_append_left _ (List.mem_map_of_mem ht), ?_⟩
        rw [hMapTetFinset _ t, ← hPushSimp_eq _ (zhTetFinset t) hInj_φout]
        exact Set.mem_image_of_mem _ hx
      · refine ⟨oisgMapTet4 _ t, List.mem_append_right _ (List.mem_map_of_mem ht), ?_⟩
        rw [hMapTetFinset _ t, ← hPushSimp_eq _ (zhTetFinset t) hInj_φcol]
        exact Set.mem_image_of_mem _ hy
  have hImg_M3 :
      ι₃_m '' M₃.carrier = (ι_out '' M_out.carrier) ∪ (ι_col '' M_col.carrier) := by
    rw [hCarr_M3, Set.image_union, ← Set.image_comp, ← Set.image_comp,
      show (ι₃_m ∘ wtPushBaryLin φ_out) = ι_out from funext hι3_φout,
      show (ι₃_m ∘ wtPushBaryLin φ_col) = ι_col from funext hι3_φcol]
  have hImg_Sbdry3 : ι₃_m '' S_bdry₃ = ι_out '' S_out := by
    dsimp only [S_bdry₃]
    rw [← Set.image_comp, show (ι₃_m ∘ wtPushBaryLin φ_out) = ι_out from funext hι3_φout]
  have hImg_Bin3 : ι₃_m '' B_in₃ = zhStdTetEmbed W₁₁.n t₀ '' wtBdryHomTet (1 / 4) := by
    dsimp only [B_in₃]
    rw [← Set.image_comp, show (ι₃_m ∘ wtPushBaryLin φ_col) = ι_col from funext hι3_φcol,
      hImg_Bin_col]

  
  have hComp_simp : ∀ (n : ℕ) (s : Finset (Fin n)), IsCompact (zhSimplexCarrier n s) := by
    intro n s
    let K_box : Set (Fin n → ℝ) := Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1)
    have hComp_box : IsCompact K_box := isCompact_univ_pi (fun _ => isCompact_Icc)
    have hCl_A1 : IsClosed (⋂ i : Fin n, {w : Fin n → ℝ | 0 ≤ w i}) :=
      isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))
    have hCl_A2 : IsClosed {w : Fin n → ℝ | (∑ i : Fin n, w i) = 1} :=
      isClosed_eq (continuous_finsetSum Finset.univ (fun i _ => continuous_apply i))
        continuous_const
    have hCl_A3 : IsClosed (⋂ i : Fin n, {w : Fin n → ℝ | i ∉ s → w i = 0}) := by
      refine isClosed_iInter (fun i => ?_)
      by_cases hi : i ∈ s
      · have hEq : {w : Fin n → ℝ | i ∉ s → w i = 0} = Set.univ := by
          ext w; simp [hi]
        rw [hEq]; exact isClosed_univ
      · have hEq : {w : Fin n → ℝ | i ∉ s → w i = 0} = {w : Fin n → ℝ | w i = 0} := by
          ext w; simp [hi]
        rw [hEq]; exact isClosed_eq (continuous_apply i) continuous_const
    have hEq_simp : zhSimplexCarrier n s =
        (⋂ i : Fin n, {w : Fin n → ℝ | 0 ≤ w i}) ∩
        ({w : Fin n → ℝ | (∑ i : Fin n, w i) = 1} ∩
          (⋂ i : Fin n, {w : Fin n → ℝ | i ∉ s → w i = 0})) := by
      ext w
      simp [zhSimplexCarrier]
    have hCl_simp : IsClosed (zhSimplexCarrier n s) := by
      rw [hEq_simp]
      exact hCl_A1.inter (hCl_A2.inter hCl_A3)
    refine IsCompact.of_isClosed_subset hComp_box hCl_simp ?_
    intro w hw i _
    refine ⟨hw.1 i, ?_⟩
    calc w i ≤ ∑ j : Fin n, w j :=
          Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
      _ = 1 := hw.2.1
  have hComp_list : ∀ (n : ℕ) (L : List (Fin n × Fin n × Fin n × Fin n)),
      IsCompact {w : Fin n → ℝ | ∃ t ∈ L, w ∈ zhSimplexCarrier n (zhTetFinset t)} := by
    intro n L
    induction L with
    | nil =>
        have hEq : {w : Fin n → ℝ | ∃ t ∈ ([] : List _),
            w ∈ zhSimplexCarrier n (zhTetFinset t)} = ∅ := by
          ext w; simp
        rw [hEq]; exact isCompact_empty
    | cons t ts ih =>
        have hEq : {w : Fin n → ℝ | ∃ τ ∈ t :: ts,
            w ∈ zhSimplexCarrier n (zhTetFinset τ)} =
            zhSimplexCarrier n (zhTetFinset t) ∪
            {w : Fin n → ℝ | ∃ τ ∈ ts, w ∈ zhSimplexCarrier n (zhTetFinset τ)} := by
          ext w; simp [or_and_right, exists_or]
        rw [hEq]
        exact (hComp_simp n (zhTetFinset t)).union ih
  have hComp_man : ∀ K : ZHCombMan3, IsCompact K.carrier :=
    fun K => hComp_list K.n K.tets
  have hCont_push : ∀ {n₁ n₂ : ℕ} (φ : Fin n₁ → Fin n₂), Continuous (wtPushBaryLin φ) := by
    intro n₁ n₂ φ
    change Continuous (fun (x : Fin n₁ → ℝ) (j : Fin n₂) =>
      ∑ i ∈ Finset.univ.filter (fun i => φ i = j), x i)
    exact continuous_pi (fun j => continuous_finsetSum _ (fun i _ => continuous_apply i))
  have hCl_Sbdry3 : IsClosed S_bdry₃ :=
    ((IsCompact.of_isClosed_subset (hComp_man M_out) hCl_Sout hSout_sub).image
      (hCont_push φ_out)).isClosed
  have hCl_Bin3 : IsClosed B_in₃ :=
    ((IsCompact.of_isClosed_subset (hComp_man M_col) hCl_Bin_col hBin_sub).image
      (hCont_push φ_col)).isClosed

  
  have hInj_tetEmb : Function.Injective (zhStdTetEmbed W₁₁.n t₀) := by
    have hCard3 : ∀ (a b c : Fin W₁₁.n), ({a, b, c} : Finset (Fin W₁₁.n)).card ≤ 3 := by
      intro a b c
      exact le_trans (Finset.card_insert_le _ _)
        (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
    have hne10 : t₀.2.1 ≠ t₀.1 := by
      intro h
      have hsub : zhTetFinset t₀ ⊆ {t₀.1, t₀.2.2.1, t₀.2.2.2} := by
        intro v hv; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
        rcases hv with rfl | rfl | rfl | rfl <;> simp [h]
      have := le_trans (Finset.card_le_card hsub) (hCard3 _ _ _); omega
    have hne12 : t₀.2.1 ≠ t₀.2.2.1 := by
      intro h
      have hsub : zhTetFinset t₀ ⊆ {t₀.1, t₀.2.2.1, t₀.2.2.2} := by
        intro v hv; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
        rcases hv with rfl | rfl | rfl | rfl <;> simp [h]
      have := le_trans (Finset.card_le_card hsub) (hCard3 _ _ _); omega
    have hne13 : t₀.2.1 ≠ t₀.2.2.2 := by
      intro h
      have hsub : zhTetFinset t₀ ⊆ {t₀.1, t₀.2.2.1, t₀.2.2.2} := by
        intro v hv; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
        rcases hv with rfl | rfl | rfl | rfl <;> simp [h]
      have := le_trans (Finset.card_le_card hsub) (hCard3 _ _ _); omega
    have hne20 : t₀.2.2.1 ≠ t₀.1 := by
      intro h
      have hsub : zhTetFinset t₀ ⊆ {t₀.1, t₀.2.1, t₀.2.2.2} := by
        intro v hv; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
        rcases hv with rfl | rfl | rfl | rfl <;> simp [h]
      have := le_trans (Finset.card_le_card hsub) (hCard3 _ _ _); omega
    have hne23 : t₀.2.2.1 ≠ t₀.2.2.2 := by
      intro h
      have hsub : zhTetFinset t₀ ⊆ {t₀.1, t₀.2.1, t₀.2.2.2} := by
        intro v hv; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
        rcases hv with rfl | rfl | rfl | rfl <;> simp [h]
      have := le_trans (Finset.card_le_card hsub) (hCard3 _ _ _); omega
    have hne30 : t₀.2.2.2 ≠ t₀.1 := by
      intro h
      have hsub : zhTetFinset t₀ ⊆ {t₀.1, t₀.2.1, t₀.2.2.1} := by
        intro v hv; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
        rcases hv with rfl | rfl | rfl | rfl <;> simp [h]
      have := le_trans (Finset.card_le_card hsub) (hCard3 _ _ _); omega
    have hRead : ∀ u : R3,
        (zhStdTetEmbed W₁₁.n t₀ u) t₀.2.1 = u 0 ∧
        (zhStdTetEmbed W₁₁.n t₀ u) t₀.2.2.1 = u 1 ∧
        (zhStdTetEmbed W₁₁.n t₀ u) t₀.2.2.2 = u 2 := by
      intro u
      refine ⟨?_, ?_, ?_⟩
      · simp [zhStdTetEmbed, zhTetBaryComb, hne10, hne12, hne13]
      · simp [zhStdTetEmbed, zhTetBaryComb, hne20, Ne.symm hne12, hne23]
      · simp [zhStdTetEmbed, zhTetBaryComb, hne30, Ne.symm hne13, Ne.symm hne23]
    intro u₁ u₂ hEq
    ext i
    fin_cases i
    · change u₁ 0 = u₂ 0
      rw [← (hRead u₁).1, ← (hRead u₂).1, hEq]
    · change u₁ 1 = u₂ 1
      rw [← (hRead u₁).2.1, ← (hRead u₂).2.1, hEq]
    · change u₁ 2 = u₂ 2
      rw [← (hRead u₁).2.2, ← (hRead u₂).2.2, hEq]
  have hClosed14_sub_open_r2 : wtClosedHomTet (1 / 4) ⊆ wtOpenHomTet r₂ := by
    rintro u ⟨v, ⟨hv0, hv1, hv2, hvs⟩, rfl⟩
    have hr₂_pos : 0 < r₂ := by linarith
    let c : ℝ := (1 / 4 : ℝ) / r₂
    have hc_pos : 0 < c := div_pos (by norm_num) hr₂_pos
    have hc_nn : 0 ≤ c := le_of_lt hc_pos
    have hc_lt1 : c < 1 := (div_lt_one hr₂_pos).mpr (by linarith)
    have hr₂c : r₂ * c = 1 / 4 := mul_div_cancel₀ (1 / 4 : ℝ) (ne_of_gt hr₂_pos)
    let w : R3 := (1 - c) • wtBary3 + c • v
    have hB0 : wtBary3 0 = 1 / 4 := by simp [wtBary3, BraidClosure.mkR3]
    have hB1 : wtBary3 1 = 1 / 4 := by simp [wtBary3, BraidClosure.mkR3]
    have hB2 : wtBary3 2 = 1 / 4 := by simp [wtBary3, BraidClosure.mkR3]
    have hw_open : w ∈ wtOpenTet3 := by
      have hw0_eq : w 0 = (1 - c) * (1 / 4) + c * v 0 := by
        simp [w, hB0]
      have hw1_eq : w 1 = (1 - c) * (1 / 4) + c * v 1 := by
        simp [w, hB1]
      have hw2_eq : w 2 = (1 - c) * (1 / 4) + c * v 2 := by
        simp [w, hB2]
      refine ⟨?_, ?_, ?_, ?_⟩
      · have hmul := mul_nonneg hc_nn hv0; linarith
      · have hmul := mul_nonneg hc_nn hv1; linarith
      · have hmul := mul_nonneg hc_nn hv2; linarith
      · have hmul := mul_le_mul_of_nonneg_left hvs hc_nn; linarith
    refine ⟨w, hw_open, ?_⟩
    dsimp only [w]
    rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul, hr₂c]
    have hcoef : (1 - 1 / 4 : ℝ) = (1 - r₂) + r₂ * (1 - c) := by linarith
    rw [hcoef]
  have hOpenSubClosed14 : wtOpenHomTet (1 / 4) ⊆ wtClosedHomTet (1 / 4) := by
    rintro u ⟨v, ⟨hv0, hv1, hv2, hvs⟩, rfl⟩
    exact ⟨v, ⟨le_of_lt hv0, le_of_lt hv1, le_of_lt hv2, le_of_lt hvs⟩, rfl⟩
  have hDisj_M3_14 :
      Disjoint (ι₃_m '' M₃.carrier) (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet (1 / 4)) := by
    rw [hImg_M3, hImg_col]
    refine Disjoint.union_left ?_ ?_
    · exact hDisj_out_r2.mono_right
        (Set.image_mono (Set.Subset.trans hOpenSubClosed14 hClosed14_sub_open_r2))
    · rw [Set.disjoint_left]
      rintro _ ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, hEq⟩
      have hu_eq : u₁ = u₂ := hInj_tetEmb hEq.symm
      exact hu₁.2 (hu_eq ▸ hu₂)
  have hDisj_S3Bin3 : Disjoint S_bdry₃ B_in₃ := by
    rw [Set.disjoint_left]
    intro z hzS hzB
    have h1 : ι₃_m z ∈ ι_out '' M_out.carrier := by
      have hm : ι₃_m z ∈ ι₃_m '' S_bdry₃ := Set.mem_image_of_mem ι₃_m hzS
      rw [hImg_Sbdry3] at hm
      exact Set.image_mono hSout_sub hm
    have h2 : ι₃_m z ∈ zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r₂ := by
      have hm : ι₃_m z ∈ ι₃_m '' B_in₃ := Set.mem_image_of_mem ι₃_m hzB
      rw [hImg_Bin3] at hm
      exact Set.image_mono (Set.Subset.trans Set.sdiff_subset hClosed14_sub_open_r2) hm
    exact Set.disjoint_left.mp hDisj_out_r2 h1 h2

  
  have hSimpMono : ∀ {n : ℕ} {f s : Finset (Fin n)},
      f ⊆ s → zhSimplexCarrier n f ⊆ zhSimplexCarrier n s :=
    fun hsub _ hw => ⟨hw.1, hw.2.1, fun k hks => hw.2.2 k (fun hkf => hks (hsub hkf))⟩
  have hSmidOut_sub : S_mid_out ⊆ M_out.carrier := by
    rw [hSh_out.2.2.2.2.2.1]
    intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
    have hCl7 := hSh_out.2.2.2.2.2.2.1
    fin_cases i
    · have ht : (v_rout 1, v_r2 1, v_r2 3, v_r2 2) ∈ M_out.tets :=
        hCl7 (1, 1, 3, 2, false, true, true, true) (by decide)
      refine ⟨(v_rout 1, v_r2 1, v_r2 3, v_r2 2), ht, hSimpMono ?_ hi⟩
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨j, hj, rfl⟩
      fin_cases j
      · exact False.elim ((Finset.mem_erase.mp hj).1 rfl)
      · simp [zhTetFinset]
      · simp [zhTetFinset]
      · simp [zhTetFinset]
    · have ht : (v_rout 0, v_r2 0, v_r2 2, v_r2 3) ∈ M_out.tets :=
        hCl7 (0, 0, 2, 3, false, true, true, true) (by decide)
      refine ⟨(v_rout 0, v_r2 0, v_r2 2, v_r2 3), ht, hSimpMono ?_ hi⟩
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨j, hj, rfl⟩
      fin_cases j
      · simp [zhTetFinset]
      · exact False.elim ((Finset.mem_erase.mp hj).1 rfl)
      · simp [zhTetFinset]
      · simp [zhTetFinset]
    · have ht : (v_rout 0, v_r2 0, v_r2 3, v_r2 1) ∈ M_out.tets :=
        hCl7 (0, 0, 3, 1, false, true, true, true) (by decide)
      refine ⟨(v_rout 0, v_r2 0, v_r2 3, v_r2 1), ht, hSimpMono ?_ hi⟩
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨j, hj, rfl⟩
      fin_cases j
      · simp [zhTetFinset]
      · simp [zhTetFinset]
      · exact False.elim ((Finset.mem_erase.mp hj).1 rfl)
      · simp [zhTetFinset]
    · have ht : (v_rout 0, v_r2 0, v_r2 1, v_r2 2) ∈ M_out.tets :=
        hCl7 (0, 0, 1, 2, false, true, true, true) (by decide)
      refine ⟨(v_rout 0, v_r2 0, v_r2 1, v_r2 2), ht, hSimpMono ?_ hi⟩
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨j, hj, rfl⟩
      fin_cases j
      · simp [zhTetFinset]
      · simp [zhTetFinset]
      · simp [zhTetFinset]
      · exact False.elim ((Finset.mem_erase.mp hj).1 rfl)
  have hSmidCol_sub : S_mid_col ⊆ M_col.carrier := by
    rw [hSh_col.2.2.2.2.2.1]
    intro y hy
    rcases Set.mem_iUnion.mp hy with ⟨i, hi⟩
    have hCl7 := hSh_col.2.2.2.2.2.2.1
    fin_cases i
    · have ht : (w_r2 1, w_r2 2, w_r1 3, w_r2 3) ∈ M_col.tets :=
        hCl7 (1, 2, 3, 3, false, false, true, false) (by decide)
      refine ⟨(w_r2 1, w_r2 2, w_r1 3, w_r2 3), ht, hSimpMono ?_ hi⟩
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨j, hj, rfl⟩
      fin_cases j
      · exact False.elim ((Finset.mem_erase.mp hj).1 rfl)
      · simp [zhTetFinset]
      · simp [zhTetFinset]
      · simp [zhTetFinset]
    · have ht : (w_r2 0, w_r2 2, w_r2 3, w_r1 3) ∈ M_col.tets :=
        hCl7 (0, 2, 3, 3, false, false, false, true) (by decide)
      refine ⟨(w_r2 0, w_r2 2, w_r2 3, w_r1 3), ht, hSimpMono ?_ hi⟩
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨j, hj, rfl⟩
      fin_cases j
      · simp [zhTetFinset]
      · exact False.elim ((Finset.mem_erase.mp hj).1 rfl)
      · simp [zhTetFinset]
      · simp [zhTetFinset]
    · have ht : (w_r2 0, w_r2 1, w_r1 3, w_r2 3) ∈ M_col.tets :=
        hCl7 (0, 1, 3, 3, false, false, true, false) (by decide)
      refine ⟨(w_r2 0, w_r2 1, w_r1 3, w_r2 3), ht, hSimpMono ?_ hi⟩
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨j, hj, rfl⟩
      fin_cases j
      · simp [zhTetFinset]
      · simp [zhTetFinset]
      · exact False.elim ((Finset.mem_erase.mp hj).1 rfl)
      · simp [zhTetFinset]
    · have ht : (w_r2 0, w_r2 1, w_r2 2, w_r1 2) ∈ M_col.tets :=
        hCl7 (0, 1, 2, 2, false, false, false, true) (by decide)
      refine ⟨(w_r2 0, w_r2 1, w_r2 2, w_r1 2), ht, hSimpMono ?_ hi⟩
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨j, hj, rfl⟩
      fin_cases j
      · simp [zhTetFinset]
      · simp [zhTetFinset]
      · simp [zhTetFinset]
      · exact False.elim ((Finset.mem_erase.mp hj).1 rfl)
  have hBaryMemFace : ∀ {n : ℕ} (g : Fin 4 → Fin n) (lam : Fin 4 → ℝ) (i₀ : Fin 4),
      (∀ j : Fin 4, 0 ≤ lam j) →
      (∑ j : Fin 4, lam j = 1) →
      lam i₀ = 0 →
      (∑ j : Fin 4, lam j • (Pi.single (g j) (1 : ℝ) : Fin n → ℝ)) ∈
        zhSimplexCarrier n ((Finset.univ.erase i₀).image g) := by
    intro n g lam i₀ hlam_nn hlam_sum hi₀
    refine ⟨?_, ?_, ?_⟩
    · intro k
      rw [Finset.sum_apply]
      refine Finset.sum_nonneg fun j _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg (hlam_nn j) (by by_cases hk : k = g j <;> simp [hk])
    · simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      have h1 : ∀ j : Fin 4,
          (∑ k : Fin n, lam j * (Pi.single (g j) (1 : ℝ) : Fin n → ℝ) k) = lam j := by
        intro j
        rw [← Finset.mul_sum]
        have hsum1 : (∑ k : Fin n, (Pi.single (g j) (1 : ℝ) : Fin n → ℝ) k) = 1 := by simp
        rw [hsum1, mul_one]
      simp_rw [h1]
      exact hlam_sum
    · intro k hk
      rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      by_cases hj : j = i₀
      · rw [hj, hi₀, zero_mul]
      · have hmem : g j ∈ (Finset.univ.erase i₀).image g :=
          Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, rfl⟩
        have hne : k ≠ g j := fun hEq => hk (hEq ▸ hmem)
        simp [hne]
  have hSeam : ∀ x ∈ M_out.carrier, ∀ y ∈ M_col.carrier,
      ι_out x = ι_col y →
      x ∈ S_mid_out ∧ y ∈ S_mid_col ∧ wtPushBaryLin φ_out x = wtPushBaryLin φ_col y := by
    intro x hx y hy hEq
    have hy_img : ι_col y ∈ zhStdTetEmbed W₁₁.n t₀ '' (wtClosedHomTet r₂ \ wtOpenHomTet (1 / 4)) := by
      rw [← hImg_col]
      exact Set.mem_image_of_mem ι_col hy
    rcases hy_img with ⟨u, ⟨⟨v, hv_std, rfl⟩, _⟩, hu_eq⟩
    have hu_not_open : (1 - r₂) • wtBary3 + r₂ • v ∉ wtOpenHomTet r₂ := by
      intro hu_open
      have h1 : ι_out x ∈ ι_out '' M_out.carrier := Set.mem_image_of_mem ι_out hx
      have h2 : ι_out x ∈ zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r₂ := by
        rw [hEq, ← hu_eq]
        exact Set.mem_image_of_mem _ hu_open
      exact Set.disjoint_left.mp hDisj_out_r2 h1 h2
    let lam : Fin 4 → ℝ := ![1 - v 0 - v 1 - v 2, v 0, v 1, v 2]
    have hlam_nn : ∀ j : Fin 4, 0 ≤ lam j := by
      obtain ⟨hv0, hv1, hv2, hvs⟩ := hv_std
      intro j; fin_cases j <;> dsimp [lam] <;> linarith
    have hlam_sum : ∑ j : Fin 4, lam j = 1 := by
      rw [Fin.sum_univ_four]; dsimp [lam]; ring
    have hex_zero : ∃ i₀ : Fin 4, lam i₀ = 0 := by
      obtain ⟨hv0, hv1, hv2, hvs⟩ := hv_std
      by_contra hAll
      have h0 : lam 0 ≠ 0 := fun h => hAll ⟨0, h⟩
      have h1 : lam 1 ≠ 0 := fun h => hAll ⟨1, h⟩
      have h2 : lam 2 ≠ 0 := fun h => hAll ⟨2, h⟩
      have h3 : lam 3 ≠ 0 := fun h => hAll ⟨3, h⟩
      dsimp [lam] at h0 h1 h2 h3
      refine hu_not_open ⟨v, ⟨lt_of_le_of_ne hv0 (fun h => h1 h.symm),
        lt_of_le_of_ne hv1 (fun h => h2 h.symm),
        lt_of_le_of_ne hv2 (fun h => h3 h.symm), ?_⟩, rfl⟩
      exact lt_of_le_of_ne hvs (fun h => h0 (by linarith))
    obtain ⟨i₀, hi₀⟩ := hex_zero
    let x_s : Fin M_out.n → ℝ :=
      ∑ j : Fin 4, lam j • (Pi.single (v_r2 j) (1 : ℝ) : Fin M_out.n → ℝ)
    let y_s : Fin M_col.n → ℝ :=
      ∑ j : Fin 4, lam j • (Pi.single (w_r2 j) (1 : ℝ) : Fin M_col.n → ℝ)
    have hxs_mid : x_s ∈ S_mid_out := by
      rw [hSh_out.2.2.2.2.2.1]
      exact Set.mem_iUnion.mpr ⟨i₀, hBaryMemFace v_r2 lam i₀ hlam_nn hlam_sum hi₀⟩
    have hys_mid : y_s ∈ S_mid_col := by
      rw [hSh_col.2.2.2.2.2.1]
      exact Set.mem_iUnion.mpr ⟨i₀, hBaryMemFace w_r2 lam i₀ hlam_nn hlam_sum hi₀⟩
    have hBaryEmb :
        (∑ j : Fin 4, lam j • zhStdTetEmbed W₁₁.n t₀ (wtHomTetVert r₂ j)) =
          zhStdTetEmbed W₁₁.n t₀ ((1 - r₂) • wtBary3 + r₂ • v) := by
      have hEmb_apply : ∀ w : R3, zhStdTetEmbed W₁₁.n t₀ w =
          (1 - w 0 - w 1 - w 2) • Pi.single t₀.1 (1 : ℝ) +
          w 0 • Pi.single t₀.2.1 (1 : ℝ) +
          w 1 • Pi.single t₀.2.2.1 (1 : ℝ) +
          w 2 • Pi.single t₀.2.2.2 (1 : ℝ) := by
        intro w; simp [zhStdTetEmbed, zhTetBaryComb]
      simp_rw [hEmb_apply]
      rw [Fin.sum_univ_four]
      ext m
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
      dsimp [lam, wtHomTetVert, wtBary3, BraidClosure.mkR3]
      norm_num
      ring
    have hι_xs : ι_out x_s = ι_out x := by
      dsimp only [x_s]
      rw [map_sum]
      simp_rw [map_smul, hSh_out.2.2.2.1]
      rw [hBaryEmb, hu_eq, hEq]
    have hι_ys : ι_col y_s = ι_col y := by
      dsimp only [y_s]
      rw [map_sum]
      simp_rw [map_smul, hSh_col.2.2.2.1]
      rw [hBaryEmb, hu_eq]
    have hx_eq : x = x_s := hInj_out hx (hSmidOut_sub hxs_mid) hι_xs.symm
    have hy_eq : y = y_s := hInj_col hy (hSmidCol_sub hys_mid) hι_ys.symm
    refine ⟨hx_eq ▸ hxs_mid, hy_eq ▸ hys_mid, ?_⟩
    rw [hx_eq, hy_eq]
    dsimp only [x_s, y_s]
    simp only [map_sum, map_smul, hPushSingle, hφ_r2]
  have hInj_ι3 : Set.InjOn ι₃_m M₃.carrier := by
    intro z₁ hz₁ z₂ hz₂ hEq
    rw [hCarr_M3] at hz₁ hz₂
    rcases hz₁ with ⟨x₁, hx₁, rfl⟩ | ⟨y₁, hy₁, rfl⟩ <;>
      rcases hz₂ with ⟨x₂, hx₂, rfl⟩ | ⟨y₂, hy₂, rfl⟩
    · rw [hι3_φout x₁, hι3_φout x₂] at hEq
      rw [hInj_out hx₁ hx₂ hEq]
    · rw [hι3_φout x₁, hι3_φcol y₂] at hEq
      exact (hSeam x₁ hx₁ y₂ hy₂ hEq).2.2
    · rw [hι3_φcol y₁, hι3_φout x₂] at hEq
      exact (hSeam x₂ hx₂ y₁ hy₁ hEq.symm).2.2.symm
    · rw [hι3_φcol y₁, hι3_φcol y₂] at hEq
      rw [hInj_col hy₁ hy₂ hEq]

  exact ⟨hInj_φout, hInj_φcol, hφ_r2, hφ_overlap, hι3_φout, hι3_φcol,
    hCarr_M3, hSeam, hInj_ι3, hImg_M3, hDisj_M3_14,
    hCl_Sbdry3, hCl_Bin3, hDisj_S3Bin3, hImg_Sbdry3, hImg_Bin3⟩


theorem oisg_shell12_combinatorics_and_bdry_cancel : ∀ (W₁₁ M_out M_col : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι_out : (Fin M_out.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (ι_col : (Fin M_col.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (S_out S_mid_out : Set (Fin M_out.n → ℝ))
      (S_mid_col B_in_col : Set (Fin M_col.n → ℝ))
      (v_r2 v_rout : Fin 4 → Fin M_out.n)
      (w_r2 w_r1 : Fin 4 → Fin M_col.n)
      (r₂ r_out : ℝ),
      IsZHOrientablePLMan3 M_out →
      IsClosed S_out →
      IsClosed S_mid_out →
      Disjoint S_out S_mid_out →
      M_out.bdryCarrier = S_out ∪ S_mid_out →
      wtHasOuterShell12 W₁₁ M_out t₀ ι_out S_mid_out r₂ r_out v_r2 v_rout →
      IsZHOrientablePLMan3 M_col →
      IsClosed S_mid_col →
      IsClosed B_in_col →
      Disjoint S_mid_col B_in_col →
      M_col.bdryCarrier = S_mid_col ∪ B_in_col →
      wtHasInnerShell12 W₁₁ M_col t₀ ι_col S_mid_col (5 / 16) r₂ w_r2 w_r1 →
      let φ_out := oisgPhiOut M_out.n M_col.n w_r2
      let φ_col := oisgPhiCol M_out.n M_col.n v_r2 w_r2
      let M₃ := oisgMan3 M_out M_col v_r2 w_r2
      let S_bdry₃ := wtPushBaryLin φ_out '' S_out
      let B_in₃ := wtPushBaryLin φ_col '' B_in_col
      M₃.tets ≠ [] ∧
      (M₃.tets.map zhTetFinset).Nodup ∧
      (∀ t ∈ M₃.tets, (zhTetFinset t).card = 4) ∧
      (∀ v : Fin M₃.n, ∃ t ∈ M₃.tets, v ∈ zhTetFinset t) ∧
      (∀ f : Finset (Fin M₃.n), f.card = 3 → (∃ t ∈ M₃.tets, f ⊆ zhTetFinset t) →
        (M₃.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 1 ∨
        (M₃.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 2) ∧
      (∀ t₁ ∈ M₃.tets, ∀ t₂ ∈ M₃.tets, t₁ ≠ t₂ → ∀ a b c : Fin M₃.n,
        ¬ (zhTetHasOrientedFace t₁ a b c = true ∧ zhTetHasOrientedFace t₂ a b c = true)) ∧
      (∀ f : Finset (Fin M₃.n),
        M₃.isBdryFace f ↔
          (∃ f₀ : Finset (Fin M_out.n),
            M_out.isBdryFace f₀ ∧ zhSimplexCarrier M_out.n f₀ ⊆ S_out ∧ f = f₀.image φ_out) ∨
          (∃ f₁ : Finset (Fin M_col.n),
            M_col.isBdryFace f₁ ∧ zhSimplexCarrier M_col.n f₁ ⊆ B_in_col ∧ f = f₁.image φ_col)) ∧
      M₃.bdryCarrier = S_bdry₃ ∪ B_in₃ ∧
      (∀ f : Finset (Fin M_out.n),
        M_out.isBdryFace f →
        zhSimplexCarrier M_out.n f ⊆ S_out →
        M₃.isBdryFace (f.image φ_out) ∧
        zhSimplexCarrier M₃.n (f.image φ_out) ⊆ S_bdry₃ ∧
        (∀ x ∈ zhSimplexCarrier M_out.n f,
          wtPushBaryLin φ_out x ∈ zhSimplexCarrier M₃.n (f.image φ_out))) ∧
      (∀ f : Finset (Fin M_col.n),
        M_col.isBdryFace f →
        zhSimplexCarrier M_col.n f ⊆ B_in_col →
        M₃.isBdryFace (f.image φ_col) ∧
        zhSimplexCarrier M₃.n (f.image φ_col) ⊆ B_in₃ ∧
        (∀ y ∈ zhSimplexCarrier M_col.n f,
          wtPushBaryLin φ_col y ∈ zhSimplexCarrier M₃.n (f.image φ_col))) :=
by
  classical
  intro W₁₁ M_out M_col t₀ ι_out ι_col S_out S_mid_out S_mid_col B_in_col
    v_r2 v_rout w_r2 w_r1 r₂ r_out
    hMan_out hCl_Sout hCl_Smid_out hDisj_out hBdry_out hSh_out
    hMan_col hCl_Smid_col hCl_Bin_col hDisj_col hBdry_col hSh_col
  dsimp only

  let M₃ : ZHCombMan3 := oisgMan3 M_out M_col v_r2 w_r2
  let φ_out : Fin M_out.n → Fin M₃.n := oisgPhiOut M_out.n M_col.n w_r2
  let φ_col : Fin M_col.n → Fin M₃.n := oisgPhiCol M_out.n M_col.n v_r2 w_r2
  let S_bdry₃ : Set (Fin M₃.n → ℝ) := wtPushBaryLin φ_out '' S_out
  let B_in₃ : Set (Fin M₃.n → ℝ) := wtPushBaryLin φ_col '' B_in_col

  have hTets_M3 :
      M₃.tets = M_out.tets.map (oisgMapTet4 φ_out) ++ M_col.tets.map (oisgMapTet4 φ_col) := rfl

  
  
  
  have hTetFinsetMap : ∀ {m₁ m₂ : ℕ} (φ : Fin m₁ → Fin m₂)
      (t : Fin m₁ × Fin m₁ × Fin m₁ × Fin m₁),
      zhTetFinset (oisgMapTet4 φ t) = (zhTetFinset t).image φ := by
    intro m₁ m₂ φ t
    ext x
    simp only [oisgMapTet4, zhTetFinset, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨t.1, Or.inl rfl, rfl⟩
      · exact ⟨t.2.1, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨t.2.2.1, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
      · exact ⟨t.2.2.2, Or.inr (Or.inr (Or.inr rfl)), rfl⟩
    · rintro ⟨u, rfl | rfl | rfl | rfl, rfl⟩ <;> simp

  have hC1 : M₃.tets ≠ [] := by
    rw [hTets_M3]
    cases h : M_out.tets with
    | nil => exact False.elim (hMan_out.1 h)
    | cons t ts => simp

  have hInj_out : Function.Injective φ_out :=
    Fin.castAdd_injective M_out.n (oisgRemCol w_r2).length

  have hFind_r2 : ∀ j : Fin 4, oisgFindR2 w_r2 (w_r2 j) = some j := by
    intro j
    have hInjW : ∀ a b : Fin 4, w_r2 a = w_r2 b ↔ a = b := fun a b => hSh_col.1.eq_iff
    fin_cases j <;> simp [oisgFindR2, hInjW]

  have hPhi_r2 : ∀ j : Fin 4, φ_col (w_r2 j) = φ_out (v_r2 j) := by
    intro j
    dsimp [φ_col, oisgPhiCol]
    rw [hFind_r2 j]

  have hFind_none : ∀ w : Fin M_col.n, (∀ j : Fin 4, w ≠ w_r2 j) → oisgFindR2 w_r2 w = none := by
    intro w hw
    dsimp [oisgFindR2]
    rw [if_neg (hw 0), if_neg (hw 1), if_neg (hw 2), if_neg (hw 3)]

  have hMem_rem : ∀ w : Fin M_col.n, w ∈ oisgRemCol w_r2 ↔ ∀ j : Fin 4, w ≠ w_r2 j := by
    intro w
    simp [oisgRemCol, List.mem_filter, List.mem_finRange]

  have hCol_rem : ∀ w : Fin M_col.n, (∀ j : Fin 4, w ≠ w_r2 j) →
      ∃ (idx : ℕ) (hIdx : idx < (oisgRemCol w_r2).length),
        idx = (oisgRemCol w_r2).idxOf w ∧
        (φ_col w).val = M_out.n + idx ∧
        (oisgRemCol w_r2)[idx]'hIdx = w := by
    intro w hw
    have hw_mem : w ∈ oisgRemCol w_r2 := (hMem_rem w).mpr hw
    have hIdx : (oisgRemCol w_r2).idxOf w < (oisgRemCol w_r2).length :=
      List.idxOf_lt_length_of_mem hw_mem
    refine ⟨(oisgRemCol w_r2).idxOf w, hIdx, rfl, ?_, List.getElem_idxOf hIdx⟩
    show Fin.val
      (match oisgFindR2 w_r2 w with
       | some j => (Fin.castAdd (oisgRemCol w_r2).length (v_r2 j) : Fin (M_out.n + (oisgRemCol w_r2).length))
       | none =>
           if h : (oisgRemCol w_r2).idxOf w < (oisgRemCol w_r2).length then
             Fin.natAdd M_out.n ⟨(oisgRemCol w_r2).idxOf w, h⟩
           else
             Fin.castAdd (oisgRemCol w_r2).length (v_r2 0)) = M_out.n + (oisgRemCol w_r2).idxOf w
    rw [hFind_none w hw]
    dsimp only
    rw [dif_pos hIdx]
    rfl

  have hInj_col : Function.Injective φ_col := by
    intro w₁ w₂ hEq
    by_cases h1 : ∃ j₁ : Fin 4, w₁ = w_r2 j₁
    · obtain ⟨j₁, rfl⟩ := h1
      by_cases h2 : ∃ j₂ : Fin 4, w₂ = w_r2 j₂
      · obtain ⟨j₂, rfl⟩ := h2
        rw [hPhi_r2 j₁, hPhi_r2 j₂] at hEq
        exact congrArg w_r2 (hSh_out.1 (hInj_out hEq))
      · push_neg at h2
        obtain ⟨idx₂, _, _, hval₂, _⟩ := hCol_rem w₂ h2
        have hval₁ : (φ_col (w_r2 j₁)).val < M_out.n := by
          rw [hPhi_r2 j₁]; exact (v_r2 j₁).isLt
        have hEqVal : (φ_col (w_r2 j₁)).val = (φ_col w₂).val := congrArg Fin.val hEq
        omega
    · push_neg at h1
      obtain ⟨idx₁, _, _, hval₁, hget₁⟩ := hCol_rem w₁ h1
      by_cases h2 : ∃ j₂ : Fin 4, w₂ = w_r2 j₂
      · obtain ⟨j₂, rfl⟩ := h2
        have hval₂ : (φ_col (w_r2 j₂)).val < M_out.n := by
          rw [hPhi_r2 j₂]; exact (v_r2 j₂).isLt
        have hEqVal : (φ_col w₁).val = (φ_col (w_r2 j₂)).val := congrArg Fin.val hEq
        omega
      · push_neg at h2
        obtain ⟨idx₂, _, _, hval₂, hget₂⟩ := hCol_rem w₂ h2
        have hEqVal : (φ_col w₁).val = (φ_col w₂).val := congrArg Fin.val hEq
        have hIdxEq : idx₁ = idx₂ := by omega
        subst hIdxEq
        exact hget₁.symm.trans hget₂

  have hOverlap : ∀ (u : Fin M_out.n) (w : Fin M_col.n),
      φ_out u = φ_col w → ∃ j : Fin 4, u = v_r2 j ∧ w = w_r2 j := by
    intro u w hEq
    by_cases hw : ∃ j : Fin 4, w = w_r2 j
    · obtain ⟨j, rfl⟩ := hw
      rw [hPhi_r2 j] at hEq
      exact ⟨j, hInj_out hEq, rfl⟩
    · push_neg at hw
      obtain ⟨idx, _, _, hval, _⟩ := hCol_rem w hw
      have hEqVal : (φ_out u).val = (φ_col w).val := congrArg Fin.val hEq
      have hu_lt : (φ_out u).val < M_out.n := u.isLt
      omega

  have hC4 : ∀ v : Fin M₃.n, ∃ τ ∈ M₃.tets, v ∈ zhTetFinset τ := by
    intro v
    by_cases hv : v.val < M_out.n
    · let u : Fin M_out.n := ⟨v.val, hv⟩
      have huv : φ_out u = v := Fin.ext rfl
      obtain ⟨t, ht_mem, hu_mem⟩ := hMan_out.2.2.2.1 u
      refine ⟨oisgMapTet4 φ_out t, ?_, ?_⟩
      · rw [hTets_M3]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨t, ht_mem, rfl⟩)
      · rw [hTetFinsetMap, ← huv]
        exact Finset.mem_image_of_mem φ_out hu_mem
    · have hv_lt : v.val < M_out.n + (oisgRemCol w_r2).length := v.isLt
      let k : ℕ := v.val - M_out.n
      have hk : k < (oisgRemCol w_r2).length := by omega
      let w : Fin M_col.n := (oisgRemCol w_r2)[k]'hk
      have hw_mem_rem : w ∈ oisgRemCol w_r2 := List.getElem_mem hk
      have hw_not_r2 : ∀ j : Fin 4, w ≠ w_r2 j := (hMem_rem w).mp hw_mem_rem
      have hNodup_rem : (oisgRemCol w_r2).Nodup :=
        (List.nodup_finRange M_col.n).filter _
      have hIdx_eq : (oisgRemCol w_r2).idxOf w = k :=
        List.Nodup.idxOf_getElem hNodup_rem k hk
      obtain ⟨idx, _, hIdx_def, hval_w, _⟩ := hCol_rem w hw_not_r2
      have hwv : φ_col w = v := by
        apply Fin.ext
        rw [hval_w, hIdx_def, hIdx_eq]
        dsimp [k]
        omega
      obtain ⟨t, ht_mem, hw_mem⟩ := hMan_col.2.2.2.1 w
      refine ⟨oisgMapTet4 φ_col t, ?_, ?_⟩
      · rw [hTets_M3]
        exact List.mem_append_right _ (List.mem_map.mpr ⟨t, ht_mem, rfl⟩)
      · rw [hTetFinsetMap, ← hwv]
        exact Finset.mem_image_of_mem φ_col hw_mem

  
  
  
  have hC3 : ∀ τ ∈ M₃.tets, (zhTetFinset τ).card = 4 := by
    intro τ hτ
    rw [hTets_M3] at hτ
    rcases List.mem_append.mp hτ with hτ_out | hτ_col
    · rcases List.mem_map.mp hτ_out with ⟨t, ht, rfl⟩
      rw [hTetFinsetMap, Finset.card_image_of_injective _ hInj_out]
      exact hMan_out.2.2.1 t ht
    · rcases List.mem_map.mp hτ_col with ⟨t, ht, rfl⟩
      rw [hTetFinsetMap, Finset.card_image_of_injective _ hInj_col]
      exact hMan_col.2.2.1 t ht

  have hPatFirstFalse : ∀ pat ∈ wtShell12Pattern, pat.2.2.2.2.1 = false := by
    have hAll : wtShell12Pattern.all (fun pat => !pat.2.2.2.2.1) = true := rfl
    intro pat hpat
    have hb : (!pat.2.2.2.2.1) = true := List.all_eq_true.mp hAll pat hpat
    simpa using hb

  have hC2 : (M₃.tets.map zhTetFinset).Nodup := by
    rw [hTets_M3, List.map_append, List.map_map, List.map_map]
    have hFn_out : (zhTetFinset ∘ oisgMapTet4 φ_out) =
        (Finset.image φ_out ∘ zhTetFinset) := by
      funext t; exact hTetFinsetMap φ_out t
    have hFn_col : (zhTetFinset ∘ oisgMapTet4 φ_col) =
        (Finset.image φ_col ∘ zhTetFinset) := by
      funext t; exact hTetFinsetMap φ_col t
    rw [hFn_out, hFn_col, ← List.map_map, ← List.map_map]
    refine List.Nodup.append
      (hMan_out.2.1.map (Finset.image_injective hInj_out))
      (hMan_col.2.1.map (Finset.image_injective hInj_col)) ?_
    intro s hs_out hs_col
    rcases List.mem_map.mp hs_out with ⟨s₀, hs₀, rfl⟩
    rcases List.mem_map.mp hs₀ with ⟨t_out, ht_out, rfl⟩
    rcases List.mem_map.mp hs_col with ⟨s₁, hs₁, hEqS⟩
    rcases List.mem_map.mp hs₁ with ⟨t_col, _ht_col, rfl⟩
    have ht1_in : φ_out t_out.1 ∈ (zhTetFinset t_col).image φ_col := by
      rw [hEqS]
      exact Finset.mem_image_of_mem φ_out (by simp [zhTetFinset])
    rcases Finset.mem_image.mp ht1_in with ⟨w, _, hw_eq⟩
    obtain ⟨j₀, hj₀_eq, _⟩ := hOverlap t_out.1 w hw_eq.symm
    have hv_mem : v_r2 j₀ ∈ zhTetFinset t_out := by
      rw [← hj₀_eq]; simp [zhTetFinset]
    obtain ⟨pat, hpat_mem, ht_out_eq⟩ := hSh_out.2.2.2.2.2.2.2 t_out ht_out ⟨j₀, hv_mem⟩
    have ht1_pat : t_out.1 = if pat.2.2.2.2.1 then v_r2 pat.1 else v_rout pat.1 :=
      congrArg Prod.fst ht_out_eq
    rw [hPatFirstFalse pat hpat_mem] at ht1_pat
    dsimp at ht1_pat
    exact hSh_out.2.2.1 j₀ pat.1 (hj₀_eq.symm.trans ht1_pat)

  let fin8R2 : Fin 4 → Fin 8 := fun j => ⟨j.val, by omega⟩
  let fin8Other : Fin 4 → Fin 8 := fun j => ⟨4 + j.val, by omega⟩
  let outerPat8 : (Fin 4 × Fin 4 × Fin 4 × Fin 4 × Bool × Bool × Bool × Bool) →
      (Fin 8 × Fin 8 × Fin 8 × Fin 8) := fun pat =>
    (if pat.2.2.2.2.1 then fin8R2 pat.1 else fin8Other pat.1,
     if pat.2.2.2.2.2.1 then fin8R2 pat.2.1 else fin8Other pat.2.1,
     if pat.2.2.2.2.2.2.1 then fin8R2 pat.2.2.1 else fin8Other pat.2.2.1,
     if pat.2.2.2.2.2.2.2 then fin8R2 pat.2.2.2.1 else fin8Other pat.2.2.2.1)
  let innerPat8 : (Fin 4 × Fin 4 × Fin 4 × Fin 4 × Bool × Bool × Bool × Bool) →
      (Fin 8 × Fin 8 × Fin 8 × Fin 8) := fun pat =>
    (if pat.2.2.2.2.1 then fin8Other pat.1 else fin8R2 pat.1,
     if pat.2.2.2.2.2.1 then fin8Other pat.2.1 else fin8R2 pat.2.1,
     if pat.2.2.2.2.2.2.1 then fin8Other pat.2.2.1 else fin8R2 pat.2.2.1,
     if pat.2.2.2.2.2.2.2 then fin8Other pat.2.2.2.1 else fin8R2 pat.2.2.2.1)
  let emb8 : ∀ {m : ℕ}, (Fin 4 → Fin m) → (Fin 4 → Fin m) → Fin 8 → Fin m :=
    fun u_r2 u_other k =>
      if hk : k.val < 4 then u_r2 ⟨k.val, hk⟩ else u_other ⟨k.val - 4, by omega⟩

  have hEmb8_inj : ∀ {m : ℕ} (u_r2 u_other : Fin 4 → Fin m),
      Function.Injective u_r2 →
      Function.Injective u_other →
      (∀ i j : Fin 4, u_r2 i ≠ u_other j) →
      Function.Injective (emb8 u_r2 u_other) := by
    intro m u_r2 u_other hInj1 hInj2 hDisjU k₁ k₂ hEq
    dsimp [emb8] at hEq
    split_ifs at hEq with hk₁ hk₂
    · have hj : k₁.val = k₂.val := congrArg (fun x : Fin 4 => x.val) (hInj1 hEq)
      exact Fin.ext hj
    · exact False.elim (hDisjU _ _ hEq)
    · exact False.elim (hDisjU _ _ hEq.symm)
    · have hj : k₁.val - 4 = k₂.val - 4 := congrArg (fun x : Fin 4 => x.val) (hInj2 hEq)
      exact Fin.ext (by omega)

  have hEmb8_r2 : ∀ {m : ℕ} (u_r2 u_other : Fin 4 → Fin m) (j : Fin 4),
      emb8 u_r2 u_other (fin8R2 j) = u_r2 j := by
    intro m u_r2 u_other j
    dsimp [emb8, fin8R2]
    rw [dif_pos j.isLt]

  have hEmb8_other : ∀ {m : ℕ} (u_r2 u_other : Fin 4 → Fin m) (j : Fin 4),
      emb8 u_r2 u_other (fin8Other j) = u_other j := by
    intro m u_r2 u_other j
    have hnot : ¬ (4 + j.val < 4) := by omega
    dsimp [emb8, fin8Other]
    rw [dif_neg hnot]
    congr 1
    apply Fin.ext
    dsimp
    omega

  let emb_out : Fin 8 → Fin M_out.n := emb8 v_r2 v_rout
  let emb_col : Fin 8 → Fin M_col.n := emb8 w_r2 w_r1
  have hInj_embOut : Function.Injective emb_out :=
    hEmb8_inj v_r2 v_rout hSh_out.1 hSh_out.2.1 hSh_out.2.2.1
  have hInj_embCol : Function.Injective emb_col :=
    hEmb8_inj w_r2 w_r1 hSh_col.1 hSh_col.2.1 hSh_col.2.2.1

  have hMapOuterPat : ∀ pat : Fin 4 × Fin 4 × Fin 4 × Fin 4 × Bool × Bool × Bool × Bool,
      oisgMapTet4 emb_out (outerPat8 pat) =
        (if pat.2.2.2.2.1 then v_r2 pat.1 else v_rout pat.1,
         if pat.2.2.2.2.2.1 then v_r2 pat.2.1 else v_rout pat.2.1,
         if pat.2.2.2.2.2.2.1 then v_r2 pat.2.2.1 else v_rout pat.2.2.1,
         if pat.2.2.2.2.2.2.2 then v_r2 pat.2.2.2.1 else v_rout pat.2.2.2.1) := by
    intro pat
    dsimp [oisgMapTet4, outerPat8, emb_out]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · cases pat.2.2.2.2.1 <;> simp [hEmb8_r2, hEmb8_other]
    · cases pat.2.2.2.2.2.1 <;> simp [hEmb8_r2, hEmb8_other]
    · cases pat.2.2.2.2.2.2.1 <;> simp [hEmb8_r2, hEmb8_other]
    · cases pat.2.2.2.2.2.2.2 <;> simp [hEmb8_r2, hEmb8_other]

  have hMapInnerPat : ∀ pat : Fin 4 × Fin 4 × Fin 4 × Fin 4 × Bool × Bool × Bool × Bool,
      oisgMapTet4 emb_col (innerPat8 pat) =
        (if pat.2.2.2.2.1 then w_r1 pat.1 else w_r2 pat.1,
         if pat.2.2.2.2.2.1 then w_r1 pat.2.1 else w_r2 pat.2.1,
         if pat.2.2.2.2.2.2.1 then w_r1 pat.2.2.1 else w_r2 pat.2.2.1,
         if pat.2.2.2.2.2.2.2 then w_r1 pat.2.2.2.1 else w_r2 pat.2.2.2.1) := by
    intro pat
    dsimp [oisgMapTet4, innerPat8, emb_col]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · cases pat.2.2.2.2.1 <;> simp [hEmb8_r2, hEmb8_other]
    · cases pat.2.2.2.2.2.1 <;> simp [hEmb8_r2, hEmb8_other]
    · cases pat.2.2.2.2.2.2.1 <;> simp [hEmb8_r2, hEmb8_other]
    · cases pat.2.2.2.2.2.2.2 <;> simp [hEmb8_r2, hEmb8_other]

  have hOriMem : ∀ {m : ℕ} (τ : Fin m × Fin m × Fin m × Fin m) (a b c : Fin m),
      zhTetHasOrientedFace τ a b c = true →
      a ∈ zhTetFinset τ ∧ b ∈ zhTetFinset τ ∧ c ∈ zhTetFinset τ := by
    intro m τ a b c h
    dsimp [zhTetHasOrientedFace, zhEvenCycle3] at h
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with (((⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) |
                    (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)) |
                   (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)) |
                  (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;>
      simp [zhTetFinset]

  have hOriMap : ∀ {m₁ m₂ : ℕ} {φ : Fin m₁ → Fin m₂}
      (hInj : Function.Injective φ)
      (t : Fin m₁ × Fin m₁ × Fin m₁ × Fin m₁) (a₀ b₀ c₀ : Fin m₁),
      zhTetHasOrientedFace (oisgMapTet4 φ t) (φ a₀) (φ b₀) (φ c₀) =
        zhTetHasOrientedFace t a₀ b₀ c₀ := by
    intro m₁ m₂ φ hInj t a₀ b₀ c₀
    simp only [zhTetHasOrientedFace, zhEvenCycle3, oisgMapTet4, hInj.eq_iff]

  let evenCycle3Fin8 : Fin 8 → Fin 8 → Fin 8 → Fin 8 → Fin 8 → Fin 8 → Bool :=
    fun x y z a b c =>
      ((a == x) && (b == y) && (c == z)) ||
      ((a == y) && (b == z) && (c == x)) ||
      ((a == z) && (b == x) && (c == y))
  let hasOriFaceFin8 : (Fin 8 × Fin 8 × Fin 8 × Fin 8) → Fin 8 → Fin 8 → Fin 8 → Bool :=
    fun q a b c =>
      evenCycle3Fin8 q.2.1 q.2.2.1 q.2.2.2 a b c ||
      evenCycle3Fin8 q.1 q.2.2.2 q.2.2.1 a b c ||
      evenCycle3Fin8 q.1 q.2.1 q.2.2.2 a b c ||
      evenCycle3Fin8 q.1 q.2.2.1 q.2.1 a b c

  have hOriMemTriples : ∀ (q : Fin 8 × Fin 8 × Fin 8 × Fin 8) (a b c : Fin 8),
      zhTetHasOrientedFace q a b c = true → (a, b, c) ∈ htcTetOriTriples q := by
    intro q a b c h
    dsimp [zhTetHasOrientedFace, zhEvenCycle3] at h
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with (((⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) |
                    (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)) |
                   (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)) |
                  (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;>
      simp [htcTetOriTriples]

  have hOriToFin8Bool : ∀ (q : Fin 8 × Fin 8 × Fin 8 × Fin 8) (a b c : Fin 8),
      zhTetHasOrientedFace q a b c = true → hasOriFaceFin8 q a b c = true := by
    intro q a b c h
    dsimp [zhTetHasOrientedFace, zhEvenCycle3] at h
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with (((⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) |
                    (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)) |
                   (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)) |
                  (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;>
      simp [hasOriFaceFin8, evenCycle3Fin8]

  have hNoClash8Bool :
      (let L_out := wtShell12Pattern.map outerPat8
       let L_col := wtShell12Pattern.map innerPat8
       L_out.all (fun q₁ =>
         (htcTetOriTriples q₁).all (fun p =>
           !(Nat.blt p.1.val 4 && Nat.blt p.2.1.val 4 && Nat.blt p.2.2.val 4) ||
           L_col.all (fun q₂ => !hasOriFaceFin8 q₂ p.1 p.2.1 p.2.2)))) = true := rfl

  have hCrossNoClash : ∀ t_out ∈ M_out.tets, ∀ t_col ∈ M_col.tets, ∀ a b c : Fin M₃.n,
      zhTetHasOrientedFace (oisgMapTet4 φ_out t_out) a b c = true →
      zhTetHasOrientedFace (oisgMapTet4 φ_col t_col) a b c = true → False := by
    intro t_out ht_out t_col ht_col a b c h1 h2
    obtain ⟨ha1, hb1, hc1⟩ := hOriMem _ a b c h1
    obtain ⟨ha2, hb2, hc2⟩ := hOriMem _ a b c h2
    rw [hTetFinsetMap] at ha1 hb1 hc1 ha2 hb2 hc2
    rcases Finset.mem_image.mp ha1 with ⟨u_a, hu_a, rfl⟩
    rcases Finset.mem_image.mp ha2 with ⟨w_a, hw_a, hEq_a⟩
    rcases Finset.mem_image.mp hb1 with ⟨u_b, _hu_b, rfl⟩
    rcases Finset.mem_image.mp hb2 with ⟨w_b, _hw_b, hEq_b⟩
    rcases Finset.mem_image.mp hc1 with ⟨u_c, _hu_c, rfl⟩
    rcases Finset.mem_image.mp hc2 with ⟨w_c, _hw_c, hEq_c⟩
    obtain ⟨j_a, rfl, rfl⟩ := hOverlap u_a w_a hEq_a.symm
    obtain ⟨j_b, rfl, rfl⟩ := hOverlap u_b w_b hEq_b.symm
    obtain ⟨j_c, rfl, rfl⟩ := hOverlap u_c w_c hEq_c.symm
    obtain ⟨pat₁, hpat₁, ht_out_eq⟩ := hSh_out.2.2.2.2.2.2.2 t_out ht_out ⟨j_a, hu_a⟩
    obtain ⟨pat₂, hpat₂, ht_col_eq⟩ := hSh_col.2.2.2.2.2.2.2 t_col ht_col ⟨j_a, hw_a⟩
    dsimp only at ht_out_eq ht_col_eq
    rw [← hMapOuterPat pat₁] at ht_out_eq
    rw [← hMapInnerPat pat₂] at ht_col_eq
    subst ht_out_eq ht_col_eq
    have h1' : zhTetHasOrientedFace (outerPat8 pat₁) (fin8R2 j_a) (fin8R2 j_b) (fin8R2 j_c) = true := by
      have hComp : oisgMapTet4 φ_out (oisgMapTet4 emb_out (outerPat8 pat₁)) =
          oisgMapTet4 (φ_out ∘ emb_out) (outerPat8 pat₁) := rfl
      have ha_eq : (φ_out ∘ emb_out) (fin8R2 j_a) = φ_out (v_r2 j_a) :=
        congrArg φ_out (hEmb8_r2 v_r2 v_rout j_a)
      have hb_eq : (φ_out ∘ emb_out) (fin8R2 j_b) = φ_out (v_r2 j_b) :=
        congrArg φ_out (hEmb8_r2 v_r2 v_rout j_b)
      have hc_eq : (φ_out ∘ emb_out) (fin8R2 j_c) = φ_out (v_r2 j_c) :=
        congrArg φ_out (hEmb8_r2 v_r2 v_rout j_c)
      rw [hComp, ← ha_eq, ← hb_eq, ← hc_eq,
          hOriMap (hInj_out.comp hInj_embOut)] at h1
      exact h1
    have h2' : zhTetHasOrientedFace (innerPat8 pat₂) (fin8R2 j_a) (fin8R2 j_b) (fin8R2 j_c) = true := by
      have hComp : oisgMapTet4 φ_col (oisgMapTet4 emb_col (innerPat8 pat₂)) =
          oisgMapTet4 (φ_col ∘ emb_col) (innerPat8 pat₂) := rfl
      have ha_eq : (φ_col ∘ emb_col) (fin8R2 j_a) = φ_out (v_r2 j_a) :=
        (congrArg φ_col (hEmb8_r2 w_r2 w_r1 j_a)).trans (hPhi_r2 j_a)
      have hb_eq : (φ_col ∘ emb_col) (fin8R2 j_b) = φ_out (v_r2 j_b) :=
        (congrArg φ_col (hEmb8_r2 w_r2 w_r1 j_b)).trans (hPhi_r2 j_b)
      have hc_eq : (φ_col ∘ emb_col) (fin8R2 j_c) = φ_out (v_r2 j_c) :=
        (congrArg φ_col (hEmb8_r2 w_r2 w_r1 j_c)).trans (hPhi_r2 j_c)
      rw [hComp, ← ha_eq, ← hb_eq, ← hc_eq,
          hOriMap (hInj_col.comp hInj_embCol)] at h2
      exact h2
    have hq₁_mem : outerPat8 pat₁ ∈ wtShell12Pattern.map outerPat8 :=
      List.mem_map.mpr ⟨pat₁, hpat₁, rfl⟩
    have hq₂_mem : innerPat8 pat₂ ∈ wtShell12Pattern.map innerPat8 :=
      List.mem_map.mpr ⟨pat₂, hpat₂, rfl⟩
    have hp_mem := hOriMemTriples (outerPat8 pat₁) (fin8R2 j_a) (fin8R2 j_b) (fin8R2 j_c) h1'
    have hStep1 := List.all_eq_true.mp hNoClash8Bool (outerPat8 pat₁) hq₁_mem
    have hStep2 := List.all_eq_true.mp hStep1 (fin8R2 j_a, fin8R2 j_b, fin8R2 j_c) hp_mem
    have hBlt : ∀ j : Fin 4, Nat.blt (fin8R2 j).val 4 = true := by intro j; fin_cases j <;> rfl
    simp only [hBlt j_a, hBlt j_b, hBlt j_c, Bool.and_self, Bool.not_true, Bool.false_or] at hStep2
    have hStep3 := List.all_eq_true.mp hStep2 (innerPat8 pat₂) hq₂_mem
    have hTrue := hOriToFin8Bool (innerPat8 pat₂) (fin8R2 j_a) (fin8R2 j_b) (fin8R2 j_c) h2'
    rw [hTrue] at hStep3
    cases hStep3

  have hC6 : ∀ τ₁ ∈ M₃.tets, ∀ τ₂ ∈ M₃.tets, τ₁ ≠ τ₂ → ∀ a b c : Fin M₃.n,
      ¬ (zhTetHasOrientedFace τ₁ a b c = true ∧ zhTetHasOrientedFace τ₂ a b c = true) := by
    intro τ₁ hτ₁ τ₂ hτ₂ hNe a b c ⟨h1, h2⟩
    rw [hTets_M3] at hτ₁ hτ₂
    rcases List.mem_append.mp hτ₁ with hτ₁_out | hτ₁_col <;>
      rcases List.mem_append.mp hτ₂ with hτ₂_out | hτ₂_col
    · rcases List.mem_map.mp hτ₁_out with ⟨t₁, ht₁, rfl⟩
      rcases List.mem_map.mp hτ₂_out with ⟨t₂, ht₂, rfl⟩
      have ht_ne : t₁ ≠ t₂ := fun h => hNe (h ▸ rfl)
      obtain ⟨ha, hb, hc⟩ := hOriMem _ a b c h1
      rw [hTetFinsetMap] at ha hb hc
      rcases Finset.mem_image.mp ha with ⟨a₀, _, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨b₀, _, rfl⟩
      rcases Finset.mem_image.mp hc with ⟨c₀, _, rfl⟩
      rw [hOriMap hInj_out] at h1 h2
      exact hMan_out.2.2.2.2.2.1 t₁ ht₁ t₂ ht₂ ht_ne a₀ b₀ c₀ ⟨h1, h2⟩
    · rcases List.mem_map.mp hτ₁_out with ⟨t₁, ht₁, rfl⟩
      rcases List.mem_map.mp hτ₂_col with ⟨t₂, ht₂, rfl⟩
      exact hCrossNoClash t₁ ht₁ t₂ ht₂ a b c h1 h2
    · rcases List.mem_map.mp hτ₁_col with ⟨t₁, ht₁, rfl⟩
      rcases List.mem_map.mp hτ₂_out with ⟨t₂, ht₂, rfl⟩
      exact hCrossNoClash t₂ ht₂ t₁ ht₁ a b c h2 h1
    · rcases List.mem_map.mp hτ₁_col with ⟨t₁, ht₁, rfl⟩
      rcases List.mem_map.mp hτ₂_col with ⟨t₂, ht₂, rfl⟩
      have ht_ne : t₁ ≠ t₂ := fun h => hNe (h ▸ rfl)
      obtain ⟨ha, hb, hc⟩ := hOriMem _ a b c h1
      rw [hTetFinsetMap] at ha hb hc
      rcases Finset.mem_image.mp ha with ⟨a₀, _, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨b₀, _, rfl⟩
      rcases Finset.mem_image.mp hc with ⟨c₀, _, rfl⟩
      rw [hOriMap hInj_col] at h1 h2
      exact hMan_col.2.2.2.2.2.1 t₁ ht₁ t₂ ht₂ ht_ne a₀ b₀ c₀ ⟨h1, h2⟩

  
  
  
  let cnt_out : Finset (Fin M₃.n) → ℕ := fun f =>
    (M_out.tets.filter (fun t => decide (f ⊆ (zhTetFinset t).image φ_out))).length
  let cnt_col : Finset (Fin M₃.n) → ℕ := fun f =>
    (M_col.tets.filter (fun t => decide (f ⊆ (zhTetFinset t).image φ_col))).length

  have hCntEq : ∀ f : Finset (Fin M₃.n),
      (M₃.tets.filter (fun τ => decide (f ⊆ zhTetFinset τ))).length = cnt_out f + cnt_col f := by
    intro f
    rw [hTets_M3, List.filter_append, List.length_append, List.filter_map, List.filter_map,
        List.length_map, List.length_map]
    dsimp only [cnt_out, cnt_col, Function.comp_def]
    simp only [hTetFinsetMap]

  have hCntOutImg : ∀ f₀ : Finset (Fin M_out.n),
      cnt_out (f₀.image φ_out) =
        (M_out.tets.filter (fun t => decide (f₀ ⊆ zhTetFinset t))).length := by
    intro f₀
    dsimp [cnt_out]
    congr 2
    ext t
    exact decide_eq_decide.mpr (Finset.image_subset_image_iff hInj_out)

  have hCntColImg : ∀ f₁ : Finset (Fin M_col.n),
      cnt_col (f₁.image φ_col) =
        (M_col.tets.filter (fun t => decide (f₁ ⊆ zhTetFinset t))).length := by
    intro f₁
    dsimp [cnt_col]
    congr 2
    ext t
    exact decide_eq_decide.mpr (Finset.image_subset_image_iff hInj_col)

  have hCntOutPos : ∀ f : Finset (Fin M₃.n), 0 < cnt_out f →
      ∃ f₀ : Finset (Fin M_out.n),
        (∃ t ∈ M_out.tets, f₀ ⊆ zhTetFinset t) ∧ f₀.image φ_out = f ∧ f₀.card = f.card := by
    intro f hpos
    cases hL : M_out.tets.filter (fun t => decide (f ⊆ (zhTetFinset t).image φ_out)) with
    | nil =>
        dsimp [cnt_out] at hpos
        rw [hL] at hpos
        cases hpos
    | cons t ts =>
        have ht_filt : t ∈ M_out.tets.filter (fun t => decide (f ⊆ (zhTetFinset t).image φ_out)) := by
          rw [hL]; simp
        obtain ⟨ht_mem, ht_sub_b⟩ := List.mem_filter.mp ht_filt
        have ht_sub : f ⊆ (zhTetFinset t).image φ_out := of_decide_eq_true ht_sub_b
        obtain ⟨f₀, hf₀_sub, hf₀_eq⟩ := Finset.subset_image_iff.mp ht_sub
        refine ⟨f₀, ⟨t, ht_mem, hf₀_sub⟩, hf₀_eq, ?_⟩
        rw [← hf₀_eq, Finset.card_image_of_injective _ hInj_out]

  have hCntColPos : ∀ f : Finset (Fin M₃.n), 0 < cnt_col f →
      ∃ f₁ : Finset (Fin M_col.n),
        (∃ t ∈ M_col.tets, f₁ ⊆ zhTetFinset t) ∧ f₁.image φ_col = f ∧ f₁.card = f.card := by
    intro f hpos
    cases hL : M_col.tets.filter (fun t => decide (f ⊆ (zhTetFinset t).image φ_col)) with
    | nil =>
        dsimp [cnt_col] at hpos
        rw [hL] at hpos
        cases hpos
    | cons t ts =>
        have ht_filt : t ∈ M_col.tets.filter (fun t => decide (f ⊆ (zhTetFinset t).image φ_col)) := by
          rw [hL]; simp
        obtain ⟨ht_mem, ht_sub_b⟩ := List.mem_filter.mp ht_filt
        have ht_sub : f ⊆ (zhTetFinset t).image φ_col := of_decide_eq_true ht_sub_b
        obtain ⟨f₁, hf₁_sub, hf₁_eq⟩ := Finset.subset_image_iff.mp ht_sub
        refine ⟨f₁, ⟨t, ht_mem, hf₁_sub⟩, hf₁_eq, ?_⟩
        rw [← hf₁_eq, Finset.card_image_of_injective _ hInj_col]

  let V_mid : Finset (Fin M₃.n) := Finset.univ.image (fun j : Fin 4 => φ_out (v_r2 j))
  have hVmid_card : V_mid.card = 4 := by
    change (Finset.univ.image (φ_out ∘ v_r2)).card = 4
    rw [Finset.card_image_of_injective _ (hInj_out.comp hSh_out.1)]
    rfl

  have hVmid_col : V_mid = Finset.univ.image (fun j : Fin 4 => φ_col (w_r2 j)) := by
    dsimp [V_mid]
    congr 1
    funext j
    exact (hPhi_r2 j).symm

  have hNonSeamZero : ∀ f : Finset (Fin M₃.n), ¬ (f ⊆ V_mid) →
      cnt_out f = 0 ∨ cnt_col f = 0 := by
    intro f hnsub
    by_cases h0 : cnt_out f = 0
    · exact Or.inl h0
    · right
      by_contra h1
      obtain ⟨f₀, _, hf₀_eq, _⟩ := hCntOutPos f (Nat.pos_of_ne_zero h0)
      obtain ⟨f₁, _, hf₁_eq, _⟩ := hCntColPos f (Nat.pos_of_ne_zero h1)
      apply hnsub
      intro z hz
      have hz_out : z ∈ f₀.image φ_out := hf₀_eq ▸ hz
      have hz_col : z ∈ f₁.image φ_col := hf₁_eq ▸ hz
      rcases Finset.mem_image.mp hz_out with ⟨u, _, rfl⟩
      rcases Finset.mem_image.mp hz_col with ⟨w, _, hw_eq⟩
      obtain ⟨j, rfl, _⟩ := hOverlap u w hw_eq.symm
      exact Finset.mem_image_of_mem _ (Finset.mem_univ j)

  have hFilterUniqueLengthOne : ∀ {α : Type} (L : List α) (p : α → Bool) (x₀ : α),
      L.Nodup → x₀ ∈ L → p x₀ = true → (∀ x ∈ L, p x = true → x = x₀) →
      (L.filter p).length = 1 := by
    intro α L p x₀ hNodup hx₀ hp₀ hUniq
    induction L with
    | nil => cases hx₀
    | cons a as ih =>
        obtain ⟨ha_not_mem, hNodup_as⟩ := List.nodup_cons.mp hNodup
        by_cases ha : a = x₀
        · subst ha
          rw [List.filter_cons_of_pos hp₀]
          have hEmpty : as.filter p = [] := by
            rw [List.filter_eq_nil_iff]
            intro y hy hp_y
            have hy_eq : y = a := hUniq y (List.mem_cons_of_mem a hy) hp_y
            exact ha_not_mem (hy_eq ▸ hy)
          rw [hEmpty]
          rfl
        · have hx₀_as : x₀ ∈ as := by
            rcases List.mem_cons.mp hx₀ with hEq | hMem
            · exact False.elim (ha hEq.symm)
            · exact hMem
          have hpa_false : ¬ (p a = true) :=
            fun hpa => ha (hUniq a List.mem_cons_self hpa)
          rw [List.filter_cons_of_neg hpa_false]
          exact ih hNodup_as hx₀_as (fun x hx hpx => hUniq x (List.mem_cons_of_mem a hx) hpx)

  let eqTet8 : (Fin 8 × Fin 8 × Fin 8 × Fin 8) → (Fin 8 × Fin 8 × Fin 8 × Fin 8) → Bool :=
    fun q₁ q₂ => (q₁.1 == q₂.1) && (q₁.2.1 == q₂.2.1) && (q₁.2.2.1 == q₂.2.2.1) && (q₁.2.2.2 == q₂.2.2.2)
  let inTet8 : Fin 8 → (Fin 8 × Fin 8 × Fin 8 × Fin 8) → Bool :=
    fun x q => (x == q.1) || (x == q.2.1) || (x == q.2.2.1) || (x == q.2.2.2)
  let hasSeamFace8 : Fin 4 → (Fin 8 × Fin 8 × Fin 8 × Fin 8) → Bool :=
    fun i q => (List.finRange 4).all (fun k => (k == i) || inTet8 (fin8R2 k) q)
  let outSeamTet8 : Fin 4 → (Fin 8 × Fin 8 × Fin 8 × Fin 8) := fun i =>
    match i.val with
    | 0 => (5, 1, 3, 2)
    | 1 => (4, 0, 2, 3)
    | 2 => (4, 0, 3, 1)
    | _ => (4, 0, 1, 2)
  let colSeamTet8 : Fin 4 → (Fin 8 × Fin 8 × Fin 8 × Fin 8) := fun i =>
    match i.val with
    | 0 => (1, 2, 7, 3)
    | 1 => (0, 2, 3, 7)
    | 2 => (0, 1, 7, 3)
    | _ => (0, 1, 2, 6)

  have hEqTet8_iff : ∀ q₁ q₂ : Fin 8 × Fin 8 × Fin 8 × Fin 8, eqTet8 q₁ q₂ = true ↔ q₁ = q₂ := by
    rintro ⟨a1, b1, c1, d1⟩ ⟨a2, b2, c2, d2⟩
    simp [eqTet8, Prod.mk.injEq, and_assoc]

  have hSeamFace8_iff : ∀ (i : Fin 4) (q : Fin 8 × Fin 8 × Fin 8 × Fin 8),
      hasSeamFace8 i q = true ↔ (Finset.univ.erase i).image fin8R2 ⊆ zhTetFinset q := by
    intro i q
    have hIn : ∀ x : Fin 8, inTet8 x q = true ↔ x ∈ zhTetFinset q := by
      intro x; simp [inTet8, zhTetFinset, or_assoc]
    constructor
    · intro h z hz
      rcases Finset.mem_image.mp hz with ⟨k, hk_er, rfl⟩
      have hk_ne : k ≠ i := (Finset.mem_erase.mp hk_er).1
      have hStep := List.all_eq_true.mp h k (List.mem_finRange k)
      simp only [Bool.or_eq_true, beq_iff_eq] at hStep
      rcases hStep with rfl | hInK
      · exact False.elim (hk_ne rfl)
      · exact (hIn (fin8R2 k)).mp hInK
    · intro hSub
      refine List.all_eq_true.mpr fun k _ => ?_
      simp only [Bool.or_eq_true, beq_iff_eq]
      by_cases hk : k = i
      · exact Or.inl hk
      · right
        exact (hIn (fin8R2 k)).mpr
          (hSub (Finset.mem_image_of_mem fin8R2 (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)))

  have hSeamOut8Bool :
      (let L_out := wtShell12Pattern.map outerPat8
       (List.finRange 4).all (fun i =>
         L_out.any (fun q => eqTet8 q (outSeamTet8 i)) &&
         hasSeamFace8 i (outSeamTet8 i) &&
         L_out.all (fun q => !hasSeamFace8 i q || eqTet8 q (outSeamTet8 i)))) = true := rfl

  have hSeamCol8Bool :
      (let L_col := wtShell12Pattern.map innerPat8
       (List.finRange 4).all (fun i =>
         L_col.any (fun q => eqTet8 q (colSeamTet8 i)) &&
         hasSeamFace8 i (colSeamTet8 i) &&
         L_col.all (fun q => !hasSeamFace8 i q || eqTet8 q (colSeamTet8 i)))) = true := rfl

  have hSeamOutMult : ∀ i : Fin 4,
      (M_out.tets.filter (fun t =>
        decide ((Finset.univ.erase i).image v_r2 ⊆ zhTetFinset t))).length = 1 := by
    intro i
    have hRow := List.all_eq_true.mp hSeamOut8Bool i (List.mem_finRange i)
    simp only [Bool.and_eq_true] at hRow
    obtain ⟨⟨hAny, hHas⟩, hUniq8⟩ := hRow
    obtain ⟨q₀, hq₀_mem, hq₀_eqb⟩ := List.any_eq_true.mp hAny
    rw [(hEqTet8_iff _ _).mp hq₀_eqb] at hq₀_mem
    rcases List.mem_map.mp hq₀_mem with ⟨pat₀, hpat₀, hpat₀_eq⟩
    let t₀_out := oisgMapTet4 emb_out (outSeamTet8 i)
    have ht₀_mem : t₀_out ∈ M_out.tets := by
      dsimp [t₀_out]
      rw [← hpat₀_eq, hMapOuterPat pat₀]
      exact hSh_out.2.2.2.2.2.2.1 pat₀ hpat₀
    have hImgFace : ((Finset.univ.erase i).image fin8R2).image emb_out =
        (Finset.univ.erase i).image v_r2 := by
      rw [Finset.image_image]
      congr 1
      funext k
      exact hEmb8_r2 v_r2 v_rout k
    have ht₀_sub : decide ((Finset.univ.erase i).image v_r2 ⊆ zhTetFinset t₀_out) = true := by
      rw [decide_eq_true_eq, ← hImgFace, hTetFinsetMap,
          Finset.image_subset_image_iff hInj_embOut]
      exact (hSeamFace8_iff i (outSeamTet8 i)).mp hHas
    have hNodup_tets : M_out.tets.Nodup := List.Nodup.of_map zhTetFinset hMan_out.2.1
    refine hFilterUniqueLengthOne M_out.tets
      (fun t => decide ((Finset.univ.erase i).image v_r2 ⊆ zhTetFinset t))
      t₀_out hNodup_tets ht₀_mem ht₀_sub ?_
    intro t ht hsub_b
    have hsub : (Finset.univ.erase i).image v_r2 ⊆ zhTetFinset t := of_decide_eq_true hsub_b
    let k₀ : Fin 4 := if i = 0 then 1 else 0
    have hk₀_ne : k₀ ≠ i := by fin_cases i <;> decide
    have hvk₀_mem : v_r2 k₀ ∈ zhTetFinset t :=
      hsub (Finset.mem_image_of_mem v_r2 (Finset.mem_erase.mpr ⟨hk₀_ne, Finset.mem_univ k₀⟩))
    obtain ⟨pat, hpat, ht_eq⟩ := hSh_out.2.2.2.2.2.2.2 t ht ⟨k₀, hvk₀_mem⟩
    dsimp only at ht_eq
    rw [← hMapOuterPat pat] at ht_eq
    subst ht_eq
    rw [← hImgFace, hTetFinsetMap, Finset.image_subset_image_iff hInj_embOut] at hsub
    have hHas_q : hasSeamFace8 i (outerPat8 pat) = true :=
      (hSeamFace8_iff i (outerPat8 pat)).mpr hsub
    have hUniq_q :=
      List.all_eq_true.mp hUniq8 (outerPat8 pat) (List.mem_map.mpr ⟨pat, hpat, rfl⟩)
    rw [hHas_q] at hUniq_q
    simp only [Bool.not_true, Bool.false_or] at hUniq_q
    exact congrArg (oisgMapTet4 emb_out) ((hEqTet8_iff _ _).mp hUniq_q)

  have hSeamColMult : ∀ i : Fin 4,
      (M_col.tets.filter (fun t =>
        decide ((Finset.univ.erase i).image w_r2 ⊆ zhTetFinset t))).length = 1 := by
    intro i
    have hRow := List.all_eq_true.mp hSeamCol8Bool i (List.mem_finRange i)
    simp only [Bool.and_eq_true] at hRow
    obtain ⟨⟨hAny, hHas⟩, hUniq8⟩ := hRow
    obtain ⟨q₀, hq₀_mem, hq₀_eqb⟩ := List.any_eq_true.mp hAny
    rw [(hEqTet8_iff _ _).mp hq₀_eqb] at hq₀_mem
    rcases List.mem_map.mp hq₀_mem with ⟨pat₀, hpat₀, hpat₀_eq⟩
    let t₀_col := oisgMapTet4 emb_col (colSeamTet8 i)
    have ht₀_mem : t₀_col ∈ M_col.tets := by
      dsimp [t₀_col]
      rw [← hpat₀_eq, hMapInnerPat pat₀]
      exact hSh_col.2.2.2.2.2.2.1 pat₀ hpat₀
    have hImgFace : ((Finset.univ.erase i).image fin8R2).image emb_col =
        (Finset.univ.erase i).image w_r2 := by
      rw [Finset.image_image]
      congr 1
      funext k
      exact hEmb8_r2 w_r2 w_r1 k
    have ht₀_sub : decide ((Finset.univ.erase i).image w_r2 ⊆ zhTetFinset t₀_col) = true := by
      rw [decide_eq_true_eq, ← hImgFace, hTetFinsetMap,
          Finset.image_subset_image_iff hInj_embCol]
      exact (hSeamFace8_iff i (colSeamTet8 i)).mp hHas
    have hNodup_tets : M_col.tets.Nodup := List.Nodup.of_map zhTetFinset hMan_col.2.1
    refine hFilterUniqueLengthOne M_col.tets
      (fun t => decide ((Finset.univ.erase i).image w_r2 ⊆ zhTetFinset t))
      t₀_col hNodup_tets ht₀_mem ht₀_sub ?_
    intro t ht hsub_b
    have hsub : (Finset.univ.erase i).image w_r2 ⊆ zhTetFinset t := of_decide_eq_true hsub_b
    let k₀ : Fin 4 := if i = 0 then 1 else 0
    have hk₀_ne : k₀ ≠ i := by fin_cases i <;> decide
    have hwk₀_mem : w_r2 k₀ ∈ zhTetFinset t :=
      hsub (Finset.mem_image_of_mem w_r2 (Finset.mem_erase.mpr ⟨hk₀_ne, Finset.mem_univ k₀⟩))
    obtain ⟨pat, hpat, ht_eq⟩ := hSh_col.2.2.2.2.2.2.2 t ht ⟨k₀, hwk₀_mem⟩
    dsimp only at ht_eq
    rw [← hMapInnerPat pat] at ht_eq
    subst ht_eq
    rw [← hImgFace, hTetFinsetMap, Finset.image_subset_image_iff hInj_embCol] at hsub
    have hHas_q : hasSeamFace8 i (innerPat8 pat) = true :=
      (hSeamFace8_iff i (innerPat8 pat)).mpr hsub
    have hUniq_q :=
      List.all_eq_true.mp hUniq8 (innerPat8 pat) (List.mem_map.mpr ⟨pat, hpat, rfl⟩)
    rw [hHas_q] at hUniq_q
    simp only [Bool.not_true, Bool.false_or] at hUniq_q
    exact congrArg (oisgMapTet4 emb_col) ((hEqTet8_iff _ _).mp hUniq_q)

  have hSeamFaceMultTwo : ∀ f : Finset (Fin M₃.n),
      f.card = 3 → f ⊆ V_mid → cnt_out f + cnt_col f = 2 := by
    intro f hf_card hf_sub
    have hNotSub : ¬ (V_mid ⊆ f) := by
      intro hSub
      have hle : V_mid.card ≤ f.card := Finset.card_le_card hSub
      omega
    obtain ⟨z₀, hz₀_V, hz₀_nf⟩ := Finset.not_subset.mp hNotSub
    rcases Finset.mem_image.mp hz₀_V with ⟨i, _, rfl⟩
    let F_i : Finset (Fin M₃.n) := ((Finset.univ.erase i).image v_r2).image φ_out
    have hFi_card : F_i.card = 3 := by
      dsimp [F_i]
      rw [Finset.card_image_of_injective _ hInj_out,
          Finset.card_image_of_injective _ hSh_out.1,
          Finset.card_erase_of_mem (Finset.mem_univ i)]
      rfl
    have hf_sub_Fi : f ⊆ F_i := by
      intro z hz
      rcases Finset.mem_image.mp (hf_sub hz) with ⟨k, _, rfl⟩
      have hki : k ≠ i := fun hEq => hz₀_nf (hEq ▸ hz)
      exact Finset.mem_image_of_mem φ_out
        (Finset.mem_image_of_mem v_r2 (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩))
    have hf_eq_out : f = ((Finset.univ.erase i).image v_r2).image φ_out :=
      Finset.eq_of_subset_of_card_le hf_sub_Fi (by rw [hFi_card, hf_card])
    have hf_eq_col : f = ((Finset.univ.erase i).image w_r2).image φ_col := by
      rw [hf_eq_out, Finset.image_image, Finset.image_image]
      congr 1
      funext k
      exact (hPhi_r2 k).symm
    have h1 : cnt_out f = 1 := by
      rw [hf_eq_out, hCntOutImg]
      exact hSeamOutMult i
    have h2 : cnt_col f = 1 := by
      rw [hf_eq_col, hCntColImg]
      exact hSeamColMult i
    omega

  have hC5 : ∀ f : Finset (Fin M₃.n), f.card = 3 → (∃ τ ∈ M₃.tets, f ⊆ zhTetFinset τ) →
      (M₃.tets.filter (fun τ => decide (f ⊆ zhTetFinset τ))).length = 1 ∨
      (M₃.tets.filter (fun τ => decide (f ⊆ zhTetFinset τ))).length = 2 := by
    intro f hf_card ⟨τ, hτ_mem, hf_sub_τ⟩
    have hPos : 0 < (M₃.tets.filter (fun τ => decide (f ⊆ zhTetFinset τ))).length :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨hτ_mem, decide_eq_true hf_sub_τ⟩)
    rw [hCntEq f] at hPos ⊢
    by_cases hSeam : f ⊆ V_mid
    · exact Or.inr (hSeamFaceMultTwo f hf_card hSeam)
    · rcases hNonSeamZero f hSeam with h0_out | h0_col
      · have hPosCol : 0 < cnt_col f := by omega
        obtain ⟨f₁, hf₁_ex, hf₁_eq, hf₁_card⟩ := hCntColPos f hPosCol
        have hMult := hMan_col.2.2.2.2.1 f₁ (hf₁_card.trans hf_card) hf₁_ex
        rw [← hCntColImg f₁, hf₁_eq] at hMult
        omega
      · have hPosOut : 0 < cnt_out f := by omega
        obtain ⟨f₀, hf₀_ex, hf₀_eq, hf₀_card⟩ := hCntOutPos f hPosOut
        have hMult := hMan_out.2.2.2.2.1 f₀ (hf₀_card.trans hf_card) hf₀_ex
        rw [← hCntOutImg f₀, hf₀_eq] at hMult
        omega

  have hCombBdryIff : ∀ f : Finset (Fin M₃.n),
      M₃.isBdryFace f ↔
        (∃ f₀ : Finset (Fin M_out.n),
          M_out.isBdryFace f₀ ∧ ¬ (f₀ ⊆ Finset.univ.image v_r2) ∧ f = f₀.image φ_out) ∨
        (∃ f₁ : Finset (Fin M_col.n),
          M_col.isBdryFace f₁ ∧ ¬ (f₁ ⊆ Finset.univ.image w_r2) ∧ f = f₁.image φ_col) := by
    intro f
    dsimp [ZHCombMan3.isBdryFace]
    rw [hCntEq f]
    constructor
    · rintro ⟨hf_card, hSum1⟩
      have hNotSeam : ¬ (f ⊆ V_mid) := by
        intro hSub
        have hSum2 := hSeamFaceMultTwo f hf_card hSub
        omega
      have hCases : (cnt_out f = 1 ∧ cnt_col f = 0) ∨ (cnt_out f = 0 ∧ cnt_col f = 1) := by omega
      rcases hCases with ⟨hOut1, _⟩ | ⟨_, hCol1⟩
      · obtain ⟨f₀, _, hf₀_eq, hf₀_card⟩ := hCntOutPos f (by omega)
        left
        refine ⟨f₀, ⟨hf₀_card.trans hf_card, ?_⟩, ?_, hf₀_eq.symm⟩
        · rw [← hCntOutImg f₀, hf₀_eq]; exact hOut1
        · intro hSub0
          apply hNotSeam
          rw [← hf₀_eq]
          intro z hz
          rcases Finset.mem_image.mp hz with ⟨u, hu, rfl⟩
          rcases Finset.mem_image.mp (hSub0 hu) with ⟨j, _, rfl⟩
          exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
      · obtain ⟨f₁, _, hf₁_eq, hf₁_card⟩ := hCntColPos f (by omega)
        right
        refine ⟨f₁, ⟨hf₁_card.trans hf_card, ?_⟩, ?_, hf₁_eq.symm⟩
        · rw [← hCntColImg f₁, hf₁_eq]; exact hCol1
        · intro hSub1
          apply hNotSeam
          rw [← hf₁_eq, hVmid_col]
          intro z hz
          rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
          rcases Finset.mem_image.mp (hSub1 hw) with ⟨j, _, rfl⟩
          exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    · rintro (⟨f₀, ⟨hf₀_card, hf₀_len⟩, hnsub0, rfl⟩ | ⟨f₁, ⟨hf₁_card, hf₁_len⟩, hnsub1, rfl⟩)
      · have hf_card : (f₀.image φ_out).card = 3 := by
          rw [Finset.card_image_of_injective _ hInj_out]; exact hf₀_card
        have hOut1 : cnt_out (f₀.image φ_out) = 1 := by
          rw [hCntOutImg]; exact hf₀_len
        have hNotSeam : ¬ (f₀.image φ_out ⊆ V_mid) := by
          intro hSub
          have hEqV : V_mid = (Finset.univ.image v_r2).image φ_out := by
            dsimp [V_mid]; rw [Finset.image_image]; rfl
          rw [hEqV, Finset.image_subset_image_iff hInj_out] at hSub
          exact hnsub0 hSub
        rcases hNonSeamZero (f₀.image φ_out) hNotSeam with h0_out | h0_col
        · omega
        · exact ⟨hf_card, by omega⟩
      · have hf_card : (f₁.image φ_col).card = 3 := by
          rw [Finset.card_image_of_injective _ hInj_col]; exact hf₁_card
        have hCol1 : cnt_col (f₁.image φ_col) = 1 := by
          rw [hCntColImg]; exact hf₁_len
        have hNotSeam : ¬ (f₁.image φ_col ⊆ V_mid) := by
          intro hSub
          have hEqV : V_mid = (Finset.univ.image w_r2).image φ_col := by
            rw [hVmid_col, Finset.image_image]; rfl
          rw [hEqV, Finset.image_subset_image_iff hInj_col] at hSub
          exact hnsub1 hSub
        rcases hNonSeamZero (f₁.image φ_col) hNotSeam with h0_out | h0_col
        · exact ⟨hf_card, by omega⟩
        · omega

  
  
  
  have hSingleMemSimp : ∀ {n : ℕ} (s : Finset (Fin n)) (u : Fin n),
      Pi.single u (1 : ℝ) ∈ zhSimplexCarrier n s ↔ u ∈ s := by
    intro n s u
    constructor
    · intro ⟨_, _, hsupp⟩
      by_contra hnu
      have h0 : (Pi.single u (1 : ℝ) : Fin n → ℝ) u = 0 := hsupp u hnu
      simp at h0
    · intro hus
      refine ⟨?_, Fintype.sum_pi_single' u (1 : ℝ), ?_⟩
      · intro k; simp only [Pi.single_apply]; split_ifs <;> norm_num
      · intro k hnk
        have hku : k ≠ u := fun h => hnk (h ▸ hus)
        simp [Pi.single_apply, hku]

  have hConvSimp : ∀ (n : ℕ) (s : Finset (Fin n)), Convex ℝ (zhSimplexCarrier n s) := by
    intro n s x hx y hy a b ha hb hab
    refine ⟨?_, ?_, ?_⟩
    · intro i
      exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, hx.2.1, hy.2.1, mul_one, hab]
    · intro i hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx.2.2 i hi, hy.2.2 i hi,
        mul_zero, add_zero]

  have hBdryCompPush :
      ∀ (K : ZHCombMan3) (N_dst : ℕ)
        (S_keep S_seam : Set (Fin K.n → ℝ))
        (v_seam : Fin 4 → Fin K.n)
        (φ : Fin K.n → Fin N_dst),
        IsClosed S_keep →
        IsClosed S_seam →
        Disjoint S_keep S_seam →
        K.bdryCarrier = S_keep ∪ S_seam →
        S_seam = (⋃ i : Fin 4, zhSimplexCarrier K.n ((Finset.univ.erase i).image v_seam)) →
        Function.Injective φ →
        (∀ f₀ : Finset (Fin K.n), K.isBdryFace f₀ →
          (zhSimplexCarrier K.n f₀ ⊆ S_keep ↔ ¬ (f₀ ⊆ Finset.univ.image v_seam))) ∧
        (∀ f₀ : Finset (Fin K.n), zhSimplexCarrier K.n f₀ ⊆ S_keep →
          zhSimplexCarrier N_dst (f₀.image φ) ⊆ wtPushBaryLin φ '' S_keep ∧
          (∀ x ∈ zhSimplexCarrier K.n f₀,
            wtPushBaryLin φ x ∈ zhSimplexCarrier N_dst (f₀.image φ))) ∧
        wtPushBaryLin φ '' S_keep =
          {z : Fin N_dst → ℝ | ∃ f₀ : Finset (Fin K.n),
            K.isBdryFace f₀ ∧ zhSimplexCarrier K.n f₀ ⊆ S_keep ∧
            z ∈ zhSimplexCarrier N_dst (f₀.image φ)} := by
    intro K N_dst S_keep S_seam v_seam φ hClKeep hClSeam hDisjKS hBdryK hSeamK hInjPhi
    have hPushSimpEq : ∀ f₀ : Finset (Fin K.n),
        wtPushBaryLin φ '' zhSimplexCarrier K.n f₀ = zhSimplexCarrier N_dst (f₀.image φ) := by
      intro f₀
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨?_, ?_, ?_⟩
        · intro j
          change 0 ≤ ∑ i ∈ Finset.univ.filter (fun i => φ i = j), x i
          exact Finset.sum_nonneg (fun i _ => hx.1 i)
        · change (∑ j : Fin N_dst, ∑ i ∈ Finset.univ.filter (fun i => φ i = j), x i) = 1
          rw [← Finset.sum_biUnion]
          · have hUniv : (Finset.univ : Finset (Fin N_dst)).biUnion
                (fun j => Finset.univ.filter (fun i => φ i = j)) = Finset.univ := by
              ext i; simp
            rw [hUniv]; exact hx.2.1
          · intro j₁ _ j₂ _ hne s hs₁ hs₂ i hi
            have h1 := (Finset.mem_filter.mp (hs₁ hi)).2
            have h2 := (Finset.mem_filter.mp (hs₂ hi)).2
            exact False.elim (hne (h1.symm.trans h2))
        · intro j hj
          change (∑ i ∈ Finset.univ.filter (fun i => φ i = j), x i) = 0
          refine Finset.sum_eq_zero fun i hi => hx.2.2 i (fun hif => ?_)
          have hij := (Finset.mem_filter.mp hi).2
          exact hj (hij ▸ Finset.mem_image_of_mem φ hif)
      · intro hz
        let x : Fin K.n → ℝ := fun i => z (φ i)
        have hx_mem : x ∈ zhSimplexCarrier K.n f₀ := by
          refine ⟨fun i => hz.1 (φ i), ?_, ?_⟩
          · have hSum : ∑ i : Fin K.n, x i = ∑ j : Fin N_dst, z j := by
              refine Fintype.sum_of_injective φ hInjPhi x z (fun j hj => ?_) (fun _ => rfl)
              refine hz.2.2 j (fun hjf => ?_)
              rcases Finset.mem_image.mp hjf with ⟨i, _, rfl⟩
              exact hj ⟨i, rfl⟩
            exact hSum.trans hz.2.1
          · intro i hif
            exact hz.2.2 (φ i) (fun hmem => by
              rcases Finset.mem_image.mp hmem with ⟨i', hi'f, hEq⟩
              exact hif (hInjPhi hEq ▸ hi'f))
        refine ⟨x, hx_mem, ?_⟩
        ext j
        change (∑ i ∈ Finset.univ.filter (fun i => φ i = j), z (φ i)) = z j
        by_cases hex : ∃ i₀ : Fin K.n, φ i₀ = j
        · obtain ⟨i₀, rfl⟩ := hex
          have hFilt : Finset.univ.filter (fun i => φ i = φ i₀) = {i₀} := by
            ext i; simp [hInjPhi.eq_iff]
          rw [hFilt, Finset.sum_singleton]
        · push_neg at hex
          have hFilt : Finset.univ.filter (fun i => φ i = j) = ∅ := by
            ext i; simp [hex i]
          rw [hFilt, Finset.sum_empty]
          refine (hz.2.2 j (fun hjf => ?_)).symm
          rcases Finset.mem_image.mp hjf with ⟨i, _, hi_eq⟩
          exact hex i hi_eq
    have hFaceSplit : ∀ f₀ : Finset (Fin K.n), K.isBdryFace f₀ →
        zhSimplexCarrier K.n f₀ ⊆ S_keep ∨ zhSimplexCarrier K.n f₀ ⊆ S_seam := by
      intro f₀ hf₀
      have hSubBdry : zhSimplexCarrier K.n f₀ ⊆ S_keep ∪ S_seam := by
        rw [← hBdryK]
        exact fun w hw => ⟨f₀, hf₀, hw⟩
      have hInterEmpty : zhSimplexCarrier K.n f₀ ∩ (S_keep ∩ S_seam) = ∅ := by
        rw [Set.disjoint_iff_inter_eq_empty.mp hDisjKS, Set.inter_empty]
      exact isPreconnected_iff_subset_of_disjoint_closed.mp
        (hConvSimp K.n f₀).isPreconnected S_keep S_seam hClKeep hClSeam hSubBdry hInterEmpty
    have hPushSub : ∀ f₀ : Finset (Fin K.n), zhSimplexCarrier K.n f₀ ⊆ S_keep →
        zhSimplexCarrier N_dst (f₀.image φ) ⊆ wtPushBaryLin φ '' S_keep ∧
        (∀ x ∈ zhSimplexCarrier K.n f₀,
          wtPushBaryLin φ x ∈ zhSimplexCarrier N_dst (f₀.image φ)) := by
      intro f₀ hf_sub
      refine ⟨?_, fun x hx => ?_⟩
      · rw [← hPushSimpEq f₀]
        exact Set.image_mono hf_sub
      · rw [← hPushSimpEq f₀]
        exact Set.mem_image_of_mem (wtPushBaryLin φ) hx
    refine ⟨?_, hPushSub, ?_⟩
    · intro f₀ hf₀
      constructor
      · intro hf_keep hSubV
        have hf₀_ne : f₀.Nonempty := Finset.card_pos.mp (by have := hf₀.1; omega)
        obtain ⟨u, hu⟩ := hf₀_ne
        rcases Finset.mem_image.mp (hSubV hu) with ⟨j, _, rfl⟩
        let i : Fin 4 := if j = 0 then 1 else 0
        have hji : j ≠ i := by fin_cases j <;> decide
        have hj_mem : v_seam j ∈ (Finset.univ.erase i).image v_seam :=
          Finset.mem_image_of_mem v_seam (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
        have hInSeam : Pi.single (v_seam j) (1 : ℝ) ∈ S_seam := by
          rw [hSeamK]
          exact Set.mem_iUnion.mpr ⟨i, (hSingleMemSimp _ _).mpr hj_mem⟩
        have hInKeep : Pi.single (v_seam j) (1 : ℝ) ∈ S_keep :=
          hf_keep ((hSingleMemSimp f₀ (v_seam j)).mpr hu)
        exact Set.disjoint_left.mp hDisjKS hInKeep hInSeam
      · intro hnsub
        rcases hFaceSplit f₀ hf₀ with hKeep | hSeamSub
        · exact hKeep
        · exfalso
          apply hnsub
          intro u hu
          have hu_seam : Pi.single u (1 : ℝ) ∈ S_seam :=
            hSeamSub ((hSingleMemSimp f₀ u).mpr hu)
          rw [hSeamK] at hu_seam
          rcases Set.mem_iUnion.mp hu_seam with ⟨i, hi_mem⟩
          have hu_er : u ∈ (Finset.univ.erase i).image v_seam :=
            (hSingleMemSimp _ u).mp hi_mem
          rcases Finset.mem_image.mp hu_er with ⟨j, _, rfl⟩
          exact Finset.mem_image_of_mem v_seam (Finset.mem_univ j)
    · ext z
      constructor
      · rintro ⟨x, hx_keep, rfl⟩
        have hx_bdry : x ∈ K.bdryCarrier := by rw [hBdryK]; exact Or.inl hx_keep
        rcases hx_bdry with ⟨f₀, hf₀, hx_f₀⟩
        have hf₀_keep : zhSimplexCarrier K.n f₀ ⊆ S_keep := by
          rcases hFaceSplit f₀ hf₀ with hKeep | hSeamSub
          · exact hKeep
          · exact False.elim (Set.disjoint_left.mp hDisjKS hx_keep (hSeamSub hx_f₀))
        exact ⟨f₀, hf₀, hf₀_keep, (hPushSub f₀ hf₀_keep).2 x hx_f₀⟩
      · rintro ⟨f₀, _hf₀, hf₀_keep, hz_mem⟩
        exact (hPushSub f₀ hf₀_keep).1 hz_mem

  obtain ⟨hDich_out, hPush_out, hUnion_out⟩ :=
    hBdryCompPush M_out M₃.n S_out S_mid_out v_r2 φ_out
      hCl_Sout hCl_Smid_out hDisj_out hBdry_out hSh_out.2.2.2.2.2.1 hInj_out

  obtain ⟨hDich_col, hPush_col, hUnion_col⟩ :=
    hBdryCompPush M_col M₃.n B_in_col S_mid_col w_r2 φ_col
      hCl_Bin_col hCl_Smid_col hDisj_col.symm
      (hBdry_col.trans (Set.union_comm S_mid_col B_in_col))
      hSh_col.2.2.2.2.2.1 hInj_col

  have hC7 : ∀ f : Finset (Fin M₃.n),
      M₃.isBdryFace f ↔
        (∃ f₀ : Finset (Fin M_out.n),
          M_out.isBdryFace f₀ ∧ zhSimplexCarrier M_out.n f₀ ⊆ S_out ∧ f = f₀.image φ_out) ∨
        (∃ f₁ : Finset (Fin M_col.n),
          M_col.isBdryFace f₁ ∧ zhSimplexCarrier M_col.n f₁ ⊆ B_in_col ∧ f = f₁.image φ_col) := by
    intro f
    rw [hCombBdryIff f]
    constructor
    · rintro (⟨f₀, hf₀, hnsub₀, hEq⟩ | ⟨f₁, hf₁, hnsub₁, hEq⟩)
      · exact Or.inl ⟨f₀, hf₀, (hDich_out f₀ hf₀).mpr hnsub₀, hEq⟩
      · exact Or.inr ⟨f₁, hf₁, (hDich_col f₁ hf₁).mpr hnsub₁, hEq⟩
    · rintro (⟨f₀, hf₀, hsub₀, hEq⟩ | ⟨f₁, hf₁, hsub₁, hEq⟩)
      · exact Or.inl ⟨f₀, hf₀, (hDich_out f₀ hf₀).mp hsub₀, hEq⟩
      · exact Or.inr ⟨f₁, hf₁, (hDich_col f₁ hf₁).mp hsub₁, hEq⟩

  have hC8 : M₃.bdryCarrier = S_bdry₃ ∪ B_in₃ := by
    ext z
    dsimp [S_bdry₃, B_in₃]
    rw [hUnion_out, hUnion_col]
    simp only [ZHCombMan3.bdryCarrier, Set.mem_setOf_eq, Set.mem_union]
    constructor
    · rintro ⟨f, hf, hz⟩
      rcases (hC7 f).mp hf with ⟨f₀, hf₀, hsub₀, rfl⟩ | ⟨f₁, hf₁, hsub₁, rfl⟩
      · exact Or.inl ⟨f₀, hf₀, hsub₀, hz⟩
      · exact Or.inr ⟨f₁, hf₁, hsub₁, hz⟩
    · rintro (⟨f₀, hf₀, hsub₀, hz⟩ | ⟨f₁, hf₁, hsub₁, hz⟩)
      · exact ⟨f₀.image φ_out, (hC7 _).mpr (Or.inl ⟨f₀, hf₀, hsub₀, rfl⟩), hz⟩
      · exact ⟨f₁.image φ_col, (hC7 _).mpr (Or.inr ⟨f₁, hf₁, hsub₁, rfl⟩), hz⟩

  have hC9 : ∀ f : Finset (Fin M_out.n),
      M_out.isBdryFace f →
      zhSimplexCarrier M_out.n f ⊆ S_out →
      M₃.isBdryFace (f.image φ_out) ∧
      zhSimplexCarrier M₃.n (f.image φ_out) ⊆ S_bdry₃ ∧
      (∀ x ∈ zhSimplexCarrier M_out.n f,
        wtPushBaryLin φ_out x ∈ zhSimplexCarrier M₃.n (f.image φ_out)) := by
    intro f hf hf_sub
    obtain ⟨h1, h2⟩ := hPush_out f hf_sub
    exact ⟨(hC7 _).mpr (Or.inl ⟨f, hf, hf_sub, rfl⟩), h1, h2⟩

  have hC10 : ∀ f : Finset (Fin M_col.n),
      M_col.isBdryFace f →
      zhSimplexCarrier M_col.n f ⊆ B_in_col →
      M₃.isBdryFace (f.image φ_col) ∧
      zhSimplexCarrier M₃.n (f.image φ_col) ⊆ B_in₃ ∧
      (∀ y ∈ zhSimplexCarrier M_col.n f,
        wtPushBaryLin φ_col y ∈ zhSimplexCarrier M₃.n (f.image φ_col)) := by
    intro f hf hf_sub
    obtain ⟨h1, h2⟩ := hPush_col f hf_sub
    exact ⟨(hC7 _).mpr (Or.inr ⟨f, hf, hf_sub, rfl⟩), h1, h2⟩

  exact ⟨hC1, hC2, hC3, hC4, hC5, hC6, hC7, hC8, hC9, hC10⟩


theorem zh_inj_subcomplex_star_chart_transfer : ∀ (M_src M_dst : ZHCombMan3) (φ : Fin M_src.n → Fin M_dst.n) (u : Fin M_src.n),
      IsZHOrientablePLMan3 M_src →
      Function.Injective φ →
      (∀ t ∈ M_src.tets, u ∈ zhTetFinset t → oisgMapTet4 φ t ∈ M_dst.tets) →
      (∀ τ ∈ M_dst.tets, φ u ∈ zhTetFinset τ →
        ∃ t ∈ M_src.tets, u ∈ zhTetFinset t ∧ τ = oisgMapTet4 φ t) →
      ((∃ f : Finset (Fin M_dst.n), M_dst.isBdryFace f ∧ φ u ∈ f) ↔
        (∃ f₀ : Finset (Fin M_src.n), M_src.isBdryFace f₀ ∧ u ∈ f₀)) →
      ((∃ f₀ : Finset (Fin M_src.n), M_src.isBdryFace f₀ ∧ u ∈ f₀) →
        M_dst.closedStar (φ u) ∩ M_dst.bdryCarrier =
          wtPushBaryLin φ '' (M_src.closedStar u ∩ M_src.bdryCarrier)) →
      let v := φ u
      ((∀ f : Finset (Fin M_dst.n), M_dst.isBdryFace f → v ∉ f) →
        ∃ (φ_v : (Fin M_dst.n → ℝ) → R3) (ψ_v : R3 → (Fin M_dst.n → ℝ)),
          ContinuousOn φ_v (M_dst.closedStar v) ∧
          IsZHChartPAOn (closedCube3 1) ψ_v ∧
          (∀ t ∈ M_dst.tets, v ∈ zhTetFinset t →
            IsPiecewiseAffineMapOn stdTetSet3 (φ_v ∘ zhStdTetEmbed M_dst.n t)) ∧
          Set.MapsTo φ_v (M_dst.closedStar v) (closedCube3 1) ∧
          Set.MapsTo ψ_v (closedCube3 1) (M_dst.closedStar v) ∧
          (∀ w ∈ M_dst.closedStar v, ψ_v (φ_v w) = w) ∧
          (∀ x ∈ closedCube3 1, φ_v (ψ_v x) = x) ∧
          φ_v (Pi.single v 1) = 0 ∧
          φ_v '' {w ∈ M_dst.closedStar v | w v = 0} = closedCube3 1 \ openCube3 1) ∧
      ((∃ f : Finset (Fin M_dst.n), M_dst.isBdryFace f ∧ v ∈ f) →
        ∃ (φ_v : (Fin M_dst.n → ℝ) → R3) (ψ_v : R3 → (Fin M_dst.n → ℝ)),
          let H_plus := {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2}
          ContinuousOn φ_v (M_dst.closedStar v) ∧
          IsZHChartPAOn H_plus ψ_v ∧
          (∀ t ∈ M_dst.tets, v ∈ zhTetFinset t →
            IsPiecewiseAffineMapOn stdTetSet3 (φ_v ∘ zhStdTetEmbed M_dst.n t)) ∧
          Set.MapsTo φ_v (M_dst.closedStar v) H_plus ∧
          Set.MapsTo ψ_v H_plus (M_dst.closedStar v) ∧
          (∀ w ∈ M_dst.closedStar v, ψ_v (φ_v w) = w) ∧
          (∀ x ∈ H_plus, φ_v (ψ_v x) = x) ∧
          φ_v (Pi.single v 1) = 0 ∧
          φ_v '' (M_dst.closedStar v ∩ M_dst.bdryCarrier) =
            {x : R3 | x ∈ closedCube3 1 ∧ x 2 = 0} ∧
          φ_v '' {w ∈ M_dst.closedStar v | w v = 0} =
            {x : R3 | x ∈ closedCube3 1 \ openCube3 1 ∧ 0 ≤ x 2}) :=
by
  intro M_src M_dst φ u hMan hInj hFwd hBwd hBdryIff hStarBdryEq
  dsimp only
  let v : Fin M_dst.n := φ u
  let π_src : (Fin M_dst.n → ℝ) →ₗ[ℝ] (Fin M_src.n → ℝ) :=
    LinearMap.pi (fun i : Fin M_src.n => (LinearMap.proj (φ i) : (Fin M_dst.n → ℝ) →ₗ[ℝ] ℝ))
  have hCont_pull : Continuous π_src := π_src.continuous_of_finiteDimensional
  have hCont_push : Continuous (wtPushBaryLin φ) :=
    (wtPushBaryLin φ).continuous_of_finiteDimensional
  have hPushApply : ∀ (z : Fin M_src.n → ℝ) (i : Fin M_src.n),
      wtPushBaryLin φ z (φ i) = z i := by
    intro z i
    change (∑ k ∈ Finset.univ.filter (fun k => φ k = φ i), z k) = z i
    have hFilt : Finset.univ.filter (fun k => φ k = φ i) = {i} := by
      ext k
      simp [hInj.eq_iff]
    rw [hFilt, Finset.sum_singleton]
  have hLeftGlobal : ∀ z : Fin M_src.n → ℝ, π_src (wtPushBaryLin φ z) = z := by
    intro z
    funext i
    exact hPushApply z i
  have hPushOut : ∀ (z : Fin M_src.n → ℝ) (j : Fin M_dst.n),
      j ∉ Set.range φ → wtPushBaryLin φ z j = 0 := by
    intro z j hj
    change (∑ k ∈ Finset.univ.filter (fun k => φ k = j), z k) = 0
    refine Finset.sum_eq_zero fun k hk => ?_
    exact False.elim (hj ⟨k, (Finset.mem_filter.mp hk).2⟩)
  have hSinglePull : ∀ a : Fin M_src.n,
      π_src (Pi.single (φ a) (1 : ℝ)) = Pi.single a (1 : ℝ) := by
    intro a
    funext i
    change (Pi.single (φ a) (1 : ℝ) : Fin M_dst.n → ℝ) (φ i) =
      (Pi.single a (1 : ℝ) : Fin M_src.n → ℝ) i
    simp only [Pi.single_apply, hInj.eq_iff]
  have hMapTetFinset : ∀ t : Fin M_src.n × Fin M_src.n × Fin M_src.n × Fin M_src.n,
      zhTetFinset (oisgMapTet4 φ t) = (zhTetFinset t).image φ := by
    intro t
    ext k
    simp [oisgMapTet4, zhTetFinset]
  have hTetEmbed : ∀ t : Fin M_src.n × Fin M_src.n × Fin M_src.n × Fin M_src.n,
      π_src ∘ zhStdTetEmbed M_dst.n (oisgMapTet4 φ t) = zhStdTetEmbed M_src.n t := by
    intro t
    funext x
    dsimp only [Function.comp_apply, zhStdTetEmbed, zhTetBaryComb, oisgMapTet4]
    simp only [map_add, map_smul, hSinglePull]
  have hPushSimp : ∀ (s : Finset (Fin M_src.n)) {z : Fin M_src.n → ℝ},
      z ∈ zhSimplexCarrier M_src.n s →
      wtPushBaryLin φ z ∈ zhSimplexCarrier M_dst.n (s.image φ) := by
    intro s z hz
    refine ⟨?_, ?_, ?_⟩
    · intro j
      change 0 ≤ ∑ k ∈ Finset.univ.filter (fun k => φ k = j), z k
      exact Finset.sum_nonneg fun k _ => hz.1 k
    · have hSum : ∑ i : Fin M_src.n, z i = ∑ j : Fin M_dst.n, wtPushBaryLin φ z j :=
        Fintype.sum_of_injective φ hInj z (wtPushBaryLin φ z)
          (hPushOut z) (fun i => (hPushApply z i).symm)
      exact hSum.symm.trans hz.2.1
    · intro j hj
      change (∑ k ∈ Finset.univ.filter (fun k => φ k = j), z k) = 0
      refine Finset.sum_eq_zero fun k hk => hz.2.2 k fun hks => ?_
      exact hj ((Finset.mem_filter.mp hk).2 ▸ Finset.mem_image_of_mem φ hks)
  have hPullSimp : ∀ (s : Finset (Fin M_src.n)) {w : Fin M_dst.n → ℝ},
      w ∈ zhSimplexCarrier M_dst.n (s.image φ) →
      π_src w ∈ zhSimplexCarrier M_src.n s ∧ wtPushBaryLin φ (π_src w) = w := by
    intro s w hw
    have hw_out : ∀ j ∉ Set.range φ, w j = 0 := by
      intro j hj
      refine hw.2.2 j fun hjs => ?_
      rcases Finset.mem_image.mp hjs with ⟨i, _, rfl⟩
      exact hj ⟨i, rfl⟩
    refine ⟨⟨fun i => hw.1 (φ i), ?_, ?_⟩, ?_⟩
    · have hSum : ∑ i : Fin M_src.n, π_src w i = ∑ j : Fin M_dst.n, w j :=
        Fintype.sum_of_injective φ hInj (π_src w) w hw_out (fun _ => rfl)
      exact hSum.trans hw.2.1
    · intro i his
      refine hw.2.2 (φ i) fun hmem => ?_
      rcases Finset.mem_image.mp hmem with ⟨i', hi's, hEq⟩
      exact his (hInj hEq ▸ hi's)
    · funext j
      by_cases hj : j ∈ Set.range φ
      · rcases hj with ⟨i₀, rfl⟩
        exact hPushApply (π_src w) i₀
      · rw [hPushOut (π_src w) j hj, hw_out j hj]
  have hMaps_push : Set.MapsTo (wtPushBaryLin φ) (M_src.closedStar u) (M_dst.closedStar v) := by
    rintro z ⟨t, ht, hut, hz⟩
    refine ⟨oisgMapTet4 φ t, hFwd t ht hut, ?_, ?_⟩
    · rw [hMapTetFinset t]
      exact Finset.mem_image_of_mem φ hut
    · rw [hMapTetFinset t]
      exact hPushSimp (zhTetFinset t) hz
  have hStarPull : ∀ w ∈ M_dst.closedStar v,
      π_src w ∈ M_src.closedStar u ∧ wtPushBaryLin φ (π_src w) = w := by
    rintro w ⟨τ, hτ, hvτ, hw⟩
    obtain ⟨t, ht, hut, rfl⟩ := hBwd τ hτ hvτ
    rw [hMapTetFinset t] at hw
    obtain ⟨hw_mem, hw_inv⟩ := hPullSimp (zhTetFinset t) hw
    exact ⟨⟨t, ht, hut, hw_mem⟩, hw_inv⟩
  have hMaps_pull : Set.MapsTo π_src (M_dst.closedStar v) (M_src.closedStar u) :=
    fun w hw => (hStarPull w hw).1
  have hLinkImg :
      π_src '' {w ∈ M_dst.closedStar v | w v = 0} =
        {z ∈ M_src.closedStar u | z u = 0} := by
    ext z
    constructor
    · rintro ⟨w, ⟨hw_st, hw0⟩, rfl⟩
      exact ⟨hMaps_pull hw_st, hw0⟩
    · rintro ⟨hz_st, hz0⟩
      exact ⟨wtPushBaryLin φ z, ⟨hMaps_push hz_st, (hPushApply z u).trans hz0⟩, hLeftGlobal z⟩
  have hTransferChart : ∀ (X : Set R3)
      (φ_u : (Fin M_src.n → ℝ) → R3) (ψ_u : R3 → (Fin M_src.n → ℝ)),
      ContinuousOn φ_u (M_src.closedStar u) →
      IsZHChartPAOn X ψ_u →
      (∀ t ∈ M_src.tets, u ∈ zhTetFinset t →
        IsPiecewiseAffineMapOn stdTetSet3 (φ_u ∘ zhStdTetEmbed M_src.n t)) →
      Set.MapsTo φ_u (M_src.closedStar u) X →
      Set.MapsTo ψ_u X (M_src.closedStar u) →
      (∀ z ∈ M_src.closedStar u, ψ_u (φ_u z) = z) →
      (∀ x ∈ X, φ_u (ψ_u x) = x) →
      φ_u (Pi.single u 1) = 0 →
      let φ_v : (Fin M_dst.n → ℝ) → R3 := φ_u ∘ π_src
      let ψ_v : R3 → (Fin M_dst.n → ℝ) := wtPushBaryLin φ ∘ ψ_u
      ContinuousOn φ_v (M_dst.closedStar v) ∧
      IsZHChartPAOn X ψ_v ∧
      (∀ τ ∈ M_dst.tets, v ∈ zhTetFinset τ →
        IsPiecewiseAffineMapOn stdTetSet3 (φ_v ∘ zhStdTetEmbed M_dst.n τ)) ∧
      Set.MapsTo φ_v (M_dst.closedStar v) X ∧
      Set.MapsTo ψ_v X (M_dst.closedStar v) ∧
      (∀ w ∈ M_dst.closedStar v, ψ_v (φ_v w) = w) ∧
      (∀ x ∈ X, φ_v (ψ_v x) = x) ∧
      φ_v (Pi.single v 1) = 0 ∧
      φ_v '' {w ∈ M_dst.closedStar v | w v = 0} =
        φ_u '' {z ∈ M_src.closedStar u | z u = 0} := by
    intro X φ_u ψ_u hCont_u hPA_u hTetPA_u hMaps_φu hMaps_ψu hLeft_u hRight_u hZero_u
    dsimp only
    refine ⟨hCont_u.comp hCont_pull.continuousOn hMaps_pull, ?_, ?_,
      hMaps_φu.comp hMaps_pull, hMaps_push.comp hMaps_ψu, ?_, ?_, ?_, ?_⟩
    · obtain ⟨hCont_ψu, cells, hPart, hAff⟩ := hPA_u
      refine ⟨hCont_push.comp_continuousOn hCont_ψu, cells, hPart, fun H hH => ?_⟩
      obtain ⟨A_H, hEq_H⟩ := hAff H hH
      refine ⟨(wtPushBaryLin φ).toAffineMap.comp A_H, fun x hx => ?_⟩
      change wtPushBaryLin φ (ψ_u x) = wtPushBaryLin φ (A_H x)
      rw [hEq_H hx]
    · intro τ hτ hvτ
      obtain ⟨t, ht, hut, rfl⟩ := hBwd τ hτ hvτ
      rw [Function.comp_assoc, hTetEmbed t]
      exact hTetPA_u t ht hut
    · intro w hw
      dsimp only [Function.comp_apply]
      rw [hLeft_u (π_src w) (hMaps_pull hw), (hStarPull w hw).2]
    · intro x hx
      dsimp only [Function.comp_apply]
      rw [hLeftGlobal (ψ_u x), hRight_u x hx]
    · dsimp only [Function.comp_apply]
      rw [hSinglePull u, hZero_u]
    · rw [Set.image_comp, hLinkImg]
  have hStar_u := hMan.2.2.2.2.2.2 u
  constructor
  · intro hNoBdry_dst
    have hNoBdry_src : ∀ f₀ : Finset (Fin M_src.n), M_src.isBdryFace f₀ → u ∉ f₀ := by
      intro f₀ hf₀ huf₀
      obtain ⟨f, hf, hvf⟩ := hBdryIff.mpr ⟨f₀, hf₀, huf₀⟩
      exact hNoBdry_dst f hf hvf
    obtain ⟨φ_u, ψ_u, hCont_u, hPA_u, hTetPA_u, hMaps_φu, hMaps_ψu,
      hLeft_u, hRight_u, hZero_u, hLink_u⟩ := hStar_u.1 hNoBdry_src
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      hTransferChart (closedCube3 1) φ_u ψ_u
        hCont_u hPA_u hTetPA_u hMaps_φu hMaps_ψu hLeft_u hRight_u hZero_u
    exact ⟨φ_u ∘ π_src, wtPushBaryLin φ ∘ ψ_u,
      h1, h2, h3, h4, h5, h6, h7, h8, h9.trans hLink_u⟩
  · intro hExBdry_dst
    have hExBdry_src : ∃ f₀ : Finset (Fin M_src.n), M_src.isBdryFace f₀ ∧ u ∈ f₀ :=
      hBdryIff.mp hExBdry_dst
    obtain ⟨φ_u, ψ_u, hCont_u, hPA_u, hTetPA_u, hMaps_φu, hMaps_ψu,
      hLeft_u, hRight_u, hZero_u, hFloor_u, hLink_u⟩ := hStar_u.2 hExBdry_src
    let H_plus : Set R3 := {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2}
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      hTransferChart H_plus φ_u ψ_u
        hCont_u hPA_u hTetPA_u hMaps_φu hMaps_ψu hLeft_u hRight_u hZero_u
    refine ⟨φ_u ∘ π_src, wtPushBaryLin φ ∘ ψ_u,
      h1, h2, h3, h4, h5, h6, h7, h8, ?_, h9.trans hLink_u⟩
    rw [show M_dst.closedStar v ∩ M_dst.bdryCarrier =
        wtPushBaryLin φ '' (M_src.closedStar u ∩ M_src.bdryCarrier) from
      hStarBdryEq hExBdry_src, ← Set.image_comp]
    have hCompEq : (φ_u ∘ π_src) ∘ wtPushBaryLin φ = φ_u := by
      funext z
      exact congrArg φ_u (hLeftGlobal z)
    rw [hCompEq]
    exact hFloor_u


theorem oisg_mid_shell_r2_vertex_star_charts : ∀ (W₁₁ M_out M_col : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι_out : (Fin M_out.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (ι_col : (Fin M_col.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (S_mid_out : Set (Fin M_out.n → ℝ))
      (S_mid_col : Set (Fin M_col.n → ℝ))
      (v_r2 v_rout : Fin 4 → Fin M_out.n)
      (w_r2 w_r1 : Fin 4 → Fin M_col.n)
      (r₂ r_out : ℝ)
      (j : Fin 4),
      (zhTetFinset t₀).card = 4 →
      wtHasOuterShell12 W₁₁ M_out t₀ ι_out S_mid_out r₂ r_out v_r2 v_rout →
      wtHasInnerShell12 W₁₁ M_col t₀ ι_col S_mid_col (5 / 16) r₂ w_r2 w_r1 →
      (∃ (Θ_tet Θ_tet_inv : R3 → R3),
        let K_tet := polyCellSet (tetCell pssModelTet3)
        IsPLHomeoOn K_tet (closedCube3 1) Θ_tet Θ_tet_inv ∧
        Θ_tet 0 = 0 ∧
        Θ_tet '' (K_tet \ interior K_tet) = closedCube3 1 \ openCube3 1) →
      ((∀ (k m : ℕ) (es : Fin m → PSSPAExpr k),
          Continuous (fun (z : Fin k → ℝ) (i : Fin m) => pssEvalPAExpr (es i) z) ∧
          ∀ (X : Set R3) (G : R3 → (Fin k → ℝ)),
            IsZHChartPAOn X G →
            IsZHChartPAOn X (fun x i => pssEvalPAExpr (es i) (G x))) ∧
        (∀ (T : Tet3) (X : Set R3) (Θ_inv : R3 → R3),
          IsPiecewiseAffineMapOn X Θ_inv →
          IsZHChartPAOn X (pssTetBaryVec T ∘ Θ_inv)) ∧
        (∀ (T : Tet3), 0 < tetDet T →
          (∀ y : R3, y ∈ polyCellSet (tetCell T) ↔
            (∀ q : Fin 4, 0 ≤ pssTetBaryVec T y q) ∧ ∑ q : Fin 4, pssTetBaryVec T y q = 1) ∧
          (∀ y : R3, y ∈ interior (polyCellSet (tetCell T)) ↔
            ∀ q : Fin 4, 0 < pssTetBaryVec T y q) ∧
          (∀ b : Fin 4 → ℝ, ∑ q : Fin 4, b q = 1 → pssTetBaryVec T (pssTetEval T b) = b) ∧
          (∀ y : R3, pssTetEval T (pssTetBaryVec T y) = y)) ∧
        (∀ (m : ℕ) (pos : Fin m → R3) (τ : Fin m × Fin m × Fin m × Fin m)
           (Y : Set R3) (F : R3 → R3),
          0 < tetDet (pos τ.1, pos τ.2.1, pos τ.2.2.1, pos τ.2.2.2) →
          Convex ℝ Y →
          pos τ.1 ∈ Y → pos τ.2.1 ∈ Y → pos τ.2.2.1 ∈ Y → pos τ.2.2.2 ∈ Y →
          IsPiecewiseAffineMapOn Y F →
          IsPiecewiseAffineMapOn stdTetSet3
            (F ∘ (Fintype.linearCombination ℝ pos) ∘ zhStdTetEmbed m τ))) →
      (let M₀ := pssCombMan W₁₁ t₀
       let v : Fin M₀.n := pssVertMid W₁₁.n j
       let K_tet := polyCellSet (tetCell pssModelTet3)
       ∃ (pos_Mj : Fin M₀.n → R3)
         (es_Mj : Fin M₀.n → PSSPAExpr 4),
         let L_Mj : (Fin M₀.n → ℝ) →ₗ[ℝ] R3 := Fintype.linearCombination ℝ pos_Mj
         let Ψ_Mj : (Fin 4 → ℝ) → (Fin M₀.n → ℝ) := fun b i => pssEvalPAExpr (es_Mj i) b
         pos_Mj v = 0 ∧
         (∀ τ ∈ M₀.tets, v ∈ zhTetFinset τ →
           0 < tetDet (pos_Mj τ.1, pos_Mj τ.2.1, pos_Mj τ.2.2.1, pos_Mj τ.2.2.2) ∧
           pos_Mj τ.1 ∈ K_tet ∧
           pos_Mj τ.2.1 ∈ K_tet ∧
           pos_Mj τ.2.2.1 ∈ K_tet ∧
           pos_Mj τ.2.2.2 ∈ K_tet) ∧
         (∀ w ∈ M₀.closedStar v,
           ∃ b : Fin 4 → ℝ,
             (∀ q : Fin 4, 0 ≤ b q) ∧
             ∑ q : Fin 4, b q = 1 ∧
             L_Mj w = pssTetEval pssModelTet3 b ∧
             Ψ_Mj b = w ∧
             (w v = 0 ↔ ∃ q : Fin 4, b q = 0)) ∧
         (∀ b : Fin 4 → ℝ,
           (∀ q : Fin 4, 0 ≤ b q) →
           ∑ q : Fin 4, b q = 1 →
           Ψ_Mj b ∈ M₀.closedStar v ∧
           L_Mj (Ψ_Mj b) = pssTetEval pssModelTet3 b ∧
           ((Ψ_Mj b) v = 0 ↔ ∃ q : Fin 4, b q = 0))) →
      let M₃ := oisgMan3 M_out M_col v_r2 w_r2
      let φ_out := oisgPhiOut M_out.n M_col.n w_r2
      let v := φ_out (v_r2 j)
      ∃ (φ_v : (Fin M₃.n → ℝ) → R3) (ψ_v : R3 → (Fin M₃.n → ℝ)),
        ContinuousOn φ_v (M₃.closedStar v) ∧
        IsZHChartPAOn (closedCube3 1) ψ_v ∧
        (∀ t ∈ M₃.tets, v ∈ zhTetFinset t →
          IsPiecewiseAffineMapOn stdTetSet3 (φ_v ∘ zhStdTetEmbed M₃.n t)) ∧
        Set.MapsTo φ_v (M₃.closedStar v) (closedCube3 1) ∧
        Set.MapsTo ψ_v (closedCube3 1) (M₃.closedStar v) ∧
        (∀ w ∈ M₃.closedStar v, ψ_v (φ_v w) = w) ∧
        (∀ x ∈ closedCube3 1, φ_v (ψ_v x) = x) ∧
        φ_v (Pi.single v 1) = 0 ∧
        φ_v '' {w ∈ M₃.closedStar v | w v = 0} = closedCube3 1 \ openCube3 1 :=
by
  classical
  intro W₁₁ M_out M_col t₀ ι_out ι_col S_mid_out S_mid_col v_r2 v_rout w_r2 w_r1 r₂ r_out j
    hCard4 hSh_out hSh_col
    ⟨Θ_tet, Θ_tet_inv, hPL_tet, hΘtet0, hΘtetBdry⟩
    ⟨hPALattice, hTetBaryPA, hTetBaryFacts, hTetPullback⟩
    ⟨pos_Mj, es_Mj, hPosV0, hTetDetMj, hFwdMj, hInvMj⟩
  intro M₃ φ_out v₃

  
  let M₀ : ZHCombMan3 := pssCombMan W₁₁ t₀
  let v₀ : Fin M₀.n := pssVertMid W₁₁.n j
  let K_tet : Set R3 := polyCellSet (tetCell pssModelTet3)
  let L_Mj : (Fin M₀.n → ℝ) →ₗ[ℝ] R3 := Fintype.linearCombination ℝ pos_Mj
  let Ψ_Mj : (Fin 4 → ℝ) → (Fin M₀.n → ℝ) := fun b i => pssEvalPAExpr (es_Mj i) b

  have hConvPoly : ∀ H : PolyCell3, Convex ℝ (polyCellSet H) := by
    intro H x hx y hy a b ha hb hab p hp
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc a * inner ℝ p.1 x + b * inner ℝ p.1 y
        ≤ a * p.2 + b * p.2 :=
          add_le_add (mul_le_mul_of_nonneg_left (hx p hp) ha)
            (mul_le_mul_of_nonneg_left (hy p hp) hb)
      _ = (a + b) * p.2 := by ring
      _ = p.2 := by rw [hab, one_mul]

  have hDetModelTet : 0 < tetDet pssModelTet3 := by
    simp [tetDet, det3Vec, pssModelTet3, BraidClosure.mkR3]
    norm_num

  obtain ⟨hMemKtet, hIntKtet, hBaryEvalK, hEvalBaryK⟩ :=
    hTetBaryFacts pssModelTet3 hDetModelTet

  let φ₀ : (Fin M₀.n → ℝ) → R3 := fun z => Θ_tet (L_Mj z)
  let ψ₀ : R3 → (Fin M₀.n → ℝ) := fun x i =>
    pssEvalPAExpr (es_Mj i) ((pssTetBaryVec pssModelTet3 ∘ Θ_tet_inv) x)

  have hMaps_LMj : Set.MapsTo L_Mj (M₀.closedStar v₀) K_tet := by
    intro z hz
    obtain ⟨b, hb_nn, hb_sum, hLz_eq, _, _⟩ := hFwdMj z hz
    rw [hLz_eq, hMemKtet, hBaryEvalK b hb_sum]
    exact ⟨hb_nn, hb_sum⟩

  have hCont_φ₀ : ContinuousOn φ₀ (M₀.closedStar v₀) :=
    hPL_tet.1.1.comp L_Mj.continuous_of_finiteDimensional.continuousOn hMaps_LMj

  have hPA_ψ₀ : IsZHChartPAOn (closedCube3 1) ψ₀ :=
    (hPALattice 4 M₀.n es_Mj).2 (closedCube3 1)
      (pssTetBaryVec pssModelTet3 ∘ Θ_tet_inv)
      (hTetBaryPA pssModelTet3 (closedCube3 1) Θ_tet_inv hPL_tet.2.1)

  have hTetPA_φ₀ : ∀ τ ∈ M₀.tets, v₀ ∈ zhTetFinset τ →
      IsPiecewiseAffineMapOn stdTetSet3 (φ₀ ∘ zhStdTetEmbed M₀.n τ) := by
    intro τ hτ hvτ
    obtain ⟨hDet_τ, hp1, hp2, hp3, hp4⟩ := hTetDetMj τ hτ hvτ
    exact hTetPullback M₀.n pos_Mj τ K_tet Θ_tet
      hDet_τ (hConvPoly (tetCell pssModelTet3)) hp1 hp2 hp3 hp4 hPL_tet.1

  have hMaps_φ₀ : Set.MapsTo φ₀ (M₀.closedStar v₀) (closedCube3 1) :=
    hPL_tet.2.2.1.comp hMaps_LMj

  have hMaps_ψ₀ : Set.MapsTo ψ₀ (closedCube3 1) (M₀.closedStar v₀) := by
    intro x hx
    have hy_K : Θ_tet_inv x ∈ K_tet := hPL_tet.2.2.2.1 hx
    obtain ⟨hb_nn, hb_sum⟩ := (hMemKtet (Θ_tet_inv x)).mp hy_K
    exact (hInvMj (pssTetBaryVec pssModelTet3 (Θ_tet_inv x)) hb_nn hb_sum).1

  have hLeft_φ₀ : ∀ z ∈ M₀.closedStar v₀, ψ₀ (φ₀ z) = z := by
    intro z hz
    obtain ⟨b, _, hb_sum, hLz_eq, hΨb, _⟩ := hFwdMj z hz
    change Ψ_Mj (pssTetBaryVec pssModelTet3 (Θ_tet_inv (Θ_tet (L_Mj z)))) = z
    rw [hPL_tet.2.2.2.2.1 (L_Mj z) (hMaps_LMj hz), hLz_eq, hBaryEvalK b hb_sum]
    exact hΨb

  have hRight_φ₀ : ∀ x ∈ closedCube3 1, φ₀ (ψ₀ x) = x := by
    intro x hx
    have hy_K : Θ_tet_inv x ∈ K_tet := hPL_tet.2.2.2.1 hx
    obtain ⟨hb_nn, hb_sum⟩ := (hMemKtet (Θ_tet_inv x)).mp hy_K
    change Θ_tet (L_Mj (Ψ_Mj (pssTetBaryVec pssModelTet3 (Θ_tet_inv x)))) = x
    rw [(hInvMj _ hb_nn hb_sum).2.1, hEvalBaryK (Θ_tet_inv x), hPL_tet.2.2.2.2.2 x hx]

  have hBase_φ₀ : φ₀ (Pi.single v₀ 1) = 0 := by
    change Θ_tet (L_Mj (Pi.single v₀ 1)) = 0
    rw [Fintype.linearCombination_apply_single, one_smul, hPosV0, hΘtet0]

  have hLink_φ₀ : φ₀ '' {z ∈ M₀.closedStar v₀ | z v₀ = 0} = closedCube3 1 \ openCube3 1 := by
    have hImgL : L_Mj '' {z ∈ M₀.closedStar v₀ | z v₀ = 0} = K_tet \ interior K_tet := by
      ext y
      constructor
      · rintro ⟨z, ⟨hz_st, hz_z⟩, rfl⟩
        obtain ⟨b, _, hb_sum, hLz_eq, _, hz_iff⟩ := hFwdMj z hz_st
        obtain ⟨q, hbq0⟩ := hz_iff.mp hz_z
        refine ⟨hMaps_LMj hz_st, ?_⟩
        rw [hIntKtet, hLz_eq, hBaryEvalK b hb_sum]
        intro hAllPos
        linarith [hAllPos q]
      · rintro ⟨hy_K, hy_nint⟩
        let b := pssTetBaryVec pssModelTet3 y
        obtain ⟨hb_nn, hb_sum⟩ := (hMemKtet y).mp hy_K
        have hex0 : ∃ q : Fin 4, b q = 0 := by
          rw [hIntKtet, not_forall] at hy_nint
          obtain ⟨q, hq_not_pos⟩ := hy_nint
          exact ⟨q, le_antisymm (not_lt.mp hq_not_pos) (hb_nn q)⟩
        obtain ⟨hΨ_st, hLΨ_eq, hΨ_iff⟩ := hInvMj b hb_nn hb_sum
        exact ⟨Ψ_Mj b, ⟨hΨ_st, hΨ_iff.mpr hex0⟩, hLΨ_eq.trans (hEvalBaryK y)⟩
    have hCompImg : φ₀ '' {z ∈ M₀.closedStar v₀ | z v₀ = 0} =
        Θ_tet '' (L_Mj '' {z ∈ M₀.closedStar v₀ | z v₀ = 0}) :=
      (Set.image_image Θ_tet L_Mj _).symm
    rw [hCompImg, hImgL, hΘtetBdry]

  
  let V₀ : Fin 4 → Fin W₁₁.n := ![t₀.1, t₀.2.1, t₀.2.2.1, t₀.2.2.2]
  have hCard3 : ∀ a b c : Fin W₁₁.n, ({a, b, c} : Finset (Fin W₁₁.n)).card ≤ 3 :=
    fun a b c => Finset.card_le_three
  have hne10 : t₀.2.1 ≠ t₀.1 := by
    intro h
    have hsub : zhTetFinset t₀ ⊆ {t₀.1, t₀.2.2.1, t₀.2.2.2} := by
      intro u hu; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
      rcases hu with rfl | rfl | rfl | rfl <;> simp [h]
    have := le_trans (Finset.card_le_card hsub) (hCard3 _ _ _); omega
  have hne12 : t₀.2.1 ≠ t₀.2.2.1 := by
    intro h
    have hsub : zhTetFinset t₀ ⊆ {t₀.1, t₀.2.2.1, t₀.2.2.2} := by
      intro u hu; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
      rcases hu with rfl | rfl | rfl | rfl <;> simp [h]
    have := le_trans (Finset.card_le_card hsub) (hCard3 _ _ _); omega
  have hne13 : t₀.2.1 ≠ t₀.2.2.2 := by
    intro h
    have hsub : zhTetFinset t₀ ⊆ {t₀.1, t₀.2.2.1, t₀.2.2.2} := by
      intro u hu; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
      rcases hu with rfl | rfl | rfl | rfl <;> simp [h]
    have := le_trans (Finset.card_le_card hsub) (hCard3 _ _ _); omega
  have hne20 : t₀.2.2.1 ≠ t₀.1 := by
    intro h
    have hsub : zhTetFinset t₀ ⊆ {t₀.1, t₀.2.1, t₀.2.2.2} := by
      intro u hu; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
      rcases hu with rfl | rfl | rfl | rfl <;> simp [h]
    have := le_trans (Finset.card_le_card hsub) (hCard3 _ _ _); omega
  have hne23 : t₀.2.2.1 ≠ t₀.2.2.2 := by
    intro h
    have hsub : zhTetFinset t₀ ⊆ {t₀.1, t₀.2.1, t₀.2.2.2} := by
      intro u hu; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
      rcases hu with rfl | rfl | rfl | rfl <;> simp [h]
    have := le_trans (Finset.card_le_card hsub) (hCard3 _ _ _); omega
  have hne30 : t₀.2.2.2 ≠ t₀.1 := by
    intro h
    have hsub : zhTetFinset t₀ ⊆ {t₀.1, t₀.2.1, t₀.2.2.1} := by
      intro u hu; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
      rcases hu with rfl | rfl | rfl | rfl <;> simp [h]
    have := le_trans (Finset.card_le_card hsub) (hCard3 _ _ _); omega

  have hInj_V₀ : Function.Injective V₀ := by
    intro i₁ i₂ hEq
    fin_cases i₁ <;> fin_cases i₂ <;> dsimp [V₀] at hEq
    · rfl
    · exact False.elim (hne10 hEq.symm)
    · exact False.elim (hne20 hEq.symm)
    · exact False.elim (hne30 hEq.symm)
    · exact False.elim (hne10 hEq)
    · rfl
    · exact False.elim (hne12 hEq)
    · exact False.elim (hne13 hEq)
    · exact False.elim (hne20 hEq)
    · exact False.elim (hne12 hEq.symm)
    · rfl
    · exact False.elim (hne23 hEq)
    · exact False.elim (hne30 hEq)
    · exact False.elim (hne13 hEq.symm)
    · exact False.elim (hne23 hEq.symm)
    · rfl

  let e₀ : Fin 12 → Fin M₀.n := fun k =>
    if h4 : k.val < 4 then
      pssVertOld W₁₁.n (V₀ ⟨k.val, h4⟩)
    else if h8 : k.val < 8 then
      pssVertMid W₁₁.n ⟨k.val - 4, by omega⟩
    else
      pssVertIn W₁₁.n ⟨k.val - 8, by omega⟩

  have hInj_e₀ : Function.Injective e₀ := by
    intro k₁ k₂ hEq
    have hval : (e₀ k₁).val = (e₀ k₂).val := congrArg Fin.val hEq
    have hk₁_lt : k₁.val < 12 := k₁.isLt
    have hk₂_lt : k₂.val < 12 := k₂.isLt
    by_cases h14 : k₁.val < 4 <;> by_cases h24 : k₂.val < 4
    · simp only [e₀, h14, h24, ↓reduceDIte] at hEq
      have hV : (⟨k₁.val, h14⟩ : Fin 4) = ⟨k₂.val, h24⟩ :=
        hInj_V₀ (Fin.castAdd_injective _ _ hEq)
      exact Fin.ext (congrArg (fun x : Fin 4 => x.val) hV)
    · exfalso
      have hv1 : (e₀ k₁).val < W₁₁.n := by
        simp only [e₀, h14, ↓reduceDIte, pssVertOld, Fin.val_castAdd]
        exact (V₀ ⟨k₁.val, h14⟩).isLt
      have hv2 : W₁₁.n ≤ (e₀ k₂).val := by
        by_cases h28 : k₂.val < 8 <;>
          simp only [e₀, h24, h28, ↓reduceDIte, pssVertMid, pssVertIn] <;> omega
      omega
    · exfalso
      have hv2 : (e₀ k₂).val < W₁₁.n := by
        simp only [e₀, h24, ↓reduceDIte, pssVertOld, Fin.val_castAdd]
        exact (V₀ ⟨k₂.val, h24⟩).isLt
      have hv1 : W₁₁.n ≤ (e₀ k₁).val := by
        by_cases h18 : k₁.val < 8 <;>
          simp only [e₀, h14, h18, ↓reduceDIte, pssVertMid, pssVertIn] <;> omega
      omega
    · by_cases h18 : k₁.val < 8 <;> by_cases h28 : k₂.val < 8 <;>
        simp only [e₀, h14, h24, h18, h28, ↓reduceDIte, pssVertMid, pssVertIn] at hval <;>
        exact Fin.ext (by omega)

  let φ_col : Fin M_col.n → Fin M₃.n := oisgPhiCol M_out.n M_col.n v_r2 w_r2

  have hInj_φout : Function.Injective φ_out := Fin.castAdd_injective _ _
  have hVal_φout : ∀ u : Fin M_out.n, (φ_out u).val = u.val :=
    fun u => Fin.val_castAdd _ u

  have hφ_seam : ∀ i : Fin 4, φ_col (w_r2 i) = φ_out (v_r2 i) := by
    intro i
    fin_cases i <;> simp [φ_col, φ_out, oisgPhiCol, oisgFindR2, hSh_col.1.eq_iff] <;> rfl

  have hφ_col_nonseam : ∀ w : Fin M_col.n, (∀ i : Fin 4, w ≠ w_r2 i) →
      ∃ hIdx : (oisgRemCol w_r2).idxOf w < (oisgRemCol w_r2).length,
        φ_col w = Fin.natAdd M_out.n ⟨(oisgRemCol w_r2).idxOf w, hIdx⟩ := by
    intro w hw
    have hw_mem : w ∈ oisgRemCol w_r2 :=
      List.mem_filter.mpr ⟨List.mem_finRange w, decide_eq_true hw⟩
    have hIdx : (oisgRemCol w_r2).idxOf w < (oisgRemCol w_r2).length :=
      List.idxOf_lt_length_of_mem hw_mem
    refine ⟨hIdx, ?_⟩
    have hNone : oisgFindR2 w_r2 w = none := by
      simp [oisgFindR2, hw 0, hw 1, hw 2, hw 3]
    dsimp only [φ_col, oisgPhiCol]
    rw [hNone]
    dsimp only
    exact dif_pos hIdx

  have hInj_φcol : Function.Injective φ_col := by
    intro w₁ w₂ hEq
    by_cases h1 : ∃ i₁ : Fin 4, w₁ = w_r2 i₁ <;> by_cases h2 : ∃ i₂ : Fin 4, w₂ = w_r2 i₂
    · obtain ⟨i₁, rfl⟩ := h1
      obtain ⟨i₂, rfl⟩ := h2
      rw [hφ_seam i₁, hφ_seam i₂] at hEq
      exact congrArg w_r2 (hSh_out.1 (hInj_φout hEq))
    · exfalso
      obtain ⟨i₁, rfl⟩ := h1
      push_neg at h2
      obtain ⟨hIdx₂, hEq₂⟩ := hφ_col_nonseam w₂ h2
      have hv := congrArg Fin.val hEq
      rw [hφ_seam i₁, hVal_φout, hEq₂, Fin.val_natAdd] at hv
      have hlt := (v_r2 i₁).isLt
      omega
    · exfalso
      obtain ⟨i₂, rfl⟩ := h2
      push_neg at h1
      obtain ⟨hIdx₁, hEq₁⟩ := hφ_col_nonseam w₁ h1
      have hv := congrArg Fin.val hEq
      rw [hφ_seam i₂, hVal_φout, hEq₁, Fin.val_natAdd] at hv
      have hlt := (v_r2 i₂).isLt
      omega
    · push_neg at h1 h2
      obtain ⟨hIdx₁, hEq₁⟩ := hφ_col_nonseam w₁ h1
      obtain ⟨hIdx₂, hEq₂⟩ := hφ_col_nonseam w₂ h2
      have hv := congrArg Fin.val hEq
      rw [hEq₁, hEq₂, Fin.val_natAdd, Fin.val_natAdd] at hv
      dsimp only at hv
      have hIdxEq : (oisgRemCol w_r2).idxOf w₁ = (oisgRemCol w_r2).idxOf w₂ := by omega
      calc w₁ = (oisgRemCol w_r2)[(oisgRemCol w_r2).idxOf w₁]'hIdx₁ :=
            (List.getElem_idxOf hIdx₁).symm
        _ = (oisgRemCol w_r2)[(oisgRemCol w_r2).idxOf w₂]'hIdx₂ := by simp only [hIdxEq]
        _ = w₂ := List.getElem_idxOf hIdx₂

  let e₃ : Fin 12 → Fin M₃.n := fun k =>
    if h4 : k.val < 4 then
      φ_out (v_rout ⟨k.val, h4⟩)
    else if h8 : k.val < 8 then
      φ_out (v_r2 ⟨k.val - 4, by omega⟩)
    else
      φ_col (w_r1 ⟨k.val - 8, by omega⟩)

  have hVal_e₃_lt8 : ∀ k : Fin 12, k.val < 8 → (e₃ k).val < M_out.n := by
    intro k hk8
    by_cases hk4 : k.val < 4
    · simp only [e₃, hk4, ↓reduceDIte, hVal_φout]
      exact (v_rout ⟨k.val, hk4⟩).isLt
    · simp only [e₃, hk4, hk8, ↓reduceDIte, hVal_φout]
      exact (v_r2 ⟨k.val - 4, by omega⟩).isLt

  have hVal_e₃_ge8 : ∀ k : Fin 12, ¬ k.val < 8 → M_out.n ≤ (e₃ k).val := by
    intro k hk8
    have hk4 : ¬ k.val < 4 := by omega
    let c : Fin 4 := ⟨k.val - 8, by omega⟩
    have hc_nonseam : ∀ i : Fin 4, w_r1 c ≠ w_r2 i :=
      fun i h => hSh_col.2.2.1 i c h.symm
    obtain ⟨hIdx, hEqCol⟩ := hφ_col_nonseam (w_r1 c) hc_nonseam
    simp only [e₃, hk4, hk8, ↓reduceDIte]
    change M_out.n ≤ (φ_col (w_r1 c)).val
    rw [hEqCol, Fin.val_natAdd]
    omega

  have hInj_e₃ : Function.Injective e₃ := by
    intro k₁ k₂ hEq
    have hk₁_lt : k₁.val < 12 := k₁.isLt
    have hk₂_lt : k₂.val < 12 := k₂.isLt
    by_cases h18 : k₁.val < 8 <;> by_cases h28 : k₂.val < 8
    · by_cases h14 : k₁.val < 4 <;> by_cases h24 : k₂.val < 4
      · simp only [e₃, h14, h24, ↓reduceDIte] at hEq
        have hc : (⟨k₁.val, h14⟩ : Fin 4) = ⟨k₂.val, h24⟩ :=
          hSh_out.2.1 (hInj_φout hEq)
        exact Fin.ext (congrArg (fun x : Fin 4 => x.val) hc)
      · simp only [e₃, h14, h24, h28, ↓reduceDIte] at hEq
        exact False.elim (hSh_out.2.2.1 _ _ (hInj_φout hEq).symm)
      · simp only [e₃, h14, h18, h24, ↓reduceDIte] at hEq
        exact False.elim (hSh_out.2.2.1 _ _ (hInj_φout hEq))
      · simp only [e₃, h14, h18, h24, h28, ↓reduceDIte] at hEq
        have hc := hSh_out.1 (hInj_φout hEq)
        have hcv : k₁.val - 4 = k₂.val - 4 := congrArg Fin.val hc
        exact Fin.ext (by omega)
    · exfalso
      have hv1 := hVal_e₃_lt8 k₁ h18
      have hv2 := hVal_e₃_ge8 k₂ h28
      rw [hEq] at hv1
      omega
    · exfalso
      have hv2 := hVal_e₃_lt8 k₂ h28
      have hv1 := hVal_e₃_ge8 k₁ h18
      rw [hEq] at hv1
      omega
    · have h14 : ¬ k₁.val < 4 := by omega
      have h24 : ¬ k₂.val < 4 := by omega
      simp only [e₃, h14, h18, h24, h28, ↓reduceDIte] at hEq
      have hc := hSh_col.2.1 (hInj_φcol hEq)
      have hcv : k₁.val - 8 = k₂.val - 8 := congrArg Fin.val hc
      exact Fin.ext (by omega)

  let old12 : Fin 4 → Fin 12 := fun i => ⟨i.val, by omega⟩
  let mid12 : Fin 4 → Fin 12 := fun i => ⟨4 + i.val, by omega⟩
  let in12 : Fin 4 → Fin 12 := fun i => ⟨8 + i.val, by omega⟩
  let k₀ : Fin 12 := mid12 j

  have he₀_old : ∀ i : Fin 4,
      e₀ (old12 i) =
        (![pssVertOld W₁₁.n t₀.1, pssVertOld W₁₁.n t₀.2.1,
           pssVertOld W₁₁.n t₀.2.2.1, pssVertOld W₁₁.n t₀.2.2.2] : Fin 4 → Fin M₀.n) i := by
    intro i; fin_cases i <;> rfl
  have he₀_mid : ∀ i : Fin 4, e₀ (mid12 i) = pssVertMid W₁₁.n i := by
    intro i; fin_cases i <;> rfl
  have he₀_in : ∀ i : Fin 4, e₀ (in12 i) = pssVertIn W₁₁.n i := by
    intro i; fin_cases i <;> rfl

  have he₃_old : ∀ i : Fin 4, e₃ (old12 i) = φ_out (v_rout i) := by
    intro i; fin_cases i <;> rfl
  have he₃_mid_out : ∀ i : Fin 4, e₃ (mid12 i) = φ_out (v_r2 i) := by
    intro i; fin_cases i <;> rfl
  have he₃_mid_col : ∀ i : Fin 4, e₃ (mid12 i) = φ_col (w_r2 i) :=
    fun i => (he₃_mid_out i).trans (hφ_seam i).symm
  have he₃_in : ∀ i : Fin 4, e₃ (in12 i) = φ_col (w_r1 i) := by
    intro i; fin_cases i <;> rfl

  have hk₀_e₀ : e₀ k₀ = v₀ := he₀_mid j
  have hk₀_e₃ : e₃ k₀ = v₃ := he₃_mid_out j

  let outerPat12 : (Fin 4 × Fin 4 × Fin 4 × Fin 4 × Bool × Bool × Bool × Bool) →
      (Fin 12 × Fin 12 × Fin 12 × Fin 12) := fun pat =>
    (if pat.2.2.2.2.1 then mid12 pat.1 else old12 pat.1,
     if pat.2.2.2.2.2.1 then mid12 pat.2.1 else old12 pat.2.1,
     if pat.2.2.2.2.2.2.1 then mid12 pat.2.2.1 else old12 pat.2.2.1,
     if pat.2.2.2.2.2.2.2 then mid12 pat.2.2.2.1 else old12 pat.2.2.2.1)
  let innerPat12 : (Fin 4 × Fin 4 × Fin 4 × Fin 4 × Bool × Bool × Bool × Bool) →
      (Fin 12 × Fin 12 × Fin 12 × Fin 12) := fun pat =>
    (if pat.2.2.2.2.1 then in12 pat.1 else mid12 pat.1,
     if pat.2.2.2.2.2.1 then in12 pat.2.1 else mid12 pat.2.1,
     if pat.2.2.2.2.2.2.1 then in12 pat.2.2.1 else mid12 pat.2.2.1,
     if pat.2.2.2.2.2.2.2 then in12 pat.2.2.2.1 else mid12 pat.2.2.2.1)
  let shell24Idx : List (Fin 12 × Fin 12 × Fin 12 × Fin 12) :=
    pssLayer12 old12 mid12 ++ pssLayer12 mid12 in12

  have hOuterPatEq : wtShell12Pattern.map outerPat12 = pssLayer12 old12 mid12 := rfl
  have hInnerPatEq : wtShell12Pattern.map innerPat12 = pssLayer12 mid12 in12 := rfl

  have hShellMap_e₀ : shell24Idx.map (oisgMapTet4 e₀) = pssShell24 W₁₁.n t₀ := by
    have hMapLayer : ∀ (O I : Fin 4 → Fin 12),
        (pssLayer12 O I).map (oisgMapTet4 e₀) = pssLayer12 (e₀ ∘ O) (e₀ ∘ I) :=
      fun _ _ => rfl
    dsimp only [shell24Idx, pssShell24]
    rw [List.map_append, hMapLayer, hMapLayer,
      show e₀ ∘ old12 = ![pssVertOld W₁₁.n t₀.1, pssVertOld W₁₁.n t₀.2.1,
        pssVertOld W₁₁.n t₀.2.2.1, pssVertOld W₁₁.n t₀.2.2.2] from funext he₀_old,
      show e₀ ∘ mid12 = pssVertMid W₁₁.n from funext he₀_mid,
      show e₀ ∘ in12 = pssVertIn W₁₁.n from funext he₀_in]
    rfl

  have hShellMem_M₀ : ∀ q ∈ shell24Idx, oisgMapTet4 e₀ q ∈ M₀.tets := by
    intro q hq
    apply List.mem_append_right
    rw [← hShellMap_e₀]
    exact List.mem_map_of_mem hq

  have hOuterMap_e₃ : ∀ pat : Fin 4 × Fin 4 × Fin 4 × Fin 4 × Bool × Bool × Bool × Bool,
      oisgMapTet4 e₃ (outerPat12 pat) =
        oisgMapTet4 φ_out
          (if pat.2.2.2.2.1 then v_r2 pat.1 else v_rout pat.1,
           if pat.2.2.2.2.2.1 then v_r2 pat.2.1 else v_rout pat.2.1,
           if pat.2.2.2.2.2.2.1 then v_r2 pat.2.2.1 else v_rout pat.2.2.1,
           if pat.2.2.2.2.2.2.2 then v_r2 pat.2.2.2.1 else v_rout pat.2.2.2.1) := by
    intro pat
    have hSlot : ∀ (b : Bool) (i : Fin 4),
        e₃ (if b then mid12 i else old12 i) = φ_out (if b then v_r2 i else v_rout i) := by
      intro b i; cases b <;> [exact he₃_old i; exact he₃_mid_out i]
    exact Prod.ext (hSlot _ _) (Prod.ext (hSlot _ _) (Prod.ext (hSlot _ _) (hSlot _ _)))

  have hInnerMap_e₃ : ∀ pat : Fin 4 × Fin 4 × Fin 4 × Fin 4 × Bool × Bool × Bool × Bool,
      oisgMapTet4 e₃ (innerPat12 pat) =
        oisgMapTet4 φ_col
          (if pat.2.2.2.2.1 then w_r1 pat.1 else w_r2 pat.1,
           if pat.2.2.2.2.2.1 then w_r1 pat.2.1 else w_r2 pat.2.1,
           if pat.2.2.2.2.2.2.1 then w_r1 pat.2.2.1 else w_r2 pat.2.2.1,
           if pat.2.2.2.2.2.2.2 then w_r1 pat.2.2.2.1 else w_r2 pat.2.2.2.1) := by
    intro pat
    have hSlot : ∀ (b : Bool) (i : Fin 4),
        e₃ (if b then in12 i else mid12 i) = φ_col (if b then w_r1 i else w_r2 i) := by
      intro b i; cases b <;> [exact he₃_mid_col i; exact he₃_in i]
    exact Prod.ext (hSlot _ _) (Prod.ext (hSlot _ _) (Prod.ext (hSlot _ _) (hSlot _ _)))

  have hShellMem_M₃ : ∀ q ∈ shell24Idx, oisgMapTet4 e₃ q ∈ M₃.tets := by
    intro q hq
    dsimp only [shell24Idx] at hq
    rw [← hOuterPatEq, ← hInnerPatEq] at hq
    rcases List.mem_append.mp hq with hOut | hIn
    · obtain ⟨pat, hpat, rfl⟩ := List.mem_map.mp hOut
      rw [hOuterMap_e₃ pat]
      exact List.mem_append_left _ (List.mem_map_of_mem (hSh_out.2.2.2.2.2.2.1 pat hpat))
    · obtain ⟨pat, hpat, rfl⟩ := List.mem_map.mp hIn
      rw [hInnerMap_e₃ pat]
      exact List.mem_append_right _ (List.mem_map_of_mem (hSh_col.2.2.2.2.2.2.1 pat hpat))

  have hMapTetFinset : ∀ {m₁ m₂ : ℕ} (f : Fin m₁ → Fin m₂)
      (t : Fin m₁ × Fin m₁ × Fin m₁ × Fin m₁),
      zhTetFinset (oisgMapTet4 f t) = (zhTetFinset t).image f := by
    intro m₁ m₂ f t
    ext x
    simp [oisgMapTet4, zhTetFinset]

  have hMemMapTetIff : ∀ {m₁ m₂ : ℕ} {f : Fin m₁ → Fin m₂},
      Function.Injective f → ∀ (t : Fin m₁ × Fin m₁ × Fin m₁ × Fin m₁) (a : Fin m₁),
        f a ∈ zhTetFinset (oisgMapTet4 f t) ↔ a ∈ zhTetFinset t := by
    intro m₁ m₂ f hf t a
    rw [hMapTetFinset, Finset.mem_image]
    exact ⟨fun ⟨a', ha', hEq⟩ => hf hEq ▸ ha', fun ha => ⟨a, ha, rfl⟩⟩

  have hStar_M₃_to_M₀ : ∀ τ₃ ∈ M₃.tets, v₃ ∈ zhTetFinset τ₃ →
      ∃ q : Fin 12 × Fin 12 × Fin 12 × Fin 12,
        k₀ ∈ zhTetFinset q ∧ τ₃ = oisgMapTet4 e₃ q ∧ oisgMapTet4 e₀ q ∈ M₀.tets := by
    intro τ₃ hτ₃ hv₃
    rcases List.mem_append.mp hτ₃ with hInOut | hInCol
    · obtain ⟨t_out, ht_out, rfl⟩ := List.mem_map.mp hInOut
      have hv_in_tout : v_r2 j ∈ zhTetFinset t_out :=
        (hMemMapTetIff hInj_φout t_out (v_r2 j)).mp hv₃
      obtain ⟨pat, hpat, rfl⟩ := hSh_out.2.2.2.2.2.2.2 t_out ht_out ⟨j, hv_in_tout⟩
      let q := outerPat12 pat
      have hq_mem : q ∈ shell24Idx := by
        dsimp only [shell24Idx]; rw [← hOuterPatEq]
        exact List.mem_append_left _ (List.mem_map_of_mem hpat)
      have hτ_eq : oisgMapTet4 φ_out _ = oisgMapTet4 e₃ q := (hOuterMap_e₃ pat).symm
      have hk₀_in : k₀ ∈ zhTetFinset q := by
        apply (hMemMapTetIff hInj_e₃ q k₀).mp
        rw [hk₀_e₃, ← hτ_eq]
        exact hv₃
      exact ⟨q, hk₀_in, hτ_eq, hShellMem_M₀ q hq_mem⟩
    · obtain ⟨t_col, ht_col, rfl⟩ := List.mem_map.mp hInCol
      have hv₃_col : φ_col (w_r2 j) ∈ zhTetFinset (oisgMapTet4 φ_col t_col) := by
        rwa [hφ_seam j]
      have hw_in_tcol : w_r2 j ∈ zhTetFinset t_col :=
        (hMemMapTetIff hInj_φcol t_col (w_r2 j)).mp hv₃_col
      obtain ⟨pat, hpat, rfl⟩ := hSh_col.2.2.2.2.2.2.2 t_col ht_col ⟨j, hw_in_tcol⟩
      let q := innerPat12 pat
      have hq_mem : q ∈ shell24Idx := by
        dsimp only [shell24Idx]; rw [← hInnerPatEq]
        exact List.mem_append_right _ (List.mem_map_of_mem hpat)
      have hτ_eq : oisgMapTet4 φ_col _ = oisgMapTet4 e₃ q := (hInnerMap_e₃ pat).symm
      have hk₀_in : k₀ ∈ zhTetFinset q := by
        apply (hMemMapTetIff hInj_e₃ q k₀).mp
        rw [hk₀_e₃, ← hτ_eq]
        exact hv₃
      exact ⟨q, hk₀_in, hτ_eq, hShellMem_M₀ q hq_mem⟩

  have hStar_M₀_to_M₃ : ∀ τ₀ ∈ M₀.tets, v₀ ∈ zhTetFinset τ₀ →
      ∃ q : Fin 12 × Fin 12 × Fin 12 × Fin 12,
        k₀ ∈ zhTetFinset q ∧ τ₀ = oisgMapTet4 e₀ q ∧ oisgMapTet4 e₃ q ∈ M₃.tets := by
    intro τ₀ hτ₀ hv₀
    rcases List.mem_append.mp hτ₀ with hOld | hShell
    · exfalso
      obtain ⟨t_old, _, rfl⟩ := List.mem_map.mp hOld
      have hv₀' : (pssVertMid W₁₁.n j : Fin (W₁₁.n + 8)) ∈
          zhTetFinset (pssVertOld W₁₁.n t_old.1, pssVertOld W₁₁.n t_old.2.1,
            pssVertOld W₁₁.n t_old.2.2.1, pssVertOld W₁₁.n t_old.2.2.2) := hv₀
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv₀'
      have hNotOld : ∀ u : Fin W₁₁.n, pssVertMid W₁₁.n j ≠ pssVertOld W₁₁.n u := by
        intro u hEq
        have hv := congrArg Fin.val hEq
        dsimp [pssVertMid, pssVertOld] at hv
        have hu := u.isLt
        omega
      rcases hv₀' with h0 | h1 | h2 | h3
      · exact hNotOld _ h0
      · exact hNotOld _ h1
      · exact hNotOld _ h2
      · exact hNotOld _ h3
    · rw [← hShellMap_e₀] at hShell
      obtain ⟨q, hq_mem, hτ_eq⟩ := List.mem_map.mp hShell
      have hk₀_in : k₀ ∈ zhTetFinset q := by
        apply (hMemMapTetIff hInj_e₀ q k₀).mp
        rw [hk₀_e₀, hτ_eq]
        exact hv₀
      exact ⟨q, hk₀_in, hτ_eq.symm, hShellMem_M₃ q hq_mem⟩

  
  let starLinMap : ∀ {n₁ n₂ : ℕ} (f₁ : Fin 12 → Fin n₁) (f₂ : Fin 12 → Fin n₂),
      (Fin n₁ → ℝ) →ₗ[ℝ] (Fin n₂ → ℝ) := fun {n₁ n₂} f₁ f₂ =>
    { toFun := fun w => ∑ s : Fin 12, w (f₁ s) • Pi.single (f₂ s) (1 : ℝ)
      map_add' := fun x y => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }

  have hStarApply : ∀ {n₁ n₂ : ℕ} {f₁ : Fin 12 → Fin n₁} {f₂ : Fin 12 → Fin n₂},
      Function.Injective f₂ →
      ∀ (w : Fin n₁ → ℝ) (r : Fin 12), starLinMap f₁ f₂ w (f₂ r) = w (f₁ r) := by
    intro n₁ n₂ f₁ f₂ hf₂ w r
    change (∑ s : Fin 12, w (f₁ s) • Pi.single (f₂ s) (1 : ℝ)) (f₂ r) = w (f₁ r)
    rw [Finset.sum_apply, Fintype.sum_eq_single r]
    · simp
    · intro s hsr
      have hne : f₂ r ≠ f₂ s := fun h => hsr (hf₂ h.symm)
      simp [Pi.single_eq_of_ne hne]

  have hStarOut : ∀ {n₁ n₂ : ℕ} (f₁ : Fin 12 → Fin n₁) (f₂ : Fin 12 → Fin n₂)
      (w : Fin n₁ → ℝ) (u : Fin n₂),
      (∀ s : Fin 12, u ≠ f₂ s) → starLinMap f₁ f₂ w u = 0 := by
    intro n₁ n₂ f₁ f₂ w u hu
    change (∑ s : Fin 12, w (f₁ s) • Pi.single (f₂ s) (1 : ℝ)) u = 0
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun s _ => ?_
    simp [Pi.single_eq_of_ne (hu s)]

  have hStarSingle : ∀ {n₁ n₂ : ℕ} {f₁ : Fin 12 → Fin n₁} (f₂ : Fin 12 → Fin n₂),
      Function.Injective f₁ →
      ∀ r : Fin 12, starLinMap f₁ f₂ (Pi.single (f₁ r) 1) = Pi.single (f₂ r) 1 := by
    intro n₁ n₂ f₁ f₂ hf₁ r
    change (∑ s : Fin 12,
        ((Pi.single (f₁ r) (1 : ℝ) : Fin n₁ → ℝ) (f₁ s)) •
          (Pi.single (f₂ s) (1 : ℝ) : Fin n₂ → ℝ)) =
      (Pi.single (f₂ r) (1 : ℝ) : Fin n₂ → ℝ)
    rw [Fintype.sum_eq_single r]
    · simp
    · intro s hsr
      have hne : f₁ s ≠ f₁ r := fun h => hsr (hf₁ h)
      simp [Pi.single_eq_of_ne hne]

  have hStarSimplex : ∀ {n₁ n₂ : ℕ} {f₁ : Fin 12 → Fin n₁} {f₂ : Fin 12 → Fin n₂},
      Function.Injective f₁ → Function.Injective f₂ →
      ∀ (S : Finset (Fin 12)) (w : Fin n₁ → ℝ),
        w ∈ zhSimplexCarrier n₁ (S.image f₁) →
        starLinMap f₁ f₂ w ∈ zhSimplexCarrier n₂ (S.image f₂) ∧
        starLinMap f₂ f₁ (starLinMap f₁ f₂ w) = w := by
    intro n₁ n₂ f₁ f₂ hf₁ hf₂ S w ⟨hw_nn, hw_sum, hw_supp⟩
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro u
      change 0 ≤ (∑ s : Fin 12, w (f₁ s) • (Pi.single (f₂ s) (1 : ℝ) : Fin n₂ → ℝ)) u
      rw [Finset.sum_apply]
      refine Finset.sum_nonneg fun s _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg (hw_nn (f₁ s)) (by by_cases h : u = f₂ s <;> simp [h])
    · change (∑ u : Fin n₂,
          (∑ s : Fin 12, w (f₁ s) • (Pi.single (f₂ s) (1 : ℝ) : Fin n₂ → ℝ)) u) = 1
      simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      have h1 : ∀ s : Fin 12,
          (∑ u : Fin n₂, w (f₁ s) * (Pi.single (f₂ s) (1 : ℝ) : Fin n₂ → ℝ) u) = w (f₁ s) := by
        intro s
        rw [← Finset.mul_sum, Fintype.sum_pi_single' (f₂ s) (1 : ℝ), mul_one]
      simp_rw [h1]
      have hSumEq : ∑ s : Fin 12, w (f₁ s) = ∑ y : Fin n₁, w y := by
        refine Fintype.sum_of_injective f₁ hf₁ (fun s => w (f₁ s)) w (fun y hy => ?_) (fun _ => rfl)
        refine hw_supp y (fun hy_mem => ?_)
        rcases Finset.mem_image.mp hy_mem with ⟨s, _, rfl⟩
        exact hy ⟨s, rfl⟩
      exact hSumEq.trans hw_sum
    · intro u hu_not
      change (∑ s : Fin 12, w (f₁ s) • Pi.single (f₂ s) (1 : ℝ)) u = 0
      rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun s _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      by_cases hus : u = f₂ s
      · subst hus
        have hs_not : s ∉ S := fun hs => hu_not (Finset.mem_image_of_mem f₂ hs)
        have hf₁_not : f₁ s ∉ S.image f₁ := by
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨s', hs', hEq⟩
          exact hs_not (hf₁ hEq ▸ hs')
        rw [hw_supp (f₁ s) hf₁_not, zero_mul]
      · simp [Pi.single_eq_of_ne hus]
    · funext y
      by_cases hy : ∃ r : Fin 12, y = f₁ r
      · obtain ⟨r, rfl⟩ := hy
        rw [hStarApply hf₁ _ r, hStarApply hf₂ _ r]
      · push_neg at hy
        rw [hStarOut f₂ f₁ _ y hy]
        symm
        refine hw_supp y (fun hy_mem => ?_)
        rcases Finset.mem_image.mp hy_mem with ⟨s, _, hEq⟩
        exact hy s hEq.symm

  have hStarTetEmbed : ∀ {n₁ n₂ : ℕ} {f₁ : Fin 12 → Fin n₁} (f₂ : Fin 12 → Fin n₂),
      Function.Injective f₁ →
      ∀ (q : Fin 12 × Fin 12 × Fin 12 × Fin 12) (x : R3),
        starLinMap f₁ f₂ (zhStdTetEmbed n₁ (oisgMapTet4 f₁ q) x) =
          zhStdTetEmbed n₂ (oisgMapTet4 f₂ q) x := by
    intro n₁ n₂ f₁ f₂ hf₁ q x
    simp only [zhStdTetEmbed, zhTetBaryComb, oisgMapTet4, map_add, map_smul,
      hStarSingle f₂ hf₁]

  let toM0 : (Fin M₃.n → ℝ) →ₗ[ℝ] (Fin M₀.n → ℝ) := starLinMap e₃ e₀
  let fromM0 : (Fin M₀.n → ℝ) →ₗ[ℝ] (Fin M₃.n → ℝ) := starLinMap e₀ e₃

  have hStarTrans₃to₀ : ∀ w ∈ M₃.closedStar v₃,
      toM0 w ∈ M₀.closedStar v₀ ∧ fromM0 (toM0 w) = w := by
    rintro w ⟨τ₃, hτ₃, hv₃_in, hw_simp⟩
    obtain ⟨q, hk₀_in, rfl, hτ₀_mem⟩ := hStar_M₃_to_M₀ τ₃ hτ₃ hv₃_in
    rw [hMapTetFinset e₃ q] at hw_simp
    obtain ⟨hto_simp, hround⟩ := hStarSimplex hInj_e₃ hInj_e₀ (zhTetFinset q) w hw_simp
    have hv₀_in : v₀ ∈ zhTetFinset (oisgMapTet4 e₀ q) := by
      rw [← hk₀_e₀]
      exact (hMemMapTetIff hInj_e₀ q k₀).mpr hk₀_in
    rw [← hMapTetFinset e₀ q] at hto_simp
    exact ⟨⟨oisgMapTet4 e₀ q, hτ₀_mem, hv₀_in, hto_simp⟩, hround⟩

  have hStarTrans₀to₃ : ∀ z ∈ M₀.closedStar v₀,
      fromM0 z ∈ M₃.closedStar v₃ ∧ toM0 (fromM0 z) = z := by
    rintro z ⟨τ₀, hτ₀, hv₀_in, hz_simp⟩
    obtain ⟨q, hk₀_in, rfl, hτ₃_mem⟩ := hStar_M₀_to_M₃ τ₀ hτ₀ hv₀_in
    rw [hMapTetFinset e₀ q] at hz_simp
    obtain ⟨hfr_simp, hround⟩ := hStarSimplex hInj_e₀ hInj_e₃ (zhTetFinset q) z hz_simp
    have hv₃_in : v₃ ∈ zhTetFinset (oisgMapTet4 e₃ q) := by
      rw [← hk₀_e₃]
      exact (hMemMapTetIff hInj_e₃ q k₀).mpr hk₀_in
    rw [← hMapTetFinset e₃ q] at hfr_simp
    exact ⟨⟨oisgMapTet4 e₃ q, hτ₃_mem, hv₃_in, hfr_simp⟩, hround⟩

  have hMaps_toM0 : Set.MapsTo toM0 (M₃.closedStar v₃) (M₀.closedStar v₀) :=
    fun w hw => (hStarTrans₃to₀ w hw).1
  have hMaps_fromM0 : Set.MapsTo fromM0 (M₀.closedStar v₀) (M₃.closedStar v₃) :=
    fun z hz => (hStarTrans₀to₃ z hz).1

  let φ_v : (Fin M₃.n → ℝ) → R3 := fun w => φ₀ (toM0 w)
  let ψ_v : R3 → (Fin M₃.n → ℝ) := fun x => fromM0 (ψ₀ x)

  refine ⟨φ_v, ψ_v, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hCont_φ₀.comp toM0.continuous_of_finiteDimensional.continuousOn hMaps_toM0
  · obtain ⟨hCont_ψ₀, cells₀, hPart₀, hAff₀⟩ := hPA_ψ₀
    refine ⟨fromM0.continuous_of_finiteDimensional.comp_continuousOn hCont_ψ₀,
      cells₀, hPart₀, fun H hH => ?_⟩
    obtain ⟨A_H, hEq_H⟩ := hAff₀ H hH
    refine ⟨fromM0.toAffineMap.comp A_H, fun x hx => ?_⟩
    change fromM0 (ψ₀ x) = fromM0 (A_H x)
    rw [hEq_H hx]
  · intro t ht hv₃_t
    obtain ⟨q, hk₀_in, rfl, hτ₀_mem⟩ := hStar_M₃_to_M₀ t ht hv₃_t
    have hv₀_in : v₀ ∈ zhTetFinset (oisgMapTet4 e₀ q) := by
      rw [← hk₀_e₀]
      exact (hMemMapTetIff hInj_e₀ q k₀).mpr hk₀_in
    have hFnEq : φ_v ∘ zhStdTetEmbed M₃.n (oisgMapTet4 e₃ q) =
        φ₀ ∘ zhStdTetEmbed M₀.n (oisgMapTet4 e₀ q) := by
      funext x
      exact congrArg φ₀ (hStarTetEmbed e₀ hInj_e₃ q x)
    rw [hFnEq]
    exact hTetPA_φ₀ (oisgMapTet4 e₀ q) hτ₀_mem hv₀_in
  · exact hMaps_φ₀.comp hMaps_toM0
  · exact hMaps_fromM0.comp hMaps_ψ₀
  · intro w hw
    change fromM0 (ψ₀ (φ₀ (toM0 w))) = w
    rw [hLeft_φ₀ (toM0 w) (hMaps_toM0 hw)]
    exact (hStarTrans₃to₀ w hw).2
  · intro x hx
    change φ₀ (toM0 (fromM0 (ψ₀ x))) = x
    rw [(hStarTrans₀to₃ (ψ₀ x) (hMaps_ψ₀ hx)).2]
    exact hRight_φ₀ x hx
  · change φ₀ (toM0 (Pi.single v₃ 1)) = 0
    have hSingle : toM0 (Pi.single v₃ 1) = Pi.single v₀ 1 := by
      rw [← hk₀_e₃, ← hk₀_e₀]
      exact hStarSingle e₀ hInj_e₃ k₀
    rw [hSingle, hBase_φ₀]
  · have hImgToM0 : toM0 '' {w ∈ M₃.closedStar v₃ | w v₃ = 0} =
        {z ∈ M₀.closedStar v₀ | z v₀ = 0} := by
      ext z
      constructor
      · rintro ⟨w, ⟨hw_st, hw_z⟩, rfl⟩
        refine ⟨hMaps_toM0 hw_st, ?_⟩
        rw [← hk₀_e₀, hStarApply hInj_e₀ w k₀, hk₀_e₃, hw_z]
      · rintro ⟨hz_st, hz_z⟩
        obtain ⟨hfr_st, hfr_inv⟩ := hStarTrans₀to₃ z hz_st
        refine ⟨fromM0 z, ⟨hfr_st, ?_⟩, hfr_inv⟩
        rw [← hk₀_e₃, hStarApply hInj_e₃ z k₀, hk₀_e₀, hz_z]
    have hCompImg : φ_v '' {w ∈ M₃.closedStar v₃ | w v₃ = 0} =
        φ₀ '' (toM0 '' {w ∈ M₃.closedStar v₃ | w v₃ = 0}) :=
      (Set.image_image φ₀ toM0 _).symm
    rw [hCompImg, hImgToM0, hLink_φ₀]

