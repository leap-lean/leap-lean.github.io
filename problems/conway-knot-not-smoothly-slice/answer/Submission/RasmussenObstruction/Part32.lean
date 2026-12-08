import ChallengeDeps
import Mathlib
import Submission.RasmussenObstruction.Part31

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem keep_mask_rel_regular_preconditions (R : ℕ) (X : ℕ → R3 × ℝ) (v₀ k : ℕ)
    (C : StarCollarData R X v₀ k)
    (hValidC : ValidStarCollarData R X v₀ k C)
    (orb_m : List (List (Fin k)))
    (d_sep δ_curl : ℝ)
    (hStarGP : StarInnerAndRayGeometry R X v₀ k C d_sep)
    (hGad : CurlGadgetStaticZones R X v₀ k C d_sep δ_curl)
    (hAnat : CollarKeepAnatomy R X v₀ k C orb_m δ_curl) :
    let hk_pos := Nat.pos_of_ne_zero (by cases C.hk <;> omega)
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
    let polys := assembleCollarFrame j0 preStrand (fun j => (C.lowRuns j).map S_pt) bgBase orb_m
    let keep := collarKeepMask C j0 orb_m
    (∀ i₁ : Fin polys.length, ∀ k₁ : Fin (polys[i₁.val]'i₁.isLt).length,
      keep i₁.val k₁.val = true →
      ∀ i₂ : Fin polys.length, ∀ k₂ : Fin (polys[i₂.val]'i₂.isLt).length,
        keep i₂.val k₂.val = true →
        projXY ((polys[i₁.val]'i₁.isLt)[k₁.val]'k₁.isLt) =
          projXY ((polys[i₂.val]'i₂.isLt)[k₂.val]'k₂.isLt) →
        i₁ = i₂ ∧ k₁.val = k₂.val) ∧
    (∀ i₁ : Fin polys.length, ∀ k₁ : Fin (polys[i₁.val]'i₁.isLt).length,
      keep i₁.val k₁.val = true →
      ∀ i₂ : Fin polys.length, ∀ k₂ : Fin (polys[i₂.val]'i₂.isLt).length,
        keep i₂.val k₂.val = true →
        keep i₂.val ((k₂.val + 1) % (polys[i₂.val]'i₂.isLt).length) = true →
        ∀ s₂ ∈ Set.Ico (k₂.val : ℝ) ((k₂.val : ℝ) + 1),
          projXY ((polys[i₁.val]'i₁.isLt)[k₁.val]'k₁.isLt) =
            projXY (plCurve (polys[i₂.val]'i₂.isLt) s₂) →
          i₁ = i₂ ∧ s₂ = (k₁.val : ℝ)) ∧
    (∀ i₁ i₂ : Fin polys.length,
      ∀ k₁ : Fin (polys[i₁.val]'i₁.isLt).length,
      ∀ k₂ : Fin (polys[i₂.val]'i₂.isLt).length,
      keep i₁.val k₁.val = true →
      keep i₁.val ((k₁.val + 1) % (polys[i₁.val]'i₁.isLt).length) = true →
      keep i₂.val k₂.val = true →
      keep i₂.val ((k₂.val + 1) % (polys[i₂.val]'i₂.isLt).length) = true →
      ∀ s₁ ∈ Set.Ioo (k₁.val : ℝ) ((k₁.val : ℝ) + 1),
      ∀ s₂ ∈ Set.Ioo (k₂.val : ℝ) ((k₂.val : ℝ) + 1),
        (i₁.val, s₁) ≠ (i₂.val, s₂) →
        projXY (plCurve (polys[i₁.val]'i₁.isLt) s₁) =
          projXY (plCurve (polys[i₂.val]'i₂.isLt) s₂) →
        let P₁ := polys[i₁.val]'i₁.isLt
        let P₂ := polys[i₂.val]'i₂.isLt
        let d₁ := projXY (P₁[(k₁.val + 1) % P₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₁.isLt))) -
                  projXY (P₁[k₁.val]'k₁.isLt)
        let d₂ := projXY (P₂[(k₂.val + 1) % P₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₂.isLt))) -
                  projXY (P₂[k₂.val]'k₂.isLt)
        d₁.1 * d₂.2 - d₁.2 * d₂.1 ≠ 0 ∧
        ∀ i₃ : Fin polys.length, ∀ k₃ : Fin (polys[i₃.val]'i₃.isLt).length,
          keep i₃.val k₃.val = true →
          keep i₃.val ((k₃.val + 1) % (polys[i₃.val]'i₃.isLt).length) = true →
          ∀ s₃ ∈ Set.Ico (k₃.val : ℝ) ((k₃.val : ℝ) + 1),
            projXY (plCurve (polys[i₃.val]'i₃.isLt) s₃) = projXY (plCurve P₁ s₁) →
            (i₃ = i₁ ∧ s₃ = s₁) ∨ (i₃ = i₂ ∧ s₃ = s₂)) :=
by
  intro hk_pos j0 VStar Q_star W_pt Z_pt S_pt extBase bgBase preStrand polys keep
  let pStar : ℝ × ℝ := projXY VStar
  let r_mid : ℝ := C.ρ_out * C.r_ext
  let inLeg : Fin k → List R3 := fun j =>
    legCurlGadget (W_pt ⟨2 * j.val, by omega⟩) (Z_pt ⟨2 * j.val, by omega⟩) δ_curl
  let outLeg : Fin k → List R3 := fun j =>
    legCurlGadget (Z_pt ⟨2 * j.val + 1, by omega⟩) (W_pt ⟨2 * j.val + 1, by omega⟩) δ_curl
  let gadOf : Fin (2 * k) → List R3 := fun s =>
    if s.val % 2 = 0 then inLeg ⟨s.val / 2, by omega⟩ else outLeg ⟨s.val / 2, by omega⟩
  let lowCh : Fin k → List R3 := fun j => (C.lowRuns j).map S_pt
  let chChainLow : Fin k → List R3 := fun j =>
    [Z_pt ⟨2 * j.val, by omega⟩] ++ lowCh j ++ [Z_pt ⟨2 * j.val + 1, by omega⟩]

  have hr_ext_pos : 0 < C.r_ext := hValidC.1
  have hρ_out_pos : 0 < C.ρ_out := hValidC.2.1
  have hr_mid_pos : 0 < r_mid := mul_pos hρ_out_pos hr_ext_pos

  have hProjAff : ∀ (A B : R3) (α : ℝ),
      projXY ((1 - α) • A + α • B) = (1 - α) • projXY A + α • projXY B := by
    intro A B α
    apply Prod.ext <;> simp [projXY, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

  have hMemSeg : ∀ (qa qb : ℝ × ℝ) (α : ℝ),
      α ∈ Set.Icc (0 : ℝ) 1 → (1 - α) • qa + α • qb ∈ segment ℝ qa qb := by
    intro qa qb α hα
    rw [segment_eq_image ℝ qa qb]
    exact ⟨α, hα, rfl⟩

  have hGadVertMemEdge : ∀ (s : Fin (2 * k)) (m : ℕ), m < 7 →
      projXY ((gadOf s).getD m 0) ∈
        segment ℝ (projXY ((gadOf s).getD (min m 5) 0))
                  (projXY ((gadOf s).getD (min m 5 + 1) 0)) := by
    intro s m hm
    by_cases hm5 : m ≤ 5
    · have hmin : min m 5 = m := Nat.min_eq_left hm5
      rw [hmin]
      exact left_mem_segment ℝ _ _
    · have hm6 : m = 6 := by omega
      have hmin : min m 5 = 5 := by omega
      rw [hmin, hm6]
      exact right_mem_segment ℝ _ _

  rcases hGad with ⟨hGadEnd, hGadBall, _hGadTube, hGadDisj, hGadGP, _hGadFunc⟩
  rcases hAnat with ⟨hPlCurve, vTag, eTag, hvInj, hvEval, heInj, heEval⟩
  have hvEval' : ∀ i : Fin polys.length, ∀ v : Fin (polys[i.val]'i.isLt).length,
      keep i.val v.val = true →
      match vTag i.val v.val with
      | Sum.inl (s, m) =>
          m < 7 ∧ (polys[i.val]'i.isLt)[v.val]'v.isLt = (gadOf s).getD m 0
      | Sum.inr (j, r) =>
          r < (C.lowRuns j).length ∧
            (polys[i.val]'i.isLt)[v.val]'v.isLt = (chChainLow j).getD (r + 1) 0 := hvEval
  have heEval' : ∀ i : Fin polys.length, ∀ v : Fin (polys[i.val]'i.isLt).length,
      keep i.val v.val = true →
      keep i.val ((v.val + 1) % (polys[i.val]'i.isLt).length) = true →
      match eTag i.val v.val with
      | Sum.inl (s, m) =>
          m < 6 ∧
            (polys[i.val]'i.isLt)[v.val]'v.isLt = (gadOf s).getD m 0 ∧
            (polys[i.val]'i.isLt)[(v.val + 1) % (polys[i.val]'i.isLt).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt v.isLt)) =
              (gadOf s).getD (m + 1) 0
      | Sum.inr (j, r) =>
          r < (C.lowRuns j).length + 1 ∧
            (polys[i.val]'i.isLt)[v.val]'v.isLt = (chChainLow j).getD r 0 ∧
            (polys[i.val]'i.isLt)[(v.val + 1) % (polys[i.val]'i.isLt).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt v.isLt)) =
              (chChainLow j).getD (r + 1) 0 := heEval
  obtain ⟨_hLowLen, hChBall, hChVertEdge, hChEdgeEdge, hRayVsCh⟩ :=
    hStarGP.2.2.2.2 lowCh id Function.bijective_id (Or.inl (fun _ => ⟨rfl, rfl⟩))

  have hChLen : ∀ j : Fin k, (chChainLow j).length = (C.lowRuns j).length + 2 := by
    intro j
    dsimp only [chChainLow, lowCh]
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map]
    omega

  have hChSegDist : ∀ (j : Fin k) (r : ℕ), r < (C.lowRuns j).length + 1 →
      ∀ x ∈ segment ℝ (projXY ((chChainLow j).getD r 0)) (projXY ((chChainLow j).getD (r + 1) 0)),
        dist x pStar ≤ (3 / 4) * r_mid := by
    intro j r hr x hx
    have hr_lt : r + 1 < (chChainLow j).length := by rw [hChLen]; omega
    exact Metric.mem_closedBall.mp ((hChBall j r hr_lt).2 x hx)

  have hChIntDist : ∀ (j : Fin k) (r : ℕ), r < (C.lowRuns j).length →
      dist (projXY ((chChainLow j).getD (r + 1) 0)) pStar ≤ (3 / 4) * r_mid := by
    intro j r hr
    exact hChSegDist j (r + 1) (by omega) _ (left_mem_segment ℝ _ _)

  let mZ : Fin (2 * k) → ℕ := fun s => if s.val % 2 = 0 then 6 else 0
  let eZ : Fin (2 * k) → ℕ := fun s => if s.val % 2 = 0 then 5 else 0
  let jOf : Fin (2 * k) → Fin k := fun s => ⟨s.val / 2, by omega⟩
  let mEnd : Fin (2 * k) → ℕ := fun s =>
    if s.val % 2 = 0 then 0 else (C.lowRuns (jOf s)).length + 1

  have hmZ_lt : ∀ s : Fin (2 * k), mZ s < 7 := by
    intro s; dsimp only [mZ]; split_ifs <;> omega

  have hGadZ : ∀ s : Fin (2 * k), (gadOf s).getD (mZ s) 0 = Z_pt s := by
    intro s
    have hEnd := (hGadEnd s).2
    dsimp only [mZ]
    split_ifs with hs
    · rw [if_pos hs] at hEnd; exact hEnd.2
    · rw [if_neg hs] at hEnd; exact hEnd.1

  have hmEnd_lt : ∀ s : Fin (2 * k), mEnd s < (chChainLow (jOf s)).length := by
    intro s; rw [hChLen]; dsimp only [mEnd]; split_ifs <;> omega

  have hChZ : ∀ s : Fin (2 * k), (chChainLow (jOf s)).getD (mEnd s) 0 = Z_pt s := by
    intro s
    dsimp only [mEnd, chChainLow]
    split_ifs with hs
    · change Z_pt ⟨2 * (jOf s).val, by omega⟩ = Z_pt s
      congr 1
      apply Fin.ext
      dsimp only [jOf]
      omega
    · let L_pref : List R3 := [Z_pt ⟨2 * (jOf s).val, by omega⟩] ++ lowCh (jOf s)
      have hlen_pref : L_pref.length = (C.lowRuns (jOf s)).length + 1 := by
        dsimp only [L_pref, lowCh]
        simp only [List.length_append, List.length_cons, List.length_nil, List.length_map]
        omega
      change (L_pref ++ [Z_pt ⟨2 * (jOf s).val + 1, by omega⟩]).getD
          ((C.lowRuns (jOf s)).length + 1) 0 = Z_pt s
      have hle_pref : L_pref.length ≤ (C.lowRuns (jOf s)).length + 1 := by omega
      rw [List.getD_append_right L_pref [Z_pt ⟨2 * (jOf s).val + 1, by omega⟩] 0
          ((C.lowRuns (jOf s)).length + 1) hle_pref, hlen_pref, Nat.sub_self]
      change Z_pt ⟨2 * (jOf s).val + 1, by omega⟩ = Z_pt s
      congr 1
      apply Fin.ext
      dsimp only [jOf]
      omega

  have hNoGadChVert : ∀ (s : Fin (2 * k)) (m : ℕ), m < 7 →
      ∀ (j : Fin k) (r : ℕ), r < (C.lowRuns j).length →
      projXY ((gadOf s).getD m 0) = projXY ((chChainLow j).getD (r + 1) 0) → False := by
    intro s m hm j r hr heq
    by_cases hmZ : m = mZ s
    · have h1 : projXY ((chChainLow (jOf s)).getD (mEnd s) 0) =
          (1 - (0 : ℝ)) • projXY ((chChainLow j).getD (r + 1) 0) +
            (0 : ℝ) • projXY ((chChainLow j).getD ((r + 1) + 1) 0) := by
        rw [hChZ s, ← hGadZ s, ← hmZ, heq]
        simp only [sub_zero, one_smul, zero_smul, add_zero]
      have hr2_lt : (r + 1) + 1 < (chChainLow j).length := by rw [hChLen]; omega
      obtain ⟨hj_eq, hcases⟩ :=
        hChVertEdge (jOf s) j (mEnd s) (hmEnd_lt s) (r + 1) hr2_lt 0 ⟨le_rfl, zero_le_one⟩ h1
      rcases hcases with ⟨hm_eq, _⟩ | ⟨_, h01⟩
      · subst j
        dsimp only [mEnd] at hm_eq
        split_ifs at hm_eq <;> omega
      · norm_num at h01
    · have h_out : r_mid < dist (projXY ((gadOf s).getD m 0)) pStar :=
        (hGadBall s).2.2 m hm hmZ
      have h_in : dist (projXY ((chChainLow j).getD (r + 1) 0)) pStar ≤ (3 / 4) * r_mid :=
        hChIntDist j r hr
      rw [heq] at h_out
      linarith

  have hK1 : ∀ i₁ : Fin polys.length, ∀ k₁ : Fin (polys[i₁.val]'i₁.isLt).length,
      keep i₁.val k₁.val = true →
      ∀ i₂ : Fin polys.length, ∀ k₂ : Fin (polys[i₂.val]'i₂.isLt).length,
        keep i₂.val k₂.val = true →
        projXY ((polys[i₁.val]'i₁.isLt)[k₁.val]'k₁.isLt) =
          projXY ((polys[i₂.val]'i₂.isLt)[k₂.val]'k₂.isLt) →
        i₁ = i₂ ∧ k₁.val = k₂.val := by
    intro i₁ k₁ hk₁ i₂ k₂ hk₂ hxy
    have hv₁ := hvEval' i₁ k₁ hk₁
    have hv₂ := hvEval' i₂ k₂ hk₂
    cases htag₁ : vTag i₁.val k₁.val with
    | inl sm₁ =>
      rcases sm₁ with ⟨s₁, m₁⟩
      rw [htag₁] at hv₁
      rcases hv₁ with ⟨hm₁, hp₁⟩
      cases htag₂ : vTag i₂.val k₂.val with
      | inl sm₂ =>
        rcases sm₂ with ⟨s₂, m₂⟩
        rw [htag₂] at hv₂
        rcases hv₂ with ⟨hm₂, hp₂⟩
        rw [hp₁, hp₂] at hxy
        have hs_eq : s₁ = s₂ := by
          by_contra hs_ne
          have hmem := hGadVertMemEdge s₂ m₂ hm₂
          rw [← hxy] at hmem
          exact (hGadDisj s₁ s₂ hs_ne).2 m₁ hm₁ (min m₂ 5) (by omega) hmem
        subst s₂
        have hm_eq : m₁ = m₂ := (hGadGP s₁).1 m₁ hm₁ m₂ hm₂ hxy
        subst m₂
        exact hvInj i₁ k₁ hk₁ i₂ k₂ hk₂ (htag₁.trans htag₂.symm)
      | inr jr₂ =>
        rcases jr₂ with ⟨j₂, r₂⟩
        rw [htag₂] at hv₂
        rcases hv₂ with ⟨hr₂, hp₂⟩
        rw [hp₁, hp₂] at hxy
        exact False.elim (hNoGadChVert s₁ m₁ hm₁ j₂ r₂ hr₂ hxy)
    | inr jr₁ =>
      rcases jr₁ with ⟨j₁, r₁⟩
      rw [htag₁] at hv₁
      rcases hv₁ with ⟨hr₁, hp₁⟩
      cases htag₂ : vTag i₂.val k₂.val with
      | inl sm₂ =>
        rcases sm₂ with ⟨s₂, m₂⟩
        rw [htag₂] at hv₂
        rcases hv₂ with ⟨hm₂, hp₂⟩
        rw [hp₁, hp₂] at hxy
        exact False.elim (hNoGadChVert s₂ m₂ hm₂ j₁ r₁ hr₁ hxy.symm)
      | inr jr₂ =>
        rcases jr₂ with ⟨j₂, r₂⟩
        rw [htag₂] at hv₂
        rcases hv₂ with ⟨hr₂, hp₂⟩
        rw [hp₁, hp₂] at hxy
        have h1 : projXY ((chChainLow j₁).getD (r₁ + 1) 0) =
            (1 - (0 : ℝ)) • projXY ((chChainLow j₂).getD (r₂ + 1) 0) +
              (0 : ℝ) • projXY ((chChainLow j₂).getD ((r₂ + 1) + 1) 0) := by
          rw [hxy]
          simp only [sub_zero, one_smul, zero_smul, add_zero]
        have hr₁_lt : r₁ + 1 < (chChainLow j₁).length := by rw [hChLen]; omega
        have hr₂_lt : (r₂ + 1) + 1 < (chChainLow j₂).length := by rw [hChLen]; omega
        obtain ⟨hj_eq, hcases⟩ :=
          hChVertEdge j₁ j₂ (r₁ + 1) hr₁_lt (r₂ + 1) hr₂_lt 0 ⟨le_rfl, zero_le_one⟩ h1
        subst j₂
        rcases hcases with ⟨hr_eq, _⟩ | ⟨_, h01⟩
        · have hr_eq' : r₁ = r₂ := by omega
          subst r₂
          exact hvInj i₁ k₁ hk₁ i₂ k₂ hk₂ (htag₁.trans htag₂.symm)
        · norm_num at h01

  have h_ez1 : ∀ s : Fin (2 * k),
      (if s.val % 2 = 0 then 5 else 0) + 1 = (if s.val % 2 = 0 then 6 else 1) := by
    intro s; split_ifs <;> rfl

  have hNoVertOpenEdge :
      ∀ i₁ : Fin polys.length, ∀ k₁ : Fin (polys[i₁.val]'i₁.isLt).length,
        keep i₁.val k₁.val = true →
        ∀ i₂ : Fin polys.length, ∀ k₂ : Fin (polys[i₂.val]'i₂.isLt).length,
          keep i₂.val k₂.val = true →
          keep i₂.val ((k₂.val + 1) % (polys[i₂.val]'i₂.isLt).length) = true →
          ∀ s₂ ∈ Set.Ioo (k₂.val : ℝ) ((k₂.val : ℝ) + 1),
            projXY ((polys[i₁.val]'i₁.isLt)[k₁.val]'k₁.isLt) =
              projXY (plCurve (polys[i₂.val]'i₂.isLt) s₂) →
            False := by
    intro i₁ k₁ hk₁ i₂ k₂ hk₂ hk₂_next s₂ hs₂ hxy
    let P₂ := polys[i₂.val]'i₂.isLt
    let A₂ := P₂[k₂.val]'k₂.isLt
    let B₂ := P₂[(k₂.val + 1) % P₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₂.isLt))
    let α := s₂ - (k₂.val : ℝ)
    have hα_oo : α ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by dsimp [α]; linarith [hs₂.1], by dsimp [α]; linarith [hs₂.2]⟩
    have hα_cc : α ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hα_oo
    have hcurve : projXY (plCurve P₂ s₂) = (1 - α) • projXY A₂ + α • projXY B₂ := by
      rw [hPlCurve P₂ k₂ s₂ (Set.Ioo_subset_Ico_self hs₂)]
      exact hProjAff A₂ B₂ α
    rw [hcurve] at hxy
    let x : ℝ × ℝ := (1 - α) • projXY A₂ + α • projXY B₂
    have hx_eq : projXY ((polys[i₁.val]'i₁.isLt)[k₁.val]'k₁.isLt) = x := hxy
    have hx_seg : x ∈ segment ℝ (projXY A₂) (projXY B₂) := hMemSeg (projXY A₂) (projXY B₂) α hα_cc
    have hv₁ := hvEval' i₁ k₁ hk₁
    have he₂ := heEval' i₂ k₂ hk₂ hk₂_next
    cases htag₁ : vTag i₁.val k₁.val with
    | inl sm₁ =>
      rcases sm₁ with ⟨s₁, m₁⟩
      rw [htag₁] at hv₁
      rcases hv₁ with ⟨hm₁, hp₁⟩
      cases htag₂ : eTag i₂.val k₂.val with
      | inl sm₂ =>
        rcases sm₂ with ⟨s_e, m₂⟩
        rw [htag₂] at he₂
        rcases he₂ with ⟨hm₂, hA₂, hB₂⟩
        change A₂ = _ at hA₂
        change B₂ = _ at hB₂
        by_cases hs_eq : s₁ = s_e
        · subst s_e
          have hgp : projXY ((gadOf s₁).getD m₁ 0) =
              (1 - α) • projXY ((gadOf s₁).getD m₂ 0) +
                α • projXY ((gadOf s₁).getD (m₂ + 1) 0) := by
            rw [← hp₁, ← hA₂, ← hB₂]
            exact hxy
          rcases (hGadGP s₁).2.1 m₁ hm₁ m₂ hm₂ α hα_cc hgp with ⟨_, hα0⟩ | ⟨_, hα1⟩
          · linarith [hα_oo.1]
          · linarith [hα_oo.2]
        · have hmem : projXY ((gadOf s₁).getD m₁ 0) ∈
              segment ℝ (projXY ((gadOf s_e).getD m₂ 0))
                        (projXY ((gadOf s_e).getD (m₂ + 1) 0)) := by
            rw [← hp₁, hx_eq, ← hA₂, ← hB₂]
            exact hx_seg
          exact (hGadDisj s₁ s_e hs_eq).2 m₁ hm₁ m₂ hm₂ hmem
      | inr jr₂ =>
        rcases jr₂ with ⟨j₂, r₂⟩
        rw [htag₂] at he₂
        rcases he₂ with ⟨hr₂, hA₂, hB₂⟩
        change A₂ = _ at hA₂
        change B₂ = _ at hB₂
        have hx_seg_ch : x ∈ segment ℝ (projXY ((chChainLow j₂).getD r₂ 0))
                                       (projXY ((chChainLow j₂).getD (r₂ + 1) 0)) := by
          rwa [← hA₂, ← hB₂]
        have hx_in : dist x pStar ≤ (3 / 4) * r_mid := hChSegDist j₂ r₂ hr₂ x hx_seg_ch
        by_cases hm₁_Z : m₁ = mZ s₁
        · have hgp : projXY ((chChainLow (jOf s₁)).getD (mEnd s₁) 0) =
              (1 - α) • projXY ((chChainLow j₂).getD r₂ 0) +
                α • projXY ((chChainLow j₂).getD (r₂ + 1) 0) := by
            rw [hChZ s₁, ← hGadZ s₁, ← hm₁_Z, ← hp₁, ← hA₂, ← hB₂]
            exact hxy
          have hr₂_lt : r₂ + 1 < (chChainLow j₂).length := by rw [hChLen]; omega
          obtain ⟨_, hcases⟩ :=
            hChVertEdge (jOf s₁) j₂ (mEnd s₁) (hmEnd_lt s₁) r₂ hr₂_lt α hα_cc hgp
          rcases hcases with ⟨_, hα0⟩ | ⟨_, hα1⟩
          · linarith [hα_oo.1]
          · linarith [hα_oo.2]
        · have hx_out : r_mid < dist (projXY ((gadOf s₁).getD m₁ 0)) pStar :=
            (hGadBall s₁).2.2 m₁ hm₁ hm₁_Z
          rw [← hp₁, hx_eq] at hx_out
          linarith
    | inr jr₁ =>
      rcases jr₁ with ⟨j₁, r₁⟩
      rw [htag₁] at hv₁
      rcases hv₁ with ⟨hr₁, hp₁⟩
      cases htag₂ : eTag i₂.val k₂.val with
      | inl sm₂ =>
        rcases sm₂ with ⟨s_e, m₂⟩
        rw [htag₂] at he₂
        rcases he₂ with ⟨hm₂, hA₂, hB₂⟩
        change A₂ = _ at hA₂
        change B₂ = _ at hB₂
        have hx_seg_gad : x ∈ segment ℝ (projXY ((gadOf s_e).getD m₂ 0))
                                        (projXY ((gadOf s_e).getD (m₂ + 1) 0)) := by
          rwa [← hA₂, ← hB₂]
        by_cases hm₂_Z : m₂ = eZ s_e
        · have hx_seg_Z : x ∈ segment ℝ
              (projXY ((gadOf s_e).getD (if s_e.val % 2 = 0 then 5 else 0) 0))
              (projXY ((gadOf s_e).getD (if s_e.val % 2 = 0 then 6 else 1) 0)) := by
            dsimp only [eZ] at hm₂_Z
            rwa [← h_ez1 s_e, ← hm₂_Z]
          have hx_ray : x ∈ segment ℝ (projXY (Z_pt s_e)) (projXY (W_pt s_e)) := by
            rw [segment_symm]
            exact (hGadBall s_e).1 x hx_seg_Z
          have hr₁_lt : (r₁ + 1) + 1 < (chChainLow j₁).length := by rw [hChLen]; omega
          have hx_ch : projXY ((chChainLow j₁).getD (r₁ + 1) 0) ∈
              segment ℝ (projXY ((chChainLow j₁).getD (r₁ + 1) 0))
                        (projXY ((chChainLow j₁).getD ((r₁ + 1) + 1) 0)) :=
            left_mem_segment ℝ _ _
          have hx_Z : x = projXY (Z_pt s_e) :=
            (hRayVsCh s_e j₁ (r₁ + 1) hr₁_lt x hx_ray _ hx_ch (by rw [← hp₁, hx_eq])).1
          have hcoll : projXY ((gadOf s_e).getD (mZ s_e) 0) =
              projXY ((chChainLow j₁).getD (r₁ + 1) 0) := by
            rw [hGadZ s_e, ← hx_Z, ← hp₁, hx_eq]
          exact hNoGadChVert s_e (mZ s_e) (hmZ_lt s_e) j₁ r₁ hr₁ hcoll
        · have hx_out : r_mid < dist x pStar := (hGadBall s_e).2.1 m₂ hm₂ hm₂_Z x hx_seg_gad
          have hx_in : dist (projXY ((chChainLow j₁).getD (r₁ + 1) 0)) pStar ≤ (3 / 4) * r_mid :=
            hChIntDist j₁ r₁ hr₁
          rw [← hp₁, hx_eq] at hx_in
          linarith
      | inr jr₂ =>
        rcases jr₂ with ⟨j₂, r₂⟩
        rw [htag₂] at he₂
        rcases he₂ with ⟨hr₂, hA₂, hB₂⟩
        change A₂ = _ at hA₂
        change B₂ = _ at hB₂
        have hgp : projXY ((chChainLow j₁).getD (r₁ + 1) 0) =
            (1 - α) • projXY ((chChainLow j₂).getD r₂ 0) +
              α • projXY ((chChainLow j₂).getD (r₂ + 1) 0) := by
          rw [← hp₁, ← hA₂, ← hB₂]
          exact hxy
        have hr₁_lt : r₁ + 1 < (chChainLow j₁).length := by rw [hChLen]; omega
        have hr₂_lt : r₂ + 1 < (chChainLow j₂).length := by rw [hChLen]; omega
        obtain ⟨_, hcases⟩ := hChVertEdge j₁ j₂ (r₁ + 1) hr₁_lt r₂ hr₂_lt α hα_cc hgp
        rcases hcases with ⟨_, hα0⟩ | ⟨_, hα1⟩
        · linarith [hα_oo.1]
        · linarith [hα_oo.2]

  have hK2 : ∀ i₁ : Fin polys.length, ∀ k₁ : Fin (polys[i₁.val]'i₁.isLt).length,
      keep i₁.val k₁.val = true →
      ∀ i₂ : Fin polys.length, ∀ k₂ : Fin (polys[i₂.val]'i₂.isLt).length,
        keep i₂.val k₂.val = true →
        keep i₂.val ((k₂.val + 1) % (polys[i₂.val]'i₂.isLt).length) = true →
        ∀ s₂ ∈ Set.Ico (k₂.val : ℝ) ((k₂.val : ℝ) + 1),
          projXY ((polys[i₁.val]'i₁.isLt)[k₁.val]'k₁.isLt) =
            projXY (plCurve (polys[i₂.val]'i₂.isLt) s₂) →
          i₁ = i₂ ∧ s₂ = (k₁.val : ℝ) := by
    intro i₁ k₁ hk₁ i₂ k₂ hk₂ hk₂_next s₂ hs₂ hxy
    rcases eq_or_lt_of_le hs₂.1 with hs_eq | hs_lt
    · have hcurve : plCurve (polys[i₂.val]'i₂.isLt) s₂ =
          (polys[i₂.val]'i₂.isLt)[k₂.val]'k₂.isLt := by
        rw [hPlCurve (polys[i₂.val]'i₂.isLt) k₂ s₂ hs₂, ← hs_eq]
        simp only [sub_self, sub_zero, one_smul, zero_smul, add_zero]
      rw [hcurve] at hxy
      obtain ⟨hi_eq, hk_eq⟩ := hK1 i₁ k₁ hk₁ i₂ k₂ hk₂ hxy
      exact ⟨hi_eq, hs_eq.symm.trans (congrArg Nat.cast hk_eq.symm)⟩
    · exact False.elim (hNoVertOpenEdge i₁ k₁ hk₁ i₂ k₂ hk₂ hk₂_next s₂ ⟨hs_lt, hs₂.2⟩ hxy)

  have hOpenChIso :
      ∀ (i_c i' : Fin polys.length)
        (k_c : Fin (polys[i_c.val]'i_c.isLt).length)
        (k' : Fin (polys[i'.val]'i'.isLt).length),
        keep i_c.val k_c.val = true →
        keep i_c.val ((k_c.val + 1) % (polys[i_c.val]'i_c.isLt).length) = true →
        keep i'.val k'.val = true →
        keep i'.val ((k'.val + 1) % (polys[i'.val]'i'.isLt).length) = true →
        ∀ s_c ∈ Set.Ioo (k_c.val : ℝ) ((k_c.val : ℝ) + 1),
        ∀ s' ∈ Set.Ioo (k'.val : ℝ) ((k'.val : ℝ) + 1),
        ∀ (j_c : Fin k) (r_c : ℕ),
          eTag i_c.val k_c.val = Sum.inr (j_c, r_c) →
          projXY (plCurve (polys[i_c.val]'i_c.isLt) s_c) =
            projXY (plCurve (polys[i'.val]'i'.isLt) s') →
          i_c = i' ∧ s_c = s' := by
    intro i_c i' k_c k' hkc hkc_next hk' hk'_next s_c hsc s' hs' j_c r_c htag_c hp_eq
    let P_c := polys[i_c.val]'i_c.isLt
    let A_c := P_c[k_c.val]'k_c.isLt
    let B_c := P_c[(k_c.val + 1) % P_c.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_c.isLt))
    let P' := polys[i'.val]'i'.isLt
    let A' := P'[k'.val]'k'.isLt
    let B' := P'[(k'.val + 1) % P'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k'.isLt))
    let α_c := s_c - (k_c.val : ℝ)
    let α' := s' - (k'.val : ℝ)
    have hαc_oo : α_c ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by dsimp [α_c]; linarith [hsc.1], by dsimp [α_c]; linarith [hsc.2]⟩
    have hα'_oo : α' ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by dsimp [α']; linarith [hs'.1], by dsimp [α']; linarith [hs'.2]⟩
    have hαc_cc : α_c ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hαc_oo
    have hα'_cc : α' ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hα'_oo
    have hc_curve : projXY (plCurve P_c s_c) = (1 - α_c) • projXY A_c + α_c • projXY B_c := by
      rw [hPlCurve P_c k_c s_c (Set.Ioo_subset_Ico_self hsc)]
      exact hProjAff A_c B_c α_c
    have h'_curve : projXY (plCurve P' s') = (1 - α') • projXY A' + α' • projXY B' := by
      rw [hPlCurve P' k' s' (Set.Ioo_subset_Ico_self hs')]
      exact hProjAff A' B' α'
    have he_c := heEval' i_c k_c hkc hkc_next
    rw [htag_c] at he_c
    rcases he_c with ⟨hrc, hAc, hBc⟩
    change A_c = _ at hAc
    change B_c = _ at hBc
    let p : ℝ × ℝ := (1 - α_c) • projXY A_c + α_c • projXY B_c
    have hp_ch : p ∈ segment ℝ (projXY ((chChainLow j_c).getD r_c 0))
                               (projXY ((chChainLow j_c).getD (r_c + 1) 0)) := by
      dsimp only [p]
      rw [hAc, hBc]
      exact hMemSeg _ _ α_c hαc_cc
    have hp_in : dist p pStar ≤ (3 / 4) * r_mid := hChSegDist j_c r_c hrc p hp_ch
    have hp_eq' : p = (1 - α') • projXY A' + α' • projXY B' := by
      dsimp only [p]
      rw [← hc_curve, ← h'_curve]
      exact hp_eq
    have he' := heEval' i' k' hk' hk'_next
    cases htag' : eTag i'.val k'.val with
    | inl sm =>
      rcases sm with ⟨s_g, m⟩
      rw [htag'] at he'
      rcases he' with ⟨hm, hA', hB'⟩
      change A' = _ at hA'
      change B' = _ at hB'
      have hp_gad : p ∈ segment ℝ (projXY ((gadOf s_g).getD m 0))
                                  (projXY ((gadOf s_g).getD (m + 1) 0)) := by
        rw [hp_eq', hA', hB']
        exact hMemSeg _ _ α' hα'_cc
      by_cases hm_Z : m = eZ s_g
      · have hp_seg_Z : p ∈ segment ℝ
            (projXY ((gadOf s_g).getD (if s_g.val % 2 = 0 then 5 else 0) 0))
            (projXY ((gadOf s_g).getD (if s_g.val % 2 = 0 then 6 else 1) 0)) := by
          dsimp only [eZ] at hm_Z
          rwa [← h_ez1 s_g, ← hm_Z]
        have hp_ray : p ∈ segment ℝ (projXY (Z_pt s_g)) (projXY (W_pt s_g)) := by
          rw [segment_symm]
          exact (hGadBall s_g).1 p hp_seg_Z
        have hrc_lt : r_c + 1 < (chChainLow j_c).length := by rw [hChLen]; omega
        have hp_Z : p = projXY (Z_pt s_g) :=
          (hRayVsCh s_g j_c r_c hrc_lt p hp_ray p hp_ch rfl).1
        have hgp : projXY ((gadOf s_g).getD (mZ s_g) 0) =
            (1 - α') • projXY ((gadOf s_g).getD m 0) +
              α' • projXY ((gadOf s_g).getD (m + 1) 0) := by
          rw [hGadZ s_g, ← hp_Z, hp_eq', hA', hB']
        rcases (hGadGP s_g).2.1 (mZ s_g) (hmZ_lt s_g) m hm α' hα'_cc hgp with
          ⟨_, hα0⟩ | ⟨_, hα1⟩
        · linarith [hα'_oo.1]
        · linarith [hα'_oo.2]
      · have hp_out : r_mid < dist p pStar := (hGadBall s_g).2.1 m hm hm_Z p hp_gad
        linarith
    | inr jr' =>
      rcases jr' with ⟨j', r'⟩
      rw [htag'] at he'
      rcases he' with ⟨hr', hA', hB'⟩
      change A' = _ at hA'
      change B' = _ at hB'
      have hgp :
          (1 - α_c) • projXY ((chChainLow j_c).getD r_c 0) +
            α_c • projXY ((chChainLow j_c).getD (r_c + 1) 0) =
          (1 - α') • projXY ((chChainLow j').getD r' 0) +
            α' • projXY ((chChainLow j').getD (r' + 1) 0) := by
        rw [← hAc, ← hBc, ← hA', ← hB']
        exact hp_eq'
      have hrc_lt : r_c + 1 < (chChainLow j_c).length := by rw [hChLen]; omega
      have hr'_lt : r' + 1 < (chChainLow j').length := by rw [hChLen]; omega
      obtain ⟨hj_eq, hr_eq, hα_eq⟩ :=
        hChEdgeEdge j_c j' r_c r' hrc_lt hr'_lt α_c hαc_oo α' hα'_oo hgp
      subst j'
      subst r'
      obtain ⟨hi_eq, hk_eq⟩ :=
        heInj i_c k_c hkc hkc_next i' k' hk' hk'_next (htag_c.trans htag'.symm)
      have hk_real : (k_c.val : ℝ) = (k'.val : ℝ) := congrArg Nat.cast hk_eq
      have hs_eq : s_c = s' := by
        dsimp only [α_c, α'] at hα_eq
        linarith
      exact ⟨hi_eq, hs_eq⟩

  refine ⟨hK1, hK2, ?_⟩
  intro i₁ i₂ k₁ k₂ hk₁ hk₁_next hk₂ hk₂_next s₁ hs₁ s₂ hs₂ hne hproj P₁ P₂ d₁ d₂
  let A₁ := P₁[k₁.val]'k₁.isLt
  let B₁ := P₁[(k₁.val + 1) % P₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₁.isLt))
  let A₂ := P₂[k₂.val]'k₂.isLt
  let B₂ := P₂[(k₂.val + 1) % P₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₂.isLt))
  let α₁ := s₁ - (k₁.val : ℝ)
  let α₂ := s₂ - (k₂.val : ℝ)
  have hα₁_oo : α₁ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [α₁]; linarith [hs₁.1], by dsimp [α₁]; linarith [hs₁.2]⟩
  have hα₂_oo : α₂ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [α₂]; linarith [hs₂.1], by dsimp [α₂]; linarith [hs₂.2]⟩
  have hα₁_cc : α₁ ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hα₁_oo
  have hα₂_cc : α₂ ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hα₂_oo
  have hcurve₁ : projXY (plCurve P₁ s₁) = (1 - α₁) • projXY A₁ + α₁ • projXY B₁ := by
    rw [hPlCurve P₁ k₁ s₁ (Set.Ioo_subset_Ico_self hs₁)]
    exact hProjAff A₁ B₁ α₁
  have hcurve₂ : projXY (plCurve P₂ s₂) = (1 - α₂) • projXY A₂ + α₂ • projXY B₂ := by
    rw [hPlCurve P₂ k₂ s₂ (Set.Ioo_subset_Ico_self hs₂)]
    exact hProjAff A₂ B₂ α₂
  have he₁ := heEval' i₁ k₁ hk₁ hk₁_next
  have he₂ := heEval' i₂ k₂ hk₂ hk₂_next
  cases htag₁ : eTag i₁.val k₁.val with
  | inr jr₁ =>
    rcases jr₁ with ⟨j₁, r₁⟩
    obtain ⟨hi_eq, hs_eq⟩ :=
      hOpenChIso i₁ i₂ k₁ k₂ hk₁ hk₁_next hk₂ hk₂_next s₁ hs₁ s₂ hs₂ j₁ r₁ htag₁ hproj
    exact False.elim (hne (Prod.ext (congrArg Fin.val hi_eq) hs_eq))
  | inl sm₁ =>
    rcases sm₁ with ⟨s_a, m₁⟩
    rw [htag₁] at he₁
    rcases he₁ with ⟨hm₁, hA₁, hB₁⟩
    change A₁ = _ at hA₁
    change B₁ = _ at hB₁
    cases htag₂ : eTag i₂.val k₂.val with
    | inr jr₂ =>
      rcases jr₂ with ⟨j₂, r₂⟩
      obtain ⟨hi_eq, hs_eq⟩ :=
        hOpenChIso i₂ i₁ k₂ k₁ hk₂ hk₂_next hk₁ hk₁_next s₂ hs₂ s₁ hs₁ j₂ r₂ htag₂ hproj.symm
      exact False.elim (hne (Prod.ext (congrArg Fin.val hi_eq.symm) hs_eq.symm))
    | inl sm₂ =>
      rcases sm₂ with ⟨s_b, m₂⟩
      rw [htag₂] at he₂
      rcases he₂ with ⟨hm₂, hA₂, hB₂⟩
      change A₂ = _ at hA₂
      change B₂ = _ at hB₂
      have hsa_eq : s_a = s_b := by
        by_contra hs_ab
        have hp_seg₁ : projXY (plCurve P₁ s₁) ∈
            segment ℝ (projXY ((gadOf s_a).getD m₁ 0)) (projXY ((gadOf s_a).getD (m₁ + 1) 0)) := by
          rw [hcurve₁, hA₁, hB₁]
          exact hMemSeg _ _ α₁ hα₁_cc
        have hp_seg₂ : projXY (plCurve P₁ s₁) ∈
            segment ℝ (projXY ((gadOf s_b).getD m₂ 0)) (projXY ((gadOf s_b).getD (m₂ + 1) 0)) := by
          rw [hproj, hcurve₂, hA₂, hB₂]
          exact hMemSeg _ _ α₂ hα₂_cc
        exact Set.disjoint_left.mp ((hGadDisj s_a s_b hs_ab).1 m₁ hm₁ m₂ hm₂) hp_seg₁ hp_seg₂
      subst s_b
      have hne_pair : (m₁, α₁) ≠ (m₂, α₂) := by
        intro hpair
        rcases Prod.mk.inj hpair with ⟨hm_eq, hα_eq⟩
        subst m₂
        obtain ⟨hi_eq, hk_eq⟩ :=
          heInj i₁ k₁ hk₁ hk₁_next i₂ k₂ hk₂ hk₂_next (htag₁.trans htag₂.symm)
        have hk_real : (k₁.val : ℝ) = (k₂.val : ℝ) := congrArg Nat.cast hk_eq
        have hs_eq : s₁ = s₂ := by
          dsimp only [α₁, α₂] at hα_eq
          linarith
        exact hne (Prod.ext (congrArg Fin.val hi_eq) hs_eq)
      have hgp₁₂ :
          (1 - α₁) • projXY ((gadOf s_a).getD m₁ 0) + α₁ • projXY ((gadOf s_a).getD (m₁ + 1) 0) =
          (1 - α₂) • projXY ((gadOf s_a).getD m₂ 0) + α₂ • projXY ((gadOf s_a).getD (m₂ + 1) 0) := by
        rw [← hA₁, ← hB₁, ← hcurve₁, ← hA₂, ← hB₂, ← hcurve₂]
        exact hproj
      obtain ⟨h14, hdet⟩ :=
        (hGadGP s_a).2.2 m₁ hm₁ m₂ hm₂ α₁ hα₁_oo α₂ hα₂_oo hne_pair hgp₁₂
      refine ⟨?_, ?_⟩
      · change (projXY B₁ - projXY A₁).1 * (projXY B₂ - projXY A₂).2 -
               (projXY B₁ - projXY A₁).2 * (projXY B₂ - projXY A₂).1 ≠ 0
        rw [hA₁, hB₁, hA₂, hB₂]
        exact hdet
      · intro i₃ k₃ hk₃ hk₃_next s₃ hs₃ hproj₃
        rcases eq_or_lt_of_le hs₃.1 with hs₃_eq | hs₃_lt
        · have hcurve₃ : plCurve (polys[i₃.val]'i₃.isLt) s₃ =
              (polys[i₃.val]'i₃.isLt)[k₃.val]'k₃.isLt := by
            rw [hPlCurve (polys[i₃.val]'i₃.isLt) k₃ s₃ hs₃, ← hs₃_eq]
            simp only [sub_self, sub_zero, one_smul, zero_smul, add_zero]
          rw [hcurve₃] at hproj₃
          exact False.elim (hNoVertOpenEdge i₃ k₃ hk₃ i₁ k₁ hk₁ hk₁_next s₁ hs₁ hproj₃)
        · have hs₃_oo : s₃ ∈ Set.Ioo (k₃.val : ℝ) ((k₃.val : ℝ) + 1) := ⟨hs₃_lt, hs₃.2⟩
          let P₃ := polys[i₃.val]'i₃.isLt
          let A₃ := P₃[k₃.val]'k₃.isLt
          let B₃ := P₃[(k₃.val + 1) % P₃.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₃.isLt))
          let α₃ := s₃ - (k₃.val : ℝ)
          have hα₃_oo : α₃ ∈ Set.Ioo (0 : ℝ) 1 :=
            ⟨by dsimp [α₃]; linarith [hs₃_oo.1], by dsimp [α₃]; linarith [hs₃_oo.2]⟩
          have hα₃_cc : α₃ ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hα₃_oo
          have hcurve₃ : projXY (plCurve P₃ s₃) = (1 - α₃) • projXY A₃ + α₃ • projXY B₃ := by
            rw [hPlCurve P₃ k₃ s₃ (Set.Ioo_subset_Ico_self hs₃_oo)]
            exact hProjAff A₃ B₃ α₃
          have he₃ := heEval' i₃ k₃ hk₃ hk₃_next
          cases htag₃ : eTag i₃.val k₃.val with
          | inr jr₃ =>
            rcases jr₃ with ⟨j₃, r₃⟩
            exact Or.inl (hOpenChIso i₃ i₁ k₃ k₁ hk₃ hk₃_next hk₁ hk₁_next
              s₃ hs₃_oo s₁ hs₁ j₃ r₃ htag₃ hproj₃)
          | inl sm₃ =>
            rcases sm₃ with ⟨s_c, m₃⟩
            rw [htag₃] at he₃
            rcases he₃ with ⟨hm₃, hA₃, hB₃⟩
            change A₃ = _ at hA₃
            change B₃ = _ at hB₃
            have hsc_eq : s_c = s_a := by
              by_contra hs_ca
              have hp_seg₃ : projXY (plCurve P₃ s₃) ∈
                  segment ℝ (projXY ((gadOf s_c).getD m₃ 0))
                            (projXY ((gadOf s_c).getD (m₃ + 1) 0)) := by
                rw [hcurve₃, hA₃, hB₃]
                exact hMemSeg _ _ α₃ hα₃_cc
              have hp_seg₁ : projXY (plCurve P₃ s₃) ∈
                  segment ℝ (projXY ((gadOf s_a).getD m₁ 0))
                            (projXY ((gadOf s_a).getD (m₁ + 1) 0)) := by
                rw [hproj₃, hcurve₁, hA₁, hB₁]
                exact hMemSeg _ _ α₁ hα₁_cc
              exact Set.disjoint_left.mp ((hGadDisj s_c s_a hs_ca).1 m₃ hm₃ m₁ hm₁) hp_seg₃ hp_seg₁
            subst s_c
            by_cases hp₃₁ : (m₃, α₃) = (m₁, α₁)
            · rcases Prod.mk.inj hp₃₁ with ⟨hm₃₁, hα₃₁⟩
              subst m₃
              obtain ⟨hi₃₁, hk₃₁⟩ :=
                heInj i₃ k₃ hk₃ hk₃_next i₁ k₁ hk₁ hk₁_next (htag₃.trans htag₁.symm)
              have hk_real : (k₃.val : ℝ) = (k₁.val : ℝ) := congrArg Nat.cast hk₃₁
              have hs₃₁ : s₃ = s₁ := by
                dsimp only [α₃, α₁] at hα₃₁
                linarith
              exact Or.inl ⟨hi₃₁, hs₃₁⟩
            · have hgp₃₁ :
                  (1 - α₃) • projXY ((gadOf s_a).getD m₃ 0) +
                    α₃ • projXY ((gadOf s_a).getD (m₃ + 1) 0) =
                  (1 - α₁) • projXY ((gadOf s_a).getD m₁ 0) +
                    α₁ • projXY ((gadOf s_a).getD (m₁ + 1) 0) := by
                rw [← hA₃, ← hB₃, ← hcurve₃, ← hA₁, ← hB₁, ← hcurve₁]
                exact hproj₃
              obtain ⟨h31, _⟩ :=
                (hGadGP s_a).2.2 m₃ hm₃ m₁ hm₁ α₃ hα₃_oo α₁ hα₁_oo hp₃₁ hgp₃₁
              have hm₃₂ : m₃ = m₂ ∧ α₃ = α₂ := by
                rcases h14 with ⟨hm₁_eq, hm₂_eq, hα₁_eq, hα₂_eq⟩ | ⟨hm₁_eq, hm₂_eq, hα₁_eq, hα₂_eq⟩ <;>
                rcases h31 with ⟨hm₃_eq, hm₁_eq', hα₃_eq, _⟩ | ⟨hm₃_eq, hm₁_eq', hα₃_eq, _⟩ <;>
                exact ⟨by omega, by linarith⟩
              rcases hm₃₂ with ⟨hm₃₂_m, hα₃₂⟩
              subst m₃
              obtain ⟨hi₃₂, hk₃₂⟩ :=
                heInj i₃ k₃ hk₃ hk₃_next i₂ k₂ hk₂ hk₂_next (htag₃.trans htag₂.symm)
              have hk_real : (k₃.val : ℝ) = (k₂.val : ℝ) := congrArg Nat.cast hk₃₂
              have hs₃₂ : s₃ = s₂ := by
                dsimp only [α₃, α₂] at hα₃₂
                linarith
              exact Or.inr ⟨hi₃₂, hs₃₂⟩


theorem perturbed_collar_zone_isolation (R : ℕ) (X : ℕ → R3 × ℝ) (v₀ k : ℕ)
    (C : StarCollarData R X v₀ k)
    (hValidC : ValidStarCollarData R X v₀ k C)
    (d_sep δ_curl : ℝ)
    (hStarGP : StarInnerAndRayGeometry R X v₀ k C d_sep)
    (hδ_in : δ_curl ∈ Set.Ioo (0 : ℝ) (1 / 8))
    (hGad : CurlGadgetStaticZones R X v₀ k C d_sep δ_curl) :
    let extBase := fun j : Fin k => (C.extChains j).map (plLevelPt X (X v₀).2)
    let bgBase := C.bgCycles.map (fun cyc => cyc.map (plLevelPt X (X v₀).2))
    ∃ ε_zone : ℝ, 0 < ε_zone ∧
      ∀ (extRegPts : Fin k → List R3) (bgRegPolys : List (List R3)),
        (∀ j : Fin k, (extRegPts j).length = (C.extChains j).length ∧
          ∀ idx < (C.extChains j).length,
            ‖(extRegPts j).getD idx 0 - (extBase j).getD idx 0‖ < ε_zone) →
        bgRegPolys.length = C.bgCycles.length →
        (∀ c < C.bgCycles.length,
          (bgRegPolys.getD c []).length = (C.bgCycles.getD c []).length ∧
          ∀ idx < (C.bgCycles.getD c []).length,
            ‖(bgRegPolys.getD c []).getD idx 0 - (bgBase.getD c []).getD idx 0‖ < ε_zone) →
        CurledZoneIsolation R X v₀ k C δ_curl extRegPts bgRegPolys :=
by
  dsimp only
  
  have hproj_add : ∀ U V : R3, projXY (U + V) = projXY U + projXY V := by
    intro U V; ext <;> simp [projXY]
  have hproj_sub : ∀ U V : R3, projXY (U - V) = projXY U - projXY V := by
    intro U V; ext <;> simp [projXY]
  have hproj_smul : ∀ (c : ℝ) (U : R3), projXY (c • U) = c • projXY U := by
    intro c U; ext <;> simp [projXY]
  have hnorm_sq : ∀ U : R3, ‖U‖ ^ 2 = (U 0) ^ 2 + (U 1) ^ 2 + (U 2) ^ 2 := by
    intro U
    rw [EuclideanSpace.norm_eq U, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
  have hcoord0_le : ∀ U : R3, |U 0| ≤ ‖U‖ := by
    intro U
    have hsq := hnorm_sq U
    have h0 : |U 0| ^ 2 = (U 0) ^ 2 := sq_abs (U 0)
    nlinarith [abs_nonneg (U 0), norm_nonneg U, sq_nonneg (U 1), sq_nonneg (U 2)]
  have hcoord1_le : ∀ U : R3, |U 1| ≤ ‖U‖ := by
    intro U
    have hsq := hnorm_sq U
    have h1 : |U 1| ^ 2 = (U 1) ^ 2 := sq_abs (U 1)
    nlinarith [abs_nonneg (U 1), norm_nonneg U, sq_nonneg (U 0), sq_nonneg (U 2)]
  have hpolar_proj_le : ∀ U : R3, polarRadius (projXY U) ≤ ‖U‖ := by
    intro U
    unfold polarRadius projXY
    rw [EuclideanSpace.norm_eq U]
    apply Real.sqrt_le_sqrt
    rw [Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    have h2 : 0 ≤ (U 2) ^ 2 := sq_nonneg (U 2)
    change (U 0) ^ 2 + (U 1) ^ 2 ≤ (U 0) ^ 2 + (U 1) ^ 2 + (U 2) ^ 2
    linarith
  have hdist_proj_le : ∀ U V : R3, dist (projXY U) (projXY V) ≤ ‖U - V‖ := by
    intro U V
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have h0 : |(projXY U).1 - (projXY V).1| = |(U - V) 0| := by simp [projXY]
    have h1 : |(projXY U).2 - (projXY V).2| = |(U - V) 1| := by simp [projXY]
    rw [h0, h1]
    exact max_le (hcoord0_le (U - V)) (hcoord1_le (U - V))
  have hpolar_nonneg : ∀ z : ℝ × ℝ, 0 ≤ polarRadius z :=
    fun z => Real.sqrt_nonneg _
  have hpolar_sq : ∀ z : ℝ × ℝ, (polarRadius z) ^ 2 = z.1 ^ 2 + z.2 ^ 2 :=
    fun z => Real.sq_sqrt (by positivity)
  have hpolar_smul : ∀ (c : ℝ) (z : ℝ × ℝ), 0 ≤ c → polarRadius (c • z) = c * polarRadius z := by
    intro c z hc
    unfold polarRadius
    have h : (c • z).1 ^ 2 + (c • z).2 ^ 2 = c ^ 2 * (z.1 ^ 2 + z.2 ^ 2) := by
      change (c * z.1) ^ 2 + (c * z.2) ^ 2 = c ^ 2 * (z.1 ^ 2 + z.2 ^ 2)
      ring
    rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  have hpolar_add : ∀ u v : ℝ × ℝ, polarRadius (u + v) ≤ polarRadius u + polarRadius v := by
    intro u v
    have hcs : u.1 * v.1 + u.2 * v.2 ≤ polarRadius u * polarRadius v := by
      unfold polarRadius
      rw [← Real.sqrt_mul (by positivity)]
      apply Real.le_sqrt_of_sq_le
      nlinarith [sq_nonneg (u.1 * v.2 - u.2 * v.1)]
    have hsum_nonneg : 0 ≤ polarRadius u + polarRadius v :=
      add_nonneg (hpolar_nonneg u) (hpolar_nonneg v)
    have hu_sq := hpolar_sq u
    have hv_sq := hpolar_sq v
    change √((u + v).1 ^ 2 + (u + v).2 ^ 2) ≤ polarRadius u + polarRadius v
    rw [Real.sqrt_le_iff]
    refine ⟨hsum_nonneg, ?_⟩
    have hexp : (u + v).1 ^ 2 + (u + v).2 ^ 2 =
        (u.1 ^ 2 + u.2 ^ 2) + (v.1 ^ 2 + v.2 ^ 2) + 2 * (u.1 * v.1 + u.2 * v.2) := by
      change (u.1 + v.1) ^ 2 + (u.2 + v.2) ^ 2 = _
      ring
    nlinarith
  have hnot_mem_ball_of_polar : ∀ (x p₀ : ℝ × ℝ) (r : ℝ),
      0 ≤ r → 2 * r < polarRadius (x - p₀) → x ∉ Metric.closedBall p₀ r := by
    intro x p₀ r hr hlt hmem
    rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hmem
    have hx1 : |x.1 - p₀.1| ≤ r := le_trans (le_max_left _ _) hmem
    have hx2 : |x.2 - p₀.2| ≤ r := le_trans (le_max_right _ _) hmem
    have hsq1 : (x.1 - p₀.1) ^ 2 ≤ r ^ 2 := by
      have := sq_abs (x.1 - p₀.1)
      nlinarith [abs_nonneg (x.1 - p₀.1)]
    have hsq2 : (x.2 - p₀.2) ^ 2 ≤ r ^ 2 := by
      have := sq_abs (x.2 - p₀.2)
      nlinarith [abs_nonneg (x.2 - p₀.2)]
    have hp_sq : (polarRadius (x - p₀)) ^ 2 = (x.1 - p₀.1) ^ 2 + (x.2 - p₀.2) ^ 2 :=
      hpolar_sq (x - p₀)
    nlinarith [hpolar_nonneg (x - p₀)]

  
  have hk_pos : 0 < k := by cases C.hk <;> omega
  rcases hValidC with ⟨hr_ext, hρ_out, hρ_out_lt, _hρ_in, _hρ_in_lt,
    _, _, _, _, _, _, _, hExtCh, _, _hBgLen3, _, hRadBdy, _, hExtSeg, hBgSeg, _⟩
  rcases hStarGP with ⟨hd_sep_pos, _, _, hRaySep, _⟩
  rcases hGad with ⟨hGadLenEnd, hGadBall, hGadTube, hGadDisj, _, hGadFunc⟩

  let tStar : ℝ := (X v₀).2
  let VStar : R3 := (X v₀).1
  let pStar : ℝ × ℝ := projXY VStar
  let r_mid : ℝ := C.ρ_out * C.r_ext
  have hr_mid : 0 < r_mid := mul_pos hρ_out hr_ext
  let Q_star : Fin (2 * k) → R3 := fun s => plLevelPt X tStar (C.bdyEdges s)
  let W_pt : Fin (2 * k) → R3 := fun s => (1 - C.ρ_out) • VStar + C.ρ_out • Q_star s
  let Z_pt : Fin (2 * k) → R3 := fun s => (1 - C.ρ_in) • VStar + C.ρ_in • Q_star s
  let inLeg : Fin k → List R3 := fun j =>
    legCurlGadget (W_pt ⟨2 * j.val, by omega⟩) (Z_pt ⟨2 * j.val, by omega⟩) δ_curl
  let outLeg : Fin k → List R3 := fun j =>
    legCurlGadget (Z_pt ⟨2 * j.val + 1, by omega⟩) (W_pt ⟨2 * j.val + 1, by omega⟩) δ_curl
  let gadOf : Fin (2 * k) → List R3 := fun s =>
    if s.val % 2 = 0 then inLeg ⟨s.val / 2, by omega⟩ else outLeg ⟨s.val / 2, by omega⟩

  let q_of : Fin (2 * k) → ℝ × ℝ := fun s => projXY (Q_star s) - pStar
  let Lq_of : Fin (2 * k) → ℝ := fun s => (q_of s).1 ^ 2 + (q_of s).2 ^ 2
  let Bf : Fin (2 * k) → ℝ := fun s =>
    Lq_of s / (2 * (|(q_of s).1| + |(q_of s).2| + 1))

  have hLq_pos : ∀ s : Fin (2 * k), 0 < Lq_of s := by
    intro s
    have h16 : 16 * C.r_ext ^ 2 ≤ Lq_of s := (hGadFunc s).1
    nlinarith [hr_ext]

  have hBf_pos : ∀ s : Fin (2 * k), 0 < Bf s := by
    intro s
    exact div_pos (hLq_pos s) (by positivity)

  have hfoldr_min : ∀ (L : List ℝ) (z₀ : ℝ),
      0 < z₀ → (∀ y ∈ L, 0 < y) →
      0 < L.foldr min z₀ ∧ L.foldr min z₀ ≤ z₀ ∧ (∀ y ∈ L, L.foldr min z₀ ≤ y) := by
    intro L z₀ hz₀ hpos
    induction L with
    | nil =>
        exact ⟨hz₀, le_rfl, fun _ hy => False.elim (List.not_mem_nil hy)⟩
    | cons hd tl ih =>
        have hhd : 0 < hd := hpos hd List.mem_cons_self
        obtain ⟨htl_pos, htl_z₀, htl_mem⟩ :=
          ih (fun y hy => hpos y (List.mem_cons_of_mem hd hy))
        refine ⟨lt_min hhd htl_pos, le_trans (min_le_right _ _) htl_z₀, ?_⟩
        intro y hy
        rw [List.mem_cons] at hy
        rcases hy with rfl | hytl
        · exact min_le_left _ _
        · exact le_trans (min_le_right _ _) (htl_mem y hytl)

  let cand : List ℝ := (C.r_ext / 4) :: (d_sep / 3) :: ((List.finRange (2 * k)).map Bf)
  let ε_zone : ℝ := cand.foldr min (r_mid / 4)
  have hcand_pos : ∀ y ∈ cand, 0 < y := by
    intro y hy
    simp only [cand, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hy
    rcases hy with rfl | rfl | ⟨s, rfl⟩
    · linarith
    · linarith
    · exact hBf_pos s

  obtain ⟨hε_pos, hε_rmid, hε_cand⟩ :=
    hfoldr_min cand (r_mid / 4) (by linarith) hcand_pos
  have hε_rext : ε_zone ≤ C.r_ext / 4 :=
    hε_cand (C.r_ext / 4) (by simp [cand])
  have hε_dsep : ε_zone ≤ d_sep / 3 :=
    hε_cand (d_sep / 3) (by simp [cand])
  have hε_Bf : ∀ s : Fin (2 * k), ε_zone ≤ Bf s := by
    intro s
    apply hε_cand
    simp only [cand, List.mem_cons, List.mem_map]
    exact Or.inr (Or.inr ⟨s, List.mem_finRange s, rfl⟩)

  
  have hSegPert : ∀ (A B A' B' : R3),
      (∀ x₀ ∈ segment ℝ (projXY A) (projXY B), 4 * C.r_ext ≤ polarRadius (x₀ - pStar)) →
      ‖A' - A‖ < ε_zone → ‖B' - B‖ < ε_zone →
      ∀ x' ∈ segment ℝ (projXY A') (projXY B'),
        3 * C.r_ext < polarRadius (x' - pStar) ∧ x' ∉ Metric.closedBall pStar r_mid := by
    intro A B A' B' hBase hA hB x' hx'
    rw [segment_eq_image ℝ] at hx'
    rcases hx' with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    have h1mθ : 0 ≤ 1 - θ := by linarith
    let x₀ : ℝ × ℝ := (1 - θ) • projXY A + θ • projXY B
    have hx₀_mem : x₀ ∈ segment ℝ (projXY A) (projXY B) := by
      rw [segment_eq_image ℝ]
      exact ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    have hx₀_rad : 4 * C.r_ext ≤ polarRadius (x₀ - pStar) := hBase x₀ hx₀_mem
    let x' : ℝ × ℝ := (1 - θ) • projXY A' + θ • projXY B'
    have hdiff_eq : x₀ - x' = (1 - θ) • projXY (A - A') + θ • projXY (B - B') := by
      rw [hproj_sub A A', hproj_sub B B']
      ext <;> dsimp only [x₀, x'] <;> simp <;> ring
    have hsplit : x₀ - pStar = (x' - pStar) + (x₀ - x') := by
      ext <;> simp
    have hrad_diff : polarRadius (x₀ - x') < C.r_ext / 4 := by
      rw [hdiff_eq]
      have h1 := hpolar_add ((1 - θ) • projXY (A - A')) (θ • projXY (B - B'))
      rw [hpolar_smul (1 - θ) _ h1mθ, hpolar_smul θ _ hθ0] at h1
      have hA_le : polarRadius (projXY (A - A')) ≤ ‖A' - A‖ := by
        rw [norm_sub_rev]; exact hpolar_proj_le (A - A')
      have hB_le : polarRadius (projXY (B - B')) ≤ ‖B' - B‖ := by
        rw [norm_sub_rev]; exact hpolar_proj_le (B - B')
      have hA_lt : ‖A' - A‖ < C.r_ext / 4 := lt_of_lt_of_le hA hε_rext
      have hB_lt : ‖B' - B‖ < C.r_ext / 4 := lt_of_lt_of_le hB hε_rext
      nlinarith
    have htri : polarRadius (x₀ - pStar) ≤ polarRadius (x' - pStar) + polarRadius (x₀ - x') := by
      rw [hsplit]; exact hpolar_add _ _
    have hrad_x' : 3 * C.r_ext < polarRadius (x' - pStar) := by linarith
    have h2rmid_lt : 2 * r_mid < polarRadius (x' - pStar) := by
      dsimp only [r_mid]
      nlinarith [hρ_out_lt, hr_ext]
    exact ⟨hrad_x', hnot_mem_ball_of_polar x' pStar r_mid (le_of_lt hr_mid) h2rmid_lt⟩

  
  have hConnBall : ∀ (s' : Fin (2 * k)) (Q' : R3),
      ‖Q' - Q_star s'‖ < ε_zone →
      ∀ y ∈ segment ℝ (projXY (W_pt s')) (projXY Q'),
        y ∉ Metric.closedBall pStar r_mid := by
    intro s' Q' hQ' y hy
    rw [segment_eq_image ℝ] at hy
    rcases hy with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    let y : ℝ × ℝ := (1 - θ) • projXY (W_pt s') + θ • projXY Q'
    let y₀ : ℝ × ℝ := (1 - θ) • projXY (W_pt s') + θ • projXY (Q_star s')
    let cθ : ℝ := (1 - θ) * C.ρ_out + θ
    have hcθ_ge : C.ρ_out ≤ cθ := by
      dsimp only [cθ]
      nlinarith [hρ_out_lt]
    have hcθ_nonneg : 0 ≤ cθ := le_trans (le_of_lt hρ_out) hcθ_ge
    have hy₀_eq : y₀ - pStar = cθ • q_of s' := by
      have hW : projXY (W_pt s') = (1 - C.ρ_out) • pStar + C.ρ_out • projXY (Q_star s') := by
        dsimp only [W_pt, pStar]
        rw [hproj_add, hproj_smul, hproj_smul]
      dsimp only [y₀, q_of, cθ]
      rw [hW]
      ext <;> simp <;> ring
    have hq_rad : 4 * C.r_ext ≤ polarRadius (q_of s') := (hRadBdy s').1
    have hy₀_rad : 4 * r_mid ≤ polarRadius (y₀ - pStar) := by
      rw [hy₀_eq, hpolar_smul cθ (q_of s') hcθ_nonneg]
      dsimp only [r_mid]
      nlinarith [hpolar_nonneg (q_of s')]
    have hdiff_eq : y₀ - y = θ • projXY (Q_star s' - Q') := by
      rw [hproj_sub (Q_star s') Q']
      dsimp only [y₀, y]
      ext <;> simp <;> ring
    have hdiff_rad : polarRadius (y₀ - y) < r_mid / 4 := by
      rw [hdiff_eq, hpolar_smul θ _ hθ0]
      have hQ_le : polarRadius (projXY (Q_star s' - Q')) ≤ ‖Q' - Q_star s'‖ := by
        rw [norm_sub_rev]; exact hpolar_proj_le (Q_star s' - Q')
      have hQ_lt : ‖Q' - Q_star s'‖ < r_mid / 4 := lt_of_lt_of_le hQ' hε_rmid
      nlinarith [hpolar_nonneg (projXY (Q_star s' - Q')), norm_nonneg (Q' - Q_star s')]
    have hsplit : y₀ - pStar = (y - pStar) + (y₀ - y) := by
      ext <;> simp
    have htri : polarRadius (y₀ - pStar) ≤ polarRadius (y - pStar) + polarRadius (y₀ - y) := by
      rw [hsplit]; exact hpolar_add _ _
    have h2rmid_lt : 2 * r_mid < polarRadius (y - pStar) := by linarith
    exact hnot_mem_ball_of_polar y pStar r_mid (le_of_lt hr_mid) h2rmid_lt

  have hConnDisjNe : ∀ (s s' : Fin (2 * k)) (m : ℕ) (Q' : R3),
      s ≠ s' → m < 6 → ‖Q' - Q_star s'‖ < ε_zone →
      Disjoint
        (segment ℝ (projXY ((gadOf s).getD m 0)) (projXY ((gadOf s).getD (m + 1) 0)))
        (segment ℝ (projXY (W_pt s')) (projXY Q')) := by
    intro s s' m Q' hne hm hQ'
    rw [Set.disjoint_left]
    intro z hzG hzC
    obtain ⟨x₀, hx₀_mem, hx₀_dist⟩ := (hGadTube s m hm z hzG).2
    rw [segment_eq_image ℝ] at hzC
    rcases hzC with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    let z : ℝ × ℝ := (1 - θ) • projXY (W_pt s') + θ • projXY Q'
    let y₀ : ℝ × ℝ := (1 - θ) • projXY (W_pt s') + θ • projXY (Q_star s')
    have hy₀_mem : y₀ ∈ segment ℝ (projXY (W_pt s')) (projXY (Q_star s')) := by
      rw [segment_eq_image ℝ]
      exact ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    have hzy₀_dist : dist z y₀ < d_sep / 3 := by
      have h1 : |(z - y₀).1| = θ * |(projXY Q').1 - (projXY (Q_star s')).1| := by
        have heq : (z - y₀).1 = θ * ((projXY Q').1 - (projXY (Q_star s')).1) := by
          dsimp only [z, y₀]; simp; ring
        rw [heq, abs_mul, abs_of_nonneg hθ0]
      have h2 : |(z - y₀).2| = θ * |(projXY Q').2 - (projXY (Q_star s')).2| := by
        have heq : (z - y₀).2 = θ * ((projXY Q').2 - (projXY (Q_star s')).2) := by
          dsimp only [z, y₀]; simp; ring
        rw [heq, abs_mul, abs_of_nonneg hθ0]
      have hd_eq : dist z y₀ = max |(z - y₀).1| |(z - y₀).2| := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; rfl
      have hdQ : dist (projXY Q') (projXY (Q_star s')) =
          max |(projXY Q').1 - (projXY (Q_star s')).1| |(projXY Q').2 - (projXY (Q_star s')).2| := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have hd_le : dist z y₀ ≤ θ * dist (projXY Q') (projXY (Q_star s')) := by
        rw [hd_eq, h1, h2, hdQ]
        exact max_le
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hθ0)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hθ0)
      have hdQ_le : dist (projXY Q') (projXY (Q_star s')) ≤ ‖Q' - Q_star s'‖ :=
        hdist_proj_le Q' (Q_star s')
      have hQ_lt : ‖Q' - Q_star s'‖ < d_sep / 3 := lt_of_lt_of_le hQ' hε_dsep
      nlinarith [dist_nonneg (x := projXY Q') (y := projXY (Q_star s'))]
    have hsep : d_sep ≤ dist x₀ y₀ := (hRaySep s s' hne).2 x₀ hx₀_mem y₀ hy₀_mem
    have htri : dist x₀ y₀ ≤ dist z x₀ + dist z y₀ := by
      rw [dist_comm z x₀]
      exact dist_triangle x₀ z y₀
    linarith

  have hConnSame : ∀ (s' : Fin (2 * k)) (m : ℕ) (Q' : R3),
      m < 6 → ‖Q' - Q_star s'‖ < ε_zone →
      let segG := segment ℝ (projXY ((gadOf s').getD m 0)) (projXY ((gadOf s').getD (m + 1) 0))
      let conn := segment ℝ (projXY (W_pt s')) (projXY Q')
      (segG ∩ conn ⊆ {projXY (W_pt s')}) ∧
      (m ≠ (if s'.val % 2 = 0 then 0 else 5) → Disjoint segG conn) := by
    intro s' m Q' hm hQ'
    dsimp only
    let q := q_of s'
    let L_q := Lq_of s'
    let f : ℝ × ℝ → ℝ := fun p => (p.1 - pStar.1) * q.1 + (p.2 - pStar.2) * q.2
    obtain ⟨_, hf_W, hf_verts⟩ := hGadFunc s'
    change f (projXY (W_pt s')) = C.ρ_out * L_q at hf_W
    have hf_aff : ∀ (a b : ℝ × ℝ) (t : ℝ),
        f ((1 - t) • a + t • b) = (1 - t) * f a + t * f b := by
      intro a b t
      dsimp only [f]
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have hf_Q' : C.ρ_out * L_q < f (projXY Q') := by
      let Δ : ℝ × ℝ := projXY (Q' - Q_star s')
      have hΔ_eq : projXY Q' - projXY (Q_star s') = Δ := (hproj_sub Q' (Q_star s')).symm
      have hf_exp : f (projXY Q') = L_q + (Δ.1 * q.1 + Δ.2 * q.2) := by
        have h1 : (projXY Q').1 - (projXY (Q_star s')).1 = Δ.1 := congrArg Prod.fst hΔ_eq
        have h2 : (projXY Q').2 - (projXY (Q_star s')).2 = Δ.2 := congrArg Prod.snd hΔ_eq
        dsimp only [f, L_q, Lq_of, q, q_of]
        simp only [Prod.fst_sub, Prod.snd_sub]
        rw [← h1, ← h2]
        ring
      have hΔ1 : |Δ.1| ≤ ‖Q' - Q_star s'‖ := hcoord0_le (Q' - Q_star s')
      have hΔ2 : |Δ.2| ≤ ‖Q' - Q_star s'‖ := hcoord1_le (Q' - Q_star s')
      have hneg1 : -(Δ.1 * q.1) ≤ |Δ.1| * |q.1| := by
        rw [← abs_mul]; exact neg_le_abs _
      have hneg2 : -(Δ.2 * q.2) ≤ |Δ.2| * |q.2| := by
        rw [← abs_mul]; exact neg_le_abs _
      have hsum_le : -(Δ.1 * q.1 + Δ.2 * q.2) ≤ ‖Q' - Q_star s'‖ * (|q.1| + |q.2| + 1) := by
        have hm1 : |Δ.1| * |q.1| ≤ ‖Q' - Q_star s'‖ * |q.1| :=
          mul_le_mul_of_nonneg_right hΔ1 (abs_nonneg _)
        have hm2 : |Δ.2| * |q.2| ≤ ‖Q' - Q_star s'‖ * |q.2| :=
          mul_le_mul_of_nonneg_right hΔ2 (abs_nonneg _)
        have hm3 : 0 ≤ ‖Q' - Q_star s'‖ := norm_nonneg _
        linarith
      have hdenom_pos : 0 < |q.1| + |q.2| + 1 := by positivity
      have hQ_Bf : ‖Q' - Q_star s'‖ < Bf s' := lt_of_lt_of_le hQ' (hε_Bf s')
      have hprod_lt : ‖Q' - Q_star s'‖ * (|q.1| + |q.2| + 1) < Bf s' * (|q.1| + |q.2| + 1) :=
        mul_lt_mul_of_pos_right hQ_Bf hdenom_pos
      have hBf_cancel : Bf s' * (|q.1| + |q.2| + 1) = L_q / 2 := by
        dsimp only [Bf, L_q, q]
        have hne : |q.1| + |q.2| + 1 ≠ 0 := ne_of_gt hdenom_pos
        field_simp [hne]
      have hLq_pos' : 0 < L_q := hLq_pos s'
      nlinarith [hρ_out_lt]
    have hf_vert_le : ∀ r < 7, f (projXY ((gadOf s').getD r 0)) ≤ C.ρ_out * L_q := by
      intro r hr
      let m_end : ℕ := if s'.val % 2 = 0 then 0 else 6
      have hv := hf_verts r hr
      change (if r = m_end then
        (gadOf s').getD r 0 = W_pt s'
      else
        f (projXY ((gadOf s').getD r 0)) < C.ρ_out * L_q) at hv
      split at hv
      · rw [hv, hf_W]
      · exact le_of_lt hv
    refine ⟨?_, ?_⟩
    · intro z ⟨hzG, hzC⟩
      rw [Set.mem_singleton_iff]
      rw [segment_eq_image ℝ] at hzG hzC
      rcases hzG with ⟨α, ⟨hα0, hα1⟩, hα_eq⟩
      rcases hzC with ⟨θ, ⟨hθ0, hθ1⟩, hθ_eq⟩
      have hfA : f (projXY ((gadOf s').getD m 0)) ≤ C.ρ_out * L_q := hf_vert_le m (by omega)
      have hfB : f (projXY ((gadOf s').getD (m + 1) 0)) ≤ C.ρ_out * L_q := hf_vert_le (m + 1) (by omega)
      have hfz_le : f z ≤ C.ρ_out * L_q := by
        rw [← hα_eq, hf_aff]
        nlinarith
      have hfz_eq : f z = (1 - θ) * (C.ρ_out * L_q) + θ * f (projXY Q') := by
        rw [← hθ_eq, hf_aff, hf_W]
      have hθ_zero : θ = 0 := by nlinarith
      rw [← hθ_eq, hθ_zero]
      simp
    · intro hm_ne
      rw [Set.disjoint_left]
      intro z hzG hzC
      let m_end : ℕ := if s'.val % 2 = 0 then 0 else 6
      have hm_end : m ≠ m_end := by
        dsimp only [m_end]; split_ifs at hm_ne ⊢ <;> omega
      have hm1_end : m + 1 ≠ m_end := by
        dsimp only [m_end]; split_ifs at hm_ne ⊢ <;> omega
      have hv0_lt : f (projXY ((gadOf s').getD m 0)) < C.ρ_out * L_q := by
        have hv0 := hf_verts m (by omega)
        change (if m = m_end then _ else f (projXY ((gadOf s').getD m 0)) < C.ρ_out * L_q) at hv0
        split at hv0
        · contradiction
        · exact hv0
      have hv1_lt : f (projXY ((gadOf s').getD (m + 1) 0)) < C.ρ_out * L_q := by
        have hv1 := hf_verts (m + 1) (by omega)
        change (if m + 1 = m_end then _ else f (projXY ((gadOf s').getD (m + 1) 0)) < C.ρ_out * L_q) at hv1
        split at hv1
        · contradiction
        · exact hv1
      rw [segment_eq_image ℝ] at hzG hzC
      rcases hzG with ⟨α, ⟨hα0, hα1⟩, hα_eq⟩
      rcases hzC with ⟨θ, ⟨hθ0, hθ1⟩, hθ_eq⟩
      have hfz_lt : f z < C.ρ_out * L_q := by
        rw [← hα_eq, hf_aff]
        rcases eq_or_lt_of_le hα0 with rfl | hα_pos
        · linarith
        · nlinarith
      have hfz_ge : C.ρ_out * L_q ≤ f z := by
        rw [← hθ_eq, hf_aff, hf_W]
        nlinarith
      linarith

  
  have hgetD_map : ∀ {α β : Type} (L : List α) (g : α → β) (d₁ : α) (d₂ : β) (i : ℕ),
      i < L.length → (L.map g).getD i d₂ = g (L.getD i d₁) := by
    intro α β L g d₁ d₂ i hi
    have hi_map : i < (L.map g).length := by rw [List.length_map]; exact hi
    rw [List.getD_eq_getElem _ d₂ hi_map, List.getD_eq_getElem _ d₁ hi, List.getElem_map]

  have hgetD_append_left : ∀ {α : Type} (A B : List α) (d : α) (i : ℕ),
      i < A.length → (A ++ B).getD i d = A.getD i d := by
    intro α A B d i hi
    have hi_ab : i < (A ++ B).length := by rw [List.length_append]; omega
    rw [List.getD_eq_getElem _ d hi_ab, List.getD_eq_getElem _ d hi, List.getElem_append_left hi]

  have hgetD_append_right : ∀ {α : Type} (A B : List α) (d : α) (i : ℕ),
      A.length ≤ i → i < A.length + B.length → (A ++ B).getD i d = B.getD (i - A.length) d := by
    intro α A B d i hle hlt
    have hi_ab : i < (A ++ B).length := by rw [List.length_append]; exact hlt
    have hi_b : i - A.length < B.length := by omega
    rw [List.getD_eq_getElem _ d hi_ab, List.getD_eq_getElem _ d hi_b, List.getElem_append_right hle]

  have hgOut_eq : ∀ j : Fin k, gadOf ⟨2 * j.val + 1, by omega⟩ = outLeg j := by
    intro j
    dsimp only [gadOf]
    split
    · omega
    · congr 1
      apply Fin.ext
      dsimp only
      omega

  have hgIn_eq : ∀ j : Fin k, gadOf ⟨2 * (C.nextIn j).val, by omega⟩ = inLeg (C.nextIn j) := by
    intro j
    dsimp only [gadOf]
    split
    · congr 1
      apply Fin.ext
      dsimp only
      omega
    · omega

  
  refine ⟨ε_zone, hε_pos, ?_⟩
  intro extRegPts bgRegPolys hExt hBgLen hBg
  unfold CurledZoneIsolation
  dsimp only

  have hExtQ_out : ∀ j : Fin k,
      ‖(extRegPts j).getD 0 0 - Q_star ⟨2 * j.val + 1, by omega⟩‖ < ε_zone := by
    intro j
    have hm2 : 2 ≤ (C.extChains j).length := (hExtCh j).1
    have h0_lt : 0 < (C.extChains j).length := by omega
    have h0_base : ((C.extChains j).map (plLevelPt X tStar)).getD 0 0 =
        Q_star ⟨2 * j.val + 1, by omega⟩ := by
      rw [hgetD_map (C.extChains j) (plLevelPt X tStar) (0, 0) 0 0 h0_lt, (hExtCh j).2.1]
    have hpert := (hExt j).2 0 h0_lt
    rwa [h0_base] at hpert

  have hExtQ_in : ∀ j : Fin k,
      ‖(extRegPts j).getD ((extRegPts j).length - 1) 0 -
        Q_star ⟨2 * (C.nextIn j).val, by omega⟩‖ < ε_zone := by
    intro j
    have hlen_eq : (extRegPts j).length = (C.extChains j).length := (hExt j).1
    have hm2 : 2 ≤ (C.extChains j).length := (hExtCh j).1
    have hlast_lt : (C.extChains j).length - 1 < (C.extChains j).length := by omega
    have hlast_base :
        ((C.extChains j).map (plLevelPt X tStar)).getD ((C.extChains j).length - 1) 0 =
          Q_star ⟨2 * (C.nextIn j).val, by omega⟩ := by
      rw [hgetD_map (C.extChains j) (plLevelPt X tStar) (0, 0) 0 _ hlast_lt, (hExtCh j).2.2]
    have hpert := (hExt j).2 ((C.extChains j).length - 1) hlast_lt
    rw [hlast_base, ← hlen_eq] at hpert
    exact hpert

  have hExtSegPert : ∀ (j : Fin k) (r : ℕ), r + 1 < (C.extChains j).length →
      ∀ x ∈ segment ℝ (projXY ((extRegPts j).getD r 0)) (projXY ((extRegPts j).getD (r + 1) 0)),
        3 * C.r_ext < polarRadius (x - pStar) ∧ x ∉ Metric.closedBall pStar r_mid := by
    intro j r hr x hx
    have hr0 : r < (C.extChains j).length := by omega
    have hr1 : r + 1 < (C.extChains j).length := hr
    have hA_eq : ((C.extChains j).map (plLevelPt X tStar)).getD r 0 =
        plLevelPt X tStar ((C.extChains j).getD r (0, 0)) :=
      hgetD_map (C.extChains j) (plLevelPt X tStar) (0, 0) 0 r hr0
    have hB_eq : ((C.extChains j).map (plLevelPt X tStar)).getD (r + 1) 0 =
        plLevelPt X tStar ((C.extChains j).getD (r + 1) (0, 0)) :=
      hgetD_map (C.extChains j) (plLevelPt X tStar) (0, 0) 0 (r + 1) hr1
    have hA_pert : ‖(extRegPts j).getD r 0 - plLevelPt X tStar ((C.extChains j).getD r (0, 0))‖ < ε_zone := by
      have h := (hExt j).2 r hr0
      rwa [hA_eq] at h
    have hB_pert : ‖(extRegPts j).getD (r + 1) 0 - plLevelPt X tStar ((C.extChains j).getD (r + 1) (0, 0))‖ < ε_zone := by
      have h := (hExt j).2 (r + 1) hr1
      rwa [hB_eq] at h
    exact hSegPert _ _ _ _ (hExtSeg j r hr) hA_pert hB_pert x hx

  have hBgSegPert : ∀ P ∈ bgRegPolys, ∀ idx < P.length,
      ∀ x ∈ segment ℝ (projXY (P.getD idx 0)) (projXY (P.getD ((idx + 1) % P.length) 0)),
        3 * C.r_ext < polarRadius (x - pStar) ∧ x ∉ Metric.closedBall pStar r_mid := by
    intro P hP idx hidx x hx
    rw [List.mem_iff_getElem] at hP
    rcases hP with ⟨c, hc_reg, rfl⟩
    have hc : c < C.bgCycles.length := hBgLen ▸ hc_reg
    let P := bgRegPolys[c]'hc_reg
    let cyc := C.bgCycles[c]'hc
    have hP_getD : bgRegPolys.getD c [] = P := List.getD_eq_getElem bgRegPolys [] hc_reg
    have hcyc_getD : C.bgCycles.getD c [] = cyc := List.getD_eq_getElem C.bgCycles [] hc
    have hlen_eq : P.length = cyc.length := by
      have h := (hBg c hc).1
      rwa [hP_getD, hcyc_getD] at h
    have hidx_cyc : idx < cyc.length := hlen_eq ▸ hidx
    let idx' := (idx + 1) % cyc.length
    have hidx'_cyc : idx' < cyc.length := Nat.mod_lt _ (Nat.zero_lt_of_lt hidx_cyc)
    have hbase_c : (C.bgCycles.map (fun cyc => cyc.map (plLevelPt X tStar))).getD c [] =
        cyc.map (plLevelPt X tStar) := by
      rw [hgetD_map C.bgCycles (fun cyc => cyc.map (plLevelPt X tStar)) [] [] c hc, hcyc_getD]
    have hA_pert : ‖P.getD idx 0 - plLevelPt X tStar (cyc.getD idx (0, 0))‖ < ε_zone := by
      have h := (hBg c hc).2 idx (by rwa [hcyc_getD])
      rwa [hP_getD, hbase_c, hgetD_map cyc (plLevelPt X tStar) (0, 0) 0 idx hidx_cyc] at h
    have hB_pert : ‖P.getD idx' 0 - plLevelPt X tStar (cyc.getD idx' (0, 0))‖ < ε_zone := by
      have h := (hBg c hc).2 idx' (by rwa [hcyc_getD])
      rwa [hP_getD, hbase_c, hgetD_map cyc (plLevelPt X tStar) (0, 0) 0 idx' hidx'_cyc] at h
    have hx' : x ∈ segment ℝ (projXY (P.getD idx 0)) (projXY (P.getD idx' 0)) := by
      dsimp only [idx']
      rwa [← hlen_eq]
    exact hSegPert _ _ _ _ (hBgSeg cyc (List.getElem_mem hc) idx hidx_cyc) hA_pert hB_pert x hx'

  refine ⟨hδ_in, fun j => (hExt j).1, hBgLen, fun idx hidx => (hBg idx hidx).1, ?_, ?_, ?_⟩
  · 
    intro j idx hidx_lt
    let s_out : Fin (2 * k) := ⟨2 * j.val + 1, by omega⟩
    let s_in : Fin (2 * k) := ⟨2 * (C.nextIn j).val, by omega⟩
    let m_j : ℕ := (C.extChains j).length
    have hm_j_ge2 : 2 ≤ m_j := (hExtCh j).1
    have hex_len : (extRegPts j).length = m_j := (hExt j).1
    have hout_len : (outLeg j).length = 7 := by
      rw [← hgOut_eq j]; exact (hGadLenEnd s_out).1
    have hin_len : (inLeg (C.nextIn j)).length = 7 := by
      rw [← hgIn_eq j]; exact (hGadLenEnd s_in).1
    let strand := outLeg j ++ extRegPts j ++ inLeg (C.nextIn j)
    have hstrand_len : strand.length = m_j + 14 := by
      dsimp only [strand]
      rw [List.length_append, List.length_append, hout_len, hex_len, hin_len]
      omega
    have hget_left : ∀ i < 7, strand.getD i 0 = (gadOf s_out).getD i 0 := by
      intro i hi
      dsimp only [strand]
      have hi1 : i < (outLeg j ++ extRegPts j).length := by
        rw [List.length_append, hout_len]; omega
      rw [hgetD_append_left _ _ 0 i hi1,
        hgetD_append_left _ _ 0 i (by rw [hout_len]; exact hi), hgOut_eq j]
    have hget_mid : ∀ i, 7 ≤ i → i < 7 + m_j → strand.getD i 0 = (extRegPts j).getD (i - 7) 0 := by
      intro i hlo hhi
      dsimp only [strand]
      have hi1 : i < (outLeg j ++ extRegPts j).length := by
        rw [List.length_append, hout_len, hex_len]; omega
      rw [hgetD_append_left _ _ 0 i hi1,
        hgetD_append_right _ _ 0 i (by rw [hout_len]; exact hlo) (by rw [hout_len, hex_len]; exact hhi),
        hout_len]
    have hget_right : ∀ i, 7 + m_j ≤ i → i < 14 + m_j →
        strand.getD i 0 = (gadOf s_in).getD (i - (7 + m_j)) 0 := by
      intro i hlo hhi
      dsimp only [strand]
      have hlen1 : (outLeg j ++ extRegPts j).length = 7 + m_j := by
        rw [List.length_append, hout_len, hex_len]
      rw [hgetD_append_right _ _ 0 i (by rw [hlen1]; exact hlo)
            (by rw [hlen1, hin_len]; omega),
          hlen1, hgIn_eq j]
    change idx + 1 < strand.length at hidx_lt
    rw [hstrand_len] at hidx_lt
    refine ⟨?_, ?_, ?_⟩
    · 
      intro hidx0 x hx
      subst hidx0
      change x ∈ segment ℝ (projXY (strand.getD 0 0)) (projXY (strand.getD 1 0)) at hx
      rw [hget_left 0 (by omega), hget_left 1 (by omega)] at hx
      have hb0 := (hGadBall s_out).1
      change ∀ x ∈ segment ℝ
          (projXY ((gadOf s_out).getD (if s_out.val % 2 = 0 then 5 else 0) 0))
          (projXY ((gadOf s_out).getD (if s_out.val % 2 = 0 then 6 else 1) 0)),
        x ∈ segment ℝ (projXY (W_pt s_out)) (projXY (Z_pt s_out)) at hb0
      have hif0 : (if s_out.val % 2 = 0 then 5 else 0) = 0 := by dsimp [s_out]; split <;> omega
      have hif1 : (if s_out.val % 2 = 0 then 6 else 1) = 1 := by dsimp [s_out]; split <;> omega
      rw [hif0, hif1] at hb0
      rw [segment_symm ℝ]
      exact hb0 x hx
    · 
      intro hidx_end x hx
      change idx = strand.length - 2 at hidx_end
      rw [hstrand_len] at hidx_end
      change x ∈ segment ℝ (projXY (strand.getD idx 0)) (projXY (strand.getD (idx + 1) 0)) at hx
      rw [hget_right idx (by omega) (by omega),
          hget_right (idx + 1) (by omega) (by omega)] at hx
      have h5 : idx - (7 + m_j) = 5 := by omega
      have h6 : (idx + 1) - (7 + m_j) = 6 := by omega
      rw [h5, h6] at hx
      have hb5 := (hGadBall s_in).1
      change ∀ x ∈ segment ℝ
          (projXY ((gadOf s_in).getD (if s_in.val % 2 = 0 then 5 else 0) 0))
          (projXY ((gadOf s_in).getD (if s_in.val % 2 = 0 then 6 else 1) 0)),
        x ∈ segment ℝ (projXY (W_pt s_in)) (projXY (Z_pt s_in)) at hb5
      have hif5 : (if s_in.val % 2 = 0 then 5 else 0) = 5 := by dsimp [s_in]; split <;> omega
      have hif6 : (if s_in.val % 2 = 0 then 6 else 1) = 6 := by dsimp [s_in]; split <;> omega
      rw [hif5, hif6] at hb5
      exact hb5 x hx
    · 
      intro hne0 hne_end x hx
      change idx ≠ strand.length - 2 at hne_end
      rw [hstrand_len] at hne_end
      change x ∈ segment ℝ (projXY (strand.getD idx 0)) (projXY (strand.getD (idx + 1) 0)) at hx
      by_cases h1 : idx ≤ 5
      · rw [hget_left idx (by omega), hget_left (idx + 1) (by omega)] at hx
        have hb := (hGadBall s_out).2.1 idx (by omega)
        change idx ≠ (if s_out.val % 2 = 0 then 5 else 0) →
          ∀ x ∈ segment ℝ (projXY ((gadOf s_out).getD idx 0)) (projXY ((gadOf s_out).getD (idx + 1) 0)),
            r_mid < dist x pStar at hb
        have hif0 : (if s_out.val % 2 = 0 then 5 else 0) = 0 := by dsimp [s_out]; split <;> omega
        rw [hif0] at hb
        have hgt : r_mid < dist x pStar := hb hne0 x hx
        rw [Metric.mem_closedBall]
        exact not_le_of_gt hgt
      · by_cases h2 : idx = 6
        · subst h2
          rw [hget_left 6 (by omega), hget_mid 7 (by omega) (by omega)] at hx
          have hW_out : (gadOf s_out).getD 6 0 = W_pt s_out := by
            have hend := (hGadLenEnd s_out).2
            change if s_out.val % 2 = 0 then
              (gadOf s_out).getD 0 0 = W_pt s_out ∧ (gadOf s_out).getD 6 0 = Z_pt s_out
            else
              (gadOf s_out).getD 0 0 = Z_pt s_out ∧ (gadOf s_out).getD 6 0 = W_pt s_out at hend
            split at hend
            · dsimp [s_out] at *; omega
            · exact hend.2
          rw [hW_out] at hx
          exact hConnBall s_out ((extRegPts j).getD 0 0) (hExtQ_out j) x hx
        · by_cases h3 : idx + 1 < 7 + m_j
          · rw [hget_mid idx (by omega) (by omega),
                hget_mid (idx + 1) (by omega) h3] at hx
            have hnext : idx + 1 - 7 = (idx - 7) + 1 := by omega
            rw [hnext] at hx
            exact (hExtSegPert j (idx - 7) (by omega) x hx).2
          · by_cases h4 : idx = 6 + m_j
            · rw [hget_mid idx (by omega) (by omega),
                  hget_right (idx + 1) (by omega) (by omega)] at hx
              have hsub1 : idx - 7 = m_j - 1 := by omega
              have hsub2 : (idx + 1) - (7 + m_j) = 0 := by omega
              have hW_in : (gadOf s_in).getD 0 0 = W_pt s_in := by
                have hend := (hGadLenEnd s_in).2
                change if s_in.val % 2 = 0 then
                  (gadOf s_in).getD 0 0 = W_pt s_in ∧ (gadOf s_in).getD 6 0 = Z_pt s_in
                else
                  (gadOf s_in).getD 0 0 = Z_pt s_in ∧ (gadOf s_in).getD 6 0 = W_pt s_in at hend
                split at hend
                · exact hend.1
                · dsimp [s_in] at *; omega
              rw [hsub1, hsub2, hW_in, ← hex_len, segment_symm ℝ] at hx
              exact hConnBall s_in ((extRegPts j).getD ((extRegPts j).length - 1) 0) (hExtQ_in j) x hx
            · rw [hget_right idx (by omega) (by omega),
                  hget_right (idx + 1) (by omega) (by omega)] at hx
              let m := idx - (7 + m_j)
              have hm_eq : idx - (7 + m_j) = m := rfl
              have hm_next : (idx + 1) - (7 + m_j) = m + 1 := by omega
              rw [hm_eq, hm_next] at hx
              have hb := (hGadBall s_in).2.1 m (by omega)
              change m ≠ (if s_in.val % 2 = 0 then 5 else 0) →
                ∀ x ∈ segment ℝ (projXY ((gadOf s_in).getD m 0)) (projXY ((gadOf s_in).getD (m + 1) 0)),
                  r_mid < dist x pStar at hb
              have hif5 : (if s_in.val % 2 = 0 then 5 else 0) = 5 := by dsimp [s_in]; split <;> omega
              rw [hif5] at hb
              have hgt : r_mid < dist x pStar := hb (by omega) x hx
              rw [Metric.mem_closedBall]
              exact not_le_of_gt hgt
  · 
    intro P hP idx hidx x hx
    exact (hBgSegPert P hP idx hidx x hx).2
  · 
    intro s m hm
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · 
      intro s' m' hs' hm'
      exact (hGadDisj s s' (Ne.symm hs')).1 m hm m' hm'
    · 
      intro P hP idx hidx
      rw [Set.disjoint_left]
      intro z hzG hzBg
      have h1 : polarRadius (z - pStar) ≤ C.r_ext := (hGadTube s m hm z hzG).1
      have h2 : 3 * C.r_ext < polarRadius (z - pStar) := (hBgSegPert P hP idx hidx z hzBg).1
      linarith
    · 
      intro j idx hidx
      rw [Set.disjoint_left]
      intro z hzG hzExt
      have hr : idx + 1 < (C.extChains j).length := by rwa [← (hExt j).1]
      have h1 : polarRadius (z - pStar) ≤ C.r_ext := (hGadTube s m hm z hzG).1
      have h2 : 3 * C.r_ext < polarRadius (z - pStar) := (hExtSegPert j idx hr z hzExt).1
      linarith
    · 
      intro j
      let s_out : Fin (2 * k) := ⟨2 * j.val + 1, by omega⟩
      change if s.val = 2 * j.val + 1 ∧ m = 5 then
        segment ℝ (projXY ((gadOf s).getD m 0)) (projXY ((gadOf s).getD (m + 1) 0)) ∩
          segment ℝ (projXY (W_pt s_out)) (projXY ((extRegPts j).getD 0 0)) ⊆
        {projXY (W_pt s_out)}
      else
        Disjoint
          (segment ℝ (projXY ((gadOf s).getD m 0)) (projXY ((gadOf s).getD (m + 1) 0)))
          (segment ℝ (projXY (W_pt s_out)) (projXY ((extRegPts j).getD 0 0)))
      split
      · next hcond =>
        rcases hcond with ⟨hs_val, rfl⟩
        have hs_eq : s = s_out := Fin.ext hs_val
        subst hs_eq
        exact (hConnSame s_out 5 ((extRegPts j).getD 0 0) (by omega) (hExtQ_out j)).1
      · next hcond =>
        by_cases hs_eq : s = s_out
        · subst hs_eq
          have hm_ne5 : m ≠ 5 := fun hm5 => hcond ⟨rfl, hm5⟩
          have hsame := (hConnSame s_out m ((extRegPts j).getD 0 0) hm (hExtQ_out j)).2
          have hif5 : (if s_out.val % 2 = 0 then 0 else 5) = 5 := by dsimp [s_out]; split <;> omega
          rw [hif5] at hsame
          exact hsame hm_ne5
        · exact hConnDisjNe s s_out m ((extRegPts j).getD 0 0) hs_eq hm (hExtQ_out j)
    · 
      intro j
      let s_in : Fin (2 * k) := ⟨2 * (C.nextIn j).val, by omega⟩
      let Q'_in : R3 := (extRegPts j).getD ((extRegPts j).length - 1) 0
      change if s.val = 2 * (C.nextIn j).val ∧ m = 0 then
        segment ℝ (projXY ((gadOf s).getD m 0)) (projXY ((gadOf s).getD (m + 1) 0)) ∩
          segment ℝ (projXY Q'_in) (projXY (W_pt s_in)) ⊆
        {projXY (W_pt s_in)}
      else
        Disjoint
          (segment ℝ (projXY ((gadOf s).getD m 0)) (projXY ((gadOf s).getD (m + 1) 0)))
          (segment ℝ (projXY Q'_in) (projXY (W_pt s_in)))
      rw [segment_symm ℝ (projXY Q'_in) (projXY (W_pt s_in))]
      split
      · next hcond =>
        rcases hcond with ⟨hs_val, rfl⟩
        have hs_eq : s = s_in := Fin.ext hs_val
        subst hs_eq
        exact (hConnSame s_in 0 Q'_in (by omega) (hExtQ_in j)).1
      · next hcond =>
        by_cases hs_eq : s = s_in
        · subst hs_eq
          have hm_ne0 : m ≠ 0 := fun hm0 => hcond ⟨rfl, hm0⟩
          have hsame := (hConnSame s_in m Q'_in hm (hExtQ_in j)).2
          have hif0 : (if s_in.val % 2 = 0 then 0 else 5) = 0 := by dsimp [s_in]; split <;> omega
          rw [hif0] at hsame
          exact hsame hm_ne0
        · exact hConnDisjNe s s_in m Q'_in hs_eq hm (hExtQ_in j)


theorem single_pass_keep_regularization_and_zones (R : ℕ) (X : ℕ → R3 × ℝ) (v₀ k : ℕ)
    (C : StarCollarData R X v₀ k)
    (hValidC : ValidStarCollarData R X v₀ k C)
    (hCurl : LegCurlGadgetSpec)
    (hRegKeep : ∀ (polys : List (List R3)) (ε : ℝ) (keep : ℕ → ℕ → Bool),
      IsEmbeddedPolygonalLink polys →
      0 < ε →
      (∀ i₁ : Fin polys.length, ∀ k₁ : Fin (polys[i₁.val]'i₁.isLt).length,
        keep i₁.val k₁.val = true →
        ∀ i₂ : Fin polys.length, ∀ k₂ : Fin (polys[i₂.val]'i₂.isLt).length,
          keep i₂.val k₂.val = true →
          projXY ((polys[i₁.val]'i₁.isLt)[k₁.val]'k₁.isLt) =
            projXY ((polys[i₂.val]'i₂.isLt)[k₂.val]'k₂.isLt) →
          i₁ = i₂ ∧ k₁.val = k₂.val) →
      (∀ i₁ : Fin polys.length, ∀ k₁ : Fin (polys[i₁.val]'i₁.isLt).length,
        keep i₁.val k₁.val = true →
        ∀ i₂ : Fin polys.length, ∀ k₂ : Fin (polys[i₂.val]'i₂.isLt).length,
          keep i₂.val k₂.val = true →
          keep i₂.val ((k₂.val + 1) % (polys[i₂.val]'i₂.isLt).length) = true →
          ∀ s₂ ∈ Set.Ico (k₂.val : ℝ) ((k₂.val : ℝ) + 1),
            projXY ((polys[i₁.val]'i₁.isLt)[k₁.val]'k₁.isLt) =
              projXY (plCurve (polys[i₂.val]'i₂.isLt) s₂) →
            i₁ = i₂ ∧ s₂ = (k₁.val : ℝ)) →
      (∀ i₁ i₂ : Fin polys.length,
        ∀ k₁ : Fin (polys[i₁.val]'i₁.isLt).length,
        ∀ k₂ : Fin (polys[i₂.val]'i₂.isLt).length,
        keep i₁.val k₁.val = true →
        keep i₁.val ((k₁.val + 1) % (polys[i₁.val]'i₁.isLt).length) = true →
        keep i₂.val k₂.val = true →
        keep i₂.val ((k₂.val + 1) % (polys[i₂.val]'i₂.isLt).length) = true →
        ∀ s₁ ∈ Set.Ioo (k₁.val : ℝ) ((k₁.val : ℝ) + 1),
        ∀ s₂ ∈ Set.Ioo (k₂.val : ℝ) ((k₂.val : ℝ) + 1),
          (i₁.val, s₁) ≠ (i₂.val, s₂) →
          projXY (plCurve (polys[i₁.val]'i₁.isLt) s₁) =
            projXY (plCurve (polys[i₂.val]'i₂.isLt) s₂) →
          let P₁ := polys[i₁.val]'i₁.isLt
          let P₂ := polys[i₂.val]'i₂.isLt
          let d₁ := projXY (P₁[(k₁.val + 1) % P₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₁.isLt))) -
                    projXY (P₁[k₁.val]'k₁.isLt)
          let d₂ := projXY (P₂[(k₂.val + 1) % P₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₂.isLt))) -
                    projXY (P₂[k₂.val]'k₂.isLt)
          d₁.1 * d₂.2 - d₁.2 * d₂.1 ≠ 0 ∧
          ∀ i₃ : Fin polys.length, ∀ k₃ : Fin (polys[i₃.val]'i₃.isLt).length,
            keep i₃.val k₃.val = true →
            keep i₃.val ((k₃.val + 1) % (polys[i₃.val]'i₃.isLt).length) = true →
            ∀ s₃ ∈ Set.Ico (k₃.val : ℝ) ((k₃.val : ℝ) + 1),
              projXY (plCurve (polys[i₃.val]'i₃.isLt) s₃) = projXY (plCurve P₁ s₁) →
              (i₃ = i₁ ∧ s₃ = s₁) ∨ (i₃ = i₂ ∧ s₃ = s₂)) →
      ∃ polys_reg : List (List R3),
        polys_reg.length = polys.length ∧
        (∀ c < polys.length, (polys_reg.getD c []).length = (polys.getD c []).length) ∧
        (∀ c < polys.length, ∀ k < (polys.getD c []).length,
          ‖(polys_reg.getD c []).getD k 0 - (polys.getD c []).getD k 0‖ < ε) ∧
        (∀ c < polys.length, ∀ k < (polys.getD c []).length,
          keep c k = true → (polys_reg.getD c []).getD k 0 = (polys.getD c []).getD k 0) ∧
        IsRegularPolygonalLink polys_reg ∧ PLLinkIsotopic polys polys_reg)
    (orb_m : List (List (Fin k)))
    (hOrb_m_cyc : ∀ L ∈ orb_m, 1 ≤ L.length ∧ L.Nodup ∧
      ∀ idx < L.length,
        L.getD ((idx + 1) % L.length) ⟨0, Nat.pos_of_ne_zero (by cases C.hk <;> omega)⟩ =
          C.nextIn (L.getD idx ⟨0, Nat.pos_of_ne_zero (by cases C.hk <;> omega)⟩))
    (hOrb_m_uniq : ∀ j : Fin k, ∃! c : Fin orb_m.length, j ∈ orb_m[c.val]'c.isLt)
    (d_sep : ℝ)
    (hStarGP : StarInnerAndRayGeometry R X v₀ k C d_sep)
    (δ_curl ε_target : ℝ)
    (hδ_in : δ_curl ∈ Set.Ioo (0 : ℝ) (1 / 8))
    (hε_pos : 0 < ε_target)
    (hδ_small :
      let VStar := (X v₀).1
      let Q_star := fun s : Fin (2 * k) => plLevelPt X (X v₀).2 (C.bdyEdges s)
      let W_pt := fun s : Fin (2 * k) => (1 - C.ρ_out) • VStar + C.ρ_out • Q_star s
      let Z_pt := fun s : Fin (2 * k) => (1 - C.ρ_in) • VStar + C.ρ_in • Q_star s
      ∀ s : Fin (2 * k),
        3 * δ_curl * dist (projXY (W_pt s)) (projXY (Z_pt s)) <
          min ((C.ρ_out * C.r_ext) / 5) (min (C.r_ext / 8) (d_sep / 3)))
    (hEmbLowPre :
      let hk_pos := Nat.pos_of_ne_zero (by cases C.hk <;> omega)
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
      IsEmbeddedPolygonalLink
        (assembleCollarFrame j0 preStrand (fun j => (C.lowRuns j).map S_pt) bgBase orb_m)) :
    ∃ (extRegPts : Fin k → List R3) (bgRegPolys : List (List R3)),
      let hk_pos := Nat.pos_of_ne_zero (by cases C.hk <;> omega)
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
      let curledStrand := fun j : Fin k =>
        legCurlGadget (Z_pt ⟨2 * j.val + 1, by omega⟩) (W_pt ⟨2 * j.val + 1, by omega⟩) δ_curl ++
        extRegPts j ++
        legCurlGadget (W_pt ⟨2 * (C.nextIn j).val, by omega⟩) (Z_pt ⟨2 * (C.nextIn j).val, by omega⟩) δ_curl
      CurledZoneIsolation R X v₀ k C δ_curl extRegPts bgRegPolys ∧
      IsRegularPolygonalLink
        (assembleCollarFrame j0 curledStrand (fun j => (C.lowRuns j).map S_pt) bgRegPolys orb_m) ∧
      PLLinkIsotopic
        (assembleCollarFrame j0 preStrand (fun j => (C.lowRuns j).map S_pt) bgBase orb_m)
        (assembleCollarFrame j0 curledStrand (fun j => (C.lowRuns j).map S_pt) bgRegPolys orb_m) ∧
      (∀ (orbs : List (List (Fin k))) (chFn : Fin k → List R3),
        let A := assembleCollarFrame j0 preStrand chFn bgBase orbs
        let B := assembleCollarFrame j0 curledStrand chFn bgRegPolys orbs
        B.length = A.length ∧
        (∀ c < A.length, (B.getD c []).length = (A.getD c []).length) ∧
        (∀ c < A.length, ∀ idx < (A.getD c []).length,
          ‖(B.getD c []).getD idx 0 - (A.getD c []).getD idx 0‖ < ε_target)) :=
by
  have hk_pos : 0 < k := by cases C.hk <;> omega
  let j0 : Fin k := ⟨0, hk_pos⟩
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

  have hGad : CurlGadgetStaticZones R X v₀ k C d_sep δ_curl :=
    curl_gadget_static_zones R X v₀ k C hValidC hCurl d_sep δ_curl hStarGP hδ_in hδ_small

  obtain ⟨hAnat, hExtract⟩ :=
    collar_keep_anatomy_and_extraction R X v₀ k C hValidC orb_m hOrb_m_cyc hOrb_m_uniq δ_curl

  obtain ⟨hK1, hK2, hK3⟩ :=
    keep_mask_rel_regular_preconditions R X v₀ k C hValidC orb_m d_sep δ_curl hStarGP hGad hAnat

  obtain ⟨ε_zone, hε_zone_pos, hZoneOf⟩ :=
    perturbed_collar_zone_isolation R X v₀ k C hValidC d_sep δ_curl hStarGP hδ_in hGad

  let ε_reg : ℝ := min ε_target ε_zone
  have hε_reg_pos : 0 < ε_reg := lt_min hε_pos hε_zone_pos

  obtain ⟨polys_reg, hLen, hCLen, hDist, hKeepEq, hReg, hIso⟩ :=
    hRegKeep F_low_pre ε_reg keep hEmbLowPre hε_reg_pos hK1 hK2 hK3

  obtain ⟨extRegPts, bgRegPolys, hExt, hBgLen, hBg, hPolysEq, hMultiFrame⟩ :=
    hExtract polys_reg ε_reg hLen hCLen hDist hKeepEq

  have hZone : CurledZoneIsolation R X v₀ k C δ_curl extRegPts bgRegPolys :=
    hZoneOf extRegPts bgRegPolys
      (fun j => ⟨(hExt j).1, fun idx hidx => lt_of_lt_of_le ((hExt j).2 idx hidx) (min_le_right _ _)⟩)
      hBgLen
      (fun c hc => ⟨(hBg c hc).1, fun idx hidx => lt_of_lt_of_le ((hBg c hc).2 idx hidx) (min_le_right _ _)⟩)

  rw [hPolysEq] at hReg hIso
  exact ⟨extRegPts, bgRegPolys, hZone, hReg, hIso,
    hMultiFrame ε_target hε_pos (min_le_left ε_target ε_zone)⟩


theorem curled_zone_regularity_and_crossing_transfer (R : ℕ) (X : ℕ → R3 × ℝ) (v₀ k : ℕ)
    (C : StarCollarData R X v₀ k)
    (hValidC : ValidStarCollarData R X v₀ k C)
    (hCurl : LegCurlGadgetSpec)
    (orb_m : List (List (Fin k)))
    (hOrb_m_cyc : ∀ L ∈ orb_m, 1 ≤ L.length ∧ L.Nodup ∧
      ∀ idx < L.length,
        L.getD ((idx + 1) % L.length) ⟨0, Nat.pos_of_ne_zero (by cases C.hk <;> omega)⟩ =
          C.nextIn (L.getD idx ⟨0, Nat.pos_of_ne_zero (by cases C.hk <;> omega)⟩))
    (hOrb_m_uniq : ∀ j : Fin k, ∃! c : Fin orb_m.length, j ∈ orb_m[c.val]'c.isLt)
    (d_sep δ_curl : ℝ)
    (extRegPts : Fin k → List R3) (bgRegPolys : List (List R3))
    (hStarGP : StarInnerAndRayGeometry R X v₀ k C d_sep)
    (hZone : CurledZoneIsolation R X v₀ k C δ_curl extRegPts bgRegPolys)
    (hRegLow :
      let hk_pos := Nat.pos_of_ne_zero (by cases C.hk <;> omega)
      let j0 := (⟨0, hk_pos⟩ : Fin k)
      let VStar := (X v₀).1
      let W_pt := fun s : Fin (2 * k) =>
        (1 - C.ρ_out) • VStar + C.ρ_out • plLevelPt X (X v₀).2 (C.bdyEdges s)
      let Z_pt := fun s : Fin (2 * k) =>
        (1 - C.ρ_in) • VStar + C.ρ_in • plLevelPt X (X v₀).2 (C.bdyEdges s)
      let S_pt := fun u : ℕ => (1 - C.ρ_in / 2) • VStar + (C.ρ_in / 2) • (X u).1
      let curledStrand := fun j : Fin k =>
        legCurlGadget (Z_pt ⟨2 * j.val + 1, by omega⟩) (W_pt ⟨2 * j.val + 1, by omega⟩) δ_curl ++
        extRegPts j ++
        legCurlGadget (W_pt ⟨2 * (C.nextIn j).val, by omega⟩) (Z_pt ⟨2 * (C.nextIn j).val, by omega⟩) δ_curl
      IsRegularPolygonalLink
        (assembleCollarFrame j0 curledStrand (fun j => (C.lowRuns j).map S_pt) bgRegPolys orb_m))
    (hEmbAll :
      let hk_pos := Nat.pos_of_ne_zero (by cases C.hk <;> omega)
      let j0 := (⟨0, hk_pos⟩ : Fin k)
      let VStar := (X v₀).1
      let W_pt := fun s : Fin (2 * k) =>
        (1 - C.ρ_out) • VStar + C.ρ_out • plLevelPt X (X v₀).2 (C.bdyEdges s)
      let Z_pt := fun s : Fin (2 * k) =>
        (1 - C.ρ_in) • VStar + C.ρ_in • plLevelPt X (X v₀).2 (C.bdyEdges s)
      let S_pt := fun u : ℕ => (1 - C.ρ_in / 2) • VStar + (C.ρ_in / 2) • (X u).1
      let curledStrand := fun j : Fin k =>
        legCurlGadget (Z_pt ⟨2 * j.val + 1, by omega⟩) (W_pt ⟨2 * j.val + 1, by omega⟩) δ_curl ++
        extRegPts j ++
        legCurlGadget (W_pt ⟨2 * (C.nextIn j).val, by omega⟩) (Z_pt ⟨2 * (C.nextIn j).val, by omega⟩) δ_curl
      ∀ (orbs : List (List (Fin k))) (chFn : Fin k → List R3) (inOf : Fin k → Fin k),
        Function.Bijective inOf →
        (∀ L ∈ orbs, 1 ≤ L.length ∧ L.Nodup ∧
          ∀ idx < L.length, inOf (L.getD ((idx + 1) % L.length) j0) = C.nextIn (L.getD idx j0)) →
        (∀ j : Fin k, ∃! c : Fin orbs.length, j ∈ orbs[c.val]'c.isLt) →
        ((∀ j : Fin k, inOf j = j ∧ chFn j = (C.lowRuns j).map S_pt) ∨
         (∀ j : Fin k, inOf j = ⟨(j.val + 1) % k, Nat.mod_lt _ hk_pos⟩ ∧
           chFn j = ((C.highRuns j).reverse).map S_pt) ∨
         (k = 3 ∧
           inOf ⟨1 % k, Nat.mod_lt _ hk_pos⟩ = j0 ∧
           chFn ⟨1 % k, Nat.mod_lt _ hk_pos⟩ = [VStar] ∧
           inOf j0 = ⟨1 % k, Nat.mod_lt _ hk_pos⟩ ∧
           chFn j0 = ((C.highRuns j0).reverse).map S_pt ∧
           inOf ⟨2 % k, Nat.mod_lt _ hk_pos⟩ = ⟨2 % k, Nat.mod_lt _ hk_pos⟩ ∧
           chFn ⟨2 % k, Nat.mod_lt _ hk_pos⟩ = (C.lowRuns ⟨2 % k, Nat.mod_lt _ hk_pos⟩).map S_pt)) →
        IsEmbeddedPolygonalLink (assembleCollarFrame j0 curledStrand chFn bgRegPolys orbs)) :
    ValidCurledCollarData R X v₀ k C δ_curl extRegPts bgRegPolys :=
by
  let IsChartDef := fun {k_c : ℕ} (nextIn : Equiv.Perm (Fin k_c))
      (curledStrand chFn : Fin k_c → List R3)
      (bgRegPolys : List (List R3))
      (Z_in Z_out : Fin k_c → R3)
      (inOf : Fin k_c → Fin k_c)
      (polys : List (List R3)) (numStar : ℕ) (tagOf : ℕ → ℕ → ℕ × ℕ × ℕ) =>
    let chChain := fun j : Fin k_c => [Z_in (inOf j)] ++ chFn j ++ [Z_out j]
    polys.length = numStar + bgRegPolys.length ∧
    (∀ c₁ < polys.length, ∀ v₁ < (polys.getD c₁ []).length,
      ∀ c₂ < polys.length, ∀ v₂ < (polys.getD c₂ []).length,
        tagOf c₁ v₁ = tagOf c₂ v₂ → c₁ = c₂ ∧ v₁ = v₂) ∧
    (∀ b < bgRegPolys.length,
      polys.getD (numStar + b) [] = bgRegPolys.getD b [] ∧
      ∀ idx < (bgRegPolys.getD b []).length, tagOf (numStar + b) idx = (0, b, idx)) ∧
    (∀ j : Fin k_c, ∃ c < numStar, ∃ off : ℕ,
      off + (curledStrand j).length < (polys.getD c []).length ∧
      ∀ t < (curledStrand j).length, tagOf c (off + t) = (1, j.val, t)) ∧
    (∀ c < numStar, ∃ j : Fin k_c,
      (curledStrand j).length < (polys.getD c []).length ∧
      ∀ t < (curledStrand j).length, tagOf c t = (1, j.val, t)) ∧
    (∀ c < polys.length, ∀ v < (polys.getD c []).length,
      let P := polys.getD c []
      let A := P.getD v 0
      let B := P.getD ((v + 1) % P.length) 0
      (∃ b < bgRegPolys.length, ∃ idx < (bgRegPolys.getD b []).length,
        tagOf c v = (0, b, idx) ∧
        P = bgRegPolys.getD b [] ∧
        A = (bgRegPolys.getD b []).getD idx 0 ∧
        B = (bgRegPolys.getD b []).getD ((idx + 1) % (bgRegPolys.getD b []).length) 0) ∨
      (∃ j : Fin k_c, ∃ t < (curledStrand j).length,
        tagOf c v = (1, j.val, t) ∧
        A = (curledStrand j).getD t 0 ∧
        ((t + 1 < (curledStrand j).length ∧ B = (curledStrand j).getD (t + 1) 0) ∨
         (t + 1 = (curledStrand j).length ∧
           ∃ j' : Fin k_c, inOf j' = nextIn j ∧
             A = (chChain j').getD 0 0 ∧ B = (chChain j').getD 1 0))) ∨
      (∃ j' : Fin k_c, ∃ r : ℕ,
        1 ≤ r ∧ r ≤ (chFn j').length ∧
        tagOf c v = (2, j'.val, r) ∧
        A = (chChain j').getD r 0 ∧ B = (chChain j').getD (r + 1) 0))

  have hPartS3 : ∀ {k : ℕ} (hk_pos : 0 < k)
      (nextIn : Equiv.Perm (Fin k))
      (strand chFn : Fin k → List R3)
      (bg : List (List R3))
      (Z_in Z_out : Fin k → R3)
      (inOf : Fin k → Fin k)
      (orbs : List (List (Fin k))),
      (∀ j : Fin k,
        3 ≤ (strand j).length ∧
        (strand j).getD 0 0 = Z_out j ∧
        (strand j).getD ((strand j).length - 1) 0 = Z_in (nextIn j)) →
      (∀ j : Fin k, 1 ≤ (chFn j).length) →
      (∀ L ∈ orbs, 1 ≤ L.length ∧ L.Nodup ∧
        ∀ idx < L.length,
          inOf (L.getD ((idx + 1) % L.length) ⟨0, hk_pos⟩) =
            nextIn (L.getD idx ⟨0, hk_pos⟩)) →
      (∀ j : Fin k, ∃! c : Fin orbs.length, j ∈ orbs[c.val]'c.isLt) →
      ∃ tagOf : ℕ → ℕ → ℕ × ℕ × ℕ,
        IsChartDef nextIn strand chFn bg Z_in Z_out inOf
          (assembleCollarFrame ⟨0, hk_pos⟩ strand chFn bg orbs) orbs.length tagOf := by
    clear hValidC hCurl hOrb_m_cyc hOrb_m_uniq orb_m d_sep δ_curl extRegPts bgRegPolys
      hStarGP hZone hRegLow hEmbAll C R X v₀ k
    intro k hk_pos nextIn strand chFn bg Z_in Z_out inOf orbs hStrand hChLen hOrbsCyc hOrbsUniq
    let j0 : Fin k := ⟨0, hk_pos⟩
    let polys := assembleCollarFrame j0 strand chFn bg orbs
    let chChain := fun j : Fin k => [Z_in (inOf j)] ++ chFn j ++ [Z_out j]

    have hGetElemIdxEq : ∀ {α : Type} (xs : List α) {i₁ i₂ : ℕ} (h : i₁ = i₂)
        (h₁ : i₁ < xs.length) (h₂ : i₂ < xs.length), xs[i₁]'h₁ = xs[i₂]'h₂ := by
      intro α xs i₁ i₂ h _ _; subst h; rfl

    have hFlatMapLenEq : ∀ {α β γ : Type} (xs : List α) (f : α → List β) (g : α → List γ),
        (∀ a ∈ xs, (g a).length = (f a).length) → (xs.flatMap g).length = (xs.flatMap f).length := by
      intro α β γ xs f g hfg
      induction xs with
      | nil => simp
      | cons x tl ih =>
          simp only [List.flatMap_cons, List.length_append]
          rw [hfg x List.mem_cons_self, ih (fun a ha => hfg a (List.mem_cons_of_mem _ ha))]

    have hFlatMapDecomp : ∀ {α β : Type} (xs : List α) (f : α → List β) (v : ℕ),
        v < (xs.flatMap f).length →
        ∃ p : Fin xs.length, ∃ loc < (f (xs[p.val]'p.isLt)).length,
          v = ((xs.take p.val).flatMap f).length + loc := by
      intro α β xs f
      induction xs with
      | nil => intro v hv; simp at hv
      | cons x tl ih =>
          intro v hv
          simp only [List.flatMap_cons, List.length_append] at hv
          by_cases hlt : v < (f x).length
          · refine ⟨⟨0, by simp⟩, v, hlt, ?_⟩; simp
          · obtain ⟨p', loc, hloc, hv'⟩ := ih (v - (f x).length) (by omega)
            refine ⟨⟨p'.val + 1, by simp [p'.isLt]⟩, loc, ?_, ?_⟩
            · simpa using hloc
            · simp only [List.take_succ_cons, List.flatMap_cons, List.length_append]; omega

    have hFlatMapSlice : ∀ {α β : Type} (xs : List α) (f : α → List β) (p : Fin xs.length),
        xs.flatMap f =
          (xs.take p.val).flatMap f ++ f (xs[p.val]'p.isLt) ++ (xs.drop (p.val + 1)).flatMap f := by
      intro α β xs f p
      conv_lhs => rw [← List.take_append_drop p.val xs, List.drop_eq_getElem_cons p.isLt]
      rw [List.flatMap_append, List.flatMap_cons, ← List.append_assoc]

    have hFlatMapGet : ∀ {α β : Type} (xs : List α) (f : α → List β) (d : β)
        (p : Fin xs.length) (loc : ℕ),
        loc < (f (xs[p.val]'p.isLt)).length →
        ((xs.take p.val).flatMap f).length + loc < (xs.flatMap f).length ∧
        (xs.flatMap f).getD (((xs.take p.val).flatMap f).length + loc) d =
          (f (xs[p.val]'p.isLt)).getD loc d := by
      intro α β xs f d p loc hloc
      set A := (xs.take p.val).flatMap f
      set B := f (xs[p.val]'p.isLt)
      set C_tl := (xs.drop (p.val + 1)).flatMap f
      have hEq : xs.flatMap f = A ++ (B ++ C_tl) := by
        rw [hFlatMapSlice xs f p, List.append_assoc]
      have hlt : A.length + loc < (xs.flatMap f).length := by
        rw [hEq, List.length_append, List.length_append]; omega
      refine ⟨hlt, ?_⟩
      rw [List.getD_eq_getElem _ d hlt, List.getD_eq_getElem _ d hloc]
      have h1 : (xs.flatMap f)[A.length + loc]'hlt =
          (A ++ (B ++ C_tl))[A.length + loc]'(hEq ▸ hlt) := by congr 1
      rw [h1, List.getElem_append_right (Nat.le_add_right _ _)]
      simp only [Nat.add_sub_cancel_left]
      exact List.getElem_append_left hloc

    have hFlatMapNext : ∀ {α β : Type} (xs : List α) (f : α → List β) (d : β)
        (p : Fin xs.length) (loc : ℕ),
        (∀ a ∈ xs, 1 ≤ (f a).length) →
        loc < (f (xs[p.val]'p.isLt)).length →
        let off := ((xs.take p.val).flatMap f).length
        let tot := (xs.flatMap f).length
        (loc + 1 < (f (xs[p.val]'p.isLt)).length →
          (xs.flatMap f).getD ((off + loc + 1) % tot) d = (f (xs[p.val]'p.isLt)).getD (loc + 1) d) ∧
        (loc + 1 = (f (xs[p.val]'p.isLt)).length →
          (xs.flatMap f).getD ((off + loc + 1) % tot) d =
            (f (xs[(p.val + 1) % xs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt p.isLt)))).getD 0 d) := by
      intro α β xs f d p loc hpos hloc
      dsimp only
      constructor
      · intro hloc1
        obtain ⟨hlt1, hget1⟩ := hFlatMapGet xs f d p (loc + 1) hloc1
        have hmod : (((xs.take p.val).flatMap f).length + loc + 1) % (xs.flatMap f).length =
            ((xs.take p.val).flatMap f).length + (loc + 1) := by
          rw [Nat.add_assoc]; exact Nat.mod_eq_of_lt hlt1
        rw [hmod, hget1]
      · intro hloc_eq
        by_cases hp1 : p.val + 1 < xs.length
        · have h0_lt : 0 < (f (xs[p.val + 1]'hp1)).length := hpos _ (List.getElem_mem hp1)
          obtain ⟨hlt1, hget1⟩ := hFlatMapGet xs f d ⟨p.val + 1, hp1⟩ 0 h0_lt
          have htk : xs.take (p.val + 1) = xs.take p.val ++ [xs[p.val]'p.isLt] := by
            rw [List.take_add_one, List.getElem?_eq_getElem p.isLt]; rfl
          have hoff1 : ((xs.take (p.val + 1)).flatMap f).length =
              ((xs.take p.val).flatMap f).length + loc + 1 := by
            rw [htk, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
              List.append_nil, List.length_append, ← hloc_eq, Nat.add_assoc]
          rw [Nat.add_zero] at hlt1 hget1
          rw [hoff1] at hlt1 hget1
          rw [Nat.mod_eq_of_lt hlt1, hget1]
          have hp_mod : (p.val + 1) % xs.length = p.val + 1 := Nat.mod_eq_of_lt hp1
          rw [hGetElemIdxEq xs hp_mod.symm hp1 _]
        · have hp_end : p.val + 1 = xs.length := by have := p.isLt; omega
          have hdrop : xs.drop (p.val + 1) = [] := List.drop_eq_nil_of_le (by omega)
          have htot : (xs.flatMap f).length = ((xs.take p.val).flatMap f).length + loc + 1 := by
            rw [hFlatMapSlice xs f p, hdrop, List.flatMap_nil, List.append_nil,
              List.length_append, ← hloc_eq, Nat.add_assoc]
          have hxs0 : 0 < xs.length := Nat.zero_lt_of_lt p.isLt
          have h0_lt : 0 < (f (xs[0]'hxs0)).length := hpos _ (List.getElem_mem hxs0)
          obtain ⟨_, hget0⟩ := hFlatMapGet xs f d ⟨0, hxs0⟩ 0 h0_lt
          simp only [List.take_zero, List.flatMap_nil, List.length_nil, Nat.zero_add] at hget0
          rw [← htot, Nat.mod_self, hget0]
          have hp_mod : (p.val + 1) % xs.length = 0 := by rw [hp_end, Nat.mod_self]
          rw [hGetElemIdxEq xs hp_mod.symm hxs0 _]

    let orbBlkPt := fun (L : List (Fin k)) (idx : ℕ) =>
      strand (L.getD idx j0) ++ chFn (L.getD ((idx + 1) % L.length) j0)
    let orbBlkTag := fun (L : List (Fin k)) (idx : ℕ) =>
      let j := L.getD idx j0
      let j' := L.getD ((idx + 1) % L.length) j0
      (List.range (strand j).length).map (fun t => (1, j.val, t)) ++
        (List.range (chFn j').length).map (fun r₀ => (2, j'.val, r₀ + 1))
    let tagOrbit := fun (L : List (Fin k)) => (List.range L.length).flatMap (orbBlkTag L)
    let tagPolys : List (List (ℕ × ℕ × ℕ)) :=
      (orbs.map tagOrbit) ++
        (List.range bg.length).map (fun b =>
          (List.range (bg.getD b []).length).map (fun idx => (0, b, idx)))
    let tagOf : ℕ → ℕ → ℕ × ℕ × ℕ := fun c v => (tagPolys.getD c []).getD v (0, 0, 0)

    have hBlkLen : ∀ (L : List (Fin k)) (idx : ℕ),
        (orbBlkTag L idx).length = (orbBlkPt L idx).length := by
      intro L idx
      simp only [orbBlkTag, orbBlkPt, List.length_append, List.length_map, List.length_range]

    have hBlkTagGet : ∀ (L : List (Fin k)) (idx loc : ℕ),
        loc < (orbBlkPt L idx).length →
        let j := L.getD idx j0
        let j' := L.getD ((idx + 1) % L.length) j0
        (loc < (strand j).length → (orbBlkTag L idx).getD loc (0, 0, 0) = (1, j.val, loc)) ∧
        (¬ loc < (strand j).length →
          (orbBlkTag L idx).getD loc (0, 0, 0) = (2, j'.val, loc - (strand j).length + 1)) := by
      intro L idx loc hloc
      have hloc_t : loc < (orbBlkTag L idx).length := by rwa [hBlkLen]
      dsimp only
      constructor
      · intro hS
        rw [List.getD_eq_getElem _ _ hloc_t]
        dsimp only [orbBlkTag]
        have hS_m : loc < ((List.range (strand (L.getD idx j0)).length).map
            (fun t => (1, (L.getD idx j0).val, t))).length := by
          simp only [List.length_map, List.length_range]; exact hS
        rw [List.getElem_append_left hS_m]
        simp only [List.getElem_map, List.getElem_range]
      · intro hS
        rw [List.getD_eq_getElem _ _ hloc_t]
        dsimp only [orbBlkTag]
        have hS_m : ((List.range (strand (L.getD idx j0)).length).map
            (fun t => (1, (L.getD idx j0).val, t))).length ≤ loc := by
          simp only [List.length_map, List.length_range]; omega
        rw [List.getElem_append_right hS_m]
        simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range]

    have hPolysLen : polys.length = orbs.length + bg.length := by
      simp only [polys, assembleCollarFrame, List.length_append, List.length_map]

    have hTagStar : ∀ (c : ℕ) (hc : c < orbs.length),
        polys.getD c [] = assembleCollarOrbit j0 strand chFn (orbs[c]'hc) ∧
        tagPolys.getD c [] = tagOrbit (orbs[c]'hc) := by
      intro c hc
      constructor
      · dsimp only [polys, assembleCollarFrame]
        have hc1 : c < (orbs.map (assembleCollarOrbit j0 strand chFn)).length := by
          simp only [List.length_map]; exact hc
        have hc_p : c < (orbs.map (assembleCollarOrbit j0 strand chFn) ++ bg).length := by
          simp only [List.length_append, List.length_map]; omega
        rw [List.getD_eq_getElem _ [] hc_p, List.getElem_append_left hc1, List.getElem_map]
      · dsimp only [tagPolys]
        have hc2 : c < (orbs.map tagOrbit).length := by simp only [List.length_map]; exact hc
        have hc_t : c < (orbs.map tagOrbit ++
            (List.range bg.length).map (fun b =>
              (List.range (bg.getD b []).length).map (fun idx => (0, b, idx)))).length := by
          simp only [List.length_append, List.length_map, List.length_range]; omega
        rw [List.getD_eq_getElem _ [] hc_t, List.getElem_append_left hc2, List.getElem_map]

    have hTagBg : ∀ (b : ℕ) (hb : b < bg.length),
        polys.getD (orbs.length + b) [] = bg.getD b [] ∧
        ∀ idx < (bg.getD b []).length, tagOf (orbs.length + b) idx = (0, b, idx) := by
      intro b hb
      constructor
      · dsimp only [polys, assembleCollarFrame]
        have hc_p : orbs.length + b < (orbs.map (assembleCollarOrbit j0 strand chFn) ++ bg).length := by
          simp only [List.length_append, List.length_map]; omega
        rw [List.getD_eq_getElem _ [] hc_p, List.getD_eq_getElem _ [] hb,
          List.getElem_append_right (by simp only [List.length_map]; omega)]
        simp only [List.length_map, Nat.add_sub_cancel_left]
      · intro idx hidx
        dsimp only [tagOf, tagPolys]
        have hc_t : orbs.length + b < (orbs.map tagOrbit ++
            (List.range bg.length).map (fun b =>
              (List.range (bg.getD b []).length).map (fun idx => (0, b, idx)))).length := by
          simp only [List.length_append, List.length_map, List.length_range]; omega
        rw [List.getD_eq_getElem _ [] hc_t,
          List.getElem_append_right (by simp only [List.length_map]; omega)]
        simp only [List.length_map, Nat.add_sub_cancel_left, List.getElem_map, List.getElem_range]
        have hidx_m : idx < ((List.range (bg.getD b []).length).map (fun i => (0, b, i))).length := by
          simp only [List.length_map, List.length_range]; exact hidx
        rw [List.getD_eq_getElem _ _ hidx_m]
        simp only [List.getElem_map, List.getElem_range]

    have hDecompStar : ∀ (c : ℕ) (hc : c < orbs.length) (v : ℕ),
        v < (polys.getD c []).length →
        let L := orbs[c]'hc
        ∃ idx < L.length, ∃ loc < (orbBlkPt L idx).length,
          v = (((List.range L.length).take idx).flatMap (orbBlkPt L)).length + loc ∧
          (polys.getD c []).getD v 0 = (orbBlkPt L idx).getD loc 0 ∧
          tagOf c v = (orbBlkTag L idx).getD loc (0, 0, 0) := by
      intro c hc v hv
      obtain ⟨hp_eq, ht_eq⟩ := hTagStar c hc
      rw [hp_eq] at hv ⊢
      dsimp only [assembleCollarOrbit] at hv ⊢
      dsimp only [tagOf]
      rw [ht_eq]
      obtain ⟨p, loc, hloc_r, hv_eq⟩ :=
        hFlatMapDecomp (List.range (orbs[c]'hc).length) (orbBlkPt (orbs[c]'hc)) v hv
      have hp_lt : p.val < (orbs[c]'hc).length := by simpa only [List.length_range] using p.isLt
      have hp_get : (List.range (orbs[c]'hc).length)[p.val]'p.isLt = p.val := by
        simp only [List.getElem_range]
      rw [hp_get] at hloc_r
      refine ⟨p.val, hp_lt, loc, hloc_r, hv_eq, ?_, ?_⟩
      · have hget := (hFlatMapGet (List.range (orbs[c]'hc).length) (orbBlkPt (orbs[c]'hc)) 0 p loc
          (by rwa [hp_get])).2
        rw [hp_get, ← hv_eq] at hget
        exact hget
      · have hloc_t : loc < (orbBlkTag (orbs[c]'hc) ((List.range (orbs[c]'hc).length)[p.val]'p.isLt)).length := by
          rw [hp_get, hBlkLen]; exact hloc_r
        have htk_eq : (((List.range (orbs[c]'hc).length).take p.val).flatMap (orbBlkTag (orbs[c]'hc))).length =
            (((List.range (orbs[c]'hc).length).take p.val).flatMap (orbBlkPt (orbs[c]'hc))).length :=
          hFlatMapLenEq _ _ _ (fun a _ => hBlkLen _ a)
        have hget := (hFlatMapGet (List.range (orbs[c]'hc).length) (orbBlkTag (orbs[c]'hc)) (0, 0, 0)
          p loc hloc_t).2
        rw [htk_eq, ← hv_eq, hp_get] at hget
        exact hget

    refine ⟨tagOf, hPolysLen, ?_, ?_, ?_, ?_, ?_⟩
    · intro c₁ hc₁ v₁ hv₁ c₂ hc₂ v₂ hv₂ htag_eq
      by_cases hs₁ : c₁ < orbs.length
      · by_cases hs₂ : c₂ < orbs.length
        · obtain ⟨idx₁, hidx₁, loc₁, hloc₁, hv₁_eq, _, htg₁⟩ := hDecompStar c₁ hs₁ v₁ hv₁
          obtain ⟨idx₂, hidx₂, loc₂, hloc₂, hv₂_eq, _, htg₂⟩ := hDecompStar c₂ hs₂ v₂ hv₂
          rw [htg₁, htg₂] at htag_eq
          obtain ⟨hS₁_pos, hS₁_neg⟩ := hBlkTagGet (orbs[c₁]'hs₁) idx₁ loc₁ hloc₁
          obtain ⟨hS₂_pos, hS₂_neg⟩ := hBlkTagGet (orbs[c₂]'hs₂) idx₂ loc₂ hloc₂
          by_cases hS₁ : loc₁ < (strand ((orbs[c₁]'hs₁).getD idx₁ j0)).length
          · rw [hS₁_pos hS₁] at htag_eq
            by_cases hS₂ : loc₂ < (strand ((orbs[c₂]'hs₂).getD idx₂ j0)).length
            · rw [hS₂_pos hS₂] at htag_eq
              rcases Prod.mk.inj htag_eq with ⟨_, hsub⟩
              rcases Prod.mk.inj hsub with ⟨hj_val, hloc_eq⟩
              have hj_eq : (orbs[c₁]'hs₁).getD idx₁ j0 = (orbs[c₂]'hs₂).getD idx₂ j0 := Fin.ext hj_val
              set j₁ := (orbs[c₁]'hs₁).getD idx₁ j0
              have hj₁_mem : j₁ ∈ orbs[c₁]'hs₁ := by
                dsimp only [j₁]; rw [List.getD_eq_getElem _ _ hidx₁]; exact List.getElem_mem hidx₁
              have hj₂_mem : j₁ ∈ orbs[c₂]'hs₂ := by
                rw [hj_eq, List.getD_eq_getElem _ _ hidx₂]; exact List.getElem_mem hidx₂
              obtain ⟨c₀, _, hc₀_uniq⟩ := hOrbsUniq j₁
              have hc₁_eq : (⟨c₁, hs₁⟩ : Fin orbs.length) = c₀ := hc₀_uniq ⟨c₁, hs₁⟩ hj₁_mem
              have hc₂_eq : (⟨c₂, hs₂⟩ : Fin orbs.length) = c₀ := hc₀_uniq ⟨c₂, hs₂⟩ hj₂_mem
              have hc_eq : c₁ = c₂ := congrArg Fin.val (hc₁_eq.trans hc₂_eq.symm)
              subst hc_eq
              have hL_nd : (orbs[c₁]'hs₁).Nodup := (hOrbsCyc _ (List.getElem_mem hs₁)).2.1
              have hget_eq : (orbs[c₁]'hs₁)[idx₁]'hidx₁ = (orbs[c₁]'hs₁)[idx₂]'hidx₂ := by
                rw [← List.getD_eq_getElem _ j0 hidx₁, ← List.getD_eq_getElem _ j0 hidx₂]
                exact hj_eq
              have hidx_eq : idx₁ = idx₂ := (hL_nd.getElem_inj_iff).mp hget_eq
              subst hidx_eq hloc_eq
              exact ⟨rfl, hv₁_eq.trans hv₂_eq.symm⟩
            · rw [hS₂_neg hS₂] at htag_eq
              have := congrArg Prod.fst htag_eq; omega
          · rw [hS₁_neg hS₁] at htag_eq
            by_cases hS₂ : loc₂ < (strand ((orbs[c₂]'hs₂).getD idx₂ j0)).length
            · rw [hS₂_pos hS₂] at htag_eq
              have := congrArg Prod.fst htag_eq; omega
            · rw [hS₂_neg hS₂] at htag_eq
              rcases Prod.mk.inj htag_eq with ⟨_, hsub⟩
              rcases Prod.mk.inj hsub with ⟨hj'_val, hr_eq⟩
              set L₁ := orbs[c₁]'hs₁
              have hj'_eq : L₁.getD ((idx₁ + 1) % L₁.length) j0 =
                  (orbs[c₂]'hs₂).getD ((idx₂ + 1) % (orbs[c₂]'hs₂).length) j0 := Fin.ext hj'_val
              set j'₁ := L₁.getD ((idx₁ + 1) % L₁.length) j0
              have hm₁ : (idx₁ + 1) % L₁.length < L₁.length := Nat.mod_lt _ (by omega)
              have hm₂ : (idx₂ + 1) % (orbs[c₂]'hs₂).length < (orbs[c₂]'hs₂).length :=
                Nat.mod_lt _ (by omega)
              have hj'₁_mem : j'₁ ∈ L₁ := by
                dsimp only [j'₁]; rw [List.getD_eq_getElem _ _ hm₁]; exact List.getElem_mem hm₁
              have hj'₂_mem : j'₁ ∈ orbs[c₂]'hs₂ := by
                rw [hj'_eq, List.getD_eq_getElem _ _ hm₂]; exact List.getElem_mem hm₂
              obtain ⟨c₀, _, hc₀_uniq⟩ := hOrbsUniq j'₁
              have hc₁_eq : (⟨c₁, hs₁⟩ : Fin orbs.length) = c₀ := hc₀_uniq ⟨c₁, hs₁⟩ hj'₁_mem
              have hc₂_eq : (⟨c₂, hs₂⟩ : Fin orbs.length) = c₀ := hc₀_uniq ⟨c₂, hs₂⟩ hj'₂_mem
              have hc_eq : c₁ = c₂ := congrArg Fin.val (hc₁_eq.trans hc₂_eq.symm)
              subst hc_eq
              have hL_nd : L₁.Nodup := (hOrbsCyc L₁ (List.getElem_mem hs₁)).2.1
              have hget_eq : L₁[(idx₁ + 1) % L₁.length]'hm₁ = L₁[(idx₂ + 1) % L₁.length]'hm₂ := by
                rw [← List.getD_eq_getElem _ j0 hm₁, ← List.getD_eq_getElem _ j0 hm₂]
                exact hj'_eq
              have hmod_eq : (idx₁ + 1) % L₁.length = (idx₂ + 1) % L₁.length :=
                (hL_nd.getElem_inj_iff).mp hget_eq
              have hidx₂_L₁ : idx₂ < L₁.length := hidx₂
              have hidx_eq : idx₁ = idx₂ := by
                by_cases he₁ : idx₁ + 1 < L₁.length <;> by_cases he₂ : idx₂ + 1 < L₁.length
                · rw [Nat.mod_eq_of_lt he₁, Nat.mod_eq_of_lt he₂] at hmod_eq; omega
                · have h₂ : idx₂ + 1 = L₁.length := by omega
                  rw [Nat.mod_eq_of_lt he₁, h₂, Nat.mod_self] at hmod_eq; omega
                · have h₁ : idx₁ + 1 = L₁.length := by omega
                  rw [h₁, Nat.mod_self, Nat.mod_eq_of_lt he₂] at hmod_eq; omega
                · omega
              subst hidx_eq
              have hS₂_L₁ : ¬ loc₂ < (strand (L₁.getD idx₁ j0)).length := hS₂
              have hr_eq' : loc₁ - (strand (L₁.getD idx₁ j0)).length + 1 =
                  loc₂ - (strand (L₁.getD idx₁ j0)).length + 1 := hr_eq
              have hloc_eq : loc₁ = loc₂ := by omega
              subst hloc_eq
              exact ⟨rfl, hv₁_eq.trans hv₂_eq.symm⟩
        · have hb₂ : c₂ - orbs.length < bg.length := by rw [hPolysLen] at hc₂; omega
          have hc₂_eq : orbs.length + (c₂ - orbs.length) = c₂ := by omega
          obtain ⟨hp₂, ht₂⟩ := hTagBg (c₂ - orbs.length) hb₂
          rw [hc₂_eq] at hp₂
          have hv₂' : v₂ < (bg.getD (c₂ - orbs.length) []).length := by rwa [hp₂] at hv₂
          have htg₂ : tagOf c₂ v₂ = (0, c₂ - orbs.length, v₂) := by
            have h := ht₂ v₂ hv₂'; rwa [hc₂_eq] at h
          obtain ⟨idx₁, _, loc₁, hloc₁, _, _, htg₁⟩ := hDecompStar c₁ hs₁ v₁ hv₁
          obtain ⟨hS₁_pos, hS₁_neg⟩ := hBlkTagGet (orbs[c₁]'hs₁) idx₁ loc₁ hloc₁
          rw [htg₁, htg₂] at htag_eq
          by_cases hS : loc₁ < (strand ((orbs[c₁]'hs₁).getD idx₁ j0)).length
          · rw [hS₁_pos hS] at htag_eq; have := congrArg Prod.fst htag_eq; omega
          · rw [hS₁_neg hS] at htag_eq; have := congrArg Prod.fst htag_eq; omega
      · by_cases hs₂ : c₂ < orbs.length
        · have hb₁ : c₁ - orbs.length < bg.length := by rw [hPolysLen] at hc₁; omega
          have hc₁_eq : orbs.length + (c₁ - orbs.length) = c₁ := by omega
          obtain ⟨hp₁, ht₁⟩ := hTagBg (c₁ - orbs.length) hb₁
          rw [hc₁_eq] at hp₁
          have hv₁' : v₁ < (bg.getD (c₁ - orbs.length) []).length := by rwa [hp₁] at hv₁
          have htg₁ : tagOf c₁ v₁ = (0, c₁ - orbs.length, v₁) := by
            have h := ht₁ v₁ hv₁'; rwa [hc₁_eq] at h
          obtain ⟨idx₂, _, loc₂, hloc₂, _, _, htg₂⟩ := hDecompStar c₂ hs₂ v₂ hv₂
          obtain ⟨hS₂_pos, hS₂_neg⟩ := hBlkTagGet (orbs[c₂]'hs₂) idx₂ loc₂ hloc₂
          rw [htg₁, htg₂] at htag_eq
          by_cases hS : loc₂ < (strand ((orbs[c₂]'hs₂).getD idx₂ j0)).length
          · rw [hS₂_pos hS] at htag_eq; have := congrArg Prod.fst htag_eq; omega
          · rw [hS₂_neg hS] at htag_eq; have := congrArg Prod.fst htag_eq; omega
        · have hb₁ : c₁ - orbs.length < bg.length := by rw [hPolysLen] at hc₁; omega
          have hb₂ : c₂ - orbs.length < bg.length := by rw [hPolysLen] at hc₂; omega
          have hc₁_eq : orbs.length + (c₁ - orbs.length) = c₁ := by omega
          have hc₂_eq : orbs.length + (c₂ - orbs.length) = c₂ := by omega
          obtain ⟨hp₁, ht₁⟩ := hTagBg (c₁ - orbs.length) hb₁
          obtain ⟨hp₂, ht₂⟩ := hTagBg (c₂ - orbs.length) hb₂
          rw [hc₁_eq] at hp₁
          rw [hc₂_eq] at hp₂
          have hv₁' : v₁ < (bg.getD (c₁ - orbs.length) []).length := by rwa [hp₁] at hv₁
          have hv₂' : v₂ < (bg.getD (c₂ - orbs.length) []).length := by rwa [hp₂] at hv₂
          have htg₁ : tagOf c₁ v₁ = (0, c₁ - orbs.length, v₁) := by
            have h := ht₁ v₁ hv₁'; rwa [hc₁_eq] at h
          have htg₂ : tagOf c₂ v₂ = (0, c₂ - orbs.length, v₂) := by
            have h := ht₂ v₂ hv₂'; rwa [hc₂_eq] at h
          rw [htg₁, htg₂] at htag_eq
          rcases Prod.mk.inj htag_eq with ⟨_, hsub⟩
          rcases Prod.mk.inj hsub with ⟨hb_eq, hv_eq⟩
          exact ⟨by omega, hv_eq⟩
    · exact hTagBg
    · intro j
      obtain ⟨c₀, hj_mem, _⟩ := hOrbsUniq j
      rw [List.mem_iff_getElem] at hj_mem
      rcases hj_mem with ⟨idx, hidx, hj_eq⟩
      set L := orbs[c₀.val]'c₀.isLt
      obtain ⟨hp_eq, ht_eq⟩ := hTagStar c₀.val c₀.isLt
      have hp_rng : idx < (List.range L.length).length := by simp only [List.length_range]; exact hidx
      have hget_rng : (List.range L.length)[idx]'hp_rng = idx := by simp only [List.getElem_range]
      have hj_getD : L.getD idx j0 = j := by rw [List.getD_eq_getElem _ _ hidx]; exact hj_eq
      let off := (((List.range L.length).take idx).flatMap (orbBlkPt L)).length
      have hblk_len : (strand j).length < (orbBlkPt L idx).length := by
        dsimp only [orbBlkPt]; rw [hj_getD, List.length_append]
        have := hChLen (L.getD ((idx + 1) % L.length) j0); omega
      have hoff_lt : off + (strand j).length < (polys.getD c₀.val []).length := by
        rw [hp_eq]; dsimp only [assembleCollarOrbit]
        exact (hFlatMapGet (List.range L.length) (orbBlkPt L) 0 ⟨idx, hp_rng⟩
          (strand j).length (by rwa [hget_rng])).1
      refine ⟨c₀.val, c₀.isLt, off, hoff_lt, ?_⟩
      intro t ht
      dsimp only [tagOf]; rw [ht_eq]
      have htk_eq : (((List.range L.length).take idx).flatMap (orbBlkTag L)).length = off :=
        hFlatMapLenEq _ _ _ (fun a _ => hBlkLen L a)
      have ht_pt : t < (orbBlkPt L idx).length := lt_trans ht hblk_len
      have ht_blk : t < (orbBlkTag L ((List.range L.length)[idx]'hp_rng)).length := by
        rw [hget_rng, hBlkLen]; exact ht_pt
      have hget_t := (hFlatMapGet (List.range L.length) (orbBlkTag L) (0, 0, 0) ⟨idx, hp_rng⟩ t ht_blk).2
      rw [htk_eq, hget_rng] at hget_t
      rw [hget_t, (hBlkTagGet L idx t ht_pt).1 (by rwa [hj_getD]), hj_getD]
    · intro c hc
      set L := orbs[c]'hc
      have hL_len : 1 ≤ L.length := (hOrbsCyc L (List.getElem_mem hc)).1
      have h0_lt : 0 < L.length := by omega
      have h0_rng : 0 < (List.range L.length).length := by simp only [List.length_range]; exact h0_lt
      have hget_rng : (List.range L.length)[0]'h0_rng = 0 := by simp only [List.getElem_range]
      let j := L.getD 0 j0
      obtain ⟨hp_eq, ht_eq⟩ := hTagStar c hc
      have hblk_len : (strand j).length < (orbBlkPt L 0).length := by
        dsimp only [orbBlkPt, j]; rw [List.length_append]
        have := hChLen (L.getD ((0 + 1) % L.length) j0); omega
      have hlen_lt : (strand j).length < (polys.getD c []).length := by
        rw [hp_eq]; dsimp only [assembleCollarOrbit]
        have h := (hFlatMapGet (List.range L.length) (orbBlkPt L) 0 ⟨0, h0_rng⟩
          (strand j).length (by rwa [hget_rng])).1
        simpa only [List.take_zero, List.flatMap_nil, List.length_nil, Nat.zero_add] using h
      refine ⟨j, hlen_lt, ?_⟩
      intro t ht
      dsimp only [tagOf]; rw [ht_eq]
      have ht_pt : t < (orbBlkPt L 0).length := lt_trans ht hblk_len
      have ht_blk : t < (orbBlkTag L ((List.range L.length)[0]'h0_rng)).length := by
        rw [hget_rng, hBlkLen]; exact ht_pt
      have hget_t := (hFlatMapGet (List.range L.length) (orbBlkTag L) (0, 0, 0) ⟨0, h0_rng⟩ t ht_blk).2
      simp only [List.take_zero, List.flatMap_nil, List.length_nil, Nat.zero_add, hget_rng] at hget_t
      rw [hget_t, (hBlkTagGet L 0 t ht_pt).1 ht]
    · intro c hc v hv
      by_cases hs : c < orbs.length
      · obtain ⟨hp_eq, _⟩ := hTagStar c hs
        obtain ⟨idx, hidx, loc, hloc, hv_eq, hA_eq, htg_eq⟩ := hDecompStar c hs v hv
        set L := orbs[c]'hs
        have hp_orb : polys.getD c [] = (List.range L.length).flatMap (orbBlkPt L) := hp_eq
        have hin_eq : inOf (L.getD ((idx + 1) % L.length) j0) = nextIn (L.getD idx j0) :=
          (hOrbsCyc L (List.getElem_mem hs)).2.2 idx hidx
        have hp_rng : idx < (List.range L.length).length := by simp only [List.length_range]; exact hidx
        have hget_rng : (List.range L.length)[idx]'hp_rng = idx := by simp only [List.getElem_range]
        have hpos_blk : ∀ a ∈ List.range L.length, 1 ≤ (orbBlkPt L a).length := by
          intro a _; dsimp only [orbBlkPt]; rw [List.length_append]
          have := (hStrand (L.getD a j0)).1; omega
        have hloc_rng : loc < (orbBlkPt L ((List.range L.length)[idx]'hp_rng)).length := by
          rwa [hget_rng]
        obtain ⟨hB_in, hB_wrap⟩ := hFlatMapNext (List.range L.length) (orbBlkPt L) 0 ⟨idx, hp_rng⟩
          loc hpos_blk hloc_rng
        obtain ⟨hTag_pos, hTag_neg⟩ := hBlkTagGet L idx loc hloc
        set j := L.getD idx j0
        set j' := L.getD ((idx + 1) % L.length) j0
        by_cases hS : loc < (strand j).length
        · right; left
          have htg : tagOf c v = (1, j.val, loc) := htg_eq.trans (hTag_pos hS)
          have hA : (polys.getD c []).getD v 0 = (strand j).getD loc 0 := by
            rw [hA_eq, List.getD_eq_getElem _ _ hloc, List.getD_eq_getElem _ _ hS]
            exact List.getElem_append_left hS
          refine ⟨j, loc, hS, htg, hA, ?_⟩
          by_cases hS1 : loc + 1 < (strand j).length
          · left
            refine ⟨hS1, ?_⟩
            have hloc1 : loc + 1 < (orbBlkPt L idx).length := by
              change loc + 1 < (strand j ++ chFn j').length; rw [List.length_append]; omega
            have hB := hB_in (by change loc + 1 < (orbBlkPt L ((List.range L.length)[idx]'hp_rng)).length; rwa [hget_rng])
            change ((List.range L.length).flatMap (orbBlkPt L)).getD
              (((((List.range L.length).take idx).flatMap (orbBlkPt L)).length + loc + 1) %
                ((List.range L.length).flatMap (orbBlkPt L)).length) 0 =
              (orbBlkPt L ((List.range L.length)[idx]'hp_rng)).getD (loc + 1) 0 at hB
            rw [hget_rng, ← hv_eq] at hB
            rw [hp_orb, hB, List.getD_eq_getElem _ _ hloc1, List.getD_eq_getElem _ _ hS1]
            exact List.getElem_append_left hS1
          · right
            have hS_end : loc + 1 = (strand j).length := by omega
            refine ⟨hS_end, j', hin_eq, ?_, ?_⟩
            · rw [hA]
              have hlast : loc = (strand j).length - 1 := by omega
              rw [hlast, (hStrand j).2.2, ← hin_eq]
              rfl
            · have h0_ch : 0 < (chFn j').length := hChLen j'
              have hloc1 : loc + 1 < (orbBlkPt L idx).length := by
                change loc + 1 < (strand j ++ chFn j').length; rw [List.length_append]; omega
              have hB := hB_in (by change loc + 1 < (orbBlkPt L ((List.range L.length)[idx]'hp_rng)).length; rwa [hget_rng])
              change ((List.range L.length).flatMap (orbBlkPt L)).getD
                (((((List.range L.length).take idx).flatMap (orbBlkPt L)).length + loc + 1) %
                  ((List.range L.length).flatMap (orbBlkPt L)).length) 0 =
                (orbBlkPt L ((List.range L.length)[idx]'hp_rng)).getD (loc + 1) 0 at hB
              rw [hget_rng, ← hv_eq] at hB
              rw [hp_orb, hB, List.getD_eq_getElem _ _ hloc1]
              change (strand j ++ chFn j')[loc + 1]'hloc1 = _
              rw [List.getElem_append_right (by omega)]
              simp only [hS_end, Nat.sub_self]
              have h1_lt : 1 < (chChain j').length := by
                dsimp only [chChain]; simp only [List.length_append, List.length_singleton]; omega
              rw [List.getD_eq_getElem _ _ h1_lt]
              change _ = (Z_in (inOf j') :: (chFn j' ++ [Z_out j']))[1]'_
              simp only [List.getElem_cons_succ]
              exact (List.getElem_append_left h0_ch).symm
        · right; right
          set r₀ := loc - (strand j).length
          have hr₀_lt : r₀ < (chFn j').length := by
            have hlen_pt : (orbBlkPt L idx).length = (strand j).length + (chFn j').length :=
              List.length_append
            omega
          set r := r₀ + 1
          have htg : tagOf c v = (2, j'.val, r) := htg_eq.trans (hTag_neg hS)
          have hA : (polys.getD c []).getD v 0 = (chChain j').getD r 0 := by
            rw [hA_eq, List.getD_eq_getElem _ _ hloc]
            change (strand j ++ chFn j')[loc]'hloc = _
            rw [List.getElem_append_right (by omega)]
            have hr_lt : r < (chChain j').length := by
              dsimp only [chChain]; simp only [List.length_append, List.length_singleton]; omega
            rw [List.getD_eq_getElem _ _ hr_lt]
            change _ = (Z_in (inOf j') :: (chFn j' ++ [Z_out j']))[r₀ + 1]'_
            simp only [List.getElem_cons_succ]
            exact (List.getElem_append_left hr₀_lt).symm
          refine ⟨j', r, by omega, by omega, htg, hA, ?_⟩
          by_cases hr₀1 : r₀ + 1 < (chFn j').length
          · have hloc1 : loc + 1 < (orbBlkPt L idx).length := by
              change loc + 1 < (strand j ++ chFn j').length; rw [List.length_append]; omega
            have hB := hB_in (by change loc + 1 < (orbBlkPt L ((List.range L.length)[idx]'hp_rng)).length; rwa [hget_rng])
            change ((List.range L.length).flatMap (orbBlkPt L)).getD
              (((((List.range L.length).take idx).flatMap (orbBlkPt L)).length + loc + 1) %
                ((List.range L.length).flatMap (orbBlkPt L)).length) 0 =
              (orbBlkPt L ((List.range L.length)[idx]'hp_rng)).getD (loc + 1) 0 at hB
            rw [hget_rng, ← hv_eq] at hB
            rw [hp_orb, hB, List.getD_eq_getElem _ _ hloc1]
            change (strand j ++ chFn j')[loc + 1]'hloc1 = _
            rw [List.getElem_append_right (by omega)]
            have hsub : loc + 1 - (strand j).length = r₀ + 1 := by omega
            have hr1_lt : r + 1 < (chChain j').length := by
              dsimp only [chChain]; simp only [List.length_append, List.length_singleton]; omega
            rw [List.getD_eq_getElem _ _ hr1_lt]
            change _ = (Z_in (inOf j') :: (chFn j' ++ [Z_out j']))[r₀ + 1 + 1]'_
            simp only [List.getElem_cons_succ, hsub]
            exact (List.getElem_append_left hr₀1).symm
          · have hr₀_end : r₀ + 1 = (chFn j').length := by omega
            have hloc_end : loc + 1 = (orbBlkPt L idx).length := by
              have hlen_pt : (orbBlkPt L idx).length = (strand j).length + (chFn j').length :=
                List.length_append
              omega
            have hB := hB_wrap (by change loc + 1 = (orbBlkPt L ((List.range L.length)[idx]'hp_rng)).length; rwa [hget_rng])
            change ((List.range L.length).flatMap (orbBlkPt L)).getD
              (((((List.range L.length).take idx).flatMap (orbBlkPt L)).length + loc + 1) %
                ((List.range L.length).flatMap (orbBlkPt L)).length) 0 =
              (orbBlkPt L ((List.range L.length)[(idx + 1) % (List.range L.length).length]'_)).getD 0 0 at hB
            have hget_next : (List.range L.length)[(idx + 1) % (List.range L.length).length]'(Nat.mod_lt _ (by simp only [List.length_range]; omega)) =
                (idx + 1) % L.length := by simp only [List.getElem_range, List.length_range]
            rw [hget_next, ← hv_eq] at hB
            rw [hp_orb, hB]
            have h0_blk : 0 < (orbBlkPt L ((idx + 1) % L.length)).length := by
              change 0 < (strand j' ++ _).length; rw [List.length_append]
              have := (hStrand j').1; omega
            have h0_str : 0 < (strand j').length := by have := (hStrand j').1; omega
            have hfirst : (orbBlkPt L ((idx + 1) % L.length)).getD 0 0 = Z_out j' := by
              rw [List.getD_eq_getElem _ _ h0_blk]
              change (strand j' ++ _)[0]'h0_blk = Z_out j'
              rw [List.getElem_append_left h0_str, ← List.getD_eq_getElem _ 0 h0_str]
              exact (hStrand j').2.1
            rw [hfirst]
            have hr1_lt : r + 1 < (chChain j').length := by
              dsimp only [chChain]; simp only [List.length_append, List.length_singleton]; omega
            rw [List.getD_eq_getElem _ _ hr1_lt]
            change Z_out j' = (Z_in (inOf j') :: (chFn j' ++ [Z_out j']))[r₀ + 1 + 1]'_
            simp only [List.getElem_cons_succ, hr₀_end]
            rw [List.getElem_append_right le_rfl]
            simp only [Nat.sub_self, List.getElem_singleton]
      · left
        have hb : c - orbs.length < bg.length := by rw [hPolysLen] at hc; omega
        have hc_eq : orbs.length + (c - orbs.length) = c := by omega
        obtain ⟨hp, ht⟩ := hTagBg (c - orbs.length) hb
        rw [hc_eq] at hp
        have hv' : v < (bg.getD (c - orbs.length) []).length := by rwa [hp] at hv
        have htg : tagOf c v = (0, c - orbs.length, v) := by
          have h := ht v hv'; rwa [hc_eq] at h
        refine ⟨c - orbs.length, hb, v, hv', htg, hp, ?_, ?_⟩
        · rw [hp]
        · rw [hp]

  have hPartS4 : ∀ {k : ℕ}
      (nextIn : Equiv.Perm (Fin k))
      (pStar : ℝ × ℝ) (r_mid : ℝ) (_hr_mid_pos : 0 < r_mid)
      (W_pt Z_pt : Fin (2 * k) → R3)
      (curledStrand lowCh chFn : Fin k → List R3)
      (bgRegPolys F_low polys : List (List R3))
      (inOf : Fin k → Fin k) (_hBij : Function.Bijective inOf)
      (numStar_m numStar : ℕ)
      (tagLow tagOf : ℕ → ℕ → ℕ × ℕ × ℕ),
      (∀ j : Fin k, 16 ≤ (curledStrand j).length) →
      (∀ j : Fin k,
        3 ≤ (curledStrand j).length ∧
        (curledStrand j).getD 0 0 = Z_pt ⟨2 * j.val + 1, by omega⟩ ∧
        (curledStrand j).getD ((curledStrand j).length - 1) 0 = Z_pt ⟨2 * (nextIn j).val, by omega⟩) →
      (∀ j : Fin k, ∀ idx : ℕ, idx + 1 < (curledStrand j).length →
        let a := projXY ((curledStrand j).getD idx 0)
        let b := projXY ((curledStrand j).getD (idx + 1) 0)
        (idx = 0 → ∀ x ∈ segment ℝ a b,
          x ∈ segment ℝ (projXY (Z_pt ⟨2 * j.val + 1, by omega⟩)) (projXY (W_pt ⟨2 * j.val + 1, by omega⟩))) ∧
        (idx = (curledStrand j).length - 2 → ∀ x ∈ segment ℝ a b,
          x ∈ segment ℝ (projXY (W_pt ⟨2 * (nextIn j).val, by omega⟩))
                        (projXY (Z_pt ⟨2 * (nextIn j).val, by omega⟩))) ∧
        (idx ≠ 0 → idx ≠ (curledStrand j).length - 2 →
          ∀ x ∈ segment ℝ a b, x ∉ Metric.closedBall pStar r_mid)) →
      (∀ P ∈ bgRegPolys, ∀ idx < P.length,
        ∀ x ∈ segment ℝ (projXY (P.getD idx 0)) (projXY (P.getD ((idx + 1) % P.length) 0)),
          x ∉ Metric.closedBall pStar r_mid) →
      (let chChain := fun j : Fin k =>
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
          ((s.val = 2 * (inOf j).val ∧ r = 0) ∨ (s.val = 2 * j.val + 1 ∧ r = (chFn j).length)))) →
      IsChartDef nextIn curledStrand lowCh bgRegPolys
        (fun u => Z_pt ⟨2 * u.val, by omega⟩) (fun u => Z_pt ⟨2 * u.val + 1, by omega⟩)
        id F_low numStar_m tagLow →
      IsChartDef nextIn curledStrand chFn bgRegPolys
        (fun u => Z_pt ⟨2 * u.val, by omega⟩) (fun u => Z_pt ⟨2 * u.val + 1, by omega⟩)
        inOf polys numStar tagOf →
      IsRegularPolygonalLink F_low →
      IsEmbeddedPolygonalLink polys →
      IsRegularPolygonalLink polys := by
    clear hPartS3 hValidC hCurl hOrb_m_cyc hOrb_m_uniq orb_m d_sep δ_curl extRegPts bgRegPolys
      hStarGP hZone hRegLow hEmbAll C R X v₀ k
    intro k nextIn pStar r_mid hr_mid_pos W_pt Z_pt curledStrand lowCh chFn bgRegPolys F_low polys
      inOf hBij numStar_m numStar tagLow tagOf hStrandGe16 hStrandEnds hZoneStrand hZoneBg
      hChGP hChartLow hChart hRegLow hEmb
    have hBallSub : Metric.closedBall pStar ((3 / 4) * r_mid) ⊆ Metric.closedBall pStar r_mid :=
      Metric.closedBall_subset_closedBall (by linarith)

    have hGetElemIdxEq : ∀ {α : Type} (xs : List α) {i₁ i₂ : ℕ} (h : i₁ = i₂)
        (h₁ : i₁ < xs.length) (h₂ : i₂ < xs.length), xs[i₁]'h₁ = xs[i₂]'h₂ := by
      intro α xs i₁ i₂ h _ _; subst h; rfl

    have hProjAffine : ∀ (α : ℝ) (A B : R3),
        projXY ((1 - α) • A + α • B) = (1 - α) • projXY A + α • projXY B := by
      intro α A B; ext <;> simp [projXY]

    have hAffineMemSeg : ∀ (u v : ℝ × ℝ) (α : ℝ),
        α ∈ Set.Icc (0 : ℝ) 1 → (1 - α) • u + α • v ∈ segment ℝ u v := by
      intro u v α hα; rw [segment_eq_image]; exact ⟨α, hα, rfl⟩

    have hPlCurveIco : ∀ (P : List R3) (s : ℝ),
        0 < P.length →
        s ∈ Set.Ico (0 : ℝ) (P.length : ℝ) →
        let ke := (Int.floor s).toNat
        let α := s - (ke : ℝ)
        ∃ hke : ke < P.length,
          α ∈ Set.Ico (0 : ℝ) 1 ∧
          s = (ke : ℝ) + α ∧
          plCurve P s =
            (1 - α) • (P[ke]'hke) +
              α • (P[(ke + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hke))) := by
      intro P s hP_pos hs
      have hP_ne : P.length ≠ 0 := Nat.ne_of_gt hP_pos
      have hn_pos : (0 : ℝ) < (P.length : ℝ) := Nat.cast_pos.mpr hP_pos
      have hfl0 : Int.floor (s / (P.length : ℝ)) = 0 :=
        Int.floor_eq_iff.mpr ⟨by simpa using div_nonneg hs.1 (le_of_lt hn_pos),
          by simpa using (div_lt_one hn_pos).mpr hs.2⟩
      have hs_red : s - (P.length : ℝ) * (Int.floor (s / (P.length : ℝ)) : ℝ) = s := by
        rw [hfl0]; simp
      let ke := (Int.floor s).toNat
      have hfl_nn : 0 ≤ Int.floor s := Int.floor_nonneg.mpr hs.1
      have hke_int : (ke : ℤ) = Int.floor s := Int.toNat_of_nonneg hfl_nn
      have hke_real : (ke : ℝ) = (Int.floor s : ℝ) := by exact_mod_cast hke_int
      have hfl_lt : Int.floor s < (P.length : ℤ) := Int.floor_lt.mpr hs.2
      have hke_lt : ke < P.length := by omega
      refine ⟨hke_lt, ⟨?_, ?_⟩, by ring, ?_⟩
      · show 0 ≤ s - (ke : ℝ); rw [hke_real]; linarith [Int.floor_le s]
      · show s - (ke : ℝ) < 1; rw [hke_real]; linarith [Int.lt_floor_add_one s]
      · unfold plCurve; simp only [hP_ne, ↓reduceDIte]
        have hk_eq : (Int.floor (s - (P.length : ℝ) * (Int.floor (s / (P.length : ℝ)) : ℝ))).toNat = ke := by
          rw [hs_red]
        have hα_eq : (s - (P.length : ℝ) * (Int.floor (s / (P.length : ℝ)) : ℝ)) -
            (((Int.floor (s - (P.length : ℝ) * (Int.floor (s / (P.length : ℝ)) : ℝ))).toNat : ℕ) : ℝ) =
            s - (ke : ℝ) := by rw [hk_eq, hs_red]
        have hidx1 : (Int.floor (s - (P.length : ℝ) * (Int.floor (s / (P.length : ℝ)) : ℝ))).toNat % P.length = ke := by
          rw [hk_eq, Nat.mod_eq_of_lt hke_lt]
        have hidx2 : ((Int.floor (s - (P.length : ℝ) * (Int.floor (s / (P.length : ℝ)) : ℝ))).toNat + 1) % P.length =
            (ke + 1) % P.length := by rw [hk_eq]
        rw [hα_eq, hGetElemIdxEq P hidx1 _ hke_lt, hGetElemIdxEq P hidx2 _ _]

    have hPlCurveAtIdx : ∀ (P : List R3) (idx : ℕ) (hidx : idx < P.length),
        plCurve P (idx : ℝ) = P[idx]'hidx := by
      intro P idx hidx
      have hs : (idx : ℝ) ∈ Set.Ico (0 : ℝ) (P.length : ℝ) := ⟨Nat.cast_nonneg idx, Nat.cast_lt.mpr hidx⟩
      obtain ⟨hke, _, _, hcur⟩ := hPlCurveIco P (idx : ℝ) (Nat.zero_lt_of_lt hidx) hs
      have hfl : Int.floor (idx : ℝ) = (idx : ℤ) := Int.floor_natCast idx
      have hke_eq : (Int.floor (idx : ℝ)).toNat = idx := by rw [hfl]; simp
      rw [hcur]
      have hα0 : (idx : ℝ) - (((Int.floor (idx : ℝ)).toNat : ℕ) : ℝ) = 0 := by rw [hke_eq]; ring
      rw [hα0, hGetElemIdxEq P hke_eq hke hidx]; simp

    have hPlCurveIoo : ∀ (P : List R3) (k_e : Fin P.length) (s : ℝ),
        s ∈ Set.Ioo (k_e.val : ℝ) ((k_e.val : ℝ) + 1) →
        let α := s - (k_e.val : ℝ)
        α ∈ Set.Ioo (0 : ℝ) 1 ∧
        s = (k_e.val : ℝ) + α ∧
        plCurve P s =
          (1 - α) • (P[k_e.val]'k_e.isLt) +
            α • (P[(k_e.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_e.isLt))) := by
      intro P k_e s hs
      have hk_nn : (0 : ℝ) ≤ (k_e.val : ℝ) := Nat.cast_nonneg k_e.val
      have hk_le : (k_e.val : ℝ) + 1 ≤ (P.length : ℝ) := by exact_mod_cast k_e.isLt
      have hs_ico : s ∈ Set.Ico (0 : ℝ) (P.length : ℝ) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      obtain ⟨hke, _, _, hcur⟩ := hPlCurveIco P s (Nat.zero_lt_of_lt k_e.isLt) hs_ico
      have hfl : Int.floor s = (k_e.val : ℤ) := Int.floor_eq_iff.mpr ⟨le_of_lt hs.1, hs.2⟩
      have hke_eq : (Int.floor s).toNat = k_e.val := by rw [hfl]; simp
      refine ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, by ring, ?_⟩
      rw [hcur]
      have hα_eq : s - (((Int.floor s).toNat : ℕ) : ℝ) = s - (k_e.val : ℝ) := by rw [hke_eq]
      have hidx2 : ((Int.floor s).toNat + 1) % P.length = (k_e.val + 1) % P.length := by rw [hke_eq]
      rw [hα_eq, hGetElemIdxEq P hke_eq hke k_e.isLt, hGetElemIdxEq P hidx2 _ _]

    rcases hChGP with ⟨hChLen, hChEdgeGP, hChVertOnEdge, hChOpenGP, hRadVsCh⟩
    rcases hChartLow with ⟨hLowLen, hLowInj, hLowBg, hLowStr, _, hLowClass⟩
    rcases hChart with ⟨hLenPolys, hTagInj, hChartBg, hChartStr, hChartHead, hChartClass⟩
    let Z_in : Fin k → R3 := fun u => Z_pt ⟨2 * u.val, by omega⟩
    let Z_out : Fin k → R3 := fun u => Z_pt ⟨2 * u.val + 1, by omega⟩
    let chChain := fun j : Fin k => [Z_in (inOf j)] ++ chFn j ++ [Z_out j]
    have hChChainLen : ∀ j : Fin k, (chChain j).length = (chFn j).length + 2 := by
      intro j; dsimp only [chChain]; simp only [List.length_append, List.length_singleton]; omega

    have hLowMatch : ∀ c < polys.length, ∀ v < (polys.getD c []).length,
        (∃ b < bgRegPolys.length, ∃ idx < (bgRegPolys.getD b []).length, tagOf c v = (0, b, idx)) ∨
        (∃ j : Fin k, ∃ t < (curledStrand j).length, tagOf c v = (1, j.val, t)) →
        ∃ c' < F_low.length, ∃ v' < (F_low.getD c' []).length,
          tagLow c' v' = tagOf c v ∧
          (F_low.getD c' []).getD v' 0 = (polys.getD c []).getD v 0 ∧
          (((∃ b < bgRegPolys.length, ∃ idx < (bgRegPolys.getD b []).length, tagOf c v = (0, b, idx)) ∨
            (∃ j : Fin k, ∃ t : ℕ, t + 1 < (curledStrand j).length ∧ tagOf c v = (1, j.val, t))) →
            (F_low.getD c' []).getD ((v' + 1) % (F_low.getD c' []).length) 0 =
              (polys.getD c []).getD ((v + 1) % (polys.getD c []).length) 0) := by
      intro c hc v hv hOS
      rcases hOS with ⟨b, hb, idx, hidx, htg⟩ | ⟨j, t, ht, htg⟩
      · let c' := numStar_m + b
        have hc' : c' < F_low.length := by rw [hLowLen]; omega
        obtain ⟨hp_low, ht_low⟩ := hLowBg b hb
        have hv' : idx < (F_low.getD c' []).length := by dsimp only [c']; rwa [hp_low]
        have htg_low : tagLow c' idx = tagOf c v := by rw [htg]; exact ht_low idx hidx
        rcases hChartClass c hc v hv with ⟨b₁, _, idx₁, _, htg₁, hp_c, hA_c, hB_c⟩ |
            ⟨_, _, _, htg₁, _⟩ | ⟨_, _, _, _, htg₁, _⟩
        · have heq := htg.symm.trans htg₁
          rcases Prod.mk.inj heq with ⟨_, hsub⟩
          rcases Prod.mk.inj hsub with ⟨rfl, rfl⟩
          refine ⟨c', hc', idx, hv', htg_low, ?_, ?_⟩
          · dsimp only [c']; rw [hp_low, hA_c]
          · intro _; dsimp only [c']; rw [hp_low, hB_c]
        · have := congrArg Prod.fst (htg.symm.trans htg₁); omega
        · have := congrArg Prod.fst (htg.symm.trans htg₁); omega
      · obtain ⟨c', hc'_star, off', hoff'_lt, ht_low⟩ := hLowStr j
        have hc' : c' < F_low.length := by rw [hLowLen]; omega
        let v' := off' + t
        have hv' : v' < (F_low.getD c' []).length := by omega
        have htg_low : tagLow c' v' = tagOf c v := by rw [htg]; exact ht_low t ht
        have hA_low : (F_low.getD c' []).getD v' 0 = (curledStrand j).getD t 0 ∧
            (t + 1 < (curledStrand j).length →
              (F_low.getD c' []).getD ((v' + 1) % (F_low.getD c' []).length) 0 =
                (curledStrand j).getD (t + 1) 0) := by
          rcases hLowClass c' hc' v' hv' with ⟨_, _, _, _, htg', _⟩ |
              ⟨jL, tL, _, htg', hAL, hBL⟩ | ⟨_, _, _, _, htg', _⟩
          · have := congrArg Prod.fst ((ht_low t ht).symm.trans htg'); omega
          · have heq := (ht_low t ht).symm.trans htg'
            rcases Prod.mk.inj heq with ⟨_, hsub⟩
            rcases Prod.mk.inj hsub with ⟨hj_v, ht_v⟩
            have hj_eq : j = jL := Fin.ext hj_v
            subst hj_eq ht_v
            refine ⟨hAL, fun ht1 => ?_⟩
            rcases hBL with ⟨_, hB_eq⟩ | ⟨ht_end, _⟩
            · exact hB_eq
            · omega
          · have := congrArg Prod.fst ((ht_low t ht).symm.trans htg'); omega
        have hA_cur : (polys.getD c []).getD v 0 = (curledStrand j).getD t 0 ∧
            (t + 1 < (curledStrand j).length →
              (polys.getD c []).getD ((v + 1) % (polys.getD c []).length) 0 =
                (curledStrand j).getD (t + 1) 0) := by
          rcases hChartClass c hc v hv with ⟨_, _, _, _, htg', _⟩ |
              ⟨jC, tC, _, htg', hAC, hBC⟩ | ⟨_, _, _, _, htg', _⟩
          · have := congrArg Prod.fst (htg.symm.trans htg'); omega
          · have heq := htg.symm.trans htg'
            rcases Prod.mk.inj heq with ⟨_, hsub⟩
            rcases Prod.mk.inj hsub with ⟨hj_v, ht_v⟩
            have hj_eq : j = jC := Fin.ext hj_v
            subst hj_eq ht_v
            refine ⟨hAC, fun ht1 => ?_⟩
            rcases hBC with ⟨_, hB_eq⟩ | ⟨ht_end, _⟩
            · exact hB_eq
            · omega
          · have := congrArg Prod.fst (htg.symm.trans htg'); omega
        refine ⟨c', hc', v', hv', htg_low, hA_low.1.trans hA_cur.1.symm, ?_⟩
        intro hE
        rcases hE with ⟨_, _, _, _, htg0⟩ | ⟨jE, tE, htE1, htgE⟩
        · have := congrArg Prod.fst (htg.symm.trans htg0); omega
        · have heq := htg.symm.trans htgE
          rcases Prod.mk.inj heq with ⟨_, hsub⟩
          rcases Prod.mk.inj hsub with ⟨hj_v, ht_v⟩
          have hj_eq : j = jE := Fin.ext hj_v
          subst hj_eq ht_v
          exact (hA_low.2 htE1).trans (hA_cur.2 htE1).symm

    let isEOS := fun (c v : ℕ) =>
      (∃ b < bgRegPolys.length, ∃ idx < (bgRegPolys.getD b []).length, tagOf c v = (0, b, idx)) ∨
      (∃ j : Fin k, ∃ t : ℕ, t + 1 < (curledStrand j).length ∧ tagOf c v = (1, j.val, t))

    have hEdgeSplit : ∀ c < polys.length, ∀ v < (polys.getD c []).length,
        let P := polys.getD c []
        let A := P.getD v 0
        let B := P.getD ((v + 1) % P.length) 0
        isEOS c v ∨
        (∃ j' : Fin k, ∃ r : ℕ,
          r ≤ (chFn j').length ∧
          A = (chChain j').getD r 0 ∧
          B = (chChain j').getD (r + 1) 0 ∧
          ((r = 0 ∧ ∃ j : Fin k, inOf j' = nextIn j ∧
              tagOf c v = (1, j.val, (curledStrand j).length - 1)) ∨
           (1 ≤ r ∧ tagOf c v = (2, j'.val, r)))) := by
      intro c hc v hv
      rcases hChartClass c hc v hv with ⟨b, hb, idx, hidx, htg, _⟩ |
          ⟨j, t, ht, htg, hA, hB⟩ | ⟨j', r, hr1, hr2, htg, hA, hB⟩
      · exact Or.inl (Or.inl ⟨b, hb, idx, hidx, htg⟩)
      · rcases hB with ⟨ht1, _⟩ | ⟨ht_end, j', hin, hA', hB'⟩
        · exact Or.inl (Or.inr ⟨j, t, ht1, htg⟩)
        · right
          have ht_last : t = (curledStrand j).length - 1 := by omega
          rw [ht_last] at htg
          exact ⟨j', 0, Nat.zero_le _, hA', hB', Or.inl ⟨rfl, j, hin, htg⟩⟩
      · exact Or.inr ⟨j', r, hr2, hA, hB, Or.inr ⟨hr1, htg⟩⟩

    have hEChInj : ∀ c₁ < polys.length, ∀ v₁ < (polys.getD c₁ []).length,
        ∀ c₂ < polys.length, ∀ v₂ < (polys.getD c₂ []).length,
        ∀ (j' : Fin k) (r : ℕ),
        ((r = 0 ∧ ∃ j₁ : Fin k, inOf j' = nextIn j₁ ∧
            tagOf c₁ v₁ = (1, j₁.val, (curledStrand j₁).length - 1)) ∨
         (1 ≤ r ∧ tagOf c₁ v₁ = (2, j'.val, r))) →
        ((r = 0 ∧ ∃ j₂ : Fin k, inOf j' = nextIn j₂ ∧
            tagOf c₂ v₂ = (1, j₂.val, (curledStrand j₂).length - 1)) ∨
         (1 ≤ r ∧ tagOf c₂ v₂ = (2, j'.val, r))) →
        c₁ = c₂ ∧ v₁ = v₂ := by
      intro c₁ hc₁ v₁ hv₁ c₂ hc₂ v₂ hv₂ j' r h1 h2
      rcases h1 with ⟨rfl, j₁, hin₁, htg₁⟩ | ⟨hr1, htg₁⟩
      · rcases h2 with ⟨_, j₂, hin₂, htg₂⟩ | ⟨hr2, _⟩
        · have hj_eq : j₁ = j₂ := nextIn.injective (hin₁.symm.trans hin₂)
          subst hj_eq
          exact hTagInj c₁ hc₁ v₁ hv₁ c₂ hc₂ v₂ hv₂ (htg₁.trans htg₂.symm)
        · omega
      · rcases h2 with ⟨rfl, _⟩ | ⟨_, htg₂⟩
        · omega
        · exact hTagInj c₁ hc₁ v₁ hv₁ c₂ hc₂ v₂ hv₂ (htg₁.trans htg₂.symm)

    have hEOSZone : ∀ c < polys.length, ∀ v < (polys.getD c []).length,
        isEOS c v →
        let P := polys.getD c []
        let A := P.getD v 0
        let B := P.getD ((v + 1) % P.length) 0
        (∀ x ∈ segment ℝ (projXY A) (projXY B), x ∉ Metric.closedBall pStar r_mid) ∨
        (∃ j : Fin k,
          (tagOf c v = (1, j.val, 0) ∧
            ∀ x ∈ segment ℝ (projXY A) (projXY B),
              x ∈ segment ℝ (projXY (Z_pt ⟨2 * j.val + 1, by omega⟩))
                            (projXY (W_pt ⟨2 * j.val + 1, by omega⟩))) ∨
          (tagOf c v = (1, j.val, (curledStrand j).length - 2) ∧
            ∀ x ∈ segment ℝ (projXY A) (projXY B),
              x ∈ segment ℝ (projXY (Z_pt ⟨2 * (nextIn j).val, by omega⟩))
                            (projXY (W_pt ⟨2 * (nextIn j).val, by omega⟩)))) := by
      intro c hc v hv hOS
      rcases hChartClass c hc v hv with ⟨b, hb, idx, hidx, htg, hp, hA, hB⟩ |
          ⟨j, t, ht, htg, hA, hB⟩ | ⟨_, _, _, _, htg, _⟩
      · left
        have hmem : bgRegPolys.getD b [] ∈ bgRegPolys := by
          rw [List.getD_eq_getElem _ [] hb]; exact List.getElem_mem hb
        intro x hx; rw [hA, hB] at hx; exact hZoneBg _ hmem idx hidx x hx
      · rcases hB with ⟨ht1, hB_eq⟩ | ⟨ht_end, _⟩
        · obtain ⟨hz0, hzL, hzOut⟩ := hZoneStrand j t ht1
          by_cases ht0 : t = 0
          · right; refine ⟨j, Or.inl ⟨by rwa [ht0] at htg, ?_⟩⟩
            intro x hx; rw [hA, hB_eq] at hx; exact hz0 ht0 x hx
          · by_cases htL : t = (curledStrand j).length - 2
            · right; refine ⟨j, Or.inr ⟨by rwa [htL] at htg, ?_⟩⟩
              intro x hx; rw [hA, hB_eq] at hx; rw [segment_symm]; exact hzL htL x hx
            · left; intro x hx; rw [hA, hB_eq] at hx; exact hzOut ht0 htL x hx
        · rcases hOS with ⟨_, _, _, _, htg0⟩ | ⟨jE, tE, htE1, htgE⟩
          · have := congrArg Prod.fst (htg.symm.trans htg0); omega
          · have heq := htg.symm.trans htgE
            rcases Prod.mk.inj heq with ⟨_, hsub⟩
            rcases Prod.mk.inj hsub with ⟨hj_v, ht_v⟩
            have hj_eq : j = jE := Fin.ext hj_v
            subst hj_eq ht_v; omega
      · rcases hOS with ⟨_, _, _, _, htg0⟩ | ⟨_, _, _, htg1⟩
        · have := congrArg Prod.fst (htg.symm.trans htg0); omega
        · have := congrArg Prod.fst (htg.symm.trans htg1); omega

    have hEChVsEOS : ∀ (j' : Fin k) (r : ℕ), r ≤ (chFn j').length →
        ∀ c₂ < polys.length, ∀ v₂ < (polys.getD c₂ []).length, isEOS c₂ v₂ →
        let P₂ := polys.getD c₂ []
        let A₂ := P₂.getD v₂ 0
        let B₂ := P₂.getD ((v₂ + 1) % P₂.length) 0
        ∀ x ∈ segment ℝ (projXY ((chChain j').getD r 0)) (projXY ((chChain j').getD (r + 1) 0)),
          x ∈ segment ℝ (projXY A₂) (projXY B₂) →
          ∃ s_leg : Fin (2 * k),
            x = projXY (Z_pt s_leg) ∧
            ((s_leg.val = 2 * (inOf j').val ∧ r = 0) ∨
             (s_leg.val = 2 * j'.val + 1 ∧ r = (chFn j').length)) := by
      intro j' r hr c₂ hc₂ v₂ hv₂ hOS₂
      dsimp only
      intro x hx_ch hx_os
      have hr_lt : r + 1 < (chChain j').length := by rw [hChChainLen]; omega
      have hx_ball : x ∈ Metric.closedBall pStar r_mid :=
        hBallSub ((hChEdgeGP j' r hr_lt).2 x hx_ch)
      rcases hEOSZone c₂ hc₂ v₂ hv₂ hOS₂ with hOut | ⟨j₂, ⟨_, hSeg⟩ | ⟨_, hSeg⟩⟩
      · exact False.elim (hOut x hx_os hx_ball)
      · obtain ⟨hx_eq, hcases⟩ :=
          hRadVsCh ⟨2 * j₂.val + 1, by omega⟩ j' r hr_lt x (hSeg x hx_os) x hx_ch rfl
        exact ⟨⟨2 * j₂.val + 1, by omega⟩, hx_eq, hcases⟩
      · obtain ⟨hx_eq, hcases⟩ :=
          hRadVsCh ⟨2 * (nextIn j₂).val, by omega⟩ j' r hr_lt x (hSeg x hx_os) x hx_ch rfl
        exact ⟨⟨2 * (nextIn j₂).val, by omega⟩, hx_eq, hcases⟩

    have hOpenEChDisjEOS : ∀ (j' : Fin k) (r : ℕ), r ≤ (chFn j').length →
        ∀ α ∈ Set.Ioo (0 : ℝ) 1,
        ∀ c₂ < polys.length, ∀ v₂ < (polys.getD c₂ []).length, isEOS c₂ v₂ →
        let P₂ := polys.getD c₂ []
        (1 - α) • projXY ((chChain j').getD r 0) + α • projXY ((chChain j').getD (r + 1) 0) ∉
          segment ℝ (projXY (P₂.getD v₂ 0)) (projXY (P₂.getD ((v₂ + 1) % P₂.length) 0)) := by
      intro j' r hr α hα c₂ hc₂ v₂ hv₂ hOS₂
      dsimp only
      intro hx_os
      have hr_lt : r + 1 < (chChain j').length := by rw [hChChainLen]; omega
      have hx_ch : (1 - α) • projXY ((chChain j').getD r 0) + α • projXY ((chChain j').getD (r + 1) 0) ∈
          segment ℝ (projXY ((chChain j').getD r 0)) (projXY ((chChain j').getD (r + 1) 0)) :=
        hAffineMemSeg _ _ α ⟨le_of_lt hα.1, le_of_lt hα.2⟩
      obtain ⟨s_leg, hx_eq, ⟨hs_val, rfl⟩ | ⟨hs_val, rfl⟩⟩ :=
        hEChVsEOS j' r hr c₂ hc₂ v₂ hv₂ hOS₂ _ hx_ch hx_os
      · have hs_eq : s_leg = ⟨2 * (inOf j').val, by omega⟩ := Fin.ext hs_val
        have hz_eq : Z_pt s_leg = (chChain j').getD 0 0 := by rw [hs_eq]; rfl
        rw [hz_eq] at hx_eq
        obtain ⟨_, ⟨_, hα0⟩ | ⟨h01, _⟩⟩ := hChVertOnEdge j' j' 0 (by rw [hChChainLen]; omega) 0 hr_lt
          α ⟨le_of_lt hα.1, le_of_lt hα.2⟩ hx_eq.symm
        · linarith [hα.1]
        · omega
      · have hs_eq : s_leg = ⟨2 * j'.val + 1, by omega⟩ := Fin.ext hs_val
        have hm_lt : (chFn j').length + 1 < (chChain j').length := by rw [hChChainLen]; omega
        have hz_eq : Z_pt s_leg = (chChain j').getD ((chFn j').length + 1) 0 := by
          rw [hs_eq, List.getD_eq_getElem _ 0 hm_lt]
          change Z_out j' = (Z_in (inOf j') :: (chFn j' ++ [Z_out j']))[(chFn j').length + 1]'_
          simp only [List.getElem_cons_succ]
          rw [List.getElem_append_right le_rfl]
          simp only [Nat.sub_self, List.getElem_singleton]
        rw [hz_eq] at hx_eq
        obtain ⟨_, ⟨hm_eq, _⟩ | ⟨_, hα1⟩⟩ := hChVertOnEdge j' j' ((chFn j').length + 1) hm_lt
          (chFn j').length hr_lt α ⟨le_of_lt hα.1, le_of_lt hα.2⟩ hx_eq.symm
        · omega
        · linarith [hα.2]

    refine ⟨hEmb, ?_, ?_, ?_⟩
    · intro P hP kv
      rw [List.mem_iff_getElem] at hP
      rcases hP with ⟨c, hc, rfl⟩
      have hPc : polys.getD c [] = polys[c]'hc := List.getD_eq_getElem polys [] hc
      have hkv : kv.val < (polys.getD c []).length := by rw [hPc]; exact kv.isLt
      have hmod : (kv.val + 1) % (polys[c]'hc).length < (polys[c]'hc).length :=
        Nat.mod_lt _ (Nat.zero_lt_of_lt kv.isLt)
      have hA_eq : (polys[c]'hc)[kv.val]'kv.isLt = (polys.getD c []).getD kv.val 0 := by
        rw [hPc, List.getD_eq_getElem _ 0 kv.isLt]
      have hB_eq : (polys[c]'hc)[(kv.val + 1) % (polys[c]'hc).length]'hmod =
          (polys.getD c []).getD ((kv.val + 1) % (polys.getD c []).length) 0 := by
        simp only [hPc]; rw [List.getD_eq_getElem _ 0 hmod]
      rw [hA_eq, hB_eq]
      rcases hEdgeSplit c hc kv.val hkv with hOS | ⟨j', r, hr, hA, hB, _⟩
      · have hOS_v : (∃ b < bgRegPolys.length, ∃ idx < (bgRegPolys.getD b []).length, tagOf c kv.val = (0, b, idx)) ∨
            (∃ j : Fin k, ∃ t < (curledStrand j).length, tagOf c kv.val = (1, j.val, t)) := by
          rcases hOS with h1 | ⟨j, t, ht1, htg⟩
          · exact Or.inl h1
          · exact Or.inr ⟨j, t, by omega, htg⟩
        obtain ⟨c', hc', v', hv', _, hAm, hBm⟩ := hLowMatch c hc kv.val hkv hOS_v
        rw [← hAm, ← hBm hOS]
        have hPc' : F_low.getD c' [] = F_low[c']'hc' := List.getD_eq_getElem F_low [] hc'
        have hv'_lt : v' < (F_low[c']'hc').length := by rwa [← hPc']
        have hmod' : (v' + 1) % (F_low[c']'hc').length < (F_low[c']'hc').length :=
          Nat.mod_lt _ (Nat.zero_lt_of_lt hv'_lt)
        simp only [hPc']
        rw [List.getD_eq_getElem _ 0 hv'_lt, List.getD_eq_getElem _ 0 hmod']
        exact hRegLow.2.1 (F_low[c']'hc') (List.getElem_mem hc') ⟨v', hv'_lt⟩
      · rw [hA, hB]
        exact (hChEdgeGP j' r (by rw [hChChainLen]; omega)).1
    · intro i kv jc s hs hproj
      have hPi_eq : polys.getD i.val [] = polys[i.val]'i.isLt := List.getD_eq_getElem polys [] i.isLt
      have hPj_eq : polys.getD jc.val [] = polys[jc.val]'jc.isLt := List.getD_eq_getElem polys [] jc.isLt
      have hPj_pos : 0 < (polys[jc.val]'jc.isLt).length := by
        have := (hEmb.2.1 _ (List.getElem_mem jc.isLt)).1; omega
      obtain ⟨hke, hα, hs_eq, hcur⟩ := hPlCurveIco (polys[jc.val]'jc.isLt) s hPj_pos hs
      let ke := (Int.floor s).toNat
      let α := s - (ke : ℝ)
      have hke_d : ke < (polys.getD jc.val []).length := by rwa [hPj_eq]
      have hkv_d : kv.val < (polys.getD i.val []).length := by rw [hPi_eq]; exact kv.isLt
      have hmod_j : (ke + 1) % (polys[jc.val]'jc.isLt).length < (polys[jc.val]'jc.isLt).length :=
        Nat.mod_lt _ hPj_pos
      have hVi : (polys[i.val]'i.isLt)[kv.val]'kv.isLt = (polys.getD i.val []).getD kv.val 0 := by
        rw [hPi_eq, List.getD_eq_getElem _ 0 kv.isLt]
      have hAj : (polys[jc.val]'jc.isLt)[ke]'hke = (polys.getD jc.val []).getD ke 0 := by
        rw [hPj_eq, List.getD_eq_getElem _ 0 hke]
      have hBj : (polys[jc.val]'jc.isLt)[(ke + 1) % (polys[jc.val]'jc.isLt).length]'hmod_j =
          (polys.getD jc.val []).getD ((ke + 1) % (polys.getD jc.val []).length) 0 := by
        simp only [hPj_eq]; rw [List.getD_eq_getElem _ 0 hmod_j]
      rw [hcur, hProjAffine, hVi, hAj, hBj] at hproj
      have hα_icc : α ∈ Set.Icc (0 : ℝ) 1 := ⟨hα.1, le_of_lt hα.2⟩
      rcases hEdgeSplit jc.val jc.isLt ke hke_d with hOS_e | ⟨j'₂, r₂, hr₂, hA₂, hB₂, hTag₂⟩
      · have hVOS_EOS :
            ((∃ b < bgRegPolys.length, ∃ idx < (bgRegPolys.getD b []).length, tagOf i.val kv.val = (0, b, idx)) ∨
             (∃ j : Fin k, ∃ t < (curledStrand j).length, tagOf i.val kv.val = (1, j.val, t))) →
            i = jc ∧ s = (kv.val : ℝ) := by
          intro hOS_v
          have hOS_ev : (∃ b < bgRegPolys.length, ∃ idx < (bgRegPolys.getD b []).length, tagOf jc.val ke = (0, b, idx)) ∨
              (∃ j : Fin k, ∃ t < (curledStrand j).length, tagOf jc.val ke = (1, j.val, t)) := by
            rcases hOS_e with h1 | ⟨j, t, ht1, htg⟩
            · exact Or.inl h1
            · exact Or.inr ⟨j, t, by omega, htg⟩
          obtain ⟨i', hi', kv', hkv', htg_i', hAi', _⟩ := hLowMatch i.val i.isLt kv.val hkv_d hOS_v
          obtain ⟨j', hj', ke', hke', htg_j', hAj', hBj'⟩ := hLowMatch jc.val jc.isLt ke hke_d hOS_ev
          have hPi'_eq : F_low.getD i' [] = F_low[i']'hi' := List.getD_eq_getElem F_low [] hi'
          have hPj'_eq : F_low.getD j' [] = F_low[j']'hj' := List.getD_eq_getElem F_low [] hj'
          have hkv'_lt : kv' < (F_low[i']'hi').length := by rwa [← hPi'_eq]
          have hke'_lt : ke' < (F_low[j']'hj').length := by rwa [← hPj'_eq]
          let s' : ℝ := (ke' : ℝ) + α
          have hs'_ico : s' ∈ Set.Ico (0 : ℝ) ((F_low[j']'hj').length : ℝ) := by
            have : (ke' : ℝ) + 1 ≤ ((F_low[j']'hj').length : ℝ) := by exact_mod_cast hke'_lt
            have hnn : (0 : ℝ) ≤ (ke' : ℝ) := Nat.cast_nonneg ke'
            exact ⟨by dsimp only [s']; linarith [hα.1], by dsimp only [s']; linarith [hα.2]⟩
          have hcur' : plCurve (F_low[j']'hj') s' =
              (1 - α) • ((F_low.getD j' []).getD ke' 0) +
                α • ((F_low.getD j' []).getD ((ke' + 1) % (F_low.getD j' []).length) 0) := by
            by_cases hα0 : α = 0
            · dsimp only [s']; rw [hα0, add_zero, hPlCurveAtIdx _ ke' hke'_lt]
              simp only [hPj'_eq, List.getD_eq_getElem _ 0 hke'_lt, sub_zero, one_smul, zero_smul, add_zero]
            · have hs'_ioo : s' ∈ Set.Ioo (ke' : ℝ) ((ke' : ℝ) + 1) :=
                ⟨by dsimp only [s']; linarith [lt_of_le_of_ne hα.1 (Ne.symm hα0)],
                 by dsimp only [s']; linarith [hα.2]⟩
              obtain ⟨_, _, hc'⟩ := hPlCurveIoo (F_low[j']'hj') ⟨ke', hke'_lt⟩ s' hs'_ioo
              have hsub : s' - (ke' : ℝ) = α := by dsimp only [s']; ring
              rw [hc', hsub]
              simp only [hPj'_eq]
              rw [List.getD_eq_getElem _ 0 hke'_lt,
                List.getD_eq_getElem _ 0 (Nat.mod_lt _ (Nat.zero_lt_of_lt hke'_lt))]
          have hproj' : projXY ((F_low[i']'hi')[kv']'hkv'_lt) = projXY (plCurve (F_low[j']'hj') s') := by
            have hv_eq : (F_low[i']'hi')[kv']'hkv'_lt = (polys.getD i.val []).getD kv.val 0 := by
              rw [← hAi']; simp only [hPi'_eq, List.getD_eq_getElem _ 0 hkv'_lt]
            rw [hv_eq, hcur', hProjAffine, hAj', hBj' hOS_e, hproj]
          obtain ⟨hij', hs'_eq⟩ := hRegLow.2.2.1 ⟨i', hi'⟩ ⟨kv', hkv'_lt⟩ ⟨j', hj'⟩ s' hs'_ico hproj'
          have hi'_eq : i' = j' := congrArg Fin.val hij'
          have hfl_s' : Int.floor s' = (ke' : ℤ) :=
            Int.floor_eq_iff.mpr ⟨by dsimp only [s']; push_cast; linarith [hα.1],
              by dsimp only [s']; push_cast; linarith [hα.2]⟩
          have hfl_kv' : Int.floor s' = (kv' : ℤ) := by
            rw [hs'_eq]; exact Int.floor_natCast kv'
          have hkv'_eq : kv' = ke' := by omega
          have hα0 : α = 0 := by dsimp only [s'] at hs'_eq; rw [hkv'_eq] at hs'_eq; linarith
          subst hi'_eq hkv'_eq
          obtain ⟨hic_eq, hkve_eq⟩ := hTagInj i.val i.isLt kv.val hkv_d jc.val jc.isLt ke hke_d
            (htg_i'.symm.trans htg_j')
          have hkve_r : ((Int.floor s).toNat : ℝ) = (kv.val : ℝ) := by exact_mod_cast hkve_eq.symm
          exact ⟨Fin.ext hic_eq, by dsimp only [α, ke] at hα0; linarith⟩
        rcases hChartClass i.val i.isLt kv.val hkv_d with ⟨b, hb, idx, hidx, htg, _⟩ |
            ⟨j₁, t₁, ht₁, htg₁, _⟩ | ⟨j'₁, m₁, hm₁_1, hm₁_2, _, hA₁, _⟩
        · exact hVOS_EOS (Or.inl ⟨b, hb, idx, hidx, htg⟩)
        · exact hVOS_EOS (Or.inr ⟨j₁, t₁, ht₁, htg₁⟩)
        · rw [hA₁] at hproj
          have hx_ch : projXY ((chChain j'₁).getD m₁ 0) ∈
              segment ℝ (projXY ((chChain j'₁).getD m₁ 0)) (projXY ((chChain j'₁).getD (m₁ + 1) 0)) :=
            left_mem_segment ℝ _ _
          have hx_os : projXY ((chChain j'₁).getD m₁ 0) ∈
              segment ℝ (projXY ((polys.getD jc.val []).getD ke 0))
                (projXY ((polys.getD jc.val []).getD ((ke + 1) % (polys.getD jc.val []).length) 0)) := by
            rw [hproj]; exact hAffineMemSeg _ _ α hα_icc
          obtain ⟨s_leg, hx_eq, ⟨_, hm0⟩ | ⟨hs_val, _⟩⟩ :=
            hEChVsEOS j'₁ m₁ hm₁_2 jc.val jc.isLt ke hke_d hOS_e _ hx_ch hx_os
          · omega
          · have hs_eq' : s_leg = ⟨2 * j'₁.val + 1, by omega⟩ := Fin.ext hs_val
            have hm_end_lt : (chFn j'₁).length + 1 < (chChain j'₁).length := by rw [hChChainLen]; omega
            have hz_eq : Z_pt s_leg = (chChain j'₁).getD ((chFn j'₁).length + 1) 0 := by
              rw [hs_eq', List.getD_eq_getElem _ 0 hm_end_lt]
              change Z_out j'₁ = (Z_in (inOf j'₁) :: (chFn j'₁ ++ [Z_out j'₁]))[(chFn j'₁).length + 1]'_
              simp only [List.getElem_cons_succ]
              rw [List.getElem_append_right le_rfl]
              simp only [Nat.sub_self, List.getElem_singleton]
            rw [hz_eq] at hx_eq
            have haff1 : projXY ((chChain j'₁).getD m₁ 0) =
                (1 - (1 : ℝ)) • projXY ((chChain j'₁).getD (chFn j'₁).length 0) +
                  (1 : ℝ) • projXY ((chChain j'₁).getD ((chFn j'₁).length + 1) 0) := by
              rw [hx_eq]; simp only [sub_self, zero_smul, one_smul, zero_add]
            obtain ⟨_, ⟨_, h10⟩ | ⟨hm_bad, _⟩⟩ := hChVertOnEdge j'₁ j'₁ m₁ (by rw [hChChainLen]; omega)
              (chFn j'₁).length hm_end_lt 1 ⟨zero_le_one, le_rfl⟩ haff1
            · norm_num at h10
            · omega
      · rw [hA₂, hB₂] at hproj
        have hr₂_lt : r₂ + 1 < (chChain j'₂).length := by rw [hChChainLen]; omega
        have hx_ball : projXY ((polys.getD i.val []).getD kv.val 0) ∈ Metric.closedBall pStar r_mid := by
          rw [hproj]
          exact hBallSub ((hChEdgeGP j'₂ r₂ hr₂_lt).2 _ (hAffineMemSeg _ _ α hα_icc))
        rcases hChartClass i.val i.isLt kv.val hkv_d with ⟨b, hb, idx, hidx, _, _, hA₁, _⟩ |
            ⟨j₁, t₁, ht₁, htg₁, hA₁, _⟩ | ⟨j'₁, m₁, hm₁_1, hm₁_2, htg₁, hA₁, _⟩
        · have hmem : bgRegPolys.getD b [] ∈ bgRegPolys := by
            rw [List.getD_eq_getElem _ [] hb]; exact List.getElem_mem hb
          rw [hA₁] at hx_ball
          exact False.elim (hZoneBg _ hmem idx hidx _ (left_mem_segment ℝ _ _) hx_ball)
        · have hge16 := hStrandGe16 j₁
          by_cases ht₁_0 : t₁ = 0
          · subst ht₁_0
            rw [hA₁, (hStrandEnds j₁).2.1] at hproj
            have hm_end : (chFn j₁).length + 1 < (chChain j₁).length := by rw [hChChainLen]; omega
            have hz_out : Z_pt ⟨2 * j₁.val + 1, by omega⟩ = (chChain j₁).getD ((chFn j₁).length + 1) 0 := by
              rw [List.getD_eq_getElem _ 0 hm_end]
              change Z_out j₁ = (Z_in (inOf j₁) :: (chFn j₁ ++ [Z_out j₁]))[(chFn j₁).length + 1]'_
              simp only [List.getElem_cons_succ]
              rw [List.getElem_append_right le_rfl]
              simp only [Nat.sub_self, List.getElem_singleton]
            rw [hz_out] at hproj
            obtain ⟨hj_eq, ⟨hm_eq, _⟩ | ⟨_, hα1⟩⟩ :=
              hChVertOnEdge j₁ j'₂ ((chFn j₁).length + 1) hm_end r₂ hr₂_lt α hα_icc hproj
            · subst hj_eq; omega
            · linarith [hα.2]
          · by_cases ht₁_last : t₁ = (curledStrand j₁).length - 1
            · subst ht₁_last
              obtain ⟨j'₁, hin₁⟩ := hBij.2 (nextIn j₁)
              have hz_in : Z_pt ⟨2 * (nextIn j₁).val, by omega⟩ = (chChain j'₁).getD 0 0 := by
                change Z_pt ⟨2 * (nextIn j₁).val, _⟩ = Z_pt ⟨2 * (inOf j'₁).val, _⟩
                congr 1; exact Fin.ext (by rw [hin₁])
              rw [hA₁, (hStrandEnds j₁).2.2, hz_in] at hproj
              obtain ⟨hj'_eq, ⟨hr₂0, hα0⟩ | ⟨h01, _⟩⟩ :=
                hChVertOnEdge j'₁ j'₂ 0 (by rw [hChChainLen]; omega) r₂ hr₂_lt α hα_icc hproj
              · subst hj'_eq
                have hr₂_zero : r₂ = 0 := hr₂0.symm
                subst hr₂_zero
                obtain ⟨hic_eq, hkve_eq⟩ := hEChInj i.val i.isLt kv.val hkv_d jc.val jc.isLt ke hke_d
                  j'₁ 0 (Or.inl ⟨rfl, j₁, hin₁, htg₁⟩) hTag₂
                have hkve_r : ((Int.floor s).toNat : ℝ) = (kv.val : ℝ) := by exact_mod_cast hkve_eq.symm
                exact ⟨Fin.ext hic_eq, by dsimp only [α, ke] at hα0; linarith⟩
              · omega
            · rw [hA₁] at hx_ball
              by_cases ht₁_pen : t₁ = (curledStrand j₁).length - 2
              · have ht_prev : t₁ - 1 + 1 < (curledStrand j₁).length := by omega
                have hsub1 : t₁ - 1 + 1 = t₁ := by omega
                have hmem_r : projXY ((curledStrand j₁).getD t₁ 0) ∈
                    segment ℝ (projXY ((curledStrand j₁).getD (t₁ - 1) 0))
                      (projXY ((curledStrand j₁).getD (t₁ - 1 + 1) 0)) := by
                  rw [hsub1]; exact right_mem_segment ℝ _ _
                exact False.elim ((hZoneStrand j₁ (t₁ - 1) ht_prev).2.2 (by omega) (by omega) _ hmem_r hx_ball)
              · have ht1_lt : t₁ + 1 < (curledStrand j₁).length := by omega
                exact False.elim ((hZoneStrand j₁ t₁ ht1_lt).2.2 ht₁_0 ht₁_pen _ (left_mem_segment ℝ _ _) hx_ball)
        · rw [hA₁] at hproj
          obtain ⟨hj'_eq, ⟨hm_eq, hα0⟩ | ⟨_, hα1⟩⟩ :=
            hChVertOnEdge j'₁ j'₂ m₁ (by rw [hChChainLen]; omega) r₂ hr₂_lt α hα_icc hproj
          · subst hj'_eq hm_eq
            obtain ⟨hic_eq, hkve_eq⟩ := hEChInj i.val i.isLt kv.val hkv_d jc.val jc.isLt ke hke_d
              j'₁ m₁ (Or.inr ⟨hm₁_1, htg₁⟩) hTag₂
            have hkve_r : ((Int.floor s).toNat : ℝ) = (kv.val : ℝ) := by exact_mod_cast hkve_eq.symm
            exact ⟨Fin.ext hic_eq, by dsimp only [α, ke] at hα0; linarith⟩
          · linarith [hα.2]
    · intro i₁ i₂ k₁ k₂ s₁ hs₁ s₂ hs₂ hne hproj
      obtain ⟨hα₁, hs₁_eq, hcur₁⟩ := hPlCurveIoo (polys[i₁.val]'i₁.isLt) k₁ s₁ hs₁
      obtain ⟨hα₂, hs₂_eq, hcur₂⟩ := hPlCurveIoo (polys[i₂.val]'i₂.isLt) k₂ s₂ hs₂
      let α₁ := s₁ - (k₁.val : ℝ)
      let α₂ := s₂ - (k₂.val : ℝ)
      have hP₁_eq : polys.getD i₁.val [] = polys[i₁.val]'i₁.isLt := List.getD_eq_getElem polys [] i₁.isLt
      have hP₂_eq : polys.getD i₂.val [] = polys[i₂.val]'i₂.isLt := List.getD_eq_getElem polys [] i₂.isLt
      have hk₁_d : k₁.val < (polys.getD i₁.val []).length := by rw [hP₁_eq]; exact k₁.isLt
      have hk₂_d : k₂.val < (polys.getD i₂.val []).length := by rw [hP₂_eq]; exact k₂.isLt
      have hA₁_eq : (polys[i₁.val]'i₁.isLt)[k₁.val]'k₁.isLt = (polys.getD i₁.val []).getD k₁.val 0 := by
        rw [hP₁_eq, List.getD_eq_getElem _ 0 k₁.isLt]
      have hB₁_eq : (polys[i₁.val]'i₁.isLt)[(k₁.val + 1) % (polys[i₁.val]'i₁.isLt).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₁.isLt)) =
          (polys.getD i₁.val []).getD ((k₁.val + 1) % (polys.getD i₁.val []).length) 0 := by
        simp only [hP₁_eq]; rw [List.getD_eq_getElem _ 0 (Nat.mod_lt _ (Nat.zero_lt_of_lt k₁.isLt))]
      have hA₂_eq : (polys[i₂.val]'i₂.isLt)[k₂.val]'k₂.isLt = (polys.getD i₂.val []).getD k₂.val 0 := by
        rw [hP₂_eq, List.getD_eq_getElem _ 0 k₂.isLt]
      have hB₂_eq : (polys[i₂.val]'i₂.isLt)[(k₂.val + 1) % (polys[i₂.val]'i₂.isLt).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₂.isLt)) =
          (polys.getD i₂.val []).getD ((k₂.val + 1) % (polys.getD i₂.val []).length) 0 := by
        simp only [hP₂_eq]; rw [List.getD_eq_getElem _ 0 (Nat.mod_lt _ (Nat.zero_lt_of_lt k₂.isLt))]
      have hproj_aff :
          (1 - α₁) • projXY ((polys.getD i₁.val []).getD k₁.val 0) +
              α₁ • projXY ((polys.getD i₁.val []).getD ((k₁.val + 1) % (polys.getD i₁.val []).length) 0) =
          (1 - α₂) • projXY ((polys.getD i₂.val []).getD k₂.val 0) +
              α₂ • projXY ((polys.getD i₂.val []).getD ((k₂.val + 1) % (polys.getD i₂.val []).length) 0) := by
        have h := hproj
        rw [hcur₁, hcur₂, hProjAffine, hProjAffine, hA₁_eq, hB₁_eq, hA₂_eq, hB₂_eq] at h
        exact h
      have hBothEOS : isEOS i₁.val k₁.val ∧ isEOS i₂.val k₂.val := by
        rcases hEdgeSplit i₁.val i₁.isLt k₁.val hk₁_d with hOS₁ | ⟨j'₁, r₁, hr₁, hA₁, hB₁, hTag₁⟩
        · refine ⟨hOS₁, ?_⟩
          rcases hEdgeSplit i₂.val i₂.isLt k₂.val hk₂_d with hOS₂ | ⟨j'₂, r₂, hr₂, hA₂, hB₂, _⟩
          · exact hOS₂
          · rw [hA₂, hB₂] at hproj_aff
            have hmem₁ : (1 - α₂) • projXY ((chChain j'₂).getD r₂ 0) + α₂ • projXY ((chChain j'₂).getD (r₂ + 1) 0) ∈
                segment ℝ (projXY ((polys.getD i₁.val []).getD k₁.val 0))
                  (projXY ((polys.getD i₁.val []).getD ((k₁.val + 1) % (polys.getD i₁.val []).length) 0)) := by
              rw [← hproj_aff]; exact hAffineMemSeg _ _ α₁ ⟨le_of_lt hα₁.1, le_of_lt hα₁.2⟩
            exact False.elim (hOpenEChDisjEOS j'₂ r₂ hr₂ α₂ hα₂ i₁.val i₁.isLt k₁.val hk₁_d hOS₁ hmem₁)
        · rcases hEdgeSplit i₂.val i₂.isLt k₂.val hk₂_d with hOS₂ | ⟨j'₂, r₂, hr₂, hA₂, hB₂, hTag₂⟩
          · rw [hA₁, hB₁] at hproj_aff
            have hmem₂ : (1 - α₁) • projXY ((chChain j'₁).getD r₁ 0) + α₁ • projXY ((chChain j'₁).getD (r₁ + 1) 0) ∈
                segment ℝ (projXY ((polys.getD i₂.val []).getD k₂.val 0))
                  (projXY ((polys.getD i₂.val []).getD ((k₂.val + 1) % (polys.getD i₂.val []).length) 0)) := by
              rw [hproj_aff]; exact hAffineMemSeg _ _ α₂ ⟨le_of_lt hα₂.1, le_of_lt hα₂.2⟩
            exact False.elim (hOpenEChDisjEOS j'₁ r₁ hr₁ α₁ hα₁ i₂.val i₂.isLt k₂.val hk₂_d hOS₂ hmem₂)
          · rw [hA₁, hB₁, hA₂, hB₂] at hproj_aff
            obtain ⟨hj'_eq, hr_eq, hα_eq⟩ := hChOpenGP j'₁ j'₂ r₁ r₂
              (by rw [hChChainLen]; omega) (by rw [hChChainLen]; omega) α₁ hα₁ α₂ hα₂ hproj_aff
            subst hj'_eq hr_eq
            obtain ⟨hi_eq, hk_eq⟩ := hEChInj i₁.val i₁.isLt k₁.val hk₁_d i₂.val i₂.isLt k₂.val hk₂_d
              j'₁ r₁ hTag₁ hTag₂
            have hk_r : (k₁.val : ℝ) = (k₂.val : ℝ) := by exact_mod_cast hk_eq
            exact False.elim (hne (Prod.ext hi_eq (by dsimp only [α₁, α₂] at hα_eq; linarith)))
      have hOS_v₁ : (∃ b < bgRegPolys.length, ∃ idx < (bgRegPolys.getD b []).length, tagOf i₁.val k₁.val = (0, b, idx)) ∨
          (∃ j : Fin k, ∃ t < (curledStrand j).length, tagOf i₁.val k₁.val = (1, j.val, t)) := by
        rcases hBothEOS.1 with h1 | ⟨j, t, ht1, htg⟩
        · exact Or.inl h1
        · exact Or.inr ⟨j, t, by omega, htg⟩
      have hOS_v₂ : (∃ b < bgRegPolys.length, ∃ idx < (bgRegPolys.getD b []).length, tagOf i₂.val k₂.val = (0, b, idx)) ∨
          (∃ j : Fin k, ∃ t < (curledStrand j).length, tagOf i₂.val k₂.val = (1, j.val, t)) := by
        rcases hBothEOS.2 with h1 | ⟨j, t, ht1, htg⟩
        · exact Or.inl h1
        · exact Or.inr ⟨j, t, by omega, htg⟩
      obtain ⟨i'₁, hi'₁, k'₁, hk'₁, htg'₁, hA'₁, hB'₁⟩ := hLowMatch i₁.val i₁.isLt k₁.val hk₁_d hOS_v₁
      obtain ⟨i'₂, hi'₂, k'₂, hk'₂, htg'₂, hA'₂, hB'₂⟩ := hLowMatch i₂.val i₂.isLt k₂.val hk₂_d hOS_v₂
      have hP'₁_eq : F_low.getD i'₁ [] = F_low[i'₁]'hi'₁ := List.getD_eq_getElem F_low [] hi'₁
      have hP'₂_eq : F_low.getD i'₂ [] = F_low[i'₂]'hi'₂ := List.getD_eq_getElem F_low [] hi'₂
      have hk'₁_lt : k'₁ < (F_low[i'₁]'hi'₁).length := by rwa [← hP'₁_eq]
      have hk'₂_lt : k'₂ < (F_low[i'₂]'hi'₂).length := by rwa [← hP'₂_eq]
      let s'₁ : ℝ := (k'₁ : ℝ) + α₁
      let s'₂ : ℝ := (k'₂ : ℝ) + α₂
      have hs'₁_ioo : s'₁ ∈ Set.Ioo (k'₁ : ℝ) ((k'₁ : ℝ) + 1) :=
        ⟨by dsimp only [s'₁]; linarith [hα₁.1], by dsimp only [s'₁]; linarith [hα₁.2]⟩
      have hs'₂_ioo : s'₂ ∈ Set.Ioo (k'₂ : ℝ) ((k'₂ : ℝ) + 1) :=
        ⟨by dsimp only [s'₂]; linarith [hα₂.1], by dsimp only [s'₂]; linarith [hα₂.2]⟩
      have hne' : (i'₁, s'₁) ≠ (i'₂, s'₂) := by
        intro heq
        rcases Prod.mk.inj heq with ⟨hi'_eq, hs'_eq⟩
        have hfl₁ : Int.floor s'₁ = (k'₁ : ℤ) := Int.floor_eq_iff.mpr ⟨le_of_lt hs'₁_ioo.1, hs'₁_ioo.2⟩
        have hfl₂ : Int.floor s'₂ = (k'₂ : ℤ) := Int.floor_eq_iff.mpr ⟨le_of_lt hs'₂_ioo.1, hs'₂_ioo.2⟩
        rw [hs'_eq] at hfl₁
        have hk'_eq : k'₁ = k'₂ := by omega
        have hα_eq : α₁ = α₂ := by dsimp only [s'₁, s'₂] at hs'_eq; rw [hk'_eq] at hs'_eq; linarith
        subst hi'_eq hk'_eq
        obtain ⟨hi_eq, hk_eq⟩ := hTagInj i₁.val i₁.isLt k₁.val hk₁_d i₂.val i₂.isLt k₂.val hk₂_d
          (htg'₁.symm.trans htg'₂)
        have hk_r : (k₁.val : ℝ) = (k₂.val : ℝ) := by exact_mod_cast hk_eq
        exact hne (Prod.ext hi_eq (by dsimp only [α₁, α₂] at hα_eq; linarith))
      obtain ⟨_, _, hcur'₁⟩ := hPlCurveIoo (F_low[i'₁]'hi'₁) ⟨k'₁, hk'₁_lt⟩ s'₁ hs'₁_ioo
      obtain ⟨_, _, hcur'₂⟩ := hPlCurveIoo (F_low[i'₂]'hi'₂) ⟨k'₂, hk'₂_lt⟩ s'₂ hs'₂_ioo
      have hsub'₁ : s'₁ - (k'₁ : ℝ) = α₁ := by dsimp only [s'₁]; ring
      have hsub'₂ : s'₂ - (k'₂ : ℝ) = α₂ := by dsimp only [s'₂]; ring
      have hA'₁_elem : (F_low[i'₁]'hi'₁)[k'₁]'hk'₁_lt = (polys.getD i₁.val []).getD k₁.val 0 := by
        rw [← hA'₁]; simp only [hP'₁_eq, List.getD_eq_getElem _ 0 hk'₁_lt]
      have hB'₁_elem : (F_low[i'₁]'hi'₁)[(k'₁ + 1) % (F_low[i'₁]'hi'₁).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk'₁_lt)) =
          (polys.getD i₁.val []).getD ((k₁.val + 1) % (polys.getD i₁.val []).length) 0 := by
        rw [← hB'₁ hBothEOS.1]
        simp only [hP'₁_eq]; rw [List.getD_eq_getElem _ 0 (Nat.mod_lt _ (Nat.zero_lt_of_lt hk'₁_lt))]
      have hA'₂_elem : (F_low[i'₂]'hi'₂)[k'₂]'hk'₂_lt = (polys.getD i₂.val []).getD k₂.val 0 := by
        rw [← hA'₂]; simp only [hP'₂_eq, List.getD_eq_getElem _ 0 hk'₂_lt]
      have hB'₂_elem : (F_low[i'₂]'hi'₂)[(k'₂ + 1) % (F_low[i'₂]'hi'₂).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk'₂_lt)) =
          (polys.getD i₂.val []).getD ((k₂.val + 1) % (polys.getD i₂.val []).length) 0 := by
        rw [← hB'₂ hBothEOS.2]
        simp only [hP'₂_eq]; rw [List.getD_eq_getElem _ 0 (Nat.mod_lt _ (Nat.zero_lt_of_lt hk'₂_lt))]
      have hproj_low : projXY (plCurve (F_low[i'₁]'hi'₁) s'₁) = projXY (plCurve (F_low[i'₂]'hi'₂) s'₂) := by
        rw [hcur'₁, hcur'₂, hsub'₁, hsub'₂, hProjAffine, hProjAffine,
          hA'₁_elem, hB'₁_elem, hA'₂_elem, hB'₂_elem]
        exact hproj_aff
      obtain ⟨hdet_low, h3rd_low⟩ :=
        hRegLow.2.2.2 ⟨i'₁, hi'₁⟩ ⟨i'₂, hi'₂⟩ ⟨k'₁, hk'₁_lt⟩ ⟨k'₂, hk'₂_lt⟩ s'₁ hs'₁_ioo s'₂ hs'₂_ioo hne' hproj_low
      dsimp only at hdet_low ⊢
      rw [hA'₁_elem, hB'₁_elem, hA'₂_elem, hB'₂_elem, ← hA₁_eq, ← hB₁_eq, ← hA₂_eq, ← hB₂_eq] at hdet_low
      refine ⟨hdet_low, ?_⟩
      intro i₃ s₃ hs₃ hproj₃
      have hP₃_pos : 0 < (polys[i₃.val]'i₃.isLt).length := by
        have := (hEmb.2.1 _ (List.getElem_mem i₃.isLt)).1; omega
      obtain ⟨hk₃, hα₃, hs₃_eq, hcur₃⟩ := hPlCurveIco (polys[i₃.val]'i₃.isLt) s₃ hP₃_pos hs₃
      let k₃ := (Int.floor s₃).toNat
      let α₃ := s₃ - (k₃ : ℝ)
      by_cases hα₃_0 : α₃ = 0
      · have hs₃_k : s₃ = (k₃ : ℝ) := by dsimp only [α₃] at hα₃_0; linarith
        have hcur₃_v : plCurve (polys[i₃.val]'i₃.isLt) s₃ = (polys[i₃.val]'i₃.isLt)[k₃]'hk₃ := by
          rw [hs₃_k]; exact hPlCurveAtIdx _ k₃ hk₃
        rw [hcur₃_v] at hproj₃
        have hP₃_eq : polys.getD i₃.val [] = polys[i₃.val]'i₃.isLt := List.getD_eq_getElem polys [] i₃.isLt
        have hk₃_d : k₃ < (polys.getD i₃.val []).length := by rwa [hP₃_eq]
        have hV₃ : (polys[i₃.val]'i₃.isLt)[k₃]'hk₃ = (polys.getD i₃.val []).getD k₃ 0 := by
          rw [hP₃_eq, List.getD_eq_getElem _ 0 hk₃]
        have hKillVOS :
            ((∃ b < bgRegPolys.length, ∃ idx < (bgRegPolys.getD b []).length, tagOf i₃.val k₃ = (0, b, idx)) ∨
             (∃ j : Fin k, ∃ t < (curledStrand j).length, tagOf i₃.val k₃ = (1, j.val, t))) → False := by
          intro hOS_v₃
          obtain ⟨i'₃, hi'₃, k'₃, hk'₃, _, hA'₃, _⟩ := hLowMatch i₃.val i₃.isLt k₃ hk₃_d hOS_v₃
          have hP'₃_eq : F_low.getD i'₃ [] = F_low[i'₃]'hi'₃ := List.getD_eq_getElem F_low [] hi'₃
          have hk'₃_lt : k'₃ < (F_low[i'₃]'hi'₃).length := by rwa [← hP'₃_eq]
          have hs'₁_ico : s'₁ ∈ Set.Ico (0 : ℝ) ((F_low[i'₁]'hi'₁).length : ℝ) := by
            have : (k'₁ : ℝ) + 1 ≤ ((F_low[i'₁]'hi'₁).length : ℝ) := by exact_mod_cast hk'₁_lt
            have hnn : (0 : ℝ) ≤ (k'₁ : ℝ) := Nat.cast_nonneg k'₁
            exact ⟨by linarith [hs'₁_ioo.1], by linarith [hs'₁_ioo.2]⟩
          have hproj_v : projXY ((F_low[i'₃]'hi'₃)[k'₃]'hk'₃_lt) = projXY (plCurve (F_low[i'₁]'hi'₁) s'₁) := by
            have hv_eq : (F_low[i'₃]'hi'₃)[k'₃]'hk'₃_lt = (polys[i₃.val]'i₃.isLt)[k₃]'hk₃ := by
              rw [hV₃, ← hA'₃]; simp only [hP'₃_eq, List.getD_eq_getElem _ 0 hk'₃_lt]
            rw [hv_eq, hproj₃, hcur₁, hProjAffine, hA₁_eq, hB₁_eq,
              hcur'₁, hsub'₁, hProjAffine, hA'₁_elem, hB'₁_elem]
          obtain ⟨_, hs'₁_int⟩ := hRegLow.2.2.1 ⟨i'₃, hi'₃⟩ ⟨k'₃, hk'₃_lt⟩ ⟨i'₁, hi'₁⟩ s'₁ hs'₁_ico hproj_v
          have hflA : Int.floor s'₁ = (k'₁ : ℤ) := Int.floor_eq_iff.mpr ⟨le_of_lt hs'₁_ioo.1, hs'₁_ioo.2⟩
          have hflB : Int.floor s'₁ = (k'₃ : ℤ) := by rw [hs'₁_int]; exact Int.floor_natCast k'₃
          have hk'_eq : k'₁ = k'₃ := by omega
          rw [hk'_eq] at hs'₁_ioo
          linarith [hs'₁_ioo.1, hs'₁_int]
        rcases hChartClass i₃.val i₃.isLt k₃ hk₃_d with ⟨b₃, hb₃, idx₃, hidx₃, htg₃, _⟩ |
            ⟨j₃, t₃, ht₃, htg₃, _⟩ | ⟨j'₃, m₃, hm₃_1, hm₃_2, _, hA₃, _⟩
        · exact False.elim (hKillVOS (Or.inl ⟨b₃, hb₃, idx₃, hidx₃, htg₃⟩))
        · exact False.elim (hKillVOS (Or.inr ⟨j₃, t₃, ht₃, htg₃⟩))
        · rw [hV₃, hA₃, hcur₁, hProjAffine, hA₁_eq, hB₁_eq] at hproj₃
          have hx_ch : projXY ((chChain j'₃).getD m₃ 0) ∈
              segment ℝ (projXY ((chChain j'₃).getD m₃ 0)) (projXY ((chChain j'₃).getD (m₃ + 1) 0)) :=
            left_mem_segment ℝ _ _
          have hx_os : projXY ((chChain j'₃).getD m₃ 0) ∈
              segment ℝ (projXY ((polys.getD i₁.val []).getD k₁.val 0))
                (projXY ((polys.getD i₁.val []).getD ((k₁.val + 1) % (polys.getD i₁.val []).length) 0)) := by
            rw [hproj₃]; exact hAffineMemSeg _ _ α₁ ⟨le_of_lt hα₁.1, le_of_lt hα₁.2⟩
          obtain ⟨s_leg, hx_eq, ⟨_, hm0⟩ | ⟨hs_val, _⟩⟩ :=
            hEChVsEOS j'₃ m₃ hm₃_2 i₁.val i₁.isLt k₁.val hk₁_d hBothEOS.1 _ hx_ch hx_os
          · omega
          · have hs_eq' : s_leg = ⟨2 * j'₃.val + 1, by omega⟩ := Fin.ext hs_val
            have hm_end_lt : (chFn j'₃).length + 1 < (chChain j'₃).length := by rw [hChChainLen]; omega
            have hz_eq : Z_pt s_leg = (chChain j'₃).getD ((chFn j'₃).length + 1) 0 := by
              rw [hs_eq', List.getD_eq_getElem _ 0 hm_end_lt]
              change Z_out j'₃ = (Z_in (inOf j'₃) :: (chFn j'₃ ++ [Z_out j'₃]))[(chFn j'₃).length + 1]'_
              simp only [List.getElem_cons_succ]
              rw [List.getElem_append_right le_rfl]
              simp only [Nat.sub_self, List.getElem_singleton]
            rw [hz_eq] at hx_eq
            have haff1 : projXY ((chChain j'₃).getD m₃ 0) =
                (1 - (1 : ℝ)) • projXY ((chChain j'₃).getD (chFn j'₃).length 0) +
                  (1 : ℝ) • projXY ((chChain j'₃).getD ((chFn j'₃).length + 1) 0) := by
              rw [hx_eq]; simp only [sub_self, zero_smul, one_smul, zero_add]
            obtain ⟨_, ⟨_, h10⟩ | ⟨hm_bad, _⟩⟩ := hChVertOnEdge j'₃ j'₃ m₃ (by rw [hChChainLen]; omega)
              (chFn j'₃).length hm_end_lt 1 ⟨zero_le_one, le_rfl⟩ haff1
            · norm_num at h10
            · omega
      · have hα₃_ioo : α₃ ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hα₃.1 (Ne.symm hα₃_0), hα₃.2⟩
        have hP₃_eq : polys.getD i₃.val [] = polys[i₃.val]'i₃.isLt := List.getD_eq_getElem polys [] i₃.isLt
        have hk₃_d : k₃ < (polys.getD i₃.val []).length := by rwa [hP₃_eq]
        have hA₃_eq : (polys[i₃.val]'i₃.isLt)[k₃]'hk₃ = (polys.getD i₃.val []).getD k₃ 0 := by
          rw [hP₃_eq, List.getD_eq_getElem _ 0 hk₃]
        have hB₃_eq : (polys[i₃.val]'i₃.isLt)[(k₃ + 1) % (polys[i₃.val]'i₃.isLt).length]'(Nat.mod_lt _ hP₃_pos) =
            (polys.getD i₃.val []).getD ((k₃ + 1) % (polys.getD i₃.val []).length) 0 := by
          simp only [hP₃_eq]; rw [List.getD_eq_getElem _ 0 (Nat.mod_lt _ hP₃_pos)]
        have hOS₃ : isEOS i₃.val k₃ := by
          rcases hEdgeSplit i₃.val i₃.isLt k₃ hk₃_d with hOS | ⟨j'₃, r₃, hr₃, hA₃, hB₃, _⟩
          · exact hOS
          · rw [hcur₃, hProjAffine, hA₃_eq, hB₃_eq, hA₃, hB₃, hcur₁, hProjAffine, hA₁_eq, hB₁_eq] at hproj₃
            have hmem₁ : (1 - α₃) • projXY ((chChain j'₃).getD r₃ 0) + α₃ • projXY ((chChain j'₃).getD (r₃ + 1) 0) ∈
                segment ℝ (projXY ((polys.getD i₁.val []).getD k₁.val 0))
                  (projXY ((polys.getD i₁.val []).getD ((k₁.val + 1) % (polys.getD i₁.val []).length) 0)) := by
              rw [hproj₃]; exact hAffineMemSeg _ _ α₁ ⟨le_of_lt hα₁.1, le_of_lt hα₁.2⟩
            exact False.elim (hOpenEChDisjEOS j'₃ r₃ hr₃ α₃ hα₃_ioo i₁.val i₁.isLt k₁.val hk₁_d hBothEOS.1 hmem₁)
        have hOS_v₃ : (∃ b < bgRegPolys.length, ∃ idx < (bgRegPolys.getD b []).length, tagOf i₃.val k₃ = (0, b, idx)) ∨
            (∃ j : Fin k, ∃ t < (curledStrand j).length, tagOf i₃.val k₃ = (1, j.val, t)) := by
          rcases hOS₃ with h1 | ⟨j, t, ht1, htg⟩
          · exact Or.inl h1
          · exact Or.inr ⟨j, t, by omega, htg⟩
        obtain ⟨i'₃, hi'₃, k'₃, hk'₃, htg'₃, hA'₃, hB'₃⟩ := hLowMatch i₃.val i₃.isLt k₃ hk₃_d hOS_v₃
        have hP'₃_eq : F_low.getD i'₃ [] = F_low[i'₃]'hi'₃ := List.getD_eq_getElem F_low [] hi'₃
        have hk'₃_lt : k'₃ < (F_low[i'₃]'hi'₃).length := by rwa [← hP'₃_eq]
        let s'₃ : ℝ := (k'₃ : ℝ) + α₃
        have hs'₃_ioo : s'₃ ∈ Set.Ioo (k'₃ : ℝ) ((k'₃ : ℝ) + 1) :=
          ⟨by dsimp only [s'₃]; linarith [hα₃_ioo.1], by dsimp only [s'₃]; linarith [hα₃_ioo.2]⟩
        have hs'₃_ico : s'₃ ∈ Set.Ico (0 : ℝ) ((F_low[i'₃]'hi'₃).length : ℝ) := by
          have : (k'₃ : ℝ) + 1 ≤ ((F_low[i'₃]'hi'₃).length : ℝ) := by exact_mod_cast hk'₃_lt
          have hnn : (0 : ℝ) ≤ (k'₃ : ℝ) := Nat.cast_nonneg k'₃
          exact ⟨by linarith [hs'₃_ioo.1], by linarith [hs'₃_ioo.2]⟩
        obtain ⟨_, _, hcur'₃⟩ := hPlCurveIoo (F_low[i'₃]'hi'₃) ⟨k'₃, hk'₃_lt⟩ s'₃ hs'₃_ioo
        have hsub'₃ : s'₃ - (k'₃ : ℝ) = α₃ := by dsimp only [s'₃]; ring
        have hproj'₃ : projXY (plCurve (F_low[i'₃]'hi'₃) s'₃) = projXY (plCurve (F_low[i'₁]'hi'₁) s'₁) := by
          have hA'₃_elem : (F_low[i'₃]'hi'₃)[k'₃]'hk'₃_lt = (polys.getD i₃.val []).getD k₃ 0 := by
            rw [← hA'₃]; simp only [hP'₃_eq, List.getD_eq_getElem _ 0 hk'₃_lt]
          have hB'₃_elem : (F_low[i'₃]'hi'₃)[(k'₃ + 1) % (F_low[i'₃]'hi'₃).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk'₃_lt)) =
              (polys.getD i₃.val []).getD ((k₃ + 1) % (polys.getD i₃.val []).length) 0 := by
            rw [← hB'₃ hOS₃]
            simp only [hP'₃_eq]; rw [List.getD_eq_getElem _ 0 (Nat.mod_lt _ (Nat.zero_lt_of_lt hk'₃_lt))]
          rw [hcur'₃, hsub'₃, hProjAffine, hA'₃_elem, hB'₃_elem,
            hcur'₁, hsub'₁, hProjAffine, hA'₁_elem, hB'₁_elem]
          rw [hcur₃, hProjAffine, hA₃_eq, hB₃_eq, hcur₁, hProjAffine, hA₁_eq, hB₁_eq] at hproj₃
          exact hproj₃
        rcases h3rd_low ⟨i'₃, hi'₃⟩ s'₃ hs'₃_ico hproj'₃ with ⟨hi'_eq, hs'_eq⟩ | ⟨hi'_eq, hs'_eq⟩
        · left
          have hi'_v : i'₃ = i'₁ := congrArg Fin.val hi'_eq
          have hfl₃ : Int.floor s'₃ = (k'₃ : ℤ) := Int.floor_eq_iff.mpr ⟨le_of_lt hs'₃_ioo.1, hs'₃_ioo.2⟩
          have hfl₁ : Int.floor s'₁ = (k'₁ : ℤ) := Int.floor_eq_iff.mpr ⟨le_of_lt hs'₁_ioo.1, hs'₁_ioo.2⟩
          rw [hs'_eq] at hfl₃
          have hk'_v : k'₃ = k'₁ := by omega
          have hα_v : α₃ = α₁ := by dsimp only [s'₃, s'₁] at hs'_eq; rw [hk'_v] at hs'_eq; linarith
          subst hi'_v hk'_v
          obtain ⟨hi_eq, hk_eq⟩ := hTagInj i₃.val i₃.isLt k₃ hk₃_d i₁.val i₁.isLt k₁.val hk₁_d
            (htg'₃.symm.trans htg'₁)
          have hk_r : ((Int.floor s₃).toNat : ℝ) = (k₁.val : ℝ) := by exact_mod_cast hk_eq
          exact ⟨Fin.ext hi_eq, by dsimp only [α₃, k₃, α₁] at hα_v; linarith⟩
        · right
          have hi'_v : i'₃ = i'₂ := congrArg Fin.val hi'_eq
          have hfl₃ : Int.floor s'₃ = (k'₃ : ℤ) := Int.floor_eq_iff.mpr ⟨le_of_lt hs'₃_ioo.1, hs'₃_ioo.2⟩
          have hfl₂ : Int.floor s'₂ = (k'₂ : ℤ) := Int.floor_eq_iff.mpr ⟨le_of_lt hs'₂_ioo.1, hs'₂_ioo.2⟩
          rw [hs'_eq] at hfl₃
          have hk'_v : k'₃ = k'₂ := by omega
          have hα_v : α₃ = α₂ := by dsimp only [s'₃, s'₂] at hs'_eq; rw [hk'_v] at hs'_eq; linarith
          subst hi'_v hk'_v
          obtain ⟨hi_eq, hk_eq⟩ := hTagInj i₃.val i₃.isLt k₃ hk₃_d i₂.val i₂.isLt k₂.val hk₂_d
            (htg'₃.symm.trans htg'₂)
          have hk_r : ((Int.floor s₃).toNat : ℝ) = (k₂.val : ℝ) := by exact_mod_cast hk_eq
          exact ⟨Fin.ext hi_eq, by dsimp only [α₃, k₃, α₂] at hα_v; linarith⟩

  have hPartS5 : ∀ {k : ℕ}
      (nextIn : Equiv.Perm (Fin k))
      (_hCurl : LegCurlGadgetSpec)
      (δ_curl : ℝ) (_hδ_in : δ_curl ∈ Set.Ioo (0 : ℝ) (1 / 8))
      (pStar : ℝ × ℝ) (r_mid : ℝ) (_hr_mid_pos : 0 < r_mid)
      (W_pt Z_pt : Fin (2 * k) → R3)
      (inLeg outLeg extRegPts curledStrand chFn : Fin k → List R3)
      (gadOf : Fin (2 * k) → List R3)
      (_hGadDef : ∀ s : Fin (2 * k),
        gadOf s = if s.val % 2 = 0 then inLeg ⟨s.val / 2, by omega⟩ else outLeg ⟨s.val / 2, by omega⟩)
      (bgRegPolys polys starComps : List (List R3))
      (inOf : Fin k → Fin k)
      (numStar : ℕ) (_hStarCompsLen : starComps.length = numStar)
      (tagOf : ℕ → ℕ → ℕ × ℕ × ℕ),
      (∀ j : Fin k, 2 ≤ (extRegPts j).length) →
      (∀ s : Fin (2 * k),
        let P_lo := if s.val % 2 = 0 then W_pt s else Z_pt s
        let P_hi := if s.val % 2 = 0 then Z_pt s else W_pt s
        gadOf s = legCurlGadget P_lo P_hi δ_curl ∧ projXY P_hi ≠ projXY P_lo) →
      (∀ j : Fin k,
        (inLeg j).length = 7 ∧
        (inLeg j).getD 0 0 = W_pt ⟨2 * j.val, by omega⟩ ∧
        (inLeg j).getD 6 0 = Z_pt ⟨2 * j.val, by omega⟩) →
      (∀ j : Fin k,
        (outLeg j).length = 7 ∧
        (outLeg j).getD 0 0 = Z_pt ⟨2 * j.val + 1, by omega⟩ ∧
        (outLeg j).getD 6 0 = W_pt ⟨2 * j.val + 1, by omega⟩) →
      (∀ j : Fin k,
        (curledStrand j).length = 14 + (extRegPts j).length ∧ 16 ≤ (curledStrand j).length) →
      (∀ j : Fin k,
        (∀ m < 7, (curledStrand j).getD m 0 = (outLeg j).getD m 0) ∧
        (∀ idx < (extRegPts j).length, (curledStrand j).getD (7 + idx) 0 = (extRegPts j).getD idx 0) ∧
        (∀ m < 7,
          (curledStrand j).getD (7 + (extRegPts j).length + m) 0 = (inLeg (nextIn j)).getD m 0)) →
      (∀ j : Fin k, ∀ idx : ℕ, idx + 1 < (curledStrand j).length →
        let a := projXY ((curledStrand j).getD idx 0)
        let b := projXY ((curledStrand j).getD (idx + 1) 0)
        (idx = 0 → ∀ x ∈ segment ℝ a b,
          x ∈ segment ℝ (projXY (Z_pt ⟨2 * j.val + 1, by omega⟩)) (projXY (W_pt ⟨2 * j.val + 1, by omega⟩))) ∧
        (idx = (curledStrand j).length - 2 → ∀ x ∈ segment ℝ a b,
          x ∈ segment ℝ (projXY (W_pt ⟨2 * (nextIn j).val, by omega⟩))
                        (projXY (Z_pt ⟨2 * (nextIn j).val, by omega⟩))) ∧
        (idx ≠ 0 → idx ≠ (curledStrand j).length - 2 →
          ∀ x ∈ segment ℝ a b, x ∉ Metric.closedBall pStar r_mid)) →
      (∀ P ∈ bgRegPolys, ∀ idx < P.length,
        ∀ x ∈ segment ℝ (projXY (P.getD idx 0)) (projXY (P.getD ((idx + 1) % P.length) 0)),
          x ∉ Metric.closedBall pStar r_mid) →
      (∀ (s : Fin (2 * k)) (m : ℕ), m < 6 →
        let segG := segment ℝ (projXY ((gadOf s).getD m 0)) (projXY ((gadOf s).getD (m + 1) 0))
        (∀ (s' : Fin (2 * k)) (m' : ℕ), s' ≠ s → m' < 6 →
          Disjoint segG (segment ℝ (projXY ((gadOf s').getD m' 0)) (projXY ((gadOf s').getD (m' + 1) 0)))) ∧
        (∀ P ∈ bgRegPolys, ∀ idx < P.length,
          Disjoint segG (segment ℝ (projXY (P.getD idx 0)) (projXY (P.getD ((idx + 1) % P.length) 0)))) ∧
        (∀ (j : Fin k) (idx : ℕ), idx + 1 < (extRegPts j).length →
          Disjoint segG (segment ℝ (projXY ((extRegPts j).getD idx 0)) (projXY ((extRegPts j).getD (idx + 1) 0)))) ∧
        (∀ j : Fin k,
          let connOut := segment ℝ (projXY (W_pt ⟨2 * j.val + 1, by omega⟩)) (projXY ((extRegPts j).getD 0 0))
          if s.val = 2 * j.val + 1 ∧ m = 5 then
            segG ∩ connOut ⊆ {projXY (W_pt ⟨2 * j.val + 1, by omega⟩)}
          else
            Disjoint segG connOut) ∧
        (∀ j : Fin k,
          let connIn := segment ℝ (projXY ((extRegPts j).getD ((extRegPts j).length - 1) 0))
                                  (projXY (W_pt ⟨2 * (nextIn j).val, by omega⟩))
          if s.val = 2 * (nextIn j).val ∧ m = 0 then
            segG ∩ connIn ⊆ {projXY (W_pt ⟨2 * (nextIn j).val, by omega⟩)}
          else
            Disjoint segG connIn)) →
      (let chChain := fun j : Fin k =>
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
          ((s.val = 2 * (inOf j).val ∧ r = 0) ∨ (s.val = 2 * j.val + 1 ∧ r = (chFn j).length)))) →
      IsChartDef nextIn curledStrand chFn bgRegPolys
        (fun u => Z_pt ⟨2 * u.val, by omega⟩) (fun u => Z_pt ⟨2 * u.val + 1, by omega⟩)
        inOf polys numStar tagOf →
      IsEmbeddedPolygonalLink polys →
      (∀ cr ∈ rawPolyCrossings polys, cr.pt ∉ Metric.closedBall pStar r_mid) ∧
      (∀ c < starComps.length, (compCrossingEvents (rawPolyCrossings polys) c).isEmpty = false) ∧
      (∀ (c off : ℕ) (s : Fin (2 * k)),
        c < starComps.length →
        off + 6 < (polys.getD c []).length →
        (let G := if s.val % 2 = 0 then inLeg ⟨s.val / 2, by omega⟩ else outLeg ⟨s.val / 2, by omega⟩
         ∀ m < 7, (polys.getD c []).getD (off + m) 0 = G.getD m 0) →
        (∀ cr ∈ rawPolyCrossings polys,
          (cr.cU = c → cr.kU ≠ off ∧ cr.kU ≠ off + 5) ∧
          (cr.cO = c → cr.kO ≠ off ∧ cr.kO ≠ off + 5)) ∧
        (∃! cr : RawPolyCrossing, cr ∈ rawPolyCrossings polys ∧
          ((cr.cU = c ∧ cr.kU = off + 1) ∨ (cr.cO = c ∧ cr.kO = off + 1) ∨
           (cr.cU = c ∧ cr.kU = off + 4) ∨ (cr.cO = c ∧ cr.kO = off + 4))) ∧
        (∃ cr ∈ rawPolyCrossings polys,
          cr.cU = c ∧ cr.kU = off + 1 ∧ cr.cO = c ∧ cr.kO = off + 4 ∧ cr.isPos = true ∧
          let P_lo := if s.val % 2 = 0 then W_pt s else Z_pt s
          let P_hi := if s.val % 2 = 0 then Z_pt s else W_pt s
          let d_xy := projXY P_hi - projXY P_lo
          let mid_xy := (1 / 2 : ℝ) • projXY P_lo + (1 / 2 : ℝ) • projXY P_hi
          cr.pt = (mid_xy.1 - (2 * δ_curl / 3) * d_xy.2, mid_xy.2 + (2 * δ_curl / 3) * d_xy.1))) := by
    clear hPartS4 hPartS3 hValidC hCurl hOrb_m_cyc hOrb_m_uniq orb_m d_sep δ_curl extRegPts bgRegPolys
      hStarGP hZone hRegLow hEmbAll C R X v₀ k
    intro k nextIn hCurl δ_curl hδ_in pStar r_mid hr_mid_pos W_pt Z_pt
      inLeg outLeg extRegPts curledStrand chFn gadOf hGadDef bgRegPolys polys starComps
      inOf numStar hStarCompsLen tagOf hExtLenGe2 hGadEq hInLegProps hOutLegProps
      hStrandLen hStrandSub hZoneStrand hZoneBg hZoneGad hChGP hChart hEmb
    have hBallSub : Metric.closedBall pStar ((3 / 4) * r_mid) ⊆ Metric.closedBall pStar r_mid :=
      Metric.closedBall_subset_closedBall (by linarith)

    have hGetElemIdxEq : ∀ {α : Type} (xs : List α) {i₁ i₂ : ℕ} (h : i₁ = i₂)
        (h₁ : i₁ < xs.length) (h₂ : i₂ < xs.length), xs[i₁]'h₁ = xs[i₂]'h₂ := by
      intro α xs i₁ i₂ h _ _; subst h; rfl

    have hAffineMemSeg : ∀ (u v : ℝ × ℝ) (α : ℝ),
        α ∈ Set.Icc (0 : ℝ) 1 → (1 - α) • u + α • v ∈ segment ℝ u v := by
      intro u v α hα; rw [segment_eq_image]; exact ⟨α, hα, rfl⟩

    have hPlCurveAtIdx : ∀ (P : List R3) (idx : ℕ) (hidx : idx < P.length),
        plCurve P (idx : ℝ) = P[idx]'hidx := by
      intro P idx hidx
      have hP_pos : 0 < P.length := Nat.zero_lt_of_lt hidx
      have hP_ne : P.length ≠ 0 := Nat.ne_of_gt hP_pos
      have hn_pos : (0 : ℝ) < (P.length : ℝ) := Nat.cast_pos.mpr hP_pos
      have hs : (idx : ℝ) ∈ Set.Ico (0 : ℝ) (P.length : ℝ) := ⟨Nat.cast_nonneg idx, Nat.cast_lt.mpr hidx⟩
      have hfl0 : Int.floor ((idx : ℝ) / (P.length : ℝ)) = 0 :=
        Int.floor_eq_iff.mpr ⟨by simpa using div_nonneg hs.1 (le_of_lt hn_pos),
          by simpa using (div_lt_one hn_pos).mpr hs.2⟩
      have hs_red : (idx : ℝ) - (P.length : ℝ) * (Int.floor ((idx : ℝ) / (P.length : ℝ)) : ℝ) = (idx : ℝ) := by
        rw [hfl0]; simp
      have hfl : Int.floor (idx : ℝ) = (idx : ℤ) := Int.floor_natCast idx
      have hk_eq : (Int.floor ((idx : ℝ) - (P.length : ℝ) * (Int.floor ((idx : ℝ) / (P.length : ℝ)) : ℝ))).toNat = idx := by
        rw [hs_red, hfl]; simp
      unfold plCurve; simp only [hP_ne, ↓reduceDIte]
      have hα_eq : ((idx : ℝ) - (P.length : ℝ) * (Int.floor ((idx : ℝ) / (P.length : ℝ)) : ℝ)) -
          (((Int.floor ((idx : ℝ) - (P.length : ℝ) * (Int.floor ((idx : ℝ) / (P.length : ℝ)) : ℝ))).toNat : ℕ) : ℝ) = 0 := by
        rw [hk_eq, hs_red]; ring
      have hidx1 : (Int.floor ((idx : ℝ) - (P.length : ℝ) * (Int.floor ((idx : ℝ) / (P.length : ℝ)) : ℝ))).toNat % P.length = idx := by
        rw [hk_eq, Nat.mod_eq_of_lt hidx]
      rw [hα_eq, hGetElemIdxEq P hidx1 _ hidx]
      simp only [sub_zero, one_smul, zero_smul, add_zero]

    have hOptUnpack : ∀ (polys' : List (List R3)) (cU kU cO kO : ℕ) (cr : RawPolyCrossing),
        edgePairCrossingOpt polys' cU kU cO kO = some cr →
        let PU := polys'.getD cU []
        let PO := polys'.getD cO []
        let a1 := projXY (PU.getD kU 0)
        let a2 := projXY (PU.getD ((kU + 1) % PU.length) 0)
        let b1 := projXY (PO.getD kO 0)
        let b2 := projXY (PO.getD ((kO + 1) % PO.length) 0)
        cr.cU = cU ∧ cr.kU = kU ∧ cr.cO = cO ∧ cr.kO = kO ∧
        (cU, kU) ≠ (cO, kO) ∧
        cr.sU ∈ Set.Ioo (0 : ℝ) 1 ∧
        cr.sO ∈ Set.Ioo (0 : ℝ) 1 ∧
        cr.pt = (1 - cr.sU) • a1 + cr.sU • a2 ∧
        cr.pt = (1 - cr.sO) • b1 + cr.sO • b2 := by
      intro polys' cU kU cO kO cr hOpt
      have hCramer : ∀ (ax1 ay1 ax2 ay2 bx1 by1 bx2 by2 : ℝ),
          ((ax2 - ax1) * (by2 - by1) - (ay2 - ay1) * (bx2 - bx1)) ≠ 0 →
          let dx1 := ax2 - ax1; let dy1 := ay2 - ay1
          let dx2 := bx2 - bx1; let dy2 := by2 - by1
          let det := dx1 * dy2 - dy1 * dx2
          let rx := bx1 - ax1; let ry := by1 - ay1
          let s := (rx * dy2 - ry * dx2) / det
          let t := (rx * dy1 - ry * dx1) / det
          ax1 + s * dx1 = (1 - t) * bx1 + t * bx2 ∧
          ay1 + s * dy1 = (1 - t) * by1 + t * by2 := by
        intro ax1 ay1 ax2 ay2 bx1 by1 bx2 by2 hdet
        dsimp only
        set dx1 := ax2 - ax1; set dy1 := ay2 - ay1
        set dx2 := bx2 - bx1; set dy2 := by2 - by1
        set det := dx1 * dy2 - dy1 * dx2
        set rx := bx1 - ax1; set ry := by1 - ay1
        constructor
        · apply mul_right_cancel₀ hdet
          have h1 : ((rx * dy2 - ry * dx2) / det * dx1) * det = (rx * dy2 - ry * dx2) * dx1 := by
            rw [mul_right_comm, div_mul_cancel₀ _ hdet]
          have h2 : (1 - (rx * dy1 - ry * dx1) / det) * bx1 * det +
              (rx * dy1 - ry * dx1) / det * bx2 * det =
              (det - (rx * dy1 - ry * dx1)) * bx1 + (rx * dy1 - ry * dx1) * bx2 := by
            have ha : (rx * dy1 - ry * dx1) / det * det = rx * dy1 - ry * dx1 := div_mul_cancel₀ _ hdet
            calc (1 - (rx * dy1 - ry * dx1) / det) * bx1 * det + (rx * dy1 - ry * dx1) / det * bx2 * det
                = (1 * det - (rx * dy1 - ry * dx1) / det * det) * bx1 +
                    ((rx * dy1 - ry * dx1) / det * det) * bx2 := by ring
              _ = (det - (rx * dy1 - ry * dx1)) * bx1 + (rx * dy1 - ry * dx1) * bx2 := by rw [one_mul, ha]
          rw [add_mul, h1, add_mul, h2]
          dsimp only [det, rx, ry, dx1, dy1, dx2, dy2]; ring
        · apply mul_right_cancel₀ hdet
          have h1 : ((rx * dy2 - ry * dx2) / det * dy1) * det = (rx * dy2 - ry * dx2) * dy1 := by
            rw [mul_right_comm, div_mul_cancel₀ _ hdet]
          have h2 : (1 - (rx * dy1 - ry * dx1) / det) * by1 * det +
              (rx * dy1 - ry * dx1) / det * by2 * det =
              (det - (rx * dy1 - ry * dx1)) * by1 + (rx * dy1 - ry * dx1) * by2 := by
            have ha : (rx * dy1 - ry * dx1) / det * det = rx * dy1 - ry * dx1 := div_mul_cancel₀ _ hdet
            calc (1 - (rx * dy1 - ry * dx1) / det) * by1 * det + (rx * dy1 - ry * dx1) / det * by2 * det
                = (1 * det - (rx * dy1 - ry * dx1) / det * det) * by1 +
                    ((rx * dy1 - ry * dx1) / det * det) * by2 := by ring
              _ = (det - (rx * dy1 - ry * dx1)) * by1 + (rx * dy1 - ry * dx1) * by2 := by rw [one_mul, ha]
          rw [add_mul, h1, add_mul, h2]
          dsimp only [det, rx, ry, dx1, dy1, dx2, dy2]; ring
      have hDec : ∀ (p : Prop), (@decide p (Classical.propDecidable p) = true) = p :=
        fun p => @decide_eq_true_eq p (Classical.propDecidable p)
      unfold edgePairCrossingOpt at hOpt
      dsimp only at hOpt
      split_ifs at hOpt with hdet hcond
      rw [hDec] at hdet hcond
      simp only [Option.some.injEq] at hOpt
      subst hOpt
      obtain ⟨hc1, hc2⟩ := hCramer _ _ _ _ _ _ _ _ hdet
      refine ⟨rfl, rfl, rfl, rfl, ?_, ⟨hcond.1, hcond.2.1⟩, ⟨hcond.2.2.1, hcond.2.2.2.1⟩, ?_, ?_⟩
      · intro heq
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        apply hdet; ring
      · ext <;> { simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring }
      · ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; exact hc1
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; exact hc2

    have hMemRawCrs : ∀ (polys' : List (List R3)) (cr : RawPolyCrossing),
        cr ∈ rawPolyCrossings polys' ↔
          cr.cU < polys'.length ∧
          cr.kU < (polys'.getD cr.cU []).length ∧
          cr.cO < polys'.length ∧
          cr.kO < (polys'.getD cr.cO []).length ∧
          edgePairCrossingOpt polys' cr.cU cr.kU cr.cO cr.kO = some cr := by
      intro polys' cr
      unfold rawPolyCrossings
      rw [List.mem_mergeSort]
      simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap]
      constructor
      · rintro ⟨cU, hcU, kU, hkU, cO, hcO, kO, hkO, hOpt⟩
        obtain ⟨hcU_eq, hkU_eq, hcO_eq, hkO_eq, _⟩ := hOptUnpack polys' cU kU cO kO cr hOpt
        subst hcU_eq hkU_eq hcO_eq hkO_eq
        exact ⟨hcU, hkU, hcO, hkO, hOpt⟩
      · rintro ⟨hcU, hkU, hcO, hkO, hOpt⟩
        exact ⟨cr.cU, hcU, cr.kU, hkU, cr.cO, hcO, cr.kO, hkO, hOpt⟩

    rcases hChGP with ⟨hChLen, hChEdgeGP, hChVertOnEdge, hChOpenGP, hRadVsCh⟩
    rcases hChart with ⟨hLenPolys, hTagInj, hChartBg, hChartStr, hChartHead, hChartClass⟩
    let Z_in : Fin k → R3 := fun u => Z_pt ⟨2 * u.val, by omega⟩
    let Z_out : Fin k → R3 := fun u => Z_pt ⟨2 * u.val + 1, by omega⟩
    let chChain := fun j : Fin k => [Z_in (inOf j)] ++ chFn j ++ [Z_out j]
    have hChChainLen : ∀ j : Fin k, (chChain j).length = (chFn j).length + 2 := by
      intro j; dsimp only [chChain]; simp only [List.length_append, List.length_singleton]; omega

    let isEOS := fun (c v : ℕ) =>
      (∃ b < bgRegPolys.length, ∃ idx < (bgRegPolys.getD b []).length, tagOf c v = (0, b, idx)) ∨
      (∃ j : Fin k, ∃ t : ℕ, t + 1 < (curledStrand j).length ∧ tagOf c v = (1, j.val, t))

    have hEdgeSplit : ∀ c < polys.length, ∀ v < (polys.getD c []).length,
        let P := polys.getD c []
        let A := P.getD v 0
        let B := P.getD ((v + 1) % P.length) 0
        isEOS c v ∨
        (∃ j' : Fin k, ∃ r : ℕ, r ≤ (chFn j').length ∧
          A = (chChain j').getD r 0 ∧
          B = (chChain j').getD (r + 1) 0 ∧
          ((r = 0 ∧ ∃ j : Fin k, inOf j' = nextIn j ∧
              tagOf c v = (1, j.val, (curledStrand j).length - 1)) ∨
           (1 ≤ r ∧ tagOf c v = (2, j'.val, r)))) := by
      intro c hc v hv
      rcases hChartClass c hc v hv with ⟨b, hb, idx, hidx, htg, _⟩ |
          ⟨j, t, _, htg, _, hB⟩ | ⟨j', r, hr1, hr2, htg, hA, hB⟩
      · exact Or.inl (Or.inl ⟨b, hb, idx, hidx, htg⟩)
      · rcases hB with ⟨ht1, _⟩ | ⟨ht_end, j', hin, hAc, hBc⟩
        · exact Or.inl (Or.inr ⟨j, t, ht1, htg⟩)
        · right
          have ht_eq : t = (curledStrand j).length - 1 := by omega
          exact ⟨j', 0, Nat.zero_le _, hAc, hBc, Or.inl ⟨rfl, j, hin, ht_eq ▸ htg⟩⟩
      · exact Or.inr ⟨j', r, hr2, hA, hB, Or.inr ⟨hr1, htg⟩⟩

    have hEChInj : ∀ c₁ < polys.length, ∀ v₁ < (polys.getD c₁ []).length,
        ∀ c₂ < polys.length, ∀ v₂ < (polys.getD c₂ []).length,
        ∀ (j' : Fin k) (r : ℕ),
          ((r = 0 ∧ ∃ j₁ : Fin k, inOf j' = nextIn j₁ ∧ tagOf c₁ v₁ = (1, j₁.val, (curledStrand j₁).length - 1)) ∨
           (1 ≤ r ∧ tagOf c₁ v₁ = (2, j'.val, r))) →
          ((r = 0 ∧ ∃ j₂ : Fin k, inOf j' = nextIn j₂ ∧ tagOf c₂ v₂ = (1, j₂.val, (curledStrand j₂).length - 1)) ∨
           (1 ≤ r ∧ tagOf c₂ v₂ = (2, j'.val, r))) →
          c₁ = c₂ ∧ v₁ = v₂ := by
      intro c₁ hc₁ v₁ hv₁ c₂ hc₂ v₂ hv₂ j' r h₁ h₂
      rcases h₁ with ⟨rfl, j₁, hin₁, htg₁⟩ | ⟨hr₁, htg₁⟩
      · rcases h₂ with ⟨_, j₂, hin₂, htg₂⟩ | ⟨hr₂, _⟩
        · have hj_eq : j₁ = j₂ := nextIn.injective (hin₁.symm.trans hin₂)
          subst hj_eq
          exact hTagInj c₁ hc₁ v₁ hv₁ c₂ hc₂ v₂ hv₂ (htg₁.trans htg₂.symm)
        · omega
      · rcases h₂ with ⟨rfl, _⟩ | ⟨_, htg₂⟩
        · omega
        · exact hTagInj c₁ hc₁ v₁ hv₁ c₂ hc₂ v₂ hv₂ (htg₁.trans htg₂.symm)

    have hEOSZone : ∀ c < polys.length, ∀ v < (polys.getD c []).length,
        isEOS c v →
        let P := polys.getD c []
        let A := P.getD v 0
        let B := P.getD ((v + 1) % P.length) 0
        (∀ x ∈ segment ℝ (projXY A) (projXY B), x ∉ Metric.closedBall pStar r_mid) ∨
        (∃ j : Fin k,
          (tagOf c v = (1, j.val, 0) ∧
            ∀ x ∈ segment ℝ (projXY A) (projXY B),
              x ∈ segment ℝ (projXY (Z_pt ⟨2 * j.val + 1, by omega⟩)) (projXY (W_pt ⟨2 * j.val + 1, by omega⟩))) ∨
          (tagOf c v = (1, j.val, (curledStrand j).length - 2) ∧
            ∀ x ∈ segment ℝ (projXY A) (projXY B),
              x ∈ segment ℝ (projXY (Z_pt ⟨2 * (nextIn j).val, by omega⟩))
                            (projXY (W_pt ⟨2 * (nextIn j).val, by omega⟩)))) := by
      intro c hc v hv hOS
      rcases hChartClass c hc v hv with ⟨b, hb, idx, hidx, _, _, hA, hB⟩ |
          ⟨j, t, _, htg, hA, hB⟩ | ⟨_, _, _, _, htg, _⟩
      · left
        intro x hx
        rw [hA, hB] at hx
        have hmem : bgRegPolys.getD b [] ∈ bgRegPolys := by
          rw [List.getD_eq_getElem _ [] hb]; exact List.getElem_mem hb
        exact hZoneBg _ hmem idx hidx x hx
      · rcases hB with ⟨ht1, hB_eq⟩ | ⟨ht_end, _⟩
        · have hz := hZoneStrand j t ht1
          by_cases ht0 : t = 0
          · right; refine ⟨j, Or.inl ⟨ht0 ▸ htg, ?_⟩⟩
            intro x hx; rw [hA, hB_eq] at hx
            exact hz.1 ht0 x hx
          · by_cases ht_pen : t = (curledStrand j).length - 2
            · right; refine ⟨j, Or.inr ⟨ht_pen ▸ htg, ?_⟩⟩
              intro x hx; rw [hA, hB_eq] at hx
              rw [segment_symm]
              exact hz.2.1 ht_pen x hx
            · left
              intro x hx; rw [hA, hB_eq] at hx
              exact hz.2.2 ht0 ht_pen x hx
        · rcases hOS with ⟨_, _, _, _, htg0⟩ | ⟨j₂, t₂, ht₂, htg₁⟩
          · have := congrArg Prod.fst (htg.symm.trans htg0); omega
          · have heq := htg.symm.trans htg₁
            rcases Prod.mk.inj heq with ⟨_, hsub⟩
            rcases Prod.mk.inj hsub with ⟨hj_v, ht_v⟩
            have hj_eq : j = j₂ := Fin.ext hj_v
            subst hj_eq ht_v; omega
      · rcases hOS with ⟨_, _, _, _, htg0⟩ | ⟨_, _, _, htg1⟩
        · have := congrArg Prod.fst (htg.symm.trans htg0); omega
        · have := congrArg Prod.fst (htg.symm.trans htg1); omega

    have hOpenEChDisjEOS : ∀ (j' : Fin k) (r : ℕ), r ≤ (chFn j').length →
        ∀ α ∈ Set.Ioo (0 : ℝ) 1,
        ∀ c₂ < polys.length, ∀ v₂ < (polys.getD c₂ []).length, isEOS c₂ v₂ →
        let P₂ := polys.getD c₂ []
        (1 - α) • projXY ((chChain j').getD r 0) + α • projXY ((chChain j').getD (r + 1) 0) ∉
          segment ℝ (projXY (P₂.getD v₂ 0)) (projXY (P₂.getD ((v₂ + 1) % P₂.length) 0)) := by
      intro j' r hr α hα c₂ hc₂ v₂ hv₂ hOS₂
      dsimp only
      intro hx_os
      have hr_lt : r + 1 < (chChain j').length := by rw [hChChainLen]; omega
      have hx_ch : (1 - α) • projXY ((chChain j').getD r 0) + α • projXY ((chChain j').getD (r + 1) 0) ∈
          segment ℝ (projXY ((chChain j').getD r 0)) (projXY ((chChain j').getD (r + 1) 0)) :=
        hAffineMemSeg _ _ α ⟨le_of_lt hα.1, le_of_lt hα.2⟩
      have hx_ball : (1 - α) • projXY ((chChain j').getD r 0) + α • projXY ((chChain j').getD (r + 1) 0) ∈
          Metric.closedBall pStar r_mid :=
        hBallSub ((hChEdgeGP j' r hr_lt).2 _ hx_ch)
      have hZ_contra : ∀ s_leg : Fin (2 * k),
          (1 - α) • projXY ((chChain j').getD r 0) + α • projXY ((chChain j').getD (r + 1) 0) =
            projXY (Z_pt s_leg) →
          ((s_leg.val = 2 * (inOf j').val ∧ r = 0) ∨
           (s_leg.val = 2 * j'.val + 1 ∧ r = (chFn j').length)) → False := by
        intro s_leg hx_eq hcases
        rcases hcases with ⟨hs_val, rfl⟩ | ⟨hs_val, rfl⟩
        · have hs_eq : s_leg = ⟨2 * (inOf j').val, by omega⟩ := Fin.ext hs_val
          have hz_eq : Z_pt s_leg = (chChain j').getD 0 0 := by rw [hs_eq]; rfl
          rw [hz_eq] at hx_eq
          obtain ⟨_, ⟨_, hα0⟩ | ⟨h01, _⟩⟩ := hChVertOnEdge j' j' 0 (by rw [hChChainLen]; omega) 0 hr_lt
            α ⟨le_of_lt hα.1, le_of_lt hα.2⟩ hx_eq.symm
          · linarith [hα.1]
          · omega
        · have hs_eq : s_leg = ⟨2 * j'.val + 1, by omega⟩ := Fin.ext hs_val
          have hm_lt : (chFn j').length + 1 < (chChain j').length := by rw [hChChainLen]; omega
          have hz_eq : Z_pt s_leg = (chChain j').getD ((chFn j').length + 1) 0 := by
            rw [hs_eq, List.getD_eq_getElem _ 0 hm_lt]
            change Z_out j' = (Z_in (inOf j') :: (chFn j' ++ [Z_out j']))[(chFn j').length + 1]'_
            simp only [List.getElem_cons_succ]
            rw [List.getElem_append_right le_rfl]
            simp only [Nat.sub_self, List.getElem_singleton]
          rw [hz_eq] at hx_eq
          obtain ⟨_, ⟨hm_eq, _⟩ | ⟨_, hα1⟩⟩ := hChVertOnEdge j' j' ((chFn j').length + 1) hm_lt
            (chFn j').length hr_lt α ⟨le_of_lt hα.1, le_of_lt hα.2⟩ hx_eq.symm
          · omega
          · linarith [hα.2]
      rcases hEOSZone c₂ hc₂ v₂ hv₂ hOS₂ with hOut | ⟨j₂, ⟨_, hSeg⟩ | ⟨_, hSeg⟩⟩
      · exact hOut _ hx_os hx_ball
      · obtain ⟨hx_eq, hcases⟩ :=
          hRadVsCh ⟨2 * j₂.val + 1, by omega⟩ j' r hr_lt _ (hSeg _ hx_os) _ hx_ch rfl
        exact hZ_contra ⟨2 * j₂.val + 1, by omega⟩ hx_eq hcases
      · obtain ⟨hx_eq, hcases⟩ :=
          hRadVsCh ⟨2 * (nextIn j₂).val, by omega⟩ j' r hr_lt _ (hSeg _ hx_os) _ hx_ch rfl
        exact hZ_contra ⟨2 * (nextIn j₂).val, by omega⟩ hx_eq hcases

    have hCanonGad : ∀ s : Fin (2 * k),
        let j_s : Fin k :=
          if s.val % 2 = 0 then nextIn.symm ⟨s.val / 2, by omega⟩ else ⟨s.val / 2, by omega⟩
        let t₀_s : ℕ := if s.val % 2 = 0 then 7 + (extRegPts j_s).length else 0
        ∃ c₀ < numStar, ∃ off_s : ℕ,
          off_s + 6 < (polys.getD c₀ []).length ∧
          (∀ m < 7,
            tagOf c₀ (off_s + m) = (1, j_s.val, t₀_s + m) ∧
            (polys.getD c₀ []).getD (off_s + m) 0 = (gadOf s).getD m 0) ∧
          (∀ c < numStar, ∀ off : ℕ,
            off + 6 < (polys.getD c []).length →
            (∀ m < 7, (polys.getD c []).getD (off + m) 0 = (gadOf s).getD m 0) →
            c = c₀ ∧ off = off_s) := by
      intro s
      dsimp only
      let j_s : Fin k :=
        if s.val % 2 = 0 then nextIn.symm ⟨s.val / 2, by omega⟩ else ⟨s.val / 2, by omega⟩
      let t₀_s : ℕ := if s.val % 2 = 0 then 7 + (extRegPts j_s).length else 0
      have hStrGad : t₀_s + 7 ≤ (curledStrand j_s).length ∧
          ∀ m < 7, (curledStrand j_s).getD (t₀_s + m) 0 = (gadOf s).getD m 0 := by
        have hlen_js := (hStrandLen j_s).1
        by_cases hs : s.val % 2 = 0
        · have ht₀ : t₀_s = 7 + (extRegPts j_s).length := by dsimp only [t₀_s]; simp only [hs, ↓reduceIte]
          have hnext : nextIn j_s = ⟨s.val / 2, by omega⟩ := by
            dsimp only [j_s]; simp only [hs, ↓reduceIte, Equiv.apply_symm_apply]
          refine ⟨by omega, fun m hm => ?_⟩
          rw [ht₀, (hStrandSub j_s).2.2 m hm, hnext, hGadDef s]; simp only [hs, ↓reduceIte]
        · have ht₀ : t₀_s = 0 := by dsimp only [t₀_s]; simp only [hs, ↓reduceIte]
          have hjs_eq : j_s = ⟨s.val / 2, by omega⟩ := by dsimp only [j_s]; simp only [hs, ↓reduceIte]
          refine ⟨by omega, fun m hm => ?_⟩
          rw [ht₀, Nat.zero_add, (hStrandSub j_s).1 m hm, hjs_eq, hGadDef s]; simp only [hs, ↓reduceIte]
      obtain ⟨c₀, hc₀_star, off₀, hoff₀_lt, htg₀⟩ := hChartStr j_s
      let off_s := off₀ + t₀_s
      have hc₀_p : c₀ < polys.length := by rw [hLenPolys]; omega
      have hoff_s_lt : off_s + 6 < (polys.getD c₀ []).length := by
        have := hStrGad.1; dsimp only [off_s]; omega
      have hm_props : ∀ m < 7,
          tagOf c₀ (off_s + m) = (1, j_s.val, t₀_s + m) ∧
          (polys.getD c₀ []).getD (off_s + m) 0 = (gadOf s).getD m 0 := by
        intro m hm
        have htm : t₀_s + m < (curledStrand j_s).length := by have := hStrGad.1; omega
        have htg_m : tagOf c₀ (off_s + m) = (1, j_s.val, t₀_s + m) := by
          dsimp only [off_s]; rw [Nat.add_assoc]; exact htg₀ (t₀_s + m) htm
        refine ⟨htg_m, ?_⟩
        have hv_m : off_s + m < (polys.getD c₀ []).length := by omega
        rcases hChartClass c₀ hc₀_p (off_s + m) hv_m with ⟨_, _, _, _, htg', _⟩ |
            ⟨jC, tC, _, htg', hAC, _⟩ | ⟨_, _, _, _, htg', _⟩
        · have := congrArg Prod.fst (htg_m.symm.trans htg'); omega
        · have heq := htg_m.symm.trans htg'
          rcases Prod.mk.inj heq with ⟨_, hsub⟩
          rcases Prod.mk.inj hsub with ⟨hj_v, ht_v⟩
          have hj_eq : j_s = jC := Fin.ext hj_v
          subst hj_eq
          rw [hAC, ← ht_v]
          exact hStrGad.2 m hm
        · have := congrArg Prod.fst (htg_m.symm.trans htg'); omega
      refine ⟨c₀, hc₀_star, off_s, hoff_s_lt, hm_props, ?_⟩
      intro c hc_star off hoff_lt hMatch
      have hc_p : c < polys.length := by rw [hLenPolys]; omega
      have hPc_eq : polys.getD c [] = polys[c]'hc_p := List.getD_eq_getElem polys [] hc_p
      have hPc₀_eq : polys.getD c₀ [] = polys[c₀]'hc₀_p := List.getD_eq_getElem polys [] hc₀_p
      have hoff_el : off < (polys[c]'hc_p).length := by rw [← hPc_eq]; omega
      have hoff_s_el : off_s < (polys[c₀]'hc₀_p).length := by rw [← hPc₀_eq]; omega
      have hpt_eq : plCurve (polys[c]'hc_p) (off : ℝ) = plCurve (polys[c₀]'hc₀_p) (off_s : ℝ) := by
        rw [hPlCurveAtIdx _ off hoff_el, hPlCurveAtIdx _ off_s hoff_s_el]
        have h1 : (polys[c]'hc_p)[off]'hoff_el = (polys.getD c []).getD off 0 := by
          rw [hPc_eq, List.getD_eq_getElem _ 0 hoff_el]
        have h2 : (polys[c₀]'hc₀_p)[off_s]'hoff_s_el = (polys.getD c₀ []).getD off_s 0 := by
          rw [hPc₀_eq, List.getD_eq_getElem _ 0 hoff_s_el]
        rw [h1, h2]
        have hm1 := hMatch 0 (by omega)
        have hm2 := (hm_props 0 (by omega)).2
        simp only [Nat.add_zero] at hm1 hm2
        exact hm1.trans hm2.symm
      have hs_in₁ : (off : ℝ) ∈ Set.Ico (0 : ℝ) ((polys[c]'hc_p).length : ℝ) :=
        ⟨Nat.cast_nonneg off, Nat.cast_lt.mpr hoff_el⟩
      have hs_in₂ : (off_s : ℝ) ∈ Set.Ico (0 : ℝ) ((polys[c₀]'hc₀_p).length : ℝ) :=
        ⟨Nat.cast_nonneg off_s, Nat.cast_lt.mpr hoff_s_el⟩
      by_cases hc_eq : c = c₀
      · subst hc_eq
        have hsimp := (hEmb.2.1 (polys[c]'hc_p) (List.getElem_mem hc_p)).2
        have hreal_eq := hsimp (off : ℝ) hs_in₁ (off_s : ℝ) hs_in₂ hpt_eq
        exact ⟨rfl, Nat.cast_inj.mp hreal_eq⟩
      · have hdisj := hEmb.2.2 ⟨c, hc_p⟩ ⟨c₀, hc₀_p⟩ (fun h => hc_eq (congrArg Fin.val h))
        have hmem₁ : plCurve (polys[c]'hc_p) (off : ℝ) ∈ plPolyImage (polys[c]'hc_p) :=
          ⟨(off : ℝ), hs_in₁, rfl⟩
        have hmem₂ : plCurve (polys[c]'hc_p) (off : ℝ) ∈ plPolyImage (polys[c₀]'hc₀_p) :=
          ⟨(off_s : ℝ), hs_in₂, hpt_eq.symm⟩
        exact False.elim (Set.disjoint_left.mp hdisj hmem₁ hmem₂)

    have hGadCrossings : ∀ (c off : ℕ) (s : Fin (2 * k)),
        c < numStar →
        off + 6 < (polys.getD c []).length →
        (∀ m < 7, (polys.getD c []).getD (off + m) 0 = (gadOf s).getD m 0) →
        (∀ cr ∈ rawPolyCrossings polys,
          (cr.cU = c → cr.kU ≠ off ∧ cr.kU ≠ off + 5) ∧
          (cr.cO = c → cr.kO ≠ off ∧ cr.kO ≠ off + 5)) ∧
        (∃! cr : RawPolyCrossing, cr ∈ rawPolyCrossings polys ∧
          ((cr.cU = c ∧ cr.kU = off + 1) ∨ (cr.cO = c ∧ cr.kO = off + 1) ∨
           (cr.cU = c ∧ cr.kU = off + 4) ∨ (cr.cO = c ∧ cr.kO = off + 4))) ∧
        (∃ cr ∈ rawPolyCrossings polys,
          cr.cU = c ∧ cr.kU = off + 1 ∧ cr.cO = c ∧ cr.kO = off + 4 ∧ cr.isPos = true ∧
          let P_lo := if s.val % 2 = 0 then W_pt s else Z_pt s
          let P_hi := if s.val % 2 = 0 then Z_pt s else W_pt s
          let d_xy := projXY P_hi - projXY P_lo
          let mid_xy := (1 / 2 : ℝ) • projXY P_lo + (1 / 2 : ℝ) • projXY P_hi
          cr.pt = (mid_xy.1 - (2 * δ_curl / 3) * d_xy.2, mid_xy.2 + (2 * δ_curl / 3) * d_xy.1)) := by
      intro c off s hc_star hoff_lt hMatch
      have hc_p : c < polys.length := by rw [hLenPolys]; omega
      let j_s : Fin k :=
        if s.val % 2 = 0 then nextIn.symm ⟨s.val / 2, by omega⟩ else ⟨s.val / 2, by omega⟩
      let t₀_s : ℕ := if s.val % 2 = 0 then 7 + (extRegPts j_s).length else 0
      obtain ⟨c₀, _, off_s, _, hm_props, hPin⟩ := hCanonGad s
      obtain ⟨hc_eq, hoff_eq⟩ := hPin c hc_star off hoff_lt hMatch
      subst hc_eq hoff_eq
      have hTagAt : ∀ m < 7, tagOf c (off + m) = (1, j_s.val, t₀_s + m) :=
        fun m hm => (hm_props m hm).1

      let P_lo := if s.val % 2 = 0 then W_pt s else Z_pt s
      let P_hi := if s.val % 2 = 0 then Z_pt s else W_pt s
      obtain ⟨hGad_def, hPhi_ne⟩ := hGadEq s
      obtain ⟨_, hG0, hG6, _, _, _, _, hVertOnSegGad, _, hCrsSpec, _⟩ := hCurl P_lo P_hi δ_curl hPhi_ne hδ_in
      have hMatchL : ∀ m < 7, (polys.getD c []).getD (off + m) 0 = (legCurlGadget P_lo P_hi δ_curl).getD m 0 := by
        intro m hm; rw [hMatch m hm, hGad_def]
      obtain ⟨hOptNone, cr₀, hOpt14, _, _, hcr₀_pos, hcr₀_pt⟩ :=
        hCrsSpec polys c off hc_p hoff_lt hMatchL
      clear hCrsSpec

      have hGadEdgeIso : ∀ m < 6, ∀ c' < polys.length, ∀ k' < (polys.getD c' []).length,
          ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ α' ∈ Set.Ioo (0 : ℝ) 1,
          (1 - α) • projXY ((gadOf s).getD m 0) + α • projXY ((gadOf s).getD (m + 1) 0) =
            (1 - α') • projXY ((polys.getD c' []).getD k' 0) +
              α' • projXY ((polys.getD c' []).getD ((k' + 1) % (polys.getD c' []).length) 0) →
          c' = c ∧ ∃ m' < 6, k' = off + m' := by
        intro m hm c' hc' k' hk' α hα α' hα' hp_eq
        set p := (1 - α) • projXY ((gadOf s).getD m 0) + α • projXY ((gadOf s).getD (m + 1) 0)
        have hp_segG : p ∈ segment ℝ (projXY ((gadOf s).getD m 0)) (projXY ((gadOf s).getD (m + 1) 0)) :=
          hAffineMemSeg _ _ α ⟨le_of_lt hα.1, le_of_lt hα.2⟩
        have hp_seg' : p ∈ segment ℝ (projXY ((polys.getD c' []).getD k' 0))
            (projXY ((polys.getD c' []).getD ((k' + 1) % (polys.getD c' []).length) 0)) := by
          rw [hp_eq]; exact hAffineMemSeg _ _ α' ⟨le_of_lt hα'.1, le_of_lt hα'.2⟩
        have hEOS_m : isEOS c (off + m) := by
          right
          have hlen_js := (hStrandLen j_s).1
          have ht_lt : t₀_s + m + 1 < (curledStrand j_s).length := by
            dsimp only [t₀_s]; split_ifs <;> omega
          exact ⟨j_s, t₀_s + m, ht_lt, hTagAt m (by omega)⟩
        have hEndGad : (polys.getD c []).getD (off + m) 0 = (gadOf s).getD m 0 ∧
            (polys.getD c []).getD ((off + m + 1) % (polys.getD c []).length) 0 = (gadOf s).getD (m + 1) 0 := by
          refine ⟨hMatch m (by omega), ?_⟩
          have hlt_m1 : off + m + 1 < (polys.getD c []).length := by omega
          rw [Nat.mod_eq_of_lt hlt_m1, Nat.add_assoc]
          exact hMatch (m + 1) (by omega)
        rcases hEdgeSplit c' hc' k' hk' with hOS' | ⟨j'c, rc, hrc, hAc, hBc, _⟩
        · obtain ⟨hDisjGad, hDisjBg, hDisjExt, hConnOut, hConnIn⟩ := hZoneGad s m hm
          rcases hChartClass c' hc' k' hk' with ⟨b, hb, idx, hidx, _, _, hA', hB'⟩ |
              ⟨j', t', ht', htg', hA', hB'⟩ | ⟨_, _, _, _, htg', _⟩
          · have hmem : bgRegPolys.getD b [] ∈ bgRegPolys := by
              rw [List.getD_eq_getElem _ [] hb]; exact List.getElem_mem hb
            rw [hA', hB'] at hp_seg'
            exact False.elim (Set.disjoint_left.mp (hDisjBg _ hmem idx hidx) hp_segG hp_seg')
          · rcases hB' with ⟨ht'1, hB'_eq⟩ | ⟨ht'_end, _⟩
            · rw [hA', hB'_eq] at hp_seg'
              set m_ext := (extRegPts j').length
              have hm_ext_ge2 : 2 ≤ m_ext := hExtLenGe2 j'
              have hstr_len : (curledStrand j').length = 14 + m_ext := (hStrandLen j').1
              by_cases ht_lo : t' < 6
              · have h2j'_lt : 2 * j'.val + 1 < 2 * k := by have := j'.isLt; omega
                let s' : Fin (2 * k) := ⟨2 * j'.val + 1, h2j'_lt⟩
                have hs'_mod : ¬ s'.val % 2 = 0 := by dsimp only [s']; omega
                have hj'_div : (⟨s'.val / 2, by omega⟩ : Fin k) = j' := Fin.ext (by dsimp only [s']; omega)
                have hU_eq : (curledStrand j').getD t' 0 = (gadOf s').getD t' 0 := by
                  rw [(hStrandSub j').1 t' (by omega), hGadDef s']; simp only [hs'_mod, ↓reduceIte, hj'_div]
                have hV_eq : (curledStrand j').getD (t' + 1) 0 = (gadOf s').getD (t' + 1) 0 := by
                  rw [(hStrandSub j').1 (t' + 1) (by omega), hGadDef s']; simp only [hs'_mod, ↓reduceIte, hj'_div]
                rw [hU_eq, hV_eq] at hp_seg'
                by_cases hs_eq : s' = s
                · have hs_odd : ¬ s.val % 2 = 0 := by rw [← hs_eq]; exact hs'_mod
                  have hjs_eq : j_s = j' := by
                    dsimp only [j_s]; simp only [hs_odd, ↓reduceIte]; rw [← hs_eq]; exact hj'_div
                  have ht₀_eq : t₀_s = 0 := by dsimp only [t₀_s]; simp only [hs_odd, ↓reduceIte]
                  have htg_match : tagOf c' k' = tagOf c (off + t') := by
                    rw [htg', hTagAt t' (by omega), hjs_eq, ht₀_eq, Nat.zero_add]
                  obtain ⟨hc'_eq, hk'_eq⟩ := hTagInj c' hc' k' hk' c hc_p (off + t') (by omega) htg_match
                  exact ⟨hc'_eq, t', ht_lo, hk'_eq⟩
                · exact False.elim (Set.disjoint_left.mp (hDisjGad s' t' hs_eq ht_lo) hp_segG hp_seg')
              · by_cases ht_cOut : t' = 6
                · subst ht_cOut
                  have h2j'_lt : 2 * j'.val + 1 < 2 * k := by have := j'.isLt; omega
                  have hU_eq : (curledStrand j').getD 6 0 = W_pt ⟨2 * j'.val + 1, h2j'_lt⟩ := by
                    rw [(hStrandSub j').1 6 (by omega), (hOutLegProps j').2.2]
                  have hV_eq : (curledStrand j').getD 7 0 = (extRegPts j').getD 0 0 :=
                    (hStrandSub j').2.1 0 (by omega)
                  rw [hU_eq, hV_eq] at hp_seg'
                  have hco := hConnOut j'
                  dsimp only at hco
                  split_ifs at hco with hcond_co
                  · have hp_W : p = projXY (W_pt ⟨2 * j'.val + 1, h2j'_lt⟩) :=
                      Set.mem_singleton_iff.mp (hco ⟨hp_segG, hp_seg'⟩)
                    have hs_eq : s = ⟨2 * j'.val + 1, h2j'_lt⟩ := Fin.ext hcond_co.1
                    have hs_odd : ¬ s.val % 2 = 0 := by omega
                    have hPh_eq : P_hi = W_pt ⟨2 * j'.val + 1, h2j'_lt⟩ := by
                      dsimp only [P_hi]; simp only [hs_odd, ↓reduceIte]; exact congrArg W_pt hs_eq
                    have hp_def : p = (1 - α) • projXY ((legCurlGadget P_lo P_hi δ_curl).getD 5 0) +
                        α • projXY ((legCurlGadget P_lo P_hi δ_curl).getD 6 0) := by
                      dsimp only [p]; rw [hcond_co.2, hGad_def]
                    have haff : projXY ((legCurlGadget P_lo P_hi δ_curl).getD 6 0) =
                        (1 - α) • projXY ((legCurlGadget P_lo P_hi δ_curl).getD 5 0) +
                          α • projXY ((legCurlGadget P_lo P_hi δ_curl).getD 6 0) :=
                      calc projXY ((legCurlGadget P_lo P_hi δ_curl).getD 6 0)
                          = projXY P_hi := congrArg projXY hG6
                        _ = projXY (W_pt ⟨2 * j'.val + 1, h2j'_lt⟩) := congrArg projXY hPh_eq
                        _ = p := hp_W.symm
                        _ = (1 - α) • projXY ((legCurlGadget P_lo P_hi δ_curl).getD 5 0) +
                              α • projXY ((legCurlGadget P_lo P_hi δ_curl).getD 6 0) := hp_def
                    rcases hVertOnSegGad 6 (by omega) 5 (by omega) α ⟨le_of_lt hα.1, le_of_lt hα.2⟩ haff with
                        ⟨h65, _⟩ | ⟨_, hα1⟩
                    · omega
                    · linarith [hα.2]
                  · exact False.elim (Set.disjoint_left.mp hco hp_segG hp_seg')
                · by_cases ht_ext : t' < 6 + m_ext
                  · let idx := t' - 7
                    have hidx1 : idx + 1 < m_ext := by omega
                    have ht_eq1 : t' = 7 + idx := by omega
                    rw [ht_eq1, (hStrandSub j').2.1 idx (by omega),
                      show 7 + idx + 1 = 7 + (idx + 1) by omega,
                      (hStrandSub j').2.1 (idx + 1) hidx1] at hp_seg'
                    exact False.elim (Set.disjoint_left.mp (hDisjExt j' idx hidx1) hp_segG hp_seg')
                  · by_cases ht_cIn : t' = 6 + m_ext
                    · have h2ni_lt : 2 * (nextIn j').val < 2 * k := by have := (nextIn j').isLt; omega
                      have ht_eq1 : t' = 7 + (m_ext - 1) := by omega
                      have ht_eq2 : t' + 1 = 7 + m_ext + 0 := by omega
                      have hU_eq : (curledStrand j').getD t' 0 = (extRegPts j').getD (m_ext - 1) 0 := by
                        rw [ht_eq1]; exact (hStrandSub j').2.1 (m_ext - 1) (by omega)
                      have hV_eq : (curledStrand j').getD (t' + 1) 0 = W_pt ⟨2 * (nextIn j').val, h2ni_lt⟩ := by
                        rw [ht_eq2, (hStrandSub j').2.2 0 (by omega), (hInLegProps (nextIn j')).2.1]
                      rw [hU_eq, hV_eq] at hp_seg'
                      have hci := hConnIn j'
                      dsimp only at hci
                      split_ifs at hci with hcond_ci
                      · have hp_W : p = projXY (W_pt ⟨2 * (nextIn j').val, h2ni_lt⟩) :=
                          Set.mem_singleton_iff.mp (hci ⟨hp_segG, hp_seg'⟩)
                        have hs_eq : s = ⟨2 * (nextIn j').val, h2ni_lt⟩ := Fin.ext hcond_ci.1
                        have hs_even : s.val % 2 = 0 := by omega
                        have hPl_eq : P_lo = W_pt ⟨2 * (nextIn j').val, h2ni_lt⟩ := by
                          dsimp only [P_lo]; simp only [hs_even, ↓reduceIte]; exact congrArg W_pt hs_eq
                        have hp_def : p = (1 - α) • projXY ((legCurlGadget P_lo P_hi δ_curl).getD 0 0) +
                            α • projXY ((legCurlGadget P_lo P_hi δ_curl).getD 1 0) := by
                          dsimp only [p]; rw [hcond_ci.2, hGad_def]
                        have haff : projXY ((legCurlGadget P_lo P_hi δ_curl).getD 0 0) =
                            (1 - α) • projXY ((legCurlGadget P_lo P_hi δ_curl).getD 0 0) +
                              α • projXY ((legCurlGadget P_lo P_hi δ_curl).getD 1 0) :=
                          calc projXY ((legCurlGadget P_lo P_hi δ_curl).getD 0 0)
                              = projXY P_lo := congrArg projXY hG0
                            _ = projXY (W_pt ⟨2 * (nextIn j').val, h2ni_lt⟩) := congrArg projXY hPl_eq
                            _ = p := hp_W.symm
                            _ = (1 - α) • projXY ((legCurlGadget P_lo P_hi δ_curl).getD 0 0) +
                                  α • projXY ((legCurlGadget P_lo P_hi δ_curl).getD 1 0) := hp_def
                        rcases hVertOnSegGad 0 (by omega) 0 (by omega) α ⟨le_of_lt hα.1, le_of_lt hα.2⟩ haff with
                            ⟨_, hα0⟩ | ⟨h01, _⟩
                        · linarith [hα.1]
                        · omega
                      · exact False.elim (Set.disjoint_left.mp hci hp_segG hp_seg')
                    · have h2ni_lt : 2 * (nextIn j').val < 2 * k := by have := (nextIn j').isLt; omega
                      let m' := t' - (7 + m_ext)
                      have hm'_lt : m' < 6 := by omega
                      have ht_eq1 : t' = 7 + m_ext + m' := by omega
                      have ht_eq2 : t' + 1 = 7 + m_ext + (m' + 1) := by omega
                      let s' : Fin (2 * k) := ⟨2 * (nextIn j').val, h2ni_lt⟩
                      have hs'_even : s'.val % 2 = 0 := by dsimp only [s']; omega
                      have hdiv_eq : (⟨s'.val / 2, by omega⟩ : Fin k) = nextIn j' :=
                        Fin.ext (by dsimp only [s']; omega)
                      have hU_eq : (curledStrand j').getD t' 0 = (gadOf s').getD m' 0 := by
                        rw [ht_eq1, (hStrandSub j').2.2 m' (by omega), hGadDef s']; simp only [hs'_even, ↓reduceIte, hdiv_eq]
                      have hV_eq : (curledStrand j').getD (t' + 1) 0 = (gadOf s').getD (m' + 1) 0 := by
                        rw [ht_eq2, (hStrandSub j').2.2 (m' + 1) (by omega), hGadDef s']; simp only [hs'_even, ↓reduceIte, hdiv_eq]
                      rw [hU_eq, hV_eq] at hp_seg'
                      by_cases hs_eq : s' = s
                      · have hs_even : s.val % 2 = 0 := by rw [← hs_eq]; exact hs'_even
                        have hjs_eq : j_s = j' := by
                          dsimp only [j_s]; simp only [hs_even, ↓reduceIte]; rw [← hs_eq, hdiv_eq, Equiv.symm_apply_apply]
                        have ht₀_eq : t₀_s = 7 + m_ext := by
                          dsimp only [t₀_s]; simp only [hs_even, ↓reduceIte, hjs_eq]; rfl
                        have htg_match : tagOf c' k' = tagOf c (off + m') := by
                          rw [htg', hTagAt m' (by omega), hjs_eq, ht₀_eq, ht_eq1]
                        obtain ⟨hc'_eq, hk'_eq⟩ := hTagInj c' hc' k' hk' c hc_p (off + m') (by omega) htg_match
                        exact ⟨hc'_eq, m', hm'_lt, hk'_eq⟩
                      · exact False.elim (Set.disjoint_left.mp (hDisjGad s' m' hs_eq hm'_lt) hp_segG hp_seg')
            · rcases hOS' with ⟨_, _, _, _, htg0⟩ | ⟨jE, tE, htE1, htgE⟩
              · have := congrArg Prod.fst (htg'.symm.trans htg0); omega
              · have heq := htg'.symm.trans htgE
                rcases Prod.mk.inj heq with ⟨_, hsub⟩
                rcases Prod.mk.inj hsub with ⟨hj_v, ht_v⟩
                have hj_eq : j' = jE := Fin.ext hj_v
                subst hj_eq ht_v; omega
          · rcases hOS' with ⟨_, _, _, _, htg0⟩ | ⟨_, _, _, htg1⟩
            · have := congrArg Prod.fst (htg'.symm.trans htg0); omega
            · have := congrArg Prod.fst (htg'.symm.trans htg1); omega
        · rw [hAc, hBc] at hp_eq
          have hp_on_m : (1 - α') • projXY ((chChain j'c).getD rc 0) +
              α' • projXY ((chChain j'c).getD (rc + 1) 0) ∈
              segment ℝ (projXY ((polys.getD c []).getD (off + m) 0))
                (projXY ((polys.getD c []).getD ((off + m + 1) % (polys.getD c []).length) 0)) := by
            rw [← hp_eq, hEndGad.1, hEndGad.2]
            exact hp_segG
          exact False.elim (hOpenEChDisjEOS j'c rc hrc α' hα' c hc_p (off + m) (by omega) hEOS_m hp_on_m)
      have hCrPin : ∀ cr ∈ rawPolyCrossings polys, ∀ m < 6,
          ((cr.cU = c ∧ cr.kU = off + m) ∨ (cr.cO = c ∧ cr.kO = off + m)) →
          cr.cU = c ∧ cr.kU = off + 1 ∧ cr.cO = c ∧ cr.kO = off + 4 ∧ cr = cr₀ := by
        intro cr hcr_mem m hm htouch
        obtain ⟨hcU, hkU, hcO, hkO, hOpt⟩ := (hMemRawCrs polys cr).mp hcr_mem
        obtain ⟨_, _, _, _, _, hsU, hsO, hptU, hptO⟩ :=
          hOptUnpack polys cr.cU cr.kU cr.cO cr.kO cr hOpt
        rcases htouch with ⟨hcU_c, hkU_m⟩ | ⟨hcO_c, hkO_m⟩
        · have hEndU : (polys.getD cr.cU []).getD cr.kU 0 = (gadOf s).getD m 0 ∧
              (polys.getD cr.cU []).getD ((cr.kU + 1) % (polys.getD cr.cU []).length) 0 = (gadOf s).getD (m + 1) 0 := by
            subst hcU_c; rw [hkU_m]
            refine ⟨hMatch m (by omega), ?_⟩
            rw [Nat.mod_eq_of_lt (by omega), Nat.add_assoc]
            exact hMatch (m + 1) (by omega)
          have heq_pt : (1 - cr.sU) • projXY ((gadOf s).getD m 0) + cr.sU • projXY ((gadOf s).getD (m + 1) 0) =
              (1 - cr.sO) • projXY ((polys.getD cr.cO []).getD cr.kO 0) +
                cr.sO • projXY ((polys.getD cr.cO []).getD ((cr.kO + 1) % (polys.getD cr.cO []).length) 0) := by
            rw [← hEndU.1, ← hEndU.2, ← hptU, ← hptO]
          obtain ⟨hcO_c, m', hm', hkO_m'⟩ := hGadEdgeIso m hm cr.cO hcO cr.kO hkO cr.sU hsU cr.sO hsO heq_pt
          rw [hcU_c, hkU_m, hcO_c, hkO_m'] at hOpt
          by_cases h14 : (m, m') = (1, 4)
          · rcases Prod.mk.inj h14 with ⟨rfl, rfl⟩
            rw [hOpt14] at hOpt
            injection hOpt with hcr_eq
            exact ⟨hcU_c, hkU_m, hcO_c, hkO_m', hcr_eq.symm⟩
          · rw [hOptNone m hm m' hm' h14] at hOpt
            cases hOpt
        · have hEndO : (polys.getD cr.cO []).getD cr.kO 0 = (gadOf s).getD m 0 ∧
              (polys.getD cr.cO []).getD ((cr.kO + 1) % (polys.getD cr.cO []).length) 0 = (gadOf s).getD (m + 1) 0 := by
            subst hcO_c; rw [hkO_m]
            refine ⟨hMatch m (by omega), ?_⟩
            rw [Nat.mod_eq_of_lt (by omega), Nat.add_assoc]
            exact hMatch (m + 1) (by omega)
          have heq_pt : (1 - cr.sO) • projXY ((gadOf s).getD m 0) + cr.sO • projXY ((gadOf s).getD (m + 1) 0) =
              (1 - cr.sU) • projXY ((polys.getD cr.cU []).getD cr.kU 0) +
                cr.sU • projXY ((polys.getD cr.cU []).getD ((cr.kU + 1) % (polys.getD cr.cU []).length) 0) := by
            rw [← hEndO.1, ← hEndO.2, ← hptO, ← hptU]
          obtain ⟨hcU_c, m', hm', hkU_m'⟩ := hGadEdgeIso m hm cr.cU hcU cr.kU hkU cr.sO hsO cr.sU hsU heq_pt
          rw [hcU_c, hkU_m', hcO_c, hkO_m] at hOpt
          by_cases h14 : (m', m) = (1, 4)
          · rcases Prod.mk.inj h14 with ⟨rfl, rfl⟩
            rw [hOpt14] at hOpt
            injection hOpt with hcr_eq
            exact ⟨hcU_c, hkU_m', hcO_c, hkO_m, hcr_eq.symm⟩
          · rw [hOptNone m' hm' m hm h14] at hOpt
            cases hOpt

      obtain ⟨hcr₀_cU, hcr₀_kU, hcr₀_cO, hcr₀_kO, _⟩ := hOptUnpack polys c (off + 1) c (off + 4) cr₀ hOpt14
      have hcr₀_mem : cr₀ ∈ rawPolyCrossings polys := by
        rw [hMemRawCrs]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [hcr₀_cU]; exact hc_p
        · rw [hcr₀_cU, hcr₀_kU]; omega
        · rw [hcr₀_cO]; exact hc_p
        · rw [hcr₀_cO, hcr₀_kO]; omega
        · rw [hcr₀_cU, hcr₀_kU, hcr₀_cO, hcr₀_kO]; exact hOpt14

      refine ⟨?_, ?_, ?_⟩
      · intro cr hcr
        refine ⟨fun hcU_eq => ⟨?_, ?_⟩, fun hcO_eq => ⟨?_, ?_⟩⟩
        · intro hkU_eq
          have h := hCrPin cr hcr 0 (by omega) (Or.inl ⟨hcU_eq, by omega⟩)
          omega
        · intro hkU_eq
          have h := hCrPin cr hcr 5 (by omega) (Or.inl ⟨hcU_eq, hkU_eq⟩)
          omega
        · intro hkO_eq
          have h := hCrPin cr hcr 0 (by omega) (Or.inr ⟨hcO_eq, by omega⟩)
          omega
        · intro hkO_eq
          have h := hCrPin cr hcr 5 (by omega) (Or.inr ⟨hcO_eq, hkO_eq⟩)
          omega
      · refine ⟨cr₀, ⟨hcr₀_mem, Or.inl ⟨hcr₀_cU, hcr₀_kU⟩⟩, ?_⟩
        intro cr ⟨hcr_m, hcases⟩
        rcases hcases with h1 | h2 | h3 | h4
        · exact (hCrPin cr hcr_m 1 (by omega) (Or.inl h1)).2.2.2.2
        · exact (hCrPin cr hcr_m 1 (by omega) (Or.inr h2)).2.2.2.2
        · exact (hCrPin cr hcr_m 4 (by omega) (Or.inl h3)).2.2.2.2
        · exact (hCrPin cr hcr_m 4 (by omega) (Or.inr h4)).2.2.2.2
      · exact ⟨cr₀, hcr₀_mem, hcr₀_cU, hcr₀_kU, hcr₀_cO, hcr₀_kO, hcr₀_pos, hcr₀_pt⟩

    have hCrsOutBall : ∀ cr ∈ rawPolyCrossings polys, cr.pt ∉ Metric.closedBall pStar r_mid := by
      intro cr hcr_mem
      obtain ⟨hcU, hkU, hcO, hkO, hOpt⟩ := (hMemRawCrs polys cr).mp hcr_mem
      obtain ⟨_, _, _, _, hne_UO, hsU, hsO, hptU, hptO⟩ :=
        hOptUnpack polys cr.cU cr.kU cr.cO cr.kO cr hOpt
      have hpt_segU : cr.pt ∈ segment ℝ (projXY ((polys.getD cr.cU []).getD cr.kU 0))
          (projXY ((polys.getD cr.cU []).getD ((cr.kU + 1) % (polys.getD cr.cU []).length) 0)) := by
        rw [hptU]; exact hAffineMemSeg _ _ cr.sU ⟨le_of_lt hsU.1, le_of_lt hsU.2⟩
      have hpt_segO : cr.pt ∈ segment ℝ (projXY ((polys.getD cr.cO []).getD cr.kO 0))
          (projXY ((polys.getD cr.cO []).getD ((cr.kO + 1) % (polys.getD cr.cO []).length) 0)) := by
        rw [hptO]; exact hAffineMemSeg _ _ cr.sO ⟨le_of_lt hsO.1, le_of_lt hsO.2⟩
      rcases hEdgeSplit cr.cU hcU cr.kU hkU with hOSU | ⟨j'U, rU, hrU, hAU, hBU, hTagU⟩
      · rcases hEOSZone cr.cU hcU cr.kU hkU hOSU with hOut | ⟨j, ⟨htg0, _⟩ | ⟨htgL, _⟩⟩
        · exact hOut cr.pt hpt_segU
        · let s : Fin (2 * k) := ⟨2 * j.val + 1, by omega⟩
          have hs_odd : ¬ s.val % 2 = 0 := by dsimp only [s]; omega
          obtain ⟨c₀, hc₀_star, off_s, hoff_s_lt, hm_props, _⟩ := hCanonGad s
          have hc₀_p : c₀ < polys.length := by rw [hLenPolys]; omega
          have htg_s0 : tagOf c₀ off_s = (1, j.val, 0) := by
            have h := (hm_props 0 (by omega)).1
            simp only [Nat.add_zero, hs_odd, ↓reduceIte] at h
            have hj_div : s.val / 2 = j.val := by dsimp only [s]; omega
            rwa [hj_div] at h
          obtain ⟨hc_eq, hk_eq⟩ := hTagInj cr.cU hcU cr.kU hkU c₀ hc₀_p off_s (by omega)
            (htg0.trans htg_s0.symm)
          have hNoEnd := (hGadCrossings c₀ off_s s hc₀_star hoff_s_lt (fun m hm => (hm_props m hm).2)).1 cr hcr_mem
          exact False.elim ((hNoEnd.1 hc_eq).1 hk_eq)
        · let s : Fin (2 * k) := ⟨2 * (nextIn j).val, by omega⟩
          have hs_even : s.val % 2 = 0 := by dsimp only [s]; omega
          obtain ⟨c₀, hc₀_star, off_s, hoff_s_lt, hm_props, _⟩ := hCanonGad s
          have hc₀_p : c₀ < polys.length := by rw [hLenPolys]; omega
          have htg_s5 : tagOf c₀ (off_s + 5) = (1, j.val, (curledStrand j).length - 2) := by
            have h := (hm_props 5 (by omega)).1
            have hj_div : nextIn.symm ⟨s.val / 2, by omega⟩ = j := by
              have h1 : (⟨s.val / 2, by omega⟩ : Fin k) = nextIn j := Fin.ext (by dsimp only [s]; omega)
              rw [h1, Equiv.symm_apply_apply]
            simp only [hs_even, ↓reduceIte, hj_div] at h
            have hlen_j := (hStrandLen j).1
            have hsub : 7 + (extRegPts j).length + 5 = (curledStrand j).length - 2 := by omega
            rwa [hsub] at h
          obtain ⟨hc_eq, hk_eq⟩ := hTagInj cr.cU hcU cr.kU hkU c₀ hc₀_p (off_s + 5) (by omega)
            (htgL.trans htg_s5.symm)
          have hNoEnd := (hGadCrossings c₀ off_s s hc₀_star hoff_s_lt (fun m hm => (hm_props m hm).2)).1 cr hcr_mem
          exact False.elim ((hNoEnd.1 hc_eq).2 hk_eq)
      · rcases hEdgeSplit cr.cO hcO cr.kO hkO with hOSO | ⟨j'O, rO, hrO, hAO, hBO, hTagO⟩
        · rw [hAU, hBU] at hptU
          rw [hptU] at hpt_segO
          exact False.elim (hOpenEChDisjEOS j'U rU hrU cr.sU hsU cr.cO hcO cr.kO hkO hOSO hpt_segO)
        · have heq_aff : (1 - cr.sU) • projXY ((chChain j'U).getD rU 0) +
              cr.sU • projXY ((chChain j'U).getD (rU + 1) 0) =
            (1 - cr.sO) • projXY ((chChain j'O).getD rO 0) +
              cr.sO • projXY ((chChain j'O).getD (rO + 1) 0) := by
            rw [← hAU, ← hBU, ← hAO, ← hBO, ← hptU, ← hptO]
          obtain ⟨hj'_eq, hr_eq, _⟩ := hChOpenGP j'U j'O rU rO
            (by rw [hChChainLen]; omega) (by rw [hChChainLen]; omega) cr.sU hsU cr.sO hsO heq_aff
          subst hj'_eq hr_eq
          obtain ⟨hc_eq, hk_eq⟩ := hEChInj cr.cU hcU cr.kU hkU cr.cO hcO cr.kO hkO j'U rU hTagU hTagO
          exact False.elim (hne_UO (Prod.ext hc_eq hk_eq))

    have hStarEventsNe : ∀ c < starComps.length,
        (compCrossingEvents (rawPolyCrossings polys) c).isEmpty = false := by
      intro c hc_sc
      have hc_star : c < numStar := by rwa [hStarCompsLen] at hc_sc
      have hc_p : c < polys.length := by rw [hLenPolys]; omega
      obtain ⟨j, hlen_lt, htg_head⟩ := hChartHead c hc_star
      have hge16 := (hStrandLen j).2
      let s : Fin (2 * k) := ⟨2 * j.val + 1, by omega⟩
      have hs_odd : ¬ s.val % 2 = 0 := by dsimp only [s]; omega
      have hj_div : (⟨s.val / 2, by omega⟩ : Fin k) = j := Fin.ext (by dsimp only [s]; omega)
      have hMatch0 : ∀ m < 7, (polys.getD c []).getD (0 + m) 0 = (gadOf s).getD m 0 := by
        intro m hm
        rw [Nat.zero_add]
        have hm_str : m < (curledStrand j).length := by omega
        have htg_m := htg_head m hm_str
        rcases hChartClass c hc_p m (by omega) with ⟨_, _, _, _, htg', _⟩ |
            ⟨jC, tC, _, htg', hAC, _⟩ | ⟨_, _, _, _, htg', _⟩
        · have := congrArg Prod.fst (htg_m.symm.trans htg'); omega
        · have heq := htg_m.symm.trans htg'
          rcases Prod.mk.inj heq with ⟨_, hsub⟩
          rcases Prod.mk.inj hsub with ⟨hj_v, ht_v⟩
          have hj_eq : j = jC := Fin.ext hj_v
          subst hj_eq ht_v
          rw [hAC, (hStrandSub j).1 m hm, hGadDef s]; simp only [hs_odd, ↓reduceIte, hj_div]
        · have := congrArg Prod.fst (htg_m.symm.trans htg'); omega
      obtain ⟨cr₀, hcr₀_mem, hcr₀_cU, _⟩ :=
        (hGadCrossings c 0 s hc_star (by omega) hMatch0).2.2
      rw [List.mem_iff_getElem] at hcr₀_mem
      rcases hcr₀_mem with ⟨r, hr, hr_eq⟩
      let ev : ℝ × ℕ × ℕ × ℕ := ((cr₀.kU : ℝ) + cr₀.sU, r, 0, 2)
      have hev_mem : ev ∈ compCrossingEvents (rawPolyCrossings polys) c := by
        unfold compCrossingEvents
        rw [List.mem_mergeSort, List.mem_flatMap]
        refine ⟨r, List.mem_range.mpr hr, ?_⟩
        rw [List.getElem?_eq_getElem hr, hr_eq]
        refine List.mem_append_left _ ?_
        simp only [hcr₀_cU, beq_self_eq_true, ↓reduceIte, List.mem_singleton, ev]
      cases h_emp : compCrossingEvents (rawPolyCrossings polys) c with
      | nil => rw [h_emp] at hev_mem; cases hev_mem
      | cons _ _ => rfl

    refine ⟨hCrsOutBall, hStarEventsNe, ?_⟩
    intro c off s hc_sc hoff_lt hMatch
    rw [hStarCompsLen] at hc_sc
    have hMatch' : ∀ m < 7, (polys.getD c []).getD (off + m) 0 = (gadOf s).getD m 0 := by
      intro m hm; rw [hGadDef s]; exact hMatch m hm
    exact hGadCrossings c off s hc_sc hoff_lt hMatch'

  
  have hk_pos : 0 < k := Nat.pos_of_ne_zero (by cases C.hk <;> omega)
  let j0 : Fin k := ⟨0, hk_pos⟩
  let VStar : R3 := (X v₀).1
  let pStar : ℝ × ℝ := projXY VStar
  let r_mid : ℝ := C.ρ_out * C.r_ext
  let W_pt : Fin (2 * k) → R3 := fun s =>
    (1 - C.ρ_out) • VStar + C.ρ_out • plLevelPt X (X v₀).2 (C.bdyEdges s)
  let Z_pt : Fin (2 * k) → R3 := fun s =>
    (1 - C.ρ_in) • VStar + C.ρ_in • plLevelPt X (X v₀).2 (C.bdyEdges s)
  let S_pt : ℕ → R3 := fun u => (1 - C.ρ_in / 2) • VStar + (C.ρ_in / 2) • (X u).1
  let inLeg : Fin k → List R3 := fun j =>
    legCurlGadget (W_pt ⟨2 * j.val, by omega⟩) (Z_pt ⟨2 * j.val, by omega⟩) δ_curl
  let outLeg : Fin k → List R3 := fun j =>
    legCurlGadget (Z_pt ⟨2 * j.val + 1, by omega⟩) (W_pt ⟨2 * j.val + 1, by omega⟩) δ_curl
  let gadOf : Fin (2 * k) → List R3 := fun s =>
    if s.val % 2 = 0 then inLeg ⟨s.val / 2, by omega⟩ else outLeg ⟨s.val / 2, by omega⟩
  let curledStrand : Fin k → List R3 := fun j => outLeg j ++ extRegPts j ++ inLeg (C.nextIn j)
  let Z_in : Fin k → R3 := fun u => Z_pt ⟨2 * u.val, by omega⟩
  let Z_out : Fin k → R3 := fun u => Z_pt ⟨2 * u.val + 1, by omega⟩
  let lowCh : Fin k → List R3 := fun j => (C.lowRuns j).map S_pt

  rcases hZone with ⟨hδ_in, hExtLenEq, hBgLenEq, hBgCycLenEq, hZoneStrand, hZoneBg, hZoneGad⟩
  rcases hValidC with ⟨hr_ext_pos, hρ_out_pos, _, _, _, _, _, _, _, hRunsValid, _, _, hExtChainsValid, _⟩
  rcases hStarGP with ⟨_, hWZ_ne, _, _, hStarChGP⟩

  have hr_mid_pos : 0 < r_mid := mul_pos hρ_out_pos hr_ext_pos
  have hLowChLen : ∀ j : Fin k, 1 ≤ (lowCh j).length := fun j => by
    dsimp only [lowCh]; rw [List.length_map]; exact (hRunsValid j).1
  have hExtLenGe2 : ∀ j : Fin k, 2 ≤ (extRegPts j).length := fun j => by
    rw [hExtLenEq j]; exact (hExtChainsValid j).1

  have hGetElemIdxEq : ∀ {α : Type} (xs : List α) {i₁ i₂ : ℕ} (h : i₁ = i₂)
      (h₁ : i₁ < xs.length) (h₂ : i₂ < xs.length), xs[i₁]'h₁ = xs[i₂]'h₂ := by
    intro α xs i₁ i₂ h _ _; subst h; rfl

  have hGadEq : ∀ s : Fin (2 * k),
      let P_lo := if s.val % 2 = 0 then W_pt s else Z_pt s
      let P_hi := if s.val % 2 = 0 then Z_pt s else W_pt s
      gadOf s = legCurlGadget P_lo P_hi δ_curl ∧ projXY P_hi ≠ projXY P_lo := by
    intro s
    dsimp only
    by_cases hs : s.val % 2 = 0
    · have hs_eq : (⟨2 * (s.val / 2), by omega⟩ : Fin (2 * k)) = s :=
        Fin.ext (show 2 * (s.val / 2) = s.val by omega)
      simp only [gadOf, inLeg, hs, ↓reduceIte]
      rw [hs_eq]
      exact ⟨rfl, (hWZ_ne s).symm⟩
    · have hs_eq : (⟨2 * (s.val / 2) + 1, by omega⟩ : Fin (2 * k)) = s :=
        Fin.ext (show 2 * (s.val / 2) + 1 = s.val by omega)
      simp only [gadOf, outLeg, hs, ↓reduceIte]
      rw [hs_eq]
      exact ⟨rfl, hWZ_ne s⟩

  have hInLegProps : ∀ j : Fin k,
      (inLeg j).length = 7 ∧
      (inLeg j).getD 0 0 = W_pt ⟨2 * j.val, by omega⟩ ∧
      (inLeg j).getD 6 0 = Z_in j := by
    intro j
    have hc := hCurl (W_pt ⟨2 * j.val, by omega⟩) (Z_pt ⟨2 * j.val, by omega⟩) δ_curl
      (hWZ_ne ⟨2 * j.val, by omega⟩).symm hδ_in
    exact ⟨hc.1, hc.2.1, hc.2.2.1⟩

  have hOutLegProps : ∀ j : Fin k,
      (outLeg j).length = 7 ∧
      (outLeg j).getD 0 0 = Z_out j ∧
      (outLeg j).getD 6 0 = W_pt ⟨2 * j.val + 1, by omega⟩ := by
    intro j
    have hc := hCurl (Z_pt ⟨2 * j.val + 1, by omega⟩) (W_pt ⟨2 * j.val + 1, by omega⟩) δ_curl
      (hWZ_ne ⟨2 * j.val + 1, by omega⟩) hδ_in
    exact ⟨hc.1, hc.2.1, hc.2.2.1⟩

  have hStrandLen : ∀ j : Fin k,
      (curledStrand j).length = 14 + (extRegPts j).length ∧ 16 ≤ (curledStrand j).length := by
    intro j
    have h1 : (curledStrand j).length = 14 + (extRegPts j).length := by
      dsimp only [curledStrand]
      rw [List.length_append, List.length_append, (hOutLegProps j).1, (hInLegProps (C.nextIn j)).1]
      omega
    have h2 := hExtLenGe2 j
    exact ⟨h1, by omega⟩

  have hStrandSub : ∀ j : Fin k,
      (∀ m < 7, (curledStrand j).getD m 0 = (outLeg j).getD m 0) ∧
      (∀ idx < (extRegPts j).length, (curledStrand j).getD (7 + idx) 0 = (extRegPts j).getD idx 0) ∧
      (∀ m < 7,
        (curledStrand j).getD (7 + (extRegPts j).length + m) 0 = (inLeg (C.nextIn j)).getD m 0) := by
    intro j
    have hout_len := (hOutLegProps j).1
    have hin_len := (hInLegProps (C.nextIn j)).1
    have htot := (hStrandLen j).1
    refine ⟨?_, ?_, ?_⟩
    · intro m hm
      have hm_tot : m < (curledStrand j).length := by omega
      have hm_out : m < (outLeg j).length := by omega
      have hm_mid : m < (outLeg j ++ extRegPts j).length := by rw [List.length_append]; omega
      rw [List.getD_eq_getElem _ 0 hm_tot, List.getD_eq_getElem _ 0 hm_out]
      dsimp only [curledStrand]
      rw [List.getElem_append_left hm_mid, List.getElem_append_left hm_out]
    · intro idx hidx
      have h_tot : 7 + idx < (curledStrand j).length := by omega
      have h_mid : 7 + idx < (outLeg j ++ extRegPts j).length := by rw [List.length_append]; omega
      rw [List.getD_eq_getElem _ 0 h_tot, List.getD_eq_getElem _ 0 hidx]
      dsimp only [curledStrand]
      rw [List.getElem_append_left h_mid, List.getElem_append_right (by omega)]
      exact hGetElemIdxEq (extRegPts j) (by omega) _ hidx
    · intro m hm
      have h_tot : 7 + (extRegPts j).length + m < (curledStrand j).length := by omega
      have h_in : m < (inLeg (C.nextIn j)).length := by omega
      have h_ge : (outLeg j ++ extRegPts j).length ≤ 7 + (extRegPts j).length + m := by
        rw [List.length_append]; omega
      rw [List.getD_eq_getElem _ 0 h_tot, List.getD_eq_getElem _ 0 h_in]
      dsimp only [curledStrand]
      rw [List.getElem_append_right h_ge]
      exact hGetElemIdxEq (inLeg (C.nextIn j)) (by rw [List.length_append]; omega) _ h_in

  have hStrandEnds : ∀ j : Fin k,
      3 ≤ (curledStrand j).length ∧
      (curledStrand j).getD 0 0 = Z_out j ∧
      (curledStrand j).getD ((curledStrand j).length - 1) 0 = Z_in (C.nextIn j) := by
    intro j
    obtain ⟨hlen_eq, _⟩ := hStrandLen j
    refine ⟨by omega, ?_, ?_⟩
    · rw [(hStrandSub j).1 0 (by omega), (hOutLegProps j).2.1]
    · have hsub : (curledStrand j).length - 1 = 7 + (extRegPts j).length + 6 := by omega
      rw [hsub, (hStrandSub j).2.2 6 (by omega), (hInLegProps (C.nextIn j)).2.2]

  let F_low := assembleCollarFrame j0 curledStrand lowCh bgRegPolys orb_m
  obtain ⟨tagLow, hChartLow⟩ := hPartS3 hk_pos C.nextIn curledStrand lowCh bgRegPolys
    Z_in Z_out id orb_m hStrandEnds hLowChLen
    (fun L hL => ⟨(hOrb_m_cyc L hL).1, (hOrb_m_cyc L hL).2.1, fun idx hidx => (hOrb_m_cyc L hL).2.2 idx hidx⟩)
    hOrb_m_uniq

  refine ⟨hδ_in, hExtLenEq, hBgLenEq, hBgCycLenEq, hZoneStrand, hZoneBg, ?_⟩
  intro polys starComps hPolysEq hPresentation
  rcases hPresentation with ⟨orbs, chFn, inOf, hBij, hOrbsCyc, hOrbsUniq, hStarEq, hWiring⟩
  have hPolysFrame : polys = assembleCollarFrame j0 curledStrand chFn bgRegPolys orbs := by
    rw [hPolysEq, hStarEq]; rfl
  have hStarCompsLen : starComps.length = orbs.length := by
    rw [hStarEq, List.length_map]
  have hEmb : IsEmbeddedPolygonalLink polys := by
    rw [hPolysFrame]
    exact hEmbAll orbs chFn inOf hBij hOrbsCyc hOrbsUniq hWiring
  have hChGP := hStarChGP chFn inOf hBij hWiring

  obtain ⟨tagOf, hChart⟩ := hPartS3 hk_pos C.nextIn curledStrand chFn bgRegPolys
    Z_in Z_out inOf orbs hStrandEnds hChGP.1 hOrbsCyc hOrbsUniq
  rw [← hPolysFrame] at hChart

  have hRegPolys : IsRegularPolygonalLink polys :=
    hPartS4 C.nextIn pStar r_mid hr_mid_pos W_pt Z_pt curledStrand lowCh chFn
      bgRegPolys F_low polys inOf hBij orb_m.length orbs.length tagLow tagOf
      (fun j => (hStrandLen j).2) hStrandEnds hZoneStrand hZoneBg hChGP
      hChartLow hChart hRegLow hEmb

  obtain ⟨hCrsOutBall, hStarEventsNe, hGadCrs⟩ :=
    hPartS5 C.nextIn hCurl δ_curl hδ_in pStar r_mid hr_mid_pos W_pt Z_pt
      inLeg outLeg extRegPts curledStrand chFn gadOf (fun _ => rfl)
      bgRegPolys polys starComps inOf orbs.length hStarCompsLen tagOf
      hExtLenGe2 hGadEq hInLegProps hOutLegProps hStrandLen hStrandSub
      hZoneStrand hZoneBg hZoneGad hChGP hChart hEmb

  exact ⟨hRegPolys, hCrsOutBall, hStarEventsNe, hGadCrs⟩


theorem curled_collar_regularization_and_crossings (R : ℕ) (X : ℕ → R3 × ℝ) (v₀ k : ℕ)
    (C : StarCollarData R X v₀ k)
    (hValidC : ValidStarCollarData R X v₀ k C)
    (hCurl : LegCurlGadgetSpec)
    (hPert : ∀ polys : List (List R3),
      IsEmbeddedPolygonalLink polys →
      ∃ δ_pert : ℝ, 0 < δ_pert ∧
        ∀ polys' : List (List R3),
          polys'.length = polys.length →
          (∀ c < polys.length, (polys'.getD c []).length = (polys.getD c []).length) →
          (∀ c < polys.length, ∀ k < (polys.getD c []).length,
            ‖(polys'.getD c []).getD k 0 - (polys.getD c []).getD k 0‖ < δ_pert) →
          IsEmbeddedPolygonalLink polys' ∧ PLLinkIsotopic polys polys')
    (hRegKeep : ∀ (polys : List (List R3)) (ε : ℝ) (keep : ℕ → ℕ → Bool),
      IsEmbeddedPolygonalLink polys →
      0 < ε →
      (∀ i₁ : Fin polys.length, ∀ k₁ : Fin (polys[i₁.val]'i₁.isLt).length,
        keep i₁.val k₁.val = true →
        ∀ i₂ : Fin polys.length, ∀ k₂ : Fin (polys[i₂.val]'i₂.isLt).length,
          keep i₂.val k₂.val = true →
          projXY ((polys[i₁.val]'i₁.isLt)[k₁.val]'k₁.isLt) =
            projXY ((polys[i₂.val]'i₂.isLt)[k₂.val]'k₂.isLt) →
          i₁ = i₂ ∧ k₁.val = k₂.val) →
      (∀ i₁ : Fin polys.length, ∀ k₁ : Fin (polys[i₁.val]'i₁.isLt).length,
        keep i₁.val k₁.val = true →
        ∀ i₂ : Fin polys.length, ∀ k₂ : Fin (polys[i₂.val]'i₂.isLt).length,
          keep i₂.val k₂.val = true →
          keep i₂.val ((k₂.val + 1) % (polys[i₂.val]'i₂.isLt).length) = true →
          ∀ s₂ ∈ Set.Ico (k₂.val : ℝ) ((k₂.val : ℝ) + 1),
            projXY ((polys[i₁.val]'i₁.isLt)[k₁.val]'k₁.isLt) =
              projXY (plCurve (polys[i₂.val]'i₂.isLt) s₂) →
            i₁ = i₂ ∧ s₂ = (k₁.val : ℝ)) →
      (∀ i₁ i₂ : Fin polys.length,
        ∀ k₁ : Fin (polys[i₁.val]'i₁.isLt).length,
        ∀ k₂ : Fin (polys[i₂.val]'i₂.isLt).length,
        keep i₁.val k₁.val = true →
        keep i₁.val ((k₁.val + 1) % (polys[i₁.val]'i₁.isLt).length) = true →
        keep i₂.val k₂.val = true →
        keep i₂.val ((k₂.val + 1) % (polys[i₂.val]'i₂.isLt).length) = true →
        ∀ s₁ ∈ Set.Ioo (k₁.val : ℝ) ((k₁.val : ℝ) + 1),
        ∀ s₂ ∈ Set.Ioo (k₂.val : ℝ) ((k₂.val : ℝ) + 1),
          (i₁.val, s₁) ≠ (i₂.val, s₂) →
          projXY (plCurve (polys[i₁.val]'i₁.isLt) s₁) =
            projXY (plCurve (polys[i₂.val]'i₂.isLt) s₂) →
          let P₁ := polys[i₁.val]'i₁.isLt
          let P₂ := polys[i₂.val]'i₂.isLt
          let d₁ := projXY (P₁[(k₁.val + 1) % P₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₁.isLt))) -
                    projXY (P₁[k₁.val]'k₁.isLt)
          let d₂ := projXY (P₂[(k₂.val + 1) % P₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₂.isLt))) -
                    projXY (P₂[k₂.val]'k₂.isLt)
          d₁.1 * d₂.2 - d₁.2 * d₂.1 ≠ 0 ∧
          ∀ i₃ : Fin polys.length, ∀ k₃ : Fin (polys[i₃.val]'i₃.isLt).length,
            keep i₃.val k₃.val = true →
            keep i₃.val ((k₃.val + 1) % (polys[i₃.val]'i₃.isLt).length) = true →
            ∀ s₃ ∈ Set.Ico (k₃.val : ℝ) ((k₃.val : ℝ) + 1),
              projXY (plCurve (polys[i₃.val]'i₃.isLt) s₃) = projXY (plCurve P₁ s₁) →
              (i₃ = i₁ ∧ s₃ = s₁) ∨ (i₃ = i₂ ∧ s₃ = s₂)) →
      ∃ polys_reg : List (List R3),
        polys_reg.length = polys.length ∧
        (∀ c < polys.length, (polys_reg.getD c []).length = (polys.getD c []).length) ∧
        (∀ c < polys.length, ∀ k < (polys.getD c []).length,
          ‖(polys_reg.getD c []).getD k 0 - (polys.getD c []).getD k 0‖ < ε) ∧
        (∀ c < polys.length, ∀ k < (polys.getD c []).length,
          keep c k = true → (polys_reg.getD c []).getD k 0 = (polys.getD c []).getD k 0) ∧
        IsRegularPolygonalLink polys_reg ∧ PLLinkIsotopic polys polys_reg)
    (orb_m orb_p : List (List (Fin k)))
    (hOrb : ValidOrbitPair C orb_m orb_p) :
    ∃ (δ_curl : ℝ) (extRegPts : Fin k → List R3) (bgRegPolys : List (List R3)),
      ValidCurledCollarData R X v₀ k C δ_curl extRegPts bgRegPolys ∧
      let hk_pos := Nat.pos_of_ne_zero (by cases C.hk <;> omega)
      let j0 := (⟨0, hk_pos⟩ : Fin k)
      let VStar := (X v₀).1
      let Q_star := fun s : Fin (2 * k) => plLevelPt X (X v₀).2 (C.bdyEdges s)
      let W_pt := fun s : Fin (2 * k) => (1 - C.ρ_out) • VStar + C.ρ_out • Q_star s
      let Z_pt := fun s : Fin (2 * k) => (1 - C.ρ_in) • VStar + C.ρ_in • Q_star s
      let S_pt := fun u : ℕ => (1 - C.ρ_in / 2) • VStar + (C.ρ_in / 2) • (X u).1
      let uncurlStrand := fun j : Fin k =>
        [Z_pt ⟨2 * j.val + 1, by omega⟩, W_pt ⟨2 * j.val + 1, by omega⟩] ++
        (C.extChains j).map (plLevelPt X (X v₀).2) ++
        [W_pt ⟨2 * (C.nextIn j).val, by omega⟩, Z_pt ⟨2 * (C.nextIn j).val, by omega⟩]
      let curledStrand := fun j : Fin k =>
        legCurlGadget (Z_pt ⟨2 * j.val + 1, by omega⟩) (W_pt ⟨2 * j.val + 1, by omega⟩) δ_curl ++
        extRegPts j ++
        legCurlGadget (W_pt ⟨2 * (C.nextIn j).val, by omega⟩) (Z_pt ⟨2 * (C.nextIn j).val, by omega⟩) δ_curl
      let bgBase := C.bgCycles.map (fun cyc => cyc.map (plLevelPt X (X v₀).2))
      let orb_p_hi := orb_p.map (fun L => L.map (fun j_in =>
        (⟨(j_in.val + k - 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k)))
      PLLinkIsotopic
        (assembleCollarFrame j0 uncurlStrand (fun j => (C.lowRuns j).map S_pt) bgBase orb_m)
        (assembleCollarFrame j0 curledStrand (fun j => (C.lowRuns j).map S_pt) bgRegPolys orb_m) ∧
      PLLinkIsotopic
        (assembleCollarFrame j0 uncurlStrand (fun j_hi => ((C.highRuns j_hi).reverse).map S_pt) bgBase orb_p_hi)
        (assembleCollarFrame j0 curledStrand (fun j_hi => ((C.highRuns j_hi).reverse).map S_pt) bgRegPolys orb_p_hi) :=
by
  have hk_pos : 0 < k := Nat.pos_of_ne_zero (by cases C.hk <;> omega)
  let j0 : Fin k := ⟨0, hk_pos⟩
  let VStar : R3 := (X v₀).1
  let Q_star : Fin (2 * k) → R3 := fun s => plLevelPt X (X v₀).2 (C.bdyEdges s)
  let W_pt : Fin (2 * k) → R3 := fun s => (1 - C.ρ_out) • VStar + C.ρ_out • Q_star s
  let Z_pt : Fin (2 * k) → R3 := fun s => (1 - C.ρ_in) • VStar + C.ρ_in • Q_star s
  let S_pt : ℕ → R3 := fun u => (1 - C.ρ_in / 2) • VStar + (C.ρ_in / 2) • (X u).1
  let extBase : Fin k → List R3 := fun j => (C.extChains j).map (plLevelPt X (X v₀).2)
  let bgBase : List (List R3) := C.bgCycles.map (fun cyc => cyc.map (plLevelPt X (X v₀).2))
  let preStrand : ℝ → Fin k → List R3 := fun δ j =>
    legCurlGadget (Z_pt ⟨2 * j.val + 1, by omega⟩) (W_pt ⟨2 * j.val + 1, by omega⟩) δ ++
    extBase j ++
    legCurlGadget (W_pt ⟨2 * (C.nextIn j).val, by omega⟩) (Z_pt ⟨2 * (C.nextIn j).val, by omega⟩) δ
  let φ : Fin k → Fin k := fun j_in => ⟨(j_in.val + k - 1) % k, Nat.mod_lt _ hk_pos⟩
  let ψ : Fin k → Fin k := fun j => ⟨(j.val + 1) % k, Nat.mod_lt _ hk_pos⟩
  let orb_p_hi : List (List (Fin k)) := orb_p.map (fun L => L.map φ)
  let lowCh : Fin k → List R3 := fun j => (C.lowRuns j).map S_pt
  let highCh : Fin k → List R3 := fun j_hi => ((C.highRuns j_hi).reverse).map S_pt
  let chMid : Fin k → List R3 := fun j =>
    if j.val = 1 then [VStar]
    else if j.val = 0 then ((C.highRuns ⟨0, hk_pos⟩).reverse).map S_pt
    else (C.lowRuns ⟨2 % k, Nat.mod_lt _ hk_pos⟩).map S_pt

  have hψφ : ∀ x : Fin k, ψ (φ x) = x := by
    intro x
    apply Fin.ext
    dsimp only [φ, ψ]
    have hx := x.isLt
    rcases C.hk with rfl | rfl <;> omega
  have hφψ : ∀ x : Fin k, φ (ψ x) = x := by
    intro x
    apply Fin.ext
    dsimp only [φ, ψ]
    have hx := x.isLt
    rcases C.hk with rfl | rfl <;> omega
  have hφ_inj : Function.Injective φ := Function.LeftInverse.injective hψφ

  rcases hOrb with ⟨hOrb_m_cyc, hOrb_m_uniq, hOrb_p_cyc, hOrb_p_uniq⟩

  have hOrb_p_hi_cyc : ∀ L' ∈ orb_p_hi, 1 ≤ L'.length ∧ L'.Nodup ∧
      ∀ idx < L'.length, ψ (L'.getD ((idx + 1) % L'.length) j0) = C.nextIn (L'.getD idx j0) := by
    intro L' hL'
    rw [List.mem_map] at hL'
    rcases hL' with ⟨L, hL_mem, rfl⟩
    obtain ⟨hL_len, hL_nd, hL_step⟩ := hOrb_p_cyc L hL_mem
    refine ⟨by simpa using hL_len, hL_nd.map hφ_inj, ?_⟩
    intro idx hidx
    have hidx_L : idx < L.length := by simpa using hidx
    have hmod_L : (idx + 1) % L.length < L.length := Nat.mod_lt _ (by omega)
    have hmod_map : (idx + 1) % (L.map φ).length < (L.map φ).length := by
      simpa using hmod_L
    rw [List.getD_eq_getElem _ j0 hmod_map, List.getD_eq_getElem _ j0 hidx]
    simp only [List.length_map, List.getElem_map]
    rw [hψφ]
    have hstep := hL_step idx hidx_L
    have hlhs : L.getD ((idx + 1) % L.length) ⟨0, hk_pos⟩ = L[(idx + 1) % L.length]'hmod_L :=
      List.getD_eq_getElem _ _ hmod_L
    have harg : (⟨((L.getD idx ⟨0, hk_pos⟩).val + k - 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) =
        φ (L[idx]'hidx_L) := by
      apply Fin.ext
      dsimp only [φ]
      rw [List.getD_eq_getElem _ _ hidx_L]
    exact hlhs.symm.trans (hstep.trans (congrArg C.nextIn harg))

  have hOrb_p_hi_uniq : ∀ j : Fin k, ∃! c : Fin orb_p_hi.length, j ∈ orb_p_hi[c.val]'c.isLt := by
    intro j
    obtain ⟨c₀, hc₀_mem, hc₀_uniq⟩ := hOrb_p_uniq (ψ j)
    have hlen_eq : orb_p_hi.length = orb_p.length := List.length_map _
    have hc₀_lt : c₀.val < orb_p_hi.length := by have := c₀.isLt; omega
    refine ⟨⟨c₀.val, hc₀_lt⟩, ?_, ?_⟩
    · dsimp only [orb_p_hi]
      rw [List.getElem_map, List.mem_map]
      exact ⟨ψ j, hc₀_mem, hφψ j⟩
    · intro c hc
      have hc_lt : c.val < orb_p.length := by have := c.isLt; omega
      dsimp only [orb_p_hi] at hc
      rw [List.getElem_map, List.mem_map] at hc
      rcases hc with ⟨x, hx_mem, rfl⟩
      have hx_eq : x = ψ (φ x) := (hψφ x).symm
      rw [hx_eq] at hx_mem
      have hc_eq : (⟨c.val, hc_lt⟩ : Fin orb_p.length) = c₀ :=
        hc₀_uniq ⟨c.val, hc_lt⟩ hx_mem
      exact Fin.ext (congrArg (fun x : Fin orb_p.length => x.val) hc_eq)

  obtain ⟨d_sep, hStarGP⟩ := star_radial_rays_and_inner_chord_gp R X v₀ k C hValidC
  have hd_sep_pos : 0 < d_sep := hStarGP.1
  have hr_ext_pos : 0 < C.r_ext := hValidC.1
  have hρ_out_pos : 0 < C.ρ_out := hValidC.2.1

  obtain ⟨⟨δ_curl_max, orb_mid, hδ_max_in, hMidOrb, hPreFrames⟩, hOrbEmbTrans⟩ :=
    uniform_collar_leg_curl_and_orbit_equiv R X v₀ k C hValidC hCurl orb_m orb_p
      ⟨hOrb_m_cyc, hOrb_m_uniq, hOrb_p_cyc, hOrb_p_uniq⟩

  let distList : List ℝ :=
    (List.finRange (2 * k)).map (fun s => dist (projXY (W_pt s)) (projXY (Z_pt s)))
  let D_max : ℝ := distList.foldr max 1
  have hD_ge1 : 1 ≤ D_max := by
    dsimp only [D_max]
    suffices ∀ xs : List ℝ, 1 ≤ xs.foldr max 1 from this distList
    intro xs
    induction xs with
    | nil => exact le_rfl
    | cons hd tl ih => exact le_trans ih (le_max_right hd _)
  have hD_pos : 0 < D_max := lt_of_lt_of_le zero_lt_one hD_ge1
  have hDist_le_D : ∀ s : Fin (2 * k), dist (projXY (W_pt s)) (projXY (Z_pt s)) ≤ D_max := by
    intro s
    have hs_mem : dist (projXY (W_pt s)) (projXY (Z_pt s)) ∈ distList :=
      List.mem_map.mpr ⟨s, List.mem_finRange s, rfl⟩
    dsimp only [D_max]
    suffices ∀ (y : ℝ) (xs : List ℝ), y ∈ xs → y ≤ xs.foldr max 1 from this _ distList hs_mem
    intro y xs hy
    induction xs with
    | nil => cases hy
    | cons hd tl ih =>
        rw [List.mem_cons] at hy
        rcases hy with rfl | htl
        · exact le_max_left _ _
        · exact le_trans (ih htl) (le_max_right _ _)

  let B_2d : ℝ := min ((C.ρ_out * C.r_ext) / 5) (min (C.r_ext / 8) (d_sep / 3))
  have hB_pos : 0 < B_2d := by
    refine lt_min ?_ (lt_min ?_ ?_)
    · exact div_pos (mul_pos hρ_out_pos hr_ext_pos) (by norm_num)
    · linarith
    · linarith

  let δ_curl : ℝ := min (δ_curl_max / 2) (B_2d / (6 * D_max))
  have hδ_pos : 0 < δ_curl := by
    refine lt_min ?_ ?_
    · linarith [hδ_max_in.1]
    · exact div_pos hB_pos (by linarith)
  have hδ_lt_max : δ_curl < δ_curl_max :=
    lt_of_le_of_lt (min_le_left _ _) (by linarith [hδ_max_in.1])
  have hδ_in_max : δ_curl ∈ Set.Ioo (0 : ℝ) δ_curl_max := ⟨hδ_pos, hδ_lt_max⟩
  have hδ_in_eighth : δ_curl ∈ Set.Ioo (0 : ℝ) (1 / 8) :=
    ⟨hδ_pos, lt_trans hδ_lt_max hδ_max_in.2⟩
  have hδ_small : ∀ s : Fin (2 * k),
      3 * δ_curl * dist (projXY (W_pt s)) (projXY (Z_pt s)) < B_2d := by
    intro s
    have hle_B : δ_curl ≤ B_2d / (6 * D_max) := min_le_right _ _
    have hdist_le : dist (projXY (W_pt s)) (projXY (Z_pt s)) ≤ D_max := hDist_le_D s
    have h1 : 3 * δ_curl * dist (projXY (W_pt s)) (projXY (Z_pt s)) ≤ 3 * δ_curl * D_max :=
      mul_le_mul_of_nonneg_left hdist_le (by linarith)
    have h2 : 3 * δ_curl * D_max ≤ 3 * (B_2d / (6 * D_max)) * D_max := by
      have h3 : 3 * δ_curl ≤ 3 * (B_2d / (6 * D_max)) := by linarith
      exact mul_le_mul_of_nonneg_right h3 (le_of_lt hD_pos)
    have h3 : 3 * (B_2d / (6 * D_max)) * D_max = B_2d / 2 := by
      have hD_ne : D_max ≠ 0 := ne_of_gt hD_pos
      field_simp [hD_ne]
      ring
    linarith

  obtain ⟨⟨hEmbLowPre, hIsoLowPre⟩, ⟨hEmbHighPre, hIsoHighPre⟩, hEmbMidPre⟩ :=
    hPreFrames δ_curl hδ_in_max
  obtain ⟨δ_pert_hi, hδ_hi_pos, hBall_hi⟩ := hPert _ hEmbHighPre

  have hMidPertEx : ∃ δ_pert_mid : ℝ, 0 < δ_pert_mid ∧
      (k = 3 →
        let F_mid_pre := assembleCollarFrame j0 (preStrand δ_curl) chMid bgBase orb_mid
        ∀ polys' : List (List R3),
          polys'.length = F_mid_pre.length →
          (∀ c < F_mid_pre.length, (polys'.getD c []).length = (F_mid_pre.getD c []).length) →
          (∀ c < F_mid_pre.length, ∀ idx < (F_mid_pre.getD c []).length,
            ‖(polys'.getD c []).getD idx 0 - (F_mid_pre.getD c []).getD idx 0‖ < δ_pert_mid) →
          IsEmbeddedPolygonalLink polys' ∧ PLLinkIsotopic F_mid_pre polys') := by
    by_cases hk3 : k = 3
    · obtain ⟨δ_m, hδ_m_pos, hBall_m⟩ := hPert _ (hEmbMidPre hk3)
      exact ⟨δ_m, hδ_m_pos, fun _ => hBall_m⟩
    · exact ⟨1, zero_lt_one, fun h => False.elim (hk3 h)⟩
  obtain ⟨δ_pert_mid, hδ_mid_pos, hBall_mid⟩ := hMidPertEx

  let ε_target : ℝ := min δ_pert_hi δ_pert_mid
  have hε_pos : 0 < ε_target := lt_min hδ_hi_pos hδ_mid_pos

  obtain ⟨extRegPts, bgRegPolys, hZone, hRegLow, hIsoLowReg, hFrameDist⟩ :=
    single_pass_keep_regularization_and_zones R X v₀ k C hValidC hCurl hRegKeep
      orb_m hOrb_m_cyc hOrb_m_uniq d_sep hStarGP δ_curl ε_target
      hδ_in_eighth hε_pos hδ_small hEmbLowPre

  let curledStrand : Fin k → List R3 := fun j =>
    legCurlGadget (Z_pt ⟨2 * j.val + 1, by omega⟩) (W_pt ⟨2 * j.val + 1, by omega⟩) δ_curl ++
    extRegPts j ++
    legCurlGadget (W_pt ⟨2 * (C.nextIn j).val, by omega⟩) (Z_pt ⟨2 * (C.nextIn j).val, by omega⟩) δ_curl

  obtain ⟨hlen_hi, hclen_hi, hdist_hi⟩ := hFrameDist orb_p_hi highCh
  obtain ⟨hEmbHighReg, hIsoHighReg⟩ := hBall_hi
    (assembleCollarFrame j0 curledStrand highCh bgRegPolys orb_p_hi)
    hlen_hi hclen_hi
    (fun c hc idx hidx => lt_of_lt_of_le (hdist_hi c hc idx hidx) (min_le_left _ _))

  have hEmbMidReg : k = 3 →
      IsEmbeddedPolygonalLink (assembleCollarFrame j0 curledStrand chMid bgRegPolys orb_mid) := by
    intro hk3
    obtain ⟨hlen_m, hclen_m, hdist_m⟩ := hFrameDist orb_mid chMid
    exact (hBall_mid hk3
      (assembleCollarFrame j0 curledStrand chMid bgRegPolys orb_mid)
      hlen_m hclen_m
      (fun c hc idx hidx => lt_of_lt_of_le (hdist_m c hc idx hidx) (min_le_right _ _))).1

  have hStrandLen : ∀ j : Fin k, 3 ≤ (curledStrand j).length := by
    intro j
    have h1 : (legCurlGadget (Z_pt ⟨2 * j.val + 1, by omega⟩) (W_pt ⟨2 * j.val + 1, by omega⟩) δ_curl).length = 7 := rfl
    dsimp only [curledStrand]
    rw [List.length_append, List.length_append, h1]
    omega

  have hEmbAll : ∀ (orbs : List (List (Fin k))) (chFn : Fin k → List R3) (inOf : Fin k → Fin k),
      Function.Bijective inOf →
      (∀ L ∈ orbs, 1 ≤ L.length ∧ L.Nodup ∧
        ∀ idx < L.length, inOf (L.getD ((idx + 1) % L.length) j0) = C.nextIn (L.getD idx j0)) →
      (∀ j : Fin k, ∃! c : Fin orbs.length, j ∈ orbs[c.val]'c.isLt) →
      ((∀ j : Fin k, inOf j = j ∧ chFn j = lowCh j) ∨
       (∀ j : Fin k, inOf j = ψ j ∧ chFn j = highCh j) ∨
       (k = 3 ∧
         inOf ⟨1 % k, Nat.mod_lt _ hk_pos⟩ = j0 ∧
         chFn ⟨1 % k, Nat.mod_lt _ hk_pos⟩ = [VStar] ∧
         inOf j0 = ⟨1 % k, Nat.mod_lt _ hk_pos⟩ ∧
         chFn j0 = ((C.highRuns j0).reverse).map S_pt ∧
         inOf ⟨2 % k, Nat.mod_lt _ hk_pos⟩ = ⟨2 % k, Nat.mod_lt _ hk_pos⟩ ∧
         chFn ⟨2 % k, Nat.mod_lt _ hk_pos⟩ = (C.lowRuns ⟨2 % k, Nat.mod_lt _ hk_pos⟩).map S_pt)) →
      IsEmbeddedPolygonalLink (assembleCollarFrame j0 curledStrand chFn bgRegPolys orbs) := by
    intro orbs chFn inOf hBij hOrbsCyc hOrbsUniq hWiring
    rcases hWiring with hLow | hHigh | ⟨hk3, hin1, hch1, hin0, hch0, hin2, hch2⟩
    · have hin_eq : inOf = id := funext (fun j => (hLow j).1)
      have hch_eq : chFn = lowCh := funext (fun j => (hLow j).2)
      subst hin_eq hch_eq
      exact hOrbEmbTrans curledStrand lowCh bgRegPolys id orb_m orbs
        hStrandLen hBij hOrb_m_cyc hOrb_m_uniq hOrbsCyc hOrbsUniq hRegLow.1
    · have hin_eq : inOf = ψ := funext (fun j => (hHigh j).1)
      have hch_eq : chFn = highCh := funext (fun j => (hHigh j).2)
      subst hin_eq hch_eq
      exact hOrbEmbTrans curledStrand highCh bgRegPolys ψ orb_p_hi orbs
        hStrandLen hBij hOrb_p_hi_cyc hOrb_p_hi_uniq hOrbsCyc hOrbsUniq hEmbHighReg
    · let inOf_mid : Fin k → Fin k := fun u =>
        if u.val = 1 then j0
        else if u.val = 0 then ⟨1 % k, Nat.mod_lt _ hk_pos⟩
        else ⟨2 % k, Nat.mod_lt _ hk_pos⟩
      have hin_eq : inOf = inOf_mid := by
        funext u
        have hu_lt : u.val < 3 := hk3 ▸ u.isLt
        rcases (by omega : u.val = 0 ∨ u.val = 1 ∨ u.val = 2) with hu0 | hu1 | hu2
        · have hu : u = j0 := Fin.ext hu0
          rw [hu, hin0]
          dsimp only [inOf_mid, j0]
          norm_num
        · have hu : u = ⟨1 % k, Nat.mod_lt _ hk_pos⟩ := by
            apply Fin.ext; simp [hk3, hu1]
          rw [hu, hin1]
          dsimp only [inOf_mid]
          simp [hk3]
        · have hu : u = ⟨2 % k, Nat.mod_lt _ hk_pos⟩ := by
            apply Fin.ext; simp [hk3, hu2]
          rw [hu, hin2]
          dsimp only [inOf_mid]
          simp [hk3]
      have hch_eq : chFn = chMid := by
        funext u
        have hu_lt : u.val < 3 := hk3 ▸ u.isLt
        rcases (by omega : u.val = 0 ∨ u.val = 1 ∨ u.val = 2) with hu0 | hu1 | hu2
        · have hu : u = j0 := Fin.ext hu0
          rw [hu, hch0]
          dsimp only [chMid, j0]
          norm_num
        · have hu : u = ⟨1 % k, Nat.mod_lt _ hk_pos⟩ := by
            apply Fin.ext; simp [hk3, hu1]
          rw [hu, hch1]
          dsimp only [chMid]
          simp [hk3]
        · have hu : u = ⟨2 % k, Nat.mod_lt _ hk_pos⟩ := by
            apply Fin.ext; simp [hk3, hu2]
          rw [hu, hch2]
          dsimp only [chMid]
          simp [hk3]
      rw [hch_eq]
      rw [hin_eq] at hBij hOrbsCyc
      obtain ⟨hMidCyc, hMidUniq⟩ := hMidOrb hk3
      exact hOrbEmbTrans curledStrand chMid bgRegPolys inOf_mid orb_mid orbs
        hStrandLen hBij hMidCyc hMidUniq hOrbsCyc hOrbsUniq (hEmbMidReg hk3)

  have hValidCurled : ValidCurledCollarData R X v₀ k C δ_curl extRegPts bgRegPolys :=
    curled_zone_regularity_and_crossing_transfer R X v₀ k C hValidC hCurl
      orb_m hOrb_m_cyc hOrb_m_uniq d_sep δ_curl extRegPts bgRegPolys
      hStarGP hZone hRegLow hEmbAll

  exact ⟨δ_curl, extRegPts, bgRegPolys, hValidCurled,
    Relation.ReflTransGen.trans hIsoLowPre hIsoLowReg,
    Relation.ReflTransGen.trans hIsoHighPre hIsoHighReg⟩

