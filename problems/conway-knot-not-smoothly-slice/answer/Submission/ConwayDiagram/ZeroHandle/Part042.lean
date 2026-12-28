import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part03

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem pbtc_cup_bijection_and_inverses : ∀ (S : PBTCCombSurf2) (f₀ : Fin S.n × Fin S.n × Fin S.n)
      (ts : Fin 4 → List ℝ) (Φ : ℝ × ℝ → (Fin S.n → ℝ)),
      (pbtcTriFinset f₀).card = 3 →
      let tris_rem := (S.tris.erase f₀).map pbtcTriFinset
      S.carrier = surf2Carrier S.n tris_rem ∪ zhSimplexCarrier S.n (pbtcTriFinset f₀) →
      surf2Carrier S.n tris_rem ∩ zhSimplexCarrier S.n (pbtcTriFinset f₀) =
        surf2BdryCarrier S.n tris_rem →
      surf2BdryCarrier S.n tris_rem =
        zhSimplexCarrier S.n {f₀.1, f₀.2.1} ∪
        zhSimplexCarrier S.n {f₀.2.1, f₀.2.2} ∪
        zhSimplexCarrier S.n {f₀.2.2, f₀.1} →
      ContinuousOn Φ (closedSquare2 1) →
      Set.InjOn Φ (closedSquare2 1) →
      Φ '' (closedSquare2 1) = surf2Carrier S.n tris_rem →
      (∀ p ∈ closedSquare2 1, Φ p ∈ surf2BdryCarrier S.n tris_rem ↔ max (|p.1|) (|p.2|) = 1) →
      IsPBTCValidPerimCuts S.n f₀ Φ ts →
      let β := pbtcCupMap Φ f₀ ts
      ∃ β_inv : (Fin S.n → ℝ) → R3,
        ContinuousOn β (closedCube3 1 \ openCube3 1) ∧
        ContinuousOn β_inv S.carrier ∧
        Set.MapsTo β (closedCube3 1 \ openCube3 1) S.carrier ∧
        Set.MapsTo β_inv S.carrier (closedCube3 1 \ openCube3 1) ∧
        (∀ x ∈ closedCube3 1 \ openCube3 1, β_inv (β x) = x) ∧
        (∀ w ∈ S.carrier, β (β_inv w) = w) :=
by
  classical
  intro S f₀ ts Φ hCard3 tris_rem hCarr_S hInter_rem hBdry_rem
    hCont_Φ hInj_Φ hImg_Φ hBdry_Φ hts β
  let N : ℕ := S.n
  let θ : Fin 4 → ℝ → ℝ → ℝ := fun s => pbtc_cbi_warpAux (ts s)
  let b : Fin N → ℝ := pbtcCupBary3 f₀

  
  
  
  have hEvalSeg : ∀ (s : Fin 4) (L : List ℝ),
      (∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i < j → L[i]'hi < L[j]'hj) →
      ∀ (k : ℕ) (hk : k + 1 < L.length) (t z : ℝ),
        t ∈ Set.Icc (L[k]'(Nat.lt_of_succ_lt hk)) (L[k + 1]'hk) →
        z ∈ Set.Icc (-1 : ℝ) 1 →
        let a := L[k]'(Nat.lt_of_succ_lt hk)
        let c := L[k + 1]'hk
        let α := (t - a) / (c - a)
        let τ := (1 + z) / 2
        let α_til := (2 * min α ((α + τ) / 2)) / (1 + τ)
        pbtcCupSegEval Φ f₀ s L t z =
          pbtcCupWallInterp b (Φ (pbtcCupPerimPt s a)) (Φ (pbtcCupPerimPt s c)) α τ ∧
        pbtc_cbi_warpAux L t z = (1 - α_til) * a + α_til * c := by
    intro s L
    induction L with
    | nil => intro _ k hk; simp at hk
    | cons a L₁ ih₁ =>
      cases L₁ with
      | nil => intro _ k hk; simp at hk
      | cons c rest =>
        intro hM k hk t z ht hz
        cases k with
        | zero =>
          have hcond : rest = [] ∨ t ≤ c := Or.inr ht.2
          dsimp only
          simp [pbtcCupSegEval, pbtc_cbi_warpAux, if_pos hcond, b]
        | succ k' =>
          have hk' : k' + 1 < (c :: rest).length := Nat.lt_of_succ_lt_succ hk
          have hM' : ∀ (i j : ℕ) (hi : i < (c :: rest).length) (hj : j < (c :: rest).length),
              i < j → (c :: rest)[i]'hi < (c :: rest)[j]'hj :=
            fun i j hi hj hij =>
              hM (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj)
                (Nat.succ_lt_succ hij)
          have hrest_ne : rest ≠ [] := by
            intro hr
            rw [hr] at hk'
            simp at hk'
          have hc_le_lk : c ≤ (c :: rest)[k']'(Nat.lt_of_succ_lt hk') := by
            cases k' with
            | zero => exact le_rfl
            | succ k'' =>
              exact le_of_lt (hM' 0 (k'' + 1) (Nat.zero_lt_succ _)
                (Nat.lt_of_succ_lt hk') (Nat.zero_lt_succ _))
          have ht1 : (c :: rest)[k']'(Nat.lt_of_succ_lt hk') ≤ t := ht.1
          have hc_le_t : c ≤ t := le_trans hc_le_lk ht1
          by_cases htc : t ≤ c
          · have htc_eq : t = c := le_antisymm htc hc_le_t
            have hk'_zero : k' = 0 := by
              cases k' with
              | zero => rfl
              | succ k'' =>
                have hlt : c < (c :: rest)[k'' + 1]'(Nat.lt_of_succ_lt hk') :=
                  hM' 0 (k'' + 1) (Nat.zero_lt_succ _) (Nat.lt_of_succ_lt hk')
                    (Nat.zero_lt_succ _)
                linarith
            subst hk'_zero
            rw [htc_eq]
            cases rest with
            | nil => exact False.elim (hrest_ne rfl)
            | cons d rest' =>
              have hac : a < c := hM 0 1 (by simp) (by simp) (by omega)
              have hcond : d :: rest' = [] ∨ c ≤ c := Or.inr le_rfl
              have hca_ne : c - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt hac)
              have hdiv1 : (c - a) / (c - a) = 1 := div_self hca_ne
              have hdiv0 : (c - c) / (d - c) = 0 := by simp
              have hτ0 : 0 ≤ (1 + z) / 2 := by linarith [hz.1]
              have hτ1 : (1 + z) / 2 ≤ 1 := by linarith [hz.2]
              have h1τ_ne : 1 + (1 + z) / 2 ≠ 0 := by linarith
              have hminL : min (1 : ℝ) ((1 + (1 + z) / 2) / 2) = (1 + (1 + z) / 2) / 2 :=
                min_eq_right (by linarith)
              have hminR : min (0 : ℝ) ((0 + (1 + z) / 2) / 2) = 0 :=
                min_eq_left (by linarith)
              dsimp only
              simp only [pbtcCupSegEval, pbtc_cbi_warpAux, if_pos hcond, List.getElem_cons_zero,
                List.getElem_cons_succ, hdiv1, hdiv0]
              constructor
              · ext j
                simp only [pbtcCupWallInterp, hminL, hminR, Pi.add_apply, Pi.smul_apply,
                  smul_eq_mul, b]
                ring
              · rw [hminL, hminR]
                have htilL : 2 * ((1 + (1 + z) / 2) / 2) / (1 + (1 + z) / 2) = 1 := by
                  rw [mul_div_cancel₀ _ two_ne_zero, div_self h1τ_ne]
                rw [htilL]
                ring
          · have hcond : ¬ (rest = [] ∨ t ≤ c) := by
              rintro (hr | hle)
              · exact hrest_ne hr
              · exact htc hle
            dsimp only
            simp only [pbtcCupSegEval, pbtc_cbi_warpAux, if_neg hcond, List.getElem_cons_succ]
            exact ih₁ hM' k' hk' t z ht hz

  have hCoverSeg : ∀ (L : List ℝ) (h2 : 2 ≤ L.length),
      (∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i < j → L[i]'hi < L[j]'hj) →
      ∀ t : ℝ, L[0]'(by omega) ≤ t → t ≤ L[L.length - 1]'(by omega) →
        ∃ (k : ℕ) (hk : k + 1 < L.length),
          t ∈ Set.Icc (L[k]'(Nat.lt_of_succ_lt hk)) (L[k + 1]'hk) := by
    intro L
    induction L with
    | nil => intro h2; simp at h2
    | cons a L₁ ih₁ =>
      cases L₁ with
      | nil => intro h2; simp at h2
      | cons c rest =>
        cases rest with
        | nil =>
          intro _ _ t hlo hhi
          exact ⟨0, by simp, ⟨hlo, hhi⟩⟩
        | cons d rest' =>
          intro _ hM t hlo hhi
          by_cases htc : t ≤ c
          · exact ⟨0, by simp, ⟨hlo, htc⟩⟩
          · have hM' : ∀ (i j : ℕ) (hi : i < (c :: d :: rest').length)
                (hj : j < (c :: d :: rest').length),
                i < j → (c :: d :: rest')[i]'hi < (c :: d :: rest')[j]'hj :=
              fun i j hi hj hij =>
                hM (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj)
                  (Nat.succ_lt_succ hij)
            have hhi' : t ≤ (c :: d :: rest')[(c :: d :: rest').length - 1]'(by simp) := by
              simpa using hhi
            obtain ⟨k', hk', hmem'⟩ :=
              ih₁ (by simp) hM' t (le_of_not_ge htc) hhi'
            exact ⟨k' + 1, Nat.succ_lt_succ hk', hmem'⟩

  have hSideProps : ∀ s : Fin 4,
      ContinuousOn (fun p : ℝ × ℝ => pbtcCupSegEval Φ f₀ s (ts s) p.1 p.2)
        (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) ∧
      (∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ z ∈ Set.Icc (-1 : ℝ) 1,
        θ s t z ∈ Set.Icc (-1 : ℝ) 1 ∧
        pbtcCupSegEval Φ f₀ s (ts s) t z =
          ((1 - z) / 4) • b + ((3 + z) / 4) • Φ (pbtcCupPerimPt s (θ s t z))) ∧
      (∀ t ∈ Set.Icc (-1 : ℝ) 1, θ s t 1 = t ∧ θ s t (-1) = t) ∧
      (∀ z ∈ Set.Icc (-1 : ℝ) 1, θ s (-1) z = -1 ∧ θ s 1 z = 1) ∧
      (∀ z ∈ Set.Icc (-1 : ℝ) 1, StrictMonoOn (fun t => θ s t z) (Set.Icc (-1 : ℝ) 1)) ∧
      (∀ z ∈ Set.Icc (-1 : ℝ) 1, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
        ∃ t ∈ Set.Icc (-1 : ℝ) 1, θ s t z = u) := by
    intro s
    obtain ⟨hlen, h0, hlast, hstep, hseg⟩ := hts s
    have hM : ∀ (i j : ℕ) (hi : i < (ts s).length) (hj : j < (ts s).length),
        i < j → (ts s)[i]'hi < (ts s)[j]'hj := by
      intro i j hi hj hij
      induction j with
      | zero => omega
      | succ j' ihj =>
        rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt | rfl
        · exact lt_trans (ihj (Nat.lt_of_succ_lt hj) hlt) (hstep j' hj)
        · exact hstep i hj
    have hlo0 : (ts s)[0]'(by omega) = -1 := h0 (by omega)
    have hhiL : (ts s)[(ts s).length - 1]'(by omega) = 1 := hlast (by omega)
    have hSubBounds : ∀ (k : ℕ) (hk : k + 1 < (ts s).length),
        -1 ≤ (ts s)[k]'(Nat.lt_of_succ_lt hk) ∧ (ts s)[k + 1]'hk ≤ 1 := by
      intro k hk
      constructor
      · rw [← hlo0]
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · exact le_rfl
        · exact le_of_lt (hM 0 k (by omega) (Nat.lt_of_succ_lt hk) hkpos)
      · rw [← hhiL]
        rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hk) with hlt | heq
        · exact le_of_lt (hM (k + 1) ((ts s).length - 1) hk (by omega) hlt)
        · simp only [heq]; exact le_rfl
    have hPerimAff : ∀ (α a c : ℝ),
        pbtcCupPerimPt s ((1 - α) * a + α * c) =
          (1 - α) • pbtcCupPerimPt s a + α • pbtcCupPerimPt s c := by
      intro α a c
      fin_cases s <;> ext <;> simp [pbtcCupPerimPt] <;> ring

    let M_seg : ℕ := (ts s).length - 1
    have hM_pos : 0 < M_seg := by omega
    let rect : Fin M_seg → Set (ℝ × ℝ) := fun i =>
      Set.Icc ((ts s)[i.val]'(by omega)) ((ts s)[i.val + 1]'(by omega)) ×ˢ Set.Icc (-1 : ℝ) 1
    have hUnion : (⋃ i : Fin M_seg, rect i) = Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
      ext ⟨t, z⟩
      simp only [Set.mem_iUnion, Set.mem_prod, rect]
      constructor
      · rintro ⟨i, ht, hz⟩
        have hb := hSubBounds i.val (by omega)
        exact ⟨⟨le_trans hb.1 ht.1, le_trans ht.2 hb.2⟩, hz⟩
      · rintro ⟨⟨ht1, ht2⟩, hz⟩
        obtain ⟨k, hk, hmem⟩ := hCoverSeg (ts s) hlen hM t (by linarith) (by linarith)
        exact ⟨⟨k, by omega⟩, hmem, hz⟩
    have hContSeg : ContinuousOn (fun p : ℝ × ℝ => pbtcCupSegEval Φ f₀ s (ts s) p.1 p.2)
        (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) := by
      rw [← hUnion]
      refine (locallyFinite_of_finite rect).continuousOn_iUnion
        (fun i => isClosed_Icc.prod isClosed_Icc) (fun i => ?_)
      let a := (ts s)[i.val]'(by omega)
      let c := (ts s)[i.val + 1]'(by omega)
      let w₀ := Φ (pbtcCupPerimPt s a)
      let w₁ := Φ (pbtcCupPerimPt s c)
      let f_i : ℝ × ℝ → (Fin N → ℝ) := fun p =>
        pbtcCupWallInterp b w₀ w₁ ((p.1 - a) / (c - a)) ((1 + p.2) / 2)
      have hCont_fi : Continuous f_i := by
        unfold f_i pbtcCupWallInterp
        have hα : Continuous (fun p : ℝ × ℝ => (p.1 - a) / (c - a)) :=
          (continuous_fst.sub continuous_const).div_const (c - a)
        have hτ : Continuous (fun p : ℝ × ℝ => (1 + p.2) / 2) :=
          (continuous_const.add continuous_snd).div_const 2
        have hm : Continuous (fun p : ℝ × ℝ => min ((p.1 - a) / (c - a))
            (((p.1 - a) / (c - a) + (1 + p.2) / 2) / 2)) :=
          hα.min ((hα.add hτ).div_const 2)
        exact (((((continuous_const.sub hτ).div_const 2).smul continuous_const).add
          ((((continuous_const.add hτ).div_const 2).sub hm).smul continuous_const)).add
          (hm.smul continuous_const))
      refine hCont_fi.continuousOn.congr (fun p hp => ?_)
      exact (hEvalSeg s (ts s) hM i.val (by omega) p.1 p.2 hp.1 hp.2).1

    have hMaster : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ z ∈ Set.Icc (-1 : ℝ) 1,
        θ s t z ∈ Set.Icc (-1 : ℝ) 1 ∧
        pbtcCupSegEval Φ f₀ s (ts s) t z =
          ((1 - z) / 4) • b + ((3 + z) / 4) • Φ (pbtcCupPerimPt s (θ s t z)) := by
      intro t ht z hz
      obtain ⟨k, hk, ht_sub⟩ := hCoverSeg (ts s) hlen hM t
        (by linarith [ht.1]) (by linarith [ht.2])
      obtain ⟨hEv1, hEv2⟩ := hEvalSeg s (ts s) hM k hk t z ht_sub hz
      let a := (ts s)[k]'(Nat.lt_of_succ_lt hk)
      let c := (ts s)[k + 1]'hk
      have hac : a < c := hstep k hk
      have hca_pos : 0 < c - a := sub_pos.mpr hac
      let α := (t - a) / (c - a)
      let τ := (1 + z) / 2
      let m := min α ((α + τ) / 2)
      let α_til := (2 * m) / (1 + τ)
      have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr ht_sub.1) (le_of_lt hca_pos)
      have hα1 : α ≤ 1 := (div_le_one hca_pos).mpr (sub_le_sub_right ht_sub.2 a)
      have hτ0 : 0 ≤ τ := by dsimp [τ]; linarith [hz.1]
      have hτ1 : τ ≤ 1 := by dsimp [τ]; linarith [hz.2]
      have h1τ_pos : 0 < 1 + τ := by linarith
      have hm0 : 0 ≤ m := le_min hα0 (by linarith)
      have hm_hi : 2 * m ≤ 1 + τ := by
        have hle : m ≤ (α + τ) / 2 := min_le_right _ _
        linarith
      have hαt0 : 0 ≤ α_til := div_nonneg (by linarith) (le_of_lt h1τ_pos)
      have hαt1 : α_til ≤ 1 := (div_le_one h1τ_pos).mpr hm_hi
      have hθ_eq : θ s t z = (1 - α_til) * a + α_til * c := hEv2
      have hbnd := hSubBounds k hk
      have hθ_lo : a ≤ θ s t z := by rw [hθ_eq]; nlinarith
      have hθ_hi : θ s t z ≤ c := by rw [hθ_eq]; nlinarith
      refine ⟨⟨le_trans hbnd.1 hθ_lo, le_trans hθ_hi hbnd.2⟩, ?_⟩
      have hΦ_aff : Φ (pbtcCupPerimPt s (θ s t z)) =
          (1 - α_til) • Φ (pbtcCupPerimPt s a) + α_til • Φ (pbtcCupPerimPt s c) := by
        rw [hθ_eq, hPerimAff]
        exact (hseg k hk).1 α_til ⟨hαt0, hαt1⟩
      rw [hEv1, hΦ_aff]
      have hm_rel : ((3 + z) / 4) * α_til = m := by
        dsimp only [α_til]
        have hEq : (3 + z) / 4 = (1 + τ) / 2 := by dsimp [τ]; ring
        rw [hEq]
        field_simp [ne_of_gt h1τ_pos]
      ext j
      simp only [pbtcCupWallInterp, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hτ_rel1 : (1 - τ) / 2 = (1 - z) / 4 := by dsimp [τ]; ring
      have hτ_rel2 : (1 + τ) / 2 = (3 + z) / 4 := by dsimp [τ]; ring
      change ((1 - τ) / 2) * b j + ((1 + τ) / 2 - m) * Φ (pbtcCupPerimPt s a) j +
          m * Φ (pbtcCupPerimPt s c) j =
        ((1 - z) / 4) * b j + ((3 + z) / 4) *
          ((1 - α_til) * Φ (pbtcCupPerimPt s a) j + α_til * Φ (pbtcCupPerimPt s c) j)
      rw [hτ_rel1, hτ_rel2, ← hm_rel]
      ring

    have hZpm : ∀ t ∈ Set.Icc (-1 : ℝ) 1, θ s t 1 = t ∧ θ s t (-1) = t := by
      intro t ht
      obtain ⟨k, hk, ht_sub⟩ := hCoverSeg (ts s) hlen hM t
        (by linarith [ht.1]) (by linarith [ht.2])
      let a := (ts s)[k]'(Nat.lt_of_succ_lt hk)
      let c := (ts s)[k + 1]'hk
      have hac : a < c := hstep k hk
      have hca_ne : c - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt hac)
      have hca_pos : 0 < c - a := sub_pos.mpr hac
      let α := (t - a) / (c - a)
      have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr ht_sub.1) (le_of_lt hca_pos)
      have hα1 : α ≤ 1 := (div_le_one hca_pos).mpr (sub_le_sub_right ht_sub.2 a)
      constructor
      · have hEv : θ s t 1 =
            (1 - (2 * min α ((α + (1 + (1 : ℝ)) / 2) / 2)) / (1 + (1 + (1 : ℝ)) / 2)) * a +
              ((2 * min α ((α + (1 + (1 : ℝ)) / 2) / 2)) / (1 + (1 + (1 : ℝ)) / 2)) * c :=
          (hEvalSeg s (ts s) hM k hk t 1 ht_sub ⟨by norm_num, le_rfl⟩).2
        rw [hEv]
        have hτ : (1 + (1 : ℝ)) / 2 = 1 := by norm_num
        rw [hτ]
        have hmin : min α ((α + 1) / 2) = α := min_eq_left (by linarith)
        rw [hmin]
        dsimp only [α]
        field_simp [hca_ne]
        ring
      · have hEv : θ s t (-1) =
            (1 - (2 * min α ((α + (1 + (-1 : ℝ)) / 2) / 2)) / (1 + (1 + (-1 : ℝ)) / 2)) * a +
              ((2 * min α ((α + (1 + (-1 : ℝ)) / 2) / 2)) / (1 + (1 + (-1 : ℝ)) / 2)) * c :=
          (hEvalSeg s (ts s) hM k hk t (-1) ht_sub ⟨le_rfl, by norm_num⟩).2
        rw [hEv]
        have hτ : (1 + (-1 : ℝ)) / 2 = 0 := by norm_num
        rw [hτ]
        have hmin : min α ((α + 0) / 2) = (α + 0) / 2 := min_eq_right (by linarith)
        rw [hmin]
        dsimp only [α]
        field_simp [hca_ne]
        ring

    have hSubMono : ∀ z ∈ Set.Icc (-1 : ℝ) 1, ∀ (k : ℕ) (hk : k + 1 < (ts s).length),
        let a := (ts s)[k]'(Nat.lt_of_succ_lt hk)
        let c := (ts s)[k + 1]'hk
        θ s a z = a ∧ θ s c z = c ∧
        (∀ t₁ ∈ Set.Icc a c, ∀ t₂ ∈ Set.Icc a c, t₁ < t₂ → θ s t₁ z < θ s t₂ z) := by
      intro z hz k hk
      let a := (ts s)[k]'(Nat.lt_of_succ_lt hk)
      let c := (ts s)[k + 1]'hk
      have hac : a < c := hstep k hk
      have hca_pos : 0 < c - a := sub_pos.mpr hac
      have hca_ne : c - a ≠ 0 := ne_of_gt hca_pos
      let τ := (1 + z) / 2
      have hτ0 : 0 ≤ τ := by dsimp [τ]; linarith [hz.1]
      have hτ1 : τ ≤ 1 := by dsimp [τ]; linarith [hz.2]
      have h1τ_pos : 0 < 1 + τ := by linarith
      have h1τ_ne : 1 + τ ≠ 0 := ne_of_gt h1τ_pos
      refine ⟨?_, ?_, ?_⟩
      · have hEv : θ s a z =
            (1 - (2 * min ((a - a) / (c - a)) (((a - a) / (c - a) + τ) / 2)) / (1 + τ)) * a +
              ((2 * min ((a - a) / (c - a)) (((a - a) / (c - a) + τ) / 2)) / (1 + τ)) * c :=
          (hEvalSeg s (ts s) hM k hk a z ⟨le_rfl, le_of_lt hac⟩ hz).2
        rw [hEv]
        have h0' : (a - a) / (c - a) = 0 := by simp
        rw [h0']
        have hmin : min (0 : ℝ) ((0 + τ) / 2) = 0 := min_eq_left (by linarith)
        rw [hmin]
        simp; rfl
      · have hEv : θ s c z =
            (1 - (2 * min ((c - a) / (c - a)) (((c - a) / (c - a) + τ) / 2)) / (1 + τ)) * a +
              ((2 * min ((c - a) / (c - a)) (((c - a) / (c - a) + τ) / 2)) / (1 + τ)) * c :=
          (hEvalSeg s (ts s) hM k hk c z ⟨le_of_lt hac, le_rfl⟩ hz).2
        rw [hEv]
        have h1' : (c - a) / (c - a) = 1 := div_self hca_ne
        rw [h1']
        have hmin : min (1 : ℝ) ((1 + τ) / 2) = (1 + τ) / 2 := min_eq_right (by linarith)
        rw [hmin]
        field_simp [h1τ_ne]
        ring
      · intro t₁ ht₁ t₂ ht₂ hlt
        let α₁ := (t₁ - a) / (c - a)
        let α₂ := (t₂ - a) / (c - a)
        have hEv1 : θ s t₁ z =
            (1 - (2 * min α₁ ((α₁ + τ) / 2)) / (1 + τ)) * a +
              ((2 * min α₁ ((α₁ + τ) / 2)) / (1 + τ)) * c :=
          (hEvalSeg s (ts s) hM k hk t₁ z ht₁ hz).2
        have hEv2 : θ s t₂ z =
            (1 - (2 * min α₂ ((α₂ + τ) / 2)) / (1 + τ)) * a +
              ((2 * min α₂ ((α₂ + τ) / 2)) / (1 + τ)) * c :=
          (hEvalSeg s (ts s) hM k hk t₂ z ht₂ hz).2
        rw [hEv1, hEv2]
        have hα_lt : α₁ < α₂ := div_lt_div_of_pos_right (sub_lt_sub_right hlt a) hca_pos
        have hm_lt : min α₁ ((α₁ + τ) / 2) < min α₂ ((α₂ + τ) / 2) := by
          refine lt_min ?_ ?_
          · exact lt_of_le_of_lt (min_le_left _ _) hα_lt
          · exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
        have htil_lt : (2 * min α₁ ((α₁ + τ) / 2)) / (1 + τ) <
            (2 * min α₂ ((α₂ + τ) / 2)) / (1 + τ) :=
          div_lt_div_of_pos_right (by linarith) h1τ_pos
        nlinarith

    have hTpm : ∀ z ∈ Set.Icc (-1 : ℝ) 1, θ s (-1) z = -1 ∧ θ s 1 z = 1 := by
      intro z hz
      constructor
      · have h0_eq := (hSubMono z hz 0 (by omega)).1
        simpa [hlo0] using h0_eq
      · have hL_eq := (hSubMono z hz ((ts s).length - 2) (by omega)).2.1
        have hidx : (ts s).length - 2 + 1 = (ts s).length - 1 := by omega
        simpa [hidx, hhiL] using hL_eq

    have hStrictMono : ∀ z ∈ Set.Icc (-1 : ℝ) 1,
        StrictMonoOn (fun t => θ s t z) (Set.Icc (-1 : ℝ) 1) := by
      intro z hz t₁ ht₁ t₂ ht₂ hlt
      obtain ⟨k₁, hk₁, hsub₁⟩ := hCoverSeg (ts s) hlen hM t₁
        (by linarith [ht₁.1]) (by linarith [ht₁.2])
      obtain ⟨k₂, hk₂, hsub₂⟩ := hCoverSeg (ts s) hlen hM t₂
        (by linarith [ht₂.1]) (by linarith [ht₂.2])
      have hk_le : k₁ ≤ k₂ := by
        by_contra hgt
        push_neg at hgt
        have hle_mid : (ts s)[k₂ + 1]'hk₂ ≤ (ts s)[k₁]'(Nat.lt_of_succ_lt hk₁) := by
          rcases lt_or_eq_of_le (Nat.succ_le_of_lt hgt) with hlt_k | heq_k
          · exact le_of_lt (hM (k₂ + 1) k₁ hk₂ (Nat.lt_of_succ_lt hk₁) hlt_k)
          · exact le_of_eq (by congr 1)
        linarith [hsub₁.1, hsub₂.2]
      rcases eq_or_lt_of_le hk_le with rfl | hk_lt
      · exact (hSubMono z hz k₁ hk₁).2.2 t₁ hsub₁ t₂ hsub₂ hlt
      · have hsm₁ := hSubMono z hz k₁ hk₁
        have hsm₂ := hSubMono z hz k₂ hk₂
        have hc₁_mem : (ts s)[k₁ + 1]'hk₁ ∈
            Set.Icc ((ts s)[k₁]'(Nat.lt_of_succ_lt hk₁)) ((ts s)[k₁ + 1]'hk₁) :=
          ⟨le_of_lt (hstep k₁ hk₁), le_rfl⟩
        have ha₂_mem : (ts s)[k₂]'(Nat.lt_of_succ_lt hk₂) ∈
            Set.Icc ((ts s)[k₂]'(Nat.lt_of_succ_lt hk₂)) ((ts s)[k₂ + 1]'hk₂) :=
          ⟨le_rfl, le_of_lt (hstep k₂ hk₂)⟩
        have hθ₁_le : θ s t₁ z ≤ (ts s)[k₁ + 1]'hk₁ := by
          rcases lt_or_eq_of_le hsub₁.2 with hlt1 | heq1
          · rw [← hsm₁.2.1]
            exact le_of_lt (hsm₁.2.2 t₁ hsub₁ ((ts s)[k₁ + 1]'hk₁) hc₁_mem hlt1)
          · rw [heq1, hsm₁.2.1]
        have hθ₂_ge : (ts s)[k₂]'(Nat.lt_of_succ_lt hk₂) ≤ θ s t₂ z := by
          rcases lt_or_eq_of_le hsub₂.1 with hlt2 | heq2
          · rw [← hsm₂.1]
            exact le_of_lt (hsm₂.2.2 ((ts s)[k₂]'(Nat.lt_of_succ_lt hk₂)) ha₂_mem t₂ hsub₂ hlt2)
          · rw [← heq2, hsm₂.1]
        rcases lt_or_eq_of_le (Nat.succ_le_of_lt hk_lt) with hlt_idx | heq_idx
        · have hmid : (ts s)[k₁ + 1]'hk₁ < (ts s)[k₂]'(Nat.lt_of_succ_lt hk₂) :=
            hM (k₁ + 1) k₂ hk₁ (Nat.lt_of_succ_lt hk₂) hlt_idx
          change θ s t₁ z < θ s t₂ z
          linarith
        · have hmid_eq : (ts s)[k₁ + 1]'hk₁ = (ts s)[k₂]'(Nat.lt_of_succ_lt hk₂) := by
            congr 1
          rcases lt_or_eq_of_le hsub₁.2 with hlt1 | heq1
          · have hstrict1 : θ s t₁ z < (ts s)[k₁ + 1]'hk₁ := by
              rw [← hsm₁.2.1]
              exact hsm₁.2.2 t₁ hsub₁ ((ts s)[k₁ + 1]'hk₁) hc₁_mem hlt1
            change θ s t₁ z < θ s t₂ z
            linarith
          · have hlt2 : (ts s)[k₂]'(Nat.lt_of_succ_lt hk₂) < t₂ := by linarith
            have hstrict2 : (ts s)[k₂]'(Nat.lt_of_succ_lt hk₂) < θ s t₂ z := by
              rw [← hsm₂.1]
              exact hsm₂.2.2 ((ts s)[k₂]'(Nat.lt_of_succ_lt hk₂)) ha₂_mem t₂ hsub₂ hlt2
            change θ s t₁ z < θ s t₂ z
            linarith

    have hSurj : ∀ z ∈ Set.Icc (-1 : ℝ) 1, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
        ∃ t ∈ Set.Icc (-1 : ℝ) 1, θ s t z = u := by
      intro z hz u hu
      obtain ⟨k, hk, hu_sub⟩ := hCoverSeg (ts s) hlen hM u
        (by linarith [hu.1]) (by linarith [hu.2])
      let a := (ts s)[k]'(Nat.lt_of_succ_lt hk)
      let c := (ts s)[k + 1]'hk
      have hac : a < c := hstep k hk
      have hca_pos : 0 < c - a := sub_pos.mpr hac
      have hca_ne : c - a ≠ 0 := ne_of_gt hca_pos
      let τ := (1 + z) / 2
      have hτ0 : 0 ≤ τ := by dsimp [τ]; linarith [hz.1]
      have hτ1 : τ ≤ 1 := by dsimp [τ]; linarith [hz.2]
      have h1τ_pos : 0 < 1 + τ := by linarith
      have h1τ_ne : 1 + τ ≠ 0 := ne_of_gt h1τ_pos
      let β_w := (u - a) / (c - a)
      have hβ0 : 0 ≤ β_w := div_nonneg (sub_nonneg.mpr hu_sub.1) (le_of_lt hca_pos)
      have hβ1 : β_w ≤ 1 := (div_le_one hca_pos).mpr (sub_le_sub_right hu_sub.2 a)
      let α := max (((1 + τ) / 2) * β_w) ((1 + τ) * β_w - τ)
      have hα0 : 0 ≤ α := le_trans (mul_nonneg (by linarith) hβ0) (le_max_left _ _)
      have hα1 : α ≤ 1 := max_le (by nlinarith) (by nlinarith)
      let t := (1 - α) * a + α * c
      have ht_lo : a ≤ t := by dsimp [t]; nlinarith
      have ht_hi : t ≤ c := by dsimp [t]; nlinarith
      have hbnd := hSubBounds k hk
      refine ⟨t, ⟨le_trans hbnd.1 ht_lo, le_trans ht_hi hbnd.2⟩, ?_⟩
      have hEv : θ s t z =
          (1 - (2 * min ((t - a) / (c - a)) (((t - a) / (c - a) + τ) / 2)) / (1 + τ)) * a +
            ((2 * min ((t - a) / (c - a)) (((t - a) / (c - a) + τ) / 2)) / (1 + τ)) * c :=
        (hEvalSeg s (ts s) hM k hk t z ⟨ht_lo, ht_hi⟩ hz).2
      rw [hEv]
      have hta : (t - a) / (c - a) = α := by
        dsimp [t]
        field_simp [hca_ne]
        ring
      rw [hta]
      have htil_eq : (2 * min α ((α + τ) / 2)) / (1 + τ) = β_w := by
        rcases le_total (((1 + τ) / 2) * β_w) τ with hcase | hcase
        · have hα_eq : α = ((1 + τ) / 2) * β_w := max_eq_left (by linarith)
          rw [hα_eq]
          have hmin : min (((1 + τ) / 2) * β_w) ((((1 + τ) / 2) * β_w + τ) / 2) =
              ((1 + τ) / 2) * β_w := min_eq_left (by linarith)
          rw [hmin]
          field_simp [h1τ_ne]
        · have hα_eq : α = (1 + τ) * β_w - τ := max_eq_right (by linarith)
          rw [hα_eq]
          have hmin : min ((1 + τ) * β_w - τ) (((1 + τ) * β_w - τ + τ) / 2) =
              (((1 + τ) * β_w - τ + τ) / 2) := min_eq_right (by linarith)
          rw [hmin]
          field_simp [h1τ_ne]
          ring
      rw [htil_eq]
      dsimp [β_w]
      field_simp [hca_ne]
      ring

    exact ⟨hContSeg, hMaster, hZpm, hTpm, hStrictMono, hSurj⟩

  
  
  
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hOpenCube1 : IsOpen (openCube3 1) := by
    have hEq : openCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| < 1} := by
      ext x; simp [openCube3]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (hCont_coord i).abs continuous_const
  have hClosedCube1 : IsClosed (closedCube3 1) := by
    have hEq : closedCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 1} := by
      ext x; simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
  have hCompactCube1 : IsCompact (closedCube3 1) := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) hClosedCube1 ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ 1 := by
      intro i
      have hi : |x i| ≤ 1 := hx i
      have h0 : 0 ≤ |x i| := abs_nonneg _
      nlinarith
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
    have hnorm_nonneg : 0 ≤ ‖x‖ := norm_nonneg x
    nlinarith
  have hCompactBdry : IsCompact (closedCube3 1 \ openCube3 1) :=
    hCompactCube1.diff hOpenCube1

  have hCubeIcc : ∀ {x : R3}, x ∈ closedCube3 1 → ∀ i : Fin 3,
      x i ∈ Set.Icc (-1 : ℝ) 1 ∧ -x i ∈ Set.Icc (-1 : ℝ) 1 := by
    intro x hx i
    rcases abs_le.mp (hx i) with ⟨hlo, hhi⟩
    exact ⟨⟨hlo, hhi⟩, ⟨by linarith, by linarith⟩⟩

  have hFaceTop : ∀ x ∈ closedCube3 1, x 2 = 1 → β x = Φ (x 0, x 1) := by
    intro x _ hx2
    dsimp [β, pbtcCupMap]
    rw [if_pos hx2]

  have hFaceBot : ∀ x ∈ closedCube3 1, x 2 = -1 → β x =
      (let ρ : ℝ := max (|x 0|) (|x 1|)
       if ρ = 0 then b
       else (1 - ρ / 2) • b + (ρ / 2) • Φ (ρ⁻¹ * x 0, ρ⁻¹ * x 1)) := by
    intro x _ hx2
    have hne : x 2 ≠ 1 := by linarith
    dsimp [β, pbtcCupMap, b]
    rw [if_neg hne, if_pos hx2]

  have hFaceE_seg : ∀ x ∈ closedCube3 1, x 0 = 1 →
      β x = pbtcCupSegEval Φ f₀ 0 (ts 0) (x 1) (x 2) := by
    intro x hx hx0
    have hx1 := (hCubeIcc hx 1).1
    have hx2 := (hCubeIcc hx 2).1
    by_cases hz1 : x 2 = 1
    · rw [hFaceTop x hx hz1, hz1, ((hSideProps 0).2.1 (x 1) hx1 1 ⟨by norm_num, le_rfl⟩).2,
        ((hSideProps 0).2.2.1 (x 1) hx1).1, hx0]
      ext j; simp [pbtcCupPerimPt]; ring
    · by_cases hzm1 : x 2 = -1
      · rw [hFaceBot x hx hzm1, hzm1,
          ((hSideProps 0).2.1 (x 1) hx1 (-1) ⟨le_rfl, by norm_num⟩).2,
          ((hSideProps 0).2.2.1 (x 1) hx1).2, hx0]
        have hρ : max (|(1 : ℝ)|) (|x 1|) = 1 := by
          rw [abs_one]
          exact max_eq_left (hx 1)
        dsimp only
        rw [hρ, if_neg one_ne_zero]
        ext j; simp [pbtcCupPerimPt]; ring
      · dsimp [β, pbtcCupMap]
        rw [if_neg hz1, if_neg hzm1, if_pos hx0]

  have hFaceN_seg : ∀ x ∈ closedCube3 1, x 1 = 1 →
      β x = pbtcCupSegEval Φ f₀ 1 (ts 1) (-x 0) (x 2) := by
    intro x hx hx1
    have hnx0 := (hCubeIcc hx 0).2
    have hx2 := (hCubeIcc hx 2).1
    by_cases hz1 : x 2 = 1
    · rw [hFaceTop x hx hz1, hz1, ((hSideProps 1).2.1 (-x 0) hnx0 1 ⟨by norm_num, le_rfl⟩).2,
        ((hSideProps 1).2.2.1 (-x 0) hnx0).1, hx1]
      ext j; simp [pbtcCupPerimPt]; ring
    · by_cases hzm1 : x 2 = -1
      · rw [hFaceBot x hx hzm1, hzm1,
          ((hSideProps 1).2.1 (-x 0) hnx0 (-1) ⟨le_rfl, by norm_num⟩).2,
          ((hSideProps 1).2.2.1 (-x 0) hnx0).2, hx1]
        have hρ : max (|x 0|) (|(1 : ℝ)|) = 1 := by
          rw [abs_one]
          exact max_eq_right (hx 0)
        dsimp only
        rw [hρ, if_neg one_ne_zero]
        ext j; simp [pbtcCupPerimPt]; ring
      · by_cases hx0 : x 0 = 1
        · rw [hFaceE_seg x hx hx0, hx0, hx1,
            ((hSideProps 0).2.1 1 ⟨by norm_num, le_rfl⟩ (x 2) hx2).2,
            ((hSideProps 0).2.2.2.1 (x 2) hx2).2]
          have h1m : -(1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
          rw [((hSideProps 1).2.1 (-1) h1m (x 2) hx2).2,
            ((hSideProps 1).2.2.2.1 (x 2) hx2).1]
          simp [pbtcCupPerimPt]
        · dsimp [β, pbtcCupMap]
          rw [if_neg hz1, if_neg hzm1, if_neg hx0, if_pos hx1]

  have hFaceW_seg : ∀ x ∈ closedCube3 1, x 0 = -1 →
      β x = pbtcCupSegEval Φ f₀ 2 (ts 2) (-x 1) (x 2) := by
    intro x hx hx0
    have hnx1 := (hCubeIcc hx 1).2
    have hx2 := (hCubeIcc hx 2).1
    have hx0_ne1 : x 0 ≠ 1 := by linarith
    by_cases hz1 : x 2 = 1
    · rw [hFaceTop x hx hz1, hz1, ((hSideProps 2).2.1 (-x 1) hnx1 1 ⟨by norm_num, le_rfl⟩).2,
        ((hSideProps 2).2.2.1 (-x 1) hnx1).1, hx0]
      ext j; simp [pbtcCupPerimPt]; ring
    · by_cases hzm1 : x 2 = -1
      · rw [hFaceBot x hx hzm1, hzm1,
          ((hSideProps 2).2.1 (-x 1) hnx1 (-1) ⟨le_rfl, by norm_num⟩).2,
          ((hSideProps 2).2.2.1 (-x 1) hnx1).2, hx0]
        have hρ : max (|(-1 : ℝ)|) (|x 1|) = 1 := by
          rw [abs_neg, abs_one]
          exact max_eq_left (hx 1)
        dsimp only
        rw [hρ, if_neg one_ne_zero]
        ext j; simp [pbtcCupPerimPt]; ring
      · by_cases hx1 : x 1 = 1
        · rw [hFaceN_seg x hx hx1, hx0, hx1]
          have h1p : -(-1 : ℝ) = 1 := by ring
          rw [h1p, ((hSideProps 1).2.1 1 ⟨by norm_num, le_rfl⟩ (x 2) hx2).2,
            ((hSideProps 1).2.2.2.1 (x 2) hx2).2,
            ((hSideProps 2).2.1 (-1) ⟨le_rfl, by norm_num⟩ (x 2) hx2).2,
            ((hSideProps 2).2.2.2.1 (x 2) hx2).1]
          simp [pbtcCupPerimPt]
        · dsimp [β, pbtcCupMap]
          rw [if_neg hz1, if_neg hzm1, if_neg hx0_ne1, if_neg hx1, if_pos hx0]

  have hFaceS_seg : ∀ x ∈ closedCube3 1, x 1 = -1 →
      β x = pbtcCupSegEval Φ f₀ 3 (ts 3) (x 0) (x 2) := by
    intro x hx hx1
    have hx0 := (hCubeIcc hx 0).1
    have hx2 := (hCubeIcc hx 2).1
    have hx1_ne1 : x 1 ≠ 1 := by linarith
    by_cases hz1 : x 2 = 1
    · rw [hFaceTop x hx hz1, hz1, ((hSideProps 3).2.1 (x 0) hx0 1 ⟨by norm_num, le_rfl⟩).2,
        ((hSideProps 3).2.2.1 (x 0) hx0).1, hx1]
      ext j; simp [pbtcCupPerimPt]; ring
    · by_cases hzm1 : x 2 = -1
      · rw [hFaceBot x hx hzm1, hzm1,
          ((hSideProps 3).2.1 (x 0) hx0 (-1) ⟨le_rfl, by norm_num⟩).2,
          ((hSideProps 3).2.2.1 (x 0) hx0).2, hx1]
        have hρ : max (|x 0|) (|(-1 : ℝ)|) = 1 := by
          rw [abs_neg, abs_one]
          exact max_eq_right (hx 0)
        dsimp only
        rw [hρ, if_neg one_ne_zero]
        ext j; simp [pbtcCupPerimPt]; ring
      · by_cases hx0_1 : x 0 = 1
        · rw [hFaceE_seg x hx hx0_1, hx0_1, hx1,
            ((hSideProps 0).2.1 (-1) ⟨le_rfl, by norm_num⟩ (x 2) hx2).2,
            ((hSideProps 0).2.2.2.1 (x 2) hx2).1,
            ((hSideProps 3).2.1 1 ⟨by norm_num, le_rfl⟩ (x 2) hx2).2,
            ((hSideProps 3).2.2.2.1 (x 2) hx2).2]
          simp [pbtcCupPerimPt]
        · by_cases hx0_m1 : x 0 = -1
          · rw [hFaceW_seg x hx hx0_m1, hx0_m1, hx1]
            have h1p : -(-1 : ℝ) = 1 := by ring
            rw [h1p, ((hSideProps 2).2.1 1 ⟨by norm_num, le_rfl⟩ (x 2) hx2).2,
              ((hSideProps 2).2.2.2.1 (x 2) hx2).2,
              ((hSideProps 3).2.1 (-1) ⟨le_rfl, by norm_num⟩ (x 2) hx2).2,
              ((hSideProps 3).2.2.2.1 (x 2) hx2).1]
            simp [pbtcCupPerimPt]
          · dsimp [β, pbtcCupMap]
            rw [if_neg hz1, if_neg hzm1, if_neg hx0_1, if_neg hx1_ne1, if_neg hx0_m1]

  have hSqEq : closedSquare2 1 = Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
    ext p
    simp only [closedSquare2, Set.mem_setOf_eq, Set.mem_prod, Set.mem_Icc, abs_le]
  have hCompactSq : IsCompact (closedSquare2 1) := by
    rw [hSqEq]
    exact isCompact_Icc.prod isCompact_Icc
  obtain ⟨C_bnd, hC_bnd⟩ :=
    hCompactSq.exists_bound_of_continuousOn
      (hCont_Φ.sub (continuousOn_const : ContinuousOn (fun _ => b) (closedSquare2 1)))
  let M_b : ℝ := max C_bnd 1
  have hMb_pos : 0 < M_b := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hCb_le : C_bnd ≤ M_b := le_max_left _ _
  let g_bot : ℝ × ℝ → (Fin N → ℝ) := fun p =>
    let ρ : ℝ := max (|p.1|) (|p.2|)
    if ρ = 0 then b
    else (1 - ρ / 2) • b + (ρ / 2) • Φ (ρ⁻¹ * p.1, ρ⁻¹ * p.2)
  have hProjInSq : ∀ p : ℝ × ℝ, 0 < max (|p.1|) (|p.2|) →
      ((max (|p.1|) (|p.2|))⁻¹ * p.1, (max (|p.1|) (|p.2|))⁻¹ * p.2) ∈ closedSquare2 1 := by
    intro p hρ_pos
    let ρ := max (|p.1|) (|p.2|)
    have hρ_ne : ρ ≠ 0 := ne_of_gt hρ_pos
    constructor
    · change |ρ⁻¹ * p.1| ≤ 1
      rw [abs_mul, abs_of_pos (inv_pos.mpr hρ_pos)]
      calc ρ⁻¹ * |p.1| ≤ ρ⁻¹ * ρ :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (le_of_lt (inv_pos.mpr hρ_pos))
        _ = 1 := inv_mul_cancel₀ hρ_ne
    · change |ρ⁻¹ * p.2| ≤ 1
      rw [abs_mul, abs_of_pos (inv_pos.mpr hρ_pos)]
      calc ρ⁻¹ * |p.2| ≤ ρ⁻¹ * ρ :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) (le_of_lt (inv_pos.mpr hρ_pos))
        _ = 1 := inv_mul_cancel₀ hρ_ne
  have hCont_gbot : Continuous g_bot := by
    rw [continuous_iff_continuousAt]
    intro p₀
    by_cases hρ₀ : max (|p₀.1|) (|p₀.2|) = 0
    · have hp₀_zero : p₀ = (0, 0) := by
        have h1 : |p₀.1| ≤ 0 := by linarith [le_max_left (|p₀.1|) (|p₀.2|)]
        have h2 : |p₀.2| ≤ 0 := by linarith [le_max_right (|p₀.1|) (|p₀.2|)]
        ext
        · exact abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _))
        · exact abs_eq_zero.mp (le_antisymm h2 (abs_nonneg _))
      subst hp₀_zero
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε / M_b, div_pos hε hMb_pos, ?_⟩
      intro p hp_dist
      change dist p 0 < ε / M_b at hp_dist
      rw [dist_zero_right] at hp_dist
      have hp1_le : |p.1| ≤ ‖p‖ := by simpa [Real.norm_eq_abs] using norm_fst_le p
      have hp2_le : |p.2| ≤ ‖p‖ := by simpa [Real.norm_eq_abs] using norm_snd_le p
      have hρ_lt : max (|p.1|) (|p.2|) < ε / M_b :=
        lt_of_le_of_lt (max_le hp1_le hp2_le) hp_dist
      have hg0 : g_bot (0, 0) = b := by simp [g_bot]
      rw [hg0, dist_eq_norm]
      by_cases hρ : max (|p.1|) (|p.2|) = 0
      · dsimp only [g_bot]
        rw [if_pos hρ, sub_self, norm_zero]
        exact hε
      · have hρ_pos : 0 < max (|p.1|) (|p.2|) :=
          lt_of_le_of_ne (le_trans (abs_nonneg _) (le_max_left _ _)) (Ne.symm hρ)
        let ρ := max (|p.1|) (|p.2|)
        let q : ℝ × ℝ := (ρ⁻¹ * p.1, ρ⁻¹ * p.2)
        have hq_sq : q ∈ closedSquare2 1 := hProjInSq p hρ_pos
        have hdiff : g_bot p - b = (ρ / 2) • (Φ q - b) := by
          dsimp only [g_bot]
          rw [if_neg hρ]
          ext j
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        rw [hdiff, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ ρ / 2)]
        have hΦ_le : ‖Φ q - b‖ ≤ M_b := le_trans (hC_bnd q hq_sq) hCb_le
        have hprod_lt : (ρ / 2) * M_b < ε / 2 := by
          have h1 : ρ * M_b < ε := (lt_div_iff₀ hMb_pos).mp hρ_lt
          linarith
        calc (ρ / 2) * ‖Φ q - b‖ ≤ (ρ / 2) * M_b :=
              mul_le_mul_of_nonneg_left hΦ_le (by linarith)
          _ < ε / 2 := hprod_lt
          _ < ε := by linarith
    · have hρ₀_pos : 0 < max (|p₀.1|) (|p₀.2|) :=
        lt_of_le_of_ne (le_trans (abs_nonneg _) (le_max_left _ _)) (Ne.symm hρ₀)
      let U : Set (ℝ × ℝ) := {p | 0 < max (|p.1|) (|p.2|)}
      have hCont_ρ : Continuous (fun p : ℝ × ℝ => max (|p.1|) (|p.2|)) :=
        continuous_fst.abs.max continuous_snd.abs
      have hOpen_U : IsOpen U := isOpen_lt continuous_const hCont_ρ
      let projQ : ℝ × ℝ → ℝ × ℝ :=
        fun p => ((max (|p.1|) (|p.2|))⁻¹ * p.1, (max (|p.1|) (|p.2|))⁻¹ * p.2)
      have hCont_inv : ContinuousOn (fun p : ℝ × ℝ => (max (|p.1|) (|p.2|))⁻¹) U :=
        hCont_ρ.continuousOn.inv₀ (fun _ hp => ne_of_gt hp)
      have hCont_projQ : ContinuousOn projQ U :=
        (hCont_inv.mul continuous_fst.continuousOn).prodMk
          (hCont_inv.mul continuous_snd.continuousOn)
      have hCont_ΦU : ContinuousOn (fun p => Φ (projQ p)) U :=
        hCont_Φ.comp hCont_projQ (fun p hp => hProjInSq p hp)
      let g_raw : ℝ × ℝ → (Fin N → ℝ) := fun p =>
        (1 - max (|p.1|) (|p.2|) / 2) • b + (max (|p.1|) (|p.2|) / 2) • Φ (projQ p)
      have hCont_raw : ContinuousOn g_raw U :=
        (((continuousOn_const.sub (hCont_ρ.continuousOn.div_const 2)).smul continuousOn_const).add
          ((hCont_ρ.continuousOn.div_const 2).smul hCont_ΦU))
      have hAt_raw : ContinuousAt g_raw p₀ :=
        hCont_raw.continuousAt (hOpen_U.mem_nhds hρ₀_pos)
      refine hAt_raw.congr (Filter.eventuallyEq_of_mem (hOpen_U.mem_nhds hρ₀_pos) fun p hp => ?_)
      have hne : max (|p.1|) (|p.2|) ≠ 0 := ne_of_gt hp
      dsimp only [g_bot, g_raw, projQ]
      rw [if_neg hne]

  let F_top : Set R3 := {x ∈ closedCube3 1 | x 2 = 1}
  let F_bot : Set R3 := {x ∈ closedCube3 1 | x 2 = -1}
  let F_0 : Set R3 := {x ∈ closedCube3 1 | x 0 = 1}
  let F_1 : Set R3 := {x ∈ closedCube3 1 | x 1 = 1}
  let F_2 : Set R3 := {x ∈ closedCube3 1 | x 0 = -1}
  let F_3 : Set R3 := {x ∈ closedCube3 1 | x 1 = -1}
  have hCl_top : IsClosed F_top := hClosedCube1.inter (isClosed_eq (hCont_coord 2) continuous_const)
  have hCl_bot : IsClosed F_bot := hClosedCube1.inter (isClosed_eq (hCont_coord 2) continuous_const)
  have hCl_0 : IsClosed F_0 := hClosedCube1.inter (isClosed_eq (hCont_coord 0) continuous_const)
  have hCl_1 : IsClosed F_1 := hClosedCube1.inter (isClosed_eq (hCont_coord 1) continuous_const)
  have hCl_2 : IsClosed F_2 := hClosedCube1.inter (isClosed_eq (hCont_coord 0) continuous_const)
  have hCl_3 : IsClosed F_3 := hClosedCube1.inter (isClosed_eq (hCont_coord 1) continuous_const)
  have hSixUnion : (((((F_top ∪ F_bot) ∪ F_0) ∪ F_1) ∪ F_2) ∪ F_3) =
      closedCube3 1 \ openCube3 1 := by
    ext x
    simp only [Set.mem_union, Set.mem_diff, F_top, F_bot, F_0, F_1, F_2, F_3,
      Set.mem_setOf_eq]
    constructor
    · rintro (((((⟨hx, h⟩ | ⟨hx, h⟩) | ⟨hx, h⟩) | ⟨hx, h⟩) | ⟨hx, h⟩) | ⟨hx, h⟩)
      · exact ⟨hx, fun ho => by have := ho 2; rw [h, abs_one] at this; linarith⟩
      · exact ⟨hx, fun ho => by have := ho 2; rw [h, abs_neg, abs_one] at this; linarith⟩
      · exact ⟨hx, fun ho => by have := ho 0; rw [h, abs_one] at this; linarith⟩
      · exact ⟨hx, fun ho => by have := ho 1; rw [h, abs_one] at this; linarith⟩
      · exact ⟨hx, fun ho => by have := ho 0; rw [h, abs_neg, abs_one] at this; linarith⟩
      · exact ⟨hx, fun ho => by have := ho 1; rw [h, abs_neg, abs_one] at this; linarith⟩
    · rintro ⟨hx, hno⟩
      simp only [openCube3, Set.mem_setOf_eq, not_forall, not_lt] at hno
      obtain ⟨i, hi⟩ := hno
      have heq_abs : |x i| = 1 := le_antisymm (hx i) hi
      fin_cases i
      · rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp heq_abs with h | h
        · left; left; left; right; exact ⟨hx, h⟩
        · left; right; exact ⟨hx, h⟩
      · rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp heq_abs with h | h
        · left; left; right; exact ⟨hx, h⟩
        · right; exact ⟨hx, h⟩
      · rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp heq_abs with h | h
        · left; left; left; left; left; exact ⟨hx, h⟩
        · left; left; left; left; right; exact ⟨hx, h⟩
  have hCont_Ftop : ContinuousOn β F_top := by
    refine (hCont_Φ.comp ((hCont_coord 0).prodMk (hCont_coord 1)).continuousOn
      (fun x hx => ⟨hx.1 0, hx.1 1⟩)).congr (fun x hx => hFaceTop x hx.1 hx.2)
  have hCont_Fbot : ContinuousOn β F_bot := by
    refine (hCont_gbot.comp ((hCont_coord 0).prodMk (hCont_coord 1))).continuousOn.congr
      (fun x hx => hFaceBot x hx.1 hx.2)
  have hCont_F0 : ContinuousOn β F_0 := by
    refine ((hSideProps 0).1.comp ((hCont_coord 1).prodMk (hCont_coord 2)).continuousOn
      (fun x hx => ⟨(hCubeIcc hx.1 1).1, (hCubeIcc hx.1 2).1⟩)).congr
      (fun x hx => hFaceE_seg x hx.1 hx.2)
  have hCont_F1 : ContinuousOn β F_1 := by
    refine ((hSideProps 1).1.comp (((hCont_coord 0).neg).prodMk (hCont_coord 2)).continuousOn
      (fun x hx => ⟨(hCubeIcc hx.1 0).2, (hCubeIcc hx.1 2).1⟩)).congr
      (fun x hx => hFaceN_seg x hx.1 hx.2)
  have hCont_F2 : ContinuousOn β F_2 := by
    refine ((hSideProps 2).1.comp (((hCont_coord 1).neg).prodMk (hCont_coord 2)).continuousOn
      (fun x hx => ⟨(hCubeIcc hx.1 1).2, (hCubeIcc hx.1 2).1⟩)).congr
      (fun x hx => hFaceW_seg x hx.1 hx.2)
  have hCont_F3 : ContinuousOn β F_3 := by
    refine ((hSideProps 3).1.comp ((hCont_coord 0).prodMk (hCont_coord 2)).continuousOn
      (fun x hx => ⟨(hCubeIcc hx.1 0).1, (hCubeIcc hx.1 2).1⟩)).congr
      (fun x hx => hFaceS_seg x hx.1 hx.2)
  have hCont_β : ContinuousOn β (closedCube3 1 \ openCube3 1) := by
    rw [← hSixUnion]
    have hU1 := ContinuousOn.union_of_isClosed hCont_Ftop hCont_Fbot hCl_top hCl_bot
    have hC1 := hCl_top.union hCl_bot
    have hU2 := ContinuousOn.union_of_isClosed hU1 hCont_F0 hC1 hCl_0
    have hC2 := hC1.union hCl_0
    have hU3 := ContinuousOn.union_of_isClosed hU2 hCont_F1 hC2 hCl_1
    have hC3 := hC2.union hCl_1
    have hU4 := ContinuousOn.union_of_isClosed hU3 hCont_F2 hC3 hCl_2
    have hC4 := hC3.union hCl_2
    exact ContinuousOn.union_of_isClosed hU4 hCont_F3 hC4 hCl_3

  have hFaceE : ∀ x ∈ closedCube3 1, x 0 = 1 →
      β x = ((1 - x 2) / 4) • b + ((3 + x 2) / 4) • Φ (pbtcCupPerimPt 0 (θ 0 (x 1) (x 2))) := by
    intro x hx hx0
    rw [hFaceE_seg x hx hx0]
    exact ((hSideProps 0).2.1 (x 1) (hCubeIcc hx 1).1 (x 2) (hCubeIcc hx 2).1).2
  have hFaceN : ∀ x ∈ closedCube3 1, x 1 = 1 →
      β x = ((1 - x 2) / 4) • b + ((3 + x 2) / 4) • Φ (pbtcCupPerimPt 1 (θ 1 (-x 0) (x 2))) := by
    intro x hx hx1
    rw [hFaceN_seg x hx hx1]
    exact ((hSideProps 1).2.1 (-x 0) (hCubeIcc hx 0).2 (x 2) (hCubeIcc hx 2).1).2
  have hFaceW : ∀ x ∈ closedCube3 1, x 0 = -1 →
      β x = ((1 - x 2) / 4) • b + ((3 + x 2) / 4) • Φ (pbtcCupPerimPt 2 (θ 2 (-x 1) (x 2))) := by
    intro x hx hx0
    rw [hFaceW_seg x hx hx0]
    exact ((hSideProps 2).2.1 (-x 1) (hCubeIcc hx 1).2 (x 2) (hCubeIcc hx 2).1).2
  have hFaceS : ∀ x ∈ closedCube3 1, x 1 = -1 →
      β x = ((1 - x 2) / 4) • b + ((3 + x 2) / 4) • Φ (pbtcCupPerimPt 3 (θ 3 (x 0) (x 2))) := by
    intro x hx hx1
    rw [hFaceS_seg x hx hx1]
    exact ((hSideProps 3).2.1 (x 0) (hCubeIcc hx 0).1 (x 2) (hCubeIcc hx 2).1).2

  
  
  
  let a₀ : Fin N := f₀.1
  let a₁ : Fin N := f₀.2.1
  let a₂ : Fin N := f₀.2.2
  let Delta0 : Set (Fin N → ℝ) := zhSimplexCarrier N (pbtcTriFinset f₀)
  let dDelta : Set (Fin N → ℝ) :=
    zhSimplexCarrier N {a₀, a₁} ∪ zhSimplexCarrier N {a₁, a₂} ∪ zhSimplexCarrier N {a₂, a₀}
  let dQ : Set (ℝ × ℝ) := {p ∈ closedSquare2 1 | max (|p.1|) (|p.2|) = 1}
  let U_cup : Set R3 := {x ∈ closedCube3 1 | x 2 = -1 ∨ max (|x 0|) (|x 1|) = 1}

  
  have ha01 : a₀ ≠ a₁ := by
    intro h
    have hset : pbtcTriFinset f₀ = ({a₁, a₂} : Finset (Fin N)) := by
      ext x; simp [pbtcTriFinset, a₀, a₁, a₂, h]
    have hle : ({a₁, a₂} : Finset (Fin N)).card ≤ 2 := by
      calc ({a₁, a₂} : Finset (Fin N)).card
          ≤ ({a₂} : Finset (Fin N)).card + 1 := Finset.card_insert_le a₁ {a₂}
        _ = 2 := by simp
    rw [hset] at hCard3; omega
  have ha12 : a₁ ≠ a₂ := by
    intro h
    have hset : pbtcTriFinset f₀ = ({a₀, a₂} : Finset (Fin N)) := by
      ext x; simp [pbtcTriFinset, a₀, a₁, a₂, h]
    have hle : ({a₀, a₂} : Finset (Fin N)).card ≤ 2 := by
      calc ({a₀, a₂} : Finset (Fin N)).card
          ≤ ({a₂} : Finset (Fin N)).card + 1 := Finset.card_insert_le a₀ {a₂}
        _ = 2 := by simp
    rw [hset] at hCard3; omega
  have ha20 : a₂ ≠ a₀ := by
    intro h
    have hset : pbtcTriFinset f₀ = ({a₀, a₁} : Finset (Fin N)) := by
      ext x; simp [pbtcTriFinset, a₀, a₁, a₂, h]; tauto
    have hle : ({a₀, a₁} : Finset (Fin N)).card ≤ 2 := by
      calc ({a₀, a₁} : Finset (Fin N)).card
          ≤ ({a₁} : Finset (Fin N)).card + 1 := Finset.card_insert_le a₀ {a₁}
        _ = 2 := by simp
    rw [hset] at hCard3; omega

  
  have hSumTri : ∀ w : Fin N → ℝ, (∀ i : Fin N, i ∉ pbtcTriFinset f₀ → w i = 0) →
      ∑ i : Fin N, w i = w a₀ + w a₁ + w a₂ := by
    intro w hw
    rw [← Finset.sum_subset (Finset.subset_univ (pbtcTriFinset f₀))
      (fun i _ hi => hw i hi)]
    change ∑ i ∈ ({a₀, a₁, a₂} : Finset (Fin N)), w i = w a₀ + w a₁ + w a₂
    have hn0 : a₀ ∉ ({a₁, a₂} : Finset (Fin N)) := by simp [ha01, ha20.symm]
    have hn1 : a₁ ∉ ({a₂} : Finset (Fin N)) := by simp [ha12]
    rw [Finset.sum_insert hn0, Finset.sum_insert hn1, Finset.sum_singleton]
    ring

  
  have hSingleNe : ∀ {c i : Fin N}, i ≠ c → (Pi.single c (1 : ℝ) : Fin N → ℝ) i = 0 :=
    fun h => Pi.single_eq_of_ne (M := fun _ => ℝ) h (1 : ℝ)
  have hb_a0 : b a₀ = 1 / 3 := by
    dsimp [b, pbtcCupBary3, a₀, a₁, a₂]
    rw [Pi.single_eq_same, hSingleNe ha01, hSingleNe ha20.symm]
    ring
  have hb_a1 : b a₁ = 1 / 3 := by
    dsimp [b, pbtcCupBary3, a₀, a₁, a₂]
    rw [hSingleNe ha01.symm, Pi.single_eq_same, hSingleNe ha12]
    ring
  have hb_a2 : b a₂ = 1 / 3 := by
    dsimp [b, pbtcCupBary3, a₀, a₁, a₂]
    rw [hSingleNe ha20, hSingleNe ha12.symm, Pi.single_eq_same]
    ring
  have hb_in : ∀ i ∈ pbtcTriFinset f₀, b i = 1 / 3 := by
    intro i hi
    simp only [pbtcTriFinset, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact hb_a0
    · exact hb_a1
    · exact hb_a2
  have hb_out : ∀ i : Fin N, i ∉ pbtcTriFinset f₀ → b i = 0 := by
    intro i hi
    simp only [pbtcTriFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    dsimp [b, pbtcCupBary3]
    rw [hSingleNe hi.1, hSingleNe hi.2.1, hSingleNe hi.2.2]
    ring
  have hb_mem : b ∈ Delta0 := by
    refine ⟨?_, ?_, hb_out⟩
    · intro i
      by_cases hi : i ∈ pbtcTriFinset f₀
      · rw [hb_in i hi]; norm_num
      · rw [hb_out i hi]
    · rw [hSumTri b hb_out, hb_a0, hb_a1, hb_a2]; ring

  
  let m_fn : (Fin N → ℝ) → ℝ := fun w => min (w a₀) (min (w a₁) (w a₂))
  let σ_fn : (Fin N → ℝ) → ℝ := fun w => 1 - 3 * m_fn w

  have hm_le : ∀ w : Fin N → ℝ, m_fn w ≤ w a₀ ∧ m_fn w ≤ w a₁ ∧ m_fn w ≤ w a₂ := by
    intro w
    exact ⟨min_le_left _ _, le_trans (min_le_right _ _) (min_le_left _ _),
      le_trans (min_le_right _ _) (min_le_right _ _)⟩
  have hm_le_in : ∀ (w : Fin N → ℝ) (i : Fin N), i ∈ pbtcTriFinset f₀ → m_fn w ≤ w i := by
    intro w i hi
    simp only [pbtcTriFinset, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact (hm_le w).1
    · exact (hm_le w).2.1
    · exact (hm_le w).2.2
  have hm_attains : ∀ w : Fin N → ℝ,
      m_fn w = w a₀ ∨ m_fn w = w a₁ ∨ m_fn w = w a₂ := by
    intro w
    dsimp [m_fn]
    rcases min_choice (w a₀) (min (w a₁) (w a₂)) with h0 | h12
    · exact Or.inl h0
    · rw [h12]
      rcases min_choice (w a₁) (w a₂) with h1 | h2
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2)

  
  have hdDelta_iff : ∀ z : Fin N → ℝ, z ∈ dDelta ↔ z ∈ Delta0 ∧ m_fn z = 0 := by
    intro z
    constructor
    · rintro ((hz | hz) | hz)
      · have hsub : ({a₀, a₁} : Finset (Fin N)) ⊆ pbtcTriFinset f₀ := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          simp only [pbtcTriFinset, Finset.mem_insert, Finset.mem_singleton, a₀, a₁] at hx ⊢
          tauto
        have hz_mem : z ∈ Delta0 := ⟨hz.1, hz.2.1, fun i hi => hz.2.2 i (fun h => hi (hsub h))⟩
        have hz2 : z a₂ = 0 := hz.2.2 a₂ (by simp [ha20, ha12.symm])
        have hm0 : 0 ≤ m_fn z := le_min (hz.1 a₀) (le_min (hz.1 a₁) (hz.1 a₂))
        have hm_hi : m_fn z ≤ 0 := by linarith [(hm_le z).2.2, hz2]
        exact ⟨hz_mem, le_antisymm hm_hi hm0⟩
      · have hsub : ({a₁, a₂} : Finset (Fin N)) ⊆ pbtcTriFinset f₀ := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          simp only [pbtcTriFinset, Finset.mem_insert, Finset.mem_singleton, a₁, a₂] at hx ⊢
          tauto
        have hz_mem : z ∈ Delta0 := ⟨hz.1, hz.2.1, fun i hi => hz.2.2 i (fun h => hi (hsub h))⟩
        have hz0 : z a₀ = 0 := hz.2.2 a₀ (by simp [ha01, ha20.symm])
        have hm0 : 0 ≤ m_fn z := le_min (hz.1 a₀) (le_min (hz.1 a₁) (hz.1 a₂))
        have hm_hi : m_fn z ≤ 0 := by linarith [(hm_le z).1, hz0]
        exact ⟨hz_mem, le_antisymm hm_hi hm0⟩
      · have hsub : ({a₂, a₀} : Finset (Fin N)) ⊆ pbtcTriFinset f₀ := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          simp only [pbtcTriFinset, Finset.mem_insert, Finset.mem_singleton, a₂, a₀] at hx ⊢
          tauto
        have hz_mem : z ∈ Delta0 := ⟨hz.1, hz.2.1, fun i hi => hz.2.2 i (fun h => hi (hsub h))⟩
        have hz1 : z a₁ = 0 := hz.2.2 a₁ (by simp [ha12, ha01.symm])
        have hm0 : 0 ≤ m_fn z := le_min (hz.1 a₀) (le_min (hz.1 a₁) (hz.1 a₂))
        have hm_hi : m_fn z ≤ 0 := by linarith [(hm_le z).2.1, hz1]
        exact ⟨hz_mem, le_antisymm hm_hi hm0⟩
    · rintro ⟨hz, hm⟩
      rcases hm_attains z with h0 | h1 | h2
      · left; right
        refine ⟨hz.1, hz.2.1, fun i hi => ?_⟩
        by_cases hia : i = a₀
        · rw [hia]; linarith
        · exact hz.2.2 i (by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
            simp [pbtcTriFinset, a₀, a₁, a₂, hia, hi.1, hi.2])
      · right
        refine ⟨hz.1, hz.2.1, fun i hi => ?_⟩
        by_cases hia : i = a₁
        · rw [hia]; linarith
        · exact hz.2.2 i (by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
            simp [pbtcTriFinset, a₀, a₁, a₂, hia, hi.1, hi.2])
      · left; left
        refine ⟨hz.1, hz.2.1, fun i hi => ?_⟩
        by_cases hia : i = a₂
        · rw [hia]; linarith
        · exact hz.2.2 i (by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
            simp [pbtcTriFinset, a₀, a₁, a₂, hia, hi.1, hi.2])

  
  have hP1 : ∀ w ∈ Delta0, σ_fn w ∈ Set.Icc (0 : ℝ) 1 := by
    intro w hw
    have hm0 : 0 ≤ m_fn w := le_min (hw.1 a₀) (le_min (hw.1 a₁) (hw.1 a₂))
    have hsum : w a₀ + w a₁ + w a₂ = 1 := by rw [← hSumTri w hw.2.2, hw.2.1]
    have hle := hm_le w
    exact ⟨by dsimp [σ_fn]; linarith [hle.1, hle.2.1, hle.2.2], by dsimp [σ_fn]; linarith⟩

  have hP2 : ∀ w ∈ Delta0, σ_fn w = 0 ↔ w = b := by
    intro w hw
    constructor
    · intro hσ0
      have hm13 : m_fn w = 1 / 3 := by dsimp [σ_fn] at hσ0; linarith
      have hsum : w a₀ + w a₁ + w a₂ = 1 := by rw [← hSumTri w hw.2.2, hw.2.1]
      have hle := hm_le w
      have hw0 : w a₀ = 1 / 3 := by linarith [hle.1, hle.2.1, hle.2.2]
      have hw1 : w a₁ = 1 / 3 := by linarith [hle.1, hle.2.1, hle.2.2]
      have hw2 : w a₂ = 1 / 3 := by linarith [hle.1, hle.2.1, hle.2.2]
      ext i
      by_cases hi : i ∈ pbtcTriFinset f₀
      · rw [hb_in i hi]
        simp only [pbtcTriFinset, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl <;> assumption
      · rw [hw.2.2 i hi, hb_out i hi]
    · rintro rfl
      dsimp [σ_fn, m_fn]
      rw [hb_a0, hb_a1, hb_a2]
      norm_num

  
  have hP3 : ∀ {z : Fin N → ℝ} {lam : ℝ}, z ∈ dDelta → lam ∈ Set.Icc (0 : ℝ) 1 →
      let w := (1 - lam) • b + lam • z
      w ∈ Delta0 ∧ σ_fn w = lam ∧ (lam ≠ 0 → lam⁻¹ • (w - (1 - lam) • b) = z) := by
    intro z lam hz hlam
    obtain ⟨hz_mem, hm_z⟩ := (hdDelta_iff z).mp hz
    let w := (1 - lam) • b + lam • z
    have hw_out : ∀ i : Fin N, i ∉ pbtcTriFinset f₀ → w i = 0 := by
      intro i hi
      dsimp [w]
      rw [hb_out i hi, hz_mem.2.2 i hi]
      ring
    have hw_mem : w ∈ Delta0 := by
      refine ⟨?_, ?_, hw_out⟩
      · intro i
        dsimp [w]
        exact add_nonneg (mul_nonneg (by linarith [hlam.2]) (hb_mem.1 i))
          (mul_nonneg hlam.1 (hz_mem.1 i))
      · rw [hSumTri w hw_out]
        have hzs : z a₀ + z a₁ + z a₂ = 1 := by rw [← hSumTri z hz_mem.2.2, hz_mem.2.1]
        dsimp [w]
        rw [hb_a0, hb_a1, hb_a2]
        linear_combination lam * hzs
    have hmw_lo : (1 - lam) / 3 ≤ m_fn w := by
      refine le_min ?_ (le_min ?_ ?_)
      · dsimp [w]; rw [hb_a0]; nlinarith [hz_mem.1 a₀, hlam.1]
      · dsimp [w]; rw [hb_a1]; nlinarith [hz_mem.1 a₁, hlam.1]
      · dsimp [w]; rw [hb_a2]; nlinarith [hz_mem.1 a₂, hlam.1]
    have hmw_hi : m_fn w ≤ (1 - lam) / 3 := by
      rcases hm_attains z with hz0 | hz1 | hz2
      · have h0 : z a₀ = 0 := by linarith
        have hw0 : w a₀ = (1 - lam) / 3 := by dsimp [w]; rw [hb_a0, h0]; ring
        linarith [(hm_le w).1]
      · have h1 : z a₁ = 0 := by linarith
        have hw1 : w a₁ = (1 - lam) / 3 := by dsimp [w]; rw [hb_a1, h1]; ring
        linarith [(hm_le w).2.1]
      · have h2 : z a₂ = 0 := by linarith
        have hw2 : w a₂ = (1 - lam) / 3 := by dsimp [w]; rw [hb_a2, h2]; ring
        linarith [(hm_le w).2.2]
    have hmw_eq : m_fn w = (1 - lam) / 3 := le_antisymm hmw_hi hmw_lo
    refine ⟨hw_mem, by dsimp [σ_fn]; rw [hmw_eq]; ring, fun hne => ?_⟩
    ext i
    dsimp [w]
    field_simp [hne]
    ring

  
  have hP4 : ∀ {w : Fin N → ℝ}, w ∈ Delta0 → 0 < σ_fn w →
      let σ := σ_fn w
      let z := σ⁻¹ • (w - (1 - σ) • b)
      z ∈ dDelta ∧ (1 - σ) • b + σ • z = w := by
    intro w hw hσ_pos
    let σ := σ_fn w
    have hσ_ne : σ ≠ 0 := ne_of_gt hσ_pos
    have hσ_inv_pos : 0 < σ⁻¹ := inv_pos.mpr hσ_pos
    let z := σ⁻¹ • (w - (1 - σ) • b)
    have hrec : (1 - σ) • b + σ • z = w := by
      ext i; dsimp [z]; field_simp [hσ_ne]; ring
    have hz_out : ∀ i : Fin N, i ∉ pbtcTriFinset f₀ → z i = 0 := by
      intro i hi
      dsimp [z]
      rw [hw.2.2 i hi, hb_out i hi]
      ring
    have hz_nonneg : ∀ i : Fin N, 0 ≤ z i := by
      intro i
      by_cases hi : i ∈ pbtcTriFinset f₀
      · dsimp [z]
        rw [hb_in i hi]
        have h1σ : (1 - σ) * (1 / 3 : ℝ) = m_fn w := by dsimp [σ, σ_fn]; ring
        rw [h1σ]
        exact mul_nonneg (le_of_lt hσ_inv_pos) (sub_nonneg.mpr (hm_le_in w i hi))
      · rw [hz_out i hi]
    have hz_sum : ∑ i : Fin N, z i = 1 := by
      rw [hSumTri z hz_out]
      have hws : w a₀ + w a₁ + w a₂ = 1 := by rw [← hSumTri w hw.2.2, hw.2.1]
      dsimp [z]
      rw [hb_a0, hb_a1, hb_a2]
      have hnum : (w a₀ - (1 - σ) * (1 / 3)) + (w a₁ - (1 - σ) * (1 / 3)) +
          (w a₂ - (1 - σ) * (1 / 3)) = σ := by linarith
      calc σ⁻¹ * (w a₀ - (1 - σ) * (1 / 3)) + σ⁻¹ * (w a₁ - (1 - σ) * (1 / 3)) +
            σ⁻¹ * (w a₂ - (1 - σ) * (1 / 3))
          = σ⁻¹ * ((w a₀ - (1 - σ) * (1 / 3)) + (w a₁ - (1 - σ) * (1 / 3)) +
              (w a₂ - (1 - σ) * (1 / 3))) := by ring
        _ = σ⁻¹ * σ := by rw [hnum]
        _ = 1 := inv_mul_cancel₀ hσ_ne
    have hz_mem : z ∈ Delta0 := ⟨hz_nonneg, hz_sum, hz_out⟩
    have hm_z_hi : m_fn z ≤ 0 := by
      rcases hm_attains w with hw0 | hw1 | hw2
      · have hz0 : z a₀ = 0 := by
          dsimp [z, σ, σ_fn]; rw [hb_a0, ← hw0]; ring
        linarith [(hm_le z).1]
      · have hz1 : z a₁ = 0 := by
          dsimp [z, σ, σ_fn]; rw [hb_a1, ← hw1]; ring
        linarith [(hm_le z).2.1]
      · have hz2 : z a₂ = 0 := by
          dsimp [z, σ, σ_fn]; rw [hb_a2, ← hw2]; ring
        linarith [(hm_le z).2.2]
    have hm_z0 : m_fn z = 0 :=
      le_antisymm hm_z_hi (le_min (hz_nonneg a₀) (le_min (hz_nonneg a₁) (hz_nonneg a₂)))
    exact ⟨(hdDelta_iff z).mpr ⟨hz_mem, hm_z0⟩, hrec⟩

  
  have hInj_dQ : Set.InjOn Φ dQ := hInj_Φ.mono (fun _ hp => hp.1)
  have hImg_dQ : Φ '' dQ = dDelta := by
    ext w
    constructor
    · rintro ⟨p, ⟨hp_sq, hp_max⟩, rfl⟩
      have hmem := (hBdry_Φ p hp_sq).mpr hp_max
      rwa [hBdry_rem] at hmem
    · intro hw
      have hw_bdry : w ∈ surf2BdryCarrier N tris_rem := by rwa [hBdry_rem]
      have hw_inter : w ∈ surf2Carrier N tris_rem ∩ Delta0 := by rwa [hInter_rem]
      have hw_img : w ∈ Φ '' (closedSquare2 1) := by rw [hImg_Φ]; exact hw_inter.1
      rcases hw_img with ⟨p, hp_sq, rfl⟩
      exact ⟨p, ⟨hp_sq, (hBdry_Φ p hp_sq).mp hw_bdry⟩, rfl⟩

  have hPerimInDQ : ∀ (s : Fin 4) {u : ℝ}, u ∈ Set.Icc (-1 : ℝ) 1 →
      pbtcCupPerimPt s u ∈ dQ := by
    intro s u hu
    have hu_abs : |u| ≤ 1 := abs_le.mpr hu
    fin_cases s <;> simp only [dQ, closedSquare2, pbtcCupPerimPt, Set.mem_setOf_eq]
    · exact ⟨⟨by norm_num, hu_abs⟩, by rw [abs_one]; exact max_eq_left hu_abs⟩
    · exact ⟨⟨by rwa [abs_neg], by norm_num⟩, by rw [abs_neg, abs_one]; exact max_eq_right hu_abs⟩
    · exact ⟨⟨by norm_num, by rwa [abs_neg]⟩,
        by rw [abs_neg, abs_one, abs_neg]; exact max_eq_left hu_abs⟩
    · exact ⟨⟨hu_abs, by norm_num⟩, by rw [abs_neg, abs_one]; exact max_eq_right hu_abs⟩

  have hProjInDQ : ∀ p : ℝ × ℝ, 0 < max (|p.1|) (|p.2|) →
      ((max (|p.1|) (|p.2|))⁻¹ * p.1, (max (|p.1|) (|p.2|))⁻¹ * p.2) ∈ dQ := by
    intro p hρ_pos
    refine ⟨hProjInSq p hρ_pos, ?_⟩
    let ρ := max (|p.1|) (|p.2|)
    have hρ_ne : ρ ≠ 0 := ne_of_gt hρ_pos
    change max (|ρ⁻¹ * p.1|) (|ρ⁻¹ * p.2|) = 1
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hρ_pos)]
    rcases max_choice (|p.1|) (|p.2|) with h1 | h2
    · have hEq : ρ = |p.1| := h1
      have hle : ρ⁻¹ * |p.2| ≤ ρ⁻¹ * |p.1| :=
        mul_le_mul_of_nonneg_left (by linarith [le_max_right (|p.1|) (|p.2|)])
          (le_of_lt (inv_pos.mpr hρ_pos))
      rw [max_eq_left hle, ← hEq, inv_mul_cancel₀ hρ_ne]
    · have hEq : ρ = |p.2| := h2
      have hle : ρ⁻¹ * |p.1| ≤ ρ⁻¹ * |p.2| :=
        mul_le_mul_of_nonneg_left (by linarith [le_max_left (|p.1|) (|p.2|)])
          (le_of_lt (inv_pos.mpr hρ_pos))
      rw [max_eq_right hle, ← hEq, inv_mul_cancel₀ hρ_ne]

  
  let t_of : Fin 4 → R3 → ℝ := fun s x =>
    match s.val with
    | 0 => x 1
    | 1 => -x 0
    | 2 => -x 1
    | _ => x 0

  have hWallDecomp : ∀ {x : R3}, x ∈ closedCube3 1 → max (|x 0|) (|x 1|) = 1 →
      ∃ s : Fin 4,
        t_of s x ∈ Set.Icc (-1 : ℝ) 1 ∧
        (x 0, x 1) = pbtcCupPerimPt s (t_of s x) ∧
        β x = ((1 - x 2) / 4) • b +
          ((3 + x 2) / 4) • Φ (pbtcCupPerimPt s (θ s (t_of s x) (x 2))) := by
    intro x hx hmax
    rcases max_choice (|x 0|) (|x 1|) with h0 | h1
    · rw [h0] at hmax
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hmax with hx0 | hx0
      · refine ⟨0, (hCubeIcc hx 1).1, ?_, hFaceE x hx hx0⟩
        simp [t_of, pbtcCupPerimPt, hx0]
      · refine ⟨2, (hCubeIcc hx 1).2, ?_, hFaceW x hx hx0⟩
        simp [t_of, pbtcCupPerimPt, hx0]
    · rw [h1] at hmax
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hmax with hx1 | hx1
      · refine ⟨1, (hCubeIcc hx 0).2, ?_, hFaceN x hx hx1⟩
        simp [t_of, pbtcCupPerimPt, hx1]
      · refine ⟨3, (hCubeIcc hx 0).1, ?_, hFaceS x hx hx1⟩
        simp [t_of, pbtcCupPerimPt, hx1]

  
  have hBotProps : ∀ {x : R3}, x ∈ closedCube3 1 → x 2 = -1 →
      β x ∈ Delta0 ∧ σ_fn (β x) = max (|x 0|) (|x 1|) / 2 := by
    intro x hx hx2
    rw [hFaceBot x hx hx2]
    dsimp only
    let ρ := max (|x 0|) (|x 1|)
    by_cases hρ : ρ = 0
    · rw [if_pos hρ]
      have hρ' : max (|x 0|) (|x 1|) = 0 := hρ
      exact ⟨hb_mem, by rw [(hP2 b hb_mem).mpr rfl, hρ']; ring⟩
    · rw [if_neg hρ]
      have hρ_pos : 0 < ρ :=
        lt_of_le_of_ne (le_trans (abs_nonneg _) (le_max_left _ _)) (Ne.symm hρ)
      have hρ_le1 : ρ ≤ 1 := max_le (hx 0) (hx 1)
      have hq_dQ : (ρ⁻¹ * x 0, ρ⁻¹ * x 1) ∈ dQ := hProjInDQ (x 0, x 1) hρ_pos
      have hΦ_dD : Φ (ρ⁻¹ * x 0, ρ⁻¹ * x 1) ∈ dDelta := by
        rw [← hImg_dQ]; exact Set.mem_image_of_mem Φ hq_dQ
      have hP := hP3 hΦ_dD (lam := ρ / 2) ⟨by linarith, by linarith⟩
      exact ⟨hP.1, hP.2.1⟩

  have hWallProps : ∀ {x : R3}, x ∈ closedCube3 1 → max (|x 0|) (|x 1|) = 1 →
      β x ∈ Delta0 ∧ σ_fn (β x) = (3 + x 2) / 4 := by
    intro x hx hmax
    obtain ⟨s, ht_mem, _, hβ_eq⟩ := hWallDecomp hx hmax
    have hz_mem := (hCubeIcc hx 2).1
    have hu_mem := ((hSideProps s).2.1 (t_of s x) ht_mem (x 2) hz_mem).1
    have hp_dQ : pbtcCupPerimPt s (θ s (t_of s x) (x 2)) ∈ dQ := hPerimInDQ s hu_mem
    have hΦ_dD : Φ (pbtcCupPerimPt s (θ s (t_of s x) (x 2))) ∈ dDelta := by
      rw [← hImg_dQ]; exact Set.mem_image_of_mem Φ hp_dQ
    let lam := (3 + x 2) / 4
    have hlam_mem : lam ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by dsimp [lam]; linarith [hz_mem.1], by dsimp [lam]; linarith [hz_mem.2]⟩
    have h1lam : (1 - x 2) / 4 = 1 - lam := by dsimp [lam]; ring
    rw [hβ_eq, h1lam]
    have hP := hP3 hΦ_dD hlam_mem
    exact ⟨hP.1, hP.2.1⟩

  
  have hPerimEqCases : ∀ (s₁ s₂ : Fin 4) {u₁ u₂ : ℝ},
      pbtcCupPerimPt s₁ u₁ = pbtcCupPerimPt s₂ u₂ →
      (s₁ = s₂ ∧ u₁ = u₂) ∨ ((u₁ = -1 ∨ u₁ = 1) ∧ (u₂ = -1 ∨ u₂ = 1)) := by
    intro s₁ s₂ u₁ u₂ hEq
    fin_cases s₁ <;> fin_cases s₂ <;>
      simp only [pbtcCupPerimPt, Prod.mk.injEq] at hEq
    · exact Or.inl ⟨rfl, hEq.2⟩
    · exact Or.inr ⟨Or.inr hEq.2, Or.inl (by linarith [hEq.1])⟩
    · linarith [hEq.1]
    · exact Or.inr ⟨Or.inl hEq.2, Or.inr hEq.1.symm⟩
    · exact Or.inr ⟨Or.inl (by linarith [hEq.1]), Or.inr hEq.2.symm⟩
    · exact Or.inl ⟨rfl, by linarith [hEq.1]⟩
    · exact Or.inr ⟨Or.inr (by linarith [hEq.1]), Or.inl (by linarith [hEq.2])⟩
    · linarith [hEq.2]
    · linarith [hEq.1]
    · exact Or.inr ⟨Or.inl (by linarith [hEq.2]), Or.inr (by linarith [hEq.1])⟩
    · exact Or.inl ⟨rfl, by linarith [hEq.2]⟩
    · exact Or.inr ⟨Or.inr (by linarith [hEq.2]), Or.inl hEq.1.symm⟩
    · exact Or.inr ⟨Or.inr hEq.1, Or.inl hEq.2.symm⟩
    · linarith [hEq.2]
    · exact Or.inr ⟨Or.inl hEq.1, Or.inr (by linarith [hEq.2])⟩
    · exact Or.inl ⟨rfl, hEq.1⟩

  have hPinInv : ∀ (s : Fin 4) {t z : ℝ},
      t ∈ Set.Icc (-1 : ℝ) 1 → z ∈ Set.Icc (-1 : ℝ) 1 →
      (θ s t z = -1 → t = -1) ∧ (θ s t z = 1 → t = 1) := by
    intro s t z ht hz
    have hinj := ((hSideProps s).2.2.2.2.1 z hz).injOn
    have hpm := (hSideProps s).2.2.2.1 z hz
    refine ⟨fun h => hinj ht ⟨le_rfl, by norm_num⟩ (h.trans hpm.1.symm),
            fun h => hinj ht ⟨by norm_num, le_rfl⟩ (h.trans hpm.2.symm)⟩

  
  have hInj_cup : Set.InjOn β U_cup := by
    intro x hx y hy hEq
    let w := β x
    let σ := σ_fn w
    have hσ_y : σ_fn (β y) = σ := by dsimp [σ, w]; rw [hEq]
    rcases le_or_gt σ (1 / 2) with hσ_le | hσ_gt
    · 
      have hx2 : x 2 = -1 := by
        rcases hx.2 with h | hmax
        · exact h
        · have hw_wall := (hWallProps hx.1 hmax).2
          have hge := (hCubeIcc hx.1 2).1.1
          change σ = (3 + x 2) / 4 at hw_wall
          linarith
      have hy2 : y 2 = -1 := by
        rcases hy.2 with h | hmax
        · exact h
        · have hw_wall := (hWallProps hy.1 hmax).2
          have hge := (hCubeIcc hy.1 2).1.1
          rw [hσ_y] at hw_wall
          linarith
      have hρx_eq : max (|x 0|) (|x 1|) / 2 = σ := (hBotProps hx.1 hx2).2.symm
      have hρy_eq : max (|y 0|) (|y 1|) / 2 = σ := by
        rw [← hσ_y]; exact (hBotProps hy.1 hy2).2.symm
      let ρ := 2 * σ
      have hρx : max (|x 0|) (|x 1|) = ρ := by dsimp [ρ]; linarith
      have hρy : max (|y 0|) (|y 1|) = ρ := by dsimp [ρ]; linarith
      by_cases hρ0 : ρ = 0
      · have hx0 : x 0 = 0 := abs_eq_zero.mp (le_antisymm
          (by linarith [le_max_left (|x 0|) (|x 1|)]) (abs_nonneg _))
        have hx1 : x 1 = 0 := abs_eq_zero.mp (le_antisymm
          (by linarith [le_max_right (|x 0|) (|x 1|)]) (abs_nonneg _))
        have hy0 : y 0 = 0 := abs_eq_zero.mp (le_antisymm
          (by linarith [le_max_left (|y 0|) (|y 1|)]) (abs_nonneg _))
        have hy1 : y 1 = 0 := abs_eq_zero.mp (le_antisymm
          (by linarith [le_max_right (|y 0|) (|y 1|)]) (abs_nonneg _))
        ext i; fin_cases i
        · exact hx0.trans hy0.symm
        · exact hx1.trans hy1.symm
        · exact hx2.trans hy2.symm
      · have hρ_pos : 0 < ρ := by
          rw [← hρx]
          exact lt_of_le_of_ne (le_trans (abs_nonneg _) (le_max_left _ _))
            (by rw [hρx]; exact Ne.symm hρ0)
        have hσ_ne : σ ≠ 0 := by dsimp [ρ] at hρ0; intro h; apply hρ0; linarith
        have hqx_dQ : (ρ⁻¹ * x 0, ρ⁻¹ * x 1) ∈ dQ := by
          simpa [hρx] using hProjInDQ (x 0, x 1) (by rwa [hρx])
        have hqy_dQ : (ρ⁻¹ * y 0, ρ⁻¹ * y 1) ∈ dQ := by
          simpa [hρy] using hProjInDQ (y 0, y 1) (by rwa [hρy])
        have hΦx_dD : Φ (ρ⁻¹ * x 0, ρ⁻¹ * x 1) ∈ dDelta := by
          rw [← hImg_dQ]; exact Set.mem_image_of_mem Φ hqx_dQ
        have hΦy_dD : Φ (ρ⁻¹ * y 0, ρ⁻¹ * y 1) ∈ dDelta := by
          rw [← hImg_dQ]; exact Set.mem_image_of_mem Φ hqy_dQ
        have hβx_bot : w = (1 - σ) • b + σ • Φ (ρ⁻¹ * x 0, ρ⁻¹ * x 1) := by
          change β x = _
          rw [hFaceBot x hx.1 hx2]
          dsimp only
          rw [hρx, if_neg hρ0]
          have hρ2 : ρ / 2 = σ := by dsimp [ρ]; ring
          rw [hρ2]
        have hβy_bot : w = (1 - σ) • b + σ • Φ (ρ⁻¹ * y 0, ρ⁻¹ * y 1) := by
          rw [show w = β y from hEq]
          rw [hFaceBot y hy.1 hy2]
          dsimp only
          rw [hρy, if_neg hρ0]
          have hρ2 : ρ / 2 = σ := by dsimp [ρ]; ring
          rw [hρ2]
        have hσ_mem : σ ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [ρ] at hρ_pos; linarith, by linarith⟩
        have hrec_x := (hP3 hΦx_dD hσ_mem).2.2 hσ_ne
        have hrec_y := (hP3 hΦy_dD hσ_mem).2.2 hσ_ne
        rw [← hβx_bot] at hrec_x
        rw [← hβy_bot] at hrec_y
        have hq_eq : (ρ⁻¹ * x 0, ρ⁻¹ * x 1) = (ρ⁻¹ * y 0, ρ⁻¹ * y 1) :=
          hInj_dQ hqx_dQ hqy_dQ (hrec_x.symm.trans hrec_y)
        simp only [Prod.mk.injEq] at hq_eq
        have hx0 : x 0 = y 0 := by
          calc x 0 = ρ * (ρ⁻¹ * x 0) := by field_simp [hρ0]
            _ = ρ * (ρ⁻¹ * y 0) := by rw [hq_eq.1]
            _ = y 0 := by field_simp [hρ0]
        have hx1 : x 1 = y 1 := by
          calc x 1 = ρ * (ρ⁻¹ * x 1) := by field_simp [hρ0]
            _ = ρ * (ρ⁻¹ * y 1) := by rw [hq_eq.2]
            _ = y 1 := by field_simp [hρ0]
        ext i; fin_cases i
        · exact hx0
        · exact hx1
        · exact hx2.trans hy2.symm
    · 
      have hx_max : max (|x 0|) (|x 1|) = 1 := by
        rcases hx.2 with hx2 | hmax
        · exfalso
          have hb1 := (hBotProps hx.1 hx2).2
          have hle1 : max (|x 0|) (|x 1|) ≤ 1 := max_le (hx.1 0) (hx.1 1)
          change σ = _ at hb1
          linarith
        · exact hmax
      have hy_max : max (|y 0|) (|y 1|) = 1 := by
        rcases hy.2 with hy2 | hmax
        · exfalso
          have hb1 := (hBotProps hy.1 hy2).2
          have hle1 : max (|y 0|) (|y 1|) ≤ 1 := max_le (hy.1 0) (hy.1 1)
          rw [hσ_y] at hb1
          linarith
        · exact hmax
      have hσx := (hWallProps hx.1 hx_max).2
      have hσy := (hWallProps hy.1 hy_max).2
      change σ = (3 + x 2) / 4 at hσx
      rw [hσ_y] at hσy
      have hz_eq : x 2 = y 2 := by linarith
      let z := x 2
      have hz_mem : z ∈ Set.Icc (-1 : ℝ) 1 := (hCubeIcc hx.1 2).1
      obtain ⟨s_x, htx_mem, hpx_eq, hβx_eq⟩ := hWallDecomp hx.1 hx_max
      obtain ⟨s_y, hty_mem, hpy_eq, hβy_eq⟩ := hWallDecomp hy.1 hy_max
      let u_x := θ s_x (t_of s_x x) z
      let u_y := θ s_y (t_of s_y y) z
      have hux_mem : u_x ∈ Set.Icc (-1 : ℝ) 1 :=
        ((hSideProps s_x).2.1 (t_of s_x x) htx_mem z hz_mem).1
      have huy_mem : u_y ∈ Set.Icc (-1 : ℝ) 1 :=
        ((hSideProps s_y).2.1 (t_of s_y y) hty_mem z hz_mem).1
      have hpx_dQ : pbtcCupPerimPt s_x u_x ∈ dQ := hPerimInDQ s_x hux_mem
      have hpy_dQ : pbtcCupPerimPt s_y u_y ∈ dQ := hPerimInDQ s_y huy_mem
      have hΦx_dD : Φ (pbtcCupPerimPt s_x u_x) ∈ dDelta := by
        rw [← hImg_dQ]; exact Set.mem_image_of_mem Φ hpx_dQ
      have hΦy_dD : Φ (pbtcCupPerimPt s_y u_y) ∈ dDelta := by
        rw [← hImg_dQ]; exact Set.mem_image_of_mem Φ hpy_dQ
      have hσ_mem : σ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by linarith, by rw [hσx]; linarith [hz_mem.2]⟩
      have hσ_ne : σ ≠ 0 := by linarith
      have h1σ : (1 - z) / 4 = 1 - σ := by rw [hσx]; dsimp [z]; ring
      have hwx : w = (1 - σ) • b + σ • Φ (pbtcCupPerimPt s_x u_x) := by
        change β x = _
        rw [hβx_eq]
        change ((1 - z) / 4) • b + ((3 + z) / 4) • Φ (pbtcCupPerimPt s_x u_x) = _
        rw [h1σ, ← hσx]
      have hwy : w = (1 - σ) • b + σ • Φ (pbtcCupPerimPt s_y u_y) := by
        rw [show w = β y from hEq, hβy_eq, ← hz_eq]
        change ((1 - z) / 4) • b + ((3 + z) / 4) • Φ (pbtcCupPerimPt s_y u_y) = _
        rw [h1σ, ← hσx]
      have hrec_x := (hP3 hΦx_dD hσ_mem).2.2 hσ_ne
      have hrec_y := (hP3 hΦy_dD hσ_mem).2.2 hσ_ne
      rw [← hwx] at hrec_x
      rw [← hwy] at hrec_y
      have hperim_u : pbtcCupPerimPt s_x u_x = pbtcCupPerimPt s_y u_y :=
        hInj_dQ hpx_dQ hpy_dQ (hrec_x.symm.trans hrec_y)
      have hxy01 : (x 0, x 1) = (y 0, y 1) := by
        rw [hpx_eq, hpy_eq]
        rcases hPerimEqCases s_x s_y hperim_u with ⟨hs_eq, hu_eq⟩ | ⟨hux_pm, huy_pm⟩
        · subst hs_eq
          have hinj := ((hSideProps s_x).2.2.2.2.1 z hz_mem).injOn
          have ht_eq : t_of s_x x = t_of s_x y := hinj htx_mem hty_mem hu_eq
          rw [ht_eq]
        · have htx_eq : t_of s_x x = u_x := by
            rcases hux_pm with h | h
            · rw [h]; exact (hPinInv s_x htx_mem hz_mem).1 h
            · rw [h]; exact (hPinInv s_x htx_mem hz_mem).2 h
          have hty_eq : t_of s_y y = u_y := by
            rcases huy_pm with h | h
            · rw [h]; exact (hPinInv s_y hty_mem hz_mem).1 h
            · rw [h]; exact (hPinInv s_y hty_mem hz_mem).2 h
          rw [htx_eq, hty_eq, hperim_u]
      simp only [Prod.mk.injEq] at hxy01
      ext i; fin_cases i
      · exact hxy01.1
      · exact hxy01.2
      · exact hz_eq

  
  have hmkR3_eval : ∀ (x₀ x₁ x₂ : ℝ),
      (BraidClosure.mkR3 x₀ x₁ x₂) 0 = x₀ ∧
      (BraidClosure.mkR3 x₀ x₁ x₂) 1 = x₁ ∧
      (BraidClosure.mkR3 x₀ x₁ x₂) 2 = x₂ := by
    intro x₀ x₁ x₂
    exact ⟨by simp [BraidClosure.mkR3], by simp [BraidClosure.mkR3], by simp [BraidClosure.mkR3]⟩

  have hImg_cup : β '' U_cup = Delta0 := by
    ext w
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases hx.2 with hx2 | hmax
      · exact (hBotProps hx.1 hx2).1
      · exact (hWallProps hx.1 hmax).1
    · intro hw
      have hσ_mem := hP1 w hw
      let σ := σ_fn w
      rcases eq_or_lt_of_le hσ_mem.1 with hσ0 | hσ_pos
      · 
        have hw_b : w = b := (hP2 w hw).mp hσ0.symm
        let x := BraidClosure.mkR3 0 0 (-1)
        have hx_ev := hmkR3_eval 0 0 (-1)
        have hx_cube : x ∈ closedCube3 1 := by
          intro i; fin_cases i <;> simp [x, BraidClosure.mkR3]
        refine ⟨x, ⟨hx_cube, Or.inl hx_ev.2.2⟩, ?_⟩
        rw [hFaceBot x hx_cube hx_ev.2.2]
        dsimp only
        rw [hx_ev.1, hx_ev.2.1, abs_zero, max_self, if_pos rfl, hw_b]
      · obtain ⟨hz_dD, hrec_w⟩ := hP4 hw hσ_pos
        let z_w := σ⁻¹ • (w - (1 - σ) • b)
        have hz_img : z_w ∈ Φ '' dQ := by rwa [hImg_dQ]
        rcases hz_img with ⟨q, hq_dQ, hΦq⟩
        rcases le_or_gt σ (1 / 2) with hσ_le | hσ_gt
        · 
          let ρ := 2 * σ
          have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
          have hρ_ne : ρ ≠ 0 := ne_of_gt hρ_pos
          have hρ_le1 : ρ ≤ 1 := by dsimp [ρ]; linarith
          let x := BraidClosure.mkR3 (ρ * q.1) (ρ * q.2) (-1)
          have hx_ev := hmkR3_eval (ρ * q.1) (ρ * q.2) (-1)
          have hx_cube : x ∈ closedCube3 1 := by
            intro i; fin_cases i
            · change |x 0| ≤ 1
              rw [hx_ev.1, abs_mul, abs_of_pos hρ_pos]
              nlinarith [hq_dQ.1.1, abs_nonneg q.1]
            · change |x 1| ≤ 1
              rw [hx_ev.2.1, abs_mul, abs_of_pos hρ_pos]
              nlinarith [hq_dQ.1.2, abs_nonneg q.2]
            · change |x 2| ≤ 1
              rw [hx_ev.2.2]; norm_num
          have hx_max : max (|x 0|) (|x 1|) = ρ := by
            rw [hx_ev.1, hx_ev.2.1, abs_mul ρ q.1, abs_mul ρ q.2, abs_of_pos hρ_pos]
            rcases max_choice (|q.1|) (|q.2|) with h1 | h2
            · have hq1 : |q.1| = 1 := by linarith [hq_dQ.2]
              have hle : ρ * |q.2| ≤ ρ * |q.1| :=
                mul_le_mul_of_nonneg_left (by linarith [le_max_right (|q.1|) (|q.2|)])
                  (le_of_lt hρ_pos)
              rw [max_eq_left hle, hq1, mul_one]
            · have hq2 : |q.2| = 1 := by linarith [hq_dQ.2]
              have hle : ρ * |q.1| ≤ ρ * |q.2| :=
                mul_le_mul_of_nonneg_left (by linarith [le_max_left (|q.1|) (|q.2|)])
                  (le_of_lt hρ_pos)
              rw [max_eq_right hle, hq2, mul_one]
          refine ⟨x, ⟨hx_cube, Or.inl hx_ev.2.2⟩, ?_⟩
          rw [hFaceBot x hx_cube hx_ev.2.2]
          dsimp only
          rw [hx_max, if_neg hρ_ne, hx_ev.1, hx_ev.2.1]
          have hq1 : ρ⁻¹ * (ρ * q.1) = q.1 := by field_simp [hρ_ne]
          have hq2 : ρ⁻¹ * (ρ * q.2) = q.2 := by field_simp [hρ_ne]
          have hρ2 : ρ / 2 = σ := by dsimp [ρ]; ring
          rw [hq1, hq2, hρ2, hΦq]
          exact hrec_w
        · 
          have hq_perim : ∃ (s : Fin 4) (u : ℝ),
              u ∈ Set.Icc (-1 : ℝ) 1 ∧ pbtcCupPerimPt s u = q := by
            have hq1_icc : q.1 ∈ Set.Icc (-1 : ℝ) 1 ∧ -q.1 ∈ Set.Icc (-1 : ℝ) 1 := by
              rcases abs_le.mp hq_dQ.1.1 with ⟨hlo, hhi⟩
              exact ⟨⟨hlo, hhi⟩, ⟨by linarith, by linarith⟩⟩
            have hq2_icc : q.2 ∈ Set.Icc (-1 : ℝ) 1 ∧ -q.2 ∈ Set.Icc (-1 : ℝ) 1 := by
              rcases abs_le.mp hq_dQ.1.2 with ⟨hlo, hhi⟩
              exact ⟨⟨hlo, hhi⟩, ⟨by linarith, by linarith⟩⟩
            rcases max_choice (|q.1|) (|q.2|) with hm1 | hm2
            · have habs1 : |q.1| = 1 := by linarith [hq_dQ.2]
              rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs1 with hq1 | hq1
              · exact ⟨0, q.2, hq2_icc.1, by ext <;> simp [pbtcCupPerimPt, hq1]⟩
              · exact ⟨2, -q.2, hq2_icc.2, by ext <;> simp [pbtcCupPerimPt, hq1]⟩
            · have habs2 : |q.2| = 1 := by linarith [hq_dQ.2]
              rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs2 with hq2 | hq2
              · exact ⟨1, -q.1, hq1_icc.2, by ext <;> simp [pbtcCupPerimPt, hq2]⟩
              · exact ⟨3, q.1, hq1_icc.1, by ext <;> simp [pbtcCupPerimPt, hq2]⟩
          obtain ⟨s, u, hu_mem, hsu_q⟩ := hq_perim
          let z_ht : ℝ := 4 * σ - 3
          have hz_icc : z_ht ∈ Set.Icc (-1 : ℝ) 1 :=
            ⟨by dsimp [z_ht]; linarith, by dsimp [z_ht]; linarith [hσ_mem.2]⟩
          obtain ⟨t, ht_mem, hθ_eq⟩ := (hSideProps s).2.2.2.2.2 z_ht hz_icc u hu_mem
          let p := pbtcCupPerimPt s t
          have hp_dQ : p ∈ dQ := hPerimInDQ s ht_mem
          let x := BraidClosure.mkR3 p.1 p.2 z_ht
          have hx_ev := hmkR3_eval p.1 p.2 z_ht
          have hx_cube : x ∈ closedCube3 1 := by
            intro i; fin_cases i
            · change |x 0| ≤ 1; rw [hx_ev.1]; exact hp_dQ.1.1
            · change |x 1| ≤ 1; rw [hx_ev.2.1]; exact hp_dQ.1.2
            · change |x 2| ≤ 1; rw [hx_ev.2.2]; exact abs_le.mpr hz_icc
          have hx_max : max (|x 0|) (|x 1|) = 1 := by
            rw [hx_ev.1, hx_ev.2.1]; exact hp_dQ.2
          refine ⟨x, ⟨hx_cube, Or.inr hx_max⟩, ?_⟩
          have hβx : β x = ((1 - z_ht) / 4) • b +
              ((3 + z_ht) / 4) • Φ (pbtcCupPerimPt s (θ s t z_ht)) := by
            fin_cases s
            · have hx0 : x 0 = 1 := by rw [hx_ev.1]; rfl
              have hx1 : x 1 = t := by rw [hx_ev.2.1]; rfl
              rw [hFaceE x hx_cube hx0, hx1, hx_ev.2.2]; rfl
            · have hx1 : x 1 = 1 := by rw [hx_ev.2.1]; rfl
              have hx0 : -x 0 = t := by rw [hx_ev.1]; change -(-t) = t; ring
              rw [hFaceN x hx_cube hx1, hx0, hx_ev.2.2]; rfl
            · have hx0 : x 0 = -1 := by rw [hx_ev.1]; rfl
              have hx1 : -x 1 = t := by rw [hx_ev.2.1]; change -(-t) = t; ring
              rw [hFaceW x hx_cube hx0, hx1, hx_ev.2.2]; rfl
            · have hx1 : x 1 = -1 := by rw [hx_ev.2.1]; rfl
              have hx0 : x 0 = t := by rw [hx_ev.1]; rfl
              rw [hFaceS x hx_cube hx1, hx0, hx_ev.2.2]; rfl
          have hc1 : (1 - z_ht) / 4 = 1 - σ := by dsimp [z_ht]; ring
          have hc2 : (3 + z_ht) / 4 = σ := by dsimp [z_ht]; ring
          rw [hβx, hθ_eq, hsu_q, hc1, hc2, hΦq]
          exact hrec_w

  
  
  
  have hBdrySplit : closedCube3 1 \ openCube3 1 = F_top ∪ U_cup := by
    rw [← hSixUnion]
    ext x
    simp only [Set.mem_union, F_top, F_bot, F_0, F_1, F_2, F_3, U_cup, Set.mem_setOf_eq]
    constructor
    · rintro (((((⟨hx, h⟩ | ⟨hx, h⟩) | ⟨hx, h⟩) | ⟨hx, h⟩) | ⟨hx, h⟩) | ⟨hx, h⟩)
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, Or.inl h⟩
      · refine Or.inr ⟨hx, Or.inr ?_⟩; rw [h, abs_one]; exact max_eq_left (hx 1)
      · refine Or.inr ⟨hx, Or.inr ?_⟩; rw [h, abs_one]; exact max_eq_right (hx 0)
      · refine Or.inr ⟨hx, Or.inr ?_⟩; rw [h, abs_neg, abs_one]; exact max_eq_left (hx 1)
      · refine Or.inr ⟨hx, Or.inr ?_⟩; rw [h, abs_neg, abs_one]; exact max_eq_right (hx 0)
    · rintro (⟨hx, h2⟩ | ⟨hx, h2 | hmax⟩)
      · left; left; left; left; left; exact ⟨hx, h2⟩
      · left; left; left; left; right; exact ⟨hx, h2⟩
      · rcases max_choice (|x 0|) (|x 1|) with hm0 | hm1
        · rw [hm0] at hmax
          rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hmax with h | h
          · left; left; left; right; exact ⟨hx, h⟩
          · left; right; exact ⟨hx, h⟩
        · rw [hm1] at hmax
          rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hmax with h | h
          · left; left; right; exact ⟨hx, h⟩
          · right; exact ⟨hx, h⟩

  have hImg_top : β '' F_top = surf2Carrier N tris_rem := by
    rw [← hImg_Φ]
    ext w
    constructor
    · rintro ⟨x, ⟨hx_cube, hx2⟩, rfl⟩
      rw [hFaceTop x hx_cube hx2]
      exact ⟨(x 0, x 1), ⟨hx_cube 0, hx_cube 1⟩, rfl⟩
    · rintro ⟨p, hp_sq, rfl⟩
      let x := BraidClosure.mkR3 p.1 p.2 1
      have hx_ev := hmkR3_eval p.1 p.2 1
      have hx_cube : x ∈ closedCube3 1 := by
        intro i; fin_cases i
        · change |x 0| ≤ 1; rw [hx_ev.1]; exact hp_sq.1
        · change |x 1| ≤ 1; rw [hx_ev.2.1]; exact hp_sq.2
        · change |x 2| ≤ 1; rw [hx_ev.2.2]; norm_num
      refine ⟨x, ⟨hx_cube, hx_ev.2.2⟩, ?_⟩
      rw [hFaceTop x hx_cube hx_ev.2.2, hx_ev.1, hx_ev.2.1]

  have hImg_all : β '' (closedCube3 1 \ openCube3 1) = S.carrier := by
    rw [hBdrySplit, Set.image_union, hImg_top, hImg_cup, hCarr_S]

  have hMaps_β : Set.MapsTo β (closedCube3 1 \ openCube3 1) S.carrier := by
    intro x hx
    rw [← hImg_all]
    exact Set.mem_image_of_mem β hx

  
  have hRimPull : ∀ {x : R3}, x ∈ F_top → β x ∈ Delta0 → x ∈ U_cup := by
    intro x hx hβ_in
    have hp_sq : (x 0, x 1) ∈ closedSquare2 1 := ⟨hx.1 0, hx.1 1⟩
    have hΦ_eq : β x = Φ (x 0, x 1) := hFaceTop x hx.1 hx.2
    have hΦ_rem : Φ (x 0, x 1) ∈ surf2Carrier N tris_rem := by
      rw [← hImg_Φ]; exact Set.mem_image_of_mem Φ hp_sq
    have hΦ_bdry : Φ (x 0, x 1) ∈ surf2BdryCarrier N tris_rem := by
      rw [← hInter_rem]
      exact ⟨hΦ_rem, by rwa [← hΦ_eq]⟩
    exact ⟨hx.1, Or.inr ((hBdry_Φ (x 0, x 1) hp_sq).mp hΦ_bdry)⟩

  have hInj_all : Set.InjOn β (closedCube3 1 \ openCube3 1) := by
    rw [hBdrySplit]
    rintro x (hx_top | hx_cup) y (hy_top | hy_cup) hEq
    · have hp_x : (x 0, x 1) ∈ closedSquare2 1 := ⟨hx_top.1 0, hx_top.1 1⟩
      have hp_y : (y 0, y 1) ∈ closedSquare2 1 := ⟨hy_top.1 0, hy_top.1 1⟩
      have hΦ_eq : Φ (x 0, x 1) = Φ (y 0, y 1) := by
        rw [← hFaceTop x hx_top.1 hx_top.2, ← hFaceTop y hy_top.1 hy_top.2, hEq]
      have hxy := hInj_Φ hp_x hp_y hΦ_eq
      simp only [Prod.mk.injEq] at hxy
      ext i; fin_cases i
      · exact hxy.1
      · exact hxy.2
      · exact hx_top.2.trans hy_top.2.symm
    · have hβx_in : β x ∈ Delta0 := by
        rw [hEq, ← hImg_cup]; exact Set.mem_image_of_mem β hy_cup
      exact hInj_cup (hRimPull hx_top hβx_in) hy_cup hEq
    · have hβy_in : β y ∈ Delta0 := by
        rw [← hEq, ← hImg_cup]; exact Set.mem_image_of_mem β hx_cup
      exact hInj_cup hx_cup (hRimPull hy_top hβy_in) hEq
    · exact hInj_cup hx_cup hy_cup hEq

  
  let β_inv : (Fin N → ℝ) → R3 := fun w =>
    if hw : ∃ x ∈ closedCube3 1 \ openCube3 1, β x = w then Classical.choose hw else 0

  have hLeft_inv : ∀ x ∈ closedCube3 1 \ openCube3 1, β_inv (β x) = x := by
    intro x hx
    have hex : ∃ y ∈ closedCube3 1 \ openCube3 1, β y = β x := ⟨x, hx, rfl⟩
    dsimp [β_inv]
    rw [dif_pos hex]
    obtain ⟨hy_mem, hy_eq⟩ := Classical.choose_spec hex
    exact hInj_all hy_mem hx hy_eq

  have hMaps_inv : Set.MapsTo β_inv S.carrier (closedCube3 1 \ openCube3 1) := by
    intro w hw
    have hex : ∃ x ∈ closedCube3 1 \ openCube3 1, β x = w := by
      rwa [← Set.mem_image, hImg_all]
    dsimp [β_inv]
    rw [dif_pos hex]
    exact (Classical.choose_spec hex).1

  have hRight_inv : ∀ w ∈ S.carrier, β (β_inv w) = w := by
    intro w hw
    have hex : ∃ x ∈ closedCube3 1 \ openCube3 1, β x = w := by
      rwa [← Set.mem_image, hImg_all]
    dsimp [β_inv]
    rw [dif_pos hex]
    exact (Classical.choose_spec hex).2

  have hCont_inv : ContinuousOn β_inv S.carrier := by
    rw [continuousOn_iff_isClosed]
    intro F hF
    let K_F : Set R3 := (closedCube3 1 \ openCube3 1) ∩ F
    have hComp_KF : IsCompact K_F := hCompactBdry.inter_right hF
    have hComp_img : IsCompact (β '' K_F) :=
      hComp_KF.image_of_continuousOn (hCont_β.mono Set.inter_subset_left)
    refine ⟨β '' K_F, hComp_img.isClosed, ?_⟩
    ext w
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨hw_F, hw_S⟩
      exact ⟨⟨β_inv w, ⟨hMaps_inv hw_S, hw_F⟩, hRight_inv w hw_S⟩, hw_S⟩
    · rintro ⟨⟨x, ⟨hx_bdry, hx_F⟩, rfl⟩, hw_S⟩
      rw [hLeft_inv x hx_bdry]
      exact ⟨hx_F, hw_S⟩

  exact ⟨β_inv, hCont_β, hCont_inv, hMaps_β, hMaps_inv, hLeft_inv, hRight_inv⟩


theorem pbtc_cube_cone_pa_of_cup_map : ∀ (N : ℕ) (f₀ : Fin N × Fin N × Fin N)
      (sqTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
      (Φ : ℝ × ℝ → (Fin N → ℝ))
      (ts : Fin 4 → List ℝ),
      IsSquareTri2 sqTris →
      IsPBTCValidPerimCuts N f₀ Φ ts →
      ContinuousOn (pbtcCupMap Φ f₀ ts) (closedCube3 1 \ openCube3 1) →
      (∀ T ∈ sqTris, ∃ A : (ℝ × ℝ) →ᵃ[ℝ] (Fin N → ℝ), Set.EqOn Φ A (triHull2D T)) →
      IsZHChartPAOn (closedCube3 1) (pbtcConeMap (pbtcCupMap Φ f₀ ts)) :=
by
  classical
  intro N f₀ sqTris Φ ts hSq hts hCont hAff

  let topFaceTri : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) → R3 × R3 × R3 := fun T =>
    (BraidClosure.mkR3 T.1.1 T.1.2 1,
     BraidClosure.mkR3 T.2.1.1 T.2.1.2 1,
     BraidClosure.mkR3 T.2.2.1 T.2.2.2 1)

  let segFaceTri : Fin 4 → ℝ → ℝ → Fin 3 → R3 × R3 × R3 := fun s t₀ t₁ m =>
    let p₀ := pbtcCupPerimPt s t₀
    let p₁ := pbtcCupPerimPt s t₁
    let S_lo := BraidClosure.mkR3 p₀.1 p₀.2 (-1)
    let E_lo := BraidClosure.mkR3 p₁.1 p₁.2 (-1)
    let E_hi := BraidClosure.mkR3 p₁.1 p₁.2 1
    let S_hi := BraidClosure.mkR3 p₀.1 p₀.2 1
    let O_bot := BraidClosure.mkR3 0 0 (-1)
    match m.val with
    | 0 => (S_lo, E_lo, E_hi)
    | 1 => (S_lo, E_hi, S_hi)
    | _ => (O_bot, E_lo, S_lo)

  let segIndices : List (Fin 4 × ℕ × Fin 3) :=
    (List.finRange 4).flatMap fun s =>
      (List.range ((ts s).length - 1)).flatMap fun k =>
        (List.finRange 3).map fun m => (s, k, m)

  let segTriOf : Fin 4 × ℕ × Fin 3 → R3 × R3 × R3 := fun skm =>
    segFaceTri skm.1 ((ts skm.1).getD skm.2.1 0) ((ts skm.1).getD (skm.2.1 + 1) 0) skm.2.2

  let faceTris : List (R3 × R3 × R3) :=
    sqTris.map topFaceTri ++ segIndices.map segTriOf

  have hR3_ext : ∀ {u v : R3}, u 0 = v 0 → u 1 = v 1 → u 2 = v 2 → u = v := by
    intro u v h0 h1 h2
    ext i
    fin_cases i <;> assumption

  have hInner3 : ∀ u v : R3, inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
    intro u v
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    change v 0 * u 0 + v 1 * u 1 + v 2 * u 2 = u 0 * v 0 + u 1 * v 1 + u 2 * v 2
    ring

  have hBary2D_iff : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (p : ℝ × ℝ),
      p ∈ triHull2D T ↔
        ∃ μ₀ μ₁ μ₂ : ℝ, 0 ≤ μ₀ ∧ 0 ≤ μ₁ ∧ 0 ≤ μ₂ ∧ μ₀ + μ₁ + μ₂ = 1 ∧
          p = μ₀ • T.1 + μ₁ • T.2.1 + μ₂ • T.2.2 := by
    intro T p
    let S : Set (ℝ × ℝ) :=
      {q | ∃ μ₀ μ₁ μ₂ : ℝ, 0 ≤ μ₀ ∧ 0 ≤ μ₁ ∧ 0 ≤ μ₂ ∧ μ₀ + μ₁ + μ₂ = 1 ∧
        q = μ₀ • T.1 + μ₁ • T.2.1 + μ₂ • T.2.2}
    have hSub : triHull2D T ⊆ S := by
      refine convexHull_min ?_ ?_
      · intro q hq
        rcases hq with rfl | rfl | rfl
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · rintro q₁ ⟨α₀, α₁, α₂, hα₀, hα₁, hα₂, hαsum, rfl⟩
               q₂ ⟨β₀, β₁, β₂, hβ₀, hβ₁, hβ₂, hβsum, rfl⟩ a b ha hb hab
        refine ⟨a * α₀ + b * β₀, a * α₁ + b * β₁, a * α₂ + b * β₂,
          add_nonneg (mul_nonneg ha hα₀) (mul_nonneg hb hβ₀),
          add_nonneg (mul_nonneg ha hα₁) (mul_nonneg hb hβ₁),
          add_nonneg (mul_nonneg ha hα₂) (mul_nonneg hb hβ₂), by nlinarith, ?_⟩
        ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;> ring
    constructor
    · exact fun hp => hSub hp
    · rintro ⟨μ₀, μ₁, μ₂, hμ₀, hμ₁, hμ₂, hsum, rfl⟩
      have hC : Convex ℝ (triHull2D T) := convex_convexHull ℝ _
      have hv1 : T.1 ∈ triHull2D T := subset_convexHull ℝ _ (Or.inl rfl)
      have hv2 : T.2.1 ∈ triHull2D T := subset_convexHull ℝ _ (Or.inr (Or.inl rfl))
      have hv3 : T.2.2 ∈ triHull2D T := subset_convexHull ℝ _ (Or.inr (Or.inr rfl))
      by_cases hs : μ₁ + μ₂ = 0
      · have h1 : μ₁ = 0 := by linarith
        have h2 : μ₂ = 0 := by linarith
        have h0 : μ₀ = 1 := by linarith
        rw [h0, h1, h2]
        simpa using hv1
      · have hs_pos : 0 < μ₁ + μ₂ := lt_of_le_of_ne (add_nonneg hμ₁ hμ₂) (Ne.symm hs)
        have hs_ne : μ₁ + μ₂ ≠ 0 := ne_of_gt hs_pos
        have h23 : (μ₁ / (μ₁ + μ₂)) • T.2.1 + (μ₂ / (μ₁ + μ₂)) • T.2.2 ∈ triHull2D T :=
          hC hv2 hv3 (div_nonneg hμ₁ (le_of_lt hs_pos)) (div_nonneg hμ₂ (le_of_lt hs_pos))
            (by field_simp [hs_ne])
        have h123 := hC hv1 h23 hμ₀ (le_of_lt hs_pos) (by linarith)
        have hEq : μ₀ • T.1 + (μ₁ + μ₂) • ((μ₁ / (μ₁ + μ₂)) • T.2.1 + (μ₂ / (μ₁ + μ₂)) • T.2.2) =
            μ₀ • T.1 + μ₁ • T.2.1 + μ₂ • T.2.2 := by
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hs_ne, mul_div_cancel₀ _ hs_ne, add_assoc]
        rwa [hEq] at h123

  have hTsMono : ∀ (s : Fin 4) {i j : ℕ} (hij : i < j) (hj : j < (ts s).length),
      (ts s)[i]'(Nat.lt_trans hij hj) < (ts s)[j]'hj := by
    intro s i j hij hj
    induction j with
    | zero => omega
    | succ j' ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt | rfl
      · exact lt_trans (ih hlt (Nat.lt_of_succ_lt hj)) ((hts s).2.2.2.1 j' hj)
      · exact (hts s).2.2.2.1 i hj

  have hTsLeMono : ∀ (s : Fin 4) {i j : ℕ} (hij : i ≤ j) (hj : j < (ts s).length),
      (ts s)[i]'(Nat.lt_of_le_of_lt hij hj) ≤ (ts s)[j]'hj := by
    intro s i j hij hj
    rcases lt_or_eq_of_le hij with hlt | rfl
    · exact le_of_lt (hTsMono s hlt hj)
    · exact le_rfl

  have hTsBounds : ∀ (s : Fin 4) (k : ℕ) (hk : k < (ts s).length),
      -1 ≤ (ts s)[k]'hk ∧ (ts s)[k]'hk ≤ 1 := by
    intro s k hk
    have hlen : 2 ≤ (ts s).length := (hts s).1
    have h0 : 0 < (ts s).length := by omega
    have hL : (ts s).length - 1 < (ts s).length := by omega
    have hleL : k ≤ (ts s).length - 1 := by omega
    have hlo : -1 ≤ (ts s)[k]'hk := by
      rw [← (hts s).2.1 h0]
      exact hTsLeMono s (Nat.zero_le k) hk
    have hhi : (ts s)[k]'hk ≤ 1 := by
      rw [← (hts s).2.2.1 hL]
      exact hTsLeMono s hleL hL
    exact ⟨hlo, hhi⟩

  have hTsCover : ∀ (s : Fin 4) (t : ℝ), t ∈ Set.Icc (-1 : ℝ) 1 →
      ∃ (k : ℕ) (hk : k + 1 < (ts s).length),
        (ts s)[k]'(Nat.lt_of_succ_lt hk) ≤ t ∧ t ≤ (ts s)[k + 1]'hk := by
    intro s t ht
    have hAux : ∀ (n : ℕ) (hn1 : 1 ≤ n) (hnL : n < (ts s).length),
        (ts s)[0]'(by omega) ≤ t → t ≤ (ts s)[n]'hnL →
        ∃ (k : ℕ) (hk : k < n),
          (ts s)[k]'(by omega) ≤ t ∧ t ≤ (ts s)[k + 1]'(by omega) := by
      intro n
      induction n with
      | zero => intro hn1; omega
      | succ m ih =>
        intro hm1 hmL ht0 htm1
        by_cases hm0 : m = 0
        · subst hm0
          exact ⟨0, by omega, ht0, htm1⟩
        · have hm_ge1 : 1 ≤ m := by omega
          have hm_lt : m < (ts s).length := Nat.lt_of_succ_lt hmL
          by_cases hle_m : t ≤ (ts s)[m]'hm_lt
          · obtain ⟨k, hk, hk_lo, hk_hi⟩ := ih hm_ge1 hm_lt ht0 hle_m
            exact ⟨k, by omega, hk_lo, hk_hi⟩
          · exact ⟨m, by omega, le_of_lt (not_le.mp hle_m), htm1⟩
    have hlen : 2 ≤ (ts s).length := (hts s).1
    have h0 : 0 < (ts s).length := by omega
    have hL : (ts s).length - 1 < (ts s).length := by omega
    have ht0 : (ts s)[0]'h0 ≤ t := by rw [(hts s).2.1 h0]; exact ht.1
    have htL : t ≤ (ts s)[(ts s).length - 1]'hL := by rw [(hts s).2.2.1 hL]; exact ht.2
    obtain ⟨k, hk, hk_lo, hk_hi⟩ := hAux ((ts s).length - 1) (by omega) hL ht0 htL
    exact ⟨k, by omega, hk_lo, hk_hi⟩

  have hPerim0 : ∀ {h : 0 < 4} (t : ℝ), pbtcCupPerimPt ⟨0, h⟩ t = (1, t) := fun _ => rfl
  have hPerim1 : ∀ {h : 1 < 4} (t : ℝ), pbtcCupPerimPt ⟨1, h⟩ t = (-t, 1) := fun _ => rfl
  have hPerim2 : ∀ {h : 2 < 4} (t : ℝ), pbtcCupPerimPt ⟨2, h⟩ t = (-1, -t) := fun _ => rfl
  have hPerim3 : ∀ {h : 3 < 4} (t : ℝ), pbtcCupPerimPt ⟨3, h⟩ t = (t, -1) := fun _ => rfl

  have hPerimAffine : ∀ (s : Fin 4) (a b α : ℝ),
      (1 - α) • pbtcCupPerimPt s a + α • pbtcCupPerimPt s b =
        pbtcCupPerimPt s ((1 - α) * a + α * b) := by
    intro s a b α
    fin_cases s <;> ext <;> simp [pbtcCupPerimPt] <;> ring

  
  
  
  have hConeEngine :
      faceTris ≠ [] →
      (∀ P ∈ faceTris,
        0 < det3Vec P.1 P.2.1 P.2.2 ∧
        P.1 ∈ closedCube3 1 ∧ P.2.1 ∈ closedCube3 1 ∧ P.2.2 ∈ closedCube3 1 ∧
        ∃ (j : Fin 3) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧ P.1 j = σ ∧ P.2.1 j = σ ∧ P.2.2 j = σ) →
      (∀ y ∈ closedCube3 1 \ openCube3 1,
        ∃ P ∈ faceTris, ∃ μ₀ μ₁ μ₂ : ℝ,
          0 ≤ μ₀ ∧ 0 ≤ μ₁ ∧ 0 ≤ μ₂ ∧ μ₀ + μ₁ + μ₂ = 1 ∧
          y = μ₀ • P.1 + μ₁ • P.2.1 + μ₂ • P.2.2) →
      (∀ i j : Fin faceTris.length, i ≠ j →
        ∀ μ₀ μ₁ μ₂ ν₀ ν₁ ν₂ : ℝ,
          0 < μ₀ → 0 < μ₁ → 0 < μ₂ → μ₀ + μ₁ + μ₂ = 1 →
          0 < ν₀ → 0 < ν₁ → 0 < ν₂ → ν₀ + ν₁ + ν₂ = 1 →
          let P := faceTris[i.val]'i.isLt
          let Q := faceTris[j.val]'j.isLt
          μ₀ • P.1 + μ₁ • P.2.1 + μ₂ • P.2.2 ≠ ν₀ • Q.1 + ν₁ • Q.2.1 + ν₂ • Q.2.2) →
      (∀ P ∈ faceTris, ∀ μ₀ μ₁ μ₂ : ℝ,
        0 ≤ μ₀ → 0 ≤ μ₁ → 0 ≤ μ₂ → μ₀ + μ₁ + μ₂ = 1 →
        pbtcCupMap Φ f₀ ts (μ₀ • P.1 + μ₁ • P.2.1 + μ₂ • P.2.2) =
          μ₀ • pbtcCupMap Φ f₀ ts P.1 + μ₁ • pbtcCupMap Φ f₀ ts P.2.1 +
            μ₂ • pbtcCupMap Φ f₀ ts P.2.2) →
      IsZHChartPAOn (closedCube3 1) (pbtcConeMap (pbtcCupMap Φ f₀ ts)) := by
    intro hNe hFaces hCov hDisj hBaryAff
    set β : R3 → (Fin N → ℝ) := pbtcCupMap Φ f₀ ts
    let supNorm3 : R3 → ℝ := fun x => max (|x 0|) (max (|x 1|) (|x 2|))
    have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
      fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
    have hCont_sup : Continuous supNorm3 :=
      (hCont_coord 0).abs.max ((hCont_coord 1).abs.max (hCont_coord 2).abs)
    have hCoord_le_sup : ∀ (x : R3) (i : Fin 3), |x i| ≤ supNorm3 x := by
      intro x i
      fin_cases i
      · exact le_max_left _ _
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
      · exact le_trans (le_max_right _ _) (le_max_right _ _)
    have hSup_nonneg : ∀ x : R3, 0 ≤ supNorm3 x :=
      fun x => le_trans (abs_nonneg _) (hCoord_le_sup x 0)
    have hSup_le_norm : ∀ x : R3, supNorm3 x ≤ ‖x‖ := by
      intro x
      have hc : ∀ i : Fin 3, |x i| ≤ ‖x‖ := fun i => by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
      exact max_le (hc 0) (max_le (hc 1) (hc 2))
    have hClosed_sup : ∀ x : R3, x ∈ closedCube3 1 ↔ supNorm3 x ≤ 1 := by
      intro x
      simp only [closedCube3, supNorm3, Set.mem_setOf_eq, max_le_iff]
      exact ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i => by fin_cases i <;> assumption⟩
    have hOpen_sup : ∀ x : R3, x ∈ openCube3 1 ↔ supNorm3 x < 1 := by
      intro x
      simp only [openCube3, supNorm3, Set.mem_setOf_eq, max_lt_iff]
      exact ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i => by fin_cases i <;> assumption⟩
    have hBdry_sup : ∀ x : R3, x ∈ closedCube3 1 \ openCube3 1 ↔ supNorm3 x = 1 := by
      intro x
      rw [Set.mem_diff, hClosed_sup, hOpen_sup, not_lt]
      exact ⟨fun ⟨h1, h2⟩ => le_antisymm h1 h2, fun h => ⟨le_of_eq h, ge_of_eq h⟩⟩
    have hSup_smul : ∀ (c : ℝ) (x : R3), 0 ≤ c → supNorm3 (c • x) = c * supNorm3 x := by
      intro c x hc
      dsimp only [supNorm3]
      simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc,
        ← mul_max_of_nonneg _ _ hc]

    have hFaceSup : ∀ P ∈ faceTris, ∀ b₁ b₂ b₃ : ℝ,
        0 ≤ b₁ → 0 ≤ b₂ → 0 ≤ b₃ →
        supNorm3 (b₁ • P.1 + b₂ • P.2.1 + b₃ • P.2.2) = b₁ + b₂ + b₃ := by
      intro P hP b₁ b₂ b₃ hb₁ hb₂ hb₃
      obtain ⟨_, hP0, hP1, hP2, j, σ, hσ, hj0, hj1, hj2⟩ := hFaces P hP
      set x : R3 := b₁ • P.1 + b₂ • P.2.1 + b₃ • P.2.2
      apply le_antisymm
      · have hk_le : ∀ k : Fin 3, |x k| ≤ b₁ + b₂ + b₃ := by
          intro k
          change |b₁ * P.1 k + b₂ * P.2.1 k + b₃ * P.2.2 k| ≤ b₁ + b₂ + b₃
          have h0 : |P.1 k| ≤ 1 := hP0 k
          have h1 : |P.2.1 k| ≤ 1 := hP1 k
          have h2 : |P.2.2 k| ≤ 1 := hP2 k
          calc |b₁ * P.1 k + b₂ * P.2.1 k + b₃ * P.2.2 k|
              ≤ |b₁ * P.1 k + b₂ * P.2.1 k| + |b₃ * P.2.2 k| := abs_add_le _ _
            _ ≤ |b₁ * P.1 k| + |b₂ * P.2.1 k| + |b₃ * P.2.2 k| :=
                add_le_add (abs_add_le _ _) le_rfl
            _ = b₁ * |P.1 k| + b₂ * |P.2.1 k| + b₃ * |P.2.2 k| := by
                rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hb₁, abs_of_nonneg hb₂, abs_of_nonneg hb₃]
            _ ≤ b₁ * 1 + b₂ * 1 + b₃ * 1 :=
                add_le_add (add_le_add (mul_le_mul_of_nonneg_left h0 hb₁)
                  (mul_le_mul_of_nonneg_left h1 hb₂)) (mul_le_mul_of_nonneg_left h2 hb₃)
            _ = b₁ + b₂ + b₃ := by ring
        exact max_le (hk_le 0) (max_le (hk_le 1) (hk_le 2))
      · have hx_j : x j = (b₁ + b₂ + b₃) * σ := by
          change b₁ * P.1 j + b₂ * P.2.1 j + b₃ * P.2.2 j = (b₁ + b₂ + b₃) * σ
          rw [hj0, hj1, hj2]; ring
        have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
        have habs_j : |x j| = b₁ + b₂ + b₃ := by
          rw [hx_j, abs_mul, abs_of_nonneg (by linarith), hσ_abs, mul_one]
        rw [← habs_j]
        exact hCoord_le_sup x j

    have hOriginTet : ∀ (P : R3 × R3 × R3), 0 < det3Vec P.1 P.2.1 P.2.2 →
        let τ : Tet3 := (0, P.1, P.2.1, P.2.2)
        tetDet τ = det3Vec P.1 P.2.1 P.2.2 ∧
        (∀ x : R3, x = tetBary1 τ x • P.1 + tetBary2 τ x • P.2.1 + tetBary3 τ x • P.2.2) ∧
        (∀ c₁ c₂ c₃ : ℝ,
          let x := c₁ • P.1 + c₂ • P.2.1 + c₃ • P.2.2
          tetBary1 τ x = c₁ ∧ tetBary2 τ x = c₂ ∧ tetBary3 τ x = c₃) ∧
        (∀ x : R3, x ∈ polyCellSet (tetCell τ) ↔
          0 ≤ tetBary1 τ x ∧ 0 ≤ tetBary2 τ x ∧ 0 ≤ tetBary3 τ x ∧
          tetBary1 τ x + tetBary2 τ x + tetBary3 τ x ≤ 1) ∧
        (∀ x : R3, x ∈ interior (polyCellSet (tetCell τ)) ↔
          0 < tetBary1 τ x ∧ 0 < tetBary2 τ x ∧ 0 < tetBary3 τ x ∧
          tetBary1 τ x + tetBary2 τ x + tetBary3 τ x < 1) := by
      intro P hD τ
      have hDet : tetDet τ = det3Vec P.1 P.2.1 P.2.2 := by
        dsimp only [τ, tetDet]; simp only [sub_zero]
      have hD_ne : tetDet τ ≠ 0 := ne_of_gt (hDet ▸ hD)
      have hD_pos : 0 < tetDet τ := hDet ▸ hD
      have hn1 : ∀ x : R3, inner ℝ (tetNormal1 τ) x = det3Vec x P.2.1 P.2.2 := by
        intro x
        dsimp only [τ, tetNormal1]
        simp only [sub_zero]
        rw [hInner3]
        dsimp only [crossR3, BraidClosure.mkR3, det3Vec]
        change (P.2.1 1 * P.2.2 2 - P.2.1 2 * P.2.2 1) * x 0 +
          (P.2.1 2 * P.2.2 0 - P.2.1 0 * P.2.2 2) * x 1 +
          (P.2.1 0 * P.2.2 1 - P.2.1 1 * P.2.2 0) * x 2 = _
        ring
      have hn2 : ∀ x : R3, inner ℝ (tetNormal2 τ) x = det3Vec P.1 x P.2.2 := by
        intro x
        dsimp only [τ, tetNormal2]
        simp only [sub_zero]
        rw [hInner3]
        dsimp only [crossR3, BraidClosure.mkR3, det3Vec]
        change (P.2.2 1 * P.1 2 - P.2.2 2 * P.1 1) * x 0 +
          (P.2.2 2 * P.1 0 - P.2.2 0 * P.1 2) * x 1 +
          (P.2.2 0 * P.1 1 - P.2.2 1 * P.1 0) * x 2 = _
        ring
      have hn3 : ∀ x : R3, inner ℝ (tetNormal3 τ) x = det3Vec P.1 P.2.1 x := by
        intro x
        dsimp only [τ, tetNormal3]
        simp only [sub_zero]
        rw [hInner3]
        dsimp only [crossR3, BraidClosure.mkR3, det3Vec]
        change (P.1 1 * P.2.1 2 - P.1 2 * P.2.1 1) * x 0 +
          (P.1 2 * P.2.1 0 - P.1 0 * P.2.1 2) * x 1 +
          (P.1 0 * P.2.1 1 - P.1 1 * P.2.1 0) * x 2 = _
        ring
      have hRecon : ∀ x : R3, x = tetBary1 τ x • P.1 + tetBary2 τ x • P.2.1 + tetBary3 τ x • P.2.2 := by
        intro x
        have hSub0 : x - τ.1 = x := sub_zero x
        apply hR3_ext <;> {
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            tetBary1, tetBary2, tetBary3, hSub0, hn1, hn2, hn3, hDet]
          have hNe' : det3Vec P.1 P.2.1 P.2.2 ≠ 0 := ne_of_gt hD
          field_simp [hNe']
          dsimp only [det3Vec]
          ring
        }
      have hDual : ∀ c₁ c₂ c₃ : ℝ,
          let x := c₁ • P.1 + c₂ • P.2.1 + c₃ • P.2.2
          tetBary1 τ x = c₁ ∧ tetBary2 τ x = c₂ ∧ tetBary3 τ x = c₃ := by
        intro c₁ c₂ c₃ x
        have hSub0 : x - τ.1 = x := sub_zero x
        have hNe' : det3Vec P.1 P.2.1 P.2.2 ≠ 0 := ne_of_gt hD
        refine ⟨?_, ?_, ?_⟩
        · simp only [tetBary1, hSub0, hn1, hDet]
          field_simp [hNe']
          dsimp only [x, det3Vec]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        · simp only [tetBary2, hSub0, hn2, hDet]
          field_simp [hNe']
          dsimp only [x, det3Vec]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        · simp only [tetBary3, hSub0, hn3, hDet]
          field_simp [hNe']
          dsimp only [x, det3Vec]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          ring
      have hCell : ∀ x : R3, x ∈ polyCellSet (tetCell τ) ↔
          0 ≤ tetBary1 τ x ∧ 0 ≤ tetBary2 τ x ∧ 0 ≤ tetBary3 τ x ∧
          tetBary1 τ x + tetBary2 τ x + tetBary3 τ x ≤ 1 := by
        intro x
        have hτ1 : τ.1 = 0 := rfl
        simp only [polyCellSet, tetCell, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, hτ1, inner_zero_right, zero_add, inner_neg_left,
          tetNormal0, inner_add_left, Set.mem_setOf_eq,
          tetBary1, tetBary2, tetBary3, sub_zero]
        constructor
        · rintro ⟨h1, h2, h3, h0⟩
          refine ⟨div_nonneg (by linarith) (le_of_lt hD_pos),
            div_nonneg (by linarith) (le_of_lt hD_pos),
            div_nonneg (by linarith) (le_of_lt hD_pos), ?_⟩
          rw [← add_div, ← add_div, div_le_one hD_pos]
          exact h0
        · rintro ⟨hb1, hb2, hb3, hbsum⟩
          have hi1 : 0 ≤ inner ℝ (tetNormal1 τ) x := (div_nonneg_iff.mp hb1).resolve_right
            (fun h => absurd h.2 (not_le_of_gt hD_pos)) |>.1
          have hi2 : 0 ≤ inner ℝ (tetNormal2 τ) x := (div_nonneg_iff.mp hb2).resolve_right
            (fun h => absurd h.2 (not_le_of_gt hD_pos)) |>.1
          have hi3 : 0 ≤ inner ℝ (tetNormal3 τ) x := (div_nonneg_iff.mp hb3).resolve_right
            (fun h => absurd h.2 (not_le_of_gt hD_pos)) |>.1
          rw [← add_div, ← add_div, div_le_one hD_pos] at hbsum
          exact ⟨by linarith, by linarith, by linarith, hbsum⟩
      have hInt : ∀ x : R3, x ∈ interior (polyCellSet (tetCell τ)) ↔
          0 < tetBary1 τ x ∧ 0 < tetBary2 τ x ∧ 0 < tetBary3 τ x ∧
          tetBary1 τ x + tetBary2 τ x + tetBary3 τ x < 1 := by
        let U : Set R3 := {x : R3 |
          0 < tetBary1 τ x ∧ 0 < tetBary2 τ x ∧ 0 < tetBary3 τ x ∧
          tetBary1 τ x + tetBary2 τ x + tetBary3 τ x < 1}
        have hCont1 : Continuous (tetBary1 τ) :=
          (continuous_const.inner (continuous_id.sub continuous_const)).div_const _
        have hCont2 : Continuous (tetBary2 τ) :=
          (continuous_const.inner (continuous_id.sub continuous_const)).div_const _
        have hCont3 : Continuous (tetBary3 τ) :=
          (continuous_const.inner (continuous_id.sub continuous_const)).div_const _
        have hOpenU : IsOpen U :=
          (isOpen_lt continuous_const hCont1).inter
            ((isOpen_lt continuous_const hCont2).inter
              ((isOpen_lt continuous_const hCont3).inter
                (isOpen_lt ((hCont1.add hCont2).add hCont3) continuous_const)))
        have hUSub : U ⊆ interior (polyCellSet (tetCell τ)) :=
          interior_maximal (fun x hx => (hCell x).mpr
            ⟨le_of_lt hx.1, le_of_lt hx.2.1, le_of_lt hx.2.2.1, le_of_lt hx.2.2.2⟩) hOpenU
        intro x
        constructor
        · intro hx
          obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
          set B : ℝ := ‖P.1‖ + ‖P.2.1‖ + ‖P.2.2‖ + 1
          have hB_pos : 0 < B := by
            dsimp only [B]; linarith [norm_nonneg P.1, norm_nonneg P.2.1, norm_nonneg P.2.2]
          let δ : ℝ := ε / (2 * B)
          have hδ_pos : 0 < δ := div_pos hε (by linarith)
          have hδB : δ * B = ε / 2 := by
            dsimp only [δ]
            have h2B : 2 * B ≠ 0 := ne_of_gt (by linarith)
            field_simp [h2B]
          set b₁ := tetBary1 τ x
          set b₂ := tetBary2 τ x
          set b₃ := tetBary3 τ x
          have hx_eq : x = b₁ • P.1 + b₂ • P.2.1 + b₃ • P.2.2 := hRecon x
          have hPert1 : x - δ • P.1 ∈ polyCellSet (tetCell τ) := by
            apply interior_subset; apply hBall
            rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg,
              norm_smul, Real.norm_of_nonneg (le_of_lt hδ_pos)]
            have hle : δ * ‖P.1‖ ≤ δ * B :=
              mul_le_mul_of_nonneg_left (by dsimp only [B]; linarith [norm_nonneg P.2.1, norm_nonneg P.2.2])
                (le_of_lt hδ_pos)
            linarith
          have hPert2 : x - δ • P.2.1 ∈ polyCellSet (tetCell τ) := by
            apply interior_subset; apply hBall
            rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg,
              norm_smul, Real.norm_of_nonneg (le_of_lt hδ_pos)]
            have hle : δ * ‖P.2.1‖ ≤ δ * B :=
              mul_le_mul_of_nonneg_left (by dsimp only [B]; linarith [norm_nonneg P.1, norm_nonneg P.2.2])
                (le_of_lt hδ_pos)
            linarith
          have hPert3 : x - δ • P.2.2 ∈ polyCellSet (tetCell τ) := by
            apply interior_subset; apply hBall
            rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg,
              norm_smul, Real.norm_of_nonneg (le_of_lt hδ_pos)]
            have hle : δ * ‖P.2.2‖ ≤ δ * B :=
              mul_le_mul_of_nonneg_left (by dsimp only [B]; linarith [norm_nonneg P.1, norm_nonneg P.2.1])
                (le_of_lt hδ_pos)
            linarith
          have hPert4 : x + (δ / 3) • (P.1 + P.2.1 + P.2.2) ∈ polyCellSet (tetCell τ) := by
            apply interior_subset; apply hBall
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left,
              norm_smul, Real.norm_of_nonneg (by linarith)]
            have htri : ‖P.1 + P.2.1 + P.2.2‖ ≤ B := by
              calc ‖P.1 + P.2.1 + P.2.2‖
                  ≤ ‖P.1 + P.2.1‖ + ‖P.2.2‖ := norm_add_le _ _
                _ ≤ ‖P.1‖ + ‖P.2.1‖ + ‖P.2.2‖ := add_le_add (norm_add_le _ _) le_rfl
                _ ≤ B := by dsimp only [B]; linarith
            have hle : (δ / 3) * ‖P.1 + P.2.1 + P.2.2‖ ≤ (δ / 3) * B :=
              mul_le_mul_of_nonneg_left htri (by linarith)
            linarith
          have heq1 : x - δ • P.1 = (b₁ - δ) • P.1 + b₂ • P.2.1 + b₃ • P.2.2 := by
            conv_lhs => rw [hx_eq]
            rw [sub_smul]; abel
          have heq2 : x - δ • P.2.1 = b₁ • P.1 + (b₂ - δ) • P.2.1 + b₃ • P.2.2 := by
            conv_lhs => rw [hx_eq]
            rw [sub_smul]; abel
          have heq3 : x - δ • P.2.2 = b₁ • P.1 + b₂ • P.2.1 + (b₃ - δ) • P.2.2 := by
            conv_lhs => rw [hx_eq]
            rw [sub_smul]; abel
          have heq4 : x + (δ / 3) • (P.1 + P.2.1 + P.2.2) =
              (b₁ + δ / 3) • P.1 + (b₂ + δ / 3) • P.2.1 + (b₃ + δ / 3) • P.2.2 := by
            conv_lhs => rw [hx_eq]
            simp only [add_smul, smul_add]; abel
          have hc1 := ((hCell _).mp hPert1).1
          rw [heq1, (hDual (b₁ - δ) b₂ b₃).1] at hc1
          have hc2 := ((hCell _).mp hPert2).2.1
          rw [heq2, (hDual b₁ (b₂ - δ) b₃).2.1] at hc2
          have hc3 := ((hCell _).mp hPert3).2.2.1
          rw [heq3, (hDual b₁ b₂ (b₃ - δ)).2.2] at hc3
          have hc4 := ((hCell _).mp hPert4).2.2.2
          rw [heq4, (hDual (b₁ + δ / 3) (b₂ + δ / 3) (b₃ + δ / 3)).1,
            (hDual (b₁ + δ / 3) (b₂ + δ / 3) (b₃ + δ / 3)).2.1,
            (hDual (b₁ + δ / 3) (b₂ + δ / 3) (b₃ + δ / 3)).2.2] at hc4
          exact ⟨by linarith, by linarith, by linarith, by linarith⟩
        · exact fun hxU => hUSub hxU
      exact ⟨hDet, hRecon, hDual, hCell, hInt⟩

    
    let e_last : Fin (N + 1) → ℝ := Pi.single (Fin.last N) 1
    have hCont_lift : Continuous (@pbtcLiftZero N) := by
      refine continuous_pi fun i => ?_
      dsimp only [pbtcLiftZero]
      split_ifs with hi
      · exact continuous_apply (⟨i.val, hi⟩ : Fin N)
      · exact continuous_const
    have hLift_add : ∀ u v : Fin N → ℝ, pbtcLiftZero (u + v) = pbtcLiftZero u + pbtcLiftZero v := by
      intro u v; ext i; dsimp only [pbtcLiftZero, Pi.add_apply]; split_ifs <;> ring
    have hLift_smul : ∀ (c : ℝ) (u : Fin N → ℝ), pbtcLiftZero (c • u) = c • pbtcLiftZero u := by
      intro c u; ext i; dsimp only [pbtcLiftZero, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

    have hClosedCube1 : IsClosed (closedCube3 1) := by
      have hEq : closedCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 1} := by
        ext x; simp [closedCube3]
      rw [hEq]
      exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
    have hOpenCube1 : IsOpen (openCube3 1) := by
      have hEq : openCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| < 1} := by
        ext x; simp [openCube3]
      rw [hEq]
      exact isOpen_iInter_of_finite fun i => isOpen_lt (hCont_coord i).abs continuous_const
    have hCompactCube1 : IsCompact (closedCube3 1) := by
      refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) hClosedCube1 ?_
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ 1 := by
        intro i; have hi := hx i; have h0 := abs_nonneg (x i); nlinarith
      have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
      rw [Fin.sum_univ_three] at hnorm_sq
      have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
      have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
      have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
      have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
      have hnn := norm_nonneg x
      nlinarith
    have hCompactBdry : IsCompact (closedCube3 1 \ openCube3 1) :=
      hCompactCube1.diff hOpenCube1
    have hCont_diff : ContinuousOn (fun y : R3 => pbtcLiftZero (β y) - e_last)
        (closedCube3 1 \ openCube3 1) :=
      (hCont_lift.comp_continuousOn hCont).sub continuousOn_const
    obtain ⟨M_bd, hM_bd⟩ := hCompactBdry.exists_bound_of_continuousOn hCont_diff
    let M' : ℝ := max M_bd 1
    have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hM'_ge : M_bd ≤ M' := le_max_left _ _

    have hCont_cone : Continuous (pbtcConeMap β) := by
      rw [continuous_iff_continuousAt]
      intro x₀
      by_cases hr₀ : supNorm3 x₀ = 0
      · have hx₀_zero : x₀ = 0 := by
          ext i
          exact abs_eq_zero.mp (le_antisymm (le_trans (hCoord_le_sup x₀ i) (le_of_eq hr₀))
            (abs_nonneg _))
        subst hx₀_zero
        rw [Metric.continuousAt_iff]
        intro ε hε
        have hCone0 : pbtcConeMap β 0 = e_last := by
          dsimp only [pbtcConeMap, e_last]
          rw [if_pos hr₀]
        rw [hCone0]
        refine ⟨ε / M', div_pos hε hM'_pos, ?_⟩
        intro x hx
        rw [dist_zero_right] at hx
        rw [dist_eq_norm]
        set r := supNorm3 x
        have hr_nn : 0 ≤ r := hSup_nonneg x
        have hr_lt : r < ε / M' := lt_of_le_of_lt (hSup_le_norm x) hx
        by_cases hr0 : r = 0
        · have hCx : pbtcConeMap β x = e_last := by
            dsimp only [pbtcConeMap, e_last]; exact if_pos hr0
          rw [hCx, sub_self, norm_zero]
          exact hε
        · have hr_pos : 0 < r := lt_of_le_of_ne hr_nn (Ne.symm hr0)
          have hy_bdry : r⁻¹ • x ∈ closedCube3 1 \ openCube3 1 := by
            rw [hBdry_sup, hSup_smul _ _ (inv_nonneg.mpr hr_nn), inv_mul_cancel₀ (ne_of_gt hr_pos)]
          have hCx : pbtcConeMap β x - e_last = r • (pbtcLiftZero (β (r⁻¹ • x)) - e_last) := by
            dsimp only [pbtcConeMap, e_last]
            rw [if_neg hr0, sub_smul, one_smul, smul_sub]
            abel
          rw [hCx, norm_smul, Real.norm_of_nonneg hr_nn]
          have hbd_y : ‖pbtcLiftZero (β (r⁻¹ • x)) - e_last‖ ≤ M' :=
            le_trans (hM_bd _ hy_bdry) hM'_ge
          have h1 : r * ‖pbtcLiftZero (β (r⁻¹ • x)) - e_last‖ ≤ r * M' :=
            mul_le_mul_of_nonneg_left hbd_y hr_nn
          have h2 : r * M' < (ε / M') * M' := mul_lt_mul_of_pos_right hr_lt hM'_pos
          rw [div_mul_cancel₀ _ (ne_of_gt hM'_pos)] at h2
          exact lt_of_le_of_lt h1 h2
      · have hr₀_pos : 0 < supNorm3 x₀ := lt_of_le_of_ne (hSup_nonneg x₀) (Ne.symm hr₀)
        let V : Set R3 := {x : R3 | 0 < supNorm3 x}
        have hOpenV : IsOpen V := isOpen_lt continuous_const hCont_sup
        have hCont_rad : ContinuousOn (fun x : R3 => (supNorm3 x)⁻¹ • x) V :=
          (hCont_sup.continuousOn.inv₀ (fun _ hx => ne_of_gt hx)).smul continuousOn_id
        have hMaps_rad : Set.MapsTo (fun x : R3 => (supNorm3 x)⁻¹ • x) V
            (closedCube3 1 \ openCube3 1) := by
          intro x hx
          rw [hBdry_sup, hSup_smul _ _ (inv_nonneg.mpr (le_of_lt hx)),
            inv_mul_cancel₀ (ne_of_gt hx)]
        let f_pos : R3 → (Fin (N + 1) → ℝ) := fun x =>
          (1 - supNorm3 x) • e_last + (supNorm3 x) • pbtcLiftZero (β ((supNorm3 x)⁻¹ • x))
        have hCont_fpos : ContinuousOn f_pos V :=
          ((continuousOn_const.sub hCont_sup.continuousOn).smul continuousOn_const).add
            (hCont_sup.continuousOn.smul (hCont_lift.comp_continuousOn (hCont.comp hCont_rad hMaps_rad)))
        have hEqV : Set.EqOn (pbtcConeMap β) f_pos V := by
          intro x hx
          dsimp only [pbtcConeMap, f_pos, e_last]
          exact if_neg (ne_of_gt hx)
        exact (hCont_fpos.congr hEqV).continuousAt (hOpenV.mem_nhds hr₀_pos)

    let cellOf : R3 × R3 × R3 → PolyCell3 := fun P => tetCell (0, P.1, P.2.1, P.2.2)
    let cells : List PolyCell3 := faceTris.map cellOf
    refine ⟨hCont_cone.continuousOn, cells, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro H hH
      rcases List.mem_map.mp hH with ⟨P, hP, rfl⟩
      obtain ⟨_, _, hDual, _, hInt⟩ := hOriginTet P (hFaces P hP).1
      let xc : R3 := (1 / 4 : ℝ) • P.1 + (1 / 4 : ℝ) • P.2.1 + (1 / 4 : ℝ) • P.2.2
      obtain ⟨hb1, hb2, hb3⟩ := hDual (1 / 4) (1 / 4) (1 / 4)
      exact ⟨xc, (hInt xc).mpr ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
    · intro i j hij
      have hiF : i.val < faceTris.length := by simpa [cells] using i.isLt
      have hjF : j.val < faceTris.length := by simpa [cells] using j.isLt
      change Disjoint (interior (polyCellSet (cells[i.val]'i.isLt)))
        (interior (polyCellSet (cells[j.val]'j.isLt)))
      rw [List.getElem_map, List.getElem_map]
      rw [Set.disjoint_left]
      intro x hx_i hx_j
      set P := faceTris[i.val]'hiF
      set Q := faceTris[j.val]'hjF
      have hP_mem : P ∈ faceTris := List.getElem_mem hiF
      have hQ_mem : Q ∈ faceTris := List.getElem_mem hjF
      obtain ⟨_, hRecP, _, _, hIntP⟩ := hOriginTet P (hFaces P hP_mem).1
      obtain ⟨_, hRecQ, _, _, hIntQ⟩ := hOriginTet Q (hFaces Q hQ_mem).1
      obtain ⟨hb1, hb2, hb3, _⟩ := (hIntP x).mp hx_i
      obtain ⟨hc1, hc2, hc3, _⟩ := (hIntQ x).mp hx_j
      set b₁ := tetBary1 (0, P.1, P.2.1, P.2.2) x
      set b₂ := tetBary2 (0, P.1, P.2.1, P.2.2) x
      set b₃ := tetBary3 (0, P.1, P.2.1, P.2.2) x
      set c₁ := tetBary1 (0, Q.1, Q.2.1, Q.2.2) x
      set c₂ := tetBary2 (0, Q.1, Q.2.1, Q.2.2) x
      set c₃ := tetBary3 (0, Q.1, Q.2.1, Q.2.2) x
      have hxP : x = b₁ • P.1 + b₂ • P.2.1 + b₃ • P.2.2 := hRecP x
      have hxQ : x = c₁ • Q.1 + c₂ • Q.2.1 + c₃ • Q.2.2 := hRecQ x
      have hrP : supNorm3 x = b₁ + b₂ + b₃ := by
        rw [hxP]; exact hFaceSup P hP_mem b₁ b₂ b₃ (le_of_lt hb1) (le_of_lt hb2) (le_of_lt hb3)
      have hrQ : supNorm3 x = c₁ + c₂ + c₃ := by
        rw [hxQ]; exact hFaceSup Q hQ_mem c₁ c₂ c₃ (le_of_lt hc1) (le_of_lt hc2) (le_of_lt hc3)
      set r := supNorm3 x
      have hr_pos : 0 < r := by linarith
      have hr_ne : r ≠ 0 := ne_of_gt hr_pos
      have hNormEq : (b₁ / r) • P.1 + (b₂ / r) • P.2.1 + (b₃ / r) • P.2.2 =
          (c₁ / r) • Q.1 + (c₂ / r) • Q.2.1 + (c₃ / r) • Q.2.2 := by
        have h1 : r⁻¹ • x = (b₁ / r) • P.1 + (b₂ / r) • P.2.1 + (b₃ / r) • P.2.2 := by
          conv_lhs => rw [hxP]
          simp only [smul_add, smul_smul, div_eq_inv_mul]
        have h2 : r⁻¹ • x = (c₁ / r) • Q.1 + (c₂ / r) • Q.2.1 + (c₃ / r) • Q.2.2 := by
          conv_lhs => rw [hxQ]
          simp only [smul_add, smul_smul, div_eq_inv_mul]
        exact h1.symm.trans h2
      have hij' : (⟨i.val, hiF⟩ : Fin faceTris.length) ≠ ⟨j.val, hjF⟩ :=
        fun hEq => hij (Fin.ext (Fin.mk.inj hEq))
      exact hDisj ⟨i.val, hiF⟩ ⟨j.val, hjF⟩ hij'
        (b₁ / r) (b₂ / r) (b₃ / r) (c₁ / r) (c₂ / r) (c₃ / r)
        (div_pos hb1 hr_pos) (div_pos hb2 hr_pos) (div_pos hb3 hr_pos)
        (by rw [← add_div, ← add_div, ← hrP, div_self hr_ne])
        (div_pos hc1 hr_pos) (div_pos hc2 hr_pos) (div_pos hc3 hr_pos)
        (by rw [← add_div, ← add_div, ← hrQ, div_self hr_ne])
        hNormEq
    · ext x
      simp only [Set.mem_setOf_eq, cells, List.mem_map]
      constructor
      · intro hx
        have hr_le1 : supNorm3 x ≤ 1 := (hClosed_sup x).mp hx
        set r := supNorm3 x
        have hr_nn : 0 ≤ r := hSup_nonneg x
        by_cases hr0 : r = 0
        · have hx0 : x = 0 := by
            ext i
            exact abs_eq_zero.mp (le_antisymm (le_trans (hCoord_le_sup x i) (le_of_eq hr0))
              (abs_nonneg _))
          cases hFT : faceTris with
          | nil => exact absurd hFT hNe
          | cons P₀ rest =>
            have hP₀ : P₀ ∈ faceTris := by rw [hFT]; exact List.mem_cons_self
            obtain ⟨_, _, hDual, hCell, _⟩ := hOriginTet P₀ (hFaces P₀ hP₀).1
            refine ⟨cellOf P₀, ⟨P₀, List.mem_cons_self, rfl⟩, ?_⟩
            rw [hx0]
            have h0_eq : (0 : R3) = (0 : ℝ) • P₀.1 + (0 : ℝ) • P₀.2.1 + (0 : ℝ) • P₀.2.2 := by simp
            obtain ⟨hb1, hb2, hb3⟩ := hDual 0 0 0
            rw [← h0_eq] at hb1 hb2 hb3
            exact (hCell 0).mpr ⟨by linarith, by linarith, by linarith, by linarith⟩
        · have hr_pos : 0 < r := lt_of_le_of_ne hr_nn (Ne.symm hr0)
          have hy_bdry : r⁻¹ • x ∈ closedCube3 1 \ openCube3 1 := by
            rw [hBdry_sup, hSup_smul _ _ (inv_nonneg.mpr hr_nn), inv_mul_cancel₀ (ne_of_gt hr_pos)]
          obtain ⟨P, hP, μ₀, μ₁, μ₂, hμ₀, hμ₁, hμ₂, hμsum, hy_eq⟩ := hCov (r⁻¹ • x) hy_bdry
          obtain ⟨_, _, hDual, hCell, _⟩ := hOriginTet P (hFaces P hP).1
          have hx_eq : x = (r * μ₀) • P.1 + (r * μ₁) • P.2.1 + (r * μ₂) • P.2.2 := by
            calc x = r • (r⁻¹ • x) := (smul_inv_smul₀ (ne_of_gt hr_pos) x).symm
              _ = r • (μ₀ • P.1 + μ₁ • P.2.1 + μ₂ • P.2.2) := by rw [hy_eq]
              _ = (r * μ₀) • P.1 + (r * μ₁) • P.2.1 + (r * μ₂) • P.2.2 := by
                  simp only [smul_add, smul_smul]
          obtain ⟨hb1, hb2, hb3⟩ := hDual (r * μ₀) (r * μ₁) (r * μ₂)
          refine ⟨cellOf P, ⟨P, hP, rfl⟩, (hCell x).mpr ?_⟩
          rw [hx_eq]
          exact ⟨by rw [hb1]; exact mul_nonneg hr_nn hμ₀,
            by rw [hb2]; exact mul_nonneg hr_nn hμ₁,
            by rw [hb3]; exact mul_nonneg hr_nn hμ₂,
            by rw [hb1, hb2, hb3]; nlinarith⟩
      · rintro ⟨_, ⟨P, hP, rfl⟩, hx⟩
        obtain ⟨_, hRec, _, hCell, _⟩ := hOriginTet P (hFaces P hP).1
        obtain ⟨hb1, hb2, hb3, hbsum⟩ := (hCell x).mp hx
        rw [hClosed_sup, hRec x, hFaceSup P hP _ _ _ hb1 hb2 hb3]
        exact hbsum
    · intro H hH
      rcases List.mem_map.mp hH with ⟨P, hP, rfl⟩
      set τ : Tet3 := (0, P.1, P.2.1, P.2.2)
      obtain ⟨_, hRec, _, hCell, _⟩ := hOriginTet P (hFaces P hP).1
      let L_P : R3 →ₗ[ℝ] (Fin (N + 1) → ℝ) :=
        { toFun := fun x =>
            (inner ℝ (tetNormal1 τ) x / tetDet τ) • (pbtcLiftZero (β P.1) - e_last) +
            (inner ℝ (tetNormal2 τ) x / tetDet τ) • (pbtcLiftZero (β P.2.1) - e_last) +
            (inner ℝ (tetNormal3 τ) x / tetDet τ) • (pbtcLiftZero (β P.2.2) - e_last)
          map_add' := fun x y => by
            simp only [inner_add_right, add_div, add_smul]
            abel
          map_smul' := fun c x => by
            simp only [inner_smul_right, RingHom.id_apply, mul_div_assoc, mul_smul, smul_add] }
      let A_P : R3 →ᵃ[ℝ] (Fin (N + 1) → ℝ) := L_P.toAffineMap + AffineMap.const ℝ R3 e_last
      refine ⟨A_P, ?_⟩
      intro x hx
      obtain ⟨hb1, hb2, hb3, _⟩ := (hCell x).mp hx
      set b₁ := tetBary1 τ x
      set b₂ := tetBary2 τ x
      set b₃ := tetBary3 τ x
      have hx_eq : x = b₁ • P.1 + b₂ • P.2.1 + b₃ • P.2.2 := hRec x
      have hr_eq : supNorm3 x = b₁ + b₂ + b₃ := by
        rw [hx_eq]; exact hFaceSup P hP b₁ b₂ b₃ hb1 hb2 hb3
      have hA_val : A_P x =
          b₁ • (pbtcLiftZero (β P.1) - e_last) +
          b₂ • (pbtcLiftZero (β P.2.1) - e_last) +
          b₃ • (pbtcLiftZero (β P.2.2) - e_last) + e_last := by
        change L_P x + e_last = _
        dsimp only [L_P, b₁, b₂, b₃, tetBary1, tetBary2, tetBary3, τ]
        simp only [sub_zero, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hA_val]
      dsimp only [pbtcConeMap]
      change (if supNorm3 x = 0 then e_last
        else (1 - supNorm3 x) • e_last + supNorm3 x • pbtcLiftZero (β ((supNorm3 x)⁻¹ • x))) = _
      by_cases hr0 : supNorm3 x = 0
      · rw [if_pos hr0]
        have hb1_0 : b₁ = 0 := by linarith
        have hb2_0 : b₂ = 0 := by linarith
        have hb3_0 : b₃ = 0 := by linarith
        rw [hb1_0, hb2_0, hb3_0]
        simp
      · rw [if_neg hr0]
        set r := supNorm3 x
        have hr_pos : 0 < r := lt_of_le_of_ne (by linarith) (Ne.symm hr0)
        have hr_ne : r ≠ 0 := ne_of_gt hr_pos
        have hrad_eq : r⁻¹ • x = (b₁ / r) • P.1 + (b₂ / r) • P.2.1 + (b₃ / r) • P.2.2 := by
          conv_lhs => rw [hx_eq]
          simp only [smul_add, smul_smul, div_eq_inv_mul]
        have hβ_rad : β (r⁻¹ • x) =
            (b₁ / r) • β P.1 + (b₂ / r) • β P.2.1 + (b₃ / r) • β P.2.2 := by
          rw [hrad_eq]
          exact hBaryAff P hP (b₁ / r) (b₂ / r) (b₃ / r)
            (div_nonneg hb1 (le_of_lt hr_pos))
            (div_nonneg hb2 (le_of_lt hr_pos))
            (div_nonneg hb3 (le_of_lt hr_pos))
            (by rw [← add_div, ← add_div, ← hr_eq, div_self hr_ne])
        have hLift_rad : r • pbtcLiftZero (β (r⁻¹ • x)) =
            b₁ • pbtcLiftZero (β P.1) + b₂ • pbtcLiftZero (β P.2.1) +
            b₃ • pbtcLiftZero (β P.2.2) := by
          rw [hβ_rad, hLift_add, hLift_add, hLift_smul, hLift_smul, hLift_smul,
            smul_add, smul_add, smul_smul, smul_smul, smul_smul,
            mul_div_cancel₀ _ hr_ne, mul_div_cancel₀ _ hr_ne, mul_div_cancel₀ _ hr_ne]
        rw [hLift_rad, hr_eq]
        ext i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring

  
  
  
  have hSqVerts : ∀ T ∈ sqTris,
      T.1 ∈ closedSquare2 1 ∧ T.2.1 ∈ closedSquare2 1 ∧ T.2.2 ∈ closedSquare2 1 := by
    intro T hT
    have hSub : ∀ q ∈ triHull2D T, q ∈ closedSquare2 1 := by
      intro q hq
      rw [hSq.2.2]
      exact ⟨T, hT, hq⟩
    exact ⟨hSub T.1 (subset_convexHull ℝ _ (Or.inl rfl)),
      hSub T.2.1 (subset_convexHull ℝ _ (Or.inr (Or.inl rfl))),
      hSub T.2.2 (subset_convexHull ℝ _ (Or.inr (Or.inr rfl)))⟩

  have hFaceNe : faceTris ≠ [] := by
    have h00 : ((0 : ℝ), (0 : ℝ)) ∈ closedSquare2 1 := by simp [closedSquare2]
    rw [hSq.2.2] at h00
    rcases h00 with ⟨T, hT, _⟩
    intro hEmpty
    have hMem : topFaceTri T ∈ faceTris :=
      List.mem_append_left _ (List.mem_map_of_mem hT)
    rw [hEmpty] at hMem
    exact List.not_mem_nil hMem

  have hSegIdx_iff : ∀ skm : Fin 4 × ℕ × Fin 3,
      skm ∈ segIndices ↔ skm.2.1 + 1 < (ts skm.1).length := by
    rintro ⟨s, k, m⟩
    simp only [segIndices, List.mem_flatMap, List.mem_finRange, List.mem_range, List.mem_map,
      Prod.mk.injEq, true_and]
    constructor
    · rintro ⟨s', ⟨k', hk', m', rfl, rfl, rfl⟩⟩
      have hlen := (hts s').1
      omega
    · intro hk
      exact ⟨s, k, by omega, m, rfl, rfl, rfl⟩

  have hSegIdx_nodup : segIndices.Nodup := by
    dsimp only [segIndices]
    rw [List.nodup_flatMap]
    refine ⟨fun s _ => ?_, (List.nodup_finRange 4).imp ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun k _ => (List.nodup_finRange 3).map (fun m₁ m₂ h => by injection h with _ h2; injection h2),
        (List.nodup_range).imp ?_⟩
      intro k₁ k₂ hne x hx₁ hx₂
      rcases List.mem_map.mp hx₁ with ⟨m₁, _, rfl⟩
      rcases List.mem_map.mp hx₂ with ⟨m₂, _, hEq⟩
      injection hEq with _ h2
      injection h2 with hk_eq _
      exact hne hk_eq.symm
    · intro s₁ s₂ hne x hx₁ hx₂
      simp only [List.mem_flatMap, List.mem_map] at hx₁ hx₂
      rcases hx₁ with ⟨k₁, _, m₁, _, rfl⟩
      rcases hx₂ with ⟨k₂, _, m₂, _, hEq⟩
      injection hEq with hs_eq _
      exact hne hs_eq.symm

  have hFaceProps : ∀ P ∈ faceTris,
      0 < det3Vec P.1 P.2.1 P.2.2 ∧
      P.1 ∈ closedCube3 1 ∧ P.2.1 ∈ closedCube3 1 ∧ P.2.2 ∈ closedCube3 1 ∧
      ∃ (j : Fin 3) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧ P.1 j = σ ∧ P.2.1 j = σ ∧ P.2.2 j = σ := by
    intro P hP
    rcases List.mem_append.mp hP with hTop | hSeg
    · rcases List.mem_map.mp hTop with ⟨T, hT, rfl⟩
      obtain ⟨hT1, hT2, hT3⟩ := hSqVerts T hT
      have hDetEq : det3Vec (topFaceTri T).1 (topFaceTri T).2.1 (topFaceTri T).2.2 =
          det2D (T.2.1 - T.1) (T.2.2 - T.1) := by
        dsimp only [topFaceTri, det3Vec, det2D, BraidClosure.mkR3]
        change T.1.1 * (T.2.1.2 * 1 - 1 * T.2.2.2) -
            T.1.2 * (T.2.1.1 * 1 - 1 * T.2.2.1) +
            1 * (T.2.1.1 * T.2.2.2 - T.2.1.2 * T.2.2.1) =
          (T.2.1.1 - T.1.1) * (T.2.2.2 - T.1.2) - (T.2.1.2 - T.1.2) * (T.2.2.1 - T.1.1)
        ring
      refine ⟨hDetEq ▸ hSq.1 T hT, ?_, ?_, ?_, ⟨2, 1, Or.inl rfl, rfl, rfl, rfl⟩⟩
      · intro i; fin_cases i <;> dsimp [topFaceTri, BraidClosure.mkR3] <;> [exact hT1.1; exact hT1.2; norm_num]
      · intro i; fin_cases i <;> dsimp [topFaceTri, BraidClosure.mkR3] <;> [exact hT2.1; exact hT2.2; norm_num]
      · intro i; fin_cases i <;> dsimp [topFaceTri, BraidClosure.mkR3] <;> [exact hT3.1; exact hT3.2; norm_num]
    · rcases List.mem_map.mp hSeg with ⟨⟨s, k, m⟩, hskm, rfl⟩
      have hDetSeg0 : ∀ (s' : Fin 4) (a b : ℝ),
          det3Vec
            (BraidClosure.mkR3 (pbtcCupPerimPt s' a).1 (pbtcCupPerimPt s' a).2 (-1))
            (BraidClosure.mkR3 (pbtcCupPerimPt s' b).1 (pbtcCupPerimPt s' b).2 (-1))
            (BraidClosure.mkR3 (pbtcCupPerimPt s' b).1 (pbtcCupPerimPt s' b).2 1) =
          2 * (b - a) := by
        intro s' a b
        rcases s' with ⟨_ | _ | _ | _ | ns, hs⟩
        · rw [hPerim0, hPerim0]
          change (1 : ℝ) * (b * 1 - (-1) * b) - a * (1 * 1 - (-1) * 1) + (-1) * (1 * b - b * 1) = 2 * (b - a)
          ring
        · rw [hPerim1, hPerim1]
          change (-a) * (1 * 1 - (-1) * 1) - 1 * ((-b) * 1 - (-1) * (-b)) + (-1) * ((-b) * 1 - 1 * (-b)) = 2 * (b - a)
          ring
        · rw [hPerim2, hPerim2]
          change (-1 : ℝ) * ((-b) * 1 - (-1) * (-b)) - (-a) * ((-1) * 1 - (-1) * (-1)) + (-1) * ((-1) * (-b) - (-b) * (-1)) = 2 * (b - a)
          ring
        · rw [hPerim3, hPerim3]
          change a * ((-1) * 1 - (-1) * (-1)) - (-1) * (b * 1 - (-1) * b) + (-1) * (b * (-1) - (-1) * b) = 2 * (b - a)
          ring
        · omega
      have hDetSeg1 : ∀ (s' : Fin 4) (a b : ℝ),
          det3Vec
            (BraidClosure.mkR3 (pbtcCupPerimPt s' a).1 (pbtcCupPerimPt s' a).2 (-1))
            (BraidClosure.mkR3 (pbtcCupPerimPt s' b).1 (pbtcCupPerimPt s' b).2 1)
            (BraidClosure.mkR3 (pbtcCupPerimPt s' a).1 (pbtcCupPerimPt s' a).2 1) =
          2 * (b - a) := by
        intro s' a b
        rcases s' with ⟨_ | _ | _ | _ | ns, hs⟩
        · rw [hPerim0, hPerim0]
          change (1 : ℝ) * (b * 1 - 1 * a) - a * (1 * 1 - 1 * 1) + (-1) * (1 * a - b * 1) = 2 * (b - a)
          ring
        · rw [hPerim1, hPerim1]
          change (-a) * (1 * 1 - 1 * 1) - 1 * ((-b) * 1 - 1 * (-a)) + (-1) * ((-b) * 1 - 1 * (-a)) = 2 * (b - a)
          ring
        · rw [hPerim2, hPerim2]
          change (-1 : ℝ) * ((-b) * 1 - 1 * (-a)) - (-a) * ((-1) * 1 - 1 * (-1)) + (-1) * ((-1) * (-a) - (-b) * (-1)) = 2 * (b - a)
          ring
        · rw [hPerim3, hPerim3]
          change a * ((-1) * 1 - 1 * (-1)) - (-1) * (b * 1 - 1 * a) + (-1) * (b * (-1) - (-1) * a) = 2 * (b - a)
          ring
        · omega
      have hDetSeg2 : ∀ (s' : Fin 4) (a b : ℝ),
          det3Vec
            (BraidClosure.mkR3 0 0 (-1))
            (BraidClosure.mkR3 (pbtcCupPerimPt s' b).1 (pbtcCupPerimPt s' b).2 (-1))
            (BraidClosure.mkR3 (pbtcCupPerimPt s' a).1 (pbtcCupPerimPt s' a).2 (-1)) =
          b - a := by
        intro s' a b
        rcases s' with ⟨_ | _ | _ | _ | ns, hs⟩
        · rw [hPerim0, hPerim0]
          change (0 : ℝ) * (b * (-1) - (-1) * a) - 0 * (1 * (-1) - (-1) * 1) + (-1) * (1 * a - b * 1) = b - a
          ring
        · rw [hPerim1, hPerim1]
          change (0 : ℝ) * (1 * (-1) - (-1) * 1) - 0 * ((-b) * (-1) - (-1) * (-a)) + (-1) * ((-b) * 1 - 1 * (-a)) = b - a
          ring
        · rw [hPerim2, hPerim2]
          change (0 : ℝ) * ((-b) * (-1) - (-1) * (-a)) - 0 * ((-1) * (-1) - (-1) * (-1)) + (-1) * ((-1) * (-a) - (-b) * (-1)) = b - a
          ring
        · rw [hPerim3, hPerim3]
          change (0 : ℝ) * ((-1) * (-1) - (-1) * (-1)) - 0 * (b * (-1) - (-1) * a) + (-1) * (b * (-1) - (-1) * a) = b - a
          ring
        · omega
      have hWallPlane : ∀ (s' : Fin 4) (a b z₀ z₁ z₂ : ℝ),
          ∃ (j : Fin 3) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧
            (BraidClosure.mkR3 (pbtcCupPerimPt s' a).1 (pbtcCupPerimPt s' a).2 z₀) j = σ ∧
            (BraidClosure.mkR3 (pbtcCupPerimPt s' b).1 (pbtcCupPerimPt s' b).2 z₁) j = σ ∧
            (BraidClosure.mkR3 (pbtcCupPerimPt s' b).1 (pbtcCupPerimPt s' b).2 z₂) j = σ ∧
            (BraidClosure.mkR3 (pbtcCupPerimPt s' a).1 (pbtcCupPerimPt s' a).2 z₂) j = σ := by
        intro s' a b z₀ z₁ z₂
        rcases s' with ⟨_ | _ | _ | _ | ns, hs⟩
        · exact ⟨0, 1, Or.inl rfl, rfl, rfl, rfl, rfl⟩
        · exact ⟨1, 1, Or.inl rfl, rfl, rfl, rfl, rfl⟩
        · exact ⟨0, -1, Or.inr rfl, rfl, rfl, rfl, rfl⟩
        · exact ⟨1, -1, Or.inr rfl, rfl, rfl, rfl, rfl⟩
        · omega
      have hk1 : k + 1 < (ts s).length := (hSegIdx_iff (s, k, m)).mp hskm
      have hk0 : k < (ts s).length := Nat.lt_of_succ_lt hk1
      have hgd0 : (ts s).getD k 0 = (ts s)[k]'hk0 := List.getD_eq_getElem (ts s) 0 hk0
      have hgd1 : (ts s).getD (k + 1) 0 = (ts s)[k + 1]'hk1 := List.getD_eq_getElem (ts s) 0 hk1
      dsimp only [segTriOf]
      rw [hgd0, hgd1]
      set t₀ := (ts s)[k]'hk0
      set t₁ := (ts s)[k + 1]'hk1
      have hlt : t₀ < t₁ := (hts s).2.2.2.1 k hk1
      obtain ⟨ht0_lo, ht0_hi⟩ := hTsBounds s k hk0
      obtain ⟨ht1_lo, ht1_hi⟩ := hTsBounds s (k + 1) hk1
      have ht0_abs : |t₀| ≤ 1 := abs_le.mpr ⟨ht0_lo, ht0_hi⟩
      have ht1_abs : |t₁| ≤ 1 := abs_le.mpr ⟨ht1_lo, ht1_hi⟩
      have hPerimCube : ∀ (t : ℝ) (z : ℝ), |t| ≤ 1 → |z| ≤ 1 →
          BraidClosure.mkR3 (pbtcCupPerimPt s t).1 (pbtcCupPerimPt s t).2 z ∈ closedCube3 1 := by
        intro t z ht hz i
        rcases s with ⟨_ | _ | _ | _ | ns, hs⟩
        · rw [hPerim0]; fin_cases i <;> simp [BraidClosure.mkR3, ht, hz]
        · rw [hPerim1]; fin_cases i <;> simp [BraidClosure.mkR3, ht, hz]
        · rw [hPerim2]; fin_cases i <;> simp [BraidClosure.mkR3, ht, hz]
        · rw [hPerim3]; fin_cases i <;> simp [BraidClosure.mkR3, ht, hz]
        · omega
      have hObotCube : BraidClosure.mkR3 0 0 (-1) ∈ closedCube3 1 := by
        intro i; fin_cases i <;> simp [BraidClosure.mkR3]
      obtain ⟨j_w, σ_w, hσ_w, hj_a_lo, hj_b_lo, hj_b_hi, hj_a_hi⟩ := hWallPlane s t₀ t₁ (-1) (-1) 1
      obtain ⟨j_w', σ_w', hσ_w', hj'_a_lo, _, hj'_b_hi, hj'_a_hi⟩ := hWallPlane s t₀ t₁ (-1) 1 1
      rcases m with ⟨_ | _ | _ | nm, hm⟩
      · change 0 < det3Vec
            (BraidClosure.mkR3 (pbtcCupPerimPt s t₀).1 (pbtcCupPerimPt s t₀).2 (-1))
            (BraidClosure.mkR3 (pbtcCupPerimPt s t₁).1 (pbtcCupPerimPt s t₁).2 (-1))
            (BraidClosure.mkR3 (pbtcCupPerimPt s t₁).1 (pbtcCupPerimPt s t₁).2 1) ∧ _
        refine ⟨by rw [hDetSeg0 s t₀ t₁]; linarith,
          hPerimCube t₀ (-1) ht0_abs (by norm_num),
          hPerimCube t₁ (-1) ht1_abs (by norm_num),
          hPerimCube t₁ 1 ht1_abs (by norm_num),
          ⟨j_w, σ_w, hσ_w, hj_a_lo, hj_b_lo, hj_b_hi⟩⟩
      · change 0 < det3Vec
            (BraidClosure.mkR3 (pbtcCupPerimPt s t₀).1 (pbtcCupPerimPt s t₀).2 (-1))
            (BraidClosure.mkR3 (pbtcCupPerimPt s t₁).1 (pbtcCupPerimPt s t₁).2 1)
            (BraidClosure.mkR3 (pbtcCupPerimPt s t₀).1 (pbtcCupPerimPt s t₀).2 1) ∧ _
        refine ⟨by rw [hDetSeg1 s t₀ t₁]; linarith,
          hPerimCube t₀ (-1) ht0_abs (by norm_num),
          hPerimCube t₁ 1 ht1_abs (by norm_num),
          hPerimCube t₀ 1 ht0_abs (by norm_num),
          ⟨j_w', σ_w', hσ_w', hj'_a_lo, hj'_b_hi, hj'_a_hi⟩⟩
      · change 0 < det3Vec
            (BraidClosure.mkR3 0 0 (-1))
            (BraidClosure.mkR3 (pbtcCupPerimPt s t₁).1 (pbtcCupPerimPt s t₁).2 (-1))
            (BraidClosure.mkR3 (pbtcCupPerimPt s t₀).1 (pbtcCupPerimPt s t₀).2 (-1)) ∧ _
        refine ⟨by rw [hDetSeg2 s t₀ t₁]; linarith,
          hObotCube,
          hPerimCube t₁ (-1) ht1_abs (by norm_num),
          hPerimCube t₀ (-1) ht0_abs (by norm_num),
          ⟨2, -1, Or.inr rfl, rfl, rfl, rfl⟩⟩
      · omega

  have hPerimCover : ∀ q : ℝ × ℝ, max (|q.1|) (|q.2|) = 1 →
      ∃ (s : Fin 4) (t : ℝ), t ∈ Set.Icc (-1 : ℝ) 1 ∧ q = pbtcCupPerimPt s t := by
    intro q hmax
    have hq1_abs : |q.1| ≤ 1 := le_trans (le_max_left _ _) (le_of_eq hmax)
    have hq2_abs : |q.2| ≤ 1 := le_trans (le_max_right _ _) (le_of_eq hmax)
    rcases abs_le.mp hq1_abs with ⟨hq1_lo, hq1_hi⟩
    rcases abs_le.mp hq2_abs with ⟨hq2_lo, hq2_hi⟩
    rcases max_cases (|q.1|) (|q.2|) with ⟨hEq1, _⟩ | ⟨hEq2, _⟩
    · rw [hEq1] at hmax
      rcases eq_or_eq_neg_of_abs_eq hmax with h1 | h1
      · refine ⟨⟨0, by decide⟩, q.2, ⟨hq2_lo, hq2_hi⟩, ?_⟩
        rw [hPerim0]; exact Prod.ext h1 rfl
      · refine ⟨⟨2, by decide⟩, -q.2, ⟨by linarith, by linarith⟩, ?_⟩
        rw [hPerim2]; exact Prod.ext h1 (neg_neg q.2).symm
    · rw [hEq2] at hmax
      rcases eq_or_eq_neg_of_abs_eq hmax with h2 | h2
      · refine ⟨⟨1, by decide⟩, -q.1, ⟨by linarith, by linarith⟩, ?_⟩
        rw [hPerim1]; exact Prod.ext (neg_neg q.1).symm h2
      · refine ⟨⟨3, by decide⟩, q.1, ⟨hq1_lo, hq1_hi⟩, ?_⟩
        rw [hPerim3]; exact Prod.ext rfl h2

  have hFaceCover : ∀ y ∈ closedCube3 1 \ openCube3 1,
      ∃ P ∈ faceTris, ∃ μ₀ μ₁ μ₂ : ℝ,
        0 ≤ μ₀ ∧ 0 ≤ μ₁ ∧ 0 ≤ μ₂ ∧ μ₀ + μ₁ + μ₂ = 1 ∧
        y = μ₀ • P.1 + μ₁ • P.2.1 + μ₂ • P.2.2 := by
    intro y ⟨hy_cl, hy_not_op⟩
    have hy0_abs : |y 0| ≤ 1 := hy_cl 0
    have hy1_abs : |y 1| ≤ 1 := hy_cl 1
    have hy2_abs : |y 2| ≤ 1 := hy_cl 2
    by_cases hz1 : y 2 = 1
    · have hxy_sq : (y 0, y 1) ∈ closedSquare2 1 := ⟨hy0_abs, hy1_abs⟩
      rw [hSq.2.2] at hxy_sq
      obtain ⟨T, hT, hxy_T⟩ := hxy_sq
      obtain ⟨μ₀, μ₁, μ₂, hμ₀, hμ₁, hμ₂, hμsum, hxy_eq⟩ := (hBary2D_iff T (y 0, y 1)).mp hxy_T
      refine ⟨topFaceTri T, List.mem_append_left _ (List.mem_map_of_mem hT),
        μ₀, μ₁, μ₂, hμ₀, hμ₁, hμ₂, hμsum, ?_⟩
      have h0 : y 0 = μ₀ * T.1.1 + μ₁ * T.2.1.1 + μ₂ * T.2.2.1 := congrArg Prod.fst hxy_eq
      have h1 : y 1 = μ₀ * T.1.2 + μ₁ * T.2.1.2 + μ₂ * T.2.2.2 := congrArg Prod.snd hxy_eq
      apply hR3_ext
      · simpa [topFaceTri, BraidClosure.mkR3] using h0
      · simpa [topFaceTri, BraidClosure.mkR3] using h1
      · simp only [topFaceTri, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        change y 2 = μ₀ * 1 + μ₁ * 1 + μ₂ * 1
        linarith
    · by_cases hzm1 : y 2 = -1
      · set ρ := max (|y 0|) (|y 1|)
        have hρ_nn : 0 ≤ ρ := le_trans (abs_nonneg _) (le_max_left _ _)
        have hρ_le1 : ρ ≤ 1 := max_le hy0_abs hy1_abs
        by_cases hρ0 : ρ = 0
        · have hy0 : y 0 = 0 := abs_eq_zero.mp (le_antisymm (le_trans (le_max_left _ _) (le_of_eq hρ0)) (abs_nonneg _))
          have hy1 : y 1 = 0 := abs_eq_zero.mp (le_antisymm (le_trans (le_max_right _ _) (le_of_eq hρ0)) (abs_nonneg _))
          have hmem0 : ((0 : Fin 4), 0, (⟨2, by decide⟩ : Fin 3)) ∈ segIndices := by
            rw [hSegIdx_iff]; dsimp; have := (hts 0).1; omega
          refine ⟨segTriOf (0, 0, ⟨2, by decide⟩), List.mem_append_right _ (List.mem_map_of_mem hmem0),
            1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
          apply hR3_ext <;> simp [segTriOf, segFaceTri, BraidClosure.mkR3, hy0, hy1, hzm1]
        · have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ_nn (Ne.symm hρ0)
          have hρ_ne : ρ ≠ 0 := ne_of_gt hρ_pos
          have hq_max : max (|ρ⁻¹ * y 0|) (|ρ⁻¹ * y 1|) = 1 := by
            rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hρ_pos),
              ← mul_max_of_nonneg _ _ (le_of_lt (inv_pos.mpr hρ_pos)), inv_mul_cancel₀ hρ_ne]
          obtain ⟨s, t, ht, hq_eq⟩ := hPerimCover (ρ⁻¹ * y 0, ρ⁻¹ * y 1) hq_max
          obtain ⟨k, hk1, ht_lo, ht_hi⟩ := hTsCover s t ht
          have hk0 : k < (ts s).length := Nat.lt_of_succ_lt hk1
          set t₀ := (ts s)[k]'hk0
          set t₁ := (ts s)[k + 1]'hk1
          have hlt : t₀ < t₁ := (hts s).2.2.2.1 k hk1
          have hsub_pos : 0 < t₁ - t₀ := sub_pos.mpr hlt
          let α : ℝ := (t - t₀) / (t₁ - t₀)
          have hα0 : 0 ≤ α := div_nonneg (by linarith) (le_of_lt hsub_pos)
          have hα1 : α ≤ 1 := (div_le_one hsub_pos).mpr (by linarith)
          have ht_comb : (1 - α) * t₀ + α * t₁ = t := by
            dsimp only [α]; field_simp [ne_of_gt hsub_pos]; ring
          have hperim_comb : (1 - α) • pbtcCupPerimPt s t₀ + α • pbtcCupPerimPt s t₁ =
              (ρ⁻¹ * y 0, ρ⁻¹ * y 1) := by
            rw [hPerimAffine, ht_comb, ← hq_eq]
          have hy0_eq : y 0 = ρ * ((1 - α) * (pbtcCupPerimPt s t₀).1 + α * (pbtcCupPerimPt s t₁).1) := by
            have := congrArg Prod.fst hperim_comb
            dsimp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul] at this
            calc y 0 = ρ * (ρ⁻¹ * y 0) := (mul_inv_cancel_left₀ hρ_ne (y 0)).symm
              _ = _ := by rw [← this]
          have hy1_eq : y 1 = ρ * ((1 - α) * (pbtcCupPerimPt s t₀).2 + α * (pbtcCupPerimPt s t₁).2) := by
            have := congrArg Prod.snd hperim_comb
            dsimp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul] at this
            calc y 1 = ρ * (ρ⁻¹ * y 1) := (mul_inv_cancel_left₀ hρ_ne (y 1)).symm
              _ = _ := by rw [← this]
          have hmem : (s, k, (⟨2, by decide⟩ : Fin 3)) ∈ segIndices := (hSegIdx_iff _).mpr hk1
          have hgd0 : (ts s).getD k 0 = t₀ := List.getD_eq_getElem (ts s) 0 hk0
          have hgd1 : (ts s).getD (k + 1) 0 = t₁ := List.getD_eq_getElem (ts s) 0 hk1
          refine ⟨segTriOf (s, k, ⟨2, by decide⟩), List.mem_append_right _ (List.mem_map_of_mem hmem),
            1 - ρ, ρ * α, ρ * (1 - α),
            by linarith, mul_nonneg hρ_nn hα0, mul_nonneg hρ_nn (by linarith), by ring, ?_⟩
          dsimp only [segTriOf]
          rw [hgd0, hgd1]
          apply hR3_ext
          · simp only [segFaceTri, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            change y 0 = (1 - ρ) * 0 + (ρ * α) * (pbtcCupPerimPt s t₁).1 + (ρ * (1 - α)) * (pbtcCupPerimPt s t₀).1
            rw [hy0_eq]; ring
          · simp only [segFaceTri, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            change y 1 = (1 - ρ) * 0 + (ρ * α) * (pbtcCupPerimPt s t₁).2 + (ρ * (1 - α)) * (pbtcCupPerimPt s t₀).2
            rw [hy1_eq]; ring
          · simp only [segFaceTri, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            change y 2 = (1 - ρ) * (-1) + (ρ * α) * (-1) + (ρ * (1 - α)) * (-1)
            rw [hzm1]; ring
      · have hy2_lt : |y 2| < 1 := by
          rcases abs_le.mp hy2_abs with ⟨hlo, hhi⟩
          exact abs_lt.mpr ⟨lt_of_le_of_ne hlo (Ne.symm hzm1), lt_of_le_of_ne hhi hz1⟩
        have hxy_max : max (|y 0|) (|y 1|) = 1 := by
          apply le_antisymm (max_le hy0_abs hy1_abs)
          by_contra hlt
          push_neg at hlt
          apply hy_not_op
          intro i
          fin_cases i
          · exact lt_of_le_of_lt (le_max_left _ _) hlt
          · exact lt_of_le_of_lt (le_max_right _ _) hlt
          · exact hy2_lt
        obtain ⟨s, t, ht, hxy_eq⟩ := hPerimCover (y 0, y 1) hxy_max
        obtain ⟨k, hk1, ht_lo, ht_hi⟩ := hTsCover s t ht
        have hk0 : k < (ts s).length := Nat.lt_of_succ_lt hk1
        set t₀ := (ts s)[k]'hk0
        set t₁ := (ts s)[k + 1]'hk1
        have hlt : t₀ < t₁ := (hts s).2.2.2.1 k hk1
        have hsub_pos : 0 < t₁ - t₀ := sub_pos.mpr hlt
        let α : ℝ := (t - t₀) / (t₁ - t₀)
        let τ : ℝ := (1 + y 2) / 2
        have hα0 : 0 ≤ α := div_nonneg (by linarith) (le_of_lt hsub_pos)
        have hα1 : α ≤ 1 := (div_le_one hsub_pos).mpr (by linarith)
        rcases abs_le.mp hy2_abs with ⟨hy2_lo, hy2_hi⟩
        have hτ0 : 0 ≤ τ := by dsimp only [τ]; linarith
        have hτ1 : τ ≤ 1 := by dsimp only [τ]; linarith
        have ht_comb : (1 - α) * t₀ + α * t₁ = t := by
          dsimp only [α]; field_simp [ne_of_gt hsub_pos]; ring
        have hperim_comb : (1 - α) • pbtcCupPerimPt s t₀ + α • pbtcCupPerimPt s t₁ = (y 0, y 1) := by
          rw [hPerimAffine, ht_comb, ← hxy_eq]
        have hy0_eq : y 0 = (1 - α) * (pbtcCupPerimPt s t₀).1 + α * (pbtcCupPerimPt s t₁).1 :=
          (congrArg Prod.fst hperim_comb).symm
        have hy1_eq : y 1 = (1 - α) * (pbtcCupPerimPt s t₀).2 + α * (pbtcCupPerimPt s t₁).2 :=
          (congrArg Prod.snd hperim_comb).symm
        have hgd0 : (ts s).getD k 0 = t₀ := List.getD_eq_getElem (ts s) 0 hk0
        have hgd1 : (ts s).getD (k + 1) 0 = t₁ := List.getD_eq_getElem (ts s) 0 hk1
        rcases le_total τ α with hτα | hατ
        · have hmem : (s, k, (⟨0, by decide⟩ : Fin 3)) ∈ segIndices := (hSegIdx_iff _).mpr hk1
          refine ⟨segTriOf (s, k, ⟨0, by decide⟩), List.mem_append_right _ (List.mem_map_of_mem hmem),
            1 - α, α - τ, τ, by linarith, by linarith, hτ0, by ring, ?_⟩
          dsimp only [segTriOf]
          rw [hgd0, hgd1]
          apply hR3_ext
          · simp only [segFaceTri, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            change y 0 = (1 - α) * (pbtcCupPerimPt s t₀).1 + (α - τ) * (pbtcCupPerimPt s t₁).1 + τ * (pbtcCupPerimPt s t₁).1
            rw [hy0_eq]; ring
          · simp only [segFaceTri, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            change y 1 = (1 - α) * (pbtcCupPerimPt s t₀).2 + (α - τ) * (pbtcCupPerimPt s t₁).2 + τ * (pbtcCupPerimPt s t₁).2
            rw [hy1_eq]; ring
          · simp only [segFaceTri, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            change y 2 = (1 - α) * (-1) + (α - τ) * (-1) + τ * 1
            dsimp only [τ]; ring
        · have hmem : (s, k, (⟨1, by decide⟩ : Fin 3)) ∈ segIndices := (hSegIdx_iff _).mpr hk1
          refine ⟨segTriOf (s, k, ⟨1, by decide⟩), List.mem_append_right _ (List.mem_map_of_mem hmem),
            1 - τ, α, τ - α, by linarith, hα0, by linarith, by ring, ?_⟩
          dsimp only [segTriOf]
          rw [hgd0, hgd1]
          apply hR3_ext
          · simp only [segFaceTri, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            change y 0 = (1 - τ) * (pbtcCupPerimPt s t₀).1 + α * (pbtcCupPerimPt s t₁).1 + (τ - α) * (pbtcCupPerimPt s t₀).1
            rw [hy0_eq]; ring
          · simp only [segFaceTri, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            change y 1 = (1 - τ) * (pbtcCupPerimPt s t₀).2 + α * (pbtcCupPerimPt s t₁).2 + (τ - α) * (pbtcCupPerimPt s t₀).2
            rw [hy1_eq]; ring
          · simp only [segFaceTri, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            change y 2 = (1 - τ) * (-1) + α * 1 + (τ - α) * 1
            dsimp only [τ]; ring

  have hTopInt2D : ∀ T ∈ sqTris, ∀ μ₀ μ₁ μ₂ : ℝ,
      0 < μ₀ → 0 < μ₁ → 0 < μ₂ → μ₀ + μ₁ + μ₂ = 1 →
      μ₀ • T.1 + μ₁ • T.2.1 + μ₂ • T.2.2 ∈ interior (triHull2D T) := by
    intro T hT μ₀ μ₁ μ₂ hμ₀ hμ₁ hμ₂ hμsum
    set D := det2D (T.2.1 - T.1) (T.2.2 - T.1)
    have hD : 0 < D := hSq.1 T hT
    have hD_ne : D ≠ 0 := ne_of_gt hD
    let lam₁ : ℝ × ℝ → ℝ := fun p => det2D (p - T.1) (T.2.2 - T.1) / D
    let lam₂ : ℝ × ℝ → ℝ := fun p => det2D (T.2.1 - T.1) (p - T.1) / D
    let lam₀ : ℝ × ℝ → ℝ := fun p => 1 - lam₁ p - lam₂ p
    have hCont1 : Continuous lam₁ := by
      dsimp only [lam₁, det2D]
      exact ((((continuous_fst.sub continuous_const).mul continuous_const).sub
        ((continuous_snd.sub continuous_const).mul continuous_const))).div_const _
    have hCont2 : Continuous lam₂ := by
      dsimp only [lam₂, det2D]
      exact (((continuous_const.mul (continuous_snd.sub continuous_const)).sub
        (continuous_const.mul (continuous_fst.sub continuous_const)))).div_const _
    have hCont0 : Continuous lam₀ := (continuous_const.sub hCont1).sub hCont2
    let W : Set (ℝ × ℝ) := {p | 0 < lam₀ p ∧ 0 < lam₁ p ∧ 0 < lam₂ p}
    have hOpenW : IsOpen W :=
      (isOpen_lt continuous_const hCont0).inter
        ((isOpen_lt continuous_const hCont1).inter (isOpen_lt continuous_const hCont2))
    have hWSub : W ⊆ triHull2D T := by
      intro p ⟨hp0, hp1, hp2⟩
      rw [hBary2D_iff]
      refine ⟨lam₀ p, lam₁ p, lam₂ p, le_of_lt hp0, le_of_lt hp1, le_of_lt hp2,
        by dsimp only [lam₀]; ring, ?_⟩
      ext
      · simp only [lam₀, lam₁, lam₂, Prod.smul_fst, Prod.fst_add, smul_eq_mul]
        field_simp [hD_ne]
        dsimp only [D, det2D, Prod.fst_sub, Prod.snd_sub]
        ring
      · simp only [lam₀, lam₁, lam₂, Prod.smul_snd, Prod.snd_add, smul_eq_mul]
        field_simp [hD_ne]
        dsimp only [D, det2D, Prod.fst_sub, Prod.snd_sub]
        ring
    apply interior_maximal hWSub hOpenW
    set q := μ₀ • T.1 + μ₁ • T.2.1 + μ₂ • T.2.2
    have hμ₀_eq : μ₀ = 1 - μ₁ - μ₂ := by linarith
    have hl1 : lam₁ q = μ₁ := by
      dsimp only [lam₁]
      field_simp [hD_ne]
      dsimp only [q, D, det2D]
      rw [hμ₀_eq]
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
      ring
    have hl2 : lam₂ q = μ₂ := by
      dsimp only [lam₂]
      field_simp [hD_ne]
      dsimp only [q, D, det2D]
      rw [hμ₀_eq]
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
      ring
    have hl0 : lam₀ q = μ₀ := by dsimp only [lam₀]; rw [hl1, hl2]; linarith
    exact ⟨hl0 ▸ hμ₀, hl1 ▸ hμ₁, hl2 ▸ hμ₂⟩

  have hSegPosZ : ∀ (skm : Fin 4 × ℕ × Fin 3), skm ∈ segIndices →
      ∀ μ₀ μ₁ μ₂ : ℝ, 0 < μ₀ → 0 < μ₁ → 0 < μ₂ → μ₀ + μ₁ + μ₂ = 1 →
      let P := segTriOf skm
      let y := μ₀ • P.1 + μ₁ • P.2.1 + μ₂ • P.2.2
      (skm.2.2.val = 2 → y 2 = -1) ∧
      (skm.2.2.val ≠ 2 → -1 < y 2 ∧ y 2 < 1) := by
    rintro ⟨s, k, m⟩ hskm μ₀ μ₁ μ₂ hμ₀ hμ₁ hμ₂ hμsum
    fin_cases m <;> dsimp [segTriOf, segFaceTri]
    · refine ⟨fun h => by norm_num at h, fun _ => ?_⟩
      change -1 < μ₀ * (-1) + μ₁ * (-1) + μ₂ * 1 ∧ μ₀ * (-1) + μ₁ * (-1) + μ₂ * 1 < 1
      exact ⟨by linarith, by linarith⟩
    · refine ⟨fun h => by norm_num at h, fun _ => ?_⟩
      change -1 < μ₀ * (-1) + μ₁ * 1 + μ₂ * 1 ∧ μ₀ * (-1) + μ₁ * 1 + μ₂ * 1 < 1
      exact ⟨by linarith, by linarith⟩
    · refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
      change μ₀ * (-1) + μ₁ * (-1) + μ₂ * (-1) = -1
      linarith

  have hFaceDisj : ∀ i j : Fin faceTris.length, i ≠ j →
      ∀ μ₀ μ₁ μ₂ ν₀ ν₁ ν₂ : ℝ,
        0 < μ₀ → 0 < μ₁ → 0 < μ₂ → μ₀ + μ₁ + μ₂ = 1 →
        0 < ν₀ → 0 < ν₁ → 0 < ν₂ → ν₀ + ν₁ + ν₂ = 1 →
        let P := faceTris[i.val]'i.isLt
        let Q := faceTris[j.val]'j.isLt
        μ₀ • P.1 + μ₁ • P.2.1 + μ₂ • P.2.2 ≠ ν₀ • Q.1 + ν₁ • Q.2.1 + ν₂ • Q.2.2 := by
    intro i j hij μ₀ μ₁ μ₂ ν₀ ν₁ ν₂ hμ₀ hμ₁ hμ₂ hμsum hν₀ hν₁ hν₂ hνsum P Q hEq
    have hTopZ : ∀ (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) (a b c : ℝ),
        a + b + c = 1 →
        (a • (topFaceTri T).1 + b • (topFaceTri T).2.1 + c • (topFaceTri T).2.2) 2 = 1 := by
      intro T a b c hsum
      change a * 1 + b * 1 + c * 1 = 1
      linarith
    have hi_len : i.val < (sqTris.map topFaceTri).length + (segIndices.map segTriOf).length := by
      simpa [faceTris] using i.isLt
    have hj_len : j.val < (sqTris.map topFaceTri).length + (segIndices.map segTriOf).length := by
      simpa [faceTris] using j.isLt
    by_cases hi : i.val < (sqTris.map topFaceTri).length <;>
      by_cases hj : j.val < (sqTris.map topFaceTri).length
    · have hi_sq : i.val < sqTris.length := by simpa using hi
      have hj_sq : j.val < sqTris.length := by simpa using hj
      have hP_eq : P = topFaceTri (sqTris[i.val]'hi_sq) := by
        dsimp only [P, faceTris]
        rw [List.getElem_append_left hi, List.getElem_map]
      have hQ_eq : Q = topFaceTri (sqTris[j.val]'hj_sq) := by
        dsimp only [Q, faceTris]
        rw [List.getElem_append_left hj, List.getElem_map]
      rw [hP_eq, hQ_eq] at hEq
      set T₁ := sqTris[i.val]'hi_sq
      set T₂ := sqTris[j.val]'hj_sq
      have hxyEq : μ₀ • T₁.1 + μ₁ • T₁.2.1 + μ₂ • T₁.2.2 =
          ν₀ • T₂.1 + ν₁ • T₂.2.1 + ν₂ • T₂.2.2 := by
        have h0 := congrArg (fun u : R3 => u 0) hEq
        have h1 := congrArg (fun u : R3 => u 1) hEq
        simp only [topFaceTri, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1
        exact Prod.ext h0 h1
      have hMem1 := hTopInt2D T₁ (List.getElem_mem hi_sq) μ₀ μ₁ μ₂ hμ₀ hμ₁ hμ₂ hμsum
      have hMem2 := hTopInt2D T₂ (List.getElem_mem hj_sq) ν₀ ν₁ ν₂ hν₀ hν₁ hν₂ hνsum
      rw [hxyEq] at hMem1
      have hne_sq : (⟨i.val, hi_sq⟩ : Fin sqTris.length) ≠ ⟨j.val, hj_sq⟩ :=
        fun h => hij (Fin.ext (Fin.mk.inj h))
      exact Set.disjoint_left.mp (hSq.2.1 ⟨i.val, hi_sq⟩ ⟨j.val, hj_sq⟩ hne_sq) hMem1 hMem2
    · have hi_sq : i.val < sqTris.length := by simpa using hi
      have hj_seg : j.val - (sqTris.map topFaceTri).length < segIndices.length := by
        simp only [List.length_map] at hj_len hj ⊢; omega
      have hP_eq : P = topFaceTri (sqTris[i.val]'hi_sq) := by
        dsimp only [P, faceTris]
        rw [List.getElem_append_left hi, List.getElem_map]
      have hQ_eq : Q = segTriOf (segIndices[j.val - (sqTris.map topFaceTri).length]'hj_seg) := by
        dsimp only [Q, faceTris]
        rw [List.getElem_append_right (Nat.le_of_not_lt hj), List.getElem_map]
      have hzP : (μ₀ • P.1 + μ₁ • P.2.1 + μ₂ • P.2.2) 2 = 1 := by
        rw [hP_eq]; exact hTopZ _ _ _ _ hμsum
      obtain ⟨hzQ2, hzQn2⟩ := hSegPosZ _ (List.getElem_mem hj_seg) ν₀ ν₁ ν₂ hν₀ hν₁ hν₂ hνsum
      have hzEq : (μ₀ • P.1 + μ₁ • P.2.1 + μ₂ • P.2.2) 2 =
          (ν₀ • Q.1 + ν₁ • Q.2.1 + ν₂ • Q.2.2) 2 := congrArg (fun u : R3 => u 2) hEq
      rw [hQ_eq] at hzEq
      by_cases hm2 : (segIndices[j.val - (sqTris.map topFaceTri).length]'hj_seg).2.2.val = 2
      · have := hzQ2 hm2; linarith
      · have := (hzQn2 hm2).2; linarith
    · have hj_sq : j.val < sqTris.length := by simpa using hj
      have hi_seg : i.val - (sqTris.map topFaceTri).length < segIndices.length := by
        simp only [List.length_map] at hi_len hi ⊢; omega
      have hQ_eq : Q = topFaceTri (sqTris[j.val]'hj_sq) := by
        dsimp only [Q, faceTris]
        rw [List.getElem_append_left hj, List.getElem_map]
      have hP_eq : P = segTriOf (segIndices[i.val - (sqTris.map topFaceTri).length]'hi_seg) := by
        dsimp only [P, faceTris]
        rw [List.getElem_append_right (Nat.le_of_not_lt hi), List.getElem_map]
      have hzQ : (ν₀ • Q.1 + ν₁ • Q.2.1 + ν₂ • Q.2.2) 2 = 1 := by
        rw [hQ_eq]; exact hTopZ _ _ _ _ hνsum
      obtain ⟨hzP2, hzPn2⟩ := hSegPosZ _ (List.getElem_mem hi_seg) μ₀ μ₁ μ₂ hμ₀ hμ₁ hμ₂ hμsum
      have hzEq : (μ₀ • P.1 + μ₁ • P.2.1 + μ₂ • P.2.2) 2 =
          (ν₀ • Q.1 + ν₁ • Q.2.1 + ν₂ • Q.2.2) 2 := congrArg (fun u : R3 => u 2) hEq
      rw [hP_eq] at hzEq
      by_cases hm2 : (segIndices[i.val - (sqTris.map topFaceTri).length]'hi_seg).2.2.val = 2
      · have := hzP2 hm2; linarith
      · have := (hzPn2 hm2).2; linarith
    · set off := (sqTris.map topFaceTri).length
      have hi_seg : i.val - off < segIndices.length := by
        simp only [List.length_map] at hi_len hi ⊢; omega
      have hj_seg : j.val - off < segIndices.length := by
        simp only [List.length_map] at hj_len hj ⊢; omega
      have hIdxNe : i.val - off ≠ j.val - off := by
        intro h; exact hij (Fin.ext (by omega))
      have hSkmNe : segIndices[i.val - off]'hi_seg ≠ segIndices[j.val - off]'hj_seg :=
        fun h => hIdxNe ((List.Nodup.getElem_inj_iff hSegIdx_nodup).mp h)
      set skm₁ := segIndices[i.val - off]'hi_seg
      set skm₂ := segIndices[j.val - off]'hj_seg
      have hMem₁ : skm₁ ∈ segIndices := List.getElem_mem hi_seg
      have hMem₂ : skm₂ ∈ segIndices := List.getElem_mem hj_seg
      have hP_eq : P = segTriOf skm₁ := by
        dsimp only [P, faceTris]
        rw [List.getElem_append_right (Nat.le_of_not_lt hi), List.getElem_map]
      have hQ_eq : Q = segTriOf skm₂ := by
        dsimp only [Q, faceTris]
        rw [List.getElem_append_right (Nat.le_of_not_lt hj), List.getElem_map]
      rw [hP_eq, hQ_eq] at hEq
      rcases skm₁ with ⟨s₁, k₁, m₁⟩
      rcases skm₂ with ⟨s₂, k₂, m₂⟩
      obtain ⟨hz1_bot, hz1_wall⟩ := hSegPosZ (s₁, k₁, m₁) hMem₁ μ₀ μ₁ μ₂ hμ₀ hμ₁ hμ₂ hμsum
      obtain ⟨hz2_bot, hz2_wall⟩ := hSegPosZ (s₂, k₂, m₂) hMem₂ ν₀ ν₁ ν₂ hν₀ hν₁ hν₂ hνsum
      have hzEq : (μ₀ • (segTriOf (s₁, k₁, m₁)).1 + μ₁ • (segTriOf (s₁, k₁, m₁)).2.1 +
          μ₂ • (segTriOf (s₁, k₁, m₁)).2.2) 2 =
        (ν₀ • (segTriOf (s₂, k₂, m₂)).1 + ν₁ • (segTriOf (s₂, k₂, m₂)).2.1 +
          ν₂ • (segTriOf (s₂, k₂, m₂)).2.2) 2 := congrArg (fun u : R3 => u 2) hEq
      have hk1_lt : k₁ + 1 < (ts s₁).length := (hSegIdx_iff (s₁, k₁, m₁)).mp hMem₁
      have hk2_lt : k₂ + 1 < (ts s₂).length := (hSegIdx_iff (s₂, k₂, m₂)).mp hMem₂
      have hk1_0 : k₁ < (ts s₁).length := Nat.lt_of_succ_lt hk1_lt
      have hk2_0 : k₂ < (ts s₂).length := Nat.lt_of_succ_lt hk2_lt
      have hgd1_0 : (ts s₁).getD k₁ 0 = (ts s₁)[k₁]'hk1_0 := List.getD_eq_getElem _ 0 hk1_0
      have hgd1_1 : (ts s₁).getD (k₁ + 1) 0 = (ts s₁)[k₁ + 1]'hk1_lt := List.getD_eq_getElem _ 0 hk1_lt
      have hgd2_0 : (ts s₂).getD k₂ 0 = (ts s₂)[k₂]'hk2_0 := List.getD_eq_getElem _ 0 hk2_0
      have hgd2_1 : (ts s₂).getD (k₂ + 1) 0 = (ts s₂)[k₂ + 1]'hk2_lt := List.getD_eq_getElem _ 0 hk2_lt
      have hIntervalUnique : ∀ (s : Fin 4) (ka kb : ℕ)
          (hka : ka + 1 < (ts s).length) (hkb : kb + 1 < (ts s).length) (t : ℝ),
          (ts s)[ka]'(Nat.lt_of_succ_lt hka) < t → t < (ts s)[ka + 1]'hka →
          (ts s)[kb]'(Nat.lt_of_succ_lt hkb) < t → t < (ts s)[kb + 1]'hkb →
          ka = kb := by
        intro s ka kb hka hkb t ha0 ha1 hb0 hb1
        rcases lt_trichotomy ka kb with hlt | heq | hgt
        · have hle : (ts s)[ka + 1]'hka ≤ (ts s)[kb]'(Nat.lt_of_succ_lt hkb) :=
            hTsLeMono s (Nat.succ_le_of_lt hlt) (Nat.lt_of_succ_lt hkb)
          linarith
        · exact heq
        · have hle : (ts s)[kb + 1]'hkb ≤ (ts s)[ka]'(Nat.lt_of_succ_lt hka) :=
            hTsLeMono s (Nat.succ_le_of_lt hgt) (Nat.lt_of_succ_lt hka)
          linarith
      have hPerimRayInj : ∀ (sa sb : Fin 4) (r₁ r₂ u₁ u₂ : ℝ),
          0 < r₁ → 0 < r₂ → -1 < u₁ → u₁ < 1 → -1 < u₂ → u₂ < 1 →
          r₁ * (pbtcCupPerimPt sa u₁).1 = r₂ * (pbtcCupPerimPt sb u₂).1 →
          r₁ * (pbtcCupPerimPt sa u₁).2 = r₂ * (pbtcCupPerimPt sb u₂).2 →
          sa = sb ∧ u₁ = u₂ := by
        intro sa sb r₁ r₂ u₁ u₂ hr₁ hr₂ hu1_lo hu1_hi hu2_lo hu2_hi h0 h1
        rcases sa with ⟨_ | _ | _ | _ | n1, hs1⟩
        · rcases sb with ⟨_ | _ | _ | _ | n2, hs2⟩
          · rw [hPerim0, hPerim0] at h0 h1; dsimp only at h0 h1
            have hr : r₁ = r₂ := by linarith
            rw [hr] at h1
            exact ⟨rfl, mul_left_cancel₀ (ne_of_gt hr₂) h1⟩
          · rw [hPerim0, hPerim1] at h0 h1; dsimp only at h0 h1
            exfalso; nlinarith
          · rw [hPerim0, hPerim2] at h0 h1; dsimp only at h0 h1
            exfalso; linarith
          · rw [hPerim0, hPerim3] at h0 h1; dsimp only at h0 h1
            exfalso; nlinarith
          · omega
        · rcases sb with ⟨_ | _ | _ | _ | n2, hs2⟩
          · rw [hPerim1, hPerim0] at h0 h1; dsimp only at h0 h1
            exfalso; nlinarith
          · rw [hPerim1, hPerim1] at h0 h1; dsimp only at h0 h1
            have hr : r₁ = r₂ := by linarith
            rw [hr] at h0
            exact ⟨rfl, neg_inj.mp (mul_left_cancel₀ (ne_of_gt hr₂) h0)⟩
          · rw [hPerim1, hPerim2] at h0 h1; dsimp only at h0 h1
            exfalso; nlinarith
          · rw [hPerim1, hPerim3] at h0 h1; dsimp only at h0 h1
            exfalso; linarith
          · omega
        · rcases sb with ⟨_ | _ | _ | _ | n2, hs2⟩
          · rw [hPerim2, hPerim0] at h0 h1; dsimp only at h0 h1
            exfalso; linarith
          · rw [hPerim2, hPerim1] at h0 h1; dsimp only at h0 h1
            exfalso; nlinarith
          · rw [hPerim2, hPerim2] at h0 h1; dsimp only at h0 h1
            have hr : r₁ = r₂ := by linarith
            rw [hr] at h1
            exact ⟨rfl, neg_inj.mp (mul_left_cancel₀ (ne_of_gt hr₂) h1)⟩
          · rw [hPerim2, hPerim3] at h0 h1; dsimp only at h0 h1
            exfalso; nlinarith
          · omega
        · rcases sb with ⟨_ | _ | _ | _ | n2, hs2⟩
          · rw [hPerim3, hPerim0] at h0 h1; dsimp only at h0 h1
            exfalso; nlinarith
          · rw [hPerim3, hPerim1] at h0 h1; dsimp only at h0 h1
            exfalso; linarith
          · rw [hPerim3, hPerim2] at h0 h1; dsimp only at h0 h1
            exfalso; nlinarith
          · rw [hPerim3, hPerim3] at h0 h1; dsimp only at h0 h1
            have hr : r₁ = r₂ := by linarith
            rw [hr] at h0
            exact ⟨rfl, mul_left_cancel₀ (ne_of_gt hr₂) h0⟩
          · omega
        · omega
      by_cases hm1_2 : m₁.val = 2
      · by_cases hm2_2 : m₂.val = 2
        · 
          have hm_eq : m₁ = m₂ := Fin.ext (hm1_2.trans hm2_2.symm)
          have hm1_fin : m₁ = ⟨2, by decide⟩ := Fin.ext hm1_2
          have hm2_fin : m₂ = ⟨2, by decide⟩ := Fin.ext hm2_2
          subst hm1_fin; subst hm2_fin
          set a₁ := (ts s₁)[k₁]'hk1_0
          set b₁ := (ts s₁)[k₁ + 1]'hk1_lt
          set a₂ := (ts s₂)[k₂]'hk2_0
          set b₂ := (ts s₂)[k₂ + 1]'hk2_lt
          have hlt1 : a₁ < b₁ := (hts s₁).2.2.2.1 k₁ hk1_lt
          have hlt2 : a₂ < b₂ := (hts s₂).2.2.2.1 k₂ hk2_lt
          obtain ⟨ha1_lo, _⟩ := hTsBounds s₁ k₁ hk1_0
          obtain ⟨_, hb1_hi⟩ := hTsBounds s₁ (k₁ + 1) hk1_lt
          obtain ⟨ha2_lo, _⟩ := hTsBounds s₂ k₂ hk2_0
          obtain ⟨_, hb2_hi⟩ := hTsBounds s₂ (k₂ + 1) hk2_lt
          set ρ₁ := μ₁ + μ₂
          set ρ₂ := ν₁ + ν₂
          have hρ₁_pos : 0 < ρ₁ := by dsimp [ρ₁]; linarith
          have hρ₂_pos : 0 < ρ₂ := by dsimp [ρ₂]; linarith
          let t₁_star : ℝ := (μ₂ / ρ₁) * a₁ + (μ₁ / ρ₁) * b₁
          let t₂_star : ℝ := (ν₂ / ρ₂) * a₂ + (ν₁ / ρ₂) * b₂
          have ht₁_in : a₁ < t₁_star ∧ t₁_star < b₁ := by
            have hsum1 : μ₂ / ρ₁ + μ₁ / ρ₁ = 1 := by
              rw [← add_div, add_comm, div_self (ne_of_gt hρ₁_pos)]
            have hw1 : 0 < μ₁ / ρ₁ := div_pos hμ₁ hρ₁_pos
            have hw2 : 0 < μ₂ / ρ₁ := div_pos hμ₂ hρ₁_pos
            dsimp only [t₁_star]
            exact ⟨by nlinarith, by nlinarith⟩
          have ht₂_in : a₂ < t₂_star ∧ t₂_star < b₂ := by
            have hsum2 : ν₂ / ρ₂ + ν₁ / ρ₂ = 1 := by
              rw [← add_div, add_comm, div_self (ne_of_gt hρ₂_pos)]
            have hw1 : 0 < ν₁ / ρ₂ := div_pos hν₁ hρ₂_pos
            have hw2 : 0 < ν₂ / ρ₂ := div_pos hν₂ hρ₂_pos
            dsimp only [t₂_star]
            exact ⟨by nlinarith, by nlinarith⟩
          have hBotXY : ∀ (s' : Fin 4) (a b w₀ w₁ w₂ r : ℝ),
              r = w₁ + w₂ → 0 < r →
              let u := (w₂ / r) * a + (w₁ / r) * b
              (w₀ • (segFaceTri s' a b ⟨2, by decide⟩).1 +
               w₁ • (segFaceTri s' a b ⟨2, by decide⟩).2.1 +
               w₂ • (segFaceTri s' a b ⟨2, by decide⟩).2.2) 0 =
                r * (pbtcCupPerimPt s' u).1 ∧
              (w₀ • (segFaceTri s' a b ⟨2, by decide⟩).1 +
               w₁ • (segFaceTri s' a b ⟨2, by decide⟩).2.1 +
               w₂ • (segFaceTri s' a b ⟨2, by decide⟩).2.2) 1 =
                r * (pbtcCupPerimPt s' u).2 := by
            intro s' a b w₀ w₁ w₂ r hr_def hr_pos u
            have hne : r ≠ 0 := ne_of_gt hr_pos
            rcases s' with ⟨_ | _ | _ | _ | ns, hs⟩
            · constructor
              · change w₀ * 0 + w₁ * 1 + w₂ * 1 = r * 1
                rw [hr_def]; ring
              · change w₀ * 0 + w₁ * b + w₂ * a = r * ((w₂ / r) * a + (w₁ / r) * b)
                field_simp [hne]; ring
            · constructor
              · change w₀ * 0 + w₁ * (-b) + w₂ * (-a) = r * (-((w₂ / r) * a + (w₁ / r) * b))
                field_simp [hne]; ring
              · change w₀ * 0 + w₁ * 1 + w₂ * 1 = r * 1
                rw [hr_def]; ring
            · constructor
              · change w₀ * 0 + w₁ * (-1) + w₂ * (-1) = r * (-1)
                rw [hr_def]; ring
              · change w₀ * 0 + w₁ * (-b) + w₂ * (-a) = r * (-((w₂ / r) * a + (w₁ / r) * b))
                field_simp [hne]; ring
            · constructor
              · change w₀ * 0 + w₁ * b + w₂ * a = r * ((w₂ / r) * a + (w₁ / r) * b)
                field_simp [hne]; ring
              · change w₀ * 0 + w₁ * (-1) + w₂ * (-1) = r * (-1)
                rw [hr_def]; ring
            · omega
          have hxy1 : (μ₀ • (segTriOf (s₁, k₁, ⟨2, by decide⟩)).1 +
              μ₁ • (segTriOf (s₁, k₁, ⟨2, by decide⟩)).2.1 +
              μ₂ • (segTriOf (s₁, k₁, ⟨2, by decide⟩)).2.2) 0 =
                ρ₁ * (pbtcCupPerimPt s₁ t₁_star).1 ∧
              (μ₀ • (segTriOf (s₁, k₁, ⟨2, by decide⟩)).1 +
              μ₁ • (segTriOf (s₁, k₁, ⟨2, by decide⟩)).2.1 +
              μ₂ • (segTriOf (s₁, k₁, ⟨2, by decide⟩)).2.2) 1 =
                ρ₁ * (pbtcCupPerimPt s₁ t₁_star).2 := by
            dsimp only [segTriOf]
            rw [hgd1_0, hgd1_1]
            exact hBotXY s₁ a₁ b₁ μ₀ μ₁ μ₂ ρ₁ rfl hρ₁_pos
          have hxy2 : (ν₀ • (segTriOf (s₂, k₂, ⟨2, by decide⟩)).1 +
              ν₁ • (segTriOf (s₂, k₂, ⟨2, by decide⟩)).2.1 +
              ν₂ • (segTriOf (s₂, k₂, ⟨2, by decide⟩)).2.2) 0 =
                ρ₂ * (pbtcCupPerimPt s₂ t₂_star).1 ∧
              (ν₀ • (segTriOf (s₂, k₂, ⟨2, by decide⟩)).1 +
              ν₁ • (segTriOf (s₂, k₂, ⟨2, by decide⟩)).2.1 +
              ν₂ • (segTriOf (s₂, k₂, ⟨2, by decide⟩)).2.2) 1 =
                ρ₂ * (pbtcCupPerimPt s₂ t₂_star).2 := by
            dsimp only [segTriOf]
            rw [hgd2_0, hgd2_1]
            exact hBotXY s₂ a₂ b₂ ν₀ ν₁ ν₂ ρ₂ rfl hρ₂_pos
          have h0Eq : ρ₁ * (pbtcCupPerimPt s₁ t₁_star).1 = ρ₂ * (pbtcCupPerimPt s₂ t₂_star).1 := by
            rw [← hxy1.1, ← hxy2.1]; exact congrArg (fun u : R3 => u 0) hEq
          have h1Eq : ρ₁ * (pbtcCupPerimPt s₁ t₁_star).2 = ρ₂ * (pbtcCupPerimPt s₂ t₂_star).2 := by
            rw [← hxy1.2, ← hxy2.2]; exact congrArg (fun u : R3 => u 1) hEq
          have ht1_bd : -1 < t₁_star ∧ t₁_star < 1 := ⟨by linarith, by linarith⟩
          have ht2_bd : -1 < t₂_star ∧ t₂_star < 1 := ⟨by linarith, by linarith⟩
          rcases hPerimRayInj s₁ s₂ ρ₁ ρ₂ t₁_star t₂_star hρ₁_pos hρ₂_pos
              ht1_bd.1 ht1_bd.2 ht2_bd.1 ht2_bd.2 h0Eq h1Eq with ⟨rfl, ht_eq⟩
          have hk_eq : k₁ = k₂ :=
            hIntervalUnique s₁ k₁ k₂ hk1_lt hk2_lt t₁_star ht₁_in.1 ht₁_in.2
              (ht_eq ▸ ht₂_in.1) (ht_eq ▸ ht₂_in.2)
          exact hSkmNe (by rw [hk_eq])
        · have := hz1_bot hm1_2
          have := (hz2_wall hm2_2).1
          linarith
      · by_cases hm2_2 : m₂.val = 2
        · have := (hz1_wall hm1_2).1
          have := hz2_bot hm2_2
          linarith
        · 
          set a₁ := (ts s₁)[k₁]'hk1_0
          set b₁ := (ts s₁)[k₁ + 1]'hk1_lt
          set a₂ := (ts s₂)[k₂]'hk2_0
          set b₂ := (ts s₂)[k₂ + 1]'hk2_lt
          have hlt1 : a₁ < b₁ := (hts s₁).2.2.2.1 k₁ hk1_lt
          have hlt2 : a₂ < b₂ := (hts s₂).2.2.2.1 k₂ hk2_lt
          obtain ⟨ha1_lo, _⟩ := hTsBounds s₁ k₁ hk1_0
          obtain ⟨_, hb1_hi⟩ := hTsBounds s₁ (k₁ + 1) hk1_lt
          obtain ⟨ha2_lo, _⟩ := hTsBounds s₂ k₂ hk2_0
          obtain ⟨_, hb2_hi⟩ := hTsBounds s₂ (k₂ + 1) hk2_lt
          let α₁ : ℝ := if m₁.val = 0 then μ₁ + μ₂ else μ₁
          let α₂ : ℝ := if m₂.val = 0 then ν₁ + ν₂ else ν₁
          have hα₁_in : 0 < α₁ ∧ α₁ < 1 := by
            dsimp only [α₁]; split_ifs <;> exact ⟨by linarith, by linarith⟩
          have hα₂_in : 0 < α₂ ∧ α₂ < 1 := by
            dsimp only [α₂]; split_ifs <;> exact ⟨by linarith, by linarith⟩
          let t₁_star : ℝ := (1 - α₁) * a₁ + α₁ * b₁
          let t₂_star : ℝ := (1 - α₂) * a₂ + α₂ * b₂
          have ht₁_in : a₁ < t₁_star ∧ t₁_star < b₁ := by
            dsimp only [t₁_star]; exact ⟨by nlinarith [hα₁_in.1], by nlinarith [hα₁_in.2]⟩
          have ht₂_in : a₂ < t₂_star ∧ t₂_star < b₂ := by
            dsimp only [t₂_star]; exact ⟨by nlinarith [hα₂_in.1], by nlinarith [hα₂_in.2]⟩
          have hWallEval : ∀ (s : Fin 4) (k : ℕ) (m : Fin 3)
              (hk : k + 1 < (ts s).length) (hm : m.val ≠ 2)
              (w₀ w₁ w₂ : ℝ), 0 < w₀ → 0 < w₁ → 0 < w₂ → w₀ + w₁ + w₂ = 1 →
              let a := (ts s)[k]'(Nat.lt_of_succ_lt hk)
              let b := (ts s)[k + 1]'hk
              let α := if m.val = 0 then w₁ + w₂ else w₁
              let y := w₀ • (segTriOf (s, k, m)).1 + w₁ • (segTriOf (s, k, m)).2.1 +
                w₂ • (segTriOf (s, k, m)).2.2
              (y 0, y 1) = pbtcCupPerimPt s ((1 - α) * a + α * b) ∧
              (m.val = 0 → (1 + y 2) / 2 < α) ∧
              (m.val = 1 → α < (1 + y 2) / 2) := by
            intro s k m hk hm w₀ w₁ w₂ hw₀ hw₁ hw₂ hwsum a b α y
            have hgd_a : (ts s).getD k 0 = a := List.getD_eq_getElem _ 0 (Nat.lt_of_succ_lt hk)
            have hgd_b : (ts s).getD (k + 1) 0 = b := List.getD_eq_getElem _ 0 hk
            have hw₀_eq : w₀ = 1 - w₁ - w₂ := by linarith
            rcases m with ⟨_ | _ | _ | nm, hm⟩
            · refine ⟨?_, fun _ => ?_, fun h => by norm_num at h⟩
              · dsimp [y, segTriOf, segFaceTri, α]
                rw [hgd_a, hgd_b, ← hPerimAffine]
                ext <;> {
                  simp [BraidClosure.mkR3]
                  rw [hw₀_eq]; ring
                }
              · dsimp [y, segTriOf, segFaceTri, α]
                rw [hgd_a, hgd_b]
                change (1 + (w₀ * (-1) + w₁ * (-1) + w₂ * 1)) / 2 < w₁ + w₂
                linarith
            · refine ⟨?_, fun h => by norm_num at h, fun _ => ?_⟩
              · dsimp [y, segTriOf, segFaceTri, α]
                rw [hgd_a, hgd_b, ← hPerimAffine]
                ext <;> {
                  simp [BraidClosure.mkR3]
                  rw [hw₀_eq]; ring
                }
              · dsimp [y, segTriOf, segFaceTri, α]
                rw [hgd_a, hgd_b]
                change w₁ < (1 + (w₀ * (-1) + w₁ * 1 + w₂ * 1)) / 2
                linarith
            · exact absurd rfl hm
            · omega
          obtain ⟨hxy1, hm1_0, hm1_1⟩ :=
            hWallEval s₁ k₁ m₁ hk1_lt hm1_2 μ₀ μ₁ μ₂ hμ₀ hμ₁ hμ₂ hμsum
          obtain ⟨hxy2, hm2_0, hm2_1⟩ :=
            hWallEval s₂ k₂ m₂ hk2_lt hm2_2 ν₀ ν₁ ν₂ hν₀ hν₁ hν₂ hνsum
          have hPerimEq : pbtcCupPerimPt s₁ t₁_star = pbtcCupPerimPt s₂ t₂_star := by
            rw [← hxy1, ← hxy2]
            exact Prod.ext (congrArg (fun u : R3 => u 0) hEq) (congrArg (fun u : R3 => u 1) hEq)
          have ht1_bd : -1 < t₁_star ∧ t₁_star < 1 := ⟨by linarith, by linarith⟩
          have ht2_bd : -1 < t₂_star ∧ t₂_star < 1 := ⟨by linarith, by linarith⟩
          rcases hPerimRayInj s₁ s₂ 1 1 t₁_star t₂_star zero_lt_one zero_lt_one
              ht1_bd.1 ht1_bd.2 ht2_bd.1 ht2_bd.2
              (by simp [congrArg Prod.fst hPerimEq])
              (by simp [congrArg Prod.snd hPerimEq]) with ⟨rfl, ht_eq⟩
          have hk_eq : k₁ = k₂ :=
            hIntervalUnique s₁ k₁ k₂ hk1_lt hk2_lt t₁_star ht₁_in.1 ht₁_in.2
              (ht_eq ▸ ht₂_in.1) (ht_eq ▸ ht₂_in.2)
          subst hk_eq
          have hα_eq : α₁ = α₂ := by
            dsimp only [t₁_star, t₂_star] at ht_eq
            have hsub_ne : b₁ - a₁ ≠ 0 := ne_of_gt (sub_pos.mpr hlt1)
            have : (α₁ - α₂) * (b₁ - a₁) = 0 := by linear_combination ht_eq
            rcases mul_eq_zero.mp this with h0 | h0
            · linarith
            · exact absurd h0 hsub_ne
          have hm_eq : m₁ = m₂ := by
            rcases m₁ with ⟨_ | _ | _ | nm1, hm1⟩
            · rcases m₂ with ⟨_ | _ | _ | nm2, hm2⟩
              · rfl
              · exfalso
                have hlt_a : (1 + (μ₀ • (segTriOf (s₁, k₁, ⟨0, hm1⟩)).1 +
                    μ₁ • (segTriOf (s₁, k₁, ⟨0, hm1⟩)).2.1 +
                    μ₂ • (segTriOf (s₁, k₁, ⟨0, hm1⟩)).2.2) 2) / 2 < μ₁ + μ₂ := by
                  simpa using hm1_0 rfl
                have hgt_a : ν₁ < (1 + (ν₀ • (segTriOf (s₁, k₁, ⟨1, hm2⟩)).1 +
                    ν₁ • (segTriOf (s₁, k₁, ⟨1, hm2⟩)).2.1 +
                    ν₂ • (segTriOf (s₁, k₁, ⟨1, hm2⟩)).2.2) 2) / 2 := by
                  simpa using hm2_1 rfl
                have hα_val : μ₁ + μ₂ = ν₁ := by simpa [α₁, α₂] using hα_eq
                linarith [hzEq, hlt_a, hgt_a, hα_val]
              · exact absurd rfl hm2_2
              · omega
            · rcases m₂ with ⟨_ | _ | _ | nm2, hm2⟩
              · exfalso
                have hgt_a : μ₁ < (1 + (μ₀ • (segTriOf (s₁, k₁, ⟨1, hm1⟩)).1 +
                    μ₁ • (segTriOf (s₁, k₁, ⟨1, hm1⟩)).2.1 +
                    μ₂ • (segTriOf (s₁, k₁, ⟨1, hm1⟩)).2.2) 2) / 2 := by
                  simpa using hm1_1 rfl
                have hlt_a : (1 + (ν₀ • (segTriOf (s₁, k₁, ⟨0, hm2⟩)).1 +
                    ν₁ • (segTriOf (s₁, k₁, ⟨0, hm2⟩)).2.1 +
                    ν₂ • (segTriOf (s₁, k₁, ⟨0, hm2⟩)).2.2) 2) / 2 < ν₁ + ν₂ := by
                  simpa using hm2_0 rfl
                have hα_val : μ₁ = ν₁ + ν₂ := by simpa [α₁, α₂] using hα_eq
                linarith [hzEq, hgt_a, hlt_a, hα_val]
              · rfl
              · exact absurd rfl hm2_2
              · omega
            · exact absurd rfl hm1_2
            · omega
          exact hSkmNe (by rw [hm_eq])

  
  
  
  have hSegEvalFormula : ∀ (s : Fin 4) (L : List ℝ),
      (∀ i j : ℕ, ∀ hij : i < j, ∀ hj : j < L.length, L[i]'(Nat.lt_trans hij hj) < L[j]'hj) →
      ∀ (k : ℕ) (hk : k + 1 < L.length) (t z : ℝ),
        L[k]'(Nat.lt_of_succ_lt hk) ≤ t → t ≤ L[k + 1]'hk → z ∈ Set.Icc (-1 : ℝ) 1 →
        pbtcCupSegEval Φ f₀ s L t z =
          pbtcCupWallInterp (pbtcCupBary3 f₀)
            (Φ (pbtcCupPerimPt s (L[k]'(Nat.lt_of_succ_lt hk))))
            (Φ (pbtcCupPerimPt s (L[k + 1]'hk)))
            ((t - L[k]'(Nat.lt_of_succ_lt hk)) / (L[k + 1]'hk - L[k]'(Nat.lt_of_succ_lt hk)))
            ((1 + z) / 2) := by
    intro s L
    induction L with
    | nil => intro _ k hk; simp at hk
    | cons a tail ih =>
      cases tail with
      | nil => intro _ k hk; simp at hk
      | cons b rest =>
        intro hMonoL k hk t z ht_lo ht_hi hz
        simp only [pbtcCupSegEval]
        cases k with
        | zero =>
          have ht_b : t ≤ b := ht_hi
          rw [if_pos (Or.inr ht_b)]
          rfl
        | succ k' =>
          have hrest_ne : rest ≠ [] := by
            intro hnil
            rw [hnil] at hk
            simp at hk
          by_cases htb : t ≤ b
          · have hk'0 : k' = 0 := by
              by_contra hne0
              have h1lt : 1 < k' + 1 := by omega
              have hblt : b < (a :: b :: rest)[k' + 1]'(Nat.lt_of_succ_lt hk) :=
                hMonoL 1 (k' + 1) h1lt (Nat.lt_of_succ_lt hk)
              linarith
            subst hk'0
            have htb_eq : t = b := le_antisymm htb ht_lo
            subst htb_eq
            rw [if_pos (Or.inr le_rfl)]
            have hab_lt : a < t := hMonoL 0 1 (by omega) (by simp)
            have hab_ne : t - a ≠ 0 := ne_of_gt (sub_pos.mpr hab_lt)
            set c := (a :: t :: rest)[2]'hk
            have hdiv1 : (t - a) / (t - a) = 1 := div_self hab_ne
            have hdiv0 : (t - t) / (c - t) = 0 := by simp
            change pbtcCupWallInterp (pbtcCupBary3 f₀) (Φ (pbtcCupPerimPt s a)) (Φ (pbtcCupPerimPt s t))
                ((t - a) / (t - a)) ((1 + z) / 2) =
              pbtcCupWallInterp (pbtcCupBary3 f₀) (Φ (pbtcCupPerimPt s t)) (Φ (pbtcCupPerimPt s c))
                ((t - t) / (c - t)) ((1 + z) / 2)
            rw [hdiv1, hdiv0]
            set τ := (1 + z) / 2
            have hτ0 : 0 ≤ τ := by dsimp [τ]; linarith [hz.1]
            have hτ1 : τ ≤ 1 := by dsimp [τ]; linarith [hz.2]
            have hmin1 : min (1 : ℝ) ((1 + τ) / 2) = (1 + τ) / 2 := min_eq_right (by linarith)
            have hmin0 : min (0 : ℝ) ((0 + τ) / 2) = 0 := min_eq_left (by linarith)
            dsimp only [pbtcCupWallInterp]
            rw [hmin1, hmin0]
            ext i
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            ring
          · rw [if_neg (by rintro (hr | hb); exact hrest_ne hr; exact htb hb)]
            refine ih ?_ k' (by simpa using hk) t z ht_lo ht_hi hz
            intro i j hij hj
            exact hMonoL (i + 1) (j + 1) (Nat.succ_lt_succ hij) (Nat.succ_lt_succ hj)

  have hSegEndNeg1 : ∀ (s : Fin 4) (z : ℝ), z ∈ Set.Icc (-1 : ℝ) 1 →
      pbtcCupSegEval Φ f₀ s (ts s) (-1) z =
        ((1 - (1 + z) / 2) / 2) • pbtcCupBary3 f₀ +
        ((1 + (1 + z) / 2) / 2) • Φ (pbtcCupPerimPt s (-1)) := by
    intro s z hz
    have hlen : 2 ≤ (ts s).length := (hts s).1
    have hk1 : 0 + 1 < (ts s).length := by omega
    have h0 : 0 < (ts s).length := by omega
    have ht0 : (ts s)[0]'h0 = -1 := (hts s).2.1 h0
    have ht1_gt : (-1 : ℝ) < (ts s)[0 + 1]'hk1 := by
      have := (hts s).2.2.2.1 0 hk1
      linarith [ht0]
    rw [hSegEvalFormula s (ts s) (fun i j hij hj => hTsMono s hij hj) 0 hk1 (-1) z
      (le_of_eq ht0) (le_of_lt ht1_gt) hz]
    rw [ht0, sub_self, zero_div]
    set τ := (1 + z) / 2
    have hτ0 : 0 ≤ τ := by dsimp [τ]; linarith [hz.1]
    have hmin0 : min (0 : ℝ) ((0 + τ) / 2) = 0 := min_eq_left (by linarith)
    dsimp only [pbtcCupWallInterp]
    rw [hmin0]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

  have hSegEndPos1 : ∀ (s : Fin 4) (z : ℝ), z ∈ Set.Icc (-1 : ℝ) 1 →
      pbtcCupSegEval Φ f₀ s (ts s) 1 z =
        ((1 - (1 + z) / 2) / 2) • pbtcCupBary3 f₀ +
        ((1 + (1 + z) / 2) / 2) • Φ (pbtcCupPerimPt s 1) := by
    intro s z hz
    have hlen : 2 ≤ (ts s).length := (hts s).1
    let k := (ts s).length - 2
    have hk1 : k + 1 < (ts s).length := by omega
    have hk0 : k < (ts s).length := Nat.lt_of_succ_lt hk1
    have hk1_eq : k + 1 = (ts s).length - 1 := by omega
    have hL : (ts s).length - 1 < (ts s).length := by omega
    have ht1 : (ts s)[k + 1]'hk1 = 1 := by
      have : (ts s)[k + 1]'hk1 = (ts s)[(ts s).length - 1]'hL := by congr 1
      rw [this, (hts s).2.2.1 hL]
    have ht0_lt : (ts s)[k]'hk0 < 1 := by rw [← ht1]; exact (hts s).2.2.2.1 k hk1
    rw [hSegEvalFormula s (ts s) (fun i j hij hj => hTsMono s hij hj) k hk1 1 z
      (le_of_lt ht0_lt) (le_of_eq ht1.symm) hz]
    rw [ht1, div_self (ne_of_gt (sub_pos.mpr ht0_lt))]
    set τ := (1 + z) / 2
    have hτ1 : τ ≤ 1 := by dsimp [τ]; linarith [hz.2]
    have hmin1 : min (1 : ℝ) ((1 + τ) / 2) = (1 + τ) / 2 := min_eq_right (by linarith)
    dsimp only [pbtcCupWallInterp]
    rw [hmin1]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

  have hCupSideFormula : ∀ (s : Fin 4) (k : ℕ) (hk : k + 1 < (ts s).length)
      (t : ℝ) (y : R3),
      let t₀ := (ts s)[k]'(Nat.lt_of_succ_lt hk)
      let t₁ := (ts s)[k + 1]'hk
      t₀ ≤ t → t ≤ t₁ →
      (y 0, y 1) = pbtcCupPerimPt s t →
      y 2 ∈ Set.Icc (-1 : ℝ) 1 →
      pbtcCupMap Φ f₀ ts y =
        pbtcCupWallInterp (pbtcCupBary3 f₀)
          (Φ (pbtcCupPerimPt s t₀)) (Φ (pbtcCupPerimPt s t₁))
          ((t - t₀) / (t₁ - t₀)) ((1 + y 2) / 2) := by
    intro s k hk t y t₀ t₁ ht_lo ht_hi hy_xy hy_z
    have hk0 : k < (ts s).length := Nat.lt_of_succ_lt hk
    have hlt : t₀ < t₁ := (hts s).2.2.2.1 k hk
    have hsub_pos : 0 < t₁ - t₀ := sub_pos.mpr hlt
    have hsub_ne : t₁ - t₀ ≠ 0 := ne_of_gt hsub_pos
    obtain ⟨ht0_lo, _⟩ := hTsBounds s k hk0
    obtain ⟨_, ht1_hi⟩ := hTsBounds s (k + 1) hk
    have ht_in1 : -1 ≤ t ∧ t ≤ 1 := ⟨by linarith, by linarith⟩
    set α := (t - t₀) / (t₁ - t₀)
    set τ := (1 + y 2) / 2
    have hα0 : 0 ≤ α := div_nonneg (by linarith) (le_of_lt hsub_pos)
    have hα1 : α ≤ 1 := (div_le_one hsub_pos).mpr (by linarith)
    have hτ0 : 0 ≤ τ := by dsimp [τ]; linarith [hy_z.1]
    have hτ1 : τ ≤ 1 := by dsimp [τ]; linarith [hy_z.2]
    have ht_comb : (1 - α) * t₀ + α * t₁ = t := by
      dsimp only [α]; field_simp [hsub_ne]; ring
    have hΦ_xy : Φ (y 0, y 1) =
        (1 - α) • Φ (pbtcCupPerimPt s t₀) + α • Φ (pbtcCupPerimPt s t₁) := by
      rw [hy_xy, ← ht_comb, ← hPerimAffine]
      exact ((hts s).2.2.2.2 k hk).1 α ⟨hα0, hα1⟩
    have hCornerAtNeg1 : t = -1 →
        pbtcCupWallInterp (pbtcCupBary3 f₀) (Φ (pbtcCupPerimPt s t₀)) (Φ (pbtcCupPerimPt s t₁)) α τ =
          ((1 - τ) / 2) • pbtcCupBary3 f₀ + ((1 + τ) / 2) • Φ (y 0, y 1) := by
      intro htm1
      have ht0_eq : t₀ = -1 := le_antisymm (by linarith) ht0_lo
      have hα_zero : α = 0 := by dsimp only [α]; rw [htm1, ht0_eq, sub_self, zero_div]
      rw [hα_zero, hΦ_xy, hα_zero]
      have hmin0 : min (0 : ℝ) ((0 + τ) / 2) = 0 := min_eq_left (by linarith)
      dsimp only [pbtcCupWallInterp]
      rw [hmin0]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hCornerAtPos1 : t = 1 →
        pbtcCupWallInterp (pbtcCupBary3 f₀) (Φ (pbtcCupPerimPt s t₀)) (Φ (pbtcCupPerimPt s t₁)) α τ =
          ((1 - τ) / 2) • pbtcCupBary3 f₀ + ((1 + τ) / 2) • Φ (y 0, y 1) := by
      intro htp1
      have ht1_eq : t₁ = 1 := le_antisymm ht1_hi (by linarith)
      have hα_one : α = 1 := by
        dsimp only [α]
        have h1 : t - t₀ = t₁ - t₀ := by rw [htp1, ht1_eq]
        rw [h1, div_self hsub_ne]
      rw [hα_one, hΦ_xy, hα_one]
      have hmin1 : min (1 : ℝ) ((1 + τ) / 2) = (1 + τ) / 2 := min_eq_right (by linarith)
      dsimp only [pbtcCupWallInterp]
      rw [hmin1]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring

    unfold pbtcCupMap
    by_cases hz1 : y 2 = 1
    · rw [if_pos hz1, hΦ_xy]
      have hτ_eq1 : τ = 1 := by dsimp [τ]; rw [hz1]; norm_num
      rw [hτ_eq1]
      have hmin : min α ((α + 1) / 2) = α := min_eq_left (by linarith)
      dsimp only [pbtcCupWallInterp]
      rw [hmin]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · rw [if_neg hz1]
      by_cases hzm1 : y 2 = -1
      · rw [if_pos hzm1]
        have hρ1 : max (|y 0|) (|y 1|) = 1 := by
          have h0 := congrArg Prod.fst hy_xy
          have h1 := congrArg Prod.snd hy_xy
          have ht_abs : |t| ≤ 1 := abs_le.mpr ht_in1
          rcases s with ⟨_ | _ | _ | _ | ns, hs⟩
          · rw [hPerim0] at h0 h1; dsimp only at h0 h1; rw [h0, h1]; simp [ht_abs]
          · rw [hPerim1] at h0 h1; dsimp only at h0 h1; rw [h0, h1]; simp [abs_neg, ht_abs]
          · rw [hPerim2] at h0 h1; dsimp only at h0 h1; rw [h0, h1]; simp [abs_neg, ht_abs]
          · rw [hPerim3] at h0 h1; dsimp only at h0 h1; rw [h0, h1]; simp [ht_abs]
          · omega
        dsimp only
        rw [hρ1, if_neg one_ne_zero, inv_one, one_mul, one_mul, hΦ_xy]
        have hτ_eq0 : τ = 0 := by dsimp [τ]; rw [hzm1]; norm_num
        rw [hτ_eq0]
        have hmin : min α ((α + 0) / 2) = (α + 0) / 2 := min_eq_right (by linarith)
        dsimp only [pbtcCupWallInterp]
        rw [hmin]
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      · rw [if_neg hzm1]
        rcases s with ⟨_ | _ | _ | _ | ns, hs⟩
        · rw [hPerim0] at hy_xy
          have hy0 : y 0 = 1 := congrArg Prod.fst hy_xy
          have hy1 : y 1 = t := congrArg Prod.snd hy_xy
          rw [if_pos hy0, hy1]
          exact hSegEvalFormula ⟨0, hs⟩ (ts ⟨0, hs⟩) (fun i j hij hj => hTsMono ⟨0, hs⟩ hij hj) k hk t (y 2) ht_lo ht_hi hy_z
        · rw [hPerim1] at hy_xy
          have hy0 : y 0 = -t := congrArg Prod.fst hy_xy
          have hy1 : y 1 = 1 := congrArg Prod.snd hy_xy
          by_cases hx0_1 : y 0 = 1
          · rw [if_pos hx0_1, hy1, hSegEndPos1 0 (y 2) hy_z]
            have htm1 : t = -1 := by linarith
            rw [hCornerAtNeg1 htm1, hx0_1, hy1]
            rfl
          · rw [if_neg hx0_1, if_pos hy1, show -y 0 = t by linarith]
            exact hSegEvalFormula ⟨1, hs⟩ (ts ⟨1, hs⟩) (fun i j hij hj => hTsMono ⟨1, hs⟩ hij hj) k hk t (y 2) ht_lo ht_hi hy_z
        · rw [hPerim2] at hy_xy
          have hy0 : y 0 = -1 := congrArg Prod.fst hy_xy
          have hy1 : y 1 = -t := congrArg Prod.snd hy_xy
          have hx0_ne1 : y 0 ≠ 1 := by linarith
          rw [if_neg hx0_ne1]
          by_cases hx1_1 : y 1 = 1
          · rw [if_pos hx1_1, show -y 0 = 1 by linarith, hSegEndPos1 1 (y 2) hy_z]
            have htm1 : t = -1 := by linarith
            rw [hCornerAtNeg1 htm1, hy0, hx1_1]
            rfl
          · rw [if_neg hx1_1, if_pos hy0, show -y 1 = t by linarith]
            exact hSegEvalFormula ⟨2, hs⟩ (ts ⟨2, hs⟩) (fun i j hij hj => hTsMono ⟨2, hs⟩ hij hj) k hk t (y 2) ht_lo ht_hi hy_z
        · rw [hPerim3] at hy_xy
          have hy0 : y 0 = t := congrArg Prod.fst hy_xy
          have hy1 : y 1 = -1 := congrArg Prod.snd hy_xy
          have hx1_ne1 : y 1 ≠ 1 := by linarith
          by_cases hx0_1 : y 0 = 1
          · rw [if_pos hx0_1, hy1, hSegEndNeg1 0 (y 2) hy_z]
            have htp1 : t = 1 := by linarith
            rw [hCornerAtPos1 htp1, hx0_1, hy1]
            rfl
          · rw [if_neg hx0_1, if_neg hx1_ne1]
            by_cases hx0_m1 : y 0 = -1
            · rw [if_pos hx0_m1, show -y 1 = 1 by linarith, hSegEndPos1 2 (y 2) hy_z]
              have htm1 : t = -1 := by linarith
              rw [hCornerAtNeg1 htm1, hx0_m1, hy1]
              rfl
            · rw [if_neg hx0_m1, hy0]
              exact hSegEvalFormula ⟨3, hs⟩ (ts ⟨3, hs⟩) (fun i j hij hj => hTsMono ⟨3, hs⟩ hij hj) k hk t (y 2) ht_lo ht_hi hy_z
        · omega

  have hCupBaryAff : ∀ P ∈ faceTris, ∀ μ₀ μ₁ μ₂ : ℝ,
      0 ≤ μ₀ → 0 ≤ μ₁ → 0 ≤ μ₂ → μ₀ + μ₁ + μ₂ = 1 →
      pbtcCupMap Φ f₀ ts (μ₀ • P.1 + μ₁ • P.2.1 + μ₂ • P.2.2) =
        μ₀ • pbtcCupMap Φ f₀ ts P.1 + μ₁ • pbtcCupMap Φ f₀ ts P.2.1 +
          μ₂ • pbtcCupMap Φ f₀ ts P.2.2 := by
    intro P hP μ₀ μ₁ μ₂ hμ₀ hμ₁ hμ₂ hμsum
    have hTopEval : ∀ x : R3, x 2 = 1 → pbtcCupMap Φ f₀ ts x = Φ (x 0, x 1) := by
      intro x hx2
      unfold pbtcCupMap
      exact if_pos hx2
    rcases List.mem_append.mp hP with hTop | hSeg
    · rcases List.mem_map.mp hTop with ⟨T, hT, rfl⟩
      obtain ⟨A, hA⟩ := hAff T hT
      set y := μ₀ • (topFaceTri T).1 + μ₁ • (topFaceTri T).2.1 + μ₂ • (topFaceTri T).2.2
      have hy2 : y 2 = 1 := by
        change μ₀ * 1 + μ₁ * 1 + μ₂ * 1 = 1
        linarith
      have hxy : (y 0, y 1) = μ₀ • T.1 + μ₁ • T.2.1 + μ₂ • T.2.2 := by
        ext <;> simp [y, topFaceTri, BraidClosure.mkR3]
      have hxy_mem : (y 0, y 1) ∈ triHull2D T :=
        (hBary2D_iff T _).mpr ⟨μ₀, μ₁, μ₂, hμ₀, hμ₁, hμ₂, hμsum, hxy⟩
      have hv1 : T.1 ∈ triHull2D T := subset_convexHull ℝ _ (Or.inl rfl)
      have hv2 : T.2.1 ∈ triHull2D T := subset_convexHull ℝ _ (Or.inr (Or.inl rfl))
      have hv3 : T.2.2 ∈ triHull2D T := subset_convexHull ℝ _ (Or.inr (Or.inr rfl))
      rw [hTopEval y hy2,
        hTopEval (topFaceTri T).1 rfl,
        hTopEval (topFaceTri T).2.1 rfl,
        hTopEval (topFaceTri T).2.2 rfl]
      change Φ (y 0, y 1) = μ₀ • Φ T.1 + μ₁ • Φ T.2.1 + μ₂ • Φ T.2.2
      rw [hA hxy_mem, hA hv1, hA hv2, hA hv3, hxy]
      have hvadd : μ₀ • T.1 + μ₁ • T.2.1 + μ₂ • T.2.2 =
          (μ₁ • (T.2.1 -ᵥ T.1) + μ₂ • (T.2.2 -ᵥ T.1)) +ᵥ T.1 := by
        have hμ₀_eq : μ₀ = 1 - μ₁ - μ₂ := by linarith
        rw [hμ₀_eq]
        ext <;> simp [vadd_eq_add, vsub_eq_sub] <;> ring
      rw [hvadd, AffineMap.map_vadd, map_add, map_smul, map_smul,
        AffineMap.linear_apply_vsub, AffineMap.linear_apply_vsub]
      have hμ₀_eq : μ₀ = 1 - μ₁ - μ₂ := by linarith
      rw [hμ₀_eq]
      ext i
      simp only [vadd_eq_add, vsub_eq_sub, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · rcases List.mem_map.mp hSeg with ⟨⟨s, k, m⟩, hskm, rfl⟩
      have hk1 : k + 1 < (ts s).length := (hSegIdx_iff (s, k, m)).mp hskm
      have hk0 : k < (ts s).length := Nat.lt_of_succ_lt hk1
      have hgd0 : (ts s).getD k 0 = (ts s)[k]'hk0 := List.getD_eq_getElem _ 0 hk0
      have hgd1 : (ts s).getD (k + 1) 0 = (ts s)[k + 1]'hk1 := List.getD_eq_getElem _ 0 hk1
      set t₀ := (ts s)[k]'hk0
      set t₁ := (ts s)[k + 1]'hk1
      have hlt : t₀ < t₁ := (hts s).2.2.2.1 k hk1
      have hsub_ne : t₁ - t₀ ≠ 0 := ne_of_gt (sub_pos.mpr hlt)
      set p₀ := pbtcCupPerimPt s t₀
      set p₁ := pbtcCupPerimPt s t₁
      set w₀ := Φ p₀
      set w₁ := Φ p₁
      set b_f₀ := pbtcCupBary3 f₀
      let S_lo : R3 := BraidClosure.mkR3 p₀.1 p₀.2 (-1)
      let E_lo : R3 := BraidClosure.mkR3 p₁.1 p₁.2 (-1)
      let E_hi : R3 := BraidClosure.mkR3 p₁.1 p₁.2 1
      let S_hi : R3 := BraidClosure.mkR3 p₀.1 p₀.2 1
      let O_bot : R3 := BraidClosure.mkR3 0 0 (-1)
      have hVal_Slo : pbtcCupMap Φ f₀ ts S_lo = (1 / 2 : ℝ) • b_f₀ + (1 / 2 : ℝ) • w₀ := by
        rw [hCupSideFormula s k hk1 t₀ S_lo le_rfl (le_of_lt hlt) rfl ⟨le_rfl, show (-1 : ℝ) ≤ 1 by norm_num⟩]
        have h0 : (t₀ - t₀) / (t₁ - t₀) = 0 := by simp
        have hτ : (1 + S_lo 2) / 2 = 0 := by change (1 + (-1 : ℝ)) / 2 = 0; norm_num
        rw [h0, hτ]
        dsimp only [pbtcCupWallInterp]
        rw [show min (0 : ℝ) ((0 + 0) / 2) = 0 by norm_num]
        ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hVal_Elo : pbtcCupMap Φ f₀ ts E_lo = (1 / 2 : ℝ) • b_f₀ + (1 / 2 : ℝ) • w₁ := by
        rw [hCupSideFormula s k hk1 t₁ E_lo (le_of_lt hlt) le_rfl rfl ⟨le_rfl, show (-1 : ℝ) ≤ 1 by norm_num⟩]
        have h1 : (t₁ - t₀) / (t₁ - t₀) = 1 := div_self hsub_ne
        have hτ : (1 + E_lo 2) / 2 = 0 := by change (1 + (-1 : ℝ)) / 2 = 0; norm_num
        rw [h1, hτ]
        dsimp only [pbtcCupWallInterp]
        rw [show min (1 : ℝ) ((1 + 0) / 2) = 1 / 2 by norm_num]
        ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hVal_Ehi : pbtcCupMap Φ f₀ ts E_hi = w₁ := hTopEval E_hi rfl
      have hVal_Shi : pbtcCupMap Φ f₀ ts S_hi = w₀ := hTopEval S_hi rfl
      have hμ₀_eq : μ₀ = 1 - μ₁ - μ₂ := by linarith

      dsimp only [segTriOf]
      rw [hgd0, hgd1]
      rcases m with ⟨_ | _ | _ | nm, hm⟩
      · 
        change pbtcCupMap Φ f₀ ts (μ₀ • S_lo + μ₁ • E_lo + μ₂ • E_hi) =
          μ₀ • pbtcCupMap Φ f₀ ts S_lo + μ₁ • pbtcCupMap Φ f₀ ts E_lo +
          μ₂ • pbtcCupMap Φ f₀ ts E_hi
        rw [hVal_Slo, hVal_Elo, hVal_Ehi]
        set y := μ₀ • S_lo + μ₁ • E_lo + μ₂ • E_hi
        let t_y : ℝ := (1 - (μ₁ + μ₂)) * t₀ + (μ₁ + μ₂) * t₁
        have hty_lo : t₀ ≤ t_y := by dsimp [t_y]; nlinarith [add_nonneg hμ₁ hμ₂]
        have hty_hi : t_y ≤ t₁ := by dsimp [t_y]; nlinarith [hμ₀, hμsum]
        have hy_xy : (y 0, y 1) = pbtcCupPerimPt s t_y := by
          dsimp only [t_y]
          rw [← hPerimAffine]
          ext <;> {
            simp [y, S_lo, E_lo, E_hi, p₀, p₁, BraidClosure.mkR3]
            rw [hμ₀_eq]; ring
          }
        have hy_z_eq : y 2 = 2 * μ₂ - 1 := by
          change μ₀ * (-1) + μ₁ * (-1) + μ₂ * 1 = 2 * μ₂ - 1
          linarith
        have hy_z_in : y 2 ∈ Set.Icc (-1 : ℝ) 1 := by
          rw [hy_z_eq]; exact ⟨by linarith, by linarith⟩
        rw [hCupSideFormula s k hk1 t_y y hty_lo hty_hi hy_xy hy_z_in]
        have hα_y : (t_y - t₀) / (t₁ - t₀) = μ₁ + μ₂ := by
          dsimp only [t_y]; field_simp [hsub_ne]; ring
        have hτ_y : (1 + y 2) / 2 = μ₂ := by rw [hy_z_eq]; ring
        rw [hα_y, hτ_y]
        have hmin : min (μ₁ + μ₂) (((μ₁ + μ₂) + μ₂) / 2) = μ₁ / 2 + μ₂ := by
          rw [min_eq_right (by linarith)]; ring
        dsimp only [pbtcCupWallInterp]
        rw [hmin, hμ₀_eq]
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      · 
        change pbtcCupMap Φ f₀ ts (μ₀ • S_lo + μ₁ • E_hi + μ₂ • S_hi) =
          μ₀ • pbtcCupMap Φ f₀ ts S_lo + μ₁ • pbtcCupMap Φ f₀ ts E_hi +
          μ₂ • pbtcCupMap Φ f₀ ts S_hi
        rw [hVal_Slo, hVal_Ehi, hVal_Shi]
        set y := μ₀ • S_lo + μ₁ • E_hi + μ₂ • S_hi
        let t_y : ℝ := (1 - μ₁) * t₀ + μ₁ * t₁
        have hty_lo : t₀ ≤ t_y := by dsimp [t_y]; nlinarith [hμ₁]
        have hty_hi : t_y ≤ t₁ := by dsimp [t_y]; nlinarith [hμ₀, hμ₂, hμsum]
        have hy_xy : (y 0, y 1) = pbtcCupPerimPt s t_y := by
          dsimp only [t_y]
          rw [← hPerimAffine]
          ext <;> {
            simp [y, S_lo, E_hi, S_hi, p₀, p₁, BraidClosure.mkR3]
            rw [hμ₀_eq]; ring
          }
        have hy_z_eq : y 2 = 2 * (μ₁ + μ₂) - 1 := by
          change μ₀ * (-1) + μ₁ * 1 + μ₂ * 1 = 2 * (μ₁ + μ₂) - 1
          linarith
        have hy_z_in : y 2 ∈ Set.Icc (-1 : ℝ) 1 := by
          rw [hy_z_eq]; exact ⟨by linarith, by linarith⟩
        rw [hCupSideFormula s k hk1 t_y y hty_lo hty_hi hy_xy hy_z_in]
        have hα_y : (t_y - t₀) / (t₁ - t₀) = μ₁ := by
          dsimp only [t_y]; field_simp [hsub_ne]; ring
        have hτ_y : (1 + y 2) / 2 = μ₁ + μ₂ := by rw [hy_z_eq]; ring
        rw [hα_y, hτ_y]
        have hmin : min μ₁ ((μ₁ + (μ₁ + μ₂)) / 2) = μ₁ := min_eq_left (by linarith)
        dsimp only [pbtcCupWallInterp]
        rw [hmin, hμ₀_eq]
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      · 
        change pbtcCupMap Φ f₀ ts (μ₀ • O_bot + μ₁ • E_lo + μ₂ • S_lo) =
          μ₀ • pbtcCupMap Φ f₀ ts O_bot + μ₁ • pbtcCupMap Φ f₀ ts E_lo +
          μ₂ • pbtcCupMap Φ f₀ ts S_lo
        have hVal_Obot : pbtcCupMap Φ f₀ ts O_bot = b_f₀ := by
          unfold pbtcCupMap
          have hz_ne1 : O_bot 2 ≠ 1 := by change (-1 : ℝ) ≠ 1; norm_num
          have hz_eqm1 : O_bot 2 = -1 := rfl
          have hρ0 : max (|O_bot 0|) (|O_bot 1|) = 0 := by
            change max (|(0 : ℝ)|) (|(0 : ℝ)|) = 0; norm_num
          rw [if_neg hz_ne1, if_pos hz_eqm1]
          dsimp only
          rw [hρ0, if_pos rfl]
        rw [hVal_Obot, hVal_Elo, hVal_Slo]
        set y := μ₀ • O_bot + μ₁ • E_lo + μ₂ • S_lo
        have hy2 : y 2 = -1 := by
          change μ₀ * (-1) + μ₁ * (-1) + μ₂ * (-1) = -1
          linarith
        have hy2_ne1 : y 2 ≠ 1 := by rw [hy2]; norm_num
        obtain ⟨ht0_lo, ht0_hi⟩ := hTsBounds s k hk0
        obtain ⟨ht1_lo, ht1_hi⟩ := hTsBounds s (k + 1) hk1
        have ht0_abs : |t₀| ≤ 1 := abs_le.mpr ⟨ht0_lo, ht0_hi⟩
        have ht1_abs : |t₁| ≤ 1 := abs_le.mpr ⟨ht1_lo, ht1_hi⟩
        have hCombAbs : ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 → |μ₁ * a + μ₂ * b| ≤ μ₁ + μ₂ := by
          intro a b ha hb
          calc |μ₁ * a + μ₂ * b|
              ≤ |μ₁ * a| + |μ₂ * b| := abs_add_le _ _
            _ = μ₁ * |a| + μ₂ * |b| := by rw [abs_mul, abs_mul, abs_of_nonneg hμ₁, abs_of_nonneg hμ₂]
            _ ≤ μ₁ * 1 + μ₂ * 1 := add_le_add (mul_le_mul_of_nonneg_left ha hμ₁) (mul_le_mul_of_nonneg_left hb hμ₂)
            _ = μ₁ + μ₂ := by ring
        have hρ_perim : ∀ (s' : Fin 4) (a b : ℝ), |a| ≤ 1 → |b| ≤ 1 →
            max (|μ₁ * (pbtcCupPerimPt s' b).1 + μ₂ * (pbtcCupPerimPt s' a).1|)
                (|μ₁ * (pbtcCupPerimPt s' b).2 + μ₂ * (pbtcCupPerimPt s' a).2|) = μ₁ + μ₂ := by
          intro s' a b ha hb
          rcases s' with ⟨_ | _ | _ | _ | ns, hs⟩
          · rw [hPerim0, hPerim0]; dsimp only
            rw [show μ₁ * 1 + μ₂ * 1 = μ₁ + μ₂ by ring, abs_of_nonneg (add_nonneg hμ₁ hμ₂)]
            exact max_eq_left (hCombAbs b a hb ha)
          · rw [hPerim1, hPerim1]; dsimp only
            rw [show μ₁ * 1 + μ₂ * 1 = μ₁ + μ₂ by ring, abs_of_nonneg (add_nonneg hμ₁ hμ₂)]
            exact max_eq_right (hCombAbs (-b) (-a) (by rwa [abs_neg]) (by rwa [abs_neg]))
          · rw [hPerim2, hPerim2]; dsimp only
            rw [show μ₁ * (-1) + μ₂ * (-1) = -(μ₁ + μ₂) by ring, abs_neg, abs_of_nonneg (add_nonneg hμ₁ hμ₂)]
            exact max_eq_left (hCombAbs (-b) (-a) (by rwa [abs_neg]) (by rwa [abs_neg]))
          · rw [hPerim3, hPerim3]; dsimp only
            rw [show μ₁ * (-1) + μ₂ * (-1) = -(μ₁ + μ₂) by ring, abs_neg, abs_of_nonneg (add_nonneg hμ₁ hμ₂)]
            exact max_eq_right (hCombAbs b a hb ha)
          · omega
        have hρ_eq : max (|y 0|) (|y 1|) = μ₁ + μ₂ := by
          have hy0 : y 0 = μ₁ * p₁.1 + μ₂ * p₀.1 := by
            change μ₀ * 0 + μ₁ * p₁.1 + μ₂ * p₀.1 = _; ring
          have hy1 : y 1 = μ₁ * p₁.2 + μ₂ * p₀.2 := by
            change μ₀ * 0 + μ₁ * p₁.2 + μ₂ * p₀.2 = _; ring
          rw [hy0, hy1]
          exact hρ_perim s t₀ t₁ ht0_abs ht1_abs
        unfold pbtcCupMap
        rw [if_neg hy2_ne1, if_pos hy2]
        dsimp only
        rw [hρ_eq]
        by_cases hρ0 : μ₁ + μ₂ = 0
        · rw [if_pos hρ0]
          have h1 : μ₁ = 0 := by linarith
          have h2 : μ₂ = 0 := by linarith
          have h0 : μ₀ = 1 := by linarith
          rw [h0, h1, h2]
          simp [b_f₀]
        · rw [if_neg hρ0]
          set ρ := μ₁ + μ₂
          have hρ_pos : 0 < ρ := lt_of_le_of_ne (add_nonneg hμ₁ hμ₂) (Ne.symm hρ0)
          have hρ_ne : ρ ≠ 0 := ne_of_gt hρ_pos
          have hxy_norm : (ρ⁻¹ * y 0, ρ⁻¹ * y 1) = (1 - μ₁ / ρ) • p₀ + (μ₁ / ρ) • p₁ := by
            have hμ₂_div : μ₂ / ρ = 1 - μ₁ / ρ := by
              field_simp [hρ_ne]
              dsimp only [ρ]
              ring
            ext
            · change ρ⁻¹ * (μ₀ * 0 + μ₁ * p₁.1 + μ₂ * p₀.1) = (1 - μ₁ / ρ) * p₀.1 + (μ₁ / ρ) * p₁.1
              rw [← hμ₂_div]; field_simp [hρ_ne]; ring
            · change ρ⁻¹ * (μ₀ * 0 + μ₁ * p₁.2 + μ₂ * p₀.2) = (1 - μ₁ / ρ) * p₀.2 + (μ₁ / ρ) * p₁.2
              rw [← hμ₂_div]; field_simp [hρ_ne]; ring
          have hΦ_bot : Φ (ρ⁻¹ * y 0, ρ⁻¹ * y 1) = (1 - μ₁ / ρ) • w₀ + (μ₁ / ρ) • w₁ := by
            rw [hxy_norm]
            exact ((hts s).2.2.2.2 k hk1).1 (μ₁ / ρ)
              ⟨div_nonneg hμ₁ (le_of_lt hρ_pos), (div_le_one hρ_pos).mpr (by dsimp [ρ]; linarith)⟩
          rw [hΦ_bot, hμ₀_eq]
          ext i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, b_f₀]
          field_simp [hρ_ne]
          dsimp only [ρ]
          ring
      · omega

  exact hConeEngine hFaceNe hFaceProps hFaceCover hFaceDisj hCupBaryAff

