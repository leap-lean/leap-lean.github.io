import ChallengeDeps
import Mathlib
import Submission.TraceSibling.Part14

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem two_component_pl_homotopy_and_subdiv_engine (hAvoidIso : AvoidPLChainIsoProp) :
    (∀ (V : List R3) (ε : ℝ),
      IsSimplePoly V → ValidRoundingRadius V ε →
      ∃ K : Knot, K.curve = smoothCornerRound V ε) ∧
    (∀ (planes : List (R3 × ℝ)) (V : List R3),
      3 ≤ V.length → Relation.ReflTransGen OpenSegSubdivStep V (subdivPoly planes V)) ∧
    (∀ (avoid : Set R3), IsClosed avoid →
      ∀ (V W : List R3),
        IsSimplePoly V →
        Disjoint (plPolyImage V) avoid →
        Relation.ReflTransGen OpenSegSubdivStep V W →
        IsSimplePoly W ∧
        plPolyImage W = plPolyImage V ∧
        ∀ (ε₁ ε₂ : ℝ),
          ValidRoundingRadius V ε₁ →
          ValidRoundingRadius W ε₂ →
          (∀ k : Fin V.length, Disjoint (cornerTri V ε₁ k) avoid) →
          (∀ k : Fin W.length, Disjoint (cornerTri W ε₂ k) avoid) →
          ∀ (K₁ K₂ : Knot),
            K₁.curve = smoothCornerRound V ε₁ →
            K₂.curve = smoothCornerRound W ε₂ →
            ∃ Ψ : AmbientIsotopy,
              (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ avoid, Ψ.H t x = x) ∧
              Ψ.H 1 '' Set.range K₁.curve = Set.range K₂.curve) ∧
    (∀ (B₀ B₁ G₀ G₁ : List R3),
      B₁.length = B₀.length →
      G₁.length = G₀.length →
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        IsSimplePoly (lerpVerts B₀ B₁ s) ∧
        IsSimplePoly (lerpVerts G₀ G₁ s) ∧
        Disjoint (plPolyImage (lerpVerts B₀ B₁ s)) (plPolyImage (lerpVerts G₀ G₁ s)) ∧
        Disjoint (plPolyImage (lerpVerts B₀ B₁ s)) rbgTorus3 ∧
        Disjoint (plPolyImage (lerpVerts G₀ G₁ s)) rbgTorus3) →
      ∀ (K_B₀ K_G₀ : Knot) (ε_B₀ ε_G₀ : ℝ),
        ValidRoundingRadius B₀ ε_B₀ →
        ValidRoundingRadius G₀ ε_G₀ →
        K_B₀.curve = smoothCornerRound B₀ ε_B₀ →
        K_G₀.curve = smoothCornerRound G₀ ε_G₀ →
        Disjoint (polyRoundEnv B₀ ε_B₀) (polyRoundEnv G₀ ε_G₀) →
        Disjoint (polyRoundEnv B₀ ε_B₀) rbgTorus3 →
        Disjoint (polyRoundEnv G₀ ε_G₀) rbgTorus3 →
        ∃ (K_B₁ K_G₁ : Knot) (ε₁ : ℝ),
          0 < ε₁ ∧
          ε₁ ≤ 1 / 8 ∧
          ValidRoundingRadius B₁ ε₁ ∧
          ValidRoundingRadius G₁ ε₁ ∧
          K_B₁.curve = smoothCornerRound B₁ ε₁ ∧
          K_G₁.curve = smoothCornerRound G₁ ε₁ ∧
          Disjoint (polyRoundEnv B₁ ε₁) (polyRoundEnv G₁ ε₁) ∧
          Disjoint (polyRoundEnv B₁ ε₁) rbgTorus3 ∧
          Disjoint (polyRoundEnv G₁ ε₁) rbgTorus3 ∧
          RBGAnnulusChain K_B₀ 0 K_G₀ 0 K_B₁ 0 K_G₁ 0) :=
by
  have hFamSliceKnot : ∀ (Γ : ℝ → ℝ → R3) (t₀ : ℝ),
      IsSmoothKnotFamily Γ → t₀ ∈ Set.Icc (0 : ℝ) 1 →
      ∃ K : Knot, K.curve = Γ t₀ := by
    intro Γ t₀ hFam ht₀
    have h_pair : ContDiff ℝ (⊤ : ℕ∞) (fun θ : ℝ => (t₀, θ)) :=
      contDiff_const.prodMk contDiff_id
    have h_sm : ContDiff ℝ (⊤ : ℕ∞) (Γ t₀) := by
      have hc := hFam.1.comp h_pair
      exact hc
    exact ⟨{
      curve := Γ t₀
      smooth := h_sm
      periodic := hFam.2.1 t₀ ht₀
      injOn := hFam.2.2.1 t₀ ht₀
      immersion := hFam.2.2.2 t₀ ht₀
    }, rfl⟩

  have hMkKnot : ∀ (V : List R3) (ε : ℝ),
      IsSimplePoly V → ValidRoundingRadius V ε →
      ∃ K : Knot, K.curve = smoothCornerRound V ε := by
    intro V ε hSimp hValid
    have hFam : IsSmoothKnotFamily (fun _ θ => smoothCornerRound V ε θ) :=
      parametric_corner_round_knot_family V.length (fun _ => V) (fun _ => ε)
        (fun _ => rfl) (fun _ => contDiff_const) contDiff_const
        (fun _ => ⟨hValid.2.1, hValid.2.2.1⟩) (fun _ _ => hSimp) (fun _ _ => hValid)
    obtain ⟨K, hK⟩ :=
      hFamSliceKnot (fun _ θ => smoothCornerRound V ε θ) 0 hFam ⟨le_rfl, zero_le_one⟩
    exact ⟨K, funext (fun θ => congrFun hK θ)⟩

  have hSymm_smooth : ContDiff ℝ (⊤ : ℕ∞) symmStep := by
    unfold symmStep
    have hT : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
    exact ((hT.add contDiff_const).sub (hT.comp (contDiff_const.sub contDiff_id))).div_const 2

  have hSymm_zero : symmStep 0 = 0 := by
    unfold symmStep
    rw [Real.smoothTransition.zero_of_nonpos (by norm_num),
      sub_zero, Real.smoothTransition.one_of_one_le (by norm_num)]
    norm_num

  have hSymm_one : symmStep 1 = 1 := by
    unfold symmStep
    rw [Real.smoothTransition.one_of_one_le (by norm_num),
      sub_self, Real.smoothTransition.zero_of_nonpos (by norm_num)]
    norm_num

  have hSymm_bounds : ∀ t : ℝ, symmStep t ∈ Set.Icc (0 : ℝ) 1 := by
    intro t
    unfold symmStep
    have h0a : 0 ≤ Real.smoothTransition t := Real.smoothTransition.nonneg t
    have h1a : Real.smoothTransition t ≤ 1 := Real.smoothTransition.le_one t
    have h0b : 0 ≤ Real.smoothTransition (1 - t) := Real.smoothTransition.nonneg (1 - t)
    have h1b : Real.smoothTransition (1 - t) ≤ 1 := Real.smoothTransition.le_one (1 - t)
    exact ⟨by linarith, by linarith⟩

  have hLerp_len : ∀ (U₀ U₁ : List R3) (s : ℝ),
      U₁.length = U₀.length → (lerpVerts U₀ U₁ s).length = U₀.length := by
    intro U₀ U₁ s hLen
    simp [lerpVerts, hLen]

  have hLerp_zero : ∀ (U₀ U₁ : List R3),
      U₁.length = U₀.length → lerpVerts U₀ U₁ 0 = U₀ := by
    intro U₀ U₁ hLen
    apply List.ext_getElem (hLerp_len U₀ U₁ 0 hLen)
    intro i hi₁ hi₂
    simp [lerpVerts]

  have hLerp_one : ∀ (U₀ U₁ : List R3),
      U₁.length = U₀.length → lerpVerts U₀ U₁ 1 = U₁ := by
    intro U₀ U₁ hLen
    apply List.ext_getElem (by rw [hLerp_len U₀ U₁ 1 hLen, hLen])
    intro i hi₁ hi₂
    simp [lerpVerts]

  have hLerp_self : ∀ (U : List R3) (s : ℝ), lerpVerts U U s = U := by
    intro U s
    apply List.ext_getElem (hLerp_len U U s rfl)
    intro i hi₁ hi₂
    simp only [lerpVerts, List.getElem_zipWith]
    rw [sub_smul, one_smul, sub_add_cancel]

  have hPlCurve_per : ∀ (W : List R3), W.length ≠ 0 → ∀ t : ℝ,
      plCurve W (t + (W.length : ℝ)) = plCurve W t := by
    intro W hW t
    have hn_pos : (0 : ℝ) < (W.length : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hW)
    have hdiv : (t + (W.length : ℝ)) / (W.length : ℝ) = t / (W.length : ℝ) + 1 := by
      rw [add_div, div_self (ne_of_gt hn_pos)]
    have hs_eq : (t + (W.length : ℝ)) -
        (W.length : ℝ) * (Int.floor ((t + (W.length : ℝ)) / (W.length : ℝ)) : ℝ) =
        t - (W.length : ℝ) * (Int.floor (t / (W.length : ℝ)) : ℝ) := by
      rw [hdiv, Int.floor_add_one]
      push_cast
      ring
    unfold plCurve
    simp only [hW, ↓reduceDIte, hs_eq]

  have hPlCurve_unit : ∀ (W : List R3) (m : ℕ) (hm : m < W.length) (β : ℝ),
      β ∈ Set.Ico (0 : ℝ) 1 →
      plCurve W ((m : ℝ) + β) =
        (1 - β) • W[m]'hm +
          β • W[(m + 1) % W.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hm)) := by
    intro W m hm β hβ
    have hW_pos : 0 < W.length := Nat.zero_lt_of_lt hm
    have hW_ne : W.length ≠ 0 := Nat.ne_of_gt hW_pos
    have hn_pos : (0 : ℝ) < (W.length : ℝ) := Nat.cast_pos.mpr hW_pos
    have hm1_le : ((m + 1 : ℕ) : ℝ) ≤ (W.length : ℝ) := Nat.cast_le.mpr hm
    have ht_nonneg : 0 ≤ (m : ℝ) + β := add_nonneg (Nat.cast_nonneg m) hβ.1
    have ht_lt : (m : ℝ) + β < (W.length : ℝ) := by
      push_cast at hm1_le
      linarith [hβ.2]
    have hfl_div : Int.floor (((m : ℝ) + β) / (W.length : ℝ)) = 0 :=
      Int.floor_eq_iff.mpr
        ⟨by simp [div_nonneg ht_nonneg (le_of_lt hn_pos)],
         by simpa using (div_lt_one hn_pos).mpr ht_lt⟩
    have hs_eq : ((m : ℝ) + β) -
        (W.length : ℝ) * (Int.floor (((m : ℝ) + β) / (W.length : ℝ)) : ℝ) =
        (m : ℝ) + β := by
      rw [hfl_div]
      ring
    have hfl_s : Int.floor ((m : ℝ) + β) = (m : ℤ) :=
      Int.floor_eq_iff.mpr ⟨by push_cast; linarith [hβ.1], by push_cast; linarith [hβ.2]⟩
    unfold plCurve
    simp only [hW_ne, ↓reduceDIte, hs_eq, hfl_s, Int.toNat_natCast,
      add_sub_cancel_left, Nat.mod_eq_of_lt hm]

  have hPlCurve_nat : ∀ (W : List R3) (m : ℕ) (hm : m < W.length),
      plCurve W (m : ℝ) = W[m]'hm := by
    intro W m hm
    have h := hPlCurve_unit W m hm 0 ⟨le_rfl, zero_lt_one⟩
    simpa using h

  have hSubdivPolyChain : ∀ (planes : List (R3 × ℝ)) (V : List R3),
      3 ≤ V.length → Relation.ReflTransGen OpenSegSubdivStep V (subdivPoly planes V) := by
    have hRot_openSeg : ∀ (A B : List R3),
        Relation.ReflTransGen OpenSegSubdivStep (A ++ B) (B ++ A) := by
      intro A
      induction A with
      | nil =>
          intro B
          simp only [List.nil_append, List.append_nil]
          exact Relation.ReflTransGen.refl
      | cons a as ih =>
          intro B
          have h1 : Relation.ReflTransGen OpenSegSubdivStep
              ((a :: as) ++ B) (as ++ (B ++ [a])) := by
            have hstep : OpenSegSubdivStep (a :: (as ++ B)) ((as ++ B) ++ [a]) :=
              Or.inl ⟨a, as ++ B, rfl, rfl⟩
            simpa only [List.cons_append, List.append_assoc] using
              Relation.ReflTransGen.single hstep
          have h2 : Relation.ReflTransGen OpenSegSubdivStep
              (as ++ (B ++ [a])) (B ++ (a :: as)) := by
            simpa only [List.append_assoc, List.singleton_append] using ih (B ++ [a])
          exact Relation.ReflTransGen.trans h1 h2
    have hSort_cut : ∀ (planes : List (R3 × ℝ)) (X Y : R3),
        ∃ ts_tail : List ℝ,
          List.Pairwise (· < ·) ts_tail ∧
          (∀ t ∈ ts_tail, 0 < t ∧ t < 1) ∧
          subdivEdge planes X Y = X :: ts_tail.map (fun t => (1 - t) • X + t • Y) := by
      intro planes X Y
      let S : Finset ℝ := cutParamFinset planes X Y
      let ts : List ℝ := S.sort (· ≤ ·)
      have hMemS : ∀ t ∈ S, t = 0 ∨ (0 < t ∧ t < 1) := by
        intro t ht
        rcases Finset.mem_insert.mp ht with rfl | hmem
        · exact Or.inl rfl
        · rcases List.mem_map.mp (List.mem_toFinset.mp hmem) with ⟨p, hp_filt, rfl⟩
          have hsplit : strictSplitsSeg p X Y :=
            of_decide_eq_true (List.mem_filter.mp hp_filt).2
          rcases hsplit with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr ⟨div_pos (by linarith) (by linarith),
              (div_lt_one (by linarith)).mpr (by linarith)⟩
          · have heq : (p.2 - inner ℝ p.1 X) / (inner ℝ p.1 Y - inner ℝ p.1 X) =
                (inner ℝ p.1 X - p.2) / (inner ℝ p.1 X - inner ℝ p.1 Y) := by
              rw [← neg_sub (inner ℝ p.1 X) p.2, ← neg_sub (inner ℝ p.1 X) (inner ℝ p.1 Y),
                neg_div_neg_eq]
            rw [heq]
            exact Or.inr ⟨div_pos (by linarith) (by linarith),
              (div_lt_one (by linarith)).mpr (by linarith)⟩
      have hPairLe : List.Pairwise (· ≤ ·) ts := Finset.pairwise_sort S (· ≤ ·)
      have hPairNe : List.Pairwise (· ≠ ·) ts :=
        List.nodup_iff_pairwise_ne.mp (Finset.sort_nodup S (· ≤ ·))
      have hPairLt : List.Pairwise (· < ·) ts :=
        (hPairLe.and hPairNe).imp (fun h => lt_of_le_of_ne h.1 h.2)
      have h0_ts : (0 : ℝ) ∈ ts :=
        (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_insert_self 0 _)
      cases hts : ts with
      | nil =>
          rw [hts] at h0_ts
          cases h0_ts
      | cons t₀ ts_tail =>
          rw [hts] at hPairLt h0_ts
          have ht₀_mem : t₀ ∈ S := (Finset.mem_sort (· ≤ ·)).mp (by
            change t₀ ∈ ts
            rw [hts]
            simp)
          have ht₀_nonneg : 0 ≤ t₀ := by
            rcases hMemS t₀ ht₀_mem with rfl | ⟨hpos, _⟩ <;> linarith
          have ht₀_zero : t₀ = 0 := by
            rcases List.mem_cons.mp h0_ts with h0 | h0_tail
            · exact h0.symm
            · exfalso
              have hlt0 : t₀ < 0 := (List.pairwise_cons.mp hPairLt).1 0 h0_tail
              linarith
          subst ht₀_zero
          refine ⟨ts_tail, (List.pairwise_cons.mp hPairLt).2, ?_, ?_⟩
          · intro t ht
            have h0t : 0 < t := (List.pairwise_cons.mp hPairLt).1 t ht
            have htS : t ∈ S := (Finset.mem_sort (· ≤ ·)).mp (by
              change t ∈ ts
              rw [hts]
              simp [ht])
            rcases hMemS t htS with rfl | ⟨_, ht1⟩
            · linarith
            · exact ⟨h0t, ht1⟩
          · unfold subdivEdge
            change ts.map (fun t => (1 - t) • X + t • Y) = _
            rw [hts]
            simp
    have hEdge_subdiv : ∀ (planes : List (R3 × ℝ)) (X Y : R3) (L₁ L₂ : List R3),
        Relation.ReflTransGen OpenSegSubdivStep
          (L₁ ++ [X, Y] ++ L₂) (L₁ ++ subdivEdge planes X Y ++ [Y] ++ L₂) := by
      intro planes X Y
      let pt : ℝ → R3 := fun s => (1 - s) • X + s • Y
      have hAux : ∀ (us : List ℝ) (a : ℝ),
          0 ≤ a → a < 1 →
          List.Pairwise (· < ·) us →
          (∀ t ∈ us, a < t ∧ t < 1) →
          ∀ (L₁ L₂ : List R3),
            Relation.ReflTransGen OpenSegSubdivStep
              (L₁ ++ [pt a, Y] ++ L₂)
              (L₁ ++ (pt a :: us.map pt) ++ [Y] ++ L₂) := by
        intro us
        induction us with
        | nil =>
            intro a _ _ _ _ L₁ L₂
            simp only [List.map_nil, List.append_assoc, List.cons_append]
            exact Relation.ReflTransGen.refl
        | cons t₁ rest ih =>
            intro a ha0 ha1 hPair hBds L₁ L₂
            obtain ⟨hat₁, ht₁1⟩ := hBds t₁ (by simp)
            have hPair_rest : List.Pairwise (· < ·) rest := (List.pairwise_cons.mp hPair).2
            have hBds_rest : ∀ t ∈ rest, t₁ < t ∧ t < 1 :=
              fun t ht => ⟨(List.pairwise_cons.mp hPair).1 t ht, (hBds t (by simp [ht])).2⟩
            have h1ma : 0 < 1 - a := by linarith
            let lam : ℝ := (t₁ - a) / (1 - a)
            have hlam_pos : 0 < lam := div_pos (by linarith) h1ma
            have hlam_lt1 : lam < 1 := (div_lt_one h1ma).mpr (by linarith)
            have hc1 : (1 - lam) * (1 - a) = 1 - t₁ := by
              dsimp [lam]
              field_simp [ne_of_gt h1ma]
              ring
            have hc2 : (1 - lam) * a + lam = t₁ := by
              dsimp [lam]
              field_simp [ne_of_gt h1ma]
              ring
            have hpt_eq : (1 - lam) • pt a + lam • Y = pt t₁ := by
              dsimp [pt]
              rw [smul_add, ← mul_smul, ← mul_smul, add_assoc, ← add_smul, hc1, hc2]
            have hMem_open : pt t₁ ∈ openSegment ℝ (pt a) Y := by
              rw [openSegment_eq_image]
              exact ⟨lam, ⟨hlam_pos, hlam_lt1⟩, hpt_eq⟩
            have hStep1 : OpenSegSubdivStep
                (L₁ ++ [pt a, Y] ++ L₂) (L₁ ++ [pt a, pt t₁, Y] ++ L₂) :=
              Or.inr ⟨L₁, pt a, pt t₁, Y, L₂, rfl, rfl, hMem_open⟩
            have hMid_eq : L₁ ++ [pt a, pt t₁, Y] ++ L₂ =
                (L₁ ++ [pt a]) ++ [pt t₁, Y] ++ L₂ := by
              simp [List.append_assoc]
            have hRest := ih t₁ (by linarith) ht₁1 hPair_rest hBds_rest (L₁ ++ [pt a]) L₂
            have hEnd_eq : (L₁ ++ [pt a]) ++ (pt t₁ :: rest.map pt) ++ [Y] ++ L₂ =
                L₁ ++ (pt a :: (t₁ :: rest).map pt) ++ [Y] ++ L₂ := by
              simp [List.append_assoc]
            rw [hEnd_eq] at hRest
            exact Relation.ReflTransGen.trans
              (hMid_eq ▸ Relation.ReflTransGen.single hStep1) hRest
      obtain ⟨ts_tail, hPair, hBds, hEdge_eq⟩ := hSort_cut planes X Y
      intro L₁ L₂
      have h0 := hAux ts_tail 0 le_rfl zero_lt_one hPair hBds L₁ L₂
      have hpt0 : pt 0 = X := by simp [pt]
      rw [hEdge_eq]
      simpa only [hpt0] using h0
    intro planes V hLen
    have hOpen : ∀ (rs : List R3) (x : R3),
        ∃ pref : List R3,
          (∀ endV : R3,
            subdivChain planes endV (x :: rs) =
              pref ++ subdivEdge planes ((x :: rs).getLast (List.cons_ne_nil x rs)) endV) ∧
          (∀ L₁ : List R3,
            Relation.ReflTransGen OpenSegSubdivStep
              (L₁ ++ (x :: rs))
              (L₁ ++ pref ++ [(x :: rs).getLast (List.cons_ne_nil x rs)])) := by
      intro rs
      induction rs with
      | nil =>
          intro x
          refine ⟨[], fun _ => rfl, fun L₁ => ?_⟩
          simp only [List.append_nil, List.getLast_singleton]
          exact Relation.ReflTransGen.refl
      | cons y rest ih =>
          intro x
          obtain ⟨pref_y, hCh_y, hSt_y⟩ := ih y
          refine ⟨subdivEdge planes x y ++ pref_y, ?_, ?_⟩
          · intro endV
            change subdivEdge planes x y ++ subdivChain planes endV (y :: rest) = _
            rw [hCh_y endV, List.getLast_cons_cons, List.append_assoc]
          · intro L₁
            have h1 : Relation.ReflTransGen OpenSegSubdivStep
                (L₁ ++ (x :: y :: rest))
                ((L₁ ++ subdivEdge planes x y) ++ (y :: rest)) := by
              simpa only [List.append_assoc, List.cons_append, List.nil_append] using
                hEdge_subdiv planes x y L₁ rest
            have h2 := hSt_y (L₁ ++ subdivEdge planes x y)
            rw [List.getLast_cons_cons]
            simpa only [List.append_assoc] using Relation.ReflTransGen.trans h1 h2
    rcases V with _ | ⟨v₀, _ | ⟨v₁, rs⟩⟩
    · simp at hLen
    · simp at hLen
    · obtain ⟨pref_v₁, hCh_v₁, hSt_v₁⟩ := hOpen rs v₁
      obtain ⟨ts₀, _, _, hEdge₀⟩ := hSort_cut planes v₀ v₁
      let M : List R3 := ts₀.map (fun t => (1 - t) • v₀ + t • v₁) ++ pref_v₁
      let v_last : R3 := (v₁ :: rs).getLast (List.cons_ne_nil v₁ rs)
      have hStage1a : Relation.ReflTransGen OpenSegSubdivStep
          (v₀ :: v₁ :: rs) (subdivEdge planes v₀ v₁ ++ (v₁ :: rs)) := by
        simpa only [List.nil_append, List.append_assoc, List.cons_append] using
          hEdge_subdiv planes v₀ v₁ [] rs
      have hStage1b : Relation.ReflTransGen OpenSegSubdivStep
          (subdivEdge planes v₀ v₁ ++ (v₁ :: rs))
          ([v₀] ++ (M ++ [v_last])) := by
        have h := hSt_v₁ (subdivEdge planes v₀ v₁)
        rw [hEdge₀] at h ⊢
        simpa only [M, v_last, List.cons_append, List.nil_append, List.append_assoc] using h
      have hStage2 : Relation.ReflTransGen OpenSegSubdivStep
          ([v₀] ++ (M ++ [v_last])) (M ++ [v_last, v₀] ++ []) := by
        simpa only [List.append_assoc, List.append_nil, List.cons_append, List.nil_append] using
          hRot_openSeg [v₀] (M ++ [v_last])
      have hStage3 : Relation.ReflTransGen OpenSegSubdivStep
          (M ++ [v_last, v₀] ++ []) ((M ++ subdivEdge planes v_last v₀) ++ [v₀]) := by
        simpa only [List.append_assoc, List.append_nil] using
          hEdge_subdiv planes v_last v₀ M []
      have hStage4 : Relation.ReflTransGen OpenSegSubdivStep
          ((M ++ subdivEdge planes v_last v₀) ++ [v₀])
          (subdivPoly planes (v₀ :: v₁ :: rs)) := by
        have hrot := hRot_openSeg (M ++ subdivEdge planes v_last v₀) [v₀]
        have hTarget : [v₀] ++ (M ++ subdivEdge planes v_last v₀) =
            subdivPoly planes (v₀ :: v₁ :: rs) := by
          unfold subdivPoly
          change [v₀] ++ (M ++ subdivEdge planes v_last v₀) =
            subdivEdge planes v₀ v₁ ++ subdivChain planes v₀ (v₁ :: rs)
          rw [hCh_v₁ v₀, hEdge₀]
          simp [M, v_last, List.append_assoc]
        rwa [hTarget] at hrot
      exact Relation.ReflTransGen.trans hStage1a
        (Relation.ReflTransGen.trans hStage1b
          (Relation.ReflTransGen.trans hStage2
            (Relation.ReflTransGen.trans hStage3 hStage4)))

  have hHeadOpenSeg : ∀ (A P C : R3) (R : List R3),
      IsSimplePoly (A :: C :: R) →
      P ∈ openSegment ℝ A C →
      IsSimplePoly (A :: P :: C :: R) ∧
      plPolyImage (A :: P :: C :: R) = plPolyImage (A :: C :: R) := by
    intro A P C R hSimple hP
    let U₁ : List R3 := A :: C :: R
    let U₂ : List R3 := A :: P :: C :: R
    let n : ℕ := U₁.length
    have hn_ge3 : 3 ≤ n := hSimple.1
    have hU₂_len : U₂.length = n + 1 := rfl
    rw [openSegment_eq_image] at hP
    rcases hP with ⟨α, ⟨hα0, hα1⟩, hP_eq⟩
    have h1mα : 0 < 1 - α := sub_pos.mpr hα1
    let φ : ℝ → ℝ := fun u =>
      if u < 1 then α * u
      else if u < 2 then α + (1 - α) * (u - 1)
      else u - 1
    let ψ : ℝ → ℝ := fun y =>
      if y < α then y / α
      else if y < 1 then 1 + (y - α) / (1 - α)
      else y + 1
    have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge3
    have hφ_left : ∀ u ∈ Set.Ico (0 : ℝ) (U₂.length : ℝ),
        φ u ∈ Set.Ico (0 : ℝ) (U₁.length : ℝ) ∧ ψ (φ u) = u := by
      intro u hu
      have hu_hi : u < (n : ℝ) + 1 := by
        rw [hU₂_len, Nat.cast_add, Nat.cast_one] at hu
        exact hu.2
      by_cases hu1 : u < 1
      · have hφ_eq : φ u = α * u := by simp only [φ, hu1, ↓reduceIte]
        have hφ_lo : 0 ≤ α * u := mul_nonneg (le_of_lt hα0) hu.1
        have hφ_ltα : α * u < α := by nlinarith
        refine ⟨⟨hφ_eq ▸ hφ_lo, hφ_eq ▸ by linarith⟩, ?_⟩
        simp only [ψ, hφ_eq, hφ_ltα, ↓reduceIte, mul_div_cancel_left₀ u (ne_of_gt hα0)]
      · by_cases hu2 : u < 2
        · have hφ_eq : φ u = α + (1 - α) * (u - 1) := by
            simp only [φ, hu1, hu2, ↓reduceIte]
          have hφ_nltα : ¬ (α + (1 - α) * (u - 1) < α) := by nlinarith
          have hφ_lt1 : α + (1 - α) * (u - 1) < 1 := by nlinarith
          refine ⟨⟨hφ_eq ▸ by nlinarith, hφ_eq ▸ by linarith⟩, ?_⟩
          simp only [ψ, hφ_eq, hφ_nltα, hφ_lt1, ↓reduceIte]
          field_simp [ne_of_gt h1mα]
          ring
        · have hφ_eq : φ u = u - 1 := by
            simp only [φ, hu1, hu2, ↓reduceIte]
          have hφ_nltα : ¬ (u - 1 < α) := by linarith
          have hφ_nlt1 : ¬ (u - 1 < 1) := by linarith
          refine ⟨⟨hφ_eq ▸ by linarith, hφ_eq ▸ by linarith⟩, ?_⟩
          simp only [ψ, hφ_eq, hφ_nltα, hφ_nlt1, ↓reduceIte]
          ring
    have hψ_right : ∀ y ∈ Set.Ico (0 : ℝ) (U₁.length : ℝ),
        ψ y ∈ Set.Ico (0 : ℝ) (U₂.length : ℝ) ∧ φ (ψ y) = y := by
      intro y hy
      have hU₂_cast : (U₂.length : ℝ) = (n : ℝ) + 1 := by
        rw [hU₂_len, Nat.cast_add, Nat.cast_one]
      by_cases hyα : y < α
      · have hψ_eq : ψ y = y / α := by simp only [ψ, hyα, ↓reduceIte]
        have hψ_lo : 0 ≤ y / α := div_nonneg hy.1 (le_of_lt hα0)
        have hψ_lt1 : y / α < 1 := (div_lt_one hα0).mpr hyα
        refine ⟨⟨hψ_eq ▸ hψ_lo, hψ_eq ▸ by rw [hU₂_cast]; linarith⟩, ?_⟩
        simp only [φ, hψ_eq, hψ_lt1, ↓reduceIte, mul_div_cancel₀ y (ne_of_gt hα0)]
      · by_cases hy1 : y < 1
        · have hψ_eq : ψ y = 1 + (y - α) / (1 - α) := by
            simp only [ψ, hyα, hy1, ↓reduceIte]
          have hdiv_lo : 0 ≤ (y - α) / (1 - α) := div_nonneg (by linarith) (le_of_lt h1mα)
          have hdiv_lt1 : (y - α) / (1 - α) < 1 := (div_lt_one h1mα).mpr (by linarith)
          have hψ_nlt1 : ¬ (1 + (y - α) / (1 - α) < 1) := by linarith
          have hψ_lt2 : 1 + (y - α) / (1 - α) < 2 := by linarith
          refine ⟨⟨hψ_eq ▸ by linarith, hψ_eq ▸ by rw [hU₂_cast]; linarith⟩, ?_⟩
          simp only [φ, hψ_eq, hψ_nlt1, hψ_lt2, ↓reduceIte]
          field_simp [ne_of_gt h1mα]
          ring
        · have hψ_eq : ψ y = y + 1 := by
            simp only [ψ, hyα, hy1, ↓reduceIte]
          have hy_lt_n : y < (n : ℝ) := hy.2
          have hψ_nlt1 : ¬ (y + 1 < 1) := by linarith [hy.1]
          have hψ_nlt2 : ¬ (y + 1 < 2) := by linarith
          refine ⟨⟨hψ_eq ▸ by linarith [hy.1],
            hψ_eq ▸ by rw [hU₂_cast]; linarith⟩, ?_⟩
          simp only [φ, hψ_eq, hψ_nlt1, hψ_nlt2, ↓reduceIte]
          ring
    have hCurve_eq : ∀ u ∈ Set.Ico (0 : ℝ) (U₂.length : ℝ),
        plCurve U₂ u = plCurve U₁ (φ u) := by
      intro u hu
      have h0_lt2 : 0 < U₂.length := by rw [hU₂_len]; omega
      have h1_lt2 : 1 < U₂.length := by rw [hU₂_len]; omega
      have h0_lt1 : 0 < U₁.length := by change 0 < n; omega
      by_cases hu1 : u < 1
      · have hφ_eq : φ u = α * u := by simp only [φ, hu1, ↓reduceIte]
        have hαu_mem : α * u ∈ Set.Ico (0 : ℝ) 1 :=
          ⟨mul_nonneg (le_of_lt hα0) hu.1, by nlinarith⟩
        have hL := hPlCurve_unit U₂ 0 h0_lt2 u ⟨hu.1, hu1⟩
        have hR := hPlCurve_unit U₁ 0 h0_lt1 (α * u) hαu_mem
        rw [Nat.cast_zero, zero_add] at hL hR
        rw [hL, hφ_eq, hR]
        have hm2 : (0 + 1) % U₂.length = 1 := Nat.mod_eq_of_lt h1_lt2
        have hm1 : (0 + 1) % U₁.length = 1 := Nat.mod_eq_of_lt (show 1 < n by omega)
        simp only [hm2, hm1]
        change (1 - u) • A + u • P = (1 - α * u) • A + (α * u) • C
        rw [← hP_eq, smul_add, ← mul_smul, ← mul_smul, ← add_assoc, ← add_smul]
        have hc1 : (1 - u) + u * (1 - α) = 1 - α * u := by ring
        have hc2 : u * α = α * u := by ring
        rw [hc1, hc2]
      · by_cases hu2 : u < 2
        · let β : ℝ := u - 1
          have hβ_mem : β ∈ Set.Ico (0 : ℝ) 1 := ⟨by dsimp [β]; linarith, by dsimp [β]; linarith⟩
          have hu_form : u = ((1 : ℕ) : ℝ) + β := by dsimp [β]; norm_num
          have hφ_eq : φ u = α + (1 - α) * β := by
            simp only [φ, β, hu1, hu2, ↓reduceIte]
          have hφ_mem : α + (1 - α) * β ∈ Set.Ico (0 : ℝ) 1 :=
            ⟨by nlinarith [hβ_mem.1], by nlinarith [hβ_mem.2]⟩
          have hL := hPlCurve_unit U₂ 1 h1_lt2 β hβ_mem
          have hR := hPlCurve_unit U₁ 0 h0_lt1 (α + (1 - α) * β) hφ_mem
          rw [Nat.cast_zero, zero_add] at hR
          rw [hu_form, hL, ← hu_form, hφ_eq, hR]
          have hm2 : (1 + 1) % U₂.length = 2 :=
            Nat.mod_eq_of_lt (by rw [hU₂_len]; omega)
          have hm1 : (0 + 1) % U₁.length = 1 := Nat.mod_eq_of_lt (show 1 < n by omega)
          simp only [hm2, hm1]
          change (1 - β) • P + β • C =
            (1 - (α + (1 - α) * β)) • A + (α + (1 - α) * β) • C
          rw [← hP_eq, smul_add, ← mul_smul, ← mul_smul, add_assoc, ← add_smul]
          have hc1 : (1 - β) * (1 - α) = 1 - (α + (1 - α) * β) := by ring
          have hc2 : (1 - β) * α + β = α + (1 - α) * β := by ring
          rw [hc1, hc2]
        · have hu_ge2 : 2 ≤ u := not_lt.mp hu2
          let k : ℕ := (Int.floor u).toNat
          have hfl_ge2 : (2 : ℤ) ≤ Int.floor u := Int.le_floor.mpr (by norm_num; exact hu_ge2)
          have hfl_nonneg : 0 ≤ Int.floor u := by omega
          have hk_cast : (k : ℝ) = (Int.floor u : ℝ) := by
            dsimp [k]
            exact_mod_cast Int.toNat_of_nonneg hfl_nonneg
          have hk_ge2 : 2 ≤ k := by
            have : (2 : ℤ) ≤ (k : ℤ) := by
              rw [Int.toNat_of_nonneg hfl_nonneg]
              exact hfl_ge2
            omega
          have hk_lt : k < U₂.length := by
            have hfl_lt : Int.floor u < (U₂.length : ℤ) := Int.floor_lt.mpr hu.2
            have : (k : ℤ) < (U₂.length : ℤ) := by
              rw [Int.toNat_of_nonneg hfl_nonneg]
              exact hfl_lt
            omega
          let β : ℝ := u - (k : ℝ)
          have hβ_mem : β ∈ Set.Ico (0 : ℝ) 1 := by
            refine ⟨?_, ?_⟩
            · dsimp [β]
              rw [hk_cast]
              linarith [Int.floor_le u]
            · dsimp [β]
              rw [hk_cast]
              linarith [Int.lt_floor_add_one u]
          let r : ℕ := k - 1
          have hr_ge1 : 1 ≤ r := by omega
          have hr_lt : r < U₁.length := by
            change r < n
            rw [hU₂_len] at hk_lt
            omega
          have hk_eq : k = r + 1 := by omega
          have hu_eq : u = ((r + 1 : ℕ) : ℝ) + β := by
            dsimp [β]
            rw [hk_eq]
            ring
          have hφ_eq : φ u = (r : ℝ) + β := by
            simp only [φ, hu1, hu2, ↓reduceIte]
            rw [hu_eq]
            push_cast
            ring
          have hL := hPlCurve_unit U₂ (r + 1) (hk_eq ▸ hk_lt) β hβ_mem
          have hR := hPlCurve_unit U₁ r hr_lt β hβ_mem
          rw [← hu_eq] at hL
          rw [hL, hφ_eq, hR]
          let d : ℕ := r - 1
          have hr_d : r = d + 1 := by omega
          have hV1 : U₂[r + 1]'(hk_eq ▸ hk_lt) = U₁[r]'hr_lt := by
            simp only [U₂, U₁, hr_d]
            rfl
          have hV2 : U₂[(r + 1 + 1) % U₂.length]'(Nat.mod_lt _ h0_lt2) =
              U₁[(r + 1) % U₁.length]'(Nat.mod_lt _ h0_lt1) := by
            by_cases hr1 : r + 1 < n
            · have hm2 : (r + 1 + 1) % U₂.length = r + 2 :=
                Nat.mod_eq_of_lt (by rw [hU₂_len]; omega)
              have hm1 : (r + 1) % U₁.length = r + 1 := Nat.mod_eq_of_lt hr1
              simp only [hm2, hm1, U₂, U₁]
              rfl
            · have hr_end : r + 1 = n := by
                change r < n at hr_lt
                omega
              have hm2 : (r + 1 + 1) % U₂.length = 0 := by
                rw [hU₂_len, show r + 1 + 1 = n + 1 by omega, Nat.mod_self]
              have hm1 : (r + 1) % U₁.length = 0 := by
                change (r + 1) % n = 0
                rw [hr_end, Nat.mod_self]
              simp only [hm2, hm1, U₂, U₁]
              rfl
          rw [hV1, hV2]
    have hImg_eq : plPolyImage U₂ = plPolyImage U₁ := by
      ext x
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨φ u, (hφ_left u hu).1, (hCurve_eq u hu).symm⟩
      · rintro ⟨y, hy, rfl⟩
        refine ⟨ψ y, (hψ_right y hy).1, ?_⟩
        rw [hCurve_eq (ψ y) (hψ_right y hy).1, (hψ_right y hy).2]
    have hSimp₂ : IsSimplePoly U₂ := by
      refine ⟨by rw [hU₂_len]; omega, ?_⟩
      intro u₁ hu₁ u₂ hu₂ heq
      rw [hCurve_eq u₁ hu₁, hCurve_eq u₂ hu₂] at heq
      have hφ_eq := hSimple.2 (φ u₁) (hφ_left u₁ hu₁).1 (φ u₂) (hφ_left u₂ hu₂).1 heq
      calc u₁ = ψ (φ u₁) := ((hφ_left u₁ hu₁).2).symm
        _ = ψ (φ u₂) := by rw [hφ_eq]
        _ = u₂ := (hφ_left u₂ hu₂).2
    exact ⟨hSimp₂, hImg_eq⟩

  have hNormList : ∀ (L : List R3),
      0 ≤ (L.map (fun v => ‖v‖)).sum ∧
      ∀ v ∈ L, ‖v‖ ≤ (L.map (fun w => ‖w‖)).sum := by
    intro L
    induction L with
    | nil => simp
    | cons a as ih =>
        refine ⟨add_nonneg (norm_nonneg a) ih.1, ?_⟩
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv_as
        · simp [ih.1]
        · simp only [List.map_cons, List.sum_cons]
          exact le_trans (ih.2 v hv_as) (le_add_of_nonneg_left (norm_nonneg a))

  have hPlCurve_minus_eps : ∀ (V : List R3) (ε : ℝ) (k : Fin V.length),
      3 ≤ V.length → 0 < ε → ε ≤ 1 / 4 →
      plCurve V ((k.val : ℝ) - ε) =
        (1 - ε) • V[k.val]'k.isLt +
          ε • V[(k.val + V.length - 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) := by
    intro V ε k hLen hEpsPos hEpsLe
    have hV_pos : 0 < V.length := by omega
    have hV_ne : V.length ≠ 0 := by omega
    have h1me_mem : 1 - ε ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    by_cases hk0 : k.val = 0
    · have hper := hPlCurve_per V hV_ne (-ε)
      have harg0 : ((k.val : ℝ) - ε) = -ε := by simp [hk0]
      let m : ℕ := V.length - 1
      have hm_lt : m < V.length := by omega
      have harg1 : -ε + (V.length : ℝ) = (m : ℝ) + (1 - ε) := by
        have hcast : (V.length : ℝ) = (m : ℝ) + 1 := by
          have : V.length = m + 1 := by omega
          exact_mod_cast this
        linarith
      rw [harg0, ← hper, harg1, hPlCurve_unit V m hm_lt (1 - ε) h1me_mem]
      have hmod1 : (m + 1) % V.length = 0 := by
        rw [show m + 1 = V.length by omega, Nat.mod_self]
      have hmod2 : (0 + V.length - 1) % V.length = m := by
        rw [zero_add]
        exact Nat.mod_eq_of_lt hm_lt
      simp only [hk0, hmod1, hmod2, sub_sub_cancel]
      exact add_comm _ _
    · let m : ℕ := k.val - 1
      have hm_lt : m < V.length := by omega
      have harg : (k.val : ℝ) - ε = (m : ℝ) + (1 - ε) := by
        have : k.val = m + 1 := by omega
        push_cast [this]
        ring
      rw [harg, hPlCurve_unit V m hm_lt (1 - ε) h1me_mem]
      have hmod1 : (m + 1) % V.length = k.val := by
        rw [show m + 1 = k.val by omega, Nat.mod_eq_of_lt k.isLt]
      have hmod2 : (k.val + V.length - 1) % V.length = m := by
        rw [show k.val + V.length - 1 = m + V.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hm_lt]
      simp only [hmod1, hmod2, sub_sub_cancel]
      exact add_comm _ _

  have hCornerTri_ball : ∀ (V : List R3) (M ε : ℝ) (k : Fin V.length),
      3 ≤ V.length → 0 < ε → ε ≤ 1 / 4 → 0 ≤ M →
      (∀ v ∈ V, ‖v‖ ≤ M) →
      ∀ x ∈ cornerTri V ε k, ‖x - V[k.val]'k.isLt‖ ≤ 2 * M * ε := by
    intro V M ε k hLen hEpsPos hEpsLe hM0 hV_bd x hx
    have hSub : cornerTri V ε k ⊆ Metric.closedBall (V[k.val]'k.isLt) (2 * M * ε) := by
      unfold cornerTri
      apply convexHull_min _ (convex_closedBall _ _)
      intro y hy
      rw [Metric.mem_closedBall, dist_eq_norm]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · rw [hPlCurve_minus_eps V ε k hLen hEpsPos hEpsLe]
        have hdiff : ((1 - ε) • V[k.val]'k.isLt +
            ε • V[(k.val + V.length - 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) -
            V[k.val]'k.isLt =
            ε • (V[(k.val + V.length - 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) -
              V[k.val]'k.isLt) := by
          ext idx
          simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hEpsPos]
        have h1 := hV_bd _ (List.getElem_mem (Nat.mod_lt (k.val + V.length - 1) (Nat.zero_lt_of_lt k.isLt)))
        have h2 := hV_bd _ (List.getElem_mem k.isLt)
        have htri := norm_sub_le
          (V[(k.val + V.length - 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))
          (V[k.val]'k.isLt)
        nlinarith
      · simp only [sub_self, norm_zero]
        nlinarith
      · rw [hPlCurve_unit V k.val k.isLt ε ⟨le_of_lt hEpsPos, by linarith⟩]
        have hdiff : ((1 - ε) • V[k.val]'k.isLt +
            ε • V[(k.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) -
            V[k.val]'k.isLt =
            ε • (V[(k.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) -
              V[k.val]'k.isLt) := by
          ext idx
          simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hEpsPos]
        have h1 := hV_bd _ (List.getElem_mem (Nat.mod_lt (k.val + 1) (Nat.zero_lt_of_lt k.isLt)))
        have h2 := hV_bd _ (List.getElem_mem k.isLt)
        have htri := norm_sub_le
          (V[(k.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))
          (V[k.val]'k.isLt)
        nlinarith
    have hmem := hSub hx
    rwa [Metric.mem_closedBall, dist_eq_norm] at hmem

  have hTruncSeg_sub : ∀ (V : List R3) (ε : ℝ) (j : Fin V.length),
      0 < ε → ε ≤ 1 / 4 →
      truncSeg V ε j ⊆
        segment ℝ (V[j.val]'j.isLt)
          (V[(j.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) := by
    intro V ε j hEpsPos hEpsLe
    unfold truncSeg
    apply (convex_segment _ _).segment_subset
    · rw [hPlCurve_unit V j.val j.isLt ε ⟨le_of_lt hEpsPos, by linarith⟩, segment_eq_image]
      exact ⟨ε, ⟨le_of_lt hEpsPos, by linarith⟩, rfl⟩
    · have harg : (j.val : ℝ) + 1 - ε = (j.val : ℝ) + (1 - ε) := by ring
      rw [harg, hPlCurve_unit V j.val j.isLt (1 - ε) ⟨by linarith, by linarith⟩, segment_eq_image]
      exact ⟨1 - ε, ⟨by linarith, by linarith⟩, rfl⟩

  have hEpsSeq_tendsto : ∀ (φ : ℕ → ℕ),
      (∀ r : ℕ, r ≤ φ r) →
      Filter.Tendsto (fun r : ℕ => 1 / ((φ r : ℝ) + 8)) Filter.atTop (nhds 0) := by
    intro φ hφ
    refine squeeze_zero (fun r => by positivity) (fun r => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hr : (r : ℝ) ≤ (φ r : ℝ) := Nat.cast_le.mpr (hφ r)
    exact one_div_le_one_div_of_le (by positivity) (by linarith)

  have hLerpUniform_avoid : ∀ (avoid : Set R3), IsClosed avoid →
      ∀ (U₀ U₁ : List R3),
        U₁.length = U₀.length →
        (∀ s ∈ Set.Icc (0 : ℝ) 1,
          IsSimplePoly (lerpVerts U₀ U₁ s) ∧
          Disjoint (plPolyImage (lerpVerts U₀ U₁ s)) avoid) →
        ∃ ε_fam : ℝ,
          0 < ε_fam ∧
          ε_fam ≤ 1 / 8 ∧
          ∀ s ∈ Set.Icc (0 : ℝ) 1,
            ValidRoundingRadius (lerpVerts U₀ U₁ s) ε_fam ∧
            Disjoint (polyRoundEnv (lerpVerts U₀ U₁ s) ε_fam) avoid := by
    intro avoid hClosed U₀ U₁ hLenU hHyp
    let n : ℕ := U₀.length
    let U : ℝ → List R3 := fun s => lerpVerts U₀ U₁ s
    have hULen : ∀ s : ℝ, (U s).length = n := fun s => hLerp_len U₀ U₁ s hLenU
    have hn_ge3 : 3 ≤ n := by
      have h0 := (hHyp 0 ⟨le_rfl, zero_le_one⟩).1.1
      rwa [hULen 0] at h0
    let M : ℝ := (U₀.map (fun v => ‖v‖)).sum + (U₁.map (fun v => ‖v‖)).sum + 1
    have hM_nonneg : 0 ≤ M := by
      dsimp [M]
      linarith [(hNormList U₀).1, (hNormList U₁).1]
    have hU_get : ∀ (s : ℝ) (i : Fin n),
        (U s)[i.val]'(by rw [hULen s]; exact i.isLt) =
          (1 - s) • (U₀[i.val]'i.isLt) + s • (U₁[i.val]'(by rw [hLenU]; exact i.isLt)) := by
      intro s i
      unfold U lerpVerts
      exact List.getElem_zipWith
    have hU_cont : ∀ i : Fin n,
        Continuous (fun s : ℝ => (U s)[i.val]'(by rw [hULen s]; exact i.isLt)) := by
      intro i
      have hfn : (fun s : ℝ => (U s)[i.val]'(by rw [hULen s]; exact i.isLt)) =
          fun s : ℝ => (1 - s) • (U₀[i.val]'i.isLt) +
            s • (U₁[i.val]'(by rw [hLenU]; exact i.isLt)) := by
        funext s
        exact hU_get s i
      rw [hfn]
      exact (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))
    have hU_bd : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ U s, ‖v‖ ≤ M := by
      intro s hs v hv
      rcases List.mem_iff_getElem.mp hv with ⟨idx, hidx, rfl⟩
      let i : Fin n := ⟨idx, by rw [← hULen s]; exact hidx⟩
      have heq : (U s)[idx]'hidx = (U s)[i.val]'(by rw [hULen s]; exact i.isLt) := rfl
      rw [heq, hU_get s i]
      have h0_le : ‖U₀[i.val]'i.isLt‖ ≤ (U₀.map (fun w => ‖w‖)).sum :=
        (hNormList U₀).2 _ (List.getElem_mem _)
      have h1_le : ‖U₁[i.val]'(by rw [hLenU]; exact i.isLt)‖ ≤ (U₁.map (fun w => ‖w‖)).sum :=
        (hNormList U₁).2 _ (List.getElem_mem _)
      have htri := norm_add_le
        ((1 - s) • (U₀[i.val]'i.isLt)) (s • (U₁[i.val]'(by rw [hLenU]; exact i.isLt)))
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [hs.2]), abs_of_nonneg hs.1] at htri
      dsimp [M] at *
      nlinarith [hs.1, hs.2, (hNormList U₀).1, (hNormList U₁).1]
    let ε_seq : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 8)
    have hε_pos : ∀ m : ℕ, 0 < ε_seq m := fun m => by dsimp [ε_seq]; positivity
    have hε_le8 : ∀ m : ℕ, ε_seq m ≤ 1 / 8 := fun m => by
      dsimp [ε_seq]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have hE1 : ∀ p : Fin n × Fin n, ∃ N : ℕ, ∀ m ≥ N,
        p.1 ≠ p.2 →
        ∀ s ∈ Set.Icc (0 : ℝ) 1,
          Disjoint
            (cornerTri (U s) (ε_seq m) ⟨p.1.val, by rw [hULen s]; exact p.1.isLt⟩)
            (cornerTri (U s) (ε_seq m) ⟨p.2.val, by rw [hULen s]; exact p.2.isLt⟩) := by
      rintro ⟨i, j⟩
      by_contra h_not
      push Not at h_not
      rcases Classical.axiomOfChoice h_not with ⟨φ, hφ_spec⟩
      have hij : i ≠ j := (hφ_spec 0).2.1
      rcases Classical.axiomOfChoice (fun r => (hφ_spec r).2.2) with ⟨s_r, hs_spec⟩
      have hDist_bd : ∀ r : ℕ,
          ‖(U (s_r r))[i.val]'(by rw [hULen _]; exact i.isLt) -
            (U (s_r r))[j.val]'(by rw [hULen _]; exact j.isLt)‖ ≤ 4 * M * ε_seq (φ r) := by
        intro r
        rcases Set.not_disjoint_iff.mp (hs_spec r).2 with ⟨x, hxi, hxj⟩
        have hbi := hCornerTri_ball (U (s_r r)) M (ε_seq (φ r))
          ⟨i.val, by rw [hULen _]; exact i.isLt⟩
          (by rw [hULen]; exact hn_ge3) (hε_pos _) (by linarith [hε_le8 (φ r)])
          hM_nonneg (hU_bd _ (hs_spec r).1) x hxi
        have hbj := hCornerTri_ball (U (s_r r)) M (ε_seq (φ r))
          ⟨j.val, by rw [hULen _]; exact j.isLt⟩
          (by rw [hULen]; exact hn_ge3) (hε_pos _) (by linarith [hε_le8 (φ r)])
          hM_nonneg (hU_bd _ (hs_spec r).1) x hxj
        have htri : ‖(U (s_r r))[i.val]'(by rw [hULen _]; exact i.isLt) -
            (U (s_r r))[j.val]'(by rw [hULen _]; exact j.isLt)‖ ≤
            ‖x - (U (s_r r))[i.val]'(by rw [hULen _]; exact i.isLt)‖ +
            ‖x - (U (s_r r))[j.val]'(by rw [hULen _]; exact j.isLt)‖ := by
          rw [norm_sub_rev x]
          exact norm_sub_le_norm_sub_add_norm_sub _ x _
        linarith
      obtain ⟨s_star, hs_star, ψ, hψ_mono, hψ_lim⟩ :=
        isCompact_Icc.tendsto_subseq (fun r => (hs_spec r).1)
      have hε_zero : Filter.Tendsto (fun q => 4 * M * ε_seq (φ (ψ q))) Filter.atTop (nhds 0) := by
        simpa [ε_seq] using
          ((hEpsSeq_tendsto φ (fun r => (hφ_spec r).1)).comp hψ_mono.tendsto_atTop).const_mul (4 * M)
      have hNorm_zero : Filter.Tendsto
          (fun q => ‖(U (s_r (ψ q)))[i.val]'(by rw [hULen _]; exact i.isLt) -
            (U (s_r (ψ q)))[j.val]'(by rw [hULen _]; exact j.isLt)‖)
          Filter.atTop (nhds 0) :=
        squeeze_zero (fun _ => norm_nonneg _) (fun q => hDist_bd (ψ q)) hε_zero
      have hCont_diff : Continuous (fun s : ℝ =>
          ‖(U s)[i.val]'(by rw [hULen s]; exact i.isLt) -
            (U s)[j.val]'(by rw [hULen s]; exact j.isLt)‖) :=
        ((hU_cont i).sub (hU_cont j)).norm
      have hNorm_lim := (hCont_diff.tendsto s_star).comp hψ_lim
      have hZero_eq : ‖(U s_star)[i.val]'(by rw [hULen s_star]; exact i.isLt) -
          (U s_star)[j.val]'(by rw [hULen s_star]; exact j.isLt)‖ = 0 :=
        tendsto_nhds_unique hNorm_lim hNorm_zero
      have hEq_v : (U s_star)[i.val]'(by rw [hULen s_star]; exact i.isLt) =
          (U s_star)[j.val]'(by rw [hULen s_star]; exact j.isLt) :=
        norm_sub_eq_zero_iff.mp hZero_eq
      rw [← hPlCurve_nat (U s_star) i.val (by rw [hULen s_star]; exact i.isLt),
          ← hPlCurve_nat (U s_star) j.val (by rw [hULen s_star]; exact j.isLt)] at hEq_v
      have hi_mem : (i.val : ℝ) ∈ Set.Ico (0 : ℝ) ((U s_star).length : ℝ) :=
        ⟨Nat.cast_nonneg _, by rw [hULen s_star]; exact Nat.cast_lt.mpr i.isLt⟩
      have hj_mem : (j.val : ℝ) ∈ Set.Ico (0 : ℝ) ((U s_star).length : ℝ) :=
        ⟨Nat.cast_nonneg _, by rw [hULen s_star]; exact Nat.cast_lt.mpr j.isLt⟩
      have hij_eq := (hHyp s_star hs_star).1.2 _ hi_mem _ hj_mem hEq_v
      exact hij (Fin.ext (Nat.cast_injective hij_eq))
    have hE2 : ∀ p : Fin n × Fin n, ∃ N : ℕ, ∀ m ≥ N,
        p.2.val ≠ p.1.val → (p.2.val + 1) % n ≠ p.1.val →
        ∀ s ∈ Set.Icc (0 : ℝ) 1,
          Disjoint
            (cornerTri (U s) (ε_seq m) ⟨p.1.val, by rw [hULen s]; exact p.1.isLt⟩)
            (truncSeg (U s) (ε_seq m) ⟨p.2.val, by rw [hULen s]; exact p.2.isLt⟩) := by
      rintro ⟨k, j⟩
      by_contra h_not
      push Not at h_not
      rcases Classical.axiomOfChoice h_not with ⟨φ, hφ_spec⟩
      have hjk : j.val ≠ k.val := (hφ_spec 0).2.1
      have hj1k : (j.val + 1) % n ≠ k.val := (hφ_spec 0).2.2.1
      let j1 : Fin n := ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩
      have hEx_pair : ∀ r : ℕ, ∃ q : ℝ × ℝ,
          q ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ∧
          ‖((1 - q.2) • (U q.1)[j.val]'(by rw [hULen _]; exact j.isLt) +
              q.2 • (U q.1)[j1.val]'(by rw [hULen _]; exact j1.isLt)) -
            (U q.1)[k.val]'(by rw [hULen _]; exact k.isLt)‖ ≤ 2 * M * ε_seq (φ r) := by
        intro r
        rcases (hφ_spec r).2.2.2 with ⟨s, hs, hnd⟩
        rcases Set.not_disjoint_iff.mp hnd with ⟨x, hxk, hxj⟩
        have hbk := hCornerTri_ball (U s) M (ε_seq (φ r))
          ⟨k.val, by rw [hULen s]; exact k.isLt⟩
          (by rw [hULen s]; exact hn_ge3) (hε_pos _) (by linarith [hε_le8 (φ r)])
          hM_nonneg (hU_bd s hs) x hxk
        have hseg := hTruncSeg_sub (U s) (ε_seq (φ r))
          ⟨j.val, by rw [hULen s]; exact j.isLt⟩
          (hε_pos _) (by linarith [hε_le8 (φ r)]) hxj
        rw [segment_eq_image] at hseg
        rcases hseg with ⟨α, hα, rfl⟩
        refine ⟨(s, α), ⟨hs, hα⟩, ?_⟩
        have hmod_eq : (j.val + 1) % (U s).length = j1.val := by simp [j1, hULen s]
        simpa only [hmod_eq] using hbk
      rcases Classical.axiomOfChoice hEx_pair with ⟨q_r, hq_spec⟩
      obtain ⟨q_star, hq_star, ψ, hψ_mono, hψ_lim⟩ :=
        (isCompact_Icc.prod isCompact_Icc).tendsto_subseq (fun r => (hq_spec r).1)
      have hε_zero : Filter.Tendsto (fun m => 2 * M * ε_seq (φ (ψ m))) Filter.atTop (nhds 0) := by
        simpa [ε_seq] using
          ((hEpsSeq_tendsto φ (fun r => (hφ_spec r).1)).comp hψ_mono.tendsto_atTop).const_mul (2 * M)
      have hNorm_zero := squeeze_zero (fun _ => norm_nonneg _) (fun m => (hq_spec (ψ m)).2) hε_zero
      have hCont_fn : Continuous (fun q : ℝ × ℝ =>
          ‖((1 - q.2) • (U q.1)[j.val]'(by rw [hULen _]; exact j.isLt) +
              q.2 • (U q.1)[j1.val]'(by rw [hULen _]; exact j1.isLt)) -
            (U q.1)[k.val]'(by rw [hULen _]; exact k.isLt)‖) := by
        have hc_j : Continuous (fun q : ℝ × ℝ => (U q.1)[j.val]'(by rw [hULen _]; exact j.isLt)) :=
          (hU_cont j).comp continuous_fst
        have hc_j1 : Continuous (fun q : ℝ × ℝ => (U q.1)[j1.val]'(by rw [hULen _]; exact j1.isLt)) :=
          (hU_cont j1).comp continuous_fst
        have hc_k : Continuous (fun q : ℝ × ℝ => (U q.1)[k.val]'(by rw [hULen _]; exact k.isLt)) :=
          (hU_cont k).comp continuous_fst
        exact ((((continuous_const.sub continuous_snd).smul hc_j).add
          (continuous_snd.smul hc_j1)).sub hc_k).norm
      have hZero_eq := tendsto_nhds_unique ((hCont_fn.tendsto q_star).comp hψ_lim) hNorm_zero
      have hEq_pt := norm_sub_eq_zero_iff.mp hZero_eq
      let s_star := q_star.1
      let α_star := q_star.2
      have hs_star : s_star ∈ Set.Icc (0 : ℝ) 1 := hq_star.1
      have hα_star : α_star ∈ Set.Icc (0 : ℝ) 1 := hq_star.2
      by_cases hα1 : α_star < 1
      · have hpl_j := hPlCurve_unit (U s_star) j.val (by rw [hULen s_star]; exact j.isLt)
          α_star ⟨hα_star.1, hα1⟩
        have hmod_eq : (j.val + 1) % (U s_star).length = j1.val := by simp [j1, hULen s_star]
        have hCurve_eq : plCurve (U s_star) ((j.val : ℝ) + α_star) =
            plCurve (U s_star) (k.val : ℝ) := by
          rw [hpl_j, hPlCurve_nat (U s_star) k.val (by rw [hULen s_star]; exact k.isLt)]
          simpa only [hmod_eq] using hEq_pt
        have hj_mem : (j.val : ℝ) + α_star ∈ Set.Ico (0 : ℝ) ((U s_star).length : ℝ) := by
          rw [hULen s_star]
          have hj_le : ((j.val + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr j.isLt
          push_cast at hj_le
          exact ⟨add_nonneg (Nat.cast_nonneg _) hα_star.1, by linarith⟩
        have hk_mem : (k.val : ℝ) ∈ Set.Ico (0 : ℝ) ((U s_star).length : ℝ) :=
          ⟨Nat.cast_nonneg _, by rw [hULen s_star]; exact Nat.cast_lt.mpr k.isLt⟩
        have ht_eq := (hHyp s_star hs_star).1.2 _ hj_mem _ hk_mem hCurve_eq
        rcases lt_trichotomy j.val k.val with hlt | heq | hgt
        · have : ((j.val + 1 : ℕ) : ℝ) ≤ (k.val : ℝ) := Nat.cast_le.mpr hlt
          push_cast at this
          linarith
        · exact hjk heq
        · have : ((k.val + 1 : ℕ) : ℝ) ≤ (j.val : ℝ) := Nat.cast_le.mpr hgt
          push_cast at this
          linarith [hα_star.1]
      · have hα_eq1 : α_star = 1 := le_antisymm hα_star.2 (not_lt.mp hα1)
        change (1 - α_star) • _ + α_star • _ = _ at hEq_pt
        rw [hα_eq1, sub_self, zero_smul, one_smul, zero_add] at hEq_pt
        rw [← hPlCurve_nat (U s_star) j1.val (by rw [hULen s_star]; exact j1.isLt),
            ← hPlCurve_nat (U s_star) k.val (by rw [hULen s_star]; exact k.isLt)] at hEq_pt
        have hj1_mem : (j1.val : ℝ) ∈ Set.Ico (0 : ℝ) ((U s_star).length : ℝ) :=
          ⟨Nat.cast_nonneg _, by rw [hULen s_star]; exact Nat.cast_lt.mpr j1.isLt⟩
        have hk_mem : (k.val : ℝ) ∈ Set.Ico (0 : ℝ) ((U s_star).length : ℝ) :=
          ⟨Nat.cast_nonneg _, by rw [hULen s_star]; exact Nat.cast_lt.mpr k.isLt⟩
        have ht_eq := (hHyp s_star hs_star).1.2 _ hj1_mem _ hk_mem hEq_pt
        exact hj1k (Nat.cast_injective ht_eq)
    have hE3 : ∀ k : Fin n, ∃ N : ℕ, ∀ m ≥ N,
        ∀ s ∈ Set.Icc (0 : ℝ) 1,
          Disjoint
            (cornerTri (U s) (ε_seq m) ⟨k.val, by rw [hULen s]; exact k.isLt⟩) avoid := by
      intro k
      by_contra h_not
      push Not at h_not
      rcases Classical.axiomOfChoice h_not with ⟨φ, hφ_spec⟩
      have hEx_sz : ∀ r : ℕ, ∃ p : ℝ × R3,
          p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ avoid ∧
          ‖p.2 - (U p.1)[k.val]'(by rw [hULen _]; exact k.isLt)‖ ≤ 2 * M * ε_seq (φ r) := by
        intro r
        rcases (hφ_spec r).2 with ⟨s, hs, hnd⟩
        rcases Set.not_disjoint_iff.mp hnd with ⟨z, hzk, hza⟩
        exact ⟨(s, z), hs, hza,
          hCornerTri_ball (U s) M (ε_seq (φ r)) ⟨k.val, by rw [hULen s]; exact k.isLt⟩
            (by rw [hULen s]; exact hn_ge3) (hε_pos _) (by linarith [hε_le8 (φ r)])
            hM_nonneg (hU_bd s hs) z hzk⟩
      rcases Classical.axiomOfChoice hEx_sz with ⟨p_r, hp_spec⟩
      obtain ⟨s_star, hs_star, ψ, hψ_mono, hψ_lim⟩ :=
        isCompact_Icc.tendsto_subseq (fun r => (hp_spec r).1)
      have hε_zero : Filter.Tendsto (fun q => 2 * M * ε_seq (φ (ψ q))) Filter.atTop (nhds 0) := by
        simpa [ε_seq] using
          ((hEpsSeq_tendsto φ (fun r => (hφ_spec r).1)).comp hψ_mono.tendsto_atTop).const_mul (2 * M)
      have hVert_diff_zero : Filter.Tendsto
          (fun q => ‖(U (p_r (ψ q)).1)[k.val]'(by rw [hULen _]; exact k.isLt) -
            (U s_star)[k.val]'(by rw [hULen s_star]; exact k.isLt)‖)
          Filter.atTop (nhds 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp (((hU_cont k).tendsto s_star).comp hψ_lim)
      have hz_lim : Filter.Tendsto (fun q => (p_r (ψ q)).2) Filter.atTop
          (nhds ((U s_star)[k.val]'(by rw [hULen s_star]; exact k.isLt))) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ => norm_nonneg _) (fun q => ?_)
          (by simpa using hε_zero.add hVert_diff_zero)
        have htri := norm_sub_le_norm_sub_add_norm_sub (p_r (ψ q)).2
          ((U (p_r (ψ q)).1)[k.val]'(by rw [hULen _]; exact k.isLt))
          ((U s_star)[k.val]'(by rw [hULen s_star]; exact k.isLt))
        have hbd_q := (hp_spec (ψ q)).2.2
        linarith
      have hMem_avoid : (U s_star)[k.val]'(by rw [hULen s_star]; exact k.isLt) ∈ avoid :=
        hClosed.mem_of_tendsto hz_lim (Filter.Eventually.of_forall (fun q => (hp_spec (ψ q)).2.1))
      have hMem_poly : (U s_star)[k.val]'(by rw [hULen s_star]; exact k.isLt) ∈
          plPolyImage (U s_star) :=
        ⟨(k.val : ℝ), ⟨Nat.cast_nonneg _, by rw [hULen s_star]; exact Nat.cast_lt.mpr k.isLt⟩,
          hPlCurve_nat (U s_star) k.val (by rw [hULen s_star]; exact k.isLt)⟩
      exact Set.disjoint_left.mp (hHyp s_star hs_star).2 hMem_poly hMem_avoid
    rcases Classical.axiomOfChoice hE1 with ⟨f1, hf1⟩
    rcases Classical.axiomOfChoice hE2 with ⟨f2, hf2⟩
    rcases Classical.axiomOfChoice hE3 with ⟨f3, hf3⟩
    let N₁ : ℕ := Finset.univ.sup f1
    let N₂ : ℕ := Finset.univ.sup f2
    let N₃ : ℕ := Finset.univ.sup f3
    let m₀ : ℕ := max N₁ (max N₂ N₃)
    refine ⟨ε_seq m₀, hε_pos m₀, hε_le8 m₀, ?_⟩
    intro s hs
    have hVal : ValidRoundingRadius (U s) (ε_seq m₀) := by
      refine ⟨by rw [hULen s]; exact hn_ge3, hε_pos m₀, by linarith [hε_le8 m₀], ?_, ?_⟩
      · intro i j hij
        let i₀ : Fin n := ⟨i.val, by rw [← hULen s]; exact i.isLt⟩
        let j₀ : Fin n := ⟨j.val, by rw [← hULen s]; exact j.isLt⟩
        have hij₀ : i₀ ≠ j₀ := fun h => hij (Fin.ext (Fin.mk.inj h))
        have hm₀ : f1 (i₀, j₀) ≤ m₀ :=
          le_trans (Finset.le_sup (Finset.mem_univ (i₀, j₀))) (le_max_left _ _)
        exact hf1 (i₀, j₀) m₀ hm₀ hij₀ s hs
      · intro k j hjk hj1k
        let k₀ : Fin n := ⟨k.val, by rw [← hULen s]; exact k.isLt⟩
        let j₀ : Fin n := ⟨j.val, by rw [← hULen s]; exact j.isLt⟩
        have hj1k₀ : (j₀.val + 1) % n ≠ k₀.val := by simpa [j₀, k₀, hULen s] using hj1k
        have hm₀ : f2 (k₀, j₀) ≤ m₀ :=
          le_trans (Finset.le_sup (Finset.mem_univ (k₀, j₀)))
            (le_trans (le_max_left _ _) (le_max_right _ _))
        exact hf2 (k₀, j₀) m₀ hm₀ hjk hj1k₀ s hs
    have hDisj_env : Disjoint (polyRoundEnv (U s) (ε_seq m₀)) avoid := by
      unfold polyRoundEnv
      rw [Set.disjoint_union_left, Set.disjoint_iUnion_left]
      refine ⟨(hHyp s hs).2, fun k => ?_⟩
      let k₀ : Fin n := ⟨k.val, by rw [← hULen s]; exact k.isLt⟩
      have hm₀ : f3 k₀ ≤ m₀ :=
        le_trans (Finset.le_sup (Finset.mem_univ k₀))
          (le_trans (le_max_right _ _) (le_max_right _ _))
      exact hf3 k₀ m₀ hm₀ s hs
    exact ⟨hVal, hDisj_env⟩

  have hLerpUniform_bg : ∀ (B₀ B₁ G₀ G₁ : List R3),
      B₁.length = B₀.length →
      G₁.length = G₀.length →
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        IsSimplePoly (lerpVerts B₀ B₁ s) ∧
        IsSimplePoly (lerpVerts G₀ G₁ s) ∧
        Disjoint (plPolyImage (lerpVerts B₀ B₁ s)) (plPolyImage (lerpVerts G₀ G₁ s))) →
      ∃ ε_bg : ℝ,
        0 < ε_bg ∧
        ε_bg ≤ 1 / 8 ∧
        ∀ s ∈ Set.Icc (0 : ℝ) 1,
          Disjoint (polyRoundEnv (lerpVerts B₀ B₁ s) ε_bg)
            (polyRoundEnv (lerpVerts G₀ G₁ s) ε_bg) := by
    intro B₀ B₁ G₀ G₁ hLenB hLenG hHyp
    let nB : ℕ := B₀.length
    let nG : ℕ := G₀.length
    let B : ℝ → List R3 := fun s => lerpVerts B₀ B₁ s
    let G : ℝ → List R3 := fun s => lerpVerts G₀ G₁ s
    have hBLen : ∀ s : ℝ, (B s).length = nB := fun s => hLerp_len B₀ B₁ s hLenB
    have hGLen : ∀ s : ℝ, (G s).length = nG := fun s => hLerp_len G₀ G₁ s hLenG
    have hnB_ge3 : 3 ≤ nB := by
      have h0 := (hHyp 0 ⟨le_rfl, zero_le_one⟩).1.1
      rwa [hBLen 0] at h0
    have hnG_ge3 : 3 ≤ nG := by
      have h0 := (hHyp 0 ⟨le_rfl, zero_le_one⟩).2.1.1
      rwa [hGLen 0] at h0
    let MB : ℝ := (B₀.map (fun v => ‖v‖)).sum + (B₁.map (fun v => ‖v‖)).sum + 1
    let MG : ℝ := (G₀.map (fun v => ‖v‖)).sum + (G₁.map (fun v => ‖v‖)).sum + 1
    have hMB_nonneg : 0 ≤ MB := by dsimp [MB]; linarith [(hNormList B₀).1, (hNormList B₁).1]
    have hMG_nonneg : 0 ≤ MG := by dsimp [MG]; linarith [(hNormList G₀).1, (hNormList G₁).1]
    have hB_get : ∀ (s : ℝ) (i : Fin nB),
        (B s)[i.val]'(by rw [hBLen s]; exact i.isLt) =
          (1 - s) • (B₀[i.val]'i.isLt) + s • (B₁[i.val]'(by rw [hLenB]; exact i.isLt)) :=
      fun _ _ => List.getElem_zipWith
    have hG_get : ∀ (s : ℝ) (j : Fin nG),
        (G s)[j.val]'(by rw [hGLen s]; exact j.isLt) =
          (1 - s) • (G₀[j.val]'j.isLt) + s • (G₁[j.val]'(by rw [hLenG]; exact j.isLt)) :=
      fun _ _ => List.getElem_zipWith
    have hB_cont : ∀ i : Fin nB,
        Continuous (fun s : ℝ => (B s)[i.val]'(by rw [hBLen s]; exact i.isLt)) := by
      intro i
      have hfn : (fun s : ℝ => (B s)[i.val]'(by rw [hBLen s]; exact i.isLt)) =
          fun s : ℝ => (1 - s) • (B₀[i.val]'i.isLt) +
            s • (B₁[i.val]'(by rw [hLenB]; exact i.isLt)) := funext (fun s => hB_get s i)
      rw [hfn]
      exact (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))
    have hG_cont : ∀ j : Fin nG,
        Continuous (fun s : ℝ => (G s)[j.val]'(by rw [hGLen s]; exact j.isLt)) := by
      intro j
      have hfn : (fun s : ℝ => (G s)[j.val]'(by rw [hGLen s]; exact j.isLt)) =
          fun s : ℝ => (1 - s) • (G₀[j.val]'j.isLt) +
            s • (G₁[j.val]'(by rw [hLenG]; exact j.isLt)) := funext (fun s => hG_get s j)
      rw [hfn]
      exact (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))
    have hB_bd : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ B s, ‖v‖ ≤ MB := by
      intro s hs v hv
      rcases List.mem_iff_getElem.mp hv with ⟨idx, hidx, rfl⟩
      let i : Fin nB := ⟨idx, by rw [← hBLen s]; exact hidx⟩
      have heq : (B s)[idx]'hidx = (B s)[i.val]'(by rw [hBLen s]; exact i.isLt) := rfl
      rw [heq, hB_get s i]
      have h0_le := (hNormList B₀).2 _ (List.getElem_mem i.isLt)
      have h1_le := (hNormList B₁).2 _ (List.getElem_mem (by rw [hLenB]; exact i.isLt))
      have htri := norm_add_le ((1 - s) • (B₀[i.val]'i.isLt))
        (s • (B₁[i.val]'(by rw [hLenB]; exact i.isLt)))
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [hs.2]), abs_of_nonneg hs.1] at htri
      dsimp [MB] at *
      nlinarith [hs.1, hs.2, (hNormList B₀).1, (hNormList B₁).1]
    have hG_bd : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ G s, ‖v‖ ≤ MG := by
      intro s hs v hv
      rcases List.mem_iff_getElem.mp hv with ⟨idx, hidx, rfl⟩
      let j : Fin nG := ⟨idx, by rw [← hGLen s]; exact hidx⟩
      have heq : (G s)[idx]'hidx = (G s)[j.val]'(by rw [hGLen s]; exact j.isLt) := rfl
      rw [heq, hG_get s j]
      have h0_le := (hNormList G₀).2 _ (List.getElem_mem j.isLt)
      have h1_le := (hNormList G₁).2 _ (List.getElem_mem (by rw [hLenG]; exact j.isLt))
      have htri := norm_add_le ((1 - s) • (G₀[j.val]'j.isLt))
        (s • (G₁[j.val]'(by rw [hLenG]; exact j.isLt)))
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [hs.2]), abs_of_nonneg hs.1] at htri
      dsimp [MG] at *
      nlinarith [hs.1, hs.2, (hNormList G₀).1, (hNormList G₁).1]
    let edgeB : ℝ → Fin nB → ℝ → R3 := fun s i α =>
      (1 - α) • (B s)[i.val]'(by rw [hBLen s]; exact i.isLt) +
        α • (B s)[(i.val + 1) % nB]'(by rw [hBLen s]; exact Nat.mod_lt _ (by omega))
    let edgeG : ℝ → Fin nG → ℝ → R3 := fun s j β =>
      (1 - β) • (G s)[j.val]'(by rw [hGLen s]; exact j.isLt) +
        β • (G s)[(j.val + 1) % nG]'(by rw [hGLen s]; exact Nat.mod_lt _ (by omega))
    have hEnvB_approx : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 →
        ∀ x ∈ polyRoundEnv (B s) ε,
          ∃ i : Fin nB, ∃ α ∈ Set.Icc (0 : ℝ) 1, ‖x - edgeB s i α‖ ≤ 2 * MB * ε := by
      intro s hs ε hpos hle x hx
      unfold polyRoundEnv at hx
      rw [(pl_curve_iff_segment_simple (B s) (by rw [hBLen s]; exact hnB_ge3)).1] at hx
      rcases hx with hx_edge | hx_tri
      · unfold plEdgeUnion at hx_edge
        rcases Set.mem_iUnion.mp hx_edge with ⟨i', hi'⟩
        rw [segment_eq_image] at hi'
        rcases hi' with ⟨α, hα, rfl⟩
        let i : Fin nB := ⟨i'.val, by rw [← hBLen s]; exact i'.isLt⟩
        refine ⟨i, α, hα, ?_⟩
        dsimp only
        have hpt : (1 - α) • (B s)[i'.val]'i'.isLt +
            α • (B s)[(i'.val + 1) % (B s).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i'.isLt)) =
            edgeB s i α := by
          let idx : ℕ := i'.val
          have hm : (idx + 1) % (B s).length = (idx + 1) % nB := by rw [hBLen s]
          dsimp only [edgeB, i, idx] at hm ⊢
          simp only [hm]
        rw [hpt, sub_self, norm_zero]
        nlinarith
      · rcases Set.mem_iUnion.mp hx_tri with ⟨k', hk'⟩
        let i : Fin nB := ⟨k'.val, by rw [← hBLen s]; exact k'.isLt⟩
        refine ⟨i, 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
        have h0 : edgeB s i 0 = (B s)[k'.val]'k'.isLt := by simp [edgeB, i]
        rw [h0]
        exact hCornerTri_ball (B s) MB ε k' (by rw [hBLen s]; exact hnB_ge3)
          hpos hle hMB_nonneg (hB_bd s hs) x hk'
    have hEnvG_approx : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 →
        ∀ x ∈ polyRoundEnv (G s) ε,
          ∃ j : Fin nG, ∃ β ∈ Set.Icc (0 : ℝ) 1, ‖x - edgeG s j β‖ ≤ 2 * MG * ε := by
      intro s hs ε hpos hle x hx
      unfold polyRoundEnv at hx
      rw [(pl_curve_iff_segment_simple (G s) (by rw [hGLen s]; exact hnG_ge3)).1] at hx
      rcases hx with hx_edge | hx_tri
      · unfold plEdgeUnion at hx_edge
        rcases Set.mem_iUnion.mp hx_edge with ⟨j', hj'⟩
        rw [segment_eq_image] at hj'
        rcases hj' with ⟨β, hβ, rfl⟩
        let j : Fin nG := ⟨j'.val, by rw [← hGLen s]; exact j'.isLt⟩
        refine ⟨j, β, hβ, ?_⟩
        dsimp only
        have hpt : (1 - β) • (G s)[j'.val]'j'.isLt +
            β • (G s)[(j'.val + 1) % (G s).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j'.isLt)) =
            edgeG s j β := by
          let idx : ℕ := j'.val
          have hm : (idx + 1) % (G s).length = (idx + 1) % nG := by rw [hGLen s]
          dsimp only [edgeG, j, idx] at hm ⊢
          simp only [hm]
        rw [hpt, sub_self, norm_zero]
        nlinarith
      · rcases Set.mem_iUnion.mp hx_tri with ⟨k', hk'⟩
        let j : Fin nG := ⟨k'.val, by rw [← hGLen s]; exact k'.isLt⟩
        refine ⟨j, 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
        have h0 : edgeG s j 0 = (G s)[k'.val]'k'.isLt := by simp [edgeG, j]
        rw [h0]
        exact hCornerTri_ball (G s) MG ε k' (by rw [hGLen s]; exact hnG_ge3)
          hpos hle hMG_nonneg (hG_bd s hs) x hk'
    let ε_seq : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 8)
    have hε_pos : ∀ m : ℕ, 0 < ε_seq m := fun m => by dsimp [ε_seq]; positivity
    have hε_le8 : ∀ m : ℕ, ε_seq m ≤ 1 / 8 := fun m => by
      dsimp [ε_seq]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have hSep_ij : ∀ p : Fin nB × Fin nG, ∃ N : ℕ, ∀ m ≥ N,
        ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ β ∈ Set.Icc (0 : ℝ) 1,
          2 * (MB + MG) * ε_seq m < ‖edgeB s p.1 α - edgeG s p.2 β‖ := by
      rintro ⟨i, j⟩
      by_contra h_not
      push Not at h_not
      rcases Classical.axiomOfChoice h_not with ⟨φ, hφ_spec⟩
      have hEx_q : ∀ r : ℕ, ∃ q : ℝ × (ℝ × ℝ),
          q ∈ Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ∧
          ‖edgeB q.1 i q.2.1 - edgeG q.1 j q.2.2‖ ≤ 2 * (MB + MG) * ε_seq (φ r) := by
        intro r
        rcases (hφ_spec r).2 with ⟨s, hs, α, hα, β, hβ, hbd⟩
        exact ⟨(s, (α, β)), ⟨hs, hα, hβ⟩, hbd⟩
      rcases Classical.axiomOfChoice hEx_q with ⟨q_r, hq_spec⟩
      obtain ⟨q_star, hq_star, ψ, hψ_mono, hψ_lim⟩ :=
        (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).tendsto_subseq
          (fun r => (hq_spec r).1)
      have hε_zero : Filter.Tendsto
          (fun m => 2 * (MB + MG) * ε_seq (φ (ψ m))) Filter.atTop (nhds 0) := by
        simpa [ε_seq] using
          ((hEpsSeq_tendsto φ (fun r => (hφ_spec r).1)).comp hψ_mono.tendsto_atTop).const_mul
            (2 * (MB + MG))
      have hNorm_zero := squeeze_zero (fun _ => norm_nonneg _) (fun m => (hq_spec (ψ m)).2) hε_zero
      let i1 : Fin nB := ⟨(i.val + 1) % nB, Nat.mod_lt _ (by omega)⟩
      let j1 : Fin nG := ⟨(j.val + 1) % nG, Nat.mod_lt _ (by omega)⟩
      have hCont_fn : Continuous (fun q : ℝ × (ℝ × ℝ) =>
          ‖edgeB q.1 i q.2.1 - edgeG q.1 j q.2.2‖) := by
        have hc_i : Continuous (fun q : ℝ × (ℝ × ℝ) =>
            (B q.1)[i.val]'(by rw [hBLen _]; exact i.isLt)) :=
          (hB_cont i).comp continuous_fst
        have hc_i1 : Continuous (fun q : ℝ × (ℝ × ℝ) =>
            (B q.1)[i1.val]'(by rw [hBLen _]; exact i1.isLt)) :=
          (hB_cont i1).comp continuous_fst
        have hc_j : Continuous (fun q : ℝ × (ℝ × ℝ) =>
            (G q.1)[j.val]'(by rw [hGLen _]; exact j.isLt)) :=
          (hG_cont j).comp continuous_fst
        have hc_j1 : Continuous (fun q : ℝ × (ℝ × ℝ) =>
            (G q.1)[j1.val]'(by rw [hGLen _]; exact j1.isLt)) :=
          (hG_cont j1).comp continuous_fst
        have hc_α : Continuous (fun q : ℝ × (ℝ × ℝ) => q.2.1) :=
          continuous_fst.comp continuous_snd
        have hc_β : Continuous (fun q : ℝ × (ℝ × ℝ) => q.2.2) :=
          continuous_snd.comp continuous_snd
        exact (((((continuous_const.sub hc_α).smul hc_i).add (hc_α.smul hc_i1)).sub
          (((continuous_const.sub hc_β).smul hc_j).add (hc_β.smul hc_j1)))).norm
      have hZero_eq := tendsto_nhds_unique ((hCont_fn.tendsto q_star).comp hψ_lim) hNorm_zero
      have hEq_pt := norm_sub_eq_zero_iff.mp hZero_eq
      let s_star := q_star.1
      have hs_star : s_star ∈ Set.Icc (0 : ℝ) 1 := hq_star.1
      have hMemB : edgeB s_star i q_star.2.1 ∈ plPolyImage (B s_star) := by
        rw [(pl_curve_iff_segment_simple (B s_star) (by rw [hBLen s_star]; exact hnB_ge3)).1]
        unfold plEdgeUnion
        rw [Set.mem_iUnion]
        refine ⟨⟨i.val, by rw [hBLen s_star]; exact i.isLt⟩, ?_⟩
        rw [segment_eq_image]
        refine ⟨q_star.2.1, hq_star.2.1, ?_⟩
        dsimp [edgeB]
        have hm : (i.val + 1) % (B s_star).length = (i.val + 1) % nB := by rw [hBLen s_star]
        simp only [hm]
      have hMemG : edgeG s_star j q_star.2.2 ∈ plPolyImage (G s_star) := by
        rw [(pl_curve_iff_segment_simple (G s_star) (by rw [hGLen s_star]; exact hnG_ge3)).1]
        unfold plEdgeUnion
        rw [Set.mem_iUnion]
        refine ⟨⟨j.val, by rw [hGLen s_star]; exact j.isLt⟩, ?_⟩
        rw [segment_eq_image]
        refine ⟨q_star.2.2, hq_star.2.2, ?_⟩
        dsimp [edgeG]
        have hm : (j.val + 1) % (G s_star).length = (j.val + 1) % nG := by rw [hGLen s_star]
        simp only [hm]
      rw [← hEq_pt] at hMemG
      exact Set.disjoint_left.mp (hHyp s_star hs_star).2.2 hMemB hMemG
    rcases Classical.axiomOfChoice hSep_ij with ⟨f_sep, hf_sep⟩
    let m₀ : ℕ := Finset.univ.sup f_sep
    refine ⟨ε_seq m₀, hε_pos m₀, hε_le8 m₀, ?_⟩
    intro s hs
    rw [Set.disjoint_left]
    intro x hxB hxG
    obtain ⟨i, α, hα, hdB⟩ :=
      hEnvB_approx s hs (ε_seq m₀) (hε_pos m₀) (by linarith [hε_le8 m₀]) x hxB
    obtain ⟨j, β, hβ, hdG⟩ :=
      hEnvG_approx s hs (ε_seq m₀) (hε_pos m₀) (by linarith [hε_le8 m₀]) x hxG
    have hm₀ : f_sep (i, j) ≤ m₀ := Finset.le_sup (Finset.mem_univ (i, j))
    have hgt := hf_sep (i, j) m₀ hm₀ s hs α hα β hβ
    have htri : ‖edgeB s i α - edgeG s j β‖ ≤ ‖x - edgeB s i α‖ + ‖x - edgeG s j β‖ := by
      rw [norm_sub_rev x]
      exact norm_sub_le_norm_sub_add_norm_sub _ x _
    linarith

  have hPreconn_sweep : ∀ (Rel : ℝ → ℝ → Prop),
      Rel 0 0 →
      (∀ a b, Rel a b → Rel b a) →
      (∀ a b c, Rel a b → Rel b c → Rel a c) →
      (∀ t₀ ∈ Set.Icc (0 : ℝ) 1, ∃ δ > 0,
        ∀ t ∈ Set.Icc (0 : ℝ) 1, |t - t₀| < δ → Rel t₀ t) →
      Rel 0 1 := by
    intro Rel hRefl0 hSymm hTrans hLoc
    let U₁ : Set ℝ := {x : ℝ | ∃ t₀ ∈ Set.Icc (0 : ℝ) 1, Rel 0 t₀ ∧
      ∃ δ > 0, (∀ t ∈ Set.Icc (0 : ℝ) 1, |t - t₀| < δ → Rel t₀ t) ∧ x ∈ Metric.ball t₀ δ}
    let U₂ : Set ℝ := {x : ℝ | ∃ t₀ ∈ Set.Icc (0 : ℝ) 1, ¬ Rel 0 t₀ ∧
      ∃ δ > 0, (∀ t ∈ Set.Icc (0 : ℝ) 1, |t - t₀| < δ → Rel t₀ t) ∧ x ∈ Metric.ball t₀ δ}
    have hU₁_open : IsOpen U₁ := by
      rw [isOpen_iff_mem_nhds]
      rintro x ⟨t₀, ht₀, hR, δ, hδ, hL, hx⟩
      exact Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hx)
        (fun y hy => ⟨t₀, ht₀, hR, δ, hδ, hL, hy⟩)
    have hU₂_open : IsOpen U₂ := by
      rw [isOpen_iff_mem_nhds]
      rintro x ⟨t₀, ht₀, hnR, δ, hδ, hL, hx⟩
      exact Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hx)
        (fun y hy => ⟨t₀, ht₀, hnR, δ, hδ, hL, hy⟩)
    have hCov : Set.Icc (0 : ℝ) 1 ⊆ U₁ ∪ U₂ := by
      intro t₀ ht₀
      obtain ⟨δ, hδ, hL⟩ := hLoc t₀ ht₀
      by_cases hR : Rel 0 t₀
      · exact Or.inl ⟨t₀, ht₀, hR, δ, hδ, hL, Metric.mem_ball_self hδ⟩
      · exact Or.inr ⟨t₀, ht₀, hR, δ, hδ, hL, Metric.mem_ball_self hδ⟩
    have hDisj : Set.Icc (0 : ℝ) 1 ∩ (U₁ ∩ U₂) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro x ⟨hx, ⟨t₁, _, hR₁, δ₁, _, hL₁, hb₁⟩, ⟨t₂, _, hnR₂, δ₂, _, hL₂, hb₂⟩⟩
      rw [Metric.mem_ball, Real.dist_eq] at hb₁ hb₂
      exact hnR₂ (hTrans _ _ _ (hTrans _ _ _ hR₁ (hL₁ x hx hb₁)) (hSymm _ _ (hL₂ x hx hb₂)))
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h0_U₁ : (0 : ℝ) ∈ U₁ := by
      obtain ⟨δ, hδ, hL⟩ := hLoc 0 h0_mem
      exact ⟨0, h0_mem, hRefl0, δ, hδ, hL, Metric.mem_ball_self hδ⟩
    have hSub_U₁ : Set.Icc (0 : ℝ) 1 ⊆ U₁ := by
      rcases isPreconnected_iff_subset_of_disjoint.mp isPreconnected_Icc
        U₁ U₂ hU₁_open hU₂_open hCov hDisj with h1 | h2
      · exact h1
      · exfalso
        have hemp : (0 : ℝ) ∈ (∅ : Set ℝ) := by
          rw [← hDisj]
          exact ⟨h0_mem, h0_U₁, h2 h0_mem⟩
        exact hemp
    have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    rcases hSub_U₁ h1_mem with ⟨t₁, _, hR₁, δ₁, _, hL₁, hb₁⟩
    rw [Metric.mem_ball, Real.dist_eq] at hb₁
    exact hTrans _ _ _ hR₁ (hL₁ 1 h1_mem hb₁)

  let idIso : AmbientIsotopy := {
    H := fun _ x => x
    Hinv := fun _ x => x
    smooth := contDiff_snd
    smooth_inv := contDiff_snd
    inv_left := fun _ _ => rfl
    inv_right := fun _ _ => rfl
    start := rfl
  }

  let invIso : AmbientIsotopy → AmbientIsotopy := fun Ψ => {
    H := Ψ.Hinv
    Hinv := Ψ.H
    smooth := Ψ.smooth_inv
    smooth_inv := Ψ.smooth
    inv_left := Ψ.inv_right
    inv_right := Ψ.inv_left
    start := by
      funext x
      calc Ψ.Hinv 0 x = Ψ.Hinv 0 (Ψ.H 0 x) := by rw [Ψ.start]; rfl
        _ = x := Ψ.inv_left 0 x
  }

  let compIso : AmbientIsotopy → AmbientIsotopy → AmbientIsotopy := fun Ψ₁ Ψ₂ => {
    H := fun s x => Ψ₂.H s (Ψ₁.H s x)
    Hinv := fun s x => Ψ₁.Hinv s (Ψ₂.Hinv s x)
    smooth := Ψ₂.smooth.comp (contDiff_fst.prodMk Ψ₁.smooth)
    smooth_inv := Ψ₁.smooth_inv.comp (contDiff_fst.prodMk Ψ₂.smooth_inv)
    inv_left := fun s x => by
      rw [Ψ₂.inv_left s (Ψ₁.H s x), Ψ₁.inv_left s x]
    inv_right := fun s x => by
      rw [Ψ₁.inv_right s (Ψ₂.Hinv s x), Ψ₂.inv_right s x]
    start := by
      funext x
      change Ψ₂.H 0 (Ψ₁.H 0 x) = x
      rw [Ψ₁.start, Ψ₂.start]
      rfl
  }

  have hClosed_knotRange : ∀ K : Knot, IsClosed (Set.range K.curve) := by
    intro K
    have hEqRange : Set.range K.curve = K.curve '' Set.Icc (0 : ℝ) (2 * Real.pi) := by
      apply Set.Subset.antisymm
      · rintro y ⟨θ, rfl⟩
        have hp : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
        let k : ℤ := Int.floor (θ / (2 * Real.pi))
        let θ₀ : ℝ := θ - (k : ℝ) * (2 * Real.pi)
        have hPer : Function.Periodic K.curve (2 * Real.pi) := K.periodic
        refine ⟨θ₀, ?_, hPer.sub_int_mul_eq k⟩
        constructor
        · have hmul : (k : ℝ) * (2 * Real.pi) ≤ θ := (le_div_iff₀ hp).mp (Int.floor_le _)
          dsimp [θ₀]; linarith
        · have hmul : θ < ((k : ℝ) + 1) * (2 * Real.pi) :=
            (div_lt_iff₀ hp).mp (Int.lt_floor_add_one _)
          dsimp [θ₀]; linarith
      · exact Set.image_subset_range K.curve _
    rw [hEqRange]
    exact (isCompact_Icc.image K.smooth.continuous).isClosed

  have hClosed_rbgTorus3 : IsClosed rbgTorus3 := by
    have hContCoord : ∀ j : Fin 3, Continuous (fun x : R3 => x j) :=
      fun j => (inscribedProjR3 j).continuous
    have hf_r : Continuous (fun x : R3 => (x 0) ^ 2 + (x 1) ^ 2) :=
      ((hContCoord 0).pow 2).add ((hContCoord 1).pow 2)
    have hf_z : Continuous (fun x : R3 => |x 2|) := (hContCoord 2).abs
    change IsClosed ({x : R3 | (7 / 8 : ℝ) ^ 2 ≤ (x 0) ^ 2 + (x 1) ^ 2} ∩
      ({x : R3 | (x 0) ^ 2 + (x 1) ^ 2 ≤ (9 / 8 : ℝ) ^ 2} ∩ {x : R3 | |x 2| ≤ 1 / 16}))
    exact (isClosed_le continuous_const hf_r).inter
      ((isClosed_le hf_r continuous_const).inter (isClosed_le hf_z continuous_const))

  have hSmoothFamIso_1 : ∀ (avoid : Set R3), IsClosed avoid →
      ∀ (Γ : ℝ → ℝ → R3),
        IsSmoothKnotFamily Γ →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, Disjoint (Set.range (Γ t)) avoid) →
        ∃ Ψ : AmbientIsotopy,
          (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ avoid, Ψ.H t x = x) ∧
          Ψ.H 1 '' Set.range (Γ 0) = Set.range (Γ 1) := by
    intro avoid hClosed Γ hFam hDisj
    let Rel₁ : ℝ → ℝ → Prop := fun t₁ t₂ =>
      ∃ Ψ : AmbientIsotopy,
        (∀ s : ℝ, ∀ x ∈ avoid, Ψ.H s x = x) ∧
        Ψ.H 1 '' Set.range (Γ t₁) = Set.range (Γ t₂)
    have hRefl0 : Rel₁ 0 0 := ⟨idIso, fun _ _ _ => rfl, Set.image_id _⟩
    have hSymm : ∀ a b, Rel₁ a b → Rel₁ b a := by
      rintro a b ⟨Ψ, hFix, hImg⟩
      refine ⟨invIso Ψ, fun s x hx => ?_, ?_⟩
      · calc Ψ.Hinv s x = Ψ.Hinv s (Ψ.H s x) := by rw [hFix s x hx]
          _ = x := Ψ.inv_left s x
      · change Ψ.Hinv 1 '' Set.range (Γ b) = Set.range (Γ a)
        rw [← hImg, Set.image_image]
        simp only [Ψ.inv_left 1, Set.image_id']
    have hTrans : ∀ a b c, Rel₁ a b → Rel₁ b c → Rel₁ a c := by
      rintro a b c ⟨Ψ₁, hFix₁, hImg₁⟩ ⟨Ψ₂, hFix₂, hImg₂⟩
      refine ⟨compIso Ψ₁ Ψ₂, fun s x hx => ?_, ?_⟩
      · change Ψ₂.H s (Ψ₁.H s x) = x
        rw [hFix₁ s x hx, hFix₂ s x hx]
      · change (fun x => Ψ₂.H 1 (Ψ₁.H 1 x)) '' Set.range (Γ a) = Set.range (Γ c)
        rw [← Set.image_image, hImg₁, hImg₂]
    have hLoc : ∀ t₀ ∈ Set.Icc (0 : ℝ) 1, ∃ δ > 0,
        ∀ t ∈ Set.Icc (0 : ℝ) 1, |t - t₀| < δ → Rel₁ t₀ t := by
      intro t₀ ht₀
      obtain ⟨K₀, hK₀⟩ := hFamSliceKnot Γ t₀ hFam ht₀
      obtain ⟨r₀, Φ, hr₀_pos, hr₀_le, hΦ_src, hΦ_diff, hΦ_symm_diff, hΦ_core⟩ :=
        knot_solid_torus_tubular_nhd K₀
      rw [hK₀] at hΦ_core
      obtain ⟨r₁, hr₁_pos, hr₁_le, hDisj_r₁, hSec⟩ :=
        knot_family_avoiding_tubular_sections avoid hClosed Γ hFam t₀ ht₀
          (hDisj t₀ ht₀) r₀ Φ hr₀_pos hr₀_le hΦ_src hΦ_diff hΦ_symm_diff hΦ_core
      obtain ⟨δ_sec, hδ_sec_pos, hIso⟩ :=
        supported_solid_torus_section_isotopy r₀ Φ hr₀_pos hr₀_le hΦ_src
          hΦ_diff hΦ_symm_diff r₁ hr₁_pos hr₁_le
      obtain ⟨δ_t, hδ_t_pos, hXi⟩ := hSec δ_sec hδ_sec_pos
      refine ⟨δ_t, hδ_t_pos, fun t ht hlt => ?_⟩
      obtain ⟨ξ, hξ_sm, hξ_per, hξ_bd, hξ_img⟩ := hXi t ht hlt
      obtain ⟨Ψ, hΨ_supp, hΨ_img⟩ := hIso ξ hξ_sm hξ_per hξ_bd
      have hCore_img : Φ '' stdUnitCircle = Set.range (Γ t₀) := by
        unfold stdUnitCircle
        rw [← Set.range_comp]
        congr 1
        funext θ
        exact hΦ_core θ
      refine ⟨Ψ, fun s x hx => hΨ_supp s x (Set.disjoint_right.mp hDisj_r₁ hx), ?_⟩
      rwa [hCore_img, hξ_img] at hΨ_img
    obtain ⟨Ψ, hFix, hImg⟩ := hPreconn_sweep Rel₁ hRefl0 hSymm hTrans hLoc
    exact ⟨Ψ, fun t _ x hx => hFix t x hx, hImg⟩

  have hSmoothFamIso_2 : ∀ (avoid : Set R3), IsClosed avoid →
      ∀ (Γ_B Γ_G : ℝ → ℝ → R3),
        IsSmoothKnotFamily Γ_B →
        IsSmoothKnotFamily Γ_G →
        (∀ t ∈ Set.Icc (0 : ℝ) 1,
          Disjoint (Set.range (Γ_B t)) (Set.range (Γ_G t)) ∧
          Disjoint (Set.range (Γ_B t)) avoid ∧
          Disjoint (Set.range (Γ_G t)) avoid) →
        ∃ Ψ : AmbientIsotopy,
          (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ avoid, Ψ.H t x = x) ∧
          Ψ.H 1 '' Set.range (Γ_B 0) = Set.range (Γ_B 1) ∧
          Ψ.H 1 '' Set.range (Γ_G 0) = Set.range (Γ_G 1) := by
    intro avoid hClosed Γ_B Γ_G hFam_B hFam_G hDisj
    let Rel₂ : ℝ → ℝ → Prop := fun t₁ t₂ =>
      ∃ Ψ : AmbientIsotopy,
        (∀ s : ℝ, ∀ x ∈ avoid, Ψ.H s x = x) ∧
        Ψ.H 1 '' Set.range (Γ_B t₁) = Set.range (Γ_B t₂) ∧
        Ψ.H 1 '' Set.range (Γ_G t₁) = Set.range (Γ_G t₂)
    have hRefl0 : Rel₂ 0 0 := ⟨idIso, fun _ _ _ => rfl, Set.image_id _, Set.image_id _⟩
    have hSymm : ∀ a b, Rel₂ a b → Rel₂ b a := by
      rintro a b ⟨Ψ, hFix, hImgB, hImgG⟩
      refine ⟨invIso Ψ, fun s x hx => ?_, ?_, ?_⟩
      · calc Ψ.Hinv s x = Ψ.Hinv s (Ψ.H s x) := by rw [hFix s x hx]
          _ = x := Ψ.inv_left s x
      · change Ψ.Hinv 1 '' Set.range (Γ_B b) = Set.range (Γ_B a)
        rw [← hImgB, Set.image_image]
        simp only [Ψ.inv_left 1, Set.image_id']
      · change Ψ.Hinv 1 '' Set.range (Γ_G b) = Set.range (Γ_G a)
        rw [← hImgG, Set.image_image]
        simp only [Ψ.inv_left 1, Set.image_id']
    have hTrans : ∀ a b c, Rel₂ a b → Rel₂ b c → Rel₂ a c := by
      rintro a b c ⟨Ψ₁, hFix₁, hB₁, hG₁⟩ ⟨Ψ₂, hFix₂, hB₂, hG₂⟩
      refine ⟨compIso Ψ₁ Ψ₂, fun s x hx => ?_, ?_, ?_⟩
      · change Ψ₂.H s (Ψ₁.H s x) = x
        rw [hFix₁ s x hx, hFix₂ s x hx]
      · change (fun x => Ψ₂.H 1 (Ψ₁.H 1 x)) '' Set.range (Γ_B a) = Set.range (Γ_B c)
        rw [← Set.image_image, hB₁, hB₂]
      · change (fun x => Ψ₂.H 1 (Ψ₁.H 1 x)) '' Set.range (Γ_G a) = Set.range (Γ_G c)
        rw [← Set.image_image, hG₁, hG₂]
    have hUnit_sub_tor : ∀ r : ℝ, 0 < r → stdUnitCircle ⊆ solidTorus r := by
      intro r hr
      rintro _ ⟨θ, rfl⟩
      have h0 : (BraidClosure.mkR3 (Real.cos θ) (Real.sin θ) 0) 0 = Real.cos θ := rfl
      have h1 : (BraidClosure.mkR3 (Real.cos θ) (Real.sin θ) 0) 1 = Real.sin θ := rfl
      have h2 : (BraidClosure.mkR3 (Real.cos θ) (Real.sin θ) 0) 2 = 0 := rfl
      unfold solidTorus torusRho
      change _ ∧ _
      simp only [h0, h1, h2, Real.cos_sq_add_sin_sq, Real.sqrt_one]
      exact ⟨by norm_num, by nlinarith⟩
    have hLoc : ∀ t₀ ∈ Set.Icc (0 : ℝ) 1, ∃ δ > 0,
        ∀ t ∈ Set.Icc (0 : ℝ) 1, |t - t₀| < δ → Rel₂ t₀ t := by
      intro t₀ ht₀
      obtain ⟨K_B₀, hKB₀⟩ := hFamSliceKnot Γ_B t₀ hFam_B ht₀
      obtain ⟨K_G₀, hKG₀⟩ := hFamSliceKnot Γ_G t₀ hFam_G ht₀
      have hClosed_G₀ : IsClosed (Set.range (Γ_G t₀)) := by
        rw [← hKG₀]
        exact hClosed_knotRange K_G₀
      let avoid₁ : Set R3 := avoid ∪ Set.range (Γ_G t₀)
      have hClosed_av₁ : IsClosed avoid₁ := hClosed.union hClosed_G₀
      have hDisj_B₀_av₁ : Disjoint (Set.range (Γ_B t₀)) avoid₁ :=
        Set.disjoint_union_right.mpr ⟨(hDisj t₀ ht₀).2.1, (hDisj t₀ ht₀).1⟩
      obtain ⟨r₀_B, Φ_B, hr₀B_pos, hr₀B_le, hΦB_src, hΦB_diff, hΦB_symm_diff, hΦB_core⟩ :=
        knot_solid_torus_tubular_nhd K_B₀
      rw [hKB₀] at hΦB_core
      obtain ⟨r₁_B, hr₁B_pos, hr₁B_le, hDisj_B1, hSec_B⟩ :=
        knot_family_avoiding_tubular_sections avoid₁ hClosed_av₁ Γ_B hFam_B t₀ ht₀
          hDisj_B₀_av₁ r₀_B Φ_B hr₀B_pos hr₀B_le hΦB_src hΦB_diff hΦB_symm_diff hΦB_core
      let K_tor : Set R3 := {u : R3 | (torusRho u - 1) ^ 2 + (u 2) ^ 2 ≤ (r₁_B / 2) ^ 2}
      have hr₁B_half_pos : 0 < r₁_B / 2 := by linarith
      have hr₁B_half_le8 : r₁_B / 2 ≤ 1 / 8 := by linarith
      have hSolidHalf_sub : solidTorus (r₁_B / 2) ⊆ K_tor := fun u hu => le_of_lt hu.2
      have hKtor_props : ∀ u ∈ K_tor,
          u ∈ solidTorus r₁_B ∧ u ∈ Metric.closedBall (0 : R3) 2 := by
        intro u hu
        change (torusRho u - 1) ^ 2 + (u 2) ^ 2 ≤ (r₁_B / 2) ^ 2 at hu
        have hbd64 : (r₁_B / 2) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by nlinarith
        have hrho_sq : (torusRho u - 1) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 :=
          le_trans (le_add_of_nonneg_right (sq_nonneg (u 2))) (le_trans hu hbd64)
        have hu2_sq : (u 2) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 :=
          le_trans (le_add_of_nonneg_left (sq_nonneg _)) (le_trans hu hbd64)
        have hrho_lo : 7 / 8 ≤ torusRho u := by nlinarith
        have hrho_hi : torusRho u ≤ 9 / 8 := by nlinarith
        have hxy_eq : (torusRho u) ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := by
          unfold torusRho
          exact Real.sq_sqrt (by positivity)
        have hxy_lo : 49 / 64 ≤ (u 0) ^ 2 + (u 1) ^ 2 := by
          rw [← hxy_eq]; nlinarith
        have hxy_hi : (u 0) ^ 2 + (u 1) ^ 2 ≤ 81 / 64 := by
          rw [← hxy_eq]; nlinarith
        have hnorm_sq : ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) u, Fin.sum_univ_three]
          simp only [Real.norm_eq_abs, sq_abs]
        refine ⟨⟨by linarith, by nlinarith [hr₁B_pos]⟩, ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        have h4 : ‖u‖ ^ 2 ≤ 4 := by linarith
        nlinarith [norm_nonneg u]
      have hClosed_Ktor : IsClosed K_tor := by
        have hc0 : Continuous (fun u : R3 => u 0) := (inscribedProjR3 0).continuous
        have hc1 : Continuous (fun u : R3 => u 1) := (inscribedProjR3 1).continuous
        have hc2 : Continuous (fun u : R3 => u 2) := (inscribedProjR3 2).continuous
        have hc_rho : Continuous torusRho :=
          Real.continuous_sqrt.comp ((hc0.pow 2).add (hc1.pow 2))
        exact isClosed_le (((hc_rho.sub continuous_const).pow 2).add (hc2.pow 2)) continuous_const
      have hComp_Ktor : IsCompact K_tor :=
        (isCompact_closedBall (0 : R3) 2).of_isClosed_subset hClosed_Ktor
          (fun u hu => (hKtor_props u hu).2)
      have hKtor_sub_src : K_tor ⊆ Φ_B.source := by
        rw [hΦB_src]
        intro u hu
        rcases (hKtor_props u hu).1 with ⟨h1, h2⟩
        exact ⟨h1, lt_of_lt_of_le h2 (by nlinarith [hr₁B_pos, hr₁B_le])⟩
      let C_B : Set R3 := Φ_B '' K_tor
      have hClosed_CB : IsClosed C_B :=
        (hComp_Ktor.image_of_continuousOn (hΦB_diff.continuousOn.mono hKtor_sub_src)).isClosed
      have hCB_sub_B1 : C_B ⊆ Φ_B '' solidTorus r₁_B :=
        Set.image_mono (fun u hu => (hKtor_props u hu).1)
      let U_B : Set R3 := Φ_B '' solidTorus (r₁_B / 2)
      have hUB_sub_CB : U_B ⊆ C_B := Set.image_mono hSolidHalf_sub
      have hDisj_UB_avoid : Disjoint U_B avoid :=
        Disjoint.mono_left (hUB_sub_CB.trans hCB_sub_B1)
          (Set.disjoint_union_right.mp hDisj_B1).1
      have hDisj_G0_CB : Disjoint (Set.range (Γ_G t₀)) C_B :=
        (Disjoint.mono_left hCB_sub_B1 (Set.disjoint_union_right.mp hDisj_B1).2).symm
      let avoid₂ : Set R3 := avoid ∪ C_B
      have hClosed_av₂ : IsClosed avoid₂ := hClosed.union hClosed_CB
      have hDisj_G0_av₂ : Disjoint (Set.range (Γ_G t₀)) avoid₂ :=
        Set.disjoint_union_right.mpr ⟨(hDisj t₀ ht₀).2.2, hDisj_G0_CB⟩
      obtain ⟨r₀_G, Φ_G, hr₀G_pos, hr₀G_le, hΦG_src, hΦG_diff, hΦG_symm_diff, hΦG_core⟩ :=
        knot_solid_torus_tubular_nhd K_G₀
      rw [hKG₀] at hΦG_core
      obtain ⟨r₁_G, hr₁G_pos, hr₁G_le, hDisj_G1, hSec_G⟩ :=
        knot_family_avoiding_tubular_sections avoid₂ hClosed_av₂ Γ_G hFam_G t₀ ht₀
          hDisj_G0_av₂ r₀_G Φ_G hr₀G_pos hr₀G_le hΦG_src hΦG_diff hΦG_symm_diff hΦG_core
      let U_G : Set R3 := Φ_G '' solidTorus r₁_G
      have hDisj_UG_avoid : Disjoint U_G avoid := (Set.disjoint_union_right.mp hDisj_G1).1
      have hDisj_UG_UB : Disjoint U_G U_B :=
        Disjoint.mono_right hUB_sub_CB (Set.disjoint_union_right.mp hDisj_G1).2
      obtain ⟨δ_sec_B, hδsecB_pos, hIso_B⟩ :=
        supported_solid_torus_section_isotopy r₀_B Φ_B hr₀B_pos hr₀B_le hΦB_src
          hΦB_diff hΦB_symm_diff (r₁_B / 2) hr₁B_half_pos (by linarith)
      obtain ⟨δ_sec_G, hδsecG_pos, hIso_G⟩ :=
        supported_solid_torus_section_isotopy r₀_G Φ_G hr₀G_pos hr₀G_le hΦG_src
          hΦG_diff hΦG_symm_diff r₁_G hr₁G_pos hr₁G_le
      let δ_clamp_G : ℝ := min δ_sec_G (r₁_G / 2)
      have hδclampG_pos : 0 < δ_clamp_G := lt_min hδsecG_pos (by linarith)
      obtain ⟨δ_t_B, hδtB_pos, hXi_B⟩ := hSec_B δ_sec_B hδsecB_pos
      obtain ⟨δ_t_G, hδtG_pos, hXi_G⟩ := hSec_G δ_clamp_G hδclampG_pos
      refine ⟨min δ_t_B δ_t_G, lt_min hδtB_pos hδtG_pos, fun t ht hlt => ?_⟩
      obtain ⟨ξ_B, hξB_sm, hξB_per, hξB_bd, hξB_img⟩ :=
        hXi_B t ht (lt_of_lt_of_le hlt (min_le_left _ _))
      obtain ⟨ξ_G, hξG_sm, hξG_per, hξG_bd, hξG_img⟩ :=
        hXi_G t ht (lt_of_lt_of_le hlt (min_le_right _ _))
      obtain ⟨Ψ_B, hΨB_supp, hΨB_img⟩ := hIso_B ξ_B hξB_sm hξB_per hξB_bd
      obtain ⟨Ψ_G, hΨG_supp, hΨG_img⟩ :=
        hIso_G ξ_G hξG_sm hξG_per (fun θ =>
          ⟨le_trans (hξG_bd θ).1 (min_le_left _ _),
           le_trans (hξG_bd θ).2 (min_le_left _ _)⟩)
      have hCore_B : Φ_B '' stdUnitCircle = Set.range (Γ_B t₀) := by
        unfold stdUnitCircle
        rw [← Set.range_comp]
        congr 1; funext θ; exact hΦB_core θ
      have hCore_G : Φ_G '' stdUnitCircle = Set.range (Γ_G t₀) := by
        unfold stdUnitCircle
        rw [← Set.range_comp]
        congr 1; funext θ; exact hΦG_core θ
      have hRange_B0_sub : Set.range (Γ_B t₀) ⊆ U_B := by
        rw [← hCore_B]
        exact Set.image_mono (hUnit_sub_tor (r₁_B / 2) hr₁B_half_pos)
      have hSecG_sub : torusSectionSet ξ_G ⊆ solidTorus r₁_G := by
        rintro _ ⟨θ, rfl⟩
        have hb1 : |(ξ_G θ).1| ≤ r₁_G / 2 := le_trans (hξG_bd θ).1 (min_le_right _ _)
        have hb2 : |(ξ_G θ).2| ≤ r₁_G / 2 := le_trans (hξG_bd θ).2 (min_le_right _ _)
        have hr1G_le4 : r₁_G ≤ 1 / 4 := le_trans hr₁G_le hr₀G_le
        have h1x_lo : 7 / 8 ≤ 1 + (ξ_G θ).1 := by linarith [(abs_le.mp hb1).1]
        have hu0 : (torusSectionPoint ξ_G θ) 0 = (1 + (ξ_G θ).1) * Real.cos θ := rfl
        have hu1 : (torusSectionPoint ξ_G θ) 1 = (1 + (ξ_G θ).1) * Real.sin θ := rfl
        have hu2 : (torusSectionPoint ξ_G θ) 2 = (ξ_G θ).2 := rfl
        have hxy : ((torusSectionPoint ξ_G θ) 0) ^ 2 + ((torusSectionPoint ξ_G θ) 1) ^ 2 =
            (1 + (ξ_G θ).1) ^ 2 := by
          rw [hu0, hu1]
          linear_combination (1 + (ξ_G θ).1) ^ 2 * Real.cos_sq_add_sin_sq θ
        have hrho : torusRho (torusSectionPoint ξ_G θ) = 1 + (ξ_G θ).1 := by
          unfold torusRho
          rw [hxy, Real.sqrt_sq (by linarith)]
        have hsq1 : ((ξ_G θ).1) ^ 2 ≤ (r₁_G / 2) ^ 2 := by
          rw [← sq_abs ((ξ_G θ).1)]
          nlinarith [abs_nonneg (ξ_G θ).1]
        have hsq2 : ((ξ_G θ).2) ^ 2 ≤ (r₁_G / 2) ^ 2 := by
          rw [← sq_abs ((ξ_G θ).2)]
          nlinarith [abs_nonneg (ξ_G θ).2]
        unfold solidTorus
        change _ ∧ _
        simp only [hxy, hrho, hu2, add_sub_cancel_left]
        exact ⟨by nlinarith, by nlinarith [hr₁G_pos]⟩
      have hRange_Gt_sub : Set.range (Γ_G t) ⊆ U_G := by
        rw [← hξG_img]
        exact Set.image_mono hSecG_sub
      refine ⟨compIso Ψ_G Ψ_B, ?_, ?_, ?_⟩
      · intro s x hx
        change Ψ_B.H s (Ψ_G.H s x) = x
        rw [hΨG_supp s x (Set.disjoint_right.mp hDisj_UG_avoid hx),
            hΨB_supp s x (Set.disjoint_right.mp hDisj_UB_avoid hx)]
      · change (fun x => Ψ_B.H 1 (Ψ_G.H 1 x)) '' Set.range (Γ_B t₀) = Set.range (Γ_B t)
        rw [← Set.image_image]
        have hFix_G_on_B0 : Ψ_G.H 1 '' Set.range (Γ_B t₀) = Set.range (Γ_B t₀) := by
          have hEqOn : Set.EqOn (Ψ_G.H 1) id (Set.range (Γ_B t₀)) :=
            fun x hx => hΨG_supp 1 x (Set.disjoint_right.mp hDisj_UG_UB (hRange_B0_sub hx))
          rw [Set.image_congr hEqOn, Set.image_id]
        rw [hFix_G_on_B0, ← hCore_B, hΨB_img, hξB_img]
      · change (fun x => Ψ_B.H 1 (Ψ_G.H 1 x)) '' Set.range (Γ_G t₀) = Set.range (Γ_G t)
        rw [← Set.image_image, ← hCore_G, hΨG_img, hξG_img]
        have hEqOn : Set.EqOn (Ψ_B.H 1) id (Set.range (Γ_G t)) :=
          fun y hy => hΨB_supp 1 y (Set.disjoint_left.mp hDisj_UG_UB (hRange_Gt_sub hy))
        rw [Set.image_congr hEqOn, Set.image_id]
    obtain ⟨Ψ, hFix, hImgB, hImgG⟩ := hPreconn_sweep Rel₂ hRefl0 hSymm hTrans hLoc
    exact ⟨Ψ, fun t _ x hx => hFix t x hx, hImgB, hImgG⟩

  have hLerpFam : ∀ (U₀ U₁ : List R3) (ε : ℝ),
      U₁.length = U₀.length →
      0 < ε → ε ≤ 1 / 4 →
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        IsSimplePoly (lerpVerts U₀ U₁ s) ∧
        ValidRoundingRadius (lerpVerts U₀ U₁ s) ε) →
      IsSmoothKnotFamily
        (fun t θ => smoothCornerRound (lerpVerts U₀ U₁ (symmStep t)) ε θ) := by
    intro U₀ U₁ ε hLenU hEpsPos hEpsLe hSV
    let V_t : ℝ → List R3 := fun t => lerpVerts U₀ U₁ (symmStep t)
    have hVLen : ∀ t : ℝ, (V_t t).length = U₀.length :=
      fun t => hLerp_len U₀ U₁ (symmStep t) hLenU
    have hVertSm : ∀ i : Fin U₀.length,
        ContDiff ℝ (⊤ : ℕ∞) (fun t => (V_t t)[i.val]'(by rw [hVLen t]; exact i.isLt)) := by
      intro i
      have hfn : (fun t => (V_t t)[i.val]'(by rw [hVLen t]; exact i.isLt)) =
          fun t => (1 - symmStep t) • (U₀[i.val]'i.isLt) +
            (symmStep t) • (U₁[i.val]'(by rw [hLenU]; exact i.isLt)) := by
        funext t
        unfold V_t lerpVerts
        exact List.getElem_zipWith
      rw [hfn]
      exact (((contDiff_const.sub hSymm_smooth).smul contDiff_const).add
        (hSymm_smooth.smul contDiff_const))
    exact parametric_corner_round_knot_family U₀.length V_t (fun _ => ε) hVLen
      hVertSm contDiff_const (fun _ => ⟨hEpsPos, hEpsLe⟩)
      (fun t _ => (hSV (symmStep t) (hSymm_bounds t)).1)
      (fun t _ => (hSV (symmStep t) (hSymm_bounds t)).2)

  have hEnv_mono : ∀ (V : List R3) (ε_a ε_b : ℝ),
      ValidRoundingRadius V ε_a → 0 < ε_b → ε_b ≤ ε_a →
      ValidRoundingRadius V ε_b ∧ polyRoundEnv V ε_b ⊆ polyRoundEnv V ε_a := by
    intro V ε_a ε_b hVa hpos hle
    obtain ⟨hVb, hTriSub⟩ := corner_round_avoidance_and_radius_tools.2.1 V ε_a ε_b hVa hpos hle
    refine ⟨hVb, ?_⟩
    unfold polyRoundEnv
    exact Set.union_subset_union_right (plPolyImage V) (Set.iUnion_mono hTriSub)

  have hEnvDisj_iff : ∀ (V : List R3) (ε : ℝ) (S : Set R3),
      Disjoint (polyRoundEnv V ε) S ↔
        Disjoint (plPolyImage V) S ∧ ∀ k : Fin V.length, Disjoint (cornerTri V ε k) S := by
    intro V ε S
    unfold polyRoundEnv
    rw [Set.disjoint_union_left, Set.disjoint_iUnion_left]

  have hLiftOpenSeg : ∀ (avoid : Set R3), IsClosed avoid →
      ∀ (V W : List R3),
        IsSimplePoly V →
        Disjoint (plPolyImage V) avoid →
        Relation.ReflTransGen OpenSegSubdivStep V W →
        IsSimplePoly W ∧
        plPolyImage W = plPolyImage V ∧
        ∀ (ε₁ ε₂ : ℝ),
          ValidRoundingRadius V ε₁ →
          ValidRoundingRadius W ε₂ →
          (∀ k : Fin V.length, Disjoint (cornerTri V ε₁ k) avoid) →
          (∀ k : Fin W.length, Disjoint (cornerTri W ε₂ k) avoid) →
          ∀ (K₁ K₂ : Knot),
            K₁.curve = smoothCornerRound V ε₁ →
            K₂.curve = smoothCornerRound W ε₂ →
            ∃ Ψ : AmbientIsotopy,
              (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ avoid, Ψ.H t x = x) ∧
              Ψ.H 1 '' Set.range K₁.curve = Set.range K₂.curve := by
    intro avoid hClosed
    let AmbFix : Set R3 → Set R3 → Prop := fun A B =>
      ∃ Ψ : AmbientIsotopy,
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ avoid, Ψ.H t x = x) ∧
        Ψ.H 1 '' A = B
    have hAmbTrans : ∀ {A B C : Set R3}, AmbFix A B → AmbFix B C → AmbFix A C := by
      rintro A B C ⟨Ψ₁, hF₁, hI₁⟩ ⟨Ψ₂, hF₂, hI₂⟩
      refine ⟨compIso Ψ₁ Ψ₂, fun t ht x hx => ?_, ?_⟩
      · change Ψ₂.H t (Ψ₁.H t x) = x
        rw [hF₁ t ht x hx, hF₂ t ht x hx]
      · change (fun x => Ψ₂.H 1 (Ψ₁.H 1 x)) '' A = C
        rw [← Set.image_image, hI₁, hI₂]
    have hRot_avoid : ∀ (L₁ rest : List R3),
        IsSimplePoly (L₁ ++ rest) →
        Disjoint (plPolyImage (L₁ ++ rest)) avoid →
        IsSimplePoly (rest ++ L₁) ∧
        plPolyImage (rest ++ L₁) = plPolyImage (L₁ ++ rest) ∧
        Relation.ReflTransGen (AvoidPLStep avoid) (L₁ ++ rest) (rest ++ L₁) := by
      intro L₁
      induction L₁ with
      | nil =>
          intro rest hS _
          rw [List.nil_append, List.append_nil]
          exact ⟨hS, rfl, Relation.ReflTransGen.refl⟩
      | cons v vs ih =>
          intro rest hS hD
          have hcons : (v :: vs) ++ rest = v :: (vs ++ rest) := List.cons_append
          rcases reindexing_smooth_corner_round_invariance.1 v (vs ++ rest) with
            ⟨hS1, hI1, _, _⟩
          have hS_mid : IsSimplePoly (vs ++ (rest ++ [v])) := by
            simpa only [List.append_assoc] using hS1.mp (hcons ▸ hS)
          have hI_mid : plPolyImage (vs ++ (rest ++ [v])) = plPolyImage ((v :: vs) ++ rest) := by
            simpa only [List.append_assoc, hcons] using hI1.symm
          have hD_mid : Disjoint (plPolyImage (vs ++ (rest ++ [v]))) avoid := by
            rwa [hI_mid]
          have hStep1 : AvoidPLStep avoid ((v :: vs) ++ rest) (vs ++ (rest ++ [v])) := by
            refine ⟨hS, hS_mid, hD, hD_mid, Or.inl ⟨v, vs ++ rest, hcons, ?_⟩⟩
            simp [List.append_assoc]
          obtain ⟨hS_end, hI_end, hCh_end⟩ := ih (rest ++ [v]) hS_mid hD_mid
          have ha_end : (rest ++ [v]) ++ vs = rest ++ (v :: vs) := by simp [List.append_assoc]
          rw [ha_end] at hS_end hI_end hCh_end
          exact ⟨hS_end, hI_end.trans hI_mid,
            Relation.ReflTransGen.head hStep1 hCh_end⟩
    have hSingleStep : ∀ (V₁ V₂ : List R3),
        IsSimplePoly V₁ →
        Disjoint (plPolyImage V₁) avoid →
        OpenSegSubdivStep V₁ V₂ →
        IsSimplePoly V₂ ∧
        plPolyImage V₂ = plPolyImage V₁ ∧
        ∀ (ε₁ ε₂ : ℝ),
          ValidRoundingRadius V₁ ε₁ →
          ValidRoundingRadius V₂ ε₂ →
          (∀ k : Fin V₁.length, Disjoint (cornerTri V₁ ε₁ k) avoid) →
          (∀ k : Fin V₂.length, Disjoint (cornerTri V₂ ε₂ k) avoid) →
          ∀ (K₁ K₂ : Knot),
            K₁.curve = smoothCornerRound V₁ ε₁ →
            K₂.curve = smoothCornerRound V₂ ε₂ →
            AmbFix (Set.range K₁.curve) (Set.range K₂.curve) := by
      intro V₁ V₂ hS₁ hD₁ hStep
      rcases hStep with hCyc | ⟨L₁, A, P, C, L₂, hV₁_eq, hV₂_eq, hP_open⟩
      · rcases hCyc with ⟨v, vs, rfl, rfl⟩
        rcases reindexing_smooth_corner_round_invariance.1 v vs with ⟨hS_iff, hI_eq, _, _⟩
        have hS₂ : IsSimplePoly (vs ++ [v]) := hS_iff.mp hS₁
        have hD₂ : Disjoint (plPolyImage (vs ++ [v])) avoid := by rwa [← hI_eq]
        refine ⟨hS₂, hI_eq.symm, fun ε₁ ε₂ hVal₁ hVal₂ hTri₁ hTri₂ K₁ K₂ hK₁ hK₂ => ?_⟩
        let P₁ : PLKnot := ⟨v :: vs, hS₁.1⟩
        let P₂ : PLKnot := ⟨vs ++ [v], hS₂.1⟩
        have hAvStep : AvoidPLStep avoid P₁.vertices P₂.vertices :=
          ⟨hS₁, hS₂, hD₁, hD₂, Or.inl ⟨v, vs, rfl, rfl⟩⟩
        exact hAvoidIso avoid hClosed P₁ P₂
          (fun s t hs ht h => hS₁.2 s hs t ht h)
          (fun s t hs ht h => hS₂.2 s hs t ht h)
          hD₁ (Relation.ReflTransGen.single hAvStep)
          ε₁ ε₂ hVal₁ hVal₂ hTri₁ hTri₂ K₁ K₂ hK₁ hK₂
      · let R : List R3 := L₂ ++ L₁
        have hV₁_rot : V₁ = L₁ ++ (A :: C :: L₂) := by simp [hV₁_eq, List.append_assoc]
        have hACR_eq : (A :: C :: L₂) ++ L₁ = A :: C :: R := by simp [R]
        obtain ⟨hS_ACR, hI_ACR, hCh_rot1⟩ :=
          hRot_avoid L₁ (A :: C :: L₂) (hV₁_rot ▸ hS₁) (hV₁_rot ▸ hD₁)
        rw [hACR_eq] at hS_ACR
        rw [← hV₁_rot, hACR_eq] at hI_ACR hCh_rot1
        have hD_ACR : Disjoint (plPolyImage (A :: C :: R)) avoid := by rwa [hI_ACR]
        let M : R3 := (1 / 2 : ℝ) • (A + C)
        have hM_open : M ∈ openSegment ℝ A C := by
          rw [openSegment_eq_image]
          refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
          dsimp [M]
          rw [smul_add]
          norm_num
        let V_mid : List R3 := A :: M :: C :: R
        let V_P : List R3 := A :: P :: C :: R
        have hLerp_MP : ∀ s : ℝ,
            lerpVerts V_mid V_P s = A :: ((1 - s) • M + s • P) :: C :: R := by
          intro s
          have hv : ∀ v : R3, (1 - s) • v + s • v = v :=
            fun v => by rw [sub_smul, one_smul, sub_add_cancel]
          change ((1 - s) • A + s • A) :: ((1 - s) • M + s • P) ::
            ((1 - s) • C + s • C) :: lerpVerts R R s = _
          rw [hv A, hv C, hLerp_self R s]
        have hHom_MP : ∀ s ∈ Set.Icc (0 : ℝ) 1,
            IsSimplePoly (lerpVerts V_mid V_P s) ∧
            plPolyImage (lerpVerts V_mid V_P s) = plPolyImage V₁ := by
          intro s hs
          have hPs_open : (1 - s) • M + s • P ∈ openSegment ℝ A C :=
            convex_openSegment A C hM_open hP_open
              (by linarith [hs.2]) hs.1 (by ring)
          obtain ⟨hSs, hIs⟩ := hHeadOpenSeg A ((1 - s) • M + s • P) C R hS_ACR hPs_open
          rw [hLerp_MP s]
          exact ⟨hSs, hIs.trans hI_ACR⟩
        have hS_mid : IsSimplePoly V_mid := by
          have h0 := (hHom_MP 0 ⟨le_rfl, zero_le_one⟩).1
          rwa [hLerp_zero V_mid V_P rfl] at h0
        have hI_mid : plPolyImage V_mid = plPolyImage V₁ := by
          have h0 := (hHom_MP 0 ⟨le_rfl, zero_le_one⟩).2
          rwa [hLerp_zero V_mid V_P rfl] at h0
        have hS_P : IsSimplePoly V_P := by
          have h1 := (hHom_MP 1 ⟨zero_le_one, le_rfl⟩).1
          rwa [hLerp_one V_mid V_P rfl] at h1
        have hI_P : plPolyImage V_P = plPolyImage V₁ := by
          have h1 := (hHom_MP 1 ⟨zero_le_one, le_rfl⟩).2
          rwa [hLerp_one V_mid V_P rfl] at h1
        have hVP_split : V_P = (A :: P :: C :: L₂) ++ L₁ := by simp [V_P, R]
        have hV₂_rot : L₁ ++ (A :: P :: C :: L₂) = V₂ := by simp [hV₂_eq, List.append_assoc]
        obtain ⟨hS₂, hI₂, hCh_rot2⟩ :=
          hRot_avoid (A :: P :: C :: L₂) L₁ (hVP_split ▸ hS_P)
            (hVP_split ▸ (hI_P.symm ▸ hD₁))
        rw [hV₂_rot] at hS₂
        rw [← hVP_split, hV₂_rot] at hI₂ hCh_rot2
        refine ⟨hS₂, hI₂.trans hI_P,
          fun ε₁ ε₂ hVal₁ hVal₂ hTri₁ hTri₂ K₁ K₂ hK₁ hK₂ => ?_⟩
        obtain ⟨ε₀, hε₀_pos, hε₀_le8, hε₀_spec⟩ :=
          hLerpUniform_avoid avoid hClosed V_mid V_P rfl (fun s hs =>
            ⟨(hHom_MP s hs).1, (hHom_MP s hs).2.symm ▸ hD₁⟩)
        obtain ⟨hVal_mid, hDisj_mid_env⟩ := hε₀_spec 0 ⟨le_rfl, zero_le_one⟩
        rw [hLerp_zero V_mid V_P rfl] at hVal_mid hDisj_mid_env
        obtain ⟨hVal_P, hDisj_P_env⟩ := hε₀_spec 1 ⟨zero_le_one, le_rfl⟩
        rw [hLerp_one V_mid V_P rfl] at hVal_P hDisj_P_env
        obtain ⟨K_mid, hK_mid⟩ := hMkKnot V_mid ε₀ hS_mid hVal_mid
        obtain ⟨K_P, hK_P⟩ := hMkKnot V_P ε₀ hS_P hVal_P
        have hStep_col : AvoidPLStep avoid (A :: C :: R) V_mid :=
          ⟨hS_ACR, hS_mid, hD_ACR, hI_mid.symm ▸ hD₁,
           Or.inr (Or.inr (Or.inl ⟨[], A, C, R, rfl, rfl⟩))⟩
        have hCh_1_mid : Relation.ReflTransGen (AvoidPLStep avoid) V₁ V_mid :=
          Relation.ReflTransGen.tail hCh_rot1 hStep_col
        let P_V₁ : PLKnot := ⟨V₁, hS₁.1⟩
        let P_mid : PLKnot := ⟨V_mid, hS_mid.1⟩
        let P_P : PLKnot := ⟨V_P, hS_P.1⟩
        let P_V₂ : PLKnot := ⟨V₂, hS₂.1⟩
        have hIso_1_mid : AmbFix (Set.range K₁.curve) (Set.range K_mid.curve) :=
          hAvoidIso avoid hClosed P_V₁ P_mid
            (fun s t hs ht h => hS₁.2 s hs t ht h)
            (fun s t hs ht h => hS_mid.2 s hs t ht h)
            hD₁ hCh_1_mid ε₁ ε₀ hVal₁ hVal_mid
            hTri₁ ((hEnvDisj_iff V_mid ε₀ avoid).mp hDisj_mid_env).2
            K₁ K_mid hK₁ hK_mid
        have hFam_MP : IsSmoothKnotFamily
            (fun t θ => smoothCornerRound (lerpVerts V_mid V_P (symmStep t)) ε₀ θ) :=
          hLerpFam V_mid V_P ε₀ rfl hε₀_pos (by linarith)
            (fun s hs => ⟨(hHom_MP s hs).1, (hε₀_spec s hs).1⟩)
        have hFam_MP_disj : ∀ t ∈ Set.Icc (0 : ℝ) 1,
            Disjoint
              (Set.range (fun θ => smoothCornerRound (lerpVerts V_mid V_P (symmStep t)) ε₀ θ))
              avoid := by
          intro t _
          have hs := hSymm_bounds t
          have hSub := corner_round_avoidance_and_radius_tools.1
            (lerpVerts V_mid V_P (symmStep t)) ε₀
            (hHom_MP (symmStep t) hs).1.1 hε₀_pos (by linarith)
          exact Disjoint.mono_left hSub (hε₀_spec (symmStep t) hs).2
        have hIso_mid_P : AmbFix (Set.range K_mid.curve) (Set.range K_P.curve) := by
          obtain ⟨Ψ, hF, hI⟩ := hSmoothFamIso_1 avoid hClosed _ hFam_MP hFam_MP_disj
          rw [hSymm_zero, hLerp_zero V_mid V_P rfl, ← hK_mid,
              hSymm_one, hLerp_one V_mid V_P rfl, ← hK_P] at hI
          exact ⟨Ψ, hF, hI⟩
        have hIso_P_2 : AmbFix (Set.range K_P.curve) (Set.range K₂.curve) :=
          hAvoidIso avoid hClosed P_P P_V₂
            (fun s t hs ht h => hS_P.2 s hs t ht h)
            (fun s t hs ht h => hS₂.2 s hs t ht h)
            (hI_P.symm ▸ hD₁) hCh_rot2 ε₀ ε₂ hVal_P hVal₂
            ((hEnvDisj_iff V_P ε₀ avoid).mp hDisj_P_env).2 hTri₂
            K_P K₂ hK_P hK₂
        exact hAmbTrans hIso_1_mid (hAmbTrans hIso_mid_P hIso_P_2)
    intro V W hSV hDV hChain
    induction hChain using Relation.ReflTransGen.head_induction_on with
    | refl =>
        refine ⟨hSV, rfl, fun ε₁ ε₂ hVal₁ hVal₂ hTri₁ hTri₂ K₁ K₂ hK₁ hK₂ => ?_⟩
        let P_W : PLKnot := ⟨W, hSV.1⟩
        exact hAvoidIso avoid hClosed P_W P_W
          (fun s t hs ht h => hSV.2 s hs t ht h)
          (fun s t hs ht h => hSV.2 s hs t ht h)
          hDV Relation.ReflTransGen.refl ε₁ ε₂ hVal₁ hVal₂ hTri₁ hTri₂ K₁ K₂ hK₁ hK₂
    | @head A B hAB _ ih =>
        obtain ⟨hSB, hIB, hIsoAB⟩ := hSingleStep A B hSV hDV hAB
        have hDB : Disjoint (plPolyImage B) avoid := by rwa [hIB]
        obtain ⟨hSW, hIW, hIsoBW⟩ := ih hSB hDB
        refine ⟨hSW, hIW.trans hIB, fun ε₁ ε₂ hVal₁ hVal₂ hTri₁ hTri₂ K₁ K₂ hK₁ hK₂ => ?_⟩
        obtain ⟨ε_B, hValB, hTriB⟩ :=
          corner_round_avoidance_and_radius_tools.2.2.1 avoid hClosed B hSB hDB
        obtain ⟨K_B, hKB⟩ := hMkKnot B ε_B hSB hValB
        exact hAmbTrans
          (hIsoAB ε₁ ε_B hVal₁ hValB hTri₁ hTriB K₁ K_B hK₁ hKB)
          (hIsoBW ε_B ε₂ hValB hVal₂ hTriB hTri₂ K_B K₂ hKB hK₂)

  have hLift2Comp : ∀ (B₀ B₁ G₀ G₁ : List R3),
      B₁.length = B₀.length →
      G₁.length = G₀.length →
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        IsSimplePoly (lerpVerts B₀ B₁ s) ∧
        IsSimplePoly (lerpVerts G₀ G₁ s) ∧
        Disjoint (plPolyImage (lerpVerts B₀ B₁ s)) (plPolyImage (lerpVerts G₀ G₁ s)) ∧
        Disjoint (plPolyImage (lerpVerts B₀ B₁ s)) rbgTorus3 ∧
        Disjoint (plPolyImage (lerpVerts G₀ G₁ s)) rbgTorus3) →
      ∀ (K_B₀ K_G₀ : Knot) (ε_B₀ ε_G₀ : ℝ),
        ValidRoundingRadius B₀ ε_B₀ →
        ValidRoundingRadius G₀ ε_G₀ →
        K_B₀.curve = smoothCornerRound B₀ ε_B₀ →
        K_G₀.curve = smoothCornerRound G₀ ε_G₀ →
        Disjoint (polyRoundEnv B₀ ε_B₀) (polyRoundEnv G₀ ε_G₀) →
        Disjoint (polyRoundEnv B₀ ε_B₀) rbgTorus3 →
        Disjoint (polyRoundEnv G₀ ε_G₀) rbgTorus3 →
        ∃ (K_B₁ K_G₁ : Knot) (ε₁ : ℝ),
          0 < ε₁ ∧
          ε₁ ≤ 1 / 8 ∧
          ValidRoundingRadius B₁ ε₁ ∧
          ValidRoundingRadius G₁ ε₁ ∧
          K_B₁.curve = smoothCornerRound B₁ ε₁ ∧
          K_G₁.curve = smoothCornerRound G₁ ε₁ ∧
          Disjoint (polyRoundEnv B₁ ε₁) (polyRoundEnv G₁ ε₁) ∧
          Disjoint (polyRoundEnv B₁ ε₁) rbgTorus3 ∧
          Disjoint (polyRoundEnv G₁ ε₁) rbgTorus3 ∧
          RBGAnnulusChain K_B₀ 0 K_G₀ 0 K_B₁ 0 K_G₁ 0 := by
    intro B₀ B₁ G₀ G₁ hLenB hLenG hHom K_B₀ K_G₀ ε_B₀ ε_G₀
      hVal_B₀ hVal_G₀ hKB₀ hKG₀ hDisj_BG₀ hDisj_B₀_tor hDisj_G₀_tor
    obtain ⟨ε_Bt, hεBt_pos, hεBt_le8, hBt_spec⟩ :=
      hLerpUniform_avoid rbgTorus3 hClosed_rbgTorus3 B₀ B₁ hLenB
        (fun s hs => ⟨(hHom s hs).1, (hHom s hs).2.2.2.1⟩)
    obtain ⟨ε_Gt, hεGt_pos, hεGt_le8, hGt_spec⟩ :=
      hLerpUniform_avoid rbgTorus3 hClosed_rbgTorus3 G₀ G₁ hLenG
        (fun s hs => ⟨(hHom s hs).2.1, (hHom s hs).2.2.2.2⟩)
    obtain ⟨ε_bg, hεbg_pos, hεbg_le8, hbg_spec⟩ :=
      hLerpUniform_bg B₀ B₁ G₀ G₁ hLenB hLenG
        (fun s hs => ⟨(hHom s hs).1, (hHom s hs).2.1, (hHom s hs).2.2.1⟩)
    let ε₁ : ℝ := min (min ε_B₀ ε_G₀) (min (min ε_Bt ε_Gt) ε_bg)
    have hε₁_pos : 0 < ε₁ :=
      lt_min (lt_min hVal_B₀.2.1 hVal_G₀.2.1)
        (lt_min (lt_min hεBt_pos hεGt_pos) hεbg_pos)
    have hε₁_le_B₀ : ε₁ ≤ ε_B₀ := le_trans (min_le_left _ _) (min_le_left _ _)
    have hε₁_le_G₀ : ε₁ ≤ ε_G₀ := le_trans (min_le_left _ _) (min_le_right _ _)
    have hε₁_le_Bt : ε₁ ≤ ε_Bt :=
      le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
    have hε₁_le_Gt : ε₁ ≤ ε_Gt :=
      le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
    have hε₁_le_bg : ε₁ ≤ ε_bg := le_trans (min_le_right _ _) (min_le_right _ _)
    have hε₁_le8 : ε₁ ≤ 1 / 8 := le_trans hε₁_le_bg hεbg_le8
    have hEnv_mono_geom : ∀ (V : List R3) (ε_a ε_b : ℝ),
        3 ≤ V.length → 0 < ε_b → ε_b ≤ ε_a → ε_a ≤ 1 / 4 →
        polyRoundEnv V ε_b ⊆ polyRoundEnv V ε_a := by
      intro V ε_a ε_b hLenV hpos_b hle_ba hle_a4
      have hpos_a : 0 < ε_a := lt_of_lt_of_le hpos_b hle_ba
      unfold polyRoundEnv
      refine Set.union_subset_union_right _ (Set.iUnion_mono (fun k => ?_))
      unfold cornerTri
      apply convexHull_min _ (convex_convexHull ℝ _)
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      let r : ℝ := ε_b / ε_a
      have hr0 : 0 ≤ r := div_nonneg (le_of_lt hpos_b) (le_of_lt hpos_a)
      have hr1 : 0 ≤ 1 - r := sub_nonneg.mpr ((div_le_one hpos_a).mpr hle_ba)
      rcases hy with rfl | rfl | rfl
      · have hm_sm := hPlCurve_minus_eps V ε_b k hLenV hpos_b (le_trans hle_ba hle_a4)
        have hm_lg := hPlCurve_minus_eps V ε_a k hLenV hpos_a hle_a4
        have hcomb : plCurve V ((k.val : ℝ) - ε_b) =
            (1 - r) • V[k.val]'k.isLt + r • plCurve V ((k.val : ℝ) - ε_a) := by
          rw [hm_sm, hm_lg]
          have hc : r * ε_a = ε_b := div_mul_cancel₀ _ (ne_of_gt hpos_a)
          ext idx
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          linear_combination ((V[(k.val + V.length - 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) idx -
            (V[k.val]'k.isLt) idx) * hc.symm
        rw [hcomb]
        exact convex_convexHull ℝ _
          (subset_convexHull ℝ _ (by simp))
          (subset_convexHull ℝ _ (by simp))
          hr1 hr0 (by ring)
      · exact subset_convexHull ℝ _ (by simp)
      · have hp_sm := hPlCurve_unit V k.val k.isLt ε_b ⟨le_of_lt hpos_b, by linarith⟩
        have hp_lg := hPlCurve_unit V k.val k.isLt ε_a ⟨le_of_lt hpos_a, by linarith⟩
        have hcomb : plCurve V ((k.val : ℝ) + ε_b) =
            (1 - r) • V[k.val]'k.isLt + r • plCurve V ((k.val : ℝ) + ε_a) := by
          rw [hp_sm, hp_lg]
          have hc : r * ε_a = ε_b := div_mul_cancel₀ _ (ne_of_gt hpos_a)
          ext idx
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          linear_combination ((V[(k.val + 1) % V.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))) idx -
            (V[k.val]'k.isLt) idx) * hc.symm
        rw [hcomb]
        exact convex_convexHull ℝ _
          (subset_convexHull ℝ _ (by simp))
          (subset_convexHull ℝ _ (by simp))
          hr1 hr0 (by ring)
    have hAll_s : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ValidRoundingRadius (lerpVerts B₀ B₁ s) ε₁ ∧
        ValidRoundingRadius (lerpVerts G₀ G₁ s) ε₁ ∧
        Disjoint (polyRoundEnv (lerpVerts B₀ B₁ s) ε₁) (polyRoundEnv (lerpVerts G₀ G₁ s) ε₁) ∧
        Disjoint (polyRoundEnv (lerpVerts B₀ B₁ s) ε₁) rbgTorus3 ∧
        Disjoint (polyRoundEnv (lerpVerts G₀ G₁ s) ε₁) rbgTorus3 := by
      intro s hs
      obtain ⟨hValB_s, hSubB_Bt⟩ :=
        hEnv_mono (lerpVerts B₀ B₁ s) ε_Bt ε₁ (hBt_spec s hs).1 hε₁_pos hε₁_le_Bt
      obtain ⟨hValG_s, hSubG_Gt⟩ :=
        hEnv_mono (lerpVerts G₀ G₁ s) ε_Gt ε₁ (hGt_spec s hs).1 hε₁_pos hε₁_le_Gt
      have hSubB_bg := hEnv_mono_geom (lerpVerts B₀ B₁ s) ε_bg ε₁
        hValB_s.1 hε₁_pos hε₁_le_bg (by linarith)
      have hSubG_bg := hEnv_mono_geom (lerpVerts G₀ G₁ s) ε_bg ε₁
        hValG_s.1 hε₁_pos hε₁_le_bg (by linarith)
      exact ⟨hValB_s, hValG_s,
        Disjoint.mono hSubB_bg hSubG_bg (hbg_spec s hs),
        Disjoint.mono_left hSubB_Bt (hBt_spec s hs).2,
        Disjoint.mono_left hSubG_Gt (hGt_spec s hs).2⟩
    have hSimp_B₀ : IsSimplePoly B₀ := by
      have h := (hHom 0 ⟨le_rfl, zero_le_one⟩).1
      rwa [hLerp_zero B₀ B₁ hLenB] at h
    have hSimp_G₀ : IsSimplePoly G₀ := by
      have h := (hHom 0 ⟨le_rfl, zero_le_one⟩).2.1
      rwa [hLerp_zero G₀ G₁ hLenG] at h
    have hSimp_B₁ : IsSimplePoly B₁ := by
      have h := (hHom 1 ⟨zero_le_one, le_rfl⟩).1
      rwa [hLerp_one B₀ B₁ hLenB] at h
    have hSimp_G₁ : IsSimplePoly G₁ := by
      have h := (hHom 1 ⟨zero_le_one, le_rfl⟩).2.1
      rwa [hLerp_one G₀ G₁ hLenG] at h
    obtain ⟨hVal_B₀_1, hVal_G₀_1, _, _, _⟩ := hAll_s 0 ⟨le_rfl, zero_le_one⟩
    rw [hLerp_zero B₀ B₁ hLenB] at hVal_B₀_1
    rw [hLerp_zero G₀ G₁ hLenG] at hVal_G₀_1
    obtain ⟨hVal_B₁, hVal_G₁, hDisj_BG₁, hDisj_B₁_tor, hDisj_G₁_tor⟩ :=
      hAll_s 1 ⟨zero_le_one, le_rfl⟩
    rw [hLerp_one B₀ B₁ hLenB] at hVal_B₁ hDisj_BG₁ hDisj_B₁_tor
    rw [hLerp_one G₀ G₁ hLenG] at hVal_G₁ hDisj_BG₁ hDisj_G₁_tor
    obtain ⟨K_B₀', hKB₀'⟩ := hMkKnot B₀ ε₁ hSimp_B₀ hVal_B₀_1
    obtain ⟨K_G₀', hKG₀'⟩ := hMkKnot G₀ ε₁ hSimp_G₀ hVal_G₀_1
    obtain ⟨K_B₁, hKB₁⟩ := hMkKnot B₁ ε₁ hSimp_B₁ hVal_B₁
    obtain ⟨K_G₁, hKG₁⟩ := hMkKnot G₁ ε₁ hSimp_G₁ hVal_G₁
    let av_a : Set R3 := rbgTorus3 ∪ Set.range K_G₀.curve
    have hClosed_a : IsClosed av_a := hClosed_rbgTorus3.union (hClosed_knotRange K_G₀)
    have hRange_KG₀ : Set.range K_G₀.curve ⊆ polyRoundEnv G₀ ε_G₀ := by
      rw [hKG₀]
      exact corner_round_avoidance_and_radius_tools.1 G₀ ε_G₀ hVal_G₀.1 hVal_G₀.2.1 hVal_G₀.2.2.1
    have hDisj_B₀_av_a : Disjoint (polyRoundEnv B₀ ε_B₀) av_a :=
      Set.disjoint_union_right.mpr ⟨hDisj_B₀_tor, Disjoint.mono_right hRange_KG₀ hDisj_BG₀⟩
    have hSub_B₀_1 : polyRoundEnv B₀ ε₁ ⊆ polyRoundEnv B₀ ε_B₀ :=
      (hEnv_mono B₀ ε_B₀ ε₁ hVal_B₀ hε₁_pos hε₁_le_B₀).2
    let P_B₀ : PLKnot := ⟨B₀, hSimp_B₀.1⟩
    obtain ⟨Ψ_a, hFix_a, hImg_a⟩ :=
      hAvoidIso av_a hClosed_a P_B₀ P_B₀
        (fun s t hs ht h => hSimp_B₀.2 s hs t ht h)
        (fun s t hs ht h => hSimp_B₀.2 s hs t ht h)
        ((hEnvDisj_iff B₀ ε_B₀ av_a).mp hDisj_B₀_av_a).1
        Relation.ReflTransGen.refl ε_B₀ ε₁ hVal_B₀ hVal_B₀_1
        ((hEnvDisj_iff B₀ ε_B₀ av_a).mp hDisj_B₀_av_a).2
        ((hEnvDisj_iff B₀ ε₁ av_a).mp (Disjoint.mono_left hSub_B₀_1 hDisj_B₀_av_a)).2
        K_B₀ K_B₀' hKB₀ hKB₀'
    have hImg_a_G : Ψ_a.H 1 '' Set.range K_G₀.curve = Set.range K_G₀.curve := by
      have hEqOn : Set.EqOn (Ψ_a.H 1) id (Set.range K_G₀.curve) :=
        fun x hx => hFix_a 1 ⟨zero_le_one, le_rfl⟩ x (Or.inr hx)
      rw [Set.image_congr hEqOn, Set.image_id]
    have hStep_a : RBGAnnulusStep K_B₀ 0 K_G₀ 0 K_B₀' 0 K_G₀ 0 :=
      RBGAnnulusStep.isotopy K_B₀ 0 K_G₀ 0 K_B₀' K_G₀ Ψ_a
        (fun t ht x hx => hFix_a t ht x (Or.inl hx)) hImg_a hImg_a_G
    let av_b : Set R3 := rbgTorus3 ∪ Set.range K_B₀'.curve
    have hClosed_b : IsClosed av_b := hClosed_rbgTorus3.union (hClosed_knotRange K_B₀')
    have hRange_KB₀' : Set.range K_B₀'.curve ⊆ polyRoundEnv B₀ ε_B₀ := by
      rw [hKB₀']
      exact (corner_round_avoidance_and_radius_tools.1 B₀ ε₁
        hVal_B₀_1.1 hε₁_pos (by linarith)).trans hSub_B₀_1
    have hDisj_G₀_av_b : Disjoint (polyRoundEnv G₀ ε_G₀) av_b :=
      Set.disjoint_union_right.mpr ⟨hDisj_G₀_tor, Disjoint.mono_right hRange_KB₀' hDisj_BG₀.symm⟩
    have hSub_G₀_1 : polyRoundEnv G₀ ε₁ ⊆ polyRoundEnv G₀ ε_G₀ :=
      (hEnv_mono G₀ ε_G₀ ε₁ hVal_G₀ hε₁_pos hε₁_le_G₀).2
    let P_G₀ : PLKnot := ⟨G₀, hSimp_G₀.1⟩
    obtain ⟨Ψ_b, hFix_b, hImg_b⟩ :=
      hAvoidIso av_b hClosed_b P_G₀ P_G₀
        (fun s t hs ht h => hSimp_G₀.2 s hs t ht h)
        (fun s t hs ht h => hSimp_G₀.2 s hs t ht h)
        ((hEnvDisj_iff G₀ ε_G₀ av_b).mp hDisj_G₀_av_b).1
        Relation.ReflTransGen.refl ε_G₀ ε₁ hVal_G₀ hVal_G₀_1
        ((hEnvDisj_iff G₀ ε_G₀ av_b).mp hDisj_G₀_av_b).2
        ((hEnvDisj_iff G₀ ε₁ av_b).mp (Disjoint.mono_left hSub_G₀_1 hDisj_G₀_av_b)).2
        K_G₀ K_G₀' hKG₀ hKG₀'
    have hImg_b_B : Ψ_b.H 1 '' Set.range K_B₀'.curve = Set.range K_B₀'.curve := by
      have hEqOn : Set.EqOn (Ψ_b.H 1) id (Set.range K_B₀'.curve) :=
        fun x hx => hFix_b 1 ⟨zero_le_one, le_rfl⟩ x (Or.inr hx)
      rw [Set.image_congr hEqOn, Set.image_id]
    have hStep_b : RBGAnnulusStep K_B₀' 0 K_G₀ 0 K_B₀' 0 K_G₀' 0 :=
      RBGAnnulusStep.isotopy K_B₀' 0 K_G₀ 0 K_B₀' K_G₀' Ψ_b
        (fun t ht x hx => hFix_b t ht x (Or.inl hx)) hImg_b_B hImg_b
    let Γ_B : ℝ → ℝ → R3 := fun t θ => smoothCornerRound (lerpVerts B₀ B₁ (symmStep t)) ε₁ θ
    let Γ_G : ℝ → ℝ → R3 := fun t θ => smoothCornerRound (lerpVerts G₀ G₁ (symmStep t)) ε₁ θ
    have hFam_B : IsSmoothKnotFamily Γ_B :=
      hLerpFam B₀ B₁ ε₁ hLenB hε₁_pos (by linarith)
        (fun s hs => ⟨(hHom s hs).1, (hAll_s s hs).1⟩)
    have hFam_G : IsSmoothKnotFamily Γ_G :=
      hLerpFam G₀ G₁ ε₁ hLenG hε₁_pos (by linarith)
        (fun s hs => ⟨(hHom s hs).2.1, (hAll_s s hs).2.1⟩)
    have hFam_BG_disj : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        Disjoint (Set.range (Γ_B t)) (Set.range (Γ_G t)) ∧
        Disjoint (Set.range (Γ_B t)) rbgTorus3 ∧
        Disjoint (Set.range (Γ_G t)) rbgTorus3 := by
      intro t _
      have hs := hSymm_bounds t
      obtain ⟨hVB_s, hVG_s, hDBG_s, hDBT_s, hDGT_s⟩ := hAll_s (symmStep t) hs
      have hSubB := corner_round_avoidance_and_radius_tools.1
        (lerpVerts B₀ B₁ (symmStep t)) ε₁ hVB_s.1 hε₁_pos (by linarith)
      have hSubG := corner_round_avoidance_and_radius_tools.1
        (lerpVerts G₀ G₁ (symmStep t)) ε₁ hVG_s.1 hε₁_pos (by linarith)
      exact ⟨Disjoint.mono hSubB hSubG hDBG_s,
        Disjoint.mono_left hSubB hDBT_s,
        Disjoint.mono_left hSubG hDGT_s⟩
    obtain ⟨Ψ_c, hFix_c, hImg_cB, hImg_cG⟩ :=
      hSmoothFamIso_2 rbgTorus3 hClosed_rbgTorus3 Γ_B Γ_G hFam_B hFam_G hFam_BG_disj
    have hΓB_0 : Γ_B 0 = K_B₀'.curve := by
      dsimp [Γ_B]; rw [hSymm_zero, hLerp_zero B₀ B₁ hLenB, hKB₀']
    have hΓB_1 : Γ_B 1 = K_B₁.curve := by
      dsimp [Γ_B]; rw [hSymm_one, hLerp_one B₀ B₁ hLenB, hKB₁]
    have hΓG_0 : Γ_G 0 = K_G₀'.curve := by
      dsimp [Γ_G]; rw [hSymm_zero, hLerp_zero G₀ G₁ hLenG, hKG₀']
    have hΓG_1 : Γ_G 1 = K_G₁.curve := by
      dsimp [Γ_G]; rw [hSymm_one, hLerp_one G₀ G₁ hLenG, hKG₁]
    rw [hΓB_0, hΓB_1] at hImg_cB
    rw [hΓG_0, hΓG_1] at hImg_cG
    have hStep_c : RBGAnnulusStep K_B₀' 0 K_G₀' 0 K_B₁ 0 K_G₁ 0 :=
      RBGAnnulusStep.isotopy K_B₀' 0 K_G₀' 0 K_B₁ K_G₁ Ψ_c hFix_c hImg_cB hImg_cG
    refine ⟨K_B₁, K_G₁, ε₁, hε₁_pos, hε₁_le8, hVal_B₁, hVal_G₁, hKB₁, hKG₁,
      hDisj_BG₁, hDisj_B₁_tor, hDisj_G₁_tor, ?_⟩
    exact RBGAnnulusChain.step K_B₀ 0 K_G₀ 0 K_B₀' 0 K_G₀ 0 K_B₁ 0 K_G₁ 0 hStep_a
      (RBGAnnulusChain.step K_B₀' 0 K_G₀ 0 K_B₀' 0 K_G₀' 0 K_B₁ 0 K_G₁ 0 hStep_b
        (RBGAnnulusChain.step K_B₀' 0 K_G₀' 0 K_B₁ 0 K_G₁ 0 K_B₁ 0 K_G₁ 0 hStep_c
          (RBGAnnulusChain.refl K_B₁ 0 K_G₁ 0)))

  exact ⟨hMkKnot, hSubdivPolyChain, hLiftOpenSeg, hLift2Comp⟩


theorem g12_exterior_pillars_and_blue_slab_detour (hAvoidIso : AvoidPLChainIsoProp)
    (B_vt G₁₂ : Knot) (P_g12 : PLKnot)
    (hBvt : B_vt.curve = smoothCornerRound frame10BlueVtVerts (1 / 65536 : ℝ))
    (hMiter : BlueMiterTubeSpec B_vt)
    (hVerts_g12 : P_g12.vertices = g12CleanVerts)
    (hSimp_g12 : P_g12.IsSimple)
    (hValid_g12 : ValidRoundingRadius g12CleanVerts (1 / 65536 : ℝ))
    (hG12 : G₁₂.curve = smoothCornerRound g12CleanVerts (1 / 65536 : ℝ)) :
    ∃ (B_det G_5out : Knot) (P_5out : PLKnot) (ε_Bdet ε_5out : ℝ),
      P_5out.vertices = g12Ext5OutVerts ∧
      P_5out.IsSimple ∧
      PLDeltaEquiv P_g12 P_5out ∧
      IsSimplePoly bDetVerts ∧
      ValidRoundingRadius bDetVerts ε_Bdet ∧
      ValidRoundingRadius g12Ext5OutVerts ε_5out ∧
      B_det.curve = smoothCornerRound bDetVerts ε_Bdet ∧
      G_5out.curve = smoothCornerRound g12Ext5OutVerts ε_5out ∧
      Disjoint (plPolyImage bDetVerts) (plPolyImage g12Ext5OutVerts) ∧
      Disjoint (polyRoundEnv bDetVerts ε_Bdet) (polyRoundEnv g12Ext5OutVerts ε_5out) ∧
      Disjoint (polyRoundEnv bDetVerts ε_Bdet) rbgTorus3 ∧
      Disjoint (polyRoundEnv g12Ext5OutVerts ε_5out) rbgTorus3 ∧
      G5OutLiftInvariants (plPolyImage g12Ext5OutVerts) ∧
      RBGAnnulusChain B_vt 0 G₁₂ 0 B_det 0 G_5out 0 :=
by
  
  
  
  
  let scaleToR3 (s : ℝ) (p : ℤ × ℤ × ℤ) : R3 :=
    BraidClosure.mkR3 ((p.1 : ℝ) / s) ((p.2.1 : ℝ) / s) ((p.2.2 : ℝ) / s)
  let listHull (s : ℝ) (S : List (ℤ × ℤ × ℤ)) : Set R3 :=
    convexHull ℝ (scaleToR3 s '' {p | p ∈ S})
  let linForm (w : ℤ × ℤ × ℤ) (x : R3) : ℝ :=
    (w.1 : ℝ) * x 0 + (w.2.1 : ℝ) * x 1 + (w.2.2 : ℝ) * x 2
  have hQ1024_eq : q1024ToR3 = scaleToR3 1024 := rfl
  have hQ4096_eq : q4096ToR3 = scaleToR3 4096 := rfl
  have hCornerTri_congr : ∀ {V₁ V₂ : List R3} (hV : V₁ = V₂) {ε₁ ε₂ : ℝ} (hε : ε₁ = ε₂)
      (k : Fin V₁.length),
      cornerTri V₁ ε₁ k = cornerTri V₂ ε₂ ⟨k.val, hV ▸ k.isLt⟩ := by
    rintro V₁ _ rfl ε₁ _ rfl k; rfl
  have hEdgeSeg_congr : ∀ {V₁ V₂ : List R3} (hV : V₁ = V₂) (i : Fin V₁.length),
      segment ℝ (V₁[i.val]'i.isLt)
        (V₁[(i.val + 1) % V₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
      segment ℝ (V₂[i.val]'(hV ▸ i.isLt : i.val < V₂.length))
        (V₂[(i.val + 1) % V₂.length]'(Nat.mod_lt _
          (Nat.zero_lt_of_lt (hV ▸ i.isLt : i.val < V₂.length)))) := by
    rintro V₁ _ rfl i; rfl
  have hMkR3_0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun _ _ _ => rfl
  have hMkR3_1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun _ _ _ => rfl
  have hMkR3_2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun _ _ _ => rfl
  have hScale_mul : ∀ (s : ℝ) (c : ℤ), (c : ℝ) ≠ 0 → ∀ (q : ℤ × ℤ × ℤ),
      scaleToR3 s q = scaleToR3 (s * (c : ℝ)) (f10raScale c q) := by
    intro s c hc q
    apply PiLp.ext
    intro i
    fin_cases i <;>
      · dsimp [scaleToR3, f10raScale, BraidClosure.mkR3]
        push_cast
        rw [mul_comm (c : ℝ), mul_div_mul_right _ s hc]
  have hLiftHull : ∀ (s t : ℝ) (c : ℤ), (c : ℝ) ≠ 0 → s * (c : ℝ) = t →
      ∀ (S : List (ℤ × ℤ × ℤ)), listHull s S ⊆ listHull t (S.map (f10raScale c)) := by
    intro s t c hc hst S
    apply convexHull_mono
    rintro x ⟨p, hp, rfl⟩
    rw [hScale_mul s c hc p, hst]
    exact ⟨f10raScale c p, List.mem_map_of_mem hp, rfl⟩
  have hLinForm_linear : ∀ w : ℤ × ℤ × ℤ, IsLinearMap ℝ (linForm w) := by
    intro w
    refine ⟨?_, ?_⟩
    · intro x y
      dsimp [linForm]
      change (w.1 : ℝ) * (x 0 + y 0) + (w.2.1 : ℝ) * (x 1 + y 1) + (w.2.2 : ℝ) * (x 2 + y 2) = _
      ring
    · intro c x
      dsimp [linForm]
      change (w.1 : ℝ) * (c * x 0) + (w.2.1 : ℝ) * (c * x 1) + (w.2.2 : ℝ) * (c * x 2) = _
      ring
  have hLinForm_scale : ∀ (w p : ℤ × ℤ × ℤ) (s : ℝ),
      linForm w (scaleToR3 s p) = (f10raDot w p : ℝ) / s := by
    intro w p s
    dsimp [linForm, scaleToR3, f10raDot]
    rw [hMkR3_0, hMkR3_1, hMkR3_2]
    push_cast
    ring
  have hFoldrMax_init : ∀ (L : List ℤ) (init : ℤ), init ≤ L.foldr max init := by
    intro L
    induction L with
    | nil => intro init; exact le_rfl
    | cons a as ih => intro init; exact le_max_of_le_right (ih init)
  have hFoldrMax_mem : ∀ (L : List ℤ) (init x : ℤ), x ∈ L → x ≤ L.foldr max init := by
    intro L
    induction L with
    | nil => intro _ _ hx; nomatch hx
    | cons a as ih =>
      intro init x hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact le_max_left _ _
      · exact le_max_of_le_right (ih init x hmem)
  have hSepOneDir_sound : ∀ (s : ℝ), 0 < s →
      ∀ (w : ℤ × ℤ × ℤ) (S₁ S₂ : List (ℤ × ℤ × ℤ)),
      f10raSepOneDir w S₁ S₂ = true → Disjoint (listHull s S₁) (listHull s S₂) := by
    intro s hs w S₁ S₂ hsep
    rcases S₁ with _ | ⟨p₀, ps⟩
    · dsimp [listHull]
      have hemp : (scaleToR3 s '' {p : ℤ × ℤ × ℤ | p ∈ ([] : List (ℤ × ℤ × ℤ))}) = ∅ := by
        ext x; simp
      rw [hemp, convexHull_empty]
      exact disjoint_bot_left
    · dsimp [f10raSepOneDir] at hsep
      let m : ℤ := (ps.map (f10raDot w)).foldr max (f10raDot w p₀)
      have hS₂ : ∀ q ∈ S₂, m < f10raDot w q :=
        fun q hq => of_decide_eq_true (List.all_eq_true.mp hsep q hq)
      have hSub₁ : listHull s (p₀ :: ps) ⊆ {x : R3 | linForm w x ≤ (m : ℝ) / s} := by
        apply convexHull_min
        · rintro x ⟨p, hp, rfl⟩
          change linForm w (scaleToR3 s p) ≤ (m : ℝ) / s
          rw [hLinForm_scale]
          have hpm : f10raDot w p ≤ m := by
            rcases List.mem_cons.mp hp with rfl | hps
            · exact hFoldrMax_init _ _
            · exact hFoldrMax_mem _ _ _ (List.mem_map_of_mem hps)
          exact div_le_div_of_nonneg_right (by exact_mod_cast hpm) (le_of_lt hs)
        · exact convex_halfSpace_le (hLinForm_linear w) ((m : ℝ) / s)
      have hSub₂ : listHull s S₂ ⊆ {x : R3 | (m : ℝ) / s < linForm w x} := by
        apply convexHull_min
        · rintro x ⟨q, hq, rfl⟩
          change (m : ℝ) / s < linForm w (scaleToR3 s q)
          rw [hLinForm_scale]
          exact div_lt_div_of_pos_right (by exact_mod_cast hS₂ q hq) hs
        · exact convex_halfSpace_gt (hLinForm_linear w) ((m : ℝ) / s)
      refine Set.disjoint_left.mpr (fun x hx₁ hx₂ => ?_)
      have hle : linForm w x ≤ (m : ℝ) / s := hSub₁ hx₁
      have hgt : (m : ℝ) / s < linForm w x := hSub₂ hx₂
      linarith
  have hSepSound : ∀ (s : ℝ), 0 < s →
      ∀ (bank : List (ℤ × ℤ × ℤ)) (S₁ S₂ : List (ℤ × ℤ × ℤ)),
      f10raSepByBank bank S₁ S₂ = true → Disjoint (listHull s S₁) (listHull s S₂) := by
    intro s hs bank S₁ S₂ hsep
    rcases List.any_eq_true.mp hsep with ⟨w, _, hw⟩
    rcases Bool.or_eq_true_iff.mp hw with h1 | h2
    · exact hSepOneDir_sound s hs w S₁ S₂ h1
    · exact (hSepOneDir_sound s hs w S₂ S₁ h2).symm

  have hMapVert_getD : ∀ (s : ℝ) (Q : List (ℤ × ℤ × ℤ)) (j : ℕ)
      (hj : j < (Q.map (scaleToR3 s)).length),
      (Q.map (scaleToR3 s))[j]'hj = scaleToR3 s (Q.getD j (0, 0, 0)) := by
    intro s Q j hj
    have hjQ : j < Q.length := by simpa using hj
    rw [List.getElem_map, List.getD_eq_getElem Q (0, 0, 0) hjQ]
  have hBlend : ∀ (s : ℝ), 0 < s → ∀ (D : ℕ), 4 ≤ D →
      ∀ (q₁ q₂ : ℤ × ℤ × ℤ) (r : ℤ),
      (1 - (r : ℝ) / (D : ℝ)) • scaleToR3 s q₁ + ((r : ℝ) / (D : ℝ)) • scaleToR3 s q₂ =
        scaleToR3 (s * (D : ℝ)) (f10raAdd (f10raScale ((D : ℤ) - r) q₁) (f10raScale r q₂)) := by
    intro s hs D hD q₁ q₂ r
    have hs_ne : s ≠ 0 := ne_of_gt hs
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    have hD_ne : (D : ℝ) ≠ 0 := ne_of_gt hD_pos
    apply PiLp.ext
    intro i
    fin_cases i <;>
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        dsimp [scaleToR3, f10raAdd, f10raScale, BraidClosure.mkR3]
        push_cast
        field_simp [hs_ne, hD_ne]
  have hPlCurve_frac : ∀ (s : ℝ), 0 < s → ∀ (D : ℕ), 4 ≤ D →
      ∀ (Q : List (ℤ × ℤ × ℤ)), 3 ≤ Q.length →
      ∀ (m : ℕ), m < Q.length → ∀ (r : ℤ), 0 ≤ r → r < (D : ℤ) →
      plCurve (Q.map (scaleToR3 s)) ((m : ℝ) + (r : ℝ) / (D : ℝ)) =
        scaleToR3 (s * (D : ℝ)) (f10raAdd (f10raScale ((D : ℤ) - r) (Q.getD m (0, 0, 0)))
          (f10raScale r (Q.getD ((m + 1) % Q.length) (0, 0, 0)))) := by
    intro s hs D hD Q hLen m hm r hr0 hr1
    let n : ℕ := Q.length
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    have hVLen : (Q.map (scaleToR3 s)).length = n := List.length_map _
    have hVNe : (Q.map (scaleToR3 s)).length ≠ 0 := by omega
    have hr_lo : (0 : ℝ) ≤ (r : ℝ) / (D : ℝ) :=
      div_nonneg (by exact_mod_cast hr0) (le_of_lt hD_pos)
    have hr_hi : (r : ℝ) / (D : ℝ) < 1 :=
      (div_lt_one hD_pos).mpr (by exact_mod_cast hr1)
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hm1_le : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ n)
    have hfl_div :
        Int.floor (((m : ℝ) + (r : ℝ) / (D : ℝ)) / ((Q.map (scaleToR3 s)).length : ℝ)) = 0 := by
      rw [hVLen, Int.floor_eq_iff]
      push_cast
      constructor
      · exact div_nonneg (by linarith) (le_of_lt hn_pos)
      · rw [zero_add, div_lt_one hn_pos]; linarith
    have hfl_s : Int.floor ((m : ℝ) + (r : ℝ) / (D : ℝ)) = (m : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    unfold plCurve
    simp only [hVNe, ↓reduceDIte, hfl_div, Int.cast_zero, mul_zero, sub_zero,
      hfl_s, Int.toNat_natCast, add_sub_cancel_left]
    rw [hMapVert_getD, hMapVert_getD, hVLen, Nat.mod_eq_of_lt hm]
    exact hBlend s hs D hD _ _ r
  have hPlCurve_sub : ∀ (s : ℝ), 0 < s → ∀ (D : ℕ), 4 ≤ D →
      ∀ (Q : List (ℤ × ℤ × ℤ)), 3 ≤ Q.length →
      ∀ (m : ℕ), m < Q.length →
      plCurve (Q.map (scaleToR3 s)) ((m : ℝ) - 1 / (D : ℝ)) =
        scaleToR3 (s * (D : ℝ)) (f10raAdd (f10raScale ((D : ℤ) - 1) (Q.getD m (0, 0, 0)))
          (Q.getD ((m + Q.length - 1) % Q.length) (0, 0, 0))) := by
    intro s hs D hD Q hLen m hm
    let n : ℕ := Q.length
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    have hD_ne : (D : ℝ) ≠ 0 := ne_of_gt hD_pos
    have hEps_pos : (0 : ℝ) < 1 / (D : ℝ) := one_div_pos.mpr hD_pos
    have hEps_le : 1 / (D : ℝ) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hD)
    by_cases hm0 : m = 0
    · subst hm0
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hLen
      have hVLen : (Q.map (scaleToR3 s)).length = n := List.length_map _
      have hVNe : (Q.map (scaleToR3 s)).length ≠ 0 := by omega
      have hfl_div :
          Int.floor (((0 : ℝ) - 1 / (D : ℝ)) / ((Q.map (scaleToR3 s)).length : ℝ)) = -1 := by
        rw [hVLen, Int.floor_eq_iff]
        push_cast
        constructor
        · rw [le_div_iff₀ hn_pos]; linarith
        · rw [div_lt_iff₀ hn_pos]; linarith
      let s0 : ℝ := ((0 : ℝ) - 1 / (D : ℝ)) - ((Q.map (scaleToR3 s)).length : ℝ) * ((-1 : ℤ) : ℝ)
      have hs0_eq : s0 = ((n - 1 : ℕ) : ℝ) + (((D : ℤ) - 1 : ℤ) : ℝ) / (D : ℝ) := by
        dsimp [s0]
        rw [hVLen, Nat.cast_sub (by omega : 1 ≤ n)]
        push_cast
        field_simp [hD_ne]
        ring
      have hDm1_lo : (0 : ℝ) ≤ (((D : ℤ) - 1 : ℤ) : ℝ) / (D : ℝ) :=
        div_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ (D : ℤ) - 1 by omega)) (le_of_lt hD_pos)
      have hDm1_hi : (((D : ℤ) - 1 : ℤ) : ℝ) / (D : ℝ) < 1 :=
        (div_lt_one hD_pos).mpr (by exact_mod_cast (show (D : ℤ) - 1 < (D : ℤ) by omega))
      have hfl_s : Int.floor s0 = ((n - 1 : ℕ) : ℤ) := by
        rw [hs0_eq, Int.floor_eq_iff]
        push_cast at hDm1_lo hDm1_hi ⊢
        constructor <;> linarith
      have htoNat : (Int.floor s0).toNat = n - 1 := by
        rw [hfl_s, Int.toNat_natCast]
      have halpha : s0 - (((n - 1 : ℕ) : ℝ)) = (((D : ℤ) - 1 : ℤ) : ℝ) / (D : ℝ) := by
        rw [hs0_eq]; ring
      simp only [Nat.cast_zero]
      unfold plCurve
      simp only [hVNe, ↓reduceDIte, hfl_div]
      change (1 - (s0 - (((Int.floor s0).toNat : ℕ) : ℝ))) •
          (Q.map (scaleToR3 s))[(Int.floor s0).toNat % (Q.map (scaleToR3 s)).length]'_ +
        (s0 - (((Int.floor s0).toNat : ℕ) : ℝ)) •
          (Q.map (scaleToR3 s))[((Int.floor s0).toNat + 1) % (Q.map (scaleToR3 s)).length]'_ = _
      rw [hMapVert_getD, hMapVert_getD]
      simp only [htoNat, halpha, hVLen]
      have hmod_prev : (n - 1) % n = (0 + n - 1) % n := by simp
      have hmod_curr : (n - 1 + 1) % n = 0 := by
        rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.mod_self]
      rw [hmod_prev, hmod_curr, hBlend s hs D hD _ _ ((D : ℤ) - 1)]
      congr 1
      dsimp [f10raAdd, f10raScale, n]
      refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
    · have hm1 : 1 ≤ m := by omega
      have harg : (m : ℝ) - 1 / (D : ℝ) =
          ((m - 1 : ℕ) : ℝ) + (((D : ℤ) - 1 : ℤ) : ℝ) / (D : ℝ) := by
        rw [Nat.cast_sub hm1]
        push_cast
        field_simp [hD_ne]
        ring
      rw [harg, hPlCurve_frac s hs D hD Q hLen (m - 1) (by omega)
        ((D : ℤ) - 1) (by omega) (by omega)]
      have hmod_curr : (m - 1 + 1) % n = m := by
        rw [Nat.sub_add_cancel hm1]
        exact Nat.mod_eq_of_lt hm
      have hmod_prev : m - 1 = (m + n - 1) % n := by
        have heq : m + n - 1 = n + (m - 1) := by omega
        rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : m - 1 < n)]
      change scaleToR3 (s * (D : ℝ))
        (f10raAdd (f10raScale ((D : ℤ) - ((D : ℤ) - 1)) (Q.getD (m - 1) (0, 0, 0)))
          (f10raScale ((D : ℤ) - 1) (Q.getD ((m - 1 + 1) % n) (0, 0, 0)))) = _
      rw [hmod_curr, ← hmod_prev]
      congr 1
      dsimp [f10raAdd, f10raScale, n]
      refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

  have hEdge_sub_hull : ∀ (s : ℝ) (Q : List (ℤ × ℤ × ℤ)), 3 ≤ Q.length →
      ∀ i : Fin (Q.map (scaleToR3 s)).length,
      segment ℝ ((Q.map (scaleToR3 s))[i.val]'i.isLt)
        ((Q.map (scaleToR3 s))[(i.val + 1) % (Q.map (scaleToR3 s)).length]'(
          Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ⊆
      listHull s (f10raEdgePts Q i.val) := by
    intro s Q _ i
    have hmod_eq : (i.val + 1) % (Q.map (scaleToR3 s)).length = (i.val + 1) % Q.length :=
      congrArg ((i.val + 1) % ·) (List.length_map _)
    apply segment_subset_convexHull
    · rw [hMapVert_getD]; exact ⟨_, by simp [f10raEdgePts], rfl⟩
    · rw [hMapVert_getD, hmod_eq]; exact ⟨_, by simp [f10raEdgePts], rfl⟩

  have hCorner_sub_hull : ∀ (s : ℝ), 0 < s → ∀ (D : ℕ), 4 ≤ D →
      ∀ (Q : List (ℤ × ℤ × ℤ)), 3 ≤ Q.length →
      ∀ k : Fin (Q.map (scaleToR3 s)).length,
      cornerTri (Q.map (scaleToR3 s)) (1 / (D : ℝ)) k ⊆
        listHull (s * (D : ℝ)) (f10raCornerPts (D : ℤ) Q k.val) := by
    intro s hs D hD Q hLen k
    have hkQ : k.val < Q.length := by simpa using k.isLt
    have hD_ne : ((D : ℤ) : ℝ) ≠ 0 := by
      exact_mod_cast (show (D : ℤ) ≠ 0 by omega)
    apply convexHull_mono
    rintro x (rfl | rfl | rfl)
    · rw [hPlCurve_sub s hs D hD Q hLen k.val hkQ]
      exact ⟨_, by simp [f10raCornerPts], rfl⟩
    · rw [hMapVert_getD s Q k.val k.isLt, hScale_mul s (D : ℤ) hD_ne]
      simpa [f10raCornerPts] using
        (show scaleToR3 (s * ((D : ℤ) : ℝ)) (f10raScale (D : ℤ) (Q.getD k.val (0, 0, 0))) ∈
            scaleToR3 (s * (D : ℝ)) '' {p | p ∈ f10raCornerPts (D : ℤ) Q k.val} from
          ⟨_, by simp [f10raCornerPts], by push_cast; rfl⟩)
    · have h1 : (k.val : ℝ) + (1 / (D : ℝ)) = (k.val : ℝ) + ((1 : ℤ) : ℝ) / (D : ℝ) := by
        push_cast; rfl
      rw [h1, hPlCurve_frac s hs D hD Q hLen k.val hkQ 1 (by omega) (by omega)]
      refine ⟨_, ?_, rfl⟩
      simp [f10raCornerPts, f10raScale]

  
  
  
  
  have hAvoidTorus28_sound : ∀ S : List (ℤ × ℤ × ℤ),
      g12ep_avoidTorus28 S = true → Disjoint (listHull 268435456 S) rbgTorus3 := by
    intro S hAv
    dsimp [g12ep_avoidTorus28] at hAv
    rcases Bool.or_eq_true_iff.mp hAv with h1_8 | h9
    · rcases Bool.or_eq_true_iff.mp h1_8 with h1_7 | h8
      · rcases Bool.or_eq_true_iff.mp h1_7 with h1_6 | h7
        · rcases Bool.or_eq_true_iff.mp h1_6 with h1_5 | h6
          · rcases Bool.or_eq_true_iff.mp h1_5 with h1_4 | h5
            · rcases Bool.or_eq_true_iff.mp h1_4 with h1_3 | h4
              · rcases Bool.or_eq_true_iff.mp h1_3 with h1_2 | h3
                · rcases Bool.or_eq_true_iff.mp h1_2 with h1 | h2
                  · have hSub : listHull 268435456 S ⊆ {x : R3 | (1 / 16 : ℝ) < linForm (0, 0, 1) x} := by
                      apply convexHull_min
                      · rintro x ⟨p, hp, rfl⟩
                        have hpz : (16777216 : ℝ) < (p.2.2 : ℝ) := by
                          exact_mod_cast of_decide_eq_true (List.all_eq_true.mp h1 p hp)
                        change (1 / 16 : ℝ) < linForm (0, 0, 1) (scaleToR3 268435456 p)
                        rw [hLinForm_scale]; dsimp [f10raDot]; push_cast; linarith
                      · exact convex_halfSpace_gt (hLinForm_linear (0, 0, 1)) (1 / 16)
                    refine Set.disjoint_left.mpr (fun x hxS hxT => ?_)
                    have hz_gt : (1 / 16 : ℝ) < x 2 := by
                      have := hSub hxS; dsimp [linForm] at this; linarith
                    linarith [(abs_le.mp hxT.2.2).2]
                  · have hSub : listHull 268435456 S ⊆ {x : R3 | linForm (0, 0, 1) x < -(1 / 16 : ℝ)} := by
                      apply convexHull_min
                      · rintro x ⟨p, hp, rfl⟩
                        have hpz : (p.2.2 : ℝ) < -16777216 := by
                          exact_mod_cast of_decide_eq_true (List.all_eq_true.mp h2 p hp)
                        change linForm (0, 0, 1) (scaleToR3 268435456 p) < -(1 / 16 : ℝ)
                        rw [hLinForm_scale]; dsimp [f10raDot]; push_cast; linarith
                      · exact convex_halfSpace_lt (hLinForm_linear (0, 0, 1)) (-(1 / 16))
                    refine Set.disjoint_left.mpr (fun x hxS hxT => ?_)
                    have hz_lt : x 2 < -(1 / 16 : ℝ) := by
                      have := hSub hxS; dsimp [linForm] at this; linarith
                    linarith [(abs_le.mp hxT.2.2).1]
                · have hSub : listHull 268435456 S ⊆ {x : R3 | linForm (1, 0, 0) x < -(9 / 8 : ℝ)} := by
                    apply convexHull_min
                    · rintro x ⟨p, hp, rfl⟩
                      have hpx : (p.1 : ℝ) < -301989888 := by
                        exact_mod_cast of_decide_eq_true (List.all_eq_true.mp h3 p hp)
                      change linForm (1, 0, 0) (scaleToR3 268435456 p) < -(9 / 8 : ℝ)
                      rw [hLinForm_scale]; dsimp [f10raDot]; push_cast; linarith
                    · exact convex_halfSpace_lt (hLinForm_linear (1, 0, 0)) (-(9 / 8))
                  refine Set.disjoint_left.mpr (fun x hxS hxT => ?_)
                  have hx0_lt : x 0 < -(9 / 8 : ℝ) := by
                    have := hSub hxS; dsimp [linForm] at this; linarith
                  have hr_le : (x 0) ^ 2 + (x 1) ^ 2 ≤ (9 / 8 : ℝ) ^ 2 := hxT.2.1
                  nlinarith [sq_nonneg (x 1)]
              · have hSub : listHull 268435456 S ⊆ {x : R3 | (9 / 8 : ℝ) < linForm (1, 0, 0) x} := by
                  apply convexHull_min
                  · rintro x ⟨p, hp, rfl⟩
                    have hpx : (301989888 : ℝ) < (p.1 : ℝ) := by
                      exact_mod_cast of_decide_eq_true (List.all_eq_true.mp h4 p hp)
                    change (9 / 8 : ℝ) < linForm (1, 0, 0) (scaleToR3 268435456 p)
                    rw [hLinForm_scale]; dsimp [f10raDot]; push_cast; linarith
                  · exact convex_halfSpace_gt (hLinForm_linear (1, 0, 0)) (9 / 8)
                refine Set.disjoint_left.mpr (fun x hxS hxT => ?_)
                have hx0_gt : (9 / 8 : ℝ) < x 0 := by
                  have := hSub hxS; dsimp [linForm] at this; linarith
                have hr_le : (x 0) ^ 2 + (x 1) ^ 2 ≤ (9 / 8 : ℝ) ^ 2 := hxT.2.1
                nlinarith [sq_nonneg (x 1)]
            · have hSub : listHull 268435456 S ⊆ {x : R3 | linForm (0, 1, 0) x < -(9 / 8 : ℝ)} := by
                apply convexHull_min
                · rintro x ⟨p, hp, rfl⟩
                  have hpy : (p.2.1 : ℝ) < -301989888 := by
                    exact_mod_cast of_decide_eq_true (List.all_eq_true.mp h5 p hp)
                  change linForm (0, 1, 0) (scaleToR3 268435456 p) < -(9 / 8 : ℝ)
                  rw [hLinForm_scale]; dsimp [f10raDot]; push_cast; linarith
                · exact convex_halfSpace_lt (hLinForm_linear (0, 1, 0)) (-(9 / 8))
              refine Set.disjoint_left.mpr (fun x hxS hxT => ?_)
              have hx1_lt : x 1 < -(9 / 8 : ℝ) := by
                have := hSub hxS; dsimp [linForm] at this; linarith
              have hr_le : (x 0) ^ 2 + (x 1) ^ 2 ≤ (9 / 8 : ℝ) ^ 2 := hxT.2.1
              nlinarith [sq_nonneg (x 0)]
          · have hSub : listHull 268435456 S ⊆ {x : R3 | (9 / 8 : ℝ) < linForm (0, 1, 0) x} := by
              apply convexHull_min
              · rintro x ⟨p, hp, rfl⟩
                have hpy : (301989888 : ℝ) < (p.2.1 : ℝ) := by
                  exact_mod_cast of_decide_eq_true (List.all_eq_true.mp h6 p hp)
                change (9 / 8 : ℝ) < linForm (0, 1, 0) (scaleToR3 268435456 p)
                rw [hLinForm_scale]; dsimp [f10raDot]; push_cast; linarith
              · exact convex_halfSpace_gt (hLinForm_linear (0, 1, 0)) (9 / 8)
            refine Set.disjoint_left.mpr (fun x hxS hxT => ?_)
            have hx1_gt : (9 / 8 : ℝ) < x 1 := by
              have := hSub hxS; dsimp [linForm] at this; linarith
            have hr_le : (x 0) ^ 2 + (x 1) ^ 2 ≤ (9 / 8 : ℝ) ^ 2 := hxT.2.1
            nlinarith [sq_nonneg (x 0)]
        · have hSub : listHull 268435456 S ⊆ {x : R3 | (13 / 8 : ℝ) < linForm (1, -1, 0) x} := by
            apply convexHull_min
            · rintro x ⟨p, hp, rfl⟩
              have hpd : (436207616 : ℤ) < p.1 - p.2.1 :=
                of_decide_eq_true (List.all_eq_true.mp h7 p hp)
              have hpdR : (436207616 : ℝ) < (p.1 : ℝ) - (p.2.1 : ℝ) := by exact_mod_cast hpd
              change (13 / 8 : ℝ) < linForm (1, -1, 0) (scaleToR3 268435456 p)
              rw [hLinForm_scale]; dsimp [f10raDot]; push_cast; linarith
            · exact convex_halfSpace_gt (hLinForm_linear (1, -1, 0)) (13 / 8)
          refine Set.disjoint_left.mpr (fun x hxS hxT => ?_)
          have hdiff_gt : (13 / 8 : ℝ) < x 0 - x 1 := by
            have := hSub hxS; dsimp [linForm] at this; linarith
          have hr_le : (x 0) ^ 2 + (x 1) ^ 2 ≤ (9 / 8 : ℝ) ^ 2 := hxT.2.1
          nlinarith [sq_nonneg (x 0 + x 1)]
      · have hSub : listHull 268435456 S ⊆ {x : R3 | (13 / 8 : ℝ) < linForm (-1, 1, 0) x} := by
          apply convexHull_min
          · rintro x ⟨p, hp, rfl⟩
            have hpd : (436207616 : ℤ) < p.2.1 - p.1 :=
              of_decide_eq_true (List.all_eq_true.mp h8 p hp)
            have hpdR : (436207616 : ℝ) < (p.2.1 : ℝ) - (p.1 : ℝ) := by exact_mod_cast hpd
            change (13 / 8 : ℝ) < linForm (-1, 1, 0) (scaleToR3 268435456 p)
            rw [hLinForm_scale]; dsimp [f10raDot]; push_cast; linarith
          · exact convex_halfSpace_gt (hLinForm_linear (-1, 1, 0)) (13 / 8)
        refine Set.disjoint_left.mpr (fun x hxS hxT => ?_)
        have hdiff_gt : (13 / 8 : ℝ) < x 1 - x 0 := by
          have := hSub hxS; dsimp [linForm] at this; linarith
        have hr_le : (x 0) ^ 2 + (x 1) ^ 2 ≤ (9 / 8 : ℝ) ^ 2 := hxT.2.1
        nlinarith [sq_nonneg (x 0 + x 1)]
    · have hSub : listHull 268435456 S ⊆
          ({x : R3 | -(620 / 1024 : ℝ) ≤ linForm (1, 0, 0) x} ∩
           {x : R3 | linForm (1, 0, 0) x ≤ (620 / 1024 : ℝ)}) ∩
          ({x : R3 | -(300 / 1024 : ℝ) ≤ linForm (0, 1, 0) x} ∩
           {x : R3 | linForm (0, 1, 0) x ≤ (300 / 1024 : ℝ)}) := by
        apply convexHull_min
        · rintro x ⟨p, hp, rfl⟩
          obtain ⟨hx1, hx2, hy1, hy2⟩ := of_decide_eq_true (List.all_eq_true.mp h9 p hp)
          have hpx1 : (-162529280 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hx1
          have hpx2 : (p.1 : ℝ) ≤ 162529280 := by exact_mod_cast hx2
          have hpy1 : (-78643200 : ℝ) ≤ (p.2.1 : ℝ) := by exact_mod_cast hy1
          have hpy2 : (p.2.1 : ℝ) ≤ 78643200 := by exact_mod_cast hy2
          refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
          · change -(620 / 1024 : ℝ) ≤ linForm (1, 0, 0) (scaleToR3 268435456 p)
            rw [hLinForm_scale]; dsimp [f10raDot]; push_cast; linarith
          · change linForm (1, 0, 0) (scaleToR3 268435456 p) ≤ (620 / 1024 : ℝ)
            rw [hLinForm_scale]; dsimp [f10raDot]; push_cast; linarith
          · change -(300 / 1024 : ℝ) ≤ linForm (0, 1, 0) (scaleToR3 268435456 p)
            rw [hLinForm_scale]; dsimp [f10raDot]; push_cast; linarith
          · change linForm (0, 1, 0) (scaleToR3 268435456 p) ≤ (300 / 1024 : ℝ)
            rw [hLinForm_scale]; dsimp [f10raDot]; push_cast; linarith
        · exact ((convex_halfSpace_ge (hLinForm_linear (1, 0, 0)) _).inter
            (convex_halfSpace_le (hLinForm_linear (1, 0, 0)) _)).inter
            ((convex_halfSpace_ge (hLinForm_linear (0, 1, 0)) _).inter
            (convex_halfSpace_le (hLinForm_linear (0, 1, 0)) _))
      refine Set.disjoint_left.mpr (fun x hxS hxT => ?_)
      rcases hSub hxS with ⟨⟨hx0a, hx0b⟩, ⟨hx1a, hx1b⟩⟩
      dsimp [linForm] at hx0a hx0b hx1a hx1b
      have hr_ge : (7 / 8 : ℝ) ^ 2 ≤ (x 0) ^ 2 + (x 1) ^ 2 := hxT.1
      nlinarith

  have hSimple_sound : ∀ (s : ℝ), 0 < s → ∀ Q : List (ℤ × ℤ × ℤ),
      g12ep_checkSimple Q = true → IsSimplePoly (Q.map (scaleToR3 s)) := by
    intro s hs Q hChk
    have hs_ne : s ≠ 0 := ne_of_gt hs
    have hScale_inj : ∀ q₁ q₂ : ℤ × ℤ × ℤ, scaleToR3 s q₁ = scaleToR3 s q₂ → q₁ = q₂ := by
      intro q₁ q₂ hEq
      have h0 : (scaleToR3 s q₁) 0 = (scaleToR3 s q₂) 0 := congrArg (fun v : R3 => v 0) hEq
      have h1 : (scaleToR3 s q₁) 1 = (scaleToR3 s q₂) 1 := congrArg (fun v : R3 => v 1) hEq
      have h2 : (scaleToR3 s q₁) 2 = (scaleToR3 s q₂) 2 := congrArg (fun v : R3 => v 2) hEq
      dsimp [scaleToR3, BraidClosure.mkR3] at h0 h1 h2
      have i0 : q₁.1 = q₂.1 := by exact_mod_cast (div_left_inj' hs_ne).mp h0
      have i1 : q₁.2.1 = q₂.2.1 := by exact_mod_cast (div_left_inj' hs_ne).mp h1
      have i2 : q₁.2.2 = q₂.2.2 := by exact_mod_cast (div_left_inj' hs_ne).mp h2
      exact Prod.ext i0 (Prod.ext i1 i2)
    have hAdjTurn_sound : ∀ (q₀ q₁ q₂ : ℤ × ℤ × ℤ),
        q₀ ≠ q₁ →
        (f10raCross (f10raSub q₁ q₀) (f10raSub q₂ q₁) ≠ (0, 0, 0) ∨
          0 < f10raDot (f10raSub q₁ q₀) (f10raSub q₂ q₁)) →
        segment ℝ (scaleToR3 s q₀) (scaleToR3 s q₁) ∩
          segment ℝ (scaleToR3 s q₁) (scaleToR3 s q₂) ⊆ {scaleToR3 s q₁} := by
      intro q₀ q₁ q₂ hne hturn x ⟨hx₁, hx₂⟩
      rw [segment_eq_image] at hx₁ hx₂
      rcases hx₁ with ⟨α, ⟨hα0, hα1⟩, rfl⟩
      rcases hx₂ with ⟨β, ⟨hβ0, hβ1⟩, hEq⟩
      let u : ℤ × ℤ × ℤ := f10raSub q₁ q₀
      let v : ℤ × ℤ × ℤ := f10raSub q₂ q₁
      have hc0 : (1 - α) * (u.1 : ℝ) + β * (v.1 : ℝ) = 0 := by
        have h0 := congrArg (fun w : R3 => w 0) hEq
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0
        dsimp [scaleToR3, BraidClosure.mkR3] at h0
        have hId : (1 - α) * (u.1 : ℝ) + β * (v.1 : ℝ) =
            (((1 - β) * ((q₁.1 : ℝ) / s) + β * ((q₂.1 : ℝ) / s)) -
             ((1 - α) * ((q₀.1 : ℝ) / s) + α * ((q₁.1 : ℝ) / s))) * s := by
          dsimp [u, v, f10raSub]; push_cast; field_simp [hs_ne]; ring
        rw [h0, sub_self, zero_mul] at hId
        exact hId
      have hc1 : (1 - α) * (u.2.1 : ℝ) + β * (v.2.1 : ℝ) = 0 := by
        have h1 := congrArg (fun w : R3 => w 1) hEq
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1
        dsimp [scaleToR3, BraidClosure.mkR3] at h1
        have hId : (1 - α) * (u.2.1 : ℝ) + β * (v.2.1 : ℝ) =
            (((1 - β) * ((q₁.2.1 : ℝ) / s) + β * ((q₂.2.1 : ℝ) / s)) -
             ((1 - α) * ((q₀.2.1 : ℝ) / s) + α * ((q₁.2.1 : ℝ) / s))) * s := by
          dsimp [u, v, f10raSub]; push_cast; field_simp [hs_ne]; ring
        rw [h1, sub_self, zero_mul] at hId
        exact hId
      have hc2 : (1 - α) * (u.2.2 : ℝ) + β * (v.2.2 : ℝ) = 0 := by
        have h2 := congrArg (fun w : R3 => w 2) hEq
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h2
        dsimp [scaleToR3, BraidClosure.mkR3] at h2
        have hId : (1 - α) * (u.2.2 : ℝ) + β * (v.2.2 : ℝ) =
            (((1 - β) * ((q₁.2.2 : ℝ) / s) + β * ((q₂.2.2 : ℝ) / s)) -
             ((1 - α) * ((q₀.2.2 : ℝ) / s) + α * ((q₁.2.2 : ℝ) / s))) * s := by
          dsimp [u, v, f10raSub]; push_cast; field_simp [hs_ne]; ring
        rw [h2, sub_self, zero_mul] at hId
        exact hId
      have hα_eq1 : α = 1 := by
        rcases hturn with hCr | hDt
        · let cr : ℤ × ℤ × ℤ := f10raCross u v
          have hCrSq_pos : (0 : ℝ) < (cr.1 : ℝ) ^ 2 + (cr.2.1 : ℝ) ^ 2 + (cr.2.2 : ℝ) ^ 2 := by
            have hCrZ_pos : (0 : ℤ) < cr.1 ^ 2 + cr.2.1 ^ 2 + cr.2.2 ^ 2 := by
              by_contra hle
              have h0z : cr.1 = 0 := by nlinarith [sq_nonneg cr.1, sq_nonneg cr.2.1, sq_nonneg cr.2.2]
              have h1z : cr.2.1 = 0 := by nlinarith [sq_nonneg cr.1, sq_nonneg cr.2.1, sq_nonneg cr.2.2]
              have h2z : cr.2.2 = 0 := by nlinarith [sq_nonneg cr.1, sq_nonneg cr.2.1, sq_nonneg cr.2.2]
              exact hCr (Prod.ext h0z (Prod.ext h1z h2z))
            exact_mod_cast hCrZ_pos
          have hId : (1 - α) * ((cr.1 : ℝ) ^ 2 + (cr.2.1 : ℝ) ^ 2 + (cr.2.2 : ℝ) ^ 2) =
              ((1 - α) * (u.2.1 : ℝ) + β * (v.2.1 : ℝ)) * (v.2.2 : ℝ) * (cr.1 : ℝ) -
              ((1 - α) * (u.2.2 : ℝ) + β * (v.2.2 : ℝ)) * (v.2.1 : ℝ) * (cr.1 : ℝ) +
              ((1 - α) * (u.2.2 : ℝ) + β * (v.2.2 : ℝ)) * (v.1 : ℝ) * (cr.2.1 : ℝ) -
              ((1 - α) * (u.1 : ℝ) + β * (v.1 : ℝ)) * (v.2.2 : ℝ) * (cr.2.1 : ℝ) +
              ((1 - α) * (u.1 : ℝ) + β * (v.1 : ℝ)) * (v.2.1 : ℝ) * (cr.2.2 : ℝ) -
              ((1 - α) * (u.2.1 : ℝ) + β * (v.2.1 : ℝ)) * (v.1 : ℝ) * (cr.2.2 : ℝ) := by
            dsimp [cr, f10raCross]; push_cast; ring
          rw [hc0, hc1, hc2] at hId
          have h0_mul : (1 - α) * ((cr.1 : ℝ) ^ 2 + (cr.2.1 : ℝ) ^ 2 + (cr.2.2 : ℝ) ^ 2) = 0 := by
            linarith
          rcases mul_eq_zero.mp h0_mul with h1a | hsq <;> linarith
        · have huSq_pos : (0 : ℝ) < (u.1 : ℝ) ^ 2 + (u.2.1 : ℝ) ^ 2 + (u.2.2 : ℝ) ^ 2 := by
            have huZ_pos : (0 : ℤ) < u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2 := by
              by_contra hle
              have h0z : u.1 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2.1, sq_nonneg u.2.2]
              have h1z : u.2.1 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2.1, sq_nonneg u.2.2]
              have h2z : u.2.2 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2.1, sq_nonneg u.2.2]
              dsimp [u, f10raSub] at h0z h1z h2z
              exact hne (Prod.ext (by omega) (Prod.ext (by omega) (by omega)))
            exact_mod_cast huZ_pos
          have hDtR : (0 : ℝ) < (u.1 : ℝ) * (v.1 : ℝ) + (u.2.1 : ℝ) * (v.2.1 : ℝ) +
              (u.2.2 : ℝ) * (v.2.2 : ℝ) := by
            dsimp [f10raDot] at hDt; exact_mod_cast hDt
          have hId : (1 - α) * ((u.1 : ℝ) ^ 2 + (u.2.1 : ℝ) ^ 2 + (u.2.2 : ℝ) ^ 2) +
              β * ((u.1 : ℝ) * (v.1 : ℝ) + (u.2.1 : ℝ) * (v.2.1 : ℝ) + (u.2.2 : ℝ) * (v.2.2 : ℝ)) =
              (u.1 : ℝ) * ((1 - α) * (u.1 : ℝ) + β * (v.1 : ℝ)) +
              (u.2.1 : ℝ) * ((1 - α) * (u.2.1 : ℝ) + β * (v.2.1 : ℝ)) +
              (u.2.2 : ℝ) * ((1 - α) * (u.2.2 : ℝ) + β * (v.2.2 : ℝ)) := by ring
          rw [hc0, hc1, hc2] at hId
          have hterm2 : 0 ≤ β * ((u.1 : ℝ) * (v.1 : ℝ) + (u.2.1 : ℝ) * (v.2.1 : ℝ) +
              (u.2.2 : ℝ) * (v.2.2 : ℝ)) := mul_nonneg hβ0 (le_of_lt hDtR)
          by_contra hne1
          have hpos1 : 0 < (1 - α) * ((u.1 : ℝ) ^ 2 + (u.2.1 : ℝ) ^ 2 + (u.2.2 : ℝ) ^ 2) :=
            mul_pos (by have := lt_of_le_of_ne hα1 hne1; linarith) huSq_pos
          linarith
      rw [hα_eq1]; simp

    dsimp [g12ep_checkSimple] at hChk
    rcases Bool.and_eq_true_iff.mp hChk with ⟨hLenB, hRest⟩
    rcases Bool.and_eq_true_iff.mp hRest with ⟨hAdjB, hNonAdjB⟩
    have hLen : 3 ≤ Q.length := of_decide_eq_true hLenB
    have hLenV : 3 ≤ (Q.map (scaleToR3 s)).length := by simpa using hLen
    rw [(pl_curve_iff_segment_simple (Q.map (scaleToR3 s)) hLenV).2.1]
    refine ⟨hLenV, ?_, ?_, ?_⟩
    · intro i
      have hiQ : i.val < Q.length := by simpa using i.isLt
      have hRow := List.all_eq_true.mp hAdjB i.val (List.mem_range.mpr hiQ)
      rcases Bool.and_eq_true_iff.mp hRow with ⟨hneB, _⟩
      have hneZ : Q.getD i.val (0, 0, 0) ≠ Q.getD ((i.val + 1) % Q.length) (0, 0, 0) :=
        bne_iff_ne.mp hneB
      have hmod1 : (i.val + 1) % (Q.map (scaleToR3 s)).length = (i.val + 1) % Q.length :=
        congrArg ((i.val + 1) % ·) (List.length_map _)
      rw [hMapVert_getD, hMapVert_getD, hmod1]
      intro hEq
      exact hneZ (hScale_inj _ _ hEq)
    · intro i
      have hiQ : i.val < Q.length := by simpa using i.isLt
      have hRow := List.all_eq_true.mp hAdjB i.val (List.mem_range.mpr hiQ)
      rcases Bool.and_eq_true_iff.mp hRow with ⟨hneB, hturnB⟩
      have hneZ : Q.getD i.val (0, 0, 0) ≠ Q.getD ((i.val + 1) % Q.length) (0, 0, 0) :=
        bne_iff_ne.mp hneB
      have hturn :
          f10raCross (f10raSub (Q.getD ((i.val + 1) % Q.length) (0, 0, 0)) (Q.getD i.val (0, 0, 0)))
            (f10raSub (Q.getD ((i.val + 2) % Q.length) (0, 0, 0))
              (Q.getD ((i.val + 1) % Q.length) (0, 0, 0))) ≠ (0, 0, 0) ∨
          0 < f10raDot (f10raSub (Q.getD ((i.val + 1) % Q.length) (0, 0, 0)) (Q.getD i.val (0, 0, 0)))
            (f10raSub (Q.getD ((i.val + 2) % Q.length) (0, 0, 0))
              (Q.getD ((i.val + 1) % Q.length) (0, 0, 0))) := by
        rcases Bool.or_eq_true_iff.mp hturnB with hL | hR
        · left; exact bne_iff_ne.mp hL
        · right; exact of_decide_eq_true hR
      have hmod1 : (i.val + 1) % (Q.map (scaleToR3 s)).length = (i.val + 1) % Q.length :=
        congrArg ((i.val + 1) % ·) (List.length_map _)
      have hmod2 : (i.val + 2) % (Q.map (scaleToR3 s)).length = (i.val + 2) % Q.length :=
        congrArg ((i.val + 2) % ·) (List.length_map _)
      rw [hMapVert_getD, hMapVert_getD, hMapVert_getD, hmod1, hmod2]
      exact hAdjTurn_sound _ _ _ hneZ hturn
    · intro i j hij hij1 hji1
      have hiQ : i.val < Q.length := by simpa using i.isLt
      have hjQ : j.val < Q.length := by simpa using j.isLt
      have hij1' : (i.val + 1) % Q.length ≠ j.val := by
        rwa [← congrArg ((i.val + 1) % ·) (List.length_map (scaleToR3 s))]
      have hji1' : (j.val + 1) % Q.length ≠ i.val := by
        rwa [← congrArg ((j.val + 1) % ·) (List.length_map (scaleToR3 s))]
      let eI := [Q.getD i.val (0, 0, 0), Q.getD ((i.val + 1) % Q.length) (0, 0, 0)]
      let eJ := [Q.getD j.val (0, 0, 0), Q.getD ((j.val + 1) % Q.length) (0, 0, 0)]
      let edges := (List.range Q.length).map (fun m =>
        (m, [Q.getD m (0, 0, 0), Q.getD ((m + 1) % Q.length) (0, 0, 0)]))
      have hMemI : (i.val, eI) ∈ edges := List.mem_map_of_mem (List.mem_range.mpr hiQ)
      have hMemJ : (j.val, eJ) ∈ edges := List.mem_map_of_mem (List.mem_range.mpr hjQ)
      have hPair := List.all_eq_true.mp (List.all_eq_true.mp hNonAdjB (i.val, eI) hMemI) (j.val, eJ) hMemJ
      have hSep : f10raSepByBank g12ep_cov23 eI eJ = true := by
        rcases Bool.or_eq_true_iff.mp hPair with h123 | hS
        · rcases Bool.or_eq_true_iff.mp h123 with h12 | h3
          · rcases Bool.or_eq_true_iff.mp h12 with h1 | h2
            · exact absurd (beq_iff_eq.mp h1) hij
            · exact absurd (beq_iff_eq.mp h2) hij1'
          · exact absurd (beq_iff_eq.mp h3) hji1'
        · exact hS
      exact Disjoint.mono (hEdge_sub_hull s Q hLen i) (hEdge_sub_hull s Q hLen j)
        (hSepSound s hs g12ep_cov23 eI eJ hSep)

  have hEdgeUnion_expand : ∀ (L₁ L₂ : List R3) (A B C : R3),
      1 ≤ L₁.length →
      plEdgeUnion (L₁ ++ [A, B, C] ++ L₂) ⊆
        plEdgeUnion (L₁ ++ [A, C] ++ L₂) ∪ convexHull ℝ ({A, B, C} : Set R3) := by
    intro L₁ L₂ A B C hL₁ x hx
    let V₁ : List R3 := L₁ ++ [A, C] ++ L₂
    let V₂ : List R3 := L₁ ++ [A, B, C] ++ L₂
    have hLen₁ : V₁.length = L₁.length + 2 + L₂.length := by simp [V₁]; omega
    have hLen₂ : V₂.length = L₁.length + 3 + L₂.length := by simp [V₂]; omega
    have hIdxLeft : ∀ (m : ℕ) (hm₂ : m < V₂.length) (hm₁ : m < V₁.length),
        m < L₁.length → V₂[m]'hm₂ = V₁[m]'hm₁ := by
      intro m hm₂ hm₁ hm_lt
      have hL : V₂[m]'hm₂ = L₁[m]'hm_lt := by
        dsimp [V₂]
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hm_lt]
      have hR : V₁[m]'hm₁ = L₁[m]'hm_lt := by
        dsimp [V₁]
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hm_lt]
      rw [hL, hR]
    have hIdxA₂ : ∀ hm : L₁.length < V₂.length, V₂[L₁.length]'hm = A := by
      intro hm; dsimp [V₂]
      rw [List.getElem_append_left (by simp), List.getElem_append_right le_rfl]; simp
    have hIdxA₁ : ∀ hm : L₁.length < V₁.length, V₁[L₁.length]'hm = A := by
      intro hm; dsimp [V₁]
      rw [List.getElem_append_left (by simp), List.getElem_append_right le_rfl]; simp
    have hIdxB₂ : ∀ hm : L₁.length + 1 < V₂.length, V₂[L₁.length + 1]'hm = B := by
      intro hm; dsimp [V₂]
      rw [List.getElem_append_left (by simp),
        List.getElem_append_right (by omega : L₁.length ≤ L₁.length + 1)]
      have hsub : L₁.length + 1 - L₁.length = 1 := by omega
      simp [hsub]
    have hIdxC₂ : ∀ hm : L₁.length + 2 < V₂.length, V₂[L₁.length + 2]'hm = C := by
      intro hm; dsimp [V₂]
      rw [List.getElem_append_left (by simp),
        List.getElem_append_right (by omega : L₁.length ≤ L₁.length + 2)]
      have hsub : L₁.length + 2 - L₁.length = 2 := by omega
      simp [hsub]
    have hIdxC₁ : ∀ hm : L₁.length + 1 < V₁.length, V₁[L₁.length + 1]'hm = C := by
      intro hm; dsimp [V₁]
      rw [List.getElem_append_left (by simp),
        List.getElem_append_right (by omega : L₁.length ≤ L₁.length + 1)]
      have hsub : L₁.length + 1 - L₁.length = 1 := by omega
      simp [hsub]
    have hTailGet : ∀ (m : ℕ) (hm₂ : m + 1 < V₂.length) (hm₁ : m < V₁.length),
        L₁.length + 1 ≤ m → V₂[m + 1]'hm₂ = V₁[m]'hm₁ := by
      intro m hm₂ hm₁ hm_ge
      by_cases hm_eq : m = L₁.length + 1
      · subst hm_eq
        exact (hIdxC₂ hm₂).trans (hIdxC₁ hm₁).symm
      · have hm_gt : L₁.length + 2 ≤ m := by omega
        have hL : V₂[m + 1]'hm₂ = L₂[m - (L₁.length + 2)]'(by omega) := by
          dsimp [V₂]
          rw [List.getElem_append_right (by simp; omega)]
          congr 1; simp only [List.length_append, List.length_cons, List.length_nil]; omega
        have hR : V₁[m]'hm₁ = L₂[m - (L₁.length + 2)]'(by omega) := by
          dsimp [V₁]
          rw [List.getElem_append_right (by simp; omega)]
          congr 1; simp only [List.length_append, List.length_cons, List.length_nil]
        rw [hL, hR]
    rcases Set.mem_iUnion.mp hx with ⟨⟨jv, hjv⟩, hjSeg⟩
    change x ∈ segment ℝ (V₂[jv]'hjv)
      (V₂[(jv + 1) % V₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hjv))) at hjSeg
    have hjv_len : jv < L₁.length + 3 + L₂.length := by rwa [← hLen₂]
    by_cases hj_lo : jv < L₁.length
    · left
      have hi : jv < V₁.length := by omega
      refine Set.mem_iUnion.mpr ⟨⟨jv, hi⟩, ?_⟩
      change x ∈ segment ℝ (V₁[jv]'hi)
        (V₁[(jv + 1) % V₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)))
      have hmod₂ : (jv + 1) % V₂.length = jv + 1 := Nat.mod_eq_of_lt (by omega)
      have hmod₁ : (jv + 1) % V₁.length = jv + 1 := Nat.mod_eq_of_lt (by omega)
      have hv0 : V₂[jv]'hjv = V₁[jv]'hi := hIdxLeft jv hjv hi hj_lo
      have hv1 : V₂[(jv + 1) % V₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hjv)) =
          V₁[(jv + 1) % V₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)) := by
        simp only [hmod₂, hmod₁]
        by_cases hj1 : jv + 1 < L₁.length
        · exact hIdxLeft (jv + 1) (by omega) (by omega) hj1
        · have hj_eq : jv + 1 = L₁.length := by omega
          simp only [hj_eq]
          exact (hIdxA₂ (by omega)).trans (hIdxA₁ (by omega)).symm
      rwa [← hv0, ← hv1]
    · by_cases hj_mid : jv < L₁.length + 2
      · right
        have hmod₂ : (jv + 1) % V₂.length = jv + 1 := Nat.mod_eq_of_lt (by omega)
        by_cases hjA : jv = L₁.length
        · subst hjA
          have hv0 : V₂[L₁.length]'hjv = A := hIdxA₂ hjv
          have hv1 : V₂[(L₁.length + 1) % V₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hjv)) = B := by
            simp only [hmod₂]; exact hIdxB₂ (by omega)
          rw [hv0, hv1] at hjSeg
          exact segment_subset_convexHull (by simp) (by simp) hjSeg
        · have hjB : jv = L₁.length + 1 := by omega
          subst hjB
          have hv0 : V₂[L₁.length + 1]'hjv = B := hIdxB₂ hjv
          have hv1 : V₂[(L₁.length + 1 + 1) % V₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hjv)) = C := by
            have h2 : (L₁.length + 1 + 1) % V₂.length = L₁.length + 2 := hmod₂
            simp only [h2]; exact hIdxC₂ (by omega)
          rw [hv0, hv1] at hjSeg
          exact segment_subset_convexHull (by simp) (by simp) hjSeg
      · left
        have hi : jv - 1 < V₁.length := by omega
        refine Set.mem_iUnion.mpr ⟨⟨jv - 1, hi⟩, ?_⟩
        change x ∈ segment ℝ (V₁[jv - 1]'hi)
          (V₁[(jv - 1 + 1) % V₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)))
        have hv0 : V₂[jv]'hjv = V₁[jv - 1]'hi := by
          have hj_eq : (jv - 1) + 1 = jv := by omega
          simpa only [hj_eq] using hTailGet (jv - 1) (by omega) hi (by omega)
        have hv1 : V₂[(jv + 1) % V₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hjv)) =
            V₁[(jv - 1 + 1) % V₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)) := by
          by_cases hj_last : jv + 1 = V₂.length
          · have hi_last : jv - 1 + 1 = V₁.length := by omega
            simp only [hj_last, hi_last, Nat.mod_self]
            exact hIdxLeft 0 (by omega) (by omega) hL₁
          · have hj1_lt : jv + 1 < V₂.length := by omega
            have hi1_lt : jv - 1 + 1 < V₁.length := by omega
            simp only [Nat.mod_eq_of_lt hj1_lt, Nat.mod_eq_of_lt hi1_lt]
            have hj_eq : jv - 1 + 1 = jv := by omega
            simp only [hj_eq]
            exact hTailGet jv hj1_lt (by omega) (by omega)
        rwa [← hv0, ← hv1]

  have hStepExpand : ∀ (env : Set R3) (L₁ L₂ : List R3) (A B C : R3),
      1 ≤ L₁.length →
      IsSimplePoly (L₁ ++ [A, C] ++ L₂) →
      Disjoint (plPolyImage (L₁ ++ [A, C] ++ L₂)) env →
      ¬ Collinear ℝ ({A, B, C} : Set R3) →
      plPolyImage (L₁ ++ [A, C] ++ L₂) ∩ convexHull ℝ ({A, B, C} : Set R3) = segment ℝ A C →
      Disjoint (convexHull ℝ ({A, B, C} : Set R3)) env →
      IsSimplePoly (L₁ ++ [A, B, C] ++ L₂) ∧
      plPolyImage (L₁ ++ [A, B, C] ++ L₂) ⊆
        plPolyImage (L₁ ++ [A, C] ++ L₂) ∪ convexHull ℝ ({A, B, C} : Set R3) ∧
      Disjoint (plPolyImage (L₁ ++ [A, B, C] ++ L₂)) env ∧
      AvoidPLStep env (L₁ ++ [A, C] ++ L₂) (L₁ ++ [A, B, C] ++ L₂) ∧
      PLDeltaStep (L₁ ++ [A, C] ++ L₂) (L₁ ++ [A, B, C] ++ L₂) := by
    intro env L₁ L₂ A B C hL₁ hSimp₁ hDisj₁ hNonCol hEmpty hTriAvoid
    let V₁ : List R3 := L₁ ++ [A, C] ++ L₂
    let V₂ : List R3 := L₁ ++ [A, B, C] ++ L₂
    have hk₁ : L₁.length ≤ V₁.length := by simp [V₁]
    have hRot₁_eq : V₁.drop L₁.length ++ V₁.take L₁.length = A :: C :: (L₂ ++ L₁) := by
      have hV₁_assoc : V₁ = L₁ ++ ([A, C] ++ L₂) := by simp [V₁]
      rw [hV₁_assoc, List.drop_left' rfl, List.take_left' rfl]; simp
    have hRot₁ := (pl_cyclic_and_reverse_delta_equiv V₁ hSimp₁).2 L₁.length hk₁
    have hSimpHead : IsSimplePoly (A :: C :: (L₂ ++ L₁)) := by
      rw [← hRot₁_eq]; exact hRot₁.2.2.1
    have hImgHead : plPolyImage (A :: C :: (L₂ ++ L₁)) = plPolyImage V₁ := by
      rw [← hRot₁_eq]; exact hRot₁.2.2.2.1
    obtain ⟨_, _, _, _, hFam⟩ :=
      head_triangle_expand_uniform_valid_radius A B C (L₂ ++ L₁) hSimpHead hNonCol
        (by rw [hImgHead]; exact hEmpty)
    have hSimpW : IsSimplePoly (A :: B :: C :: (L₂ ++ L₁)) := by
      simpa using (hFam 1 ⟨zero_le_one, le_rfl⟩).1
    let W : List R3 := ([A, B, C] ++ L₂) ++ L₁
    have hW_eq : W = A :: B :: C :: (L₂ ++ L₁) := by simp [W]
    have hSimpW' : IsSimplePoly W := by rwa [hW_eq]
    have hrW : ([A, B, C] ++ L₂).length ≤ W.length := by simp [W]
    have hRot₂ := (pl_cyclic_and_reverse_delta_equiv W hSimpW').2 ([A, B, C] ++ L₂).length hrW
    have hRot₂_eq : W.drop ([A, B, C] ++ L₂).length ++ W.take ([A, B, C] ++ L₂).length = V₂ := by
      change List.drop ([A, B, C] ++ L₂).length (([A, B, C] ++ L₂) ++ L₁) ++
        List.take ([A, B, C] ++ L₂).length (([A, B, C] ++ L₂) ++ L₁) = L₁ ++ [A, B, C] ++ L₂
      rw [List.drop_left' rfl, List.take_left' rfl, List.append_assoc]
    have hSimp₂ : IsSimplePoly V₂ := by
      rw [← hRot₂_eq]; exact hRot₂.2.2.1
    have hSub₂ : plPolyImage V₂ ⊆ plPolyImage V₁ ∪ convexHull ℝ ({A, B, C} : Set R3) := by
      rw [(pl_curve_iff_segment_simple V₂ hSimp₂.1).1, (pl_curve_iff_segment_simple V₁ hSimp₁.1).1]
      exact hEdgeUnion_expand L₁ L₂ A B C hL₁
    have hDisj₂ : Disjoint (plPolyImage V₂) env :=
      Disjoint.mono_left hSub₂ (Set.disjoint_union_left.mpr ⟨hDisj₁, hTriAvoid⟩)
    have hExpand : AvoidElementaryExpand env V₁ V₂ :=
      ⟨L₁, A, B, C, L₂, rfl, rfl, hNonCol, hEmpty, hTriAvoid⟩
    have hDelta : PLDeltaStep V₁ V₂ :=
      ⟨hSimp₁, hSimp₂, Or.inr (Or.inr (Or.inl ⟨L₁, A, B, C, L₂, rfl, rfl, hNonCol, hEmpty⟩))⟩
    exact ⟨hSimp₂, hSub₂, hDisj₂,
      ⟨hSimp₁, hSimp₂, hDisj₁, hDisj₂, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hExpand))))⟩,
      hDelta⟩

  have hCertGeomMove_sound : ∀ (s : ℝ), 0 < s → ∀ (env : Set R3)
      (Q : List (ℤ × ℤ × ℤ)) (mv : ℕ × (ℤ × ℤ × ℤ)),
      IsSimplePoly (Q.map (scaleToR3 s)) →
      Disjoint (plPolyImage (Q.map (scaleToR3 s))) env →
      g12ep_certifyGeomMove Q mv = true →
      Disjoint
        (convexHull ℝ ({scaleToR3 s (Q.getD mv.1 (0, 0, 0)),
                        scaleToR3 s mv.2,
                        scaleToR3 s (Q.getD (mv.1 + 1) (0, 0, 0))} : Set R3))
        env →
      IsSimplePoly ((f10raApplyMove Q mv).map (scaleToR3 s)) ∧
      plPolyImage ((f10raApplyMove Q mv).map (scaleToR3 s)) ⊆
        plPolyImage (Q.map (scaleToR3 s)) ∪
          convexHull ℝ ({scaleToR3 s (Q.getD mv.1 (0, 0, 0)),
                         scaleToR3 s mv.2,
                         scaleToR3 s (Q.getD (mv.1 + 1) (0, 0, 0))} : Set R3) ∧
      Disjoint (plPolyImage ((f10raApplyMove Q mv).map (scaleToR3 s))) env ∧
      AvoidPLStep env (Q.map (scaleToR3 s)) ((f10raApplyMove Q mv).map (scaleToR3 s)) ∧
      PLDeltaStep (Q.map (scaleToR3 s)) ((f10raApplyMove Q mv).map (scaleToR3 s)) := by
    intro s hs env Q mv hSimpQ hDisjQ hCert hTriAvoid
    have hs_ne : s ≠ 0 := ne_of_gt hs
    have hNonCol_of_cross : ∀ qA qB qC : ℤ × ℤ × ℤ,
        f10raCross (f10raSub qB qA) (f10raSub qC qA) ≠ (0, 0, 0) →
        ¬ Collinear ℝ ({scaleToR3 s qA, scaleToR3 s qB, scaleToR3 s qC} : Set R3) := by
      intro qA qB qC hCr hCol
      rw [collinear_iff_of_mem (Set.mem_insert (scaleToR3 s qA) _)] at hCol
      rcases hCol with ⟨v, hv⟩
      obtain ⟨rB, hrB⟩ := hv (scaleToR3 s qB) (by simp)
      obtain ⟨rC, hrC⟩ := hv (scaleToR3 s qC) (by simp)
      rw [vadd_eq_add] at hrB hrC
      have hdB : ∀ i : Fin 3, (scaleToR3 s qB) i - (scaleToR3 s qA) i = rB * v i := by
        intro i
        have hi := congrArg (fun x : R3 => x i) hrB
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi
        linarith
      have hdC : ∀ i : Fin 3, (scaleToR3 s qC) i - (scaleToR3 s qA) i = rC * v i := by
        intro i
        have hi := congrArg (fun x : R3 => x i) hrC
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi
        linarith
      have hB0 := hdB 0; have hB1 := hdB 1; have hB2 := hdB 2
      have hC0 := hdC 0; have hC1 := hdC 1; have hC2 := hdC 2
      dsimp [scaleToR3, BraidClosure.mkR3] at hB0 hB1 hB2 hC0 hC1 hC2
      have hCr0 : ((f10raCross (f10raSub qB qA) (f10raSub qC qA)).1 : ℝ) =
          (((qB.2.1 : ℝ) / s - (qA.2.1 : ℝ) / s) * ((qC.2.2 : ℝ) / s - (qA.2.2 : ℝ) / s) -
           ((qB.2.2 : ℝ) / s - (qA.2.2 : ℝ) / s) * ((qC.2.1 : ℝ) / s - (qA.2.1 : ℝ) / s)) *
            (s * s) := by
        dsimp [f10raCross, f10raSub]; push_cast; field_simp [hs_ne]
      rw [hB1, hB2, hC1, hC2] at hCr0
      have hCr1 : ((f10raCross (f10raSub qB qA) (f10raSub qC qA)).2.1 : ℝ) =
          (((qB.2.2 : ℝ) / s - (qA.2.2 : ℝ) / s) * ((qC.1 : ℝ) / s - (qA.1 : ℝ) / s) -
           ((qB.1 : ℝ) / s - (qA.1 : ℝ) / s) * ((qC.2.2 : ℝ) / s - (qA.2.2 : ℝ) / s)) *
            (s * s) := by
        dsimp [f10raCross, f10raSub]; push_cast; field_simp [hs_ne]
      rw [hB0, hB2, hC0, hC2] at hCr1
      have hCr2 : ((f10raCross (f10raSub qB qA) (f10raSub qC qA)).2.2 : ℝ) =
          (((qB.1 : ℝ) / s - (qA.1 : ℝ) / s) * ((qC.2.1 : ℝ) / s - (qA.2.1 : ℝ) / s) -
           ((qB.2.1 : ℝ) / s - (qA.2.1 : ℝ) / s) * ((qC.1 : ℝ) / s - (qA.1 : ℝ) / s)) *
            (s * s) := by
        dsimp [f10raCross, f10raSub]; push_cast; field_simp [hs_ne]
      rw [hB0, hB1, hC0, hC1] at hCr2
      have z0 : (f10raCross (f10raSub qB qA) (f10raSub qC qA)).1 = 0 := by
        exact_mod_cast (by ring_nf at hCr0; exact hCr0 :
          ((f10raCross (f10raSub qB qA) (f10raSub qC qA)).1 : ℝ) = 0)
      have z1 : (f10raCross (f10raSub qB qA) (f10raSub qC qA)).2.1 = 0 := by
        exact_mod_cast (by ring_nf at hCr1; exact hCr1 :
          ((f10raCross (f10raSub qB qA) (f10raSub qC qA)).2.1 : ℝ) = 0)
      have z2 : (f10raCross (f10raSub qB qA) (f10raSub qC qA)).2.2 = 0 := by
        exact_mod_cast (by ring_nf at hCr2; exact hCr2 :
          ((f10raCross (f10raSub qB qA) (f10raSub qC qA)).2.2 : ℝ) = 0)
      exact hCr (Prod.ext z0 (Prod.ext z1 z2))
    have hRayPinch_sound : ∀ (w qOther qEnd : ℤ × ℤ × ℤ) (S_tri : Set R3),
        f10raDot w qOther < f10raDot w qEnd →
        (∀ y ∈ S_tri, linForm w (scaleToR3 s qEnd) ≤ linForm w y) →
        ∀ x ∈ segment ℝ (scaleToR3 s qOther) (scaleToR3 s qEnd),
          x ∈ convexHull ℝ S_tri → x = scaleToR3 s qEnd := by
      intro w qOther qEnd S_tri hlt hTri x hxSeg hxHull
      have hGe : linForm w (scaleToR3 s qEnd) ≤ linForm w x :=
        convexHull_min hTri (convex_halfSpace_ge (hLinForm_linear w) _) hxHull
      rw [segment_eq_image] at hxSeg
      rcases hxSeg with ⟨θ, ⟨_, hθ1⟩, rfl⟩
      have hLin : linForm w ((1 - θ) • scaleToR3 s qOther + θ • scaleToR3 s qEnd) =
          (1 - θ) * linForm w (scaleToR3 s qOther) + θ * linForm w (scaleToR3 s qEnd) := by
        rw [(hLinForm_linear w).map_add, (hLinForm_linear w).map_smul, (hLinForm_linear w).map_smul]
        rfl
      have hLtR : linForm w (scaleToR3 s qOther) < linForm w (scaleToR3 s qEnd) := by
        rw [hLinForm_scale, hLinForm_scale]
        exact div_lt_div_of_pos_right (by exact_mod_cast hlt) hs
      rw [hLin] at hGe
      have hθ_eq1 : θ = 1 := by
        by_contra hne1
        have hlt1 : θ < 1 := lt_of_le_of_ne hθ1 hne1
        have hpos : 0 < (1 - θ) * (linForm w (scaleToR3 s qEnd) - linForm w (scaleToR3 s qOther)) :=
          mul_pos (by linarith) (by linarith)
        linarith
      rw [hθ_eq1]; simp

    let ia := mv.1
    let qB := mv.2
    let n := Q.length
    dsimp [g12ep_certifyGeomMove] at hCert
    rcases Bool.and_eq_true_iff.mp hCert with ⟨hBoundsB, hR1⟩
    rcases Bool.and_eq_true_iff.mp hR1 with ⟨hCrB, hR2⟩
    rcases Bool.and_eq_true_iff.mp hR2 with ⟨hPrevB, hR3⟩
    rcases Bool.and_eq_true_iff.mp hR3 with ⟨hNextB, hEdgesB⟩
    obtain ⟨hia1, hia_lt⟩ : 1 ≤ ia ∧ ia + 1 < n := of_decide_eq_true hBoundsB
    have hn3 : 3 ≤ n := by omega
    let qPrev := Q.getD (ia - 1) (0, 0, 0)
    let qA := Q.getD ia (0, 0, 0)
    let qC := Q.getD (ia + 1) (0, 0, 0)
    let qNext := Q.getD ((ia + 2) % n) (0, 0, 0)
    let A := scaleToR3 s qA
    let B := scaleToR3 s qB
    let C := scaleToR3 s qC
    let L₁ := (Q.take ia).map (scaleToR3 s)
    let L₂ := (Q.drop (ia + 2)).map (scaleToR3 s)
    have hQ_split : Q = Q.take ia ++ [qA, qC] ++ Q.drop (ia + 2) := by
      have hia_lt0 : ia < Q.length := by omega
      have hd0 : Q.drop ia = Q[ia]'hia_lt0 :: Q.drop (ia + 1) := List.drop_eq_getElem_cons hia_lt0
      have hd1 : Q.drop (ia + 1) = Q[ia + 1]'hia_lt :: Q.drop (ia + 2) :=
        List.drop_eq_getElem_cons hia_lt
      have hgA : qA = Q[ia]'hia_lt0 := List.getD_eq_getElem Q (0, 0, 0) hia_lt0
      have hgC : qC = Q[ia + 1]'hia_lt := List.getD_eq_getElem Q (0, 0, 0) hia_lt
      calc Q = Q.take ia ++ Q.drop ia := (List.take_append_drop ia Q).symm
        _ = Q.take ia ++ (qA :: qC :: Q.drop (ia + 2)) := by rw [hd0, hd1, ← hgA, ← hgC]
        _ = Q.take ia ++ [qA, qC] ++ Q.drop (ia + 2) := by simp [List.append_assoc]
    have hV₁_eq : Q.map (scaleToR3 s) = L₁ ++ [A, C] ++ L₂ := by
      conv_lhs => rw [hQ_split]
      simp [L₁, L₂, A, C, List.map_append]
    have hV₂_eq : (f10raApplyMove Q mv).map (scaleToR3 s) = L₁ ++ [A, B, C] ++ L₂ := by
      dsimp [f10raApplyMove, L₁, L₂, A, B, C, ia, qB, qA, qC]
      simp [List.map_append]
    have hL₁_len : 1 ≤ L₁.length := by
      dsimp [L₁]; rw [List.length_map, List.length_take_of_le (by omega)]; exact hia1
    have hNonCol : ¬ Collinear ℝ ({A, B, C} : Set R3) :=
      hNonCol_of_cross qA qB qC (bne_iff_ne.mp hCrB)
    have hEmpty :
        plPolyImage (Q.map (scaleToR3 s)) ∩ convexHull ℝ ({A, B, C} : Set R3) = segment ℝ A C := by
      rw [(pl_curve_iff_segment_simple (Q.map (scaleToR3 s)) hSimpQ.1).1]
      apply Set.Subset.antisymm
      · rintro x ⟨hxU, hxTri⟩
        rcases Set.mem_iUnion.mp hxU with ⟨j, hxSeg⟩
        have hjQ : j.val < n := by simpa [n] using j.isLt
        have hmod_j : (j.val + 1) % (Q.map (scaleToR3 s)).length = (j.val + 1) % n :=
          congrArg ((j.val + 1) % ·) (List.length_map _)
        rw [hMapVert_getD, hMapVert_getD, hmod_j] at hxSeg
        by_cases hj_ia : j.val = ia
        · rw [hj_ia, Nat.mod_eq_of_lt hia_lt] at hxSeg
          exact hxSeg
        · by_cases hj_prev : j.val = ia - 1
          · have hmod : (j.val + 1) % n = ia := by
              have heq : j.val + 1 = ia := by omega
              rw [heq]; exact Nat.mod_eq_of_lt (by omega)
            rw [hmod, hj_prev] at hxSeg
            rcases List.any_eq_true.mp hPrevB with ⟨w, _, hwB⟩
            obtain ⟨hw1, hw2, hw3⟩ := of_decide_eq_true hwB
            have hTriGe : ∀ y ∈ ({A, B, C} : Set R3), linForm w A ≤ linForm w y := by
              rintro y (rfl | rfl | rfl)
              · exact le_rfl
              · dsimp only [A, B]; rw [hLinForm_scale, hLinForm_scale]
                exact div_le_div_of_nonneg_right (by exact_mod_cast hw2) (le_of_lt hs)
              · dsimp only [A, C]; rw [hLinForm_scale, hLinForm_scale]
                exact div_le_div_of_nonneg_right (by exact_mod_cast hw3) (le_of_lt hs)
            rw [hRayPinch_sound w qPrev qA {A, B, C} hw1 hTriGe x hxSeg hxTri]
            exact left_mem_segment ℝ A C
          · by_cases hj_next : j.val = ia + 1
            · have hmod : (j.val + 1) % n = (ia + 2) % n := by rw [hj_next]
              rw [hmod, hj_next, segment_symm] at hxSeg
              rcases List.any_eq_true.mp hNextB with ⟨w, _, hwB⟩
              obtain ⟨hw1, hw2, hw3⟩ := of_decide_eq_true hwB
              have hTriGe : ∀ y ∈ ({A, B, C} : Set R3), linForm w C ≤ linForm w y := by
                rintro y (rfl | rfl | rfl)
                · dsimp only [A, C]; rw [hLinForm_scale, hLinForm_scale]
                  exact div_le_div_of_nonneg_right (by exact_mod_cast hw2) (le_of_lt hs)
                · dsimp only [B, C]; rw [hLinForm_scale, hLinForm_scale]
                  exact div_le_div_of_nonneg_right (by exact_mod_cast hw3) (le_of_lt hs)
                · exact le_rfl
              rw [hRayPinch_sound w qNext qC {A, B, C} hw1 hTriGe x hxSeg hxTri]
              exact right_mem_segment ℝ A C
            · let eJ := [Q.getD j.val (0, 0, 0), Q.getD ((j.val + 1) % n) (0, 0, 0)]
              let qEdges := (List.range n).map (fun m =>
                (m, [Q.getD m (0, 0, 0), Q.getD ((m + 1) % n) (0, 0, 0)]))
              have hMemJ : (j.val, eJ) ∈ qEdges := List.mem_map_of_mem (List.mem_range.mpr hjQ)
              have hRow := List.all_eq_true.mp hEdgesB (j.val, eJ) hMemJ
              have hSep : f10raSepByBank g12ep_cov23 eJ [qA, qB, qC] = true := by
                rcases Bool.or_eq_true_iff.mp hRow with h123 | hS
                · rcases Bool.or_eq_true_iff.mp h123 with h12 | h3
                  · rcases Bool.or_eq_true_iff.mp h12 with h1 | h2
                    · exact absurd (beq_iff_eq.mp h1) hj_prev
                    · exact absurd (beq_iff_eq.mp h2) hj_ia
                  · exact absurd (beq_iff_eq.mp h3) hj_next
                · exact hS
              have hSegSub : x ∈ listHull s eJ := by
                have hSeg0 : x ∈ segment ℝ ((Q.map (scaleToR3 s))[j.val]'j.isLt)
                    ((Q.map (scaleToR3 s))[(j.val + 1) % (Q.map (scaleToR3 s)).length]'(
                      Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) := by
                  rwa [hMapVert_getD, hMapVert_getD, hmod_j]
                exact hEdge_sub_hull s Q hn3 j hSeg0
              have hTriSub : x ∈ listHull s [qA, qB, qC] := by
                refine convexHull_mono ?_ hxTri
                rintro y (rfl | rfl | rfl) <;> exact ⟨_, by simp, rfl⟩
              exact False.elim (Set.disjoint_left.mp
                (hSepSound s hs g12ep_cov23 eJ [qA, qB, qC] hSep) hSegSub hTriSub)
      · intro x hxAC
        refine ⟨?_, segment_subset_convexHull (by simp) (by simp) hxAC⟩
        have hia_fin : ia < (Q.map (scaleToR3 s)).length := by rw [List.length_map]; omega
        refine Set.mem_iUnion.mpr ⟨⟨ia, hia_fin⟩, ?_⟩
        have hmod_ia : (ia + 1) % (Q.map (scaleToR3 s)).length = ia + 1 := by
          rw [List.length_map]; exact Nat.mod_eq_of_lt hia_lt
        change x ∈ segment ℝ ((Q.map (scaleToR3 s))[ia]'hia_fin)
          ((Q.map (scaleToR3 s))[(ia + 1) % (Q.map (scaleToR3 s)).length]'(
            Nat.mod_lt _ (Nat.zero_lt_of_lt hia_fin)))
        rw [hMapVert_getD, hMapVert_getD, hmod_ia]
        exact hxAC
    rw [hV₁_eq] at hSimpQ hDisjQ hEmpty ⊢
    rw [hV₂_eq]
    exact hStepExpand env L₁ L₂ A B C hL₁_len hSimpQ hDisjQ hNonCol hEmpty hTriAvoid

  have hStepContractMid : ∀ (s : ℝ), 0 < s → ∀ (env : Set R3)
      (Q₂ : List (ℤ × ℤ × ℤ)) (ia : ℕ) (qM : ℤ × ℤ × ℤ),
      IsSimplePoly ((f10raApplyMove Q₂ (ia, qM)).map (scaleToR3 s)) →
      Disjoint (plPolyImage ((f10raApplyMove Q₂ (ia, qM)).map (scaleToR3 s))) env →
      1 ≤ ia → ia + 1 < Q₂.length →
      f10raScale 2 qM = f10raAdd (Q₂.getD ia (0, 0, 0)) (Q₂.getD (ia + 1) (0, 0, 0)) →
      g12ep_checkSimple Q₂ = true →
      IsSimplePoly (Q₂.map (scaleToR3 s)) ∧
      plPolyImage (Q₂.map (scaleToR3 s)) =
        plPolyImage ((f10raApplyMove Q₂ (ia, qM)).map (scaleToR3 s)) ∧
      Disjoint (plPolyImage (Q₂.map (scaleToR3 s))) env ∧
      AvoidPLStep env ((f10raApplyMove Q₂ (ia, qM)).map (scaleToR3 s)) (Q₂.map (scaleToR3 s)) := by
    intro s hs env Q₂ ia qM hSimp₁ hDisj₁ hia1 hia_lt hMidZ hChk₂
    have hs_ne : s ≠ 0 := ne_of_gt hs
    let qA := Q₂.getD ia (0, 0, 0)
    let qC := Q₂.getD (ia + 1) (0, 0, 0)
    let A := scaleToR3 s qA
    let C := scaleToR3 s qC
    let M := scaleToR3 s qM
    let L₁ := (Q₂.take ia).map (scaleToR3 s)
    let L₂ := (Q₂.drop (ia + 2)).map (scaleToR3 s)
    have hQ₂_split : Q₂ = Q₂.take ia ++ [qA, qC] ++ Q₂.drop (ia + 2) := by
      have hia_lt0 : ia < Q₂.length := by omega
      have hd0 : Q₂.drop ia = Q₂[ia]'hia_lt0 :: Q₂.drop (ia + 1) := List.drop_eq_getElem_cons hia_lt0
      have hd1 : Q₂.drop (ia + 1) = Q₂[ia + 1]'hia_lt :: Q₂.drop (ia + 2) :=
        List.drop_eq_getElem_cons hia_lt
      have hgA : qA = Q₂[ia]'hia_lt0 := List.getD_eq_getElem Q₂ (0, 0, 0) hia_lt0
      have hgC : qC = Q₂[ia + 1]'hia_lt := List.getD_eq_getElem Q₂ (0, 0, 0) hia_lt
      calc Q₂ = Q₂.take ia ++ Q₂.drop ia := (List.take_append_drop ia Q₂).symm
        _ = Q₂.take ia ++ (qA :: qC :: Q₂.drop (ia + 2)) := by rw [hd0, hd1, ← hgA, ← hgC]
        _ = Q₂.take ia ++ [qA, qC] ++ Q₂.drop (ia + 2) := by simp [List.append_assoc]
    have hV₂_eq : Q₂.map (scaleToR3 s) = L₁ ++ [A, C] ++ L₂ := by
      conv_lhs => rw [hQ₂_split]
      simp [L₁, L₂, A, C, List.map_append]
    have hV₁_eq : (f10raApplyMove Q₂ (ia, qM)).map (scaleToR3 s) = L₁ ++ [A, M, C] ++ L₂ := by
      dsimp [f10raApplyMove, L₁, L₂, A, M, C, qA, qC]
      simp [List.map_append]
    have hM_eq : M = (1 / 2 : ℝ) • (A + C) := by
      have hz0 : 2 * qM.1 = qA.1 + qC.1 := congrArg Prod.fst hMidZ
      have hz1 : 2 * qM.2.1 = qA.2.1 + qC.2.1 := congrArg (Prod.fst ∘ Prod.snd) hMidZ
      have hz2 : 2 * qM.2.2 = qA.2.2 + qC.2.2 := congrArg (Prod.snd ∘ Prod.snd) hMidZ
      have hr0 : (2 : ℝ) * (qM.1 : ℝ) = (qA.1 : ℝ) + (qC.1 : ℝ) := by exact_mod_cast hz0
      have hr1 : (2 : ℝ) * (qM.2.1 : ℝ) = (qA.2.1 : ℝ) + (qC.2.1 : ℝ) := by exact_mod_cast hz1
      have hr2 : (2 : ℝ) * (qM.2.2 : ℝ) = (qA.2.2 : ℝ) + (qC.2.2 : ℝ) := by exact_mod_cast hz2
      apply PiLp.ext
      intro i
      fin_cases i <;>
        · simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
          dsimp [M, A, C, scaleToR3, BraidClosure.mkR3]
          field_simp [hs_ne]
          linarith
    have hSimp₂ : IsSimplePoly (Q₂.map (scaleToR3 s)) :=
      hSimple_sound s hs _ hChk₂
    have hL₁_len : 1 ≤ L₁.length := by
      dsimp [L₁]; rw [List.length_map, List.length_take_of_le (by omega)]; exact hia1
    have hM_seg : M ∈ segment ℝ A C := by
      rw [segment_eq_image]
      refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      rw [hM_eq]
      apply PiLp.ext
      intro i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hHull_sub_seg : convexHull ℝ ({A, M, C} : Set R3) ⊆ segment ℝ A C := by
      apply convexHull_min _ (convex_segment A C)
      rintro y (rfl | rfl | rfl)
      · exact left_mem_segment ℝ A C
      · exact hM_seg
      · exact right_mem_segment ℝ A C
    have hSeg_sub_V₂ : segment ℝ A C ⊆ plEdgeUnion (Q₂.map (scaleToR3 s)) := by
      intro x hxAC
      have hia_fin : ia < (Q₂.map (scaleToR3 s)).length := by rw [List.length_map]; omega
      refine Set.mem_iUnion.mpr ⟨⟨ia, hia_fin⟩, ?_⟩
      have hmod_ia : (ia + 1) % (Q₂.map (scaleToR3 s)).length = ia + 1 := by
        rw [List.length_map]; exact Nat.mod_eq_of_lt hia_lt
      change x ∈ segment ℝ ((Q₂.map (scaleToR3 s))[ia]'hia_fin)
        ((Q₂.map (scaleToR3 s))[(ia + 1) % (Q₂.map (scaleToR3 s)).length]'(
          Nat.mod_lt _ (Nat.zero_lt_of_lt hia_fin)))
      rw [hMapVert_getD, hMapVert_getD, hmod_ia]
      exact hxAC
    have hImgEq :
        plPolyImage (Q₂.map (scaleToR3 s)) =
          plPolyImage ((f10raApplyMove Q₂ (ia, qM)).map (scaleToR3 s)) := by
      rw [(pl_curve_iff_segment_simple _ hSimp₂.1).1, (pl_curve_iff_segment_simple _ hSimp₁.1).1]
      apply Set.Subset.antisymm
      · intro x hx
        rw [hV₂_eq] at hx
        rw [hV₁_eq]
        let V₂' : List R3 := L₁ ++ [A, C] ++ L₂
        let V₁' : List R3 := L₁ ++ [A, M, C] ++ L₂
        have hLen₂' : V₂'.length = L₁.length + 2 + L₂.length := by simp [V₂']; omega
        have hLen₁' : V₁'.length = L₁.length + 3 + L₂.length := by simp [V₁']; omega
        have hIdxLeft : ∀ (m : ℕ) (hm₁ : m < V₁'.length) (hm₂ : m < V₂'.length),
            m < L₁.length → V₁'[m]'hm₁ = V₂'[m]'hm₂ := by
          intro m hm₁ hm₂ hm_lt
          have hL : V₁'[m]'hm₁ = L₁[m]'hm_lt := by
            dsimp [V₁']
            rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hm_lt]
          have hR : V₂'[m]'hm₂ = L₁[m]'hm_lt := by
            dsimp [V₂']
            rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hm_lt]
          rw [hL, hR]
        have hIdxA₁ : ∀ hm : L₁.length < V₁'.length, V₁'[L₁.length]'hm = A := by
          intro hm; dsimp [V₁']
          rw [List.getElem_append_left (by simp), List.getElem_append_right le_rfl]; simp
        have hIdxA₂ : ∀ hm : L₁.length < V₂'.length, V₂'[L₁.length]'hm = A := by
          intro hm; dsimp [V₂']
          rw [List.getElem_append_left (by simp), List.getElem_append_right le_rfl]; simp
        have hIdxM₁ : ∀ hm : L₁.length + 1 < V₁'.length, V₁'[L₁.length + 1]'hm = M := by
          intro hm; dsimp [V₁']
          rw [List.getElem_append_left (by simp),
            List.getElem_append_right (by omega : L₁.length ≤ L₁.length + 1)]
          have hsub : L₁.length + 1 - L₁.length = 1 := by omega
          simp [hsub]
        have hIdxC₁ : ∀ hm : L₁.length + 2 < V₁'.length, V₁'[L₁.length + 2]'hm = C := by
          intro hm; dsimp [V₁']
          rw [List.getElem_append_left (by simp),
            List.getElem_append_right (by omega : L₁.length ≤ L₁.length + 2)]
          have hsub : L₁.length + 2 - L₁.length = 2 := by omega
          simp [hsub]
        have hIdxC₂ : ∀ hm : L₁.length + 1 < V₂'.length, V₂'[L₁.length + 1]'hm = C := by
          intro hm; dsimp [V₂']
          rw [List.getElem_append_left (by simp),
            List.getElem_append_right (by omega : L₁.length ≤ L₁.length + 1)]
          have hsub : L₁.length + 1 - L₁.length = 1 := by omega
          simp [hsub]
        have hTailGet : ∀ (m : ℕ) (hm₁ : m + 1 < V₁'.length) (hm₂ : m < V₂'.length),
            L₁.length + 1 ≤ m → V₁'[m + 1]'hm₁ = V₂'[m]'hm₂ := by
          intro m hm₁ hm₂ hm_ge
          by_cases hm_eq : m = L₁.length + 1
          · subst hm_eq
            exact (hIdxC₁ hm₁).trans (hIdxC₂ hm₂).symm
          · have hm_gt : L₁.length + 2 ≤ m := by omega
            have hL : V₁'[m + 1]'hm₁ = L₂[m - (L₁.length + 2)]'(by omega) := by
              dsimp [V₁']
              rw [List.getElem_append_right (by simp; omega)]
              congr 1; simp only [List.length_append, List.length_cons, List.length_nil]; omega
            have hR : V₂'[m]'hm₂ = L₂[m - (L₁.length + 2)]'(by omega) := by
              dsimp [V₂']
              rw [List.getElem_append_right (by simp; omega)]
              congr 1; simp only [List.length_append, List.length_cons, List.length_nil]
            rw [hL, hR]
        rcases Set.mem_iUnion.mp hx with ⟨⟨jv, hjv⟩, hjSeg⟩
        change x ∈ segment ℝ (V₂'[jv]'hjv)
          (V₂'[(jv + 1) % V₂'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hjv))) at hjSeg
        have hjv_len : jv < L₁.length + 2 + L₂.length := by rwa [← hLen₂']
        by_cases hj_lo : jv < L₁.length
        · have hi : jv < V₁'.length := by omega
          refine Set.mem_iUnion.mpr ⟨⟨jv, hi⟩, ?_⟩
          change x ∈ segment ℝ (V₁'[jv]'hi)
            (V₁'[(jv + 1) % V₁'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)))
          have hmod₁ : (jv + 1) % V₁'.length = jv + 1 := Nat.mod_eq_of_lt (by omega)
          have hmod₂ : (jv + 1) % V₂'.length = jv + 1 := Nat.mod_eq_of_lt (by omega)
          have hv0 : V₁'[jv]'hi = V₂'[jv]'hjv := hIdxLeft jv hi hjv hj_lo
          have hv1 : V₁'[(jv + 1) % V₁'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)) =
              V₂'[(jv + 1) % V₂'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hjv)) := by
            simp only [hmod₁, hmod₂]
            by_cases hj1 : jv + 1 < L₁.length
            · exact hIdxLeft (jv + 1) (by omega) (by omega) hj1
            · have hj_eq : jv + 1 = L₁.length := by omega
              simp only [hj_eq]
              exact (hIdxA₁ (by omega)).trans (hIdxA₂ (by omega)).symm
          rwa [hv0, hv1]
        · by_cases hj_eqA : jv = L₁.length
          · subst hj_eqA
            have hmod₂ : (L₁.length + 1) % V₂'.length = L₁.length + 1 := Nat.mod_eq_of_lt (by omega)
            have hv0 : V₂'[L₁.length]'hjv = A := hIdxA₂ hjv
            have hv1 : V₂'[(L₁.length + 1) % V₂'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hjv)) = C := by
              simp only [hmod₂]; exact hIdxC₂ (by omega)
            rw [hv0, hv1, segment_eq_image] at hjSeg
            rcases hjSeg with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
            by_cases hθ_half : θ ≤ 1 / 2
            · have hi : L₁.length < V₁'.length := by omega
              refine Set.mem_iUnion.mpr ⟨⟨L₁.length, hi⟩, ?_⟩
              change _ ∈ segment ℝ (V₁'[L₁.length]'hi)
                (V₁'[(L₁.length + 1) % V₁'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)))
              have hmod₁ : (L₁.length + 1) % V₁'.length = L₁.length + 1 := Nat.mod_eq_of_lt (by omega)
              have hu0 : V₁'[L₁.length]'hi = A := hIdxA₁ hi
              have hu1 : V₁'[(L₁.length + 1) % V₁'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)) = M := by
                simp only [hmod₁]; exact hIdxM₁ (by omega)
              rw [hu0, hu1, segment_eq_image]
              refine ⟨2 * θ, ⟨by linarith, by linarith⟩, ?_⟩
              rw [hM_eq]
              apply PiLp.ext; intro k
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
              ring
            · have hi : L₁.length + 1 < V₁'.length := by omega
              refine Set.mem_iUnion.mpr ⟨⟨L₁.length + 1, hi⟩, ?_⟩
              change _ ∈ segment ℝ (V₁'[L₁.length + 1]'hi)
                (V₁'[(L₁.length + 1 + 1) % V₁'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)))
              have hmod₁ : (L₁.length + 1 + 1) % V₁'.length = L₁.length + 2 :=
                Nat.mod_eq_of_lt (by omega)
              have hu0 : V₁'[L₁.length + 1]'hi = M := hIdxM₁ hi
              have hu1 : V₁'[(L₁.length + 1 + 1) % V₁'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)) = C := by
                simp only [hmod₁]; exact hIdxC₁ (by omega)
              rw [hu0, hu1, segment_eq_image]
              refine ⟨2 * θ - 1, ⟨by linarith, by linarith⟩, ?_⟩
              rw [hM_eq]
              apply PiLp.ext; intro k
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
              ring
          · have hj_ge : L₁.length + 1 ≤ jv := by omega
            have hi : jv + 1 < V₁'.length := by omega
            refine Set.mem_iUnion.mpr ⟨⟨jv + 1, hi⟩, ?_⟩
            change x ∈ segment ℝ (V₁'[jv + 1]'hi)
              (V₁'[(jv + 1 + 1) % V₁'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)))
            have hv0 : V₁'[jv + 1]'hi = V₂'[jv]'hjv := hTailGet jv hi hjv hj_ge
            have hv1 : V₁'[(jv + 1 + 1) % V₁'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)) =
                V₂'[(jv + 1) % V₂'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hjv)) := by
              by_cases hj_last : jv + 1 = V₂'.length
              · have hmod₁ : (jv + 1 + 1) % V₁'.length = 0 := by
                  have hi_last : jv + 1 + 1 = V₁'.length := by omega
                  rw [hi_last, Nat.mod_self]
                have hmod₂ : (jv + 1) % V₂'.length = 0 := by
                  rw [hj_last, Nat.mod_self]
                simp only [hmod₁, hmod₂]
                exact hIdxLeft 0 (by omega) (by omega) hL₁_len
              · have hj1_lt : jv + 1 < V₂'.length := by omega
                have hi1_lt : jv + 1 + 1 < V₁'.length := by omega
                simp only [Nat.mod_eq_of_lt hi1_lt, Nat.mod_eq_of_lt hj1_lt]
                exact hTailGet (jv + 1) hi1_lt hj1_lt (by omega)
            rwa [hv0, hv1]
      · intro x hx
        rw [hV₁_eq] at hx
        have hx' := hEdgeUnion_expand L₁ L₂ A M C hL₁_len hx
        rw [← hV₂_eq] at hx'
        rcases hx' with hL | hR
        · exact hL
        · exact hSeg_sub_V₂ (hHull_sub_seg hR)
    have hDisj₂ : Disjoint (plPolyImage (Q₂.map (scaleToR3 s))) env := by
      rw [hImgEq]; exact hDisj₁
    have hSubdiv : AvoidCollinearSubdiv (Q₂.map (scaleToR3 s))
        ((f10raApplyMove Q₂ (ia, qM)).map (scaleToR3 s)) :=
      ⟨L₁, A, C, L₂, hV₂_eq, by rw [← hM_eq]; exact hV₁_eq⟩
    exact ⟨hSimp₂, hImgEq, hDisj₂,
      ⟨hSimp₁, hSimp₂, hDisj₁, hDisj₂, Or.inr (Or.inr (Or.inr (Or.inl hSubdiv)))⟩⟩

  have hTake_snoc : ∀ {α : Type} (k : ℕ) (L : List α) (hk : k < L.length),
      L.take k ++ [L[k]'hk] = L.take (k + 1) := by
    intro α k
    induction k with
    | zero =>
      intro L hk
      rcases L with _ | ⟨v, vs⟩
      · simp at hk
      · simp
    | succ k ih =>
      intro L hk
      rcases L with _ | ⟨v, vs⟩
      · simp at hk
      · simp only [List.take_succ_cons, List.cons_append, List.getElem_cons_succ]
        congr 1
        exact ih vs (by simpa using hk)
  have hRot_eq_drop_take : ∀ {α : Type} (k : ℕ) (L : List α),
      k ≤ L.length → (f10raRot1^[k]) L = L.drop k ++ L.take k := by
    intro α k
    induction k with
    | zero =>
      intro L _; simp
    | succ k ih =>
      intro L hk
      rw [Function.iterate_succ_apply', ih L (by omega : k ≤ L.length)]
      have hk_lt : k < L.length := by omega
      have hd : L.drop k = L[k]'hk_lt :: L.drop (k + 1) := List.drop_eq_getElem_cons hk_lt
      rw [hd, List.cons_append]
      dsimp [f10raRot1]
      rw [List.append_assoc, hTake_snoc k L hk_lt]
  have hRot_map : ∀ {α β : Type} (f : α → β) (k : ℕ) (L : List α),
      ((f10raRot1^[k]) L).map f = (f10raRot1^[k]) (L.map f) := by
    intro α β f k
    induction k with
    | zero => intro L; rfl
    | succ k ih =>
      intro L
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih L]
      rcases (f10raRot1^[k]) L with _ | ⟨v, vs⟩ <;> simp [f10raRot1]
  have hStepRot1 : ∀ (env : Set R3) (V : List R3),
      IsSimplePoly V → Disjoint (plPolyImage V) env →
      IsSimplePoly (f10raRot1 V) ∧
      plPolyImage (f10raRot1 V) = plPolyImage V ∧
      Disjoint (plPolyImage (f10raRot1 V)) env ∧
      AvoidPLStep env V (f10raRot1 V) := by
    intro env V hSimp hDisj
    rcases V with _ | ⟨v, vs⟩
    · have h3 := hSimp.1; simp at h3
    · have h1 : 1 ≤ (v :: vs).length := by simp
      have hCyc := (pl_cyclic_and_reverse_delta_equiv (v :: vs) hSimp).2 1 h1
      have hSimp' : IsSimplePoly (f10raRot1 (v :: vs)) := hCyc.2.2.1
      have hImg' : plPolyImage (f10raRot1 (v :: vs)) = plPolyImage (v :: vs) := hCyc.2.2.2.1
      have hDisj' : Disjoint (plPolyImage (f10raRot1 (v :: vs))) env := by
        rw [hImg']; exact hDisj
      exact ⟨hSimp', hImg', hDisj', ⟨hSimp, hSimp', hDisj, hDisj', Or.inl ⟨v, vs, rfl, rfl⟩⟩⟩
  have hRotIter : ∀ (env : Set R3) (k : ℕ) (V : List R3),
      IsSimplePoly V → Disjoint (plPolyImage V) env →
      IsSimplePoly ((f10raRot1^[k]) V) ∧
      plPolyImage ((f10raRot1^[k]) V) = plPolyImage V ∧
      Disjoint (plPolyImage ((f10raRot1^[k]) V)) env ∧
      Relation.ReflTransGen (AvoidPLStep env) V ((f10raRot1^[k]) V) := by
    intro env k
    induction k with
    | zero =>
      intro V hSimp hDisj
      exact ⟨hSimp, rfl, hDisj, Relation.ReflTransGen.refl⟩
    | succ k ih =>
      intro V hSimp hDisj
      obtain ⟨hSimp_k, hImg_k, hDisj_k, hChain_k⟩ := ih V hSimp hDisj
      obtain ⟨hSimp_s, hImg_s, hDisj_s, hStep_s⟩ := hStepRot1 env ((f10raRot1^[k]) V) hSimp_k hDisj_k
      rw [Function.iterate_succ_apply']
      exact ⟨hSimp_s, hImg_s.trans hImg_k, hDisj_s, Relation.ReflTransGen.tail hChain_k hStep_s⟩

  
  
  
  have hSimp_Bvt : IsSimplePoly frame10BlueVtVerts := hMiter.1
  have hValid_Bvt : ValidRoundingRadius frame10BlueVtVerts (1 / 65536 : ℝ) := hMiter.2.1
  have hSimp_g12_poly : IsSimplePoly g12CleanVerts := by
    rw [← hVerts_g12]
    exact ⟨P_g12.three_le, fun s hs t ht heq => hSimp_g12 s t hs ht heq⟩
  have hEnvDisj_iff : ∀ (V : List R3) (ε : ℝ) (S : Set R3),
      Disjoint (polyRoundEnv V ε) S ↔
        Disjoint (plPolyImage V) S ∧ ∀ k : Fin V.length, Disjoint (cornerTri V ε k) S := by
    intro V ε S
    unfold polyRoundEnv
    rw [Set.disjoint_union_left, Set.disjoint_iUnion_left]
  have hPolyDisj_of_edges : ∀ (s : ℝ) (Q : List (ℤ × ℤ × ℤ)) (S : Set R3),
      3 ≤ Q.length →
      (∀ i : Fin Q.length, Disjoint (listHull s (f10raEdgePts Q i.val)) S) →
      Disjoint (plPolyImage (Q.map (scaleToR3 s))) S := by
    intro s Q S hLen hAll
    have hLenV : 3 ≤ (Q.map (scaleToR3 s)).length := by simpa using hLen
    rw [(pl_curve_iff_segment_simple (Q.map (scaleToR3 s)) hLenV).1]
    unfold plEdgeUnion
    refine Set.disjoint_iUnion_left.mpr (fun i => ?_)
    have hiQ : i.val < Q.length := by simpa using i.isLt
    exact Disjoint.mono_left (hEdge_sub_hull s Q hLen i) (hAll ⟨i.val, hiQ⟩)
  have hMemPoly_edge : ∀ (Q : List (ℤ × ℤ × ℤ)), 3 ≤ Q.length →
      ∀ p ∈ plPolyImage (Q.map (scaleToR3 1024)),
      ∃ i < Q.length,
        p ∈ segment ℝ (q1024ToR3 (Q.getD i (0, 0, 0)))
          (q1024ToR3 (Q.getD ((i + 1) % Q.length) (0, 0, 0))) := by
    intro Q hLen p hp
    have hLenV : 3 ≤ (Q.map (scaleToR3 1024)).length := by simpa using hLen
    rw [(pl_curve_iff_segment_simple (Q.map (scaleToR3 1024)) hLenV).1] at hp
    rcases Set.mem_iUnion.mp hp with ⟨i, hiSeg⟩
    have hiQ : i.val < Q.length := by simpa using i.isLt
    refine ⟨i.val, hiQ, ?_⟩
    change p ∈ segment ℝ ((Q.map (scaleToR3 1024))[i.val]'i.isLt)
      ((Q.map (scaleToR3 1024))[(i.val + 1) % (Q.map (scaleToR3 1024)).length]'(
        Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) at hiSeg
    have hmod : (i.val + 1) % (Q.map (scaleToR3 1024)).length = (i.val + 1) % Q.length :=
      congrArg ((i.val + 1) % ·) (List.length_map _)
    rw [hMapVert_getD, hMapVert_getD, hmod] at hiSeg
    rw [hQ1024_eq]
    exact hiSeg

  let env_obs_G : Set R3 := rbgTorus3 ∪ polyRoundEnv frame10BlueVtVerts (1 / 65536 : ℝ)
  have hStep4 :
      Disjoint (polyRoundEnv g12CleanVerts (1 / 65536 : ℝ)) env_obs_G ∧
      IsSimplePoly g12Ext5OutVerts ∧
      Disjoint (plPolyImage g12Ext5OutVerts) env_obs_G ∧
      Relation.ReflTransGen (AvoidPLStep env_obs_G) g12CleanVerts g12Ext5OutVerts ∧
      Relation.EqvGen PLDeltaStep g12CleanVerts g12Ext5OutVerts := by
    have hLenBvt_Q : frame10BlueVtQ4096.length = 28 := by decide
    have hBvt_eq4096 : frame10BlueVtVerts = frame10BlueVtQ4096.map (scaleToR3 4096) := by
      unfold frame10BlueVtVerts; rw [hQ4096_eq]
    have hLenBvt : frame10BlueVtVerts.length = 28 := by
      rw [hBvt_eq4096, List.length_map, hLenBvt_Q]
    have hLenG12_Q : g12CleanQ1024.length = 213 := by
      set_option maxRecDepth 200000 in decide
    have hG12_eq1024 : g12CleanVerts = g12CleanQ1024.map (scaleToR3 1024) := by
      unfold g12CleanVerts; rw [hQ1024_eq]
    have hLenG12 : g12CleanVerts.length = 213 := by
      rw [hG12_eq1024, List.length_map, hLenG12_Q]

    have hAvoidEnvG_sound : ∀ S : List (ℤ × ℤ × ℤ),
        (g12ep_avoidTorus28 S && f10raBvtAll28.all (fun B => f10raSepByBank g12ep_cov23 S B)) = true →
        Disjoint (listHull 268435456 S) env_obs_G := by
      intro S hChk
      rcases Bool.and_eq_true_iff.mp hChk with ⟨hTor, hBvtAll⟩
      refine Set.disjoint_union_right.mpr ⟨hAvoidTorus28_sound S hTor, ?_⟩
      unfold polyRoundEnv
      refine Set.disjoint_union_right.mpr ⟨?_, ?_⟩
      · rw [(pl_curve_iff_segment_simple frame10BlueVtVerts (by omega)).1]
        unfold plEdgeUnion
        refine Set.disjoint_iUnion_right.mpr (fun j => ?_)
        have hj28 : j.val < 28 := by omega
        have hMem : (f10raEdgePts frame10BlueVtQ4096 j.val).map (f10raScale 65536) ∈ f10raBvtAll28 :=
          List.mem_append.mpr (Or.inl (List.mem_map_of_mem (List.mem_range.mpr hj28)))
        have hSep := List.all_eq_true.mp hBvtAll _ hMem
        have hSub : segment ℝ (frame10BlueVtVerts[j.val]'j.isLt)
            (frame10BlueVtVerts[(j.val + 1) % frame10BlueVtVerts.length]'(
              Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) ⊆
            listHull 268435456 ((f10raEdgePts frame10BlueVtQ4096 j.val).map (f10raScale 65536)) := by
          rw [hEdgeSeg_congr hBvt_eq4096 j]
          exact (hEdge_sub_hull 4096 frame10BlueVtQ4096 (by omega) ⟨j.val, hBvt_eq4096 ▸ j.isLt⟩).trans
            (hLiftHull 4096 268435456 65536 (by norm_num) (by norm_num) _)
        exact Disjoint.mono_right hSub (hSepSound 268435456 (by norm_num) g12ep_cov23 S _ hSep)
      · refine Set.disjoint_iUnion_right.mpr (fun j => ?_)
        have hj28 : j.val < 28 := by omega
        have hMem : f10raCornerPts 65536 frame10BlueVtQ4096 j.val ∈ f10raBvtAll28 :=
          List.mem_append.mpr (Or.inr (List.mem_map_of_mem (List.mem_range.mpr hj28)))
        have hSep := List.all_eq_true.mp hBvtAll _ hMem
        have hEps_eq : (1 / 65536 : ℝ) = 1 / ((65536 : ℕ) : ℝ) := by norm_num
        have hSub0 : cornerTri (frame10BlueVtQ4096.map (scaleToR3 4096)) (1 / (65536 : ℕ))
            ⟨j.val, hBvt_eq4096 ▸ j.isLt⟩ ⊆
            listHull (4096 * (65536 : ℝ)) (f10raCornerPts 65536 frame10BlueVtQ4096 j.val) :=
          hCorner_sub_hull 4096 (by norm_num) 65536 (by omega) frame10BlueVtQ4096 (by omega) _
        have hSub : cornerTri frame10BlueVtVerts (1 / 65536 : ℝ) j ⊆
            listHull 268435456 (f10raCornerPts 65536 frame10BlueVtQ4096 j.val) := by
          rw [hCornerTri_congr hBvt_eq4096 hEps_eq j]
          norm_num at hSub0 ⊢; exact hSub0
        exact Disjoint.mono_right hSub (hSepSound 268435456 (by norm_num) g12ep_cov23 S _ hSep)

    have hAvoidG12_edges_cert :
        (((List.range 213).map (fun i => (f10raEdgePts g12CleanQ1024 i).map (f10raScale 262144))).all
          (fun S => g12ep_avoidTorus28 S && f10raBvtAll28.all (fun B => f10raSepByBank g12ep_cov23 S B))) = true := by
      set_option maxRecDepth 200000 in decide
    have hAvoidG12_corners_cert :
        (((List.range 213).map (fun k => (f10raCornerPts 65536 g12CleanQ1024 k).map (f10raScale 4))).all
          (fun S => g12ep_avoidTorus28 S && f10raBvtAll28.all (fun B => f10raSepByBank g12ep_cov23 S B))) = true := by
      set_option maxRecDepth 200000 in decide

    have hDisjG12_poly : Disjoint (plPolyImage g12CleanVerts) env_obs_G := by
      rw [hG12_eq1024]
      refine hPolyDisj_of_edges 1024 g12CleanQ1024 env_obs_G (by omega) (fun i => ?_)
      have hi213 : i.val < 213 := by omega
      have hRow := List.all_eq_true.mp hAvoidG12_edges_cert _
        (List.mem_map_of_mem (List.mem_range.mpr hi213))
      exact Disjoint.mono_left
        (hLiftHull 1024 268435456 262144 (by norm_num) (by norm_num) _)
        (hAvoidEnvG_sound _ hRow)
    have hDisjG12_corners : ∀ k : Fin g12CleanVerts.length,
        Disjoint (cornerTri g12CleanVerts (1 / 65536 : ℝ) k) env_obs_G := by
      intro k
      have hk213 : k.val < 213 := by omega
      have hRow := List.all_eq_true.mp hAvoidG12_corners_cert _
        (List.mem_map_of_mem (List.mem_range.mpr hk213))
      have hEps_eq : (1 / 65536 : ℝ) = 1 / ((65536 : ℕ) : ℝ) := by norm_num
      have hSub0 : cornerTri (g12CleanQ1024.map (scaleToR3 1024)) (1 / (65536 : ℕ))
          ⟨k.val, hG12_eq1024 ▸ k.isLt⟩ ⊆
          listHull (1024 * (65536 : ℝ)) (f10raCornerPts 65536 g12CleanQ1024 k.val) :=
        hCorner_sub_hull 1024 (by norm_num) 65536 (by omega) g12CleanQ1024 (by omega) _
      have hSub : cornerTri g12CleanVerts (1 / 65536 : ℝ) k ⊆
          listHull 268435456 ((f10raCornerPts 65536 g12CleanQ1024 k.val).map (f10raScale 4)) := by
        rw [hCornerTri_congr hG12_eq1024 hEps_eq k]
        exact hSub0.trans (hLiftHull (1024 * ((65536 : ℕ) : ℝ)) 268435456 4 (by norm_num) (by norm_num) _)
      exact Disjoint.mono_left hSub (hAvoidEnvG_sound _ hRow)
    have hDisjG12_env : Disjoint (polyRoundEnv g12CleanVerts (1 / 65536 : ℝ)) env_obs_G :=
      (hEnvDisj_iff g12CleanVerts (1 / 65536 : ℝ) env_obs_G).mpr ⟨hDisjG12_poly, hDisjG12_corners⟩

    have hFoldG_sound : ∀ (mvs : List (ℕ × (ℤ × ℤ × ℤ))) (Q₀ : List (ℤ × ℤ × ℤ)) (ok₀ : Bool),
        (mvs.foldl (fun (acc : Bool × List (ℤ × ℤ × ℤ)) mv =>
          (acc.1 && g12ep_certifyMoveG acc.2 mv, f10raApplyMove acc.2 mv)) (ok₀, Q₀)).1 = true →
        IsSimplePoly (Q₀.map (scaleToR3 1024)) →
        Disjoint (plPolyImage (Q₀.map (scaleToR3 1024))) env_obs_G →
        IsSimplePoly ((mvs.foldl f10raApplyMove Q₀).map (scaleToR3 1024)) ∧
        Disjoint (plPolyImage ((mvs.foldl f10raApplyMove Q₀).map (scaleToR3 1024))) env_obs_G ∧
        Relation.ReflTransGen (AvoidPLStep env_obs_G)
          (Q₀.map (scaleToR3 1024)) ((mvs.foldl f10raApplyMove Q₀).map (scaleToR3 1024)) ∧
        Relation.EqvGen PLDeltaStep
          (Q₀.map (scaleToR3 1024)) ((mvs.foldl f10raApplyMove Q₀).map (scaleToR3 1024)) := by
      intro mvs
      induction mvs with
      | nil =>
        intro Q₀ _ _ hSimp₀ hDisj₀
        exact ⟨hSimp₀, hDisj₀, Relation.ReflTransGen.refl, Relation.EqvGen.refl _⟩
      | cons mv rest ih =>
        intro Q₀ ok₀ hFold hSimp₀ hDisj₀
        dsimp [List.foldl] at hFold ⊢
        have hFirstTrue : (ok₀ && g12ep_certifyMoveG Q₀ mv) = true := by
          by_contra hFalse
          have hEqF : (ok₀ && g12ep_certifyMoveG Q₀ mv) = false := Bool.eq_false_iff.mpr hFalse
          rw [hEqF] at hFold
          have hAllFalse : ∀ (ms : List (ℕ × (ℤ × ℤ × ℤ))) (Q : List (ℤ × ℤ × ℤ)),
              (ms.foldl (fun (acc : Bool × List (ℤ × ℤ × ℤ)) m =>
                (acc.1 && g12ep_certifyMoveG acc.2 m, f10raApplyMove acc.2 m)) (false, Q)).1 = false := by
            intro ms
            induction ms with
            | nil => intro _; rfl
            | cons m ms' ih' => intro Q; exact ih' (f10raApplyMove Q m)
          rw [hAllFalse] at hFold
          cases hFold
        have hCertG : g12ep_certifyMoveG Q₀ mv = true := (Bool.and_eq_true_iff.mp hFirstTrue).2
        dsimp [g12ep_certifyMoveG] at hCertG
        rcases Bool.and_eq_true_iff.mp hCertG with ⟨hGeom, hObsB⟩
        let qA := Q₀.getD mv.1 (0, 0, 0)
        let qB := mv.2
        let qC := Q₀.getD (mv.1 + 1) (0, 0, 0)
        have hTriSub : convexHull ℝ ({scaleToR3 1024 qA, scaleToR3 1024 qB, scaleToR3 1024 qC} : Set R3) ⊆
            listHull 268435456 [f10raScale 262144 qA, f10raScale 262144 qB, f10raScale 262144 qC] := by
          have hSub0 : convexHull ℝ ({scaleToR3 1024 qA, scaleToR3 1024 qB, scaleToR3 1024 qC} : Set R3) ⊆
              listHull 1024 [qA, qB, qC] := by
            apply convexHull_mono
            rintro x (rfl | rfl | rfl) <;> exact ⟨_, by simp, rfl⟩
          exact hSub0.trans (hLiftHull 1024 268435456 262144 (by norm_num) (by norm_num) [qA, qB, qC])
        have hTriAvoid :
            Disjoint (convexHull ℝ ({scaleToR3 1024 qA, scaleToR3 1024 qB, scaleToR3 1024 qC} : Set R3))
              env_obs_G :=
          Disjoint.mono_left hTriSub (hAvoidEnvG_sound _ hObsB)
        obtain ⟨hSimp₁, _, hDisj₁, hStep, hDelta⟩ :=
          hCertGeomMove_sound 1024 (by norm_num) env_obs_G Q₀ mv hSimp₀ hDisj₀ hGeom hTriAvoid
        obtain ⟨hSimpEnd, hDisjEnd, hRestChain, hRestEqv⟩ :=
          ih (f10raApplyMove Q₀ mv) _ hFold hSimp₁ hDisj₁
        exact ⟨hSimpEnd, hDisjEnd,
          Relation.ReflTransGen.head hStep hRestChain,
          Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hDelta) hRestEqv⟩

    have hMovesG10_cert :
        (g12ep_mvsG10.foldl (fun (acc : Bool × List (ℤ × ℤ × ℤ)) mv =>
          (acc.1 && g12ep_certifyMoveG acc.2 mv, f10raApplyMove acc.2 mv))
          (true, g12CleanQ1024)).1 = true := by
      set_option maxRecDepth 200000 in decide
    have hMovesG10_end : g12ep_mvsG10.foldl f10raApplyMove g12CleanQ1024 = g12Ext5OutQ1024 := by
      set_option maxRecDepth 200000 in decide
    have hG5out_eq1024 : g12Ext5OutVerts = g12Ext5OutQ1024.map (scaleToR3 1024) := by
      unfold g12Ext5OutVerts; rw [hQ1024_eq]
    obtain ⟨hSimp_end, hDisj_end, hChain_end, hEqv_end⟩ :=
      hFoldG_sound g12ep_mvsG10 g12CleanQ1024 true hMovesG10_cert
        (by rwa [← hG12_eq1024]) (by rwa [← hG12_eq1024])
    rw [hMovesG10_end, ← hG12_eq1024, ← hG5out_eq1024] at hChain_end hEqv_end
    rw [hMovesG10_end, ← hG5out_eq1024] at hSimp_end hDisj_end
    exact ⟨hDisjG12_env, hSimp_end, hDisj_end, hChain_end, hEqv_end⟩
  rcases hStep4 with ⟨hDisj_g12_env, hSimp_5out_poly, hDisj_5out_obs, hChain_G_obs, hEqv_g12_5out⟩

  
  
  
  
  have hStep5 :
      Disjoint (polyRoundEnv frame10BlueVtVerts (1 / 65536 : ℝ)) rbgTorus3 ∧
      Disjoint g12ep_bSlabTrisUnion rbgTorus3 ∧
      Disjoint (plPolyImage g12Ext5OutVerts) g12ep_bSlabTrisUnion ∧
      IsSimplePoly bDetVerts ∧
      plPolyImage bDetVerts ⊆ plPolyImage frame10BlueVtVerts ∪ g12ep_bSlabTrisUnion ∧
      (∀ avoid_extra : Set R3,
        Disjoint (plPolyImage frame10BlueVtVerts) avoid_extra →
        Disjoint g12ep_bSlabTrisUnion avoid_extra →
        Relation.ReflTransGen (AvoidPLStep (rbgTorus3 ∪ avoid_extra))
          frame10BlueVtVerts bDetVerts) := by
    have hLenBvt_Q : frame10BlueVtQ4096.length = 28 := by decide
    have hBvt_eq4096 : frame10BlueVtVerts = frame10BlueVtQ4096.map (scaleToR3 4096) := by
      unfold frame10BlueVtVerts; rw [hQ4096_eq]
    have hLenBvt : frame10BlueVtVerts.length = 28 := by
      rw [hBvt_eq4096, List.length_map, hLenBvt_Q]
    have hLen5out_Q : g12Ext5OutQ1024.length = 223 := by
      set_option maxRecDepth 200000 in decide
    have hG5out_eq1024 : g12Ext5OutVerts = g12Ext5OutQ1024.map (scaleToR3 1024) := by
      unfold g12Ext5OutVerts; rw [hQ1024_eq]
    have hLen5out : g12Ext5OutVerts.length = 223 := by
      rw [hG5out_eq1024, List.length_map, hLen5out_Q]

    have hBvt_tor_cert : (f10raBvtAll28.all g12ep_avoidTorus28) = true := by decide
    have hDisj_Bvt_tor_env : Disjoint (polyRoundEnv frame10BlueVtVerts (1 / 65536 : ℝ)) rbgTorus3 := by
      rw [hEnvDisj_iff]
      constructor
      · rw [(pl_curve_iff_segment_simple frame10BlueVtVerts (by omega)).1]
        unfold plEdgeUnion
        refine Set.disjoint_iUnion_left.mpr (fun j => ?_)
        have hj28 : j.val < 28 := by omega
        have hMem : (f10raEdgePts frame10BlueVtQ4096 j.val).map (f10raScale 65536) ∈ f10raBvtAll28 :=
          List.mem_append.mpr (Or.inl (List.mem_map_of_mem (List.mem_range.mpr hj28)))
        have hTor := List.all_eq_true.mp hBvt_tor_cert _ hMem
        have hSub : segment ℝ (frame10BlueVtVerts[j.val]'j.isLt)
            (frame10BlueVtVerts[(j.val + 1) % frame10BlueVtVerts.length]'(
              Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) ⊆
            listHull 268435456 ((f10raEdgePts frame10BlueVtQ4096 j.val).map (f10raScale 65536)) := by
          rw [hEdgeSeg_congr hBvt_eq4096 j]
          exact (hEdge_sub_hull 4096 frame10BlueVtQ4096 (by omega) ⟨j.val, hBvt_eq4096 ▸ j.isLt⟩).trans
            (hLiftHull 4096 268435456 65536 (by norm_num) (by norm_num) _)
        exact Disjoint.mono_left hSub (hAvoidTorus28_sound _ hTor)
      · intro j
        have hj28 : j.val < 28 := by omega
        have hMem : f10raCornerPts 65536 frame10BlueVtQ4096 j.val ∈ f10raBvtAll28 :=
          List.mem_append.mpr (Or.inr (List.mem_map_of_mem (List.mem_range.mpr hj28)))
        have hTor := List.all_eq_true.mp hBvt_tor_cert _ hMem
        have hEps_eq : (1 / 65536 : ℝ) = 1 / ((65536 : ℕ) : ℝ) := by norm_num
        have hSub0 : cornerTri (frame10BlueVtQ4096.map (scaleToR3 4096)) (1 / (65536 : ℕ))
            ⟨j.val, hBvt_eq4096 ▸ j.isLt⟩ ⊆
            listHull (4096 * (65536 : ℝ)) (f10raCornerPts 65536 frame10BlueVtQ4096 j.val) :=
          hCorner_sub_hull 4096 (by norm_num) 65536 (by omega) frame10BlueVtQ4096 (by omega) _
        have hSub : cornerTri frame10BlueVtVerts (1 / 65536 : ℝ) j ⊆
            listHull 268435456 (f10raCornerPts 65536 frame10BlueVtQ4096 j.val) := by
          rw [hCornerTri_congr hBvt_eq4096 hEps_eq j]
          norm_num at hSub0 ⊢; exact hSub0
        exact Disjoint.mono_left hSub (hAvoidTorus28_sound _ hTor)

    have hTri3_sub_hull1024 : ∀ qA qB qC : ℤ × ℤ × ℤ,
        convexHull ℝ ({q1024ToR3 qA, q1024ToR3 qB, q1024ToR3 qC} : Set R3) ⊆
          listHull 1024 [qA, qB, qC] := by
      intro qA qB qC
      rw [hQ1024_eq]
      apply convexHull_mono
      rintro x (rfl | rfl | rfl) <;> exact ⟨_, by simp, rfl⟩

    have hSlab_tor_cert :
        ((g12ep_bSlabPts1024.map (fun T => T.map (f10raScale 262144))).all g12ep_avoidTorus28) = true := by
      decide
    have hSlabTri_tor : ∀ qA qB qC : ℤ × ℤ × ℤ,
        [qA, qB, qC] ∈ g12ep_bSlabPts1024 →
        Disjoint (convexHull ℝ ({q1024ToR3 qA, q1024ToR3 qB, q1024ToR3 qC} : Set R3)) rbgTorus3 := by
      intro qA qB qC hMem
      have hMem28 : [qA, qB, qC].map (f10raScale 262144) ∈
          g12ep_bSlabPts1024.map (fun T => T.map (f10raScale 262144)) :=
        List.mem_map_of_mem hMem
      have hTor := List.all_eq_true.mp hSlab_tor_cert _ hMem28
      have hSub := (hTri3_sub_hull1024 qA qB qC).trans
        (hLiftHull 1024 268435456 262144 (by norm_num) (by norm_num) [qA, qB, qC])
      exact Disjoint.mono_left hSub (hAvoidTorus28_sound _ hTor)
    have hDisj_slab_tor : Disjoint g12ep_bSlabTrisUnion rbgTorus3 := by
      unfold g12ep_bSlabTrisUnion
      refine Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
      · exact hSlabTri_tor _ _ _ (by simp [g12ep_bSlabPts1024])
      · exact hSlabTri_tor _ _ _ (by simp [g12ep_bSlabPts1024])
      · exact hSlabTri_tor _ _ _ (by simp [g12ep_bSlabPts1024])
      · exact hSlabTri_tor _ _ _ (by simp [g12ep_bSlabPts1024])

    have hCross5out_slab_cert :
        (((List.range 223).map (fun i => f10raEdgePts g12Ext5OutQ1024 i)).all
          (fun e => g12ep_bSlabPts1024.all (fun T => f10raSepByBank g12ep_cov23 e T))) = true := by
      set_option maxRecDepth 200000 in decide
    have hDisj_5out_slab : Disjoint (plPolyImage g12Ext5OutVerts) g12ep_bSlabTrisUnion := by
      rw [hG5out_eq1024]
      refine hPolyDisj_of_edges 1024 g12Ext5OutQ1024 g12ep_bSlabTrisUnion (by omega) (fun i => ?_)
      have hi223 : i.val < 223 := by omega
      have hRow := List.all_eq_true.mp hCross5out_slab_cert _
        (List.mem_map_of_mem (List.mem_range.mpr hi223))
      have hOne : ∀ qA qB qC : ℤ × ℤ × ℤ, [qA, qB, qC] ∈ g12ep_bSlabPts1024 →
          Disjoint (listHull 1024 (f10raEdgePts g12Ext5OutQ1024 i.val))
            (convexHull ℝ ({q1024ToR3 qA, q1024ToR3 qB, q1024ToR3 qC} : Set R3)) := by
        intro qA qB qC hMem
        have hSep := List.all_eq_true.mp hRow _ hMem
        exact Disjoint.mono_right (hTri3_sub_hull1024 qA qB qC)
          (hSepSound 1024 (by norm_num) g12ep_cov23 _ _ hSep)
      unfold g12ep_bSlabTrisUnion
      exact Set.disjoint_union_right.mpr
        ⟨Set.disjoint_union_right.mpr
          ⟨Set.disjoint_union_right.mpr
            ⟨hOne _ _ _ (by simp [g12ep_bSlabPts1024]),
             hOne _ _ _ (by simp [g12ep_bSlabPts1024])⟩,
           hOne _ _ _ (by simp [g12ep_bSlabPts1024])⟩,
         hOne _ _ _ (by simp [g12ep_bSlabPts1024])⟩

    have hChain_B_gen : ∀ avoid_extra : Set R3,
        Disjoint (plPolyImage frame10BlueVtVerts) avoid_extra →
        Disjoint g12ep_bSlabTrisUnion avoid_extra →
        IsSimplePoly bDetVerts ∧
        plPolyImage bDetVerts ⊆ plPolyImage frame10BlueVtVerts ∪ g12ep_bSlabTrisUnion ∧
        Relation.ReflTransGen (AvoidPLStep (rbgTorus3 ∪ avoid_extra))
          frame10BlueVtVerts bDetVerts := by
      intro avoid_extra hDisjB_ext hDisjSlab_ext
      let envB : Set R3 := rbgTorus3 ∪ avoid_extra
      have hDisj_Bvt_tor_poly : Disjoint (plPolyImage frame10BlueVtVerts) rbgTorus3 :=
        ((hEnvDisj_iff frame10BlueVtVerts (1 / 65536 : ℝ) rbgTorus3).mp hDisj_Bvt_tor_env).1
      have hDisj_Bvt_envB : Disjoint (plPolyImage frame10BlueVtVerts) envB :=
        Set.disjoint_union_right.mpr ⟨hDisj_Bvt_tor_poly, hDisjB_ext⟩
      have hDisj_slab_envB : Disjoint g12ep_bSlabTrisUnion envB :=
        Set.disjoint_union_right.mpr ⟨hDisj_slab_tor, hDisjSlab_ext⟩

      have hRot24_len : 24 ≤ frame10BlueVtQ4096.length := by decide
      obtain ⟨hSimp_rot24_raw, hImg_rot24_raw, hDisj_rot24_raw, hChain_rot24_raw⟩ :=
        hRotIter envB 24 frame10BlueVtVerts hSimp_Bvt hDisj_Bvt_envB
      have hRot24_eq : (f10raRot1^[24]) frame10BlueVtVerts = g12ep_QB_28_rot.map (scaleToR3 4096) := by
        unfold frame10BlueVtVerts
        rw [hQ4096_eq, ← hRot_map (scaleToR3 4096) 24 frame10BlueVtQ4096,
          hRot_eq_drop_take 24 frame10BlueVtQ4096 hRot24_len]
        rfl
      have hSimp_rot24 : IsSimplePoly (g12ep_QB_28_rot.map (scaleToR3 4096)) := by
        rwa [← hRot24_eq]
      have hImg_rot24 : plPolyImage (g12ep_QB_28_rot.map (scaleToR3 4096)) = plPolyImage frame10BlueVtVerts := by
        rwa [← hRot24_eq]
      have hDisj_rot24 : Disjoint (plPolyImage (g12ep_QB_28_rot.map (scaleToR3 4096))) envB := by
        rwa [← hRot24_eq]
      have hChain_rot24 :
          Relation.ReflTransGen (AvoidPLStep envB)
            frame10BlueVtVerts (g12ep_QB_28_rot.map (scaleToR3 4096)) := by
        rwa [← hRot24_eq]

      have hMid1_facts :
          f10raApplyMove g12ep_QB_27 (2, (-2473, -892, -320)) = g12ep_QB_28_rot ∧
          (1 ≤ 2 ∧ 2 + 1 < g12ep_QB_27.length) ∧
          f10raScale 2 (-2473, -892, -320) =
            f10raAdd (g12ep_QB_27.getD 2 (0, 0, 0)) (g12ep_QB_27.getD 3 (0, 0, 0)) ∧
          g12ep_checkSimple g12ep_QB_27 = true := by decide
      obtain ⟨hSimp_27, hImg_27, hDisj_27, hStep_27⟩ :=
        hStepContractMid 4096 (by norm_num) envB g12ep_QB_27 2 (-2473, -892, -320)
          (by rw [hMid1_facts.1]; exact hSimp_rot24)
          (by rw [hMid1_facts.1]; exact hDisj_rot24)
          hMid1_facts.2.1.1 hMid1_facts.2.1.2 hMid1_facts.2.2.1 hMid1_facts.2.2.2
      rw [hMid1_facts.1] at hImg_27 hStep_27

      have hMid2_facts :
          f10raApplyMove g12ep_QB_26 (3, (-2467, -900, 320)) = g12ep_QB_27 ∧
          (1 ≤ 3 ∧ 3 + 1 < g12ep_QB_26.length) ∧
          f10raScale 2 (-2467, -900, 320) =
            f10raAdd (g12ep_QB_26.getD 3 (0, 0, 0)) (g12ep_QB_26.getD 4 (0, 0, 0)) ∧
          g12ep_checkSimple g12ep_QB_26 = true := by decide
      obtain ⟨hSimp_26, hImg_26, hDisj_26, hStep_26⟩ :=
        hStepContractMid 4096 (by norm_num) envB g12ep_QB_26 3 (-2467, -900, 320)
          (by rw [hMid2_facts.1]; exact hSimp_27)
          (by rw [hMid2_facts.1]; exact hDisj_27)
          hMid2_facts.2.1.1 hMid2_facts.2.1.2 hMid2_facts.2.2.1 hMid2_facts.2.2.2
      rw [hMid2_facts.1] at hImg_26 hStep_26

      have hMid3_facts :
          f10raApplyMove g12ep_QB_25 (2, (-2470, -896, 0)) = g12ep_QB_26 ∧
          (1 ≤ 2 ∧ 2 + 1 < g12ep_QB_25.length) ∧
          f10raScale 2 (-2470, -896, 0) =
            f10raAdd (g12ep_QB_25.getD 2 (0, 0, 0)) (g12ep_QB_25.getD 3 (0, 0, 0)) ∧
          g12ep_checkSimple g12ep_QB_25 = true := by decide
      obtain ⟨hSimp_25_raw, hImg_25_raw, hDisj_25_raw, hStep_25_raw⟩ :=
        hStepContractMid 4096 (by norm_num) envB g12ep_QB_25 2 (-2470, -896, 0)
          (by rw [hMid3_facts.1]; exact hSimp_26)
          (by rw [hMid3_facts.1]; exact hDisj_26)
          hMid3_facts.2.1.1 hMid3_facts.2.1.2 hMid3_facts.2.2.1 hMid3_facts.2.2.2
      rw [hMid3_facts.1] at hImg_25_raw hStep_25_raw

      have hQB25_eq_b25 : g12ep_QB_25 = b25Q1024.map (f10raScale 4) := by decide
      have hFn_scale4 : (scaleToR3 4096 ∘ f10raScale 4) = scaleToR3 1024 := by
        funext q
        have h := hScale_mul 1024 4 (by norm_num) q
        norm_num at h
        exact h.symm
      have hMap_scale4 : ∀ L : List (ℤ × ℤ × ℤ),
          (L.map (f10raScale 4)).map (scaleToR3 4096) = L.map (scaleToR3 1024) := by
        intro L
        rw [List.map_map, hFn_scale4]
      have hB25_verts_eq : g12ep_QB_25.map (scaleToR3 4096) = b25Q1024.map (scaleToR3 1024) := by
        rw [hQB25_eq_b25, hMap_scale4]
      have hSimp_b25 : IsSimplePoly (b25Q1024.map (scaleToR3 1024)) := by
        rwa [← hB25_verts_eq]
      have hImg_b25 : plPolyImage (b25Q1024.map (scaleToR3 1024)) = plPolyImage frame10BlueVtVerts := by
        rw [← hB25_verts_eq, hImg_25_raw, hImg_26, hImg_27, hImg_rot24]
      have hDisj_b25 : Disjoint (plPolyImage (b25Q1024.map (scaleToR3 1024))) envB := by
        rwa [← hB25_verts_eq]
      have hChain_to_b25 :
          Relation.ReflTransGen (AvoidPLStep envB)
            frame10BlueVtVerts (b25Q1024.map (scaleToR3 1024)) := by
        rw [← hB25_verts_eq]
        exact ((hChain_rot24.tail hStep_27).tail hStep_26).tail hStep_25_raw

      
      have hDet1_cert :
          g12ep_certifyGeomMove b25Q1024 (2, (-618, -223, -108)) = true ∧
          b25Q1024.getD 2 (0, 0, 0) = (-619, -222, -160) ∧
          b25Q1024.getD 3 (0, 0, 0) = (-616, -226, 160) := by decide
      have hSub_T1 :
          convexHull ℝ ({scaleToR3 1024 (b25Q1024.getD 2 (0, 0, 0)),
                         scaleToR3 1024 (-618, -223, -108),
                         scaleToR3 1024 (b25Q1024.getD 3 (0, 0, 0))} : Set R3) ⊆
            g12ep_bSlabTrisUnion := by
        rw [hDet1_cert.2.1, hDet1_cert.2.2, ← hQ1024_eq]
        intro x hx; exact Or.inl (Or.inl (Or.inl hx))
      obtain ⟨hSimp_d1, hSubImg_d1, hDisj_d1, hStep_d1, _⟩ :=
        hCertGeomMove_sound 1024 (by norm_num) envB b25Q1024 (2, (-618, -223, -108))
          hSimp_b25 hDisj_b25 hDet1_cert.1 (Disjoint.mono_left hSub_T1 hDisj_slab_envB)

      have hDet2_cert :
          g12ep_certifyGeomMove g12ep_QB_det1 (3, (-617, -225, 108)) = true ∧
          g12ep_QB_det1.getD 3 (0, 0, 0) = (-618, -223, -108) ∧
          g12ep_QB_det1.getD 4 (0, 0, 0) = (-616, -226, 160) := by decide
      have hSub_T2 :
          convexHull ℝ ({scaleToR3 1024 (g12ep_QB_det1.getD 3 (0, 0, 0)),
                         scaleToR3 1024 (-617, -225, 108),
                         scaleToR3 1024 (g12ep_QB_det1.getD 4 (0, 0, 0))} : Set R3) ⊆
            g12ep_bSlabTrisUnion := by
        rw [hDet2_cert.2.1, hDet2_cert.2.2, ← hQ1024_eq]
        intro x hx; exact Or.inl (Or.inl (Or.inr hx))
      obtain ⟨hSimp_d2, hSubImg_d2, hDisj_d2, hStep_d2, _⟩ :=
        hCertGeomMove_sound 1024 (by norm_num) envB g12ep_QB_det1 (3, (-617, -225, 108))
          hSimp_d1 hDisj_d1 hDet2_cert.1 (Disjoint.mono_left hSub_T2 hDisj_slab_envB)

      have hDet3_cert :
          g12ep_certifyGeomMove g12ep_QB_det2 (3, (300, 300, -108)) = true ∧
          g12ep_QB_det2.getD 3 (0, 0, 0) = (-618, -223, -108) ∧
          g12ep_QB_det2.getD 4 (0, 0, 0) = (-617, -225, 108) := by decide
      have hSub_T3 :
          convexHull ℝ ({scaleToR3 1024 (g12ep_QB_det2.getD 3 (0, 0, 0)),
                         scaleToR3 1024 (300, 300, -108),
                         scaleToR3 1024 (g12ep_QB_det2.getD 4 (0, 0, 0))} : Set R3) ⊆
            g12ep_bSlabTrisUnion := by
        rw [hDet3_cert.2.1, hDet3_cert.2.2, ← hQ1024_eq]
        intro x hx; exact Or.inl (Or.inr hx)
      obtain ⟨hSimp_d3, hSubImg_d3, hDisj_d3, hStep_d3, _⟩ :=
        hCertGeomMove_sound 1024 (by norm_num) envB g12ep_QB_det2 (3, (300, 300, -108))
          hSimp_d2 hDisj_d2 hDet3_cert.1 (Disjoint.mono_left hSub_T3 hDisj_slab_envB)

      have hDet4_cert :
          g12ep_certifyGeomMove g12ep_QB_det3 (4, (300, 300, 108)) = true ∧
          g12ep_QB_det3.getD 4 (0, 0, 0) = (300, 300, -108) ∧
          g12ep_QB_det3.getD 5 (0, 0, 0) = (-617, -225, 108) ∧
          g12ep_QB_det4 = bDetQ1024 := by decide
      have hSub_T4 :
          convexHull ℝ ({scaleToR3 1024 (g12ep_QB_det3.getD 4 (0, 0, 0)),
                         scaleToR3 1024 (300, 300, 108),
                         scaleToR3 1024 (g12ep_QB_det3.getD 5 (0, 0, 0))} : Set R3) ⊆
            g12ep_bSlabTrisUnion := by
        rw [hDet4_cert.2.1, hDet4_cert.2.2.1, ← hQ1024_eq]
        intro x hx; exact Or.inr hx
      obtain ⟨hSimp_d4, hSubImg_d4, _, hStep_d4, _⟩ :=
        hCertGeomMove_sound 1024 (by norm_num) envB g12ep_QB_det3 (4, (300, 300, 108))
          hSimp_d3 hDisj_d3 hDet4_cert.1 (Disjoint.mono_left hSub_T4 hDisj_slab_envB)

      have hBdet_verts_eq : g12ep_QB_det4.map (scaleToR3 1024) = bDetVerts := by
        change g12ep_QB_det4.map (scaleToR3 1024) = bDetQ1024.map q1024ToR3
        rw [hDet4_cert.2.2.2, hQ1024_eq]
      have hSimp_Bdet : IsSimplePoly bDetVerts := by
        rwa [← hBdet_verts_eq]
      have hImg_Bdet_sub :
          plPolyImage bDetVerts ⊆ plPolyImage frame10BlueVtVerts ∪ g12ep_bSlabTrisUnion := by
        rw [← hBdet_verts_eq, ← hImg_b25]
        intro x hx
        rcases hSubImg_d4 hx with hx3 | hT4
        · rcases hSubImg_d3 hx3 with hx2 | hT3
          · rcases hSubImg_d2 hx2 with hx1 | hT2
            · rcases hSubImg_d1 hx1 with hx0 | hT1
              · exact Or.inl hx0
              · exact Or.inr (hSub_T1 hT1)
            · exact Or.inr (hSub_T2 hT2)
          · exact Or.inr (hSub_T3 hT3)
        · exact Or.inr (hSub_T4 hT4)
      have hChain_total :
          Relation.ReflTransGen (AvoidPLStep envB) frame10BlueVtVerts bDetVerts := by
        rw [← hBdet_verts_eq]
        exact (((hChain_to_b25.tail hStep_d1).tail hStep_d2).tail hStep_d3).tail hStep_d4
      exact ⟨hSimp_Bdet, hImg_Bdet_sub, hChain_total⟩

    obtain ⟨hSimp_Bdet, hImg_Bdet_sub, _⟩ :=
      hChain_B_gen ∅ disjoint_bot_right disjoint_bot_right
    exact ⟨hDisj_Bvt_tor_env, hDisj_slab_tor, hDisj_5out_slab,
      hSimp_Bdet, hImg_Bdet_sub,
      fun avoid_extra h1 h2 => (hChain_B_gen avoid_extra h1 h2).2.2⟩
  rcases hStep5 with ⟨hDisj_Bvt_tor_env, hDisj_slab_tor, hDisj_5out_slab,
    hSimp_Bdet, hImg_Bdet_sub, hChain_B⟩

  
  
  
  have hInv : G5OutLiftInvariants (plPolyImage g12Ext5OutVerts) := by
    have hConv_lo : ∀ {θ c x y : ℝ}, 0 ≤ θ → θ ≤ 1 → c ≤ x → c ≤ y → c ≤ (1 - θ) * x + θ * y := by
      intro θ c x y h0 h1 hx hy
      have hL : 0 ≤ (1 - θ) * (x - c) := mul_nonneg (by linarith) (by linarith)
      have hR : 0 ≤ θ * (y - c) := mul_nonneg h0 (by linarith)
      linarith
    have hConv_hi : ∀ {θ c x y : ℝ}, 0 ≤ θ → θ ≤ 1 → x ≤ c → y ≤ c → (1 - θ) * x + θ * y ≤ c := by
      intro θ c x y h0 h1 hx hy
      have hL : 0 ≤ (1 - θ) * (c - x) := mul_nonneg (by linarith) (by linarith)
      have hR : 0 ≤ θ * (c - y) := mul_nonneg h0 (by linarith)
      linarith
    have hMul_pos_le : ∀ {d x y : ℝ}, 0 < d → d * x ≤ d * y → x ≤ y := by
      intro d x y hd h
      by_contra hlt
      have hpos : 0 < d * (x - y) := mul_pos hd (by linarith)
      linarith
    have hMul_pos_lt : ∀ {d x y : ℝ}, 0 < d → d * x < d * y → x < y := by
      intro d x y hd h
      by_contra hle
      have hxy : 0 ≤ x - y := sub_nonneg.mpr (not_lt.mp hle)
      have hnn : 0 ≤ d * (x - y) := mul_nonneg (le_of_lt hd) hxy
      rw [mul_sub] at hnn
      linarith

    have hEdgeInv_sound : ∀ (a b : ℤ × ℤ × ℤ), g12ep_checkEdge a b = true →
        ∀ p ∈ segment ℝ (q1024ToR3 a) (q1024ToR3 b),
          ((-416 / 1024 : ℝ) ≤ p 2 ∧ ∀ k : Fin 3, |p k| ≤ 2) ∧
          (p 2 ≤ (64 / 1024 : ℝ) →
            (1160 / 1024 : ℝ) ≤ max (|(westShearMap 1 p) 0|) (|(westShearMap 1 p) 1|)) ∧
          (p 1 = (300 / 1024 : ℝ) →
            (westShearMap 1 p) 0 < (-3300 / 1024 : ℝ) ∨
            (300 / 1024 : ℝ) < (westShearMap 1 p) 0 ∨
            ((-1299 / 1024 : ℝ) ≤ (westShearMap 1 p) 0 ∧
             (westShearMap 1 p) 0 ≤ (299 / 1024 : ℝ) ∧
             (128 / 1024 : ℝ) ≤ p 2)) := by
      intro a b hChk p hpSeg
      unfold g12ep_checkEdge at hChk
      rcases Bool.and_eq_true_iff.mp hChk with ⟨hC12, hC3⟩
      rcases Bool.and_eq_true_iff.mp hC12 with ⟨hC1, hC2⟩
      clear hChk hC12
      rw [segment_eq_image] at hpSeg
      rcases hpSeg with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      set X : ℝ := (1 - θ) * (a.1 : ℝ) + θ * (b.1 : ℝ)
      set Y : ℝ := (1 - θ) * (a.2.1 : ℝ) + θ * (b.2.1 : ℝ)
      set Z : ℝ := (1 - θ) * (a.2.2 : ℝ) + θ * (b.2.2 : ℝ)
      let pt : R3 := (1 - θ) • q1024ToR3 a + θ • q1024ToR3 b
      have hpt0 : pt 0 = X / 1024 := by
        simp only [pt, X, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, q1024ToR3, hMkR3_0]
        ring
      have hpt1 : pt 1 = Y / 1024 := by
        simp only [pt, Y, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, q1024ToR3, hMkR3_1]
        ring
      have hpt2 : pt 2 = Z / 1024 := by
        simp only [pt, Z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, q1024ToR3, hMkR3_2]
        ring
      have hw0 : (westShearMap 1 pt) 0 = (X - 3600 * westRampScalar (pt 2)) / 1024 := by
        unfold westShearMap
        rw [hMkR3_0, hpt0]
        ring
      have hw1 : (westShearMap 1 pt) 1 = Y / 1024 := by
        unfold westShearMap
        rw [hMkR3_1, hpt1]
      have hRamp_nn : 0 ≤ westRampScalar (pt 2) := le_max_left 0 _
      have hRamp_one : Z ≤ -108 → westRampScalar (pt 2) = 1 := by
        intro hZ
        unfold westRampScalar
        rw [hpt2]
        have h1 : (1 : ℝ) ≤ (-1024 * (Z / 1024) - 76) / 32 := by linarith
        rw [min_eq_left h1]
        norm_num
      have hRamp_zero : -76 ≤ Z → westRampScalar (pt 2) = 0 := by
        intro hZ
        unfold westRampScalar
        rw [hpt2]
        have h0 : (-1024 * (Z / 1024) - 76) / 32 ≤ 0 := by linarith
        exact max_eq_left (le_trans (min_le_right 1 _) h0)
      change ((-416 / 1024 : ℝ) ≤ pt 2 ∧ ∀ k : Fin 3, |pt k| ≤ 2) ∧
        (pt 2 ≤ (64 / 1024 : ℝ) →
          (1160 / 1024 : ℝ) ≤ max (|(westShearMap 1 pt) 0|) (|(westShearMap 1 pt) 1|)) ∧
        (pt 1 = (300 / 1024 : ℝ) →
          (westShearMap 1 pt) 0 < (-3300 / 1024 : ℝ) ∨
          (300 / 1024 : ℝ) < (westShearMap 1 pt) 0 ∨
          ((-1299 / 1024 : ℝ) ≤ (westShearMap 1 pt) 0 ∧
           (westShearMap 1 pt) 0 ≤ (299 / 1024 : ℝ) ∧
           (128 / 1024 : ℝ) ≤ pt 2))
      refine ⟨?_, ?_, ?_⟩
      · clear hC2 hC3
        unfold g12ep_c1 at hC1
        obtain ⟨haz416, hbz416, hax1, hax2, hbx1, hbx2, hay1, hay2, hby1, hby2,
                haz1, haz2, hbz1, hbz2⟩ := of_decide_eq_true hC1
        clear hC1
        have haz416R : (-416 : ℝ) ≤ (a.2.2 : ℝ) := by exact_mod_cast haz416
        have hbz416R : (-416 : ℝ) ≤ (b.2.2 : ℝ) := by exact_mod_cast hbz416
        have hZ416 : -416 ≤ Z := hConv_lo hθ0 hθ1 haz416R hbz416R
        constructor
        · rw [hpt2]; linarith
        · intro k
          fin_cases k
          · have r1 : (-2048 : ℝ) ≤ (a.1 : ℝ) := by exact_mod_cast hax1
            have r2 : (a.1 : ℝ) ≤ 2048 := by exact_mod_cast hax2
            have r3 : (-2048 : ℝ) ≤ (b.1 : ℝ) := by exact_mod_cast hbx1
            have r4 : (b.1 : ℝ) ≤ 2048 := by exact_mod_cast hbx2
            have hX1 : -2048 ≤ X := hConv_lo hθ0 hθ1 r1 r3
            have hX2 : X ≤ 2048 := hConv_hi hθ0 hθ1 r2 r4
            change |pt 0| ≤ 2
            rw [hpt0, abs_le]
            constructor <;> linarith
          · have r1 : (-2048 : ℝ) ≤ (a.2.1 : ℝ) := by exact_mod_cast hay1
            have r2 : (a.2.1 : ℝ) ≤ 2048 := by exact_mod_cast hay2
            have r3 : (-2048 : ℝ) ≤ (b.2.1 : ℝ) := by exact_mod_cast hby1
            have r4 : (b.2.1 : ℝ) ≤ 2048 := by exact_mod_cast hby2
            have hY1 : -2048 ≤ Y := hConv_lo hθ0 hθ1 r1 r3
            have hY2 : Y ≤ 2048 := hConv_hi hθ0 hθ1 r2 r4
            change |pt 1| ≤ 2
            rw [hpt1, abs_le]
            constructor <;> linarith
          · have r1 : (-2048 : ℝ) ≤ (a.2.2 : ℝ) := by exact_mod_cast haz1
            have r2 : (a.2.2 : ℝ) ≤ 2048 := by exact_mod_cast haz2
            have r3 : (-2048 : ℝ) ≤ (b.2.2 : ℝ) := by exact_mod_cast hbz1
            have r4 : (b.2.2 : ℝ) ≤ 2048 := by exact_mod_cast hbz2
            have hZ1 : -2048 ≤ Z := hConv_lo hθ0 hθ1 r1 r3
            have hZ2 : Z ≤ 2048 := hConv_hi hθ0 hθ1 r2 r4
            change |pt 2| ≤ 2
            rw [hpt2, abs_le]
            constructor <;> linarith
      · clear hC1 hC3
        intro hpt2_le
        have hZ_le64 : Z ≤ 64 := by rw [hpt2] at hpt2_le; linarith
        unfold g12ep_c2 at hC2
        rcases Bool.or_eq_true_iff.mp hC2 with h1_5 | h6
        · clear hC2
          rcases Bool.or_eq_true_iff.mp h1_5 with h1_4 | h5
          · clear h1_5
            rcases Bool.or_eq_true_iff.mp h1_4 with h1_3 | h4
            · clear h1_4
              rcases Bool.or_eq_true_iff.mp h1_3 with h1_2 | h3
              · clear h1_3
                rcases Bool.or_eq_true_iff.mp h1_2 with h1 | h2
                · clear h1_2
                  obtain ⟨haz, hbz⟩ := of_decide_eq_true h1; clear h1
                  have r1 : (65 : ℝ) ≤ (a.2.2 : ℝ) := by exact_mod_cast (show 65 ≤ a.2.2 by omega)
                  have r2 : (65 : ℝ) ≤ (b.2.2 : ℝ) := by exact_mod_cast (show 65 ≤ b.2.2 by omega)
                  have hZ65 : 65 ≤ Z := hConv_lo hθ0 hθ1 r1 r2
                  linarith
                · clear h1_2
                  obtain ⟨hay, hby⟩ := of_decide_eq_true h2; clear h2
                  have r1 : (a.2.1 : ℝ) ≤ -1160 := by exact_mod_cast hay
                  have r2 : (b.2.1 : ℝ) ≤ -1160 := by exact_mod_cast hby
                  have hY_le : Y ≤ -1160 := hConv_hi hθ0 hθ1 r1 r2
                  refine le_trans ?_ (le_max_right _ _)
                  rw [hw1]
                  have hneg := neg_le_abs (Y / 1024)
                  linarith
              · clear h1_3
                obtain ⟨hay, hby⟩ := of_decide_eq_true h3; clear h3
                have r1 : (1160 : ℝ) ≤ (a.2.1 : ℝ) := by exact_mod_cast hay
                have r2 : (1160 : ℝ) ≤ (b.2.1 : ℝ) := by exact_mod_cast hby
                have hY_ge : 1160 ≤ Y := hConv_lo hθ0 hθ1 r1 r2
                refine le_trans ?_ (le_max_right _ _)
                rw [hw1]
                have hpos := le_abs_self (Y / 1024)
                linarith
            · clear h1_4
              obtain ⟨hax, hbx⟩ := of_decide_eq_true h4; clear h4
              have r1 : (a.1 : ℝ) ≤ -1160 := by exact_mod_cast hax
              have r2 : (b.1 : ℝ) ≤ -1160 := by exact_mod_cast hbx
              have hX_le : X ≤ -1160 := hConv_hi hθ0 hθ1 r1 r2
              refine le_trans ?_ (le_max_left _ _)
              rw [hw0]
              have hneg := neg_le_abs ((X - 3600 * westRampScalar (pt 2)) / 1024)
              linarith
          · clear h1_5
            obtain ⟨haz, hbz, hax, hbx⟩ := of_decide_eq_true h5; clear h5
            have rz1 : (a.2.2 : ℝ) ≤ -108 := by exact_mod_cast haz
            have rz2 : (b.2.2 : ℝ) ≤ -108 := by exact_mod_cast hbz
            have rx1 : (a.1 : ℝ) ≤ 2440 := by exact_mod_cast hax
            have rx2 : (b.1 : ℝ) ≤ 2440 := by exact_mod_cast hbx
            have hZ_le : Z ≤ -108 := hConv_hi hθ0 hθ1 rz1 rz2
            have hX_le : X ≤ 2440 := hConv_hi hθ0 hθ1 rx1 rx2
            refine le_trans ?_ (le_max_left _ _)
            rw [hw0, hRamp_one hZ_le]
            have hneg := neg_le_abs ((X - 3600 * 1) / 1024)
            linarith
        · clear hC2
          obtain ⟨ha_ob, hb_ob⟩ := of_decide_eq_true h6; clear h6
          have ra : 40 * (a.2.1 : ℝ) - 11 * (a.2.2 : ℝ) ≤ -47104 := by exact_mod_cast ha_ob
          have rb : 40 * (b.2.1 : ℝ) - 11 * (b.2.2 : ℝ) ≤ -47104 := by exact_mod_cast hb_ob
          have hYZ_eq : 40 * Y - 11 * Z =
              (1 - θ) * (40 * (a.2.1 : ℝ) - 11 * (a.2.2 : ℝ)) +
                θ * (40 * (b.2.1 : ℝ) - 11 * (b.2.2 : ℝ)) := by
            dsimp [Y, Z]; ring
          have hYZ : 40 * Y - 11 * Z ≤ -47104 := by
            rw [hYZ_eq]; exact hConv_hi hθ0 hθ1 ra rb
          have hY_le : Y ≤ -1160 := by linarith
          refine le_trans ?_ (le_max_right _ _)
          rw [hw1]
          have hneg := neg_le_abs (Y / 1024)
          linarith
      · clear hC1 hC2
        intro hpt1_eq
        have hY_eq : Y = 300 := by rw [hpt1] at hpt1_eq; linarith
        dsimp [g12ep_c3] at hC3
        rcases Bool.or_eq_true_iff.mp hC3 with hNoCross | hCross
        · clear hC3
          rcases of_decide_eq_true hNoCross with ⟨hay, hby⟩ | ⟨hay, hby⟩
          · clear hNoCross
            have r1 : (a.2.1 : ℝ) ≤ 299 := by exact_mod_cast (show a.2.1 ≤ 299 by omega)
            have r2 : (b.2.1 : ℝ) ≤ 299 := by exact_mod_cast (show b.2.1 ≤ 299 by omega)
            have hY299 : Y ≤ 299 := hConv_hi hθ0 hθ1 r1 r2
            linarith
          · clear hNoCross
            have r1 : (301 : ℝ) ≤ (a.2.1 : ℝ) := by exact_mod_cast (show 301 ≤ a.2.1 by omega)
            have r2 : (301 : ℝ) ≤ (b.2.1 : ℝ) := by exact_mod_cast (show 301 ≤ b.2.1 by omega)
            have hY301 : 301 ≤ Y := hConv_lo hθ0 hθ1 r1 r2
            linarith
        · clear hC3
          rcases Bool.and_eq_true_iff.mp hCross with ⟨hneB, hTriB⟩
          clear hCross
          have hne_y : a.2.1 ≠ b.2.1 := of_decide_eq_true hneB
          clear hneB
          let duv : ℤ × ℤ × ℤ :=
            if a.2.1 < b.2.1 then (b.2.1 - a.2.1, 300 - a.2.1, b.2.1 - 300)
            else (a.2.1 - b.2.1, a.2.1 - 300, 300 - b.2.1)
          let d : ℤ := duv.1
          let u : ℤ := duv.2.1
          let v : ℤ := duv.2.2
          let dX : ℤ := v * a.1 + u * b.1
          let dZ : ℤ := v * a.2.2 + u * b.2.2
          change (decide (dZ ≤ -108 * d ∧ dX < 300 * d) ||
            decide (-76 * d ≤ dZ ∧ 300 * d < dX) ||
            decide (128 * d ≤ dZ ∧ -1299 * d ≤ dX ∧ dX ≤ 299 * d)) = true at hTriB
          have hd_rel : (0 : ℝ) < (d : ℝ) ∧ (d : ℝ) * θ = (u : ℝ) ∧ (d : ℝ) * (1 - θ) = (v : ℝ) := by
            clear hTriB dX dZ
            by_cases hlt : a.2.1 < b.2.1
            · have hd_eq : d = b.2.1 - a.2.1 := by simp [d, duv, hlt]
              have hu_eq : u = 300 - a.2.1 := by simp [u, duv, hlt]
              have hv_eq : v = b.2.1 - 300 := by simp [v, duv, hlt]
              have hd_posZ : 0 < d := by omega
              refine ⟨by exact_mod_cast hd_posZ, ?_, ?_⟩
              · rw [hd_eq, hu_eq]; push_cast; dsimp [Y] at hY_eq; linarith
              · rw [hd_eq, hv_eq]; push_cast; dsimp [Y] at hY_eq; linarith
            · have hgt : b.2.1 < a.2.1 := by omega
              have hd_eq : d = a.2.1 - b.2.1 := by simp [d, duv, hlt]
              have hu_eq : u = a.2.1 - 300 := by simp [u, duv, hlt]
              have hv_eq : v = 300 - b.2.1 := by simp [v, duv, hlt]
              have hd_posZ : 0 < d := by omega
              refine ⟨by exact_mod_cast hd_posZ, ?_, ?_⟩
              · rw [hd_eq, hu_eq]; push_cast; dsimp [Y] at hY_eq; linarith
              · rw [hd_eq, hv_eq]; push_cast; dsimp [Y] at hY_eq; linarith
          rcases hd_rel with ⟨hd_pos, hd_u, hd_v⟩
          have hdX_eq : (d : ℝ) * X = (dX : ℝ) := by
            dsimp [X, dX]; push_cast
            calc (d : ℝ) * ((1 - θ) * (a.1 : ℝ) + θ * (b.1 : ℝ))
                = ((d : ℝ) * (1 - θ)) * (a.1 : ℝ) + ((d : ℝ) * θ) * (b.1 : ℝ) := by ring
              _ = (v : ℝ) * (a.1 : ℝ) + (u : ℝ) * (b.1 : ℝ) := by rw [hd_v, hd_u]
          have hdZ_eq : (d : ℝ) * Z = (dZ : ℝ) := by
            dsimp [Z, dZ]; push_cast
            calc (d : ℝ) * ((1 - θ) * (a.2.2 : ℝ) + θ * (b.2.2 : ℝ))
                = ((d : ℝ) * (1 - θ)) * (a.2.2 : ℝ) + ((d : ℝ) * θ) * (b.2.2 : ℝ) := by ring
              _ = (v : ℝ) * (a.2.2 : ℝ) + (u : ℝ) * (b.2.2 : ℝ) := by rw [hd_v, hd_u]
          rcases Bool.or_eq_true_iff.mp hTriB with hWL_E | hIH
          · clear hTriB
            rcases Bool.or_eq_true_iff.mp hWL_E with hWL | hE
            · clear hWL_E
              left
              obtain ⟨hZ_b, hX_b⟩ := of_decide_eq_true hWL; clear hWL
              have hZR : (dZ : ℝ) ≤ -108 * (d : ℝ) := by exact_mod_cast hZ_b
              have hXR : (dX : ℝ) < 300 * (d : ℝ) := by exact_mod_cast hX_b
              have hZ_le : Z ≤ -108 := hMul_pos_le hd_pos (by linarith [hdZ_eq, hZR])
              have hX_lt : X < 300 := hMul_pos_lt hd_pos (by linarith [hdX_eq, hXR])
              rw [hw0, hRamp_one hZ_le]
              linarith
            · clear hWL_E
              right; left
              obtain ⟨hZ_b, hX_b⟩ := of_decide_eq_true hE; clear hE
              have hZR : -76 * (d : ℝ) ≤ (dZ : ℝ) := by exact_mod_cast hZ_b
              have hXR : 300 * (d : ℝ) < (dX : ℝ) := by exact_mod_cast hX_b
              have hZ_ge : -76 ≤ Z := hMul_pos_le hd_pos (by linarith [hdZ_eq, hZR])
              have hX_gt : 300 < X := hMul_pos_lt hd_pos (by linarith [hdX_eq, hXR])
              rw [hw0, hRamp_zero hZ_ge]
              linarith
          · clear hTriB
            right; right
            obtain ⟨hZ_b, hX_lo, hX_hi⟩ := of_decide_eq_true hIH; clear hIH
            have hZR : 128 * (d : ℝ) ≤ (dZ : ℝ) := by exact_mod_cast hZ_b
            have hX_loR : -1299 * (d : ℝ) ≤ (dX : ℝ) := by exact_mod_cast hX_lo
            have hX_hiR : (dX : ℝ) ≤ 299 * (d : ℝ) := by exact_mod_cast hX_hi
            have hZ_ge128 : 128 ≤ Z := hMul_pos_le hd_pos (by linarith [hdZ_eq, hZR])
            have hX_ge : -1299 ≤ X := hMul_pos_le hd_pos (by linarith [hdX_eq, hX_loR])
            have hX_le : X ≤ 299 := hMul_pos_le hd_pos (by linarith [hdX_eq, hX_hiR])
            rw [hw0, hRamp_zero (by linarith), hpt2]
            refine ⟨by linarith, by linarith, by linarith⟩

    have hLen5out_Q : g12Ext5OutQ1024.length = 223 := by
      set_option maxRecDepth 200000 in decide
    have hG5out_eq1024 : g12Ext5OutVerts = g12Ext5OutQ1024.map (scaleToR3 1024) := by
      unfold g12Ext5OutVerts; rw [hQ1024_eq]
    have hAllEdges_cert :
        ((List.range 223).all (fun i =>
          g12ep_checkEdge (g12Ext5OutQ1024.getD i (0, 0, 0))
            (g12Ext5OutQ1024.getD ((i + 1) % 223) (0, 0, 0)))) = true := by
      set_option maxRecDepth 200000 in decide
    have hPoint_all : ∀ p ∈ plPolyImage g12Ext5OutVerts,
        ((-416 / 1024 : ℝ) ≤ p 2 ∧ ∀ k : Fin 3, |p k| ≤ 2) ∧
        (p 2 ≤ (64 / 1024 : ℝ) →
          (1160 / 1024 : ℝ) ≤ max (|(westShearMap 1 p) 0|) (|(westShearMap 1 p) 1|)) ∧
        (p 1 = (300 / 1024 : ℝ) →
          (westShearMap 1 p) 0 < (-3300 / 1024 : ℝ) ∨
          (300 / 1024 : ℝ) < (westShearMap 1 p) 0 ∨
          ((-1299 / 1024 : ℝ) ≤ (westShearMap 1 p) 0 ∧
           (westShearMap 1 p) 0 ≤ (299 / 1024 : ℝ) ∧
           (128 / 1024 : ℝ) ≤ p 2)) := by
      intro p hp
      rw [hG5out_eq1024] at hp
      obtain ⟨i, hi, hiSeg⟩ := hMemPoly_edge g12Ext5OutQ1024 (by omega) p hp
      rw [hLen5out_Q] at hi hiSeg
      have hChkI := List.all_eq_true.mp hAllEdges_cert i (List.mem_range.mpr hi)
      exact hEdgeInv_sound _ _ hChkI p hiSeg
    exact ⟨fun p hp => (hPoint_all p hp).1,
           fun p hp => (hPoint_all p hp).2.1,
           fun p hp => (hPoint_all p hp).2.2⟩

  
  
  
  
  have hClosed_rbgTorus3 : IsClosed rbgTorus3 := by
    have hc : ∀ j : Fin 3, Continuous (fun x : R3 => x j) :=
      fun j => (inscribedProjR3 j).continuous
    have hr2 : Continuous (fun x : R3 => (x 0) ^ 2 + (x 1) ^ 2) :=
      ((hc 0).pow 2).add ((hc 1).pow 2)
    change IsClosed ({x : R3 | (7 / 8 : ℝ) ^ 2 ≤ (x 0) ^ 2 + (x 1) ^ 2} ∩
      ({x : R3 | (x 0) ^ 2 + (x 1) ^ 2 ≤ (9 / 8 : ℝ) ^ 2} ∩ {x : R3 | |x 2| ≤ 1 / 16}))
    exact (isClosed_le continuous_const hr2).inter
      ((isClosed_le hr2 continuous_const).inter (isClosed_le (hc 2).abs continuous_const))
  have hClosed_knotRange : ∀ K : Knot, IsClosed (Set.range K.curve) := by
    intro K
    have hEqRange : Set.range K.curve = K.curve '' Set.Icc (0 : ℝ) (2 * Real.pi) := by
      apply Set.Subset.antisymm
      · rintro y ⟨θ, rfl⟩
        have hp : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
        let k : ℤ := Int.floor (θ / (2 * Real.pi))
        let θ₀ : ℝ := θ - (k : ℝ) * (2 * Real.pi)
        have hPer : Function.Periodic K.curve (2 * Real.pi) := K.periodic
        refine ⟨θ₀, ?_, hPer.sub_int_mul_eq k⟩
        constructor
        · have hmul : (k : ℝ) * (2 * Real.pi) ≤ θ := (le_div_iff₀ hp).mp (Int.floor_le _)
          linarith
        · have hmul : θ < ((k : ℝ) + 1) * (2 * Real.pi) :=
            (div_lt_iff₀ hp).mp (Int.lt_floor_add_one _)
          linarith
      · exact Set.image_subset_range K.curve _
    rw [hEqRange]
    exact (isCompact_Icc.image K.smooth.continuous).isClosed
  have hClosed_tri3 : ∀ a b c : R3, IsClosed (convexHull ℝ ({a, b, c} : Set R3)) := by
    intro a b c
    let Δ : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}
    let g : ℝ × ℝ → R3 := fun p => (1 - p.1 - p.2) • a + p.1 • b + p.2 • c
    have hClosedΔ : IsClosed Δ :=
      (isClosed_le continuous_const continuous_fst).inter
        ((isClosed_le continuous_const continuous_snd).inter
          (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
    have hSubΔ : Δ ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
      rintro ⟨u, v⟩ ⟨hu, hv, huv⟩
      exact ⟨⟨hu, by linarith⟩, ⟨hv, by linarith⟩⟩
    have hCompΔ : IsCompact Δ :=
      (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hClosedΔ hSubΔ
    have hCont_g : Continuous g :=
      ((((continuous_const.sub continuous_fst).sub continuous_snd).smul continuous_const).add
        (continuous_fst.smul continuous_const)).add (continuous_snd.smul continuous_const)
    have hEqHull : convexHull ℝ ({a, b, c} : Set R3) = g '' Δ := by
      apply Set.Subset.antisymm
      · have hConvImg : Convex ℝ (g '' Δ) := by
          rintro _ ⟨p, ⟨hp1, hp2, hp12⟩, rfl⟩ _ ⟨q, ⟨hq1, hq2, hq12⟩, rfl⟩ α β hα hβ hαβ
          refine ⟨(α * p.1 + β * q.1, α * p.2 + β * q.2), ?_, ?_⟩
          · refine ⟨by nlinarith, by nlinarith, ?_⟩
            calc (α * p.1 + β * q.1) + (α * p.2 + β * q.2)
                = α * (p.1 + p.2) + β * (q.1 + q.2) := by ring
              _ ≤ α * 1 + β * 1 := by nlinarith
              _ = 1 := by linarith
          · dsimp only [g]
            have h1 : 1 - (α * p.1 + β * q.1) - (α * p.2 + β * q.2) =
                α * (1 - p.1 - p.2) + β * (1 - q.1 - q.2) := by linear_combination -hαβ
            rw [h1, add_smul, add_smul, add_smul, smul_add, smul_add, smul_add, smul_add,
              mul_smul, mul_smul, mul_smul, mul_smul, mul_smul, mul_smul]
            abel
        apply convexHull_min _ hConvImg
        intro y hy
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        rcases hy with rfl | rfl | rfl
        · refine ⟨(0, 0), ⟨by norm_num, by norm_num, by norm_num⟩, ?_⟩; simp [g]
        · refine ⟨(1, 0), ⟨by norm_num, by norm_num, by norm_num⟩, ?_⟩; simp [g]
        · refine ⟨(0, 1), ⟨by norm_num, by norm_num, by norm_num⟩, ?_⟩; simp [g]
      · rintro _ ⟨⟨u, v⟩, ⟨hu, hv, huv⟩, rfl⟩
        have ha : a ∈ convexHull ℝ ({a, b, c} : Set R3) := subset_convexHull ℝ _ (by simp)
        have hb : b ∈ convexHull ℝ ({a, b, c} : Set R3) := subset_convexHull ℝ _ (by simp)
        have hc : c ∈ convexHull ℝ ({a, b, c} : Set R3) := subset_convexHull ℝ _ (by simp)
        have hConv : Convex ℝ (convexHull ℝ ({a, b, c} : Set R3)) := convex_convexHull ℝ _
        by_cases huv0 : u + v = 0
        · have hu0 : u = 0 := by linarith
          have hv0 : v = 0 := by linarith
          simpa [g, hu0, hv0] using ha
        · have huv_pos : 0 < u + v := lt_of_le_of_ne (by linarith) (Ne.symm huv0)
          have hbc : (u / (u + v)) • b + (v / (u + v)) • c ∈
              convexHull ℝ ({a, b, c} : Set R3) := by
            apply hConv hb hc (div_nonneg hu (le_of_lt huv_pos)) (div_nonneg hv (le_of_lt huv_pos))
            field_simp [ne_of_gt huv_pos]
          have h1_nonneg : 0 ≤ 1 - (u + v) := by dsimp at huv; linarith
          have hall := hConv ha hbc h1_nonneg (le_of_lt huv_pos) (by ring)
          have heq : (1 - (u + v)) • a + (u + v) • ((u / (u + v)) • b + (v / (u + v)) • c) =
              g (u, v) := by
            dsimp only [g]
            rw [smul_add, ← mul_smul, ← mul_smul, mul_div_cancel₀ u (ne_of_gt huv_pos),
              mul_div_cancel₀ v (ne_of_gt huv_pos)]
            have hsub : 1 - (u + v) = 1 - u - v := by ring
            rw [hsub, add_assoc]
          rwa [heq] at hall
    rw [hEqHull]
    exact (hCompΔ.image hCont_g).isClosed
  have hClosed_seg : ∀ a b : R3, IsClosed (segment ℝ a b) := by
    intro a b
    rw [segment_eq_image]
    have hCont : Continuous (fun θ : ℝ => (1 - θ) • a + θ • b) :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    exact (isCompact_Icc.image hCont).isClosed
  have hClosed_polyRoundEnv : ∀ (V : List R3) (ε : ℝ), 3 ≤ V.length →
      IsClosed (polyRoundEnv V ε) := by
    intro V ε hLen
    unfold polyRoundEnv
    rw [(pl_curve_iff_segment_simple V hLen).1]
    apply IsClosed.union
    · unfold plEdgeUnion
      exact isClosed_iUnion_of_finite (fun i => hClosed_seg _ _)
    · unfold cornerTri
      exact isClosed_iUnion_of_finite (fun k => hClosed_tri3 _ _ _)
  have hClosed_slab : IsClosed g12ep_bSlabTrisUnion := by
    unfold g12ep_bSlabTrisUnion
    exact (((hClosed_tri3 _ _ _).union (hClosed_tri3 _ _ _)).union (hClosed_tri3 _ _ _)).union
      (hClosed_tri3 _ _ _)
  have hRange_sub_env : ∀ (K : Knot) (V : List R3) (ε : ℝ),
      ValidRoundingRadius V ε → K.curve = smoothCornerRound V ε →
      Set.range K.curve ⊆ polyRoundEnv V ε := by
    intro K V ε hV hK
    rw [hK]
    exact corner_round_avoidance_and_radius_tools.1 V ε hV.1 hV.2.1 hV.2.2.1
  have hMkKnot : ∀ (V₀ : List R3) (ε₀ : ℝ),
      IsSimplePoly V₀ → ValidRoundingRadius V₀ ε₀ →
      ∃ K : Knot, K.curve = smoothCornerRound V₀ ε₀ := by
    intro V₀ ε₀ hSimp₀ hValid₀
    rcases parametric_corner_round_knot_family V₀.length (fun _ => V₀) (fun _ => ε₀)
      (fun _ => rfl)
      (fun _ => contDiff_const)
      contDiff_const
      (fun _ => ⟨hValid₀.2.1, hValid₀.2.2.1⟩)
      (fun _ _ => hSimp₀)
      (fun _ _ => hValid₀) with ⟨hFamSmooth, hFamPer, hFamInj, hFamImm⟩
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    let f_embed : ℝ → ℝ × ℝ := fun θ => (0, θ)
    have hf_embed : ContDiff ℝ (⊤ : ℕ∞) f_embed := contDiff_const.prodMk contDiff_id
    have hSmooth : ContDiff ℝ (⊤ : ℕ∞)
        ((Function.uncurry (fun (_ : ℝ) (θ : ℝ) => smoothCornerRound V₀ ε₀ θ)) ∘ f_embed) :=
      hFamSmooth.comp hf_embed
    have hComp_eq :
        ((Function.uncurry (fun (_ : ℝ) (θ : ℝ) => smoothCornerRound V₀ ε₀ θ)) ∘ f_embed) =
          smoothCornerRound V₀ ε₀ := rfl
    rw [hComp_eq] at hSmooth
    exact ⟨{
      curve := smoothCornerRound V₀ ε₀
      smooth := hSmooth
      periodic := hFamPer 0 h0
      injOn := hFamInj 0 h0
      immersion := hFamImm 0 h0
    }, rfl⟩
  have hChain_mono : ∀ {E₁ E₂ : Set R3}, E₁ ⊆ E₂ →
      ∀ {U₁ U₂ : List R3},
      Relation.ReflTransGen (AvoidPLStep E₂) U₁ U₂ →
      Relation.ReflTransGen (AvoidPLStep E₁) U₁ U₂ := by
    intro E₁ E₂ hSub U₁ U₂ hRel
    have hStep_mono : ∀ {W₁ W₂ : List R3}, AvoidPLStep E₂ W₁ W₂ → AvoidPLStep E₁ W₁ W₂ := by
      rintro W₁ W₂ ⟨hs1, hs2, hd1, hd2, hkind⟩
      refine ⟨hs1, hs2, Disjoint.mono_right hSub hd1, Disjoint.mono_right hSub hd2, ?_⟩
      rcases hkind with h1 | h2 | h3 | h4 | h5 | h6
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
      · rcases h5 with ⟨M₁, A₀, B₀, C₀, M₂, e1, e2, hnc, hemp, hdt⟩
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨M₁, A₀, B₀, C₀, M₂, e1, e2, hnc, hemp, Disjoint.mono_right hSub hdt⟩))))
      · rcases h6 with ⟨M₁, A₀, B₀, C₀, M₂, e1, e2, hnc, hemp, hdt⟩
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨M₁, A₀, B₀, C₀, M₂, e1, e2, hnc, hemp, Disjoint.mono_right hSub hdt⟩))))
    induction hRel with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hStep ih => exact Relation.ReflTransGen.tail ih (hStep_mono hStep)

  
  let P_5out : PLKnot := ⟨g12Ext5OutVerts, hSimp_5out_poly.1⟩
  have hP5out_verts : P_5out.vertices = g12Ext5OutVerts := rfl
  have hP5out_simp : P_5out.IsSimple := fun s t hs ht heq => hSimp_5out_poly.2 s hs t ht heq
  have hDelta_g12_5out : PLDeltaEquiv P_g12 P_5out := by
    refine ⟨hSimp_g12, hP5out_simp, ?_⟩
    rw [hVerts_g12, hP5out_verts]
    exact hEqv_g12_5out

  
  let avoid_for_5out : Set R3 := env_obs_G ∪ g12ep_bSlabTrisUnion
  have hClosed_avoid_for_5out : IsClosed avoid_for_5out :=
    (hClosed_rbgTorus3.union
      (hClosed_polyRoundEnv frame10BlueVtVerts (1 / 65536 : ℝ) hValid_Bvt.1)).union hClosed_slab
  have hDisj_5out_poly_all : Disjoint (plPolyImage g12Ext5OutVerts) avoid_for_5out :=
    Set.disjoint_union_right.mpr ⟨hDisj_5out_obs, hDisj_5out_slab⟩
  obtain ⟨ε_5out, hValid_5out, hDisj_5out_tri_all⟩ :=
    corner_round_avoidance_and_radius_tools.2.2.1 avoid_for_5out hClosed_avoid_for_5out
      g12Ext5OutVerts hSimp_5out_poly hDisj_5out_poly_all
  have hDisj_5out_env_all : Disjoint (polyRoundEnv g12Ext5OutVerts ε_5out) avoid_for_5out :=
    (hEnvDisj_iff g12Ext5OutVerts ε_5out avoid_for_5out).mpr
      ⟨hDisj_5out_poly_all, hDisj_5out_tri_all⟩
  have hDisj_5out_obs_env : Disjoint (polyRoundEnv g12Ext5OutVerts ε_5out) env_obs_G :=
    (Set.disjoint_union_right.mp hDisj_5out_env_all).1
  have hDisj_5out_slab_env : Disjoint (polyRoundEnv g12Ext5OutVerts ε_5out) g12ep_bSlabTrisUnion :=
    (Set.disjoint_union_right.mp hDisj_5out_env_all).2
  have hDisj_5out_tor_env : Disjoint (polyRoundEnv g12Ext5OutVerts ε_5out) rbgTorus3 :=
    (Set.disjoint_union_right.mp hDisj_5out_obs_env).1
  have hDisj_5out_Bvt_env :
      Disjoint (polyRoundEnv g12Ext5OutVerts ε_5out)
        (polyRoundEnv frame10BlueVtVerts (1 / 65536 : ℝ)) :=
    (Set.disjoint_union_right.mp hDisj_5out_obs_env).2
  obtain ⟨G_5out, hG5out_eq⟩ := hMkKnot g12Ext5OutVerts ε_5out hSimp_5out_poly hValid_5out

  let avoid_G_sm : Set R3 := rbgTorus3 ∪ Set.range B_vt.curve
  have hClosed_avoid_G_sm : IsClosed avoid_G_sm :=
    hClosed_rbgTorus3.union (hClosed_knotRange B_vt)
  have hSub_G_sm : avoid_G_sm ⊆ env_obs_G :=
    Set.union_subset_union_right rbgTorus3
      (hRange_sub_env B_vt frame10BlueVtVerts (1 / 65536 : ℝ) hValid_Bvt hBvt)
  obtain ⟨hDisj_g12_poly_obs, hDisj_g12_tri_obs⟩ :=
    (hEnvDisj_iff g12CleanVerts (1 / 65536 : ℝ) env_obs_G).mp hDisj_g12_env
  obtain ⟨_, hDisj_5out_tri_obs⟩ :=
    (hEnvDisj_iff g12Ext5OutVerts ε_5out env_obs_G).mp hDisj_5out_obs_env
  let P_g12_std : PLKnot := ⟨g12CleanVerts, hSimp_g12_poly.1⟩
  obtain ⟨Ψ_G, hFix_G, hImg_Ψ_G⟩ :=
    hAvoidIso avoid_G_sm hClosed_avoid_G_sm P_g12_std P_5out
      (fun s t hs ht heq => hSimp_g12_poly.2 s hs t ht heq)
      hP5out_simp
      (Disjoint.mono_right hSub_G_sm hDisj_g12_poly_obs)
      (hChain_mono hSub_G_sm hChain_G_obs)
      (1 / 65536 : ℝ) ε_5out hValid_g12 hValid_5out
      (fun k => Disjoint.mono_right hSub_G_sm (hDisj_g12_tri_obs k))
      (fun k => Disjoint.mono_right hSub_G_sm (hDisj_5out_tri_obs k))
      G₁₂ G_5out hG12 hG5out_eq
  have hImg_Bvt_fixed : Ψ_G.H 1 '' Set.range B_vt.curve = Set.range B_vt.curve := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hFix_G 1 ⟨zero_le_one, le_rfl⟩ x (Or.inr hx)]; exact hx
    · intro hy
      exact ⟨y, hy, hFix_G 1 ⟨zero_le_one, le_rfl⟩ y (Or.inr hy)⟩
  have hStep_G : RBGAnnulusStep B_vt 0 G₁₂ 0 B_vt 0 G_5out 0 :=
    RBGAnnulusStep.isotopy B_vt 0 G₁₂ 0 B_vt G_5out Ψ_G
      (fun t ht x hx => hFix_G t ht x (Or.inl hx)) hImg_Bvt_fixed hImg_Ψ_G

  
  let E_5out : Set R3 := polyRoundEnv g12Ext5OutVerts ε_5out
  let avoid_for_Bdet : Set R3 := rbgTorus3 ∪ E_5out
  have hClosed_avoid_for_Bdet : IsClosed avoid_for_Bdet :=
    hClosed_rbgTorus3.union (hClosed_polyRoundEnv g12Ext5OutVerts ε_5out hValid_5out.1)
  have hDisj_Bvt_env_avoidB :
      Disjoint (polyRoundEnv frame10BlueVtVerts (1 / 65536 : ℝ)) avoid_for_Bdet :=
    Set.disjoint_union_right.mpr ⟨hDisj_Bvt_tor_env, hDisj_5out_Bvt_env.symm⟩
  obtain ⟨hDisj_Bvt_poly_avoidB, hDisj_Bvt_tri_avoidB⟩ :=
    (hEnvDisj_iff frame10BlueVtVerts (1 / 65536 : ℝ) avoid_for_Bdet).mp hDisj_Bvt_env_avoidB
  have hDisj_slab_avoidB : Disjoint g12ep_bSlabTrisUnion avoid_for_Bdet :=
    Set.disjoint_union_right.mpr ⟨hDisj_slab_tor, hDisj_5out_slab_env.symm⟩
  have hDisj_Bdet_poly_avoidB : Disjoint (plPolyImage bDetVerts) avoid_for_Bdet :=
    Disjoint.mono_left hImg_Bdet_sub
      (Set.disjoint_union_left.mpr ⟨hDisj_Bvt_poly_avoidB, hDisj_slab_avoidB⟩)
  have hDisj_det_5out_poly : Disjoint (plPolyImage bDetVerts) (plPolyImage g12Ext5OutVerts) :=
    Disjoint.mono_right
      (fun _ hx => Or.inr (Or.inl hx))
      hDisj_Bdet_poly_avoidB
  obtain ⟨ε_Bdet, hValid_Bdet, hDisj_Bdet_tri_avoidB⟩ :=
    corner_round_avoidance_and_radius_tools.2.2.1 avoid_for_Bdet hClosed_avoid_for_Bdet
      bDetVerts hSimp_Bdet hDisj_Bdet_poly_avoidB
  have hDisj_Bdet_env_avoidB : Disjoint (polyRoundEnv bDetVerts ε_Bdet) avoid_for_Bdet :=
    (hEnvDisj_iff bDetVerts ε_Bdet avoid_for_Bdet).mpr
      ⟨hDisj_Bdet_poly_avoidB, hDisj_Bdet_tri_avoidB⟩
  have hDisj_det_tor_env : Disjoint (polyRoundEnv bDetVerts ε_Bdet) rbgTorus3 :=
    (Set.disjoint_union_right.mp hDisj_Bdet_env_avoidB).1
  have hDisj_det_5out_env :
      Disjoint (polyRoundEnv bDetVerts ε_Bdet) (polyRoundEnv g12Ext5OutVerts ε_5out) :=
    (Set.disjoint_union_right.mp hDisj_Bdet_env_avoidB).2
  obtain ⟨B_det, hBdet_eq⟩ := hMkKnot bDetVerts ε_Bdet hSimp_Bdet hValid_Bdet

  let avoid_B_sm : Set R3 := rbgTorus3 ∪ Set.range G_5out.curve
  have hClosed_avoid_B_sm : IsClosed avoid_B_sm :=
    hClosed_rbgTorus3.union (hClosed_knotRange G_5out)
  have hRange_G5out : Set.range G_5out.curve ⊆ E_5out :=
    hRange_sub_env G_5out g12Ext5OutVerts ε_5out hValid_5out hG5out_eq
  have hSub_B_sm : avoid_B_sm ⊆ avoid_for_Bdet :=
    Set.union_subset_union_right rbgTorus3 hRange_G5out
  have hDisj_Bvt_G5out_range : Disjoint (plPolyImage frame10BlueVtVerts) (Set.range G_5out.curve) :=
    Disjoint.mono_right hRange_G5out (Set.disjoint_union_right.mp hDisj_Bvt_poly_avoidB).2
  have hDisj_slab_G5out_range : Disjoint g12ep_bSlabTrisUnion (Set.range G_5out.curve) :=
    Disjoint.mono_right hRange_G5out hDisj_5out_slab_env.symm
  have hChain_B_sm : Relation.ReflTransGen (AvoidPLStep avoid_B_sm) frame10BlueVtVerts bDetVerts :=
    hChain_B (Set.range G_5out.curve) hDisj_Bvt_G5out_range hDisj_slab_G5out_range
  let P_Bvt : PLKnot := ⟨frame10BlueVtVerts, hSimp_Bvt.1⟩
  let P_Bdet : PLKnot := ⟨bDetVerts, hSimp_Bdet.1⟩
  obtain ⟨Ψ_B, hFix_B, hImg_Ψ_B⟩ :=
    hAvoidIso avoid_B_sm hClosed_avoid_B_sm P_Bvt P_Bdet
      (fun s t hs ht heq => hSimp_Bvt.2 s hs t ht heq)
      (fun s t hs ht heq => hSimp_Bdet.2 s hs t ht heq)
      (Disjoint.mono_right hSub_B_sm hDisj_Bvt_poly_avoidB)
      hChain_B_sm
      (1 / 65536 : ℝ) ε_Bdet hValid_Bvt hValid_Bdet
      (fun k => Disjoint.mono_right hSub_B_sm (hDisj_Bvt_tri_avoidB k))
      (fun k => Disjoint.mono_right hSub_B_sm (hDisj_Bdet_tri_avoidB k))
      B_vt B_det hBvt hBdet_eq
  have hImg_G5out_fixed : Ψ_B.H 1 '' Set.range G_5out.curve = Set.range G_5out.curve := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hFix_B 1 ⟨zero_le_one, le_rfl⟩ x (Or.inr hx)]; exact hx
    · intro hy
      exact ⟨y, hy, hFix_B 1 ⟨zero_le_one, le_rfl⟩ y (Or.inr hy)⟩
  have hStep_B : RBGAnnulusStep B_vt 0 G_5out 0 B_det 0 G_5out 0 :=
    RBGAnnulusStep.isotopy B_vt 0 G_5out 0 B_det G_5out Ψ_B
      (fun t ht x hx => hFix_B t ht x (Or.inl hx)) hImg_Ψ_B hImg_G5out_fixed

  have hChain_total : RBGAnnulusChain B_vt 0 G₁₂ 0 B_det 0 G_5out 0 :=
    RBGAnnulusChain.step B_vt 0 G₁₂ 0 B_vt 0 G_5out 0 B_det 0 G_5out 0 hStep_G
      (RBGAnnulusChain.step B_vt 0 G_5out 0 B_det 0 G_5out 0 B_det 0 G_5out 0 hStep_B
        (RBGAnnulusChain.refl B_det 0 G_5out 0))

  exact ⟨B_det, G_5out, P_5out, ε_Bdet, ε_5out,
    hP5out_verts, hP5out_simp, hDelta_g12_5out, hSimp_Bdet,
    hValid_Bdet, hValid_5out, hBdet_eq, hG5out_eq,
    hDisj_det_5out_poly, hDisj_det_5out_env, hDisj_det_tor_env, hDisj_5out_tor_env,
    hInv, hChain_total⟩


theorem west_zlift_cube_pl_embed_and_delta_equiv (P : PLKnot)
    (hSimple : P.IsSimple)
    (hInCube : P.image ⊆ openCube3 10)
    (hZ_lo : ∀ x ∈ P.image, (-416 / 1024 : ℝ) ≤ x 2) :
    let Gs := subdivPoly westLiftPlanes P.vertices
    let Gw := Gs.map (westShearMap 1)
    let Gh := Gw.map (zLiftMap 1)
    3 ≤ Gh.length ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1,
      lerpVerts Gs Gw s = Gs.map (westShearMap s) ∧
      IsSimplePoly (lerpVerts Gs Gw s) ∧
      plPolyImage (lerpVerts Gs Gw s) = westShearMap s '' P.image) ∧
    (∀ lam ∈ Set.Icc (0 : ℝ) 1,
      lerpVerts Gw Gh lam = Gw.map (zLiftMap lam) ∧
      IsSimplePoly (lerpVerts Gw Gh lam) ∧
      plPolyImage (lerpVerts Gw Gh lam) = (zLiftMap lam ∘ westShearMap 1) '' P.image) ∧
    (∀ P_high : PLKnot, P_high.vertices = Gh →
      P_high.IsSimple ∧
      (∀ v ∈ P_high.vertices, 3 / 4 ≤ v 2) ∧
      PLDeltaEquiv P P_high) :=
by
  intro Gs Gw Gh
  have hMk0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := by
    intro a b c; simp [BraidClosure.mkR3]
  have hMk1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := by
    intro a b c; simp [BraidClosure.mkR3]
  have hMk2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := by
    intro a b c; simp [BraidClosure.mkR3]
  have hExtR3 : ∀ u v : R3, u 0 = v 0 → u 1 = v 1 → u 2 = v 2 → u = v := by
    intro u v h0 h1 h2
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hInnerE2 : ∀ x : R3, inner ℝ (BraidClosure.mkR3 0 0 1) x = x 2 := by
    intro x
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [BraidClosure.mkR3]
  have hContCoord : ∀ j : Fin 3, Continuous (fun x : R3 => x j) :=
    fun j => (inscribedProjR3 j).continuous
  have hMkR3_eq_sum : ∀ a b c : ℝ,
      BraidClosure.mkR3 a b c =
        a • BraidClosure.mkR3 1 0 0 + b • BraidClosure.mkR3 0 1 0 + c • BraidClosure.mkR3 0 0 1 := by
    intro a b c
    apply hExtR3 <;> simp [hMk0, hMk1, hMk2]
  have hContMkR3 : ∀ (f₀ f₁ f₂ : R3 → ℝ),
      Continuous f₀ → Continuous f₁ → Continuous f₂ →
      Continuous (fun x : R3 => BraidClosure.mkR3 (f₀ x) (f₁ x) (f₂ x)) := by
    intro f₀ f₁ f₂ hf0 hf1 hf2
    have hEq : (fun x : R3 => BraidClosure.mkR3 (f₀ x) (f₁ x) (f₂ x)) =
        fun x : R3 => f₀ x • BraidClosure.mkR3 1 0 0 +
          f₁ x • BraidClosure.mkR3 0 1 0 + f₂ x • BraidClosure.mkR3 0 0 1 := by
      funext x
      exact hMkR3_eq_sum (f₀ x) (f₁ x) (f₂ x)
    rw [hEq]
    exact ((hf0.smul continuous_const).add (hf1.smul continuous_const)).add
      (hf2.smul continuous_const)
  let mkUpperLin (c₀₂ c₂₂ : ℝ) : R3 →ₗ[ℝ] R3 := {
    toFun := fun x => BraidClosure.mkR3 (x 0 + c₀₂ * x 2) (x 1) (c₂₂ * x 2)
    map_add' := fun x y => by
      apply hExtR3 <;> simp [hMk0, hMk1, hMk2] <;> ring
    map_smul' := fun r x => by
      apply hExtR3 <;> simp [hMk0, hMk1, hMk2] <;> ring
  }
  let mkUpperAff (c₀₂ c₂₂ b₀ b₂ : ℝ) : R3 →ᵃ[ℝ] R3 := {
    toFun := fun x => BraidClosure.mkR3 (x 0 + c₀₂ * x 2 + b₀) (x 1) (c₂₂ * x 2 + b₂)
    linear := mkUpperLin c₀₂ c₂₂
    map_vadd' := fun p v => by
      apply hExtR3 <;> simp [vadd_eq_add, mkUpperLin, hMk0, hMk1, hMk2] <;> ring
  }
  have hDetUpper : ∀ c₀₂ c₂₂ b₀ b₂ : ℝ,
      LinearMap.det (mkUpperAff c₀₂ c₂₂ b₀ b₂).linear = c₂₂ := by
    intro c₀₂ c₂₂ b₀ b₂
    let b : Module.Basis (Fin 3) ℝ R3 := PiLp.basisFun 2 ℝ (Fin 3)
    change LinearMap.det (mkUpperLin c₀₂ c₂₂) = c₂₂
    rw [← LinearMap.det_toMatrix b (mkUpperLin c₀₂ c₂₂), Matrix.det_fin_three]
    simp [b, LinearMap.toMatrix_apply, PiLp.basisFun_repr, PiLp.basisFun_apply,
      mkUpperLin, BraidClosure.mkR3]
  have hLerpMap : ∀ (f₁ f_s : R3 → R3) (s : ℝ),
      (∀ v : R3, (1 - s) • v + s • f₁ v = f_s v) →
      ∀ U : List R3, lerpVerts U (U.map f₁) s = U.map f_s := by
    intro f₁ f_s s hPt U
    induction U with
    | nil => rfl
    | cons v vs ih =>
        change ((1 - s) • v + s • f₁ v) :: lerpVerts vs (vs.map f₁) s = f_s v :: vs.map f_s
        rw [hPt v, ih]
  have hLerpWest : ∀ (U : List R3) (s : ℝ),
      lerpVerts U (U.map (westShearMap 1)) s = U.map (westShearMap s) := by
    intro U s
    apply hLerpMap (westShearMap 1) (westShearMap s) s
    intro v
    apply hExtR3 <;> simp [westShearMap, hMk0, hMk1, hMk2] <;> ring
  have hLerpZ : ∀ (W : List R3) (lam : ℝ),
      lerpVerts W (W.map (zLiftMap 1)) lam = W.map (zLiftMap lam) := by
    intro W lam
    apply hLerpMap (zLiftMap 1) (zLiftMap lam) lam
    intro w
    apply hExtR3 <;> simp [zLiftMap, hMk0, hMk1, hMk2] <;> ring
  have hWestInj : ∀ s : ℝ, Function.Injective (westShearMap s) := by
    intro s
    let invF : R3 → R3 := fun y =>
      BraidClosure.mkR3 (y 0 + (3600 / 1024 : ℝ) * s * westRampScalar (y 2)) (y 1) (y 2)
    have hLeft : Function.LeftInverse invF (westShearMap s) := by
      intro x
      apply hExtR3 <;> simp [invF, westShearMap, hMk0, hMk1, hMk2]
    exact hLeft.injective
  have hContWestRamp : Continuous westRampScalar := by
    unfold westRampScalar
    exact continuous_const.max
      (continuous_const.min (((continuous_const.mul continuous_id).sub continuous_const).div_const 32))
  have hContWest : ∀ s : ℝ, Continuous (westShearMap s) := by
    intro s
    unfold westShearMap
    exact hContMkR3 _ _ _
      ((hContCoord 0).sub (continuous_const.mul (hContWestRamp.comp (hContCoord 2))))
      (hContCoord 1) (hContCoord 2)
  have hRamp_lo : ∀ z : ℝ, z ≤ (-108 / 1024 : ℝ) → westRampScalar z = 1 := by
    intro z hz
    unfold westRampScalar
    have h1 : (1 : ℝ) ≤ (-1024 * z - 76) / 32 := by linarith
    rw [min_eq_left h1, max_eq_right zero_le_one]
  have hRamp_mid : ∀ z : ℝ, (-108 / 1024 : ℝ) ≤ z → z ≤ (-76 / 1024 : ℝ) →
      westRampScalar z = (-1024 * z - 76) / 32 := by
    intro z hlo hhi
    unfold westRampScalar
    have h0 : (0 : ℝ) ≤ (-1024 * z - 76) / 32 := by linarith
    have h1 : (-1024 * z - 76) / 32 ≤ 1 := by linarith
    rw [min_eq_right h1, max_eq_right h0]
  have hRamp_hi : ∀ z : ℝ, (-76 / 1024 : ℝ) ≤ z → westRampScalar z = 0 := by
    intro z hz
    unfold westRampScalar
    have h0 : (-1024 * z - 76) / 32 ≤ 0 := by linarith
    have h1 : (-1024 * z - 76) / 32 ≤ 1 := by linarith
    rw [min_eq_right h1, max_eq_left h0]
  have hWestSlabCoeffs : ∀ (s : ℝ) (C : Set R3),
      (∀ p ∈ westLiftPlanes,
        (∀ x ∈ C, inner ℝ p.1 x ≤ p.2) ∨ (∀ x ∈ C, p.2 ≤ inner ℝ p.1 x)) →
      ∃ c₀₂ b₀ : ℝ, ∀ x ∈ C, (westShearMap s x) 0 = x 0 + c₀₂ * x 2 + b₀ := by
    intro s C hp
    have hp108 := hp (BraidClosure.mkR3 0 0 1, (-108 / 1024 : ℝ)) (by simp [westLiftPlanes])
    have hp76 := hp (BraidClosure.mkR3 0 0 1, (-76 / 1024 : ℝ)) (by simp [westLiftPlanes])
    rcases hp108 with h108_le | h108_ge
    · refine ⟨0, -(3600 / 1024 : ℝ) * s, fun x hx => ?_⟩
      have hz : x 2 ≤ (-108 / 1024 : ℝ) := by simpa [hInnerE2] using h108_le x hx
      simp only [westShearMap, hMk0, hRamp_lo (x 2) hz]
      ring
    · rcases hp76 with h76_le | h76_ge
      · refine ⟨(225 / 2 : ℝ) * s, (4275 / 512 : ℝ) * s, fun x hx => ?_⟩
        have hz1 : (-108 / 1024 : ℝ) ≤ x 2 := by simpa [hInnerE2] using h108_ge x hx
        have hz2 : x 2 ≤ (-76 / 1024 : ℝ) := by simpa [hInnerE2] using h76_le x hx
        simp only [westShearMap, hMk0, hRamp_mid (x 2) hz1 hz2]
        ring
      · refine ⟨0, 0, fun x hx => ?_⟩
        have hz : (-76 / 1024 : ℝ) ≤ x 2 := by simpa [hInnerE2] using h76_ge x hx
        simp only [westShearMap, hMk0, hRamp_hi (x 2) hz]
        ring
  have hWestPlanes : ∀ (s : ℝ) (C : Set R3), C ⊆ closedCube3 10 → Convex ℝ C →
      (∀ p ∈ westLiftPlanes,
        (∀ x ∈ C, inner ℝ p.1 x ≤ p.2) ∨ (∀ x ∈ C, p.2 ≤ inner ℝ p.1 x)) →
      ∃ A : R3 →ᵃ[ℝ] R3, 0 < LinearMap.det A.linear ∧ Set.EqOn (westShearMap s) A C := by
    intro s C _ _ hp
    obtain ⟨c₀₂, b₀, hCoeff⟩ := hWestSlabCoeffs s C hp
    refine ⟨mkUpperAff c₀₂ 1 b₀ 0, ?_, ?_⟩
    · rw [hDetUpper]
      exact zero_lt_one
    · intro x hx
      apply hExtR3
      · rw [hCoeff x hx]
        simp [mkUpperAff, hMk0]
      · simp [westShearMap, mkUpperAff, hMk1]
      · simp [westShearMap, mkUpperAff, hMk2]
  have hZTarget_lo : ∀ z : ℝ, z ≤ (136 / 1024 : ℝ) →
      zLiftTargetScalar z = (1 / 8 : ℝ) * z + 840 / 1024 := by
    intro z hz
    unfold zLiftTargetScalar
    simp only [hz, ↓reduceIte]
    ring
  have hZTarget_hi : ∀ z : ℝ, (136 / 1024 : ℝ) ≤ z →
      zLiftTargetScalar z = z + 721 / 1024 := by
    intro z hz
    unfold zLiftTargetScalar
    split_ifs with h
    · linarith
    · ring
  have hZTarget_max : ∀ z : ℝ,
      zLiftTargetScalar z = max ((1 / 8 : ℝ) * z + 840 / 1024) (z + 721 / 1024) := by
    intro z
    by_cases hz : z ≤ (136 / 1024 : ℝ)
    · rw [hZTarget_lo z hz, max_eq_left (by linarith)]
    · have hz' : (136 / 1024 : ℝ) ≤ z := le_of_not_ge hz
      rw [hZTarget_hi z hz', max_eq_right (by linarith)]
  have hContZTarget : Continuous zLiftTargetScalar := by
    have hEq : zLiftTargetScalar =
        fun z : ℝ => max ((1 / 8 : ℝ) * z + 840 / 1024) (z + 721 / 1024) :=
      funext hZTarget_max
    rw [hEq]
    exact ((continuous_const.mul continuous_id).add continuous_const).max
      (continuous_id.add continuous_const)
  have hContZLift : ∀ lam : ℝ, Continuous (zLiftMap lam) := by
    intro lam
    unfold zLiftMap
    exact hContMkR3 _ _ _ (hContCoord 0) (hContCoord 1)
      ((continuous_const.mul (hContCoord 2)).add
        (continuous_const.mul (hContZTarget.comp (hContCoord 2))))
  have hZTarget_bound : ∀ z : ℝ, (-416 / 1024 : ℝ) ≤ z → 3 / 4 ≤ zLiftTargetScalar z := by
    intro z hz
    rw [hZTarget_max z]
    exact le_trans (by linarith : (3 / 4 : ℝ) ≤ (1 / 8 : ℝ) * z + 840 / 1024) (le_max_left _ _)
  have hZLiftStrictMono : ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      StrictMono (fun z : ℝ => (1 - lam) * z + lam * zLiftTargetScalar z) := by
    rintro lam ⟨hlam0, hlam1⟩ z₁ z₂ hz
    dsimp only
    by_cases hz2 : z₂ ≤ (136 / 1024 : ℝ)
    · have hz1 : z₁ ≤ (136 / 1024 : ℝ) := le_trans (le_of_lt hz) hz2
      rw [hZTarget_lo z₁ hz1, hZTarget_lo z₂ hz2]
      nlinarith
    · by_cases hz1 : (136 / 1024 : ℝ) ≤ z₁
      · have hz2' : (136 / 1024 : ℝ) ≤ z₂ := le_trans hz1 (le_of_lt hz)
        rw [hZTarget_hi z₁ hz1, hZTarget_hi z₂ hz2']
        nlinarith
      · have hz1_lt : z₁ < (136 / 1024 : ℝ) := not_le.mp hz1
        have hz2_gt : (136 / 1024 : ℝ) < z₂ := not_le.mp hz2
        have hMid1 : (1 - lam) * z₁ + lam * zLiftTargetScalar z₁ <
            (1 - lam) * (136 / 1024 : ℝ) + lam * zLiftTargetScalar (136 / 1024 : ℝ) := by
          rw [hZTarget_lo z₁ (le_of_lt hz1_lt), hZTarget_lo (136 / 1024 : ℝ) le_rfl]
          nlinarith
        have hMid2 : (1 - lam) * (136 / 1024 : ℝ) + lam * zLiftTargetScalar (136 / 1024 : ℝ) <
            (1 - lam) * z₂ + lam * zLiftTargetScalar z₂ := by
          rw [hZTarget_hi (136 / 1024 : ℝ) le_rfl, hZTarget_hi z₂ (le_of_lt hz2_gt)]
          nlinarith
        exact lt_trans hMid1 hMid2
  have hZLiftInj : ∀ lam ∈ Set.Icc (0 : ℝ) 1, Function.Injective (zLiftMap lam) := by
    intro lam hlam x y hxy
    have h0 : x 0 = y 0 := by
      have := congrArg (fun u : R3 => u 0) hxy
      simpa [zLiftMap, hMk0] using this
    have h1 : x 1 = y 1 := by
      have := congrArg (fun u : R3 => u 1) hxy
      simpa [zLiftMap, hMk1] using this
    have h2 : x 2 = y 2 := by
      have := congrArg (fun u : R3 => u 2) hxy
      simp only [zLiftMap, hMk2] at this
      exact (hZLiftStrictMono lam hlam).injective this
    exact hExtR3 x y h0 h1 h2
  have hCompPlanes : ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      ∀ C : Set R3, C ⊆ closedCube3 10 → Convex ℝ C →
        (∀ p ∈ westLiftPlanes,
          (∀ x ∈ C, inner ℝ p.1 x ≤ p.2) ∨ (∀ x ∈ C, p.2 ≤ inner ℝ p.1 x)) →
        ∃ A : R3 →ᵃ[ℝ] R3,
          0 < LinearMap.det A.linear ∧ Set.EqOn (zLiftMap lam ∘ westShearMap 1) A C := by
    rintro lam ⟨hlam0, hlam1⟩ C _ _ hp
    obtain ⟨c₀₂, b₀, hCoeff⟩ := hWestSlabCoeffs 1 C hp
    have hp136 := hp (BraidClosure.mkR3 0 0 1, (136 / 1024 : ℝ)) (by simp [westLiftPlanes])
    rcases hp136 with h136_le | h136_ge
    · refine ⟨mkUpperAff c₀₂ (1 - (7 / 8 : ℝ) * lam) b₀ ((840 / 1024 : ℝ) * lam), ?_, ?_⟩
      · rw [hDetUpper]
        linarith
      · intro x hx
        have hz : x 2 ≤ (136 / 1024 : ℝ) := by simpa [hInnerE2] using h136_le x hx
        have hw2 : (westShearMap 1 x) 2 = x 2 := by simp [westShearMap, hMk2]
        apply hExtR3
        · simp [Function.comp, zLiftMap, mkUpperAff, hMk0, hCoeff x hx]
        · simp [Function.comp, zLiftMap, westShearMap, mkUpperAff, hMk1]
        · simp [Function.comp, zLiftMap, mkUpperAff, hMk2, hw2, hZTarget_lo (x 2) hz]
          ring
    · refine ⟨mkUpperAff c₀₂ 1 b₀ ((721 / 1024 : ℝ) * lam), ?_, ?_⟩
      · rw [hDetUpper]
        exact zero_lt_one
      · intro x hx
        have hz : (136 / 1024 : ℝ) ≤ x 2 := by simpa [hInnerE2] using h136_ge x hx
        have hw2 : (westShearMap 1 x) 2 = x 2 := by simp [westShearMap, hMk2]
        apply hExtR3
        · simp [Function.comp, zLiftMap, mkUpperAff, hMk0, hCoeff x hx]
        · simp [Function.comp, zLiftMap, westShearMap, mkUpperAff, hMk1]
        · simp [Function.comp, zLiftMap, mkUpperAff, hMk2, hw2, hZTarget_hi (x 2) hz]
          ring
  have hVertMemImg : ∀ (U : List R3), 3 ≤ U.length → ∀ v ∈ U, v ∈ plPolyImage U := by
    intro U hLen v hv
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
    have hNe : U.length ≠ 0 := by omega
    have hn_pos : (0 : ℝ) < (U.length : ℝ) := by
      exact_mod_cast (show 0 < U.length by omega)
    have hk_lt : (k : ℝ) < (U.length : ℝ) := by exact_mod_cast hk
    refine ⟨(k : ℝ), ⟨Nat.cast_nonneg k, hk_lt⟩, ?_⟩
    unfold plCurve
    simp only [hNe, ↓reduceDIte]
    have hFloorDiv : Int.floor ((k : ℝ) / (U.length : ℝ)) = 0 := by
      rw [Int.floor_eq_iff]
      exact ⟨by simpa using div_nonneg (Nat.cast_nonneg k) (le_of_lt hn_pos),
        by simpa using (div_lt_one hn_pos).mpr hk_lt⟩
    simp only [hFloorDiv, Int.cast_zero, mul_zero, sub_zero, Int.floor_natCast, Int.toNat_natCast,
      sub_self, zero_smul, one_smul, add_zero, Nat.mod_eq_of_lt hk]
  have hSimpP : IsSimplePoly P.vertices :=
    ⟨P.three_le, fun s hs t ht heq => hSimple s t hs ht heq⟩
  have hInClosed : plPolyImage P.vertices ⊆ closedCube3 10 :=
    fun x hx i => le_of_lt (hInCube hx i)
  have hConj2 : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      lerpVerts Gs Gw s = Gs.map (westShearMap s) ∧
      IsSimplePoly (lerpVerts Gs Gw s) ∧
      plPolyImage (lerpVerts Gs Gw s) = westShearMap s '' P.image := by
    intro s _
    have hL : lerpVerts Gs Gw s = Gs.map (westShearMap s) := hLerpWest Gs s
    obtain ⟨hS, hI⟩ := subdivPoly_image_and_simple 10 (westShearMap s)
      (hWestInj s).injOn westLiftPlanes (hWestPlanes s) P.vertices hSimpP hInClosed
    rw [hL]
    exact ⟨rfl, hS, hI⟩
  have hConj3 : ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      lerpVerts Gw Gh lam = Gw.map (zLiftMap lam) ∧
      IsSimplePoly (lerpVerts Gw Gh lam) ∧
      plPolyImage (lerpVerts Gw Gh lam) = (zLiftMap lam ∘ westShearMap 1) '' P.image := by
    intro lam hlam
    have hL : lerpVerts Gw Gh lam = Gw.map (zLiftMap lam) := hLerpZ Gw lam
    have hCompMap : Gw.map (zLiftMap lam) = Gs.map (zLiftMap lam ∘ westShearMap 1) := by
      dsimp [Gw]
      rw [List.map_map]
    obtain ⟨hS, hI⟩ := subdivPoly_image_and_simple 10 (zLiftMap lam ∘ westShearMap 1)
      ((hZLiftInj lam hlam).comp (hWestInj 1)).injOn
      westLiftPlanes (hCompPlanes lam hlam) P.vertices hSimpP hInClosed
    rw [hL, hCompMap]
    exact ⟨rfl, hS, hI⟩
  have hAt1 := hConj3 1 ⟨zero_le_one, le_rfl⟩
  have hSimp_Gh : IsSimplePoly Gh := by
    have h1 := hAt1.2.1
    rwa [hAt1.1] at h1
  have hImg_Gh : plPolyImage Gh = (zLiftMap 1 ∘ westShearMap 1) '' P.image := by
    have h1 := hAt1.2.2
    rwa [hAt1.1] at h1
  have hGh_len : 3 ≤ Gh.length := hSimp_Gh.1
  refine ⟨hGh_len, hConj2, hConj3, ?_⟩
  intro P_high hPh
  have hSimp_Phigh : P_high.IsSimple := by
    intro s t hs ht heq
    rw [hPh] at hs ht heq
    exact hSimp_Gh.2 s hs t ht heq
  have hZ_Phigh : ∀ v ∈ P_high.vertices, 3 / 4 ≤ v 2 := by
    intro v hv
    rw [hPh] at hv
    have hv_img : v ∈ (zLiftMap 1 ∘ westShearMap 1) '' P.image := by
      rw [← hImg_Gh]
      exact hVertMemImg Gh hGh_len v hv
    rcases hv_img with ⟨x, hx, rfl⟩
    have hx_lo : (-416 / 1024 : ℝ) ≤ x 2 := hZ_lo x hx
    have hval : ((zLiftMap 1 ∘ westShearMap 1) x) 2 = zLiftTargetScalar (x 2) := by
      simp [Function.comp, zLiftMap, westShearMap, hMk2]
    rw [hval]
    exact hZTarget_bound (x 2) hx_lo
  have hPL_F1 : IsOrientPreservingCubePLEmbed 10 (zLiftMap 1 ∘ westShearMap 1) := by
    refine ⟨by norm_num, ?_, ?_, ⟨westLiftPlanes, hCompPlanes 1 ⟨zero_le_one, le_rfl⟩⟩⟩
    · exact ((hContZLift 1).comp (hContWest 1)).continuousOn
    · exact ((hZLiftInj 1 ⟨zero_le_one, le_rfl⟩).comp (hWestInj 1)).injOn
  obtain ⟨P_small, Q_F, A₀, hSimp_small, hSimp_QF, hDetA₀, hImg_QF, hDelta1, hQF_Qsmall⟩ :=
    cube_pl_embed_reduces_to_single_affine P hSimple 10 (by norm_num) hInCube
      (zLiftMap 1 ∘ westShearMap 1) hPL_F1
  obtain ⟨Q_small, hQsmall_verts, _, hDelta2⟩ :=
    pl_gl3_pos_affine_delta_equiv P_small hSimp_small A₀ hDetA₀
  have hDelta3 : PLDeltaEquiv Q_F Q_small := hQF_Qsmall Q_small hQsmall_verts
  have hPhigh_img : Q_F.image = P_high.image := by
    rw [hImg_QF, ← hImg_Gh]
    change plPolyImage Gh = plPolyImage P_high.vertices
    rw [hPh]
  have hDelta4 : PLDeltaEquiv Q_F P_high :=
    pl_same_image_delta_equiv Q_F P_high hSimp_QF hSimp_Phigh hPhigh_img
  have hDelta_total : PLDeltaEquiv P P_high :=
    ⟨hSimple, hSimp_Phigh,
      Relation.EqvGen.trans _ _ _ hDelta1.2.2
        (Relation.EqvGen.trans _ _ _ hDelta2.2.2
          (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hDelta3.2.2) hDelta4.2.2))⟩
  exact ⟨hSimp_Phigh, hZ_Phigh, hDelta_total⟩

