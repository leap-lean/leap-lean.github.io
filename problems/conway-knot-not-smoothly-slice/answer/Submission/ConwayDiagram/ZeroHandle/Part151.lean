import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part07

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem cut2cw_lid_rim_tie_preimage (W₁₁ M₁_ext K' M₂_ext : ZHCombMan3)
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
    D_lid = {q : ℝ × ℝ | ∃ d ∈ lidTris2D, q ∈ triHull2D d} →
    Set.InjOn Φ_star D_lid →
    (∀ d ∈ lidTris2D,
      ∃ f ∈ cut2cLidTris K' h' c₁ vMap u b, Φ_star '' (triHull2D d) ⊆ simplexCarrier (cut2cSdCard K') f) →
    (∀ r : Fin P_rim.length, ∀ β ∈ Set.Icc (0 : ℝ) 1,
      Φ_star ((1 - β) • (P_rim[r.val]'r.isLt) +
              β • (P_rim[(r.val + 1) % P_rim.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)))) =
        (1 - β) • (Pi.single (cyc_lid[r.val]'(Nat.lt_of_lt_of_eq r.isLt hLenP)) (1 : ℝ) : Fin (cut2cSdCard K') → ℝ) +
        β • (Pi.single (cyc_lid[(r.val + 1) % cyc_lid.length]'
          (Nat.mod_lt _ (Nat.zero_lt_of_lt (Nat.lt_of_lt_of_eq r.isLt hLenP)))) (1 : ℝ) : Fin (cut2cSdCard K') → ℝ)) →
    ∀ q ∈ D_lid, ∀ u' : Fin N₂, u' ≠ u →
      Ψ_lid q (vMap u') = Ψ_lid q (vMap u) →
      ∀ hlen : Q_u.length = us.length,
      ∃ i : Fin us.length,
        us[i.val]'i.isLt = u' ∧
        cut2cMkColPt 1 q ∈ cut2cDualWallSet (pFund u) us Q_u (fun v => mBotZ u v b) isInt i hlen :=
by
  intro C'₂ us Q_u isInt P_rim D_lid Ψ_lid
  intro hExc hStarSys hChains hCyc_int hCyc_bdry hLenP hLidCover hInjStar hTriStar hPhiRim
  intro q hq u' hu' hTie hlen
  
  have hExcCore : 0 < δ ∧
      (∀ τ ∈ tris₂, τ.1 ≠ τ.2.1 ∧ τ.2.1 ≠ τ.2.2 ∧ τ.2.2 ≠ τ.1) ∧
      IsFC1CombMan3 K' ∧
      Function.Injective vMap ∧
      (∀ e : Finset (Fin K'.n), e.card = 2 → e ⊆ C'₂ →
        (∃ t ∈ K'.tets, e ⊆ zhTetFinset t) →
        ∃ τ ∈ tris₂, e ⊆ {vMap τ.1, vMap τ.2.1, vMap τ.2.2}) ∧
      (∀ τ ∈ tris₂,
        let f_τ := ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n))
        (∃ t_neg ∈ K'.tets, f_τ ⊆ zhTetFinset t_neg ∧ ∀ z ∈ zhTetFinset t_neg \ f_τ, h' z < c₁) ∧
        (∃ t_pos ∈ K'.tets, f_τ ⊆ zhTetFinset t_pos ∧ ∀ z ∈ zhTetFinset t_pos \ f_τ, c₁ < h' z)) ∧
      (∀ t ∈ K'.tets, (zhTetFinset t ∩ C'₂).Nonempty →
        ∀ b_v ∈ zhTetFinset t \ C'₂, 3 * δ ≤ |h' b_v - c₁|) := by
    rcases hExc with ⟨_, _, _, _, _, hδ_pos, _, _, hStrip, hMan, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, hInjV, _, _, hEdgeFull, _, hTwoSided, _, hActiveTet, _⟩
    exact ⟨hδ_pos, hStrip.1.2.2.2.1, hMan, hInjV, hEdgeFull, hTwoSided,
      fun t ht hne => (hActiveTet t ht hne).2.2.1⟩
  clear hExc
  rcases hExcCore with ⟨hδ_pos, hTriNe, hMan, hInjV, hEdgeFull, hTwoSided, h3δ⟩
  have hStarCore : 3 ≤ us.length ∧
      ((u ∉ cyc₂_m ∧ u ∉ cyc₂_p ∧
        (combLinkArrows tris₂ u).Perm ((List.finRange us.length).map fun idx =>
          (us[idx.val]'idx.isLt,
           us[(idx.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt))))) ∨
       ((u ∈ cyc₂_m ∨ u ∈ cyc₂_p) ∧
        (combLinkArrows tris₂ u).Perm ((List.finRange (us.length - 1)).map fun idx =>
          (us[idx.val]'(Nat.lt_of_lt_of_le idx.isLt (Nat.sub_le _ _)),
           us[idx.val + 1]'(Nat.add_lt_of_lt_sub idx.isLt))))) ∧
      (∀ idx : Fin us.length,
        ((u ∉ cyc₂_m ∧ u ∉ cyc₂_p) ∨ idx.val + 1 < us.length) →
        ∃ τ ∈ tris₂,
          (u, us[idx.val]'idx.isLt,
            us[(idx.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt))) ∈
            [(τ.1, τ.2.1, τ.2.2), (τ.2.1, τ.2.2, τ.1), (τ.2.2, τ.1, τ.2.1)]) := by
    have hus_spec := hStarSys.2.1 u
    refine ⟨hus_spec.1, ?_, ?_⟩
    · rcases hus_spec.2.2.2 with ⟨h1, h2, hP⟩ | ⟨h1, _, _, _, hP⟩
      · exact Or.inl ⟨h1, h2, hP⟩
      · exact Or.inr ⟨h1, hP⟩
    · intro idx hcond
      rcases (hStarSys.2.2.2.1 u idx hcond).2 with ⟨τ, hτ, _, hmem, _⟩
      exact ⟨τ, hτ, hmem⟩
  clear hStarSys
  clear W₁₁ M₁_ext M₂_ext t₀ ι₁_ext ι_K' ι₂_ext X₁ T'_minus T'_plus T_K'_m T_K'_p T_mer S_mid₂
    g'₁_slab φ₁ r₂ r₃ s₂ v_r2₂ v_r3₂ ψ' y₂' ψ_ext sh₁ sh₂ qCtrOf
  rcases hStarCore with ⟨hus3, hLinkPerm, hSecTri⟩
  
  have hListGetEq : ∀ {α : Type} (L : List α) {a b_idx : ℕ}
      (ha : a < L.length) (hb : b_idx < L.length), a = b_idx → L[a]'ha = L[b_idx]'hb := by
    rintro _ _ _ _ _ _ rfl; rfl
  have hUsGetEq : ∀ {a b_idx : ℕ} (ha : a < us.length) (hb : b_idx < us.length),
      a = b_idx → us[a]'ha = us[b_idx]'hb := by
    rintro _ _ _ _ rfl; rfl
  have hQGetD : ∀ {idx : ℕ} (hidx : idx < us.length),
      Q_u.getD idx (pFund u) = Q_u[idx]'(Nat.lt_of_lt_of_eq hidx hlen.symm) := by
    intro idx hidx
    have hidxQ : idx < Q_u.length := Nat.lt_of_lt_of_eq hidx hlen.symm
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidxQ, Option.getD_some]
  
  have hPrevSuccMod : ∀ idx : ℕ, idx < us.length →
      (((idx + us.length - 1) % us.length) + 1) % us.length = idx := by
    intro idx hidx
    by_cases h0 : idx = 0
    · subst h0
      have hm1 : (0 + us.length - 1) % us.length = us.length - 1 := by
        rw [Nat.zero_add]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hm1, show us.length - 1 + 1 = us.length from by omega, Nat.mod_self]
    · have hm1 : (idx + us.length - 1) % us.length = idx - 1 := by
        rw [show idx + us.length - 1 = (idx - 1) + us.length from by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hm1, show idx - 1 + 1 = idx from by omega, Nat.mod_eq_of_lt hidx]
  have hPrevPosEq : ∀ idx : ℕ, 0 < idx → idx < us.length →
      (idx + us.length - 1) % us.length = idx - 1 := by
    intro idx hpos hidx
    rw [show idx + us.length - 1 = (idx - 1) + us.length from by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hNextPrevMod : ∀ idx : ℕ, idx < us.length →
      (((idx + 1) % us.length) + us.length - 1) % us.length = idx := by
    intro idx hidx
    by_cases hlt : idx + 1 < us.length
    · rw [Nat.mod_eq_of_lt hlt, hPrevPosEq (idx + 1) (by omega) hlt]
      omega
    · have heq : idx + 1 = us.length := by omega
      rw [heq, Nat.mod_self, show 0 + us.length - 1 = us.length - 1 from by omega,
        Nat.mod_eq_of_lt (by omega)]
      omega
  
  have hFlatMapIdx : ∀ {α β : Type} (L : List β) (g : β → List α),
      (L.flatMap g).length = ((L.take L.length).map (fun x => (g x).length)).sum ∧
      (((L.take 0).map (fun x => (g x).length)).sum = 0) ∧
      (∀ s (hs : s < L.length),
        ((L.take (s + 1)).map (fun x => (g x).length)).sum =
          ((L.take s).map (fun x => (g x).length)).sum + (g (L[s]'hs)).length) ∧
      (∀ s (hs : s < L.length) r (hr : r < (g (L[s]'hs)).length),
        ((L.take s).map (fun x => (g x).length)).sum + r < (L.flatMap g).length ∧
        ∀ hlt : ((L.take s).map (fun x => (g x).length)).sum + r < (L.flatMap g).length,
          (L.flatMap g)[((L.take s).map (fun x => (g x).length)).sum + r]'hlt =
            (g (L[s]'hs))[r]'hr) := by
    intro α β L g
    induction L with
    | nil =>
      refine ⟨rfl, rfl, ?_, ?_⟩
      · intro s hs; simp at hs
      · intro s hs; simp at hs
    | cons hd tl ih =>
      rcases ih with ⟨hlen_tl, _, hstep_tl, hget_tl⟩
      refine ⟨?_, rfl, ?_, ?_⟩
      · simp only [List.length_cons, List.take_succ_cons, List.flatMap_cons, List.length_append,
          List.map_cons, List.sum_cons, hlen_tl]
      · intro s hs
        cases s with
        | zero => simp
        | succ s' =>
          have hs' : s' < tl.length := Nat.lt_of_succ_lt_succ hs
          simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.getElem_cons_succ,
            hstep_tl s' hs']
          omega
      · intro s hs r hr
        cases s with
        | zero =>
          simp only [List.take_zero, List.map_nil, List.sum_nil, zero_add, List.getElem_cons_zero,
            List.flatMap_cons] at hr ⊢
          refine ⟨by rw [List.length_append]; omega, fun _ => List.getElem_append_left hr⟩
        | succ s' =>
          have hs' : s' < tl.length := Nat.lt_of_succ_lt_succ hs
          simp only [List.getElem_cons_succ] at hr ⊢
          obtain ⟨hlt', hget'⟩ := hget_tl s' hs' r hr
          have hoff : (((hd :: tl).take (s' + 1)).map (fun x => (g x).length)).sum + r =
              (g hd).length + (((tl.take s').map (fun x => (g x).length)).sum + r) := by
            simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
            omega
          refine ⟨by simp only [List.flatMap_cons, List.length_append]; omega, fun _ => ?_⟩
          have hidx_ge : (g hd).length ≤
              (((hd :: tl).take (s' + 1)).map (fun x => (g x).length)).sum + r := by omega
          simp only [List.flatMap_cons]
          rw [List.getElem_append_right hidx_ge]
          have hsub : (((hd :: tl).take (s' + 1)).map (fun x => (g x).length)).sum + r -
              (g hd).length = ((tl.take s').map (fun x => (g x).length)).sum + r := by omega
          simpa only [hsub] using hget' hlt'
  
  have hFlatMap2 : ∀ {α : Type} (m : ℕ) (a_fn b_fn : Fin m → α),
      let L := (List.finRange m).flatMap (fun r => [a_fn r, b_fn r])
      L.length = 2 * m ∧
      (∀ (r : ℕ) (hr : r < m) (h0 : 2 * r < L.length) (h1 : 2 * r + 1 < L.length),
        L[2 * r]'h0 = a_fn ⟨r, hr⟩ ∧ L[2 * r + 1]'h1 = b_fn ⟨r, hr⟩) := by
    intro α m a_fn b_fn
    have hP := hFlatMapIdx (List.finRange m) (fun r => [a_fn r, b_fn r])
    have hoff : ∀ s ≤ m,
        (((List.finRange m).take s).map (fun r => ([a_fn r, b_fn r]).length)).sum = 2 * s := by
      intro s hs
      induction s with
      | zero => simp
      | succ s' ih =>
        have hs' : s' < (List.finRange m).length := by simp; omega
        have h1 := hP.2.2.1 s' hs'
        have ih' := ih (by omega)
        rw [h1, ih']
        simp only [List.length_cons, List.length_nil]
        omega
    refine ⟨?_, ?_⟩
    · rw [hP.1, List.length_finRange, hoff m (le_refl m)]
    · intro r hr h0 h1
      have hr_len : r < (List.finRange m).length := by simp [hr]
      have hoff_r :
          (((List.finRange m).take r).map (fun x => ([a_fn x, b_fn x]).length)).sum = 2 * r :=
        hoff r (by omega)
      have hget0 := (hP.2.2.2 r hr_len 0 (by simp)).2 (by rw [hoff_r]; omega)
      have hget1 := (hP.2.2.2 r hr_len 1 (by simp)).2 (by rw [hoff_r]; omega)
      simp only [hoff_r, add_zero, List.getElem_finRange, List.getElem_cons_zero,
        List.getElem_cons_succ] at hget0 hget1
      exact ⟨hget0, hget1⟩
  
  have hIntRimSpec : ∀ (v_v : Fin K'.n)
      (tC : List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n)) (wC : List (Fin K'.n))
      (htC2 : 2 ≤ tC.length) (hwC_len : wC.length + 1 = tC.length),
      let R := cut2cIntEdgeRimSimps (vMap u) v_v tC wC
      1 ≤ wC.length ∧
      R.length = 2 * wC.length + 1 ∧
      (∀ (r : ℕ) (hr : r ≤ wC.length) (hidx : 2 * r < R.length),
        R[2 * r]'hidx = zhTetFinset (tC[r]'(by omega))) ∧
      (∀ (r : ℕ) (hr : r < wC.length) (hidx : 2 * r + 1 < R.length),
        R[2 * r + 1]'hidx = ({vMap u, v_v, wC[r]'hr} : Finset (Fin K'.n))) := by
    intro v_v tC wC htC2 hwC_len R
    have hm1 : 1 ≤ wC.length := by omega
    have hlast : tC.getLast? = some (tC[wC.length]'(by omega)) := by
      rw [List.getLast?_eq_getElem?]
      have hsub : tC.length - 1 = wC.length := by omega
      rw [hsub, List.getElem?_eq_getElem (by omega)]
    have hR_eq : R = (List.finRange wC.length).flatMap (fun r =>
        [zhTetFinset (tC.getD r.val (vMap u, vMap u, vMap u, vMap u)),
         ({vMap u, v_v, wC[r.val]'r.isLt} : Finset (Fin K'.n))]) ++
        [zhTetFinset (tC[wC.length]'(by omega))] := by
      dsimp only [R, cut2cIntEdgeRimSimps]
      rw [hlast]
    have hF2 := hFlatMap2 wC.length
      (fun r => zhTetFinset (tC.getD r.val (vMap u, vMap u, vMap u, vMap u)))
      (fun r => ({vMap u, v_v, wC[r.val]'r.isLt} : Finset (Fin K'.n)))
    have hR_len : R.length = 2 * wC.length + 1 := by
      rw [hR_eq, List.length_append, hF2.1, List.length_singleton]
    refine ⟨hm1, hR_len, ?_, ?_⟩
    · intro r hr hidx
      by_cases hlt : r < wC.length
      · have hlt2 : 2 * r < ((List.finRange wC.length).flatMap (fun x =>
            [zhTetFinset (tC.getD x.val (vMap u, vMap u, vMap u, vMap u)),
             ({vMap u, v_v, wC[x.val]'x.isLt} : Finset (Fin K'.n))])).length := by
          rw [hF2.1]; omega
        have hlt2' : 2 * r + 1 < ((List.finRange wC.length).flatMap (fun x =>
            [zhTetFinset (tC.getD x.val (vMap u, vMap u, vMap u, vMap u)),
             ({vMap u, v_v, wC[x.val]'x.isLt} : Finset (Fin K'.n))])).length := by
          rw [hF2.1]; omega
        have h0 := (hF2.2 r hlt hlt2 hlt2').1
        have hgd : tC.getD r (vMap u, vMap u, vMap u, vMap u) = tC[r]'(by omega) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        calc R[2 * r]'hidx
            = ((List.finRange wC.length).flatMap _)[2 * r]'hlt2 := by
                simp only [hR_eq]
                exact List.getElem_append_left hlt2
          _ = zhTetFinset (tC[r]'(by omega)) := by simpa only [hgd] using h0
      · have hr_eq : r = wC.length := by omega
        subst hr_eq
        have hge : ((List.finRange wC.length).flatMap (fun x =>
            [zhTetFinset (tC.getD x.val (vMap u, vMap u, vMap u, vMap u)),
             ({vMap u, v_v, wC[x.val]'x.isLt} : Finset (Fin K'.n))])).length ≤ 2 * wC.length := by
          rw [hF2.1]
        simp only [hR_eq]
        rw [List.getElem_append_right hge]
        simp [hF2.1]
    · intro r hr hidx
      have hlt2 : 2 * r < ((List.finRange wC.length).flatMap (fun x =>
          [zhTetFinset (tC.getD x.val (vMap u, vMap u, vMap u, vMap u)),
           ({vMap u, v_v, wC[x.val]'x.isLt} : Finset (Fin K'.n))])).length := by
        rw [hF2.1]; omega
      have hlt2' : 2 * r + 1 < ((List.finRange wC.length).flatMap (fun x =>
          [zhTetFinset (tC.getD x.val (vMap u, vMap u, vMap u, vMap u)),
           ({vMap u, v_v, wC[x.val]'x.isLt} : Finset (Fin K'.n))])).length := by
        rw [hF2.1]; omega
      have h1 := (hF2.2 r hr hlt2 hlt2').2
      calc R[2 * r + 1]'hidx
          = ((List.finRange wC.length).flatMap _)[2 * r + 1]'hlt2' := by
              simp only [hR_eq]
              exact List.getElem_append_left hlt2'
        _ = ({vMap u, v_v, wC[r]'hr} : Finset (Fin K'.n)) := h1
  have hBdryRimSpec : ∀ (v_v : Fin K'.n)
      (tC : List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n)) (wC : List (Fin K'.n))
      (htC1 : 1 ≤ tC.length) (hwC_len : wC.length = tC.length),
      let R := cut2cBdryEdgeRimSimps (vMap u) v_v tC wC
      1 ≤ wC.length ∧
      R.length = 2 * wC.length ∧
      (∀ (r : ℕ) (hr : r < wC.length) (h0 : 2 * r < R.length) (h1 : 2 * r + 1 < R.length),
        R[2 * r]'h0 = ({vMap u, v_v, wC[r]'hr} : Finset (Fin K'.n)) ∧
        R[2 * r + 1]'h1 = zhTetFinset (tC[r]'(by omega))) := by
    intro v_v tC wC htC1 hwC_len R
    have hm1 : 1 ≤ wC.length := by omega
    have hF2 := hFlatMap2 wC.length
      (fun r => ({vMap u, v_v, wC[r.val]'r.isLt} : Finset (Fin K'.n)))
      (fun r => zhTetFinset (tC.getD r.val (vMap u, vMap u, vMap u, vMap u)))
    refine ⟨hm1, hF2.1, ?_⟩
    intro r hr h0 h1
    obtain ⟨he0, he1⟩ := hF2.2 r hr h0 h1
    have hgd : tC.getD r (vMap u, vMap u, vMap u, vMap u) = tC[r]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact ⟨he0, he1.trans (congrArg zhTetFinset hgd)⟩
  
  have hq_cover : ∃ d ∈ lidTris2D, q ∈ triHull2D d := by
    rw [hLidCover] at hq
    exact hq
  rcases hq_cover with ⟨d_tri, hd_mem, hq_in_d⟩
  rcases hTriStar d_tri hd_mem with ⟨f, hf_mem, hPhi_sub⟩
  set w := Φ_star q
  have hw_car : w ∈ simplexCarrier (cut2cSdCard K') f :=
    hPhi_sub (Set.mem_image_of_mem Φ_star hq_in_d)
  simp only [cut2cLidTris, List.mem_map, Finset.mem_toList] at hf_mem
  rcases hf_mem with ⟨⟨⟨s₁, s₂_f, s₃⟩, hfl_mem⟩, _, hfeq⟩
  have hfl_filt : (s₁, s₂_f, s₃) ∈ cut2cSdFinset K' ×ˢ (cut2cSdFinset K' ×ˢ cut2cSdFinset K') ∧
      (s₁.card = 2 ∧ vMap u ∈ s₁ ∧ (∃ w_v ∈ s₁ \ C'₂, cut2cSidePred h' c₁ b w_v) ∧
       s₁ ⊂ s₂_f ∧ s₂_f ⊂ s₃ ∧ (∃ t ∈ K'.tets, s₃ = zhTetFinset t)) := by
    have hfl_copy := hfl_mem
    dsimp only [cut2cLidFlagFinset] at hfl_copy
    classical
    have hfl1 := Finset.mem_filter.mp hfl_copy
    refine ⟨hfl1.1, hfl1.2.1, hfl1.2.2.1, ?_, hfl1.2.2.2.2.1, hfl1.2.2.2.2.2.1, hfl1.2.2.2.2.2.2⟩
    rcases hfl1.2.2.2.1 with ⟨w_v, hw_v, hside_v⟩
    refine ⟨w_v, ?_, hside_v⟩
    simp only [C'₂, Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and] at hw_v ⊢
    exact hw_v
  have hs1_sd : s₁ ∈ cut2cSdFinset K' := (Finset.mem_product.mp hfl_filt.1).1
  have hs2_sd : s₂_f ∈ cut2cSdFinset K' :=
    (Finset.mem_product.mp (Finset.mem_product.mp hfl_filt.1).2).1
  have hs3_sd : s₃ ∈ cut2cSdFinset K' :=
    (Finset.mem_product.mp (Finset.mem_product.mp hfl_filt.1).2).2
  rcases hfl_filt.2 with ⟨hs1_card, hv_u_s1, ⟨w₀, hw₀_s1_diff, hw₀_side⟩,
    hs12_ssub, hs23_ssub, ⟨t_tet, ht_tet, hs3_eq⟩⟩
  set v_u := vMap u
  have hv_u_C : v_u ∈ C'₂ := Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩
  have hw₀_s1 : w₀ ∈ s₁ := (Finset.mem_sdiff.mp hw₀_s1_diff).1
  have hw₀_notC : w₀ ∉ C'₂ := (Finset.mem_sdiff.mp hw₀_s1_diff).2
  have hvu_ne_w0 : v_u ≠ w₀ := fun h => hw₀_notC (h ▸ hv_u_C)
  have hs1_eq : s₁ = {v_u, w₀} := by
    have hsub : ({v_u, w₀} : Finset (Fin K'.n)) ⊆ s₁ := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hvu_ne_w0]; omega)).symm
  have hs3_card : s₃.card = 4 := by
    rw [hs3_eq]
    exact hMan.2.2.1 t_tet ht_tet
  have hs2_card : s₂_f.card = 3 := by
    have hlt12 : s₁.card < s₂_f.card := Finset.card_lt_card hs12_ssub
    have hlt23 : s₂_f.card < s₃.card := Finset.card_lt_card hs23_ssub
    omega
  set j₁ : Fin (cut2cSdCard K') := cut2cSdEquiv K' ⟨s₁, hs1_sd⟩
  set j₂ : Fin (cut2cSdCard K') := cut2cSdEquiv K' ⟨s₂_f, hs2_sd⟩
  set j₃ : Fin (cut2cSdCard K') := cut2cSdEquiv K' ⟨s₃, hs3_sd⟩
  have hf_eq_j : f = {j₁, j₂, j₃} := hfeq.symm
  have hj12 : j₁ ≠ j₂ := by
    intro h
    have hs_eq : s₁ = s₂_f := congrArg Subtype.val ((cut2cSdEquiv K').injective h)
    have hc_eq : s₁.card = s₂_f.card := congrArg Finset.card hs_eq
    omega
  have hj13 : j₁ ≠ j₃ := by
    intro h
    have hs_eq : s₁ = s₃ := congrArg Subtype.val ((cut2cSdEquiv K').injective h)
    have hc_eq : s₁.card = s₃.card := congrArg Finset.card hs_eq
    omega
  have hj23 : j₂ ≠ j₃ := by
    intro h
    have hs_eq : s₂_f = s₃ := congrArg Subtype.val ((cut2cSdEquiv K').injective h)
    have hc_eq : s₂_f.card = s₃.card := congrArg Finset.card hs_eq
    omega
  
  rw [hf_eq_j] at hw_car
  rcases hw_car with ⟨hw_nonneg, hw_sum, hw_supp⟩
  set c₁_w : ℝ := w j₁
  set c₂_w : ℝ := w j₂
  set c₃_w : ℝ := w j₃
  have hc1_nn : 0 ≤ c₁_w := hw_nonneg j₁
  have hc2_nn : 0 ≤ c₂_w := hw_nonneg j₂
  have hc3_nn : 0 ≤ c₃_w := hw_nonneg j₃
  have hw_decomp : w = c₁_w • (Pi.single j₁ (1 : ℝ) : Fin (cut2cSdCard K') → ℝ) +
      c₂_w • (Pi.single j₂ (1 : ℝ) : Fin (cut2cSdCard K') → ℝ) +
      c₃_w • (Pi.single j₃ (1 : ℝ) : Fin (cut2cSdCard K') → ℝ) := by
    ext x
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    by_cases hx1 : x = j₁
    · subst hx1; simp [c₁_w, hj12, hj13]
    · by_cases hx2 : x = j₂
      · subst hx2; simp [c₂_w, hj12.symm, hj23]
      · by_cases hx3 : x = j₃
        · subst hx3; simp [c₃_w, hj13.symm, hj23.symm]
        · have hnot : x ∉ ({j₁, j₂, j₃} : Finset (Fin (cut2cSdCard K'))) := by
            simp [hx1, hx2, hx3]
          simp [hw_supp x hnot, hx1, hx2, hx3]
  have hc_sum : c₁_w + c₂_w + c₃_w = 1 := by
    have hsum' : (∑ x : Fin (cut2cSdCard K'), w x) = c₁_w + c₂_w + c₃_w := by
      rw [hw_decomp]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      have hsingle : ∀ j : Fin (cut2cSdCard K'),
          (∑ x : Fin (cut2cSdCard K'), (Pi.single j (1 : ℝ) : Fin (cut2cSdCard K') → ℝ) x) = 1 := by
        intro j
        rw [Fintype.sum_eq_single j]
        · simp
        · intro x hxj; simp [Pi.single_eq_of_ne hxj]
      rw [hsingle j₁, hsingle j₂, hsingle j₃]
      ring
    linarith
  have hInclSingle : ∀ j : Fin (cut2cSdCard K'),
      cut2cSdWeightedIncl K' h' c₁ δ C'₂ (Pi.single j (1 : ℝ)) =
        cut2cFlagPt K'.n h' c₁ δ C'₂ ((cut2cSdEquiv K').symm j).1 := by
    intro j
    change (∑ x : Fin (cut2cSdCard K'),
      ((Pi.single j (1 : ℝ) : Fin (cut2cSdCard K') → ℝ) x) •
        cut2cFlagPt K'.n h' c₁ δ C'₂ ((cut2cSdEquiv K').symm x).1) = _
    rw [Fintype.sum_eq_single j]
    · simp
    · intro x hxj; simp [Pi.single_eq_of_ne hxj]
  have hΨ_decomp : Ψ_lid q =
      c₁_w • cut2cFlagPt K'.n h' c₁ δ C'₂ s₁ +
      c₂_w • cut2cFlagPt K'.n h' c₁ δ C'₂ s₂_f +
      c₃_w • cut2cFlagPt K'.n h' c₁ δ C'₂ s₃ := by
    change cut2cSdWeightedIncl K' h' c₁ δ C'₂ w = _
    rw [hw_decomp, map_add, map_add, map_smul, map_smul, map_smul,
      hInclSingle j₁, hInclSingle j₂, hInclSingle j₃]
    simp [j₁, j₂, j₃]
  
  have ht_nonempty : (zhTetFinset t_tet ∩ C'₂).Nonempty :=
    ⟨v_u, Finset.mem_inter.mpr ⟨hs3_eq ▸ hs12_ssub.1.trans hs23_ssub.1 hv_u_s1, hv_u_C⟩⟩
  have hFlagLaw : ∀ s : Finset (Fin K'.n), s₁ ⊆ s → s ⊆ s₃ →
      let p := cut2cFlagPt K'.n h' c₁ δ C'₂ s
      0 < p v_u ∧ ∀ x ∈ C'₂, (x ∈ s → p x = p v_u) ∧ (x ∉ s → p x = 0) := by
    intro s hs_lo hs_hi p
    set sA := s ∩ C'₂
    set sB := s \ C'₂
    have hv_uA : v_u ∈ sA := Finset.mem_inter.mpr ⟨hs_lo hv_u_s1, hv_u_C⟩
    have hw₀B : w₀ ∈ sB := Finset.mem_sdiff.mpr ⟨hs_lo hw₀_s1, hw₀_notC⟩
    have hsA_pos : 0 < sA.card := Finset.card_pos.mpr ⟨v_u, hv_uA⟩
    have hsB_pos : 0 < sB.card := Finset.card_pos.mpr ⟨w₀, hw₀B⟩
    have hsB_ne : sB.card ≠ 0 := Nat.ne_of_gt hsB_pos
    have hp_eval : ∀ x ∈ C'₂, p x = ((sA.card : ℝ) * (sB.card : ℝ))⁻¹ *
        ∑ a ∈ sA, ∑ b_v ∈ sB, (1 - δ / |h' b_v - c₁|) * (if x = a then (1 : ℝ) else 0) := by
      intro x hx
      dsimp only [p, cut2cFlagPt]
      rw [if_neg hsB_ne]
      simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, cut2cCrossPt, Pi.add_apply,
        Pi.single_apply]
      congr 1
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b_v hb_v => ?_
      have hxb : x ≠ b_v := fun h => (Finset.mem_sdiff.mp hb_v).2 (h ▸ hx)
      simp [hxb]
    have hterm_pos : ∀ b_v ∈ sB, 0 < 1 - δ / |h' b_v - c₁| := by
      intro b_v hb_v
      have hb_tet : b_v ∈ zhTetFinset t_tet \ C'₂ := by
        refine Finset.mem_sdiff.mpr ⟨?_, (Finset.mem_sdiff.mp hb_v).2⟩
        exact hs3_eq ▸ hs_hi (Finset.mem_sdiff.mp hb_v).1
      have hsep := h3δ t_tet ht_tet ht_nonempty b_v hb_tet
      have habs_pos : 0 < |h' b_v - c₁| := by linarith
      have hdiv : δ / |h' b_v - c₁| < 1 := (div_lt_one habs_pos).mpr (by linarith)
      linarith
    have hp_in : ∀ x ∈ sA, p x = ((sA.card : ℝ) * (sB.card : ℝ))⁻¹ *
        ∑ b_v ∈ sB, (1 - δ / |h' b_v - c₁|) := by
      intro x hxA
      rw [hp_eval x (Finset.mem_inter.mp hxA).2]
      congr 1
      rw [Finset.sum_eq_single x]
      · simp
      · intro a _ hax
        have hne : x ≠ a := hax.symm
        simp [hne]
      · intro hx_not; exact absurd hxA hx_not
    refine ⟨?_, ?_⟩
    · rw [hp_in v_u hv_uA]
      exact mul_pos (inv_pos.mpr (mul_pos (Nat.cast_pos.mpr hsA_pos) (Nat.cast_pos.mpr hsB_pos)))
        (Finset.sum_pos hterm_pos ⟨w₀, hw₀B⟩)
    · intro x hxC
      refine ⟨fun hxs => ?_, fun hxs => ?_⟩
      · rw [hp_in x (Finset.mem_inter.mpr ⟨hxs, hxC⟩), hp_in v_u hv_uA]
      · rw [hp_eval x hxC]
        have hzero : (∑ a ∈ sA, ∑ b_v ∈ sB,
            (1 - δ / |h' b_v - c₁|) * (if x = a then (1 : ℝ) else 0)) = 0 := by
          refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b_v _ => ?_
          have hxa : x ≠ a := fun h => hxs (h ▸ (Finset.mem_inter.mp ha).1)
          simp [hxa]
        rw [hzero, mul_zero]
  set v' := vMap u'
  have hv'_C : v' ∈ C'₂ := Finset.mem_image.mpr ⟨u', Finset.mem_univ u', rfl⟩
  have hv'_ne_vu : v' ≠ v_u := fun h => hu' (hInjV h)
  have hv'_ne_w0 : v' ≠ w₀ := fun h => hw₀_notC (h ▸ hv'_C)
  have hv'_not_s1 : v' ∉ s₁ := by
    rw [hs1_eq]
    simp [hv'_ne_vu, hv'_ne_w0]
  obtain ⟨hp1_pos, hp1_law⟩ := hFlagLaw s₁ Finset.Subset.rfl (hs12_ssub.1.trans hs23_ssub.1)
  obtain ⟨hp2_pos, hp2_law⟩ := hFlagLaw s₂_f hs12_ssub.1 hs23_ssub.1
  obtain ⟨hp3_pos, hp3_law⟩ := hFlagLaw s₃ (hs12_ssub.1.trans hs23_ssub.1) Finset.Subset.rfl
  set p₁ := cut2cFlagPt K'.n h' c₁ δ C'₂ s₁
  set p₂ := cut2cFlagPt K'.n h' c₁ δ C'₂ s₂_f
  set p₃ := cut2cFlagPt K'.n h' c₁ δ C'₂ s₃
  have hp1_v' : p₁ v' = 0 := (hp1_law v' hv'_C).2 hv'_not_s1
  have hp2_le : p₂ v' ≤ p₂ v_u := by
    by_cases h : v' ∈ s₂_f
    · exact le_of_eq ((hp2_law v' hv'_C).1 h)
    · rw [(hp2_law v' hv'_C).2 h]; linarith
  have hp3_le : p₃ v' ≤ p₃ v_u := by
    by_cases h : v' ∈ s₃
    · exact le_of_eq ((hp3_law v' hv'_C).1 h)
    · rw [(hp3_law v' hv'_C).2 h]; linarith
  have hTie_diff : c₁_w * p₁ v_u + c₂_w * (p₂ v_u - p₂ v') + c₃_w * (p₃ v_u - p₃ v') = 0 := by
    have h1 : Ψ_lid q v' = c₁_w * p₁ v' + c₂_w * p₂ v' + c₃_w * p₃ v' := by
      rw [hΨ_decomp]; simp [p₁, p₂, p₃]
    have h2 : Ψ_lid q v_u = c₁_w * p₁ v_u + c₂_w * p₂ v_u + c₃_w * p₃ v_u := by
      rw [hΨ_decomp]; simp [p₁, p₂, p₃]
    rw [hp1_v'] at h1
    linarith
  have hc1_zero : c₁_w = 0 := by
    have ht2 : 0 ≤ c₂_w * (p₂ v_u - p₂ v') := mul_nonneg hc2_nn (by linarith)
    have ht3 : 0 ≤ c₃_w * (p₃ v_u - p₃ v') := mul_nonneg hc3_nn (by linarith)
    nlinarith
  have hc23_sum : c₂_w + c₃_w = 1 := by linarith
  have hc2_mem : 0 < c₂_w → v' ∈ s₂_f := by
    intro hc2_pos
    by_contra hnot
    have hp2_v' : p₂ v' = 0 := (hp2_law v' hv'_C).2 hnot
    have ht3 : 0 ≤ c₃_w * (p₃ v_u - p₃ v') := mul_nonneg hc3_nn (by linarith)
    nlinarith
  have hc3_mem : 0 < c₃_w → v' ∈ s₃ := by
    intro hc3_pos
    by_contra hnot
    have hp3_v' : p₃ v' = 0 := (hp3_law v' hv'_C).2 hnot
    have ht2 : 0 ≤ c₂_w * (p₂ v_u - p₂ v') := mul_nonneg hc2_nn (by linarith)
    nlinarith
  have hv'_s3 : v' ∈ s₃ := by
    by_cases hc2_pos : 0 < c₂_w
    · exact hs23_ssub.1 (hc2_mem hc2_pos)
    · have hc3_pos : 0 < c₃_w := by linarith
      exact hc3_mem hc3_pos
  have hs2_of_pos : 0 < c₂_w → s₂_f = {v_u, v', w₀} := by
    intro hc2_pos
    have hv'_s2 : v' ∈ s₂_f := hc2_mem hc2_pos
    have hsub : ({v_u, v', w₀} : Finset (Fin K'.n)) ⊆ s₂_f := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact hs12_ssub.1 hv_u_s1
      · exact hv'_s2
      · exact hs12_ssub.1 hw₀_s1
    have hcard3 : ({v_u, v', w₀} : Finset (Fin K'.n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hv'_ne_vu.symm, hvu_ne_w0]),
        Finset.card_pair hv'_ne_w0]
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hw_eq23 : w = c₂_w • (Pi.single j₂ (1 : ℝ) : Fin (cut2cSdCard K') → ℝ) +
      c₃_w • (Pi.single j₃ (1 : ℝ) : Fin (cut2cSdCard K') → ℝ) := by
    rw [hw_decomp, hc1_zero, zero_smul, zero_add]
  have hSdSymmEq : ∀ (c : Fin (cut2cSdCard K')) {s : Finset (Fin K'.n)}
      (hs : s ∈ cut2cSdFinset K'),
      ((cut2cSdEquiv K').symm c).1 = s → c = cut2cSdEquiv K' ⟨s, hs⟩ := by
    intro c s hs hc
    apply (cut2cSdEquiv K').symm.injective
    rw [Equiv.symm_apply_apply]
    exact Subtype.ext hc
  
  have hExistNeighbor : ∃ i : Fin us.length, us[i.val]'i.isLt = u' := by
    have he_subC : ({v_u, v'} : Finset (Fin K'.n)) ⊆ C'₂ := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have he_subTet : ({v_u, v'} : Finset (Fin K'.n)) ⊆ zhTetFinset t_tet := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hs3_eq ▸ (hs12_ssub.1.trans hs23_ssub.1 hv_u_s1)
      · exact hs3_eq ▸ hv'_s3
    rcases hEdgeFull {v_u, v'} (Finset.card_pair hv'_ne_vu.symm) he_subC
      ⟨t_tet, ht_tet, he_subTet⟩ with ⟨τ, hτ, he_τ⟩
    have hu_in_τ : u ∈ ({τ.1, τ.2.1, τ.2.2} : Finset (Fin N₂)) := by
      have h1 := he_τ (by simp : v_u ∈ ({v_u, v'} : Finset (Fin K'.n)))
      simp only [v_u, Finset.mem_insert, Finset.mem_singleton, hInjV.eq_iff] at h1 ⊢
      exact h1
    have hu'_in_τ : u' ∈ ({τ.1, τ.2.1, τ.2.2} : Finset (Fin N₂)) := by
      have h1 := he_τ (by simp : v' ∈ ({v_u, v'} : Finset (Fin K'.n)))
      simp only [v', Finset.mem_insert, Finset.mem_singleton, hInjV.eq_iff] at h1 ⊢
      exact h1
    have hArrow : ∃ xy ∈ combLinkArrows tris₂ u, u' = xy.1 ∨ u' = xy.2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in_τ hu'_in_τ
      by_cases h1 : u = τ.1
      · refine ⟨(τ.2.1, τ.2.2), ?_, ?_⟩
        · simp only [combLinkArrows, List.mem_filterMap]
          exact ⟨τ, hτ, by rw [if_pos h1]⟩
        · rcases hu'_in_τ with rfl | rfl | rfl
          · exact absurd h1.symm hu'
          · exact Or.inl rfl
          · exact Or.inr rfl
      · by_cases h2 : u = τ.2.1
        · refine ⟨(τ.2.2, τ.1), ?_, ?_⟩
          · simp only [combLinkArrows, List.mem_filterMap]
            exact ⟨τ, hτ, by rw [if_neg h1, if_pos h2]⟩
          · rcases hu'_in_τ with rfl | rfl | rfl
            · exact Or.inr rfl
            · exact absurd h2.symm hu'
            · exact Or.inl rfl
        · have h3 : u = τ.2.2 := by
            rcases hu_in_τ with h | h | h
            · exact absurd h h1
            · exact absurd h h2
            · exact h
          refine ⟨(τ.1, τ.2.1), ?_, ?_⟩
          · simp only [combLinkArrows, List.mem_filterMap]
            exact ⟨τ, hτ, by rw [if_neg h1, if_neg h2, if_pos h3]⟩
          · rcases hu'_in_τ with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd h3.symm hu'
    rcases hArrow with ⟨⟨x_a, y_a⟩, hxy_mem, hu'_xy⟩
    rcases hLinkPerm with ⟨_, _, hPerm⟩ | ⟨_, hPerm⟩
    · have hxy_map := hPerm.mem_iff.mp hxy_mem
      simp only [List.mem_map, List.mem_finRange, true_and, Prod.mk.injEq] at hxy_map
      rcases hxy_map with ⟨idx, rfl, rfl⟩
      rcases hu'_xy with rfl | rfl
      · exact ⟨idx, rfl⟩
      · exact ⟨⟨(idx.val + 1) % us.length, Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt)⟩, rfl⟩
    · have hxy_map := hPerm.mem_iff.mp hxy_mem
      simp only [List.mem_map, List.mem_finRange, true_and, Prod.mk.injEq] at hxy_map
      rcases hxy_map with ⟨idx, rfl, rfl⟩
      rcases hu'_xy with rfl | rfl
      · exact ⟨⟨idx.val, Nat.lt_of_lt_of_le idx.isLt (Nat.sub_le _ _)⟩, rfl⟩
      · exact ⟨⟨idx.val + 1, Nat.add_lt_of_lt_sub idx.isLt⟩, rfl⟩
  rcases hExistNeighbor with ⟨i, hui⟩
  refine ⟨i, hui, ?_⟩
  set v := us[i.val]'i.isLt
  have hv_eq_v' : vMap v = v' := congrArg vMap hui
  
  have hCornerUnique : ∀ τ ∈ tris₂,
      let f_τ : Finset (Fin K'.n) := {vMap τ.1, vMap τ.2.1, vMap τ.2.2}
      ∀ t_L ∈ K'.tets, ∀ t_R ∈ K'.tets, ∀ w_L w_R : Fin K'.n,
        w_L ∉ C'₂ → cut2cSidePred h' c₁ b w_L →
        w_R ∉ C'₂ → cut2cSidePred h' c₁ b w_R →
        zhTetFinset t_L = {vMap τ.1, vMap τ.2.1, vMap τ.2.2, w_L} →
        zhTetFinset t_R = {vMap τ.1, vMap τ.2.1, vMap τ.2.2, w_R} →
        zhTetFinset t_L = zhTetFinset t_R := by
    intro τ hτ f_τ t_L ht_L t_R ht_R w_L w_R hwL_notC hwL_side hwR_notC hwR_side htL_eq htR_eq
    rcases hTriNe τ hτ with ⟨hne12, hne23, hne31⟩
    have hf_card : f_τ.card = 3 := by
      dsimp only [f_τ]
      rw [Finset.card_insert_of_notMem (by simp [hInjV.eq_iff, hne12, hne31.symm]),
        Finset.card_pair (fun h => hne23 (hInjV h))]
    have hf_subC : f_τ ⊆ C'₂ := by
      intro z hz
      simp only [f_τ, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> exact Finset.mem_image_of_mem vMap (Finset.mem_univ _)
    have hf_subL : f_τ ⊆ zhTetFinset t_L := by
      rw [htL_eq]
      intro z hz
      simp only [f_τ, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with rfl | rfl | rfl <;> simp
    have hf_subR : f_τ ⊆ zhTetFinset t_R := by
      rw [htR_eq]
      intro z hz
      simp only [f_τ, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with rfl | rfl | rfl <;> simp
    have hOpp : ∃ t_opp ∈ K'.tets, f_τ ⊆ zhTetFinset t_opp ∧ t_L ≠ t_opp ∧ t_R ≠ t_opp := by
      cases b with
      | false =>
        rcases (hTwoSided τ hτ).2 with ⟨t_pos, ht_pos, hf_pos, hpos_gt⟩
        refine ⟨t_pos, ht_pos, hf_pos, ?_, ?_⟩
        · intro heq
          have hwL_in : w_L ∈ zhTetFinset t_pos \ f_τ := by
            rw [← heq, htL_eq]
            exact Finset.mem_sdiff.mpr ⟨by simp, fun h => hwL_notC (hf_subC h)⟩
          have hgt := hpos_gt w_L hwL_in
          dsimp only [cut2cSidePred] at hwL_side
          simp at hwL_side
          linarith
        · intro heq
          have hwR_in : w_R ∈ zhTetFinset t_pos \ f_τ := by
            rw [← heq, htR_eq]
            exact Finset.mem_sdiff.mpr ⟨by simp, fun h => hwR_notC (hf_subC h)⟩
          have hgt := hpos_gt w_R hwR_in
          dsimp only [cut2cSidePred] at hwR_side
          simp at hwR_side
          linarith
      | true =>
        rcases (hTwoSided τ hτ).1 with ⟨t_neg, ht_neg, hf_neg, hneg_lt⟩
        refine ⟨t_neg, ht_neg, hf_neg, ?_, ?_⟩
        · intro heq
          have hwL_in : w_L ∈ zhTetFinset t_neg \ f_τ := by
            rw [← heq, htL_eq]
            exact Finset.mem_sdiff.mpr ⟨by simp, fun h => hwL_notC (hf_subC h)⟩
          have hlt := hneg_lt w_L hwL_in
          dsimp only [cut2cSidePred] at hwL_side
          simp at hwL_side
          linarith
        · intro heq
          have hwR_in : w_R ∈ zhTetFinset t_neg \ f_τ := by
            rw [← heq, htR_eq]
            exact Finset.mem_sdiff.mpr ⟨by simp, fun h => hwR_notC (hf_subC h)⟩
          have hlt := hneg_lt w_R hwR_in
          dsimp only [cut2cSidePred] at hwR_side
          simp at hwR_side
          linarith
    rcases hOpp with ⟨t_opp, ht_opp, hf_opp, hL_ne_opp, hR_ne_opp⟩
    set L_f := K'.tets.filter (fun t => decide (f_τ ⊆ zhTetFinset t))
    have hLf_nd : L_f.Nodup := (List.Nodup.of_map zhTetFinset hMan.2.1).filter _
    have hLf_len : L_f.length = 1 ∨ L_f.length = 2 :=
      hMan.2.2.2.2.1 f_τ hf_card ⟨t_L, ht_L, hf_subL⟩
    have hLf_card : L_f.toFinset.card ≤ 2 := by
      rw [List.toFinset_card_of_nodup hLf_nd]
      omega
    have ht_eq : t_L = t_R := by
      by_contra hLR
      have hsub3 : ({t_L, t_R, t_opp} : Finset _) ⊆ L_f.toFinset := by
        intro t ht_in
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht_in
        rw [List.mem_toFinset, List.mem_filter]
        rcases ht_in with rfl | rfl | rfl
        · exact ⟨ht_L, decide_eq_true hf_subL⟩
        · exact ⟨ht_R, decide_eq_true hf_subR⟩
        · exact ⟨ht_opp, decide_eq_true hf_opp⟩
      have hcard3 : ({t_L, t_R, t_opp} : Finset _).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hLR, hL_ne_opp]),
          Finset.card_pair hR_ne_opp]
      have hle := Finset.card_le_card hsub3
      omega
    rw [ht_eq]
  
  have hShiftEdges : ∀ {a x y : Fin N₂} {τ : CombTri N₂},
      (a, x, y) ∈ [(τ.1, τ.2.1, τ.2.2), (τ.2.1, τ.2.2, τ.1), (τ.2.2, τ.1, τ.2.1)] →
      (a, x) ∈ [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)] ∧
      (y, a) ∈ [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)] := by
    intro a x y τ hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem ⊢
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
  
  have hSubSegSpec : ∀ (X Y : ℝ × ℝ) (S : ℕ),
      (cut2cwSubSegPts X Y S).length = S ∧
      (∀ h0 : 0 < S, (cut2cwSubSegPts X Y S)[0]'(by simp [cut2cwSubSegPts, h0]) = X) ∧
      (∀ (r : ℕ) (hr : r < S),
        (cut2cwSubSegPts X Y S)[r]'(by simp [cut2cwSubSegPts, hr]) ∈ segment ℝ X Y) := by
    intro X Y S
    refine ⟨by simp [cut2cwSubSegPts], fun h0 => by simp [cut2cwSubSegPts], ?_⟩
    intro r hr
    simp only [cut2cwSubSegPts, List.getElem_map, List.getElem_finRange]
    have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr (by omega)
    have hα0 : 0 ≤ (r : ℝ) / (S : ℝ) := div_nonneg (Nat.cast_nonneg r) (le_of_lt hS_pos)
    have hα1 : (r : ℝ) / (S : ℝ) ≤ 1 := (div_le_one hS_pos).mpr (Nat.cast_le.mpr (by omega))
    exact ⟨1 - (r : ℝ) / (S : ℝ), (r : ℝ) / (S : ℝ),
      sub_nonneg.mpr hα1, hα0, sub_add_cancel _ _, rfl⟩
  have hMkColSeg : ∀ {X Y q' : ℝ × ℝ}, q' ∈ segment ℝ X Y →
      cut2cMkColPt 1 q' ∈ segment ℝ (cut2cMkColPt 1 X) (cut2cMkColPt 1 Y) := by
    rintro X Y q' ⟨a, b_w, ha, hb, hab, rfl⟩
    refine ⟨a, b_w, ha, hb, hab, ?_⟩
    ext k_ax
    simp only [cut2cMkColPt, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      WithLp.ofLp_toLp]
    fin_cases k_ax <;> (simp; try linarith)
  have hRightSeg : (isInt = true ∨ 0 < i.val) →
      let prev := (i.val + us.length - 1) % us.length
      let A := Q_u[prev]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen.symm)
      let B := Q_u[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm)
      let c_R := (1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B
      let m_B : ℝ × ℝ := (((pFund u).1 + B.1) / 2, mBotZ u v b)
      ∀ q' ∈ segment ℝ c_R m_B,
        q' ∈ D_lid ∧
        cut2cMkColPt 1 q' ∈
          cut2cDualWallSet (pFund u) us Q_u (fun z => mBotZ u z b) isInt i hlen := by
    intro hcond prev A B c_R m_B q' hq'_seg
    have hprev_lt : prev < us.length := Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)
    have hnext_prev : (prev + 1) % us.length = i.val := hPrevSuccMod i.val i.isLt
    have hprev_active : isInt = true ∨ prev + 1 < us.length := by
      rcases hcond with hInt | hpos
      · exact Or.inl hInt
      · right
        have hp_eq : prev = i.val - 1 := hPrevPosEq i.val hpos i.isLt
        omega
    refine ⟨?_, ?_⟩
    · dsimp only [D_lid, cut2cwLidSetP0]
      refine ⟨(pFund u, c_R, m_B), ?_, ?_⟩
      · simp only [cut2cwLidSectorsP0, List.mem_flatMap, List.mem_finRange, true_and]
        refine ⟨⟨prev, hprev_lt⟩, ?_⟩
        rw [if_pos hprev_active]
        have hvC : us[(prev + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hprev_lt)) = v :=
          hUsGetEq _ i.isLt hnext_prev
        have hBp : Q_u.getD prev (pFund u) = A := hQGetD hprev_lt
        have hCp : Q_u.getD ((prev + 1) % us.length) (pFund u) = B := by
          rw [hnext_prev]; exact hQGetD i.isLt
        simp only [hvC, hBp, hCp, List.mem_cons, List.not_mem_nil, or_false]
        exact Or.inr rfl
      · exact segment_subset_convexHull (by simp) (by simp) hq'_seg
    · dsimp only [cut2cDualWallSet]
      apply Or.inl
      rw [if_pos hcond]
      apply Or.inr
      exact segment_subset_convexHull
        (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        (hMkColSeg hq'_seg)
  have hLeftSeg : (isInt = true ∨ i.val + 1 < us.length) →
      let next := (i.val + 1) % us.length
      let B := Q_u[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm)
      let C := Q_u[next]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen.symm)
      let m_B : ℝ × ℝ := (((pFund u).1 + B.1) / 2, mBotZ u v b)
      let c_L := (1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
      ∀ q' ∈ segment ℝ m_B c_L,
        q' ∈ D_lid ∧
        cut2cMkColPt 1 q' ∈
          cut2cDualWallSet (pFund u) us Q_u (fun z => mBotZ u z b) isInt i hlen := by
    intro hcond next B C m_B c_L q' hq'_seg
    have hnext_lt : next < us.length := Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)
    refine ⟨?_, ?_⟩
    · dsimp only [D_lid, cut2cwLidSetP0]
      refine ⟨(pFund u, m_B, c_L), ?_, ?_⟩
      · simp only [cut2cwLidSectorsP0, List.mem_flatMap, List.mem_finRange, true_and]
        refine ⟨i, ?_⟩
        rw [if_pos hcond]
        have hBi : Q_u.getD i.val (pFund u) = B := hQGetD i.isLt
        have hCi : Q_u.getD ((i.val + 1) % us.length) (pFund u) = C := hQGetD hnext_lt
        simp only [hBi, hCi, List.mem_cons, List.not_mem_nil, or_false]
        exact Or.inl rfl
      · exact segment_subset_convexHull (by simp) (by simp) hq'_seg
    · dsimp only [cut2cDualWallSet]
      apply Or.inr
      rw [if_pos hcond]
      apply Or.inr
      have hq'_symm : q' ∈ segment ℝ c_L m_B := by rwa [segment_symm]
      exact segment_subset_convexHull
        (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        (hMkColSeg hq'_symm)
  
  have hIntEdgeStep :
      ((u ∉ cyc₂_m ∧ u ∉ cyc₂_p) ∨ (i.val ≠ 0 ∧ i.val ≠ us.length - 1)) →
      IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u v b
        (tChainInt u v b) (wChainInt u v b) →
      let R_i := cut2cIntEdgeRimSimps v_u (vMap v) (tChainInt u v b) (wChainInt u v b)
      ∃ (j : ℕ) (hj : j < 2 * (wChainInt u v b).length) (hj1 : j + 1 < R_i.length) (β : ℝ),
        β ∈ Set.Icc (0 : ℝ) 1 ∧
        ∀ c₀ c₁' : Fin (cut2cSdCard K'),
          ((cut2cSdEquiv K').symm c₀).1 = R_i[j]'(Nat.lt_trans (Nat.lt_succ_self j) hj1) →
          ((cut2cSdEquiv K').symm c₁').1 = R_i[j + 1]'hj1 →
          w = (1 - β) • (Pi.single c₀ (1 : ℝ) : Fin (cut2cSdCard K') → ℝ) +
              β • (Pi.single c₁' (1 : ℝ) : Fin (cut2cSdCard K') → ℝ) := by
    intro hReg hCh R_i
    set tC := tChainInt u v b
    set wC := wChainInt u v b
    set m := wC.length with hm_def
    obtain ⟨_, _, _, htC2, hwC_len, _, _, _, ht_iff, hFirst, hMid, hLast⟩ := hCh
    obtain ⟨hm1, hRi_len, hRi_even, hRi_odd⟩ := hIntRimSpec (vMap v) tC wC htC2 hwC_len
    have hRi_len' : R_i.length = 2 * m + 1 := hRi_len
    have ht_in_tC : t_tet ∈ tC := by
      apply (ht_iff t_tet).mp
      refine ⟨ht_tet, ?_, w₀, ?_, hw₀_side⟩
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hs3_eq ▸ (hs12_ssub.1.trans hs23_ssub.1 hv_u_s1)
        · rw [hv_eq_v']; exact hs3_eq ▸ hv'_s3
      · exact Finset.mem_sdiff.mpr ⟨hs3_eq ▸ (hs12_ssub.1.trans hs23_ssub.1 hw₀_s1), hw₀_notC⟩
    rw [List.mem_iff_getElem] at ht_in_tC
    rcases ht_in_tC with ⟨a, ha_lt, ht_eq_a⟩
    have ha_le : a ≤ m := by omega
    by_cases hc2_pos : 0 < c₂_w
    · have hs2_eq : s₂_f = {v_u, vMap v, w₀} := by rw [hv_eq_v']; exact hs2_of_pos hc2_pos
      have hw₀_tet : w₀ ∈ zhTetFinset (tC[a]'ha_lt) := by
        rw [ht_eq_a, ← hs3_eq]
        exact hs12_ssub.1.trans hs23_ssub.1 hw₀_s1
      by_cases ha0 : a = 0
      · subst ha0
        set prev := (i.val + us.length - 1) % us.length
        have hprev_lt : prev < us.length := Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)
        have hprev_cond : (u ∉ cyc₂_m ∧ u ∉ cyc₂_p) ∨ prev + 1 < us.length := by
          rcases hReg with hInt | ⟨hi0, _⟩
          · exact Or.inl hInt
          · right
            have hp_eq : prev = i.val - 1 := hPrevPosEq i.val (by omega) i.isLt
            omega
        rcases hSecTri ⟨prev, hprev_lt⟩ hprev_cond with ⟨τ_R, hτ_R, hmem_R⟩
        have hvu_next : us[(prev + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hprev_lt)) = v :=
          hUsGetEq _ i.isLt (hPrevSuccMod i.val i.isLt)
        rw [hvu_next] at hmem_R
        have hvu_edge := (hShiftEdges hmem_R).2
        have ht0_eq := hFirst τ_R hτ_R hvu_edge (by omega) (by omega)
        rw [ht0_eq] at hw₀_tet
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw₀_tet
        have hw₀_eq : w₀ = wC[0]'(by omega) := by
          rcases hw₀_tet with h | h | h | h
          · exact absurd (h ▸ Finset.mem_image_of_mem vMap (Finset.mem_univ _)) hw₀_notC
          · exact absurd (h ▸ Finset.mem_image_of_mem vMap (Finset.mem_univ _)) hw₀_notC
          · exact absurd (h ▸ Finset.mem_image_of_mem vMap (Finset.mem_univ _)) hw₀_notC
          · exact h
        refine ⟨0, by omega, by omega, c₂_w, ⟨hc2_nn, by linarith⟩, ?_⟩
        intro c₀ c₁' hc₀ hc₁'
        have hc₀_j3 : c₀ = j₃ := by
          apply hSdSymmEq c₀ hs3_sd
          rw [hc₀, hRi_even 0 (by omega) (by omega), ht_eq_a, hs3_eq]
        have hc₁_j2 : c₁' = j₂ := by
          apply hSdSymmEq c₁' hs2_sd
          rw [hc₁', hRi_odd 0 (by omega) (by omega), hs2_eq, hw₀_eq]
        rw [hc₀_j3, hc₁_j2, show 1 - c₂_w = c₃_w from by linarith, hw_eq23, add_comm]
      · by_cases ham : a < m
        · obtain ⟨r, rfl⟩ : ∃ r, a = r + 1 := ⟨a - 1, by omega⟩
          have htr_eq := hMid r (by omega) ha_lt
          rw [htr_eq] at hw₀_tet
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw₀_tet
          have hw₀_or : w₀ = wC[r]'(by omega) ∨ w₀ = wC[r + 1]'(by omega) := by
            rcases hw₀_tet with h | h | h | h
            · exact absurd (h ▸ hv_u_C) hw₀_notC
            · exact absurd (h ▸ hv_eq_v' ▸ hv'_C) hw₀_notC
            · exact Or.inl h
            · exact Or.inr h
          rcases hw₀_or with hw₀_eq | hw₀_eq
          · refine ⟨2 * r + 1, by omega, by omega, c₃_w, ⟨hc3_nn, by linarith⟩, ?_⟩
            intro c₀ c₁' hc₀ hc₁'
            have hc₀_j2 : c₀ = j₂ := by
              apply hSdSymmEq c₀ hs2_sd
              rw [hc₀, hRi_odd r (by omega) (by omega), hs2_eq, hw₀_eq]
            have hc₁_j3 : c₁' = j₃ := by
              apply hSdSymmEq c₁' hs3_sd
              have hidx2 : 2 * r + 1 + 1 = 2 * (r + 1) := by omega
              have hget2 : R_i[2 * r + 1 + 1]'(by omega) = R_i[2 * (r + 1)]'(by omega) :=
                hListGetEq R_i _ _ hidx2
              rw [hc₁', hget2, hRi_even (r + 1) (by omega) (by omega), ht_eq_a, hs3_eq]
            rw [hc₀_j2, hc₁_j3, show 1 - c₃_w = c₂_w from by linarith, hw_eq23]
          · refine ⟨2 * (r + 1), by omega, by omega, c₂_w, ⟨hc2_nn, by linarith⟩, ?_⟩
            intro c₀ c₁' hc₀ hc₁'
            have hc₀_j3 : c₀ = j₃ := by
              apply hSdSymmEq c₀ hs3_sd
              rw [hc₀, hRi_even (r + 1) (by omega) (by omega), ht_eq_a, hs3_eq]
            have hc₁_j2 : c₁' = j₂ := by
              apply hSdSymmEq c₁' hs2_sd
              rw [hc₁', hRi_odd (r + 1) (by omega) (by omega), hs2_eq, hw₀_eq]
            rw [hc₀_j3, hc₁_j2, show 1 - c₂_w = c₃_w from by linarith, hw_eq23, add_comm]
        · have ha_eq_m : a = m := by omega
          subst ha_eq_m
          have hi_cond : (u ∉ cyc₂_m ∧ u ∉ cyc₂_p) ∨ i.val + 1 < us.length := by
            rcases hReg with hInt | ⟨_, hiL⟩
            · exact Or.inl hInt
            · exact Or.inr (by omega)
          rcases hSecTri i hi_cond with ⟨τ_L, hτ_L, hmem_L⟩
          have huv_edge := (hShiftEdges hmem_L).1
          have htL_eq := hLast τ_L hτ_L huv_edge (by omega) (by omega)
          have hsub_tC : tC.length - 1 = m := by omega
          have ht_get : tC[tC.length - 1]'(by omega) = tC[m]'ha_lt := hListGetEq tC _ _ hsub_tC
          rw [ht_get] at htL_eq
          rw [htL_eq] at hw₀_tet
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw₀_tet
          have hw₀_eq : w₀ = wC[m - 1]'(by omega) := by
            rcases hw₀_tet with h | h | h | h
            · exact absurd (h ▸ Finset.mem_image_of_mem vMap (Finset.mem_univ _)) hw₀_notC
            · exact absurd (h ▸ Finset.mem_image_of_mem vMap (Finset.mem_univ _)) hw₀_notC
            · exact absurd (h ▸ Finset.mem_image_of_mem vMap (Finset.mem_univ _)) hw₀_notC
            · exact h
          refine ⟨2 * m - 1, by omega, by omega, c₃_w, ⟨hc3_nn, by linarith⟩, ?_⟩
          intro c₀ c₁' hc₀ hc₁'
          have hc₀_j2 : c₀ = j₂ := by
            apply hSdSymmEq c₀ hs2_sd
            have hidx_odd : 2 * m - 1 = 2 * (m - 1) + 1 := by omega
            have hget_odd : R_i[2 * m - 1]'(by omega) = R_i[2 * (m - 1) + 1]'(by omega) :=
              hListGetEq R_i _ _ hidx_odd
            rw [hc₀, hget_odd, hRi_odd (m - 1) (by omega) (by omega), hs2_eq, hw₀_eq]
          have hc₁_j3 : c₁' = j₃ := by
            apply hSdSymmEq c₁' hs3_sd
            have hidx_ev : 2 * m - 1 + 1 = 2 * m := by omega
            have hget_ev : R_i[2 * m - 1 + 1]'(by omega) = R_i[2 * m]'(by omega) :=
              hListGetEq R_i _ _ hidx_ev
            rw [hc₁', hget_ev, hRi_even m (le_refl m) (by omega), ht_eq_a, hs3_eq]
          rw [hc₀_j2, hc₁_j3, show 1 - c₃_w = c₂_w from by linarith, hw_eq23]
    · have hc2_zero : c₂_w = 0 := by linarith
      have hc3_one : c₃_w = 1 := by linarith
      by_cases ham : a < m
      · refine ⟨2 * a, by omega, by omega, 0, ⟨le_refl 0, by norm_num⟩, ?_⟩
        intro c₀ c₁' hc₀ _
        have hc₀_j3 : c₀ = j₃ := by
          apply hSdSymmEq c₀ hs3_sd
          rw [hc₀, hRi_even a ha_le (by omega), ht_eq_a, hs3_eq]
        rw [hc₀_j3, hw_eq23, hc2_zero, hc3_one]
        simp
      · have ha_eq_m : a = m := by omega
        subst ha_eq_m
        refine ⟨2 * m - 1, by omega, by omega, 1, ⟨by norm_num, le_refl 1⟩, ?_⟩
        intro c₀ c₁' _ hc₁'
        have hc₁_j3 : c₁' = j₃ := by
          apply hSdSymmEq c₁' hs3_sd
          have hidx_ev : 2 * m - 1 + 1 = 2 * m := by omega
          have hget_ev : R_i[2 * m - 1 + 1]'(by omega) = R_i[2 * m]'(by omega) :=
            hListGetEq R_i _ _ hidx_ev
          rw [hc₁', hget_ev, hRi_even m (le_refl m) (by omega), ht_eq_a, hs3_eq]
        rw [hc₁_j3, hw_eq23, hc2_zero, hc3_one]
        simp
  have hBdryEdgeStep :
      (i.val = 0 ∨ i.val = us.length - 1) →
      IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u v b
        (tChainBdry u v b) (wChainBdry u v b) →
      let R_i := cut2cBdryEdgeRimSimps v_u (vMap v) (tChainBdry u v b) (wChainBdry u v b)
      ∃ (j : ℕ) (hj : j < 2 * (wChainBdry u v b).length - 1) (hj1 : j + 1 < R_i.length) (β : ℝ),
        β ∈ Set.Icc (0 : ℝ) 1 ∧
        ∀ c₀ c₁' : Fin (cut2cSdCard K'),
          ((cut2cSdEquiv K').symm c₀).1 = R_i[j]'(Nat.lt_trans (Nat.lt_succ_self j) hj1) →
          ((cut2cSdEquiv K').symm c₁').1 = R_i[j + 1]'hj1 →
          w = (1 - β) • (Pi.single c₀ (1 : ℝ) : Fin (cut2cSdCard K') → ℝ) +
              β • (Pi.single c₁' (1 : ℝ) : Fin (cut2cSdCard K') → ℝ) := by
    intro hi_end hCh R_i
    set tC := tChainBdry u v b
    set wC := wChainBdry u v b
    set m := wC.length with hm_def
    obtain ⟨htC1, hwC_len, _, _, _, ht_iff, _, hMid, hLast⟩ := hCh
    obtain ⟨hm1, hRi_len, hRi_pair⟩ := hBdryRimSpec (vMap v) tC wC htC1 hwC_len
    have hRi_len' : R_i.length = 2 * m := hRi_len
    have ht_in_tC : t_tet ∈ tC := by
      apply (ht_iff t_tet).mp
      refine ⟨ht_tet, ?_, w₀, ?_, hw₀_side⟩
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hs3_eq ▸ (hs12_ssub.1.trans hs23_ssub.1 hv_u_s1)
        · rw [hv_eq_v']; exact hs3_eq ▸ hv'_s3
      · exact Finset.mem_sdiff.mpr ⟨hs3_eq ▸ (hs12_ssub.1.trans hs23_ssub.1 hw₀_s1), hw₀_notC⟩
    rw [List.mem_iff_getElem] at ht_in_tC
    rcases ht_in_tC with ⟨a, ha_lt, ht_eq_a⟩
    have ha_m : a < m := by omega
    by_cases hc2_pos : 0 < c₂_w
    · have hs2_eq : s₂_f = {v_u, vMap v, w₀} := by rw [hv_eq_v']; exact hs2_of_pos hc2_pos
      have hw₀_tet : w₀ ∈ zhTetFinset (tC[a]'ha_lt) := by
        rw [ht_eq_a, ← hs3_eq]
        exact hs12_ssub.1.trans hs23_ssub.1 hw₀_s1
      by_cases ha_mid : a + 1 < m
      · have htr_eq := hMid a ha_mid ha_lt
        rw [htr_eq] at hw₀_tet
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw₀_tet
        have hw₀_or : w₀ = wC[a]'ha_m ∨ w₀ = wC[a + 1]'ha_mid := by
          rcases hw₀_tet with h | h | h | h
          · exact absurd (h ▸ hv_u_C) hw₀_notC
          · exact absurd (h ▸ hv_eq_v' ▸ hv'_C) hw₀_notC
          · exact Or.inl h
          · exact Or.inr h
        rcases hw₀_or with hw₀_eq | hw₀_eq
        · refine ⟨2 * a, by omega, by omega, c₃_w, ⟨hc3_nn, by linarith⟩, ?_⟩
          intro c₀ c₁' hc₀ hc₁'
          have hc₀_j2 : c₀ = j₂ := by
            apply hSdSymmEq c₀ hs2_sd
            rw [hc₀, (hRi_pair a ha_m (by omega) (by omega)).1, hs2_eq, hw₀_eq]
          have hc₁_j3 : c₁' = j₃ := by
            apply hSdSymmEq c₁' hs3_sd
            rw [hc₁', (hRi_pair a ha_m (by omega) (by omega)).2, ht_eq_a, hs3_eq]
          rw [hc₀_j2, hc₁_j3, show 1 - c₃_w = c₂_w from by linarith, hw_eq23]
        · refine ⟨2 * a + 1, by omega, by omega, c₂_w, ⟨hc2_nn, by linarith⟩, ?_⟩
          intro c₀ c₁' hc₀ hc₁'
          have hc₀_j3 : c₀ = j₃ := by
            apply hSdSymmEq c₀ hs3_sd
            rw [hc₀, (hRi_pair a ha_m (by omega) (by omega)).2, ht_eq_a, hs3_eq]
          have hc₁_j2 : c₁' = j₂ := by
            apply hSdSymmEq c₁' hs2_sd
            have hidx2 : 2 * a + 1 + 1 = 2 * (a + 1) := by omega
            have hget2 : R_i[2 * a + 1 + 1]'(by omega) = R_i[2 * (a + 1)]'(by omega) :=
              hListGetEq R_i _ _ hidx2
            rw [hc₁', hget2, (hRi_pair (a + 1) ha_mid (by omega) (by omega)).1, hs2_eq, hw₀_eq]
          rw [hc₀_j3, hc₁_j2, show 1 - c₂_w = c₃_w from by linarith, hw_eq23, add_comm]
      · have ha_last : a = m - 1 := by omega
        subst ha_last
        have hTauIn : ∃ τ_in ∈ tris₂,
            (u, v) ∈ [(τ_in.1, τ_in.2.1), (τ_in.2.1, τ_in.2.2), (τ_in.2.2, τ_in.1)] ∨
            (v, u) ∈ [(τ_in.1, τ_in.2.1), (τ_in.2.1, τ_in.2.2), (τ_in.2.2, τ_in.1)] := by
          rcases hi_end with hi0 | hiL
          · rcases hSecTri ⟨0, by omega⟩ (Or.inr (by dsimp only; omega)) with ⟨τ_in, hτ_in, hmem⟩
            have hv0 : us[0]'(by omega) = v := hUsGetEq _ i.isLt hi0.symm
            rw [hv0] at hmem
            exact ⟨τ_in, hτ_in, Or.inl (hShiftEdges hmem).1⟩
          · rcases hSecTri ⟨us.length - 2, by omega⟩ (Or.inr (by dsimp only; omega)) with ⟨τ_in, hτ_in, hmem⟩
            have hmod : (us.length - 2 + 1) % us.length = us.length - 1 := by
              rw [show us.length - 2 + 1 = us.length - 1 from by omega,
                Nat.mod_eq_of_lt (by omega)]
            have hvL : us[(us.length - 2 + 1) % us.length]'(by omega) = v :=
              hUsGetEq _ i.isLt (hmod.trans hiL.symm)
            rw [hvL] at hmem
            exact ⟨τ_in, hτ_in, Or.inr (hShiftEdges hmem).2⟩
        rcases hTauIn with ⟨τ_in, hτ_in, hdir⟩
        have htL_eq := hLast τ_in hτ_in hdir (by omega) (by omega)
        have hsub_tC : tC.length - 1 = m - 1 := by omega
        have ht_get : tC[tC.length - 1]'(by omega) = tC[m - 1]'ha_lt := hListGetEq tC _ _ hsub_tC
        rw [ht_get] at htL_eq
        rw [htL_eq] at hw₀_tet
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw₀_tet
        have hw₀_eq : w₀ = wC[m - 1]'(by omega) := by
          rcases hw₀_tet with h | h | h | h
          · exact absurd (h ▸ Finset.mem_image_of_mem vMap (Finset.mem_univ _)) hw₀_notC
          · exact absurd (h ▸ Finset.mem_image_of_mem vMap (Finset.mem_univ _)) hw₀_notC
          · exact absurd (h ▸ Finset.mem_image_of_mem vMap (Finset.mem_univ _)) hw₀_notC
          · exact h
        refine ⟨2 * (m - 1), by omega, by omega, c₃_w, ⟨hc3_nn, by linarith⟩, ?_⟩
        intro c₀ c₁' hc₀ hc₁'
        have hc₀_j2 : c₀ = j₂ := by
          apply hSdSymmEq c₀ hs2_sd
          rw [hc₀, (hRi_pair (m - 1) (by omega) (by omega) (by omega)).1, hs2_eq, hw₀_eq]
        have hc₁_j3 : c₁' = j₃ := by
          apply hSdSymmEq c₁' hs3_sd
          rw [hc₁', (hRi_pair (m - 1) (by omega) (by omega) (by omega)).2, ht_eq_a, hs3_eq]
        rw [hc₀_j2, hc₁_j3, show 1 - c₃_w = c₂_w from by linarith, hw_eq23]
    · have hc2_zero : c₂_w = 0 := by linarith
      have hc3_one : c₃_w = 1 := by linarith
      refine ⟨2 * a, by omega, by omega, 1, ⟨by norm_num, le_refl 1⟩, ?_⟩
      intro c₀ c₁' _ hc₁'
      have hc₁_j3 : c₁' = j₃ := by
        apply hSdSymmEq c₁' hs3_sd
        rw [hc₁', (hRi_pair a ha_m (by omega) (by omega)).2, ht_eq_a, hs3_eq]
      rw [hc₁_j3, hw_eq23, hc2_zero, hc3_one]
      simp
  
  set sdSimp : Fin (cut2cSdCard K') → Finset (Fin K'.n) := fun j => ((cut2cSdEquiv K').symm j).1
  set R_int : Fin us.length → List (Finset (Fin K'.n)) := fun idx =>
    let v_idx := us[idx.val]'idx.isLt
    cut2cIntEdgeRimSimps v_u (vMap v_idx) (tChainInt u v_idx b) (wChainInt u v_idx b)
  have hRIntGetEq : ∀ {idx₁ idx₂ : Fin us.length} {r₁ r₂ : ℕ}
      (h1 : r₁ < (R_int idx₁).length) (h2 : r₂ < (R_int idx₂).length),
      idx₁ = idx₂ → r₁ = r₂ → (R_int idx₁)[r₁]'h1 = (R_int idx₂)[r₂]'h2 := by
    rintro _ _ _ _ _ _ rfl rfl; rfl
  have hBdryRimGetEq : ∀ {v₁ v₂ : Fin N₂} {r₁ r₂ : ℕ}
      (h1 : r₁ < (cut2cBdryEdgeRimSimps v_u (vMap v₁) (tChainBdry u v₁ b) (wChainBdry u v₁ b)).length)
      (h2 : r₂ < (cut2cBdryEdgeRimSimps v_u (vMap v₂) (tChainBdry u v₂ b) (wChainBdry u v₂ b)).length),
      v₁ = v₂ → r₁ = r₂ →
      (cut2cBdryEdgeRimSimps v_u (vMap v₁) (tChainBdry u v₁ b) (wChainBdry u v₁ b))[r₁]'h1 =
        (cut2cBdryEdgeRimSimps v_u (vMap v₂) (tChainBdry u v₂ b) (wChainBdry u v₂ b))[r₂]'h2 := by
    rintro _ _ _ _ _ _ rfl rfl; rfl
  by_cases hu_int : u ∉ cyc₂_m ∧ u ∉ cyc₂_p
  · 
    have hisInt : isInt = true := decide_eq_true hu_int
    have hChAll : ∀ idx : Fin us.length,
        IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u (us[idx.val]'idx.isLt) b
          (tChainInt u (us[idx.val]'idx.isLt) b) (wChainInt u (us[idx.val]'idx.isLt) b) :=
      fun idx => hChains.1 hu_int _ (List.getElem_mem idx.isLt)
    have hIntLen : ∀ idx : Fin us.length,
        1 ≤ (wChainInt u (us[idx.val]'idx.isLt) b).length ∧
        (R_int idx).length = 2 * (wChainInt u (us[idx.val]'idx.isLt) b).length + 1 := by
      intro idx
      have hCh := hChAll idx
      have hSp := hIntRimSpec (vMap (us[idx.val]'idx.isLt)) _ _ hCh.2.2.2.1 hCh.2.2.2.2.1
      exact ⟨hSp.1, hSp.2.1⟩
    have hIntWrap : ∀ (idx : Fin us.length)
        (hEnd : 2 * (wChainInt u (us[idx.val]'idx.isLt) b).length < (R_int idx).length)
        (hStart : 0 < (R_int ⟨(idx.val + 1) % us.length,
          Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt)⟩).length),
        (R_int idx)[2 * (wChainInt u (us[idx.val]'idx.isLt) b).length]'hEnd =
          (R_int ⟨(idx.val + 1) % us.length,
            Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt)⟩)[0]'hStart := by
      intro idx hEnd hStart
      set nxt : Fin us.length := ⟨(idx.val + 1) % us.length,
        Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt)⟩
      rcases hSecTri idx (Or.inl hu_int) with ⟨τ, hτ, hmem⟩
      obtain ⟨huv, hnu⟩ := hShiftEdges hmem
      have hChL := hChAll idx
      have hChR := hChAll nxt
      set tL_list := tChainInt u (us[idx.val]'idx.isLt) b
      set wL_list := wChainInt u (us[idx.val]'idx.isLt) b
      set tR_list := tChainInt u (us[nxt.val]'nxt.isLt) b
      set wR_list := wChainInt u (us[nxt.val]'nxt.isLt) b
      obtain ⟨_, _, _, htL2, hwL_len, _, _, hwL_pred, htL_iff, _, _, hL_last⟩ := hChL
      obtain ⟨_, _, _, htR2, hwR_len, _, _, hwR_pred, htR_iff, hR_first, _, _⟩ := hChR
      have hSpL := hIntRimSpec (vMap (us[idx.val]'idx.isLt)) tL_list wL_list htL2 hwL_len
      have hSpR := hIntRimSpec (vMap (us[nxt.val]'nxt.isLt)) tR_list wR_list htR2 hwR_len
      rw [hSpL.2.2.1 wL_list.length (le_refl _) hEnd, hSpR.2.2.1 0 (Nat.zero_le _) hStart]
      have htL_mem : tL_list[wL_list.length]'(by omega) ∈ K'.tets :=
        ((htL_iff _).mpr (List.getElem_mem _)).1
      have htR_mem : tR_list[0]'(by omega) ∈ K'.tets :=
        ((htR_iff _).mpr (List.getElem_mem _)).1
      have hwL_mem := hwL_pred (wL_list[wL_list.length - 1]'(by omega)) (List.getElem_mem _)
      have hwR_mem := hwR_pred (wR_list[0]'(by omega)) (List.getElem_mem _)
      have hsubL : tL_list.length - 1 = wL_list.length := by omega
      have htL_eq : zhTetFinset (tL_list[wL_list.length]'(by omega)) =
          {vMap τ.1, vMap τ.2.1, vMap τ.2.2, wL_list[wL_list.length - 1]'(by omega)} := by
        have h1 := hL_last τ hτ huv (by omega) (by omega)
        have hgetL := hListGetEq tL_list (by omega) (by omega) hsubL
        rwa [hgetL] at h1
      have htR_eq : zhTetFinset (tR_list[0]'(by omega)) =
          {vMap τ.1, vMap τ.2.1, vMap τ.2.2, wR_list[0]'(by omega)} :=
        hR_first τ hτ hnu (by omega) (by omega)
      exact hCornerUnique τ hτ _ htL_mem _ htR_mem _ _
        hwL_mem.1 hwL_mem.2 hwR_mem.1 hwR_mem.2 htL_eq htR_eq
    obtain ⟨j, hj, hj1, β, hβ, hw_step⟩ := hIntEdgeStep (Or.inl hu_int) (hChAll i)
    
    set blkP : Fin us.length → List (ℝ × ℝ) := fun idx =>
      let prev := (idx.val + us.length - 1) % us.length
      let next := (idx.val + 1) % us.length
      let v_idx := us[idx.val]'idx.isLt
      let A := Q_u.getD prev (pFund u)
      let B := Q_u.getD idx.val (pFund u)
      let C := Q_u.getD next (pFund u)
      let c_R := (1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B
      let m_B : ℝ × ℝ := (((pFund u).1 + B.1) / 2, mBotZ u v_idx b)
      let c_L := (1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
      let m_idx := (wChainInt u v_idx b).length
      cut2cwSubSegPts c_R m_B m_idx ++ cut2cwSubSegPts m_B c_L m_idx
    set blkS : Fin us.length → List (Finset (Fin K'.n)) := fun idx => (R_int idx).dropLast
    have hPrim_eq : P_rim = (List.finRange us.length).flatMap blkP := by
      dsimp only [P_rim, cut2cwRimVerts2D, blkP]
      rw [hisInt]
      simp
    have hCyc_eq : cyc_lid.map sdSimp = (List.finRange us.length).flatMap blkS :=
      hCyc_int hu_int
    have hBlkP_len : ∀ idx : Fin us.length,
        (blkP idx).length = 2 * (wChainInt u (us[idx.val]'idx.isLt) b).length := by
      intro idx
      dsimp only [blkP]
      rw [List.length_append, (hSubSegSpec _ _ _).1, (hSubSegSpec _ _ _).1]
      omega
    have hBlkS_len : ∀ idx : Fin us.length,
        (blkS idx).length = 2 * (wChainInt u (us[idx.val]'idx.isLt) b).length := by
      intro idx
      dsimp only [blkS]
      rw [List.length_dropLast, (hIntLen idx).2]
      omega
    set offInt : ℕ → ℕ := fun s =>
      (((List.finRange us.length).take s).map
        (fun idx => 2 * (wChainInt u (us[idx.val]'idx.isLt) b).length)).sum
    have hOffEqP : ∀ s : ℕ,
        (((List.finRange us.length).take s).map (fun x => (blkP x).length)).sum = offInt s := by
      intro s; dsimp only [offInt]; congr 1; apply List.map_congr_left
      intro x _; exact hBlkP_len x
    have hOffEqS : ∀ s : ℕ,
        (((List.finRange us.length).take s).map (fun x => (blkS x).length)).sum = offInt s := by
      intro s; dsimp only [offInt]; congr 1; apply List.map_congr_left
      intro x _; exact hBlkS_len x
    have hFM_P := hFlatMapIdx (List.finRange us.length) blkP
    have hFM_S := hFlatMapIdx (List.finRange us.length) blkS
    have hM_eq : P_rim.length = offInt us.length := by
      rw [hPrim_eq, hFM_P.1, List.length_finRange, hOffEqP]
    have hOffStep : ∀ (s : ℕ) (hs : s < us.length),
        offInt (s + 1) = offInt s + 2 * (wChainInt u (us[s]'hs) b).length := by
      intro s hs
      have hs_fr : s < (List.finRange us.length).length := by simp [hs]
      have hst := hFM_P.2.2.1 s hs_fr
      rw [hOffEqP, hOffEqP] at hst
      simp only [List.getElem_finRange, hBlkP_len] at hst
      exact hst
    have hOffMono : ∀ {s₁ s₂ : ℕ}, s₁ ≤ s₂ → s₂ ≤ us.length → offInt s₁ ≤ offInt s₂ := by
      intro s₁ s₂ hle hs₂
      induction hle with
      | refl => exact le_refl _
      | @step a _ ih =>
        have hst := hOffStep a (by omega)
        have ih' := ih (by omega)
        change offInt s₁ ≤ offInt (a + 1)
        omega
    have hBlkPGet : ∀ {x y : Fin us.length} {r : ℕ}
        (hx : r < (blkP x).length) (hy : r < (blkP y).length),
        x = y → (blkP x)[r]'hx = (blkP y)[r]'hy := by
      rintro _ _ _ _ _ rfl; rfl
    have hBlkSGet : ∀ {x y : Fin us.length} {r : ℕ}
        (hx : r < (blkS x).length) (hy : r < (blkS y).length),
        x = y → (blkS x)[r]'hx = (blkS y)[r]'hy := by
      rintro _ _ _ _ _ rfl; rfl
    have hGetPS : ∀ (idx : Fin us.length) (r_loc : ℕ)
        (hr_loc : r_loc < 2 * (wChainInt u (us[idx.val]'idx.isLt) b).length),
        offInt idx.val + r_loc < P_rim.length ∧
        (∀ hltP : offInt idx.val + r_loc < P_rim.length,
          P_rim[offInt idx.val + r_loc]'hltP =
            (blkP idx)[r_loc]'(by rw [hBlkP_len]; exact hr_loc)) ∧
        (∀ hltC : offInt idx.val + r_loc < cyc_lid.length,
          sdSimp (cyc_lid[offInt idx.val + r_loc]'hltC) =
            (R_int idx)[r_loc]'(by rw [(hIntLen idx).2]; omega)) := by
      intro idx r_loc hr_loc
      have hidx_fr : idx.val < (List.finRange us.length).length := by simp [idx.isLt]
      have hfin_eq : (List.finRange us.length)[idx.val]'hidx_fr = idx := by ext; simp
      have hrP : r_loc < (blkP ((List.finRange us.length)[idx.val]'hidx_fr)).length := by
        rw [hfin_eq, hBlkP_len]; exact hr_loc
      have hrS : r_loc < (blkS ((List.finRange us.length)[idx.val]'hidx_fr)).length := by
        rw [hfin_eq, hBlkS_len]; exact hr_loc
      have hP_res := hFM_P.2.2.2 idx.val hidx_fr r_loc hrP
      have hS_res := hFM_S.2.2.2 idx.val hidx_fr r_loc hrS
      have hlt_tot : offInt idx.val + r_loc < P_rim.length := by
        rw [hPrim_eq, ← hOffEqP]; exact hP_res.1
      refine ⟨hlt_tot, ?_, ?_⟩
      · intro hltP
        have hlt_fm : (((List.finRange us.length).take idx.val).map
            (fun x => (blkP x).length)).sum + r_loc <
            ((List.finRange us.length).flatMap blkP).length := by
          rw [hOffEqP, ← hPrim_eq]; exact hltP
        have h1 := (hP_res.2 hlt_fm).trans
          (hBlkPGet hrP (by rw [hBlkP_len]; exact hr_loc) hfin_eq)
        have hgetP : P_rim[offInt idx.val + r_loc]'hltP =
            ((List.finRange us.length).flatMap blkP)[(((List.finRange us.length).take idx.val).map
              (fun x => (blkP x).length)).sum + r_loc]'hlt_fm := by
          simp only [hPrim_eq]
          exact hListGetEq _ _ _ (by rw [hOffEqP])
        exact hgetP.trans h1
      · intro hltC
        have hlt_map : (((List.finRange us.length).take idx.val).map
            (fun x => (blkS x).length)).sum + r_loc <
            ((List.finRange us.length).flatMap blkS).length := by
          rw [hOffEqS, ← hCyc_eq, List.length_map]; exact hltC
        have h1 := (hS_res.2 hlt_map).trans
          (hBlkSGet hrS (by rw [hBlkS_len]; exact hr_loc) hfin_eq)
        have hmap_get : (cyc_lid.map sdSimp)[offInt idx.val + r_loc]'(by
            rw [List.length_map]; exact hltC) = sdSimp (cyc_lid[offInt idx.val + r_loc]'hltC) := by
          simp
        rw [← hmap_get]
        have h2 : (cyc_lid.map sdSimp)[offInt idx.val + r_loc]'(by
            rw [List.length_map]; exact hltC) =
            (blkS idx)[r_loc]'(by rw [hBlkS_len]; exact hr_loc) := by
          have hgetS : (cyc_lid.map sdSimp)[offInt idx.val + r_loc]'(by
              rw [List.length_map]; exact hltC) =
              ((List.finRange us.length).flatMap blkS)[(((List.finRange us.length).take idx.val).map
                (fun x => (blkS x).length)).sum + r_loc]'hlt_map := by
            simp only [hCyc_eq]
            exact hListGetEq _ _ _ (by rw [hOffEqS])
          exact hgetS.trans h1
        rw [h2]
        exact List.getElem_dropLast _
    set m_i := (wChainInt u v b).length
    have hm_i1 : 1 ≤ m_i := (hIntLen i).1
    set r₀ := offInt i.val + j
    have hr₀_lt : r₀ < P_rim.length := (hGetPS i j hj).1
    have hr₀_cyc : r₀ < cyc_lid.length := Nat.lt_of_lt_of_eq hr₀_lt hLenP
    set r₁ := (r₀ + 1) % P_rim.length
    have hr₁_lt : r₁ < P_rim.length := Nat.mod_lt _ (Nat.zero_lt_of_lt hr₀_lt)
    have hr₁_cyc_eq : (r₀ + 1) % cyc_lid.length = r₁ := by rw [← hLenP]
    set q' := (1 - β) • (P_rim[r₀]'hr₀_lt) + β • (P_rim[r₁]'hr₁_lt)
    set c₀ := cyc_lid[r₀]'hr₀_cyc
    set c₁' := cyc_lid[(r₀ + 1) % cyc_lid.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr₀_cyc))
    have hc₀_eq : sdSimp c₀ = (R_int i)[j]'(Nat.lt_trans (Nat.lt_succ_self j) hj1) :=
      (hGetPS i j hj).2.2 hr₀_cyc
    have hPhi_q' : Φ_star q' =
        (1 - β) • (Pi.single c₀ (1 : ℝ) : Fin (cut2cSdCard K') → ℝ) +
        β • (Pi.single c₁' (1 : ℝ) : Fin (cut2cSdCard K') → ℝ) :=
      hPhiRim ⟨r₀, hr₀_lt⟩ β hβ
    set prev_i := (i.val + us.length - 1) % us.length
    set next_i := (i.val + 1) % us.length
    set A_i := Q_u[prev_i]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen.symm)
    set B_i := Q_u[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm)
    set C_i := Q_u[next_i]'(Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen.symm)
    set c_Ri := (1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • A_i + (1 / 3 : ℝ) • B_i
    set m_Bi : ℝ × ℝ := (((pFund u).1 + B_i.1) / 2, mBotZ u v b)
    set c_Li := (1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • B_i + (1 / 3 : ℝ) • C_i
    have hBlkPi_eq : blkP i = cut2cwSubSegPts c_Ri m_Bi m_i ++ cut2cwSubSegPts m_Bi c_Li m_i := by
      dsimp only [blkP, prev_i, next_i, c_Ri, m_Bi, c_Li, m_i, v]
      rw [hQGetD (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)), hQGetD i.isLt,
        hQGetD (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))]
    have hChordRes : q' ∈ D_lid ∧
        cut2cMkColPt 1 q' ∈ cut2cDualWallSet (pFund u) us Q_u (fun z => mBotZ u z b) isInt i hlen ∧
        sdSimp c₁' = (R_int i)[j + 1]'hj1 := by
      by_cases hj_half : j < m_i
      · have hP0_seg : P_rim[r₀]'hr₀_lt ∈ segment ℝ c_Ri m_Bi := by
          rw [(hGetPS i j hj).2.1 hr₀_lt]
          simp only [hBlkPi_eq]
          have hlt_sub : j < (cut2cwSubSegPts c_Ri m_Bi m_i).length := by
            rw [(hSubSegSpec _ _ _).1]; exact hj_half
          rw [List.getElem_append_left hlt_sub]
          exact (hSubSegSpec c_Ri m_Bi m_i).2.2 j hj_half
        have hj1_lt2m : j + 1 < 2 * m_i := by omega
        have hr0_succ_lt : r₀ + 1 < P_rim.length := by
          have h1 := (hGetPS i (j + 1) hj1_lt2m).1
          omega
        have hr1_eq : r₁ = offInt i.val + (j + 1) := by
          dsimp only [r₁, r₀]
          rw [Nat.mod_eq_of_lt hr0_succ_lt]
          omega
        have hc1_eq : sdSimp c₁' = (R_int i)[j + 1]'hj1 := by
          have hc1_idx : (r₀ + 1) % cyc_lid.length = offInt i.val + (j + 1) := by
            rw [hr₁_cyc_eq, hr1_eq]
          have hgetC : c₁' = cyc_lid[offInt i.val + (j + 1)]'(by omega) :=
            hListGetEq cyc_lid _ _ hc1_idx
          rw [hgetC]
          exact (hGetPS i (j + 1) hj1_lt2m).2.2 (by omega)
        have hP1_seg : P_rim[r₁]'hr₁_lt ∈ segment ℝ c_Ri m_Bi := by
          have hgetP : P_rim[r₁]'hr₁_lt = P_rim[offInt i.val + (j + 1)]'(by omega) :=
            hListGetEq P_rim _ _ hr1_eq
          rw [hgetP, (hGetPS i (j + 1) hj1_lt2m).2.1 (by omega)]
          simp only [hBlkPi_eq]
          by_cases hj1_m : j + 1 < m_i
          · have hlt_sub : j + 1 < (cut2cwSubSegPts c_Ri m_Bi m_i).length := by
              rw [(hSubSegSpec _ _ _).1]; exact hj1_m
            rw [List.getElem_append_left hlt_sub]
            exact (hSubSegSpec c_Ri m_Bi m_i).2.2 (j + 1) hj1_m
          · have hj1_eq_m : j + 1 = m_i := by omega
            have hge_sub : (cut2cwSubSegPts c_Ri m_Bi m_i).length ≤ j + 1 := by
              rw [(hSubSegSpec _ _ _).1]; omega
            rw [List.getElem_append_right hge_sub]
            have hsub0 : j + 1 - (cut2cwSubSegPts c_Ri m_Bi m_i).length = 0 := by
              rw [(hSubSegSpec _ _ _).1]; omega
            rw [hListGetEq (cut2cwSubSegPts m_Bi c_Li m_i) _ (by rw [(hSubSegSpec _ _ _).1]; omega) hsub0]
            rw [(hSubSegSpec m_Bi c_Li m_i).2.1 hm_i1]
            exact right_mem_segment ℝ c_Ri m_Bi
        have hq'_seg : q' ∈ segment ℝ c_Ri m_Bi :=
          (convex_segment c_Ri m_Bi) hP0_seg hP1_seg (sub_nonneg.mpr hβ.2) hβ.1 (sub_add_cancel 1 β)
        obtain ⟨hq'_lid, hq'_wall⟩ := hRightSeg (Or.inl hisInt) q' hq'_seg
        exact ⟨hq'_lid, hq'_wall, hc1_eq⟩
      · have hP0_seg : P_rim[r₀]'hr₀_lt ∈ segment ℝ m_Bi c_Li := by
          rw [(hGetPS i j hj).2.1 hr₀_lt]
          simp only [hBlkPi_eq]
          have hge_sub : (cut2cwSubSegPts c_Ri m_Bi m_i).length ≤ j := by
            rw [(hSubSegSpec _ _ _).1]; omega
          rw [List.getElem_append_right hge_sub]
          have hsub_lt : j - (cut2cwSubSegPts c_Ri m_Bi m_i).length < m_i := by
            rw [(hSubSegSpec _ _ _).1]; omega
          exact (hSubSegSpec m_Bi c_Li m_i).2.2 _ hsub_lt
        by_cases hj1_lt2m : j + 1 < 2 * m_i
        · have hr0_succ_lt : r₀ + 1 < P_rim.length := by
            have h1 := (hGetPS i (j + 1) hj1_lt2m).1
            omega
          have hr1_eq : r₁ = offInt i.val + (j + 1) := by
            dsimp only [r₁, r₀]
            rw [Nat.mod_eq_of_lt hr0_succ_lt]
            omega
          have hc1_eq : sdSimp c₁' = (R_int i)[j + 1]'hj1 := by
            have hc1_idx : (r₀ + 1) % cyc_lid.length = offInt i.val + (j + 1) := by
              rw [hr₁_cyc_eq, hr1_eq]
            have hgetC : c₁' = cyc_lid[offInt i.val + (j + 1)]'(by omega) :=
              hListGetEq cyc_lid _ _ hc1_idx
            rw [hgetC]
            exact (hGetPS i (j + 1) hj1_lt2m).2.2 (by omega)
          have hP1_seg : P_rim[r₁]'hr₁_lt ∈ segment ℝ m_Bi c_Li := by
            have hgetP : P_rim[r₁]'hr₁_lt = P_rim[offInt i.val + (j + 1)]'(by omega) :=
              hListGetEq P_rim _ _ hr1_eq
            rw [hgetP, (hGetPS i (j + 1) hj1_lt2m).2.1 (by omega)]
            simp only [hBlkPi_eq]
            have hge_sub : (cut2cwSubSegPts c_Ri m_Bi m_i).length ≤ j + 1 := by
              rw [(hSubSegSpec _ _ _).1]; omega
            rw [List.getElem_append_right hge_sub]
            have hsub_lt : j + 1 - (cut2cwSubSegPts c_Ri m_Bi m_i).length < m_i := by
              rw [(hSubSegSpec _ _ _).1]; omega
            exact (hSubSegSpec m_Bi c_Li m_i).2.2 _ hsub_lt
          have hq'_seg : q' ∈ segment ℝ m_Bi c_Li :=
            (convex_segment m_Bi c_Li) hP0_seg hP1_seg (sub_nonneg.mpr hβ.2) hβ.1
              (sub_add_cancel 1 β)
          obtain ⟨hq'_lid, hq'_wall⟩ := hLeftSeg (Or.inl hisInt) q' hq'_seg
          exact ⟨hq'_lid, hq'_wall, hc1_eq⟩
        · have hj1_eq2m : j + 1 = 2 * m_i := by omega
          set nxt_fin : Fin us.length := ⟨next_i, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
          have hr0_succ_eq : r₀ + 1 = offInt (i.val + 1) := by
            have hst := hOffStep i.val i.isLt
            dsimp only [r₀, m_i, v] at *
            omega
          have hr1_eq_nxt : r₁ = offInt nxt_fin.val + 0 := by
            dsimp only [r₁, nxt_fin, next_i]
            rw [hr0_succ_eq, add_zero]
            by_cases hi_nxt : i.val + 1 < us.length
            · have hle1 : offInt (i.val + 1 + 1) ≤ offInt us.length :=
                hOffMono (by omega) (le_refl _)
              have hst1 := hOffStep (i.val + 1) hi_nxt
              have hm_nxt : 1 ≤ (wChainInt u (us[i.val + 1]'hi_nxt) b).length := by
                have h := (hIntLen ⟨i.val + 1, hi_nxt⟩).1
                simpa only using h
              have hlt_M : offInt (i.val + 1) < P_rim.length := by rw [hM_eq]; omega
              rw [Nat.mod_eq_of_lt hlt_M, Nat.mod_eq_of_lt hi_nxt]
            · have hi_end : i.val + 1 = us.length := by omega
              have h0_off : offInt 0 = 0 := by simp [offInt]
              rw [hi_end, ← hM_eq, Nat.mod_self, Nat.mod_self, h0_off]
          have hm_nxt1 : 1 ≤ (wChainInt u (us[nxt_fin.val]'nxt_fin.isLt) b).length :=
            (hIntLen nxt_fin).1
          have hc1_eq : sdSimp c₁' = (R_int i)[j + 1]'hj1 := by
            have hc1_idx : (r₀ + 1) % cyc_lid.length = offInt nxt_fin.val + 0 := by
              rw [hr₁_cyc_eq, hr1_eq_nxt]
            have hgetC : c₁' = cyc_lid[offInt nxt_fin.val + 0]'(by omega) :=
              hListGetEq cyc_lid _ _ hc1_idx
            rw [hgetC, (hGetPS nxt_fin 0 (by omega)).2.2 (by omega)]
            have hwrap := hIntWrap i (by rw [(hIntLen i).2]; omega)
              (by rw [(hIntLen nxt_fin).2]; omega)
            have hj1_get : (R_int i)[j + 1]'hj1 =
                (R_int i)[2 * (wChainInt u (us[i.val]'i.isLt) b).length]'(by
                  rw [(hIntLen i).2]; omega) :=
              hListGetEq (R_int i) _ _ hj1_eq2m
            rw [hj1_get, hwrap]
          have hP1_seg : P_rim[r₁]'hr₁_lt ∈ segment ℝ m_Bi c_Li := by
            have hgetP : P_rim[r₁]'hr₁_lt = P_rim[offInt nxt_fin.val + 0]'(by omega) :=
              hListGetEq P_rim _ _ hr1_eq_nxt
            rw [hgetP, (hGetPS nxt_fin 0 (by omega)).2.1 (by omega)]
            dsimp only [blkP]
            rw [List.getElem_append_left (by rw [(hSubSegSpec _ _ _).1]; omega),
              (hSubSegSpec _ _ _).2.1 hm_nxt1]
            have hprev_nxt : (nxt_fin.val + us.length - 1) % us.length = i.val :=
              hNextPrevMod i.val i.isLt
            have hAnxt : Q_u.getD ((nxt_fin.val + us.length - 1) % us.length) (pFund u) = B_i := by
              rw [hprev_nxt]; exact hQGetD i.isLt
            have hBnxt : Q_u.getD nxt_fin.val (pFund u) = C_i :=
              hQGetD nxt_fin.isLt
            rw [hAnxt, hBnxt]
            exact right_mem_segment ℝ m_Bi c_Li
          have hq'_seg : q' ∈ segment ℝ m_Bi c_Li :=
            (convex_segment m_Bi c_Li) hP0_seg hP1_seg (sub_nonneg.mpr hβ.2) hβ.1
              (sub_add_cancel 1 β)
          obtain ⟨hq'_lid, hq'_wall⟩ := hLeftSeg (Or.inl hisInt) q' hq'_seg
          exact ⟨hq'_lid, hq'_wall, hc1_eq⟩
    obtain ⟨hq'_lid, hq'_wall, hc1_eq⟩ := hChordRes
    have hPhi_eq : Φ_star q = Φ_star q' := by
      change w = Φ_star q'
      rw [hw_step c₀ c₁' hc₀_eq hc1_eq, hPhi_q']
    have hq_eq : q = q' := hInjStar hq hq'_lid hPhi_eq
    rwa [hq_eq]
  · 
    have hisInt : isInt = false := decide_eq_false hu_int
    have hu_bdry : u ∈ cyc₂_m ∨ u ∈ cyc₂_p := by
      by_contra hnot
      exact hu_int ⟨fun hm => hnot (Or.inl hm), fun hp => hnot (Or.inr hp)⟩
    have h0_lt : 0 < us.length := by omega
    have h1_lt : 1 < us.length := by omega
    have hk2_lt : us.length - 2 < us.length := by omega
    have hL_lt : us.length - 1 < us.length := by omega
    obtain ⟨hChMid, hCh0, hChL, _⟩ := hChains.2 hu_bdry
    set u₀ := us[0]'h0_lt
    set u_last := us[us.length - 1]'hL_lt
    set R_bdry0 := cut2cBdryEdgeRimSimps v_u (vMap u₀) (tChainBdry u u₀ b) (wChainBdry u u₀ b)
    set R_bdryL := cut2cBdryEdgeRimSimps v_u (vMap u_last)
      (tChainBdry u u_last b) (wChainBdry u u_last b)
    set R_arc := cut2cBdryArcRimSimps v_u (bChainOf u b)
    have hCh0_inst : IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u u₀ b
        (tChainBdry u u₀ b) (wChainBdry u u₀ b) := hCh0 h0_lt
    have hChL_inst : IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u u_last b
        (tChainBdry u u_last b) (wChainBdry u u_last b) := hChL hL_lt
    have hChMid' : ∀ idx : Fin us.length, idx.val ≠ 0 → idx.val ≠ us.length - 1 →
        IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u (us[idx.val]'idx.isLt) b
          (tChainInt u (us[idx.val]'idx.isLt) b) (wChainInt u (us[idx.val]'idx.isLt) b) := hChMid
    have hSp0 := hBdryRimSpec (vMap u₀) _ _ hCh0_inst.1 hCh0_inst.2.1
    have hSpL := hBdryRimSpec (vMap u_last) _ _ hChL_inst.1 hChL_inst.2.1
    have hm0_ge1 : 1 ≤ (wChainBdry u u₀ b).length := hSp0.1
    have hmL_ge1 : 1 ≤ (wChainBdry u u_last b).length := hSpL.1
    have hR0_len : R_bdry0.length = 2 * (wChainBdry u u₀ b).length := hSp0.2.1
    have hRL_len : R_bdryL.length = 2 * (wChainBdry u u_last b).length := hSpL.2.1
    have hMidLen : ∀ idx : Fin us.length, idx.val ≠ 0 → idx.val ≠ us.length - 1 →
        1 ≤ (wChainInt u (us[idx.val]'idx.isLt) b).length ∧
        (R_int idx).length = 2 * (wChainInt u (us[idx.val]'idx.isLt) b).length + 1 := by
      intro idx hi0 hiL
      have hCh := hChMid' idx hi0 hiL
      have hSp := hIntRimSpec (vMap (us[idx.val]'idx.isLt)) _ _ hCh.2.2.2.1 hCh.2.2.2.2.1
      exact ⟨hSp.1, hSp.2.1⟩
    
    have hCorner01 : ∀ (hEnd0 : 2 * (wChainBdry u u₀ b).length - 1 < R_bdry0.length)
        (hStart1 : 0 < (R_int ⟨1, h1_lt⟩).length),
        R_bdry0[2 * (wChainBdry u u₀ b).length - 1]'hEnd0 = (R_int ⟨1, h1_lt⟩)[0]'hStart1 := by
      intro hEnd0 hStart1
      rcases hSecTri ⟨0, h0_lt⟩ (Or.inr h1_lt) with ⟨τ, hτ, hmem⟩
      have hmod01 : (0 + 1) % us.length = 1 := Nat.mod_eq_of_lt h1_lt
      have hu1_eq : us[(0 + 1) % us.length]'(by omega) = us[1]'h1_lt := hUsGetEq _ h1_lt hmod01
      rw [hu1_eq] at hmem
      obtain ⟨hu0_dir, hu1_dir⟩ := hShiftEdges hmem
      have hCh1 := hChMid' ⟨1, h1_lt⟩ (by dsimp only; omega) (by dsimp only; omega)
      obtain ⟨_, _, _, _, hw0_pred, ht0_iff, _, _, h0_last⟩ := hCh0_inst
      obtain ⟨_, _, _, ht1_2, hw1_len, _, _, hw1_pred, ht1_iff, h1_first, _, _⟩ := hCh1
      have hSp1 := hIntRimSpec (vMap (us[1]'h1_lt)) _ _ ht1_2 hw1_len
      have hidx0 : 2 * (wChainBdry u u₀ b).length - 1 =
          2 * ((wChainBdry u u₀ b).length - 1) + 1 := by omega
      have hget0 : R_bdry0[2 * (wChainBdry u u₀ b).length - 1]'hEnd0 =
          R_bdry0[2 * ((wChainBdry u u₀ b).length - 1) + 1]'(by omega) :=
        hListGetEq R_bdry0 _ _ hidx0
      rw [hget0, (hSp0.2.2 ((wChainBdry u u₀ b).length - 1) (by omega) (by omega) (by omega)).2,
        hSp1.2.2.1 0 (Nat.zero_le _) hStart1]
      set t0_list := tChainBdry u u₀ b
      set w0_list := wChainBdry u u₀ b
      set t1_list := tChainInt u (us[1]'h1_lt) b
      set w1_list := wChainInt u (us[1]'h1_lt) b
      have ht0_mem : t0_list[w0_list.length - 1]'(by omega) ∈ K'.tets :=
        ((ht0_iff _).mpr (List.getElem_mem _)).1
      have ht1_mem : t1_list[0]'(by omega) ∈ K'.tets :=
        ((ht1_iff _).mpr (List.getElem_mem _)).1
      have hw0_mem := hw0_pred (w0_list[w0_list.length - 1]'(by omega)) (List.getElem_mem _)
      have hw1_mem := hw1_pred (w1_list[0]'(by omega)) (List.getElem_mem _)
      have hsub0 : t0_list.length - 1 = w0_list.length - 1 := by omega
      have ht0_eq : zhTetFinset (t0_list[w0_list.length - 1]'(by omega)) =
          {vMap τ.1, vMap τ.2.1, vMap τ.2.2, w0_list[w0_list.length - 1]'(by omega)} := by
        have h1 := h0_last τ hτ (Or.inl hu0_dir) (by omega) (by omega)
        rwa [hListGetEq t0_list (by omega) (by omega) hsub0] at h1
      have ht1_eq : zhTetFinset (t1_list[0]'(by omega)) =
          {vMap τ.1, vMap τ.2.1, vMap τ.2.2, w1_list[0]'(by omega)} :=
        h1_first τ hτ hu1_dir (by omega) (by omega)
      exact hCornerUnique τ hτ _ ht0_mem _ ht1_mem _ _
        hw0_mem.1 hw0_mem.2 hw1_mem.1 hw1_mem.2 ht0_eq ht1_eq
    have hCornerMid : ∀ (idx : ℕ) (hpos : 0 < idx) (hnxt : idx + 1 < us.length - 1)
        (hEnd : 2 * (wChainInt u (us[idx]'(by omega)) b).length <
          (R_int ⟨idx, by omega⟩).length)
        (hStart : 0 < (R_int ⟨idx + 1, by omega⟩).length),
        (R_int ⟨idx, by omega⟩)[2 * (wChainInt u (us[idx]'(by omega)) b).length]'hEnd =
          (R_int ⟨idx + 1, by omega⟩)[0]'hStart := by
      intro idx hpos hnxt hEnd hStart
      set cur : Fin us.length := ⟨idx, by omega⟩
      set nxt : Fin us.length := ⟨idx + 1, by omega⟩
      rcases hSecTri cur (Or.inr (by dsimp only [cur]; omega)) with ⟨τ, hτ, hmem⟩
      have hmod : (cur.val + 1) % us.length = nxt.val := Nat.mod_eq_of_lt nxt.isLt
      have hnxt_eq : us[(cur.val + 1) % us.length]'(by omega) = us[nxt.val]'nxt.isLt :=
        hUsGetEq _ nxt.isLt hmod
      rw [hnxt_eq] at hmem
      obtain ⟨huv, hnu⟩ := hShiftEdges hmem
      have hChL := hChMid' cur (by dsimp only [cur]; omega) (by dsimp only [cur]; omega)
      have hChR := hChMid' nxt (by dsimp only [nxt]; omega) (by dsimp only [nxt]; omega)
      obtain ⟨_, _, _, htL2, hwL_len, _, _, hwL_pred, htL_iff, _, _, hL_last⟩ := hChL
      obtain ⟨_, _, _, htR2, hwR_len, _, _, hwR_pred, htR_iff, hR_first, _, _⟩ := hChR
      have hSpL := hIntRimSpec (vMap (us[cur.val]'cur.isLt)) _ _ htL2 hwL_len
      have hSpR := hIntRimSpec (vMap (us[nxt.val]'nxt.isLt)) _ _ htR2 hwR_len
      rw [hSpL.2.2.1 _ (le_refl _) hEnd, hSpR.2.2.1 0 (Nat.zero_le _) hStart]
      set tL_list := tChainInt u (us[cur.val]'cur.isLt) b
      set wL_list := wChainInt u (us[cur.val]'cur.isLt) b
      set tR_list := tChainInt u (us[nxt.val]'nxt.isLt) b
      set wR_list := wChainInt u (us[nxt.val]'nxt.isLt) b
      have htL_mem : tL_list[wL_list.length]'(by omega) ∈ K'.tets :=
        ((htL_iff _).mpr (List.getElem_mem _)).1
      have htR_mem : tR_list[0]'(by omega) ∈ K'.tets :=
        ((htR_iff _).mpr (List.getElem_mem _)).1
      have hwL_mem := hwL_pred (wL_list[wL_list.length - 1]'(by omega)) (List.getElem_mem _)
      have hwR_mem := hwR_pred (wR_list[0]'(by omega)) (List.getElem_mem _)
      have hsubL : tL_list.length - 1 = wL_list.length := by omega
      have htL_eq : zhTetFinset (tL_list[wL_list.length]'(by omega)) =
          {vMap τ.1, vMap τ.2.1, vMap τ.2.2, wL_list[wL_list.length - 1]'(by omega)} := by
        have h1 := hL_last τ hτ huv (by omega) (by omega)
        rwa [hListGetEq tL_list (by omega) (by omega) hsubL] at h1
      have htR_eq : zhTetFinset (tR_list[0]'(by omega)) =
          {vMap τ.1, vMap τ.2.1, vMap τ.2.2, wR_list[0]'(by omega)} :=
        hR_first τ hτ hnu (by omega) (by omega)
      exact hCornerUnique τ hτ _ htL_mem _ htR_mem _ _
        hwL_mem.1 hwL_mem.2 hwR_mem.1 hwR_mem.2 htL_eq htR_eq
    have hCornerK2L : ∀ (hEndK2 : 2 * (wChainInt u (us[us.length - 2]'hk2_lt) b).length <
          (R_int ⟨us.length - 2, hk2_lt⟩).length)
        (hEndL : 2 * (wChainBdry u u_last b).length - 1 < R_bdryL.length),
        (R_int ⟨us.length - 2, hk2_lt⟩)[2 * (wChainInt u (us[us.length - 2]'hk2_lt) b).length]'hEndK2 =
          R_bdryL[2 * (wChainBdry u u_last b).length - 1]'hEndL := by
      intro hEndK2 hEndL
      rcases hSecTri ⟨us.length - 2, hk2_lt⟩ (Or.inr (by dsimp only; omega)) with ⟨τ, hτ, hmem⟩
      have hmod : (us.length - 2 + 1) % us.length = us.length - 1 := by
        rw [show us.length - 2 + 1 = us.length - 1 from by omega, Nat.mod_eq_of_lt hL_lt]
      have huL_eq : us[(us.length - 2 + 1) % us.length]'(by omega) = u_last :=
        hUsGetEq _ hL_lt hmod
      rw [huL_eq] at hmem
      obtain ⟨huk2_dir, huL_dir⟩ := hShiftEdges hmem
      have hChK2 := hChMid' ⟨us.length - 2, hk2_lt⟩ (by dsimp only; omega) (by dsimp only; omega)
      obtain ⟨_, _, _, htk2_2, hwk2_len, _, _, hwk2_pred, htk2_iff, _, _, hk2_last⟩ := hChK2
      obtain ⟨_, _, _, _, hwL_pred, htL_iff, _, _, hL_last⟩ := hChL_inst
      have hSpK2 := hIntRimSpec (vMap (us[us.length - 2]'hk2_lt)) _ _ htk2_2 hwk2_len
      have hidxL : 2 * (wChainBdry u u_last b).length - 1 =
          2 * ((wChainBdry u u_last b).length - 1) + 1 := by omega
      have hgetL : R_bdryL[2 * (wChainBdry u u_last b).length - 1]'hEndL =
          R_bdryL[2 * ((wChainBdry u u_last b).length - 1) + 1]'(by omega) :=
        hListGetEq R_bdryL _ _ hidxL
      rw [hSpK2.2.2.1 _ (le_refl _) hEndK2, hgetL,
        (hSpL.2.2 ((wChainBdry u u_last b).length - 1) (by omega) (by omega) (by omega)).2]
      set tk2_list := tChainInt u (us[us.length - 2]'hk2_lt) b
      set wk2_list := wChainInt u (us[us.length - 2]'hk2_lt) b
      set tL_list := tChainBdry u u_last b
      set wL_list := wChainBdry u u_last b
      have htk2_mem : tk2_list[wk2_list.length]'(by omega) ∈ K'.tets :=
        ((htk2_iff _).mpr (List.getElem_mem _)).1
      have htL_mem : tL_list[wL_list.length - 1]'(by omega) ∈ K'.tets :=
        ((htL_iff _).mpr (List.getElem_mem _)).1
      have hwk2_mem := hwk2_pred (wk2_list[wk2_list.length - 1]'(by omega)) (List.getElem_mem _)
      have hwL_mem := hwL_pred (wL_list[wL_list.length - 1]'(by omega)) (List.getElem_mem _)
      have hsubk2 : tk2_list.length - 1 = wk2_list.length := by omega
      have hsubL : tL_list.length - 1 = wL_list.length - 1 := by omega
      have htk2_eq : zhTetFinset (tk2_list[wk2_list.length]'(by omega)) =
          {vMap τ.1, vMap τ.2.1, vMap τ.2.2, wk2_list[wk2_list.length - 1]'(by omega)} := by
        have h1 := hk2_last τ hτ huk2_dir (by omega) (by omega)
        rwa [hListGetEq tk2_list (by omega) (by omega) hsubk2] at h1
      have htL_eq : zhTetFinset (tL_list[wL_list.length - 1]'(by omega)) =
          {vMap τ.1, vMap τ.2.1, vMap τ.2.2, wL_list[wL_list.length - 1]'(by omega)} := by
        have h1 := hL_last τ hτ (Or.inr huL_dir) (by omega) (by omega)
        rwa [hListGetEq tL_list (by omega) (by omega) hsubL] at h1
      exact hCornerUnique τ hτ _ htk2_mem _ htL_mem _ _
        hwk2_mem.1 hwk2_mem.2 hwL_mem.1 hwL_mem.2 htk2_eq htL_eq
    
    set B₀ := Q_u.getD 0 (pFund u)
    set C₀ := Q_u.getD 1 (pFund u)
    set m_lid₀ : ℝ × ℝ := (((pFund u).1 + B₀.1) / 2, mBotZ u u₀ b)
    set c₀_pt := (1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • B₀ + (1 / 3 : ℝ) • C₀
    set S₀ := 2 * (wChainBdry u u₀ b).length - 1 with hS0_def
    set piece1 := cut2cwSubSegPts m_lid₀ c₀_pt S₀
    set blkMidP : Fin (us.length - 2) → List (ℝ × ℝ) := fun j_m =>
      let idx := j_m.val + 1
      let v_idx := us[idx]'(by omega)
      let A := Q_u.getD (idx - 1) (pFund u)
      let B := Q_u.getD idx (pFund u)
      let C := Q_u.getD (idx + 1) (pFund u)
      let c_R := (1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B
      let m_B : ℝ × ℝ := (((pFund u).1 + B.1) / 2, mBotZ u v_idx b)
      let c_L := (1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
      let m_idx := (wChainInt u v_idx b).length
      cut2cwSubSegPts c_R m_B m_idx ++ cut2cwSubSegPts m_B c_L m_idx
    set piece2 := (List.finRange (us.length - 2)).flatMap blkMidP
    set A_last := Q_u.getD (us.length - 2) (pFund u)
    set B_last := Q_u.getD (us.length - 1) (pFund u)
    set c_last := (1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • A_last + (1 / 3 : ℝ) • B_last
    set m_lid_last : ℝ × ℝ := (((pFund u).1 + B_last.1) / 2, mBotZ u u_last b)
    set S_last := 2 * (wChainBdry u u_last b).length - 1 with hSL_def
    set piece3 := cut2cwSubSegPts c_last m_lid_last S_last ++ [m_lid_last]
    set rev_b := (bChainOf u b).reverse
    set piece4 := (List.finRange rev_b.length).flatMap (fun r =>
      let w_r := rev_b[r.val]'r.isLt
      let P_r : ℝ × ℝ := ((pFund u).1, pVertZ u w_r)
      if hr : r.val + 1 < rev_b.length then
        let P_nxt : ℝ × ℝ := ((pFund u).1, pVertZ u (rev_b[r.val + 1]'hr))
        [P_r, (1 / 2 : ℝ) • P_r + (1 / 2 : ℝ) • P_nxt]
      else [P_r])
    have hPrim_bdry : P_rim = piece1 ++ piece2 ++ piece3 ++ piece4 := by
      dsimp only [P_rim, cut2cwRimVerts2D]
      rw [hisInt]
      simp only [Bool.false_eq_true, ↓reduceIte, dif_pos hus3]
      rfl
    set blkMidS : Fin (us.length - 2) → List (Finset (Fin K'.n)) := fun j_m =>
      (R_int ⟨j_m.val + 1, by omega⟩).dropLast
    set simps1 := R_bdry0.dropLast
    set simps2 := (List.finRange (us.length - 2)).flatMap blkMidS
    set simps3 := R_bdryL.reverse
    have hCyc_bdry_eq : cyc_lid.map sdSimp = simps1 ++ simps2 ++ simps3 ++ R_arc :=
      hCyc_bdry h0_lt hL_lt hu_bdry
    
    have hAppend4 : ∀ {α : Type} (L₁ L₂ L₃ L₄ : List α),
        let L := L₁ ++ L₂ ++ L₃ ++ L₄
        L₁.length + L₂.length + L₃.length ≤ L.length ∧
        (∀ r (hr : r < L₁.length) (hlt : r < L.length), L[r]'hlt = L₁[r]'hr) ∧
        (∀ r (hr : r < L₂.length) (hlt : L₁.length + r < L.length),
          L[L₁.length + r]'hlt = L₂[r]'hr) ∧
        (∀ r (hr : r < L₃.length) (hlt : L₁.length + L₂.length + r < L.length),
          L[L₁.length + L₂.length + r]'hlt = L₃[r]'hr) := by
      intro α L₁ L₂ L₃ L₄ L
      refine ⟨by simp [L, List.length_append]; omega, ?_, ?_, ?_⟩
      · intro r hr _
        dsimp only [L]
        rw [List.getElem_append_left (by simp [List.length_append]; omega),
          List.getElem_append_left (by simp [List.length_append]; omega),
          List.getElem_append_left hr]
      · intro r hr _
        dsimp only [L]
        rw [List.getElem_append_left (by simp [List.length_append]; omega),
          List.getElem_append_left (by simp [List.length_append]; omega),
          List.getElem_append_right (by omega)]
        exact hListGetEq L₂ _ _ (by omega)
      · intro r hr _
        dsimp only [L]
        rw [List.getElem_append_left (by simp [List.length_append]; omega),
          List.getElem_append_right (by simp [List.length_append])]
        exact hListGetEq L₃ _ _ (by rw [List.length_append]; omega)
    have hP1_len : piece1.length = S₀ := (hSubSegSpec _ _ _).1
    have hS1_len : simps1.length = S₀ := by
      dsimp only [simps1, S₀]; rw [List.length_dropLast, hR0_len]
    have hP3_len : piece3.length = S_last + 1 := by
      dsimp only [piece3]; rw [List.length_append, (hSubSegSpec _ _ _).1, List.length_singleton]
    have hS3_len : simps3.length = S_last + 1 := by
      dsimp only [simps3, S_last]; rw [List.length_reverse, hRL_len]; omega
    have hBlkMidP_len : ∀ j_m : Fin (us.length - 2),
        (blkMidP j_m).length = 2 * (wChainInt u (us[j_m.val + 1]'(by omega)) b).length := by
      intro j_m; dsimp only [blkMidP]
      rw [List.length_append, (hSubSegSpec _ _ _).1, (hSubSegSpec _ _ _).1]; omega
    have hBlkMidS_len : ∀ j_m : Fin (us.length - 2),
        (blkMidS j_m).length = 2 * (wChainInt u (us[j_m.val + 1]'(by omega)) b).length := by
      intro j_m; dsimp only [blkMidS]
      have hlen_m := (hMidLen ⟨j_m.val + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)).2
      dsimp only at hlen_m
      rw [List.length_dropLast, hlen_m]; omega
    set offMid : ℕ → ℕ := fun s =>
      (((List.finRange (us.length - 2)).take s).map
        (fun j_m => 2 * (wChainInt u (us[j_m.val + 1]'(by omega)) b).length)).sum
    have hOffMidP : ∀ s : ℕ,
        (((List.finRange (us.length - 2)).take s).map (fun x => (blkMidP x).length)).sum =
          offMid s := by
      intro s; dsimp only [offMid]; congr 1; apply List.map_congr_left
      intro x _; exact hBlkMidP_len x
    have hOffMidS : ∀ s : ℕ,
        (((List.finRange (us.length - 2)).take s).map (fun x => (blkMidS x).length)).sum =
          offMid s := by
      intro s; dsimp only [offMid]; congr 1; apply List.map_congr_left
      intro x _; exact hBlkMidS_len x
    have hFM_MidP := hFlatMapIdx (List.finRange (us.length - 2)) blkMidP
    have hFM_MidS := hFlatMapIdx (List.finRange (us.length - 2)) blkMidS
    have hP2_len : piece2.length = offMid (us.length - 2) := by
      dsimp only [piece2]; rw [hFM_MidP.1, List.length_finRange, hOffMidP]
    have hS2_len : simps2.length = offMid (us.length - 2) := by
      dsimp only [simps2]; rw [hFM_MidS.1, List.length_finRange, hOffMidS]
    have hOffMidStep : ∀ (s : ℕ) (hs : s < us.length - 2),
        offMid (s + 1) = offMid s + 2 * (wChainInt u (us[s + 1]'(by omega)) b).length := by
      intro s hs
      have hs_fr : s < (List.finRange (us.length - 2)).length := by simp [hs]
      have hst := hFM_MidP.2.2.1 s hs_fr
      rw [hOffMidP, hOffMidP] at hst
      simp only [List.getElem_finRange, hBlkMidP_len] at hst
      exact hst
    have hOffMidMono : ∀ {s₁ s₂ : ℕ}, s₁ ≤ s₂ → s₂ ≤ us.length - 2 → offMid s₁ ≤ offMid s₂ := by
      intro s₁ s₂ hle hs₂
      induction hle with
      | refl => exact le_refl _
      | @step a _ ih =>
        have hst := hOffMidStep a (by omega)
        have ih' := ih (by omega)
        change offMid s₁ ≤ offMid (a + 1)
        omega
    have hP2_pos : 2 ≤ piece2.length := by
      rw [hP2_len]
      have hle1 : offMid 1 ≤ offMid (us.length - 2) := hOffMidMono (by omega) (le_refl _)
      have hst0 := hOffMidStep 0 (by omega)
      have h0 : offMid 0 = 0 := by simp [offMid]
      have hm1_pos : 1 ≤ (wChainInt u (us[0 + 1]'h1_lt) b).length := by
        have h := (hMidLen ⟨1, h1_lt⟩ (by dsimp only; omega) (by dsimp only; omega)).1
        simpa only using h
      rw [show (1 : ℕ) = 0 + 1 from rfl, hst0, h0, zero_add] at hle1
      exact le_trans (by simpa only [mul_one] using Nat.mul_le_mul_left 2 hm1_pos) hle1
    have hAppP := hAppend4 piece1 piece2 piece3 piece4
    have hAppS := hAppend4 simps1 simps2 simps3 R_arc
    have hBound123 : S₀ + piece2.length + (S_last + 1) ≤ P_rim.length := by
      rw [hPrim_bdry, ← hP1_len, ← hP3_len]; exact hAppP.1
    have hGetMid : ∀ (j_m : Fin (us.length - 2)) (r_loc : ℕ)
        (hr_loc : r_loc < 2 * (wChainInt u (us[j_m.val + 1]'(by omega)) b).length),
        offMid j_m.val + r_loc < piece2.length ∧
        (∀ hltP : offMid j_m.val + r_loc < piece2.length,
          piece2[offMid j_m.val + r_loc]'hltP =
            (blkMidP j_m)[r_loc]'(by rw [hBlkMidP_len]; exact hr_loc)) ∧
        (∀ hltS : offMid j_m.val + r_loc < simps2.length,
          simps2[offMid j_m.val + r_loc]'hltS =
            (R_int ⟨j_m.val + 1, by omega⟩)[r_loc]'(by
              have hlen_m := (hMidLen ⟨j_m.val + 1, by omega⟩ (by dsimp only; omega)
                (by dsimp only; omega)).2
              dsimp only at hlen_m; omega)) := by
      intro j_m r_loc hr_loc
      have hj_fr : j_m.val < (List.finRange (us.length - 2)).length := by simp [j_m.isLt]
      have hrP : r_loc < (blkMidP ((List.finRange (us.length - 2))[j_m.val]'hj_fr)).length := by
        simp only [List.getElem_finRange, Fin.eta, hBlkMidP_len]; exact hr_loc
      have hrS : r_loc < (blkMidS ((List.finRange (us.length - 2))[j_m.val]'hj_fr)).length := by
        simp only [List.getElem_finRange, Fin.eta, hBlkMidS_len]; exact hr_loc
      have hP_res := hFM_MidP.2.2.2 j_m.val hj_fr r_loc hrP
      have hS_res := hFM_MidS.2.2.2 j_m.val hj_fr r_loc hrS
      refine ⟨by dsimp only [piece2]; rw [← hOffMidP]; exact hP_res.1, ?_, ?_⟩
      · intro hltP
        have h1 := hP_res.2 (by rw [hOffMidP]; exact hltP)
        simp only [hOffMidP, List.getElem_finRange, Fin.eta] at h1
        exact h1
      · intro hltS
        have h1 := hS_res.2 (by rw [hOffMidS]; exact hltS)
        simp only [hOffMidS, List.getElem_finRange, Fin.eta] at h1
        have h2 : simps2[offMid j_m.val + r_loc]'hltS =
            (blkMidS j_m)[r_loc]'(by rw [hBlkMidS_len]; exact hr_loc) := h1
        rw [h2]
        exact List.getElem_dropLast _
    
    by_cases hi0 : i.val = 0
    · 
      have hv_eq_u0 : v = u₀ := hUsGetEq i.isLt h0_lt hi0
      have hCh_i : IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u v b
          (tChainBdry u v b) (wChainBdry u v b) := by
        rw [hv_eq_u0]; exact hCh0_inst
      obtain ⟨j, hj, hj1, β, hβ, hw_step⟩ := hBdryEdgeStep (Or.inl hi0) hCh_i
      have hj_S0 : j < S₀ := by rw [hS0_def, ← hv_eq_u0]; exact hj
      set r₀ := j with hr0_def
      have hr0_succ_lt : r₀ + 1 < P_rim.length := by omega
      have hr0_lt : r₀ < P_rim.length := by omega
      have hr0_cyc : r₀ < cyc_lid.length := Nat.lt_of_lt_of_eq hr0_lt hLenP
      have hr1_cyc : r₀ + 1 < cyc_lid.length := Nat.lt_of_lt_of_eq hr0_succ_lt hLenP
      set q' := (1 - β) • (P_rim[r₀]'hr0_lt) +
        β • (P_rim[(r₀ + 1) % P_rim.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr0_lt)))
      set c₀ := cyc_lid[r₀]'hr0_cyc
      set c₁' := cyc_lid[(r₀ + 1) % cyc_lid.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr0_cyc))
      have hPhi_q' : Φ_star q' =
          (1 - β) • (Pi.single c₀ (1 : ℝ) : Fin (cut2cSdCard K') → ℝ) +
          β • (Pi.single c₁' (1 : ℝ) : Fin (cut2cSdCard K') → ℝ) :=
        hPhiRim ⟨r₀, hr0_lt⟩ β hβ
      have hc0_eq : sdSimp c₀ =
          (cut2cBdryEdgeRimSimps v_u (vMap v) (tChainBdry u v b) (wChainBdry u v b))[j]'(
            Nat.lt_trans (Nat.lt_succ_self j) hj1) := by
        have hmap_get : (cyc_lid.map sdSimp)[r₀]'(by rw [List.length_map]; exact hr0_cyc) =
            sdSimp c₀ := by simp [c₀]
        rw [← hmap_get]
        have h1 : (cyc_lid.map sdSimp)[r₀]'(by rw [List.length_map]; exact hr0_cyc) =
            simps1[r₀]'(by rw [hS1_len]; exact hj_S0) := by
          simpa only [hCyc_bdry_eq] using
            hAppS.2.1 r₀ (by rw [hS1_len]; exact hj_S0)
              (by rw [← hCyc_bdry_eq, List.length_map]; exact hr0_cyc)
        rw [h1, List.getElem_dropLast]
        exact hBdryRimGetEq _ _ hv_eq_u0.symm rfl
      have hc1_eq : sdSimp c₁' =
          (cut2cBdryEdgeRimSimps v_u (vMap v) (tChainBdry u v b) (wChainBdry u v b))[j + 1]'hj1 := by
        have hmodC : (r₀ + 1) % cyc_lid.length = r₀ + 1 := Nat.mod_eq_of_lt hr1_cyc
        have hgetC : c₁' = cyc_lid[r₀ + 1]'hr1_cyc := hListGetEq cyc_lid _ _ hmodC
        rw [hgetC]
        have hmap_get : (cyc_lid.map sdSimp)[r₀ + 1]'(by rw [List.length_map]; exact hr1_cyc) =
            sdSimp (cyc_lid[r₀ + 1]'hr1_cyc) := by simp
        rw [← hmap_get]
        by_cases hj1_S0 : j + 1 < S₀
        · have h1 : (cyc_lid.map sdSimp)[r₀ + 1]'(by rw [List.length_map]; exact hr1_cyc) =
              simps1[r₀ + 1]'(by rw [hS1_len]; exact hj1_S0) := by
            simpa only [hCyc_bdry_eq] using
              hAppS.2.1 (r₀ + 1) (by rw [hS1_len]; exact hj1_S0)
                (by rw [← hCyc_bdry_eq, List.length_map]; exact hr1_cyc)
          rw [h1, List.getElem_dropLast]
          exact hBdryRimGetEq _ _ hv_eq_u0.symm rfl
        · have hj1_eq_S0 : j + 1 = S₀ := by omega
          have h1 : (cyc_lid.map sdSimp)[r₀ + 1]'(by rw [List.length_map]; exact hr1_cyc) =
              simps2[0]'(by rw [hS2_len, ← hP2_len]; omega) := by
            have hidx_eq : r₀ + 1 = simps1.length + 0 := by rw [hS1_len]; omega
            have hget_m : (cyc_lid.map sdSimp)[r₀ + 1]'(by rw [List.length_map]; exact hr1_cyc) =
                (cyc_lid.map sdSimp)[simps1.length + 0]'(by
                  rw [List.length_map]; omega) :=
              hListGetEq (cyc_lid.map sdSimp) _ _ hidx_eq
            rw [hget_m]
            simpa only [hCyc_bdry_eq] using
              hAppS.2.2.1 0 (by rw [hS2_len, ← hP2_len]; omega)
                (by rw [← hCyc_bdry_eq, List.length_map]; omega)
          rw [h1]
          have hm1_p : 1 ≤ (wChainInt u (us[0 + 1]'h1_lt) b).length := by
            have h := (hMidLen ⟨1, h1_lt⟩ (by dsimp only; omega) (by dsimp only; omega)).1
            simpa only using h
          have hmid0 := (hGetMid ⟨0, by omega⟩ 0 (by dsimp only; omega)).2.2
            (by rw [hS2_len, ← hP2_len]; simp [offMid]; omega)
          have hoff0 : offMid 0 + 0 = 0 := by simp [offMid]
          have hsimps2_0 : simps2[0]'(by rw [hS2_len, ← hP2_len]; omega) =
              simps2[offMid 0 + 0]'(by rw [hS2_len, ← hP2_len]; simp [offMid]; omega) :=
            hListGetEq simps2 _ _ hoff0.symm
          rw [hsimps2_0, hmid0, ← hCorner01 (by rw [hR0_len]; omega)
            (by
              have hlen1 := (hMidLen ⟨1, h1_lt⟩ (by dsimp only; omega) (by dsimp only; omega)).2
              omega)]
          exact hBdryRimGetEq _ _ hv_eq_u0.symm hj1_eq_S0.symm
      have hP0_seg : P_rim[r₀]'hr0_lt ∈ segment ℝ m_lid₀ c₀_pt := by
        have h1 : P_rim[r₀]'hr0_lt = piece1[r₀]'(by rw [hP1_len]; exact hj_S0) := by
          simpa only [hPrim_bdry] using
            hAppP.2.1 r₀ (by rw [hP1_len]; exact hj_S0) (by rw [← hPrim_bdry]; exact hr0_lt)
        rw [h1]
        exact (hSubSegSpec m_lid₀ c₀_pt S₀).2.2 r₀ hj_S0
      have hP1_seg : P_rim[(r₀ + 1) % P_rim.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr0_lt)) ∈
          segment ℝ m_lid₀ c₀_pt := by
        have hmodP : (r₀ + 1) % P_rim.length = r₀ + 1 := Nat.mod_eq_of_lt hr0_succ_lt
        have hgetP : P_rim[(r₀ + 1) % P_rim.length]'(by omega) = P_rim[r₀ + 1]'hr0_succ_lt :=
          hListGetEq P_rim _ _ hmodP
        rw [hgetP]
        by_cases hj1_S0 : j + 1 < S₀
        · have h1 : P_rim[r₀ + 1]'hr0_succ_lt = piece1[r₀ + 1]'(by rw [hP1_len]; exact hj1_S0) := by
            simpa only [hPrim_bdry] using
              hAppP.2.1 (r₀ + 1) (by rw [hP1_len]; exact hj1_S0)
                (by rw [← hPrim_bdry]; exact hr0_succ_lt)
          rw [h1]
          exact (hSubSegSpec m_lid₀ c₀_pt S₀).2.2 (r₀ + 1) hj1_S0
        · have hj1_eq_S0 : j + 1 = S₀ := by omega
          have hidx_eq : r₀ + 1 = piece1.length + 0 := by rw [hP1_len]; omega
          have hget_m : P_rim[r₀ + 1]'hr0_succ_lt = P_rim[piece1.length + 0]'(by omega) :=
            hListGetEq P_rim _ _ hidx_eq
          rw [hget_m]
          have h1 : P_rim[piece1.length + 0]'(by omega) = piece2[0]'(by omega) := by
            simpa only [hPrim_bdry] using
              hAppP.2.2.1 0 (by omega) (by rw [← hPrim_bdry]; omega)
          rw [h1]
          have hm1_pos : 1 ≤ (wChainInt u (us[0 + 1]'h1_lt) b).length := by
            have h := (hMidLen ⟨1, h1_lt⟩ (by dsimp only; omega) (by dsimp only; omega)).1
            simpa only using h
          have hmid0 := (hGetMid ⟨0, by omega⟩ 0 (by dsimp only; omega)).2.1
            (by simp [offMid]; omega)
          have hoff0 : offMid 0 + 0 = 0 := by simp [offMid]
          have hpiece2_0 : piece2[0]'(by omega) = piece2[offMid 0 + 0]'(by simp [offMid]; omega) :=
            hListGetEq piece2 _ _ hoff0.symm
          rw [hpiece2_0, hmid0]
          dsimp only [blkMidP]
          rw [List.getElem_append_left (by rw [(hSubSegSpec _ _ _).1]; exact hm1_pos),
            (hSubSegSpec _ _ _).2.1 hm1_pos]
          exact right_mem_segment ℝ m_lid₀ c₀_pt
      have hq'_seg0 : q' ∈ segment ℝ m_lid₀ c₀_pt :=
        (convex_segment m_lid₀ c₀_pt) hP0_seg hP1_seg (sub_nonneg.mpr hβ.2) hβ.1
          (sub_add_cancel 1 β)
      have hm_eq : m_lid₀ = (((pFund u).1 +
          (Q_u[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm)).1) / 2, mBotZ u v b) := by
        dsimp only [m_lid₀, B₀]
        have hBi : Q_u.getD 0 (pFund u) = Q_u[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm) :=
          (hQGetD h0_lt).trans (hListGetEq Q_u _ _ hi0.symm)
        rw [hBi, hv_eq_u0]
      have hc_eq : c₀_pt = (1 / 3 : ℝ) • pFund u +
          (1 / 3 : ℝ) • (Q_u[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm)) +
          (1 / 3 : ℝ) • (Q_u[(i.val + 1) % us.length]'(
            Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen.symm)) := by
        dsimp only [c₀_pt, B₀, C₀]
        have hmod1 : (i.val + 1) % us.length = 1 := by rw [hi0]; exact Nat.mod_eq_of_lt h1_lt
        have hBi : Q_u.getD 0 (pFund u) = Q_u[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm) :=
          (hQGetD h0_lt).trans (hListGetEq Q_u _ _ hi0.symm)
        have hCi : Q_u.getD 1 (pFund u) = Q_u[(i.val + 1) % us.length]'(
            Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen.symm) :=
          (hQGetD h1_lt).trans (hListGetEq Q_u _ _ hmod1.symm)
        rw [hBi, hCi]
      rw [hm_eq, hc_eq] at hq'_seg0
      obtain ⟨hq'_lid, hq'_wall⟩ := hLeftSeg (Or.inr (by omega)) q' hq'_seg0
      have hPhi_eq : Φ_star q = Φ_star q' := by
        change w = Φ_star q'
        rw [hw_step c₀ c₁' hc0_eq hc1_eq, hPhi_q']
      have hq_eq : q = q' := hInjStar hq hq'_lid hPhi_eq
      rwa [hq_eq]
    · by_cases hiL : i.val = us.length - 1
      · 
        have hv_eq_uL : v = u_last := hUsGetEq i.isLt hL_lt hiL
        have hCh_i : IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u v b
            (tChainBdry u v b) (wChainBdry u v b) := by
          rw [hv_eq_uL]; exact hChL_inst
        obtain ⟨j, hj, hj1, β, hβ, hw_step⟩ := hBdryEdgeStep (Or.inr hiL) hCh_i
        have hj_SL : j < S_last := by rw [hSL_def, ← hv_eq_uL]; exact hj
        set r_loc := S_last - 1 - j with hrloc_def
        have hrloc_lt : r_loc < S_last := by omega
        set off₃ := S₀ + piece2.length with hoff3_def
        set r₀ := off₃ + r_loc with hr0_def
        have hr0_succ_lt : r₀ + 1 < P_rim.length := by omega
        have hr0_lt : r₀ < P_rim.length := by omega
        have hr0_cyc : r₀ < cyc_lid.length := Nat.lt_of_lt_of_eq hr0_lt hLenP
        have hr1_cyc : r₀ + 1 < cyc_lid.length := Nat.lt_of_lt_of_eq hr0_succ_lt hLenP
        set γ : ℝ := 1 - β
        have hγ : γ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hβ.2], by linarith [hβ.1]⟩
        set q' := (1 - γ) • (P_rim[r₀]'hr0_lt) +
          γ • (P_rim[(r₀ + 1) % P_rim.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr0_lt)))
        set c₁' := cyc_lid[r₀]'hr0_cyc
        set c₀ := cyc_lid[(r₀ + 1) % cyc_lid.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr0_cyc))
        have hPhi_q' : Φ_star q' =
            (1 - β) • (Pi.single c₀ (1 : ℝ) : Fin (cut2cSdCard K') → ℝ) +
            β • (Pi.single c₁' (1 : ℝ) : Fin (cut2cSdCard K') → ℝ) := by
          have h1 := hPhiRim ⟨r₀, hr0_lt⟩ γ hγ
          dsimp only [q', c₁', c₀, γ] at h1 ⊢
          rw [h1, show 1 - (1 - β) = β from by ring, add_comm]
        have hoff3_S : off₃ = simps1.length + simps2.length := by
          dsimp only [off₃]; rw [hS1_len, hS2_len, hP2_len]
        have hc1_eq : sdSimp c₁' =
            (cut2cBdryEdgeRimSimps v_u (vMap v) (tChainBdry u v b) (wChainBdry u v b))[j + 1]'hj1 := by
          have hmap_get : (cyc_lid.map sdSimp)[r₀]'(by rw [List.length_map]; exact hr0_cyc) =
              sdSimp c₁' := by simp [c₁']
          rw [← hmap_get]
          have hidx_eq : r₀ = simps1.length + simps2.length + r_loc := by rw [← hoff3_S]
          have hget_m : (cyc_lid.map sdSimp)[r₀]'(by rw [List.length_map]; exact hr0_cyc) =
              (cyc_lid.map sdSimp)[simps1.length + simps2.length + r_loc]'(by
                rw [List.length_map]; omega) :=
            hListGetEq (cyc_lid.map sdSimp) _ _ hidx_eq
          rw [hget_m]
          have h1 : (cyc_lid.map sdSimp)[simps1.length + simps2.length + r_loc]'(by
              rw [List.length_map]; omega) =
              simps3[r_loc]'(by rw [hS3_len]; omega) := by
            simpa only [hCyc_bdry_eq] using
              hAppS.2.2.2 r_loc (by rw [hS3_len]; omega)
                (by rw [← hCyc_bdry_eq, List.length_map]; omega)
          rw [h1]
          dsimp only [simps3]
          rw [List.getElem_reverse]
          have hrev_idx : R_bdryL.length - 1 - r_loc = j + 1 := by rw [hRL_len]; omega
          exact hBdryRimGetEq _ _ hv_eq_uL.symm hrev_idx
        have hc0_eq : sdSimp c₀ =
            (cut2cBdryEdgeRimSimps v_u (vMap v) (tChainBdry u v b) (wChainBdry u v b))[j]'(
              Nat.lt_trans (Nat.lt_succ_self j) hj1) := by
          have hmodC : (r₀ + 1) % cyc_lid.length = r₀ + 1 := Nat.mod_eq_of_lt hr1_cyc
          have hgetC : c₀ = cyc_lid[r₀ + 1]'hr1_cyc := hListGetEq cyc_lid _ _ hmodC
          rw [hgetC]
          have hmap_get : (cyc_lid.map sdSimp)[r₀ + 1]'(by rw [List.length_map]; exact hr1_cyc) =
              sdSimp (cyc_lid[r₀ + 1]'hr1_cyc) := by simp
          rw [← hmap_get]
          have hidx_eq : r₀ + 1 = simps1.length + simps2.length + (r_loc + 1) := by
            rw [← hoff3_S]; omega
          have hget_m : (cyc_lid.map sdSimp)[r₀ + 1]'(by rw [List.length_map]; exact hr1_cyc) =
              (cyc_lid.map sdSimp)[simps1.length + simps2.length + (r_loc + 1)]'(by
                rw [List.length_map]; omega) :=
            hListGetEq (cyc_lid.map sdSimp) _ _ hidx_eq
          rw [hget_m]
          have h1 : (cyc_lid.map sdSimp)[simps1.length + simps2.length + (r_loc + 1)]'(by
              rw [List.length_map]; omega) =
              simps3[r_loc + 1]'(by rw [hS3_len]; omega) := by
            simpa only [hCyc_bdry_eq] using
              hAppS.2.2.2 (r_loc + 1) (by rw [hS3_len]; omega)
                (by rw [← hCyc_bdry_eq, List.length_map]; omega)
          rw [h1]
          dsimp only [simps3]
          rw [List.getElem_reverse]
          have hrev_idx : R_bdryL.length - 1 - (r_loc + 1) = j := by rw [hRL_len]; omega
          exact hBdryRimGetEq _ _ hv_eq_uL.symm hrev_idx
        have hoff3_P : off₃ = piece1.length + piece2.length := by dsimp only [off₃]; rw [hP1_len]
        have hP0_seg : P_rim[r₀]'hr0_lt ∈ segment ℝ c_last m_lid_last := by
          have hidx_eq : r₀ = piece1.length + piece2.length + r_loc := by rw [← hoff3_P]
          have hgetP : P_rim[r₀]'hr0_lt =
              P_rim[piece1.length + piece2.length + r_loc]'(by omega) :=
            hListGetEq P_rim _ _ hidx_eq
          rw [hgetP]
          have h1 : P_rim[piece1.length + piece2.length + r_loc]'(by omega) =
              piece3[r_loc]'(by rw [hP3_len]; omega) := by
            simpa only [hPrim_bdry] using
              hAppP.2.2.2 r_loc (by rw [hP3_len]; omega) (by rw [← hPrim_bdry]; omega)
          rw [h1]
          dsimp only [piece3]
          have hlt_sub : r_loc < (cut2cwSubSegPts c_last m_lid_last S_last).length := by
            rw [(hSubSegSpec _ _ _).1]; exact hrloc_lt
          rw [List.getElem_append_left hlt_sub]
          exact (hSubSegSpec c_last m_lid_last S_last).2.2 r_loc hrloc_lt
        have hP1_seg : P_rim[(r₀ + 1) % P_rim.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr0_lt)) ∈
            segment ℝ c_last m_lid_last := by
          have hmodP : (r₀ + 1) % P_rim.length = piece1.length + piece2.length + (r_loc + 1) := by
            rw [Nat.mod_eq_of_lt hr0_succ_lt, ← hoff3_P]; omega
          have hgetP : P_rim[(r₀ + 1) % P_rim.length]'(by omega) =
              P_rim[piece1.length + piece2.length + (r_loc + 1)]'(by omega) :=
            hListGetEq P_rim _ _ hmodP
          rw [hgetP]
          have h1 : P_rim[piece1.length + piece2.length + (r_loc + 1)]'(by omega) =
              piece3[r_loc + 1]'(by rw [hP3_len]; omega) := by
            simpa only [hPrim_bdry] using
              hAppP.2.2.2 (r_loc + 1) (by rw [hP3_len]; omega) (by rw [← hPrim_bdry]; omega)
          rw [h1]
          dsimp only [piece3]
          by_cases hr1_SL : r_loc + 1 < S_last
          · have hlt_sub : r_loc + 1 < (cut2cwSubSegPts c_last m_lid_last S_last).length := by
              rw [(hSubSegSpec _ _ _).1]; exact hr1_SL
            rw [List.getElem_append_left hlt_sub]
            exact (hSubSegSpec c_last m_lid_last S_last).2.2 (r_loc + 1) hr1_SL
          · have hr1_eq_SL : r_loc + 1 = S_last := by omega
            have hge_sub : (cut2cwSubSegPts c_last m_lid_last S_last).length ≤ r_loc + 1 := by
              rw [(hSubSegSpec _ _ _).1]; omega
            rw [List.getElem_append_right hge_sub]
            have hsub0 : r_loc + 1 - (cut2cwSubSegPts c_last m_lid_last S_last).length = 0 := by
              rw [(hSubSegSpec _ _ _).1]; omega
            rw [hListGetEq [m_lid_last] _ (by simp) hsub0, List.getElem_cons_zero]
            exact right_mem_segment ℝ c_last m_lid_last
        have hq'_segL : q' ∈ segment ℝ c_last m_lid_last :=
          (convex_segment c_last m_lid_last) hP0_seg hP1_seg (sub_nonneg.mpr hγ.2) hγ.1
            (sub_add_cancel 1 γ)
        have hprev_L : (i.val + us.length - 1) % us.length = us.length - 2 := by
          rw [hPrevPosEq i.val (by omega) i.isLt]; omega
        have hcL_eq : c_last = (1 / 3 : ℝ) • pFund u +
            (1 / 3 : ℝ) • (Q_u[(i.val + us.length - 1) % us.length]'(
              Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen.symm)) +
            (1 / 3 : ℝ) • (Q_u[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm)) := by
          dsimp only [c_last, A_last, B_last]
          have hAi : Q_u.getD (us.length - 2) (pFund u) =
              Q_u[(i.val + us.length - 1) % us.length]'(
                Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen.symm) :=
            (hQGetD hk2_lt).trans (hListGetEq Q_u _ _ hprev_L.symm)
          have hBi : Q_u.getD (us.length - 1) (pFund u) =
              Q_u[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm) :=
            (hQGetD hL_lt).trans (hListGetEq Q_u _ _ hiL.symm)
          rw [hAi, hBi]
        have hmL_eq : m_lid_last = (((pFund u).1 +
            (Q_u[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm)).1) / 2, mBotZ u v b) := by
          dsimp only [m_lid_last, B_last]
          have hBi : Q_u.getD (us.length - 1) (pFund u) =
              Q_u[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm) :=
            (hQGetD hL_lt).trans (hListGetEq Q_u _ _ hiL.symm)
          rw [hBi, hv_eq_uL]
        rw [hcL_eq, hmL_eq] at hq'_segL
        obtain ⟨hq'_lid, hq'_wall⟩ := hRightSeg (Or.inr (by omega)) q' hq'_segL
        have hPhi_eq : Φ_star q = Φ_star q' := by
          change w = Φ_star q'
          rw [hw_step c₀ c₁' hc0_eq hc1_eq, hPhi_q']
        have hq_eq : q = q' := hInjStar hq hq'_lid hPhi_eq
        rwa [hq_eq]
      · 
        have hCh_i := hChMid' i hi0 hiL
        obtain ⟨j, hj, hj1, β, hβ, hw_step⟩ := hIntEdgeStep (Or.inr ⟨hi0, hiL⟩) hCh_i
        set j_m : Fin (us.length - 2) := ⟨i.val - 1, by omega⟩
        have hjm_idx : j_m.val + 1 = i.val := by dsimp only [j_m]; omega
        have hv_jm : us[j_m.val + 1]'(by omega) = v := hUsGetEq _ i.isLt hjm_idx
        set m_i := (wChainInt u v b).length with hmi_def
        have hm_i1 : 1 ≤ m_i := (hMidLen i hi0 hiL).1
        have hj_jm : j < 2 * (wChainInt u (us[j_m.val + 1]'(by omega)) b).length := by
          rw [hv_jm]; exact hj
        set r₀ := S₀ + (offMid j_m.val + j) with hr0_def
        have hr0_mid_lt : offMid j_m.val + j < piece2.length := (hGetMid j_m j hj_jm).1
        have hr0_succ_lt : r₀ + 1 < P_rim.length := by omega
        have hr0_lt : r₀ < P_rim.length := by omega
        have hr0_cyc : r₀ < cyc_lid.length := Nat.lt_of_lt_of_eq hr0_lt hLenP
        have hr1_cyc : r₀ + 1 < cyc_lid.length := Nat.lt_of_lt_of_eq hr0_succ_lt hLenP
        set q' := (1 - β) • (P_rim[r₀]'hr0_lt) +
          β • (P_rim[(r₀ + 1) % P_rim.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr0_lt)))
        set c₀ := cyc_lid[r₀]'hr0_cyc
        set c₁' := cyc_lid[(r₀ + 1) % cyc_lid.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hr0_cyc))
        have hPhi_q' : Φ_star q' =
            (1 - β) • (Pi.single c₀ (1 : ℝ) : Fin (cut2cSdCard K') → ℝ) +
            β • (Pi.single c₁' (1 : ℝ) : Fin (cut2cSdCard K') → ℝ) :=
          hPhiRim ⟨r₀, hr0_lt⟩ β hβ
        have hFin_jm : (⟨j_m.val + 1, by omega⟩ : Fin us.length) = i := Fin.ext hjm_idx
        have hc0_eq : sdSimp c₀ = (R_int i)[j]'(Nat.lt_trans (Nat.lt_succ_self j) hj1) := by
          have hmap_get : (cyc_lid.map sdSimp)[r₀]'(by rw [List.length_map]; exact hr0_cyc) =
              sdSimp c₀ := by simp [c₀]
          rw [← hmap_get]
          have hidx_eq : r₀ = simps1.length + (offMid j_m.val + j) := by rw [hS1_len]
          have hget_m : (cyc_lid.map sdSimp)[r₀]'(by rw [List.length_map]; exact hr0_cyc) =
              (cyc_lid.map sdSimp)[simps1.length + (offMid j_m.val + j)]'(by
                rw [List.length_map]; omega) :=
            hListGetEq (cyc_lid.map sdSimp) _ _ hidx_eq
          rw [hget_m]
          have h1 : (cyc_lid.map sdSimp)[simps1.length + (offMid j_m.val + j)]'(by
              rw [List.length_map]; omega) =
              simps2[offMid j_m.val + j]'(by rw [hS2_len, ← hP2_len]; exact hr0_mid_lt) := by
            simpa only [hCyc_bdry_eq] using
              hAppS.2.2.1 (offMid j_m.val + j) (by rw [hS2_len, ← hP2_len]; exact hr0_mid_lt)
                (by rw [← hCyc_bdry_eq, List.length_map]; omega)
          rw [h1, (hGetMid j_m j hj_jm).2.2 (by rw [hS2_len, ← hP2_len]; exact hr0_mid_lt)]
          exact hRIntGetEq _ _ hFin_jm rfl
        have hprev_i : (i.val + us.length - 1) % us.length = i.val - 1 :=
          hPrevPosEq i.val (by omega) i.isLt
        have hnext_i : (i.val + 1) % us.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        set A_i := Q_u[(i.val + us.length - 1) % us.length]'(
          Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen.symm)
        set B_i := Q_u[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm)
        set C_i := Q_u[(i.val + 1) % us.length]'(
          Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hlen.symm)
        set c_Ri := (1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • A_i + (1 / 3 : ℝ) • B_i
        set m_Bi : ℝ × ℝ := (((pFund u).1 + B_i.1) / 2, mBotZ u v b)
        set c_Li := (1 / 3 : ℝ) • pFund u + (1 / 3 : ℝ) • B_i + (1 / 3 : ℝ) • C_i
        have hBlkMid_eq : blkMidP j_m =
            cut2cwSubSegPts c_Ri m_Bi m_i ++ cut2cwSubSegPts m_Bi c_Li m_i := by
          dsimp only [blkMidP, c_Ri, m_Bi, c_Li, m_i]
          have hA : Q_u.getD (j_m.val + 1 - 1) (pFund u) = A_i := by
            have h1 : j_m.val + 1 - 1 = i.val - 1 := by omega
            rw [h1]
            exact (hQGetD (by omega : i.val - 1 < us.length)).trans
              (hListGetEq Q_u _ _ hprev_i.symm)
          have hB : Q_u.getD (j_m.val + 1) (pFund u) = B_i := by
            rw [hjm_idx]; exact hQGetD i.isLt
          have hC : Q_u.getD (j_m.val + 1 + 1) (pFund u) = C_i := by
            have h1 : j_m.val + 1 + 1 = i.val + 1 := by omega
            rw [h1]
            exact (hQGetD (by omega : i.val + 1 < us.length)).trans
              (hListGetEq Q_u _ _ hnext_i.symm)
          rw [hv_jm, hA, hB, hC]
        have hP0_eq : P_rim[r₀]'hr0_lt =
            (blkMidP j_m)[j]'(by rw [hBlkMidP_len]; exact hj_jm) := by
          have hidx_eq : r₀ = piece1.length + (offMid j_m.val + j) := by rw [hP1_len]
          have hgetP : P_rim[r₀]'hr0_lt =
              P_rim[piece1.length + (offMid j_m.val + j)]'(by omega) :=
            hListGetEq P_rim _ _ hidx_eq
          rw [hgetP]
          have h1 : P_rim[piece1.length + (offMid j_m.val + j)]'(by omega) =
              piece2[offMid j_m.val + j]'hr0_mid_lt := by
            simpa only [hPrim_bdry] using
              hAppP.2.2.1 (offMid j_m.val + j) hr0_mid_lt (by rw [← hPrim_bdry]; omega)
          rw [h1, (hGetMid j_m j hj_jm).2.1 hr0_mid_lt]
        have hmodP : (r₀ + 1) % P_rim.length = r₀ + 1 := Nat.mod_eq_of_lt hr0_succ_lt
        have hmodC : (r₀ + 1) % cyc_lid.length = r₀ + 1 := Nat.mod_eq_of_lt hr1_cyc
        have hChordMid : q' ∈ D_lid ∧
            cut2cMkColPt 1 q' ∈ cut2cDualWallSet (pFund u) us Q_u (fun z => mBotZ u z b)
              isInt i hlen ∧
            sdSimp c₁' = (R_int i)[j + 1]'hj1 := by
          by_cases hj_half : j < m_i
          · have hP0_seg : P_rim[r₀]'hr0_lt ∈ segment ℝ c_Ri m_Bi := by
              rw [hP0_eq]; simp only [hBlkMid_eq]
              have hlt_sub : j < (cut2cwSubSegPts c_Ri m_Bi m_i).length := by
                rw [(hSubSegSpec _ _ _).1]; exact hj_half
              rw [List.getElem_append_left hlt_sub]
              exact (hSubSegSpec c_Ri m_Bi m_i).2.2 j hj_half
            have hj1_jm : j + 1 < 2 * (wChainInt u (us[j_m.val + 1]'(by omega)) b).length := by
              rw [hv_jm]; omega
            have hr1_mid_lt : offMid j_m.val + (j + 1) < piece2.length :=
              (hGetMid j_m (j + 1) hj1_jm).1
            have hc1_eq : sdSimp c₁' = (R_int i)[j + 1]'hj1 := by
              have hgetC : c₁' = cyc_lid[r₀ + 1]'hr1_cyc := hListGetEq cyc_lid _ _ hmodC
              rw [hgetC]
              have hmap_get : (cyc_lid.map sdSimp)[r₀ + 1]'(by rw [List.length_map]; exact hr1_cyc) =
                  sdSimp (cyc_lid[r₀ + 1]'hr1_cyc) := by simp
              rw [← hmap_get]
              have hidx_eq : r₀ + 1 = simps1.length + (offMid j_m.val + (j + 1)) := by
                rw [hS1_len]; omega
              have hget_m : (cyc_lid.map sdSimp)[r₀ + 1]'(by rw [List.length_map]; exact hr1_cyc) =
                  (cyc_lid.map sdSimp)[simps1.length + (offMid j_m.val + (j + 1))]'(by
                    rw [List.length_map]; omega) :=
                hListGetEq (cyc_lid.map sdSimp) _ _ hidx_eq
              rw [hget_m]
              have h1 : (cyc_lid.map sdSimp)[simps1.length + (offMid j_m.val + (j + 1))]'(by
                  rw [List.length_map]; omega) =
                  simps2[offMid j_m.val + (j + 1)]'(by rw [hS2_len, ← hP2_len]; exact hr1_mid_lt) := by
                simpa only [hCyc_bdry_eq] using
                  hAppS.2.2.1 _ (by rw [hS2_len, ← hP2_len]; exact hr1_mid_lt)
                    (by rw [← hCyc_bdry_eq, List.length_map]; omega)
              rw [h1, (hGetMid j_m (j + 1) hj1_jm).2.2 (by rw [hS2_len, ← hP2_len]; exact hr1_mid_lt)]
              exact hRIntGetEq _ _ hFin_jm rfl
            have hP1_seg : P_rim[(r₀ + 1) % P_rim.length]'(by omega) ∈ segment ℝ c_Ri m_Bi := by
              have hidx_eq : (r₀ + 1) % P_rim.length =
                  piece1.length + (offMid j_m.val + (j + 1)) := by rw [hmodP, hP1_len]; omega
              have hgetP : P_rim[(r₀ + 1) % P_rim.length]'(by omega) =
                  P_rim[piece1.length + (offMid j_m.val + (j + 1))]'(by omega) :=
                hListGetEq P_rim _ _ hidx_eq
              rw [hgetP]
              have h1 : P_rim[piece1.length + (offMid j_m.val + (j + 1))]'(by omega) =
                  piece2[offMid j_m.val + (j + 1)]'hr1_mid_lt := by
                simpa only [hPrim_bdry] using
                  hAppP.2.2.1 _ hr1_mid_lt (by rw [← hPrim_bdry]; omega)
              rw [h1, (hGetMid j_m (j + 1) hj1_jm).2.1 hr1_mid_lt]
              simp only [hBlkMid_eq]
              by_cases hj1_m : j + 1 < m_i
              · have hlt_sub : j + 1 < (cut2cwSubSegPts c_Ri m_Bi m_i).length := by
                  rw [(hSubSegSpec _ _ _).1]; exact hj1_m
                rw [List.getElem_append_left hlt_sub]
                exact (hSubSegSpec c_Ri m_Bi m_i).2.2 (j + 1) hj1_m
              · have hge_sub : (cut2cwSubSegPts c_Ri m_Bi m_i).length ≤ j + 1 := by
                  rw [(hSubSegSpec _ _ _).1]; omega
                rw [List.getElem_append_right hge_sub]
                have hsub0 : j + 1 - (cut2cwSubSegPts c_Ri m_Bi m_i).length = 0 := by
                  rw [(hSubSegSpec _ _ _).1]; omega
                rw [hListGetEq (cut2cwSubSegPts m_Bi c_Li m_i) _ (by rw [(hSubSegSpec _ _ _).1]; omega) hsub0]
                rw [(hSubSegSpec m_Bi c_Li m_i).2.1 hm_i1]
                exact right_mem_segment ℝ c_Ri m_Bi
            have hq'_seg : q' ∈ segment ℝ c_Ri m_Bi :=
              (convex_segment c_Ri m_Bi) hP0_seg hP1_seg (sub_nonneg.mpr hβ.2) hβ.1
                (sub_add_cancel 1 β)
            obtain ⟨hq'_lid, hq'_wall⟩ := hRightSeg (Or.inr (by omega)) q' hq'_seg
            exact ⟨hq'_lid, hq'_wall, hc1_eq⟩
          · have hP0_seg : P_rim[r₀]'hr0_lt ∈ segment ℝ m_Bi c_Li := by
              rw [hP0_eq]; simp only [hBlkMid_eq]
              have hge_sub : (cut2cwSubSegPts c_Ri m_Bi m_i).length ≤ j := by
                rw [(hSubSegSpec _ _ _).1]; omega
              rw [List.getElem_append_right hge_sub]
              have hsub_lt : j - (cut2cwSubSegPts c_Ri m_Bi m_i).length < m_i := by
                rw [(hSubSegSpec _ _ _).1]; omega
              exact (hSubSegSpec m_Bi c_Li m_i).2.2 _ hsub_lt
            by_cases hj1_lt2m : j + 1 < 2 * m_i
            · have hj1_jm : j + 1 < 2 * (wChainInt u (us[j_m.val + 1]'(by omega)) b).length := by
                rw [hv_jm]; exact hj1_lt2m
              have hr1_mid_lt : offMid j_m.val + (j + 1) < piece2.length :=
                (hGetMid j_m (j + 1) hj1_jm).1
              have hc1_eq : sdSimp c₁' = (R_int i)[j + 1]'hj1 := by
                have hgetC : c₁' = cyc_lid[r₀ + 1]'hr1_cyc := hListGetEq cyc_lid _ _ hmodC
                rw [hgetC]
                have hmap_get : (cyc_lid.map sdSimp)[r₀ + 1]'(by rw [List.length_map]; exact hr1_cyc) =
                    sdSimp (cyc_lid[r₀ + 1]'hr1_cyc) := by simp
                rw [← hmap_get]
                have hidx_eq : r₀ + 1 = simps1.length + (offMid j_m.val + (j + 1)) := by
                  rw [hS1_len]; omega
                have hget_m : (cyc_lid.map sdSimp)[r₀ + 1]'(by rw [List.length_map]; exact hr1_cyc) =
                    (cyc_lid.map sdSimp)[simps1.length + (offMid j_m.val + (j + 1))]'(by
                      rw [List.length_map]; omega) :=
                  hListGetEq (cyc_lid.map sdSimp) _ _ hidx_eq
                rw [hget_m]
                have h1 : (cyc_lid.map sdSimp)[simps1.length + (offMid j_m.val + (j + 1))]'(by
                    rw [List.length_map]; omega) =
                    simps2[offMid j_m.val + (j + 1)]'(by
                      rw [hS2_len, ← hP2_len]; exact hr1_mid_lt) := by
                  simpa only [hCyc_bdry_eq] using
                    hAppS.2.2.1 _ (by rw [hS2_len, ← hP2_len]; exact hr1_mid_lt)
                      (by rw [← hCyc_bdry_eq, List.length_map]; omega)
                rw [h1, (hGetMid j_m (j + 1) hj1_jm).2.2
                  (by rw [hS2_len, ← hP2_len]; exact hr1_mid_lt)]
                exact hRIntGetEq _ _ hFin_jm rfl
              have hP1_seg : P_rim[(r₀ + 1) % P_rim.length]'(by omega) ∈ segment ℝ m_Bi c_Li := by
                have hidx_eq : (r₀ + 1) % P_rim.length =
                    piece1.length + (offMid j_m.val + (j + 1)) := by rw [hmodP, hP1_len]; omega
                have hgetP : P_rim[(r₀ + 1) % P_rim.length]'(by omega) =
                    P_rim[piece1.length + (offMid j_m.val + (j + 1))]'(by omega) :=
                  hListGetEq P_rim _ _ hidx_eq
                rw [hgetP]
                have h1 : P_rim[piece1.length + (offMid j_m.val + (j + 1))]'(by omega) =
                    piece2[offMid j_m.val + (j + 1)]'hr1_mid_lt := by
                  simpa only [hPrim_bdry] using
                    hAppP.2.2.1 _ hr1_mid_lt (by rw [← hPrim_bdry]; omega)
                rw [h1, (hGetMid j_m (j + 1) hj1_jm).2.1 hr1_mid_lt]
                simp only [hBlkMid_eq]
                have hge_sub : (cut2cwSubSegPts c_Ri m_Bi m_i).length ≤ j + 1 := by
                  rw [(hSubSegSpec _ _ _).1]; omega
                rw [List.getElem_append_right hge_sub]
                have hsub_lt : j + 1 - (cut2cwSubSegPts c_Ri m_Bi m_i).length < m_i := by
                  rw [(hSubSegSpec _ _ _).1]; omega
                exact (hSubSegSpec m_Bi c_Li m_i).2.2 _ hsub_lt
              have hq'_seg : q' ∈ segment ℝ m_Bi c_Li :=
                (convex_segment m_Bi c_Li) hP0_seg hP1_seg (sub_nonneg.mpr hβ.2) hβ.1
                  (sub_add_cancel 1 β)
              obtain ⟨hq'_lid, hq'_wall⟩ := hLeftSeg (Or.inr (by omega)) q' hq'_seg
              exact ⟨hq'_lid, hq'_wall, hc1_eq⟩
            · 
              have hj1_eq2m : j + 1 = 2 * m_i := by omega
              have hoff_succ : offMid j_m.val + (j + 1) = offMid (j_m.val + 1) := by
                have hst := hOffMidStep j_m.val j_m.isLt
                rw [hv_jm] at hst
                omega
              by_cases hjm_nxt : j_m.val + 1 < us.length - 2
              · set j_nxt : Fin (us.length - 2) := ⟨j_m.val + 1, hjm_nxt⟩
                have hm_nxt1 : 1 ≤ (wChainInt u (us[j_nxt.val + 1]'(by omega)) b).length := by
                  have h := (hMidLen ⟨j_nxt.val + 1, by omega⟩ (by dsimp only [j_nxt]; omega)
                    (by dsimp only [j_nxt]; omega)).1
                  simpa only using h
                have hr1_mid_lt : offMid j_nxt.val + 0 < piece2.length :=
                  (hGetMid j_nxt 0 (by omega)).1
                have hc1_eq : sdSimp c₁' = (R_int i)[j + 1]'hj1 := by
                  have hgetC : c₁' = cyc_lid[r₀ + 1]'hr1_cyc := hListGetEq cyc_lid _ _ hmodC
                  rw [hgetC]
                  have hmap_get : (cyc_lid.map sdSimp)[r₀ + 1]'(by rw [List.length_map]; exact hr1_cyc) =
                      sdSimp (cyc_lid[r₀ + 1]'hr1_cyc) := by simp
                  rw [← hmap_get]
                  have hidx_eq : r₀ + 1 = simps1.length + (offMid j_nxt.val + 0) := by
                    dsimp only [r₀, j_nxt]; rw [hS1_len]; omega
                  have hget_m : (cyc_lid.map sdSimp)[r₀ + 1]'(by rw [List.length_map]; exact hr1_cyc) =
                      (cyc_lid.map sdSimp)[simps1.length + (offMid j_nxt.val + 0)]'(by
                        rw [List.length_map]; omega) :=
                    hListGetEq (cyc_lid.map sdSimp) _ _ hidx_eq
                  rw [hget_m]
                  have h1 : (cyc_lid.map sdSimp)[simps1.length + (offMid j_nxt.val + 0)]'(by
                      rw [List.length_map]; omega) =
                      simps2[offMid j_nxt.val + 0]'(by
                        rw [hS2_len, ← hP2_len]; exact hr1_mid_lt) := by
                    simpa only [hCyc_bdry_eq] using
                      hAppS.2.2.1 _ (by rw [hS2_len, ← hP2_len]; exact hr1_mid_lt)
                        (by rw [← hCyc_bdry_eq, List.length_map]; omega)
                  rw [h1, (hGetMid j_nxt 0 (by omega)).2.2
                    (by rw [hS2_len, ← hP2_len]; exact hr1_mid_lt)]
                  have hFin_nxt : (⟨j_nxt.val + 1, by omega⟩ : Fin us.length) =
                      ⟨i.val + 1, by omega⟩ := Fin.ext (by dsimp only [j_nxt]; omega)
                  have hlen_inxt : 0 < (R_int ⟨i.val + 1, by omega⟩).length := by
                    have h := (hMidLen ⟨i.val + 1, by omega⟩ (by dsimp only; omega)
                      (by dsimp only; omega)).2
                    omega
                  rw [hRIntGetEq _ hlen_inxt hFin_nxt rfl]
                  rw [← hCornerMid i.val (by omega) (by omega)
                    (by rw [(hMidLen i hi0 hiL).2]; omega) hlen_inxt]
                  exact hRIntGetEq _ _ (Fin.ext rfl) hj1_eq2m.symm
                have hP1_seg : P_rim[(r₀ + 1) % P_rim.length]'(by omega) ∈ segment ℝ m_Bi c_Li := by
                  have hidx_eq : (r₀ + 1) % P_rim.length =
                      piece1.length + (offMid j_nxt.val + 0) := by
                    dsimp only [r₀, j_nxt]; rw [hmodP, hP1_len]; omega
                  have hgetP : P_rim[(r₀ + 1) % P_rim.length]'(by omega) =
                      P_rim[piece1.length + (offMid j_nxt.val + 0)]'(by omega) :=
                    hListGetEq P_rim _ _ hidx_eq
                  rw [hgetP]
                  have h1 : P_rim[piece1.length + (offMid j_nxt.val + 0)]'(by omega) =
                      piece2[offMid j_nxt.val + 0]'hr1_mid_lt := by
                    simpa only [hPrim_bdry] using
                      hAppP.2.2.1 _ hr1_mid_lt (by rw [← hPrim_bdry]; omega)
                  rw [h1, (hGetMid j_nxt 0 (by omega)).2.1 hr1_mid_lt]
                  dsimp only [blkMidP]
                  rw [List.getElem_append_left (by rw [(hSubSegSpec _ _ _).1]; exact hm_nxt1),
                    (hSubSegSpec _ _ _).2.1 hm_nxt1]
                  have hAnxt : Q_u.getD (j_nxt.val + 1 - 1) (pFund u) = B_i := by
                    have hsub : j_nxt.val + 1 - 1 = i.val := by dsimp only [j_nxt]; omega
                    rw [hsub]; exact hQGetD i.isLt
                  have hBnxt : Q_u.getD (j_nxt.val + 1) (pFund u) = C_i := by
                    have hsub : j_nxt.val + 1 = i.val + 1 := by dsimp only [j_nxt]; omega
                    rw [hsub]
                    exact (hQGetD (by omega : i.val + 1 < us.length)).trans
                      (hListGetEq Q_u _ _ hnext_i.symm)
                  rw [hAnxt, hBnxt]
                  exact right_mem_segment ℝ m_Bi c_Li
                have hq'_seg : q' ∈ segment ℝ m_Bi c_Li :=
                  (convex_segment m_Bi c_Li) hP0_seg hP1_seg (sub_nonneg.mpr hβ.2) hβ.1
                    (sub_add_cancel 1 β)
                obtain ⟨hq'_lid, hq'_wall⟩ := hLeftSeg (Or.inr (by omega)) q' hq'_seg
                exact ⟨hq'_lid, hq'_wall, hc1_eq⟩
              · 
                have hjm_last : j_m.val + 1 = us.length - 2 := by omega
                have hi_k2 : i.val = us.length - 2 := by omega
                have hoff_end : offMid j_m.val + (j + 1) = offMid (us.length - 2) :=
                  hoff_succ.trans (congrArg offMid hjm_last)
                have hc1_eq : sdSimp c₁' = (R_int i)[j + 1]'hj1 := by
                  have hgetC : c₁' = cyc_lid[r₀ + 1]'hr1_cyc := hListGetEq cyc_lid _ _ hmodC
                  rw [hgetC]
                  have hmap_get : (cyc_lid.map sdSimp)[r₀ + 1]'(by rw [List.length_map]; exact hr1_cyc) =
                      sdSimp (cyc_lid[r₀ + 1]'hr1_cyc) := by simp
                  rw [← hmap_get]
                  have hidx_eq : r₀ + 1 = simps1.length + simps2.length + 0 := by
                    rw [hS1_len, hS2_len]; omega
                  have hget_m : (cyc_lid.map sdSimp)[r₀ + 1]'(by rw [List.length_map]; exact hr1_cyc) =
                      (cyc_lid.map sdSimp)[simps1.length + simps2.length + 0]'(by
                        rw [List.length_map]; omega) :=
                    hListGetEq (cyc_lid.map sdSimp) _ _ hidx_eq
                  rw [hget_m]
                  have h1 : (cyc_lid.map sdSimp)[simps1.length + simps2.length + 0]'(by
                      rw [List.length_map]; omega) =
                      simps3[0]'(by rw [hS3_len]; omega) := by
                    simpa only [hCyc_bdry_eq] using
                      hAppS.2.2.2 0 (by rw [hS3_len]; omega)
                        (by rw [← hCyc_bdry_eq, List.length_map]; omega)
                  rw [h1]
                  dsimp only [simps3]
                  rw [List.getElem_reverse]
                  have hrev0 : R_bdryL.length - 1 - 0 = 2 * (wChainBdry u u_last b).length - 1 := by
                    rw [hRL_len]; omega
                  rw [hListGetEq R_bdryL _ (by rw [hRL_len]; omega) hrev0]
                  have hlen_k2 : 2 * (wChainInt u (us[us.length - 2]'hk2_lt) b).length <
                      (R_int ⟨us.length - 2, hk2_lt⟩).length := by
                    have h := (hMidLen ⟨us.length - 2, hk2_lt⟩ (by dsimp only; omega)
                      (by dsimp only; omega)).2
                    dsimp only at h
                    omega
                  rw [← hCornerK2L hlen_k2 (by rw [hRL_len]; omega)]
                  have hFin_k2 : (⟨us.length - 2, hk2_lt⟩ : Fin us.length) = i := Fin.ext hi_k2.symm
                  have hv_k2 : us[us.length - 2]'hk2_lt = v := hUsGetEq hk2_lt i.isLt hi_k2.symm
                  exact hRIntGetEq _ _ hFin_k2 (by rw [hv_k2]; exact hj1_eq2m.symm)
                have hP1_seg : P_rim[(r₀ + 1) % P_rim.length]'(by omega) ∈ segment ℝ m_Bi c_Li := by
                  have hidx_eq : (r₀ + 1) % P_rim.length =
                      piece1.length + piece2.length + 0 := by
                    rw [hmodP, hP1_len, hP2_len]; omega
                  have hgetP : P_rim[(r₀ + 1) % P_rim.length]'(by omega) =
                      P_rim[piece1.length + piece2.length + 0]'(by omega) :=
                    hListGetEq P_rim _ _ hidx_eq
                  rw [hgetP]
                  have h1 : P_rim[piece1.length + piece2.length + 0]'(by omega) =
                      piece3[0]'(by rw [hP3_len]; omega) := by
                    simpa only [hPrim_bdry] using
                      hAppP.2.2.2 0 (by rw [hP3_len]; omega) (by rw [← hPrim_bdry]; omega)
                  rw [h1]
                  dsimp only [piece3]
                  have hSL_pos : 0 < S_last := by dsimp only [S_last]; omega
                  have hlt0 : 0 < (cut2cwSubSegPts c_last m_lid_last S_last).length := by
                    rw [(hSubSegSpec _ _ _).1]; exact hSL_pos
                  rw [List.getElem_append_left hlt0,
                    (hSubSegSpec c_last m_lid_last S_last).2.1 hSL_pos]
                  dsimp only [c_last, A_last, B_last]
                  have hAk2 : Q_u.getD (us.length - 2) (pFund u) = B_i :=
                    (hQGetD hk2_lt).trans (hListGetEq Q_u _ _ hi_k2.symm)
                  have hBk2 : Q_u.getD (us.length - 1) (pFund u) = C_i := by
                    have hn_eq : us.length - 1 = (i.val + 1) % us.length := by
                      rw [hnext_i]; omega
                    exact (hQGetD hL_lt).trans (hListGetEq Q_u _ _ hn_eq)
                  rw [hAk2, hBk2]
                  exact right_mem_segment ℝ m_Bi c_Li
                have hq'_seg : q' ∈ segment ℝ m_Bi c_Li :=
                  (convex_segment m_Bi c_Li) hP0_seg hP1_seg (sub_nonneg.mpr hβ.2) hβ.1
                    (sub_add_cancel 1 β)
                obtain ⟨hq'_lid, hq'_wall⟩ := hLeftSeg (Or.inr (by omega)) q' hq'_seg
                exact ⟨hq'_lid, hq'_wall, hc1_eq⟩
        obtain ⟨hq'_lid, hq'_wall, hc1_eq⟩ := hChordMid
        have hPhi_eq : Φ_star q = Φ_star q' := by
          change w = Φ_star q'
          rw [hw_step c₀ c₁' hc0_eq hc1_eq, hPhi_q']
        have hq_eq : q = q' := hInjStar hq hq'_lid hPhi_eq
        rwa [hq_eq]


theorem cut2cw_wall_record_and_cone_ties (W₁₁ M₁_ext K' M₂_ext : ZHCombMan3)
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
    (u : Fin N₂) (b : Bool)
    (lidTris2D : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
    (Ψ_lid : ℝ × ℝ → (Fin K'.n → ℝ)) :
    let C'₂ : Finset (Fin K'.n) := Finset.univ.image vMap
    let us := usOf u
    let Q_u := List.ofFn (fun i : Fin us.length =>
      cut2eAddZ1 (pFund (us[i.val]'i.isLt)) (shOf u i))
    let isInt := decide (u ∉ cyc₂_m ∧ u ∉ cyc₂_p)
    let D_lid := cut2cwLidSetP0 (pFund u) us Q_u (fun v => mBotZ u v b) isInt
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
          (wChainBdry u ((usOf u)[(usOf u).length - 1]'hL) b)))) →
    D_lid = {q : ℝ × ℝ | ∃ d ∈ lidTris2D, q ∈ triHull2D d} →
    Ψ_lid '' D_lid = cut2cLocalLidSet K' h' c₁ δ vMap u b →
    (∀ T ∈ cupTets, 0 < tetDet T) →
    (∀ rec ∈ wallRecs, Set.EqOn Ψ_cup (cut2cwTetAffEval rec.1 rec.2) (polyCellSet (tetCell rec.1))) →
    ∀ x ∈ Cyl_u, ∀ u' : Fin N₂, u' ≠ u →
      Ψ_cup x (vMap u') = Ψ_cup x (vMap u) →
      ∀ hlen : Q_u.length = us.length,
      (x = cut2cMkColPt 1 (cut2cProj02 x) ∧ cut2cProj02 x ∈ D_lid ∧
        Ψ_lid (cut2cProj02 x) (vMap u') = Ψ_lid (cut2cProj02 x) (vMap u)) ∨
      (∃ i : Fin us.length,
        us[i.val]'i.isLt = u' ∧
        x ∈ cut2cDualWallSet (pFund u) us Q_u (fun v => mBotZ u v b) isInt i hlen) :=
by
  classical
  
  have hFinset3Swap23 : ∀ {α : Type} [DecidableEq α] (a c d : α),
      ({a, d, c} : Finset α) = {a, c, d} := by
    intro α _ a c d; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hFinset3Rot : ∀ {α : Type} [DecidableEq α] (a c d : α),
      ({d, a, c} : Finset α) = {a, c, d} ∧ ({c, d, a} : Finset α) = {a, c, d} := by
    intro α _ a c d
    exact ⟨by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto,
           by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
  have hFinset4Append : ∀ {α : Type} [DecidableEq α] (x₁ x₂ x₃ y₁ y₂ y₃ w : α),
      ({x₁, x₂, x₃} : Finset α) = {y₁, y₂, y₃} →
      ({x₁, x₂, x₃, w} : Finset α) = {y₁, y₂, y₃, w} := by
    intro α _ x₁ x₂ x₃ y₁ y₂ y₃ w h3
    ext z
    have hz := Finset.ext_iff.mp h3 z
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    tauto
  have hNotNotMemOr : ∀ {α : Type} (x : α) (L₁ L₂ : List α),
      ¬ (x ∉ L₁ ∧ x ∉ L₂) → x ∈ L₁ ∨ x ∈ L₂ := by
    intro α x L₁ L₂ h; tauto

  have hConv3 : ∀ {E : Type} [AddCommGroup E] [Module ℝ E]
      (p₀ p₁ p₂ : E) (a₀ a₁ a₂ : ℝ),
      0 ≤ a₀ → 0 ≤ a₁ → 0 ≤ a₂ → a₀ + a₁ + a₂ = 1 →
      a₀ • p₀ + a₁ • p₁ + a₂ • p₂ ∈ convexHull ℝ ({p₀, p₁, p₂} : Set E) := by
    intro E _ _ p₀ p₁ p₂ a₀ a₁ a₂ ha₀ ha₁ ha₂ hsum
    let S : Set E := {p₀, p₁, p₂}
    have hp₀ : p₀ ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
    have hp₁ : p₁ ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
    have hp₂ : p₂ ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
    by_cases h12 : a₁ + a₂ = 0
    · have ha₁0 : a₁ = 0 := by linarith
      have ha₂0 : a₂ = 0 := by linarith
      have ha₀1 : a₀ = 1 := by linarith
      rw [ha₀1, ha₁0, ha₂0, one_smul, zero_smul, zero_smul, add_zero, add_zero]
      exact hp₀
    · have hpos : 0 < a₁ + a₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12)
      let q : E := (a₁ / (a₁ + a₂)) • p₁ + (a₂ / (a₁ + a₂)) • p₂
      have hq : q ∈ convexHull ℝ S :=
        convex_convexHull ℝ S hp₁ hp₂
          (div_nonneg ha₁ (le_of_lt hpos)) (div_nonneg ha₂ (le_of_lt hpos)) (by field_simp)
      have hcomb : a₀ • p₀ + (a₁ + a₂) • q ∈ convexHull ℝ S :=
        convex_convexHull ℝ S hp₀ hq ha₀ (le_of_lt hpos) (by linarith)
      have heq : a₀ • p₀ + a₁ • p₁ + a₂ • p₂ = a₀ • p₀ + (a₁ + a₂) • q := by
        dsimp only [q]
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h12, mul_div_cancel₀ _ h12, add_assoc]
      rw [heq]
      exact hcomb

  have hPairFlatMap : ∀ {α : Type} (m : ℕ) (f g : Fin m → α),
      let L := (List.finRange m).flatMap (fun r => [f r, g r])
      L.length = 2 * m ∧
      ∀ (a : ℕ) (ha : a < m) (h0 : 2 * a < L.length) (h1 : 2 * a + 1 < L.length),
        L[2 * a]'h0 = f ⟨a, ha⟩ ∧ L[2 * a + 1]'h1 = g ⟨a, ha⟩ := by
    intro α m
    induction m with
    | zero =>
      intro f g
      refine ⟨by simp, ?_⟩
      intro a ha
      omega
    | succ m ih =>
      intro f g
      have hfr : List.finRange (m + 1) = (0 : Fin (m + 1)) :: (List.finRange m).map Fin.succ :=
        List.finRange_succ
      let tail := (List.finRange m).flatMap (fun r => [f r.succ, g r.succ])
      have hL_eq : (List.finRange (m + 1)).flatMap (fun r => [f r, g r]) = [f 0, g 0] ++ tail := by
        rw [hfr, List.flatMap_cons, List.flatMap_map]
      obtain ⟨htail_len, htail_get⟩ := ih (fun r => f r.succ) (fun r => g r.succ)
      have htail_len' : tail.length = 2 * m := htail_len
      have hlen : ([f 0, g 0] ++ tail).length = 2 * (m + 1) := by
        rw [List.length_append, htail_len']
        change 2 + 2 * m = 2 * (m + 1)
        omega
      refine ⟨by rw [hL_eq]; exact hlen, ?_⟩
      intro a ha h0 h1
      cases a with
      | zero =>
        have h0' : 0 < ([f 0, g 0] : List α).length := by change 0 < 2; omega
        have h1' : 1 < ([f 0, g 0] : List α).length := by change 1 < 2; omega
        refine ⟨?_, ?_⟩
        · simp only [hL_eq, Nat.mul_zero]
          rw [List.getElem_append_left h0']
          rfl
        · simp only [hL_eq, Nat.mul_zero, Nat.zero_add]
          rw [List.getElem_append_left h1']
          rfl
      | succ d =>
        have hd : d < m := by omega
        have hge0 : ([f 0, g 0] : List α).length ≤ 2 * (d + 1) := by
          change 2 ≤ 2 * (d + 1); omega
        have hge1 : ([f 0, g 0] : List α).length ≤ 2 * (d + 1) + 1 := by
          change 2 ≤ 2 * (d + 1) + 1; omega
        have hlt0 : 2 * d < tail.length := by rw [htail_len']; omega
        have hlt1 : 2 * d + 1 < tail.length := by rw [htail_len']; omega
        obtain ⟨hg0, hg1⟩ := htail_get d hd hlt0 hlt1
        refine ⟨?_, ?_⟩
        · simp only [hL_eq]
          rw [List.getElem_append_right hge0]
          have hsub0 : 2 * (d + 1) - ([f 0, g 0] : List α).length = 2 * d := by
            change 2 * (d + 1) - 2 = 2 * d; omega
          simp only [hsub0]
          exact hg0
        · simp only [hL_eq]
          rw [List.getElem_append_right hge1]
          have hsub1 : 2 * (d + 1) + 1 - ([f 0, g 0] : List α).length = 2 * d + 1 := by
            change 2 * (d + 1) + 1 - 2 = 2 * d + 1; omega
          simp only [hsub1]
          exact hg1

  
  have hTetBaryCoords : ∀ (T : Tet3) (x : R3),
      0 < tetDet T → x ∈ polyCellSet (tetCell T) →
      (∀ j : Fin 4, 0 ≤ cut2cwTetBary T x j) ∧
      (∑ j : Fin 4, cut2cwTetBary T x j) = 1 ∧
      x = cut2cwTetBary T x 0 • T.1 + cut2cwTetBary T x 1 • T.2.1 +
          cut2cwTetBary T x 2 • T.2.2.1 + cut2cwTetBary T x 3 • T.2.2.2 := by
    intro T x hDet hx
    have hDet_ne : tetDet T ≠ 0 := ne_of_gt hDet
    have hIn1 : inner ℝ (tetNormal1 T) (x - T.1) = tetDet (T.1, x, T.2.2.1, T.2.2.2) := by
      simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
        tetNormal1, crossR3, BraidClosure.mkR3, tetDet, det3Vec, PiLp.sub_apply]
      norm_num
      ring
    have hIn2 : inner ℝ (tetNormal2 T) (x - T.1) = tetDet (T.1, T.2.1, x, T.2.2.2) := by
      simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
        tetNormal2, crossR3, BraidClosure.mkR3, tetDet, det3Vec, PiLp.sub_apply]
      norm_num
      ring
    have hIn3 : inner ℝ (tetNormal3 T) (x - T.1) = tetDet (T.1, T.2.1, T.2.2.1, x) := by
      simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
        tetNormal3, crossR3, BraidClosure.mkR3, tetDet, det3Vec, PiLp.sub_apply]
      norm_num
      ring
    have hIn0 : tetDet T - inner ℝ (tetNormal0 T) (x - T.1) = tetDet (x, T.2.1, T.2.2.1, T.2.2.2) := by
      rw [tetNormal0, inner_add_left, inner_add_left, hIn1, hIn2, hIn3]
      simp only [tetDet, det3Vec, PiLp.sub_apply]
      ring
    have hp1 : inner ℝ (-tetNormal1 T) x ≤ inner ℝ (-tetNormal1 T) T.1 :=
      hx (-tetNormal1 T, inner ℝ (-tetNormal1 T) T.1) (by simp [tetCell])
    have hp2 : inner ℝ (-tetNormal2 T) x ≤ inner ℝ (-tetNormal2 T) T.1 :=
      hx (-tetNormal2 T, inner ℝ (-tetNormal2 T) T.1) (by simp [tetCell])
    have hp3 : inner ℝ (-tetNormal3 T) x ≤ inner ℝ (-tetNormal3 T) T.1 :=
      hx (-tetNormal3 T, inner ℝ (-tetNormal3 T) T.1) (by simp [tetCell])
    have hp0 : inner ℝ (tetNormal0 T) x ≤ inner ℝ (tetNormal0 T) T.1 + tetDet T :=
      hx (tetNormal0 T, inner ℝ (tetNormal0 T) T.1 + tetDet T) (by simp [tetCell])
    rw [inner_neg_left, inner_neg_left] at hp1 hp2 hp3
    have hd1 : 0 ≤ tetDet (T.1, x, T.2.2.1, T.2.2.2) := by
      rw [← hIn1, inner_sub_right]; linarith
    have hd2 : 0 ≤ tetDet (T.1, T.2.1, x, T.2.2.2) := by
      rw [← hIn2, inner_sub_right]; linarith
    have hd3 : 0 ≤ tetDet (T.1, T.2.1, T.2.2.1, x) := by
      rw [← hIn3, inner_sub_right]; linarith
    have hd0 : 0 ≤ tetDet (x, T.2.1, T.2.2.1, T.2.2.2) := by
      rw [← hIn0, inner_sub_right]; linarith
    have hB0 : cut2cwTetBary T x 0 = tetDet (x, T.2.1, T.2.2.1, T.2.2.2) / tetDet T := rfl
    have hB1 : cut2cwTetBary T x 1 = tetDet (T.1, x, T.2.2.1, T.2.2.2) / tetDet T := rfl
    have hB2 : cut2cwTetBary T x 2 = tetDet (T.1, T.2.1, x, T.2.2.2) / tetDet T := rfl
    have hB3 : cut2cwTetBary T x 3 = tetDet (T.1, T.2.1, T.2.2.1, x) / tetDet T := rfl
    refine ⟨?_, ?_, ?_⟩
    · intro j
      have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
      rcases hj with rfl | rfl | rfl | rfl
      · rw [hB0]; exact div_nonneg hd0 (le_of_lt hDet)
      · rw [hB1]; exact div_nonneg hd1 (le_of_lt hDet)
      · rw [hB2]; exact div_nonneg hd2 (le_of_lt hDet)
      · rw [hB3]; exact div_nonneg hd3 (le_of_lt hDet)
    · rw [Fin.sum_univ_four, hB0, hB1, hB2, hB3,
        ← hIn0, ← hIn1, ← hIn2, ← hIn3, tetNormal0, inner_add_left, inner_add_left]
      field_simp [hDet_ne]
      ring
    · ext m
      have hm : m = 0 ∨ m = 1 ∨ m = 2 := by fin_cases m <;> simp
      rcases hm with rfl | rfl | rfl <;> {
        simp only [hB0, hB1, hB2, hB3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hDet_ne]
        dsimp only [tetDet, det3Vec, PiLp.sub_apply]
        ring }

  
  intro C'₂ us Q_u isInt D_lid wallRecs Ψ_cup cupTets Cyl_u
    hExc hStarSys hChains hLidCover hPsiLidImg hTetDet hWallEq
    x hx u' hu' hTie hlen

  obtain ⟨_, _, _, _, _, hδ_pos, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hInj_vMap, _, _, _, _, _, _, hActiveTet_full, _⟩ := hExc
  have hActiveTet : ∀ t ∈ K'.tets, (zhTetFinset t ∩ C'₂).Nonempty →
      ∀ w ∈ zhTetFinset t \ C'₂, 3 * δ ≤ |h' w - c₁| :=
    fun t ht_mem ht_ne => (hActiveTet_full t ht_mem ht_ne).2.2.1
  have hk3 : 3 ≤ us.length := (hStarSys.2.1 u).1
  have hFanTri : ∀ i : Fin us.length,
      ((u ∉ cyc₂_m ∧ u ∉ cyc₂_p) ∨ i.val + 1 < us.length) →
      ∃ τ ∈ tris₂,
        (u, us[i.val]'i.isLt,
         us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ∈
          [(τ.1, τ.2.1, τ.2.2), (τ.2.1, τ.2.2, τ.1), (τ.2.2, τ.1, τ.2.1)] := by
    intro i hCond
    obtain ⟨_, τ, hτ_mem, _k, hτ_cyc, _⟩ := hStarSys.2.2.2.1 u i hCond
    exact ⟨τ, hτ_mem, hτ_cyc⟩

  let v_u : Fin K'.n := vMap u
  let v' : Fin K'.n := vMap u'
  let p₀ : ℝ × ℝ := pFund u
  have hvu_C2 : v_u ∈ C'₂ := Finset.mem_image_of_mem vMap (Finset.mem_univ u)
  have hv'_C2 : v' ∈ C'₂ := Finset.mem_image_of_mem vMap (Finset.mem_univ u')
  have hv_ne : v' ≠ v_u := fun h => hu' (hInj_vMap h)

  
  have hBaryFlagEq : ∀ s : Finset (Fin K'.n), s ⊆ C'₂ →
      simpBarycenter K'.n s = cut2cFlagPt K'.n h' c₁ δ C'₂ s := by
    intro s hs
    have hEmpty : s \ C'₂ = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hs
    simp [cut2cFlagPt, hEmpty]

  have hFlagSingle : ∀ s : Finset (Fin K'.n),
      v_u ∈ s → (∀ w ∈ s \ C'₂, 3 * δ ≤ |h' w - c₁|) →
      let p_s := cut2cFlagPt K'.n h' c₁ δ C'₂ s
      0 < p_s v_u ∧ p_s v' = if v' ∈ s then p_s v_u else 0 := by
    intro s hvu_s h3δ_s
    let sA := s ∩ C'₂
    let sB := s \ C'₂
    by_cases hcard0 : sB.card = 0
    · have hp_eq : cut2cFlagPt K'.n h' c₁ δ C'₂ s = simpBarycenter K'.n s := by
        simp [cut2cFlagPt, sB, hcard0]
      have hcard_pos : 0 < s.card := Finset.card_pos.mpr ⟨v_u, hvu_s⟩
      have hcard_rpos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hcard_pos
      have hp_vu : simpBarycenter K'.n s v_u = (1 : ℝ) / (s.card : ℝ) := by
        simp [simpBarycenter, hvu_s]
      refine ⟨?_, ?_⟩
      · change 0 < cut2cFlagPt K'.n h' c₁ δ C'₂ s v_u
        rw [hp_eq, hp_vu]
        exact div_pos zero_lt_one hcard_rpos
      · change cut2cFlagPt K'.n h' c₁ δ C'₂ s v' =
          if v' ∈ s then cut2cFlagPt K'.n h' c₁ δ C'₂ s v_u else 0
        rw [hp_eq, hp_vu]
        simp [simpBarycenter]
    · have hsB_pos : 0 < sB.card := Nat.pos_of_ne_zero hcard0
      have hsB_ne : sB.Nonempty := Finset.card_pos.mp hsB_pos
      have hvu_sA : v_u ∈ sA := Finset.mem_inter.mpr ⟨hvu_s, hvu_C2⟩
      have hsA_pos : 0 < sA.card := Finset.card_pos.mpr ⟨v_u, hvu_sA⟩
      let S_B : ℝ := ∑ w ∈ sB, (1 - δ / |h' w - c₁|)
      have hSB_pos : 0 < S_B := by
        refine Finset.sum_pos (fun w hw => ?_) hsB_ne
        have h3 : 3 * δ ≤ |h' w - c₁| := h3δ_s w hw
        have habs_pos : 0 < |h' w - c₁| := by linarith
        have hdiv_lt : δ / |h' w - c₁| < 1 := (div_lt_one habs_pos).mpr (by linarith)
        linarith
      have hEvalC2 : ∀ y ∈ C'₂,
          cut2cFlagPt K'.n h' c₁ δ C'₂ s y =
            if y ∈ s then ((sA.card : ℝ) * (sB.card : ℝ))⁻¹ * S_B else 0 := by
        intro y hy_C2
        have hCross : ∀ a ∈ sA, ∀ w ∈ sB,
            cut2cCrossPt K'.n h' c₁ δ a w y = if a = y then 1 - δ / |h' w - c₁| else 0 := by
          intro a _ w hw
          have hw_not : w ∉ C'₂ := (Finset.mem_sdiff.mp hw).2
          have hy_ne_w : y ≠ w := fun h => hw_not (h ▸ hy_C2)
          simp only [cut2cCrossPt, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Pi.single_eq_of_ne hy_ne_w, mul_zero, add_zero]
          by_cases hay : y = a
          · subst hay; simp
          · have hya : a ≠ y := fun h => hay h.symm
            simp [hya]
        have hInner : ∀ a ∈ sA,
            (∑ w ∈ sB, cut2cCrossPt K'.n h' c₁ δ a w y) = if a = y then S_B else 0 := by
          intro a ha
          rw [Finset.sum_congr rfl (fun w hw => hCross a ha w hw)]
          by_cases hay : a = y
          · simp [hay, S_B]
          · simp [hay]
        have hy_sA_iff : y ∈ sA ↔ y ∈ s := by
          simp [sA, hy_C2]
        simp only [cut2cFlagPt, sB, hcard0, ↓reduceIte, Pi.smul_apply, smul_eq_mul,
          Finset.sum_apply]
        change ((sA.card : ℝ) * (sB.card : ℝ))⁻¹ * ∑ a ∈ sA, ∑ w ∈ sB, cut2cCrossPt K'.n h' c₁ δ a w y = _
        rw [Finset.sum_congr rfl hInner, Finset.sum_ite_eq']
        by_cases hys : y ∈ s
        · rw [if_pos (hy_sA_iff.mpr hys), if_pos hys]
        · rw [if_neg (fun h => hys (hy_sA_iff.mp h)), if_neg hys, mul_zero]
      have hp_vu : cut2cFlagPt K'.n h' c₁ δ C'₂ s v_u =
          ((sA.card : ℝ) * (sB.card : ℝ))⁻¹ * S_B := by
        rw [hEvalC2 v_u hvu_C2, if_pos hvu_s]
      refine ⟨?_, ?_⟩
      · change 0 < cut2cFlagPt K'.n h' c₁ δ C'₂ s v_u
        rw [hp_vu]
        have hden_pos : (0 : ℝ) < (sA.card : ℝ) * (sB.card : ℝ) :=
          mul_pos (Nat.cast_pos.mpr hsA_pos) (Nat.cast_pos.mpr hsB_pos)
        exact mul_pos (inv_pos.mpr hden_pos) hSB_pos
      · change cut2cFlagPt K'.n h' c₁ δ C'₂ s v' =
          if v' ∈ s then cut2cFlagPt K'.n h' c₁ δ C'₂ s v_u else 0
        rw [hEvalC2 v' hv'_C2, hp_vu]

  have hFlagTie4 : ∀ (b_w : Fin 4 → ℝ) (S : Fin 4 → Finset (Fin K'.n)),
      (∀ j : Fin 4, 0 ≤ b_w j) →
      (∀ j : Fin 4, 0 < b_w j → v_u ∈ S j ∧ ∀ w ∈ S j \ C'₂, 3 * δ ≤ |h' w - c₁|) →
      (∑ j : Fin 4, b_w j • cut2cFlagPt K'.n h' c₁ δ C'₂ (S j)) v' =
        (∑ j : Fin 4, b_w j • cut2cFlagPt K'.n h' c₁ δ C'₂ (S j)) v_u →
      ∀ j : Fin 4, 0 < b_w j → v' ∈ S j := by
    intro b_w S hb_nn hAct heq j hj_pos
    let term : Fin 4 → ℝ := fun r =>
      b_w r * (cut2cFlagPt K'.n h' c₁ δ C'₂ (S r) v_u -
               cut2cFlagPt K'.n h' c₁ δ C'₂ (S r) v')
    have hsum0 : term 0 + term 1 + term 2 + term 3 = 0 := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four] at heq
      dsimp only [term]
      linarith
    have hterm_nn : ∀ r : Fin 4, 0 ≤ term r := by
      intro r
      rcases eq_or_lt_of_le (hb_nn r) with hr0 | hr_pos
      · dsimp only [term]; rw [← hr0, zero_mul]
      · obtain ⟨hvu_Sr, h3δ_Sr⟩ := hAct r hr_pos
        obtain ⟨hp_pos, hp_v'⟩ := hFlagSingle (S r) hvu_Sr h3δ_Sr
        dsimp only [term]
        rw [hp_v']
        split_ifs <;> nlinarith
    by_contra hv'_not
    obtain ⟨hvu_Sj, h3δ_Sj⟩ := hAct j hj_pos
    obtain ⟨hp_pos, hp_v'⟩ := hFlagSingle (S j) hvu_Sj h3δ_Sj
    have hterm_pos : 0 < term j := by
      dsimp only [term]
      rw [hp_v', if_neg hv'_not, sub_zero]
      exact mul_pos hj_pos hp_pos
    have h0 := hterm_nn 0
    have h1 := hterm_nn 1
    have h2 := hterm_nn 2
    have h3 := hterm_nn 3
    have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
    rcases hj4 with rfl | rfl | rfl | rfl <;> linarith

  
  have hTriCycSet : ∀ (a c d : Fin N₂) (τ : CombTri N₂),
      (a, c, d) ∈ [(τ.1, τ.2.1, τ.2.2), (τ.2.1, τ.2.2, τ.1), (τ.2.2, τ.1, τ.2.1)] →
      (a, c) ∈ [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)] ∧
      (d, a) ∈ [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)] ∧
      ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n)) = {vMap a, vMap c, vMap d} := by
    intro a c d τ hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h1 | h2 | h3
    · rcases Prod.mk.inj h1 with ⟨rfl, h1'⟩
      rcases Prod.mk.inj h1' with ⟨rfl, rfl⟩
      exact ⟨by simp, by simp, rfl⟩
    · rcases Prod.mk.inj h2 with ⟨rfl, h2'⟩
      rcases Prod.mk.inj h2' with ⟨rfl, rfl⟩
      exact ⟨by simp, by simp, (hFinset3Rot (vMap τ.2.1) (vMap τ.2.2) (vMap τ.1)).1⟩
    · rcases Prod.mk.inj h3 with ⟨rfl, h3'⟩
      rcases Prod.mk.inj h3' with ⟨rfl, rfl⟩
      exact ⟨by simp, by simp, (hFinset3Rot (vMap τ.2.2) (vMap τ.1) (vMap τ.2.1)).2⟩

  
  have hBdryRimProps : ∀ (v y_end : Fin N₂)
      (tB : List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n)) (wB : List (Fin K'.n))
      (τ_in : CombTri N₂),
      IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u v b tB wB →
      τ_in ∈ tris₂ →
      ((u, v) ∈ [(τ_in.1, τ_in.2.1), (τ_in.2.1, τ_in.2.2), (τ_in.2.2, τ_in.1)] ∨
       (v, u) ∈ [(τ_in.1, τ_in.2.1), (τ_in.2.1, τ_in.2.2), (τ_in.2.2, τ_in.1)]) →
      ({vMap τ_in.1, vMap τ_in.2.1, vMap τ_in.2.2} : Finset (Fin K'.n)) =
        {v_u, vMap v, vMap y_end} →
      let rim := cut2cBdryEdgeRimSimps v_u (vMap v) tB wB
      2 ≤ rim.length ∧
      (∀ s ∈ rim, v_u ∈ s ∧ ∀ w ∈ s \ C'₂, 3 * δ ≤ |h' w - c₁|) ∧
      (∃ w_end ∉ C'₂,
        rim.getLastD {v_u, vMap v, vMap y_end} = {v_u, vMap v, vMap y_end, w_end} ∧
        ∀ hS : rim.length - 1 < rim.length,
          rim[rim.length - 1]'hS = {v_u, vMap v, vMap y_end, w_end}) ∧
      (∀ j : ℕ, j < rim.length - 1 → ∀ hlt : j < rim.length,
        ∀ z ∈ rim[j]'hlt, z ∈ C'₂ → z = v_u ∨ z = vMap v) := by
    intro v y_end tB wB τ_in hCh hτ_mem hτ_ed hτ_set
    obtain ⟨ht1, hmw, _, _, hw_out, ht_iff, _, ht_mid, ht_end⟩ := hCh
    let m := wB.length
    have hm1 : 1 ≤ m := by dsimp [m]; omega
    have ht_act : ∀ t ∈ tB, v_u ∈ zhTetFinset t ∧ ∀ w ∈ zhTetFinset t \ C'₂, 3 * δ ≤ |h' w - c₁| := by
      intro t ht
      obtain ⟨ht_K, huv_sub, _⟩ := (ht_iff t).mpr ht
      have hvu_t : v_u ∈ zhTetFinset t := huv_sub (by simp [v_u])
      have hne : (zhTetFinset t ∩ C'₂).Nonempty := ⟨v_u, Finset.mem_inter.mpr ⟨hvu_t, hvu_C2⟩⟩
      exact ⟨hvu_t, hActiveTet t ht_K hne⟩
    let f : Fin m → Finset (Fin K'.n) := fun r => {v_u, vMap v, wB[r.val]'r.isLt}
    let g : Fin m → Finset (Fin K'.n) := fun r => zhTetFinset (tB.getD r.val (v_u, v_u, v_u, v_u))
    have hg_eq : ∀ r : Fin m, g r = zhTetFinset (tB[r.val]'(by have := r.isLt; omega)) := by
      intro r
      have hlt : r.val < tB.length := by have := r.isLt; omega
      dsimp only [g]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      rfl
    obtain ⟨hLen, hGet⟩ := hPairFlatMap m f g
    have hrim_len : (cut2cBdryEdgeRimSimps v_u (vMap v) tB wB).length = 2 * m := hLen
    have hrim_2 : 2 ≤ (cut2cBdryEdgeRimSimps v_u (vMap v) tB wB).length := by
      rw [hrim_len]; omega
    have hEnd_tet : zhTetFinset (tB[m - 1]'(by omega)) =
        {v_u, vMap v, vMap y_end, wB[m - 1]'(by omega)} := by
      have hraw := ht_end τ_in hτ_mem hτ_ed (by omega) (by omega)
      have hidx : tB.length - 1 = m - 1 := by omega
      simp only [hidx] at hraw
      rw [hraw]
      exact hFinset4Append _ _ _ _ _ _ _ hτ_set
    refine ⟨hrim_2, ?_, ?_, ?_⟩
    · intro s hs
      unfold cut2cBdryEdgeRimSimps at hs
      rcases List.mem_flatMap.mp hs with ⟨r, _, hs_r⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_r
      rcases hs_r with rfl | rfl
      · refine ⟨by simp, ?_⟩
        intro w hw
        obtain ⟨hw_in, hw_not⟩ := Finset.mem_sdiff.mp hw
        have hw_eq : w = wB[r.val]'r.isLt := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
          rcases hw_in with rfl | rfl | rfl
          · exact absurd hvu_C2 hw_not
          · exact absurd (Finset.mem_image_of_mem vMap (Finset.mem_univ v)) hw_not
          · rfl
        rw [hw_eq]
        by_cases hr1 : r.val + 1 < m
        · have ht_mem : tB[r.val]'(by omega) ∈ tB := List.getElem_mem _
          have hw_t : wB[r.val]'r.isLt ∈ zhTetFinset (tB[r.val]'(by omega)) := by
            rw [ht_mid r.val hr1 (by omega)]; simp
          exact (ht_act _ ht_mem).2 _ (Finset.mem_sdiff.mpr ⟨hw_t, (hw_eq ▸ hw_not)⟩)
        · have hrm : r.val = m - 1 := by have := r.isLt; omega
          have ht_mem : tB[m - 1]'(by omega) ∈ tB := List.getElem_mem _
          have hw_t : wB[r.val]'r.isLt ∈ zhTetFinset (tB[m - 1]'(by omega)) := by
            rw [hEnd_tet]; simp [hrm]
          exact (ht_act _ ht_mem).2 _ (Finset.mem_sdiff.mpr ⟨hw_t, (hw_eq ▸ hw_not)⟩)
      · change v_u ∈ g r ∧ ∀ w ∈ g r \ C'₂, 3 * δ ≤ |h' w - c₁|
        rw [hg_eq r]
        exact ht_act _ (List.getElem_mem _)
    · refine ⟨wB[m - 1]'(by omega), (hw_out _ (List.getElem_mem _)).1, ?_, ?_⟩
      · have hS_lt : (cut2cBdryEdgeRimSimps v_u (vMap v) tB wB).length - 1 <
            (cut2cBdryEdgeRimSimps v_u (vMap v) tB wB).length := by rw [hrim_len]; omega
        have h1 : 2 * (m - 1) + 1 < ((List.finRange m).flatMap (fun r => [f r, g r])).length := by
          rw [hLen]; omega
        have h0 : 2 * (m - 1) < ((List.finRange m).flatMap (fun r => [f r, g r])).length := by
          rw [hLen]; omega
        have hidx : (cut2cBdryEdgeRimSimps v_u (vMap v) tB wB).length - 1 = 2 * (m - 1) + 1 := by
          rw [hrim_len]; omega
        rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem hS_lt]
        simp only [Option.getD_some]
        have hg_last := (hGet (m - 1) (by omega) h0 h1).2
        have hlast_eq : (cut2cBdryEdgeRimSimps v_u (vMap v) tB wB)[
            (cut2cBdryEdgeRimSimps v_u (vMap v) tB wB).length - 1]'hS_lt = g ⟨m - 1, by omega⟩ := by
          simp only [hidx]; exact hg_last
        rw [hlast_eq, hg_eq ⟨m - 1, by omega⟩, hEnd_tet]
      · intro hS
        have h0 : 2 * (m - 1) < ((List.finRange m).flatMap (fun r => [f r, g r])).length := by
          rw [hLen]; omega
        have h1 : 2 * (m - 1) + 1 < ((List.finRange m).flatMap (fun r => [f r, g r])).length := by
          rw [hLen]; omega
        have hidx : (cut2cBdryEdgeRimSimps v_u (vMap v) tB wB).length - 1 = 2 * (m - 1) + 1 := by
          rw [hrim_len]; omega
        have hg_last := (hGet (m - 1) (by omega) h0 h1).2
        have hlast_eq : (cut2cBdryEdgeRimSimps v_u (vMap v) tB wB)[
            (cut2cBdryEdgeRimSimps v_u (vMap v) tB wB).length - 1]'hS = g ⟨m - 1, by omega⟩ := by
          simp only [hidx]; exact hg_last
        rw [hlast_eq, hg_eq ⟨m - 1, by omega⟩, hEnd_tet]
    · intro j hj hlt z hz hz_C2
      have hj_2m : j < 2 * m - 1 := by rw [hrim_len] at hj; exact hj
      let a := j / 2
      have ha : a < m := by omega
      have h0 : 2 * a < ((List.finRange m).flatMap (fun r => [f r, g r])).length := by
        rw [hLen]; omega
      have h1 : 2 * a + 1 < ((List.finRange m).flatMap (fun r => [f r, g r])).length := by
        rw [hLen]; omega
      obtain ⟨hf_a, hg_a⟩ := hGet a ha h0 h1
      by_cases hev : j % 2 = 0
      · have hj_eq : j = 2 * a := by omega
        have hrim_j : (cut2cBdryEdgeRimSimps v_u (vMap v) tB wB)[j]'hlt = f ⟨a, ha⟩ := by
          simp only [hj_eq]; exact hf_a
        rw [hrim_j] at hz
        simp only [f, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · left; rfl
        · right; rfl
        · exact absurd hz_C2 (hw_out _ (List.getElem_mem _)).1
      · have hj_eq : j = 2 * a + 1 := by omega
        have ha1 : a + 1 < m := by omega
        have hrim_j : (cut2cBdryEdgeRimSimps v_u (vMap v) tB wB)[j]'hlt = g ⟨a, ha⟩ := by
          simp only [hj_eq]; exact hg_a
        rw [hrim_j, hg_eq ⟨a, ha⟩, ht_mid a ha1 (by omega)] at hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · left; rfl
        · right; rfl
        · exact absurd hz_C2 (hw_out _ (List.getElem_mem _)).1
        · exact absurd hz_C2 (hw_out _ (List.getElem_mem _)).1

  
  have hIntRimBase : ∀ (v : Fin N₂)
      (tI : List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n)) (wI : List (Fin K'.n)),
      IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u v b tI wI →
      let m := wI.length
      let R_int := cut2cIntEdgeRimSimps v_u (vMap v) tI wI
      1 ≤ m ∧
      R_int.length = 2 * m + 1 ∧
      (∀ (hR0 : 0 < R_int.length) (ht0 : 0 < tI.length),
        R_int[0]'hR0 = zhTetFinset (tI[0]'ht0)) ∧
      (∀ (hRL : 2 * m < R_int.length) (htL : m < tI.length),
        R_int[2 * m]'hRL = zhTetFinset (tI[m]'htL)) ∧
      (∀ d : ℕ, 0 < d → d < 2 * m → ∀ hd : d < R_int.length,
        ∀ z ∈ R_int[d]'hd, z ∈ C'₂ → z = v_u ∨ z = vMap v) ∧
      ((∃ τ_R ∈ tris₂, (v, u) ∈ [(τ_R.1, τ_R.2.1), (τ_R.2.1, τ_R.2.2), (τ_R.2.2, τ_R.1)]) ∨
       (∃ τ_L ∈ tris₂, (u, v) ∈ [(τ_L.1, τ_L.2.1), (τ_L.2.1, τ_L.2.2), (τ_L.2.2, τ_L.1)]) →
        ∀ s ∈ R_int, v_u ∈ s ∧ ∀ w ∈ s \ C'₂, 3 * δ ≤ |h' w - c₁|) := by
    intro v tI wI hCh
    obtain ⟨_, _, _, ht2, hmw, _, _, hw_out, ht_iff, ht_0, ht_mid, ht_end⟩ := hCh
    let m := wI.length
    have hm1 : 1 ≤ m := by dsimp [m]; omega
    have ht_act : ∀ t ∈ tI, v_u ∈ zhTetFinset t ∧ ∀ w ∈ zhTetFinset t \ C'₂, 3 * δ ≤ |h' w - c₁| := by
      intro t ht
      obtain ⟨ht_K, huv_sub, _⟩ := (ht_iff t).mpr ht
      have hvu_t : v_u ∈ zhTetFinset t := huv_sub (by simp [v_u])
      have hne : (zhTetFinset t ∩ C'₂).Nonempty := ⟨v_u, Finset.mem_inter.mpr ⟨hvu_t, hvu_C2⟩⟩
      exact ⟨hvu_t, hActiveTet t ht_K hne⟩
    let f : Fin m → Finset (Fin K'.n) := fun r => zhTetFinset (tI.getD r.val (v_u, v_u, v_u, v_u))
    let g : Fin m → Finset (Fin K'.n) := fun r => {v_u, vMap v, wI[r.val]'r.isLt}
    have hf_eq : ∀ r : Fin m, f r = zhTetFinset (tI[r.val]'(by have := r.isLt; omega)) := by
      intro r
      have hlt : r.val < tI.length := by have := r.isLt; omega
      dsimp only [f]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      rfl
    obtain ⟨hPLen, hPGet⟩ := hPairFlatMap m f g
    let pairL := (List.finRange m).flatMap (fun r => [f r, g r])
    have hPLen' : pairL.length = 2 * m := hPLen
    have htL_lt : m < tI.length := by omega
    have hLast : tI.getLast? = some (tI[m]'htL_lt) := by
      rw [List.getLast?_eq_getElem?]
      have hidx : tI.length - 1 = m := by omega
      rw [hidx, List.getElem?_eq_getElem htL_lt]
    have hR_eq : cut2cIntEdgeRimSimps v_u (vMap v) tI wI = pairL ++ [zhTetFinset (tI[m]'htL_lt)] := by
      unfold cut2cIntEdgeRimSimps
      rw [hLast]
    have hR_len : (cut2cIntEdgeRimSimps v_u (vMap v) tI wI).length = 2 * m + 1 := by
      rw [hR_eq, List.length_append, hPLen']; simp
    refine ⟨hm1, hR_len, ?_, ?_, ?_, ?_⟩
    · intro hR0 ht0
      have hp0 : 0 < pairL.length := by rw [hPLen']; omega
      have h1 : 1 < pairL.length := by rw [hPLen']; omega
      have hg0 := (hPGet 0 hm1 hp0 h1).1
      simp only [hR_eq]
      rw [List.getElem_append_left hp0]
      simpa [hf_eq ⟨0, hm1⟩] using hg0
    · intro hRL htL
      have hp_le : pairL.length ≤ 2 * m := by rw [hPLen']
      simp only [hR_eq]
      rw [List.getElem_append_right hp_le]
      simp [hPLen', m]
    · intro d hd_pos hd_lt hd z hz hz_C2
      have hp_d : d < pairL.length := by rw [hPLen']; omega
      have hR_d : (cut2cIntEdgeRimSimps v_u (vMap v) tI wI)[d]'hd = pairL[d]'hp_d := by
        simp only [hR_eq]
        exact List.getElem_append_left hp_d
      rw [hR_d] at hz
      let a := d / 2
      have ha : a < m := by omega
      have h0 : 2 * a < pairL.length := by rw [hPLen']; omega
      have h1 : 2 * a + 1 < pairL.length := by rw [hPLen']; omega
      obtain ⟨hf_a, hg_a⟩ := hPGet a ha h0 h1
      by_cases hev : d % 2 = 0
      · have hd_eq : d = 2 * a := by omega
        have ha_pos : 0 < a := by omega
        let r := a - 1
        have hr1 : r + 1 < m := by omega
        have hra : r + 1 = a := by omega
        have hpair_d : pairL[d]'hp_d = f ⟨a, ha⟩ := by simp only [hd_eq]; exact hf_a
        rw [hpair_d, hf_eq ⟨a, ha⟩] at hz
        have ht_r : zhTetFinset (tI[a]'(by omega)) =
            {v_u, vMap v, wI[r]'(Nat.lt_of_succ_lt hr1), wI[r + 1]'hr1} := by
          simpa [hra] using ht_mid r hr1 (by omega)
        rw [ht_r] at hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · left; rfl
        · right; rfl
        · exact absurd hz_C2 (hw_out _ (List.getElem_mem _)).1
        · exact absurd hz_C2 (hw_out _ (List.getElem_mem _)).1
      · have hd_eq : d = 2 * a + 1 := by omega
        have hpair_d : pairL[d]'hp_d = g ⟨a, ha⟩ := by simp only [hd_eq]; exact hg_a
        rw [hpair_d] at hz
        simp only [g, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · left; rfl
        · right; rfl
        · exact absurd hz_C2 (hw_out _ (List.getElem_mem _)).1
    · intro hTau s hs
      rw [hR_eq, List.mem_append] at hs
      rcases hs with hs_pair | hs_last
      · rcases List.mem_flatMap.mp hs_pair with ⟨r, _, hs_r⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_r
        rcases hs_r with rfl | rfl
        · rw [hf_eq r]
          exact ht_act _ (List.getElem_mem _)
        · refine ⟨by simp [g], ?_⟩
          intro w hw
          obtain ⟨hw_in, hw_not⟩ := Finset.mem_sdiff.mp hw
          have hw_eq : w = wI[r.val]'r.isLt := by
            simp only [g, Finset.mem_insert, Finset.mem_singleton] at hw_in
            rcases hw_in with rfl | rfl | rfl
            · exact absurd hvu_C2 hw_not
            · exact absurd (Finset.mem_image_of_mem vMap (Finset.mem_univ v)) hw_not
            · rfl
          rw [hw_eq]
          by_cases hr1 : r.val + 1 < m
          · have hw_t : wI[r.val]'r.isLt ∈ zhTetFinset (tI[r.val + 1]'(by omega)) := by
              rw [ht_mid r.val hr1 (by omega)]; simp
            exact (ht_act _ (List.getElem_mem _)).2 _ (Finset.mem_sdiff.mpr ⟨hw_t, hw_eq ▸ hw_not⟩)
          · by_cases hm2 : 2 ≤ m
            · let b_idx := m - 2
              have hb1 : b_idx + 1 < m := by omega
              have hrb : r.val = b_idx + 1 := by have := r.isLt; omega
              have hw_t : wI[r.val]'r.isLt ∈ zhTetFinset (tI[b_idx + 1]'(by omega)) := by
                rw [ht_mid b_idx hb1 (by omega)]; simp [hrb]
              exact (ht_act _ (List.getElem_mem _)).2 _ (Finset.mem_sdiff.mpr ⟨hw_t, hw_eq ▸ hw_not⟩)
            · have hm_eq1 : m = 1 := by omega
              have hr0 : r.val = 0 := by have := r.isLt; omega
              rcases hTau with ⟨τ_R, hτR_mem, hτR_ed⟩ | ⟨τ_L, hτL_mem, hτL_ed⟩
              · have hw_t : wI[r.val]'r.isLt ∈ zhTetFinset (tI[0]'(by omega)) := by
                  rw [ht_0 τ_R hτR_mem hτR_ed (by omega) (by omega)]; simp [hr0]
                exact (ht_act _ (List.getElem_mem _)).2 _ (Finset.mem_sdiff.mpr ⟨hw_t, hw_eq ▸ hw_not⟩)
              · have hw_t : wI[r.val]'r.isLt ∈ zhTetFinset (tI[tI.length - 1]'(by omega)) := by
                  rw [ht_end τ_L hτL_mem hτL_ed (by omega) (by omega)]
                  have hwm : wI.length - 1 = r.val := by dsimp [m] at hm_eq1; omega
                  simp [hwm]
                exact (ht_act _ (List.getElem_mem _)).2 _ (Finset.mem_sdiff.mpr ⟨hw_t, hw_eq ▸ hw_not⟩)
      · simp only [List.mem_singleton] at hs_last
        rw [hs_last]
        exact ht_act _ (List.getElem_mem _)

  
  have hRimHalf : ∀ idx : Fin us.length,
      let k := us.length
      let prev := (idx.val + k - 1) % k
      let next := (idx.val + 1) % k
      let v := us[idx.val]'idx.isLt
      ((isInt = true ∨ 0 < idx.val) →
        let y_R := us[prev]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt))
        let rim_R :=
          if isInt = false ∧ idx.val = k - 1 then
            cut2cBdryEdgeRimSimps v_u (vMap v) (tChainBdry u v b) (wChainBdry u v b)
          else
            ((cut2cIntEdgeRimSimps v_u (vMap v) (tChainInt u v b) (wChainInt u v b)).take
              ((wChainInt u v b).length + 1)).reverse
        2 ≤ rim_R.length ∧
        (∀ s ∈ rim_R, v_u ∈ s ∧ ∀ w ∈ s \ C'₂, 3 * δ ≤ |h' w - c₁|) ∧
        (∃ w_end ∉ C'₂,
          rim_R.getLastD {v_u, vMap v, vMap y_R} = {v_u, vMap v, vMap y_R, w_end} ∧
          ∀ hS : rim_R.length - 1 < rim_R.length,
            rim_R[rim_R.length - 1]'hS = {v_u, vMap v, vMap y_R, w_end}) ∧
        (∀ j : ℕ, j < rim_R.length - 1 → ∀ hlt : j < rim_R.length,
          ∀ z ∈ rim_R[j]'hlt, z ∈ C'₂ → z = v_u ∨ z = vMap v)) ∧
      ((isInt = true ∨ idx.val + 1 < k) →
        let y_L := us[next]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt))
        let rim_L :=
          if isInt = false ∧ idx.val = 0 then
            cut2cBdryEdgeRimSimps v_u (vMap v) (tChainBdry u v b) (wChainBdry u v b)
          else
            (cut2cIntEdgeRimSimps v_u (vMap v) (tChainInt u v b) (wChainInt u v b)).drop
              (wChainInt u v b).length
        2 ≤ rim_L.length ∧
        (∀ s ∈ rim_L, v_u ∈ s ∧ ∀ w ∈ s \ C'₂, 3 * δ ≤ |h' w - c₁|) ∧
        (∃ w_end ∉ C'₂,
          rim_L.getLastD {v_u, vMap v, vMap y_L} = {v_u, vMap v, vMap y_L, w_end} ∧
          ∀ hS : rim_L.length - 1 < rim_L.length,
            rim_L[rim_L.length - 1]'hS = {v_u, vMap v, vMap y_L, w_end}) ∧
        (∀ j : ℕ, j < rim_L.length - 1 → ∀ hlt : j < rim_L.length,
          ∀ z ∈ rim_L[j]'hlt, z ∈ C'₂ → z = v_u ∨ z = vMap v)) := by
    intro idx
    let k := us.length
    have hk_pos : 0 < k := Nat.zero_lt_of_lt idx.isLt
    let prev := (idx.val + k - 1) % k
    let next := (idx.val + 1) % k
    have hprev_lt : prev < k := Nat.mod_lt _ hk_pos
    have hnext_lt : next < k := Nat.mod_lt _ hk_pos
    let v := us[idx.val]'idx.isLt
    refine ⟨?_, ?_⟩
    · intro hActR
      let y_R := us[prev]'hprev_lt
      have hprev_next : (prev + 1) % k = idx.val := by
        by_cases h0 : 0 < idx.val
        · have heq1 : idx.val + k - 1 = k + (idx.val - 1) := by omega
          have hlt1 : idx.val - 1 < k := by omega
          have hp_eq : prev = idx.val - 1 := by
            dsimp only [prev]
            rw [heq1, Nat.add_mod_left, Nat.mod_eq_of_lt hlt1]
          rw [hp_eq, Nat.sub_add_cancel h0, Nat.mod_eq_of_lt idx.isLt]
        · have hidx0 : idx.val = 0 := by omega
          have hp_eq : prev = k - 1 := by
            dsimp only [prev]
            rw [hidx0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
          rw [hp_eq, Nat.sub_add_cancel (by omega), Nat.mod_self, hidx0]
      have hprev_cond : (u ∉ cyc₂_m ∧ u ∉ cyc₂_p) ∨ prev + 1 < k := by
        by_cases h0 : 0 < idx.val
        · right
          have heq1 : idx.val + k - 1 = k + (idx.val - 1) := by omega
          have hlt1 : idx.val - 1 < k := by omega
          have hp_eq : prev = idx.val - 1 := by
            dsimp only [prev]
            rw [heq1, Nat.add_mod_left, Nat.mod_eq_of_lt hlt1]
          omega
        · left
          rcases hActR with hInt | hPos
          · exact of_decide_eq_true hInt
          · omega
      obtain ⟨τ_R, hτR_mem, hτR_cyc⟩ := hFanTri ⟨prev, hprev_lt⟩ hprev_cond
      have hv_prev : us[(prev + 1) % us.length]'(Nat.mod_lt _ hk_pos) = v := by
        dsimp only [v]; congr 1
      have hτR_cyc' : (u, y_R, v) ∈ [(τ_R.1, τ_R.2.1, τ_R.2.2), (τ_R.2.1, τ_R.2.2, τ_R.1), (τ_R.2.2, τ_R.1, τ_R.2.1)] := by
        simpa only [hv_prev] using hτR_cyc
      obtain ⟨_, hvu_τR, hset_τR⟩ := hTriCycSet u y_R v τ_R hτR_cyc'
      have hset_τR' : ({vMap τ_R.1, vMap τ_R.2.1, vMap τ_R.2.2} : Finset (Fin K'.n)) =
          {v_u, vMap v, vMap y_R} := by
        rw [hset_τR]
        exact hFinset3Swap23 v_u (vMap v) (vMap y_R)
      by_cases hBdryCase : isInt = false ∧ idx.val = k - 1
      · have hu_bdry : u ∈ cyc₂_m ∨ u ∈ cyc₂_p :=
          hNotNotMemOr u cyc₂_m cyc₂_p (of_decide_eq_false hBdryCase.1)
        have hL_lt : us.length - 1 < us.length := by omega
        have hChBdry : IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u v b
            (tChainBdry u v b) (wChainBdry u v b) := by
          have hv_eq : v = us[us.length - 1]'hL_lt := by
            dsimp only [v]; congr 1; exact hBdryCase.2
          rw [hv_eq]
          exact (hChains.2 hu_bdry).2.2 hL_lt
        obtain ⟨h2, hActS, hEndS, hPurS⟩ :=
          hBdryRimProps v y_R (tChainBdry u v b) (wChainBdry u v b) τ_R
            hChBdry hτR_mem (Or.inr hvu_τR) hset_τR'
        dsimp only
        rw [if_pos hBdryCase]
        exact ⟨h2, hActS, hEndS, hPurS⟩
      · have hChInt : IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u v b
            (tChainInt u v b) (wChainInt u v b) := by
          by_cases hInt : isInt = true
          · exact hChains.1 (of_decide_eq_true hInt) v (List.getElem_mem _)
          · have hIntF : isInt = false := Bool.eq_false_iff.mpr hInt
            have hu_bdry : u ∈ cyc₂_m ∨ u ∈ cyc₂_p :=
              hNotNotMemOr u cyc₂_m cyc₂_p (of_decide_eq_false hIntF)
            have hneL : idx.val ≠ k - 1 := fun h => hBdryCase ⟨hIntF, h⟩
            have hne0 : idx.val ≠ 0 := by
              rcases hActR with hT | hPos
              · exact absurd hT hInt
              · omega
            exact (hChains.2 hu_bdry).1 idx hne0 hneL
        let tI := tChainInt u v b
        let wI := wChainInt u v b
        let m := wI.length
        let R_int := cut2cIntEdgeRimSimps v_u (vMap v) tI wI
        obtain ⟨hm1_raw, hR_len_raw, hR0, _, hR_pur, hR_act_cond⟩ := hIntRimBase v tI wI hChInt
        have hm1 : 1 ≤ m := hm1_raw
        have hR_len : R_int.length = 2 * m + 1 := hR_len_raw
        have hR_act : ∀ s ∈ R_int, v_u ∈ s ∧ ∀ w ∈ s \ C'₂, 3 * δ ≤ |h' w - c₁| :=
          hR_act_cond (Or.inl ⟨τ_R, hτR_mem, hvu_τR⟩)
        have htake_len : (R_int.take (m + 1)).length = m + 1 := by
          rw [List.length_take, hR_len]; omega
        have hrim_len : (R_int.take (m + 1)).reverse.length = m + 1 := by
          rw [List.length_reverse, htake_len]
        have hrim_get : ∀ j : ℕ, ∀ hj : j < (R_int.take (m + 1)).reverse.length,
            ((R_int.take (m + 1)).reverse)[j]'hj = R_int[m - j]'(by rw [hR_len]; omega) := by
          intro j hj
          rw [List.getElem_reverse, List.getElem_take]
          congr 1
          omega
        obtain ⟨_, _, _, ht2, hmw, _, _, hw_out, _, ht_0, _, _⟩ := hChInt
        have ht2' : 2 ≤ tI.length := ht2
        have ht0_pos : 0 < tI.length := by omega
        have hw0_pos : 0 < wI.length := hm1_raw
        have hEnd_tet : zhTetFinset (tI[0]'ht0_pos) =
            {v_u, vMap v, vMap y_R, wI[0]'hw0_pos} := by
          rw [ht_0 τ_R hτR_mem hvu_τR ht0_pos hw0_pos]
          exact hFinset4Append _ _ _ _ _ _ _ hset_τR'
        dsimp only
        rw [if_neg hBdryCase]
        change 2 ≤ (R_int.take (m + 1)).reverse.length ∧ _
        refine ⟨by rw [hrim_len]; omega, ?_, ?_, ?_⟩
        · intro s hs
          have hs_take : s ∈ R_int.take (m + 1) := List.mem_reverse.mp hs
          exact hR_act s (List.mem_of_mem_take hs_take)
        · have hS_lt : (R_int.take (m + 1)).reverse.length - 1 <
              (R_int.take (m + 1)).reverse.length := by rw [hrim_len]; omega
          have hLastElem : ((R_int.take (m + 1)).reverse)[(R_int.take (m + 1)).reverse.length - 1]'hS_lt =
              {v_u, vMap v, vMap y_R, wI[0]'hw0_pos} := by
            rw [hrim_get _ hS_lt]
            have hsub0 : m - ((R_int.take (m + 1)).reverse.length - 1) = 0 := by rw [hrim_len]; omega
            simp only [hsub0]
            rw [← hEnd_tet]
            exact hR0 (by rw [hR_len]; omega) ht0_pos
          refine ⟨wI[0]'hw0_pos, (hw_out _ (List.getElem_mem _)).1, ?_, ?_⟩
          · rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem hS_lt]
            simp only [Option.getD_some]
            exact hLastElem
          · intro _hS
            exact hLastElem
        · intro j hj hlt z hz hz_C2
          have hj_m : j < m := by
            change j < (R_int.take (m + 1)).reverse.length - 1 at hj
            rw [hrim_len] at hj; omega
          change z ∈ ((R_int.take (m + 1)).reverse)[j]'hlt at hz
          rw [hrim_get j hlt] at hz
          exact hR_pur (m - j) (by omega) (by omega) (by rw [hR_len]; omega) z hz hz_C2
    · intro hActL
      let y_L := us[next]'hnext_lt
      have hnext_cond : (u ∉ cyc₂_m ∧ u ∉ cyc₂_p) ∨ idx.val + 1 < k := by
        rcases hActL with hInt | hLt
        · exact Or.inl (of_decide_eq_true hInt)
        · exact Or.inr hLt
      obtain ⟨τ_L, hτL_mem, hτL_cyc⟩ := hFanTri idx hnext_cond
      obtain ⟨huv_τL, _, hset_τL⟩ := hTriCycSet u v y_L τ_L hτL_cyc
      by_cases hBdryCase : isInt = false ∧ idx.val = 0
      · have hu_bdry : u ∈ cyc₂_m ∨ u ∈ cyc₂_p :=
          hNotNotMemOr u cyc₂_m cyc₂_p (of_decide_eq_false hBdryCase.1)
        have hChBdry : IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u v b
            (tChainBdry u v b) (wChainBdry u v b) := by
          have hv_eq : v = us[0]'hk_pos := by dsimp only [v]; congr 1; exact hBdryCase.2
          rw [hv_eq]
          exact (hChains.2 hu_bdry).2.1 hk_pos
        obtain ⟨h2, hActS, hEndS, hPurS⟩ :=
          hBdryRimProps v y_L (tChainBdry u v b) (wChainBdry u v b) τ_L
            hChBdry hτL_mem (Or.inl huv_τL) hset_τL
        dsimp only
        rw [if_pos hBdryCase]
        exact ⟨h2, hActS, hEndS, hPurS⟩
      · have hChInt : IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u v b
            (tChainInt u v b) (wChainInt u v b) := by
          by_cases hInt : isInt = true
          · exact hChains.1 (of_decide_eq_true hInt) v (List.getElem_mem _)
          · have hIntF : isInt = false := Bool.eq_false_iff.mpr hInt
            have hu_bdry : u ∈ cyc₂_m ∨ u ∈ cyc₂_p :=
              hNotNotMemOr u cyc₂_m cyc₂_p (of_decide_eq_false hIntF)
            have hne0 : idx.val ≠ 0 := fun h => hBdryCase ⟨hIntF, h⟩
            have hneL : idx.val ≠ k - 1 := by
              rcases hActL with hT | hLt
              · exact absurd hT hInt
              · omega
            exact (hChains.2 hu_bdry).1 idx hne0 hneL
        let tI := tChainInt u v b
        let wI := wChainInt u v b
        let m := wI.length
        let R_int := cut2cIntEdgeRimSimps v_u (vMap v) tI wI
        obtain ⟨hm1_raw, hR_len_raw, _, hRL_get, hR_pur, hR_act_cond⟩ := hIntRimBase v tI wI hChInt
        have hm1 : 1 ≤ m := hm1_raw
        have hR_len : R_int.length = 2 * m + 1 := hR_len_raw
        have hR_act : ∀ s ∈ R_int, v_u ∈ s ∧ ∀ w ∈ s \ C'₂, 3 * δ ≤ |h' w - c₁| :=
          hR_act_cond (Or.inr ⟨τ_L, hτL_mem, huv_τL⟩)
        have hrim_len : (R_int.drop m).length = m + 1 := by
          rw [List.length_drop, hR_len]; omega
        have hrim_get : ∀ j : ℕ, ∀ hj : j < (R_int.drop m).length,
            (R_int.drop m)[j]'hj = R_int[m + j]'(by rw [hrim_len] at hj; rw [hR_len]; omega) := by
          intro j hj
          exact List.getElem_drop
        obtain ⟨_, _, _, ht2, hmw, _, _, hw_out, _, _, _, ht_end⟩ := hChInt
        have hmw' : m + 1 = tI.length := hmw
        have htL_lt : m < tI.length := by omega
        have hwL_lt : m - 1 < wI.length := by change m - 1 < m; omega
        have hEnd_tet : zhTetFinset (tI[m]'htL_lt) =
            {v_u, vMap v, vMap y_L, wI[m - 1]'hwL_lt} := by
          have htl_lt : (tChainInt u v b).length - 1 < (tChainInt u v b).length := by omega
          have hwl_lt : (wChainInt u v b).length - 1 < (wChainInt u v b).length := hwL_lt
          have hraw := ht_end τ_L hτL_mem huv_τL htl_lt hwl_lt
          have hidx_t : (tChainInt u v b).length - 1 = m := by
            change tI.length - 1 = m; omega
          have ht_eq : (tChainInt u v b)[(tChainInt u v b).length - 1]'htl_lt = tI[m]'htL_lt := by
            dsimp only [tI]; congr 1
          rw [ht_eq] at hraw
          rw [hraw]
          exact hFinset4Append _ _ _ _ _ _ _ hset_τL
        dsimp only
        rw [if_neg hBdryCase]
        change 2 ≤ (R_int.drop m).length ∧ _
        refine ⟨by rw [hrim_len]; omega, ?_, ?_, ?_⟩
        · intro s hs
          exact hR_act s (List.mem_of_mem_drop hs)
        · have hS_lt : (R_int.drop m).length - 1 < (R_int.drop m).length := by rw [hrim_len]; omega
          have hLastElem : (R_int.drop m)[(R_int.drop m).length - 1]'hS_lt =
              {v_u, vMap v, vMap y_L, wI[m - 1]'hwL_lt} := by
            rw [hrim_get _ hS_lt]
            have hadd : m + ((R_int.drop m).length - 1) = 2 * m := by rw [hrim_len]; omega
            simp only [hadd]
            rw [← hEnd_tet]
            exact hRL_get (by rw [hR_len]; omega) htL_lt
          refine ⟨wI[m - 1]'hwL_lt, (hw_out _ (List.getElem_mem _)).1, ?_, ?_⟩
          · rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem hS_lt]
            simp only [Option.getD_some]
            exact hLastElem
          · intro _hS
            exact hLastElem
        · intro j hj hlt z hz hz_C2
          have hj_m : j < m := by
            change j < (R_int.drop m).length - 1 at hj
            rw [hrim_len] at hj; omega
          change z ∈ (R_int.drop m)[j]'hlt at hz
          rw [hrim_get j hlt] at hz
          exact hR_pur (m + j) (by omega) (by omega) (by rw [hR_len]; omega) z hz hz_C2

  
  have hMk1 : ∀ (τ : ℝ) (q : ℝ × ℝ), (cut2cMkColPt τ q) 1 = τ := by
    intro τ q; simp [cut2cMkColPt, BraidClosure.mkR3]
  have hProjMk : ∀ (τ : ℝ) (q : ℝ × ℝ), cut2cProj02 (cut2cMkColPt τ q) = q := by
    intro τ q; ext <;> simp [cut2cProj02, cut2cMkColPt, BraidClosure.mkR3]
  have hMkProj : ∀ y : R3, cut2cMkColPt (y 1) (cut2cProj02 y) = y := by
    intro y; ext j; fin_cases j <;> simp [cut2cMkColPt, cut2cProj02, BraidClosure.mkR3]
  have hMk1Aff : ∀ (a c : ℝ) (q₁ q₂ : ℝ × ℝ), a + c = 1 →
      cut2cMkColPt 1 (a • q₁ + c • q₂) = a • cut2cMkColPt 1 q₁ + c • cut2cMkColPt 1 q₂ := by
    intro a c q₁ q₂ hac
    ext j; fin_cases j <;> simp [cut2cMkColPt, BraidClosure.mkR3] <;> linarith
  have hGetDQ : ∀ (a : ℕ) (ha : a < us.length),
      Q_u.getD a p₀ = Q_u[a]'(Nat.lt_of_lt_of_eq ha hlen.symm) := by
    intro a ha
    have hlt : a < Q_u.length := Nat.lt_of_lt_of_eq ha hlen.symm
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    rfl

  
  obtain ⟨T, hT_mem, hx_T⟩ := hx
  obtain ⟨hb_nn, hb_sum, hx_eq⟩ := hTetBaryCoords T x (hTetDet T hT_mem) hx_T
  have hT_split :
      (∃ d ∈ lidTris2D,
        T = (cut2cMkColPt 0 p₀, cut2cMkColPt 1 d.1, cut2cMkColPt 1 d.2.2, cut2cMkColPt 1 d.2.1)) ∨
      (∃ rec ∈ wallRecs, T = rec.1) := by
    unfold cupTets cut2cwCupTets at hT_mem
    rw [List.mem_append] at hT_mem
    rcases hT_mem with hLid | hWall
    · rcases List.mem_map.mp hLid with ⟨d, hd_mem, rfl⟩
      exact Or.inl ⟨d, hd_mem, rfl⟩
    · rcases List.mem_map.mp hWall with ⟨rec, hrec_mem, rfl⟩
      exact Or.inr ⟨rec, hrec_mem, rfl⟩

  rcases hT_split with ⟨d, hd_mem, hT_eq⟩ | ⟨rec, hrec_mem, hT_eq⟩
  · 
    left
    let μ := cut2cwTetBary T x
    have hμ_sum : μ 0 + μ 1 + μ 2 + μ 3 = 1 := by
      simpa [μ, Fin.sum_univ_four] using hb_sum
    have hμ0 : 0 ≤ μ 0 := hb_nn 0
    have hμ1 : 0 ≤ μ 1 := hb_nn 1
    have hμ2 : 0 ≤ μ 2 := hb_nn 2
    have hμ3 : 0 ≤ μ 3 := hb_nn 3
    have hx_lid : x = μ 0 • cut2cMkColPt 0 p₀ + μ 1 • cut2cMkColPt 1 d.1 +
        μ 2 • cut2cMkColPt 1 d.2.2 + μ 3 • cut2cMkColPt 1 d.2.1 := by
      simpa [μ, hT_eq] using hx_eq
    have hx1_eq : x 1 = μ 1 + μ 2 + μ 3 := by
      have hc := congrArg (fun z : R3 => z 1) hx_lid
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMk1] at hc
      linarith
    have hx1_nn : 0 ≤ x 1 := by linarith
    have hx1_le1 : x 1 ≤ 1 := by linarith
    have hProj_eq : cut2cProj02 x = μ 0 • p₀ + μ 1 • d.1 + μ 2 • d.2.2 + μ 3 • d.2.1 := by
      rw [hx_lid]
      ext <;> simp [cut2cProj02, cut2cMkColPt, BraidClosure.mkR3]
    rcases eq_or_lt_of_le hx1_nn with hx1_0 | hx1_pos
    · 
      exfalso
      have hμ1_0 : μ 1 = 0 := by linarith
      have hμ2_0 : μ 2 = 0 := by linarith
      have hμ3_0 : μ 3 = 0 := by linarith
      have hμ0_1 : μ 0 = 1 := by linarith
      have hproj_p0 : cut2cProj02 x = p₀ := by
        rw [hProj_eq, hμ0_1, hμ1_0, hμ2_0, hμ3_0]
        simp
      have hx_cone : x ∈ cut2cwLidConeSet p₀ D_lid :=
        ⟨⟨hx1_nn, hx1_le1⟩, Or.inl ⟨hx1_0.symm, hproj_p0⟩⟩
      have hPsi_x : Ψ_cup x = simpBarycenter K'.n {v_u} := by
        change cut2cwCupMap v_u p₀ D_lid Ψ_lid wallRecs x = simpBarycenter K'.n {v_u}
        rw [cut2cwCupMap, if_pos hx_cone, cut2cwLidEval, if_pos (le_of_eq hx1_0.symm)]
      have hv_ne' : vMap u' ≠ v_u := hv_ne
      have hvu_eq : vMap u = v_u := rfl
      rw [hPsi_x] at hTie
      simp [simpBarycenter, hv_ne', hvu_eq] at hTie
    · 
      let τ : ℝ := x 1
      have hτ_pos : 0 < τ := hx1_pos
      have hτ_ne : τ ≠ 0 := ne_of_gt hτ_pos
      let q_lid : ℝ × ℝ := (μ 1 / τ) • d.1 + (μ 3 / τ) • d.2.1 + (μ 2 / τ) • d.2.2
      have hq_tri : q_lid ∈ triHull2D d :=
        hConv3 d.1 d.2.1 d.2.2 (μ 1 / τ) (μ 3 / τ) (μ 2 / τ)
          (div_nonneg hμ1 (le_of_lt hτ_pos))
          (div_nonneg hμ3 (le_of_lt hτ_pos))
          (div_nonneg hμ2 (le_of_lt hτ_pos))
          (by field_simp [hτ_ne]; dsimp only [τ]; rw [hx1_eq]; ring)
      have hq_Dlid : q_lid ∈ D_lid := by
        rw [hLidCover]
        exact ⟨d, hd_mem, hq_tri⟩
      have hRay_eq : p₀ + τ⁻¹ • (cut2cProj02 x - p₀) = q_lid := by
        have hμ0_eq : μ 0 = 1 - τ := by dsimp [τ]; linarith
        ext <;> {
          simp only [q_lid, hProj_eq, hμ0_eq, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          field_simp [hτ_ne]
          ring }
      have hx_cone : x ∈ cut2cwLidConeSet p₀ D_lid := by
        refine ⟨⟨hx1_nn, hx1_le1⟩, Or.inr ⟨hτ_pos, ?_⟩⟩
        dsimp only [τ] at hRay_eq
        rw [hRay_eq]
        exact hq_Dlid
      have hPsi_x : Ψ_cup x = (1 - τ) • simpBarycenter K'.n {v_u} + τ • Ψ_lid q_lid := by
        change cut2cwCupMap v_u p₀ D_lid Ψ_lid wallRecs x = _
        rw [cut2cwCupMap, if_pos hx_cone, cut2cwLidEval, if_neg (not_le.mpr hτ_pos)]
        dsimp only [τ] at hRay_eq ⊢
        rw [hRay_eq]
      have hw_mem : Ψ_lid q_lid ∈ cut2cLocalLidSet K' h' c₁ δ vMap u b := by
        rw [← hPsiLidImg]
        exact Set.mem_image_of_mem Ψ_lid hq_Dlid
      rcases hw_mem with ⟨_, _, _, _, _, _, hw_dom_all⟩
      have hw_dom : Ψ_lid q_lid v' ≤ Ψ_lid q_lid v_u := hw_dom_all u'
      have hv_ne' : vMap u' ≠ v_u := hv_ne
      have hvu_eq : vMap u = v_u := rfl
      have hTie_eval : τ * Ψ_lid q_lid v' = (1 - τ) + τ * Ψ_lid q_lid v_u := by
        rw [hPsi_x] at hTie
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter,
          Finset.mem_singleton, hv_ne', hvu_eq, ↓reduceIte, Finset.card_singleton, Nat.cast_one,
          div_one, mul_zero, zero_add, mul_one] at hTie
        exact hTie
      have h1τ_nn : 0 ≤ 1 - τ := by dsimp [τ]; linarith
      have hdiff_nn : 0 ≤ Ψ_lid q_lid v_u - Ψ_lid q_lid v' := by linarith
      have hprod_nn : 0 ≤ τ * (Ψ_lid q_lid v_u - Ψ_lid q_lid v') :=
        mul_nonneg (le_of_lt hτ_pos) hdiff_nn
      have hτ_eq1 : τ = 1 := by linarith
      have hLid_tie : Ψ_lid q_lid v' = Ψ_lid q_lid v_u := by
        have hprod_0 : τ * (Ψ_lid q_lid v_u - Ψ_lid q_lid v') = 0 := by linarith
        rcases mul_eq_zero.mp hprod_0 with h0 | hsub0
        · exact absurd h0 hτ_ne
        · linarith
      have hx1_1 : x 1 = 1 := hτ_eq1
      have hq_proj : q_lid = cut2cProj02 x := by
        rw [← hRay_eq, hτ_eq1, inv_one, one_smul, add_sub_cancel]
      refine ⟨?_, ?_, ?_⟩
      · conv_lhs => rw [← hMkProj x, hx1_1]
      · rw [← hq_proj]; exact hq_Dlid
      · rw [← hq_proj]; exact hLid_tie
  · 
    right
    subst hT_eq
    have hPsi_rec : Ψ_cup x = cut2cwTetAffEval rec.1 rec.2 x := hWallEq rec hrec_mem hx_T
    have hAffTie : cut2cwTetAffEval rec.1 rec.2 x v' = cut2cwTetAffEval rec.1 rec.2 x v_u := by
      rw [← hPsi_rec]; exact hTie
    let b_w := cut2cwTetBary rec.1 x
    have hb_sum4 : b_w 0 + b_w 1 + b_w 2 + b_w 3 = 1 := by
      simpa [b_w, Fin.sum_univ_four] using hb_sum
    have hb0_nn : 0 ≤ b_w 0 := hb_nn 0
    have hb1_nn : 0 ≤ b_w 1 := hb_nn 1
    have hb2_nn : 0 ≤ b_w 2 := hb_nn 2
    have hb3_nn : 0 ≤ b_w 3 := hb_nn 3

    
    let k := us.length
    have hk_pos : 0 < k := by omega
    unfold wallRecs cut2cwWallRecords at hrec_mem
    rcases List.mem_flatMap.mp hrec_mem with ⟨idx, _, hrec_idx⟩
    dsimp only at hrec_idx
    rw [List.mem_append] at hrec_idx
    let prev := (idx.val + k - 1) % k
    let next := (idx.val + 1) % k
    have hprev_lt : prev < k := Nat.mod_lt _ hk_pos
    have hnext_lt : next < k := Nat.mod_lt _ hk_pos
    let v := us[idx.val]'idx.isLt
    let B_pt := Q_u[idx.val]'(Nat.lt_of_lt_of_eq idx.isLt hlen.symm)
    have hB_get : Q_u.getD idx.val p₀ = B_pt := hGetDQ idx.val idx.isLt
    let m₀_2d := (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • B_pt
    let m₁_2d : ℝ × ℝ := (m₀_2d.1, mBotZ u v b)
    let M₀ := cut2cMkColPt 0 m₀_2d
    let M₁ := cut2cMkColPt 1 ((p₀.1 + B_pt.1) / 2, mBotZ u v b)
    have hM₁_eq : cut2cMkColPt 1 m₁_2d = M₁ := by
      dsimp only [M₁, m₁_2d, m₀_2d]
      congr 1
      ext <;> simp <;> ring

    have hbu_act : v_u ∈ ({v_u} : Finset (Fin K'.n)) ∧
        ∀ w ∈ ({v_u} : Finset (Fin K'.n)) \ C'₂, 3 * δ ≤ |h' w - c₁| := by
      refine ⟨Finset.mem_singleton_self v_u, fun w hw => ?_⟩
      obtain ⟨hw_in, hw_not⟩ := Finset.mem_sdiff.mp hw
      rw [Finset.mem_singleton.mp hw_in] at hw_not
      exact absurd hvu_C2 hw_not
    have hbe_act : v_u ∈ ({v_u, vMap v} : Finset (Fin K'.n)) ∧
        ∀ w ∈ ({v_u, vMap v} : Finset (Fin K'.n)) \ C'₂, 3 * δ ≤ |h' w - c₁| := by
      refine ⟨by simp, fun w hw => ?_⟩
      obtain ⟨hw_in, hw_not⟩ := Finset.mem_sdiff.mp hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
      rcases hw_in with rfl | rfl
      · exact absurd hvu_C2 hw_not
      · exact absurd (Finset.mem_image_of_mem vMap (Finset.mem_univ v)) hw_not

    rcases hrec_idx with hrec_R | hrec_L
    · 
      by_cases hActR : isInt = true ∨ 0 < idx.val
      · rw [if_pos hActR] at hrec_R
        obtain ⟨hrimR_2, hrimR_act, ⟨w_end, hwend_not, hlastR_D, hlastR_get⟩, hrimR_pur⟩ :=
          (hRimHalf idx).1 hActR
        let y_R := us[prev]'hprev_lt
        let A_pt := Q_u[prev]'(Nat.lt_of_lt_of_eq hprev_lt hlen.symm)
        have hA_get : Q_u.getD prev p₀ = A_pt := hGetDQ prev hprev_lt
        let c_R := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • A_pt + (1 / 3 : ℝ) • B_pt
        let C₀ := cut2cMkColPt 0 c_R
        let C₁ := cut2cMkColPt 1 c_R
        let rim_R :=
          if isInt = false ∧ idx.val = k - 1 then
            cut2cBdryEdgeRimSimps v_u (vMap v) (tChainBdry u v b) (wChainBdry u v b)
          else
            ((cut2cIntEdgeRimSimps v_u (vMap v) (tChainInt u v b) (wChainInt u v b)).take
              ((wChainInt u v b).length + 1)).reverse
        have hrimR_2' : 2 ≤ rim_R.length := hrimR_2
        let S_R := rim_R.length - 1
        have hSR_1 : 1 ≤ S_R := by dsimp only [S_R]; omega
        
        let adj_R : Fin us.length := ⟨prev, hprev_lt⟩
        have hprev_next : (prev + 1) % k = idx.val := by
          by_cases h0 : 0 < idx.val
          · have heq1 : idx.val + k - 1 = k + (idx.val - 1) := by omega
            have hlt1 : idx.val - 1 < k := by omega
            have hp_eq : prev = idx.val - 1 := by
              dsimp only [prev]; rw [heq1, Nat.add_mod_left, Nat.mod_eq_of_lt hlt1]
            rw [hp_eq, Nat.sub_add_cancel h0, Nat.mod_eq_of_lt idx.isLt]
          · have hidx0 : idx.val = 0 := by omega
            have hp_eq : prev = k - 1 := by
              dsimp only [prev]; rw [hidx0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
            rw [hp_eq, Nat.sub_add_cancel (by omega), Nat.mod_self, hidx0]
        have hadjR_actL : isInt = true ∨ adj_R.val + 1 < us.length := by
          by_cases h0 : 0 < idx.val
          · right
            have heq1 : idx.val + k - 1 = k + (idx.val - 1) := by omega
            have hlt1 : idx.val - 1 < k := by omega
            have hp_eq : prev = idx.val - 1 := by
              dsimp only [prev]; rw [heq1, Nat.add_mod_left, Nat.mod_eq_of_lt hlt1]
            change prev + 1 < k; omega
          · left
            rcases hActR with hInt | hPos
            · exact hInt
            · omega
        simp only [List.mem_cons, List.mem_map] at hrec_R
        rcases hrec_R with hBase | ⟨r, _, hRim⟩
        · 
          rw [hB_get, hA_get] at hBase
          let S_vec : Fin 4 → Finset (Fin K'.n) :=
            ![{v_u}, {v_u, vMap v}, {v_u, vMap v, vMap y_R}, rim_R.getLastD {v_u, vMap v, vMap y_R}]
          have hbf_act : v_u ∈ ({v_u, vMap v, vMap y_R} : Finset (Fin K'.n)) ∧
              ∀ w ∈ ({v_u, vMap v, vMap y_R} : Finset (Fin K'.n)) \ C'₂, 3 * δ ≤ |h' w - c₁| := by
            refine ⟨by simp, fun w hw => ?_⟩
            obtain ⟨hw_in, hw_not⟩ := Finset.mem_sdiff.mp hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
            rcases hw_in with rfl | rfl | rfl
            · exact absurd hvu_C2 hw_not
            · exact absurd (Finset.mem_image_of_mem vMap (Finset.mem_univ v)) hw_not
            · exact absurd (Finset.mem_image_of_mem vMap (Finset.mem_univ y_R)) hw_not
          have hlast_act : v_u ∈ rim_R.getLastD {v_u, vMap v, vMap y_R} ∧
              ∀ w ∈ (rim_R.getLastD {v_u, vMap v, vMap y_R}) \ C'₂, 3 * δ ≤ |h' w - c₁| := by
            have hS_lt : rim_R.length - 1 < rim_R.length := by omega
            have heq_last : rim_R.getLastD {v_u, vMap v, vMap y_R} = rim_R[rim_R.length - 1]'hS_lt := by
              rw [hlastR_D, hlastR_get hS_lt]
            rw [heq_last]
            exact hrimR_act _ (List.getElem_mem _)
          have hW_eq : rec.2 = fun j => cut2cFlagPt K'.n h' c₁ δ C'₂ (S_vec j) := by
            rw [hBase]
            ext j i_v
            have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
            rcases hj with rfl | rfl | rfl | rfl
            · change simpBarycenter K'.n {v_u} i_v = cut2cFlagPt K'.n h' c₁ δ C'₂ {v_u} i_v
              rw [hBaryFlagEq {v_u} (by intro z hz; rw [Finset.mem_singleton.mp hz]; exact hvu_C2)]
            · change simpBarycenter K'.n {v_u, vMap v} i_v = cut2cFlagPt K'.n h' c₁ δ C'₂ {v_u, vMap v} i_v
              rw [hBaryFlagEq {v_u, vMap v} (by
                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl
                · exact hvu_C2
                · exact Finset.mem_image_of_mem vMap (Finset.mem_univ v))]
            · change simpBarycenter K'.n {v_u, vMap v, vMap y_R} i_v =
                cut2cFlagPt K'.n h' c₁ δ C'₂ {v_u, vMap v, vMap y_R} i_v
              rw [hBaryFlagEq {v_u, vMap v, vMap y_R} (by
                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl | rfl
                · exact hvu_C2
                · exact Finset.mem_image_of_mem vMap (Finset.mem_univ v)
                · exact Finset.mem_image_of_mem vMap (Finset.mem_univ y_R))]
            · rfl
          have hAct4 : ∀ j : Fin 4, 0 < b_w j →
              v_u ∈ S_vec j ∧ ∀ w ∈ S_vec j \ C'₂, 3 * δ ≤ |h' w - c₁| := by
            intro j _
            have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
            rcases hj with rfl | rfl | rfl | rfl
            · exact hbu_act
            · exact hbe_act
            · exact hbf_act
            · exact hlast_act
          have hTieS : ∀ j : Fin 4, 0 < b_w j → v' ∈ S_vec j := by
            refine hFlagTie4 b_w S_vec hb_nn hAct4 ?_
            unfold cut2cwTetAffEval at hAffTie
            simpa [b_w, hW_eq] using hAffTie
          have hb0_0 : b_w 0 = 0 := by
            rcases eq_or_lt_of_le hb0_nn with h0 | hpos
            · exact h0.symm
            · exfalso
              have hmem : v' ∈ ({v_u} : Finset (Fin K'.n)) := hTieS 0 hpos
              exact hv_ne (Finset.mem_singleton.mp hmem)
          have hx_base : x = b_w 1 • M₀ + b_w 2 • C₀ + b_w 3 • C₁ := by
            have hx' : x = b_w 0 • rec.1.1 + b_w 1 • rec.1.2.1 + b_w 2 • rec.1.2.2.1 + b_w 3 • rec.1.2.2.2 := hx_eq
            rw [hBase] at hx'
            dsimp only at hx'
            rw [hb0_0, zero_smul, zero_add] at hx'
            exact hx'
          by_cases huv' : u' = v
          · refine ⟨idx, huv'.symm, ?_⟩
            unfold cut2cDualWallSet
            left
            rw [if_pos hActR]
            left
            rw [hx_base]
            exact hConv3 M₀ C₀ C₁ (b_w 1) (b_w 2) (b_w 3) hb1_nn hb2_nn hb3_nn (by linarith)
          · have hv'_ne_v : v' ≠ vMap v := fun h => huv' (hInj_vMap h)
            have hb1_0 : b_w 1 = 0 := by
              rcases eq_or_lt_of_le hb1_nn with h0 | hpos
              · exact h0.symm
              · exfalso
                have hmem : v' ∈ ({v_u, vMap v} : Finset (Fin K'.n)) := hTieS 1 hpos
                simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
                rcases hmem with h1 | h2
                · exact hv_ne h1
                · exact hv'_ne_v h2
            have hb23_sum : b_w 2 + b_w 3 = 1 := by linarith
            have hu'_yR : u' = y_R := by
              by_cases hb2_pos : 0 < b_w 2
              · have hmem : v' ∈ ({v_u, vMap v, vMap y_R} : Finset (Fin K'.n)) := hTieS 2 hb2_pos
                simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
                rcases hmem with h1 | h2 | h3
                · exact absurd h1 hv_ne
                · exact absurd h2 hv'_ne_v
                · exact hInj_vMap h3
              · have hb3_pos : 0 < b_w 3 := by linarith
                have hmem : v' ∈ rim_R.getLastD {v_u, vMap v, vMap y_R} := hTieS 3 hb3_pos
                rw [hlastR_D] at hmem
                simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
                rcases hmem with h1 | h2 | h3 | h4
                · exact absurd h1 hv_ne
                · exact absurd h2 hv'_ne_v
                · exact hInj_vMap h3
                · exact absurd (h4 ▸ hv'_C2) hwend_not
            refine ⟨adj_R, hu'_yR.symm, ?_⟩
            unfold cut2cDualWallSet
            right
            rw [if_pos hadjR_actL]
            left
            let m0_adj := cut2cMkColPt 0 ((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • A_pt)
            have hx_adj : x = (0 : ℝ) • m0_adj + b_w 2 • C₀ + b_w 3 • C₁ := by
              rw [hx_base, hb1_0, zero_smul, zero_smul]
            rw [hx_adj]
            have hc_eq : (1 / 3 : ℝ) • p₀ +
                (1 / 3 : ℝ) • (Q_u[adj_R.val]'(Nat.lt_of_lt_of_eq adj_R.isLt hlen.symm)) +
                (1 / 3 : ℝ) • (Q_u[(adj_R.val + 1) % us.length]'
                  (Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt adj_R.isLt)) hlen.symm)) = c_R := by
              dsimp only [c_R, A_pt, B_pt, adj_R, k] at hprev_next ⊢
              have hQ_next : Q_u[(prev + 1) % us.length]'
                  (Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt hprev_lt)) hlen.symm) =
                  Q_u[idx.val]'(Nat.lt_of_lt_of_eq idx.isLt hlen.symm) := by
                simp only [hprev_next]
              rw [hQ_next]
            rw [hc_eq]
            exact hConv3 m0_adj C₀ C₁ 0 (b_w 2) (b_w 3) le_rfl hb2_nn hb3_nn (by linarith)
        · 
          rw [hB_get, hA_get] at hRim
          have hr_lt : r.val < S_R := r.isLt
          have hr0_lt : r.val < rim_R.length := by dsimp only [S_R] at hr_lt; omega
          have hr1_lt : r.val + 1 < rim_R.length := by dsimp only [S_R] at hr_lt; omega
          let S_vec : Fin 4 → Finset (Fin K'.n) :=
            ![{v_u}, {v_u, vMap v}, rim_R[r.val + 1]'hr1_lt, rim_R[r.val]'hr0_lt]
          have hW_eq : rec.2 = fun j => cut2cFlagPt K'.n h' c₁ δ C'₂ (S_vec j) := by
            rw [← hRim]
            ext j i_v
            have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
            rcases hj with rfl | rfl | rfl | rfl
            · change simpBarycenter K'.n {v_u} i_v = cut2cFlagPt K'.n h' c₁ δ C'₂ {v_u} i_v
              rw [hBaryFlagEq {v_u} (by intro z hz; rw [Finset.mem_singleton.mp hz]; exact hvu_C2)]
            · change simpBarycenter K'.n {v_u, vMap v} i_v = cut2cFlagPt K'.n h' c₁ δ C'₂ {v_u, vMap v} i_v
              rw [hBaryFlagEq {v_u, vMap v} (by
                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl
                · exact hvu_C2
                · exact Finset.mem_image_of_mem vMap (Finset.mem_univ v))]
            · rfl
            · rfl
          have hAct4 : ∀ j : Fin 4, 0 < b_w j →
              v_u ∈ S_vec j ∧ ∀ w ∈ S_vec j \ C'₂, 3 * δ ≤ |h' w - c₁| := by
            intro j _
            have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
            rcases hj with rfl | rfl | rfl | rfl
            · exact hbu_act
            · exact hbe_act
            · exact hrimR_act _ (List.getElem_mem _)
            · exact hrimR_act _ (List.getElem_mem _)
          have hTieS : ∀ j : Fin 4, 0 < b_w j → v' ∈ S_vec j := by
            refine hFlagTie4 b_w S_vec hb_nn hAct4 ?_
            unfold cut2cwTetAffEval at hAffTie
            simpa [b_w, hW_eq] using hAffTie
          have hb0_0 : b_w 0 = 0 := by
            rcases eq_or_lt_of_le hb0_nn with h0 | hpos
            · exact h0.symm
            · exfalso
              have hmem : v' ∈ ({v_u} : Finset (Fin K'.n)) := hTieS 0 hpos
              exact hv_ne (Finset.mem_singleton.mp hmem)
          let s₀ : ℝ := (r.val : ℝ) / (S_R : ℝ)
          let s₁ : ℝ := ((r.val + 1 : ℕ) : ℝ) / (S_R : ℝ)
          let Q₀ := cut2cMkColPt 1 ((1 - s₀) • m₁_2d + s₀ • c_R)
          let Q₁ := cut2cMkColPt 1 ((1 - s₁) • m₁_2d + s₁ • c_R)
          have hx_rim : x = b_w 1 • M₀ + b_w 2 • Q₁ + b_w 3 • Q₀ := by
            have hx' : x = b_w 0 • rec.1.1 + b_w 1 • rec.1.2.1 + b_w 2 • rec.1.2.2.1 + b_w 3 • rec.1.2.2.2 := hx_eq
            rw [← hRim] at hx'
            dsimp only at hx'
            rw [hb0_0, zero_smul, zero_add] at hx'
            exact hx'
          by_cases huv' : u' = v
          · refine ⟨idx, huv'.symm, ?_⟩
            unfold cut2cDualWallSet
            left
            rw [if_pos hActR]
            right
            let K_tri : Set R3 := convexHull ℝ ({M₀, C₁, M₁} : Set R3)
            have hM0_K : M₀ ∈ K_tri := subset_convexHull ℝ _ (by simp)
            have hC1_K : C₁ ∈ K_tri := subset_convexHull ℝ _ (by simp)
            have hM1_K : M₁ ∈ K_tri := subset_convexHull ℝ _ (by simp)
            have hSR_rpos : (0 : ℝ) < (S_R : ℝ) := Nat.cast_pos.mpr hSR_1
            have hs0_nn : 0 ≤ s₀ := div_nonneg (Nat.cast_nonneg _) (le_of_lt hSR_rpos)
            have hs0_le1 : s₀ ≤ 1 := (div_le_one hSR_rpos).mpr (Nat.cast_le.mpr (le_of_lt hr_lt))
            have hs1_nn : 0 ≤ s₁ := div_nonneg (Nat.cast_nonneg _) (le_of_lt hSR_rpos)
            have hs1_le1 : s₁ ≤ 1 := (div_le_one hSR_rpos).mpr (Nat.cast_le.mpr hr_lt)
            have hQ0_K : Q₀ ∈ K_tri := by
              dsimp only [Q₀]
              rw [hMk1Aff (1 - s₀) s₀ m₁_2d c_R (by ring), hM₁_eq]
              exact convex_convexHull ℝ _ hM1_K hC1_K (by linarith) hs0_nn (by ring)
            have hQ1_K : Q₁ ∈ K_tri := by
              dsimp only [Q₁]
              rw [hMk1Aff (1 - s₁) s₁ m₁_2d c_R (by ring), hM₁_eq]
              exact convex_convexHull ℝ _ hM1_K hC1_K (by linarith) hs1_nn (by ring)
            have hSubK : ({M₀, Q₁, Q₀} : Set R3) ⊆ K_tri := by
              intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
              rcases hz with rfl | rfl | rfl
              · exact hM0_K
              · exact hQ1_K
              · exact hQ0_K
            rw [hx_rim]
            exact convexHull_min hSubK (convex_convexHull ℝ _)
              (hConv3 M₀ Q₁ Q₀ (b_w 1) (b_w 2) (b_w 3) hb1_nn hb2_nn hb3_nn (by linarith))
          · 
            have hv'_ne_v : v' ≠ vMap v := fun h => huv' (hInj_vMap h)
            have hb1_0 : b_w 1 = 0 := by
              rcases eq_or_lt_of_le hb1_nn with h0 | hpos
              · exact h0.symm
              · exfalso
                have hmem : v' ∈ ({v_u, vMap v} : Finset (Fin K'.n)) := hTieS 1 hpos
                simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
                rcases hmem with h1 | h2
                · exact hv_ne h1
                · exact hv'_ne_v h2
            have hb3_0 : b_w 3 = 0 := by
              rcases eq_or_lt_of_le hb3_nn with h0 | hpos
              · exact h0.symm
              · exfalso
                have hmem : v' ∈ rim_R[r.val]'hr0_lt := hTieS 3 hpos
                rcases hrimR_pur r.val hr_lt hr0_lt v' hmem hv'_C2 with h1 | h2
                · exact hv_ne h1
                · exact hv'_ne_v h2
            have hb2_1 : b_w 2 = 1 := by linarith
            have hv'_in_r1 : v' ∈ rim_R[r.val + 1]'hr1_lt :=
              hTieS 2 (by linarith)
            have hr1_eq_SR : r.val + 1 = S_R := by
              by_contra hne_SR
              have hr1_lt_SR : r.val + 1 < S_R := by omega
              rcases hrimR_pur (r.val + 1) hr1_lt_SR hr1_lt v' hv'_in_r1 hv'_C2 with h1 | h2
              · exact hv_ne h1
              · exact hv'_ne_v h2
            have hrim_r1_eq : rim_R[r.val + 1]'hr1_lt = {v_u, vMap v, vMap y_R, w_end} := by
              have hS_lt : rim_R.length - 1 < rim_R.length := by omega
              have hidx : r.val + 1 = rim_R.length - 1 := hr1_eq_SR
              have hlast := hlastR_get hS_lt
              change rim_R[rim_R.length - 1]'hS_lt = _ at hlast
              simpa only [hidx] using hlast
            have hu'_yR : u' = y_R := by
              rw [hrim_r1_eq] at hv'_in_r1
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv'_in_r1
              rcases hv'_in_r1 with h1 | h2 | h3 | h4
              · exact absurd h1 hv_ne
              · exact absurd h2 hv'_ne_v
              · exact hInj_vMap h3
              · exact absurd (h4 ▸ hv'_C2) hwend_not
            have hs1_eq1 : s₁ = 1 := by
              dsimp only [s₁]
              rw [hr1_eq_SR, div_self (Nat.cast_ne_zero.mpr (by omega))]
            have hQ1_eq_C1 : Q₁ = C₁ := by
              dsimp only [Q₁, C₁]
              rw [hs1_eq1, sub_self, zero_smul, one_smul, zero_add]
            have hx_eq_C1 : x = C₁ := by
              rw [hx_rim, hb1_0, hb2_1, hb3_0, hQ1_eq_C1]
              simp
            refine ⟨adj_R, hu'_yR.symm, ?_⟩
            unfold cut2cDualWallSet
            right
            rw [if_pos hadjR_actL]
            left
            have hc_eq : (1 / 3 : ℝ) • p₀ +
                (1 / 3 : ℝ) • (Q_u[adj_R.val]'(Nat.lt_of_lt_of_eq adj_R.isLt hlen.symm)) +
                (1 / 3 : ℝ) • (Q_u[(adj_R.val + 1) % us.length]'
                  (Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt adj_R.isLt)) hlen.symm)) = c_R := by
              dsimp only [c_R, A_pt, B_pt, adj_R, k] at hprev_next ⊢
              have hQ_next : Q_u[(prev + 1) % us.length]'
                  (Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt hprev_lt)) hlen.symm) =
                  Q_u[idx.val]'(Nat.lt_of_lt_of_eq idx.isLt hlen.symm) := by
                simp only [hprev_next]
              rw [hQ_next]
            rw [hc_eq, hx_eq_C1]
            exact subset_convexHull ℝ _ (by simp [C₁])
      · rw [if_neg hActR] at hrec_R
        simp at hrec_R
    · 
      by_cases hActL : isInt = true ∨ idx.val + 1 < k
      · rw [if_pos hActL] at hrec_L
        obtain ⟨hrimL_2, hrimL_act, ⟨w_end, hwend_not, hlastL_D, hlastL_get⟩, hrimL_pur⟩ :=
          (hRimHalf idx).2 hActL
        let y_L := us[next]'hnext_lt
        let C_pt := Q_u[next]'(Nat.lt_of_lt_of_eq hnext_lt hlen.symm)
        have hC_get : Q_u.getD next p₀ = C_pt := hGetDQ next hnext_lt
        let c_L := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B_pt + (1 / 3 : ℝ) • C_pt
        let C₀ := cut2cMkColPt 0 c_L
        let C₁ := cut2cMkColPt 1 c_L
        let rim_L :=
          if isInt = false ∧ idx.val = 0 then
            cut2cBdryEdgeRimSimps v_u (vMap v) (tChainBdry u v b) (wChainBdry u v b)
          else
            (cut2cIntEdgeRimSimps v_u (vMap v) (tChainInt u v b) (wChainInt u v b)).drop
              (wChainInt u v b).length
        have hrimL_2' : 2 ≤ rim_L.length := hrimL_2
        let S_L := rim_L.length - 1
        have hSL_1 : 1 ≤ S_L := by dsimp only [S_L]; omega
        
        let adj_L : Fin us.length := ⟨next, hnext_lt⟩
        have hnext_prev : (next + k - 1) % k = idx.val := by
          by_cases hlt : idx.val + 1 < k
          · have hn_eq : next = idx.val + 1 := Nat.mod_eq_of_lt hlt
            have heq1 : next + k - 1 = k + idx.val := by omega
            rw [heq1, Nat.add_mod_left, Nat.mod_eq_of_lt idx.isLt]
          · have hidxL : idx.val = k - 1 := by have := idx.isLt; omega
            have hn_eq : next = 0 := by
              dsimp only [next]; rw [hidxL, Nat.sub_add_cancel (by omega), Nat.mod_self]
            rw [hn_eq, Nat.zero_add, Nat.mod_eq_of_lt (by omega), hidxL]
        have hadjL_actR : isInt = true ∨ 0 < adj_L.val := by
          rcases hActL with hInt | hLt
          · exact Or.inl hInt
          · right
            have hn_eq : next = idx.val + 1 := Nat.mod_eq_of_lt hLt
            change 0 < next; omega
        simp only [List.mem_cons, List.mem_map] at hrec_L
        rcases hrec_L with hBase | ⟨r, _, hRim⟩
        · 
          rw [hB_get, hC_get] at hBase
          let S_vec : Fin 4 → Finset (Fin K'.n) :=
            ![{v_u}, {v_u, vMap v}, rim_L.getLastD {v_u, vMap v, vMap y_L}, {v_u, vMap v, vMap y_L}]
          have hbf_act : v_u ∈ ({v_u, vMap v, vMap y_L} : Finset (Fin K'.n)) ∧
              ∀ w ∈ ({v_u, vMap v, vMap y_L} : Finset (Fin K'.n)) \ C'₂, 3 * δ ≤ |h' w - c₁| := by
            refine ⟨by simp, fun w hw => ?_⟩
            obtain ⟨hw_in, hw_not⟩ := Finset.mem_sdiff.mp hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
            rcases hw_in with rfl | rfl | rfl
            · exact absurd hvu_C2 hw_not
            · exact absurd (Finset.mem_image_of_mem vMap (Finset.mem_univ v)) hw_not
            · exact absurd (Finset.mem_image_of_mem vMap (Finset.mem_univ y_L)) hw_not
          have hlast_act : v_u ∈ rim_L.getLastD {v_u, vMap v, vMap y_L} ∧
              ∀ w ∈ (rim_L.getLastD {v_u, vMap v, vMap y_L}) \ C'₂, 3 * δ ≤ |h' w - c₁| := by
            have hS_lt : rim_L.length - 1 < rim_L.length := by omega
            have heq_last : rim_L.getLastD {v_u, vMap v, vMap y_L} = rim_L[rim_L.length - 1]'hS_lt := by
              rw [hlastL_D, hlastL_get hS_lt]
            rw [heq_last]
            exact hrimL_act _ (List.getElem_mem _)
          have hW_eq : rec.2 = fun j => cut2cFlagPt K'.n h' c₁ δ C'₂ (S_vec j) := by
            rw [hBase]
            ext j i_v
            have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
            rcases hj with rfl | rfl | rfl | rfl
            · change simpBarycenter K'.n {v_u} i_v = cut2cFlagPt K'.n h' c₁ δ C'₂ {v_u} i_v
              rw [hBaryFlagEq {v_u} (by intro z hz; rw [Finset.mem_singleton.mp hz]; exact hvu_C2)]
            · change simpBarycenter K'.n {v_u, vMap v} i_v = cut2cFlagPt K'.n h' c₁ δ C'₂ {v_u, vMap v} i_v
              rw [hBaryFlagEq {v_u, vMap v} (by
                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl
                · exact hvu_C2
                · exact Finset.mem_image_of_mem vMap (Finset.mem_univ v))]
            · rfl
            · change simpBarycenter K'.n {v_u, vMap v, vMap y_L} i_v =
                cut2cFlagPt K'.n h' c₁ δ C'₂ {v_u, vMap v, vMap y_L} i_v
              rw [hBaryFlagEq {v_u, vMap v, vMap y_L} (by
                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl | rfl
                · exact hvu_C2
                · exact Finset.mem_image_of_mem vMap (Finset.mem_univ v)
                · exact Finset.mem_image_of_mem vMap (Finset.mem_univ y_L))]
          have hAct4 : ∀ j : Fin 4, 0 < b_w j →
              v_u ∈ S_vec j ∧ ∀ w ∈ S_vec j \ C'₂, 3 * δ ≤ |h' w - c₁| := by
            intro j _
            have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
            rcases hj with rfl | rfl | rfl | rfl
            · exact hbu_act
            · exact hbe_act
            · exact hlast_act
            · exact hbf_act
          have hTieS : ∀ j : Fin 4, 0 < b_w j → v' ∈ S_vec j := by
            refine hFlagTie4 b_w S_vec hb_nn hAct4 ?_
            unfold cut2cwTetAffEval at hAffTie
            simpa [b_w, hW_eq] using hAffTie
          have hb0_0 : b_w 0 = 0 := by
            rcases eq_or_lt_of_le hb0_nn with h0 | hpos
            · exact h0.symm
            · exfalso
              have hmem : v' ∈ ({v_u} : Finset (Fin K'.n)) := hTieS 0 hpos
              exact hv_ne (Finset.mem_singleton.mp hmem)
          have hx_base : x = b_w 1 • M₀ + b_w 3 • C₀ + b_w 2 • C₁ := by
            have hx' : x = b_w 0 • rec.1.1 + b_w 1 • rec.1.2.1 + b_w 2 • rec.1.2.2.1 + b_w 3 • rec.1.2.2.2 := hx_eq
            rw [hBase] at hx'
            change x = b_w 0 • cut2cMkColPt 0 p₀ + b_w 1 • M₀ + b_w 2 • C₁ + b_w 3 • C₀ at hx'
            rw [hb0_0, zero_smul, zero_add, add_assoc, add_comm (b_w 2 • C₁), ← add_assoc] at hx'
            exact hx'
          by_cases huv' : u' = v
          · refine ⟨idx, huv'.symm, ?_⟩
            unfold cut2cDualWallSet
            right
            rw [if_pos hActL]
            left
            rw [hx_base]
            exact hConv3 M₀ C₀ C₁ (b_w 1) (b_w 3) (b_w 2) hb1_nn hb3_nn hb2_nn (by linarith)
          · have hv'_ne_v : v' ≠ vMap v := fun h => huv' (hInj_vMap h)
            have hb1_0 : b_w 1 = 0 := by
              rcases eq_or_lt_of_le hb1_nn with h0 | hpos
              · exact h0.symm
              · exfalso
                have hmem : v' ∈ ({v_u, vMap v} : Finset (Fin K'.n)) := hTieS 1 hpos
                simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
                rcases hmem with h1 | h2
                · exact hv_ne h1
                · exact hv'_ne_v h2
            have hu'_yL : u' = y_L := by
              by_cases hb3_pos : 0 < b_w 3
              · have hmem : v' ∈ ({v_u, vMap v, vMap y_L} : Finset (Fin K'.n)) := hTieS 3 hb3_pos
                simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
                rcases hmem with h1 | h2 | h3
                · exact absurd h1 hv_ne
                · exact absurd h2 hv'_ne_v
                · exact hInj_vMap h3
              · have hb2_pos : 0 < b_w 2 := by linarith
                have hmem : v' ∈ rim_L.getLastD {v_u, vMap v, vMap y_L} := hTieS 2 hb2_pos
                rw [hlastL_D] at hmem
                simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
                rcases hmem with h1 | h2 | h3 | h4
                · exact absurd h1 hv_ne
                · exact absurd h2 hv'_ne_v
                · exact hInj_vMap h3
                · exact absurd (h4 ▸ hv'_C2) hwend_not
            refine ⟨adj_L, hu'_yL.symm, ?_⟩
            unfold cut2cDualWallSet
            left
            rw [if_pos hadjL_actR]
            left
            let m0_adj := cut2cMkColPt 0 ((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • C_pt)
            have hx_adj : x = (0 : ℝ) • m0_adj + b_w 3 • C₀ + b_w 2 • C₁ := by
              rw [hx_base, hb1_0, zero_smul, zero_smul]
            rw [hx_adj]
            have hc_eq : (1 / 3 : ℝ) • p₀ +
                (1 / 3 : ℝ) • (Q_u[(adj_L.val + us.length - 1) % us.length]'
                  (Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt adj_L.isLt)) hlen.symm)) +
                (1 / 3 : ℝ) • (Q_u[adj_L.val]'(Nat.lt_of_lt_of_eq adj_L.isLt hlen.symm)) = c_L := by
              dsimp only [c_L, B_pt, C_pt, adj_L, k] at hnext_prev ⊢
              have hQ_prev : Q_u[(next + us.length - 1) % us.length]'
                  (Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt hnext_lt)) hlen.symm) =
                  Q_u[idx.val]'(Nat.lt_of_lt_of_eq idx.isLt hlen.symm) := by
                simp only [hnext_prev]
              rw [hQ_prev]
            rw [hc_eq]
            exact hConv3 m0_adj C₀ C₁ 0 (b_w 3) (b_w 2) le_rfl hb3_nn hb2_nn (by linarith)
        · 
          rw [hB_get, hC_get] at hRim
          have hr_lt : r.val < S_L := r.isLt
          have hr0_lt : r.val < rim_L.length := by dsimp only [S_L] at hr_lt; omega
          have hr1_lt : r.val + 1 < rim_L.length := by dsimp only [S_L] at hr_lt; omega
          let S_vec : Fin 4 → Finset (Fin K'.n) :=
            ![{v_u}, {v_u, vMap v}, rim_L[r.val]'hr0_lt, rim_L[r.val + 1]'hr1_lt]
          have hW_eq : rec.2 = fun j => cut2cFlagPt K'.n h' c₁ δ C'₂ (S_vec j) := by
            rw [← hRim]
            ext j i_v
            have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
            rcases hj with rfl | rfl | rfl | rfl
            · change simpBarycenter K'.n {v_u} i_v = cut2cFlagPt K'.n h' c₁ δ C'₂ {v_u} i_v
              rw [hBaryFlagEq {v_u} (by intro z hz; rw [Finset.mem_singleton.mp hz]; exact hvu_C2)]
            · change simpBarycenter K'.n {v_u, vMap v} i_v = cut2cFlagPt K'.n h' c₁ δ C'₂ {v_u, vMap v} i_v
              rw [hBaryFlagEq {v_u, vMap v} (by
                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl
                · exact hvu_C2
                · exact Finset.mem_image_of_mem vMap (Finset.mem_univ v))]
            · rfl
            · rfl
          have hAct4 : ∀ j : Fin 4, 0 < b_w j →
              v_u ∈ S_vec j ∧ ∀ w ∈ S_vec j \ C'₂, 3 * δ ≤ |h' w - c₁| := by
            intro j _
            have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
            rcases hj with rfl | rfl | rfl | rfl
            · exact hbu_act
            · exact hbe_act
            · exact hrimL_act _ (List.getElem_mem _)
            · exact hrimL_act _ (List.getElem_mem _)
          have hTieS : ∀ j : Fin 4, 0 < b_w j → v' ∈ S_vec j := by
            refine hFlagTie4 b_w S_vec hb_nn hAct4 ?_
            unfold cut2cwTetAffEval at hAffTie
            simpa [b_w, hW_eq] using hAffTie
          have hb0_0 : b_w 0 = 0 := by
            rcases eq_or_lt_of_le hb0_nn with h0 | hpos
            · exact h0.symm
            · exfalso
              have hmem : v' ∈ ({v_u} : Finset (Fin K'.n)) := hTieS 0 hpos
              exact hv_ne (Finset.mem_singleton.mp hmem)
          let s₀ : ℝ := (r.val : ℝ) / (S_L : ℝ)
          let s₁ : ℝ := ((r.val + 1 : ℕ) : ℝ) / (S_L : ℝ)
          let Q₀ := cut2cMkColPt 1 ((1 - s₀) • m₁_2d + s₀ • c_L)
          let Q₁ := cut2cMkColPt 1 ((1 - s₁) • m₁_2d + s₁ • c_L)
          have hx_rim : x = b_w 1 • M₀ + b_w 2 • Q₀ + b_w 3 • Q₁ := by
            have hx' : x = b_w 0 • rec.1.1 + b_w 1 • rec.1.2.1 + b_w 2 • rec.1.2.2.1 + b_w 3 • rec.1.2.2.2 := hx_eq
            rw [← hRim] at hx'
            dsimp only at hx'
            rw [hb0_0, zero_smul, zero_add] at hx'
            exact hx'
          by_cases huv' : u' = v
          · refine ⟨idx, huv'.symm, ?_⟩
            unfold cut2cDualWallSet
            right
            rw [if_pos hActL]
            right
            let K_tri : Set R3 := convexHull ℝ ({M₀, C₁, M₁} : Set R3)
            have hM0_K : M₀ ∈ K_tri := subset_convexHull ℝ _ (by simp)
            have hC1_K : C₁ ∈ K_tri := subset_convexHull ℝ _ (by simp)
            have hM1_K : M₁ ∈ K_tri := subset_convexHull ℝ _ (by simp)
            have hSL_rpos : (0 : ℝ) < (S_L : ℝ) := Nat.cast_pos.mpr hSL_1
            have hs0_nn : 0 ≤ s₀ := div_nonneg (Nat.cast_nonneg _) (le_of_lt hSL_rpos)
            have hs0_le1 : s₀ ≤ 1 := (div_le_one hSL_rpos).mpr (Nat.cast_le.mpr (le_of_lt hr_lt))
            have hs1_nn : 0 ≤ s₁ := div_nonneg (Nat.cast_nonneg _) (le_of_lt hSL_rpos)
            have hs1_le1 : s₁ ≤ 1 := (div_le_one hSL_rpos).mpr (Nat.cast_le.mpr hr_lt)
            have hQ0_K : Q₀ ∈ K_tri := by
              dsimp only [Q₀]
              rw [hMk1Aff (1 - s₀) s₀ m₁_2d c_L (by ring), hM₁_eq]
              exact convex_convexHull ℝ _ hM1_K hC1_K (by linarith) hs0_nn (by ring)
            have hQ1_K : Q₁ ∈ K_tri := by
              dsimp only [Q₁]
              rw [hMk1Aff (1 - s₁) s₁ m₁_2d c_L (by ring), hM₁_eq]
              exact convex_convexHull ℝ _ hM1_K hC1_K (by linarith) hs1_nn (by ring)
            have hSubK : ({M₀, Q₀, Q₁} : Set R3) ⊆ K_tri := by
              intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
              rcases hz with rfl | rfl | rfl
              · exact hM0_K
              · exact hQ0_K
              · exact hQ1_K
            rw [hx_rim]
            exact convexHull_min hSubK (convex_convexHull ℝ _)
              (hConv3 M₀ Q₀ Q₁ (b_w 1) (b_w 2) (b_w 3) hb1_nn hb2_nn hb3_nn (by linarith))
          · 
            have hv'_ne_v : v' ≠ vMap v := fun h => huv' (hInj_vMap h)
            have hb1_0 : b_w 1 = 0 := by
              rcases eq_or_lt_of_le hb1_nn with h0 | hpos
              · exact h0.symm
              · exfalso
                have hmem : v' ∈ ({v_u, vMap v} : Finset (Fin K'.n)) := hTieS 1 hpos
                simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
                rcases hmem with h1 | h2
                · exact hv_ne h1
                · exact hv'_ne_v h2
            have hb2_0 : b_w 2 = 0 := by
              rcases eq_or_lt_of_le hb2_nn with h0 | hpos
              · exact h0.symm
              · exfalso
                have hmem : v' ∈ rim_L[r.val]'hr0_lt := hTieS 2 hpos
                rcases hrimL_pur r.val hr_lt hr0_lt v' hmem hv'_C2 with h1 | h2
                · exact hv_ne h1
                · exact hv'_ne_v h2
            have hb3_1 : b_w 3 = 1 := by linarith
            have hv'_in_r1 : v' ∈ rim_L[r.val + 1]'hr1_lt :=
              hTieS 3 (by linarith)
            have hr1_eq_SL : r.val + 1 = S_L := by
              by_contra hne_SL
              have hr1_lt_SL : r.val + 1 < S_L := by omega
              rcases hrimL_pur (r.val + 1) hr1_lt_SL hr1_lt v' hv'_in_r1 hv'_C2 with h1 | h2
              · exact hv_ne h1
              · exact hv'_ne_v h2
            have hrim_r1_eq : rim_L[r.val + 1]'hr1_lt = {v_u, vMap v, vMap y_L, w_end} := by
              have hS_lt : rim_L.length - 1 < rim_L.length := by omega
              have hidx : r.val + 1 = rim_L.length - 1 := hr1_eq_SL
              have hlast := hlastL_get hS_lt
              change rim_L[rim_L.length - 1]'hS_lt = _ at hlast
              simpa only [hidx] using hlast
            have hu'_yL : u' = y_L := by
              rw [hrim_r1_eq] at hv'_in_r1
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv'_in_r1
              rcases hv'_in_r1 with h1 | h2 | h3 | h4
              · exact absurd h1 hv_ne
              · exact absurd h2 hv'_ne_v
              · exact hInj_vMap h3
              · exact absurd (h4 ▸ hv'_C2) hwend_not
            have hs1_eq1 : s₁ = 1 := by
              dsimp only [s₁]
              rw [hr1_eq_SL, div_self (Nat.cast_ne_zero.mpr (by omega))]
            have hQ1_eq_C1 : Q₁ = C₁ := by
              dsimp only [Q₁, C₁]
              rw [hs1_eq1, sub_self, zero_smul, one_smul, zero_add]
            have hx_eq_C1 : x = C₁ := by
              rw [hx_rim, hb1_0, hb2_0, hb3_1, hQ1_eq_C1]
              simp
            refine ⟨adj_L, hu'_yL.symm, ?_⟩
            unfold cut2cDualWallSet
            left
            rw [if_pos hadjL_actR]
            left
            have hc_eq : (1 / 3 : ℝ) • p₀ +
                (1 / 3 : ℝ) • (Q_u[(adj_L.val + us.length - 1) % us.length]'
                  (Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt adj_L.isLt)) hlen.symm)) +
                (1 / 3 : ℝ) • (Q_u[adj_L.val]'(Nat.lt_of_lt_of_eq adj_L.isLt hlen.symm)) = c_L := by
              dsimp only [c_L, B_pt, C_pt, adj_L, k] at hnext_prev ⊢
              have hQ_prev : Q_u[(next + us.length - 1) % us.length]'
                  (Nat.lt_of_lt_of_eq (Nat.mod_lt _ (Nat.zero_lt_of_lt hnext_lt)) hlen.symm) =
                  Q_u[idx.val]'(Nat.lt_of_lt_of_eq idx.isLt hlen.symm) := by
                simp only [hnext_prev]
              rw [hQ_prev]
            rw [hc_eq, hx_eq_C1]
            exact subset_convexHull ℝ _ (by simp [C₁])
      · rw [if_neg hActL] at hrec_L
        simp at hrec_L

