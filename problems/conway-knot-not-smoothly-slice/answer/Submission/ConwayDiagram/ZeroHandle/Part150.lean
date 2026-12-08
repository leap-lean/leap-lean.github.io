import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part07

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem cut2cw_half_cup_image_and_preimage (W₁₁ M₁_ext K' M₂_ext : ZHCombMan3)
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
    Cyl_u = cut2cSlantedCupModelSet (pFund u) us Q_u (fun v => mBotZ u v b) isInt →
    (∀ T ∈ cupTets, 0 < tetDet T) →
    (∀ rec ∈ wallRecs, Set.EqOn Ψ_cup (cut2cwTetAffEval rec.1 rec.2) (polyCellSet (tetCell rec.1))) →
    (∀ i : Fin us.length, (isInt = true ∨ i.val + 1 < us.length) →
      ∀ hiQ : i.val < Q_u.length, ∀ hjQ : (i.val + 1) % us.length < Q_u.length,
      ∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
        let q := α₀ • pFund u + α₁ • (Q_u[i.val]'hiQ) + α₂ • (Q_u[(i.val + 1) % us.length]'hjQ)
        cut2cMkColPt 0 q ∈ Cyl_u →
        Ψ_cup (cut2cMkColPt 0 q) =
          α₀ • simpBarycenter K'.n {vMap u} +
          α₁ • simpBarycenter K'.n {vMap (us[i.val]'i.isLt)} +
          α₂ • simpBarycenter K'.n
            {vMap (us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))}) →
    Ψ_cup '' Cyl_u = cut2cLocalHalfCupSet K' h' c₁ δ vMap u b :=
by
  suffices pillar4_glue : ∀
      (K' : ZHCombMan3) (h' : Fin K'.n → ℝ) (c₁ δ : ℝ)
      (N₂ : ℕ) (tris₂ : List (CombTri N₂)) (cyc₂_m cyc₂_p : List (Fin N₂))
      (p₀ : ℝ × ℝ) (vMap : Fin N₂ → Fin K'.n) (u : Fin N₂)
      (us : List (Fin N₂)) (Q : List (ℝ × ℝ)) (mBotZOf : Fin N₂ → ℝ)
      (tChainInt : Fin N₂ → List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n))
      (wChainInt : Fin N₂ → List (Fin K'.n))
      (tChainBdry : Fin N₂ → List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n))
      (wChainBdry : Fin N₂ → List (Fin K'.n))
      (b : Bool)
      (lidTris2D : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
      (Ψ_lid : ℝ × ℝ → (Fin K'.n → ℝ)),
      0 < δ →
      (∀ τ ∈ tris₂, τ.1 ≠ τ.2.1 ∧ τ.2.1 ≠ τ.2.2 ∧ τ.2.2 ≠ τ.1) →
      (K'.tets.map zhTetFinset).Nodup →
      (∀ t ∈ K'.tets, (zhTetFinset t).card = 4) →
      (∀ f : Finset (Fin K'.n), f.card = 3 → (∃ t ∈ K'.tets, f ⊆ zhTetFinset t) →
        (K'.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 1 ∨
        (K'.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 2) →
      Function.Injective vMap →
      (∀ t ∈ K'.tets, ¬ (zhTetFinset t ⊆ Finset.univ.image vMap)) →
      (∀ e : Finset (Fin K'.n), e.card = 2 → e ⊆ Finset.univ.image vMap →
        (∃ t ∈ K'.tets, e ⊆ zhTetFinset t) →
        ∃ τ ∈ tris₂, e ⊆ {vMap τ.1, vMap τ.2.1, vMap τ.2.2}) →
      (∀ f : Finset (Fin K'.n), f.card = 3 → f ⊆ Finset.univ.image vMap →
        (∃ t ∈ K'.tets, f ⊆ zhTetFinset t) →
        ∃ τ ∈ tris₂, f = {vMap τ.1, vMap τ.2.1, vMap τ.2.2}) →
      (∀ τ ∈ tris₂,
        let f := ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n))
        (∃ t_neg ∈ K'.tets, f ⊆ zhTetFinset t_neg ∧ ∀ w ∈ zhTetFinset t_neg \ f, h' w < c₁) ∧
        (∃ t_pos ∈ K'.tets, f ⊆ zhTetFinset t_pos ∧ ∀ w ∈ zhTetFinset t_pos \ f, c₁ < h' w)) →
      (∀ y ∈ Finset.univ.image vMap, h' y = c₁) →
      (∀ t ∈ K'.tets, (zhTetFinset t ∩ Finset.univ.image vMap).Nonempty →
        (∀ w ∈ zhTetFinset t \ Finset.univ.image vMap, 3 * δ ≤ |h' w - c₁|) ∧
        ((∀ w ∈ zhTetFinset t \ Finset.univ.image vMap, h' w < c₁) ∨
         (∀ w ∈ zhTetFinset t \ Finset.univ.image vMap, c₁ < h' w))) →
      3 ≤ us.length →
      u ∉ us →
      Q.length = us.length →
      ((u ∉ cyc₂_m ∧ u ∉ cyc₂_p ∧
          (combLinkArrows tris₂ u).Perm ((List.finRange us.length).map fun i =>
            (us[i.val]'i.isLt,
             us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))) ∨
        ((u ∈ cyc₂_m ∨ u ∈ cyc₂_p) ∧
          (combLinkArrows tris₂ u).Perm ((List.finRange (us.length - 1)).map fun i =>
            (us[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)),
             us[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt))))) →
      (∀ idx : Fin us.length,
        (decide (u ∉ cyc₂_m ∧ u ∉ cyc₂_p) = true ∨ idx.val + 1 < us.length) →
        ∃ τ ∈ tris₂,
          (u, us[idx.val]'idx.isLt,
            us[(idx.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt))) ∈
            [(τ.1, τ.2.1, τ.2.2), (τ.2.1, τ.2.2, τ.1), (τ.2.2, τ.1, τ.2.1)]) →
      ((u ∉ cyc₂_m ∧ u ∉ cyc₂_p →
          ∀ v ∈ us, IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u v b
            (tChainInt v) (wChainInt v)) ∧
        ((u ∈ cyc₂_m ∨ u ∈ cyc₂_p) →
          (∀ i : Fin us.length, i.val ≠ 0 → i.val ≠ us.length - 1 →
            IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u (us[i.val]'i.isLt) b
              (tChainInt (us[i.val]'i.isLt)) (wChainInt (us[i.val]'i.isLt))) ∧
          (∀ h0 : 0 < us.length,
            IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u (us[0]'h0) b
              (tChainBdry (us[0]'h0)) (wChainBdry (us[0]'h0))) ∧
          (∀ hL : us.length - 1 < us.length,
            IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u (us[us.length - 1]'hL) b
              (tChainBdry (us[us.length - 1]'hL)) (wChainBdry (us[us.length - 1]'hL))))) →
      cut2cwLidSetP0 p₀ us Q mBotZOf (decide (u ∉ cyc₂_m ∧ u ∉ cyc₂_p)) =
        {q : ℝ × ℝ | ∃ d ∈ lidTris2D, q ∈ triHull2D d} →
      Ψ_lid '' cut2cwLidSetP0 p₀ us Q mBotZOf (decide (u ∉ cyc₂_m ∧ u ∉ cyc₂_p)) =
        cut2cLocalLidSet K' h' c₁ δ vMap u b →
      {x : R3 | ∃ T ∈ cut2cwCupTets p₀ lidTris2D
          (cut2cwWallRecords h' c₁ δ (Finset.univ.image vMap) (vMap u) p₀ vMap us Q
            mBotZOf tChainInt wChainInt tChainBdry wChainBdry (decide (u ∉ cyc₂_m ∧ u ∉ cyc₂_p))),
          x ∈ polyCellSet (tetCell T)} =
        cut2cSlantedCupModelSet p₀ us Q mBotZOf (decide (u ∉ cyc₂_m ∧ u ∉ cyc₂_p)) →
      (∀ T ∈ cut2cwCupTets p₀ lidTris2D
          (cut2cwWallRecords h' c₁ δ (Finset.univ.image vMap) (vMap u) p₀ vMap us Q
            mBotZOf tChainInt wChainInt tChainBdry wChainBdry (decide (u ∉ cyc₂_m ∧ u ∉ cyc₂_p))),
        0 < tetDet T) →
      (∀ rec ∈ cut2cwWallRecords h' c₁ δ (Finset.univ.image vMap) (vMap u) p₀ vMap us Q
          mBotZOf tChainInt wChainInt tChainBdry wChainBdry (decide (u ∉ cyc₂_m ∧ u ∉ cyc₂_p)),
        Set.EqOn
          (cut2cwCupMap (vMap u) p₀
            (cut2cwLidSetP0 p₀ us Q mBotZOf (decide (u ∉ cyc₂_m ∧ u ∉ cyc₂_p))) Ψ_lid
            (cut2cwWallRecords h' c₁ δ (Finset.univ.image vMap) (vMap u) p₀ vMap us Q
              mBotZOf tChainInt wChainInt tChainBdry wChainBdry (decide (u ∉ cyc₂_m ∧ u ∉ cyc₂_p))))
          (cut2cwTetAffEval rec.1 rec.2) (polyCellSet (tetCell rec.1))) →
      (∀ i : Fin us.length,
        (decide (u ∉ cyc₂_m ∧ u ∉ cyc₂_p) = true ∨ i.val + 1 < us.length) →
        ∀ hiQ : i.val < Q.length, ∀ hjQ : (i.val + 1) % us.length < Q.length,
        ∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
          let q := α₀ • p₀ + α₁ • (Q[i.val]'hiQ) + α₂ • (Q[(i.val + 1) % us.length]'hjQ)
          cut2cMkColPt 0 q ∈ {x : R3 | ∃ T ∈ cut2cwCupTets p₀ lidTris2D
              (cut2cwWallRecords h' c₁ δ (Finset.univ.image vMap) (vMap u) p₀ vMap us Q
                mBotZOf tChainInt wChainInt tChainBdry wChainBdry (decide (u ∉ cyc₂_m ∧ u ∉ cyc₂_p))),
              x ∈ polyCellSet (tetCell T)} →
          cut2cwCupMap (vMap u) p₀
              (cut2cwLidSetP0 p₀ us Q mBotZOf (decide (u ∉ cyc₂_m ∧ u ∉ cyc₂_p))) Ψ_lid
              (cut2cwWallRecords h' c₁ δ (Finset.univ.image vMap) (vMap u) p₀ vMap us Q
                mBotZOf tChainInt wChainInt tChainBdry wChainBdry (decide (u ∉ cyc₂_m ∧ u ∉ cyc₂_p)))
              (cut2cMkColPt 0 q) =
            α₀ • simpBarycenter K'.n {vMap u} +
            α₁ • simpBarycenter K'.n {vMap (us[i.val]'i.isLt)} +
            α₂ • simpBarycenter K'.n
              {vMap (us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))}) →
      let C'₂ : Finset (Fin K'.n) := Finset.univ.image vMap
      let isInt := decide (u ∉ cyc₂_m ∧ u ∉ cyc₂_p)
      let D_lid := cut2cwLidSetP0 p₀ us Q mBotZOf isInt
      let wallRecs := cut2cwWallRecords h' c₁ δ C'₂ (vMap u) p₀ vMap us Q
        mBotZOf tChainInt wChainInt tChainBdry wChainBdry isInt
      let Ψ_cup := cut2cwCupMap (vMap u) p₀ D_lid Ψ_lid wallRecs
      let cupTets := cut2cwCupTets p₀ lidTris2D wallRecs
      let Cyl_u : Set R3 := {x : R3 | ∃ T ∈ cupTets, x ∈ polyCellSet (tetCell T)}
      Ψ_cup '' Cyl_u = cut2cLocalHalfCupSet K' h' c₁ δ vMap u b by
    intro C'₂ us Q_u isInt D_lid wallRecs Ψ_cup cupTets Cyl_u
      hExc hStarSys hChains hLidCover hPsiLidImg hModelEq hPosDet hWallEq hCoreEval
    rcases hExc with ⟨_, _, _, _, _, hδ_pos, _, _, hStripGeom, hFC1,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hvMapInj, _, hNotSubC2, hEdgeC, hTriC, hTwoSidedTri, hAnnConst, hActiveRaw, _⟩
    have hTriDist : ∀ τ ∈ tris₂, τ.1 ≠ τ.2.1 ∧ τ.2.1 ≠ τ.2.2 ∧ τ.2.2 ≠ τ.1 :=
      hStripGeom.1.2.2.2.1
    have hTetsNodup : (K'.tets.map zhTetFinset).Nodup := hFC1.2.1
    have hTetCard4 : ∀ t ∈ K'.tets, (zhTetFinset t).card = 4 := hFC1.2.2.1
    have hFaceDeg : ∀ f : Finset (Fin K'.n), f.card = 3 → (∃ t ∈ K'.tets, f ⊆ zhTetFinset t) →
        (K'.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 1 ∨
        (K'.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 2 :=
      hFC1.2.2.2.2.1
    have hActive : ∀ t ∈ K'.tets, (zhTetFinset t ∩ Finset.univ.image vMap).Nonempty →
        (∀ w ∈ zhTetFinset t \ Finset.univ.image vMap, 3 * δ ≤ |h' w - c₁|) ∧
        ((∀ w ∈ zhTetFinset t \ Finset.univ.image vMap, h' w < c₁) ∨
         (∀ w ∈ zhTetFinset t \ Finset.univ.image vMap, c₁ < h' w)) :=
      fun t ht hne => ⟨(hActiveRaw t ht hne).2.2.1, (hActiveRaw t ht hne).2.2.2.2.1⟩
    obtain ⟨hus3, _, hu_not, hFanRaw⟩ := hStarSys.2.1 u
    have hFanPerm :
        (u ∉ cyc₂_m ∧ u ∉ cyc₂_p ∧
          (combLinkArrows tris₂ u).Perm ((List.finRange us.length).map fun i =>
            (us[i.val]'i.isLt,
             us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))) ∨
        ((u ∈ cyc₂_m ∨ u ∈ cyc₂_p) ∧
          (combLinkArrows tris₂ u).Perm ((List.finRange (us.length - 1)).map fun i =>
            (us[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)),
             us[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt)))) := by
      rcases hFanRaw with hInt | ⟨hBd, _, _, _, hP⟩
      · exact Or.inl hInt
      · exact Or.inr ⟨hBd, hP⟩
    have hFanTri : ∀ idx : Fin us.length,
        (decide (u ∉ cyc₂_m ∧ u ∉ cyc₂_p) = true ∨ idx.val + 1 < us.length) →
        ∃ τ ∈ tris₂,
          (u, us[idx.val]'idx.isLt,
            us[(idx.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt))) ∈
            [(τ.1, τ.2.1, τ.2.2), (τ.2.1, τ.2.2, τ.1), (τ.2.2, τ.1, τ.2.1)] := by
      intro idx hcond
      have hcond' : (u ∉ cyc₂_m ∧ u ∉ cyc₂_p) ∨ idx.val + 1 < (usOf u).length :=
        hcond.imp of_decide_eq_true id
      obtain ⟨_, τ, hτ_mem, _, hτ_cyc, _⟩ := hStarSys.2.2.2.1 u idx hcond'
      exact ⟨τ, hτ_mem, hτ_cyc⟩
    have hlenQ : Q_u.length = us.length := List.length_ofFn
    exact pillar4_glue K' h' c₁ δ N₂ tris₂ cyc₂_m cyc₂_p (pFund u) vMap u us Q_u
      (fun v => mBotZ u v b) (fun v => tChainInt u v b) (fun v => wChainInt u v b)
      (fun v => tChainBdry u v b) (fun v => wChainBdry u v b) b lidTris2D Ψ_lid
      hδ_pos hTriDist hTetsNodup hTetCard4 hFaceDeg hvMapInj hNotSubC2 hEdgeC hTriC
      hTwoSidedTri hAnnConst hActive hus3 hu_not hlenQ hFanPerm hFanTri hChains
      hLidCover hPsiLidImg hModelEq hPosDet hWallEq hCoreEval
  clear W₁₁ M₁_ext K' M₂_ext t₀ ι₁_ext ι_K' ι₂_ext X₁ T'_minus T'_plus T_K'_m T_K'_p
    T_mer S_mid₂ g'₁_slab φ₁ r₂ r₃ c₁ δ s₂ v_r2₂ v_r3₂ h' ψ' y₂' ψ_ext N₂ tris₂
    cyc₂_m cyc₂_p pFund sh₁ sh₂ vMap usOf shOf mBotZ pVertZ qCtrOf
    tChainInt wChainInt tChainBdry wChainBdry u b lidTris2D Ψ_lid

  have pillar1_tet_and_cone : ∀ (p₀ : ℝ × ℝ) {N₂ : ℕ} (us : List (Fin N₂))
      (Q : List (ℝ × ℝ)) (mBotZOf : Fin N₂ → ℝ) (isInt : Bool),
      3 ≤ us.length → Q.length = us.length →
      (∀ T : Tet3, 0 < tetDet T →
        (∀ x ∈ polyCellSet (tetCell T),
          (∀ j : Fin 4, 0 ≤ cut2cwTetBary T x j) ∧
          (∑ j : Fin 4, cut2cwTetBary T x j = 1) ∧
          x = ∑ j : Fin 4, cut2cwTetBary T x j • (![T.1, T.2.1, T.2.2.1, T.2.2.2] j)) ∧
        (∀ b₀ b₁ b₂ b₃ : ℝ, 0 ≤ b₀ → 0 ≤ b₁ → 0 ≤ b₂ → 0 ≤ b₃ →
          b₀ + b₁ + b₂ + b₃ = 1 →
          let x := b₀ • T.1 + b₁ • T.2.1 + b₂ • T.2.2.1 + b₃ • T.2.2.2
          x ∈ polyCellSet (tetCell T) ∧ cut2cwTetBary T x = ![b₀, b₁, b₂, b₃])) ∧
      (p₀ ∈ cut2cwLidSetP0 p₀ us Q mBotZOf isInt ∧
        ∀ d : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
          let T_d : Tet3 := (cut2cMkColPt 0 p₀, cut2cMkColPt 1 d.1, cut2cMkColPt 1 d.2.2, cut2cMkColPt 1 d.2.1)
          0 < tetDet T_d →
          (∀ x ∈ polyCellSet (tetCell T_d),
            x 1 ∈ Set.Icc (0 : ℝ) 1 ∧
            ((x 1 = 0 ∧ cut2cProj02 x = p₀) ∨
             (0 < x 1 ∧ p₀ + (x 1)⁻¹ • (cut2cProj02 x - p₀) ∈ triHull2D d))) ∧
          (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ q ∈ triHull2D d,
            cut2cMkColPt τ ((1 - τ) • p₀ + τ • q) ∈ polyCellSet (tetCell T_d))) ∧
      (∀ i : Fin us.length, (isInt = true ∨ i.val + 1 < us.length) →
        ∀ hiQ : i.val < Q.length, ∀ hjQ : (i.val + 1) % us.length < Q.length,
        ∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
          α₁ ≤ α₀ → α₂ ≤ α₀ →
          cut2cMkColPt 0 (α₀ • p₀ + α₁ • (Q[i.val]'hiQ) + α₂ • (Q[(i.val + 1) % us.length]'hjQ)) ∈
            cut2cSlantedCupModelSet p₀ us Q mBotZOf isInt) := by
    intro p₀ N₂ us Q mBotZOf isInt hus3 hlenQ
    have hMk0 : ∀ x y z : ℝ, BraidClosure.mkR3 x y z 0 = x := by intro x y z; simp [BraidClosure.mkR3]
    have hMk1 : ∀ x y z : ℝ, BraidClosure.mkR3 x y z 1 = y := by intro x y z; simp [BraidClosure.mkR3]
    have hMk2 : ∀ x y z : ℝ, BraidClosure.mkR3 x y z 2 = z := by intro x y z; simp [BraidClosure.mkR3]
    have hAddR3 : ∀ (u v : R3) (c : Fin 3), (u + v) c = u c + v c := fun _ _ _ => rfl
    have hSubR3 : ∀ (u v : R3) (c : Fin 3), (u - v) c = u c - v c := fun _ _ _ => rfl
    have hNegR3 : ∀ (u : R3) (c : Fin 3), (-u) c = -u c := fun _ _ => rfl
    have hSmulR3 : ∀ (r : ℝ) (u : R3) (c : Fin 3), (r • u) c = r * u c := fun _ _ _ => rfl
    have hExtR3 : ∀ u v : R3, u 0 = v 0 → u 1 = v 1 → u 2 = v 2 → u = v := by
      intro u v h0 h1 h2
      ext c; fin_cases c
      · exact h0
      · exact h1
      · exact h2
    have hInnerR3 : ∀ u v : R3, inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
      intro u v
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [mul_comm]
    have hConv3 : ∀ {E : Type} [AddCommGroup E] [Module ℝ E] {S : Set E}
        {a b c : E} {w₀ w₁ w₂ : ℝ},
        a ∈ S → b ∈ S → c ∈ S →
        0 ≤ w₀ → 0 ≤ w₁ → 0 ≤ w₂ → w₀ + w₁ + w₂ = 1 →
        w₀ • a + w₁ • b + w₂ • c ∈ convexHull ℝ S := by
      intro E _ _ S a b c w₀ w₁ w₂ ha hb hc hw₀ hw₁ hw₂ hsum
      have ha' : a ∈ convexHull ℝ S := subset_convexHull ℝ S ha
      have hb' : b ∈ convexHull ℝ S := subset_convexHull ℝ S hb
      have hc' : c ∈ convexHull ℝ S := subset_convexHull ℝ S hc
      by_cases h12 : w₁ + w₂ = 0
      · have hw1_0 : w₁ = 0 := by linarith
        have hw2_0 : w₂ = 0 := by linarith
        have hw0_1 : w₀ = 1 := by linarith
        rw [hw0_1, hw1_0, hw2_0, one_smul, zero_smul, zero_smul, add_zero, add_zero]
        exact ha'
      · have h12_pos : 0 < w₁ + w₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12)
        have hy : (w₁ / (w₁ + w₂)) • b + (w₂ / (w₁ + w₂)) • c ∈ convexHull ℝ S :=
          (convex_convexHull ℝ S) hb' hc'
            (div_nonneg hw₁ (le_of_lt h12_pos))
            (div_nonneg hw₂ (le_of_lt h12_pos))
            (by field_simp)
        have hcomb : w₀ • a + (w₁ + w₂) • ((w₁ / (w₁ + w₂)) • b + (w₂ / (w₁ + w₂)) • c) =
            w₀ • a + w₁ • b + w₂ • c := by
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h12, mul_div_cancel₀ _ h12, add_assoc]
        rw [← hcomb]
        exact (convex_convexHull ℝ S) ha' hy hw₀ (le_of_lt h12_pos) (by linarith)
    have hTetIff : ∀ (T : Tet3) (x : R3), 0 < tetDet T →
        (x ∈ polyCellSet (tetCell T) ↔ ∀ j : Fin 4, 0 ≤ cut2cwTetBary T x j) := by
      intro T x hDet
      have hDetNe : tetDet T ≠ 0 := ne_of_gt hDet
      have hN1 : inner ℝ (-tetNormal1 T) T.1 - inner ℝ (-tetNormal1 T) x =
          tetDet (T.1, x, T.2.2.1, T.2.2.2) := by
        rw [hInnerR3, hInnerR3]
        simp only [tetNormal1, crossR3, tetDet, det3Vec, hNegR3, hSubR3, hMk0, hMk1, hMk2]
        ring
      have hN2 : inner ℝ (-tetNormal2 T) T.1 - inner ℝ (-tetNormal2 T) x =
          tetDet (T.1, T.2.1, x, T.2.2.2) := by
        rw [hInnerR3, hInnerR3]
        simp only [tetNormal2, crossR3, tetDet, det3Vec, hNegR3, hSubR3, hMk0, hMk1, hMk2]
        ring
      have hN3 : inner ℝ (-tetNormal3 T) T.1 - inner ℝ (-tetNormal3 T) x =
          tetDet (T.1, T.2.1, T.2.2.1, x) := by
        rw [hInnerR3, hInnerR3]
        simp only [tetNormal3, crossR3, tetDet, det3Vec, hNegR3, hSubR3, hMk0, hMk1, hMk2]
        ring
      have hN0 : inner ℝ (tetNormal0 T) T.1 + tetDet T - inner ℝ (tetNormal0 T) x =
          tetDet (x, T.2.1, T.2.2.1, T.2.2.2) := by
        rw [hInnerR3, hInnerR3]
        simp only [tetNormal0, tetNormal1, tetNormal2, tetNormal3, crossR3, tetDet, det3Vec,
          hAddR3, hSubR3, hMk0, hMk1, hMk2]
        ring
      simp only [polyCellSet, tetCell, Set.mem_setOf_eq, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq]
      constructor
      · rintro ⟨hc1, hc2, hc3, hc0⟩ j
        fin_cases j
        · exact div_nonneg (by linarith) (le_of_lt hDet)
        · exact div_nonneg (by linarith) (le_of_lt hDet)
        · exact div_nonneg (by linarith) (le_of_lt hDet)
        · exact div_nonneg (by linarith) (le_of_lt hDet)
      · intro hb
        have hb0 : 0 ≤ tetDet (x, T.2.1, T.2.2.1, T.2.2.2) := by
          have h := mul_nonneg (hb 0) (le_of_lt hDet)
          dsimp [cut2cwTetBary] at h
          rwa [div_mul_cancel₀ _ hDetNe] at h
        have hb1 : 0 ≤ tetDet (T.1, x, T.2.2.1, T.2.2.2) := by
          have h := mul_nonneg (hb 1) (le_of_lt hDet)
          dsimp [cut2cwTetBary] at h
          rwa [div_mul_cancel₀ _ hDetNe] at h
        have hb2 : 0 ≤ tetDet (T.1, T.2.1, x, T.2.2.2) := by
          have h := mul_nonneg (hb 2) (le_of_lt hDet)
          dsimp [cut2cwTetBary] at h
          rwa [div_mul_cancel₀ _ hDetNe] at h
        have hb3 : 0 ≤ tetDet (T.1, T.2.1, T.2.2.1, x) := by
          have h := mul_nonneg (hb 3) (le_of_lt hDet)
          dsimp [cut2cwTetBary] at h
          rwa [div_mul_cancel₀ _ hDetNe] at h
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    have hPartA : ∀ T : Tet3, 0 < tetDet T →
        (∀ x ∈ polyCellSet (tetCell T),
          (∀ j : Fin 4, 0 ≤ cut2cwTetBary T x j) ∧
          (∑ j : Fin 4, cut2cwTetBary T x j = 1) ∧
          x = ∑ j : Fin 4, cut2cwTetBary T x j • (![T.1, T.2.1, T.2.2.1, T.2.2.2] j)) ∧
        (∀ b₀ b₁ b₂ b₃ : ℝ, 0 ≤ b₀ → 0 ≤ b₁ → 0 ≤ b₂ → 0 ≤ b₃ →
          b₀ + b₁ + b₂ + b₃ = 1 →
          let x := b₀ • T.1 + b₁ • T.2.1 + b₂ • T.2.2.1 + b₃ • T.2.2.2
          x ∈ polyCellSet (tetCell T) ∧ cut2cwTetBary T x = ![b₀, b₁, b₂, b₃]) := by
      intro T hDet
      have hDetNe : tetDet T ≠ 0 := ne_of_gt hDet
      refine ⟨?_, ?_⟩
      · intro x hx
        have hNonneg : ∀ j : Fin 4, 0 ≤ cut2cwTetBary T x j := (hTetIff T x hDet).mp hx
        have hSumDet : tetDet (x, T.2.1, T.2.2.1, T.2.2.2) + tetDet (T.1, x, T.2.2.1, T.2.2.2) +
            tetDet (T.1, T.2.1, x, T.2.2.2) + tetDet (T.1, T.2.1, T.2.2.1, x) = tetDet T := by
          simp only [tetDet, det3Vec, hSubR3]
          ring
        have hSum1 : ∑ j : Fin 4, cut2cwTetBary T x j = 1 := by
          rw [Fin.sum_univ_four]
          dsimp [cut2cwTetBary]
          rw [← add_div, ← add_div, ← add_div, hSumDet, div_self hDetNe]
        have hRecon : x = ∑ j : Fin 4, cut2cwTetBary T x j • (![T.1, T.2.1, T.2.2.1, T.2.2.2] j) := by
          rw [Fin.sum_univ_four]
          have hCoord : ∀ c : Fin 3, (c = 0 ∨ c = 1 ∨ c = 2) →
              x c = (cut2cwTetBary T x 0 • T.1 + cut2cwTetBary T x 1 • T.2.1 +
                cut2cwTetBary T x 2 • T.2.2.1 + cut2cwTetBary T x 3 • T.2.2.2) c := by
            intro c hc
            simp only [cut2cwTetBary, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
              Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, hAddR3, hSmulR3]
            have hCramer :
                tetDet (x, T.2.1, T.2.2.1, T.2.2.2) * T.1 c +
                tetDet (T.1, x, T.2.2.1, T.2.2.2) * T.2.1 c +
                tetDet (T.1, T.2.1, x, T.2.2.2) * T.2.2.1 c +
                tetDet (T.1, T.2.1, T.2.2.1, x) * T.2.2.2 c = tetDet T * x c := by
              rcases hc with rfl | rfl | rfl <;> simp only [tetDet, det3Vec, hSubR3] <;> ring
            field_simp [hDetNe]
            linarith
          exact hExtR3 _ _ (hCoord 0 (Or.inl rfl)) (hCoord 1 (Or.inr (Or.inl rfl)))
            (hCoord 2 (Or.inr (Or.inr rfl)))
        exact ⟨hNonneg, hSum1, hRecon⟩
      · intro b₀ b₁ b₂ b₃ hb₀ hb₁ hb₂ hb₃ hsum
        dsimp only
        let x := b₀ • T.1 + b₁ • T.2.1 + b₂ • T.2.2.1 + b₃ • T.2.2.2
        have hb0_eq : b₀ = 1 - b₁ - b₂ - b₃ := by linarith
        have hd0 : tetDet (x, T.2.1, T.2.2.1, T.2.2.2) = b₀ * tetDet T := by
          dsimp [x]; rw [hb0_eq]
          simp only [tetDet, det3Vec, hAddR3, hSubR3, hSmulR3]; ring
        have hd1 : tetDet (T.1, x, T.2.2.1, T.2.2.2) = b₁ * tetDet T := by
          dsimp [x]; rw [hb0_eq]
          simp only [tetDet, det3Vec, hAddR3, hSubR3, hSmulR3]; ring
        have hd2 : tetDet (T.1, T.2.1, x, T.2.2.2) = b₂ * tetDet T := by
          dsimp [x]; rw [hb0_eq]
          simp only [tetDet, det3Vec, hAddR3, hSubR3, hSmulR3]; ring
        have hd3 : tetDet (T.1, T.2.1, T.2.2.1, x) = b₃ * tetDet T := by
          dsimp [x]; rw [hb0_eq]
          simp only [tetDet, det3Vec, hAddR3, hSubR3, hSmulR3]; ring
        have hBaryEq : cut2cwTetBary T x = ![b₀, b₁, b₂, b₃] := by
          ext j
          fin_cases j <;> simp [cut2cwTetBary, hd0, hd1, hd2, hd3, mul_div_cancel_right₀ _ hDetNe]
        have hx_mem : x ∈ polyCellSet (tetCell T) := by
          rw [hTetIff T x hDet, hBaryEq]
          intro j; fin_cases j <;> assumption
        exact ⟨hx_mem, hBaryEq⟩
    have hp0_mem : p₀ ∈ cut2cwLidSetP0 p₀ us Q mBotZOf isInt := by
      let i₀ : Fin us.length := ⟨0, by omega⟩
      have hact : isInt = true ∨ i₀.val + 1 < us.length := Or.inr (by dsimp [i₀]; omega)
      let next := (i₀.val + 1) % us.length
      let v_B := us[i₀.val]'i₀.isLt
      let B := Q.getD i₀.val p₀
      let C := Q.getD next p₀
      let c_T := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
      let m_B1 : ℝ × ℝ := (((p₀.1 + B.1) / 2), mBotZOf v_B)
      refine ⟨(p₀, m_B1, c_T), ?_, subset_convexHull ℝ _ (by simp)⟩
      unfold cut2cwLidSectorsP0
      refine List.mem_flatMap.mpr ⟨i₀, List.mem_finRange i₀, ?_⟩
      rw [if_pos hact]
      simp [c_T, m_B1, B, C, v_B, next]
    have hConeD : ∀ d : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
        let T_d : Tet3 := (cut2cMkColPt 0 p₀, cut2cMkColPt 1 d.1, cut2cMkColPt 1 d.2.2, cut2cMkColPt 1 d.2.1)
        0 < tetDet T_d →
        (∀ x ∈ polyCellSet (tetCell T_d),
          x 1 ∈ Set.Icc (0 : ℝ) 1 ∧
          ((x 1 = 0 ∧ cut2cProj02 x = p₀) ∨
           (0 < x 1 ∧ p₀ + (x 1)⁻¹ • (cut2cProj02 x - p₀) ∈ triHull2D d))) ∧
        (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ q ∈ triHull2D d,
          cut2cMkColPt τ ((1 - τ) • p₀ + τ • q) ∈ polyCellSet (tetCell T_d)) := by
      intro d T_d hDet
      obtain ⟨hFwdA, hRevA⟩ := hPartA T_d hDet
      refine ⟨?_, ?_⟩
      · intro x hx
        obtain ⟨hb_nn, hb_sum, hx_eq⟩ := hFwdA x hx
        rw [Fin.sum_univ_four] at hb_sum hx_eq
        let b0 := cut2cwTetBary T_d x 0
        let b1 := cut2cwTetBary T_d x 1
        let b2 := cut2cwTetBary T_d x 2
        let b3 := cut2cwTetBary T_d x 3
        have hb0 : 0 ≤ b0 := hb_nn 0
        have hb1 : 0 ≤ b1 := hb_nn 1
        have hb2 : 0 ≤ b2 := hb_nn 2
        have hb3 : 0 ≤ b3 := hb_nn 3
        have hx1_eq : x 1 = b1 + b2 + b3 := by
          have hc1 := congrArg (fun v : R3 => v 1) hx_eq
          simpa [T_d, cut2cMkColPt, hMk1, b0, b1, b2, b3] using hc1
        have hx0_eq : x 0 = b0 * p₀.1 + b1 * d.1.1 + b2 * d.2.2.1 + b3 * d.2.1.1 := by
          have hc0 := congrArg (fun v : R3 => v 0) hx_eq
          simpa [T_d, cut2cMkColPt, hMk0, b0, b1, b2, b3] using hc0
        have hx2_eq : x 2 = b0 * p₀.2 + b1 * d.1.2 + b2 * d.2.2.2 + b3 * d.2.1.2 := by
          have hc2 := congrArg (fun v : R3 => v 2) hx_eq
          simpa [T_d, cut2cMkColPt, hMk2, b0, b1, b2, b3] using hc2
        have hb_sum' : b0 + b1 + b2 + b3 = 1 := hb_sum
        have hx1_Icc : x 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        refine ⟨hx1_Icc, ?_⟩
        by_cases hx1_zero : x 1 = 0
        · left
          have hb1_0 : b1 = 0 := by linarith
          have hb2_0 : b2 = 0 := by linarith
          have hb3_0 : b3 = 0 := by linarith
          have hb0_1 : b0 = 1 := by linarith
          refine ⟨hx1_zero, ?_⟩
          ext <;> simp [cut2cProj02, hx0_eq, hx2_eq, hb0_1, hb1_0, hb2_0, hb3_0]
        · right
          have hx1_pos : 0 < x 1 := lt_of_le_of_ne hx1_Icc.1 (Ne.symm hx1_zero)
          refine ⟨hx1_pos, ?_⟩
          have hq_comb : p₀ + (x 1)⁻¹ • (cut2cProj02 x - p₀) =
              (b1 / x 1) • d.1 + (b3 / x 1) • d.2.1 + (b2 / x 1) • d.2.2 := by
            have hb0_sub : b0 = 1 - x 1 := by linarith
            ext
            · simp only [cut2cProj02, Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul,
                hx0_eq, hb0_sub]
              field_simp [hx1_zero]; ring
            · simp only [cut2cProj02, Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul,
                hx2_eq, hb0_sub]
              field_simp [hx1_zero]; ring
          rw [hq_comb]
          unfold triHull2D
          exact hConv3 (by simp) (by simp) (by simp)
            (div_nonneg hb1 (le_of_lt hx1_pos))
            (div_nonneg hb3 (le_of_lt hx1_pos))
            (div_nonneg hb2 (le_of_lt hx1_pos))
            (by rw [← add_div, ← add_div, show b1 + b3 + b2 = x 1 from by linarith [hx1_eq],
              div_self hx1_zero])
      · intro τ ⟨hτ0, hτ1⟩ q hq
        let K : Set (ℝ × ℝ) := {p | ∃ α₁ α₂ α₃ : ℝ,
          0 ≤ α₁ ∧ 0 ≤ α₂ ∧ 0 ≤ α₃ ∧ α₁ + α₂ + α₃ = 1 ∧
          p = α₁ • d.1 + α₂ • d.2.1 + α₃ • d.2.2}
        have hConvK : Convex ℝ K := by
          rintro p₁ ⟨a₁, a₂, a₃, ha₁, ha₂, ha₃, ha, rfl⟩
                 p₂ ⟨c₁, c₂, c₃, hc₁, hc₂, hc₃, hc, rfl⟩ u v hu hv huv
          refine ⟨u * a₁ + v * c₁, u * a₂ + v * c₂, u * a₃ + v * c₃,
            by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_⟩
          ext <;> simp [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
        have hSubK : ({d.1, d.2.1, d.2.2} : Set (ℝ × ℝ)) ⊆ K := by
          intro p hp
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
          rcases hp with rfl | rfl | rfl
          · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by norm_num, by simp⟩
          · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by norm_num, by simp⟩
          · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by norm_num, by simp⟩
        obtain ⟨α₁, α₂, α₃, hα₁, hα₂, hα₃, hα_sum, rfl⟩ := convexHull_min hSubK hConvK hq
        have hPtEq : cut2cMkColPt τ
            ((1 - τ) • p₀ + τ • (α₁ • d.1 + α₂ • d.2.1 + α₃ • d.2.2)) =
            (1 - τ) • T_d.1 + (τ * α₁) • T_d.2.1 + (τ * α₃) • T_d.2.2.1 + (τ * α₂) • T_d.2.2.2 := by
          refine hExtR3 _ _ ?_ ?_ ?_
          · simp only [T_d, cut2cMkColPt, hAddR3, hSmulR3,
              Prod.fst_add, Prod.smul_fst, smul_eq_mul, hMk0]
            ring
          · simp only [T_d, cut2cMkColPt, hAddR3, hSmulR3, hMk1]
            nlinarith
          · simp only [T_d, cut2cMkColPt, hAddR3, hSmulR3,
              Prod.snd_add, Prod.smul_snd, smul_eq_mul, hMk2]
            ring
        rw [hPtEq]
        exact (hRevA (1 - τ) (τ * α₁) (τ * α₃) (τ * α₂)
          (by linarith) (mul_nonneg hτ0 hα₁) (mul_nonneg hτ0 hα₃) (mul_nonneg hτ0 hα₂)
          (by nlinarith)).1
    have hCoreDom : ∀ i : Fin us.length, (isInt = true ∨ i.val + 1 < us.length) →
        ∀ hiQ : i.val < Q.length, ∀ hjQ : (i.val + 1) % us.length < Q.length,
        ∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
          α₁ ≤ α₀ → α₂ ≤ α₀ →
          cut2cMkColPt 0 (α₀ • p₀ + α₁ • (Q[i.val]'hiQ) + α₂ • (Q[(i.val + 1) % us.length]'hjQ)) ∈
            cut2cSlantedCupModelSet p₀ us Q mBotZOf isInt := by
      intro i hact hiQ hjQ α₀ α₁ α₂ hα₀ hα₁ hα₂ hα_sum hle1 hle2
      simp only [cut2cSlantedCupModelSet, Set.mem_iUnion]
      refine ⟨i, ?_⟩
      rw [dif_pos ⟨hlenQ, hact⟩]
      let B := Q[i.val]'hiQ
      let C := Q[(i.val + 1) % us.length]'hjQ
      let O_0 := cut2cMkColPt 0 p₀
      let m_B0 := cut2cMkColPt 0 ((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • B)
      let m_C0 := cut2cMkColPt 0 ((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • C)
      let C_0 := cut2cMkColPt 0 ((1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C)
      by_cases hcmp : α₂ ≤ α₁
      · left; left; left; right
        have hEq : cut2cMkColPt 0 (α₀ • p₀ + α₁ • B + α₂ • C) =
            (α₀ - α₁) • O_0 + (2 * (α₁ - α₂)) • m_B0 + (3 * α₂) • C_0 := by
          refine hExtR3 _ _ ?_ ?_ ?_
          · simp only [O_0, m_B0, C_0, cut2cMkColPt, hAddR3, hSmulR3,
              Prod.fst_add, Prod.smul_fst, smul_eq_mul, hMk0]; ring
          · simp only [O_0, m_B0, C_0, cut2cMkColPt, hAddR3, hSmulR3, hMk1]; ring
          · simp only [O_0, m_B0, C_0, cut2cMkColPt, hAddR3, hSmulR3,
              Prod.snd_add, Prod.smul_snd, smul_eq_mul, hMk2]; ring
        change cut2cMkColPt 0 (α₀ • p₀ + α₁ • B + α₂ • C) ∈ _
        rw [hEq]
        exact hConv3
          (Or.inl rfl)
          (Or.inr (Or.inl rfl))
          (Or.inr (Or.inr (Or.inl rfl)))
          (by linarith) (by linarith) (by linarith) (by linarith)
      · right
        have hEq : cut2cMkColPt 0 (α₀ • p₀ + α₁ • B + α₂ • C) =
            (α₀ - α₂) • O_0 + (2 * (α₂ - α₁)) • m_C0 + (3 * α₁) • C_0 := by
          refine hExtR3 _ _ ?_ ?_ ?_
          · simp only [O_0, m_C0, C_0, cut2cMkColPt, hAddR3, hSmulR3,
              Prod.fst_add, Prod.smul_fst, smul_eq_mul, hMk0]; ring
          · simp only [O_0, m_C0, C_0, cut2cMkColPt, hAddR3, hSmulR3, hMk1]; ring
          · simp only [O_0, m_C0, C_0, cut2cMkColPt, hAddR3, hSmulR3,
              Prod.snd_add, Prod.smul_snd, smul_eq_mul, hMk2]; ring
        change cut2cMkColPt 0 (α₀ • p₀ + α₁ • B + α₂ • C) ∈ _
        rw [hEq]
        exact hConv3
          (Or.inl rfl)
          (Or.inr (Or.inl rfl))
          (Or.inr (Or.inr (Or.inl rfl)))
          (by linarith) (by linarith) (by linarith) (by linarith)
    exact ⟨hPartA, ⟨hp0_mem, hConeD⟩, hCoreDom⟩

  have getLastD_eq_getElem : ∀ {α : Type} (L : List α) (d : α) (h : 0 < L.length),
      L.getLastD d = L[L.length - 1]'(Nat.sub_lt h Nat.zero_lt_one) := by
    clear pillar1_tet_and_cone
    intro α L
    induction L with
    | nil => intro _ h; exact absurd h (Nat.not_lt_zero 0)
    | cons x xs ih =>
      intro d _
      cases xs with
      | nil => rfl
      | cons y ys => simpa [List.getLastD] using ih d (by simp)

  have flatMap_pair_len : ∀ {α β : Type} (f g : α → β) (L : List α),
      (L.flatMap (fun a => [f a, g a])).length = 2 * L.length := by
    clear pillar1_tet_and_cone getLastD_eq_getElem
    intro α β f g L
    induction L with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons, ih]
      omega

  have flatMap_pair_get : ∀ {α β : Type} (f g : α → β) (L : List α) (r : ℕ) (hr : r < L.length),
      (L.flatMap (fun a => [f a, g a]))[2 * r]'(by rw [flatMap_pair_len]; omega) = f (L[r]'hr) ∧
      (L.flatMap (fun a => [f a, g a]))[2 * r + 1]'(by rw [flatMap_pair_len]; omega) = g (L[r]'hr) := by
    clear pillar1_tet_and_cone getLastD_eq_getElem
    intro α β f g L
    induction L with
    | nil => intro r hr; exact absurd hr (Nat.not_lt_zero r)
    | cons x xs ih =>
      intro r hr
      cases r with
      | zero => exact ⟨rfl, rfl⟩
      | succ r' =>
        have hr' : r' < xs.length := Nat.lt_of_succ_lt_succ hr
        obtain ⟨ih0, ih1⟩ := ih r' hr'
        have h0 : (x :: xs).flatMap (fun a => [f a, g a]) =
            f x :: g x :: xs.flatMap (fun a => [f a, g a]) := rfl
        have hidx0 : 2 * (r' + 1) = (2 * r' + 1) + 1 := by omega
        have hidx1 : 2 * (r' + 1) + 1 = ((2 * r' + 1) + 1) + 1 := by omega
        exact ⟨by simp only [h0, hidx0, List.getElem_cons_succ]; exact ih0,
               by simp only [h0, hidx1, List.getElem_cons_succ]; exact ih1⟩

  have bdryEdgeRimSimps_props : ∀ {n : ℕ} (v_u v_v : Fin n)
      (tC : List (Fin n × Fin n × Fin n × Fin n)) (wC : List (Fin n))
      (hLen : wC.length = tC.length),
      let brim := cut2cBdryEdgeRimSimps v_u v_v tC wC
      brim.length = 2 * wC.length ∧
      (∀ (a : ℕ) (ha : a < wC.length),
        brim[2 * a]'(by
          change (cut2cBdryEdgeRimSimps v_u v_v tC wC).length > _
          unfold cut2cBdryEdgeRimSimps
          rw [flatMap_pair_len, List.length_finRange]; omega) = {v_u, v_v, wC[a]'ha} ∧
        brim[2 * a + 1]'(by
          change (cut2cBdryEdgeRimSimps v_u v_v tC wC).length > _
          unfold cut2cBdryEdgeRimSimps
          rw [flatMap_pair_len, List.length_finRange]; omega) =
          zhTetFinset (tC[a]'(by omega))) := by
    clear pillar1_tet_and_cone getLastD_eq_getElem
    intro n v_u v_v tC wC hLen
    dsimp only
    let f : Fin wC.length → Finset (Fin n) := fun r => {v_u, v_v, wC[r.val]'r.isLt}
    let g : Fin wC.length → Finset (Fin n) := fun r =>
      zhTetFinset (tC.getD r.val (v_u, v_u, v_u, v_u))
    have h1 : (cut2cBdryEdgeRimSimps v_u v_v tC wC).length = 2 * wC.length := by
      unfold cut2cBdryEdgeRimSimps
      rw [flatMap_pair_len f g, List.length_finRange]
    refine ⟨h1, fun a ha => ?_⟩
    have haF : a < (List.finRange wC.length).length := by simpa using ha
    obtain ⟨hg0, hg1⟩ := flatMap_pair_get f g (List.finRange wC.length) a haF
    have hfin : (List.finRange wC.length)[a]'haF = ⟨a, ha⟩ := by simp
    have hgetD : tC.getD a (v_u, v_u, v_u, v_u) = tC[a]'(by omega) := by
      have hat : a < tC.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hat]
      rfl
    refine ⟨?_, ?_⟩
    · simpa [cut2cBdryEdgeRimSimps, f, g, hfin] using hg0
    · dsimp [f, g] at hg1
      rw [hfin] at hg1
      dsimp only at hg1
      rw [hgetD] at hg1
      exact hg1

  have intEdgeRimSimps_props : ∀ {n : ℕ} (v_u v_v : Fin n)
      (tC : List (Fin n × Fin n × Fin n × Fin n)) (wC : List (Fin n))
      (hLen : wC.length + 1 = tC.length),
      let full := cut2cIntEdgeRimSimps v_u v_v tC wC
      full.length = 2 * wC.length + 1 ∧
      (∀ (a : ℕ) (ha : a ≤ wC.length),
        full[2 * a]'(by
          change (cut2cIntEdgeRimSimps v_u v_v tC wC).length > _
          unfold cut2cIntEdgeRimSimps
          have hne : tC ≠ [] := List.ne_nil_of_length_pos (by omega)
          rw [List.getLast?_eq_some_getLast hne, List.length_append, flatMap_pair_len,
            List.length_finRange, List.length_singleton]; omega) =
          zhTetFinset (tC[a]'(by omega))) ∧
      (∀ (a : ℕ) (ha : a < wC.length),
        full[2 * a + 1]'(by
          change (cut2cIntEdgeRimSimps v_u v_v tC wC).length > _
          unfold cut2cIntEdgeRimSimps
          have hne : tC ≠ [] := List.ne_nil_of_length_pos (by omega)
          rw [List.getLast?_eq_some_getLast hne, List.length_append, flatMap_pair_len,
            List.length_finRange, List.length_singleton]; omega) = {v_u, v_v, wC[a]'ha}) := by
    clear pillar1_tet_and_cone getLastD_eq_getElem bdryEdgeRimSimps_props
    intro n v_u v_v tC wC hLen
    dsimp only
    have hne : tC ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hlast : tC.getLast hne = tC[wC.length]'(by omega) := by
      rw [List.getLast_eq_getElem]
      congr 1; omega
    let f : Fin wC.length → Finset (Fin n) := fun r =>
      zhTetFinset (tC.getD r.val (v_u, v_u, v_u, v_u))
    let g : Fin wC.length → Finset (Fin n) := fun r => {v_u, v_v, wC[r.val]'r.isLt}
    let pre := (List.finRange wC.length).flatMap (fun r => [f r, g r])
    have hpre_len : pre.length = 2 * wC.length := by
      dsimp [pre]; rw [flatMap_pair_len f g, List.length_finRange]
    have hfull_eq : cut2cIntEdgeRimSimps v_u v_v tC wC =
        pre ++ [zhTetFinset (tC[wC.length]'(by omega))] := by
      unfold cut2cIntEdgeRimSimps
      rw [List.getLast?_eq_some_getLast hne, hlast]
    have hfull_len : (cut2cIntEdgeRimSimps v_u v_v tC wC).length = 2 * wC.length + 1 := by
      rw [hfull_eq, List.length_append, hpre_len, List.length_singleton]
    refine ⟨hfull_len, ?_, ?_⟩
    · intro a ha
      by_cases hlt : a < wC.length
      · have haF : a < (List.finRange wC.length).length := by simpa using hlt
        obtain ⟨hg0, _⟩ := flatMap_pair_get f g (List.finRange wC.length) a haF
        have hfin : (List.finRange wC.length)[a]'haF = ⟨a, hlt⟩ := by simp
        have hgetD : tC.getD a (v_u, v_u, v_u, v_u) = tC[a]'(by omega) := by
          have hat : a < tC.length := by omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hat]; rfl
        have h2a_pre : 2 * a < pre.length := by omega
        simp only [hfull_eq, List.getElem_append_left h2a_pre]
        dsimp [f, g] at hg0
        rw [hfin] at hg0
        dsimp only at hg0
        rw [hgetD] at hg0
        exact hg0
      · have ha_eq : a = wC.length := by omega
        subst ha_eq
        have h2a_ge : pre.length ≤ 2 * wC.length := by omega
        simp only [hfull_eq, List.getElem_append_right h2a_ge, hpre_len, Nat.sub_self,
          List.getElem_cons_zero]
    · intro a ha
      have haF : a < (List.finRange wC.length).length := by simpa using ha
      obtain ⟨_, hg1⟩ := flatMap_pair_get f g (List.finRange wC.length) a haF
      have hfin : (List.finRange wC.length)[a]'haF = ⟨a, ha⟩ := by simp
      have h2a1_pre : 2 * a + 1 < pre.length := by omega
      simp only [hfull_eq, List.getElem_append_left h2a1_pre]
      simpa [pre, f, g, hfin] using hg1

  have finset_tet_helpers : ∀ {n : ℕ},
      (∀ a₁ a₂ a₃ b₁ b₂ b₃ d : Fin n,
        ({a₁, a₂, a₃} : Finset (Fin n)) = {b₁, b₂, b₃} →
        ({a₁, a₂, a₃, d} : Finset (Fin n)) = {b₁, b₂, b₃, d} ∧
        ({a₁, a₂, a₃, d} : Finset (Fin n)) = {b₁, b₃, b₂, d}) ∧
      (∀ a b c d : Fin n,
        ({a, b} : Finset (Fin n)) ⊆ {a, b, c} ∧
        ({a, b} : Finset (Fin n)) ⊆ {a, b, c, d} ∧
        ({a, b} : Finset (Fin n)) ⊆ {a, c, b, d} ∧
        ({a, b, c} : Finset (Fin n)) ⊆ {a, b, c, d} ∧
        ({a, b, c} : Finset (Fin n)) ⊆ {a, c, b, d} ∧
        ({a, b, d} : Finset (Fin n)) ⊆ {a, b, c, d} ∧
        ({a, b, d} : Finset (Fin n)) ⊆ {a, c, b, d}) ∧
      (∀ a b c : Fin n, ({a, b, c} : Finset (Fin n)) = {a, c, b}) ∧
      (∀ a b : Fin n, ({b, a} : Finset (Fin n)) = {a, b}) ∧
      (∀ a b w₁ w₂ : Fin n,
        ({w₁, w₂} : Finset (Fin n)) ∪ {a, b} = {a, b, w₁, w₂}) ∧
      (∀ a b c w₀ : Fin n,
        ({w₀} : Finset (Fin n)) ∪ {a, b, c} = {a, b, c, w₀}) ∧
      (∀ a b c : Fin n,
        ({b, c, a} : Finset (Fin n)) = {a, b, c} ∧
        ({c, a, b} : Finset (Fin n)) = {a, b, c}) := by
    clear pillar1_tet_and_cone getLastD_eq_getElem flatMap_pair_len flatMap_pair_get
      bdryEdgeRimSimps_props intEdgeRimSimps_props
    intro n
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a₁ a₂ a₃ b₁ b₂ b₃ d h3
      refine ⟨?_, ?_⟩ <;>
      · ext x; have hx := Finset.ext_iff.mp h3 x
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
    · intro a b c d
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro x hx; simp at hx ⊢; tauto)
    · intro a b c; ext x; simp; tauto
    · intro a b; ext x; simp; tauto
    · intro a b w₁ w₂; ext x; simp; tauto
    · intro a b c w₀; ext x; simp; tauto
    · intro a b c; constructor <;> (ext x; simp; tauto)

  have cut2cwWallRecords_mem_snd : ∀ {n N₂ : ℕ} (h' : Fin n → ℝ) (c₁ δ : ℝ)
      (C'₂ : Finset (Fin n)) (v_u : Fin n) (p₀ : ℝ × ℝ) (vMap : Fin N₂ → Fin n)
      (us : List (Fin N₂)) (Q : List (ℝ × ℝ)) (mBotZOf : Fin N₂ → ℝ)
      (tChainInt : Fin N₂ → List (Fin n × Fin n × Fin n × Fin n))
      (wChainInt : Fin N₂ → List (Fin n))
      (tChainBdry : Fin N₂ → List (Fin n × Fin n × Fin n × Fin n))
      (wChainBdry : Fin N₂ → List (Fin n))
      (isInt : Bool) (rec : Cut2CWTetRec n),
      rec ∈ cut2cwWallRecords h' c₁ δ C'₂ v_u p₀ vMap us Q mBotZOf
        tChainInt wChainInt tChainBdry wChainBdry isInt →
      ∃ i : Fin us.length,
        let k := us.length
        let prev := (i.val + k - 1) % k
        let next := (i.val + 1) % k
        let v := us[i.val]'i.isLt
        let b_u := simpBarycenter n {v_u}
        let b_e := simpBarycenter n {v_u, vMap v}
        ((isInt = true ∨ 0 < i.val) ∧
          let y_R := us[prev]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
          ∃ rim_R : List (Finset (Fin n)),
            rim_R = (if isInt = false ∧ i.val = k - 1 then
                cut2cBdryEdgeRimSimps v_u (vMap v) (tChainBdry v) (wChainBdry v)
              else
                ((cut2cIntEdgeRimSimps v_u (vMap v) (tChainInt v) (wChainInt v)).take
                  ((wChainInt v).length + 1)).reverse) ∧
            (rec.2 = ![b_u, b_e, simpBarycenter n {v_u, vMap v, vMap y_R},
                cut2cFlagPt n h' c₁ δ C'₂ (rim_R.getLastD {v_u, vMap v, vMap y_R})] ∨
             ∃ (r : ℕ) (hr : r + 1 < rim_R.length),
               rec.2 = ![b_u, b_e,
                 cut2cFlagPt n h' c₁ δ C'₂ (rim_R[r + 1]'hr),
                 cut2cFlagPt n h' c₁ δ C'₂ (rim_R[r]'(Nat.lt_of_succ_lt hr))])) ∨
        ((isInt = true ∨ i.val + 1 < k) ∧
          let y_L := us[next]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
          ∃ rim_L : List (Finset (Fin n)),
            rim_L = (if isInt = false ∧ i.val = 0 then
                cut2cBdryEdgeRimSimps v_u (vMap v) (tChainBdry v) (wChainBdry v)
              else
                (cut2cIntEdgeRimSimps v_u (vMap v) (tChainInt v) (wChainInt v)).drop
                  (wChainInt v).length) ∧
            (rec.2 = ![b_u, b_e,
                cut2cFlagPt n h' c₁ δ C'₂ (rim_L.getLastD {v_u, vMap v, vMap y_L}),
                simpBarycenter n {v_u, vMap v, vMap y_L}] ∨
             ∃ (r : ℕ) (hr : r + 1 < rim_L.length),
               rec.2 = ![b_u, b_e,
                 cut2cFlagPt n h' c₁ δ C'₂ (rim_L[r]'(Nat.lt_of_succ_lt hr)),
                 cut2cFlagPt n h' c₁ δ C'₂ (rim_L[r + 1]'hr)])) := by
    clear pillar1_tet_and_cone getLastD_eq_getElem flatMap_pair_len flatMap_pair_get
      bdryEdgeRimSimps_props intEdgeRimSimps_props finset_tet_helpers
    intro n N₂ h' c₁ δ C'₂ v_u p₀ vMap us Q mBotZOf tChainInt wChainInt tChainBdry wChainBdry isInt rec hrec
    unfold cut2cwWallRecords at hrec
    rcases List.mem_flatMap.mp hrec with ⟨i, _, hrec_i⟩
    refine ⟨i, ?_⟩
    dsimp only at hrec_i ⊢
    rcases List.mem_append.mp hrec_i with hR | hL
    · by_cases hcondR : isInt = true ∨ 0 < i.val
      · rw [if_pos hcondR] at hR
        left
        refine ⟨hcondR, _, rfl, ?_⟩
        rcases List.mem_cons.mp hR with rfl | hmap
        · exact Or.inl rfl
        · rcases List.mem_map.mp hmap with ⟨r, _, rfl⟩
          exact Or.inr ⟨r.val, by have := r.isLt; omega, rfl⟩
      · rw [if_neg hcondR] at hR
        cases hR
    · by_cases hcondL : isInt = true ∨ i.val + 1 < us.length
      · rw [if_pos hcondL] at hL
        right
        refine ⟨hcondL, _, rfl, ?_⟩
        rcases List.mem_cons.mp hL with rfl | hmap
        · exact Or.inl rfl
        · rcases List.mem_map.mp hmap with ⟨r, _, rfl⟩
          exact Or.inr ⟨r.val, by have := r.isLt; omega, rfl⟩
      · rw [if_neg hcondL] at hL
        cases hL

  have cut2cwWallRecords_mk_snd : ∀ {n N₂ : ℕ} (h' : Fin n → ℝ) (c₁ δ : ℝ)
      (C'₂ : Finset (Fin n)) (v_u : Fin n) (p₀ : ℝ × ℝ) (vMap : Fin N₂ → Fin n)
      (us : List (Fin N₂)) (Q : List (ℝ × ℝ)) (mBotZOf : Fin N₂ → ℝ)
      (tChainInt : Fin N₂ → List (Fin n × Fin n × Fin n × Fin n))
      (wChainInt : Fin N₂ → List (Fin n))
      (tChainBdry : Fin N₂ → List (Fin n × Fin n × Fin n × Fin n))
      (wChainBdry : Fin N₂ → List (Fin n))
      (isInt : Bool) (i : Fin us.length),
      let k := us.length
      let prev := (i.val + k - 1) % k
      let next := (i.val + 1) % k
      let v := us[i.val]'i.isLt
      let b_u := simpBarycenter n {v_u}
      let b_e := simpBarycenter n {v_u, vMap v}
      let wallRecs := cut2cwWallRecords h' c₁ δ C'₂ v_u p₀ vMap us Q mBotZOf
        tChainInt wChainInt tChainBdry wChainBdry isInt
      ((isInt = true ∨ 0 < i.val) →
        let y_R := us[prev]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
        ∀ rim_R : List (Finset (Fin n)),
          rim_R = (if isInt = false ∧ i.val = k - 1 then
              cut2cBdryEdgeRimSimps v_u (vMap v) (tChainBdry v) (wChainBdry v)
            else
              ((cut2cIntEdgeRimSimps v_u (vMap v) (tChainInt v) (wChainInt v)).take
                ((wChainInt v).length + 1)).reverse) →
          (∃ rec ∈ wallRecs,
            rec.2 0 = b_u ∧ rec.2 1 = b_e ∧
            rec.2 2 = simpBarycenter n {v_u, vMap v, vMap y_R} ∧
            rec.2 3 = cut2cFlagPt n h' c₁ δ C'₂ (rim_R.getLastD {v_u, vMap v, vMap y_R})) ∧
          (∀ (r : ℕ) (hr : r + 1 < rim_R.length),
            ∃ rec ∈ wallRecs,
              rec.2 0 = b_u ∧ rec.2 1 = b_e ∧
              rec.2 2 = cut2cFlagPt n h' c₁ δ C'₂ (rim_R[r + 1]'hr) ∧
              rec.2 3 = cut2cFlagPt n h' c₁ δ C'₂ (rim_R[r]'(Nat.lt_of_succ_lt hr)))) ∧
      ((isInt = true ∨ i.val + 1 < k) →
        let y_L := us[next]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
        ∀ rim_L : List (Finset (Fin n)),
          rim_L = (if isInt = false ∧ i.val = 0 then
              cut2cBdryEdgeRimSimps v_u (vMap v) (tChainBdry v) (wChainBdry v)
            else
              (cut2cIntEdgeRimSimps v_u (vMap v) (tChainInt v) (wChainInt v)).drop
                (wChainInt v).length) →
          (∃ rec ∈ wallRecs,
            rec.2 0 = b_u ∧ rec.2 1 = b_e ∧
            rec.2 2 = cut2cFlagPt n h' c₁ δ C'₂ (rim_L.getLastD {v_u, vMap v, vMap y_L}) ∧
            rec.2 3 = simpBarycenter n {v_u, vMap v, vMap y_L}) ∧
          (∀ (r : ℕ) (hr : r + 1 < rim_L.length),
            ∃ rec ∈ wallRecs,
              rec.2 0 = b_u ∧ rec.2 1 = b_e ∧
              rec.2 2 = cut2cFlagPt n h' c₁ δ C'₂ (rim_L[r]'(Nat.lt_of_succ_lt hr)) ∧
              rec.2 3 = cut2cFlagPt n h' c₁ δ C'₂ (rim_L[r + 1]'hr))) := by
    clear pillar1_tet_and_cone getLastD_eq_getElem flatMap_pair_len flatMap_pair_get
      bdryEdgeRimSimps_props intEdgeRimSimps_props finset_tet_helpers cut2cwWallRecords_mem_snd
    intro n N₂ h' c₁ δ C'₂ v_u p₀ vMap us Q mBotZOf tChainInt wChainInt tChainBdry wChainBdry isInt i
    unfold cut2cwWallRecords
    dsimp only
    refine ⟨fun hcondR rim_R hrimR => ?_, fun hcondL rim_L hrimL => ?_⟩
    · subst hrimR
      refine ⟨?_, fun r hr => ?_⟩
      · apply Exists.intro
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [List.mem_flatMap]
          refine ⟨i, List.mem_finRange i, ?_⟩
          rw [List.mem_append]; left
          rw [if_pos hcondR, List.mem_cons]; left; rfl
        · rfl
        · rfl
        · rfl
        · rfl
      · let r_fin : Fin ((if isInt = false ∧ i.val = us.length - 1 then
            cut2cBdryEdgeRimSimps v_u (vMap (us[i.val]'i.isLt))
              (tChainBdry (us[i.val]'i.isLt)) (wChainBdry (us[i.val]'i.isLt))
          else
            ((cut2cIntEdgeRimSimps v_u (vMap (us[i.val]'i.isLt))
              (tChainInt (us[i.val]'i.isLt)) (wChainInt (us[i.val]'i.isLt))).take
              ((wChainInt (us[i.val]'i.isLt)).length + 1)).reverse).length - 1) :=
          ⟨r, by omega⟩
        apply Exists.intro
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [List.mem_flatMap]
          refine ⟨i, List.mem_finRange i, ?_⟩
          rw [List.mem_append]; left
          rw [if_pos hcondR, List.mem_cons]; right
          rw [List.mem_map]
          exact ⟨r_fin, List.mem_finRange r_fin, rfl⟩
        · rfl
        · rfl
        · rfl
        · rfl
    · subst hrimL
      refine ⟨?_, fun r hr => ?_⟩
      · apply Exists.intro
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [List.mem_flatMap]
          refine ⟨i, List.mem_finRange i, ?_⟩
          rw [List.mem_append]; right
          rw [if_pos hcondL, List.mem_cons]; left; rfl
        · rfl
        · rfl
        · rfl
        · rfl
      · let r_fin : Fin ((if isInt = false ∧ i.val = 0 then
            cut2cBdryEdgeRimSimps v_u (vMap (us[i.val]'i.isLt))
              (tChainBdry (us[i.val]'i.isLt)) (wChainBdry (us[i.val]'i.isLt))
          else
            (cut2cIntEdgeRimSimps v_u (vMap (us[i.val]'i.isLt))
              (tChainInt (us[i.val]'i.isLt)) (wChainInt (us[i.val]'i.isLt))).drop
              (wChainInt (us[i.val]'i.isLt)).length).length - 1) :=
          ⟨r, by omega⟩
        apply Exists.intro
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [List.mem_flatMap]
          refine ⟨i, List.mem_finRange i, ?_⟩
          rw [List.mem_append]; right
          rw [if_pos hcondL, List.mem_cons]; right
          rw [List.mem_map]
          exact ⟨r_fin, List.mem_finRange r_fin, rfl⟩
        · rfl
        · rfl
        · rfl
        · rfl

  have pillar2_flag_and_wall_fwd : ∀
      (K' : ZHCombMan3) (h' : Fin K'.n → ℝ) (c₁ δ : ℝ)
      (N₂ : ℕ) (tris₂ : List (CombTri N₂)) (cyc₂_m cyc₂_p : List (Fin N₂))
      (p₀ : ℝ × ℝ) (vMap : Fin N₂ → Fin K'.n) (u : Fin N₂)
      (us : List (Fin N₂)) (Q : List (ℝ × ℝ)) (mBotZOf : Fin N₂ → ℝ)
      (tChainInt : Fin N₂ → List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n))
      (wChainInt : Fin N₂ → List (Fin K'.n))
      (tChainBdry : Fin N₂ → List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n))
      (wChainBdry : Fin N₂ → List (Fin K'.n))
      (b : Bool),
      0 < δ →
      3 ≤ us.length →
      (∀ y ∈ Finset.univ.image vMap, h' y = c₁) →
      (∀ t ∈ K'.tets, (zhTetFinset t ∩ Finset.univ.image vMap).Nonempty →
        (∀ w ∈ zhTetFinset t \ Finset.univ.image vMap, 3 * δ ≤ |h' w - c₁|) ∧
        ((∀ w ∈ zhTetFinset t \ Finset.univ.image vMap, h' w < c₁) ∨
         (∀ w ∈ zhTetFinset t \ Finset.univ.image vMap, c₁ < h' w))) →
      (∀ idx : Fin us.length,
        (decide (u ∉ cyc₂_m ∧ u ∉ cyc₂_p) = true ∨ idx.val + 1 < us.length) →
        ∃ τ ∈ tris₂,
          (u, us[idx.val]'idx.isLt,
            us[(idx.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt))) ∈
            [(τ.1, τ.2.1, τ.2.2), (τ.2.1, τ.2.2, τ.1), (τ.2.2, τ.1, τ.2.1)]) →
      ((u ∉ cyc₂_m ∧ u ∉ cyc₂_p →
          ∀ v ∈ us, IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u v b
            (tChainInt v) (wChainInt v)) ∧
        ((u ∈ cyc₂_m ∨ u ∈ cyc₂_p) →
          (∀ i : Fin us.length, i.val ≠ 0 → i.val ≠ us.length - 1 →
            IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u (us[i.val]'i.isLt) b
              (tChainInt (us[i.val]'i.isLt)) (wChainInt (us[i.val]'i.isLt))) ∧
          (∀ h0 : 0 < us.length,
            IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u (us[0]'h0) b
              (tChainBdry (us[0]'h0)) (wChainBdry (us[0]'h0))) ∧
          (∀ hL : us.length - 1 < us.length,
            IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u (us[us.length - 1]'hL) b
              (tChainBdry (us[us.length - 1]'hL)) (wChainBdry (us[us.length - 1]'hL))))) →
      let C'₂ : Finset (Fin K'.n) := Finset.univ.image vMap
      let isInt := decide (u ∉ cyc₂_m ∧ u ∉ cyc₂_p)
      let wallRecs := cut2cwWallRecords h' c₁ δ C'₂ (vMap u) p₀ vMap us Q
        mBotZOf tChainInt wChainInt tChainBdry wChainBdry isInt
      (∀ t ∈ K'.tets, vMap u ∈ zhTetFinset t →
        (∀ w ∈ zhTetFinset t \ C'₂, cut2cSidePred h' c₁ b w) →
        ∀ z ∈ zhSimplexCarrier K'.n (zhTetFinset t),
          0 ≤ cut2cwTauExt h' c₁ δ C'₂ z ∧
          (|(∑ i : Fin K'.n, z i * h' i) - c₁| ≤ δ ↔ cut2cwTauExt h' c₁ δ C'₂ z ≤ 1) ∧
          ((∑ i : Fin K'.n, z i * h' i) = (if b then c₁ + δ else c₁ - δ) ↔
            cut2cwTauExt h' c₁ δ C'₂ z = 1) ∧
          (cut2cwTauExt h' c₁ δ C'₂ z = 0 ↔ ∀ w : Fin K'.n, w ∉ C'₂ → z w = 0) ∧
          (∑ w ∈ Finset.univ \ C'₂, z w ≤ cut2cwTauExt h' c₁ δ C'₂ z)) ∧
      (∀ rec ∈ wallRecs, ∀ μ : Fin 4 → ℝ,
        (∀ j : Fin 4, 0 ≤ μ j) → (∑ j : Fin 4, μ j = 1) →
          ∑ j : Fin 4, μ j • rec.2 j ∈ cut2cLocalHalfCupSet K' h' c₁ δ vMap u b) := by
    clear pillar1_tet_and_cone flatMap_pair_get cut2cwWallRecords_mk_snd
    intro K' h' c₁ δ N₂ tris₂ cyc₂_m cyc₂_p p₀ vMap u us Q mBotZOf
      tChainInt wChainInt tChainBdry wChainBdry b
      hδ_pos hus3 hAnnConst hActive hFanTri hChains
      C'₂ isInt wallRecs
    let v_u := vMap u
    have hv_u_C2 : v_u ∈ C'₂ := Finset.mem_image_of_mem vMap (Finset.mem_univ u)
    have hδ_ne : δ ≠ 0 := ne_of_gt hδ_pos
    have hPartA : ∀ t ∈ K'.tets, v_u ∈ zhTetFinset t →
        (∀ w ∈ zhTetFinset t \ C'₂, cut2cSidePred h' c₁ b w) →
        ∀ z ∈ zhSimplexCarrier K'.n (zhTetFinset t),
          0 ≤ cut2cwTauExt h' c₁ δ C'₂ z ∧
          (|(∑ i : Fin K'.n, z i * h' i) - c₁| ≤ δ ↔ cut2cwTauExt h' c₁ δ C'₂ z ≤ 1) ∧
          ((∑ i : Fin K'.n, z i * h' i) = (if b then c₁ + δ else c₁ - δ) ↔
            cut2cwTauExt h' c₁ δ C'₂ z = 1) ∧
          (cut2cwTauExt h' c₁ δ C'₂ z = 0 ↔ ∀ w : Fin K'.n, w ∉ C'₂ → z w = 0) ∧
          (∑ w ∈ Finset.univ \ C'₂, z w ≤ cut2cwTauExt h' c₁ δ C'₂ z) := by
      intro t ht hvu_t hSide z ⟨hz_nn, hz_sum, hz_supp⟩
      have hne_inter : (zhTetFinset t ∩ C'₂).Nonempty :=
        ⟨v_u, Finset.mem_inter.mpr ⟨hvu_t, hv_u_C2⟩⟩
      obtain ⟨hBound3, _⟩ := hActive t ht hne_inter
      let sgn_b : ℝ := if b then 1 else -1
      have hTermNonneg : ∀ w ∈ Finset.univ \ C'₂, 0 ≤ z w * (|h' w - c₁| / δ) :=
        fun w _ => mul_nonneg (hz_nn w) (div_nonneg (abs_nonneg _) (le_of_lt hδ_pos))
      have hTau_nn : 0 ≤ cut2cwTauExt h' c₁ δ C'₂ z :=
        Finset.sum_nonneg hTermNonneg
      have hHeightId : (∑ i : Fin K'.n, z i * h' i) - c₁ =
          sgn_b * δ * cut2cwTauExt h' c₁ δ C'₂ z := by
        have h1 : (∑ i : Fin K'.n, z i * h' i) - c₁ = ∑ i : Fin K'.n, z i * (h' i - c₁) := by
          calc (∑ i : Fin K'.n, z i * h' i) - c₁
              = (∑ i : Fin K'.n, z i * h' i) - (∑ i : Fin K'.n, z i) * c₁ := by
                rw [hz_sum, one_mul]
            _ = (∑ i : Fin K'.n, z i * h' i) - ∑ i : Fin K'.n, z i * c₁ := by
                rw [Finset.sum_mul]
            _ = ∑ i : Fin K'.n, z i * (h' i - c₁) := by
                rw [← Finset.sum_sub_distrib]; congr 1; ext i; ring
        have hSplit : (Finset.univ : Finset (Fin K'.n)) =
            (Finset.univ \ C'₂) ∪ (Finset.univ ∩ C'₂) := (Finset.sdiff_union_inter _ _).symm
        rw [h1, hSplit, Finset.sum_union (Finset.disjoint_sdiff_inter _ _)]
        have hZeroIn : ∑ i ∈ Finset.univ ∩ C'₂, z i * (h' i - c₁) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have hiC : i ∈ C'₂ := (Finset.mem_inter.mp hi).2
          rw [hAnnConst i hiC, sub_self, mul_zero]
        rw [hZeroIn, add_zero]
        unfold cut2cwTauExt
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w hw => ?_
        have hw_notC : w ∉ C'₂ := (Finset.mem_sdiff.mp hw).2
        by_cases hwt : w ∈ zhTetFinset t
        · have hw_diff : w ∈ zhTetFinset t \ C'₂ := Finset.mem_sdiff.mpr ⟨hwt, hw_notC⟩
          have hs := hSide w hw_diff
          have hSignEq : h' w - c₁ = sgn_b * |h' w - c₁| := by
            cases b
            · dsimp [cut2cSidePred, sgn_b] at hs ⊢
              rw [abs_of_neg (by linarith)]; ring
            · dsimp [cut2cSidePred, sgn_b] at hs ⊢
              rw [abs_of_pos (by linarith)]; ring
          calc z w * (h' w - c₁)
              = z w * (sgn_b * |h' w - c₁|) := congrArg (z w * ·) hSignEq
            _ = sgn_b * δ * (z w * (|h' w - c₁| / δ)) := by field_simp [hδ_ne]
        · rw [hz_supp w hwt]; ring
      have hAbsId : |(∑ i : Fin K'.n, z i * h' i) - c₁| = δ * cut2cwTauExt h' c₁ δ C'₂ z := by
        rw [hHeightId, mul_assoc, abs_mul, abs_mul]
        have hsgn_abs : |sgn_b| = 1 := by cases b <;> simp [sgn_b]
        rw [hsgn_abs, one_mul, abs_of_pos hδ_pos, abs_of_nonneg hTau_nn]
      have hIffLe1 : |(∑ i : Fin K'.n, z i * h' i) - c₁| ≤ δ ↔ cut2cwTauExt h' c₁ δ C'₂ z ≤ 1 := by
        rw [hAbsId]
        constructor
        · intro h; nlinarith
        · intro h; nlinarith
      have hIffEq1 : (∑ i : Fin K'.n, z i * h' i) = (if b then c₁ + δ else c₁ - δ) ↔
          cut2cwTauExt h' c₁ δ C'₂ z = 1 := by
        have hTarget : (if b then c₁ + δ else c₁ - δ) - c₁ = sgn_b * δ := by
          cases b <;> simp [sgn_b] <;> ring
        constructor
        · intro hEq
          have hSub : (∑ i : Fin K'.n, z i * h' i) - c₁ = sgn_b * δ := by rw [hEq, hTarget]
          rw [hHeightId] at hSub
          cases b <;> simp [sgn_b] at hSub <;> nlinarith
        · intro hTau1
          have hSub : (∑ i : Fin K'.n, z i * h' i) - c₁ = (if b then c₁ + δ else c₁ - δ) - c₁ := by
            rw [hHeightId, hTau1, mul_one, hTarget]
          linarith
      have hIffZero : cut2cwTauExt h' c₁ δ C'₂ z = 0 ↔ ∀ w : Fin K'.n, w ∉ C'₂ → z w = 0 := by
        unfold cut2cwTauExt
        rw [Finset.sum_eq_zero_iff_of_nonneg hTermNonneg]
        constructor
        · intro hAll w hw_notC
          by_cases hwt : w ∈ zhTetFinset t
          · have hw_sdiff : w ∈ Finset.univ \ C'₂ :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw_notC⟩
            have hmul0 := hAll w hw_sdiff
            have hb3 := hBound3 w (Finset.mem_sdiff.mpr ⟨hwt, hw_notC⟩)
            have hpos_div : 0 < |h' w - c₁| / δ := div_pos (by linarith) hδ_pos
            rcases mul_eq_zero.mp hmul0 with hzw | hdiv0
            · exact hzw
            · linarith
          · exact hz_supp w hwt
        · intro hAll w hw
          rw [hAll w (Finset.mem_sdiff.mp hw).2, zero_mul]
      have hSumLe : ∑ w ∈ Finset.univ \ C'₂, z w ≤ cut2cwTauExt h' c₁ δ C'₂ z := by
        unfold cut2cwTauExt
        refine Finset.sum_le_sum fun w hw => ?_
        have hw_notC : w ∉ C'₂ := (Finset.mem_sdiff.mp hw).2
        by_cases hwt : w ∈ zhTetFinset t
        · have hb3 := hBound3 w (Finset.mem_sdiff.mpr ⟨hwt, hw_notC⟩)
          have hge1 : 1 ≤ |h' w - c₁| / δ := by
            rw [le_div_iff₀ hδ_pos]; linarith
          nlinarith [hz_nn w]
        · rw [hz_supp w hwt, zero_mul]
      exact ⟨hTau_nn, hIffLe1, hIffEq1, hIffZero, hSumLe⟩
    have hUpgradeSide : ∀ t ∈ K'.tets, v_u ∈ zhTetFinset t →
        (∃ z_b ∈ zhTetFinset t \ C'₂, cut2cSidePred h' c₁ b z_b) →
        ∀ w ∈ zhTetFinset t \ C'₂, cut2cSidePred h' c₁ b w := by
      intro t ht hvu_t ⟨z_b, hzb_mem, hzb_side⟩ w hw
      have hne : (zhTetFinset t ∩ C'₂).Nonempty := ⟨v_u, Finset.mem_inter.mpr ⟨hvu_t, hv_u_C2⟩⟩
      obtain ⟨_, hNoMix⟩ := hActive t ht hne
      rcases hNoMix with hAllLt | hAllGt
      · cases b
        · exact hAllLt w hw
        · dsimp [cut2cSidePred] at hzb_side
          linarith [hAllLt z_b hzb_mem]
      · cases b
        · dsimp [cut2cSidePred] at hzb_side
          linarith [hAllGt z_b hzb_mem]
        · exact hAllGt w hw
    have hFlagOnTet : ∀ t ∈ K'.tets, v_u ∈ zhTetFinset t →
        (∀ w ∈ zhTetFinset t \ C'₂, cut2cSidePred h' c₁ b w) →
        ∀ s : Finset (Fin K'.n), s ⊆ zhTetFinset t → v_u ∈ s →
          let p := cut2cFlagPt K'.n h' c₁ δ C'₂ s
          p ∈ zhSimplexCarrier K'.n (zhTetFinset t) ∧
          cut2cwTauExt h' c₁ δ C'₂ p ≤ 1 ∧
          ∀ u' : Fin N₂, p (vMap u') ≤ p v_u := by
      intro t ht hvu_t hSide s hs_sub hvu_s
      dsimp only
      have hne_inter : (zhTetFinset t ∩ C'₂).Nonempty :=
        ⟨v_u, Finset.mem_inter.mpr ⟨hvu_t, hv_u_C2⟩⟩
      obtain ⟨hBound3, _⟩ := hActive t ht hne_inter
      let sA := s ∩ C'₂
      let sB := s \ C'₂
      have hvu_sA : v_u ∈ sA := Finset.mem_inter.mpr ⟨hvu_s, hv_u_C2⟩
      have hsA_pos : 0 < sA.card := Finset.card_pos.mpr ⟨v_u, hvu_sA⟩
      have hs_pos : 0 < s.card := Finset.card_pos.mpr ⟨v_u, hvu_s⟩
      unfold cut2cFlagPt
      dsimp only
      change (let p := if sB.card = 0 then simpBarycenter K'.n s
        else ((sA.card : ℝ) * (sB.card : ℝ))⁻¹ • ∑ x ∈ sA, ∑ w ∈ sB, cut2cCrossPt K'.n h' c₁ δ x w
        p ∈ zhSimplexCarrier K'.n (zhTetFinset t) ∧
        cut2cwTauExt h' c₁ δ C'₂ p ≤ 1 ∧ ∀ u', p (vMap u') ≤ p v_u)
      split_ifs with hsB0
      · have hs_rpos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs_pos
        have hs_rne : (s.card : ℝ) ≠ 0 := ne_of_gt hs_rpos
        have hsB_empty : sB = ∅ := Finset.card_eq_zero.mp hsB0
        refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
        · intro i; dsimp [simpBarycenter]; split_ifs <;> positivity
        · dsimp [simpBarycenter]
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
            mul_one_div_cancel hs_rne]
        · intro i hi_not
          have hi_nots : i ∉ s := fun his => hi_not (hs_sub his)
          simp [simpBarycenter, hi_nots]
        · have hZeroOut : cut2cwTauExt h' c₁ δ C'₂ (simpBarycenter K'.n s) = 0 := by
            unfold cut2cwTauExt
            refine Finset.sum_eq_zero fun w hw => ?_
            have hw_notC : w ∉ C'₂ := (Finset.mem_sdiff.mp hw).2
            have hw_nots : w ∉ s := by
              intro hws
              have : w ∈ sB := Finset.mem_sdiff.mpr ⟨hws, hw_notC⟩
              rw [hsB_empty] at this
              exact Finset.notMem_empty w this
            simp [simpBarycenter, hw_nots]
          linarith
        · intro u'
          dsimp [simpBarycenter]
          rw [if_pos hvu_s]
          split_ifs <;> [exact le_rfl; positivity]
      · have hsB_pos : 0 < sB.card := Nat.pos_of_ne_zero hsB0
        let N_AB : ℝ := (sA.card : ℝ) * (sB.card : ℝ)
        have hNAB_pos : 0 < N_AB := mul_pos (Nat.cast_pos.mpr hsA_pos) (Nat.cast_pos.mpr hsB_pos)
        have hNAB_ne : N_AB ≠ 0 := ne_of_gt hNAB_pos
        have hCross : ∀ x ∈ sA, ∀ w ∈ sB,
            (∀ i, 0 ≤ cut2cCrossPt K'.n h' c₁ δ x w i) ∧
            (∑ i : Fin K'.n, cut2cCrossPt K'.n h' c₁ δ x w i = 1) ∧
            (∀ i, i ∉ zhTetFinset t → cut2cCrossPt K'.n h' c₁ δ x w i = 0) ∧
            cut2cwTauExt h' c₁ δ C'₂ (cut2cCrossPt K'.n h' c₁ δ x w) = 1 ∧
            0 ≤ 1 - δ / |h' w - c₁| := by
          intro x hx w hw
          have hw_tC : w ∈ zhTetFinset t \ C'₂ :=
            Finset.mem_sdiff.mpr ⟨hs_sub (Finset.mem_sdiff.mp hw).1, (Finset.mem_sdiff.mp hw).2⟩
          have hb3 : 3 * δ ≤ |h' w - c₁| := hBound3 w hw_tC
          have hAbsPos : 0 < |h' w - c₁| := by linarith
          have hAbsNe : |h' w - c₁| ≠ 0 := ne_of_gt hAbsPos
          let lam := δ / |h' w - c₁|
          have hlam0 : 0 ≤ lam := div_nonneg (le_of_lt hδ_pos) (le_of_lt hAbsPos)
          have hlam1 : lam ≤ 1 := by
            dsimp [lam]; rw [div_le_one hAbsPos]; linarith
          refine ⟨?_, ?_, ?_, ?_, by linarith⟩
          · intro i
            simp only [cut2cCrossPt, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
            split_ifs <;> linarith
          · simp only [cut2cCrossPt, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
              Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ,
              ↓reduceIte]
            ring
          · intro i hi_not
            have hix : i ≠ x := fun h => hi_not (h ▸ hs_sub (Finset.mem_inter.mp hx).1)
            have hiw : i ≠ w := fun h => hi_not (h ▸ hs_sub (Finset.mem_sdiff.mp hw).1)
            simp [cut2cCrossPt, hix, hiw]
          · unfold cut2cwTauExt
            have hx_not : x ∉ Finset.univ \ C'₂ := by
              simp [(Finset.mem_inter.mp hx).2]
            have hw_in : w ∈ Finset.univ \ C'₂ :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, (Finset.mem_sdiff.mp hw).2⟩
            have hSumEq : ∑ y ∈ Finset.univ \ C'₂,
                cut2cCrossPt K'.n h' c₁ δ x w y * (|h' y - c₁| / δ) =
                ∑ y ∈ Finset.univ \ C'₂,
                  if y = w then (δ / |h' w - c₁|) * (|h' w - c₁| / δ) else 0 := by
              refine Finset.sum_congr rfl fun y hy => ?_
              have hyx : y ≠ x := fun h => hx_not (h ▸ hy)
              simp only [cut2cCrossPt, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
                if_neg hyx, mul_zero, zero_add]
              by_cases hyw : y = w
              · subst hyw; simp
              · simp [hyw]
            rw [hSumEq, Finset.sum_ite_eq' _ _]
            rw [if_pos hw_in]
            field_simp [hAbsNe, hδ_ne]
        let S_sum := ∑ x ∈ sA, ∑ w ∈ sB, cut2cCrossPt K'.n h' c₁ δ x w
        refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
        · intro i
          simp only [Pi.smul_apply, smul_eq_mul]
          refine mul_nonneg (inv_nonneg.mpr (le_of_lt hNAB_pos)) ?_
          simp only [Finset.sum_apply]
          exact Finset.sum_nonneg fun x hx => Finset.sum_nonneg fun w hw => (hCross x hx w hw).1 i
        · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
          have hSumS : ∑ i : Fin K'.n, S_sum i = N_AB := by
            simp only [S_sum, Finset.sum_apply]
            rw [Finset.sum_comm]
            trans (∑ x ∈ sA, ∑ w ∈ sB, (1 : ℝ))
            · refine Finset.sum_congr rfl fun x hx => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun w hw => (hCross x hx w hw).2.1
            · simp [N_AB]
          rw [hSumS, inv_mul_cancel₀ hNAB_ne]
        · intro i hi_not
          simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
          have h0 : (∑ x ∈ sA, ∑ w ∈ sB, cut2cCrossPt K'.n h' c₁ δ x w i) = 0 :=
            Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun w hw => (hCross x hx w hw).2.2.1 i hi_not
          rw [h0, mul_zero]
        · have hTau1 : cut2cwTauExt h' c₁ δ C'₂ (N_AB⁻¹ • S_sum) = 1 := by
            unfold cut2cwTauExt
            simp only [Pi.smul_apply, smul_eq_mul, S_sum, Finset.sum_apply, mul_assoc,
              ← Finset.mul_sum]
            have hInner : (∑ y ∈ Finset.univ \ C'₂,
                (∑ x ∈ sA, ∑ w ∈ sB, cut2cCrossPt K'.n h' c₁ δ x w y) * (|h' y - c₁| / δ)) = N_AB := by
              trans (∑ x ∈ sA, ∑ w ∈ sB, cut2cwTauExt h' c₁ δ C'₂ (cut2cCrossPt K'.n h' c₁ δ x w))
              · unfold cut2cwTauExt
                simp only [Finset.sum_mul]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
              · trans (∑ x ∈ sA, ∑ w ∈ sB, (1 : ℝ))
                · exact Finset.sum_congr rfl fun x hx =>
                    Finset.sum_congr rfl fun w hw => (hCross x hx w hw).2.2.2.1
                · simp [N_AB]
            rw [hInner, inv_mul_cancel₀ hNAB_ne]
          linarith
        · intro u'
          have hyC2 : ∀ y ∈ C'₂, S_sum y =
              if y ∈ sA then ∑ w ∈ sB, (1 - δ / |h' w - c₁|) else 0 := by
            intro y hy
            simp only [S_sum, Finset.sum_apply]
            have hEach : ∀ x ∈ sA, (∑ w ∈ sB, cut2cCrossPt K'.n h' c₁ δ x w y) =
                if y = x then ∑ w ∈ sB, (1 - δ / |h' w - c₁|) else 0 := by
              intro x hx
              by_cases hyx : y = x
              · subst hyx
                rw [if_pos rfl]
                refine Finset.sum_congr rfl fun w hw => ?_
                have hyw : y ≠ w := fun h => (Finset.mem_sdiff.mp hw).2 (h ▸ hy)
                simp [cut2cCrossPt, hyw]
              · rw [if_neg hyx]
                refine Finset.sum_eq_zero fun w hw => ?_
                have hyw : y ≠ w := fun h => (Finset.mem_sdiff.mp hw).2 (h ▸ hy)
                simp [cut2cCrossPt, hyx, hyw]
            rw [Finset.sum_congr rfl hEach, Finset.sum_ite_eq]
          have hSum1ml_nn : 0 ≤ ∑ w ∈ sB, (1 - δ / |h' w - c₁|) :=
            Finset.sum_nonneg fun w hw => (hCross v_u hvu_sA w hw).2.2.2.2
          change N_AB⁻¹ * S_sum (vMap u') ≤ N_AB⁻¹ * S_sum v_u
          rw [hyC2 (vMap u') (Finset.mem_image_of_mem vMap (Finset.mem_univ u')),
              hyC2 v_u hv_u_C2, if_pos hvu_sA]
          split_ifs
          · exact le_rfl
          · rw [mul_zero]
            exact mul_nonneg (inv_nonneg.mpr (le_of_lt hNAB_pos)) hSum1ml_nn
    have hConv4Flag : ∀ t ∈ K'.tets, v_u ∈ zhTetFinset t →
        (∀ w ∈ zhTetFinset t \ C'₂, cut2cSidePred h' c₁ b w) →
        ∀ s : Fin 4 → Finset (Fin K'.n),
        (∀ j : Fin 4, s j ⊆ zhTetFinset t ∧ v_u ∈ s j) →
        ∀ μ : Fin 4 → ℝ, (∀ j : Fin 4, 0 ≤ μ j) → (∑ j : Fin 4, μ j = 1) →
          ∑ j : Fin 4, μ j • cut2cFlagPt K'.n h' c₁ δ C'₂ (s j) ∈
            cut2cLocalHalfCupSet K' h' c₁ δ vMap u b := by
      intro t ht hvu_t hSide s hs μ hμ_nn hμ_sum
      let p := fun j => cut2cFlagPt K'.n h' c₁ δ C'₂ (s j)
      let z := ∑ j : Fin 4, μ j • p j
      have hp : ∀ j : Fin 4,
          p j ∈ zhSimplexCarrier K'.n (zhTetFinset t) ∧
          cut2cwTauExt h' c₁ δ C'₂ (p j) ≤ 1 ∧
          ∀ u' : Fin N₂, p j (vMap u') ≤ p j v_u :=
        fun j => hFlagOnTet t ht hvu_t hSide (s j) (hs j).1 (hs j).2
      have hz_carr : z ∈ zhSimplexCarrier K'.n (zhTetFinset t) := by
        refine ⟨?_, ?_, ?_⟩
        · intro i
          simp only [z, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          exact Finset.sum_nonneg fun j _ => mul_nonneg (hμ_nn j) ((hp j).1.1 i)
        · simp only [z, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_comm]
          trans (∑ j : Fin 4, μ j * 1)
          · refine Finset.sum_congr rfl fun j _ => ?_
            rw [← Finset.mul_sum, (hp j).1.2.1]
          · simpa using hμ_sum
        · intro i hi_not
          simp only [z, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          exact Finset.sum_eq_zero fun j _ => by rw [(hp j).1.2.2 i hi_not, mul_zero]
      have hz_tau : cut2cwTauExt h' c₁ δ C'₂ z ≤ 1 := by
        have hLin : cut2cwTauExt h' c₁ δ C'₂ z =
            ∑ j : Fin 4, μ j * cut2cwTauExt h' c₁ δ C'₂ (p j) := by
          unfold cut2cwTauExt
          simp only [z, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun w _ => by ring
        rw [hLin]
        calc ∑ j : Fin 4, μ j * cut2cwTauExt h' c₁ δ C'₂ (p j)
            ≤ ∑ j : Fin 4, μ j * 1 :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hp j).2.1 (hμ_nn j)
          _ = 1 := by simpa using hμ_sum
      have hz_dom : ∀ u' : Fin N₂, z (vMap u') ≤ z v_u := by
        intro u'
        simp only [z, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ((hp j).2.2 u') (hμ_nn j)
      refine ⟨t, ht, hvu_t, hSide, hz_carr, ?_, hz_dom⟩
      exact (hPartA t ht hvu_t hSide z hz_carr).2.1.mpr hz_tau
    have hBaryEqFlag : ∀ s : Finset (Fin K'.n), s ⊆ C'₂ →
        simpBarycenter K'.n s = cut2cFlagPt K'.n h' c₁ δ C'₂ s := by
      intro s hs
      have hsdiff : (s \ C'₂).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.sdiff_eq_empty_iff_subset.mpr hs)
      unfold cut2cFlagPt
      dsimp only
      rw [if_pos hsdiff]
    obtain ⟨hTetFrom3, hSub4_all, _, _, _, _, hCyc3⟩ := @finset_tet_helpers K'.n
    have hSub23 : ∀ a b c : Fin K'.n, ({a, b} : Finset (Fin K'.n)) ⊆ {a, b, c} :=
      fun a b c => (hSub4_all a b c a).1
    have hSub4 : ∀ (a b c d : Fin K'.n),
        ({a, b} : Finset (Fin K'.n)) ⊆ {a, b, c, d} ∧
        ({a, b} : Finset (Fin K'.n)) ⊆ {a, c, b, d} ∧
        ({a, b, c} : Finset (Fin K'.n)) ⊆ {a, b, c, d} ∧
        ({a, b, c} : Finset (Fin K'.n)) ⊆ {a, c, b, d} ∧
        ({a, b, d} : Finset (Fin K'.n)) ⊆ {a, b, c, d} ∧
        ({a, b, d} : Finset (Fin K'.n)) ⊆ {a, c, b, d} :=
      fun a b c d => (hSub4_all a b c d).2
    have hTriEdges : ∀ {a b_v c : Fin N₂} {τ : CombTri N₂},
        (a, b_v, c) ∈ [(τ.1, τ.2.1, τ.2.2), (τ.2.1, τ.2.2, τ.1), (τ.2.2, τ.1, τ.2.1)] →
        (a, b_v) ∈ [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)] ∧
        (c, a) ∈ [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)] ∧
        ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n)) = {vMap a, vMap b_v, vMap c} := by
      intro a b_v c τ hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact ⟨by simp, by simp, rfl⟩
      · exact ⟨by simp, by simp, ((hCyc3 _ _ _).1).symm⟩
      · exact ⟨by simp, by simp, ((hCyc3 _ _ _).2).symm⟩
    have hPartB : ∀ rec ∈ wallRecs, ∀ μ : Fin 4 → ℝ,
        (∀ j : Fin 4, 0 ≤ μ j) → (∑ j : Fin 4, μ j = 1) →
          ∑ j : Fin 4, μ j • rec.2 j ∈ cut2cLocalHalfCupSet K' h' c₁ δ vMap u b := by
      intro rec hrec μ hμ_nn hμ_sum
      suffices hExTet : ∃ (t_rec : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n)
          (s : Fin 4 → Finset (Fin K'.n)),
          t_rec ∈ K'.tets ∧ v_u ∈ zhTetFinset t_rec ∧
          (∀ w ∈ zhTetFinset t_rec \ C'₂, cut2cSidePred h' c₁ b w) ∧
          (∀ j : Fin 4, s j ⊆ zhTetFinset t_rec ∧ v_u ∈ s j) ∧
          rec.2 = fun j => cut2cFlagPt K'.n h' c₁ δ C'₂ (s j) by
        obtain ⟨t_rec, s, ht_rec, hvu_t, hSide_t, hs_sub, hrec2⟩ := hExTet
        rw [hrec2]
        exact hConv4Flag t_rec ht_rec hvu_t hSide_t s hs_sub μ hμ_nn hμ_sum
      obtain ⟨i, hRecCases⟩ := cut2cwWallRecords_mem_snd h' c₁ δ C'₂ v_u p₀ vMap us Q
        mBotZOf tChainInt wChainInt tChainBdry wChainBdry isInt rec hrec
      dsimp only at hRecCases
      have hk3 : 3 ≤ us.length := hus3
      let prev := (i.val + us.length - 1) % us.length
      let next := (i.val + 1) % us.length
      have hprev_lt : prev < us.length := Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)
      have hnext_lt : next < us.length := Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)
      let v := us[i.val]'i.isLt
      let v_v := vMap v
      have hvu_sub : ({v_u} : Finset (Fin K'.n)) ⊆ C'₂ :=
        Finset.singleton_subset_iff.mpr hv_u_C2
      have hbe_sub : ({v_u, v_v} : Finset (Fin K'.n)) ⊆ C'₂ := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hv_u_C2
        · exact Finset.mem_image_of_mem vMap (Finset.mem_univ v)
      have hPrevTri : (isInt = true ∨ 0 < i.val) →
          ∃ τ_R ∈ tris₂,
            (v, u) ∈ [(τ_R.1, τ_R.2.1), (τ_R.2.1, τ_R.2.2), (τ_R.2.2, τ_R.1)] ∧
            ({vMap τ_R.1, vMap τ_R.2.1, vMap τ_R.2.2} : Finset (Fin K'.n)) =
              {v_u, vMap (us[prev]'hprev_lt), v_v} := by
        intro hcondR
        let p_idx : Fin us.length := ⟨prev, hprev_lt⟩
        have hp_act : isInt = true ∨ p_idx.val + 1 < us.length := by
          rcases hcondR with hInt | hi_pos
          · exact Or.inl hInt
          · right
            have hprev_eq : prev = i.val - 1 := by
              dsimp [prev]
              have : i.val + us.length - 1 = (i.val - 1) + us.length := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            dsimp [p_idx]; omega
        have hp_next : (p_idx.val + 1) % us.length = i.val := by
          dsimp [p_idx, prev]
          by_cases hi0 : i.val = 0
          · simp [hi0, Nat.mod_eq_of_lt (by omega : us.length - 1 < us.length),
              show us.length - 1 + 1 = us.length from by omega]
          · have : i.val + us.length - 1 = (i.val - 1) + us.length := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 1 < us.length),
              show i.val - 1 + 1 = i.val from by omega, Nat.mod_eq_of_lt i.isLt]
        obtain ⟨τ_R, hτ_mem, hτ_cyc⟩ := hFanTri p_idx hp_act
        have hτ_cyc' : (u, us[prev]'hprev_lt, v) ∈
            [(τ_R.1, τ_R.2.1, τ_R.2.2), (τ_R.2.1, τ_R.2.2, τ_R.1), (τ_R.2.2, τ_R.1, τ_R.2.1)] := by
          have heq3 : (u, us[p_idx.val]'p_idx.isLt,
              us[(p_idx.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt p_idx.isLt))) =
              (u, us[prev]'hprev_lt, v) := by
            refine Prod.ext rfl (Prod.ext rfl ?_)
            simp [v, hp_next]
          rwa [heq3] at hτ_cyc
        obtain ⟨_, hvu_edge, hset⟩ := hTriEdges hτ_cyc'
        exact ⟨τ_R, hτ_mem, hvu_edge, hset⟩
      have hNextTri : (isInt = true ∨ i.val + 1 < us.length) →
          ∃ τ_L ∈ tris₂,
            (u, v) ∈ [(τ_L.1, τ_L.2.1), (τ_L.2.1, τ_L.2.2), (τ_L.2.2, τ_L.1)] ∧
            ({vMap τ_L.1, vMap τ_L.2.1, vMap τ_L.2.2} : Finset (Fin K'.n)) =
              {v_u, v_v, vMap (us[next]'hnext_lt)} := by
        intro hcondL
        obtain ⟨τ_L, hτ_mem, hτ_cyc⟩ := hFanTri i hcondL
        obtain ⟨huv_edge, _, hset⟩ := hTriEdges hτ_cyc
        exact ⟨τ_L, hτ_mem, huv_edge, hset⟩
      have hIntChainTet : ∀ (hC : IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p
          vMap u v b (tChainInt v) (wChainInt v)) (a : ℕ) (ha : a < (tChainInt v).length),
          let t_a := (tChainInt v)[a]'ha
          t_a ∈ K'.tets ∧ v_u ∈ zhTetFinset t_a ∧
          ∀ w ∈ zhTetFinset t_a \ C'₂, cut2cSidePred h' c₁ b w := by
        intro hC a ha
        dsimp only
        obtain ⟨ht_mem, he_sub, hz_ex⟩ := (hC.2.2.2.2.2.2.2.2.1 ((tChainInt v)[a]'ha)).mpr
          (List.getElem_mem ha)
        have hvu_ta : v_u ∈ zhTetFinset ((tChainInt v)[a]'ha) := he_sub (Finset.mem_insert_self _ _)
        exact ⟨ht_mem, hvu_ta, hUpgradeSide _ ht_mem hvu_ta hz_ex⟩
      have hBdryChainTet : ∀ (hC : IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂
          vMap u v b (tChainBdry v) (wChainBdry v)) (a : ℕ) (ha : a < (tChainBdry v).length),
          let t_a := (tChainBdry v)[a]'ha
          t_a ∈ K'.tets ∧ v_u ∈ zhTetFinset t_a ∧
          ∀ w ∈ zhTetFinset t_a \ C'₂, cut2cSidePred h' c₁ b w := by
        intro hC a ha
        dsimp only
        obtain ⟨ht_mem, he_sub, hz_ex⟩ := (hC.2.2.2.2.2.1 ((tChainBdry v)[a]'ha)).mpr
          (List.getElem_mem ha)
        have hvu_ta : v_u ∈ zhTetFinset ((tChainBdry v)[a]'ha) := he_sub (Finset.mem_insert_self _ _)
        exact ⟨ht_mem, hvu_ta, hUpgradeSide _ ht_mem hvu_ta hz_ex⟩
      rcases hRecCases with ⟨hcondR, rim_R_var, hrimR_eq, hInR⟩ | ⟨hcondL, rim_L_var, hrimL_eq, hInL⟩
      · obtain ⟨τ_R, hτR_mem, hτR_edge, hτR_set⟩ := hPrevTri hcondR
        let y_R := us[prev]'hprev_lt
        have hbfR_sub : ({v_u, v_v, vMap y_R} : Finset (Fin K'.n)) ⊆ C'₂ := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact hv_u_C2
          · exact Finset.mem_image_of_mem vMap (Finset.mem_univ v)
          · exact Finset.mem_image_of_mem vMap (Finset.mem_univ y_R)
        by_cases hBdryR : isInt = false ∧ i.val = us.length - 1
        · rw [if_pos hBdryR] at hrimR_eq
          subst hrimR_eq
          have hu_bdry : u ∈ cyc₂_m ∨ u ∈ cyc₂_p :=
            Classical.byContradiction fun h =>
              of_decide_eq_false hBdryR.1 ⟨fun hm => h (Or.inl hm), fun hp => h (Or.inr hp)⟩
          have hL_lt : us.length - 1 < us.length := by omega
          have hv_eq : v = us[us.length - 1]'hL_lt := by simp [v, hBdryR.2]
          have hCB : IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u v b
              (tChainBdry v) (wChainBdry v) := by
            rw [hv_eq]; exact (hChains.2 hu_bdry).2.2 hL_lt
          have hm1 : 1 ≤ (tChainBdry v).length := hCB.1
          have hmw : (wChainBdry v).length = (tChainBdry v).length := hCB.2.1
          obtain ⟨hbrim_len, hbrim_get⟩ :=
            bdryEdgeRimSimps_props v_u v_v (tChainBdry v) (wChainBdry v) hmw
          have hbrim_pos : 0 < (cut2cBdryEdgeRimSimps v_u v_v (tChainBdry v) (wChainBdry v)).length := by
            omega
          have hLastTet : zhTetFinset ((tChainBdry v)[(tChainBdry v).length - 1]'(by omega)) =
              {v_u, v_v, vMap y_R, (wChainBdry v)[(wChainBdry v).length - 1]'(by omega)} := by
            have h1 := hCB.2.2.2.2.2.2.2.2 τ_R hτR_mem (Or.inr hτR_edge) (by omega) (by omega)
            exact h1.trans (hTetFrom3 _ _ _ _ _ _ _ hτR_set).2
          have hLastBrim :
              (cut2cBdryEdgeRimSimps v_u v_v (tChainBdry v) (wChainBdry v)).getLastD
                {v_u, v_v, vMap y_R} =
                zhTetFinset ((tChainBdry v)[(tChainBdry v).length - 1]'(by omega)) := by
            rw [getLastD_eq_getElem _ _ hbrim_pos]
            have hidx : (cut2cBdryEdgeRimSimps v_u v_v (tChainBdry v) (wChainBdry v)).length - 1 =
                2 * ((wChainBdry v).length - 1) + 1 := by omega
            have hg := (hbrim_get ((wChainBdry v).length - 1) (by omega)).2
            have ht_idx : (wChainBdry v).length - 1 = (tChainBdry v).length - 1 := by omega
            simpa [hidx, ht_idx] using hg
          rcases hInR with hBase | ⟨r, hr_bound, hRim⟩
          · let t_end := (tChainBdry v)[(tChainBdry v).length - 1]'(by omega)
            obtain ⟨ht_mem, hvu_t, hSide_t⟩ := hBdryChainTet hCB ((tChainBdry v).length - 1) (by omega)
            refine ⟨t_end, ![{v_u}, {v_u, v_v}, {v_u, v_v, vMap y_R}, zhTetFinset t_end],
              ht_mem, hvu_t, hSide_t, ?_, ?_⟩
            · intro j; fin_cases j
              · exact ⟨Finset.singleton_subset_iff.mpr hvu_t, Finset.mem_singleton_self _⟩
              · refine ⟨?_, Finset.mem_insert_self _ _⟩
                rw [show zhTetFinset t_end = _ from hLastTet]; exact (hSub4 _ _ _ _).1
              · refine ⟨?_, Finset.mem_insert_self _ _⟩
                rw [show zhTetFinset t_end = _ from hLastTet]; exact (hSub4 _ _ _ _).2.2.1
              · exact ⟨Finset.Subset.rfl, hvu_t⟩
            · rw [hBase]
              ext j idx; fin_cases j
              · simp [v_u, hBaryEqFlag {v_u} hvu_sub]
              · simp [v_u, v_v, v, hBaryEqFlag {v_u, v_v} hbe_sub]
              · simp [v_u, v_v, v, y_R, prev, hBaryEqFlag {v_u, v_v, vMap y_R} hbfR_sub]
              · simpa [t_end, v_u, v_v, v, y_R, prev] using
                  congrArg (fun s => cut2cFlagPt K'.n h' c₁ δ C'₂ s idx) hLastBrim
          · have hr_lt : r < 2 * (wChainBdry v).length - 1 := by
              dsimp only [v_u, v_v, v] at hbrim_len hr_bound ⊢; omega
            let a := r / 2
            have ha_w : a < (wChainBdry v).length := by omega
            have ha_t : a < (tChainBdry v).length := by omega
            let t_a := (tChainBdry v)[a]'ha_t
            obtain ⟨ht_mem, hvu_t, hSide_t⟩ := hBdryChainTet hCB a ha_t
            have hTetA : ({v_u, v_v, (wChainBdry v)[a]'ha_w} : Finset (Fin K'.n)) ⊆ zhTetFinset t_a := by
              by_cases ha1 : a + 1 < (wChainBdry v).length
              · have heq := hCB.2.2.2.2.2.2.2.1 a ha1 ha_t
                rw [show zhTetFinset t_a = _ from heq]; exact (hSub4 _ _ _ _).2.2.1
              · have ha_last : a = (tChainBdry v).length - 1 := by omega
                have ha_wlast : a = (wChainBdry v).length - 1 := by omega
                have hxeq : zhTetFinset t_a = {v_u, v_v, vMap y_R, (wChainBdry v)[a]'ha_w} := by
                  have ht_eq : zhTetFinset t_a =
                      zhTetFinset ((tChainBdry v)[(tChainBdry v).length - 1]'(by omega)) := by
                    simp [t_a, ha_last]
                  have hw_eq : (wChainBdry v)[(wChainBdry v).length - 1]'(by omega) =
                      (wChainBdry v)[a]'ha_w := by
                    simp [ha_wlast]
                  rw [ht_eq, hLastTet, hw_eq]
                rw [hxeq]; exact (hSub4 _ _ _ _).2.2.2.2.1
            let s0 := (cut2cBdryEdgeRimSimps v_u v_v (tChainBdry v) (wChainBdry v))[r]'(by omega)
            let s1 := (cut2cBdryEdgeRimSimps v_u v_v (tChainBdry v) (wChainBdry v))[r + 1]'(by omega)
            have hs01 : (s0 ⊆ zhTetFinset t_a ∧ v_u ∈ s0) ∧ (s1 ⊆ zhTetFinset t_a ∧ v_u ∈ s1) := by
              by_cases hpar : r % 2 = 0
              · have hr0 : r = 2 * a := by omega
                have hr1 : r + 1 = 2 * a + 1 := by omega
                have hs0_eq : s0 = {v_u, v_v, (wChainBdry v)[a]'ha_w} := by
                  simpa [s0, hr0] using (hbrim_get a ha_w).1
                have hs1_eq : s1 = zhTetFinset t_a := by
                  simpa [s1, hr1, t_a] using (hbrim_get a ha_w).2
                rw [hs0_eq, hs1_eq]
                exact ⟨⟨hTetA, Finset.mem_insert_self _ _⟩, ⟨Finset.Subset.rfl, hvu_t⟩⟩
              · have hr0 : r = 2 * a + 1 := by omega
                have ha1_lt : a + 1 < (wChainBdry v).length := by omega
                have hr1 : r + 1 = 2 * (a + 1) := by omega
                have hs0_eq : s0 = zhTetFinset t_a := by
                  simpa [s0, hr0, t_a] using (hbrim_get a ha_w).2
                have hs1_eq : s1 = {v_u, v_v, (wChainBdry v)[a + 1]'ha1_lt} := by
                  simpa [s1, hr1] using (hbrim_get (a + 1) ha1_lt).1
                have heqA := hCB.2.2.2.2.2.2.2.1 a ha1_lt ha_t
                rw [hs0_eq, hs1_eq]
                refine ⟨⟨Finset.Subset.rfl, hvu_t⟩, ⟨?_, Finset.mem_insert_self _ _⟩⟩
                rw [show zhTetFinset t_a = _ from heqA]; exact (hSub4 _ _ _ _).2.2.2.2.1
            refine ⟨t_a, ![{v_u}, {v_u, v_v}, s1, s0], ht_mem, hvu_t, hSide_t, ?_, ?_⟩
            · intro j; fin_cases j
              · exact ⟨Finset.singleton_subset_iff.mpr hvu_t, Finset.mem_singleton_self _⟩
              · exact ⟨Finset.Subset.trans (hSub23 _ _ _) hTetA, Finset.mem_insert_self _ _⟩
              · exact hs01.2
              · exact hs01.1
            · rw [hRim]
              ext j idx; fin_cases j
              · simp [v_u, hBaryEqFlag {v_u} hvu_sub]
              · simp [v_u, v_v, v, hBaryEqFlag {v_u, v_v} hbe_sub]
              · rfl
              · rfl
        · rw [if_neg hBdryR] at hrimR_eq
          subst hrimR_eq
          have hCI : IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u v b
              (tChainInt v) (wChainInt v) := by
            by_cases hIntB : isInt = true
            · exact hChains.1 (of_decide_eq_true hIntB) v (List.getElem_mem i.isLt)
            · have hisF : isInt = false := Bool.eq_false_iff.mpr hIntB
              have hu_bdry : u ∈ cyc₂_m ∨ u ∈ cyc₂_p :=
                Classical.byContradiction fun h =>
                  of_decide_eq_false hisF ⟨fun hm => h (Or.inl hm), fun hp => h (Or.inr hp)⟩
              have hi_ne0 : i.val ≠ 0 := by
                rcases hcondR with hT | hpos
                · rw [hisF] at hT; cases hT
                · omega
              have hi_neL : i.val ≠ us.length - 1 := fun hEq => hBdryR ⟨hisF, hEq⟩
              exact (hChains.2 hu_bdry).1 i hi_ne0 hi_neL
          have htC_len2 : 2 ≤ (tChainInt v).length := hCI.2.2.2.1
          have hmw : (wChainInt v).length + 1 = (tChainInt v).length := hCI.2.2.2.2.1
          have hm1 : 1 ≤ (wChainInt v).length := by omega
          have hNextEx : isInt = true ∨ i.val + 1 < us.length := by
            by_cases hIntB : isInt = true
            · exact Or.inl hIntB
            · have hisF : isInt = false := Bool.eq_false_iff.mpr hIntB
              have hi_neL : i.val ≠ us.length - 1 := fun hEq => hBdryR ⟨hisF, hEq⟩
              exact Or.inr (by have := i.isLt; omega)
          obtain ⟨τ_L, hτL_mem, hτL_edge, hτL_set⟩ := hNextTri hNextEx
          obtain ⟨hfull_len, hfull_ev, hfull_od⟩ :=
            intEdgeRimSimps_props v_u v_v (tChainInt v) (wChainInt v) hmw
          let full := cut2cIntEdgeRimSimps v_u v_v (tChainInt v) (wChainInt v)
          let rim_R := (full.take ((wChainInt v).length + 1)).reverse
          have hrimR_len : rim_R.length = (wChainInt v).length + 1 := by
            dsimp [rim_R, full]; rw [List.length_reverse, List.length_take_of_le (by omega)]
          have hrimR_get : ∀ (j : ℕ) (hj : j < (wChainInt v).length + 1),
              rim_R[j]'(by omega) = full[(wChainInt v).length - j]'(by dsimp [full]; omega) := by
            intro j hj
            dsimp [rim_R]
            rw [List.getElem_reverse]
            have hlen_tk : (full.take ((wChainInt v).length + 1)).length =
                (wChainInt v).length + 1 := by
              dsimp [full]; exact List.length_take_of_le (by omega)
            simp [hlen_tk, show (wChainInt v).length + 1 - 1 - j = (wChainInt v).length - j from by omega]
          have hTet0 : zhTetFinset ((tChainInt v)[0]'(by omega)) =
              {v_u, v_v, vMap y_R, (wChainInt v)[0]'(by omega)} := by
            have h0 := hCI.2.2.2.2.2.2.2.2.2.1 τ_R hτR_mem hτR_edge (by omega) (by omega)
            exact h0.trans (hTetFrom3 _ _ _ _ _ _ _ hτR_set).2
          have hTetM : zhTetFinset ((tChainInt v)[(wChainInt v).length]'(by omega)) =
              {v_u, v_v, vMap (us[next]'hnext_lt), (wChainInt v)[(wChainInt v).length - 1]'(by omega)} := by
            have hL := hCI.2.2.2.2.2.2.2.2.2.2.2 τ_L hτL_mem hτL_edge (by omega) (by omega)
            have ht_idx : (tChainInt v).length - 1 = (wChainInt v).length := by omega
            simp only [ht_idx] at hL
            exact hL.trans (hTetFrom3 _ _ _ _ _ _ _ hτL_set).1
          have hLastRimR : rim_R.getLastD {v_u, v_v, vMap y_R} =
              zhTetFinset ((tChainInt v)[0]'(by omega)) := by
            rw [getLastD_eq_getElem rim_R _ (by omega)]
            have hg := hrimR_get (wChainInt v).length (by omega)
            have hsub0 : full[(wChainInt v).length - (wChainInt v).length]'(by dsimp [full]; omega) =
                (cut2cIntEdgeRimSimps v_u v_v (tChainInt v) (wChainInt v))[2 * 0]'(by omega) := by
              dsimp [full]; simp
            have h0_ev := hfull_ev 0 (by omega)
            simpa [hrimR_len] using hg.trans (hsub0.trans h0_ev)
          rcases hInR with hBase | ⟨r, hr_bound, hRim⟩
          · let t_0 := (tChainInt v)[0]'(by omega)
            obtain ⟨ht_mem, hvu_t, hSide_t⟩ := hIntChainTet hCI 0 (by omega)
            refine ⟨t_0, ![{v_u}, {v_u, v_v}, {v_u, v_v, vMap y_R}, zhTetFinset t_0],
              ht_mem, hvu_t, hSide_t, ?_, ?_⟩
            · intro j; fin_cases j
              · exact ⟨Finset.singleton_subset_iff.mpr hvu_t, Finset.mem_singleton_self _⟩
              · refine ⟨?_, Finset.mem_insert_self _ _⟩
                rw [show zhTetFinset t_0 = _ from hTet0]; exact (hSub4 _ _ _ _).1
              · refine ⟨?_, Finset.mem_insert_self _ _⟩
                rw [show zhTetFinset t_0 = _ from hTet0]; exact (hSub4 _ _ _ _).2.2.1
              · exact ⟨Finset.Subset.rfl, hvu_t⟩
            · rw [hBase]
              ext j idx; fin_cases j
              · simp [v_u, hBaryEqFlag {v_u} hvu_sub]
              · simp [v_u, v_v, v, hBaryEqFlag {v_u, v_v} hbe_sub]
              · simp [v_u, v_v, v, y_R, prev, hBaryEqFlag {v_u, v_v, vMap y_R} hbfR_sub]
              · simpa [t_0, rim_R, full, v_u, v_v, v, y_R, prev] using
                  congrArg (fun s => cut2cFlagPt K'.n h' c₁ δ C'₂ s idx) hLastRimR
          · have hr_lt : r < (wChainInt v).length := by
              change r + 1 < rim_R.length at hr_bound; omega
            let q := (wChainInt v).length - 1 - r
            have hq_lt : q < 2 * (wChainInt v).length := by omega
            have hs0_eq : rim_R[r]'(by omega) = full[q + 1]'(by dsimp [full]; omega) := by
              rw [hrimR_get r (by omega)]; congr 1; omega
            have hs1_eq : rim_R[r + 1]'(by omega) = full[q]'(by dsimp [full]; omega) := by
              rw [hrimR_get (r + 1) (by omega)]; congr 1; omega
            let d_idx := q / 2
            have hd_lt : d_idx < (wChainInt v).length := by omega
            by_cases hpar : q % 2 = 0
            · have hq0 : q = 2 * d_idx := by omega
              have hq1 : q + 1 = 2 * d_idx + 1 := by omega
              let t_d := (tChainInt v)[d_idx]'(by omega)
              obtain ⟨ht_mem, hvu_t, hSide_t⟩ := hIntChainTet hCI d_idx (by omega)
              have hSubTri : ({v_u, v_v, (wChainInt v)[d_idx]'hd_lt} : Finset (Fin K'.n)) ⊆
                  zhTetFinset t_d := by
                by_cases hd0 : d_idx = 0
                · have htd0 : zhTetFinset t_d = zhTetFinset ((tChainInt v)[0]'(by omega)) := by
                    simp [t_d, hd0]
                  have hw0 : (wChainInt v)[0]'(by omega) = (wChainInt v)[d_idx]'hd_lt := by
                    simp [hd0]
                  rw [htd0, hTet0, hw0]
                  exact (hSub4 _ _ _ _).2.2.2.2.1
                · have hc_lt : d_idx - 1 + 1 < (wChainInt v).length := by omega
                  have heq := hCI.2.2.2.2.2.2.2.2.2.2.1 (d_idx - 1) hc_lt (by omega)
                  have hidx : d_idx - 1 + 1 = d_idx := by omega
                  simp only [hidx] at heq
                  rw [show zhTetFinset t_d = _ from heq]
                  exact (hSub4 _ _ _ _).2.2.2.2.1
              refine ⟨t_d, ![{v_u}, {v_u, v_v}, zhTetFinset t_d, {v_u, v_v, (wChainInt v)[d_idx]'hd_lt}],
                ht_mem, hvu_t, hSide_t, ?_, ?_⟩
              · intro j; fin_cases j
                · exact ⟨Finset.singleton_subset_iff.mpr hvu_t, Finset.mem_singleton_self _⟩
                · exact ⟨Finset.Subset.trans (hSub23 _ _ _) hSubTri, Finset.mem_insert_self _ _⟩
                · exact ⟨Finset.Subset.rfl, hvu_t⟩
                · exact ⟨hSubTri, Finset.mem_insert_self _ _⟩
              · rw [hRim]
                have hf0 := hfull_ev d_idx (by omega)
                have hf1 := hfull_od d_idx hd_lt
                ext j idx; fin_cases j
                · simp [v_u, hBaryEqFlag {v_u} hvu_sub]
                · simp [v_u, v_v, v, hBaryEqFlag {v_u, v_v} hbe_sub]
                · simpa [rim_R, full, v_u, v_v, v, hq0, t_d] using
                    congrArg (fun s => cut2cFlagPt K'.n h' c₁ δ C'₂ s idx) (hs1_eq.trans (by simpa [hq0] using hf0))
                · simpa [rim_R, full, v_u, v_v, v, hq1] using
                    congrArg (fun s => cut2cFlagPt K'.n h' c₁ δ C'₂ s idx) (hs0_eq.trans (by simpa [hq1] using hf1))
            · have hq0 : q = 2 * d_idx + 1 := by omega
              have hq1 : q + 1 = 2 * (d_idx + 1) := by omega
              let t_d1 := (tChainInt v)[d_idx + 1]'(by omega)
              obtain ⟨ht_mem, hvu_t, hSide_t⟩ := hIntChainTet hCI (d_idx + 1) (by omega)
              have hSubTri : ({v_u, v_v, (wChainInt v)[d_idx]'hd_lt} : Finset (Fin K'.n)) ⊆
                  zhTetFinset t_d1 := by
                by_cases hd1 : d_idx + 1 < (wChainInt v).length
                · have heq := hCI.2.2.2.2.2.2.2.2.2.2.1 d_idx hd1 (by omega)
                  rw [show zhTetFinset t_d1 = _ from heq]; exact (hSub4 _ _ _ _).2.2.1
                · have hd_last : d_idx + 1 = (wChainInt v).length := by omega
                  have hd_m1 : d_idx = (wChainInt v).length - 1 := by omega
                  have heq : zhTetFinset t_d1 =
                      {v_u, v_v, vMap (us[next]'hnext_lt), (wChainInt v)[d_idx]'hd_lt} := by
                    have htd_m : zhTetFinset t_d1 =
                        zhTetFinset ((tChainInt v)[(wChainInt v).length]'(by omega)) := by
                      simp [t_d1, hd_last]
                    have hwd_m : (wChainInt v)[(wChainInt v).length - 1]'(by omega) =
                        (wChainInt v)[d_idx]'hd_lt := by
                      simp [hd_m1]
                    rw [htd_m, hTetM, hwd_m]
                  rw [heq]; exact (hSub4 _ _ _ _).2.2.2.2.1
              refine ⟨t_d1, ![{v_u}, {v_u, v_v}, {v_u, v_v, (wChainInt v)[d_idx]'hd_lt}, zhTetFinset t_d1],
                ht_mem, hvu_t, hSide_t, ?_, ?_⟩
              · intro j; fin_cases j
                · exact ⟨Finset.singleton_subset_iff.mpr hvu_t, Finset.mem_singleton_self _⟩
                · exact ⟨Finset.Subset.trans (hSub23 _ _ _) hSubTri, Finset.mem_insert_self _ _⟩
                · exact ⟨hSubTri, Finset.mem_insert_self _ _⟩
                · exact ⟨Finset.Subset.rfl, hvu_t⟩
              · rw [hRim]
                have hf0 := hfull_od d_idx hd_lt
                have hf1 := hfull_ev (d_idx + 1) (by omega)
                ext j idx; fin_cases j
                · simp [v_u, hBaryEqFlag {v_u} hvu_sub]
                · simp [v_u, v_v, v, hBaryEqFlag {v_u, v_v} hbe_sub]
                · simpa [rim_R, full, v_u, v_v, v, hq0] using
                    congrArg (fun s => cut2cFlagPt K'.n h' c₁ δ C'₂ s idx) (hs1_eq.trans (by simpa [hq0] using hf0))
                · simpa [rim_R, full, v_u, v_v, v, hq1, t_d1] using
                    congrArg (fun s => cut2cFlagPt K'.n h' c₁ δ C'₂ s idx) (hs0_eq.trans (by simpa [hq1] using hf1))
      · obtain ⟨τ_L, hτL_mem, hτL_edge, hτL_set⟩ := hNextTri hcondL
        let y_L := us[next]'hnext_lt
        have hbfL_sub : ({v_u, v_v, vMap y_L} : Finset (Fin K'.n)) ⊆ C'₂ := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact hv_u_C2
          · exact Finset.mem_image_of_mem vMap (Finset.mem_univ v)
          · exact Finset.mem_image_of_mem vMap (Finset.mem_univ y_L)
        by_cases hBdryL : isInt = false ∧ i.val = 0
        · rw [if_pos hBdryL] at hrimL_eq
          subst hrimL_eq
          have hu_bdry : u ∈ cyc₂_m ∨ u ∈ cyc₂_p :=
            Classical.byContradiction fun h =>
              of_decide_eq_false hBdryL.1 ⟨fun hm => h (Or.inl hm), fun hp => h (Or.inr hp)⟩
          have h0_lt : 0 < us.length := by omega
          have hv_eq : v = us[0]'h0_lt := by simp [v, hBdryL.2]
          have hCB : IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u v b
              (tChainBdry v) (wChainBdry v) := by
            rw [hv_eq]; exact (hChains.2 hu_bdry).2.1 h0_lt
          have hm1 : 1 ≤ (tChainBdry v).length := hCB.1
          have hmw : (wChainBdry v).length = (tChainBdry v).length := hCB.2.1
          obtain ⟨hbrim_len, hbrim_get⟩ :=
            bdryEdgeRimSimps_props v_u v_v (tChainBdry v) (wChainBdry v) hmw
          have hbrim_pos : 0 < (cut2cBdryEdgeRimSimps v_u v_v (tChainBdry v) (wChainBdry v)).length := by
            omega
          have hLastTet : zhTetFinset ((tChainBdry v)[(tChainBdry v).length - 1]'(by omega)) =
              {v_u, v_v, vMap y_L, (wChainBdry v)[(wChainBdry v).length - 1]'(by omega)} := by
            have h1 := hCB.2.2.2.2.2.2.2.2 τ_L hτL_mem (Or.inl hτL_edge) (by omega) (by omega)
            exact h1.trans (hTetFrom3 _ _ _ _ _ _ _ hτL_set).1
          have hLastBrim :
              (cut2cBdryEdgeRimSimps v_u v_v (tChainBdry v) (wChainBdry v)).getLastD
                {v_u, v_v, vMap y_L} =
                zhTetFinset ((tChainBdry v)[(tChainBdry v).length - 1]'(by omega)) := by
            rw [getLastD_eq_getElem _ _ hbrim_pos]
            have hidx : (cut2cBdryEdgeRimSimps v_u v_v (tChainBdry v) (wChainBdry v)).length - 1 =
                2 * ((wChainBdry v).length - 1) + 1 := by omega
            have hg := (hbrim_get ((wChainBdry v).length - 1) (by omega)).2
            have ht_idx : (wChainBdry v).length - 1 = (tChainBdry v).length - 1 := by omega
            simpa [hidx, ht_idx] using hg
          rcases hInL with hBase | ⟨r, hr_bound, hRim⟩
          · let t_end := (tChainBdry v)[(tChainBdry v).length - 1]'(by omega)
            obtain ⟨ht_mem, hvu_t, hSide_t⟩ := hBdryChainTet hCB ((tChainBdry v).length - 1) (by omega)
            refine ⟨t_end, ![{v_u}, {v_u, v_v}, zhTetFinset t_end, {v_u, v_v, vMap y_L}],
              ht_mem, hvu_t, hSide_t, ?_, ?_⟩
            · intro j; fin_cases j
              · exact ⟨Finset.singleton_subset_iff.mpr hvu_t, Finset.mem_singleton_self _⟩
              · refine ⟨?_, Finset.mem_insert_self _ _⟩
                rw [show zhTetFinset t_end = _ from hLastTet]; exact (hSub4 _ _ _ _).1
              · exact ⟨Finset.Subset.rfl, hvu_t⟩
              · refine ⟨?_, Finset.mem_insert_self _ _⟩
                rw [show zhTetFinset t_end = _ from hLastTet]; exact (hSub4 _ _ _ _).2.2.1
            · rw [hBase]
              ext j idx; fin_cases j
              · simp [v_u, hBaryEqFlag {v_u} hvu_sub]
              · simp [v_u, v_v, v, hBaryEqFlag {v_u, v_v} hbe_sub]
              · simpa [t_end, v_u, v_v, v, y_L, next] using
                  congrArg (fun s => cut2cFlagPt K'.n h' c₁ δ C'₂ s idx) hLastBrim
              · simp [v_u, v_v, v, y_L, next, hBaryEqFlag {v_u, v_v, vMap y_L} hbfL_sub]
          · have hr_lt : r < 2 * (wChainBdry v).length - 1 := by
              dsimp only [v_u, v_v, v] at hbrim_len hr_bound ⊢; omega
            let a := r / 2
            have ha_w : a < (wChainBdry v).length := by omega
            have ha_t : a < (tChainBdry v).length := by omega
            let t_a := (tChainBdry v)[a]'ha_t
            obtain ⟨ht_mem, hvu_t, hSide_t⟩ := hBdryChainTet hCB a ha_t
            have hTetA : ({v_u, v_v, (wChainBdry v)[a]'ha_w} : Finset (Fin K'.n)) ⊆ zhTetFinset t_a := by
              by_cases ha1 : a + 1 < (wChainBdry v).length
              · have heq := hCB.2.2.2.2.2.2.2.1 a ha1 ha_t
                rw [show zhTetFinset t_a = _ from heq]; exact (hSub4 _ _ _ _).2.2.1
              · have ha_last : a = (tChainBdry v).length - 1 := by omega
                have ha_wlast : a = (wChainBdry v).length - 1 := by omega
                have hxeq : zhTetFinset t_a = {v_u, v_v, vMap y_L, (wChainBdry v)[a]'ha_w} := by
                  have ht_eq : zhTetFinset t_a =
                      zhTetFinset ((tChainBdry v)[(tChainBdry v).length - 1]'(by omega)) := by
                    simp [t_a, ha_last]
                  have hw_eq : (wChainBdry v)[(wChainBdry v).length - 1]'(by omega) =
                      (wChainBdry v)[a]'ha_w := by
                    simp [ha_wlast]
                  rw [ht_eq, hLastTet, hw_eq]
                rw [hxeq]; exact (hSub4 _ _ _ _).2.2.2.2.1
            let s0 := (cut2cBdryEdgeRimSimps v_u v_v (tChainBdry v) (wChainBdry v))[r]'(by omega)
            let s1 := (cut2cBdryEdgeRimSimps v_u v_v (tChainBdry v) (wChainBdry v))[r + 1]'(by omega)
            have hs01 : (s0 ⊆ zhTetFinset t_a ∧ v_u ∈ s0) ∧ (s1 ⊆ zhTetFinset t_a ∧ v_u ∈ s1) := by
              by_cases hpar : r % 2 = 0
              · have hr0 : r = 2 * a := by omega
                have hr1 : r + 1 = 2 * a + 1 := by omega
                have hs0_eq : s0 = {v_u, v_v, (wChainBdry v)[a]'ha_w} := by
                  simpa [s0, hr0] using (hbrim_get a ha_w).1
                have hs1_eq : s1 = zhTetFinset t_a := by
                  simpa [s1, hr1, t_a] using (hbrim_get a ha_w).2
                rw [hs0_eq, hs1_eq]
                exact ⟨⟨hTetA, Finset.mem_insert_self _ _⟩, ⟨Finset.Subset.rfl, hvu_t⟩⟩
              · have hr0 : r = 2 * a + 1 := by omega
                have ha1_lt : a + 1 < (wChainBdry v).length := by omega
                have hr1 : r + 1 = 2 * (a + 1) := by omega
                have hs0_eq : s0 = zhTetFinset t_a := by
                  simpa [s0, hr0, t_a] using (hbrim_get a ha_w).2
                have hs1_eq : s1 = {v_u, v_v, (wChainBdry v)[a + 1]'ha1_lt} := by
                  simpa [s1, hr1] using (hbrim_get (a + 1) ha1_lt).1
                have heqA := hCB.2.2.2.2.2.2.2.1 a ha1_lt ha_t
                rw [hs0_eq, hs1_eq]
                refine ⟨⟨Finset.Subset.rfl, hvu_t⟩, ⟨?_, Finset.mem_insert_self _ _⟩⟩
                rw [show zhTetFinset t_a = _ from heqA]; exact (hSub4 _ _ _ _).2.2.2.2.1
            refine ⟨t_a, ![{v_u}, {v_u, v_v}, s0, s1], ht_mem, hvu_t, hSide_t, ?_, ?_⟩
            · intro j; fin_cases j
              · exact ⟨Finset.singleton_subset_iff.mpr hvu_t, Finset.mem_singleton_self _⟩
              · exact ⟨Finset.Subset.trans (hSub23 _ _ _) hTetA, Finset.mem_insert_self _ _⟩
              · exact hs01.1
              · exact hs01.2
            · rw [hRim]
              ext j idx; fin_cases j
              · simp [v_u, hBaryEqFlag {v_u} hvu_sub]
              · simp [v_u, v_v, v, hBaryEqFlag {v_u, v_v} hbe_sub]
              · rfl
              · rfl
        · rw [if_neg hBdryL] at hrimL_eq
          subst hrimL_eq
          have hCI : IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u v b
              (tChainInt v) (wChainInt v) := by
            by_cases hIntB : isInt = true
            · exact hChains.1 (of_decide_eq_true hIntB) v (List.getElem_mem i.isLt)
            · have hisF : isInt = false := Bool.eq_false_iff.mpr hIntB
              have hu_bdry : u ∈ cyc₂_m ∨ u ∈ cyc₂_p :=
                Classical.byContradiction fun h =>
                  of_decide_eq_false hisF ⟨fun hm => h (Or.inl hm), fun hp => h (Or.inr hp)⟩
              have hi_ne0 : i.val ≠ 0 := fun hEq => hBdryL ⟨hisF, hEq⟩
              have hi_neL : i.val ≠ us.length - 1 := by
                rcases hcondL with hT | hlt
                · rw [hisF] at hT; cases hT
                · omega
              exact (hChains.2 hu_bdry).1 i hi_ne0 hi_neL
          have htC_len2 : 2 ≤ (tChainInt v).length := hCI.2.2.2.1
          have hmw : (wChainInt v).length + 1 = (tChainInt v).length := hCI.2.2.2.2.1
          have hm1 : 1 ≤ (wChainInt v).length := by omega
          have hPrevEx : isInt = true ∨ 0 < i.val := by
            by_cases hIntB : isInt = true
            · exact Or.inl hIntB
            · have hisF : isInt = false := Bool.eq_false_iff.mpr hIntB
              have hi_ne0 : i.val ≠ 0 := fun hEq => hBdryL ⟨hisF, hEq⟩
              exact Or.inr (Nat.pos_of_ne_zero hi_ne0)
          obtain ⟨τ_R, hτR_mem, hτR_edge, hτR_set⟩ := hPrevTri hPrevEx
          obtain ⟨hfull_len, hfull_ev, hfull_od⟩ :=
            intEdgeRimSimps_props v_u v_v (tChainInt v) (wChainInt v) hmw
          let full := cut2cIntEdgeRimSimps v_u v_v (tChainInt v) (wChainInt v)
          let rim_L := full.drop (wChainInt v).length
          have hrimL_len : rim_L.length = (wChainInt v).length + 1 := by
            dsimp [rim_L, full]; rw [List.length_drop, hfull_len]; omega
          have hrimL_get : ∀ (j : ℕ) (hj : j < (wChainInt v).length + 1),
              rim_L[j]'(by omega) = full[(wChainInt v).length + j]'(by dsimp [full]; omega) := by
            intro j hj; dsimp [rim_L]; simp
          have hTet0 : zhTetFinset ((tChainInt v)[0]'(by omega)) =
              {v_u, v_v, vMap (us[prev]'hprev_lt), (wChainInt v)[0]'(by omega)} := by
            have h0 := hCI.2.2.2.2.2.2.2.2.2.1 τ_R hτR_mem hτR_edge (by omega) (by omega)
            exact h0.trans (hTetFrom3 _ _ _ _ _ _ _ hτR_set).2
          have hTetM : zhTetFinset ((tChainInt v)[(wChainInt v).length]'(by omega)) =
              {v_u, v_v, vMap y_L, (wChainInt v)[(wChainInt v).length - 1]'(by omega)} := by
            have hL := hCI.2.2.2.2.2.2.2.2.2.2.2 τ_L hτL_mem hτL_edge (by omega) (by omega)
            have ht_idx : (tChainInt v).length - 1 = (wChainInt v).length := by omega
            simp only [ht_idx] at hL
            exact hL.trans (hTetFrom3 _ _ _ _ _ _ _ hτL_set).1
          have hLastRimL : rim_L.getLastD {v_u, v_v, vMap y_L} =
              zhTetFinset ((tChainInt v)[(wChainInt v).length]'(by omega)) := by
            rw [getLastD_eq_getElem rim_L _ (by omega)]
            have hg := hrimL_get (wChainInt v).length (by omega)
            have hadd2m : full[(wChainInt v).length + (wChainInt v).length]'(by dsimp [full]; omega) =
                (cut2cIntEdgeRimSimps v_u v_v (tChainInt v) (wChainInt v))[2 * (wChainInt v).length]'(by omega) := by
              dsimp [full]; congr 1; omega
            have hm_ev := hfull_ev (wChainInt v).length (by omega)
            simpa [hrimL_len] using hg.trans (hadd2m.trans hm_ev)
          rcases hInL with hBase | ⟨r, hr_bound, hRim⟩
          · let t_m := (tChainInt v)[(wChainInt v).length]'(by omega)
            obtain ⟨ht_mem, hvu_t, hSide_t⟩ := hIntChainTet hCI (wChainInt v).length (by omega)
            refine ⟨t_m, ![{v_u}, {v_u, v_v}, zhTetFinset t_m, {v_u, v_v, vMap y_L}],
              ht_mem, hvu_t, hSide_t, ?_, ?_⟩
            · intro j; fin_cases j
              · exact ⟨Finset.singleton_subset_iff.mpr hvu_t, Finset.mem_singleton_self _⟩
              · refine ⟨?_, Finset.mem_insert_self _ _⟩
                rw [show zhTetFinset t_m = _ from hTetM]; exact (hSub4 _ _ _ _).1
              · exact ⟨Finset.Subset.rfl, hvu_t⟩
              · refine ⟨?_, Finset.mem_insert_self _ _⟩
                rw [show zhTetFinset t_m = _ from hTetM]; exact (hSub4 _ _ _ _).2.2.1
            · rw [hBase]
              ext j idx; fin_cases j
              · simp [v_u, hBaryEqFlag {v_u} hvu_sub]
              · simp [v_u, v_v, v, hBaryEqFlag {v_u, v_v} hbe_sub]
              · simpa [t_m, rim_L, full, v_u, v_v, v, y_L, next] using
                  congrArg (fun s => cut2cFlagPt K'.n h' c₁ δ C'₂ s idx) hLastRimL
              · simp [v_u, v_v, v, y_L, next, hBaryEqFlag {v_u, v_v, vMap y_L} hbfL_sub]
          · have hr_lt : r < (wChainInt v).length := by
              change r + 1 < rim_L.length at hr_bound; omega
            let q := (wChainInt v).length + r
            have hq_lt : q < 2 * (wChainInt v).length := by omega
            have hs0_eq : rim_L[r]'(by omega) = full[q]'(by dsimp [full]; omega) :=
              hrimL_get r (by omega)
            have hs1_eq : rim_L[r + 1]'(by omega) = full[q + 1]'(by dsimp [full]; omega) :=
              hrimL_get (r + 1) (by omega)
            let d_idx := q / 2
            have hd_lt : d_idx < (wChainInt v).length := by omega
            by_cases hpar : q % 2 = 0
            · have hq0 : q = 2 * d_idx := by omega
              have hq1 : q + 1 = 2 * d_idx + 1 := by omega
              let t_d := (tChainInt v)[d_idx]'(by omega)
              obtain ⟨ht_mem, hvu_t, hSide_t⟩ := hIntChainTet hCI d_idx (by omega)
              have hSubTri : ({v_u, v_v, (wChainInt v)[d_idx]'hd_lt} : Finset (Fin K'.n)) ⊆
                  zhTetFinset t_d := by
                by_cases hd0 : d_idx = 0
                · have htd0 : zhTetFinset t_d = zhTetFinset ((tChainInt v)[0]'(by omega)) := by
                    simp [t_d, hd0]
                  have hw0 : (wChainInt v)[0]'(by omega) = (wChainInt v)[d_idx]'hd_lt := by
                    simp [hd0]
                  rw [htd0, hTet0, hw0]
                  exact (hSub4 _ _ _ _).2.2.2.2.1
                · have hc_lt : d_idx - 1 + 1 < (wChainInt v).length := by omega
                  have heq := hCI.2.2.2.2.2.2.2.2.2.2.1 (d_idx - 1) hc_lt (by omega)
                  have hidx : d_idx - 1 + 1 = d_idx := by omega
                  simp only [hidx] at heq
                  rw [show zhTetFinset t_d = _ from heq]
                  exact (hSub4 _ _ _ _).2.2.2.2.1
              refine ⟨t_d, ![{v_u}, {v_u, v_v}, zhTetFinset t_d, {v_u, v_v, (wChainInt v)[d_idx]'hd_lt}],
                ht_mem, hvu_t, hSide_t, ?_, ?_⟩
              · intro j; fin_cases j
                · exact ⟨Finset.singleton_subset_iff.mpr hvu_t, Finset.mem_singleton_self _⟩
                · exact ⟨Finset.Subset.trans (hSub23 _ _ _) hSubTri, Finset.mem_insert_self _ _⟩
                · exact ⟨Finset.Subset.rfl, hvu_t⟩
                · exact ⟨hSubTri, Finset.mem_insert_self _ _⟩
              · rw [hRim]
                have hf0 := hfull_ev d_idx (by omega)
                have hf1 := hfull_od d_idx hd_lt
                ext j idx; fin_cases j
                · simp [v_u, hBaryEqFlag {v_u} hvu_sub]
                · simp [v_u, v_v, v, hBaryEqFlag {v_u, v_v} hbe_sub]
                · simpa [rim_L, full, v_u, v_v, v, hq0, t_d] using
                    congrArg (fun s => cut2cFlagPt K'.n h' c₁ δ C'₂ s idx) (hs0_eq.trans (by simpa [hq0] using hf0))
                · simpa [rim_L, full, v_u, v_v, v, hq1] using
                    congrArg (fun s => cut2cFlagPt K'.n h' c₁ δ C'₂ s idx) (hs1_eq.trans (by simpa [hq1] using hf1))
            · have hq0 : q = 2 * d_idx + 1 := by omega
              have hq1 : q + 1 = 2 * (d_idx + 1) := by omega
              let t_d1 := (tChainInt v)[d_idx + 1]'(by omega)
              obtain ⟨ht_mem, hvu_t, hSide_t⟩ := hIntChainTet hCI (d_idx + 1) (by omega)
              have hSubTri : ({v_u, v_v, (wChainInt v)[d_idx]'hd_lt} : Finset (Fin K'.n)) ⊆
                  zhTetFinset t_d1 := by
                by_cases hd1 : d_idx + 1 < (wChainInt v).length
                · have heq := hCI.2.2.2.2.2.2.2.2.2.2.1 d_idx hd1 (by omega)
                  rw [show zhTetFinset t_d1 = _ from heq]; exact (hSub4 _ _ _ _).2.2.1
                · have hd_last : d_idx + 1 = (wChainInt v).length := by omega
                  have hd_m1 : d_idx = (wChainInt v).length - 1 := by omega
                  have heq : zhTetFinset t_d1 =
                      {v_u, v_v, vMap y_L, (wChainInt v)[d_idx]'hd_lt} := by
                    have htd_m : zhTetFinset t_d1 =
                        zhTetFinset ((tChainInt v)[(wChainInt v).length]'(by omega)) := by
                      simp [t_d1, hd_last]
                    have hwd_m : (wChainInt v)[(wChainInt v).length - 1]'(by omega) =
                        (wChainInt v)[d_idx]'hd_lt := by
                      simp [hd_m1]
                    rw [htd_m, hTetM, hwd_m]
                  rw [heq]; exact (hSub4 _ _ _ _).2.2.2.2.1
              refine ⟨t_d1, ![{v_u}, {v_u, v_v}, {v_u, v_v, (wChainInt v)[d_idx]'hd_lt}, zhTetFinset t_d1],
                ht_mem, hvu_t, hSide_t, ?_, ?_⟩
              · intro j; fin_cases j
                · exact ⟨Finset.singleton_subset_iff.mpr hvu_t, Finset.mem_singleton_self _⟩
                · exact ⟨Finset.Subset.trans (hSub23 _ _ _) hSubTri, Finset.mem_insert_self _ _⟩
                · exact ⟨hSubTri, Finset.mem_insert_self _ _⟩
                · exact ⟨Finset.Subset.rfl, hvu_t⟩
              · rw [hRim]
                have hf0 := hfull_od d_idx hd_lt
                have hf1 := hfull_ev (d_idx + 1) (by omega)
                ext j idx; fin_cases j
                · simp [v_u, hBaryEqFlag {v_u} hvu_sub]
                · simp [v_u, v_v, v, hBaryEqFlag {v_u, v_v} hbe_sub]
                · simpa [rim_L, full, v_u, v_v, v, hq0] using
                    congrArg (fun s => cut2cFlagPt K'.n h' c₁ δ C'₂ s idx) (hs0_eq.trans (by simpa [hq0] using hf0))
                · simpa [rim_L, full, v_u, v_v, v, hq1, t_d1] using
                    congrArg (fun s => cut2cFlagPt K'.n h' c₁ δ C'₂ s idx) (hs1_eq.trans (by simpa [hq1] using hf1))
    exact ⟨hPartA, hPartB⟩

  have simpBarycenter_one_eval : ∀ {n : ℕ} (a₀ : Fin n) (i : Fin n),
      simpBarycenter n {a₀} i = if i = a₀ then 1 else 0 := by
    clear pillar1_tet_and_cone getLastD_eq_getElem flatMap_pair_len flatMap_pair_get
      bdryEdgeRimSimps_props intEdgeRimSimps_props finset_tet_helpers
      cut2cwWallRecords_mem_snd cut2cwWallRecords_mk_snd pillar2_flag_and_wall_fwd
    intro n a₀ i; simp [simpBarycenter]

  have simpBarycenter_two_eval : ∀ {n : ℕ} {a₀ a₁ : Fin n}, a₀ ≠ a₁ → ∀ (i : Fin n),
      simpBarycenter n {a₀, a₁} i =
        (if i = a₀ then (1 / 2 : ℝ) else 0) + (if i = a₁ then (1 / 2 : ℝ) else 0) := by
    clear pillar1_tet_and_cone getLastD_eq_getElem flatMap_pair_len flatMap_pair_get
      bdryEdgeRimSimps_props intEdgeRimSimps_props finset_tet_helpers
      cut2cwWallRecords_mem_snd cut2cwWallRecords_mk_snd pillar2_flag_and_wall_fwd simpBarycenter_one_eval
    intro n a₀ a₁ h01 i
    have hcard : ({a₀, a₁} : Finset (Fin n)).card = 2 := Finset.card_eq_two.mpr ⟨a₀, a₁, h01, rfl⟩
    simp only [simpBarycenter, hcard, Nat.cast_ofNat, Finset.mem_insert, Finset.mem_singleton]
    by_cases hi0 : i = a₀
    · subst hi0; simp [h01]
    · by_cases hi1 : i = a₁
      · subst hi1; simp [hi0]
      · simp [hi0, hi1]

  have simpBarycenter_three_eval : ∀ {n : ℕ} {a₀ a₁ a₂ : Fin n},
      a₀ ≠ a₁ → a₀ ≠ a₂ → a₁ ≠ a₂ → ∀ (i : Fin n),
      simpBarycenter n {a₀, a₁, a₂} i =
        (if i = a₀ then (1 / 3 : ℝ) else 0) +
        (if i = a₁ then (1 / 3 : ℝ) else 0) +
        (if i = a₂ then (1 / 3 : ℝ) else 0) := by
    clear pillar1_tet_and_cone getLastD_eq_getElem flatMap_pair_len flatMap_pair_get
      bdryEdgeRimSimps_props intEdgeRimSimps_props finset_tet_helpers
      cut2cwWallRecords_mem_snd cut2cwWallRecords_mk_snd pillar2_flag_and_wall_fwd
      simpBarycenter_one_eval simpBarycenter_two_eval
    intro n a₀ a₁ a₂ h01 h02 h12 i
    have hcard : ({a₀, a₁, a₂} : Finset (Fin n)).card = 3 :=
      Finset.card_eq_three.mpr ⟨a₀, a₁, a₂, h01, h02, h12, rfl⟩
    simp only [simpBarycenter, hcard, Nat.cast_ofNat, Finset.mem_insert, Finset.mem_singleton]
    by_cases hi0 : i = a₀
    · subst hi0; simp [h01, h02]
    · by_cases hi1 : i = a₁
      · subst hi1; simp [hi0, h12]
      · by_cases hi2 : i = a₂
        · subst hi2; simp [hi0, hi1]
        · simp [hi0, hi1, hi2]

  have cut2cFlagPt_21_eval : ∀ {n : ℕ} (h' : Fin n → ℝ) (c₁ δ : ℝ) (C'₂ : Finset (Fin n))
      {a₀ a₁ w₀ : Fin n}, a₀ ∈ C'₂ → a₁ ∈ C'₂ → a₀ ≠ a₁ → w₀ ∉ C'₂ → ∀ (i : Fin n),
      let lam := δ / |h' w₀ - c₁|
      cut2cFlagPt n h' c₁ δ C'₂ {a₀, a₁, w₀} i =
        (if i = a₀ then (1 - lam) / 2 else 0) +
        (if i = a₁ then (1 - lam) / 2 else 0) +
        (if i = w₀ then lam else 0) := by
    clear pillar1_tet_and_cone getLastD_eq_getElem flatMap_pair_len flatMap_pair_get
      bdryEdgeRimSimps_props intEdgeRimSimps_props finset_tet_helpers
      cut2cwWallRecords_mem_snd cut2cwWallRecords_mk_snd pillar2_flag_and_wall_fwd
      simpBarycenter_one_eval simpBarycenter_two_eval simpBarycenter_three_eval
    intro n h' c₁ δ C'₂ a₀ a₁ w₀ ha₀ ha₁ h01 hw₀ i
    dsimp only
    let s : Finset (Fin n) := {a₀, a₁, w₀}
    have hsA : s ∩ C'₂ = {a₀, a₁} := by
      ext x; simp only [s, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (⟨rfl | rfl | rfl, hxC⟩)
        · left; rfl
        · right; rfl
        · exact absurd hxC hw₀
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, ha₀⟩
        · exact ⟨Or.inr (Or.inl rfl), ha₁⟩
    have hsB : s \ C'₂ = {w₀} := by
      ext x; simp only [s, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hxnot⟩
        · exact absurd ha₀ hxnot
        · exact absurd ha₁ hxnot
        · rfl
      · rintro rfl; exact ⟨Or.inr (Or.inr rfl), hw₀⟩
    have hcA : ({a₀, a₁} : Finset (Fin n)).card = 2 := Finset.card_eq_two.mpr ⟨a₀, a₁, h01, rfl⟩
    have ha0w : a₀ ≠ w₀ := fun h => hw₀ (h ▸ ha₀)
    have ha1w : a₁ ≠ w₀ := fun h => hw₀ (h ▸ ha₁)
    unfold cut2cFlagPt
    change (let sA := s ∩ C'₂; let sB := s \ C'₂
      if sB.card = 0 then simpBarycenter n s
      else ((sA.card : ℝ) * (sB.card : ℝ))⁻¹ •
        ∑ x ∈ sA, ∑ b ∈ sB, cut2cCrossPt n h' c₁ δ x b) i = _
    rw [hsA, hsB]
    simp only [Finset.card_singleton, one_ne_zero, ↓reduceIte, hcA, Nat.cast_ofNat, Nat.cast_one,
      mul_one, Finset.sum_pair h01, Finset.sum_singleton, Pi.smul_apply, Pi.add_apply,
      cut2cCrossPt, Pi.single_apply, smul_eq_mul]
    by_cases hi0 : i = a₀
    · subst hi0; simp [h01, ha0w]; ring
    · by_cases hi1 : i = a₁
      · subst hi1; simp [hi0, ha1w]; ring
      · by_cases hiw : i = w₀
        · subst hiw; simp [hi0, hi1]; ring
        · simp [hi0, hi1, hiw]

  have cut2cFlagPt_22_eval : ∀ {n : ℕ} (h' : Fin n → ℝ) (c₁ δ : ℝ) (C'₂ : Finset (Fin n))
      {a₀ a₁ w₁ w₂ : Fin n}, a₀ ∈ C'₂ → a₁ ∈ C'₂ → a₀ ≠ a₁ →
      w₁ ∉ C'₂ → w₂ ∉ C'₂ → w₁ ≠ w₂ → ∀ (i : Fin n),
      let lam₁ := δ / |h' w₁ - c₁|
      let lam₂ := δ / |h' w₂ - c₁|
      cut2cFlagPt n h' c₁ δ C'₂ {a₀, a₁, w₁, w₂} i =
        (if i = a₀ then (2 - lam₁ - lam₂) / 4 else 0) +
        (if i = a₁ then (2 - lam₁ - lam₂) / 4 else 0) +
        (if i = w₁ then lam₁ / 2 else 0) +
        (if i = w₂ then lam₂ / 2 else 0) := by
    clear pillar1_tet_and_cone getLastD_eq_getElem flatMap_pair_len flatMap_pair_get
      bdryEdgeRimSimps_props intEdgeRimSimps_props finset_tet_helpers
      cut2cwWallRecords_mem_snd cut2cwWallRecords_mk_snd pillar2_flag_and_wall_fwd
      simpBarycenter_one_eval simpBarycenter_two_eval simpBarycenter_three_eval cut2cFlagPt_21_eval
    intro n h' c₁ δ C'₂ a₀ a₁ w₁ w₂ ha₀ ha₁ h01 hw₁ hw₂ hw12 i
    dsimp only
    let s : Finset (Fin n) := {a₀, a₁, w₁, w₂}
    have hsA : s ∩ C'₂ = {a₀, a₁} := by
      ext x; simp only [s, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hxC⟩
        · left; rfl
        · right; rfl
        · exact absurd hxC hw₁
        · exact absurd hxC hw₂
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, ha₀⟩
        · exact ⟨Or.inr (Or.inl rfl), ha₁⟩
    have hsB : s \ C'₂ = {w₁, w₂} := by
      ext x; simp only [s, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hxnot⟩
        · exact absurd ha₀ hxnot
        · exact absurd ha₁ hxnot
        · left; rfl
        · right; rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hw₁⟩
        · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hw₂⟩
    have hcA : ({a₀, a₁} : Finset (Fin n)).card = 2 := Finset.card_eq_two.mpr ⟨a₀, a₁, h01, rfl⟩
    have hcB : ({w₁, w₂} : Finset (Fin n)).card = 2 := Finset.card_eq_two.mpr ⟨w₁, w₂, hw12, rfl⟩
    have ha0w1 : a₀ ≠ w₁ := fun h => hw₁ (h ▸ ha₀)
    have ha0w2 : a₀ ≠ w₂ := fun h => hw₂ (h ▸ ha₀)
    have ha1w1 : a₁ ≠ w₁ := fun h => hw₁ (h ▸ ha₁)
    have ha1w2 : a₁ ≠ w₂ := fun h => hw₂ (h ▸ ha₁)
    unfold cut2cFlagPt
    change (let sA := s ∩ C'₂; let sB := s \ C'₂
      if sB.card = 0 then simpBarycenter n s
      else ((sA.card : ℝ) * (sB.card : ℝ))⁻¹ •
        ∑ x ∈ sA, ∑ b ∈ sB, cut2cCrossPt n h' c₁ δ x b) i = _
    rw [hsA, hsB]
    simp only [hcA, hcB, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.cast_ofNat,
      Finset.sum_pair h01, Finset.sum_pair hw12, Pi.smul_apply, Pi.add_apply,
      cut2cCrossPt, Pi.single_apply, smul_eq_mul]
    by_cases hi0 : i = a₀
    · subst hi0; simp [h01, ha0w1, ha0w2]; ring
    · by_cases hi1 : i = a₁
      · subst hi1; simp [hi0, ha1w1, ha1w2]; ring
      · by_cases hiw1 : i = w₁
        · subst hiw1; simp [hi0, hi1, hw12]; ring
        · by_cases hiw2 : i = w₂
          · subst hiw2; simp [hi0, hi1, hiw1]; ring
          · simp [hi0, hi1, hiw1, hiw2]

  have cut2cFlagPt_31_eval : ∀ {n : ℕ} (h' : Fin n → ℝ) (c₁ δ : ℝ) (C'₂ : Finset (Fin n))
      {a₀ a₁ a₂ w₀ : Fin n}, a₀ ∈ C'₂ → a₁ ∈ C'₂ → a₂ ∈ C'₂ →
      a₀ ≠ a₁ → a₀ ≠ a₂ → a₁ ≠ a₂ → w₀ ∉ C'₂ → ∀ (i : Fin n),
      let lam := δ / |h' w₀ - c₁|
      cut2cFlagPt n h' c₁ δ C'₂ {a₀, a₁, a₂, w₀} i =
        (if i = a₀ then (1 - lam) / 3 else 0) +
        (if i = a₁ then (1 - lam) / 3 else 0) +
        (if i = a₂ then (1 - lam) / 3 else 0) +
        (if i = w₀ then lam else 0) := by
    clear pillar1_tet_and_cone getLastD_eq_getElem flatMap_pair_len flatMap_pair_get
      bdryEdgeRimSimps_props intEdgeRimSimps_props finset_tet_helpers
      cut2cwWallRecords_mem_snd cut2cwWallRecords_mk_snd pillar2_flag_and_wall_fwd
      simpBarycenter_one_eval simpBarycenter_two_eval simpBarycenter_three_eval
      cut2cFlagPt_21_eval cut2cFlagPt_22_eval
    intro n h' c₁ δ C'₂ a₀ a₁ a₂ w₀ ha₀ ha₁ ha₂ h01 h02 h12 hw₀ i
    dsimp only
    let s : Finset (Fin n) := {a₀, a₁, a₂, w₀}
    have hsA : s ∩ C'₂ = {a₀, a₁, a₂} := by
      ext x; simp only [s, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hxC⟩
        · left; rfl
        · right; left; rfl
        · right; right; rfl
        · exact absurd hxC hw₀
      · rintro (rfl | rfl | rfl)
        · exact ⟨Or.inl rfl, ha₀⟩
        · exact ⟨Or.inr (Or.inl rfl), ha₁⟩
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), ha₂⟩
    have hsB : s \ C'₂ = {w₀} := by
      ext x; simp only [s, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hxnot⟩
        · exact absurd ha₀ hxnot
        · exact absurd ha₁ hxnot
        · exact absurd ha₂ hxnot
        · rfl
      · rintro rfl; exact ⟨Or.inr (Or.inr (Or.inr rfl)), hw₀⟩
    have hcA : ({a₀, a₁, a₂} : Finset (Fin n)).card = 3 :=
      Finset.card_eq_three.mpr ⟨a₀, a₁, a₂, h01, h02, h12, rfl⟩
    have ha0_not : a₀ ∉ ({a₁, a₂} : Finset (Fin n)) := by simp [h01, h02]
    have ha0w : a₀ ≠ w₀ := fun h => hw₀ (h ▸ ha₀)
    have ha1w : a₁ ≠ w₀ := fun h => hw₀ (h ▸ ha₁)
    have ha2w : a₂ ≠ w₀ := fun h => hw₀ (h ▸ ha₂)
    unfold cut2cFlagPt
    change (let sA := s ∩ C'₂; let sB := s \ C'₂
      if sB.card = 0 then simpBarycenter n s
      else ((sA.card : ℝ) * (sB.card : ℝ))⁻¹ •
        ∑ x ∈ sA, ∑ b ∈ sB, cut2cCrossPt n h' c₁ δ x b) i = _
    rw [hsA, hsB]
    simp only [Finset.card_singleton, one_ne_zero, ↓reduceIte, hcA, Nat.cast_ofNat, Nat.cast_one,
      mul_one, Finset.sum_insert ha0_not, Finset.sum_pair h12, Finset.sum_singleton,
      Pi.smul_apply, Pi.add_apply, cut2cCrossPt, Pi.single_apply, smul_eq_mul]
    by_cases hi0 : i = a₀
    · subst hi0; simp [h01, h02, ha0w]; ring
    · by_cases hi1 : i = a₁
      · subst hi1; simp [hi0, h12, ha1w]; ring
      · by_cases hi2 : i = a₂
        · subst hi2; simp [hi0, hi1, ha2w]; ring
        · by_cases hiw : i = w₀
          · subst hiw; simp [hi0, hi1, hi2]; ring
          · simp [hi0, hi1, hi2, hiw]

  have pillar3_link_and_core : ∀
      (K' : ZHCombMan3) (N₂ : ℕ) (tris₂ : List (CombTri N₂))
      (cyc₂_m cyc₂_p : List (Fin N₂)) (vMap : Fin N₂ → Fin K'.n)
      (u : Fin N₂) (us : List (Fin N₂)),
      (∀ τ ∈ tris₂, τ.1 ≠ τ.2.1 ∧ τ.2.1 ≠ τ.2.2 ∧ τ.2.2 ≠ τ.1) →
      (∀ t ∈ K'.tets, (zhTetFinset t).card = 4) →
      Function.Injective vMap →
      (∀ t ∈ K'.tets, ¬ (zhTetFinset t ⊆ Finset.univ.image vMap)) →
      (∀ e : Finset (Fin K'.n), e.card = 2 → e ⊆ Finset.univ.image vMap →
        (∃ t ∈ K'.tets, e ⊆ zhTetFinset t) →
        ∃ τ ∈ tris₂, e ⊆ {vMap τ.1, vMap τ.2.1, vMap τ.2.2}) →
      (∀ f : Finset (Fin K'.n), f.card = 3 → f ⊆ Finset.univ.image vMap →
        (∃ t ∈ K'.tets, f ⊆ zhTetFinset t) →
        ∃ τ ∈ tris₂, f = {vMap τ.1, vMap τ.2.1, vMap τ.2.2}) →
      3 ≤ us.length →
      u ∉ us →
      ((u ∉ cyc₂_m ∧ u ∉ cyc₂_p ∧
          (combLinkArrows tris₂ u).Perm ((List.finRange us.length).map fun i =>
            (us[i.val]'i.isLt,
             us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))) ∨
        ((u ∈ cyc₂_m ∨ u ∈ cyc₂_p) ∧
          (combLinkArrows tris₂ u).Perm ((List.finRange (us.length - 1)).map fun i =>
            (us[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)),
             us[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt))))) →
      let C'₂ : Finset (Fin K'.n) := Finset.univ.image vMap
      let isInt := decide (u ∉ cyc₂_m ∧ u ∉ cyc₂_p)
      (∀ u₁ : Fin N₂, u₁ ≠ u → (∃ t ∈ K'.tets, ({vMap u, vMap u₁} : Finset (Fin K'.n)) ⊆ zhTetFinset t) →
        ∃ i₀ : Fin us.length, (isInt = true ∨ i₀.val + 1 < us.length) ∧
          (u₁ = us[i₀.val]'i₀.isLt ∨
           u₁ = us[(i₀.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₀.isLt)))) ∧
      (∀ f : Finset (Fin K'.n), f.card = 3 → f ⊆ C'₂ → vMap u ∈ f →
        (∃ t ∈ K'.tets, f ⊆ zhTetFinset t) →
        ∃ i₀ : Fin us.length, (isInt = true ∨ i₀.val + 1 < us.length) ∧
          ∃ τ ∈ tris₂,
            f = {vMap u, vMap (us[i₀.val]'i₀.isLt),
              vMap (us[(i₀.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₀.isLt)))} ∧
            ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n)) = f) ∧
      (∀ t ∈ K'.tets, vMap u ∈ zhTetFinset t →
        ∀ z ∈ zhSimplexCarrier K'.n (zhTetFinset t),
        (∀ u' : Fin N₂, z (vMap u') ≤ z (vMap u)) →
        (∀ w : Fin K'.n, w ∉ C'₂ → z w = 0) →
        ∃ i₀ : Fin us.length, (isInt = true ∨ i₀.val + 1 < us.length) ∧
          ∃ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧
            α₁ ≤ α₀ ∧ α₂ ≤ α₀ ∧
            z = α₀ • simpBarycenter K'.n {vMap u} +
                α₁ • simpBarycenter K'.n {vMap (us[i₀.val]'i₀.isLt)} +
                α₂ • simpBarycenter K'.n
                  {vMap (us[(i₀.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₀.isLt)))}) := by
    clear pillar1_tet_and_cone getLastD_eq_getElem flatMap_pair_len flatMap_pair_get
      bdryEdgeRimSimps_props intEdgeRimSimps_props
      cut2cwWallRecords_mem_snd cut2cwWallRecords_mk_snd pillar2_flag_and_wall_fwd
      simpBarycenter_two_eval simpBarycenter_three_eval
      cut2cFlagPt_21_eval cut2cFlagPt_22_eval cut2cFlagPt_31_eval
    intro K' N₂ tris₂ cyc₂_m cyc₂_p vMap u us
      hTriDist hTetCard4 hvMapInj hNotSubC2 hEdgeC hTriC hus3 hu_not hFanPerm
      C'₂ isInt
    obtain ⟨_, _, _, hSwapPair, _, _, hCyc3⟩ := @finset_tet_helpers K'.n
    let k := us.length
    let v_u := vMap u
    have hv_u_C2 : v_u ∈ C'₂ := Finset.mem_image_of_mem vMap (Finset.mem_univ u)
    have hArrowIff : ∀ a c : Fin N₂, (a, c) ∈ combLinkArrows tris₂ u →
        ∃ i₀ : Fin k, (isInt = true ∨ i₀.val + 1 < k) ∧
          a = us[i₀.val]'i₀.isLt ∧
          c = us[(i₀.val + 1) % k]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₀.isLt)) := by
      intro a c hmem
      rcases hFanPerm with ⟨hu_m, hu_p, hP⟩ | ⟨hu_bd, hP⟩
      · have hisT : isInt = true := decide_eq_true ⟨hu_m, hu_p⟩
        rw [hP.mem_iff] at hmem
        rcases List.mem_map.mp hmem with ⟨i₀, _, hEq⟩
        rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        exact ⟨i₀, Or.inl hisT, rfl, rfl⟩
      · rw [hP.mem_iff] at hmem
        rcases List.mem_map.mp hmem with ⟨j, _, hEq⟩
        rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        have hj_lt : j.val + 1 < k := Nat.add_lt_of_lt_sub j.isLt
        let i₀ : Fin k := ⟨j.val, by omega⟩
        refine ⟨i₀, Or.inr hj_lt, rfl, ?_⟩
        have hmod : (i₀.val + 1) % k = j.val + 1 := Nat.mod_eq_of_lt hj_lt
        simp [i₀, hmod]
    have hTriToArrow : ∀ τ ∈ tris₂,
        (u = τ.1 → (τ.2.1, τ.2.2) ∈ combLinkArrows tris₂ u) ∧
        (u = τ.2.1 → (τ.2.2, τ.1) ∈ combLinkArrows tris₂ u) ∧
        (u = τ.2.2 → (τ.1, τ.2.1) ∈ combLinkArrows tris₂ u) := by
      intro τ hτ
      obtain ⟨h12, h23, h31⟩ := hTriDist τ hτ
      refine ⟨?_, ?_, ?_⟩
      · intro hu1
        unfold combLinkArrows
        exact List.mem_filterMap.mpr ⟨τ, hτ, by rw [if_pos hu1]⟩
      · intro hu2
        unfold combLinkArrows
        have hne1 : u ≠ τ.1 := by rw [hu2]; exact h12.symm
        exact List.mem_filterMap.mpr ⟨τ, hτ, by rw [if_neg hne1, if_pos hu2]⟩
      · intro hu3
        unfold combLinkArrows
        have hne1 : u ≠ τ.1 := by rw [hu3]; exact h31
        have hne2 : u ≠ τ.2.1 := by rw [hu3]; exact h23.symm
        exact List.mem_filterMap.mpr ⟨τ, hτ, by rw [if_neg hne1, if_neg hne2, if_pos hu3]⟩
    have hEdgeLookup : ∀ u₁ : Fin N₂, u₁ ≠ u →
        (∃ t ∈ K'.tets, ({v_u, vMap u₁} : Finset (Fin K'.n)) ⊆ zhTetFinset t) →
        ∃ i₀ : Fin k, (isInt = true ∨ i₀.val + 1 < k) ∧
          (u₁ = us[i₀.val]'i₀.isLt ∨
           u₁ = us[(i₀.val + 1) % k]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₀.isLt))) := by
      intro u₁ hu1_ne hex
      have hv_ne : v_u ≠ vMap u₁ := fun h => hu1_ne (hvMapInj h).symm
      have hcard2 : ({v_u, vMap u₁} : Finset (Fin K'.n)).card = 2 :=
        Finset.card_eq_two.mpr ⟨v_u, vMap u₁, hv_ne, rfl⟩
      have hsubC : ({v_u, vMap u₁} : Finset (Fin K'.n)) ⊆ C'₂ := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hv_u_C2
        · exact Finset.mem_image_of_mem vMap (Finset.mem_univ u₁)
      obtain ⟨τ, hτ_mem, he_sub⟩ := hEdgeC {v_u, vMap u₁} hcard2 hsubC hex
      have hu_in : v_u ∈ ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n)) :=
        he_sub (by simp)
      have hu1_in : vMap u₁ ∈ ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n)) :=
        he_sub (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton, hvMapInj.eq_iff, v_u] at hu_in hu1_in
      obtain ⟨hA1, hA2, hA3⟩ := hTriToArrow τ hτ_mem
      rcases hu_in with hu | hu | hu
      · obtain ⟨i₀, hact, ha, hc⟩ := hArrowIff τ.2.1 τ.2.2 (hA1 hu)
        rcases hu1_in with rfl | rfl | rfl
        · exact absurd hu.symm hu1_ne
        · exact ⟨i₀, hact, Or.inl ha⟩
        · exact ⟨i₀, hact, Or.inr hc⟩
      · obtain ⟨i₀, hact, ha, hc⟩ := hArrowIff τ.2.2 τ.1 (hA2 hu)
        rcases hu1_in with rfl | rfl | rfl
        · exact ⟨i₀, hact, Or.inr hc⟩
        · exact absurd hu.symm hu1_ne
        · exact ⟨i₀, hact, Or.inl ha⟩
      · obtain ⟨i₀, hact, ha, hc⟩ := hArrowIff τ.1 τ.2.1 (hA3 hu)
        rcases hu1_in with rfl | rfl | rfl
        · exact ⟨i₀, hact, Or.inl ha⟩
        · exact ⟨i₀, hact, Or.inr hc⟩
        · exact absurd hu.symm hu1_ne
    have hTriLookup : ∀ f : Finset (Fin K'.n), f.card = 3 → f ⊆ C'₂ → v_u ∈ f →
        (∃ t ∈ K'.tets, f ⊆ zhTetFinset t) →
        ∃ i₀ : Fin k, (isInt = true ∨ i₀.val + 1 < k) ∧
          ∃ τ ∈ tris₂,
            f = {v_u, vMap (us[i₀.val]'i₀.isLt),
              vMap (us[(i₀.val + 1) % k]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₀.isLt)))} ∧
            ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n)) = f := by
      intro f hf3 hfC hvu_f hex
      obtain ⟨τ, hτ_mem, hf_eq⟩ := hTriC f hf3 hfC hex
      have hu_in : v_u ∈ ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n)) := by
        rwa [← hf_eq]
      simp only [Finset.mem_insert, Finset.mem_singleton, hvMapInj.eq_iff, v_u] at hu_in
      obtain ⟨hA1, hA2, hA3⟩ := hTriToArrow τ hτ_mem
      rcases hu_in with hu | hu | hu
      · obtain ⟨i₀, hact, ha, hc⟩ := hArrowIff τ.2.1 τ.2.2 (hA1 hu)
        refine ⟨i₀, hact, τ, hτ_mem, ?_, hf_eq.symm⟩
        rw [hf_eq, ← hu, ha, hc]
      · obtain ⟨i₀, hact, ha, hc⟩ := hArrowIff τ.2.2 τ.1 (hA2 hu)
        refine ⟨i₀, hact, τ, hτ_mem, ?_, hf_eq.symm⟩
        rw [hf_eq, ← hu, ha, hc]
        exact (hCyc3 _ _ _).2
      · obtain ⟨i₀, hact, ha, hc⟩ := hArrowIff τ.1 τ.2.1 (hA3 hu)
        refine ⟨i₀, hact, τ, hτ_mem, ?_, hf_eq.symm⟩
        rw [hf_eq, ← hu, ha, hc]
        exact (hCyc3 _ _ _).1
    have hCoreDecomp : ∀ t ∈ K'.tets, v_u ∈ zhTetFinset t →
        ∀ z ∈ zhSimplexCarrier K'.n (zhTetFinset t),
        (∀ u' : Fin N₂, z (vMap u') ≤ z v_u) →
        (∀ w : Fin K'.n, w ∉ C'₂ → z w = 0) →
        ∃ i₀ : Fin k, (isInt = true ∨ i₀.val + 1 < k) ∧
          ∃ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧
            α₁ ≤ α₀ ∧ α₂ ≤ α₀ ∧
            z = α₀ • simpBarycenter K'.n {v_u} +
                α₁ • simpBarycenter K'.n {vMap (us[i₀.val]'i₀.isLt)} +
                α₂ • simpBarycenter K'.n
                  {vMap (us[(i₀.val + 1) % k]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₀.isLt)))} := by
      intro t ht hvu_t z ⟨hz_nn, hz_sum, hz_supp⟩ hz_dom hz_out
      let s_A := zhTetFinset t ∩ C'₂
      have hvu_sA : v_u ∈ s_A := Finset.mem_inter.mpr ⟨hvu_t, hv_u_C2⟩
      have hsA_ge1 : 1 ≤ s_A.card := Finset.card_pos.mpr ⟨v_u, hvu_sA⟩
      have hsA_lt4 : s_A.card < 4 := by
        rw [← hTetCard4 t ht]
        refine Finset.card_lt_card ⟨Finset.inter_subset_left, ?_⟩
        intro hsub
        exact hNotSubC2 t ht (fun x hx => (Finset.mem_inter.mp (hsub hx)).2)
      have hz_out_sA : ∀ i : Fin K'.n, i ∉ s_A → z i = 0 := by
        intro i hi
        by_cases hit : i ∈ zhTetFinset t
        · exact hz_out i (fun hiC => hi (Finset.mem_inter.mpr ⟨hit, hiC⟩))
        · exact hz_supp i hit
      have hz_sum_sA : ∑ x ∈ s_A, z x = 1 := by
        rw [← hz_sum]
        exact Finset.sum_subset (Finset.subset_univ s_A) (fun i _ hi => hz_out_sA i hi)
      have hcases : s_A.card = 1 ∨ s_A.card = 2 ∨ s_A.card = 3 := by omega
      rcases hcases with hc1 | hc2 | hc3
      · have hsA_eq : s_A = {v_u} :=
          (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hvu_sA)
            (by simp [hc1])).symm
        rw [hsA_eq, Finset.sum_singleton] at hz_sum_sA
        let i₀ : Fin k := ⟨0, by omega⟩
        refine ⟨i₀, Or.inr (by dsimp [i₀]; omega), 1, 0, 0,
          zero_le_one, le_rfl, le_rfl, by norm_num, zero_le_one, zero_le_one, ?_⟩
        ext i
        simp only [one_smul, zero_smul, add_zero, simpBarycenter_one_eval]
        by_cases hi : i = v_u
        · subst hi; simp [hz_sum_sA]
        · rw [if_neg hi, hz_out_sA i (by rw [hsA_eq]; simp [hi])]
      · obtain ⟨a, b_x, hab, hsA_eq⟩ := Finset.card_eq_two.mp hc2
        have hvu_in : v_u = a ∨ v_u = b_x := by
          have := hvu_sA; rw [hsA_eq] at this; simpa using this
        obtain ⟨y₁, hy1_ne, hsA_pair⟩ : ∃ y₁ : Fin K'.n, v_u ≠ y₁ ∧ s_A = {v_u, y₁} := by
          rcases hvu_in with rfl | rfl
          · exact ⟨b_x, hab, hsA_eq⟩
          · exact ⟨a, hab.symm, hsA_eq.trans (hSwapPair v_u a)⟩
        have hy1_sA : y₁ ∈ s_A := by rw [hsA_pair]; simp
        have hy1_C2 : y₁ ∈ C'₂ := (Finset.mem_inter.mp hy1_sA).2
        rcases Finset.mem_image.mp hy1_C2 with ⟨u₁, _, rfl⟩
        have hu1_ne : u₁ ≠ u := fun h => hy1_ne (h ▸ rfl)
        have he_sub_t : ({v_u, vMap u₁} : Finset (Fin K'.n)) ⊆ zhTetFinset t := by
          rw [← hsA_pair]; exact Finset.inter_subset_left
        obtain ⟨i₀, hact, hu1_cases⟩ := hEdgeLookup u₁ hu1_ne ⟨t, ht, he_sub_t⟩
        rw [hsA_pair, Finset.sum_pair hy1_ne] at hz_sum_sA
        rcases hu1_cases with rfl | rfl
        · refine ⟨i₀, hact, z v_u, z (vMap (us[i₀.val]'i₀.isLt)), 0,
            hz_nn _, hz_nn _, le_rfl, by linarith, hz_dom _, hz_nn _, ?_⟩
          ext i
          simp only [zero_smul, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
            simpBarycenter_one_eval, add_zero]
          by_cases hi0 : i = v_u
          · subst hi0; simp [hy1_ne]
          · by_cases hi1 : i = vMap (us[i₀.val]'i₀.isLt)
            · subst hi1; simp [hi0]
            · rw [if_neg hi0, if_neg hi1, hz_out_sA i (by rw [hsA_pair]; simp [hi0, hi1])]; ring
        · refine ⟨i₀, hact, z v_u, 0,
            z (vMap (us[(i₀.val + 1) % k]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₀.isLt)))),
            hz_nn _, le_rfl, hz_nn _, by linarith, hz_nn _, hz_dom _, ?_⟩
          ext i
          simp only [zero_smul, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
            simpBarycenter_one_eval, add_zero]
          by_cases hi0 : i = v_u
          · subst hi0; simp [hy1_ne]
          · by_cases hi2 : i = vMap (us[(i₀.val + 1) % k]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₀.isLt)))
            · subst hi2; simp [hi0]
            · rw [if_neg hi0, if_neg hi2, hz_out_sA i (by rw [hsA_pair]; simp [hi0, hi2])]; ring
      · obtain ⟨i₀, hact, _, _, hsA_eq, _⟩ :=
          hTriLookup s_A hc3 Finset.inter_subset_right hvu_sA ⟨t, ht, Finset.inter_subset_left⟩
        let u_B := us[i₀.val]'i₀.isLt
        let u_C := us[(i₀.val + 1) % k]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₀.isLt))
        have hsA_eq' : s_A = {v_u, vMap u_B, vMap u_C} := hsA_eq
        have hv01 : v_u ≠ vMap u_B := fun h => hu_not (hvMapInj h ▸ List.getElem_mem i₀.isLt)
        have hv02 : v_u ≠ vMap u_C :=
          fun h => hu_not (hvMapInj h ▸ List.getElem_mem (Nat.mod_lt _ (Nat.zero_lt_of_lt i₀.isLt)))
        have hv12 : vMap u_B ≠ vMap u_C := by
          intro hEq
          have hpair : s_A = {v_u, vMap u_C} := by
            rw [hsA_eq', hEq]; ext x; simp
          have hle2 : s_A.card ≤ 2 := by
            rw [hpair]; exact Finset.card_insert_le v_u {vMap u_C}
          omega
        have hv0_not : v_u ∉ ({vMap u_B, vMap u_C} : Finset (Fin K'.n)) := by simp [hv01, hv02]
        rw [hsA_eq', Finset.sum_insert hv0_not, Finset.sum_pair hv12] at hz_sum_sA
        refine ⟨i₀, hact, z v_u, z (vMap u_B), z (vMap u_C),
          hz_nn _, hz_nn _, hz_nn _, by linarith, hz_dom u_B, hz_dom u_C, ?_⟩
        change z = z v_u • simpBarycenter K'.n {v_u} +
          z (vMap u_B) • simpBarycenter K'.n {vMap u_B} +
          z (vMap u_C) • simpBarycenter K'.n {vMap u_C}
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter_one_eval]
        by_cases hi0 : i = v_u
        · subst hi0; rw [if_pos rfl, if_neg hv01, if_neg hv02]; ring
        · by_cases hi1 : i = vMap u_B
          · subst hi1; rw [if_neg hi0, if_pos rfl, if_neg hv12]; ring
          · by_cases hi2 : i = vMap u_C
            · subst hi2; rw [if_neg hi0, if_neg hi1, if_pos rfl]; ring
            · rw [if_neg hi0, if_neg hi1, if_neg hi2,
                hz_out_sA i (by rw [hsA_eq']; simp [hi0, hi1, hi2])]; ring
    exact ⟨hEdgeLookup, hTriLookup, hCoreDecomp⟩

  have pillar3_wall_preimage : ∀
      (K' : ZHCombMan3) (h' : Fin K'.n → ℝ) (c₁ δ : ℝ)
      (N₂ : ℕ) (tris₂ : List (CombTri N₂)) (cyc₂_m cyc₂_p : List (Fin N₂))
      (p₀ : ℝ × ℝ) (vMap : Fin N₂ → Fin K'.n) (u : Fin N₂)
      (us : List (Fin N₂)) (Q : List (ℝ × ℝ)) (mBotZOf : Fin N₂ → ℝ)
      (tChainInt : Fin N₂ → List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n))
      (wChainInt : Fin N₂ → List (Fin K'.n))
      (tChainBdry : Fin N₂ → List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n))
      (wChainBdry : Fin N₂ → List (Fin K'.n))
      (b : Bool),
      0 < δ →
      (∀ τ ∈ tris₂, τ.1 ≠ τ.2.1 ∧ τ.2.1 ≠ τ.2.2 ∧ τ.2.2 ≠ τ.1) →
      (K'.tets.map zhTetFinset).Nodup →
      (∀ t ∈ K'.tets, (zhTetFinset t).card = 4) →
      (∀ f : Finset (Fin K'.n), f.card = 3 → (∃ t ∈ K'.tets, f ⊆ zhTetFinset t) →
        (K'.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 1 ∨
        (K'.tets.filter (fun t => decide (f ⊆ zhTetFinset t))).length = 2) →
      Function.Injective vMap →
      (∀ t ∈ K'.tets, ¬ (zhTetFinset t ⊆ Finset.univ.image vMap)) →
      (∀ τ ∈ tris₂,
        let f := ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n))
        (∃ t_neg ∈ K'.tets, f ⊆ zhTetFinset t_neg ∧ ∀ w ∈ zhTetFinset t_neg \ f, h' w < c₁) ∧
        (∃ t_pos ∈ K'.tets, f ⊆ zhTetFinset t_pos ∧ ∀ w ∈ zhTetFinset t_pos \ f, c₁ < h' w)) →
      (∀ t ∈ K'.tets, (zhTetFinset t ∩ Finset.univ.image vMap).Nonempty →
        ∀ w ∈ zhTetFinset t \ Finset.univ.image vMap, 3 * δ ≤ |h' w - c₁|) →
      3 ≤ us.length →
      u ∉ us →
      (∀ idx : Fin us.length,
        (decide (u ∉ cyc₂_m ∧ u ∉ cyc₂_p) = true ∨ idx.val + 1 < us.length) →
        ∃ τ ∈ tris₂,
          (u, us[idx.val]'idx.isLt,
            us[(idx.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt))) ∈
            [(τ.1, τ.2.1, τ.2.2), (τ.2.1, τ.2.2, τ.1), (τ.2.2, τ.1, τ.2.1)]) →
      (∀ u₁ : Fin N₂, u₁ ≠ u →
        (∃ t ∈ K'.tets, ({vMap u, vMap u₁} : Finset (Fin K'.n)) ⊆ zhTetFinset t) →
        ∃ i₀ : Fin us.length, (decide (u ∉ cyc₂_m ∧ u ∉ cyc₂_p) = true ∨ i₀.val + 1 < us.length) ∧
          (u₁ = us[i₀.val]'i₀.isLt ∨
           u₁ = us[(i₀.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₀.isLt)))) →
      (∀ f : Finset (Fin K'.n), f.card = 3 → f ⊆ Finset.univ.image vMap → vMap u ∈ f →
        (∃ t ∈ K'.tets, f ⊆ zhTetFinset t) →
        ∃ i₀ : Fin us.length, (decide (u ∉ cyc₂_m ∧ u ∉ cyc₂_p) = true ∨ i₀.val + 1 < us.length) ∧
          ∃ τ ∈ tris₂,
            f = {vMap u, vMap (us[i₀.val]'i₀.isLt),
              vMap (us[(i₀.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₀.isLt)))} ∧
            ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n)) = f) →
      ((u ∉ cyc₂_m ∧ u ∉ cyc₂_p →
          ∀ v ∈ us, IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u v b
            (tChainInt v) (wChainInt v)) ∧
        ((u ∈ cyc₂_m ∨ u ∈ cyc₂_p) →
          (∀ i : Fin us.length, i.val ≠ 0 → i.val ≠ us.length - 1 →
            IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u (us[i.val]'i.isLt) b
              (tChainInt (us[i.val]'i.isLt)) (wChainInt (us[i.val]'i.isLt))) ∧
          (∀ h0 : 0 < us.length,
            IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u (us[0]'h0) b
              (tChainBdry (us[0]'h0)) (wChainBdry (us[0]'h0))) ∧
          (∀ hL : us.length - 1 < us.length,
            IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u (us[us.length - 1]'hL) b
              (tChainBdry (us[us.length - 1]'hL)) (wChainBdry (us[us.length - 1]'hL))))) →
      let C'₂ : Finset (Fin K'.n) := Finset.univ.image vMap
      let isInt := decide (u ∉ cyc₂_m ∧ u ∉ cyc₂_p)
      let wallRecs := cut2cwWallRecords h' c₁ δ C'₂ (vMap u) p₀ vMap us Q
        mBotZOf tChainInt wChainInt tChainBdry wChainBdry isInt
      ∀ t ∈ K'.tets, vMap u ∈ zhTetFinset t →
        (∀ w ∈ zhTetFinset t \ C'₂, cut2cSidePred h' c₁ b w) →
        ∀ z ∈ zhSimplexCarrier K'.n (zhTetFinset t),
        (∀ u' : Fin N₂, z (vMap u') ≤ z (vMap u)) →
        ∀ u_star ∈ Finset.univ.erase u,
        (∀ u' ∈ Finset.univ.erase u, z (vMap u') ≤ z (vMap u_star)) →
        0 < z (vMap u_star) →
        cut2cwTauExt h' c₁ δ C'₂ z < 1 - z (vMap u) + z (vMap u_star) →
        ∃ rec ∈ wallRecs, ∃ μ₀ μ₁ μ₂ μ₃ : ℝ,
          0 ≤ μ₀ ∧ 0 ≤ μ₁ ∧ 0 ≤ μ₂ ∧ 0 ≤ μ₃ ∧
          μ₀ + μ₁ + μ₂ + μ₃ = 1 ∧
          μ₀ • rec.2 0 + μ₁ • rec.2 1 + μ₂ • rec.2 2 + μ₃ • rec.2 3 = z := by
    clear pillar1_tet_and_cone flatMap_pair_get
      cut2cwWallRecords_mem_snd pillar2_flag_and_wall_fwd pillar3_link_and_core
    intro K' h' c₁ δ N₂ tris₂ cyc₂_m cyc₂_p p₀ vMap u us Q mBotZOf
      tChainInt wChainInt tChainBdry wChainBdry b
      hδ_pos hTriDist hTetsNodup hTetCard4 hFaceDeg hvMapInj hNotSubC2
      hTwoSidedTri hActiveBound hus3 hu_not hFanTri hEdgeLookup hTriLookup hChains
      C'₂ isInt wallRecs t ht hvu_t hSide z ⟨hz_nn, hz_sum, hz_supp⟩ hz_dom
      u_star hustar_mem hustar_max hustar_pos htau_lt_rho
    let k := us.length
    let v_u := vMap u
    have hv_u_C2 : v_u ∈ C'₂ := Finset.mem_image_of_mem vMap (Finset.mem_univ u)
    have hδ_ne : δ ≠ 0 := ne_of_gt hδ_pos
    have hustar_ne : u_star ≠ u := (Finset.mem_erase.mp hustar_mem).1
    have hvustar_ne : vMap u_star ≠ v_u := fun h => hustar_ne (hvMapInj h)
    have hvustar_t : vMap u_star ∈ zhTetFinset t := by
      by_contra hnot
      linarith [hz_supp (vMap u_star) hnot]
    let τ := cut2cwTauExt h' c₁ δ C'₂ z
    let ρ := 1 - z v_u + z (vMap u_star)
    have hτ_nn : 0 ≤ τ :=
      Finset.sum_nonneg fun w _ => mul_nonneg (hz_nn w) (div_nonneg (abs_nonneg _) (le_of_lt hδ_pos))
    have hρ_le1 : ρ ≤ 1 := by dsimp [ρ]; linarith [hz_dom u_star]
    obtain ⟨hTetFrom3', hSub4_all', hSwap23', hSwapPair', hUnion22', hUnion13', hCyc3'⟩ :=
      @finset_tet_helpers K'.n
    have hSub34_gen : ∀ (a b c d : Fin K'.n),
        ({a, b, c} : Finset (Fin K'.n)) ⊆ {a, b, c, d} :=
      fun a b c d => (hSub4_all' a b c d).2.2.2.1
    have hTriEdges : ∀ {a b_v c : Fin N₂} {τ_c : CombTri N₂},
        (a, b_v, c) ∈ [(τ_c.1, τ_c.2.1, τ_c.2.2), (τ_c.2.1, τ_c.2.2, τ_c.1), (τ_c.2.2, τ_c.1, τ_c.2.1)] →
        τ_c ∈ tris₂ →
        (a, b_v) ∈ [(τ_c.1, τ_c.2.1), (τ_c.2.1, τ_c.2.2), (τ_c.2.2, τ_c.1)] ∧
        (c, a) ∈ [(τ_c.1, τ_c.2.1), (τ_c.2.1, τ_c.2.2), (τ_c.2.2, τ_c.1)] ∧
        ({vMap τ_c.1, vMap τ_c.2.1, vMap τ_c.2.2} : Finset (Fin K'.n)) = {vMap a, vMap b_v, vMap c} ∧
        ({vMap τ_c.1, vMap τ_c.2.1, vMap τ_c.2.2} : Finset (Fin K'.n)).card = 3 := by
      intro a b_v c τ_c hmem hτ_in
      obtain ⟨d12, d23, d31⟩ := hTriDist τ_c hτ_in
      have hc3 : ({vMap τ_c.1, vMap τ_c.2.1, vMap τ_c.2.2} : Finset (Fin K'.n)).card = 3 :=
        Finset.card_eq_three.mpr ⟨_, _, _, hvMapInj.ne d12, hvMapInj.ne d31.symm, hvMapInj.ne d23, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact ⟨by simp, by simp, rfl, hc3⟩
      · exact ⟨by simp, by simp, ((hCyc3' _ _ _).1).symm, hc3⟩
      · exact ⟨by simp, by simp, ((hCyc3' _ _ _).2).symm, hc3⟩
    have hPrevTri : ∀ (i_arg : Fin k), (isInt = true ∨ 0 < i_arg.val) →
        let pr := (i_arg.val + k - 1) % k
        ∃ τ_R ∈ tris₂,
          (us[i_arg.val]'i_arg.isLt, u) ∈ [(τ_R.1, τ_R.2.1), (τ_R.2.1, τ_R.2.2), (τ_R.2.2, τ_R.1)] ∧
          ({vMap τ_R.1, vMap τ_R.2.1, vMap τ_R.2.2} : Finset (Fin K'.n)) =
            {v_u, vMap (us[pr]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i_arg.isLt))),
             vMap (us[i_arg.val]'i_arg.isLt)} ∧
          ({vMap τ_R.1, vMap τ_R.2.1, vMap τ_R.2.2} : Finset (Fin K'.n)).card = 3 := by
      intro i_arg hcond pr
      let p_idx : Fin k := ⟨pr, Nat.mod_lt _ (Nat.zero_lt_of_lt i_arg.isLt)⟩
      have hp_act : isInt = true ∨ p_idx.val + 1 < k := by
        rcases hcond with hT | hpos
        · exact Or.inl hT
        · right
          have hpr_eq : pr = i_arg.val - 1 := by
            dsimp [pr]
            have : i_arg.val + k - 1 = (i_arg.val - 1) + k := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          dsimp [p_idx]; omega
      have hp_next : (p_idx.val + 1) % k = i_arg.val := by
        dsimp [p_idx, pr]
        by_cases hi0 : i_arg.val = 0
        · simp [hi0, Nat.mod_eq_of_lt (by omega : k - 1 < k), show k - 1 + 1 = k from by omega]
        · have : i_arg.val + k - 1 = (i_arg.val - 1) + k := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i_arg.val - 1 < k),
            show i_arg.val - 1 + 1 = i_arg.val from by omega, Nat.mod_eq_of_lt i_arg.isLt]
      obtain ⟨τ_R, hτ_mem, hτ_cyc⟩ := hFanTri p_idx hp_act
      have hτ_cyc' : (u, us[pr]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i_arg.isLt)),
          us[i_arg.val]'i_arg.isLt) ∈
          [(τ_R.1, τ_R.2.1, τ_R.2.2), (τ_R.2.1, τ_R.2.2, τ_R.1), (τ_R.2.2, τ_R.1, τ_R.2.1)] := by
        have heq3 : (u, us[p_idx.val]'p_idx.isLt,
            us[(p_idx.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt p_idx.isLt))) =
            (u, us[pr]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i_arg.isLt)),
             us[i_arg.val]'i_arg.isLt) := by
          refine Prod.ext rfl (Prod.ext rfl ?_)
          simp [k, hp_next]
        rwa [heq3] at hτ_cyc
      obtain ⟨_, hvu_e, hset, hcard⟩ := hTriEdges hτ_cyc' hτ_mem
      exact ⟨τ_R, hτ_mem, hvu_e, hset, hcard⟩
    have hNextTri : ∀ (i_arg : Fin k), (isInt = true ∨ i_arg.val + 1 < k) →
        let nx := (i_arg.val + 1) % k
        ∃ τ_L ∈ tris₂,
          (u, us[i_arg.val]'i_arg.isLt) ∈ [(τ_L.1, τ_L.2.1), (τ_L.2.1, τ_L.2.2), (τ_L.2.2, τ_L.1)] ∧
          ({vMap τ_L.1, vMap τ_L.2.1, vMap τ_L.2.2} : Finset (Fin K'.n)) =
            {v_u, vMap (us[i_arg.val]'i_arg.isLt),
             vMap (us[nx]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i_arg.isLt)))} ∧
          ({vMap τ_L.1, vMap τ_L.2.1, vMap τ_L.2.2} : Finset (Fin K'.n)).card = 3 := by
      intro i_arg hcond nx
      obtain ⟨τ_L, hτ_mem, hτ_cyc⟩ := hFanTri i_arg hcond
      obtain ⟨huv_e, _, hset, hcard⟩ := hTriEdges hτ_cyc hτ_mem
      exact ⟨τ_L, hτ_mem, huv_e, hset, hcard⟩
    have hMatchPair : ∀ (rec : Cut2CWTetRec K'.n) (p₀_v p₁_v p_a p_b : Fin K'.n → ℝ)
        (μ₀ μ₁ μ_a μ_b : ℝ),
        rec ∈ wallRecs →
        rec.2 0 = p₀_v → rec.2 1 = p₁_v →
        ((rec.2 2 = p_a ∧ rec.2 3 = p_b) ∨ (rec.2 2 = p_b ∧ rec.2 3 = p_a)) →
        0 ≤ μ₀ → 0 ≤ μ₁ → 0 ≤ μ_a → 0 ≤ μ_b →
        μ₀ + μ₁ + μ_a + μ_b = 1 →
        μ₀ • p₀_v + μ₁ • p₁_v + μ_a • p_a + μ_b • p_b = z →
        ∃ rec' ∈ wallRecs, ∃ a₀ a₁ a₂ a₃ : ℝ,
          0 ≤ a₀ ∧ 0 ≤ a₁ ∧ 0 ≤ a₂ ∧ 0 ≤ a₃ ∧ a₀ + a₁ + a₂ + a₃ = 1 ∧
          a₀ • rec'.2 0 + a₁ • rec'.2 1 + a₂ • rec'.2 2 + a₃ • rec'.2 3 = z := by
      intro rec p₀_v p₁_v p_a p_b μ₀ μ₁ μ_a μ_b hrec h0 h1 h23 hm0 hm1 hma hmb hsum heval
      rcases h23 with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · refine ⟨rec, hrec, μ₀, μ₁, μ_a, μ_b, hm0, hm1, hma, hmb, hsum, ?_⟩
        rw [h0, h1, h2, h3]; exact heval
      · refine ⟨rec, hrec, μ₀, μ₁, μ_b, μ_a, hm0, hm1, hmb, hma, by linarith, ?_⟩
        rw [h0, h1, h2, h3, ← heval]; abel
    let s_A := zhTetFinset t ∩ C'₂
    let s_B := zhTetFinset t \ C'₂
    have hsBA_union : s_B ∪ s_A = zhTetFinset t := Finset.sdiff_union_inter _ _
    have hsBA_disj : Disjoint s_B s_A := Finset.disjoint_sdiff_inter _ _
    have hcard_sum : s_B.card + s_A.card = 4 := by
      rw [← Finset.card_union_of_disjoint hsBA_disj, hsBA_union, hTetCard4 t ht]
    have hvu_sA : v_u ∈ s_A := Finset.mem_inter.mpr ⟨hvu_t, hv_u_C2⟩
    have hvustar_sA : vMap u_star ∈ s_A :=
      Finset.mem_inter.mpr ⟨hvustar_t, Finset.mem_image_of_mem vMap (Finset.mem_univ u_star)⟩
    have hsA_ge2 : 2 ≤ s_A.card := by
      have hsub : ({v_u, vMap u_star} : Finset (Fin K'.n)) ⊆ s_A := by
        intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      have hc2 : ({v_u, vMap u_star} : Finset (Fin K'.n)).card = 2 :=
        Finset.card_eq_two.mpr ⟨v_u, vMap u_star, hvustar_ne.symm, rfl⟩
      rw [← hc2]; exact Finset.card_le_card hsub
    have hsA_lt4 : s_A.card < 4 := by
      rw [← hTetCard4 t ht]
      refine Finset.card_lt_card ⟨Finset.inter_subset_left, ?_⟩
      intro hsub
      exact hNotSubC2 t ht (fun x hx => (Finset.mem_inter.mp (hsub hx)).2)
    have hne_inter : (zhTetFinset t ∩ C'₂).Nonempty := ⟨v_u, hvu_sA⟩
    have hBound_t := hActiveBound t ht hne_inter
    have hMkWall := fun (idx_arg : Fin us.length) =>
      cut2cwWallRecords_mk_snd h' c₁ δ C'₂ v_u p₀ vMap us Q mBotZOf
        tChainInt wChainInt tChainBdry wChainBdry isInt idx_arg
    have hsA_cases : s_A.card = 2 ∨ s_A.card = 3 := by omega
    rcases hsA_cases with hcA2 | hcA3
    · have hcB2 : s_B.card = 2 := by omega
      have hsA_eq : s_A = {v_u, vMap u_star} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
        · rw [hcA2, Finset.card_eq_two.mpr ⟨v_u, vMap u_star, hvustar_ne.symm, rfl⟩]
      obtain ⟨i, hv_ustar⟩ : ∃ i : Fin us.length, us[i.val]'i.isLt = u_star := by
        obtain ⟨i₀, _, hcases⟩ :=
          hEdgeLookup u_star hustar_ne ⟨t, ht, by rw [← hsA_eq]; exact Finset.inter_subset_left⟩
        rcases hcases with h1 | h2
        · exact ⟨i₀, h1.symm⟩
        · exact ⟨⟨(i₀.val + 1) % us.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i₀.isLt)⟩, h2.symm⟩
      let v := us[i.val]'i.isLt
      let v_v := vMap v
      have hvv_eq : v_v = vMap u_star := by dsimp [v_v, v]; rw [hv_ustar]
      have hvu_ne_vv : v_u ≠ v_v := by rw [hvv_eq]; exact hvustar_ne.symm
      have hvv_C2 : v_v ∈ C'₂ := Finset.mem_image_of_mem vMap (Finset.mem_univ v)
      obtain ⟨w_p, w_q, hwpq_ne, hsB_pq⟩ := Finset.card_eq_two.mp hcB2
      have hwp_in : w_p ∈ s_B := by rw [hsB_pq]; simp
      have hSide_ex : ∃ z_ext ∈ zhTetFinset t \ C'₂, cut2cSidePred h' c₁ b z_ext :=
        ⟨w_p, hwp_in, hSide w_p hwp_in⟩
      have hFindRim22 : ∀ w₁ ∈ s_B, ∃ rec ∈ wallRecs,
          rec.2 0 = simpBarycenter K'.n {v_u} ∧
          rec.2 1 = simpBarycenter K'.n {v_u, v_v} ∧
          ((rec.2 2 = cut2cFlagPt K'.n h' c₁ δ C'₂ {v_u, v_v, w₁} ∧
            rec.2 3 = cut2cFlagPt K'.n h' c₁ δ C'₂ (zhTetFinset t)) ∨
           (rec.2 2 = cut2cFlagPt K'.n h' c₁ δ C'₂ (zhTetFinset t) ∧
            rec.2 3 = cut2cFlagPt K'.n h' c₁ δ C'₂ {v_u, v_v, w₁})) := by
        intro w₁ hw₁_sB
        by_cases hBdryEdge : isInt = false ∧ (i.val = 0 ∨ i.val = us.length - 1)
        · rcases hBdryEdge with ⟨hisF, hi0 | hiL⟩
          · have hu_bdry : u ∈ cyc₂_m ∨ u ∈ cyc₂_p :=
              Classical.byContradiction fun h =>
                of_decide_eq_false hisF ⟨fun hm => h (Or.inl hm), fun hp => h (Or.inr hp)⟩
            have h0_lt : 0 < us.length := by omega
            have hv_0 : v = us[0]'h0_lt := by simp [v, hi0]
            have hCB : IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u v b
                (tChainBdry v) (wChainBdry v) := by
              rw [hv_0]; exact (hChains.2 hu_bdry).2.1 h0_lt
            have hm1 : 1 ≤ (tChainBdry v).length := hCB.1
            have hmw : (wChainBdry v).length = (tChainBdry v).length := hCB.2.1
            have ht_in_tC : t ∈ tChainBdry v :=
              (hCB.2.2.2.2.2.1 t).mp
                ⟨ht, by rw [← hvv_eq] at hsA_eq; rw [← hsA_eq]; exact Finset.inter_subset_left, hSide_ex⟩
            obtain ⟨a, ha_lt, rfl⟩ := List.mem_iff_getElem.mp ht_in_tC
            have ha1_lt : a + 1 < (wChainBdry v).length := by
              by_contra hge
              have ha_last : a = (tChainBdry v).length - 1 := by omega
              obtain ⟨τ_L, hτL_mem, hτL_edge, _, hτL_c3⟩ :=
                hNextTri i (Or.inr (by dsimp [k]; omega))
              have hLastEq := hCB.2.2.2.2.2.2.2.2 τ_L hτL_mem (Or.inl hτL_edge) (by omega) (by omega)
              have hSub3 : ({vMap τ_L.1, vMap τ_L.2.1, vMap τ_L.2.2} : Finset (Fin K'.n)) ⊆ s_A := by
                intro x hx
                refine Finset.mem_inter.mpr ⟨?_, ?_⟩
                · rw [show (tChainBdry v)[a] = (tChainBdry v)[(tChainBdry v).length - 1] from by simp [ha_last],
                    hLastEq]
                  exact hSub34_gen _ _ _ _ hx
                · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl | rfl <;> exact Finset.mem_image_of_mem vMap (Finset.mem_univ _)
              have hle : 3 ≤ s_A.card := by rw [← hτL_c3]; exact Finset.card_le_card hSub3
              omega
            have hTetEq := hCB.2.2.2.2.2.2.2.1 a ha1_lt ha_lt
            have hw1_cases :
                w₁ = (wChainBdry v)[a]'(Nat.lt_of_succ_lt ha1_lt) ∨
                w₁ = (wChainBdry v)[a + 1]'ha1_lt := by
              have hw1_in : w₁ ∈ zhTetFinset ((tChainBdry v)[a]'ha_lt) := (Finset.mem_sdiff.mp hw₁_sB).1
              have hw1_notC : w₁ ∉ C'₂ := (Finset.mem_sdiff.mp hw₁_sB).2
              rw [hTetEq] at hw1_in
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw1_in
              rcases hw1_in with rfl | rfl | hwa | hwa1
              · exact absurd hv_u_C2 hw1_notC
              · exact absurd hvv_C2 hw1_notC
              · exact Or.inl hwa
              · exact Or.inr hwa1
            obtain ⟨hbrim_len, hbrim_get⟩ :=
              bdryEdgeRimSimps_props v_u v_v (tChainBdry v) (wChainBdry v) hmw
            have hcondL : isInt = true ∨ i.val + 1 < us.length := Or.inr (by omega)
            have hMkL := ((hMkWall i).2 hcondL
              (cut2cBdryEdgeRimSimps v_u v_v (tChainBdry v) (wChainBdry v))
              (if_pos ⟨hisF, hi0⟩).symm).2
            rcases hw1_cases with rfl | rfl
            · obtain ⟨rec, hrec_m, hr0, hr1, hr2, hr3⟩ :=
                hMkL (2 * a) (by dsimp only [v_u, v_v, v] at hbrim_len ha1_lt ⊢; omega)
              obtain ⟨hg0, hg1⟩ := hbrim_get a (by omega)
              refine ⟨rec, hrec_m, hr0, hr1, Or.inl ⟨?_, ?_⟩⟩
              · rw [hr2]; simpa [v_u, v_v, v] using congrArg (cut2cFlagPt K'.n h' c₁ δ C'₂) hg0
              · rw [hr3]; simpa [v_u, v_v, v] using congrArg (cut2cFlagPt K'.n h' c₁ δ C'₂) hg1
            · obtain ⟨rec, hrec_m, hr0, hr1, hr2, hr3⟩ :=
                hMkL (2 * a + 1) (by dsimp only [v_u, v_v, v] at hbrim_len ha1_lt ⊢; omega)
              have hg0 := (hbrim_get a (by omega)).2
              have hg1 := (hbrim_get (a + 1) ha1_lt).1
              have hidx1 : 2 * a + 1 + 1 = 2 * (a + 1) := by omega
              refine ⟨rec, hrec_m, hr0, hr1, Or.inr ⟨?_, ?_⟩⟩
              · rw [hr2]; simpa [v_u, v_v, v] using congrArg (cut2cFlagPt K'.n h' c₁ δ C'₂) hg0
              · rw [hr3]; simpa [v_u, v_v, v, hidx1] using congrArg (cut2cFlagPt K'.n h' c₁ δ C'₂) hg1
          · have hu_bdry : u ∈ cyc₂_m ∨ u ∈ cyc₂_p :=
              Classical.byContradiction fun h =>
                of_decide_eq_false hisF ⟨fun hm => h (Or.inl hm), fun hp => h (Or.inr hp)⟩
            have hL_lt : us.length - 1 < us.length := by omega
            have hv_L : v = us[us.length - 1]'hL_lt := by simp [v, hiL]
            have hCB : IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u v b
                (tChainBdry v) (wChainBdry v) := by
              rw [hv_L]; exact (hChains.2 hu_bdry).2.2 hL_lt
            have hm1 : 1 ≤ (tChainBdry v).length := hCB.1
            have hmw : (wChainBdry v).length = (tChainBdry v).length := hCB.2.1
            have ht_in_tC : t ∈ tChainBdry v :=
              (hCB.2.2.2.2.2.1 t).mp
                ⟨ht, by rw [← hvv_eq] at hsA_eq; rw [← hsA_eq]; exact Finset.inter_subset_left, hSide_ex⟩
            obtain ⟨a, ha_lt, rfl⟩ := List.mem_iff_getElem.mp ht_in_tC
            have ha1_lt : a + 1 < (wChainBdry v).length := by
              by_contra hge
              have ha_last : a = (tChainBdry v).length - 1 := by omega
              obtain ⟨τ_R, hτR_mem, hτR_edge, _, hτR_c3⟩ :=
                hPrevTri i (Or.inr (by omega))
              have hLastEq := hCB.2.2.2.2.2.2.2.2 τ_R hτR_mem (Or.inr hτR_edge) (by omega) (by omega)
              have hSub3 : ({vMap τ_R.1, vMap τ_R.2.1, vMap τ_R.2.2} : Finset (Fin K'.n)) ⊆ s_A := by
                intro x hx
                refine Finset.mem_inter.mpr ⟨?_, ?_⟩
                · rw [show (tChainBdry v)[a] = (tChainBdry v)[(tChainBdry v).length - 1] from by simp [ha_last],
                    hLastEq]
                  exact hSub34_gen _ _ _ _ hx
                · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl | rfl <;> exact Finset.mem_image_of_mem vMap (Finset.mem_univ _)
              have hle : 3 ≤ s_A.card := by rw [← hτR_c3]; exact Finset.card_le_card hSub3
              omega
            have hTetEq := hCB.2.2.2.2.2.2.2.1 a ha1_lt ha_lt
            have hw1_cases :
                w₁ = (wChainBdry v)[a]'(Nat.lt_of_succ_lt ha1_lt) ∨
                w₁ = (wChainBdry v)[a + 1]'ha1_lt := by
              have hw1_in : w₁ ∈ zhTetFinset ((tChainBdry v)[a]'ha_lt) := (Finset.mem_sdiff.mp hw₁_sB).1
              have hw1_notC : w₁ ∉ C'₂ := (Finset.mem_sdiff.mp hw₁_sB).2
              rw [hTetEq] at hw1_in
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw1_in
              rcases hw1_in with rfl | rfl | hwa | hwa1
              · exact absurd hv_u_C2 hw1_notC
              · exact absurd hvv_C2 hw1_notC
              · exact Or.inl hwa
              · exact Or.inr hwa1
            obtain ⟨hbrim_len, hbrim_get⟩ :=
              bdryEdgeRimSimps_props v_u v_v (tChainBdry v) (wChainBdry v) hmw
            have hcondR : isInt = true ∨ 0 < i.val := Or.inr (by omega)
            have hMkR := ((hMkWall i).1 hcondR
              (cut2cBdryEdgeRimSimps v_u v_v (tChainBdry v) (wChainBdry v))
              (if_pos ⟨hisF, hiL⟩).symm).2
            rcases hw1_cases with rfl | rfl
            · obtain ⟨rec, hrec_m, hr0, hr1, hr2, hr3⟩ :=
                hMkR (2 * a) (by dsimp only [v_u, v_v, v] at hbrim_len ha1_lt ⊢; omega)
              obtain ⟨hg0, hg1⟩ := hbrim_get a (by omega)
              refine ⟨rec, hrec_m, hr0, hr1, Or.inr ⟨?_, ?_⟩⟩
              · rw [hr2]; simpa [v_u, v_v, v] using congrArg (cut2cFlagPt K'.n h' c₁ δ C'₂) hg1
              · rw [hr3]; simpa [v_u, v_v, v] using congrArg (cut2cFlagPt K'.n h' c₁ δ C'₂) hg0
            · obtain ⟨rec, hrec_m, hr0, hr1, hr2, hr3⟩ :=
                hMkR (2 * a + 1) (by dsimp only [v_u, v_v, v] at hbrim_len ha1_lt ⊢; omega)
              have hg0 := (hbrim_get a (by omega)).2
              have hg1 := (hbrim_get (a + 1) ha1_lt).1
              have hidx1 : 2 * a + 1 + 1 = 2 * (a + 1) := by omega
              refine ⟨rec, hrec_m, hr0, hr1, Or.inl ⟨?_, ?_⟩⟩
              · rw [hr2]; simpa [v_u, v_v, v, hidx1] using congrArg (cut2cFlagPt K'.n h' c₁ δ C'₂) hg1
              · rw [hr3]; simpa [v_u, v_v, v] using congrArg (cut2cFlagPt K'.n h' c₁ δ C'₂) hg0
        · have hcondR : isInt = true ∨ 0 < i.val := by
            by_cases hIntB : isInt = true
            · exact Or.inl hIntB
            · have hisF : isInt = false := Bool.eq_false_iff.mpr hIntB
              have hne0 : i.val ≠ 0 := fun h0 => hBdryEdge ⟨hisF, Or.inl h0⟩
              exact Or.inr (Nat.pos_of_ne_zero hne0)
          have hcondL : isInt = true ∨ i.val + 1 < us.length := by
            by_cases hIntB : isInt = true
            · exact Or.inl hIntB
            · have hisF : isInt = false := Bool.eq_false_iff.mpr hIntB
              have hneL : i.val ≠ us.length - 1 := fun hL => hBdryEdge ⟨hisF, Or.inr hL⟩
              exact Or.inr (by have := i.isLt; omega)
          have hNotBdryR : ¬ (isInt = false ∧ i.val = us.length - 1) :=
            fun ⟨hf, hL⟩ => hBdryEdge ⟨hf, Or.inr hL⟩
          have hNotBdryL : ¬ (isInt = false ∧ i.val = 0) :=
            fun ⟨hf, h0⟩ => hBdryEdge ⟨hf, Or.inl h0⟩
          have hCI : IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u v b
              (tChainInt v) (wChainInt v) := by
            by_cases hIntB : isInt = true
            · exact hChains.1 (of_decide_eq_true hIntB) v (List.getElem_mem i.isLt)
            · have hisF : isInt = false := Bool.eq_false_iff.mpr hIntB
              have hu_bdry : u ∈ cyc₂_m ∨ u ∈ cyc₂_p :=
                Classical.byContradiction fun h =>
                  of_decide_eq_false hisF ⟨fun hm => h (Or.inl hm), fun hp => h (Or.inr hp)⟩
              exact (hChains.2 hu_bdry).1 i
                (fun h0 => hNotBdryL ⟨hisF, h0⟩) (fun hL => hNotBdryR ⟨hisF, hL⟩)
          have htC2 : 2 ≤ (tChainInt v).length := hCI.2.2.2.1
          have hmw : (wChainInt v).length + 1 = (tChainInt v).length := hCI.2.2.2.2.1
          have ht_in_tC : t ∈ tChainInt v :=
            (hCI.2.2.2.2.2.2.2.2.1 t).mp
              ⟨ht, by rw [← hvv_eq] at hsA_eq; rw [← hsA_eq]; exact Finset.inter_subset_left, hSide_ex⟩
          obtain ⟨idx_t, hidx_lt, rfl⟩ := List.mem_iff_getElem.mp ht_in_tC
          have hidx_ne0 : idx_t ≠ 0 := by
            intro h0
            obtain ⟨τ_R, hτR_mem, hτR_edge, _, hτR_c3⟩ := hPrevTri i hcondR
            have h0Eq := hCI.2.2.2.2.2.2.2.2.2.1 τ_R hτR_mem hτR_edge (by omega) (by omega)
            have hSub3 : ({vMap τ_R.1, vMap τ_R.2.1, vMap τ_R.2.2} : Finset (Fin K'.n)) ⊆ s_A := by
              intro x hx
              refine Finset.mem_inter.mpr ⟨?_, ?_⟩
              · rw [show (tChainInt v)[idx_t] = (tChainInt v)[0] from by simp [h0], h0Eq]
                exact hSub34_gen _ _ _ _ hx
              · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl | rfl <;> exact Finset.mem_image_of_mem vMap (Finset.mem_univ _)
            have hle : 3 ≤ s_A.card := by rw [← hτR_c3]; exact Finset.card_le_card hSub3
            omega
          have hidx_nem : idx_t ≠ (wChainInt v).length := by
            intro hm_eq
            obtain ⟨τ_L, hτL_mem, hτL_edge, _, hτL_c3⟩ := hNextTri i hcondL
            have hLEq := hCI.2.2.2.2.2.2.2.2.2.2.2 τ_L hτL_mem hτL_edge (by omega) (by omega)
            have hSub3 : ({vMap τ_L.1, vMap τ_L.2.1, vMap τ_L.2.2} : Finset (Fin K'.n)) ⊆ s_A := by
              intro x hx
              refine Finset.mem_inter.mpr ⟨?_, ?_⟩
              · have ht_last : idx_t = (tChainInt v).length - 1 := by omega
                rw [show (tChainInt v)[idx_t] = (tChainInt v)[(tChainInt v).length - 1] from by simp [ht_last],
                  hLEq]
                exact hSub34_gen _ _ _ _ hx
              · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl | rfl <;> exact Finset.mem_image_of_mem vMap (Finset.mem_univ _)
            have hle : 3 ≤ s_A.card := by rw [← hτL_c3]; exact Finset.card_le_card hSub3
            omega
          let d := idx_t - 1
          have hd1_eq : d + 1 = idx_t := by omega
          have hd1_lt : d + 1 < (wChainInt v).length := by omega
          have hTetD := hCI.2.2.2.2.2.2.2.2.2.2.1 d hd1_lt (by omega)
          have hTetD' : zhTetFinset ((tChainInt v)[idx_t]'hidx_lt) =
              {v_u, v_v, (wChainInt v)[d]'(Nat.lt_of_succ_lt hd1_lt), (wChainInt v)[d + 1]'hd1_lt} := by
            simpa [hd1_eq] using hTetD
          have hw1_cases :
              w₁ = (wChainInt v)[d]'(Nat.lt_of_succ_lt hd1_lt) ∨
              w₁ = (wChainInt v)[d + 1]'hd1_lt := by
            have hw1_in : w₁ ∈ zhTetFinset ((tChainInt v)[idx_t]'hidx_lt) := (Finset.mem_sdiff.mp hw₁_sB).1
            have hw1_notC : w₁ ∉ C'₂ := (Finset.mem_sdiff.mp hw₁_sB).2
            rw [hTetD'] at hw1_in
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw1_in
            rcases hw1_in with rfl | rfl | hwd | hwd1
            · exact absurd hv_u_C2 hw1_notC
            · exact absurd hvv_C2 hw1_notC
            · exact Or.inl hwd
            · exact Or.inr hwd1
          obtain ⟨hfull_len, hfull_ev, hfull_od⟩ :=
            intEdgeRimSimps_props v_u v_v (tChainInt v) (wChainInt v) hmw
          let full := cut2cIntEdgeRimSimps v_u v_v (tChainInt v) (wChainInt v)
          let rim_R := (full.take ((wChainInt v).length + 1)).reverse
          let rim_L := full.drop (wChainInt v).length
          have hrimR_len : rim_R.length = (wChainInt v).length + 1 := by
            dsimp [rim_R, full]; rw [List.length_reverse, List.length_take_of_le (by omega)]
          have hrimL_len : rim_L.length = (wChainInt v).length + 1 := by
            dsimp [rim_L, full]; rw [List.length_drop, hfull_len]; omega
          have hrimR_get : ∀ (j : ℕ) (hj : j < (wChainInt v).length + 1),
              rim_R[j]'(by omega) = full[(wChainInt v).length - j]'(by dsimp [full]; omega) := by
            intro j hj; dsimp [rim_R]; rw [List.getElem_reverse]
            have htk : (full.take ((wChainInt v).length + 1)).length = (wChainInt v).length + 1 := by
              dsimp [full]; exact List.length_take_of_le (by omega)
            simp [htk, show (wChainInt v).length + 1 - 1 - j = (wChainInt v).length - j from by omega]
          have hrimL_get : ∀ (j : ℕ) (hj : j < (wChainInt v).length + 1),
              rim_L[j]'(by omega) = full[(wChainInt v).length + j]'(by dsimp [full]; omega) := by
            intro j hj; dsimp [rim_L]; simp
          have hMkR := ((hMkWall i).1 hcondR rim_R (if_neg hNotBdryR).symm).2
          have hMkL := ((hMkWall i).2 hcondL rim_L (if_neg hNotBdryL).symm).2
          have hRouteQ : ∀ (q : ℕ) (hq : q < 2 * (wChainInt v).length),
              ∃ rec ∈ wallRecs,
                rec.2 0 = simpBarycenter K'.n {v_u} ∧
                rec.2 1 = simpBarycenter K'.n {v_u, v_v} ∧
                rec.2 2 = cut2cFlagPt K'.n h' c₁ δ C'₂ (full[q]'(by dsimp [full]; omega)) ∧
                rec.2 3 = cut2cFlagPt K'.n h' c₁ δ C'₂ (full[q + 1]'(by dsimp [full]; omega)) := by
            intro q hq
            by_cases hqm : q < (wChainInt v).length
            · obtain ⟨rec, hrec_m, hr0, hr1, hr2, hr3⟩ :=
                hMkR ((wChainInt v).length - 1 - q) (by omega)
              have hs0 : rim_R[(wChainInt v).length - 1 - q]'(by omega) =
                  full[q + 1]'(by dsimp [full]; omega) := by
                rw [hrimR_get ((wChainInt v).length - 1 - q) (by omega)]; congr 1; omega
              have hs1 : rim_R[(wChainInt v).length - 1 - q + 1]'(by omega) =
                  full[q]'(by dsimp [full]; omega) := by
                rw [hrimR_get ((wChainInt v).length - 1 - q + 1) (by omega)]; congr 1; omega
              refine ⟨rec, hrec_m, hr0, hr1, ?_, ?_⟩
              · rw [hr2]; simpa [rim_R, full, v_u, v_v, v] using congrArg (cut2cFlagPt K'.n h' c₁ δ C'₂) hs1
              · rw [hr3]; simpa [rim_R, full, v_u, v_v, v] using congrArg (cut2cFlagPt K'.n h' c₁ δ C'₂) hs0
            · obtain ⟨rec, hrec_m, hr0, hr1, hr2, hr3⟩ :=
                hMkL (q - (wChainInt v).length) (by omega)
              have hs0 : rim_L[q - (wChainInt v).length]'(by omega) =
                  full[q]'(by dsimp [full]; omega) := by
                rw [hrimL_get (q - (wChainInt v).length) (by omega)]; congr 1; omega
              have hs1 : rim_L[q - (wChainInt v).length + 1]'(by omega) =
                  full[q + 1]'(by dsimp [full]; omega) := by
                rw [hrimL_get (q - (wChainInt v).length + 1) (by omega)]; congr 1; omega
              refine ⟨rec, hrec_m, hr0, hr1, ?_, ?_⟩
              · rw [hr2]; simpa [rim_L, full, v_u, v_v, v] using congrArg (cut2cFlagPt K'.n h' c₁ δ C'₂) hs0
              · rw [hr3]; simpa [rim_L, full, v_u, v_v, v] using congrArg (cut2cFlagPt K'.n h' c₁ δ C'₂) hs1
          rcases hw1_cases with rfl | rfl
          · obtain ⟨rec, hrec_mem, hr0, hr1, hr2, hr3⟩ := hRouteQ (2 * d + 1) (by omega)
            have hfq := hfull_od d (Nat.lt_of_succ_lt hd1_lt)
            have hfq1 : full[2 * d + 1 + 1]'(by dsimp [full]; omega) =
                zhTetFinset ((tChainInt v)[idx_t]'hidx_lt) := by
              have hev := hfull_ev (d + 1) (by omega)
              have h2d : 2 * d + 1 + 1 = 2 * (d + 1) := by omega
              simpa [full, h2d, hd1_eq] using hev
            refine ⟨rec, hrec_mem, hr0, hr1, Or.inl ⟨?_, ?_⟩⟩
            · rw [hr2]; simpa [full] using congrArg (cut2cFlagPt K'.n h' c₁ δ C'₂) hfq
            · rw [hr3, hfq1]
          · obtain ⟨rec, hrec_mem, hr0, hr1, hr2, hr3⟩ := hRouteQ (2 * d + 2) (by omega)
            have hfq : full[2 * d + 2]'(by dsimp [full]; omega) =
                zhTetFinset ((tChainInt v)[idx_t]'hidx_lt) := by
              have hev := hfull_ev (d + 1) (by omega)
              have h2d : 2 * d + 2 = 2 * (d + 1) := by omega
              simpa [full, h2d, hd1_eq] using hev
            have hfq1 : full[2 * d + 2 + 1]'(by dsimp [full]; omega) =
                {v_u, v_v, (wChainInt v)[d + 1]'hd1_lt} := by
              have hod := hfull_od (d + 1) hd1_lt
              have h2d : 2 * d + 2 + 1 = 2 * (d + 1) + 1 := by omega
              simpa [full, h2d] using hod
            refine ⟨rec, hrec_mem, hr0, hr1, Or.inr ⟨?_, ?_⟩⟩
            · rw [hr2, hfq]
            · rw [hr3, hfq1]
      obtain ⟨w₁, w₂, hw12_ne, hsB_12, hOrdBeta⟩ :
          ∃ w₁ w₂ : Fin K'.n, w₁ ≠ w₂ ∧ s_B = {w₁, w₂} ∧
            z w₂ / (δ / |h' w₂ - c₁|) ≤ z w₁ / (δ / |h' w₁ - c₁|) := by
        by_cases hcmp : z w_q / (δ / |h' w_q - c₁|) ≤ z w_p / (δ / |h' w_p - c₁|)
        · exact ⟨w_p, w_q, hwpq_ne, hsB_pq, hcmp⟩
        · exact ⟨w_q, w_p, hwpq_ne.symm, hsB_pq.trans (hSwapPair' _ _), by linarith⟩
      have hw1_sB : w₁ ∈ s_B := by rw [hsB_12]; simp
      have hw2_sB : w₂ ∈ s_B := by rw [hsB_12]; simp
      have hw1_notC : w₁ ∉ C'₂ := (Finset.mem_sdiff.mp hw1_sB).2
      have hw2_notC : w₂ ∉ C'₂ := (Finset.mem_sdiff.mp hw2_sB).2
      have hAbs1_pos : 0 < |h' w₁ - c₁| := by linarith [hBound_t w₁ hw1_sB]
      have hAbs2_pos : 0 < |h' w₂ - c₁| := by linarith [hBound_t w₂ hw2_sB]
      let lam₁ := δ / |h' w₁ - c₁|
      let lam₂ := δ / |h' w₂ - c₁|
      have hlam1_pos : 0 < lam₁ := div_pos hδ_pos hAbs1_pos
      have hlam2_pos : 0 < lam₂ := div_pos hδ_pos hAbs2_pos
      have hlam1_ne : lam₁ ≠ 0 := ne_of_gt hlam1_pos
      have hlam2_ne : lam₂ ≠ 0 := ne_of_gt hlam2_pos
      let β₁ := z w₁ / lam₁
      let β₂ := z w₂ / lam₂
      have hβ1_nn : 0 ≤ β₁ := div_nonneg (hz_nn w₁) (le_of_lt hlam1_pos)
      have hβ2_nn : 0 ≤ β₂ := div_nonneg (hz_nn w₂) (le_of_lt hlam2_pos)
      have hβ2_le_β1 : β₂ ≤ β₁ := hOrdBeta
      have hTetSetEq : zhTetFinset t = {v_u, v_v, w₁, w₂} := by
        rw [← hsBA_union, hsB_12, hsA_eq, ← hvv_eq]
        exact hUnion22' v_u v_v w₁ w₂
      have hv0w1 : v_u ≠ w₁ := fun h => hw1_notC (h ▸ hv_u_C2)
      have hv0w2 : v_u ≠ w₂ := fun h => hw2_notC (h ▸ hv_u_C2)
      have hv1w1 : v_v ≠ w₁ := fun h => hw1_notC (h ▸ hvv_C2)
      have hv1w2 : v_v ≠ w₂ := fun h => hw2_notC (h ▸ hvv_C2)
      have hβ_sum : β₁ + β₂ = τ := by
        have hTauSub : τ = ∑ y ∈ s_B, z y * (|h' y - c₁| / δ) := by
          dsimp [τ, cut2cwTauExt]
          refine (Finset.sum_subset ?_ ?_).symm
          · intro y hy
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, (Finset.mem_sdiff.mp hy).2⟩
          · intro y hy hynot
            have hynot_t : y ∉ zhTetFinset t :=
              fun hyt => hynot (Finset.mem_sdiff.mpr ⟨hyt, (Finset.mem_sdiff.mp hy).2⟩)
            rw [hz_supp y hynot_t, zero_mul]
        rw [hTauSub, hsB_12, Finset.sum_pair hw12_ne]
        dsimp [β₁, β₂, lam₁, lam₂]
        have hne1 : |h' w₁ - c₁| ≠ 0 := ne_of_gt hAbs1_pos
        have hne2 : |h' w₂ - c₁| ≠ 0 := ne_of_gt hAbs2_pos
        field_simp [hne1, hne2, hδ_ne]
      have hz_sum4 : z v_u + z v_v + z w₁ + z w₂ = 1 := by
        have h1 : ∑ x ∈ zhTetFinset t, z x = 1 := by
          rw [← hz_sum]
          exact Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => hz_supp x hx)
        have hv0_not : v_u ∉ ({v_v, w₁, w₂} : Finset (Fin K'.n)) := by
          simp [hvu_ne_vv, hv0w1, hv0w2]
        have hv1_not : v_v ∉ ({w₁, w₂} : Finset (Fin K'.n)) := by
          simp [hv1w1, hv1w2]
        rw [hTetSetEq, Finset.sum_insert hv0_not, Finset.sum_insert hv1_not,
          Finset.sum_pair hw12_ne] at h1
        linarith
      have hρ_vv : ρ = 1 - z v_u + z v_v := by dsimp [ρ]; rw [hvv_eq]
      obtain ⟨rec, hrec_mem, hr0, hr1, hr23⟩ := hFindRim22 w₁ hw1_sB
      refine hMatchPair rec
        (simpBarycenter K'.n {v_u})
        (simpBarycenter K'.n {v_u, v_v})
        (cut2cFlagPt K'.n h' c₁ δ C'₂ {v_u, v_v, w₁})
        (cut2cFlagPt K'.n h' c₁ δ C'₂ (zhTetFinset t))
        (1 - ρ) (ρ - τ) (β₁ - β₂) (2 * β₂)
        hrec_mem hr0 hr1 hr23
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) ?_
      ext idx
      rw [hTetSetEq]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        simpBarycenter_one_eval,
        simpBarycenter_two_eval hvu_ne_vv,
        cut2cFlagPt_21_eval h' c₁ δ C'₂ hv_u_C2 hvv_C2 hvu_ne_vv hw1_notC,
        cut2cFlagPt_22_eval h' c₁ δ C'₂ hv_u_C2 hvv_C2 hvu_ne_vv hw1_notC hw2_notC hw12_ne]
      have hzw1 : β₁ * lam₁ = z w₁ := div_mul_cancel₀ (z w₁) hlam1_ne
      have hzw2 : β₂ * lam₂ = z w₂ := div_mul_cancel₀ (z w₂) hlam2_ne
      by_cases hi0 : idx = v_u
      · subst idx
        simp only [↓reduceIte, hvu_ne_vv, hv0w1, hv0w2, add_zero]
        linarith [hβ_sum, hzw1, hzw2, hz_sum4, hρ_vv]
      · by_cases hi1 : idx = v_v
        · subst idx
          simp only [if_neg hi0, ↓reduceIte, hv1w1, hv1w2, zero_add, add_zero]
          linarith [hβ_sum, hzw1, hzw2, hz_sum4, hρ_vv]
        · by_cases hiw1 : idx = w₁
          · subst idx
            simp only [if_neg hi0, if_neg hi1, ↓reduceIte, hw12_ne, zero_add, add_zero]
            linarith [hzw1]
          · by_cases hiw2 : idx = w₂
            · subst idx
              simp only [if_neg hi0, if_neg hi1, if_neg hiw1, ↓reduceIte, zero_add, add_zero]
              linarith [hzw2]
            · simp only [if_neg hi0, if_neg hi1, if_neg hiw1, if_neg hiw2, add_zero, mul_zero]
              exact (hz_supp idx (by rw [hTetSetEq]; simp [hi0, hi1, hiw1, hiw2])).symm
    · have hcB1 : s_B.card = 1 := by omega
      obtain ⟨w₀, hsB_eq⟩ := Finset.card_eq_one.mp hcB1
      have hw0_sB : w₀ ∈ s_B := by rw [hsB_eq]; simp
      have hw0_notC : w₀ ∉ C'₂ := (Finset.mem_sdiff.mp hw0_sB).2
      have hAbs0_pos : 0 < |h' w₀ - c₁| := by linarith [hBound_t w₀ hw0_sB]
      have hAbs0_ne : |h' w₀ - c₁| ≠ 0 := ne_of_gt hAbs0_pos
      let lam₀ := δ / |h' w₀ - c₁|
      have hlam0_pos : 0 < lam₀ := div_pos hδ_pos hAbs0_pos
      have hlam0_le : lam₀ ≤ 1 / 3 := by
        dsimp [lam₀]
        rw [div_le_iff₀ hAbs0_pos]
        linarith [hBound_t w₀ hw0_sB]
      have h1mlam0_pos : 0 < 1 - lam₀ := by linarith
      have h1mlam0_ne : 1 - lam₀ ≠ 0 := ne_of_gt h1mlam0_pos
      have hzw0_eq : z w₀ = lam₀ * τ := by
        have hTauSub : τ = ∑ y ∈ s_B, z y * (|h' y - c₁| / δ) := by
          dsimp [τ, cut2cwTauExt]
          refine (Finset.sum_subset ?_ ?_).symm
          · intro y hy
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, (Finset.mem_sdiff.mp hy).2⟩
          · intro y hy hynot
            have hynot_t : y ∉ zhTetFinset t :=
              fun hyt => hynot (Finset.mem_sdiff.mpr ⟨hyt, (Finset.mem_sdiff.mp hy).2⟩)
            rw [hz_supp y hynot_t, zero_mul]
        rw [hTauSub, hsB_eq, Finset.sum_singleton]
        dsimp [lam₀]; field_simp [hAbs0_ne, hδ_ne]
      obtain ⟨i₀, hact0, τ_tri, hτtri_mem, hsA_eq, hτtri_set⟩ :=
        hTriLookup s_A hcA3 Finset.inter_subset_right hvu_sA ⟨t, ht, Finset.inter_subset_left⟩
      let u_B := us[i₀.val]'i₀.isLt
      let u_C := us[(i₀.val + 1) % k]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i₀.isLt))
      have huB_er : u_B ∈ Finset.univ.erase u :=
        Finset.mem_erase.mpr ⟨fun h => hu_not (h ▸ List.getElem_mem i₀.isLt), Finset.mem_univ _⟩
      have huC_er : u_C ∈ Finset.univ.erase u :=
        Finset.mem_erase.mpr ⟨fun h => hu_not (h ▸ List.getElem_mem (Nat.mod_lt _ (Nat.zero_lt_of_lt i₀.isLt))),
          Finset.mem_univ _⟩
      have hustar_BC : u_star = u_B ∨ u_star = u_C := by
        have hvin : vMap u_star ∈ ({v_u, vMap u_B, vMap u_C} : Finset (Fin K'.n)) := by
          rwa [← hsA_eq]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvin
        rcases hvin with h0 | hB | hC
        · exact absurd h0 hvustar_ne
        · exact Or.inl (hvMapInj hB)
        · exact Or.inr (hvMapInj hC)
      have hUniqueSameSide : ∀ t_end ∈ K'.tets, s_A ⊆ zhTetFinset t_end →
          (∃ w_e ∈ zhTetFinset t_end \ s_A, cut2cSidePred h' c₁ b w_e) → t = t_end := by
        intro t_end ht_end hsA_end ⟨w_e, hwe_mem, hwe_side⟩
        obtain ⟨hNegEx, hPosEx⟩ := hTwoSidedTri τ_tri hτtri_mem
        rw [hτtri_set] at hNegEx hPosEx
        obtain ⟨t_opp, ht_opp, hsA_opp, hopp_pred⟩ :
            ∃ t_opp ∈ K'.tets, s_A ⊆ zhTetFinset t_opp ∧
              ∀ y ∈ zhTetFinset t_opp \ s_A, ¬ cut2cSidePred h' c₁ b y := by
          cases b
          · obtain ⟨t_pos, ht_p, hs_p, hp⟩ := hPosEx
            refine ⟨t_pos, ht_p, hs_p, fun y hy => ?_⟩
            dsimp [cut2cSidePred]; linarith [hp y hy]
          · obtain ⟨t_neg, ht_n, hs_n, hn⟩ := hNegEx
            refine ⟨t_neg, ht_n, hs_n, fun y hy => ?_⟩
            dsimp [cut2cSidePred]; linarith [hn y hy]
        have htopp_ne_t : t_opp ≠ t := by
          intro hEq; subst hEq
          have hw0_diff : w₀ ∈ zhTetFinset t_opp \ s_A :=
            Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hw0_sB).1,
              fun hA => hw0_notC (Finset.mem_inter.mp hA).2⟩
          exact hopp_pred w₀ hw0_diff (hSide w₀ hw0_sB)
        have htopp_ne_end : t_opp ≠ t_end := by
          intro hEq; subst hEq
          exact hopp_pred w_e hwe_mem hwe_side
        by_contra hne_t
        let L_f := K'.tets.filter (fun q => decide (s_A ⊆ zhTetFinset q))
        have hL_deg : L_f.length ≤ 2 := by
          dsimp only [L_f]
          rcases hFaceDeg s_A hcA3 ⟨t, ht, Finset.inter_subset_left⟩ with h1 | h2 <;> omega
        have hKt_nd : K'.tets.Nodup := List.Nodup.of_map zhTetFinset hTetsNodup
        have hLf_nd : L_f.Nodup := hKt_nd.filter _
        have hCardLe2 : L_f.toFinset.card ≤ 2 := by
          rw [List.toFinset_card_of_nodup hLf_nd]; exact hL_deg
        have ht_Lf : t ∈ L_f.toFinset :=
          List.mem_toFinset.mpr (List.mem_filter.mpr ⟨ht, decide_eq_true Finset.inter_subset_left⟩)
        have hend_Lf : t_end ∈ L_f.toFinset :=
          List.mem_toFinset.mpr (List.mem_filter.mpr ⟨ht_end, decide_eq_true hsA_end⟩)
        have hopp_Lf : t_opp ∈ L_f.toFinset :=
          List.mem_toFinset.mpr (List.mem_filter.mpr ⟨ht_opp, decide_eq_true hsA_opp⟩)
        have hSub3 : ({t, t_end, t_opp} : Finset _) ⊆ L_f.toFinset := by
          intro q hq; simp at hq; rcases hq with rfl | rfl | rfl <;> assumption
        have hCard3 : ({t, t_end, t_opp} : Finset _).card = 3 :=
          Finset.card_eq_three.mpr ⟨t, t_end, t_opp, hne_t, htopp_ne_t.symm, htopp_ne_end.symm, rfl⟩
        have hle := Finset.card_le_card hSub3
        omega
      obtain ⟨v₁, v₂, hv2_le_v1, hv1_ustar, hsA_v12, hRecsExist⟩ :
          ∃ v₁ v₂ : Fin N₂,
            z (vMap v₂) ≤ z (vMap v₁) ∧
            z (vMap v₁) = z (vMap u_star) ∧
            s_A = {v_u, vMap v₁, vMap v₂} ∧
            (∃ rec_b ∈ wallRecs,
              rec_b.2 0 = simpBarycenter K'.n {v_u} ∧
              rec_b.2 1 = simpBarycenter K'.n {v_u, vMap v₁} ∧
              ((rec_b.2 2 = simpBarycenter K'.n {v_u, vMap v₁, vMap v₂} ∧
                rec_b.2 3 = cut2cFlagPt K'.n h' c₁ δ C'₂ (zhTetFinset t)) ∨
               (rec_b.2 2 = cut2cFlagPt K'.n h' c₁ δ C'₂ (zhTetFinset t) ∧
                rec_b.2 3 = simpBarycenter K'.n {v_u, vMap v₁, vMap v₂}))) ∧
            (∃ rec_r ∈ wallRecs,
              rec_r.2 0 = simpBarycenter K'.n {v_u} ∧
              rec_r.2 1 = simpBarycenter K'.n {v_u, vMap v₁} ∧
              ((rec_r.2 2 = cut2cFlagPt K'.n h' c₁ δ C'₂ {v_u, vMap v₁, w₀} ∧
                rec_r.2 3 = cut2cFlagPt K'.n h' c₁ δ C'₂ (zhTetFinset t)) ∨
               (rec_r.2 2 = cut2cFlagPt K'.n h' c₁ δ C'₂ (zhTetFinset t) ∧
                rec_r.2 3 = cut2cFlagPt K'.n h' c₁ δ C'₂ {v_u, vMap v₁, w₀}))) := by
        by_cases hcmpBC : z (vMap u_C) ≤ z (vMap u_B)
        · have hv1_max : z (vMap u_B) = z (vMap u_star) := by
            have hle := hustar_max u_B huB_er
            rcases hustar_BC with rfl | rfl <;> linarith
          refine ⟨u_B, u_C, hcmpBC, hv1_max, hsA_eq, ?_⟩
          by_cases hBdry0 : isInt = false ∧ i₀.val = 0
          · have hu_bdry : u ∈ cyc₂_m ∨ u ∈ cyc₂_p :=
              Classical.byContradiction fun h =>
                of_decide_eq_false hBdry0.1 ⟨fun hm => h (Or.inl hm), fun hp => h (Or.inr hp)⟩
            have h0_lt : 0 < us.length := by omega
            have huB_0 : u_B = us[0]'h0_lt := by simp [u_B, hBdry0.2]
            have hCB : IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u u_B b
                (tChainBdry u_B) (wChainBdry u_B) := by
              rw [huB_0]; exact (hChains.2 hu_bdry).2.1 h0_lt
            have hm1 : 1 ≤ (tChainBdry u_B).length := hCB.1
            have hmw : (wChainBdry u_B).length = (tChainBdry u_B).length := hCB.2.1
            obtain ⟨τ_L, hτL_mem, hτL_edge, hτL_set, _⟩ := hNextTri i₀ hact0
            let t_end := (tChainBdry u_B)[(tChainBdry u_B).length - 1]'(by omega)
            let w_end := (wChainBdry u_B)[(wChainBdry u_B).length - 1]'(by omega)
            have hEndSet : zhTetFinset t_end = {v_u, vMap u_B, vMap u_C, w_end} := by
              have h1 := hCB.2.2.2.2.2.2.2.2 τ_L hτL_mem (Or.inl hτL_edge) (by omega) (by omega)
              exact h1.trans (hTetFrom3' _ _ _ _ _ _ _ hτL_set).1
            have ht_end_mem : t_end ∈ K'.tets :=
              ((hCB.2.2.2.2.2.1 t_end).mpr (List.getElem_mem _)).1
            have hwend_prop := hCB.2.2.2.2.1 w_end (List.getElem_mem _)
            have hsA_sub_end : s_A ⊆ zhTetFinset t_end := by
              rw [hsA_eq, hEndSet]; exact hSub34_gen _ _ _ _
            have hwend_diff : w_end ∈ zhTetFinset t_end \ s_A := by
              refine Finset.mem_sdiff.mpr ⟨by rw [hEndSet]; simp, ?_⟩
              intro hA; exact hwend_prop.1 (Finset.mem_inter.mp hA).2
            have ht_eq_end : t = t_end :=
              hUniqueSameSide t_end ht_end_mem hsA_sub_end ⟨w_end, hwend_diff, hwend_prop.2⟩
            have hw0_eq_wend : w₀ = w_end := by
              have hw_in : w_end ∈ s_B := by
                dsimp [s_B]; rw [ht_eq_end, hEndSet]
                exact Finset.mem_sdiff.mpr ⟨by simp, hwend_prop.1⟩
              rw [hsB_eq] at hw_in; exact (Finset.mem_singleton.mp hw_in).symm
            obtain ⟨hbrim_len, hbrim_get⟩ :=
              bdryEdgeRimSimps_props v_u (vMap u_B) (tChainBdry u_B) (wChainBdry u_B) hmw
            let brim := cut2cBdryEdgeRimSimps v_u (vMap u_B) (tChainBdry u_B) (wChainBdry u_B)
            have hLastBrim : brim.getLastD {v_u, vMap u_B, vMap u_C} = zhTetFinset t := by
              rw [getLastD_eq_getElem brim _ (by dsimp [brim]; omega)]
              have hidx : brim.length - 1 = 2 * ((wChainBdry u_B).length - 1) + 1 := by
                dsimp [brim]; omega
              have hg := (hbrim_get ((wChainBdry u_B).length - 1) (by omega)).2
              have ht_idx : (wChainBdry u_B).length - 1 = (tChainBdry u_B).length - 1 := by omega
              rw [ht_eq_end]; simpa [brim, hidx, ht_idx, t_end] using hg
            obtain ⟨hg0, hg1⟩ := hbrim_get ((wChainBdry u_B).length - 1) (by omega)
            have hMkL := (hMkWall i₀).2 hact0 brim (if_pos hBdry0).symm
            obtain ⟨rec_b, hrec_bm, hb0, hb1, hb2, hb3⟩ := hMkL.1
            obtain ⟨rec_r, hrec_rm, hr0, hr1, hr2, hr3⟩ :=
              hMkL.2 (2 * ((wChainBdry u_B).length - 1)) (by dsimp [brim]; omega)
            refine ⟨?_, ?_⟩
            · refine ⟨rec_b, hrec_bm, hb0, hb1, Or.inr ⟨?_, hb3⟩⟩
              rw [hb2]
              simpa [brim, v_u, u_B, u_C, k] using congrArg (cut2cFlagPt K'.n h' c₁ δ C'₂) hLastBrim
            · refine ⟨rec_r, hrec_rm, hr0, hr1, Or.inl ⟨?_, ?_⟩⟩
              · rw [hr2]
                simpa [brim, v_u, u_B, hw0_eq_wend, w_end] using
                  congrArg (cut2cFlagPt K'.n h' c₁ δ C'₂) hg0
              · have ht_idx : (wChainBdry u_B).length - 1 = (tChainBdry u_B).length - 1 := by omega
                rw [hr3, ht_eq_end]
                simpa [brim, v_u, u_B, ht_idx, t_end] using
                  congrArg (cut2cFlagPt K'.n h' c₁ δ C'₂) hg1
          · have hCI : IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u u_B b
                (tChainInt u_B) (wChainInt u_B) := by
              by_cases hIntB : isInt = true
              · exact hChains.1 (of_decide_eq_true hIntB) u_B (List.getElem_mem i₀.isLt)
              · have hisF : isInt = false := Bool.eq_false_iff.mpr hIntB
                have hu_bdry : u ∈ cyc₂_m ∨ u ∈ cyc₂_p :=
                  Classical.byContradiction fun h =>
                    of_decide_eq_false hisF ⟨fun hm => h (Or.inl hm), fun hp => h (Or.inr hp)⟩
                have hne0 : i₀.val ≠ 0 := fun h0 => hBdry0 ⟨hisF, h0⟩
                have hneL : i₀.val ≠ us.length - 1 := by
                  rcases hact0 with hT | hlt
                  · dsimp only [isInt] at hisF; rw [hisF] at hT; cases hT
                  · omega
                exact (hChains.2 hu_bdry).1 i₀ hne0 hneL
            have htC2 : 2 ≤ (tChainInt u_B).length := hCI.2.2.2.1
            have hmw : (wChainInt u_B).length + 1 = (tChainInt u_B).length := hCI.2.2.2.2.1
            have hm1 : 1 ≤ (wChainInt u_B).length := by omega
            obtain ⟨τ_L, hτL_mem, hτL_edge, hτL_set, _⟩ := hNextTri i₀ hact0
            let t_end := (tChainInt u_B)[(wChainInt u_B).length]'(by omega)
            let w_end := (wChainInt u_B)[(wChainInt u_B).length - 1]'(by omega)
            have hEndSet : zhTetFinset t_end = {v_u, vMap u_B, vMap u_C, w_end} := by
              have h1 := hCI.2.2.2.2.2.2.2.2.2.2.2 τ_L hτL_mem hτL_edge (by omega) (by omega)
              have ht_idx : (tChainInt u_B).length - 1 = (wChainInt u_B).length := by omega
              simp only [ht_idx] at h1
              exact h1.trans (hTetFrom3' _ _ _ _ _ _ _ hτL_set).1
            have ht_end_mem : t_end ∈ K'.tets :=
              ((hCI.2.2.2.2.2.2.2.2.1 t_end).mpr (List.getElem_mem _)).1
            have hwend_prop := hCI.2.2.2.2.2.2.2.1 w_end (List.getElem_mem _)
            have hsA_sub_end : s_A ⊆ zhTetFinset t_end := by
              rw [hsA_eq, hEndSet]; exact hSub34_gen _ _ _ _
            have hwend_diff : w_end ∈ zhTetFinset t_end \ s_A := by
              refine Finset.mem_sdiff.mpr ⟨by rw [hEndSet]; simp, ?_⟩
              intro hA; exact hwend_prop.1 (Finset.mem_inter.mp hA).2
            have ht_eq_end : t = t_end :=
              hUniqueSameSide t_end ht_end_mem hsA_sub_end ⟨w_end, hwend_diff, hwend_prop.2⟩
            have hw0_eq_wend : w₀ = w_end := by
              have hw_in : w_end ∈ s_B := by
                dsimp [s_B]; rw [ht_eq_end, hEndSet]
                exact Finset.mem_sdiff.mpr ⟨by simp, hwend_prop.1⟩
              rw [hsB_eq] at hw_in; exact (Finset.mem_singleton.mp hw_in).symm
            obtain ⟨hfull_len, hfull_ev, hfull_od⟩ :=
              intEdgeRimSimps_props v_u (vMap u_B) (tChainInt u_B) (wChainInt u_B) hmw
            let full := cut2cIntEdgeRimSimps v_u (vMap u_B) (tChainInt u_B) (wChainInt u_B)
            let rim_L := full.drop (wChainInt u_B).length
            have hrimL_len : rim_L.length = (wChainInt u_B).length + 1 := by
              dsimp [rim_L, full]; rw [List.length_drop, hfull_len]; omega
            have hrimL_get : ∀ (j : ℕ) (hj : j < (wChainInt u_B).length + 1),
                rim_L[j]'(by omega) = full[(wChainInt u_B).length + j]'(by dsimp [full]; omega) := by
              intro j hj; dsimp [rim_L]; simp
            have hLastRimL : rim_L.getLastD {v_u, vMap u_B, vMap u_C} = zhTetFinset t := by
              rw [getLastD_eq_getElem rim_L _ (by omega)]
              have hg := hrimL_get (wChainInt u_B).length (by omega)
              have hadd2m : full[(wChainInt u_B).length + (wChainInt u_B).length]'(by dsimp [full]; omega) =
                  (cut2cIntEdgeRimSimps v_u (vMap u_B) (tChainInt u_B) (wChainInt u_B))[2 * (wChainInt u_B).length]'(by omega) := by
                dsimp [full]; congr 1; omega
              have hev := hfull_ev (wChainInt u_B).length (by omega)
              rw [ht_eq_end]; simpa [hrimL_len, t_end] using hg.trans (hadd2m.trans hev)
            have hs0 : rim_L[(wChainInt u_B).length - 1]'(by omega) = {v_u, vMap u_B, w₀} := by
              rw [hrimL_get ((wChainInt u_B).length - 1) (by omega)]
              have hod := hfull_od ((wChainInt u_B).length - 1) (by omega)
              have hidx : (wChainInt u_B).length + ((wChainInt u_B).length - 1) =
                  2 * ((wChainInt u_B).length - 1) + 1 := by omega
              rw [hw0_eq_wend]; simpa [hidx, full, w_end] using hod
            have hs1 : rim_L[(wChainInt u_B).length - 1 + 1]'(by omega) = zhTetFinset t := by
              rw [hrimL_get ((wChainInt u_B).length - 1 + 1) (by omega)]
              have hev := hfull_ev (wChainInt u_B).length (by omega)
              have hidx : (wChainInt u_B).length + ((wChainInt u_B).length - 1 + 1) =
                  2 * (wChainInt u_B).length := by omega
              rw [ht_eq_end]; simpa [hidx, full, t_end] using hev
            have hMkL := (hMkWall i₀).2 hact0 rim_L (if_neg hBdry0).symm
            obtain ⟨rec_b, hrec_bm, hb0, hb1, hb2, hb3⟩ := hMkL.1
            obtain ⟨rec_r, hrec_rm, hr0, hr1, hr2, hr3⟩ :=
              hMkL.2 ((wChainInt u_B).length - 1) (by omega)
            refine ⟨?_, ?_⟩
            · refine ⟨rec_b, hrec_bm, hb0, hb1, Or.inr ⟨?_, hb3⟩⟩
              rw [hb2]
              simpa [rim_L, full, v_u, u_B, u_C, k] using
                congrArg (cut2cFlagPt K'.n h' c₁ δ C'₂) hLastRimL
            · refine ⟨rec_r, hrec_rm, hr0, hr1, Or.inl ⟨?_, ?_⟩⟩
              · rw [hr2]; simpa [rim_L, full, v_u, u_B] using congrArg (cut2cFlagPt K'.n h' c₁ δ C'₂) hs0
              · rw [hr3]; simpa [rim_L, full, v_u, u_B] using congrArg (cut2cFlagPt K'.n h' c₁ δ C'₂) hs1
        · have hv1_max : z (vMap u_C) = z (vMap u_star) := by
            have hle := hustar_max u_C huC_er
            rcases hustar_BC with rfl | rfl <;> linarith
          let idx : Fin us.length := ⟨(i₀.val + 1) % us.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i₀.isLt)⟩
          have hcondR_idx : isInt = true ∨ 0 < idx.val := by
            rcases hact0 with hT | hlt
            · exact Or.inl hT
            · right; dsimp [idx]; rw [Nat.mod_eq_of_lt hlt]; omega
          have hprev_idx : (idx.val + us.length - 1) % us.length = i₀.val := by
            dsimp [idx]
            by_cases hlt : i₀.val + 1 < us.length
            · rw [Nat.mod_eq_of_lt hlt]
              have : i₀.val + 1 + us.length - 1 = i₀.val + us.length := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i₀.isLt]
            · have heq : i₀.val + 1 = us.length := by have := i₀.isLt; omega
              rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
          have hyR_eq : us[(idx.val + us.length - 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.isLt)) = u_B := by
            simp [u_B, hprev_idx]
          have hsA_CB : s_A = {v_u, vMap u_C, vMap u_B} := hsA_eq.trans (hSwap23' _ _ _)
          refine ⟨u_C, u_B, by linarith, hv1_max, hsA_CB, ?_⟩
          by_cases hBdryL : isInt = false ∧ idx.val = us.length - 1
          · have hu_bdry : u ∈ cyc₂_m ∨ u ∈ cyc₂_p :=
              Classical.byContradiction fun h =>
                of_decide_eq_false hBdryL.1 ⟨fun hm => h (Or.inl hm), fun hp => h (Or.inr hp)⟩
            have hL_lt : us.length - 1 < us.length := by omega
            have huC_L : u_C = us[us.length - 1]'hL_lt := by
              change us[idx.val]'idx.isLt = us[us.length - 1]'hL_lt
              simp [hBdryL.2]
            have hCB : IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u u_C b
                (tChainBdry u_C) (wChainBdry u_C) := by
              rw [huC_L]; exact (hChains.2 hu_bdry).2.2 hL_lt
            have hm1 : 1 ≤ (tChainBdry u_C).length := hCB.1
            have hmw : (wChainBdry u_C).length = (tChainBdry u_C).length := hCB.2.1
            obtain ⟨τ_R, hτR_mem, hτR_edge, hτR_set, _⟩ := hPrevTri idx hcondR_idx
            let t_end := (tChainBdry u_C)[(tChainBdry u_C).length - 1]'(by omega)
            let w_end := (wChainBdry u_C)[(wChainBdry u_C).length - 1]'(by omega)
            have hτR_set' : ({vMap τ_R.1, vMap τ_R.2.1, vMap τ_R.2.2} : Finset (Fin K'.n)) =
                {v_u, vMap u_B, vMap u_C} := by
              simpa [k, hyR_eq] using hτR_set
            have hEndSet : zhTetFinset t_end = {v_u, vMap u_C, vMap u_B, w_end} := by
              have h1 := hCB.2.2.2.2.2.2.2.2 τ_R hτR_mem (Or.inr hτR_edge) (by omega) (by omega)
              exact h1.trans (hTetFrom3' _ _ _ _ _ _ _ hτR_set').2
            have ht_end_mem : t_end ∈ K'.tets :=
              ((hCB.2.2.2.2.2.1 t_end).mpr (List.getElem_mem _)).1
            have hwend_prop := hCB.2.2.2.2.1 w_end (List.getElem_mem _)
            have hsA_sub_end : s_A ⊆ zhTetFinset t_end := by
              rw [hsA_CB, hEndSet]; exact hSub34_gen _ _ _ _
            have hwend_diff : w_end ∈ zhTetFinset t_end \ s_A := by
              refine Finset.mem_sdiff.mpr ⟨by rw [hEndSet]; simp, ?_⟩
              intro hA; exact hwend_prop.1 (Finset.mem_inter.mp hA).2
            have ht_eq_end : t = t_end :=
              hUniqueSameSide t_end ht_end_mem hsA_sub_end ⟨w_end, hwend_diff, hwend_prop.2⟩
            have hw0_eq_wend : w₀ = w_end := by
              have hw_in : w_end ∈ s_B := by
                dsimp [s_B]; rw [ht_eq_end, hEndSet]
                exact Finset.mem_sdiff.mpr ⟨by simp, hwend_prop.1⟩
              rw [hsB_eq] at hw_in; exact (Finset.mem_singleton.mp hw_in).symm
            obtain ⟨hbrim_len, hbrim_get⟩ :=
              bdryEdgeRimSimps_props v_u (vMap u_C) (tChainBdry u_C) (wChainBdry u_C) hmw
            let brim := cut2cBdryEdgeRimSimps v_u (vMap u_C) (tChainBdry u_C) (wChainBdry u_C)
            have hLastBrim : brim.getLastD {v_u, vMap u_C, vMap u_B} = zhTetFinset t := by
              rw [getLastD_eq_getElem brim _ (by dsimp [brim]; omega)]
              have hidx : brim.length - 1 = 2 * ((wChainBdry u_C).length - 1) + 1 := by
                dsimp [brim]; omega
              have hg := (hbrim_get ((wChainBdry u_C).length - 1) (by omega)).2
              have ht_idx : (wChainBdry u_C).length - 1 = (tChainBdry u_C).length - 1 := by omega
              rw [ht_eq_end]; simpa [brim, hidx, ht_idx, t_end] using hg
            obtain ⟨hg0, hg1⟩ := hbrim_get ((wChainBdry u_C).length - 1) (by omega)
            have hMkR := (hMkWall idx).1 hcondR_idx brim (if_pos hBdryL).symm
            obtain ⟨rec_b, hrec_bm, hb0, hb1, hb2, hb3⟩ := hMkR.1
            obtain ⟨rec_r, hrec_rm, hr0, hr1, hr2, hr3⟩ :=
              hMkR.2 (2 * ((wChainBdry u_C).length - 1)) (by dsimp [brim]; omega)
            refine ⟨?_, ?_⟩
            · refine ⟨rec_b, hrec_bm, hb0, hb1, Or.inl ⟨?_, ?_⟩⟩
              · rw [hb2]; simp [hyR_eq, u_C, idx, k]
              · rw [hb3]
                simpa [brim, hyR_eq, v_u, u_C, idx, k] using
                  congrArg (cut2cFlagPt K'.n h' c₁ δ C'₂) hLastBrim
            · refine ⟨rec_r, hrec_rm, hr0, hr1, Or.inr ⟨?_, ?_⟩⟩
              · have ht_idx : (wChainBdry u_C).length - 1 = (tChainBdry u_C).length - 1 := by omega
                rw [hr2, ht_eq_end]
                simpa [brim, v_u, u_C, idx, k, ht_idx, t_end] using
                  congrArg (cut2cFlagPt K'.n h' c₁ δ C'₂) hg1
              · rw [hr3]
                simpa [brim, v_u, u_C, idx, k, hw0_eq_wend, w_end] using
                  congrArg (cut2cFlagPt K'.n h' c₁ δ C'₂) hg0
          · have hCI : IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u u_C b
                (tChainInt u_C) (wChainInt u_C) := by
              by_cases hIntB : isInt = true
              · exact hChains.1 (of_decide_eq_true hIntB) u_C (List.getElem_mem idx.isLt)
              · have hisF : isInt = false := Bool.eq_false_iff.mpr hIntB
                have hu_bdry : u ∈ cyc₂_m ∨ u ∈ cyc₂_p :=
                  Classical.byContradiction fun h =>
                    of_decide_eq_false hisF ⟨fun hm => h (Or.inl hm), fun hp => h (Or.inr hp)⟩
                have hne0 : idx.val ≠ 0 := by
                  rcases hcondR_idx with hT | hpos
                  · rw [hisF] at hT; cases hT
                  · omega
                have hneL : idx.val ≠ us.length - 1 := fun hL => hBdryL ⟨hisF, hL⟩
                exact (hChains.2 hu_bdry).1 idx hne0 hneL
            have htC2 : 2 ≤ (tChainInt u_C).length := hCI.2.2.2.1
            have hmw : (wChainInt u_C).length + 1 = (tChainInt u_C).length := hCI.2.2.2.2.1
            have hm1 : 1 ≤ (wChainInt u_C).length := by omega
            obtain ⟨τ_R, hτR_mem, hτR_edge, hτR_set, _⟩ := hPrevTri idx hcondR_idx
            let t_end := (tChainInt u_C)[0]'(by omega)
            let w_end := (wChainInt u_C)[0]'(by omega)
            have hτR_set' : ({vMap τ_R.1, vMap τ_R.2.1, vMap τ_R.2.2} : Finset (Fin K'.n)) =
                {v_u, vMap u_B, vMap u_C} := by
              simpa [k, hyR_eq] using hτR_set
            have hEndSet : zhTetFinset t_end = {v_u, vMap u_C, vMap u_B, w_end} := by
              have h0 := hCI.2.2.2.2.2.2.2.2.2.1 τ_R hτR_mem hτR_edge (by omega) (by omega)
              exact h0.trans (hTetFrom3' _ _ _ _ _ _ _ hτR_set').2
            have ht_end_mem : t_end ∈ K'.tets :=
              ((hCI.2.2.2.2.2.2.2.2.1 t_end).mpr (List.getElem_mem _)).1
            have hwend_prop := hCI.2.2.2.2.2.2.2.1 w_end (List.getElem_mem _)
            have hsA_sub_end : s_A ⊆ zhTetFinset t_end := by
              rw [hsA_CB, hEndSet]; exact hSub34_gen _ _ _ _
            have hwend_diff : w_end ∈ zhTetFinset t_end \ s_A := by
              refine Finset.mem_sdiff.mpr ⟨by rw [hEndSet]; simp, ?_⟩
              intro hA; exact hwend_prop.1 (Finset.mem_inter.mp hA).2
            have ht_eq_end : t = t_end :=
              hUniqueSameSide t_end ht_end_mem hsA_sub_end ⟨w_end, hwend_diff, hwend_prop.2⟩
            have hw0_eq_wend : w₀ = w_end := by
              have hw_in : w_end ∈ s_B := by
                dsimp [s_B]; rw [ht_eq_end, hEndSet]
                exact Finset.mem_sdiff.mpr ⟨by simp, hwend_prop.1⟩
              rw [hsB_eq] at hw_in; exact (Finset.mem_singleton.mp hw_in).symm
            obtain ⟨hfull_len, hfull_ev, hfull_od⟩ :=
              intEdgeRimSimps_props v_u (vMap u_C) (tChainInt u_C) (wChainInt u_C) hmw
            let full := cut2cIntEdgeRimSimps v_u (vMap u_C) (tChainInt u_C) (wChainInt u_C)
            let rim_R := (full.take ((wChainInt u_C).length + 1)).reverse
            have hrimR_len : rim_R.length = (wChainInt u_C).length + 1 := by
              dsimp [rim_R, full]; rw [List.length_reverse, List.length_take_of_le (by omega)]
            have hrimR_get : ∀ (j : ℕ) (hj : j < (wChainInt u_C).length + 1),
                rim_R[j]'(by omega) = full[(wChainInt u_C).length - j]'(by dsimp [full]; omega) := by
              intro j hj; dsimp [rim_R]; rw [List.getElem_reverse]
              have htk : (full.take ((wChainInt u_C).length + 1)).length = (wChainInt u_C).length + 1 := by
                dsimp [full]; exact List.length_take_of_le (by omega)
              simp [htk, show (wChainInt u_C).length + 1 - 1 - j = (wChainInt u_C).length - j from by omega]
            have hLastRimR : rim_R.getLastD {v_u, vMap u_C, vMap u_B} = zhTetFinset t := by
              rw [getLastD_eq_getElem rim_R _ (by omega)]
              have hg := hrimR_get (wChainInt u_C).length (by omega)
              have hsub0 : full[(wChainInt u_C).length - (wChainInt u_C).length]'(by dsimp [full]; omega) =
                  (cut2cIntEdgeRimSimps v_u (vMap u_C) (tChainInt u_C) (wChainInt u_C))[2 * 0]'(by omega) := by
                dsimp [full]; simp
              have hev := hfull_ev 0 (by omega)
              rw [ht_eq_end]; simpa [hrimR_len, t_end] using hg.trans (hsub0.trans hev)
            have hs0 : rim_R[(wChainInt u_C).length - 1]'(by omega) = {v_u, vMap u_C, w₀} := by
              rw [hrimR_get ((wChainInt u_C).length - 1) (by omega)]
              have hod := hfull_od 0 (by omega)
              have hidx : (wChainInt u_C).length - ((wChainInt u_C).length - 1) = 1 := by omega
              rw [hw0_eq_wend]; simpa [hidx, full, w_end] using hod
            have hs1 : rim_R[(wChainInt u_C).length - 1 + 1]'(by omega) = zhTetFinset t := by
              rw [hrimR_get ((wChainInt u_C).length - 1 + 1) (by omega)]
              have hev := hfull_ev 0 (by omega)
              have hidx : (wChainInt u_C).length - ((wChainInt u_C).length - 1 + 1) = 0 := by omega
              rw [ht_eq_end]; simpa [hidx, full, t_end] using hev
            have hMkR := (hMkWall idx).1 hcondR_idx rim_R (if_neg hBdryL).symm
            obtain ⟨rec_b, hrec_bm, hb0, hb1, hb2, hb3⟩ := hMkR.1
            obtain ⟨rec_r, hrec_rm, hr0, hr1, hr2, hr3⟩ :=
              hMkR.2 ((wChainInt u_C).length - 1) (by omega)
            refine ⟨?_, ?_⟩
            · refine ⟨rec_b, hrec_bm, hb0, hb1, Or.inl ⟨?_, ?_⟩⟩
              · rw [hb2]; simp [hyR_eq, u_C, idx, k]
              · rw [hb3]
                simpa [rim_R, full, hyR_eq, v_u, u_C, idx, k] using
                  congrArg (cut2cFlagPt K'.n h' c₁ δ C'₂) hLastRimR
            · refine ⟨rec_r, hrec_rm, hr0, hr1, Or.inr ⟨?_, ?_⟩⟩
              · rw [hr2]
                simpa [rim_R, full, v_u, u_C, idx, k] using
                  congrArg (cut2cFlagPt K'.n h' c₁ δ C'₂) hs1
              · rw [hr3]
                simpa [rim_R, full, v_u, u_C, idx, k] using
                  congrArg (cut2cFlagPt K'.n h' c₁ δ C'₂) hs0
      have hv1_C2 : vMap v₁ ∈ C'₂ := Finset.mem_image_of_mem vMap (Finset.mem_univ v₁)
      have hv2_C2 : vMap v₂ ∈ C'₂ := Finset.mem_image_of_mem vMap (Finset.mem_univ v₂)
      have h01 : v_u ≠ vMap v₁ := by
        intro hEq
        have hle2 : s_A.card ≤ 2 := by
          rw [hsA_v12, ← hEq, Finset.insert_idem]
          exact Finset.card_insert_le v_u {vMap v₂}
        omega
      have h02 : v_u ≠ vMap v₂ := by
        intro hEq
        have hle2 : s_A.card ≤ 2 := by
          rw [hsA_v12, hSwap23' v_u (vMap v₁) (vMap v₂), ← hEq, Finset.insert_idem]
          exact Finset.card_insert_le v_u {vMap v₁}
        omega
      have h12 : vMap v₁ ≠ vMap v₂ := by
        intro hEq
        have hle2 : s_A.card ≤ 2 := by
          rw [hsA_v12, hEq, Finset.insert_eq_of_mem (Finset.mem_singleton_self _)]
          exact Finset.card_insert_le v_u {vMap v₂}
        omega
      have hTetSet31 : zhTetFinset t = {v_u, vMap v₁, vMap v₂, w₀} := by
        rw [← hsBA_union, hsB_eq, hsA_v12]
        exact hUnion13' v_u (vMap v₁) (vMap v₂) w₀
      have hv0w : v_u ≠ w₀ := fun h => hw0_notC (h ▸ hv_u_C2)
      have hv1w : vMap v₁ ≠ w₀ := fun h => hw0_notC (h ▸ hv1_C2)
      have hv2w : vMap v₂ ≠ w₀ := fun h => hw0_notC (h ▸ hv2_C2)
      have hz_sum4 : z v_u + z (vMap v₁) + z (vMap v₂) + z w₀ = 1 := by
        have h1 : ∑ x ∈ zhTetFinset t, z x = 1 := by
          rw [← hz_sum]
          exact Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => hz_supp x hx)
        have hv0_not : v_u ∉ ({vMap v₁, vMap v₂, w₀} : Finset (Fin K'.n)) := by
          simp [h01, h02, hv0w]
        have hv1_not : vMap v₁ ∉ ({vMap v₂, w₀} : Finset (Fin K'.n)) := by
          simp [h12, hv1w]
        rw [hTetSet31, Finset.sum_insert hv0_not, Finset.sum_insert hv1_not,
          Finset.sum_pair hv2w] at h1
        linarith
      have hρ_v1 : ρ = 1 - z v_u + z (vMap v₁) := by dsimp [ρ]; rw [hv1_ustar]
      have hMaster : 2 * z (vMap v₁) + z (vMap v₂) = ρ - lam₀ * τ := by
        linarith [hz_sum4, hzw0_eq, hρ_v1]
      by_cases hThresh : (1 - lam₀) * τ ≤ 3 * z (vMap v₂)
      · obtain ⟨rec_b, hrec_mem, hr0, hr1, hr23⟩ := hRecsExist.1
        refine hMatchPair rec_b
          (simpBarycenter K'.n {v_u})
          (simpBarycenter K'.n {v_u, vMap v₁})
          (simpBarycenter K'.n {v_u, vMap v₁, vMap v₂})
          (cut2cFlagPt K'.n h' c₁ δ C'₂ (zhTetFinset t))
          (1 - ρ) (2 * (z (vMap v₁) - z (vMap v₂))) (3 * z (vMap v₂) - (1 - lam₀) * τ) τ
          hrec_mem hr0 hr1 hr23
          (by linarith) (by linarith) (by linarith) hτ_nn (by linarith [hMaster]) ?_
        ext idx
        rw [hTetSet31]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          simpBarycenter_one_eval,
          simpBarycenter_two_eval h01,
          simpBarycenter_three_eval h01 h02 h12,
          cut2cFlagPt_31_eval h' c₁ δ C'₂ hv_u_C2 hv1_C2 hv2_C2 h01 h02 h12 hw0_notC]
        by_cases hi0 : idx = v_u
        · subst idx
          simp only [↓reduceIte, h01, h02, hv0w, add_zero]
          linarith [hMaster, hρ_v1]
        · by_cases hi1 : idx = vMap v₁
          · subst idx
            simp only [if_neg hi0, ↓reduceIte, h12, hv1w, zero_add, add_zero]
            linarith
          · by_cases hi2 : idx = vMap v₂
            · subst idx
              simp only [if_neg hi0, if_neg hi1, ↓reduceIte, hv2w, zero_add, add_zero]
              linarith
            · by_cases hiw : idx = w₀
              · subst idx
                simp only [if_neg hi0, if_neg hi1, if_neg hi2, ↓reduceIte, zero_add, add_zero]
                linarith [hzw0_eq]
              · simp only [if_neg hi0, if_neg hi1, if_neg hi2, if_neg hiw, add_zero, mul_zero]
                exact (hz_supp idx (by rw [hTetSet31]; simp [hi0, hi1, hi2, hiw])).symm
      · obtain ⟨rec_r, hrec_mem, hr0, hr1, hr23⟩ := hRecsExist.2
        let γ := 3 * z (vMap v₂) / (1 - lam₀)
        have hγ_nn : 0 ≤ γ := div_nonneg (by linarith [hz_nn (vMap v₂)]) (le_of_lt h1mlam0_pos)
        have hγ_mul : (1 - lam₀) * γ = 3 * z (vMap v₂) := mul_div_cancel₀ _ h1mlam0_ne
        have hγ_lt_τ : γ < τ := by
          dsimp [γ]; rw [div_lt_iff₀ h1mlam0_pos]; linarith
        refine hMatchPair rec_r
          (simpBarycenter K'.n {v_u})
          (simpBarycenter K'.n {v_u, vMap v₁})
          (cut2cFlagPt K'.n h' c₁ δ C'₂ {v_u, vMap v₁, w₀})
          (cut2cFlagPt K'.n h' c₁ δ C'₂ (zhTetFinset t))
          (1 - ρ) (ρ - τ) (τ - γ) γ
          hrec_mem hr0 hr1 hr23
          (by linarith) (by linarith) (by linarith) hγ_nn (by linarith) ?_
        ext idx
        rw [hTetSet31]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          simpBarycenter_one_eval,
          simpBarycenter_two_eval h01,
          cut2cFlagPt_21_eval h' c₁ δ C'₂ hv_u_C2 hv1_C2 h01 hw0_notC,
          cut2cFlagPt_31_eval h' c₁ δ C'₂ hv_u_C2 hv1_C2 hv2_C2 h01 h02 h12 hw0_notC]
        by_cases hi0 : idx = v_u
        · subst idx
          simp only [↓reduceIte, h01, h02, hv0w, add_zero]
          linarith [hγ_mul, hMaster, hρ_v1]
        · by_cases hi1 : idx = vMap v₁
          · subst idx
            simp only [if_neg hi0, ↓reduceIte, h12, hv1w, zero_add, add_zero]
            linarith [hγ_mul, hMaster]
          · by_cases hi2 : idx = vMap v₂
            · subst idx
              simp only [if_neg hi0, if_neg hi1, ↓reduceIte, hv2w, zero_add, add_zero]
              linarith [hγ_mul]
            · by_cases hiw : idx = w₀
              · subst idx
                simp only [if_neg hi0, if_neg hi1, if_neg hi2, ↓reduceIte, zero_add, add_zero]
                linarith [hzw0_eq]
              · simp only [if_neg hi0, if_neg hi1, if_neg hi2, if_neg hiw, add_zero, mul_zero]
                exact (hz_supp idx (by rw [hTetSet31]; simp [hi0, hi1, hi2, hiw])).symm

  clear getLastD_eq_getElem flatMap_pair_len flatMap_pair_get
    bdryEdgeRimSimps_props intEdgeRimSimps_props finset_tet_helpers
    cut2cwWallRecords_mem_snd cut2cwWallRecords_mk_snd
    simpBarycenter_two_eval simpBarycenter_three_eval
    cut2cFlagPt_21_eval cut2cFlagPt_22_eval cut2cFlagPt_31_eval
  intro K' h' c₁ δ N₂ tris₂ cyc₂_m cyc₂_p p₀ vMap u us Q mBotZOf
    tChainInt wChainInt tChainBdry wChainBdry b lidTris2D Ψ_lid
    hδ_pos hTriDist hTetsNodup hTetCard4 hFaceDeg hvMapInj hNotSubC2 hEdgeC hTriC
    hTwoSidedTri hAnnConst hActive hus3 hu_not hlenQ hFanPerm hFanTri hChains
    hLidCover hPsiLidImg hModelEq hPosDet hWallEq hCoreEval
    C'₂ isInt D_lid wallRecs Ψ_cup cupTets Cyl_u
  let v_u := vMap u
  have hv_u_C2 : v_u ∈ C'₂ := Finset.mem_image_of_mem vMap (Finset.mem_univ u)
  obtain ⟨hTetCramer, ⟨hp0_D, hConeD⟩, hCoreDom⟩ :=
    pillar1_tet_and_cone p₀ us Q mBotZOf isInt hus3 hlenQ
  obtain ⟨hTauLaws, hWallFwd⟩ :=
    pillar2_flag_and_wall_fwd K' h' c₁ δ N₂ tris₂ cyc₂_m cyc₂_p p₀ vMap u us Q mBotZOf
      tChainInt wChainInt tChainBdry wChainBdry b hδ_pos hus3 hAnnConst hActive hFanTri hChains
  obtain ⟨hEdgeLookup, hTriLookup, hCoreDecomp⟩ :=
    pillar3_link_and_core K' N₂ tris₂ cyc₂_m cyc₂_p vMap u us hTriDist hTetCard4 hvMapInj
      hNotSubC2 hEdgeC hTriC hus3 hu_not hFanPerm
  have hWallPre :=
    pillar3_wall_preimage K' h' c₁ δ N₂ tris₂ cyc₂_m cyc₂_p p₀ vMap u us Q mBotZOf
      tChainInt wChainInt tChainBdry wChainBdry b hδ_pos hTriDist hTetsNodup hTetCard4
      hFaceDeg hvMapInj hNotSubC2 hTwoSidedTri (fun t ht hne => (hActive t ht hne).1)
      hus3 hu_not hFanTri hEdgeLookup hTriLookup hChains
  have hLidSegInCup : ∀ w_lid ∈ cut2cLocalLidSet K' h' c₁ δ vMap u b,
      ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        (1 - τ) • simpBarycenter K'.n {v_u} + τ • w_lid ∈
          cut2cLocalHalfCupSet K' h' c₁ δ vMap u b := by
    rintro w_lid ⟨t, ht, hvu_t, hSide, ⟨hw_nn, hw_sum, hw_supp⟩, hw_ht, hw_dom⟩ τ ⟨hτ0, hτ1⟩
    let z := (1 - τ) • simpBarycenter K'.n {v_u} + τ • w_lid
    have hz_carr : z ∈ zhSimplexCarrier K'.n (zhTetFinset t) := by
      refine ⟨?_, ?_, ?_⟩
      · intro i
        simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter_one_eval]
        split_ifs <;> nlinarith [hw_nn i]
      · simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter_one_eval,
          Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          hw_sum]
        ring
      · intro i hi_not
        have hi_ne : i ≠ v_u := fun h => hi_not (h ▸ hvu_t)
        simp [z, simpBarycenter_one_eval, hi_ne, hw_supp i hi_not]
    have hTau_w1 : cut2cwTauExt h' c₁ δ C'₂ w_lid = 1 :=
      (hTauLaws t ht hvu_t hSide w_lid ⟨hw_nn, hw_sum, hw_supp⟩).2.2.1.mp hw_ht
    have hTau_z : cut2cwTauExt h' c₁ δ C'₂ z = τ := by
      unfold cut2cwTauExt at hTau_w1 ⊢
      have hCong : ∑ w ∈ Finset.univ \ C'₂, z w * (|h' w - c₁| / δ) =
          τ * ∑ w ∈ Finset.univ \ C'₂, w_lid w * (|h' w - c₁| / δ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w hw => ?_
        have hw_ne : w ≠ v_u := fun h => (Finset.mem_sdiff.mp hw).2 (h ▸ hv_u_C2)
        simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter_one_eval,
          if_neg hw_ne]
        ring
      rw [hCong, hTau_w1, mul_one]
    have hz_slab : |(∑ i : Fin K'.n, z i * h' i) - c₁| ≤ δ :=
      (hTauLaws t ht hvu_t hSide z hz_carr).2.1.mpr (by linarith)
    have hz_dom : ∀ u' : Fin N₂, z (vMap u') ≤ z v_u := by
      intro u'
      simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter_one_eval, ↓reduceIte]
      have hd := hw_dom u'
      split_ifs <;> nlinarith
    exact ⟨t, ht, hvu_t, hSide, hz_carr, hz_slab, hz_dom⟩
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨x, ⟨T, hT_mem, hx_cell⟩, rfl⟩
    have hDet : 0 < tetDet T := hPosDet T hT_mem
    unfold cupTets cut2cwCupTets at hT_mem
    rcases List.mem_append.mp hT_mem with hInLid | hInWall
    · rcases List.mem_map.mp hInLid with ⟨d, hd_mem, rfl⟩
      obtain ⟨hx1_Icc, hConeCases⟩ := (hConeD d hDet).1 x hx_cell
      have hx_cone : x ∈ cut2cwLidConeSet p₀ D_lid := by
        refine ⟨hx1_Icc, ?_⟩
        rcases hConeCases with h0 | ⟨hx1_pos, hq_tri⟩
        · exact Or.inl h0
        · refine Or.inr ⟨hx1_pos, ?_⟩
          dsimp [D_lid, isInt]
          rw [hLidCover]
          exact ⟨d, hd_mem, hq_tri⟩
      have hCupEq : Ψ_cup x = cut2cwLidEval v_u p₀ Ψ_lid x := by
        dsimp [Ψ_cup, cut2cwCupMap]; rw [if_pos hx_cone]
      rw [hCupEq]
      unfold cut2cwLidEval
      split_ifs with hx1_le0
      · have hw0_mem : Ψ_lid p₀ ∈ cut2cLocalLidSet K' h' c₁ δ vMap u b := by
          rw [← hPsiLidImg]; exact ⟨p₀, hp0_D, rfl⟩
        have hSeg0 := hLidSegInCup (Ψ_lid p₀) hw0_mem 0 ⟨le_rfl, zero_le_one⟩
        simpa using hSeg0
      · have hx1_pos : 0 < x 1 := lt_of_not_ge hx1_le0
        rcases hConeCases with ⟨hx1_eq0, _⟩ | ⟨_, hq_tri⟩
        · linarith
        · have hq_D : p₀ + (x 1)⁻¹ • (cut2cProj02 x - p₀) ∈ D_lid := by
            dsimp [D_lid, isInt]; rw [hLidCover]; exact ⟨d, hd_mem, hq_tri⟩
          have hw_mem : Ψ_lid (p₀ + (x 1)⁻¹ • (cut2cProj02 x - p₀)) ∈
              cut2cLocalLidSet K' h' c₁ δ vMap u b := by
            rw [← hPsiLidImg]; exact ⟨_, hq_D, rfl⟩
          exact hLidSegInCup _ hw_mem (x 1) hx1_Icc
    · rcases List.mem_map.mp hInWall with ⟨rec, hrec_mem, rfl⟩
      have hEqWall : Ψ_cup x = cut2cwTetAffEval rec.1 rec.2 x :=
        hWallEq rec hrec_mem hx_cell
      rw [hEqWall]
      obtain ⟨hb_nn, hb_sum, _⟩ := (hTetCramer rec.1 hDet).1 x hx_cell
      exact hWallFwd rec hrec_mem (cut2cwTetBary rec.1 x) hb_nn hb_sum
  · rintro z ⟨t, ht, hvu_t, hSide, hz_carr, hz_slab, hz_dom⟩
    obtain ⟨hz_nn, hz_sum, hz_supp⟩ := hz_carr
    obtain ⟨hτ_nn, hSlabIff, _, hZeroIff, hExtLe⟩ := hTauLaws t ht hvu_t hSide z ⟨hz_nn, hz_sum, hz_supp⟩
    let τ := cut2cwTauExt h' c₁ δ C'₂ z
    have hτ_le1 : τ ≤ 1 := hSlabIff.mp hz_slab
    by_cases hτ0 : τ = 0
    · have hz_out : ∀ w : Fin K'.n, w ∉ C'₂ → z w = 0 := hZeroIff.mp hτ0
      obtain ⟨i₀, hact, α₀, α₁, α₂, hα₀, hα₁, hα₂, hα_sum, hle1, hle2, hz_eq⟩ :=
        hCoreDecomp t ht hvu_t z ⟨hz_nn, hz_sum, hz_supp⟩ hz_dom hz_out
      have hiQ : i₀.val < Q.length := by rw [hlenQ]; exact i₀.isLt
      have hjQ : (i₀.val + 1) % us.length < Q.length := by
        rw [hlenQ]; exact Nat.mod_lt _ (Nat.zero_lt_of_lt i₀.isLt)
      let q := α₀ • p₀ + α₁ • (Q[i₀.val]'hiQ) + α₂ • (Q[(i₀.val + 1) % us.length]'hjQ)
      have hx_cyl : cut2cMkColPt 0 q ∈ Cyl_u := by
        rw [show Cyl_u = _ from hModelEq]
        exact hCoreDom i₀ hact hiQ hjQ α₀ α₁ α₂ hα₀ hα₁ hα₂ hα_sum hle1 hle2
      have hEval := hCoreEval i₀ hact hiQ hjQ α₀ α₁ α₂ hα₀ hα₁ hα₂ hα_sum hx_cyl
      exact ⟨cut2cMkColPt 0 q, hx_cyl, hEval.trans hz_eq.symm⟩
    · have hτ_pos : 0 < τ := lt_of_le_of_ne hτ_nn (Ne.symm hτ0)
      have hEraseNe : (Finset.univ.erase u : Finset (Fin N₂)).Nonempty := by
        refine ⟨us[0]'(by omega), Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
        intro hEq; exact hu_not (hEq ▸ List.getElem_mem (by omega))
      obtain ⟨u_star, hustar_mem, hustar_max⟩ :=
        Finset.exists_max_image (Finset.univ.erase u) (fun u' => z (vMap u')) hEraseNe
      let ρ := 1 - z v_u + z (vMap u_star)
      by_cases hρ_le_τ : ρ ≤ τ
      · let w_lid : Fin K'.n → ℝ := fun i => τ⁻¹ * (z i - if i = v_u then 1 - τ else 0)
        have h1mzv_le : 1 - z v_u ≤ τ := by
          have hustar_nn : 0 ≤ z (vMap u_star) := hz_nn _
          dsimp [ρ] at hρ_le_τ; linarith
        have hw_carr : w_lid ∈ zhSimplexCarrier K'.n (zhTetFinset t) := by
          refine ⟨?_, ?_, ?_⟩
          · intro i
            dsimp [w_lid]
            refine mul_nonneg (inv_nonneg.mpr (le_of_lt hτ_pos)) ?_
            split_ifs with hi
            · subst hi; linarith
            · linarith [hz_nn i]
          · dsimp [w_lid]
            rw [← Finset.mul_sum, Finset.sum_sub_distrib, hz_sum, Finset.sum_ite_eq',
              if_pos (Finset.mem_univ v_u)]
            field_simp [hτ0]; ring
          · intro i hi_not
            have hi_ne : i ≠ v_u := fun h => hi_not (h ▸ hvu_t)
            dsimp [w_lid]
            rw [hz_supp i hi_not, if_neg hi_ne, sub_zero, mul_zero]
        have hw_tau1 : cut2cwTauExt h' c₁ δ C'₂ w_lid = 1 := by
          have hEq : cut2cwTauExt h' c₁ δ C'₂ w_lid = τ⁻¹ * cut2cwTauExt h' c₁ δ C'₂ z := by
            unfold cut2cwTauExt
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun w hw => ?_
            have hw_ne : w ≠ v_u := fun h => (Finset.mem_sdiff.mp hw).2 (h ▸ hv_u_C2)
            dsimp [w_lid]
            rw [if_neg hw_ne, sub_zero, mul_assoc]
          rw [hEq, show cut2cwTauExt h' c₁ δ C'₂ z = τ from rfl, inv_mul_cancel₀ hτ0]
        have hw_ht : (∑ i : Fin K'.n, w_lid i * h' i) = (if b then c₁ + δ else c₁ - δ) :=
          (hTauLaws t ht hvu_t hSide w_lid hw_carr).2.2.1.mpr hw_tau1
        have hw_dom : ∀ u' : Fin N₂, w_lid (vMap u') ≤ w_lid v_u := by
          intro u'
          by_cases hu' : u' = u
          · subst hu'; exact le_rfl
          · have hu'_er : u' ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hu', Finset.mem_univ _⟩
            have hle_star : z (vMap u') ≤ z (vMap u_star) := hustar_max u' hu'_er
            have hv_ne : vMap u' ≠ v_u := fun h => hu' (hvMapInj h)
            dsimp [w_lid]
            rw [if_neg hv_ne, if_pos rfl, sub_zero]
            refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (le_of_lt hτ_pos))
            dsimp [ρ] at hρ_le_τ; linarith
        have hw_in_lid : w_lid ∈ cut2cLocalLidSet K' h' c₁ δ vMap u b :=
          ⟨t, ht, hvu_t, hSide, hw_carr, hw_ht, hw_dom⟩
        rw [← hPsiLidImg] at hw_in_lid
        obtain ⟨q_lid, hq_D, hPsi_q⟩ := hw_in_lid
        have hq_ex : ∃ d ∈ lidTris2D, q_lid ∈ triHull2D d := by
          rw [hLidCover] at hq_D; exact hq_D
        obtain ⟨d, hd_mem, hq_tri⟩ := hq_ex
        let T_d : Tet3 :=
          (cut2cMkColPt 0 p₀, cut2cMkColPt 1 d.1, cut2cMkColPt 1 d.2.2, cut2cMkColPt 1 d.2.1)
        have hTd_mem : T_d ∈ cupTets :=
          List.mem_append_left _ (List.mem_map_of_mem hd_mem)
        have hDet_Td : 0 < tetDet T_d := hPosDet T_d hTd_mem
        let x := cut2cMkColPt τ ((1 - τ) • p₀ + τ • q_lid)
        have hx_cell : x ∈ polyCellSet (tetCell T_d) :=
          (hConeD d hDet_Td).2 τ ⟨hτ_nn, hτ_le1⟩ q_lid hq_tri
        have hx_cyl : x ∈ Cyl_u := ⟨T_d, hTd_mem, hx_cell⟩
        have hx0_eq : x 0 = (1 - τ) * p₀.1 + τ * q_lid.1 := by simp [x, cut2cMkColPt, BraidClosure.mkR3]
        have hx1_eq : x 1 = τ := by simp [x, cut2cMkColPt, BraidClosure.mkR3]
        have hx2_eq : x 2 = (1 - τ) * p₀.2 + τ * q_lid.2 := by simp [x, cut2cMkColPt, BraidClosure.mkR3]
        have hRayEq : p₀ + (x 1)⁻¹ • (cut2cProj02 x - p₀) = q_lid := by
          ext
          · simp only [cut2cProj02, Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul,
              hx0_eq, hx1_eq]
            field_simp [hτ0]; ring
          · simp only [cut2cProj02, Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul,
              hx2_eq, hx1_eq]
            field_simp [hτ0]; ring
        have hx_cone : x ∈ cut2cwLidConeSet p₀ D_lid := by
          refine ⟨⟨by linarith, by linarith⟩, Or.inr ⟨by linarith, ?_⟩⟩
          rw [hRayEq]; exact hq_D
        refine ⟨x, hx_cyl, ?_⟩
        have hCupEq : Ψ_cup x = cut2cwLidEval v_u p₀ Ψ_lid x := by
          dsimp [Ψ_cup, cut2cwCupMap]; rw [if_pos hx_cone]
        rw [hCupEq]
        unfold cut2cwLidEval
        rw [if_neg (by linarith : ¬ x 1 ≤ 0), hRayEq, hPsi_q, hx1_eq]
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter_one_eval, w_lid]
        rw [← mul_assoc, mul_inv_cancel₀ hτ0, one_mul]
        split_ifs <;> ring
      · have hτ_lt_ρ : τ < ρ := lt_of_not_ge hρ_le_τ
        have hustar_pos : 0 < z (vMap u_star) := by
          by_contra hle0
          have h0 : z (vMap u_star) = 0 := le_antisymm (not_lt.mp hle0) (hz_nn _)
          have hAllC2Zero : ∀ y ∈ Finset.univ ∩ C'₂, y ≠ v_u → z y = 0 := by
            intro y hy hy_ne
            rcases Finset.mem_image.mp (Finset.mem_inter.mp hy).2 with ⟨u', _, rfl⟩
            have hu'_ne : u' ≠ u := fun h => hy_ne (h ▸ rfl)
            have hu'_er : u' ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hu'_ne, Finset.mem_univ _⟩
            exact le_antisymm ((hustar_max u' hu'_er).trans_eq h0) (hz_nn _)
          have hSumIn : ∑ y ∈ Finset.univ ∩ C'₂, z y = z v_u := by
            have hvu_in : ({v_u} : Finset (Fin K'.n)) ⊆ Finset.univ ∩ C'₂ :=
              Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨Finset.mem_univ _, hv_u_C2⟩)
            rw [← Finset.sum_subset hvu_in (fun y hy hynot => hAllC2Zero y hy (by simpa using hynot)),
              Finset.sum_singleton]
          have hSplit : (Finset.univ : Finset (Fin K'.n)) =
              (Finset.univ \ C'₂) ∪ (Finset.univ ∩ C'₂) := (Finset.sdiff_union_inter _ _).symm
          have h1 : (∑ w ∈ Finset.univ \ C'₂, z w) + z v_u = 1 := by
            rw [← hSumIn, ← Finset.sum_union (Finset.disjoint_sdiff_inter _ _), ← hSplit, hz_sum]
          have hρ_le : ρ ≤ τ := by dsimp [ρ]; linarith [hExtLe, h0, h1]
          linarith
        obtain ⟨rec, hrec_mem, μ₀, μ₁, μ₂, μ₃, hμ₀, hμ₁, hμ₂, hμ₃, hμ_sum, hz_comb⟩ :=
          hWallPre t ht hvu_t hSide z ⟨hz_nn, hz_sum, hz_supp⟩ hz_dom
            u_star hustar_mem hustar_max hustar_pos hτ_lt_ρ
        have hrec_cup : rec.1 ∈ cupTets :=
          List.mem_append_right _ (List.mem_map_of_mem hrec_mem)
        have hDet_rec : 0 < tetDet rec.1 := hPosDet rec.1 hrec_cup
        let x := μ₀ • rec.1.1 + μ₁ • rec.1.2.1 + μ₂ • rec.1.2.2.1 + μ₃ • rec.1.2.2.2
        obtain ⟨hx_cell, hBary⟩ :=
          (hTetCramer rec.1 hDet_rec).2 μ₀ μ₁ μ₂ μ₃ hμ₀ hμ₁ hμ₂ hμ₃ hμ_sum
        refine ⟨x, ⟨rec.1, hrec_cup, hx_cell⟩, ?_⟩
        have hEqWall : Ψ_cup x = cut2cwTetAffEval rec.1 rec.2 x :=
          hWallEq rec hrec_mem hx_cell
        rw [hEqWall]
        unfold cut2cwTetAffEval
        rw [hBary, Fin.sum_univ_four]
        simpa [add_assoc] using hz_comb

