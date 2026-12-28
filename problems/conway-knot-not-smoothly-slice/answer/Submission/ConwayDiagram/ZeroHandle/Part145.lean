import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part143
import Submission.ConwayDiagram.ZeroHandle.Part144

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem cut2c_link_chains_and_lid_comb_disk : ∀ (W₁₁ M₁_ext K' M₂_ext : ZHCombMan3)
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
      (vMap : Fin N₂ → Fin K'.n),
      IsCut2ETwoSidedAnnulusExcision W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁
        r₂ r₃ c₁ δ s₂ N₂ tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂
        K' ι_K' T_K'_m T_K'_p h' ψ' y₂' vMap
        M₂_ext ι₂_ext T_mer S_mid₂ v_r2₂ v_r3₂ ψ_ext →
      let C'₂ : Finset (Fin K'.n) := Finset.univ.image vMap
      let bdryDir := cut2eCycleDirEdges cyc₂_p ++ (cut2eCycleDirEdges cyc₂_m).map Prod.swap
      (∀ (F₁ F₂ : List (Finset (Fin K'.n))) (α β : Finset (Fin K'.n) → ℝ),
        (∀ s ∈ F₁, (s ∩ C'₂).Nonempty ∧ (∃ t ∈ K'.tets, s ⊆ zhTetFinset t) ∧ 0 < α s) →
        (∀ s ∈ F₂, (s ∩ C'₂).Nonempty ∧ (∃ t ∈ K'.tets, s ⊆ zhTetFinset t) ∧ 0 < β s) →
        (∀ a ∈ F₁, ∀ b ∈ F₁, a ⊆ b ∨ b ⊆ a) →
        (∀ a ∈ F₂, ∀ b ∈ F₂, a ⊆ b ∨ b ⊆ a) →
        (∑ s ∈ F₁.toFinset, α s • cut2cFlagPt K'.n h' c₁ δ C'₂ s) =
          (∑ s ∈ F₂.toFinset, β s • cut2cFlagPt K'.n h' c₁ δ C'₂ s) →
        F₁.toFinset = F₂.toFinset ∧ ∀ s ∈ F₁.toFinset, α s = β s) ∧
      (∀ u v : Fin N₂, (u, v) ∈ combDirEdges tris₂ → (u, v) ∉ bdryDir → (v, u) ∉ bdryDir →
        ∀ b : Bool,
          (∃ tChain wChain, IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u v b tChain wChain) ∧
          (∀ t₁ w₁ t₂ w₂,
            IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u v b t₁ w₁ →
            IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u v b t₂ w₂ →
            t₁ = t₂ ∧ w₁ = w₂) ∧
          (∀ tChain wChain,
            IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u v b tChain wChain →
            IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap v u b tChain.reverse wChain.reverse)) ∧
      (∀ u v : Fin N₂, ((u, v) ∈ bdryDir ∨ (v, u) ∈ bdryDir) →
        ∀ b : Bool,
          (∃ tChain wChain, IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u v b tChain wChain) ∧
          (∀ t₁ w₁ t₂ w₂,
            IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u v b t₁ w₁ →
            IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u v b t₂ w₂ →
            t₁ = t₂ ∧ w₁ = w₂) ∧
          (∀ tChain wChain,
            IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u v b tChain wChain →
            IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap v u b tChain wChain)) ∧
      (∀ u : Fin N₂, ∀ b : Bool, ∀ us : List (Fin N₂),
        3 ≤ us.length → us.Nodup → u ∉ us →
        ((u ∉ cyc₂_m ∧ u ∉ cyc₂_p ∧
          (combLinkArrows tris₂ u).Perm ((List.finRange us.length).map fun i =>
            (us[i.val]'i.isLt, us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))) ∨
         ((u ∈ cyc₂_m ∨ u ∈ cyc₂_p) ∧
          (∀ i : Fin us.length, i.val ≠ 0 → i.val ≠ us.length - 1 →
            us[i.val]'i.isLt ∉ cyc₂_m ∧ us[i.val]'i.isLt ∉ cyc₂_p) ∧
          (∀ h0 : 0 < us.length, ((u, us[0]'h0) ∈ bdryDir ∨ (us[0]'h0, u) ∈ bdryDir)) ∧
          (∀ hL : us.length - 1 < us.length,
            ((u, us[us.length - 1]'hL) ∈ bdryDir ∨ (us[us.length - 1]'hL, u) ∈ bdryDir)) ∧
          (combLinkArrows tris₂ u).Perm ((List.finRange (us.length - 1)).map fun i =>
            (us[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)),
             us[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt))))) →
        ∀ (tChainInt : Fin N₂ → List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n))
          (wChainInt : Fin N₂ → List (Fin K'.n))
          (tChainBdry : Fin N₂ → List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n))
          (wChainBdry : Fin N₂ → List (Fin K'.n)),
          (u ∉ cyc₂_m ∧ u ∉ cyc₂_p →
            ∀ v ∈ us, IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u v b (tChainInt v) (wChainInt v)) →
          ((u ∈ cyc₂_m ∨ u ∈ cyc₂_p) →
            (∀ i : Fin us.length, i.val ≠ 0 → i.val ≠ us.length - 1 →
              IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u (us[i.val]'i.isLt) b
                (tChainInt (us[i.val]'i.isLt)) (wChainInt (us[i.val]'i.isLt))) ∧
            (∀ h0 : 0 < us.length,
              IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u (us[0]'h0) b
                (tChainBdry (us[0]'h0)) (wChainBdry (us[0]'h0))) ∧
            (∀ hL : us.length - 1 < us.length,
              IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u (us[us.length - 1]'hL) b
                (tChainBdry (us[us.length - 1]'hL)) (wChainBdry (us[us.length - 1]'hL)))) →
          ((u ∈ cyc₂_m ∨ u ∈ cyc₂_p) → ∀ h0 : 0 < us.length, ∀ hL : us.length - 1 < us.length,
            ∃! bChain : List (Fin K'.n),
              IsCut2CBdryArcChain K' h' c₁ vMap u (us[0]'h0) (us[us.length - 1]'hL) b bChain) ∧
          ∃ cyc_lid : List (Fin (cut2cSdCard K')),
            IsCombDisk2 (cut2cSdCard K') (cut2cLidTris K' h' c₁ vMap u b) ∧
            IsBdryCycleWalk2 (cut2cSdCard K') (cut2cLidTris K' h' c₁ vMap u b) cyc_lid ∧
            (u ∉ cyc₂_m ∧ u ∉ cyc₂_p →
              (cyc_lid.map (fun j => ((cut2cSdEquiv K').symm j).1)) =
                (List.finRange us.length).flatMap (fun i =>
                  let v := us[i.val]'i.isLt
                  (cut2cIntEdgeRimSimps (vMap u) (vMap v) (tChainInt v) (wChainInt v)).dropLast)) ∧
            (∀ h0 : 0 < us.length, ∀ hL : us.length - 1 < us.length, ∀ bChain : List (Fin K'.n),
              (u ∈ cyc₂_m ∨ u ∈ cyc₂_p) →
              IsCut2CBdryArcChain K' h' c₁ vMap u (us[0]'h0) (us[us.length - 1]'hL) b bChain →
              (cyc_lid.map (fun j => ((cut2cSdEquiv K').symm j).1)) =
                (cut2cBdryEdgeRimSimps (vMap u) (vMap (us[0]'h0))
                  (tChainBdry (us[0]'h0)) (wChainBdry (us[0]'h0))).dropLast ++
                ((List.finRange (us.length - 2)).flatMap (fun i =>
                  let v := us[i.val + 1]'(by omega)
                  (cut2cIntEdgeRimSimps (vMap u) (vMap v) (tChainInt v) (wChainInt v)).dropLast)) ++
                (cut2cBdryEdgeRimSimps (vMap u) (vMap (us[us.length - 1]'hL))
                  (tChainBdry (us[us.length - 1]'hL)) (wChainBdry (us[us.length - 1]'hL))).reverse ++
                cut2cBdryArcRimSimps (vMap u) bChain) ∧
            cut2cSdWeightedIncl K' h' c₁ δ C'₂ '' surf2Carrier (cut2cSdCard K') (cut2cLidTris K' h' c₁ vMap u b) =
              cut2cLocalLidSet K' h' c₁ δ vMap u b ∧
            Set.InjOn (cut2cSdWeightedIncl K' h' c₁ δ C'₂)
              (surf2Carrier (cut2cSdCard K') (cut2cLidTris K' h' c₁ vMap u b))) :=
by
  
  have hWeightedFlagUnique :
      ∀ (n : ℕ) (h' : Fin n → ℝ) (c₁ δ : ℝ) (C'₂ : Finset (Fin n))
        (F₁ F₂ : List (Finset (Fin n))) (α β : Finset (Fin n) → ℝ),
        0 < δ →
        (∀ s ∈ F₁, (s ∩ C'₂).Nonempty ∧ (∀ b ∈ s \ C'₂, 3 * δ ≤ |h' b - c₁|) ∧ 0 < α s) →
        (∀ s ∈ F₂, (s ∩ C'₂).Nonempty ∧ (∀ b ∈ s \ C'₂, 3 * δ ≤ |h' b - c₁|) ∧ 0 < β s) →
        (∀ a ∈ F₁, ∀ b ∈ F₁, a ⊆ b ∨ b ⊆ a) →
        (∀ a ∈ F₂, ∀ b ∈ F₂, a ⊆ b ∨ b ⊆ a) →
        (∑ s ∈ F₁.toFinset, α s • cut2cFlagPt n h' c₁ δ C'₂ s) =
          (∑ s ∈ F₂.toFinset, β s • cut2cFlagPt n h' c₁ δ C'₂ s) →
        F₁.toFinset = F₂.toFinset ∧ ∀ s ∈ F₁.toFinset, α s = β s := by
    intro n h' c₁ δ C'₂ F₁ F₂ α₀ β₀ hδ hF₁ hF₂ hOrdF₁ hOrdF₂ hSumEq
    let Valid : Finset (Fin n) → Prop :=
      fun s => (s ∩ C'₂).Nonempty ∧ ∀ b ∈ s \ C'₂, 3 * δ ≤ |h' b - c₁|
    let cA : Finset (Fin n) → ℝ := fun s =>
      if (s \ C'₂).card = 0 then ((s ∩ C'₂).card : ℝ)⁻¹
      else (((s ∩ C'₂).card : ℝ) * ((s \ C'₂).card : ℝ))⁻¹ *
        ∑ b ∈ s \ C'₂, (1 - δ / |h' b - c₁|)
    let normExt : (Fin n → ℝ) → Fin n → ℝ := fun z b => z b * |h' b - c₁| / δ
    let tauExt : (Fin n → ℝ) → ℝ := fun z => ∑ b ∈ Finset.univ \ C'₂, normExt z b
    let vec : Finset (Finset (Fin n)) → (Finset (Fin n) → ℝ) → (Fin n → ℝ) :=
      fun S γ => ∑ s ∈ S, γ s • cut2cFlagPt n h' c₁ δ C'₂ s
    have hCrossApply : ∀ (u b i : Fin n),
        cut2cCrossPt n h' c₁ δ u b i =
          (if i = u then 1 - δ / |h' b - c₁| else 0) +
          (if i = b then δ / |h' b - c₁| else 0) := by
      intro u b i
      simp [cut2cCrossPt, Pi.single_apply]
    have hcA_pos : ∀ s : Finset (Fin n), Valid s → 0 < cA s := by
      intro s ⟨hsA, hsB⟩
      dsimp only [cA]
      split_ifs with h0
      · exact inv_pos.mpr (Nat.cast_pos.mpr hsA.card_pos)
      · have hsB_ne : (s \ C'₂).Nonempty := Finset.card_ne_zero.mp h0
        have hcApos : (0 : ℝ) < ((s ∩ C'₂).card : ℝ) := Nat.cast_pos.mpr hsA.card_pos
        have hcBpos : (0 : ℝ) < ((s \ C'₂).card : ℝ) := Nat.cast_pos.mpr hsB_ne.card_pos
        apply mul_pos (inv_pos.mpr (mul_pos hcApos hcBpos))
        refine Finset.sum_pos (fun b hb => ?_) hsB_ne
        have hb3 : 3 * δ ≤ |h' b - c₁| := hsB b hb
        have habs : 0 < |h' b - c₁| := by linarith
        have hdiv : δ / |h' b - c₁| ≤ 1 / 3 := (div_le_iff₀ habs).mpr (by linarith)
        linarith
    have hFlag_sum : ∀ s : Finset (Fin n), Valid s →
        ∑ i : Fin n, cut2cFlagPt n h' c₁ δ C'₂ s i = 1 := by
      intro s ⟨hsA, _⟩
      dsimp only [cut2cFlagPt]
      split_ifs with h0
      · dsimp only [simpBarycenter]
        have hs_ne : s.Nonempty := hsA.mono Finset.inter_subset_left
        have hcard_ne : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs_ne.card_pos.ne'
        rw [← Finset.sum_filter]
        have hfilt : Finset.univ.filter (fun i => i ∈ s) = s := by ext i; simp
        rw [hfilt, Finset.sum_const, nsmul_eq_mul]
        exact mul_one_div_cancel hcard_ne
      · have hsB_ne : (s \ C'₂).Nonempty := Finset.card_ne_zero.mp h0
        have hcA_ne : ((s ∩ C'₂).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hsA.card_pos.ne'
        have hcB_ne : ((s \ C'₂).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hsB_ne.card_pos.ne'
        simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, ← Finset.mul_sum]
        have hcross_sum : ∀ u ∈ s ∩ C'₂, ∀ b ∈ s \ C'₂,
            ∑ i : Fin n, cut2cCrossPt n h' c₁ δ u b i = 1 := by
          intro u _ b _
          simp only [hCrossApply, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
            ↓reduceIte]
          ring
        have hswap :
            ∑ x : Fin n, ∑ u ∈ s ∩ C'₂, ∑ b ∈ s \ C'₂, cut2cCrossPt n h' c₁ δ u b x =
              ∑ u ∈ s ∩ C'₂, ∑ b ∈ s \ C'₂, ∑ x : Fin n, cut2cCrossPt n h' c₁ δ u b x := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_comm]
        rw [hswap]
        have dinner :
            ∑ u ∈ s ∩ C'₂, ∑ b ∈ s \ C'₂, ∑ x : Fin n, cut2cCrossPt n h' c₁ δ u b x =
              ((s ∩ C'₂).card : ℝ) * ((s \ C'₂).card : ℝ) := by
          calc
            _ = ∑ _u ∈ s ∩ C'₂, ∑ _b ∈ s \ C'₂, (1 : ℝ) :=
              Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun b hb => hcross_sum u hu b hb
            _ = ((s ∩ C'₂).card : ℝ) * ((s \ C'₂).card : ℝ) := by
              simp [Finset.sum_const, nsmul_eq_mul]
        rw [dinner, inv_mul_cancel₀ (mul_ne_zero hcA_ne hcB_ne)]
    have hFlag_C2 : ∀ s : Finset (Fin n), Valid s → ∀ u ∈ C'₂,
        cut2cFlagPt n h' c₁ δ C'₂ s u = if u ∈ s ∩ C'₂ then cA s else 0 := by
      intro s _ u huC
      dsimp only [cut2cFlagPt, cA]
      by_cases h0 : (s \ C'₂).card = 0
      · simp only [h0, ↓reduceIte, simpBarycenter]
        have hs_sub : s ⊆ C'₂ := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)
        have hs_eq : s ∩ C'₂ = s := Finset.inter_eq_left.mpr hs_sub
        by_cases huA : u ∈ s ∩ C'₂
        · have hus : u ∈ s := (Finset.mem_inter.mp huA).1
          simp [hus, hs_eq, one_div]
        · have hus : u ∉ s := fun h => huA (Finset.mem_inter.mpr ⟨h, huC⟩)
          simp [huA, hus]
      · simp only [h0, ↓reduceIte, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
        have dinner :
            ∑ u' ∈ s ∩ C'₂, ∑ b ∈ s \ C'₂, cut2cCrossPt n h' c₁ δ u' b u =
              if u ∈ s ∩ C'₂ then ∑ b ∈ s \ C'₂, (1 - δ / |h' b - c₁|) else 0 := by
          calc
            _ = ∑ u' ∈ s ∩ C'₂, if u = u' then ∑ b ∈ s \ C'₂, (1 - δ / |h' b - c₁|) else 0 := by
              refine Finset.sum_congr rfl fun u' _ => ?_
              by_cases huu' : u = u'
              · simp only [huu', ↓reduceIte]
                refine Finset.sum_congr rfl fun b hb => ?_
                have hbu : u' ≠ b := by
                  intro h
                  rw [huu', h] at huC
                  exact (Finset.mem_sdiff.mp hb).2 huC
                simp [hCrossApply, hbu]
              · simp only [huu', ↓reduceIte]
                refine Finset.sum_eq_zero fun b hb => ?_
                have hbu : u ≠ b := fun h => (Finset.mem_sdiff.mp hb).2 (h ▸ huC)
                simp [hCrossApply, huu', hbu]
            _ = if u ∈ s ∩ C'₂ then ∑ b ∈ s \ C'₂, (1 - δ / |h' b - c₁|) else 0 := by
              simp [Finset.sum_ite_eq]
        rw [dinner]
        by_cases huA : u ∈ s ∩ C'₂ <;> simp [huA]
    have hFlag_ext : ∀ s : Finset (Fin n), Valid s → ∀ b ∈ Finset.univ \ C'₂,
        normExt (cut2cFlagPt n h' c₁ δ C'₂ s) b =
          if (s \ C'₂).card = 0 then 0
          else if b ∈ s \ C'₂ then (((s \ C'₂).card : ℝ))⁻¹ else 0 := by
      intro s ⟨hsA, hsB⟩ b hbU
      have hbC : b ∉ C'₂ := (Finset.mem_sdiff.mp hbU).2
      dsimp only [normExt, cut2cFlagPt]
      by_cases h0 : (s \ C'₂).card = 0
      · have hs_sub : s ⊆ C'₂ := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)
        have hbs : b ∉ s := fun h => hbC (hs_sub h)
        simp [h0, simpBarycenter, hbs]
      · simp only [h0, ↓reduceIte, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
        by_cases hbB : b ∈ s \ C'₂
        · simp only [hbB, ↓reduceIte]
          have hcA_ne : ((s ∩ C'₂).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hsA.card_pos.ne'
          have hb3 : 3 * δ ≤ |h' b - c₁| := hsB b hbB
          have habs_ne : |h' b - c₁| ≠ 0 := by linarith
          have hδ_ne : δ ≠ 0 := hδ.ne'
          have hsum_b :
              ∑ u' ∈ s ∩ C'₂, ∑ b' ∈ s \ C'₂, cut2cCrossPt n h' c₁ δ u' b' b =
                ((s ∩ C'₂).card : ℝ) * (δ / |h' b - c₁|) := by
            calc
              _ = ∑ _u' ∈ s ∩ C'₂, (δ / |h' b - c₁|) := by
                refine Finset.sum_congr rfl fun u' hu' => ?_
                have hbu' : b ≠ u' := fun h => hbC (h ▸ (Finset.mem_inter.mp hu').2)
                calc
                  ∑ b' ∈ s \ C'₂, cut2cCrossPt n h' c₁ δ u' b' b
                    = ∑ b' ∈ s \ C'₂, if b = b' then δ / |h' b' - c₁| else 0 := by
                      refine Finset.sum_congr rfl fun b' _ => ?_
                      simp [hCrossApply, hbu']
                  _ = δ / |h' b - c₁| := by
                      simp [Finset.sum_ite_eq, hbB]
              _ = ((s ∩ C'₂).card : ℝ) * (δ / |h' b - c₁|) := by
                simp [Finset.sum_const, nsmul_eq_mul]
          rw [hsum_b]
          field_simp [hcA_ne, habs_ne, hδ_ne]
        · simp only [hbB, ↓reduceIte]
          have hzero : ∑ u' ∈ s ∩ C'₂, ∑ b' ∈ s \ C'₂, cut2cCrossPt n h' c₁ δ u' b' b = 0 := by
            refine Finset.sum_eq_zero fun u' hu' => Finset.sum_eq_zero fun b' hb' => ?_
            have hbu' : b ≠ u' := fun h => hbC (h ▸ (Finset.mem_inter.mp hu').2)
            have hbb' : b ≠ b' := fun h => hbB (h ▸ hb')
            simp [hCrossApply, hbu', hbb']
          rw [hzero, mul_zero, zero_mul, zero_div]
    have hFlag_tau : ∀ s : Finset (Fin n), Valid s →
        tauExt (cut2cFlagPt n h' c₁ δ C'₂ s) = if (s \ C'₂).card = 0 then 0 else 1 := by
      intro s hs
      dsimp only [tauExt]
      calc
        ∑ b ∈ Finset.univ \ C'₂, normExt (cut2cFlagPt n h' c₁ δ C'₂ s) b
          = ∑ b ∈ Finset.univ \ C'₂,
              (if (s \ C'₂).card = 0 then 0
               else if b ∈ s \ C'₂ then (((s \ C'₂).card : ℝ))⁻¹ else 0) :=
            Finset.sum_congr rfl fun b hb => hFlag_ext s hs b hb
        _ = if (s \ C'₂).card = 0 then 0 else 1 := by
            split_ifs with h0
            · simp
            · rw [← Finset.sum_filter]
              have hfilt : (Finset.univ \ C'₂).filter (fun b => b ∈ s \ C'₂) = s \ C'₂ := by
                ext b; simp [Finset.mem_sdiff]
              have hcB_ne : ((s \ C'₂).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
              rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcB_ne]
    have hVec_sum : ∀ (S : Finset (Finset (Fin n))) (γ : Finset (Fin n) → ℝ),
        (∀ s ∈ S, Valid s) → ∑ i : Fin n, vec S γ i = ∑ s ∈ S, γ s := by
      intro S γ hS
      dsimp only [vec]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [← Finset.mul_sum, hFlag_sum s (hS s hs), mul_one]
    have hVec_norm : ∀ (S : Finset (Finset (Fin n))) (γ : Finset (Fin n) → ℝ) (b : Fin n),
        normExt (vec S γ) b = ∑ s ∈ S, γ s * normExt (cut2cFlagPt n h' c₁ δ C'₂ s) b := by
      intro S γ b
      dsimp only [normExt, vec]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun s _ => ?_
      ring
    have hVec_tau : ∀ (S : Finset (Finset (Fin n))) (γ : Finset (Fin n) → ℝ),
        tauExt (vec S γ) = ∑ s ∈ S, γ s * tauExt (cut2cFlagPt n h' c₁ δ C'₂ s) := by
      intro S γ
      dsimp only [tauExt]
      simp_rw [hVec_norm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.mul_sum]
    have hExistsMin : ∀ S : Finset (Finset (Fin n)), S.Nonempty →
        (∀ a ∈ S, ∀ b ∈ S, a ⊆ b ∨ b ⊆ a) →
        ∃ s₀ ∈ S, ∀ s ∈ S, s₀ ⊆ s := by
      intro S hne hOrd
      obtain ⟨s₀, hs₀, hmin⟩ := Finset.exists_min_image S Finset.card hne
      refine ⟨s₀, hs₀, fun s hs => ?_⟩
      rcases hOrd s₀ hs₀ s hs with hsub | hsup
      · exact hsub
      · have heq := Finset.eq_of_subset_of_card_le hsup (hmin s hs)
        exact heq ▸ Finset.Subset.refl _
    have hMin_C2 : ∀ (S : Finset (Finset (Fin n))) (γ : Finset (Fin n) → ℝ) (s₀ : Finset (Fin n)),
        s₀ ∈ S → (∀ s ∈ S, s₀ ⊆ s) → (∀ s ∈ S, Valid s ∧ 0 < γ s) →
        ∀ u : Fin n, u ∈ s₀ ∩ C'₂ ↔ (u ∈ C'₂ ∧ ∀ v ∈ C'₂, vec S γ v ≤ vec S γ u) := by
      intro S γ s₀ hs₀ hsub hS u
      have hVal_u : ∀ v ∈ C'₂,
          vec S γ v = ∑ s ∈ S, if v ∈ s ∩ C'₂ then γ s * cA s else 0 := by
        intro v hvC
        dsimp only [vec]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun s hs => ?_
        rw [hFlag_C2 s (hS s hs).1 v hvC]
        split_ifs <;> ring
      have hLe_top : ∀ v ∈ C'₂, vec S γ v ≤ ∑ s ∈ S, γ s * cA s := by
        intro v hvC
        rw [hVal_u v hvC]
        refine Finset.sum_le_sum fun s hs => ?_
        split_ifs
        · exact le_rfl
        · exact le_of_lt (mul_pos (hS s hs).2 (hcA_pos s (hS s hs).1))
      have hEq_top : ∀ v ∈ s₀ ∩ C'₂, vec S γ v = ∑ s ∈ S, γ s * cA s := by
        intro v hv0
        have hvC : v ∈ C'₂ := (Finset.mem_inter.mp hv0).2
        rw [hVal_u v hvC]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hvs : v ∈ s ∩ C'₂ := Finset.inter_subset_inter_right (hsub s hs) hv0
        simp [hvs]
      constructor
      · intro hu0
        refine ⟨(Finset.mem_inter.mp hu0).2, fun v hvC => ?_⟩
        rw [hEq_top u hu0]
        exact hLe_top v hvC
      · rintro ⟨huC, hmax⟩
        by_contra hu0
        obtain ⟨v₀, hv₀⟩ := (hS s₀ hs₀).1.1
        have hv₀C : v₀ ∈ C'₂ := (Finset.mem_inter.mp hv₀).2
        have hlt : vec S γ u < ∑ s ∈ S, γ s * cA s := by
          rw [hVal_u u huC]
          refine Finset.sum_lt_sum (fun s hs => ?_) ⟨s₀, hs₀, ?_⟩
          · split_ifs
            · exact le_rfl
            · exact le_of_lt (mul_pos (hS s hs).2 (hcA_pos s (hS s hs).1))
          · simp only [hu0, ↓reduceIte]
            exact mul_pos (hS s₀ hs₀).2 (hcA_pos s₀ (hS s₀ hs₀).1)
        have hle := hmax v₀ hv₀C
        rw [hEq_top v₀ hv₀] at hle
        linarith
    have hTau_eq_iff : ∀ (S : Finset (Finset (Fin n))) (γ : Finset (Fin n) → ℝ),
        (∀ s ∈ S, Valid s ∧ 0 < γ s) →
        (tauExt (vec S γ) = ∑ i : Fin n, vec S γ i ↔ ∀ s ∈ S, (s \ C'₂).card ≠ 0) := by
      intro S γ hS
      rw [hVec_tau S γ, hVec_sum S γ (fun s hs => (hS s hs).1)]
      constructor
      · intro heq s₀ hs₀ h0
        have hlt : ∑ s ∈ S, γ s * tauExt (cut2cFlagPt n h' c₁ δ C'₂ s) < ∑ s ∈ S, γ s := by
          refine Finset.sum_lt_sum (fun s hs => ?_) ⟨s₀, hs₀, ?_⟩
          · rw [hFlag_tau s (hS s hs).1]
            split_ifs
            · linarith [(hS s hs).2]
            · linarith
          · rw [hFlag_tau s₀ (hS s₀ hs₀).1]
            simp only [h0, ↓reduceIte, mul_zero]
            exact (hS s₀ hs₀).2
        linarith
      · intro hall
        refine Finset.sum_congr rfl fun s hs => ?_
        rw [hFlag_tau s (hS s hs).1]
        have hne := hall s hs
        simp [hne]
    have hMin_ext : ∀ (S : Finset (Finset (Fin n))) (γ : Finset (Fin n) → ℝ) (s₀ : Finset (Fin n)),
        s₀ ∈ S → (∀ s ∈ S, s₀ ⊆ s) → (∀ s ∈ S, Valid s ∧ 0 < γ s) →
        (∀ s ∈ S, (s \ C'₂).card ≠ 0) →
        ∀ b : Fin n, b ∈ s₀ \ C'₂ ↔
          (b ∈ Finset.univ \ C'₂ ∧
            ∀ b' ∈ Finset.univ \ C'₂, normExt (vec S γ) b' ≤ normExt (vec S γ) b) := by
      intro S γ s₀ hs₀ hsub hS hall b
      have hTermPos : ∀ s ∈ S, 0 < γ s * (((s \ C'₂).card : ℝ))⁻¹ := by
        intro s hs
        have hcpos : (0 : ℝ) < ((s \ C'₂).card : ℝ) :=
          Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hall s hs))
        exact mul_pos (hS s hs).2 (inv_pos.mpr hcpos)
      have hVal_b : ∀ b' ∈ Finset.univ \ C'₂,
          normExt (vec S γ) b' =
            ∑ s ∈ S, if b' ∈ s \ C'₂ then γ s * (((s \ C'₂).card : ℝ))⁻¹ else 0 := by
        intro b' hb'
        rw [hVec_norm S γ b']
        refine Finset.sum_congr rfl fun s hs => ?_
        rw [hFlag_ext s (hS s hs).1 b' hb']
        have hne := hall s hs
        simp only [hne, ↓reduceIte]
        split_ifs <;> ring
      have hLe_top : ∀ b' ∈ Finset.univ \ C'₂,
          normExt (vec S γ) b' ≤ ∑ s ∈ S, γ s * (((s \ C'₂).card : ℝ))⁻¹ := by
        intro b' hb'
        rw [hVal_b b' hb']
        refine Finset.sum_le_sum fun s hs => ?_
        split_ifs
        · exact le_rfl
        · exact le_of_lt (hTermPos s hs)
      have hEq_top : ∀ b' ∈ s₀ \ C'₂,
          normExt (vec S γ) b' = ∑ s ∈ S, γ s * (((s \ C'₂).card : ℝ))⁻¹ := by
        intro b' hb'0
        have hb'U : b' ∈ Finset.univ \ C'₂ :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hb'0).2⟩
        rw [hVal_b b' hb'U]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hb's : b' ∈ s \ C'₂ := Finset.sdiff_subset_sdiff (hsub s hs) (Finset.Subset.refl _) hb'0
        simp [hb's]
      constructor
      · intro hb0
        have hbU : b ∈ Finset.univ \ C'₂ :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hb0).2⟩
        refine ⟨hbU, fun b' hb'U => ?_⟩
        rw [hEq_top b hb0]
        exact hLe_top b' hb'U
      · rintro ⟨hbU, hmax⟩
        by_contra hb0
        obtain ⟨b₀, hb₀⟩ := Finset.card_ne_zero.mp (hall s₀ hs₀)
        have hb₀U : b₀ ∈ Finset.univ \ C'₂ :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hb₀).2⟩
        have hlt : normExt (vec S γ) b < ∑ s ∈ S, γ s * (((s \ C'₂).card : ℝ))⁻¹ := by
          rw [hVal_b b hbU]
          refine Finset.sum_lt_sum (fun s hs => ?_) ⟨s₀, hs₀, ?_⟩
          · split_ifs
            · exact le_rfl
            · exact le_of_lt (hTermPos s hs)
          · simp only [hb0, ↓reduceIte]
            exact hTermPos s₀ hs₀
        have hle := hmax b₀ hb₀U
        rw [hEq_top b₀ hb₀] at hle
        linarith
    have hMinEq : ∀ (S₁ S₂ : Finset (Finset (Fin n))) (α β : Finset (Fin n) → ℝ)
        (s₁ s₂ : Finset (Fin n)),
        s₁ ∈ S₁ → (∀ s ∈ S₁, s₁ ⊆ s) →
        s₂ ∈ S₂ → (∀ s ∈ S₂, s₂ ⊆ s) →
        (∀ s ∈ S₁, Valid s ∧ 0 < α s) →
        (∀ s ∈ S₂, Valid s ∧ 0 < β s) →
        vec S₁ α = vec S₂ β → s₁ = s₂ := by
      intro S₁ S₂ α β s₁ s₂ hs₁ hsub₁ hs₂ hsub₂ hS₁ hS₂ hEq
      have hInter : s₁ ∩ C'₂ = s₂ ∩ C'₂ := by
        ext u
        rw [hMin_C2 S₁ α s₁ hs₁ hsub₁ hS₁ u, hMin_C2 S₂ β s₂ hs₂ hsub₂ hS₂ u, hEq]
      have hSdiff : s₁ \ C'₂ = s₂ \ C'₂ := by
        by_cases hTau : tauExt (vec S₁ α) = ∑ i : Fin n, vec S₁ α i
        · have hall₁ : ∀ s ∈ S₁, (s \ C'₂).card ≠ 0 := (hTau_eq_iff S₁ α hS₁).mp hTau
          have hTau₂ : tauExt (vec S₂ β) = ∑ i : Fin n, vec S₂ β i := hEq ▸ hTau
          have hall₂ : ∀ s ∈ S₂, (s \ C'₂).card ≠ 0 := (hTau_eq_iff S₂ β hS₂).mp hTau₂
          ext b
          rw [hMin_ext S₁ α s₁ hs₁ hsub₁ hS₁ hall₁ b,
              hMin_ext S₂ β s₂ hs₂ hsub₂ hS₂ hall₂ b, hEq]
        · have hnot₁ : ∃ sa ∈ S₁, (sa \ C'₂).card = 0 := by
            by_contra hno
            exact hTau ((hTau_eq_iff S₁ α hS₁).mpr (fun s hs h0 => hno ⟨s, hs, h0⟩))
          obtain ⟨sa, hsa, ha0⟩ := hnot₁
          have hTau₂ : tauExt (vec S₂ β) ≠ ∑ i : Fin n, vec S₂ β i := hEq ▸ hTau
          have hnot₂ : ∃ sb ∈ S₂, (sb \ C'₂).card = 0 := by
            by_contra hno
            exact hTau₂ ((hTau_eq_iff S₂ β hS₂).mpr (fun s hs h0 => hno ⟨s, hs, h0⟩))
          obtain ⟨sb, hsb, hb0⟩ := hnot₂
          have he₁ : s₁ \ C'₂ = ∅ := by
            apply Finset.subset_empty.mp
            rw [← Finset.card_eq_zero.mp ha0]
            exact Finset.sdiff_subset_sdiff (hsub₁ sa hsa) (Finset.Subset.refl _)
          have he₂ : s₂ \ C'₂ = ∅ := by
            apply Finset.subset_empty.mp
            rw [← Finset.card_eq_zero.mp hb0]
            exact Finset.sdiff_subset_sdiff (hsub₂ sb hsb) (Finset.Subset.refl _)
          rw [he₁, he₂]
      ext x
      by_cases hx : x ∈ C'₂
      · have hiff := Finset.ext_iff.mp hInter x
        simp only [Finset.mem_inter, hx, and_true] at hiff
        exact hiff
      · have hiff := Finset.ext_iff.mp hSdiff x
        simp only [Finset.mem_sdiff, hx, not_false_eq_true, and_true] at hiff
        exact hiff
    have hMain : ∀ (m : ℕ) (S₁ S₂ : Finset (Finset (Fin n))) (α β : Finset (Fin n) → ℝ),
        S₁.card = m →
        (∀ s ∈ S₁, Valid s ∧ 0 < α s) →
        (∀ s ∈ S₂, Valid s ∧ 0 < β s) →
        (∀ a ∈ S₁, ∀ b ∈ S₁, a ⊆ b ∨ b ⊆ a) →
        (∀ a ∈ S₂, ∀ b ∈ S₂, a ⊆ b ∨ b ⊆ a) →
        vec S₁ α = vec S₂ β →
        S₁ = S₂ ∧ ∀ s ∈ S₁, α s = β s := by
      intro m
      induction m with
      | zero =>
        intro S₁ S₂ α β hm hS₁ hS₂ _ _ hEq
        have hS₁_emp : S₁ = ∅ := Finset.card_eq_zero.mp hm
        subst hS₁_emp
        have hS₂_emp : S₂ = ∅ := by
          by_contra hne
          have hne' : S₂.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
          have hpos : 0 < ∑ s ∈ S₂, β s := Finset.sum_pos (fun s hs => (hS₂ s hs).2) hne'
          have hsum0 : ∑ i : Fin n, vec ∅ α i = 0 := by simp [vec]
          have hsum2 : ∑ i : Fin n, vec S₂ β i = ∑ s ∈ S₂, β s :=
            hVec_sum S₂ β (fun s hs => (hS₂ s hs).1)
          rw [hEq, hsum2] at hsum0
          linarith
        subst hS₂_emp
        exact ⟨rfl, fun _ h => by simp at h⟩
      | succ m ih =>
        intro S₁ S₂ α β hm hS₁ hS₂ hOrd₁ hOrd₂ hEq
        have hne₁ : S₁.Nonempty := Finset.card_pos.mp (by omega)
        have hne₂ : S₂.Nonempty := by
          by_contra hnot
          rw [Finset.not_nonempty_iff_eq_empty] at hnot
          subst hnot
          have hpos : 0 < ∑ s ∈ S₁, α s := Finset.sum_pos (fun s hs => (hS₁ s hs).2) hne₁
          have hsum1 : ∑ i : Fin n, vec S₁ α i = ∑ s ∈ S₁, α s :=
            hVec_sum S₁ α (fun s hs => (hS₁ s hs).1)
          have hsum2 : ∑ i : Fin n, vec ∅ β i = 0 := by simp [vec]
          rw [hEq, hsum2] at hsum1
          linarith
        obtain ⟨s₁, hs₁, hsub₁⟩ := hExistsMin S₁ hne₁ hOrd₁
        obtain ⟨s₂, hs₂, hsub₂⟩ := hExistsMin S₂ hne₂ hOrd₂
        have hs_eq : s₁ = s₂ := hMinEq S₁ S₂ α β s₁ s₂ hs₁ hsub₁ hs₂ hsub₂ hS₁ hS₂ hEq
        subst hs_eq
        have hαβ : α s₁ = β s₁ := by
          have h_not_lt1 : ¬ α s₁ < β s₁ := by
            intro hlt
            let β' : Finset (Fin n) → ℝ := fun s => if s = s₁ then β s₁ - α s₁ else β s
            have hS₂' : ∀ s ∈ S₂, Valid s ∧ 0 < β' s := by
              intro s hs
              refine ⟨(hS₂ s hs).1, ?_⟩
              dsimp only [β']
              split_ifs with heq
              · linarith
              · exact (hS₂ s hs).2
            have hVecEq' : vec (S₁.erase s₁) α = vec S₂ β' := by
              ext i
              have h1 : vec S₁ α i =
                  α s₁ * cut2cFlagPt n h' c₁ δ C'₂ s₁ i + vec (S₁.erase s₁) α i := by
                dsimp only [vec]
                simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
                rw [← Finset.add_sum_erase S₁ _ hs₁]
              have h2 : vec S₂ β i =
                  β s₁ * cut2cFlagPt n h' c₁ δ C'₂ s₁ i + vec (S₂.erase s₁) β i := by
                dsimp only [vec]
                simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
                rw [← Finset.add_sum_erase S₂ _ hs₂]
              have h3 : vec S₂ β' i =
                  (β s₁ - α s₁) * cut2cFlagPt n h' c₁ δ C'₂ s₁ i + vec (S₂.erase s₁) β i := by
                dsimp only [vec, β']
                simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
                rw [← Finset.add_sum_erase S₂ _ hs₂]
                simp only [↓reduceIte]
                congr 1
                refine Finset.sum_congr rfl fun s hs => ?_
                have hne_s : s ≠ s₁ := Finset.ne_of_mem_erase hs
                simp [hne_s]
              have hi := congr_fun hEq i
              linarith
            have hne_er : (S₁.erase s₁).Nonempty := by
              by_contra hnot
              rw [Finset.not_nonempty_iff_eq_empty] at hnot
              have hpos : 0 < ∑ s ∈ S₂, β' s := Finset.sum_pos (fun s hs => (hS₂' s hs).2) hne₂
              have hsum2 : ∑ i : Fin n, vec S₂ β' i = ∑ s ∈ S₂, β' s :=
                hVec_sum S₂ β' (fun s hs => (hS₂' s hs).1)
              rw [← hVecEq', hnot] at hsum2
              simp [vec] at hsum2
              linarith
            obtain ⟨s₁', hs₁', hsub₁'⟩ :=
              hExistsMin (S₁.erase s₁) hne_er
                (fun a ha b hb => hOrd₁ a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb))
            have heq' : s₁' = s₁ :=
              hMinEq (S₁.erase s₁) S₂ α β' s₁' s₁ hs₁' hsub₁' hs₂ hsub₂
                (fun s hs => hS₁ s (Finset.mem_of_mem_erase hs)) hS₂' hVecEq'
            have hmem : s₁ ∈ S₁.erase s₁ := heq' ▸ hs₁'
            simp at hmem
          have h_not_lt2 : ¬ β s₁ < α s₁ := by
            intro hlt
            let α' : Finset (Fin n) → ℝ := fun s => if s = s₁ then α s₁ - β s₁ else α s
            have hS₁' : ∀ s ∈ S₁, Valid s ∧ 0 < α' s := by
              intro s hs
              refine ⟨(hS₁ s hs).1, ?_⟩
              dsimp only [α']
              split_ifs with heq
              · linarith
              · exact (hS₁ s hs).2
            have hVecEq' : vec S₁ α' = vec (S₂.erase s₁) β := by
              ext i
              have h1 : vec S₁ α i =
                  α s₁ * cut2cFlagPt n h' c₁ δ C'₂ s₁ i + vec (S₁.erase s₁) α i := by
                dsimp only [vec]
                simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
                rw [← Finset.add_sum_erase S₁ _ hs₁]
              have h2 : vec S₂ β i =
                  β s₁ * cut2cFlagPt n h' c₁ δ C'₂ s₁ i + vec (S₂.erase s₁) β i := by
                dsimp only [vec]
                simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
                rw [← Finset.add_sum_erase S₂ _ hs₂]
              have h3 : vec S₁ α' i =
                  (α s₁ - β s₁) * cut2cFlagPt n h' c₁ δ C'₂ s₁ i + vec (S₁.erase s₁) α i := by
                dsimp only [vec, α']
                simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
                rw [← Finset.add_sum_erase S₁ _ hs₁]
                simp only [↓reduceIte]
                congr 1
                refine Finset.sum_congr rfl fun s hs => ?_
                have hne_s : s ≠ s₁ := Finset.ne_of_mem_erase hs
                simp [hne_s]
              have hi := congr_fun hEq i
              linarith
            have hne_er : (S₂.erase s₁).Nonempty := by
              by_contra hnot
              rw [Finset.not_nonempty_iff_eq_empty] at hnot
              have hpos : 0 < ∑ s ∈ S₁, α' s := Finset.sum_pos (fun s hs => (hS₁' s hs).2) hne₁
              have hsum1 : ∑ i : Fin n, vec S₁ α' i = ∑ s ∈ S₁, α' s :=
                hVec_sum S₁ α' (fun s hs => (hS₁' s hs).1)
              rw [hVecEq', hnot] at hsum1
              simp [vec] at hsum1
              linarith
            obtain ⟨s₂', hs₂', hsub₂'⟩ :=
              hExistsMin (S₂.erase s₁) hne_er
                (fun a ha b hb => hOrd₂ a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb))
            have heq' : s₁ = s₂' :=
              hMinEq S₁ (S₂.erase s₁) α' β s₁ s₂' hs₁ hsub₁ hs₂' hsub₂'
                hS₁' (fun s hs => hS₂ s (Finset.mem_of_mem_erase hs)) hVecEq'
            have hmem : s₁ ∈ S₂.erase s₁ := heq' ▸ hs₂'
            simp at hmem
          linarith
        have hEraseEq : vec (S₁.erase s₁) α = vec (S₂.erase s₁) β := by
          ext i
          have h1 : vec S₁ α i =
              α s₁ * cut2cFlagPt n h' c₁ δ C'₂ s₁ i + vec (S₁.erase s₁) α i := by
            dsimp only [vec]
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            rw [← Finset.add_sum_erase S₁ _ hs₁]
          have h2 : vec S₂ β i =
              β s₁ * cut2cFlagPt n h' c₁ δ C'₂ s₁ i + vec (S₂.erase s₁) β i := by
            dsimp only [vec]
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            rw [← Finset.add_sum_erase S₂ _ hs₂]
          have hi := congr_fun hEq i
          rw [hαβ] at h1
          linarith
        have hcard_er : (S₁.erase s₁).card = m := by
          rw [Finset.card_erase_of_mem hs₁, hm, Nat.add_sub_cancel]
        obtain ⟨hSEq, hW⟩ := ih (S₁.erase s₁) (S₂.erase s₁) α β hcard_er
          (fun s hs => hS₁ s (Finset.mem_of_mem_erase hs))
          (fun s hs => hS₂ s (Finset.mem_of_mem_erase hs))
          (fun a ha b hb => hOrd₁ a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb))
          (fun a ha b hb => hOrd₂ a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb))
          hEraseEq
        refine ⟨?_, fun s hs => ?_⟩
        · rw [← Finset.insert_erase hs₁, ← Finset.insert_erase hs₂, hSEq]
        · by_cases heq_s : s = s₁
          · exact heq_s ▸ hαβ
          · exact hW s (Finset.mem_erase.mpr ⟨heq_s, hs⟩)
    exact hMain F₁.toFinset.card F₁.toFinset F₂.toFinset α₀ β₀ rfl
      (fun s hs => let ⟨h1, h2, h3⟩ := hF₁ s (List.mem_toFinset.mp hs); ⟨⟨h1, h2⟩, h3⟩)
      (fun s hs => let ⟨h1, h2, h3⟩ := hF₂ s (List.mem_toFinset.mp hs); ⟨⟨h1, h2⟩, h3⟩)
      (fun a ha b hb => hOrdF₁ a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb))
      (fun a ha b hb => hOrdF₂ a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb))
      hSumEq
  
  have hIntChainRev :
      ∀ (K' : ZHCombMan3) (h' : Fin K'.n → ℝ) (c₁ : ℝ)
        (N₂ : ℕ) (tris₂ : List (CombTri N₂)) (cyc₂_m cyc₂_p : List (Fin N₂))
        (vMap : Fin N₂ → Fin K'.n) (u v : Fin N₂) (b : Bool)
        (tChain : List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n))
        (wChain : List (Fin K'.n)),
        IsCut2EOriAnnulus2 N₂ tris₂ cyc₂_m cyc₂_p →
        IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u v b tChain wChain →
        IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap v u b
          tChain.reverse wChain.reverse := by
    intro K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u v b tChain wChain hOri hCh
    have hRevDir := hOri.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rcases hCh with ⟨huv, huv_nb, hvu_nb, hlen2, hlen_wt, htnodup, hwnodup, hwside,
      htmem, hwingR, hmid, hwingL⟩
    have hvu : (v, u) ∈ combDirEdges tris₂ := (hRevDir (u, v) huv).mpr huv_nb
    refine ⟨hvu, hvu_nb, huv_nb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [List.length_reverse] using hlen2
    · simpa [List.length_reverse] using hlen_wt
    · rw [List.map_reverse, List.nodup_reverse]; exact htnodup
    · exact List.nodup_reverse.mpr hwnodup
    · intro w hw; exact hwside w (List.mem_reverse.mp hw)
    · intro t
      rw [Finset.pair_comm (vMap v) (vMap u), List.mem_reverse]
      exact htmem t
    · intro τ_R hτ_R huv_in h0 hw0
      simp only [List.length_reverse] at h0 hw0
      have hL : tChain.length - 1 < tChain.length := by omega
      have hwL : wChain.length - 1 < wChain.length := by omega
      rw [List.getElem_reverse, List.getElem_reverse]
      simpa [Nat.sub_zero] using hwingL τ_R hτ_R huv_in hL hwL
    · intro r hr htr
      simp only [List.length_reverse] at hr htr
      have hr' : wChain.length - 2 - r + 1 < wChain.length := by omega
      have htr' : wChain.length - 2 - r + 1 < tChain.length := by omega
      rw [List.getElem_reverse, List.getElem_reverse, List.getElem_reverse]
      have hstep := hmid (wChain.length - 2 - r) hr' htr'
      have hteq : tChain[tChain.length - 1 - (r + 1)] = tChain[wChain.length - 2 - r + 1] := by
        congr 1; omega
      have hw1eq : wChain[wChain.length - 1 - r] = wChain[wChain.length - 2 - r + 1] := by
        congr 1; omega
      have hw2eq : wChain[wChain.length - 1 - (r + 1)] = wChain[wChain.length - 2 - r] := by
        congr 1; omega
      rw [hteq, hw1eq, hw2eq, hstep]
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · intro τ_L hτ_L hvu_in hL hwL
      simp only [List.length_reverse] at hL hwL ⊢
      have h0 : 0 < tChain.length := by omega
      have hw0 : 0 < wChain.length := by omega
      rw [List.getElem_reverse, List.getElem_reverse]
      have ht0 : tChain[tChain.length - 1 - (tChain.length - 1)] = tChain[0] := by
        congr 1; omega
      have hw0' : wChain[wChain.length - 1 - (wChain.length - 1)] = wChain[0] := by
        congr 1; omega
      rw [ht0, hw0']
      exact hwingR τ_L hτ_L hvu_in h0 hw0
  
  have hBdryChainSymm :
      ∀ (K' : ZHCombMan3) (h' : Fin K'.n → ℝ) (c₁ : ℝ)
        (N₂ : ℕ) (tris₂ : List (CombTri N₂))
        (vMap : Fin N₂ → Fin K'.n) (u v : Fin N₂) (b : Bool)
        (tChain : List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n))
        (wChain : List (Fin K'.n)),
        IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u v b tChain wChain →
        IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap v u b tChain wChain := by
    intro K' h' c₁ N₂ tris₂ vMap u v b tChain wChain hCh
    rcases hCh with ⟨hlen1, hlen_wt, htnodup, hwnodup, hwside, htmem, hbdry0, hmid, hwing⟩
    refine ⟨hlen1, hlen_wt, htnodup, hwnodup, hwside, ?_, ?_, ?_, ?_⟩
    · intro t
      rw [Finset.pair_comm (vMap v) (vMap u)]
      exact htmem t
    · intro hw0
      have hset : ({vMap v, vMap u, wChain[0]'hw0} : Finset (Fin K'.n)) =
          {vMap u, vMap v, wChain[0]'hw0} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [hset]; exact hbdry0 hw0
    · intro r hr htr
      rw [hmid r hr htr]
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · intro τ_in hτ_in hor hL hwL
      exact hwing τ_in hτ_in hor.symm hL hwL
  
  have hLidCarrierEq :
      ∀ (K' : ZHCombMan3) (h' : Fin K'.n → ℝ) (c₁ δ : ℝ) {N₂ : ℕ}
        (vMap : Fin N₂ → Fin K'.n) (u : Fin N₂) (b : Bool),
        let C'₂ : Finset (Fin K'.n) := Finset.univ.image vMap
        0 < δ →
        (∀ t ∈ K'.tets, (zhTetFinset t).card = 4 ∧ ¬ (zhTetFinset t ⊆ C'₂)) →
        (∀ y ∈ C'₂, h' y = c₁) →
        (∀ t ∈ K'.tets, (zhTetFinset t ∩ C'₂).Nonempty →
          (∀ w ∈ zhTetFinset t \ C'₂, 3 * δ ≤ |h' w - c₁|) ∧
          ((∀ w ∈ zhTetFinset t \ C'₂, h' w < c₁) ∨
           (∀ w ∈ zhTetFinset t \ C'₂, c₁ < h' w))) →
        cut2cSdWeightedIncl K' h' c₁ δ C'₂ ''
          surf2Carrier (cut2cSdCard K') (cut2cLidTris K' h' c₁ vMap u b) =
          cut2cLocalLidSet K' h' c₁ δ vMap u b := by
    intro K' h' c₁ δ N₂ vMap u b C'₂ hδ hTetCard hSurfH hActive
    let target : ℝ := if b then c₁ + δ else c₁ - δ
    let lam : Fin K'.n → ℝ := fun w => δ / |h' w - c₁|
    let mu : Fin K'.n → ℝ := fun w => 1 - lam w
    have hv_u_C2 : vMap u ∈ C'₂ := Finset.mem_image_of_mem vMap (Finset.mem_univ u)
    have hCrossApply : ∀ (y w i : Fin K'.n),
        cut2cCrossPt K'.n h' c₁ δ y w i =
          (if i = y then mu w else 0) + (if i = w then lam w else 0) := by
      intro y w i
      simp [cut2cCrossPt, Pi.single_apply, mu, lam]
    have hFlagSplit : ∀ (s sA sB : Finset (Fin K'.n)),
        s ∩ C'₂ = sA → s \ C'₂ = sB → sA.Nonempty → sB.Nonempty →
        ∀ i : Fin K'.n,
          cut2cFlagPt K'.n h' c₁ δ C'₂ s i =
            if i ∈ sA then (((sA.card : ℝ) * (sB.card : ℝ))⁻¹) * ∑ w ∈ sB, mu w
            else if i ∈ sB then lam i / (sB.card : ℝ)
            else 0 := by
      intro s sA sB hsA hsB hneA hneB i
      have h0 : sB.card ≠ 0 := hneB.card_pos.ne'
      change (if (s \ C'₂).card = 0 then simpBarycenter K'.n s
        else (((s ∩ C'₂).card : ℝ) * ((s \ C'₂).card : ℝ))⁻¹ •
          ∑ u ∈ s ∩ C'₂, ∑ b ∈ s \ C'₂, cut2cCrossPt K'.n h' c₁ δ u b) i = _
      rw [hsA, hsB]
      simp only [h0, ↓reduceIte, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      have hdisj : ∀ y ∈ sA, ∀ w ∈ sB, y ≠ w := by
        intro y hy w hw heq
        rw [← hsA] at hy; rw [← hsB] at hw
        exact (Finset.mem_sdiff.mp hw).2 (heq ▸ (Finset.mem_inter.mp hy).2)
      by_cases hiA : i ∈ sA
      · have hiB : i ∉ sB := fun h => hdisj i hiA i h rfl
        simp only [hiA, ↓reduceIte]
        congr 1
        calc
          ∑ y ∈ sA, ∑ w ∈ sB, cut2cCrossPt K'.n h' c₁ δ y w i
            = ∑ y ∈ sA, if i = y then ∑ w ∈ sB, mu w else 0 := by
              refine Finset.sum_congr rfl fun y _ => ?_
              by_cases hiy : i = y
              · simp only [hiy, ↓reduceIte]
                refine Finset.sum_congr rfl fun w hw => ?_
                have hyw : y ≠ w := fun h => hiB (hiy ▸ h ▸ hw)
                simp [hCrossApply, hyw]
              · simp only [hiy, ↓reduceIte]
                refine Finset.sum_eq_zero fun w hw => ?_
                have hiw : i ≠ w := fun h => hiB (h ▸ hw)
                simp [hCrossApply, hiy, hiw]
          _ = ∑ w ∈ sB, mu w := by simp [Finset.sum_ite_eq, hiA]
      · simp only [hiA, ↓reduceIte]
        by_cases hiB : i ∈ sB
        · simp only [hiB, ↓reduceIte]
          have hcA_ne : (sA.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hneA.card_pos.ne'
          have hsum_i :
              ∑ y ∈ sA, ∑ w ∈ sB, cut2cCrossPt K'.n h' c₁ δ y w i =
                (sA.card : ℝ) * lam i := by
            calc
              _ = ∑ _y ∈ sA, lam i := by
                refine Finset.sum_congr rfl fun y hy => ?_
                have hiy : i ≠ y := fun h => hiA (h ▸ hy)
                calc
                  ∑ w ∈ sB, cut2cCrossPt K'.n h' c₁ δ y w i
                    = ∑ w ∈ sB, if i = w then lam w else 0 := by
                      refine Finset.sum_congr rfl fun w _ => ?_
                      simp [hCrossApply, hiy]
                  _ = lam i := by simp [Finset.sum_ite_eq, hiB]
              _ = (sA.card : ℝ) * lam i := by simp [Finset.sum_const, nsmul_eq_mul]
          rw [hsum_i]
          field_simp [hcA_ne]
        · simp only [hiB, ↓reduceIte]
          have hzero : ∑ y ∈ sA, ∑ w ∈ sB, cut2cCrossPt K'.n h' c₁ δ y w i = 0 := by
            refine Finset.sum_eq_zero fun y hy => Finset.sum_eq_zero fun w hw => ?_
            have hiy : i ≠ y := fun h => hiA (h ▸ hy)
            have hiw : i ≠ w := fun h => hiB (h ▸ hw)
            simp [hCrossApply, hiy, hiw]
          rw [hzero, mul_zero]
    apply Set.Subset.antisymm
    · rintro _ ⟨x, ⟨T, hT, hxT⟩, rfl⟩
      simp only [cut2cLidTris, List.mem_map, Finset.mem_toList, Finset.mem_attach,
        true_and, Subtype.exists] at hT
      rcases hT with ⟨⟨s₁, s₂, s₃⟩, hfl, rfl⟩
      have hfl' := by classical exact Finset.mem_filter.mp hfl
      rcases hfl' with ⟨hmemP, hs1_card, hu_s1, ⟨w₀, hw₀_s1, hw₀_side⟩, hs12, hs23, ⟨t, ht, hs3_eq⟩⟩
      dsimp only at hs1_card hu_s1 hw₀_s1 hs12 hs23 hs3_eq
      have hs1_sd : s₁ ∈ cut2cSdFinset K' := (Finset.mem_product.mp hmemP).1
      have hs2_sd : s₂ ∈ cut2cSdFinset K' := (Finset.mem_product.mp (Finset.mem_product.mp hmemP).2).1
      have hs3_sd : s₃ ∈ cut2cSdFinset K' := (Finset.mem_product.mp (Finset.mem_product.mp hmemP).2).2
      let j₁ : Fin (cut2cSdCard K') := cut2cSdEquiv K' ⟨s₁, hs1_sd⟩
      let j₂ : Fin (cut2cSdCard K') := cut2cSdEquiv K' ⟨s₂, hs2_sd⟩
      let j₃ : Fin (cut2cSdCard K') := cut2cSdEquiv K' ⟨s₃, hs3_sd⟩
      have hs3_card : s₃.card = 4 := by rw [hs3_eq]; exact (hTetCard t ht).1
      have hc12 : s₁.card < s₂.card := Finset.card_lt_card hs12
      have hc23 : s₂.card < s₃.card := Finset.card_lt_card hs23
      have hj12 : j₁ ≠ j₂ := by
        intro h
        have heq : s₁ = s₂ := congr_arg Subtype.val ((cut2cSdEquiv K').injective h)
        have hce := congr_arg Finset.card heq; omega
      have hj23 : j₂ ≠ j₃ := by
        intro h
        have heq : s₂ = s₃ := congr_arg Subtype.val ((cut2cSdEquiv K').injective h)
        have hce := congr_arg Finset.card heq; omega
      have hj13 : j₁ ≠ j₃ := by
        intro h
        have heq : s₁ = s₃ := congr_arg Subtype.val ((cut2cSdEquiv K').injective h)
        have hce := congr_arg Finset.card heq; omega
      rcases hxT with ⟨hx_nonneg, hx_sum, hx_supp⟩
      have hx123_sum : x j₁ + x j₂ + x j₃ = 1 := by
        have hsub := Finset.sum_subset (Finset.subset_univ ({j₁, j₂, j₃} : Finset _))
          (fun j _ hj => hx_supp j hj)
        rw [← hsub] at hx_sum
        rw [Finset.sum_insert (by simp [hj12, hj13]),
            Finset.sum_insert (by simp [hj23]), Finset.sum_singleton, ← add_assoc] at hx_sum
        exact hx_sum
      have hInclEq : cut2cSdWeightedIncl K' h' c₁ δ C'₂ x =
          x j₁ • cut2cFlagPt K'.n h' c₁ δ C'₂ s₁ +
          x j₂ • cut2cFlagPt K'.n h' c₁ δ C'₂ s₂ +
          x j₃ • cut2cFlagPt K'.n h' c₁ δ C'₂ s₃ := by
        change (∑ j : Fin (cut2cSdCard K'),
          x j • cut2cFlagPt K'.n h' c₁ δ C'₂ ((cut2cSdEquiv K').symm j).1) = _
        rw [← Finset.sum_subset (Finset.subset_univ ({j₁, j₂, j₃} : Finset _))
          (fun j _ hj => by rw [hx_supp j hj, zero_smul])]
        rw [Finset.sum_insert (by simp [hj12, hj13]),
            Finset.sum_insert (by simp [hj23]), Finset.sum_singleton, ← add_assoc]
        simp [j₁, j₂, j₃]
      have hs1_sub_t : s₁ ⊆ zhTetFinset t := hs3_eq ▸ (hs12.subset.trans hs23.subset)
      have hs2_sub_t : s₂ ⊆ zhTetFinset t := hs3_eq ▸ hs23.subset
      have hs3_sub_t : s₃ ⊆ zhTetFinset t := hs3_eq ▸ Finset.Subset.refl _
      have hu_t : vMap u ∈ zhTetFinset t := hs1_sub_t hu_s1
      have ht_active : (zhTetFinset t ∩ C'₂).Nonempty := ⟨vMap u, Finset.mem_inter.mpr ⟨hu_t, hv_u_C2⟩⟩
      obtain ⟨hGap, hDich⟩ := hActive t ht ht_active
      have hw₀_tB : w₀ ∈ zhTetFinset t \ C'₂ :=
        Finset.sdiff_subset_sdiff hs1_sub_t (Finset.Subset.refl _) hw₀_s1
      have hSideAll : ∀ w ∈ zhTetFinset t \ C'₂, cut2cSidePred h' c₁ b w := by
        intro w hw
        cases b with
        | true =>
          simp only [cut2cSidePred, ↓reduceIte] at hw₀_side ⊢
          rcases hDich with hall_lt | hall_gt
          · linarith [hall_lt w₀ hw₀_tB]
          · exact hall_gt w hw
        | false =>
          simp only [cut2cSidePred, Bool.false_eq_true, ↓reduceIte] at hw₀_side ⊢
          rcases hDich with hall_lt | hall_gt
          · exact hall_lt w hw
          · linarith [hall_gt w₀ hw₀_tB]
      have hFlagOk : ∀ s : Finset (Fin K'.n), s₁ ⊆ s → s ⊆ zhTetFinset t →
          let p := cut2cFlagPt K'.n h' c₁ δ C'₂ s
          (∀ i : Fin K'.n, 0 ≤ p i) ∧
          (∑ i : Fin K'.n, p i = 1) ∧
          (∀ i : Fin K'.n, i ∉ zhTetFinset t → p i = 0) ∧
          (∑ i : Fin K'.n, p i * h' i = target) ∧
          (∀ u' : Fin N₂, p (vMap u') ≤ p (vMap u)) := by
        intro s hs1_s hs_t
        dsimp only
        have hu_sA : vMap u ∈ s ∩ C'₂ := Finset.mem_inter.mpr ⟨hs1_s hu_s1, hv_u_C2⟩
        have hw₀_sB : w₀ ∈ s \ C'₂ :=
          Finset.sdiff_subset_sdiff hs1_s (Finset.Subset.refl _) hw₀_s1
        have hneA : (s ∩ C'₂).Nonempty := ⟨vMap u, hu_sA⟩
        have hneB : (s \ C'₂).Nonempty := ⟨w₀, hw₀_sB⟩
        have hVal_i := hFlagSplit s (s ∩ C'₂) (s \ C'₂) rfl rfl hneA hneB
        have hlam_bounds : ∀ w ∈ s \ C'₂, 0 < lam w ∧ lam w ≤ 1 / 3 ∧ 0 < mu w := by
          intro w hw
          have hw_tB : w ∈ zhTetFinset t \ C'₂ :=
            Finset.sdiff_subset_sdiff hs_t (Finset.Subset.refl _) hw
          have hb3 : 3 * δ ≤ |h' w - c₁| := hGap w hw_tB
          have habs : 0 < |h' w - c₁| := by linarith
          have hlpos : 0 < lam w := div_pos hδ habs
          have hlle : lam w ≤ 1 / 3 := (div_le_iff₀ habs).mpr (by linarith)
          exact ⟨hlpos, hlle, by dsimp only [mu]; linarith⟩
        have hcA_nonneg :
            0 ≤ ((((s ∩ C'₂).card : ℝ) * ((s \ C'₂).card : ℝ))⁻¹) * ∑ w ∈ s \ C'₂, mu w := by
          apply mul_nonneg
          · positivity
          · exact Finset.sum_nonneg fun w hw => le_of_lt (hlam_bounds w hw).2.2
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro i
          rw [hVal_i i]
          split_ifs with hiA hiB
          · exact hcA_nonneg
          · exact div_nonneg (le_of_lt (hlam_bounds i hiB).1) (Nat.cast_nonneg _)
          · exact le_rfl
        · have h0 : (s \ C'₂).card ≠ 0 := hneB.card_pos.ne'
          dsimp only [cut2cFlagPt]
          simp only [h0, ↓reduceIte, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, ← Finset.mul_sum]
          have hcA_ne : ((s ∩ C'₂).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hneA.card_pos.ne'
          have hcB_ne : ((s \ C'₂).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hneB.card_pos.ne'
          have hswap :
              ∑ i : Fin K'.n, ∑ y ∈ s ∩ C'₂, ∑ w ∈ s \ C'₂, cut2cCrossPt K'.n h' c₁ δ y w i =
                ∑ y ∈ s ∩ C'₂, ∑ w ∈ s \ C'₂, ∑ i : Fin K'.n, cut2cCrossPt K'.n h' c₁ δ y w i := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.sum_comm]
          rw [hswap]
          have dinner :
              ∑ y ∈ s ∩ C'₂, ∑ w ∈ s \ C'₂, ∑ i : Fin K'.n, cut2cCrossPt K'.n h' c₁ δ y w i =
                ((s ∩ C'₂).card : ℝ) * ((s \ C'₂).card : ℝ) := by
            calc
              _ = ∑ _y ∈ s ∩ C'₂, ∑ _w ∈ s \ C'₂, (1 : ℝ) := by
                refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun w _ => ?_
                simp only [hCrossApply, Finset.sum_add_distrib, Finset.sum_ite_eq',
                  Finset.mem_univ, ↓reduceIte, mu]
                ring
              _ = ((s ∩ C'₂).card : ℝ) * ((s \ C'₂).card : ℝ) := by
                simp [Finset.sum_const, nsmul_eq_mul]
          rw [dinner, inv_mul_cancel₀ (mul_ne_zero hcA_ne hcB_ne)]
        · intro i hi_not
          rw [hVal_i i]
          have hiA : i ∉ s ∩ C'₂ := fun h => hi_not (hs_t (Finset.mem_inter.mp h).1)
          have hiB : i ∉ s \ C'₂ := fun h => hi_not (hs_t (Finset.mem_sdiff.mp h).1)
          simp [hiA, hiB]
        · have h0 : (s \ C'₂).card ≠ 0 := hneB.card_pos.ne'
          dsimp only [cut2cFlagPt]
          simp only [h0, ↓reduceIte, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Finset.sum_mul,
            mul_assoc, ← Finset.mul_sum]
          have hcA_ne : ((s ∩ C'₂).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hneA.card_pos.ne'
          have hcB_ne : ((s \ C'₂).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hneB.card_pos.ne'
          have hswap :
              ∑ i : Fin K'.n, ∑ y ∈ s ∩ C'₂, ∑ w ∈ s \ C'₂,
                  cut2cCrossPt K'.n h' c₁ δ y w i * h' i =
                ∑ y ∈ s ∩ C'₂, ∑ w ∈ s \ C'₂,
                  ∑ i : Fin K'.n, cut2cCrossPt K'.n h' c₁ δ y w i * h' i := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.sum_comm]
          rw [hswap]
          have hCrossH : ∀ y ∈ s ∩ C'₂, ∀ w ∈ s \ C'₂,
              ∑ i : Fin K'.n, cut2cCrossPt K'.n h' c₁ δ y w i * h' i = target := by
            intro y hy w hw
            simp only [hCrossApply, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            have hy_h : h' y = c₁ := hSurfH y (Finset.mem_inter.mp hy).2
            have hw_tB : w ∈ zhTetFinset t \ C'₂ :=
              Finset.sdiff_subset_sdiff hs_t (Finset.Subset.refl _) hw
            have hw_side : cut2cSidePred h' c₁ b w := hSideAll w hw_tB
            dsimp only [mu, lam, target]
            rw [hy_h]
            cases b with
            | true =>
              simp only [cut2cSidePred, ↓reduceIte] at hw_side ⊢
              have habs : |h' w - c₁| = h' w - c₁ := abs_of_pos (by linarith)
              have hne : h' w - c₁ ≠ 0 := by linarith
              rw [habs]
              field_simp [hne]
              ring
            | false =>
              simp only [cut2cSidePred, Bool.false_eq_true, ↓reduceIte] at hw_side ⊢
              have habs : |h' w - c₁| = -(h' w - c₁) := abs_of_neg (by linarith)
              have hne : h' w - c₁ ≠ 0 := by linarith
              rw [habs]
              field_simp [hne]
              ring
          have dinner :
              ∑ y ∈ s ∩ C'₂, ∑ w ∈ s \ C'₂,
                  ∑ i : Fin K'.n, cut2cCrossPt K'.n h' c₁ δ y w i * h' i =
                (((s ∩ C'₂).card : ℝ) * ((s \ C'₂).card : ℝ)) * target := by
            calc
              _ = ∑ _y ∈ s ∩ C'₂, ∑ _w ∈ s \ C'₂, target :=
                Finset.sum_congr rfl fun y hy => Finset.sum_congr rfl fun w hw => hCrossH y hy w hw
              _ = (((s ∩ C'₂).card : ℝ) * ((s \ C'₂).card : ℝ)) * target := by
                simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
          rw [dinner, ← mul_assoc, inv_mul_cancel₀ (mul_ne_zero hcA_ne hcB_ne), one_mul]
        · intro u'
          rw [hVal_i (vMap u'), hVal_i (vMap u)]
          simp only [hu_sA, ↓reduceIte]
          have hu'_C2 : vMap u' ∈ C'₂ := Finset.mem_image_of_mem vMap (Finset.mem_univ u')
          have hu'_notB : vMap u' ∉ s \ C'₂ := fun h => (Finset.mem_sdiff.mp h).2 hu'_C2
          by_cases hu'_A : vMap u' ∈ s ∩ C'₂
          · simp [hu'_A]
          · simp only [hu'_A, hu'_notB, ↓reduceIte]
            exact hcA_nonneg
      obtain ⟨hp1_nn, hp1_sum, hp1_supp, hp1_h, hp1_max⟩ :=
        hFlagOk s₁ (Finset.Subset.refl _) hs1_sub_t
      obtain ⟨hp2_nn, hp2_sum, hp2_supp, hp2_h, hp2_max⟩ :=
        hFlagOk s₂ hs12.subset hs2_sub_t
      obtain ⟨hp3_nn, hp3_sum, hp3_supp, hp3_h, hp3_max⟩ :=
        hFlagOk s₃ (hs12.subset.trans hs23.subset) hs3_sub_t
      rw [hInclEq]
      refine ⟨t, ht, hu_t, hSideAll, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · intro i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg (add_nonneg (mul_nonneg (hx_nonneg j₁) (hp1_nn i))
          (mul_nonneg (hx_nonneg j₂) (hp2_nn i))) (mul_nonneg (hx_nonneg j₃) (hp3_nn i))
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hp1_sum, hp2_sum, hp3_sum, mul_one]
        exact hx123_sum
      · intro i hi
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          hp1_supp i hi, hp2_supp i hi, hp3_supp i hi, mul_zero, add_zero]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
          Finset.sum_add_distrib, ← Finset.mul_sum, hp1_h, hp2_h, hp3_h]
        calc
          x j₁ * target + x j₂ * target + x j₃ * target
            = (x j₁ + x j₂ + x j₃) * target := by ring
          _ = target := by rw [hx123_sum, one_mul]
      · intro u'
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have h1 := mul_le_mul_of_nonneg_left (hp1_max u') (hx_nonneg j₁)
        have h2 := mul_le_mul_of_nonneg_left (hp2_max u') (hx_nonneg j₂)
        have h3 := mul_le_mul_of_nonneg_left (hp3_max u') (hx_nonneg j₃)
        linarith
    · intro z hz
      rcases hz with ⟨t, ht, hu_t, hSideAll, ⟨hz_nn, hz_sum, hz_supp⟩, hz_h, hz_max⟩
      let v_u := vMap u
      let T_set := zhTetFinset t
      let A := T_set ∩ C'₂
      let B := T_set \ C'₂
      let beta : Fin K'.n → ℝ := fun w => z w / lam w
      have hT_card : T_set.card = 4 := (hTetCard t ht).1
      have hT_not_sub : ¬ (T_set ⊆ C'₂) := (hTetCard t ht).2
      have hDisjAB : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro x hxA hxB
        exact (Finset.mem_sdiff.mp hxB).2 (Finset.mem_inter.mp hxA).2
      have hUnionAB : A ∪ B = T_set := by
        ext x; simp only [A, B, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        by_cases hx : x ∈ C'₂ <;> simp [hx]
      have hCardAB : A.card + B.card = 4 := by
        rw [← Finset.card_union_of_disjoint hDisjAB, hUnionAB, hT_card]
      have hv_u_A : v_u ∈ A := Finset.mem_inter.mpr ⟨hu_t, hv_u_C2⟩
      have hneA : A.Nonempty := ⟨v_u, hv_u_A⟩
      have hneB : B.Nonempty := Finset.sdiff_nonempty.mpr hT_not_sub
      obtain ⟨hGap, _⟩ := hActive t ht hneA
      have hB_props : ∀ w ∈ B,
          0 < lam w ∧ 0 < mu w ∧ 0 ≤ beta w ∧ z w = lam w * beta w ∧
          z w * (h' w - c₁) = (if b then (1 : ℝ) else -1) * δ * beta w := by
        intro w hw
        have hb3 : 3 * δ ≤ |h' w - c₁| := hGap w hw
        have habs : 0 < |h' w - c₁| := by linarith
        have hlpos : 0 < lam w := div_pos hδ habs
        have hlle : lam w ≤ 1 / 3 := (div_le_iff₀ habs).mpr (by linarith)
        have hmpos : 0 < mu w := by dsimp only [mu]; linarith
        have hb_nn : 0 ≤ beta w := div_nonneg (hz_nn w) (le_of_lt hlpos)
        have hzw : z w = lam w * beta w := by
          dsimp only [beta]
          exact (mul_div_cancel₀ (z w) hlpos.ne').symm
        have hside := hSideAll w hw
        have hzh : z w * (h' w - c₁) = (if b then (1 : ℝ) else -1) * δ * beta w := by
          dsimp only [beta, lam]
          cases b with
          | true =>
            simp only [cut2cSidePred, ↓reduceIte] at hside ⊢
            have habs_eq : |h' w - c₁| = h' w - c₁ := abs_of_pos (by linarith)
            have hne : h' w - c₁ ≠ 0 := by linarith
            rw [habs_eq]
            field_simp [hne, hδ.ne']
          | false =>
            simp only [cut2cSidePred, Bool.false_eq_true, ↓reduceIte] at hside ⊢
            have habs_eq : |h' w - c₁| = -(h' w - c₁) := abs_of_neg (by linarith)
            have hne : h' w - c₁ ≠ 0 := by linarith
            rw [habs_eq]
            field_simp [hne, hδ.ne']
        exact ⟨hlpos, hmpos, hb_nn, hzw, hzh⟩
      have hz_max_A : ∀ y ∈ A, z y ≤ z v_u := by
        intro y hy
        rcases Finset.mem_image.mp (Finset.mem_inter.mp hy).2 with ⟨u', _, rfl⟩
        exact hz_max u'
      have hz_sum_AB : (∑ y ∈ A, z y) + (∑ w ∈ B, z w) = 1 := by
        rw [← Finset.sum_union hDisjAB, hUnionAB]
        rw [Finset.sum_subset (Finset.subset_univ T_set) (fun i _ hi => hz_supp i hi)]
        exact hz_sum
      have hBetaSum : ∑ w ∈ B, beta w = 1 := by
        have hdiff : ∑ i : Fin K'.n, z i * (h' i - c₁) = (if b then (1 : ℝ) else -1) * δ := by
          have h1 : ∑ i : Fin K'.n, z i * (h' i - c₁) =
              (∑ i : Fin K'.n, z i * h' i) - (∑ i : Fin K'.n, z i) * c₁ := by
            rw [Finset.sum_mul]
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
          rw [h1, hz_h, hz_sum]
          cases b <;> simp
        have hsplit : ∑ i : Fin K'.n, z i * (h' i - c₁) =
            (∑ y ∈ A, z y * (h' y - c₁)) + (∑ w ∈ B, z w * (h' w - c₁)) := by
          rw [← Finset.sum_union hDisjAB, hUnionAB]
          exact (Finset.sum_subset (Finset.subset_univ T_set)
            (fun i _ hi => by rw [hz_supp i hi, zero_mul])).symm
        have hA0 : ∑ y ∈ A, z y * (h' y - c₁) = 0 := by
          refine Finset.sum_eq_zero fun y hy => ?_
          rw [hSurfH y (Finset.mem_inter.mp hy).2, sub_self, mul_zero]
        have hBval : ∑ w ∈ B, z w * (h' w - c₁) =
            ((if b then (1 : ℝ) else -1) * δ) * ∑ w ∈ B, beta w := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun w hw => (hB_props w hw).2.2.2.2
        rw [hsplit, hA0, zero_add, hBval] at hdiff
        cases b with
        | true =>
          simp only [↓reduceIte, one_mul] at hdiff
          exact mul_left_cancel₀ hδ.ne' (by linarith)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hdiff
          have hneg : -δ ≠ 0 := neg_ne_zero.mpr hδ.ne'
          exact mul_left_cancel₀ hneg (by linarith)
      have hASum : ∑ y ∈ A, z y = ∑ w ∈ B, mu w * beta w := by
        have hB_z : ∑ w ∈ B, z w = ∑ w ∈ B, lam w * beta w :=
          Finset.sum_congr rfl fun w hw => (hB_props w hw).2.2.2.1
        have hmu_lam : (∑ w ∈ B, mu w * beta w) + (∑ w ∈ B, lam w * beta w) = 1 := by
          rw [← Finset.sum_add_distrib]
          calc
            ∑ w ∈ B, (mu w * beta w + lam w * beta w) = ∑ w ∈ B, beta w := by
              refine Finset.sum_congr rfl fun w _ => ?_
              dsimp only [mu]; ring
            _ = 1 := hBetaSum
        linarith
      have hMakeWitness : ∀ (s₁ s₂ : Finset (Fin K'.n)) (α₁ α₂ α₃ : ℝ),
          s₁.card = 2 → v_u ∈ s₁ → (∃ w ∈ s₁ \ C'₂, cut2cSidePred h' c₁ b w) →
          s₁ ⊂ s₂ → s₂ ⊂ T_set →
          0 ≤ α₁ → 0 ≤ α₂ → 0 ≤ α₃ → α₁ + α₂ + α₃ = 1 →
          (∀ i ∈ T_set,
            α₁ * cut2cFlagPt K'.n h' c₁ δ C'₂ s₁ i +
            α₂ * cut2cFlagPt K'.n h' c₁ δ C'₂ s₂ i +
            α₃ * cut2cFlagPt K'.n h' c₁ δ C'₂ T_set i = z i) →
          z ∈ cut2cSdWeightedIncl K' h' c₁ δ C'₂ ''
            surf2Carrier (cut2cSdCard K') (cut2cLidTris K' h' c₁ vMap u b) := by
        intro s₁ s₂ α₁ α₂ α₃ hs1_c hu_s1 hw_s1 hs12 hs23 hα1 hα2 hα3 hαsum hCoordT
        have hs1_sub : s₁ ⊆ T_set := hs12.subset.trans hs23.subset
        have hs2_sub : s₂ ⊆ T_set := hs23.subset
        have hs1_sd : s₁ ∈ cut2cSdFinset K' :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v_u, hu_s1⟩, t, ht, hs1_sub⟩
        have hs2_sd : s₂ ∈ cut2cSdFinset K' :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v_u, hs12.subset hu_s1⟩, t, ht, hs2_sub⟩
        have hs3_sd : T_set ∈ cut2cSdFinset K' :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v_u, hu_t⟩, t, ht, Finset.Subset.refl _⟩
        have hfl : (s₁, s₂, T_set) ∈ cut2cLidFlagFinset K' h' c₁ vMap u b := by
          classical
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs1_sd,
            Finset.mem_product.mpr ⟨hs2_sd, hs3_sd⟩⟩,
            hs1_c, hu_s1, hw_s1, hs12, hs23, ⟨t, ht, rfl⟩⟩
        let j₁ := cut2cSdEquiv K' ⟨s₁, hs1_sd⟩
        let j₂ := cut2cSdEquiv K' ⟨s₂, hs2_sd⟩
        let j₃ := cut2cSdEquiv K' ⟨T_set, hs3_sd⟩
        have hc12 : s₁.card < s₂.card := Finset.card_lt_card hs12
        have hc23 : s₂.card < T_set.card := Finset.card_lt_card hs23
        have hj12 : j₁ ≠ j₂ := fun h => by
          have heq : s₁ = s₂ := congr_arg Subtype.val ((cut2cSdEquiv K').injective h)
          have hce := congr_arg Finset.card heq; omega
        have hj23 : j₂ ≠ j₃ := fun h => by
          have heq : s₂ = T_set := congr_arg Subtype.val ((cut2cSdEquiv K').injective h)
          have hce := congr_arg Finset.card heq; omega
        have hj13 : j₁ ≠ j₃ := fun h => by
          have heq : s₁ = T_set := congr_arg Subtype.val ((cut2cSdEquiv K').injective h)
          have hce := congr_arg Finset.card heq; omega
        let x : Fin (cut2cSdCard K') → ℝ :=
          α₁ • Pi.single j₁ (1 : ℝ) + α₂ • Pi.single j₂ (1 : ℝ) + α₃ • Pi.single j₃ (1 : ℝ)
        have hx_eval : x j₁ = α₁ ∧ x j₂ = α₂ ∧ x j₃ = α₃ ∧
            (∀ j ∉ ({j₁, j₂, j₃} : Finset _), x j = 0) := by
          refine ⟨?_, ?_, ?_, ?_⟩
          · simp [x, hj12, hj13]
          · simp [x, hj12.symm, hj23]
          · simp [x, hj13.symm, hj23.symm]
          · intro j hj
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
            simp [x, hj.1, hj.2.1, hj.2.2]
        have hT_mem : ({j₁, j₂, j₃} : Finset _) ∈ cut2cLidTris K' h' c₁ vMap u b := by
          simp only [cut2cLidTris, List.mem_map, Finset.mem_toList, Finset.mem_attach,
            true_and, Subtype.exists]
          exact ⟨(s₁, s₂, T_set), hfl, rfl⟩
        have hx_carr : x ∈ surf2Carrier (cut2cSdCard K') (cut2cLidTris K' h' c₁ vMap u b) := by
          refine ⟨{j₁, j₂, j₃}, hT_mem, ?_, ?_, hx_eval.2.2.2⟩
          · intro j
            by_cases hj1 : j = j₁
            · rw [hj1, hx_eval.1]; exact hα1
            · by_cases hj2 : j = j₂
              · rw [hj2, hx_eval.2.1]; exact hα2
              · by_cases hj3 : j = j₃
                · rw [hj3, hx_eval.2.2.1]; exact hα3
                · rw [hx_eval.2.2.2 j (by simp [hj1, hj2, hj3])]
          · rw [← Finset.sum_subset (Finset.subset_univ ({j₁, j₂, j₃} : Finset _))
              (fun j _ hj => hx_eval.2.2.2 j hj)]
            rw [Finset.sum_insert (by simp [hj12, hj13]),
                Finset.sum_insert (by simp [hj23]), Finset.sum_singleton,
                hx_eval.1, hx_eval.2.1, hx_eval.2.2.1, ← add_assoc]
            exact hαsum
        refine ⟨x, hx_carr, ?_⟩
        change (∑ j : Fin (cut2cSdCard K'),
          x j • cut2cFlagPt K'.n h' c₁ δ C'₂ ((cut2cSdEquiv K').symm j).1) = z
        rw [← Finset.sum_subset (Finset.subset_univ ({j₁, j₂, j₃} : Finset _))
          (fun j _ hj => by rw [hx_eval.2.2.2 j hj, zero_smul])]
        rw [Finset.sum_insert (by simp [hj12, hj13]),
            Finset.sum_insert (by simp [hj23]), Finset.sum_singleton,
            hx_eval.1, hx_eval.2.1, hx_eval.2.2.1]
        simp only [j₁, j₂, j₃, Equiv.symm_apply_apply]
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← add_assoc]
        by_cases hiT : i ∈ T_set
        · exact hCoordT i hiT
        · rw [hz_supp i hiT]
          rcases hw_s1 with ⟨w₀, hw₀_s1, _⟩
          have hOut : ∀ s : Finset (Fin K'.n), s₁ ⊆ s → s ⊆ T_set →
              cut2cFlagPt K'.n h' c₁ δ C'₂ s i = 0 := by
            intro s hs1s hsT
            have hneAs : (s ∩ C'₂).Nonempty := ⟨v_u, Finset.mem_inter.mpr ⟨hs1s hu_s1, hv_u_C2⟩⟩
            have hneBs : (s \ C'₂).Nonempty :=
              ⟨w₀, Finset.sdiff_subset_sdiff hs1s (Finset.Subset.refl _) hw₀_s1⟩
            rw [hFlagSplit s (s ∩ C'₂) (s \ C'₂) rfl rfl hneAs hneBs i]
            have hiA : i ∉ s ∩ C'₂ := fun h => hiT (hsT (Finset.mem_inter.mp h).1)
            have hiB : i ∉ s \ C'₂ := fun h => hiT (hsT (Finset.mem_sdiff.mp h).1)
            simp [hiA, hiB]
          rw [hOut s₁ (Finset.Subset.refl _) hs1_sub, hOut s₂ hs12.subset hs2_sub,
              hOut T_set hs1_sub (Finset.Subset.refl _)]
          ring
      have hOrderPair : ∀ (S : Finset (Fin K'.n)) (f : Fin K'.n → ℝ), S.card = 2 →
          ∃ x₁ x₂ : Fin K'.n, x₁ ≠ x₂ ∧ S = {x₁, x₂} ∧ f x₂ ≤ f x₁ := by
        intro S f hc
        obtain ⟨a, c, hac, hS⟩ := Finset.card_eq_two.mp hc
        rcases le_total (f c) (f a) with hle | hle
        · exact ⟨a, c, hac, hS, hle⟩
        · exact ⟨c, a, hac.symm, hS.trans (Finset.pair_comm a c), hle⟩
      have hcA_pos_nat : 1 ≤ A.card := hneA.card_pos
      have hcB_pos_nat : 1 ≤ B.card := hneB.card_pos
      have hCases : (A.card = 3 ∧ B.card = 1) ∨ (A.card = 1 ∧ B.card = 3) ∨
          (A.card = 2 ∧ B.card = 2) := by omega
      rcases hCases with ⟨hcA, hcB⟩ | ⟨hcA, hcB⟩ | ⟨hcA, hcB⟩
      · obtain ⟨w₀, hw₀B_eq⟩ := Finset.card_eq_one.mp hcB
        have hw₀_B : w₀ ∈ B := hw₀B_eq ▸ Finset.mem_singleton_self w₀
        have hw₀_notC : w₀ ∉ C'₂ := (Finset.mem_sdiff.mp hw₀_B).2
        have hcAer : (A.erase v_u).card = 2 := by rw [Finset.card_erase_of_mem hv_u_A, hcA]
        obtain ⟨y₁, y₂, hy12, hAer_eq, hzy21⟩ := hOrderPair (A.erase v_u) z hcAer
        have hy1_er : y₁ ∈ A.erase v_u := hAer_eq ▸ by simp
        have hy2_er : y₂ ∈ A.erase v_u := hAer_eq ▸ by simp
        have hy1_ne_u : y₁ ≠ v_u := Finset.ne_of_mem_erase hy1_er
        have hy2_ne_u : y₂ ≠ v_u := Finset.ne_of_mem_erase hy2_er
        have hy1_A : y₁ ∈ A := Finset.mem_of_mem_erase hy1_er
        have hy2_A : y₂ ∈ A := Finset.mem_of_mem_erase hy2_er
        have hy1_C2 : y₁ ∈ C'₂ := (Finset.mem_inter.mp hy1_A).2
        have hy2_C2 : y₂ ∈ C'₂ := (Finset.mem_inter.mp hy2_A).2
        have hA_eq : A = {v_u, y₁, y₂} := by
          rw [← Finset.insert_erase hv_u_A, hAer_eq]
        have hvu_ne_w0 : v_u ≠ w₀ := fun h => hw₀_notC (h ▸ hv_u_C2)
        have hy1_ne_w0 : y₁ ≠ w₀ := fun h => hw₀_notC (h ▸ hy1_C2)
        have hy2_ne_w0 : y₂ ≠ w₀ := fun h => hw₀_notC (h ▸ hy2_C2)
        have hT_eq : T_set = {v_u, y₁, y₂, w₀} := by
          rw [← hUnionAB, hA_eq, hw₀B_eq]
          ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
        have hbeta_w0 : beta w₀ = 1 := by simpa [hw₀B_eq] using hBetaSum
        have hzw0 : z w₀ = lam w₀ := by
          rw [(hB_props w₀ hw₀_B).2.2.2.1, hbeta_w0, mul_one]
        have hz_sum3 : z v_u + z y₁ + z y₂ = mu w₀ := by
          have h1 : ∑ y ∈ A, z y = z v_u + z y₁ + z y₂ := by
            rw [hA_eq, Finset.sum_insert (by simp [hy1_ne_u.symm, hy2_ne_u.symm]),
                Finset.sum_insert (by simp [hy12]), Finset.sum_singleton, ← add_assoc]
          have h2 : ∑ w ∈ B, mu w * beta w = mu w₀ := by
            rw [hw₀B_eq, Finset.sum_singleton, hbeta_w0, mul_one]
          linarith
        have hmu0_pos : 0 < mu w₀ := (hB_props w₀ hw₀_B).2.1
        have hmu0_ne : mu w₀ ≠ 0 := hmu0_pos.ne'
        have hzy1_u : z y₁ ≤ z v_u := hz_max_A y₁ hy1_A
        have hzy2_nn : 0 ≤ z y₂ := hz_nn y₂
        have hsum_B0 : ∑ w ∈ B, mu w = mu w₀ := by rw [hw₀B_eq, Finset.sum_singleton]
        have hsum_s0 : ∑ w ∈ ({w₀} : Finset _), mu w = mu w₀ := Finset.sum_singleton _ _
        set m₀ : ℝ := mu w₀
        clear_value m₀
        let s₁ : Finset (Fin K'.n) := {v_u, w₀}
        let s₂ : Finset (Fin K'.n) := {v_u, y₁, w₀}
        let α₁ : ℝ := (z v_u - z y₁) / m₀
        let α₂ : ℝ := 2 * (z y₁ - z y₂) / m₀
        let α₃ : ℝ := 3 * z y₂ / m₀
        have hs1_inter : s₁ ∩ C'₂ = {v_u} := by
          ext x; simp only [s₁, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hxC⟩
            · rfl
            · exact False.elim (hw₀_notC hxC)
          · rintro rfl; exact ⟨Or.inl rfl, hv_u_C2⟩
        have hs1_sdiff : s₁ \ C'₂ = {w₀} := by
          ext x; simp only [s₁, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hxC⟩
            · exact False.elim (hxC hv_u_C2)
            · rfl
          · rintro rfl; exact ⟨Or.inr rfl, hw₀_notC⟩
        have hs2_inter : s₂ ∩ C'₂ = {v_u, y₁} := by
          ext x; simp only [s₂, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, hxC⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact False.elim (hw₀_notC hxC)
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, hv_u_C2⟩
            · exact ⟨Or.inr (Or.inl rfl), hy1_C2⟩
        have hs2_sdiff : s₂ \ C'₂ = {w₀} := by
          ext x; simp only [s₂, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, hxC⟩
            · exact False.elim (hxC hv_u_C2)
            · exact False.elim (hxC hy1_C2)
            · rfl
          · rintro rfl; exact ⟨Or.inr (Or.inr rfl), hw₀_notC⟩
        apply hMakeWitness s₁ s₂ α₁ α₂ α₃
        · exact Finset.card_pair hvu_ne_w0
        · simp [s₁]
        · exact ⟨w₀, by rw [hs1_sdiff]; simp, hSideAll w₀ hw₀_B⟩
        · refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
          · intro x; simp only [s₁, s₂, Finset.mem_insert, Finset.mem_singleton]; tauto
          · intro h
            have : y₁ ∈ s₁ := h ▸ by simp [s₂]
            simp [s₁, hy1_ne_u, hy1_ne_w0] at this
        · refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
          · rw [hT_eq]; intro x; simp only [s₂, Finset.mem_insert, Finset.mem_singleton]; tauto
          · intro h
            have : y₂ ∈ s₂ := h ▸ (hT_eq ▸ by simp)
            simp [s₂, hy2_ne_u, hy12.symm, hy2_ne_w0] at this
        · exact div_nonneg (by linarith) (le_of_lt hmu0_pos)
        · exact div_nonneg (by linarith) (le_of_lt hmu0_pos)
        · exact div_nonneg (by linarith) (le_of_lt hmu0_pos)
        · dsimp only [α₁, α₂, α₃]; field_simp [hmu0_ne]; linarith
        · intro i hiT
          rw [hFlagSplit s₁ {v_u} {w₀} hs1_inter hs1_sdiff ⟨v_u, by simp⟩ ⟨w₀, by simp⟩ i,
              hFlagSplit s₂ {v_u, y₁} {w₀} hs2_inter hs2_sdiff ⟨v_u, by simp⟩ ⟨w₀, by simp⟩ i,
              hFlagSplit T_set A B rfl rfl hneA hneB i]
          rw [hT_eq] at hiT
          simp only [Finset.mem_insert, Finset.mem_singleton] at hiT
          have hc2_pair : ({v_u, y₁} : Finset _).card = 2 := Finset.card_pair hy1_ne_u.symm
          have hw0_notA : w₀ ∉ A := fun h => hw₀_notC (Finset.mem_inter.mp h).2
          rcases hiT with hi | hi | hi | hi <;> rw [hi]
          · simp only [hv_u_A, Finset.mem_singleton, Finset.mem_insert, true_or, ↓reduceIte,
              Finset.card_singleton, hc2_pair, hcA, hcB, hsum_s0, hsum_B0]
            dsimp only [α₁, α₂, α₃]; field_simp [hmu0_ne]; ring
          · simp only [hy1_A, hy1_ne_u, hy1_ne_w0, Finset.mem_singleton, Finset.mem_insert,
              or_true, ↓reduceIte, hc2_pair, Finset.card_singleton, hcA, hcB, hsum_s0, hsum_B0]
            dsimp only [α₁, α₂, α₃]; field_simp [hmu0_ne]; ring
          · simp only [hy2_A, hy2_ne_u, hy12.symm, hy2_ne_w0, Finset.mem_singleton,
              Finset.mem_insert, or_self, ↓reduceIte, hcA, hcB, hsum_B0]
            dsimp only [α₁, α₂, α₃]; field_simp [hmu0_ne]; ring
          · simp only [hw₀_B, hw0_notA, hvu_ne_w0.symm, hy1_ne_w0.symm, Finset.mem_singleton,
              Finset.mem_insert, or_self, ↓reduceIte, hcB, Finset.card_singleton, hzw0]
            have hsum_α : α₁ + α₂ + α₃ = 1 := by
              dsimp only [α₁, α₂, α₃]; field_simp [hmu0_ne]; linarith
            calc
              α₁ * (lam w₀ / (1 : ℕ)) + α₂ * (lam w₀ / (1 : ℕ)) + α₃ * (lam w₀ / (1 : ℕ))
                = (α₁ + α₂ + α₃) * lam w₀ := by push_cast; ring
              _ = lam w₀ := by rw [hsum_α, one_mul]
      · have hA_eq : A = {v_u} := by
          obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcA
          have : v_u = a := Finset.mem_singleton.mp (ha ▸ hv_u_A)
          exact this ▸ ha
        obtain ⟨w₀, hw₀_B, hw₀_max⟩ := Finset.exists_max_image B beta hneB
        have hcBer : (B.erase w₀).card = 2 := by rw [Finset.card_erase_of_mem hw₀_B, hcB]
        obtain ⟨w₁, w₂, hw12, hBer_eq, hbw21⟩ := hOrderPair (B.erase w₀) beta hcBer
        have hw1_er : w₁ ∈ B.erase w₀ := hBer_eq ▸ by simp
        have hw2_er : w₂ ∈ B.erase w₀ := hBer_eq ▸ by simp
        have hw1_ne_0 : w₁ ≠ w₀ := Finset.ne_of_mem_erase hw1_er
        have hw2_ne_0 : w₂ ≠ w₀ := Finset.ne_of_mem_erase hw2_er
        have hw1_B : w₁ ∈ B := Finset.mem_of_mem_erase hw1_er
        have hw2_B : w₂ ∈ B := Finset.mem_of_mem_erase hw2_er
        have hbw10 : beta w₁ ≤ beta w₀ := hw₀_max w₁ hw1_B
        have hbw2_nn : 0 ≤ beta w₂ := (hB_props w₂ hw2_B).2.2.1
        have hB_eq : B = {w₀, w₁, w₂} := by
          rw [← Finset.insert_erase hw₀_B, hBer_eq]
        have hw0_notC : w₀ ∉ C'₂ := (Finset.mem_sdiff.mp hw₀_B).2
        have hw1_notC : w₁ ∉ C'₂ := (Finset.mem_sdiff.mp hw1_B).2
        have hw2_notC : w₂ ∉ C'₂ := (Finset.mem_sdiff.mp hw2_B).2
        have hvu_ne_w0 : v_u ≠ w₀ := fun h => hw0_notC (h ▸ hv_u_C2)
        have hvu_ne_w1 : v_u ≠ w₁ := fun h => hw1_notC (h ▸ hv_u_C2)
        have hvu_ne_w2 : v_u ≠ w₂ := fun h => hw2_notC (h ▸ hv_u_C2)
        have hT_eq : T_set = {v_u, w₀, w₁, w₂} := by
          rw [← hUnionAB, hA_eq, hB_eq]
          ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        have hbeta3 : beta w₀ + beta w₁ + beta w₂ = 1 := by
          rw [hB_eq, Finset.sum_insert (by simp [hw1_ne_0.symm, hw2_ne_0.symm]),
              Finset.sum_insert (by simp [hw12]), Finset.sum_singleton, ← add_assoc] at hBetaSum
          exact hBetaSum
        have hz_u_eq : z v_u = mu w₀ * beta w₀ + mu w₁ * beta w₁ + mu w₂ * beta w₂ := by
          have h1 : ∑ y ∈ A, z y = z v_u := by rw [hA_eq, Finset.sum_singleton]
          have h2 : ∑ w ∈ B, mu w * beta w =
              mu w₀ * beta w₀ + mu w₁ * beta w₁ + mu w₂ * beta w₂ := by
            rw [hB_eq, Finset.sum_insert (by simp [hw1_ne_0.symm, hw2_ne_0.symm]),
                Finset.sum_insert (by simp [hw12]), Finset.sum_singleton, ← add_assoc]
          linarith
        let s₁ : Finset (Fin K'.n) := {v_u, w₀}
        let s₂ : Finset (Fin K'.n) := {v_u, w₀, w₁}
        let α₁ : ℝ := beta w₀ - beta w₁
        let α₂ : ℝ := 2 * (beta w₁ - beta w₂)
        let α₃ : ℝ := 3 * beta w₂
        have hs1_inter : s₁ ∩ C'₂ = {v_u} := by
          ext x; simp only [s₁, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hxC⟩
            · rfl
            · exact False.elim (hw0_notC hxC)
          · rintro rfl; exact ⟨Or.inl rfl, hv_u_C2⟩
        have hs1_sdiff : s₁ \ C'₂ = {w₀} := by
          ext x; simp only [s₁, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hxC⟩
            · exact False.elim (hxC hv_u_C2)
            · rfl
          · rintro rfl; exact ⟨Or.inr rfl, hw0_notC⟩
        have hs2_inter : s₂ ∩ C'₂ = {v_u} := by
          ext x; simp only [s₂, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, hxC⟩
            · rfl
            · exact False.elim (hw0_notC hxC)
            · exact False.elim (hw1_notC hxC)
          · rintro rfl; exact ⟨Or.inl rfl, hv_u_C2⟩
        have hs2_sdiff : s₂ \ C'₂ = {w₀, w₁} := by
          ext x; simp only [s₂, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, hxC⟩
            · exact False.elim (hxC hv_u_C2)
            · exact Or.inl rfl
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨Or.inr (Or.inl rfl), hw0_notC⟩
            · exact ⟨Or.inr (Or.inr rfl), hw1_notC⟩
        apply hMakeWitness s₁ s₂ α₁ α₂ α₃
        · exact Finset.card_pair hvu_ne_w0
        · simp [s₁]
        · exact ⟨w₀, by rw [hs1_sdiff]; simp, hSideAll w₀ hw₀_B⟩
        · refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
          · intro x; simp only [s₁, s₂, Finset.mem_insert, Finset.mem_singleton]; tauto
          · intro h
            have : w₁ ∈ s₁ := h ▸ by simp [s₂]
            simp [s₁, hvu_ne_w1.symm, hw1_ne_0] at this
        · refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
          · rw [hT_eq]; intro x; simp only [s₂, Finset.mem_insert, Finset.mem_singleton]; tauto
          · intro h
            have : w₂ ∈ s₂ := h ▸ (hT_eq ▸ by simp)
            simp [s₂, hvu_ne_w2.symm, hw2_ne_0, hw12.symm] at this
        · dsimp only [α₁]; linarith
        · dsimp only [α₂]; linarith
        · dsimp only [α₃]; linarith
        · dsimp only [α₁, α₂, α₃]; linarith
        · intro i hiT
          rw [hFlagSplit s₁ {v_u} {w₀} hs1_inter hs1_sdiff ⟨v_u, by simp⟩ ⟨w₀, by simp⟩ i,
              hFlagSplit s₂ {v_u} {w₀, w₁} hs2_inter hs2_sdiff ⟨v_u, by simp⟩ ⟨w₀, by simp⟩ i,
              hFlagSplit T_set A B rfl rfl hneA hneB i]
          rw [hT_eq] at hiT
          simp only [Finset.mem_insert, Finset.mem_singleton] at hiT
          have hc2_pair : ({w₀, w₁} : Finset _).card = 2 := Finset.card_pair hw1_ne_0.symm
          have hsum_w01 : ∑ w ∈ ({w₀, w₁} : Finset _), mu w = mu w₀ + mu w₁ :=
            Finset.sum_pair hw1_ne_0.symm
          have hsum_B : ∑ w ∈ B, mu w = mu w₀ + mu w₁ + mu w₂ := by
            rw [hB_eq, Finset.sum_insert (by simp [hw1_ne_0.symm, hw2_ne_0.symm]),
                Finset.sum_insert (by simp [hw12]), Finset.sum_singleton, ← add_assoc]
          have hw0_notA : w₀ ∉ A := fun h => hw0_notC (Finset.mem_inter.mp h).2
          have hw1_notA : w₁ ∉ A := fun h => hw1_notC (Finset.mem_inter.mp h).2
          have hw2_notA : w₂ ∉ A := fun h => hw2_notC (Finset.mem_inter.mp h).2
          rcases hiT with hi | hi | hi | hi <;> rw [hi]
          · simp only [hv_u_A, Finset.mem_singleton, ↓reduceIte, Finset.card_singleton,
              hc2_pair, hcA, hcB, Finset.sum_singleton, hsum_w01, hsum_B, hz_u_eq]
            dsimp only [α₁, α₂, α₃]; ring
          · simp only [hw₀_B, hw0_notA, hvu_ne_w0.symm, Finset.mem_singleton, Finset.mem_insert,
              true_or, ↓reduceIte, Finset.card_singleton, hc2_pair, hcB,
              (hB_props w₀ hw₀_B).2.2.2.1]
            dsimp only [α₁, α₂, α₃]; ring
          · simp only [hw1_B, hw1_notA, hvu_ne_w1.symm, hw1_ne_0, Finset.mem_singleton,
              Finset.mem_insert, or_true, ↓reduceIte, hc2_pair, hcB,
              (hB_props w₁ hw1_B).2.2.2.1]
            dsimp only [α₁, α₂, α₃]; ring
          · simp only [hw2_B, hw2_notA, hvu_ne_w2.symm, hw2_ne_0, hw12.symm,
              Finset.mem_singleton, Finset.mem_insert, or_self, ↓reduceIte, hcB,
              (hB_props w₂ hw2_B).2.2.2.1]
            dsimp only [α₁, α₂, α₃]; ring
      · have hcAer : (A.erase v_u).card = 1 := by rw [Finset.card_erase_of_mem hv_u_A, hcA]
        obtain ⟨y₁, hAer_eq⟩ := Finset.card_eq_one.mp hcAer
        have hy1_er : y₁ ∈ A.erase v_u := hAer_eq ▸ Finset.mem_singleton_self y₁
        have hy1_ne_u : y₁ ≠ v_u := Finset.ne_of_mem_erase hy1_er
        have hy1_A : y₁ ∈ A := Finset.mem_of_mem_erase hy1_er
        have hy1_C2 : y₁ ∈ C'₂ := (Finset.mem_inter.mp hy1_A).2
        have hA_eq : A = {v_u, y₁} := by rw [← Finset.insert_erase hv_u_A, hAer_eq]
        obtain ⟨w₀, w₁, hw01, hB_eq, hbw10⟩ := hOrderPair B beta hcB
        have hw0_B : w₀ ∈ B := hB_eq ▸ by simp
        have hw1_B : w₁ ∈ B := hB_eq ▸ by simp
        have hw0_notC : w₀ ∉ C'₂ := (Finset.mem_sdiff.mp hw0_B).2
        have hw1_notC : w₁ ∉ C'₂ := (Finset.mem_sdiff.mp hw1_B).2
        have hvu_ne_w0 : v_u ≠ w₀ := fun h => hw0_notC (h ▸ hv_u_C2)
        have hvu_ne_w1 : v_u ≠ w₁ := fun h => hw1_notC (h ▸ hv_u_C2)
        have hy1_ne_w0 : y₁ ≠ w₀ := fun h => hw0_notC (h ▸ hy1_C2)
        have hy1_ne_w1 : y₁ ≠ w₁ := fun h => hw1_notC (h ▸ hy1_C2)
        have hT_eq : T_set = {v_u, y₁, w₀, w₁} := by
          rw [← hUnionAB, hA_eq, hB_eq]
          ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
        let η : ℝ := beta w₁
        let ξ : ℝ := z y₁
        have hη_nn : 0 ≤ η := (hB_props w₁ hw1_B).2.2.1
        have hbeta2 : beta w₀ + η = 1 := by
          dsimp only [η]
          rw [hB_eq, Finset.sum_pair hw01] at hBetaSum
          exact hBetaSum
        have hbw0 : beta w₀ = 1 - η := by linarith
        have hη_half : η ≤ 1 / 2 := by dsimp only [η] at hbw10 hbeta2 ⊢; linarith
        have hξ_nn : 0 ≤ ξ := hz_nn y₁
        have hξ_le_u : ξ ≤ z v_u := hz_max_A y₁ hy1_A
        have hμ0_pos' : 0 < mu w₀ := (hB_props w₀ hw0_B).2.1
        have hμ1_pos' : 0 < mu w₁ := (hB_props w₁ hw1_B).2.1
        have hz_A2' : z v_u + ξ = (1 - η) * mu w₀ + η * mu w₁ := by
          have h1 : ∑ y ∈ A, z y = z v_u + ξ := by
            dsimp only [ξ]; rw [hA_eq, Finset.sum_pair hy1_ne_u.symm]
          have h2 : ∑ w ∈ B, mu w * beta w = mu w₀ * (1 - η) + mu w₁ * η := by
            rw [hB_eq, Finset.sum_pair hw01, hbw0]
          linarith
        have hsum_B' : ∑ w ∈ B, mu w = mu w₀ + mu w₁ := by
          rw [hB_eq, Finset.sum_pair hw01]
        have hsum_w01' : ∑ w ∈ ({w₀, w₁} : Finset _), mu w = mu w₀ + mu w₁ :=
          Finset.sum_pair hw01
        have hsum_w0' : ∑ w ∈ ({w₀} : Finset _), mu w = mu w₀ := Finset.sum_singleton _ _
        set μ₀ : ℝ := mu w₀
        set μ₁ : ℝ := mu w₁
        clear_value μ₀ μ₁
        let μ_bar : ℝ := (μ₀ + μ₁) / 2
        have hμbar_pos : 0 < μ_bar := by dsimp only [μ_bar]; linarith
        have hμ0_ne : μ₀ ≠ 0 := hμ0_pos'.ne'
        have hμbar_ne : μ_bar ≠ 0 := hμbar_pos.ne'
        let s₁ : Finset (Fin K'.n) := {v_u, w₀}
        have hs1_inter : s₁ ∩ C'₂ = {v_u} := by
          ext x; simp only [s₁, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hxC⟩
            · rfl
            · exact False.elim (hw0_notC hxC)
          · rintro rfl; exact ⟨Or.inl rfl, hv_u_C2⟩
        have hs1_sdiff : s₁ \ C'₂ = {w₀} := by
          ext x; simp only [s₁, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hxC⟩
            · exact False.elim (hxC hv_u_C2)
            · rfl
          · rintro rfl; exact ⟨Or.inr rfl, hw0_notC⟩
        have hw0_notA : w₀ ∉ A := fun h => hw0_notC (Finset.mem_inter.mp h).2
        have hw1_notA : w₁ ∉ A := fun h => hw1_notC (Finset.mem_inter.mp h).2
        by_cases hDiag : ξ ≤ η * μ_bar
        · let s₂ : Finset (Fin K'.n) := {v_u, w₀, w₁}
          let α₁ : ℝ := 1 - 2 * η
          let α₂ : ℝ := 2 * η - 2 * ξ / μ_bar
          let α₃ : ℝ := 2 * ξ / μ_bar
          have hs2_inter : s₂ ∩ C'₂ = {v_u} := by
            ext x; simp only [s₂, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl, hxC⟩
              · rfl
              · exact False.elim (hw0_notC hxC)
              · exact False.elim (hw1_notC hxC)
            · rintro rfl; exact ⟨Or.inl rfl, hv_u_C2⟩
          have hs2_sdiff : s₂ \ C'₂ = {w₀, w₁} := by
            ext x; simp only [s₂, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl, hxC⟩
              · exact False.elim (hxC hv_u_C2)
              · exact Or.inl rfl
              · exact Or.inr rfl
            · rintro (rfl | rfl)
              · exact ⟨Or.inr (Or.inl rfl), hw0_notC⟩
              · exact ⟨Or.inr (Or.inr rfl), hw1_notC⟩
          apply hMakeWitness s₁ s₂ α₁ α₂ α₃
          · exact Finset.card_pair hvu_ne_w0
          · simp [s₁]
          · exact ⟨w₀, by rw [hs1_sdiff]; simp, hSideAll w₀ hw0_B⟩
          · refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
            · intro x; simp only [s₁, s₂, Finset.mem_insert, Finset.mem_singleton]; tauto
            · intro h
              have : w₁ ∈ s₁ := h ▸ by simp [s₂]
              simp [s₁, hvu_ne_w1.symm, hw01.symm] at this
          · refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
            · rw [hT_eq]; intro x; simp only [s₂, Finset.mem_insert, Finset.mem_singleton]; tauto
            · intro h
              have : y₁ ∈ s₂ := h ▸ (hT_eq ▸ by simp)
              simp [s₂, hy1_ne_u, hy1_ne_w0, hy1_ne_w1] at this
          · dsimp only [α₁]; linarith
          · dsimp only [α₂]
            have hdiv : 2 * ξ / μ_bar ≤ 2 * η := (div_le_iff₀ hμbar_pos).mpr (by linarith)
            linarith
          · exact div_nonneg (by linarith) (le_of_lt hμbar_pos)
          · dsimp only [α₁, α₂, α₃]; ring
          · intro i hiT
            rw [hFlagSplit s₁ {v_u} {w₀} hs1_inter hs1_sdiff ⟨v_u, by simp⟩ ⟨w₀, by simp⟩ i,
                hFlagSplit s₂ {v_u} {w₀, w₁} hs2_inter hs2_sdiff ⟨v_u, by simp⟩ ⟨w₀, by simp⟩ i,
                hFlagSplit T_set A B rfl rfl hneA hneB i]
            rw [hT_eq] at hiT
            simp only [Finset.mem_insert, Finset.mem_singleton] at hiT
            have hc2_pair : ({w₀, w₁} : Finset _).card = 2 := Finset.card_pair hw01
            rcases hiT with hi | hi | hi | hi <;> rw [hi]
            · simp only [hv_u_A, Finset.mem_singleton, ↓reduceIte, Finset.card_singleton,
                hc2_pair, hcA, hcB, hsum_w0', hsum_w01', hsum_B']
              have hzu : z v_u = (1 - η) * μ₀ + η * μ₁ - ξ := by linarith [hz_A2']
              rw [hzu]
              push_cast
              dsimp only [α₁, α₂, α₃, μ_bar]
              field_simp [hμbar_ne]; ring
            · simp only [hy1_A, hy1_ne_u, hy1_ne_w0, hy1_ne_w1,
                Finset.mem_singleton, Finset.mem_insert, or_self, ↓reduceIte, hcA, hcB, hsum_B']
              push_cast
              dsimp only [α₃, μ_bar, ξ]
              field_simp [hμbar_ne]; ring
            · simp only [hw0_B, hw0_notA, hvu_ne_w0.symm, Finset.mem_singleton,
                Finset.mem_insert, true_or, ↓reduceIte, Finset.card_singleton, hc2_pair, hcB,
                (hB_props w₀ hw0_B).2.2.2.1, hbw0]
              dsimp only [α₁, α₂, α₃]; ring
            · simp only [hw1_B, hw1_notA, hvu_ne_w1.symm, hw01.symm, Finset.mem_singleton,
                Finset.mem_insert, or_true, ↓reduceIte, hc2_pair, hcB,
                (hB_props w₁ hw1_B).2.2.2.1]
              change α₁ * 0 + α₂ * (lam w₁ / 2) + α₃ * (lam w₁ / 2) = lam w₁ * η
              dsimp only [α₂, α₃]; ring
        · let s₂ : Finset (Fin K'.n) := {v_u, y₁, w₀}
          let α₁ : ℝ := (z v_u - ξ) / μ₀
          let α₂ : ℝ := 2 * (ξ - η * μ_bar) / μ₀
          let α₃ : ℝ := 2 * η
          have hs2_inter : s₂ ∩ C'₂ = {v_u, y₁} := by
            ext x; simp only [s₂, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl, hxC⟩
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact False.elim (hw0_notC hxC)
            · rintro (rfl | rfl)
              · exact ⟨Or.inl rfl, hv_u_C2⟩
              · exact ⟨Or.inr (Or.inl rfl), hy1_C2⟩
          have hs2_sdiff : s₂ \ C'₂ = {w₀} := by
            ext x; simp only [s₂, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl, hxC⟩
              · exact False.elim (hxC hv_u_C2)
              · exact False.elim (hxC hy1_C2)
              · rfl
            · rintro rfl; exact ⟨Or.inr (Or.inr rfl), hw0_notC⟩
          apply hMakeWitness s₁ s₂ α₁ α₂ α₃
          · exact Finset.card_pair hvu_ne_w0
          · simp [s₁]
          · exact ⟨w₀, by rw [hs1_sdiff]; simp, hSideAll w₀ hw0_B⟩
          · refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
            · intro x; simp only [s₁, s₂, Finset.mem_insert, Finset.mem_singleton]; tauto
            · intro h
              have : y₁ ∈ s₁ := h ▸ by simp [s₂]
              simp [s₁, hy1_ne_u, hy1_ne_w0] at this
          · refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
            · rw [hT_eq]; intro x; simp only [s₂, Finset.mem_insert, Finset.mem_singleton]; tauto
            · intro h
              have : w₁ ∈ s₂ := h ▸ (hT_eq ▸ by simp)
              simp [s₂, hvu_ne_w1.symm, hy1_ne_w1.symm, hw01.symm] at this
          · exact div_nonneg (by linarith) (le_of_lt hμ0_pos')
          · exact div_nonneg (by linarith) (le_of_lt hμ0_pos')
          · dsimp only [α₃]; linarith
          · dsimp only [α₁, α₂, α₃, μ_bar]
            field_simp [hμ0_ne]; linarith
          · intro i hiT
            rw [hFlagSplit s₁ {v_u} {w₀} hs1_inter hs1_sdiff ⟨v_u, by simp⟩ ⟨w₀, by simp⟩ i,
                hFlagSplit s₂ {v_u, y₁} {w₀} hs2_inter hs2_sdiff ⟨v_u, by simp⟩ ⟨w₀, by simp⟩ i,
                hFlagSplit T_set A B rfl rfl hneA hneB i]
            rw [hT_eq] at hiT
            simp only [Finset.mem_insert, Finset.mem_singleton] at hiT
            have hc2_pair : ({v_u, y₁} : Finset _).card = 2 := Finset.card_pair hy1_ne_u.symm
            rcases hiT with hi | hi | hi | hi <;> rw [hi]
            · simp only [hv_u_A, Finset.mem_singleton, Finset.mem_insert, true_or, ↓reduceIte,
                Finset.card_singleton, hc2_pair, hcA, hcB, hsum_w0', hsum_B']
              dsimp only [α₁, α₂, α₃, μ_bar]
              field_simp [hμ0_ne]; ring
            · simp only [hy1_A, hy1_ne_u, hy1_ne_w0, Finset.mem_singleton, Finset.mem_insert,
                or_true, ↓reduceIte, hc2_pair, Finset.card_singleton, hcA, hcB, hsum_w0', hsum_B']
              push_cast
              dsimp only [α₂, α₃, μ_bar, ξ]
              field_simp [hμ0_ne]; ring
            · simp only [hw0_B, hw0_notA, hvu_ne_w0.symm, hy1_ne_w0.symm, Finset.mem_singleton,
                Finset.mem_insert, or_self, ↓reduceIte, Finset.card_singleton, hcB,
                (hB_props w₀ hw0_B).2.2.2.1, hbw0]
              have hsum_α : α₁ + α₂ + α₃ = 1 := by
                dsimp only [α₁, α₂, α₃, μ_bar]; field_simp [hμ0_ne]; linarith
              have hα12 : α₁ + α₂ = 1 - 2 * η := by dsimp only [α₃] at hsum_α; linarith
              calc
                α₁ * (lam w₀ / (1 : ℕ)) + α₂ * (lam w₀ / (1 : ℕ)) + α₃ * (lam w₀ / (2 : ℕ))
                  = ((α₁ + α₂) + α₃ / 2) * lam w₀ := by push_cast; ring
                _ = ((1 - 2 * η) + (2 * η) / 2) * lam w₀ := by rw [hα12]
                _ = lam w₀ * (1 - η) := by ring
            · simp only [hw1_B, hw1_notA, hvu_ne_w1.symm, hy1_ne_w1.symm, hw01.symm,
                Finset.mem_singleton, Finset.mem_insert, or_self, ↓reduceIte, hcB,
                (hB_props w₁ hw1_B).2.2.2.1]
              change α₁ * 0 + α₂ * 0 + α₃ * (lam w₁ / (2 : ℕ)) = lam w₁ * η
              dsimp only [α₃]; push_cast; ring
  
  have hLidInjOn :
      ∀ (K' : ZHCombMan3) (h' : Fin K'.n → ℝ) (c₁ δ : ℝ) {N₂ : ℕ}
        (vMap : Fin N₂ → Fin K'.n) (u : Fin N₂) (b : Bool),
        let C'₂ : Finset (Fin K'.n) := Finset.univ.image vMap
        (∀ (F₁ F₂ : List (Finset (Fin K'.n))) (α β : Finset (Fin K'.n) → ℝ),
          (∀ s ∈ F₁, (s ∩ C'₂).Nonempty ∧ (∃ t ∈ K'.tets, s ⊆ zhTetFinset t) ∧ 0 < α s) →
          (∀ s ∈ F₂, (s ∩ C'₂).Nonempty ∧ (∃ t ∈ K'.tets, s ⊆ zhTetFinset t) ∧ 0 < β s) →
          (∀ a ∈ F₁, ∀ b ∈ F₁, a ⊆ b ∨ b ⊆ a) →
          (∀ a ∈ F₂, ∀ b ∈ F₂, a ⊆ b ∨ b ⊆ a) →
          (∑ s ∈ F₁.toFinset, α s • cut2cFlagPt K'.n h' c₁ δ C'₂ s) =
            (∑ s ∈ F₂.toFinset, β s • cut2cFlagPt K'.n h' c₁ δ C'₂ s) →
          F₁.toFinset = F₂.toFinset ∧ ∀ s ∈ F₁.toFinset, α s = β s) →
        Set.InjOn (cut2cSdWeightedIncl K' h' c₁ δ C'₂)
          (surf2Carrier (cut2cSdCard K') (cut2cLidTris K' h' c₁ vMap u b)) := by
    intro K' h' c₁ δ N₂ vMap u b C'₂ hUniq x₁ hx₁ x₂ hx₂ hImgEq
    let g : Fin (cut2cSdCard K') → Finset (Fin K'.n) :=
      fun j => ((cut2cSdEquiv K').symm j).1
    have hg_inj : Function.Injective g := by
      intro j₁ j₂ hj
      exact (cut2cSdEquiv K').symm.injective (Subtype.ext hj)
    have hv_u_C2 : vMap u ∈ C'₂ := Finset.mem_image_of_mem vMap (Finset.mem_univ u)
    have hExtract : ∀ x : Fin (cut2cSdCard K') → ℝ,
        x ∈ surf2Carrier (cut2cSdCard K') (cut2cLidTris K' h' c₁ vMap u b) →
        let J := Finset.univ.filter (fun j => 0 < x j)
        let S := J.image g
        let F := S.toList
        let γ : Finset (Fin K'.n) → ℝ :=
          fun s => if hs : s ∈ cut2cSdFinset K' then x (cut2cSdEquiv K' ⟨s, hs⟩) else 0
        (∀ j : Fin (cut2cSdCard K'), 0 ≤ x j) ∧
        (∀ j : Fin (cut2cSdCard K'), γ (g j) = x j) ∧
        (∀ s ∈ F, (s ∩ C'₂).Nonempty ∧ (∃ t ∈ K'.tets, s ⊆ zhTetFinset t) ∧ 0 < γ s) ∧
        (∀ a ∈ F, ∀ c ∈ F, a ⊆ c ∨ c ⊆ a) ∧
        (∑ s ∈ F.toFinset, γ s • cut2cFlagPt K'.n h' c₁ δ C'₂ s) =
          cut2cSdWeightedIncl K' h' c₁ δ C'₂ x := by
      intro x ⟨T, hT, hx_nn, _, hx_supp⟩
      dsimp only
      simp only [cut2cLidTris, List.mem_map, Finset.mem_toList, Finset.mem_attach,
        true_and, Subtype.exists] at hT
      rcases hT with ⟨⟨s₁, s₂, s₃⟩, hfl, rfl⟩
      have hfl' := by classical exact Finset.mem_filter.mp hfl
      rcases hfl' with ⟨hmemP, _, hu_s1, _, hs12, hs23, ⟨t, ht, hs3_eq⟩⟩
      dsimp only at hu_s1 hs12 hs23 hs3_eq
      have hs1_sd : s₁ ∈ cut2cSdFinset K' := (Finset.mem_product.mp hmemP).1
      have hs2_sd : s₂ ∈ cut2cSdFinset K' := (Finset.mem_product.mp (Finset.mem_product.mp hmemP).2).1
      have hs3_sd : s₃ ∈ cut2cSdFinset K' := (Finset.mem_product.mp (Finset.mem_product.mp hmemP).2).2
      let j₁ := cut2cSdEquiv K' ⟨s₁, hs1_sd⟩
      let j₂ := cut2cSdEquiv K' ⟨s₂, hs2_sd⟩
      let j₃ := cut2cSdEquiv K' ⟨s₃, hs3_sd⟩
      let J := Finset.univ.filter (fun j => 0 < x j)
      let γ : Finset (Fin K'.n) → ℝ :=
        fun s => if hs : s ∈ cut2cSdFinset K' then x (cut2cSdEquiv K' ⟨s, hs⟩) else 0
      have hγ_g : ∀ j : Fin (cut2cSdCard K'), γ (g j) = x j := by
        intro j
        have hs : g j ∈ cut2cSdFinset K' := ((cut2cSdEquiv K').symm j).2
        simp [γ, g, hs]
      have hMem_three : ∀ s ∈ (J.image g).toList, s = s₁ ∨ s = s₂ ∨ s = s₃ := by
        intro s hs
        rw [Finset.mem_toList, Finset.mem_image] at hs
        rcases hs with ⟨j, hjJ, rfl⟩
        have hj_pos : 0 < x j := (Finset.mem_filter.mp hjJ).2
        have hj_T : j ∈ ({j₁, j₂, j₃} : Finset _) := by
          by_contra hnot
          linarith [hx_supp j hnot]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj_T
        rcases hj_T with rfl | rfl | rfl
        · left; simp [g, j₁]
        · right; left; simp [g, j₂]
        · right; right; simp [g, j₃]
      refine ⟨hx_nn, hγ_g, ?_, ?_, ?_⟩
      · intro s hs
        have h3 := hMem_three s hs
        have hs_in_S : s ∈ J.image g := Finset.mem_toList.mp hs
        rcases Finset.mem_image.mp hs_in_S with ⟨j, hjJ, rfl⟩
        have hj_pos : 0 < x j := (Finset.mem_filter.mp hjJ).2
        refine ⟨?_, ?_, ?_⟩
        · refine ⟨vMap u, Finset.mem_inter.mpr ⟨?_, hv_u_C2⟩⟩
          rcases h3 with heq | heq | heq
          · exact heq ▸ hu_s1
          · exact heq ▸ hs12.subset hu_s1
          · exact heq ▸ hs23.subset (hs12.subset hu_s1)
        · refine ⟨t, ht, ?_⟩
          rcases h3 with heq | heq | heq
          · exact heq ▸ (hs3_eq ▸ (hs12.subset.trans hs23.subset))
          · exact heq ▸ (hs3_eq ▸ hs23.subset)
          · exact heq ▸ (hs3_eq ▸ Finset.Subset.refl _)
        · change 0 < γ (g j)
          rw [hγ_g j]; exact hj_pos
      · intro a ha c hc
        rcases hMem_three a ha with rfl | rfl | rfl <;>
        rcases hMem_three c hc with rfl | rfl | rfl
        · left; exact Finset.Subset.refl _
        · left; exact hs12.subset
        · left; exact hs12.subset.trans hs23.subset
        · right; exact hs12.subset
        · left; exact Finset.Subset.refl _
        · left; exact hs23.subset
        · right; exact hs12.subset.trans hs23.subset
        · right; exact hs23.subset
        · left; exact Finset.Subset.refl _
      · rw [Finset.toList_toFinset, Finset.sum_image hg_inj.injOn]
        have hcongr :
            (∑ j ∈ J, γ (g j) • cut2cFlagPt K'.n h' c₁ δ C'₂ (g j)) =
              (∑ j ∈ J, x j • cut2cFlagPt K'.n h' c₁ δ C'₂ (g j)) :=
          Finset.sum_congr rfl fun j _ => by rw [hγ_g j]
        rw [hcongr]
        change _ = ∑ j : Fin (cut2cSdCard K'), x j • cut2cFlagPt K'.n h' c₁ δ C'₂ (g j)
        refine Finset.sum_subset (Finset.subset_univ J) fun j _ hjnot => ?_
        have hle : x j ≤ 0 := by
          by_contra hpos
          exact hjnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, by linarith⟩)
        have h0 : x j = 0 := le_antisymm hle (hx_nn j)
        rw [h0, zero_smul]
    obtain ⟨hx1_nn, hγ1_g, hF1, hOrd1, hSum1⟩ := hExtract x₁ hx₁
    obtain ⟨hx2_nn, hγ2_g, hF2, hOrd2, hSum2⟩ := hExtract x₂ hx₂
    let J₁ := Finset.univ.filter (fun j => 0 < x₁ j)
    let J₂ := Finset.univ.filter (fun j => 0 < x₂ j)
    have hBothEq :
        (∑ s ∈ (J₁.image g).toList.toFinset,
          (if hs : s ∈ cut2cSdFinset K' then x₁ (cut2cSdEquiv K' ⟨s, hs⟩) else 0) •
            cut2cFlagPt K'.n h' c₁ δ C'₂ s) =
        (∑ s ∈ (J₂.image g).toList.toFinset,
          (if hs : s ∈ cut2cSdFinset K' then x₂ (cut2cSdEquiv K' ⟨s, hs⟩) else 0) •
            cut2cFlagPt K'.n h' c₁ δ C'₂ s) := by
      rw [hSum1, hSum2, hImgEq]
    obtain ⟨hSEq, hWEq⟩ := hUniq _ _ _ _ hF1 hF2 hOrd1 hOrd2 hBothEq
    simp only [Finset.toList_toFinset] at hSEq hWEq
    ext j
    by_cases hj1 : 0 < x₁ j
    · have hgj : g j ∈ J₁.image g :=
        Finset.mem_image_of_mem g (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj1⟩)
      have hw := hWEq (g j) hgj
      dsimp only at hγ1_g hγ2_g
      rw [← hγ1_g j, ← hγ2_g j]
      exact hw
    · have hx1_0 : x₁ j = 0 := le_antisymm (by linarith) (hx1_nn j)
      have hj2_not : ¬ 0 < x₂ j := by
        intro hj2
        have hgj2 : g j ∈ J₂.image g :=
          Finset.mem_image_of_mem g (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj2⟩)
        rw [← hSEq] at hgj2
        rcases Finset.mem_image.mp hgj2 with ⟨j', hj'1, hgj'⟩
        have heq : j' = j := hg_inj hgj'
        exact hj1 (heq ▸ (Finset.mem_filter.mp hj'1).2)
      have hx2_0 : x₂ j = 0 := le_antisymm (by linarith) (hx2_nn j)
      rw [hx1_0, hx2_0]
  
  intro W₁₁ M₁_ext K' M₂_ext t₀ ι₁_ext ι_K' ι₂_ext X₁ T'_minus T'_plus T_K'_m T_K'_p
    T_mer S_mid₂ g'₁_slab φ₁ r₂ r₃ c₁ δ s₂ v_r2₂ v_r3₂ h' ψ' y₂' ψ_ext
    N₂ tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂ vMap hExc C'₂ bdryDir
  rcases hExc with ⟨_c1, _c2, _c3, _c4, _c5, hδ, _c7, _c8,
    hStrip, hFC1_K', _c11, _c12, _c13, _c14, _c15, _c16, _c17, _c18, _c19,
    hCyc_m, hCyc_p, _c22, _c23, _c24, _c25, _c26, _c27, _c28, _c29, _c30,
    hInj_vMap, hVertSpec, hNoAllC2, hEdgeFull, hFaceFull, hTwoSided, hSurfH, hActiveFull, _hRest⟩
  have hCore : IsCut2CLCombExcisionCore K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂ vMap := by
    refine ⟨hStrip, hFC1_K', hInj_vMap, ?_, ?_, ?_, hNoAllC2, hEdgeFull, hFaceFull, hTwoSided, ?_⟩
    · intro d hd
      obtain ⟨f_neg, f_pos, hfn, hfp, _, _, hsubn, hsubp, hltn, hgtp⟩ := hCyc_m d hd
      exact ⟨f_neg, f_pos, hfn, hfp, hsubn, hsubp, hltn, hgtp⟩
    · intro d hd
      obtain ⟨f_neg, f_pos, hfn, hfp, _, _, hsubn, hsubp, hltn, hgtp⟩ := hCyc_p d hd
      exact ⟨f_neg, f_pos, hfn, hfp, hsubn, hsubp, hltn, hgtp⟩
    · intro u hum hup f_b hfb
      exact (hVertSpec u).2.2.1 hum hup f_b hfb
    · intro t ht hne
      exact (hActiveFull t ht hne).2.2.2.2.1
  have hTetCard : ∀ t ∈ K'.tets, (zhTetFinset t).card = 4 ∧ ¬ (zhTetFinset t ⊆ C'₂) :=
    fun t ht => ⟨hFC1_K'.2.2.1 t ht, hNoAllC2 t ht⟩
  have hActive : ∀ t ∈ K'.tets, (zhTetFinset t ∩ C'₂).Nonempty →
      (∀ w ∈ zhTetFinset t \ C'₂, 3 * δ ≤ |h' w - c₁|) ∧
      ((∀ w ∈ zhTetFinset t \ C'₂, h' w < c₁) ∨ (∀ w ∈ zhTetFinset t \ C'₂, c₁ < h' w)) :=
    fun t ht hne => ⟨(hActiveFull t ht hne).2.2.1, (hActiveFull t ht hne).2.2.2.2.1⟩
  have hConj1 : ∀ (F₁ F₂ : List (Finset (Fin K'.n))) (α β : Finset (Fin K'.n) → ℝ),
      (∀ s ∈ F₁, (s ∩ C'₂).Nonempty ∧ (∃ t ∈ K'.tets, s ⊆ zhTetFinset t) ∧ 0 < α s) →
      (∀ s ∈ F₂, (s ∩ C'₂).Nonempty ∧ (∃ t ∈ K'.tets, s ⊆ zhTetFinset t) ∧ 0 < β s) →
      (∀ a ∈ F₁, ∀ b ∈ F₁, a ⊆ b ∨ b ⊆ a) →
      (∀ a ∈ F₂, ∀ b ∈ F₂, a ⊆ b ∨ b ⊆ a) →
      (∑ s ∈ F₁.toFinset, α s • cut2cFlagPt K'.n h' c₁ δ C'₂ s) =
        (∑ s ∈ F₂.toFinset, β s • cut2cFlagPt K'.n h' c₁ δ C'₂ s) →
      F₁.toFinset = F₂.toFinset ∧ ∀ s ∈ F₁.toFinset, α s = β s := by
    intro F₁ F₂ α β hF₁ hF₂ hOrd₁ hOrd₂ hSum
    refine hWeightedFlagUnique K'.n h' c₁ δ C'₂ F₁ F₂ α β hδ (fun s hs => ?_) (fun s hs => ?_)
      hOrd₁ hOrd₂ hSum
    · rcases hF₁ s hs with ⟨⟨v₀, hv₀⟩, ⟨t, ht, hs_sub⟩, hαs⟩
      have ht_act : (zhTetFinset t ∩ C'₂).Nonempty :=
        ⟨v₀, Finset.mem_inter.mpr ⟨hs_sub (Finset.mem_inter.mp hv₀).1, (Finset.mem_inter.mp hv₀).2⟩⟩
      exact ⟨⟨v₀, hv₀⟩, fun b hb => (hActive t ht ht_act).1 b
        (Finset.sdiff_subset_sdiff hs_sub (Finset.Subset.refl _) hb), hαs⟩
    · rcases hF₂ s hs with ⟨⟨v₀, hv₀⟩, ⟨t, ht, hs_sub⟩, hβs⟩
      have ht_act : (zhTetFinset t ∩ C'₂).Nonempty :=
        ⟨v₀, Finset.mem_inter.mpr ⟨hs_sub (Finset.mem_inter.mp hv₀).1, (Finset.mem_inter.mp hv₀).2⟩⟩
      exact ⟨⟨v₀, hv₀⟩, fun b hb => (hActive t ht ht_act).1 b
        (Finset.sdiff_subset_sdiff hs_sub (Finset.Subset.refl _) hb), hβs⟩
  obtain ⟨hChainsInt, hChainsBdry, hChainsArc⟩ :=
    cut2cl_edge_and_bdry_arc_chains_exist_unique K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂ vMap hCore
  refine ⟨hConj1, ?_, ?_, ?_⟩
  · intro u v huv huv_nb hvu_nb b
    obtain ⟨hex, huniq⟩ := hChainsInt u v huv huv_nb hvu_nb b
    exact ⟨hex, huniq, fun tChain wChain hCh =>
      hIntChainRev K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u v b tChain wChain hStrip.1 hCh⟩
  · intro u v hbdry b
    obtain ⟨hex, huniq⟩ := hChainsBdry u v hbdry b
    exact ⟨hex, huniq, fun tChain wChain hCh =>
      hBdryChainSymm K' h' c₁ N₂ tris₂ vMap u v b tChain wChain hCh⟩
  · intro u b us hus_len hus_nodup hu_not_us hFan
      tChainInt wChainInt tChainBdry wChainBdry hIntGiven hBdryGiven
    have hArcPart : (u ∈ cyc₂_m ∨ u ∈ cyc₂_p) →
        ∀ h0 : 0 < us.length, ∀ hL : us.length - 1 < us.length,
          ∃! bChain : List (Fin K'.n),
            IsCut2CBdryArcChain K' h' c₁ vMap u (us[0]'h0) (us[us.length - 1]'hL) b bChain := by
      intro hu_bdry h0 hL
      rcases hFan with ⟨hum, hup, _⟩ | ⟨_, hIntIdx, hEnd0, hEndL, hPerm⟩
      · rcases hu_bdry with hm | hp
        · exact False.elim (hum hm)
        · exact False.elim (hup hp)
      · exact hChainsArc u b us hu_bdry hus_len hus_nodup hu_not_us hIntIdx hEnd0 hEndL hPerm h0 hL
    have hHemi : IsCut2CLHemiLinkSpec K' h' c₁ cyc₂_m cyc₂_p vMap u b us :=
      cut2cl_hemi_link_euler_and_int_conn K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂ vMap
        hCore
        (fun u' v' h1 h2 h3 c => (hChainsInt u' v' h1 h2 h3 c).1)
        (fun u' v' h1 c => (hChainsBdry u' v' h1 c).1)
        u b us hus_len hus_nodup hu_not_us hFan
    obtain ⟨cyc_lid, hDisk, hWalk, hMapInt, hMapBdry⟩ :=
      cut2cl_lid_comb_disk_and_bdry_walk K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂ vMap
        u b us hCore hus_len hus_nodup hu_not_us hFan hHemi
        tChainInt wChainInt tChainBdry wChainBdry hIntGiven hBdryGiven hArcPart
    exact ⟨hArcPart, cyc_lid, hDisk, hWalk, hMapInt, hMapBdry,
      hLidCarrierEq K' h' c₁ δ vMap u b hδ hTetCard hSurfH hActive,
      hLidInjOn K' h' c₁ δ vMap u b hConj1⟩


theorem cut2c_psd_strip_fans_and_bdry_no_chord {N₂ : ℕ}
    (tris₂ : List (CombTri N₂))
    (cyc₂_m cyc₂_p : List (Fin N₂))
    (pFund : Fin N₂ → ℝ × ℝ) (sh₁ sh₂ : CombTri N₂ → ℤ)
    (hStrip : IsCut2EPeriodicStripGeom tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂) :
    ∃ (usOf : Fin N₂ → List (Fin N₂))
      (shOf : (u : Fin N₂) → Fin (usOf u).length → ℤ),
      IsCut2CPSDBaseFan tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂ usOf shOf :=
by
  rcases hStrip with ⟨hOri, hpFundInj, hpFundBounds, hpFund_m, hpFund_p, hTriGeom, _, _⟩
  let F_std := tris₂.map dTriFinset
  let bdryDir := cut2eCycleDirEdges cyc₂_p ++ (cut2eCycleDirEdges cyc₂_m).map Prod.swap
  rcases hOri with ⟨_, _, hNodupF, hDistinct, hVertsUniv, _, hLenM, hLenP,
    hNodupM, hNodupP, hDisjMP, hNodupDir, hBdryIn, hSymmIff, _, hLinkProp, _⟩

  have hMapInj : ∀ {α β : Type} (f : α → β) (L : List α),
      (L.map f).Nodup → ∀ {x y : α}, x ∈ L → y ∈ L → f x = f y → x = y := by
    intro α β f L hnod x y hx hy heq
    rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
    rcases List.mem_iff_getElem.mp hy with ⟨j, hj, rfl⟩
    have hij : (L.map f)[i]'(by simpa using hi) = (L.map f)[j]'(by simpa using hj) := by
      simp [heq]
    have hidx : i = j := hnod.getElem_inj_iff.mp hij
    subst hidx
    rfl

  have hPermOfSub : ∀ {α : Type} [DecidableEq α] {L₁ L₂ : List α},
      L₁.Nodup → L₂.Nodup → L₂.length = L₁.length → (∀ x ∈ L₂, x ∈ L₁) → L₁.Perm L₂ := by
    intro α _ L₁ L₂ h1 h2 hlen hsub
    have hfin : L₂.toFinset ⊆ L₁.toFinset := by
      intro x hx
      exact List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx))
    have hcard : L₁.toFinset.card ≤ L₂.toFinset.card := by
      rw [List.toFinset_card_of_nodup h1, List.toFinset_card_of_nodup h2, hlen]
    exact List.perm_of_nodup_nodup_toFinset_eq h1 h2 (Finset.eq_of_subset_of_card_le hfin hcard).symm

  have hNodupPairRange : ∀ {us : List (Fin N₂)} (hus : us.Nodup) (m : ℕ) (hm : m ≤ us.length)
      (g : Fin m → Fin N₂),
      ((List.finRange m).map (fun i => (us[i.val]'(Nat.lt_of_lt_of_le i.isLt hm), g i))).Nodup := by
    intro us hus m hm g
    refine (List.nodup_finRange m).map_on ?_
    intro i₁ _ i₂ _ heq
    have hfst : us[i₁.val]'(Nat.lt_of_lt_of_le i₁.isLt hm) =
        us[i₂.val]'(Nat.lt_of_lt_of_le i₂.isLt hm) := congrArg Prod.fst heq
    exact Fin.ext (hus.getElem_inj_iff.mp hfst)

  
  have hLinkStruct : ∀ (u : Fin N₂) (S : List (CombTri N₂)),
      (∀ τ ∈ S, τ.1 ≠ τ.2.1 ∧ τ.2.1 ≠ τ.2.2 ∧ τ.2.2 ≠ τ.1) →
      (combLinkArrows S u).map Prod.fst =
        ((combDirEdges S).filter (fun e => decide (e.1 = u))).map Prod.snd ∧
      (combLinkArrows S u).map Prod.snd =
        ((combDirEdges S).filter (fun e => decide (e.2 = u))).map Prod.fst ∧
      ((S.map dTriFinset).filter (fun f => decide (u ∈ f))).map (fun f => f \ {u}) =
        (combLinkArrows S u).map (fun p => ({p.1, p.2} : Finset (Fin N₂))) := by
    intro u S hDist
    have hCLA_cons : ∀ (a b c : Fin N₂) (tl : List (CombTri N₂)),
        combLinkArrows ((a, b, c) :: tl) u =
          (if u = a then [(b, c)]
           else if u = b then [(c, a)]
           else if u = c then [(a, b)]
           else []) ++ combLinkArrows tl u := by
      intro a b c tl
      simp only [combLinkArrows, List.filterMap_cons]
      split_ifs <;> rfl
    have hCDE_cons : ∀ (a b c : Fin N₂) (tl : List (CombTri N₂)),
        combDirEdges ((a, b, c) :: tl) = [(a, b), (b, c), (c, a)] ++ combDirEdges tl :=
      fun _ _ _ _ => rfl
    induction S with
    | nil =>
      simp [combLinkArrows, combDirEdges]
    | cons τ tl ih =>
      rcases τ with ⟨a, b, c⟩
      have hτ : a ≠ b ∧ b ≠ c ∧ c ≠ a := hDist (a, b, c) (List.mem_cons_self ..)
      rcases hτ with ⟨h12, h23, h31⟩
      rcases ih (fun σ hσ => hDist σ (List.mem_cons_of_mem _ hσ)) with ⟨ih1, ih2, ih3⟩
      rw [hCLA_cons, hCDE_cons]
      rcases eq_or_ne u a with rfl | h1
      · refine ⟨?_, ?_, ?_⟩
        · rw [List.map_append, List.filter_append, List.map_append, ih1]
          simp [h12.symm, h31]
        · rw [List.map_append, List.filter_append, List.map_append, ih2]
          simp [h12.symm, h31]
        · have hmem : u ∈ dTriFinset (u, b, c) := by simp [dTriFinset]
          have hsdiff : dTriFinset (u, b, c) \ {u} = {b, c} := by
            ext x
            simp only [dTriFinset, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl, hne⟩
              · exact absurd rfl hne
              · exact Or.inl rfl
              · exact Or.inr rfl
            · rintro (rfl | rfl)
              · exact ⟨Or.inr (Or.inl rfl), h12.symm⟩
              · exact ⟨Or.inr (Or.inr rfl), h31⟩
          rw [List.map_cons, List.filter_cons, List.map_append, ← ih3]
          simp [hmem, hsdiff]
      · rcases eq_or_ne u b with rfl | h2
        · refine ⟨?_, ?_, ?_⟩
          · rw [List.map_append, List.filter_append, List.map_append, ih1]
            simp [h1, h12, h23.symm]
          · rw [List.map_append, List.filter_append, List.map_append, ih2]
            simp [h1, h12, h23.symm]
          · have hmem : u ∈ dTriFinset (a, u, c) := by simp [dTriFinset]
            have hsdiff : dTriFinset (a, u, c) \ {u} = {c, a} := by
              ext x
              simp only [dTriFinset, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl | rfl, hne⟩
                · exact Or.inr rfl
                · exact absurd rfl hne
                · exact Or.inl rfl
              · rintro (rfl | rfl)
                · exact ⟨Or.inr (Or.inr rfl), h23.symm⟩
                · exact ⟨Or.inl rfl, h12⟩
            rw [List.map_cons, List.filter_cons, List.map_append, ← ih3]
            simp [h1, hmem, hsdiff]
        · rcases eq_or_ne u c with rfl | h3
          · refine ⟨?_, ?_, ?_⟩
            · rw [List.map_append, List.filter_append, List.map_append, ih1]
              simp [h1, h2, h1.symm, h23]
            · rw [List.map_append, List.filter_append, List.map_append, ih2]
              simp [h1, h2, h1.symm, h23]
            · have hmem : u ∈ dTriFinset (a, b, u) := by simp [dTriFinset]
              have hsdiff : dTriFinset (a, b, u) \ {u} = {a, b} := by
                ext x
                simp only [dTriFinset, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨rfl | rfl | rfl, hne⟩
                  · exact Or.inl rfl
                  · exact Or.inr rfl
                  · exact absurd rfl hne
                · rintro (rfl | rfl)
                  · exact ⟨Or.inl rfl, h1.symm⟩
                  · exact ⟨Or.inr (Or.inl rfl), h23⟩
              rw [List.map_cons, List.filter_cons, List.map_append, ← ih3]
              simp [h1, h2, hmem, hsdiff]
          · have hnmem : u ∉ dTriFinset (a, b, c) := by
              simp [dTriFinset, h1, h2, h3]
            refine ⟨?_, ?_, ?_⟩
            · rw [List.map_append, List.filter_append, List.map_append, ih1]
              simp [h1, h2, h3, h1.symm, h2.symm, h3.symm]
            · rw [List.map_append, List.filter_append, List.map_append, ih2]
              simp [h1, h2, h3, h1.symm, h2.symm, h3.symm]
            · rw [List.map_cons, List.filter_cons, List.map_append, ← ih3]
              simp [h1, h2, h3, hnmem]

  have hNodupFst : ∀ u : Fin N₂, ((combLinkArrows tris₂ u).map Prod.fst).Nodup := by
    intro u
    rw [(hLinkStruct u tris₂ hDistinct).1]
    refine (hNodupDir.filter _).map_on ?_
    intro e₁ he₁ e₂ he₂ hsnd
    have h1 : e₁.1 = u := of_decide_eq_true (List.mem_filter.mp he₁).2
    have h2 : e₂.1 = u := of_decide_eq_true (List.mem_filter.mp he₂).2
    exact Prod.ext (h1.trans h2.symm) hsnd

  have hNodupSnd : ∀ u : Fin N₂, ((combLinkArrows tris₂ u).map Prod.snd).Nodup := by
    intro u
    rw [(hLinkStruct u tris₂ hDistinct).2.1]
    refine (hNodupDir.filter _).map_on ?_
    intro e₁ he₁ e₂ he₂ hfst
    have h1 : e₁.2 = u := of_decide_eq_true (List.mem_filter.mp he₁).2
    have h2 : e₂.2 = u := of_decide_eq_true (List.mem_filter.mp he₂).2
    exact Prod.ext hfst (h1.trans h2.symm)

  have hNodupArrows : ∀ u : Fin N₂, (combLinkArrows tris₂ u).Nodup :=
    fun u => List.Nodup.of_map Prod.fst (hNodupFst u)

  have hMemFstIff : ∀ u x : Fin N₂,
      x ∈ (combLinkArrows tris₂ u).map Prod.fst ↔ (u, x) ∈ combDirEdges tris₂ := by
    intro u x
    rw [(hLinkStruct u tris₂ hDistinct).1, List.mem_map]
    constructor
    · rintro ⟨e, he, rfl⟩
      rcases List.mem_filter.mp he with ⟨he_mem, he1⟩
      have h1 : e.1 = u := of_decide_eq_true he1
      rwa [← h1]
    · intro hux
      exact ⟨(u, x), List.mem_filter.mpr ⟨hux, decide_eq_true rfl⟩, rfl⟩

  have hMemSndIff : ∀ u y : Fin N₂,
      y ∈ (combLinkArrows tris₂ u).map Prod.snd ↔ (y, u) ∈ combDirEdges tris₂ := by
    intro u y
    rw [(hLinkStruct u tris₂ hDistinct).2.1, List.mem_map]
    constructor
    · rintro ⟨e, he, rfl⟩
      rcases List.mem_filter.mp he with ⟨he_mem, he2⟩
      have h2 : e.2 = u := of_decide_eq_true he2
      rwa [← h2]
    · intro hyu
      exact ⟨(y, u), List.mem_filter.mpr ⟨hyu, decide_eq_true rfl⟩, rfl⟩

  have hArrowDir : ∀ u a b : Fin N₂,
      (a, b) ∈ combLinkArrows tris₂ u →
      (u, a) ∈ combDirEdges tris₂ ∧ (b, u) ∈ combDirEdges tris₂ := by
    intro u a b hab
    exact ⟨(hMemFstIff u a).mp (List.mem_map_of_mem hab),
           (hMemSndIff u b).mp (List.mem_map_of_mem hab)⟩

  have hArrowTriSet : ∀ u a b : Fin N₂,
      (a, b) ∈ combLinkArrows tris₂ u →
      u ≠ a ∧ a ≠ b ∧ b ≠ u ∧ ∃ τ ∈ tris₂,
        dTriFinset τ = {u, a, b} ∧
        ((u = τ.1 ∧ a = τ.2.1 ∧ b = τ.2.2) ∨
         (u = τ.2.1 ∧ a = τ.2.2 ∧ b = τ.1) ∨
         (u = τ.2.2 ∧ a = τ.1 ∧ b = τ.2.1)) := by
    intro u a b hab
    rcases List.mem_filterMap.mp hab with ⟨⟨x₁, x₂, x₃⟩, hτ, hopt⟩
    rcases hDistinct (x₁, x₂, x₃) hτ with ⟨h12, h23, h31⟩
    dsimp only at h12 h23 h31 hopt
    rcases eq_or_ne u x₁ with rfl | h1
    · simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hopt
      rcases hopt with ⟨rfl, rfl⟩
      exact ⟨h12, h23, h31, (u, x₂, x₃), hτ, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · rcases eq_or_ne u x₂ with rfl | h2
      · simp only [h1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hopt
        rcases hopt with ⟨rfl, rfl⟩
        refine ⟨h23, h31, h12, (x₁, u, x₃), hτ, ?_, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
        ext x; simp [dTriFinset]; tauto
      · rcases eq_or_ne u x₃ with rfl | h3
        · simp only [h1, h2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hopt
          rcases hopt with ⟨rfl, rfl⟩
          refine ⟨h31, h12, h23, (x₁, x₂, u), hτ, ?_, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩
          ext x; simp [dTriFinset]; tauto
        · simp [h1, h2, h3] at hopt

  have hNoTwoCycle : ∀ u a b : Fin N₂,
      (a, b) ∈ combLinkArrows tris₂ u → (b, a) ∈ combLinkArrows tris₂ u → False := by
    intro u a b hab hba
    rcases hArrowTriSet u a b hab with ⟨_, hne_ab, _, τ₁, hτ₁, hd₁, hsl₁⟩
    rcases hArrowTriSet u b a hba with ⟨_, _, _, τ₂, hτ₂, hd₂, hsl₂⟩
    have hd_eq : dTriFinset τ₁ = dTriFinset τ₂ := by
      rw [hd₁, hd₂]
      ext x; simp; tauto
    have hτ_eq : τ₁ = τ₂ := hMapInj dTriFinset tris₂ hNodupF hτ₁ hτ₂ hd_eq
    subst hτ_eq
    rcases hsl₁ with ⟨hu1, ha1, hb1⟩ | ⟨hu1, ha1, hb1⟩ | ⟨hu1, ha1, hb1⟩ <;>
    rcases hsl₂ with ⟨hu2, hb2, ha2⟩ | ⟨hu2, hb2, ha2⟩ | ⟨hu2, hb2, ha2⟩
    · exact hne_ab (ha1.trans hb2.symm)
    · exact (hDistinct τ₁ hτ₁).1 (hu1.symm.trans hu2)
    · exact (hDistinct τ₁ hτ₁).2.2.symm (hu1.symm.trans hu2)
    · exact (hDistinct τ₁ hτ₁).1.symm (hu1.symm.trans hu2)
    · exact hne_ab (ha1.trans hb2.symm)
    · exact (hDistinct τ₁ hτ₁).2.1 (hu1.symm.trans hu2)
    · exact (hDistinct τ₁ hτ₁).2.2 (hu1.symm.trans hu2)
    · exact (hDistinct τ₁ hτ₁).2.1.symm (hu1.symm.trans hu2)
    · exact hne_ab (ha1.trans hb2.symm)

  let next : Fin N₂ → Fin N₂ → Fin N₂ := fun u cur => cut2easLinkNext tris₂ u cur

  have hNextOfMem : ∀ u x y : Fin N₂,
      (x, y) ∈ combLinkArrows tris₂ u → next u x = y := by
    intro u x y hxy
    dsimp only [next, cut2easLinkNext]
    cases hfind : (combLinkArrows tris₂ u).find? (fun p => p.1 == x) with
    | none =>
      have hnone := List.find?_eq_none.mp hfind (x, y) hxy
      simp at hnone
    | some p =>
      have hp_mem : p ∈ combLinkArrows tris₂ u := List.mem_of_find?_eq_some hfind
      have hpred := List.find?_some hfind
      have hp_eq : p.1 = x := eq_of_beq hpred
      have hp_pair : p = (x, y) := hMapInj Prod.fst (combLinkArrows tris₂ u) (hNodupFst u) hp_mem hxy hp_eq
      rw [hp_pair]

  have hNextArrow : ∀ u x : Fin N₂,
      x ∈ ((combLinkArrows tris₂ u).map Prod.fst).toFinset →
      (x, next u x) ∈ combLinkArrows tris₂ u ∧
      next u x ∈ ((combLinkArrows tris₂ u).map Prod.snd).toFinset := by
    intro u x hx
    rcases List.mem_map.mp (List.mem_toFinset.mp hx) with ⟨⟨x', y⟩, hxy, hfst⟩
    dsimp only at hfst
    subst hfst
    have hnx : next u x' = y := hNextOfMem u x' y hxy
    rw [hnx]
    exact ⟨hxy, List.mem_toFinset.mpr (List.mem_map_of_mem hxy)⟩

  have hNextInjOn : ∀ u x₁ x₂ : Fin N₂,
      x₁ ∈ ((combLinkArrows tris₂ u).map Prod.fst).toFinset →
      x₂ ∈ ((combLinkArrows tris₂ u).map Prod.fst).toFinset →
      next u x₁ = next u x₂ → x₁ = x₂ := by
    intro u x₁ x₂ hx₁ hx₂ heq
    have ha₁ := (hNextArrow u x₁ hx₁).1
    have ha₂ := (hNextArrow u x₂ hx₂).1
    have hpair : (x₁, next u x₁) = (x₂, next u x₂) :=
      hMapInj Prod.snd (combLinkArrows tris₂ u) (hNodupSnd u) ha₁ ha₂ heq
    exact congrArg Prod.fst hpair

  have hConnExhaust : ∀ (u : Fin N₂) (O : Finset (Fin N₂)) (x₀ : Fin N₂),
      let S_fst := ((combLinkArrows tris₂ u).map Prod.fst).toFinset
      let S_snd := ((combLinkArrows tris₂ u).map Prod.snd).toFinset
      x₀ ∈ S_fst ∪ S_snd →
      x₀ ∈ O →
      (∀ p ∈ combLinkArrows tris₂ u, (p.1 ∈ O ↔ p.2 ∈ O)) →
      S_fst ∪ S_snd ⊆ O := by
    intro u O x₀ S_fst S_snd hx₀_lk hx₀_O hClosed
    let lkEdges := (F_std.filter (fun f => decide (u ∈ f))).map (fun f => f \ {u})
    let lkVerts := Finset.univ.filter (fun w => ∃ s ∈ lkEdges, w ∈ s)
    have hLkE : lkEdges = (combLinkArrows tris₂ u).map (fun p => ({p.1, p.2} : Finset (Fin N₂))) :=
      (hLinkStruct u tris₂ hDistinct).2.2
    have hLkV : lkVerts = S_fst ∪ S_snd := by
      ext w
      simp only [lkVerts, Finset.mem_filter, Finset.mem_univ, true_and, hLkE, List.mem_map,
        S_fst, S_snd, Finset.mem_union, List.mem_toFinset]
      constructor
      · rintro ⟨_, ⟨p, hp, rfl⟩, hw⟩
        rcases Finset.mem_insert.mp hw with rfl | hw2
        · exact Or.inl ⟨p, hp, rfl⟩
        · rw [Finset.mem_singleton.mp hw2]
          exact Or.inr ⟨p, hp, rfl⟩
      · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
        · exact ⟨{p.1, p.2}, ⟨p, hp, rfl⟩, Finset.mem_insert_self _ _⟩
        · exact ⟨{p.1, p.2}, ⟨p, hp, rfl⟩, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    have hConn := (hLinkProp u).1.2
    intro w hw
    have hx₀_v : x₀ ∈ lkVerts := hLkV.symm ▸ hx₀_lk
    have hw_v : w ∈ lkVerts := hLkV.symm ▸ hw
    have hrel := hConn x₀ hx₀_v w hw_v
    clear hw hw_v
    induction hrel with
    | refl => exact hx₀_O
    | tail _ hstep ih =>
      rcases hstep with ⟨s, hs_mem, ha_s, hb_s⟩
      rw [(hLinkStruct u tris₂ hDistinct).2.2, List.mem_map] at hs_mem
      rcases hs_mem with ⟨p, hp, rfl⟩
      have hp_iff := hClosed p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha_s hb_s
      rcases ha_s with rfl | rfl <;> rcases hb_s with rfl | rfl
      · exact ih
      · exact hp_iff.mp ih
      · exact hp_iff.mpr ih
      · exact ih

  have hBdryMem : ∀ a b : Fin N₂,
      (a, b) ∈ bdryDir →
      (a ∈ cyc₂_m ∨ a ∈ cyc₂_p) ∧ (b ∈ cyc₂_m ∨ b ∈ cyc₂_p) := by
    intro a b hab
    simp only [bdryDir, List.mem_append, List.mem_map, Prod.swap] at hab
    rcases hab with hp | ⟨⟨x, y⟩, hm, hswap⟩
    · simp only [cut2eCycleDirEdges, List.mem_map] at hp
      rcases hp with ⟨i, _, hpair⟩
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      exact ⟨Or.inr (List.getElem_mem _), Or.inr (List.getElem_mem _)⟩
    · rcases Prod.mk.inj hswap with ⟨rfl, rfl⟩
      simp only [cut2eCycleDirEdges, List.mem_map] at hm
      rcases hm with ⟨i, _, hpair⟩
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      exact ⟨Or.inl (List.getElem_mem _), Or.inl (List.getElem_mem _)⟩

  
  let usOf : Fin N₂ → List (Fin N₂) := fun u =>
    let d := (combLinkArrows tris₂ u).length
    if hp : u ∈ cyc₂_p then
      let j := List.idxOf u cyc₂_p
      let u_start := cyc₂_p[(j + 1) % cyc₂_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt (List.idxOf_lt_length_of_mem hp)))
      (List.range (d + 1)).map (fun q => (next u)^[q] u_start)
    else if hm : u ∈ cyc₂_m then
      let s := List.idxOf u cyc₂_m
      let u_start := cyc₂_m[(s + cyc₂_m.length - 1) % cyc₂_m.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt (List.idxOf_lt_length_of_mem hm)))
      (List.range (d + 1)).map (fun q => (next u)^[q] u_start)
    else
      match combLinkArrows tris₂ u with
      | [] => []
      | (u₀, _) :: _ => (List.range d).map (fun q => (next u)^[q] u₀)

  let sh : Fin N₂ → Fin N₂ → ℤ := fun u v =>
    Int.floor ((pFund u).2 - (pFund v).2 + 1 / 2)

  let shOf : (u : Fin N₂) → Fin (usOf u).length → ℤ := fun u i =>
    sh u ((usOf u)[i.val]'i.isLt)

  
  have hIntFan : ∀ u : Fin N₂, u ∉ cyc₂_m → u ∉ cyc₂_p →
      let us := usOf u
      3 ≤ us.length ∧ us.Nodup ∧ u ∉ us ∧
      (combLinkArrows tris₂ u).Perm ((List.finRange us.length).map fun i =>
        (us[i.val]'i.isLt,
         us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) := by
    intro u hum hup
    let A_u := combLinkArrows tris₂ u
    let d := A_u.length
    let S_fst := (A_u.map Prod.fst).toFinset
    let S_snd := (A_u.map Prod.snd).toFinset
    have hS_eq : S_fst = S_snd := by
      ext w
      simp only [S_fst, S_snd, List.mem_toFinset, A_u, hMemFstIff, hMemSndIff]
      constructor
      · intro huw
        have hnb : (u, w) ∉ bdryDir := fun h =>
          (hBdryMem u w h).1.elim hum hup
        exact (hSymmIff (u, w) huw).mpr hnb
      · intro hwu
        have hnb : (w, u) ∉ bdryDir := fun h =>
          (hBdryMem w u h).2.elim hum hup
        exact (hSymmIff (w, u) hwu).mpr hnb
    have hCardFst : S_fst.card = d := by
      dsimp only [S_fst, d]
      rw [List.toFinset_card_of_nodup (hNodupFst u), List.length_map]
    have hAu_ne : A_u ≠ [] := by
      have hu_univ : u ∈ surf2Verts N₂ F_std := by
        rw [hVertsUniv]; exact Finset.mem_univ u
      simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and] at hu_univ
      rcases hu_univ with ⟨f, hf, huf⟩
      have hfilt_ne : F_std.filter (fun g => decide (u ∈ g)) ≠ [] := by
        intro hnil
        have : f ∈ F_std.filter (fun g => decide (u ∈ g)) :=
          List.mem_filter.mpr ⟨hf, decide_eq_true huf⟩
        rw [hnil] at this
        simp at this
      have hmap_ne : ((F_std.filter (fun g => decide (u ∈ g))).map (fun g => g \ {u})) ≠ [] :=
        by simpa using hfilt_ne
      rw [(hLinkStruct u tris₂ hDistinct).2.2] at hmap_ne
      intro hAu0
      simp [A_u, hAu0] at hmap_ne
    have hExCons : ∃ u₀ v₀ tl, combLinkArrows tris₂ u = (u₀, v₀) :: tl := by
      cases h : combLinkArrows tris₂ u with
      | nil => exact absurd h hAu_ne
      | cons p tl => exact ⟨p.1, p.2, tl, rfl⟩
    rcases hExCons with ⟨u₀, v₀, tl, hAu_match⟩
    have hus_eq : usOf u = (List.range d).map (fun q => (next u)^[q] u₀) := by
      simp only [usOf, hup, hum, ↓reduceDIte, hAu_match, A_u, d]
    have hu₀_mem : u₀ ∈ S_fst := by
      dsimp only [S_fst, A_u]
      rw [hAu_match]
      simp
    have hIterMem : ∀ (n : ℕ) {x : Fin N₂}, x ∈ S_fst → (next u)^[n] x ∈ S_fst := by
      intro n
      induction n with
      | zero => intro x hx; exact hx
      | succ n ih =>
        intro x hx
        rw [Function.iterate_succ_apply']
        have hnx_snd : next u ((next u)^[n] x) ∈ S_snd := (hNextArrow u _ (ih hx)).2
        rwa [← hS_eq] at hnx_snd
    have hIterInj : ∀ (n : ℕ) {x₁ x₂ : Fin N₂},
        x₁ ∈ S_fst → x₂ ∈ S_fst → (next u)^[n] x₁ = (next u)^[n] x₂ → x₁ = x₂ := by
      intro n
      induction n with
      | zero => intro x₁ x₂ _ _ h; exact h
      | succ n ih =>
        intro x₁ x₂ hx₁ hx₂ heq
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at heq
        exact ih hx₁ hx₂ (hNextInjOn u _ _ (hIterMem n hx₁) (hIterMem n hx₂) heq)
    have hExPer : ∃ k : ℕ, 1 ≤ k ∧ (next u)^[k] u₀ = u₀ := by
      have hlt : S_fst.card < (Finset.range (d + 1)).card := by
        rw [hCardFst, Finset.card_range]; omega
      have hmaps : Set.MapsTo (fun q => (next u)^[q] u₀) ↑(Finset.range (d + 1)) ↑S_fst := by
        intro q _; exact hIterMem q hu₀_mem
      obtain ⟨a, _, b, _, hab_ne, hab_eq⟩ :=
        Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
      rcases lt_or_gt_of_ne hab_ne with hab | hba
      · refine ⟨b - a, by omega, ?_⟩
        have hb_split : (next u)^[b] u₀ = (next u)^[a] ((next u)^[b - a] u₀) := by
          rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hab)]
        rw [hb_split] at hab_eq
        exact (hIterInj a hu₀_mem (hIterMem (b - a) hu₀_mem) hab_eq).symm
      · refine ⟨a - b, by omega, ?_⟩
        have ha_split : (next u)^[a] u₀ = (next u)^[b] ((next u)^[a - b] u₀) := by
          rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hba)]
        rw [ha_split] at hab_eq
        exact hIterInj b (hIterMem (a - b) hu₀_mem) hu₀_mem hab_eq
    classical
    let k₀ := Nat.find hExPer
    have hk₀_spec : 1 ≤ k₀ ∧ (next u)^[k₀] u₀ = u₀ := Nat.find_spec hExPer
    have hk₀_min : ∀ m : ℕ, m < k₀ → ¬ (1 ≤ m ∧ (next u)^[m] u₀ = u₀) :=
      fun m hm => Nat.find_min hExPer hm
    let us_k := (List.range k₀).map (fun q => (next u)^[q] u₀)
    have hus_k_nodup : us_k.Nodup := by
      refine List.nodup_range.map_on ?_
      intro a ha b hb heq
      have ha_lt : a < k₀ := List.mem_range.mp ha
      have hb_lt : b < k₀ := List.mem_range.mp hb
      by_contra hne
      rcases lt_or_gt_of_ne hne with hab | hba
      · have hb_split : (next u)^[b] u₀ = (next u)^[a] ((next u)^[b - a] u₀) := by
          rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hab)]
        rw [hb_split] at heq
        have hper : (next u)^[b - a] u₀ = u₀ :=
          (hIterInj a hu₀_mem (hIterMem (b - a) hu₀_mem) heq).symm
        exact hk₀_min (b - a) (by omega) ⟨by omega, hper⟩
      · have ha_split : (next u)^[a] u₀ = (next u)^[b] ((next u)^[a - b] u₀) := by
          rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hba)]
        rw [ha_split] at heq
        have hper : (next u)^[a - b] u₀ = u₀ :=
          hIterInj b (hIterMem (a - b) hu₀_mem) hu₀_mem heq
        exact hk₀_min (a - b) (by omega) ⟨by omega, hper⟩
    let O := us_k.toFinset
    have hO_sub : O ⊆ S_fst := by
      intro w hw
      rcases List.mem_map.mp (List.mem_toFinset.mp hw) with ⟨q, _, rfl⟩
      exact hIterMem q hu₀_mem
    have hu₀_O : u₀ ∈ O := by
      dsimp only [O, us_k]
      rw [List.mem_toFinset, List.mem_map]
      exact ⟨0, List.mem_range.mpr hk₀_spec.1, rfl⟩
    have hO_closed : ∀ p ∈ A_u, (p.1 ∈ O ↔ p.2 ∈ O) := by
      intro p hp
      have hp1_fst : p.1 ∈ S_fst := List.mem_toFinset.mpr (List.mem_map_of_mem hp)
      have hp2_eq : p.2 = next u p.1 := (hNextOfMem u p.1 p.2 hp).symm
      constructor
      · intro hp1_O
        rcases List.mem_map.mp (List.mem_toFinset.mp hp1_O) with ⟨q, hq, hq_eq⟩
        have hq_lt : q < k₀ := List.mem_range.mp hq
        rw [hp2_eq, ← hq_eq, ← Function.iterate_succ_apply' (next u) q u₀]
        by_cases hq1 : q + 1 < k₀
        · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨q + 1, List.mem_range.mpr hq1, rfl⟩)
        · have hq_top : q + 1 = k₀ := by omega
          rw [Nat.succ_eq_add_one, hq_top, hk₀_spec.2]
          exact hu₀_O
      · intro hp2_O
        rw [hp2_eq] at hp2_O
        rcases List.mem_map.mp (List.mem_toFinset.mp hp2_O) with ⟨r, hr, hr_eq⟩
        have hr_lt : r < k₀ := List.mem_range.mp hr
        rcases Nat.eq_zero_or_pos r with rfl | hr_pos
        · have hk₀_pred : next u ((next u)^[k₀ - 1] u₀) = u₀ := by
            rw [← Function.iterate_succ_apply' (next u) (k₀ - 1) u₀,
                Nat.succ_eq_add_one, Nat.sub_add_cancel hk₀_spec.1, hk₀_spec.2]
          have h_eq : next u ((next u)^[k₀ - 1] u₀) = next u p.1 := hk₀_pred.trans hr_eq
          have hp1_pred : p.1 = (next u)^[k₀ - 1] u₀ :=
            (hNextInjOn u _ _ (hIterMem (k₀ - 1) hu₀_mem) hp1_fst h_eq).symm
          rw [hp1_pred]
          exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨k₀ - 1, List.mem_range.mpr (by omega), rfl⟩)
        · have hr_pred : (next u)^[r] u₀ = next u ((next u)^[r - 1] u₀) := by
            conv_lhs => rw [← Nat.sub_add_cancel hr_pos]
            exact Function.iterate_succ_apply' (next u) (r - 1) u₀
          rw [hr_pred] at hr_eq
          have hp1_pred : p.1 = (next u)^[r - 1] u₀ :=
            (hNextInjOn u _ _ (hIterMem (r - 1) hu₀_mem) hp1_fst hr_eq).symm
          rw [hp1_pred]
          exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨r - 1, List.mem_range.mpr (by omega), rfl⟩)
    have hS_sub_O : S_fst ⊆ O := by
      have hunion := hConnExhaust u O u₀ (Finset.mem_union_left _ hu₀_mem) hu₀_O hO_closed
      intro w hw
      exact hunion (Finset.mem_union_left _ hw)
    have hO_eq : O = S_fst := Finset.Subset.antisymm hO_sub hS_sub_O
    have hk₀_eq_d : k₀ = d := by
      have hc : O.card = S_fst.card := congrArg Finset.card hO_eq
      dsimp only [O, us_k] at hc
      rw [List.toFinset_card_of_nodup hus_k_nodup, List.length_map, List.length_range, hCardFst] at hc
      exact hc
    have hus_final : usOf u = us_k := by
      dsimp only [us_k]
      rw [hus_eq, hk₀_eq_d]
    have hus_len : (usOf u).length = d := by
      rw [hus_eq, List.length_map, List.length_range]
    have hus_nodup : (usOf u).Nodup := by
      rwa [hus_final]
    have hu_not_mem : u ∉ usOf u := by
      intro hu_in
      rw [hus_final, ← List.mem_toFinset] at hu_in
      have hu_fst : u ∈ S_fst := hO_sub hu_in
      have hu_arr := (hNextArrow u u hu_fst).1
      exact (hArrowTriSet u u (next u u) hu_arr).1 rfl
    have hd_ge_3 : 3 ≤ d := by
      have hd_ge_1 : 1 ≤ d := hk₀_eq_d ▸ hk₀_spec.1
      by_contra hlt3
      have h12 : d = 1 ∨ d = 2 := by omega
      rcases h12 with hd1 | hd2
      · have hper1 : next u u₀ = u₀ := by
          have := hk₀_spec.2
          rw [hk₀_eq_d, hd1] at this
          simpa using this
        have harr0 := (hNextArrow u u₀ hu₀_mem).1
        rw [hper1] at harr0
        exact (hArrowTriSet u u₀ u₀ harr0).2.1 rfl
      · have hper2 : next u (next u u₀) = u₀ := by
          have := hk₀_spec.2
          rw [hk₀_eq_d, hd2] at this
          simpa [Function.iterate_succ_apply'] using this
        have harr0 := (hNextArrow u u₀ hu₀_mem).1
        have hv_mem : next u u₀ ∈ S_fst := hIterMem 1 hu₀_mem
        have harr1 := (hNextArrow u (next u u₀) hv_mem).1
        rw [hper2] at harr1
        exact hNoTwoCycle u u₀ (next u u₀) harr0 harr1
    refine ⟨hus_len ▸ hd_ge_3, hus_nodup, hu_not_mem, ?_⟩
    refine hPermOfSub (hNodupArrows u)
      (hNodupPairRange hus_nodup (usOf u).length le_rfl _)
      (by simp [hus_len, d, A_u]) ?_
    intro pair hpair
    rcases List.mem_map.mp hpair with ⟨i, _, rfl⟩
    have hget_q : ∀ (q : ℕ) (hq : q < (usOf u).length), (usOf u)[q]'hq = (next u)^[q] u₀ := by
      intro q hq; simp [hus_eq]
    rw [hget_q i.val i.isLt, hget_q ((i.val + 1) % (usOf u).length) _]
    have hget_nxt : (next u)^[(i.val + 1) % (usOf u).length] u₀ = next u ((next u)^[i.val] u₀) := by
      by_cases hi1 : i.val + 1 < (usOf u).length
      · rw [Nat.mod_eq_of_lt hi1]
        exact Function.iterate_succ_apply' (next u) i.val u₀
      · have hi_top : i.val + 1 = (usOf u).length := by have := i.isLt; omega
        have hper_d : (next u)^[d] u₀ = u₀ := hk₀_eq_d ▸ hk₀_spec.2
        rw [hi_top, Nat.mod_self, Function.iterate_zero_apply,
            ← Function.iterate_succ_apply' (next u) i.val u₀,
            Nat.succ_eq_add_one, hi_top, hus_len, hper_d]
    rw [hget_nxt]
    exact (hNextArrow u _ (hIterMem i.val hu₀_mem)).1

  
  have hCycDirIff : ∀ (C : List (Fin N₂)), 3 ≤ C.length → C.Nodup →
      ∀ (k : ℕ) (hk : k < C.length) (w : Fin N₂),
      ((C[k]'hk, w) ∈ cut2eCycleDirEdges C ↔
        w = C[(k + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk))) ∧
      ((w, C[k]'hk) ∈ cut2eCycleDirEdges C ↔
        w = C[(k + C.length - 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk))) := by
    intro C hCLen hCNodup k hk w
    let L := C.length
    have hL_pos : 0 < L := Nat.zero_lt_of_lt hk
    constructor
    · simp only [cut2eCycleDirEdges, List.mem_map]
      constructor
      · rintro ⟨i, _, heq⟩
        rcases Prod.mk.inj heq with ⟨h1, rfl⟩
        have hik : i.val = k := hCNodup.getElem_inj_iff.mp h1
        simp [hik]
      · rintro rfl
        exact ⟨⟨k, hk⟩, List.mem_finRange _, rfl⟩
    · simp only [cut2eCycleDirEdges, List.mem_map]
      have hk_prev_succ : ((k + L - 1) % L + 1) % L = k := by
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · have hsub : 0 + L - 1 = L - 1 := by omega
          have hlt : L - 1 < L := by omega
          rw [hsub, Nat.mod_eq_of_lt hlt, Nat.sub_add_cancel (by omega : 1 ≤ L), Nat.mod_self]
        · have hsub : k + L - 1 = (k - 1) + L := by omega
          have hlt : k - 1 < L := by omega
          rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hlt, Nat.sub_add_cancel hk_pos, Nat.mod_eq_of_lt hk]
      constructor
      · rintro ⟨i, _, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, h2⟩
        have hisucc : (i.val + 1) % L = k := hCNodup.getElem_inj_iff.mp h2
        have hiprev : i.val = (k + L - 1) % L := by
          rcases Nat.eq_zero_or_pos k with rfl | hk_pos
          · have hi_top : i.val + 1 = L := by
              by_contra hne
              have hlt : i.val + 1 < L := by have := i.isLt; omega
              rw [Nat.mod_eq_of_lt hlt] at hisucc
              omega
            have hsub : 0 + L - 1 = L - 1 := by omega
            rw [hsub, Nat.mod_eq_of_lt (by omega : L - 1 < L)]
            omega
          · have hi_lt : i.val + 1 < L := by
              by_contra hge
              have hi_top : i.val + 1 = L := by have := i.isLt; omega
              rw [hi_top, Nat.mod_self] at hisucc
              omega
            rw [Nat.mod_eq_of_lt hi_lt] at hisucc
            have hsub : k + L - 1 = (k - 1) + L := by omega
            rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : k - 1 < L)]
            omega
        simp [L, hiprev]
      · rintro rfl
        let i_prev : Fin L := ⟨(k + L - 1) % L, Nat.mod_lt _ hL_pos⟩
        refine ⟨i_prev, List.mem_finRange _, Prod.ext rfl ?_⟩
        dsimp only [i_prev]
        congr 1

  
  have hBdryPathGen : ∀ (u u_start u_end : Fin N₂),
      (u, u_start) ∈ combDirEdges tris₂ →
      (u_start, u) ∉ combDirEdges tris₂ →
      (u_end, u) ∈ combDirEdges tris₂ →
      (u, u_end) ∉ combDirEdges tris₂ →
      (∀ w : Fin N₂, w ≠ u_end → (w, u) ∈ combDirEdges tris₂ → (u, w) ∈ combDirEdges tris₂) →
      let d := (combLinkArrows tris₂ u).length
      let us := (List.range (d + 1)).map (fun q => (next u)^[q] u_start)
      2 ≤ us.length ∧ us.Nodup ∧ u ∉ us ∧
      (∀ h0 : 0 < us.length, us[0]'h0 = u_start) ∧
      (∀ hL : us.length - 1 < us.length, us[us.length - 1]'hL = u_end) ∧
      (combLinkArrows tris₂ u).Perm ((List.finRange (us.length - 1)).map fun i =>
        (us[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)),
         us[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt))) := by
    intro u u_start u_end h_ust_in h_ust_out h_uend_in h_uend_out h_back
    let A_u := combLinkArrows tris₂ u
    let d := A_u.length
    let S_fst := (A_u.map Prod.fst).toFinset
    let S_snd := (A_u.map Prod.snd).toFinset
    have hCardFst : S_fst.card = d := by
      dsimp only [S_fst, d]
      rw [List.toFinset_card_of_nodup (hNodupFst u), List.length_map]
    have hust_fst : u_start ∈ S_fst :=
      List.mem_toFinset.mpr ((hMemFstIff u u_start).mpr h_ust_in)
    have hust_not_snd : u_start ∉ S_snd := fun h =>
      h_ust_out ((hMemSndIff u u_start).mp (List.mem_toFinset.mp h))
    have huend_snd : u_end ∈ S_snd :=
      List.mem_toFinset.mpr ((hMemSndIff u u_end).mpr h_uend_in)
    have huend_not_fst : u_end ∉ S_fst := fun h =>
      h_uend_out ((hMemFstIff u u_end).mp (List.mem_toFinset.mp h))
    have hd_ge_1 : 1 ≤ d := by
      rw [← hCardFst]
      exact Finset.card_pos.mpr ⟨u_start, hust_fst⟩
    have hSndDiff : ∀ w ∈ S_snd, w ∉ S_fst → w = u_end := by
      intro w hw_snd hw_nfst
      by_contra hne
      have hwu : (w, u) ∈ combDirEdges tris₂ := (hMemSndIff u w).mp (List.mem_toFinset.mp hw_snd)
      have huw : (u, w) ∈ combDirEdges tris₂ := h_back w hne hwu
      exact hw_nfst (List.mem_toFinset.mpr ((hMemFstIff u w).mpr huw))
    have hUnionEq : S_fst ∪ S_snd = insert u_end S_fst := by
      ext w
      simp only [Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro (hf | hs)
        · exact Or.inr hf
        · by_cases hf : w ∈ S_fst
          · exact Or.inr hf
          · exact Or.inl (hSndDiff w hs hf)
      · rintro (rfl | hf)
        · exact Or.inr huend_snd
        · exact Or.inl hf
    have hCardUnion : (S_fst ∪ S_snd).card = d + 1 := by
      rw [hUnionEq, Finset.card_insert_of_notMem huend_not_fst, hCardFst]
    have hNoRepeat : ∀ (a b m : ℕ),
        (∀ r < m, (next u)^[r] u_start ∈ S_fst) →
        a < b → b ≤ m → (next u)^[a] u_start ≠ (next u)^[b] u_start := by
      intro a
      induction a with
      | zero =>
        intro b m hstay hab hbm heq
        have hb_pred : b - 1 < m := by omega
        have hx_fst : (next u)^[b - 1] u_start ∈ S_fst := hstay (b - 1) hb_pred
        have hb_eq : (next u)^[b] u_start = next u ((next u)^[b - 1] u_start) := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ b)]
          exact Function.iterate_succ_apply' (next u) (b - 1) u_start
        have hx_snd : (next u)^[b] u_start ∈ S_snd := by
          rw [hb_eq]; exact (hNextArrow u _ hx_fst).2
        simp only [Function.iterate_zero, id_eq] at heq
        rw [← heq] at hx_snd
        exact hust_not_snd hx_snd
      | succ a ih =>
        intro b m hstay hab hbm heq
        have hb_pos : 1 ≤ b := by omega
        have hb_split : b = (b - 1) + 1 := by omega
        rw [hb_split, Function.iterate_succ_apply', Function.iterate_succ_apply'] at heq
        have ha_fst : (next u)^[a] u_start ∈ S_fst := hstay a (by omega)
        have hb_fst : (next u)^[b - 1] u_start ∈ S_fst := hstay (b - 1) (by omega)
        have hinj := hNextInjOn u _ _ ha_fst hb_fst heq
        exact ih (b - 1) m hstay (by omega) (by omega) hinj
    have hExExit : ∃ k : ℕ, (next u)^[k] u_start ∉ S_fst := by
      by_contra hno
      have hAll : ∀ k : ℕ, (next u)^[k] u_start ∈ S_fst :=
        fun k => Classical.not_not.mp (not_exists.mp hno k)
      let L_bad := (List.range (d + 1)).map (fun r => (next u)^[r] u_start)
      have hL_nodup : L_bad.Nodup := by
        refine List.nodup_range.map_on ?_
        intro a ha b hb heq
        have ha_lt := List.mem_range.mp ha
        have hb_lt := List.mem_range.mp hb
        by_contra hne
        rcases lt_or_gt_of_ne hne with hab | hba
        · exact hNoRepeat a b (d + 1) (fun r _ => hAll r) hab (by omega) heq
        · exact hNoRepeat b a (d + 1) (fun r _ => hAll r) hba (by omega) heq.symm
      have hL_sub : L_bad.toFinset ⊆ S_fst := by
        intro w hw
        rcases List.mem_map.mp (List.mem_toFinset.mp hw) with ⟨r, _, rfl⟩
        exact hAll r
      have hcard_le : L_bad.toFinset.card ≤ S_fst.card := Finset.card_le_card hL_sub
      rw [List.toFinset_card_of_nodup hL_nodup, hCardFst] at hcard_le
      simp only [L_bad, List.length_map, List.length_range] at hcard_le
      omega
    classical
    let k₀ := Nat.find hExExit
    have hk₀_out : (next u)^[k₀] u_start ∉ S_fst := Nat.find_spec hExExit
    have hk₀_in : ∀ r < k₀, (next u)^[r] u_start ∈ S_fst := by
      intro r hr
      by_contra hnout
      exact Nat.find_min hExExit hr hnout
    have hk₀_ge_1 : 1 ≤ k₀ := by
      by_contra hlt1
      have hk0 : k₀ = 0 := by omega
      rw [hk0] at hk₀_out
      exact hk₀_out hust_fst
    have hk₀_end : (next u)^[k₀] u_start = u_end := by
      have hpred_fst : (next u)^[k₀ - 1] u_start ∈ S_fst := hk₀_in (k₀ - 1) (by omega)
      have hk_step : (next u)^[k₀] u_start = next u ((next u)^[k₀ - 1] u_start) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk₀_ge_1]
        exact Function.iterate_succ_apply' (next u) (k₀ - 1) u_start
      have hk_snd : (next u)^[k₀] u_start ∈ S_snd := by
        rw [hk_step]; exact (hNextArrow u _ hpred_fst).2
      exact hSndDiff _ hk_snd hk₀_out
    let us_k := (List.range (k₀ + 1)).map (fun q => (next u)^[q] u_start)
    have hus_k_nodup : us_k.Nodup := by
      refine List.nodup_range.map_on ?_
      intro a ha b hb heq
      have ha_lt := List.mem_range.mp ha
      have hb_lt := List.mem_range.mp hb
      by_contra hne
      rcases lt_or_gt_of_ne hne with hab | hba
      · exact hNoRepeat a b k₀ hk₀_in hab (by omega) heq
      · exact hNoRepeat b a k₀ hk₀_in hba (by omega) heq.symm
    let O := us_k.toFinset
    have hO_sub : O ⊆ S_fst ∪ S_snd := by
      intro w hw
      rcases List.mem_map.mp (List.mem_toFinset.mp hw) with ⟨q, hq, rfl⟩
      have hq_le : q ≤ k₀ := Nat.lt_succ_iff.mp (List.mem_range.mp hq)
      rcases eq_or_lt_of_le hq_le with rfl | hq_lt
      · rw [hk₀_end]; exact Finset.mem_union_right _ huend_snd
      · exact Finset.mem_union_left _ (hk₀_in q hq_lt)
    have hust_O : u_start ∈ O := by
      dsimp only [O, us_k]
      rw [List.mem_toFinset, List.mem_map]
      exact ⟨0, List.mem_range.mpr (by omega), rfl⟩
    have hO_closed : ∀ p ∈ A_u, (p.1 ∈ O ↔ p.2 ∈ O) := by
      intro p hp
      have hp1_fst : p.1 ∈ S_fst := List.mem_toFinset.mpr (List.mem_map_of_mem hp)
      have hp2_snd : p.2 ∈ S_snd := List.mem_toFinset.mpr (List.mem_map_of_mem hp)
      have hp2_eq : p.2 = next u p.1 := (hNextOfMem u p.1 p.2 hp).symm
      constructor
      · intro hp1_O
        rcases List.mem_map.mp (List.mem_toFinset.mp hp1_O) with ⟨q, hq, hq_eq⟩
        have hq_le : q ≤ k₀ := Nat.lt_succ_iff.mp (List.mem_range.mp hq)
        have hq_ne : q ≠ k₀ := by
          intro hqk
          rw [hqk] at hq_eq
          rw [← hq_eq] at hp1_fst
          exact hk₀_out hp1_fst
        have hq_lt : q < k₀ := Nat.lt_of_le_of_ne hq_le hq_ne
        rw [hp2_eq, ← hq_eq, ← Function.iterate_succ_apply' (next u) q u_start]
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨q + 1, List.mem_range.mpr (by omega), rfl⟩)
      · intro hp2_O
        rcases List.mem_map.mp (List.mem_toFinset.mp hp2_O) with ⟨r, hr, hr_eq⟩
        have hr_le : r ≤ k₀ := Nat.lt_succ_iff.mp (List.mem_range.mp hr)
        have hr_ne0 : r ≠ 0 := by
          intro hr0
          rw [hr0] at hr_eq
          simp only [Function.iterate_zero, id_eq] at hr_eq
          rw [← hr_eq] at hp2_snd
          exact hust_not_snd hp2_snd
        have hr_pos : 1 ≤ r := by omega
        have hr_pred_lt : r - 1 < k₀ := by omega
        have hr_step : (next u)^[r] u_start = next u ((next u)^[r - 1] u_start) := by
          conv_lhs => rw [← Nat.sub_add_cancel hr_pos]
          exact Function.iterate_succ_apply' (next u) (r - 1) u_start
        rw [hp2_eq, hr_step] at hr_eq
        have hp1_pred : p.1 = (next u)^[r - 1] u_start :=
          (hNextInjOn u _ _ (hk₀_in (r - 1) hr_pred_lt) hp1_fst hr_eq).symm
        rw [hp1_pred]
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨r - 1, List.mem_range.mpr (by omega), rfl⟩)
    have hUnion_sub_O : S_fst ∪ S_snd ⊆ O :=
      hConnExhaust u O u_start (Finset.mem_union_left _ hust_fst) hust_O hO_closed
    have hO_eq : O = S_fst ∪ S_snd := Finset.Subset.antisymm hO_sub hUnion_sub_O
    have hk₀_eq_d : k₀ = d := by
      have hc : O.card = (S_fst ∪ S_snd).card := congrArg Finset.card hO_eq
      dsimp only [O, us_k] at hc
      rw [List.toFinset_card_of_nodup hus_k_nodup, List.length_map, List.length_range, hCardUnion] at hc
      omega
    have hu_not_mem : u ∉ us_k := by
      intro hu_in
      have hu_lk : u ∈ S_fst ∪ S_snd := hO_sub (List.mem_toFinset.mpr hu_in)
      rcases Finset.mem_union.mp hu_lk with hu_fst | hu_snd
      · exact (hArrowTriSet u u (next u u) (hNextArrow u u hu_fst).1).1 rfl
      · rcases List.mem_map.mp (List.mem_toFinset.mp hu_snd) with ⟨⟨a, b⟩, hab, hsnd⟩
        dsimp only at hsnd
        subst b
        exact (hArrowTriSet u a u hab).2.2.1 rfl
    have h_len_eq : (combLinkArrows tris₂ u).length = k₀ := hk₀_eq_d.symm
    dsimp only
    rw [h_len_eq]
    change 2 ≤ us_k.length ∧ us_k.Nodup ∧ u ∉ us_k ∧
      (∀ h0 : 0 < us_k.length, us_k[0]'h0 = u_start) ∧
      (∀ hL : us_k.length - 1 < us_k.length, us_k[us_k.length - 1]'hL = u_end) ∧
      (combLinkArrows tris₂ u).Perm ((List.finRange (us_k.length - 1)).map fun i =>
        (us_k[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)),
         us_k[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt)))
    have hus_len : us_k.length = k₀ + 1 := by simp only [us_k, List.length_map, List.length_range]
    have hget_us_k : ∀ (q : ℕ) (hq : q < us_k.length), us_k[q]'hq = (next u)^[q] u_start := by
      intro q hq
      simp only [us_k, List.getElem_map, List.getElem_range]
    refine ⟨by omega, hus_k_nodup, hu_not_mem, ?_, ?_, ?_⟩
    · intro h0
      rw [hget_us_k 0 h0]
      rfl
    · intro hL
      rw [hget_us_k (us_k.length - 1) hL]
      have hsub : us_k.length - 1 = k₀ := by omega
      rw [hsub, hk₀_end]
    · refine hPermOfSub (hNodupArrows u)
        (hNodupPairRange hus_k_nodup (us_k.length - 1) (Nat.sub_le _ _) _)
        (by rw [List.length_map, List.length_finRange, hus_len, h_len_eq]; omega) ?_
      intro pair hpair
      rcases List.mem_map.mp hpair with ⟨i, _, rfl⟩
      have hi_lt : i.val < k₀ := by have := i.isLt; omega
      have h1 : us_k[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)) = (next u)^[i.val] u_start :=
        hget_us_k i.val _
      have h2 : us_k[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt) = next u ((next u)^[i.val] u_start) :=
        (hget_us_k (i.val + 1) _).trans (Function.iterate_succ_apply' (next u) i.val u_start)
      rw [h1, h2]
      exact (hNextArrow u _ (hk₀_in i.val hi_lt)).1

  
  have hBdryFan : ∀ u : Fin N₂, (u ∈ cyc₂_m ∨ u ∈ cyc₂_p) →
      let us := usOf u
      2 ≤ us.length ∧ us.Nodup ∧ u ∉ us ∧
      (∀ h0 : 0 < us.length, (u, us[0]'h0) ∈ bdryDir) ∧
      (∀ hL : us.length - 1 < us.length, (us[us.length - 1]'hL, u) ∈ bdryDir) ∧
      (combLinkArrows tris₂ u).Perm ((List.finRange (us.length - 1)).map fun i =>
        (us[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)),
         us[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt))) := by
    intro u hu
    by_cases hp : u ∈ cyc₂_p
    · have hum_not : u ∉ cyc₂_m := fun hm => hDisjMP u hm hp
      let j := List.idxOf u cyc₂_p
      have hj : j < cyc₂_p.length := List.idxOf_lt_length_of_mem hp
      have hj_eq : cyc₂_p[j]'hj = u := List.getElem_idxOf hj
      let u_start := cyc₂_p[(j + 1) % cyc₂_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hj))
      let u_end := cyc₂_p[(j + cyc₂_p.length - 1) % cyc₂_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hj))
      have hOutIff : ∀ w : Fin N₂, (u, w) ∈ bdryDir ↔ w = u_start := by
        intro w
        simp only [bdryDir, List.mem_append]
        constructor
        · rintro (hp_e | hm_e)
          · rw [← hj_eq] at hp_e
            exact ((hCycDirIff cyc₂_p hLenP hNodupP j hj w).1).mp hp_e
          · exfalso
            simp only [List.mem_map, Prod.swap] at hm_e
            rcases hm_e with ⟨⟨a, b⟩, hab, hsw⟩
            rcases Prod.mk.inj hsw with ⟨rfl, rfl⟩
            simp only [cut2eCycleDirEdges, List.mem_map] at hab
            rcases hab with ⟨idx, _, hpair⟩
            rcases Prod.mk.inj hpair with ⟨_, rfl⟩
            exact hum_not (List.getElem_mem _)
        · rintro rfl
          left
          rw [← hj_eq]
          exact ((hCycDirIff cyc₂_p hLenP hNodupP j hj u_start).1).mpr rfl
      have hInIff : ∀ w : Fin N₂, (w, u) ∈ bdryDir ↔ w = u_end := by
        intro w
        simp only [bdryDir, List.mem_append]
        constructor
        · rintro (hp_e | hm_e)
          · rw [← hj_eq] at hp_e
            exact ((hCycDirIff cyc₂_p hLenP hNodupP j hj w).2).mp hp_e
          · exfalso
            simp only [List.mem_map, Prod.swap] at hm_e
            rcases hm_e with ⟨⟨a, b⟩, hab, hsw⟩
            rcases Prod.mk.inj hsw with ⟨rfl, rfl⟩
            simp only [cut2eCycleDirEdges, List.mem_map] at hab
            rcases hab with ⟨idx, _, hpair⟩
            rcases Prod.mk.inj hpair with ⟨rfl, _⟩
            exact hum_not (List.getElem_mem _)
        · rintro rfl
          left
          rw [← hj_eq]
          exact ((hCycDirIff cyc₂_p hLenP hNodupP j hj u_end).2).mpr rfl
      have hust_bdry : (u, u_start) ∈ bdryDir := (hOutIff u_start).mpr rfl
      have huend_bdry : (u_end, u) ∈ bdryDir := (hInIff u_end).mpr rfl
      obtain ⟨h1, h2⟩ := hBdryIn (u, u_start) hust_bdry
      obtain ⟨h3, h4⟩ := hBdryIn (u_end, u) huend_bdry
      have h5 : ∀ w : Fin N₂, w ≠ u_end → (w, u) ∈ combDirEdges tris₂ → (u, w) ∈ combDirEdges tris₂ := by
        intro w hw hwu
        exact (hSymmIff (w, u) hwu).mpr (fun hb => hw ((hInIff w).mp hb))
      have hus_def : usOf u = (List.range ((combLinkArrows tris₂ u).length + 1)).map
          (fun q => (next u)^[q] u_start) := by
        simp only [usOf, hp, ↓reduceDIte]; rfl
      obtain ⟨hlen, hnodup, hnotu, he0, heL, hperm⟩ := hBdryPathGen u u_start u_end h1 h2 h3 h4 h5
      rw [← hus_def] at hlen hnodup hnotu he0 heL hperm
      exact ⟨hlen, hnodup, hnotu,
        fun h0 => (he0 h0).symm ▸ hust_bdry,
        fun hL => (heL hL).symm ▸ huend_bdry,
        hperm⟩
    · have hm : u ∈ cyc₂_m := hu.resolve_right hp
      let s := List.idxOf u cyc₂_m
      have hs : s < cyc₂_m.length := List.idxOf_lt_length_of_mem hm
      have hs_eq : cyc₂_m[s]'hs = u := List.getElem_idxOf hs
      let u_start := cyc₂_m[(s + cyc₂_m.length - 1) % cyc₂_m.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hs))
      let u_end := cyc₂_m[(s + 1) % cyc₂_m.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hs))
      have hOutIff : ∀ w : Fin N₂, (u, w) ∈ bdryDir ↔ w = u_start := by
        intro w
        simp only [bdryDir, List.mem_append]
        constructor
        · rintro (hp_e | hm_e)
          · exfalso
            simp only [cut2eCycleDirEdges, List.mem_map] at hp_e
            rcases hp_e with ⟨idx, _, hpair⟩
            rcases Prod.mk.inj hpair with ⟨rfl, _⟩
            exact hp (List.getElem_mem _)
          · rw [List.mem_map] at hm_e
            rcases hm_e with ⟨⟨a, b⟩, hab, hsw⟩
            change (b, a) = (u, w) at hsw
            rcases Prod.mk.inj hsw with ⟨hb, ha⟩
            subst hb; subst ha
            rw [← hs_eq] at hab
            exact ((hCycDirIff cyc₂_m hLenM hNodupM s hs a).2).mp hab
        · rintro rfl
          right
          simp only [List.mem_map, Prod.swap]
          refine ⟨(u_start, u), ?_, rfl⟩
          rw [← hs_eq]
          exact ((hCycDirIff cyc₂_m hLenM hNodupM s hs u_start).2).mpr rfl
      have hInIff : ∀ w : Fin N₂, (w, u) ∈ bdryDir ↔ w = u_end := by
        intro w
        simp only [bdryDir, List.mem_append]
        constructor
        · rintro (hp_e | hm_e)
          · exfalso
            simp only [cut2eCycleDirEdges, List.mem_map] at hp_e
            rcases hp_e with ⟨idx, _, hpair⟩
            rcases Prod.mk.inj hpair with ⟨_, rfl⟩
            exact hp (List.getElem_mem _)
          · rw [List.mem_map] at hm_e
            rcases hm_e with ⟨⟨a, b⟩, hab, hsw⟩
            change (b, a) = (w, u) at hsw
            rcases Prod.mk.inj hsw with ⟨hb, ha⟩
            subst hb; subst ha
            rw [← hs_eq] at hab
            exact ((hCycDirIff cyc₂_m hLenM hNodupM s hs b).1).mp hab
        · rintro rfl
          right
          simp only [List.mem_map, Prod.swap]
          refine ⟨(u, u_end), ?_, rfl⟩
          rw [← hs_eq]
          exact ((hCycDirIff cyc₂_m hLenM hNodupM s hs u_end).1).mpr rfl
      have hust_bdry : (u, u_start) ∈ bdryDir := (hOutIff u_start).mpr rfl
      have huend_bdry : (u_end, u) ∈ bdryDir := (hInIff u_end).mpr rfl
      obtain ⟨h1, h2⟩ := hBdryIn (u, u_start) hust_bdry
      obtain ⟨h3, h4⟩ := hBdryIn (u_end, u) huend_bdry
      have h5 : ∀ w : Fin N₂, w ≠ u_end → (w, u) ∈ combDirEdges tris₂ → (u, w) ∈ combDirEdges tris₂ := by
        intro w hw hwu
        exact (hSymmIff (w, u) hwu).mpr (fun hb => hw ((hInIff w).mp hb))
      have hus_def : usOf u = (List.range ((combLinkArrows tris₂ u).length + 1)).map
          (fun q => (next u)^[q] u_start) := by
        simp only [usOf, hp, hm, ↓reduceDIte]; rfl
      obtain ⟨hlen, hnodup, hnotu, he0, heL, hperm⟩ := hBdryPathGen u u_start u_end h1 h2 h3 h4 h5
      rw [← hus_def] at hlen hnodup hnotu he0 heL hperm
      exact ⟨hlen, hnodup, hnotu,
        fun h0 => (he0 h0).symm ▸ hust_bdry,
        fun hL => (heL hL).symm ▸ huend_bdry,
        hperm⟩

  
  have hLiftInj : ∀ u₁ u₂ : Fin N₂, ∀ k₁ k₂ : ℤ,
      cut2eAddZ1 (pFund u₁) k₁ = cut2eAddZ1 (pFund u₂) k₂ → u₁ = u₂ ∧ k₁ = k₂ := by
    intro u₁ u₂ k₁ k₂ heq
    rcases Prod.mk.inj heq with ⟨hx, hz⟩
    obtain ⟨_, _, h1_lo, h1_hi⟩ := hpFundBounds u₁
    obtain ⟨_, _, h2_lo, h2_hi⟩ := hpFundBounds u₂
    have hk_lo_r : (-1 : ℝ) < ((k₂ - k₁ : ℤ) : ℝ) := by
      push_cast; linarith
    have hk_hi_r : ((k₂ - k₁ : ℤ) : ℝ) < (1 : ℝ) := by
      push_cast; linarith
    have hk_lo : (-1 : ℤ) < k₂ - k₁ := by exact_mod_cast hk_lo_r
    have hk_hi : k₂ - k₁ < (1 : ℤ) := by exact_mod_cast hk_hi_r
    have hk_eq : k₁ = k₂ := by omega
    subst hk_eq
    have hz_eq : (pFund u₁).2 = (pFund u₂).2 := by linarith
    exact ⟨hpFundInj (Prod.ext hx hz_eq), rfl⟩

  
  have hFloorShift : ∀ (a b : Fin N₂) (δ : ℤ),
      |(cut2eAddZ1 (pFund b) δ - pFund a).2| < 1 / 3 →
      sh a b = δ ∧ sh b a = -δ := by
    intro a b δ hdz
    have hdz' : |(pFund b).2 + (δ : ℝ) - (pFund a).2| < 1 / 3 := by
      simpa [cut2eAddZ1] using hdz
    rcases abs_lt.mp hdz' with ⟨hlo, hhi⟩
    constructor
    · dsimp only [sh]
      rw [Int.floor_eq_iff]
      exact ⟨by linarith, by linarith⟩
    · dsimp only [sh]
      rw [Int.floor_eq_iff]
      push_cast
      exact ⟨by linarith, by linarith⟩

  have hSetPerm1 : ∀ {α : Type} (A B C : α), ({C, A, B} : Set α) = {A, B, C} := by
    intro α A B C
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨by rintro (h | h | h); exact Or.inr (Or.inr h); exact Or.inl h; exact Or.inr (Or.inl h),
           by rintro (h | h | h); exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inl h⟩

  have hSetPerm2 : ∀ {α : Type} (A B C : α), ({B, C, A} : Set α) = {A, B, C} := by
    intro α A B C
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨by rintro (h | h | h); exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inl h,
           by rintro (h | h | h); exact Or.inr (Or.inr h); exact Or.inl h; exact Or.inr (Or.inl h)⟩

  
  have hArrowLift : ∀ u v w : Fin N₂,
      (v, w) ∈ combLinkArrows tris₂ u →
      let B := cut2eAddZ1 (pFund v) (sh u v)
      let C := cut2eAddZ1 (pFund w) (sh u w)
      (|(B - pFund u).1| < 1 / 8 ∧ |(B - pFund u).2| < 1 / 3 ∧
        sh v u = -sh u v ∧ (w, u) ∈ combLinkArrows tris₂ v) ∧
      (|(C - pFund u).1| < 1 / 8 ∧ |(C - pFund u).2| < 1 / 3 ∧
        sh w u = -sh u w ∧ (u, v) ∈ combLinkArrows tris₂ w) ∧
      0 < det2D (B - pFund u) (C - pFund u) ∧
      ∃ τ ∈ tris₂, ∃ k : ℤ,
        (u, v, w) ∈ [(τ.1, τ.2.1, τ.2.2), (τ.2.1, τ.2.2, τ.1), (τ.2.2, τ.1, τ.2.1)] ∧
        tri2Verts (cut2eLiftTri2D pFund sh₁ sh₂ τ k) = {pFund u, B, C} := by
    intro u v w hvw
    rcases hArrowTriSet u v w hvw with ⟨_, _, _, τ, hτ, _, hsl⟩
    rcases hDistinct τ hτ with ⟨h12, h23, h31⟩
    have hgeom := hTriGeom τ hτ
    dsimp only at hgeom
    rcases hgeom with ⟨hdx1, hdz1, hdx2, hdz2, hdx12, hdz12, hdet⟩
    let T₀ := cut2eLiftTri2D pFund sh₁ sh₂ τ 0
    suffices hRaw : ∃ (δ_B δ_C k : ℤ),
        let B₀ := cut2eAddZ1 (pFund v) δ_B
        let C₀ := cut2eAddZ1 (pFund w) δ_C
        |(B₀ - pFund u).1| < 1 / 8 ∧ |(B₀ - pFund u).2| < 1 / 3 ∧
        |(C₀ - pFund u).1| < 1 / 8 ∧ |(C₀ - pFund u).2| < 1 / 3 ∧
        (w, u) ∈ combLinkArrows tris₂ v ∧ (u, v) ∈ combLinkArrows tris₂ w ∧
        0 < det2D (B₀ - pFund u) (C₀ - pFund u) ∧
        (u, v, w) ∈ [(τ.1, τ.2.1, τ.2.2), (τ.2.1, τ.2.2, τ.1), (τ.2.2, τ.1, τ.2.1)] ∧
        tri2Verts (cut2eLiftTri2D pFund sh₁ sh₂ τ k) = {pFund u, B₀, C₀} by
      rcases hRaw with ⟨δ_B, δ_C, k, hbx, hbz, hcx, hcz, hwv, huv, hdet0, hmem3, hverts⟩
      obtain ⟨hshB, hshB_inv⟩ := hFloorShift u v δ_B hbz
      obtain ⟨hshC, hshC_inv⟩ := hFloorShift u w δ_C hcz
      dsimp only
      rw [hshB, hshC]
      exact ⟨⟨hbx, hbz, hshB_inv, hwv⟩, ⟨hcx, hcz, hshC_inv, huv⟩,
        hdet0, τ, hτ, k, hmem3, hverts⟩
    rcases hsl with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · refine ⟨sh₁ τ, sh₂ τ, 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp, ?_⟩
      · simpa [cut2eLiftTri2D, cut2eAddZ1] using hdx1
      · simpa [cut2eLiftTri2D, cut2eAddZ1] using hdz1
      · simpa [cut2eLiftTri2D, cut2eAddZ1] using hdx2
      · simpa [cut2eLiftTri2D, cut2eAddZ1] using hdz2
      · exact List.mem_filterMap.mpr ⟨τ, hτ, by simp [h12.symm]⟩
      · exact List.mem_filterMap.mpr ⟨τ, hτ, by simp [h31, h23.symm]⟩
      · simpa [cut2eLiftTri2D, cut2eAddZ1] using hdet
      · ext x; simp [tri2Verts, cut2eLiftTri2D, cut2eAddZ1]
    · refine ⟨sh₂ τ - sh₁ τ, -sh₁ τ, -sh₁ τ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp, ?_⟩
      · have heq : (cut2eAddZ1 (pFund τ.2.2) (sh₂ τ - sh₁ τ) - pFund τ.2.1).1 =
            (T₀.2.2 - T₀.2.1).1 := by
          simp [T₀, cut2eLiftTri2D, cut2eAddZ1]
        rw [heq]; exact hdx12
      · have heq : (cut2eAddZ1 (pFund τ.2.2) (sh₂ τ - sh₁ τ) - pFund τ.2.1).2 =
            (T₀.2.2 - T₀.2.1).2 := by
          simp [T₀, cut2eLiftTri2D, cut2eAddZ1]; ring
        rw [heq]; exact hdz12
      · have heq : (cut2eAddZ1 (pFund τ.1) (-sh₁ τ) - pFund τ.2.1).1 =
            -(T₀.2.1 - T₀.1).1 := by
          simp [T₀, cut2eLiftTri2D, cut2eAddZ1]
        rw [heq, abs_neg]; exact hdx1
      · have heq : (cut2eAddZ1 (pFund τ.1) (-sh₁ τ) - pFund τ.2.1).2 =
            -(T₀.2.1 - T₀.1).2 := by
          simp [T₀, cut2eLiftTri2D, cut2eAddZ1]; ring
        rw [heq, abs_neg]; exact hdz1
      · exact List.mem_filterMap.mpr ⟨τ, hτ, by simp [h31, h23.symm]⟩
      · exact List.mem_filterMap.mpr ⟨τ, hτ, by simp⟩
      · have hdet_eq : det2D (cut2eAddZ1 (pFund τ.2.2) (sh₂ τ - sh₁ τ) - pFund τ.2.1)
            (cut2eAddZ1 (pFund τ.1) (-sh₁ τ) - pFund τ.2.1) =
            det2D (T₀.2.1 - T₀.1) (T₀.2.2 - T₀.1) := by
          simp [T₀, det2D, cut2eLiftTri2D, cut2eAddZ1]; ring
        rw [hdet_eq]; exact hdet
      · have hv1 : cut2eAddZ1 (pFund τ.2.1) (sh₁ τ + -sh₁ τ) = pFund τ.2.1 := by
          ext <;> simp [cut2eAddZ1]
        have hv2 : cut2eAddZ1 (pFund τ.2.2) (sh₂ τ + -sh₁ τ) =
            cut2eAddZ1 (pFund τ.2.2) (sh₂ τ - sh₁ τ) := by
          ext <;> simp [cut2eAddZ1]; ring
        dsimp only [tri2Verts, cut2eLiftTri2D]
        rw [hv1, hv2]
        exact hSetPerm1 _ _ _
    · refine ⟨-sh₂ τ, sh₁ τ - sh₂ τ, -sh₂ τ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp, ?_⟩
      · have heq : (cut2eAddZ1 (pFund τ.1) (-sh₂ τ) - pFund τ.2.2).1 =
            -(T₀.2.2 - T₀.1).1 := by
          simp [T₀, cut2eLiftTri2D, cut2eAddZ1]
        rw [heq, abs_neg]; exact hdx2
      · have heq : (cut2eAddZ1 (pFund τ.1) (-sh₂ τ) - pFund τ.2.2).2 =
            -(T₀.2.2 - T₀.1).2 := by
          simp [T₀, cut2eLiftTri2D, cut2eAddZ1]; ring
        rw [heq, abs_neg]; exact hdz2
      · have heq : (cut2eAddZ1 (pFund τ.2.1) (sh₁ τ - sh₂ τ) - pFund τ.2.2).1 =
            -(T₀.2.2 - T₀.2.1).1 := by
          simp [T₀, cut2eLiftTri2D, cut2eAddZ1]
        rw [heq, abs_neg]; exact hdx12
      · have heq : (cut2eAddZ1 (pFund τ.2.1) (sh₁ τ - sh₂ τ) - pFund τ.2.2).2 =
            -(T₀.2.2 - T₀.2.1).2 := by
          simp [T₀, cut2eLiftTri2D, cut2eAddZ1]; ring
        rw [heq, abs_neg]; exact hdz12
      · exact List.mem_filterMap.mpr ⟨τ, hτ, by simp⟩
      · exact List.mem_filterMap.mpr ⟨τ, hτ, by simp [h12.symm]⟩
      · have hdet_eq : det2D (cut2eAddZ1 (pFund τ.1) (-sh₂ τ) - pFund τ.2.2)
            (cut2eAddZ1 (pFund τ.2.1) (sh₁ τ - sh₂ τ) - pFund τ.2.2) =
            det2D (T₀.2.1 - T₀.1) (T₀.2.2 - T₀.1) := by
          simp [T₀, det2D, cut2eLiftTri2D, cut2eAddZ1]; ring
        rw [hdet_eq]; exact hdet
      · have hv1 : cut2eAddZ1 (pFund τ.2.1) (sh₁ τ + -sh₂ τ) =
            cut2eAddZ1 (pFund τ.2.1) (sh₁ τ - sh₂ τ) := by
          ext <;> simp [cut2eAddZ1]; ring
        have hv2 : cut2eAddZ1 (pFund τ.2.2) (sh₂ τ + -sh₂ τ) = pFund τ.2.2 := by
          ext <;> simp [cut2eAddZ1]
        dsimp only [tri2Verts, cut2eLiftTri2D]
        rw [hv1, hv2]
        exact hSetPerm2 _ _ _

  
  have hSameBdryX : ∀ x y : Fin N₂,
      (x ∈ cyc₂_m ∨ x ∈ cyc₂_p) →
      (y ∈ cyc₂_m ∨ y ∈ cyc₂_p) →
      |(pFund y).1 - (pFund x).1| < 1 / 8 →
      (pFund y).1 = (pFund x).1 := by
    intro x y hx hy hlt
    rcases abs_lt.mp hlt with ⟨hlo, hhi⟩
    rcases hx with hxm | hxp <;> rcases hy with hym | hyp
    · rw [(hpFund_m x).mpr hxm, (hpFund_m y).mpr hym]
    · exfalso
      have h1 := (hpFund_m x).mpr hxm
      have h2 := (hpFund_p y).mpr hyp
      linarith
    · exfalso
      have h1 := (hpFund_p x).mpr hxp
      have h2 := (hpFund_m y).mpr hym
      linarith
    · rw [(hpFund_p x).mpr hxp, (hpFund_p y).mpr hyp]

  have hNo3Bdry : ∀ u v w : Fin N₂,
      (v, w) ∈ combLinkArrows tris₂ u →
      (u ∈ cyc₂_m ∨ u ∈ cyc₂_p) →
      (v ∈ cyc₂_m ∨ v ∈ cyc₂_p) →
      (w ∈ cyc₂_m ∨ w ∈ cyc₂_p) → False := by
    intro u v w hvw hu hv hw
    obtain ⟨⟨hbx, _, _, _⟩, ⟨hcx, _, _, _⟩, hdet, _⟩ := hArrowLift u v w hvw
    have hv_x : (pFund v).1 = (pFund u).1 :=
      hSameBdryX u v hu hv (by simpa [cut2eAddZ1] using hbx)
    have hw_x : (pFund w).1 = (pFund u).1 :=
      hSameBdryX u w hu hw (by simpa [cut2eAddZ1] using hcx)
    have hdet0 : det2D (cut2eAddZ1 (pFund v) (sh u v) - pFund u)
        (cut2eAddZ1 (pFund w) (sh u w) - pFund u) = 0 := by
      simp [det2D, cut2eAddZ1, hv_x, hw_x]
    linarith

  have hNoChord : ∀ u v : Fin N₂,
      (u ∈ cyc₂_m ∨ u ∈ cyc₂_p) →
      (v ∈ cyc₂_m ∨ v ∈ cyc₂_p) →
      (u, v) ∈ combDirEdges tris₂ →
      (v, u) ∈ combDirEdges tris₂ → False := by
    intro u v hu hv huv hvu
    rcases List.mem_map.mp ((hMemFstIff u v).mpr huv) with ⟨⟨v', w₁⟩, hvw₁, hfst⟩
    dsimp only at hfst; subst hfst
    rcases List.mem_map.mp ((hMemSndIff u v').mpr hvu) with ⟨⟨w₂, v''⟩, hw₂v, hsnd⟩
    dsimp only at hsnd; subst hsnd
    obtain ⟨⟨hbx, _, _, _⟩, _, hdet₁, _⟩ := hArrowLift u v'' w₁ hvw₁
    obtain ⟨_, _, hdet₂, _⟩ := hArrowLift u w₂ v'' hw₂v
    have hv_x : (pFund v'').1 = (pFund u).1 :=
      hSameBdryX u v'' hu hv (by simpa [cut2eAddZ1] using hbx)
    let Δz : ℝ := (cut2eAddZ1 (pFund v'') (sh u v'') - pFund u).2
    have hd₁_eq : det2D (cut2eAddZ1 (pFund v'') (sh u v'') - pFund u)
        (cut2eAddZ1 (pFund w₁) (sh u w₁) - pFund u) =
        -Δz * ((pFund w₁).1 - (pFund u).1) := by
      dsimp only [Δz]
      simp [det2D, cut2eAddZ1, hv_x]; ring
    have hd₂_eq : det2D (cut2eAddZ1 (pFund w₂) (sh u w₂) - pFund u)
        (cut2eAddZ1 (pFund v'') (sh u v'') - pFund u) =
        ((pFund w₂).1 - (pFund u).1) * Δz := by
      dsimp only [Δz]
      simp [det2D, cut2eAddZ1, hv_x]
    rw [hd₁_eq] at hdet₁
    rw [hd₂_eq] at hdet₂
    obtain ⟨hw₁_lo, hw₁_hi, _, _⟩ := hpFundBounds w₁
    obtain ⟨hw₂_lo, hw₂_hi, _, _⟩ := hpFundBounds w₂
    rcases hu with hum | hup
    · have hux := (hpFund_m u).mpr hum
      rw [hux] at hdet₁ hdet₂
      rcases lt_trichotomy Δz 0 with hneg | hzero | hpos
      · have hle : ((pFund w₂).1 - -(1 / 8)) * Δz ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) (le_of_lt hneg)
        linarith
      · rw [hzero] at hdet₁; simp at hdet₁
      · have hle : -Δz * ((pFund w₁).1 - -(1 / 8)) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
        linarith
    · have hux := (hpFund_p u).mpr hup
      rw [hux] at hdet₁ hdet₂
      rcases lt_trichotomy Δz 0 with hneg | hzero | hpos
      · have hle : -Δz * ((pFund w₁).1 - 1 / 8) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
        linarith
      · rw [hzero] at hdet₁; simp at hdet₁
      · have hle : ((pFund w₂).1 - 1 / 8) * Δz ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hpos)
        linarith

  
  have hFanLink : ∀ u : Fin N₂,
      3 ≤ (usOf u).length ∧ (usOf u).Nodup ∧ u ∉ usOf u ∧
      ((u ∉ cyc₂_m ∧ u ∉ cyc₂_p ∧
        (combLinkArrows tris₂ u).Perm ((List.finRange (usOf u).length).map fun i =>
          ((usOf u)[i.val]'i.isLt,
           (usOf u)[(i.val + 1) % (usOf u).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))) ∨
       ((u ∈ cyc₂_m ∨ u ∈ cyc₂_p) ∧
        (∀ i : Fin (usOf u).length, i.val ≠ 0 → i.val ≠ (usOf u).length - 1 →
          (usOf u)[i.val]'i.isLt ∉ cyc₂_m ∧ (usOf u)[i.val]'i.isLt ∉ cyc₂_p) ∧
        (∀ h0 : 0 < (usOf u).length,
          ((u, (usOf u)[0]'h0) ∈ bdryDir ∨ ((usOf u)[0]'h0, u) ∈ bdryDir)) ∧
        (∀ hL : (usOf u).length - 1 < (usOf u).length,
          ((u, (usOf u)[(usOf u).length - 1]'hL) ∈ bdryDir ∨
           ((usOf u)[(usOf u).length - 1]'hL, u) ∈ bdryDir)) ∧
        (combLinkArrows tris₂ u).Perm ((List.finRange ((usOf u).length - 1)).map fun i =>
          ((usOf u)[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)),
           (usOf u)[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt))))) := by
    intro u
    by_cases hu : u ∈ cyc₂_m ∨ u ∈ cyc₂_p
    · obtain ⟨h2, hnodup, hnotu, he0, heL, hperm⟩ := hBdryFan u hu
      have h3 : 3 ≤ (usOf u).length := by
        by_contra hlt3
        have hlen2 : (usOf u).length = 2 := by omega
        have hi0 : 0 < (usOf u).length - 1 := by omega
        have harr01 : ((usOf u)[0]'(by omega), (usOf u)[1]'(by omega)) ∈ combLinkArrows tris₂ u := by
          rw [hperm.mem_iff, List.mem_map]
          exact ⟨⟨0, hi0⟩, List.mem_finRange _, rfl⟩
        have hu0_bdry : (usOf u)[0]'(by omega) ∈ cyc₂_m ∨ (usOf u)[0]'(by omega) ∈ cyc₂_p :=
          (hBdryMem u _ (he0 (by omega))).2
        have hlast_eq : (usOf u)[(usOf u).length - 1]'(by omega) = (usOf u)[1]'(by omega) := by
          congr 1; omega
        have hu1_bdry : (usOf u)[1]'(by omega) ∈ cyc₂_m ∨ (usOf u)[1]'(by omega) ∈ cyc₂_p := by
          have hbL := heL (by omega)
          rw [hlast_eq] at hbL
          exact (hBdryMem _ u hbL).1
        exact hNo3Bdry u _ _ harr01 hu hu0_bdry hu1_bdry
      have hIntNbrs : ∀ i : Fin (usOf u).length, i.val ≠ 0 → i.val ≠ (usOf u).length - 1 →
          (usOf u)[i.val]'i.isLt ∉ cyc₂_m ∧ (usOf u)[i.val]'i.isLt ∉ cyc₂_p := by
        intro i hi0 hiL
        have hi_lt : i.val < (usOf u).length - 1 := by have := i.isLt; omega
        have hi_pos : 0 < i.val := by omega
        have harr_out : ((usOf u)[i.val]'i.isLt, (usOf u)[i.val + 1]'(by omega)) ∈
            combLinkArrows tris₂ u := by
          rw [hperm.mem_iff, List.mem_map]
          exact ⟨⟨i.val, hi_lt⟩, List.mem_finRange _, rfl⟩
        have harr_in : ((usOf u)[i.val - 1]'(by omega), (usOf u)[i.val]'i.isLt) ∈
            combLinkArrows tris₂ u := by
          rw [hperm.mem_iff, List.mem_map]
          refine ⟨⟨i.val - 1, by omega⟩, List.mem_finRange _, Prod.ext rfl ?_⟩
          dsimp only
          congr 1
          omega
        have hdir_out := (hArrowDir u _ _ harr_out).1
        have hdir_in := (hArrowDir u _ _ harr_in).2
        exact ⟨fun hm => hNoChord u _ hu (Or.inl hm) hdir_out hdir_in,
               fun hp => hNoChord u _ hu (Or.inr hp) hdir_out hdir_in⟩
      exact ⟨h3, hnodup, hnotu, Or.inr ⟨hu, hIntNbrs,
        fun h0 => Or.inl (he0 h0), fun hL => Or.inr (heL hL), hperm⟩⟩
    · have hum : u ∉ cyc₂_m := fun hm => hu (Or.inl hm)
      have hup : u ∉ cyc₂_p := fun hp => hu (Or.inr hp)
      obtain ⟨h3, hnodup, hnotu, hperm⟩ := hIntFan u hum hup
      exact ⟨h3, hnodup, hnotu, Or.inl ⟨hum, hup, hperm⟩⟩

  have hArrowInUs : ∀ v a b : Fin N₂,
      (a, b) ∈ combLinkArrows tris₂ v → a ∈ usOf v ∧ b ∈ usOf v := by
    intro v a b hab
    rcases (hFanLink v).2.2.2 with ⟨_, _, hperm⟩ | ⟨_, _, _, _, hperm⟩
    · rw [hperm.mem_iff, List.mem_map] at hab
      rcases hab with ⟨i, _, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact ⟨List.getElem_mem _, List.getElem_mem _⟩
    · rw [hperm.mem_iff, List.mem_map] at hab
      rcases hab with ⟨i, _, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact ⟨List.getElem_mem _, List.getElem_mem _⟩

  have hConsecArrow : ∀ (u : Fin N₂) (k : ℕ) (hk1 : k + 1 < (usOf u).length),
      ((usOf u)[k]'(Nat.lt_of_succ_lt hk1), (usOf u)[k + 1]'hk1) ∈ combLinkArrows tris₂ u := by
    intro u k hk1
    rcases (hFanLink u).2.2.2 with ⟨_, _, hperm⟩ | ⟨_, _, _, _, hperm⟩
    · rw [hperm.mem_iff, List.mem_map]
      refine ⟨⟨k, Nat.lt_of_succ_lt hk1⟩, List.mem_finRange _, Prod.ext rfl ?_⟩
      dsimp only
      congr 1
      exact Nat.mod_eq_of_lt hk1
    · rw [hperm.mem_iff, List.mem_map]
      exact ⟨⟨k, by omega⟩, List.mem_finRange _, rfl⟩

  
  have hFanDistSymm : ∀ u : Fin N₂, ∀ i : Fin (usOf u).length,
      let v := (usOf u)[i.val]'i.isLt
      let B := cut2eAddZ1 (pFund v) (shOf u i)
      |(B - pFund u).1| < 1 / 8 ∧ |(B - pFund u).2| < 1 / 3 ∧
      ∃ j : Fin (usOf v).length, (usOf v)[j.val]'j.isLt = u ∧ shOf v j = -(shOf u i) := by
    intro u i
    let v := (usOf u)[i.val]'i.isLt
    have h3 : 3 ≤ (usOf u).length := (hFanLink u).1
    by_cases hi1 : i.val + 1 < (usOf u).length
    · have harr := hConsecArrow u i.val hi1
      obtain ⟨⟨hbx, hbz, hsh_inv, hvu_arr⟩, _⟩ := hArrowLift u v ((usOf u)[i.val + 1]'hi1) harr
      have hu_mem : u ∈ usOf v := (hArrowInUs v _ u hvu_arr).2
      rcases List.mem_iff_getElem.mp hu_mem with ⟨jv, hjv, hjv_eq⟩
      refine ⟨hbx, hbz, ⟨jv, hjv⟩, hjv_eq, ?_⟩
      dsimp only [shOf]
      rw [hjv_eq]
      exact hsh_inv
    · have hi_last : i.val = (usOf u).length - 1 := by have := i.isLt; omega
      have hp1 : (i.val - 1) + 1 < (usOf u).length := by omega
      have harr_raw := hConsecArrow u (i.val - 1) hp1
      have hidx_eq : (usOf u)[(i.val - 1) + 1]'hp1 = v := by
        dsimp only [v]; congr 1; omega
      rw [hidx_eq] at harr_raw
      obtain ⟨_, ⟨hcx, hcz, hsh_inv, huv_arr⟩, _⟩ := hArrowLift u _ v harr_raw
      have hu_mem : u ∈ usOf v := (hArrowInUs v u _ huv_arr).1
      rcases List.mem_iff_getElem.mp hu_mem with ⟨jv, hjv, hjv_eq⟩
      refine ⟨hcx, hcz, ⟨jv, hjv⟩, hjv_eq, ?_⟩
      dsimp only [shOf]
      rw [hjv_eq]
      exact hsh_inv

  
  have hFanTriLift : ∀ u : Fin N₂, ∀ i : Fin (usOf u).length,
      ((u ∉ cyc₂_m ∧ u ∉ cyc₂_p) ∨ i.val + 1 < (usOf u).length) →
      let B := cut2eAddZ1 (pFund ((usOf u)[i.val]'i.isLt)) (shOf u i)
      let j_idx : Fin (usOf u).length :=
        ⟨(i.val + 1) % (usOf u).length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
      let C := cut2eAddZ1 (pFund ((usOf u)[j_idx.val]'j_idx.isLt)) (shOf u j_idx)
      0 < det2D (B - pFund u) (C - pFund u) ∧
      ∃ τ ∈ tris₂, ∃ k : ℤ,
        ((u, (usOf u)[i.val]'i.isLt, (usOf u)[j_idx.val]'j_idx.isLt) ∈
          [(τ.1, τ.2.1, τ.2.2), (τ.2.1, τ.2.2, τ.1), (τ.2.2, τ.1, τ.2.1)]) ∧
        tri2Verts (cut2eLiftTri2D pFund sh₁ sh₂ τ k) = {pFund u, B, C} := by
    intro u i hValid
    let j_idx : Fin (usOf u).length :=
      ⟨(i.val + 1) % (usOf u).length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
    have harr : ((usOf u)[i.val]'i.isLt, (usOf u)[j_idx.val]'j_idx.isLt) ∈ combLinkArrows tris₂ u := by
      rcases hValid with ⟨hum, hup⟩ | hi1
      · obtain ⟨_, _, _, hperm⟩ := hIntFan u hum hup
        rw [hperm.mem_iff, List.mem_map]
        exact ⟨i, List.mem_finRange _, rfl⟩
      · have h_eq : (usOf u)[j_idx.val]'j_idx.isLt = (usOf u)[i.val + 1]'hi1 := by
          dsimp only [j_idx]
          congr 1
          exact Nat.mod_eq_of_lt hi1
        rw [h_eq]
        exact hConsecArrow u i.val hi1
    exact (hArrowLift u _ _ harr).2.2

  exact ⟨usOf, shOf, hLiftInj, hFanLink, hFanDistSymm, hFanTriLift⟩


theorem cut2c_psd_bdry_lifts_and_rim_mono (W₁₁ M₁_ext K' M₂_ext : ZHCombMan3)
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
    (hInj_TKm : Set.InjOn (fun w => (ψ' w, y₂' w)) T_K'_m)
    (hInj_TKp : Set.InjOn (fun w => (ψ' w, y₂' w)) T_K'_p)
    (hExc : IsCut2ETwoSidedAnnulusExcision W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁
      r₂ r₃ c₁ δ s₂ N₂ tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂
      K' ι_K' T_K'_m T_K'_p h' ψ' y₂' vMap
      M₂_ext ι₂_ext T_mer S_mid₂ v_r2₂ v_r3₂ ψ_ext)
    (hBase : IsCut2CPSDBaseFan tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂ usOf shOf) :
    ∃ (mBotZ : Fin N₂ → Fin N₂ → Bool → ℝ)
      (pVertZ : Fin N₂ → Fin K'.n → ℝ),
      let bdryDir := cut2eCycleDirEdges cyc₂_p ++ (cut2eCycleDirEdges cyc₂_m).map Prod.swap
      let C'₂ : Finset (Fin K'.n) := Finset.univ.image vMap
      (∀ u : Fin N₂, ∀ i : Fin (usOf u).length, ∀ b : Bool,
        let v := (usOf u)[i.val]'i.isLt
        let B := cut2eAddZ1 (pFund v) (shOf u i)
        (((u, v) ∈ bdryDir ∨ (v, u) ∈ bdryDir) →
          |mBotZ u v b - ((pFund u).2 + B.2) / 2| < (1 / 64) * |B.2 - (pFund u).2| ∧
          mBotZ v u b = mBotZ u v b - (shOf u i : ℝ) ∧
          ∀ f_end : Finset (Fin K'.n),
            K'.isBdryFace f_end →
            ({vMap u, vMap v} : Finset (Fin K'.n)) ⊆ f_end →
            (∀ w ∈ f_end \ C'₂, cut2cSidePred h' c₁ b w) →
            ∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
              let w := α₀ • Pi.single (vMap u) 1 + α₁ • simpBarycenter K'.n {vMap u, vMap v} +
                       α₂ • cut2cFlagPt K'.n h' c₁ δ C'₂ f_end
              (u ∈ cyc₂_m → w ∈ T_K'_m) ∧ (u ∈ cyc₂_p → w ∈ T_K'_p) ∧
              ψ' w = QuotientAddGroup.mk (c₁ + (if b then 1 else -1) * δ * α₂) ∧
              y₂' w = QuotientAddGroup.mk
                (s₂ * (α₀ * (pFund u).2 + α₁ * (((pFund u).2 + B.2) / 2) + α₂ * mBotZ u v b))) ∧
        (((u, v) ∉ bdryDir ∧ (v, u) ∉ bdryDir) → mBotZ u v b = ((pFund u).2 + B.2) / 2)) ∧
      (∀ u : Fin N₂, (u ∈ cyc₂_m ∨ u ∈ cyc₂_p) → ∀ b : Bool,
        ∀ h0 : 0 < (usOf u).length, ∀ hL : (usOf u).length - 1 < (usOf u).length,
        ∀ bChain : List (Fin K'.n),
          IsCut2CBdryArcChain K' h' c₁ vMap u ((usOf u)[0]'h0) ((usOf u)[(usOf u).length - 1]'hL) b bChain →
          let sgn_x : ℝ := if u ∈ cyc₂_m then 1 else -1
          (∀ r : Fin bChain.length, |pVertZ u (bChain[r.val]'r.isLt) - (pFund u).2| < 1 / 8) ∧
          (∀ hw0 : 0 < bChain.length,
            0 < sgn_x * (pVertZ u (bChain[0]'hw0) - mBotZ u ((usOf u)[0]'h0) b)) ∧
          (∀ r : ℕ, ∀ hr : r + 1 < bChain.length,
            0 < sgn_x * (pVertZ u (bChain[r + 1]'hr) - pVertZ u (bChain[r]'(Nat.lt_of_succ_lt hr))) ∧
            ∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
              let w := α₀ • Pi.single (vMap u) 1 +
                       α₁ • cut2cCrossPt K'.n h' c₁ δ (vMap u) (bChain[r]'(Nat.lt_of_succ_lt hr)) +
                       α₂ • cut2cCrossPt K'.n h' c₁ δ (vMap u) (bChain[r + 1]'hr)
              (u ∈ cyc₂_m → w ∈ T_K'_m) ∧ (u ∈ cyc₂_p → w ∈ T_K'_p) ∧
              ψ' w = QuotientAddGroup.mk (c₁ + (if b then 1 else -1) * δ * (α₁ + α₂)) ∧
              y₂' w = QuotientAddGroup.mk (s₂ * (α₀ * (pFund u).2 +
                α₁ * pVertZ u (bChain[r]'(Nat.lt_of_succ_lt hr)) +
                α₂ * pVertZ u (bChain[r + 1]'hr)))) ∧
          (∀ hwL : bChain.length - 1 < bChain.length,
            0 < sgn_x * (mBotZ u ((usOf u)[(usOf u).length - 1]'hL) b -
              pVertZ u (bChain[bChain.length - 1]'hwL))) ∧
          (∀ w₀ : Fin K'.n, ∀ u_end ∈ ({(usOf u)[0]'h0, (usOf u)[(usOf u).length - 1]'hL} : Set (Fin N₂)),
            w₀ ∈ bChain → K'.isBdryFace {vMap u, vMap u_end, w₀} →
            ∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
              let w := α₀ • Pi.single (vMap u) 1 + α₁ • cut2cCrossPt K'.n h' c₁ δ (vMap u) w₀ +
                       α₂ • cut2cFlagPt K'.n h' c₁ δ C'₂ {vMap u, vMap u_end, w₀}
              (u ∈ cyc₂_m → w ∈ T_K'_m) ∧ (u ∈ cyc₂_p → w ∈ T_K'_p) ∧
              ψ' w = QuotientAddGroup.mk (c₁ + (if b then 1 else -1) * δ * (α₁ + α₂)) ∧
              y₂' w = QuotientAddGroup.mk
                (s₂ * (α₀ * (pFund u).2 + α₁ * pVertZ u w₀ + α₂ * mBotZ u u_end b)))) :=
by
  obtain ⟨_hr2_lo, _hr2_r3, _hr3_hi, _hc1_lo, _hc1_hi, hδ_pos, _hδ_hi, hs₂_pm,
    hStripGeom, hManK', _hPreconnK', _hInj_ιK', _hImg_K'_M1,
    hCl_TKm, hCl_TKp, hDisj_TK, _hTKm_sub, _hTKp_sub,
    hSmidEx, hBdryCycM, hBdryCycP,
    _hImg_TKm_Tm, _hImg_TKp_Tp, _hCont_ψ', _hCont_y2', _hy2_compat, _hG',
    _hg1_on_TKm, _hg1_on_TKp,
    hTetLift, hInj_vMap, hVertBdry, _hTetNotSubC2, _hEdgeFull, hFaceFull, hCoOri,
    hH_on_C2, hTetNearC2, hShear, _hExcRest⟩ := id hExc
  obtain ⟨hOriAnn, _hpFundInj, hpFundBounds, hpFund_m, hpFund_p, _hStripRest⟩ := id hStripGeom
  obtain ⟨_hN2_pos, _htris2_ne, _hFstd_nodup, hTriDistinct, _hSurfV, _hGraphConn,
    hLen_m, hLen_p, hNodup_m, hNodup_p, hDisj_cyc, _hOriRest⟩ := id hOriAnn
  obtain ⟨_htets_ne, _htets_nodup, hTetCard4, _hVertInTet, _hFace12, _hOriFace, hVertLink⟩ :=
    id hManK'
  obtain ⟨S_mid_K', _hCl_Smid, _hDisj_Tm_Smid, _hDisj_Tp_Smid, hBdryUnion, hTetDisjSmid⟩ :=
    hSmidEx
  obtain ⟨hLiftInj, hFanLink, hFanDistSymm, hFanTriLift⟩ := hBase

  let bdryDir := cut2eCycleDirEdges cyc₂_p ++ (cut2eCycleDirEdges cyc₂_m).map Prod.swap
  let C'₂ : Finset (Fin K'.n) := Finset.univ.image vMap

  have hvMap_mem : ∀ u : Fin N₂, vMap u ∈ C'₂ :=
    fun u => Finset.mem_image_of_mem vMap (Finset.mem_univ u)

  have hs₂_sq : s₂ * s₂ = 1 := by
    rcases hs₂_pm with rfl | rfl <;> norm_num
  have hs₂_abs : |s₂| = 1 := by
    rcases hs₂_pm with rfl | rfl <;> norm_num
  have hs₂_ne : s₂ ≠ 0 := by
    rcases hs₂_pm with rfl | rfl <;> norm_num

  
  have hSingleCarrier : ∀ {s : Finset (Fin K'.n)} {x : Fin K'.n},
      x ∈ s → Pi.single x (1 : ℝ) ∈ zhSimplexCarrier K'.n s := by
    intro s x hxs
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · by_cases hix : i = x
      · subst hix; simp
      · simp [Pi.single_eq_of_ne hix]
    · simp
    · have hne : i ≠ x := fun h => hi (h ▸ hxs)
      simp [Pi.single_eq_of_ne hne]

  have hCarrierMono : ∀ {s₁ s₂ : Finset (Fin K'.n)},
      s₁ ⊆ s₂ → zhSimplexCarrier K'.n s₁ ⊆ zhSimplexCarrier K'.n s₂ := by
    intro s₁ s₂ hsub w hw
    exact ⟨hw.1, hw.2.1, fun i hi => hw.2.2 i (fun h1 => hi (hsub h1))⟩

  have hMem13_1 : ∀ {a b c : Fin K'.n}, a ∈ ({a, b, c} : Finset (Fin K'.n)) :=
    fun {_ _ _} => Finset.mem_insert_self _ _
  have hMem13_2 : ∀ {a b c : Fin K'.n}, b ∈ ({a, b, c} : Finset (Fin K'.n)) :=
    fun {_ _ _} => Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hMem13_3 : ∀ {a b c : Fin K'.n}, c ∈ ({a, b, c} : Finset (Fin K'.n)) :=
    fun {_ _ _} => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hSub13_pair : ∀ {a b c : Fin K'.n}, ({a, b} : Finset (Fin K'.n)) ⊆ {a, b, c} := by
    intro a b c z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hMem13_1
    · rw [Finset.mem_singleton.mp hz']; exact hMem13_2
  have hSub13_first : ∀ {a b c : Fin K'.n}, ({a, c} : Finset (Fin K'.n)) ⊆ {a, b, c} := by
    intro a b c z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hMem13_1
    · rw [Finset.mem_singleton.mp hz']; exact hMem13_3
  have hSub13_second : ∀ {a b c : Fin K'.n}, ({b, c} : Finset (Fin K'.n)) ⊆ {a, b, c} := by
    intro a b c z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hMem13_2
    · rw [Finset.mem_singleton.mp hz']; exact hMem13_3

  have hConvCarrier : ∀ s : Finset (Fin K'.n), Convex ℝ (zhSimplexCarrier K'.n s) := by
    intro s x hx y hy a c ha hc hac
    refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hc (hy.1 i)), ?_,
      fun i hi => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hx.2.1, hy.2.1]
      linarith
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx.2.2 i hi, hy.2.2 i hi,
        mul_zero, add_zero]

  have hCombo3Carrier : ∀ {s : Finset (Fin K'.n)} {x₀ x₁ x₂ : Fin K'.n → ℝ}
      {α₀ α₁ α₂ : ℝ},
      x₀ ∈ zhSimplexCarrier K'.n s →
      x₁ ∈ zhSimplexCarrier K'.n s →
      x₂ ∈ zhSimplexCarrier K'.n s →
      0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
      α₀ • x₀ + α₁ • x₁ + α₂ • x₂ ∈ zhSimplexCarrier K'.n s := by
    intro s x₀ x₁ x₂ α₀ α₁ α₂ h0 h1 h2 hα0 hα1 hα2 hsum
    refine ⟨fun i => add_nonneg (add_nonneg (mul_nonneg hα0 (h0.1 i)) (mul_nonneg hα1 (h1.1 i)))
      (mul_nonneg hα2 (h2.1 i)), ?_, fun i hi => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, h0.2.1, h1.2.1, h2.2.1]
      linarith
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h0.2.2 i hi, h1.2.2 i hi,
        h2.2.2 i hi, mul_zero, add_zero]

  have hBaryPair : ∀ {x y : Fin K'.n}, x ≠ y →
      simpBarycenter K'.n {x, y} =
        (1 / 2 : ℝ) • Pi.single x (1 : ℝ) + (1 / 2 : ℝ) • Pi.single y (1 : ℝ) := by
    intro x y hxy
    ext i
    simp only [simpBarycenter, Finset.card_pair hxy, Nat.cast_ofNat, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Finset.mem_insert, Finset.mem_singleton]
    by_cases hix : i = x
    · subst hix
      simp [Pi.single_eq_same, Pi.single_eq_of_ne hxy]
    · by_cases hiy : i = y
      · subst hiy
        simp [Pi.single_eq_same, Pi.single_eq_of_ne hix]
      · simp [hix, hiy, Pi.single_eq_of_ne hix, Pi.single_eq_of_ne hiy]

  have hCrossCarrier : ∀ {x w₀ : Fin K'.n},
      3 * δ ≤ |h' w₀ - c₁| →
      cut2cCrossPt K'.n h' c₁ δ x w₀ ∈ zhSimplexCarrier K'.n {x, w₀} := by
    intro x w₀ h3δ
    have hden_pos : 0 < |h' w₀ - c₁| := by linarith
    have hlam_nn : 0 ≤ δ / |h' w₀ - c₁| := div_nonneg (le_of_lt hδ_pos) (le_of_lt hden_pos)
    have hlam_le : δ / |h' w₀ - c₁| ≤ 1 := by
      rw [div_le_one hden_pos]; linarith
    exact hConvCarrier {x, w₀}
      (hSingleCarrier (Finset.mem_insert_self x {w₀}))
      (hSingleCarrier (Finset.mem_insert_of_mem (Finset.mem_singleton_self w₀)))
      (by linarith) hlam_nn (by ring)

  have hFlagEq : ∀ {x y w₀ : Fin K'.n},
      x ≠ y → x ∈ C'₂ → y ∈ C'₂ → w₀ ∉ C'₂ →
      cut2cFlagPt K'.n h' c₁ δ C'₂ {x, y, w₀} =
        (1 / 2 : ℝ) • cut2cCrossPt K'.n h' c₁ δ x w₀ +
        (1 / 2 : ℝ) • cut2cCrossPt K'.n h' c₁ δ y w₀ := by
    intro x y w₀ hxy hxC hyC hw₀C
    let s : Finset (Fin K'.n) := {x, y, w₀}
    have hsA : s ∩ C'₂ = {x, y} := by
      ext z
      simp only [s, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hzC⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hzC hw₀C
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, hxC⟩
        · exact ⟨Or.inr (Or.inl rfl), hyC⟩
    have hsB : s \ C'₂ = {w₀} := by
      ext z
      simp only [s, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hnz⟩
        · exact absurd hxC hnz
        · exact absurd hyC hnz
        · rfl
      · rintro rfl
        exact ⟨Or.inr (Or.inr rfl), hw₀C⟩
    change cut2cFlagPt K'.n h' c₁ δ C'₂ s = _
    dsimp only [cut2cFlagPt]
    rw [hsA, hsB, Finset.card_singleton, Finset.card_pair hxy]
    simp only [one_ne_zero, ↓reduceIte, Finset.sum_singleton, Finset.sum_pair hxy,
      Nat.cast_ofNat, Nat.cast_one, mul_one]
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring

  have hCrossEvalOther : ∀ {x w₀ z : Fin K'.n},
      z ≠ x → z ≠ w₀ → cut2cCrossPt K'.n h' c₁ δ x w₀ z = 0 := by
    intro x w₀ z hzx hzw
    simp only [cut2cCrossPt, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_eq_of_ne hzx, Pi.single_eq_of_ne hzw, mul_zero, add_zero]

  have hCrossEvalFirst : ∀ {x w₀ : Fin K'.n},
      x ≠ w₀ → cut2cCrossPt K'.n h' c₁ δ x w₀ x = 1 - δ / |h' w₀ - c₁| := by
    intro x w₀ hxw
    simp only [cut2cCrossPt, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_eq_same, Pi.single_eq_of_ne hxw, mul_one, mul_zero, add_zero]

  have hCrossEvalSecond : ∀ {x w₀ : Fin K'.n},
      w₀ ≠ x → cut2cCrossPt K'.n h' c₁ δ x w₀ w₀ = δ / |h' w₀ - c₁| := by
    intro x w₀ hwx
    simp only [cut2cCrossPt, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_eq_of_ne hwx, Pi.single_eq_same, mul_zero, mul_one, zero_add]

  have hex_H : ∃ H : (Fin K'.n → ℝ) → ℝ, ∀ w, H w = ∑ i : Fin K'.n, w i * h' i :=
    ⟨fun w => ∑ i : Fin K'.n, w i * h' i, fun _ => rfl⟩
  obtain ⟨H, hH_def⟩ := hex_H

  have hH_add : ∀ (a c : ℝ) (w₁ w₂ : Fin K'.n → ℝ),
      H (a • w₁ + c • w₂) = a * H w₁ + c * H w₂ := by
    intro a c w₁ w₂
    simp only [hH_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
      Finset.sum_add_distrib, ← Finset.mul_sum]

  have hH_combo3 : ∀ (α₀ α₁ α₂ : ℝ) (w₀ w₁ w₂ : Fin K'.n → ℝ),
      H (α₀ • w₀ + α₁ • w₁ + α₂ • w₂) = α₀ * H w₀ + α₁ * H w₁ + α₂ * H w₂ := by
    intro α₀ α₁ α₂ w₀ w₁ w₂
    simp only [hH_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
      Finset.sum_add_distrib, ← Finset.mul_sum]

  have hH_single : ∀ x : Fin K'.n, H (Pi.single x (1 : ℝ)) = h' x := by
    intro x
    rw [hH_def]
    rw [Finset.sum_eq_single x]
    · simp
    · intro j _ hjx
      simp [Pi.single_eq_of_ne hjx]
    · intro hx
      exact absurd (Finset.mem_univ x) hx

  have hH_baryPair : ∀ {x y : Fin K'.n}, x ≠ y → x ∈ C'₂ → y ∈ C'₂ →
      H (simpBarycenter K'.n {x, y}) = c₁ := by
    intro x y hxy hxC hyC
    rw [hBaryPair hxy, hH_add, hH_single, hH_single, hH_on_C2 x hxC, hH_on_C2 y hyC]
    ring

  have hH_cross : ∀ {x w₀ : Fin K'.n} {b : Bool},
      x ∈ C'₂ → cut2cSidePred h' c₁ b w₀ →
      H (cut2cCrossPt K'.n h' c₁ δ x w₀) = c₁ + (if b then 1 else -1) * δ := by
    intro x w₀ b hxC hside
    dsimp only [cut2cCrossPt]
    rw [hH_add, hH_single, hH_single, hH_on_C2 x hxC]
    cases b
    · have hlt : h' w₀ < c₁ := hside
      have hneg : h' w₀ - c₁ < 0 := by linarith
      have hne : h' w₀ - c₁ ≠ 0 := by linarith
      rw [abs_of_neg hneg]
      simp only [Bool.false_eq_true, ↓reduceIte]
      field_simp [hne]
      ring
    · have hgt : c₁ < h' w₀ := hside
      have hpos : 0 < h' w₀ - c₁ := by linarith
      have hne : h' w₀ - c₁ ≠ 0 := by linarith
      rw [abs_of_pos hpos]
      simp only [↓reduceIte]
      field_simp [hne]
      ring

  have hH_flag : ∀ {x y w₀ : Fin K'.n} {b : Bool},
      x ≠ y → x ∈ C'₂ → y ∈ C'₂ → w₀ ∉ C'₂ → cut2cSidePred h' c₁ b w₀ →
      H (cut2cFlagPt K'.n h' c₁ δ C'₂ {x, y, w₀}) = c₁ + (if b then 1 else -1) * δ := by
    intro x y w₀ b hxy hxC hyC hw₀C hside
    rw [hFlagEq hxy hxC hyC hw₀C, hH_add, hH_cross hxC hside, hH_cross hyC hside]
    ring

  
  have hBdryFaceTetUniq : ∀ {f_b : Finset (Fin K'.n)},
      K'.isBdryFace f_b →
      ∃ t ∈ K'.tets, f_b ⊆ zhTetFinset t ∧
        (∀ t' ∈ K'.tets, f_b ⊆ zhTetFinset t' → t' = t) := by
    intro f_b hfb
    have hlen1 : (K'.tets.filter (fun t => decide (f_b ⊆ zhTetFinset t))).length = 1 := hfb.2
    cases hL : K'.tets.filter (fun t => decide (f_b ⊆ zhTetFinset t)) with
    | nil => simp [hL] at hlen1
    | cons t tl =>
      cases tl with
      | cons _ _ => simp [hL] at hlen1
      | nil =>
        have ht_mem : t ∈ K'.tets.filter (fun q => decide (f_b ⊆ zhTetFinset q)) := by
          rw [hL]; exact List.mem_singleton_self t
        obtain ⟨ht_in, hf_sub⟩ := List.mem_filter.mp ht_mem
        refine ⟨t, ht_in, of_decide_eq_true hf_sub, fun t' ht' hsub' => ?_⟩
        have ht'_mem : t' ∈ K'.tets.filter (fun q => decide (f_b ⊆ zhTetFinset q)) :=
          List.mem_filter.mpr ⟨ht', decide_eq_true hsub'⟩
        rw [hL] at ht'_mem
        exact List.mem_singleton.mp ht'_mem

  have hBdryFaceNotSubC2 : ∀ {f_b : Finset (Fin K'.n)},
      K'.isBdryFace f_b → ¬ (f_b ⊆ C'₂) := by
    intro f_b hfb hsubC
    obtain ⟨t, ht_in, hf_sub, ht_uniq⟩ := hBdryFaceTetUniq hfb
    obtain ⟨τ, hτ_in, rfl⟩ := hFaceFull f_b hfb.1 hsubC ⟨t, ht_in, hf_sub⟩
    obtain ⟨⟨t_neg, ht_neg, hsub_neg, hneg⟩, ⟨t_pos, ht_pos, hsub_pos, hpos⟩⟩ := hCoOri τ hτ_in
    have heq_neg : t_neg = t := ht_uniq t_neg ht_neg hsub_neg
    have heq_pos : t_pos = t := ht_uniq t_pos ht_pos hsub_pos
    have hneg_eq_pos : t_neg = t_pos := heq_neg.trans heq_pos.symm
    subst hneg_eq_pos
    let f₀ : Finset (Fin K'.n) := {vMap τ.1, vMap τ.2.1, vMap τ.2.2}
    have hcard4 : (zhTetFinset t_neg).card = 4 := hTetCard4 t_neg ht_neg
    have hcard3 : f₀.card = 3 := hfb.1
    have hinter : zhTetFinset t_neg ∩ f₀ = f₀ := Finset.inter_eq_right.mpr hsub_neg
    have hsdiff_card : (zhTetFinset t_neg \ f₀).card = 1 := by
      have hsum := Finset.card_inter_add_card_sdiff (zhTetFinset t_neg) f₀
      rw [hinter, hcard4, hcard3] at hsum
      omega
    obtain ⟨w_star, hw_star⟩ := Finset.card_eq_one.mp hsdiff_card
    have hw_mem : w_star ∈ zhTetFinset t_neg \ f₀ := by
      rw [hw_star]; exact Finset.mem_singleton_self w_star
    linarith [hneg w_star hw_mem, hpos w_star hw_mem]

  have hBdryFaceComp : ∀ (u : Fin N₂) {f_b : Finset (Fin K'.n)},
      K'.isBdryFace f_b → vMap u ∈ f_b →
      (u ∈ cyc₂_m → zhSimplexCarrier K'.n f_b ⊆ T_K'_m) ∧
      (u ∈ cyc₂_p → zhSimplexCarrier K'.n f_b ⊆ T_K'_p) := by
    intro u f_b hfb hvu
    obtain ⟨t, ht_in, hf_sub, _⟩ := hBdryFaceTetUniq hfb
    have hne_C2 : (zhTetFinset t ∩ C'₂).Nonempty :=
      ⟨vMap u, Finset.mem_inter.mpr ⟨hf_sub hvu, hvMap_mem u⟩⟩
    have hdisj_smid := hTetDisjSmid t ht_in hne_C2
    have hsub_union : zhSimplexCarrier K'.n f_b ⊆ T_K'_m ∪ T_K'_p := by
      intro w hw
      have hw_bdry : w ∈ K'.bdryCarrier := ⟨f_b, hfb, hw⟩
      rw [hBdryUnion] at hw_bdry
      have hw_tet : w ∈ zhSimplexCarrier K'.n (zhTetFinset t) := hCarrierMono hf_sub hw
      have hnot_smid : w ∉ S_mid_K' := Set.disjoint_left.mp hdisj_smid hw_tet
      rcases hw_bdry with (hwm | hwp) | hws
      · exact Or.inl hwm
      · exact Or.inr hwp
      · exact absurd hws hnot_smid
    have hinter_empty : zhSimplexCarrier K'.n f_b ∩ (T_K'_m ∩ T_K'_p) = ∅ := by
      rw [hDisj_TK.inter_eq, Set.inter_empty]
    have hor : zhSimplexCarrier K'.n f_b ⊆ T_K'_m ∨ zhSimplexCarrier K'.n f_b ⊆ T_K'_p :=
      (isPreconnected_iff_subset_of_disjoint_closed.mp (hConvCarrier f_b).isPreconnected)
        T_K'_m T_K'_p hCl_TKm hCl_TKp hsub_union hinter_empty
    have he_in : Pi.single (vMap u) (1 : ℝ) ∈ zhSimplexCarrier K'.n f_b := hSingleCarrier hvu
    refine ⟨fun hum => ?_, fun hup => ?_⟩
    · rcases hor with hsub_m | hsub_p
      · exact hsub_m
      · have hem : Pi.single (vMap u) (1 : ℝ) ∈ T_K'_m := (hVertBdry u).1.mp hum
        exact absurd (hsub_p he_in) (Set.disjoint_left.mp hDisj_TK hem)
    · rcases hor with hsub_m | hsub_p
      · have hep : Pi.single (vMap u) (1 : ℝ) ∈ T_K'_p := (hVertBdry u).2.1.mp hup
        exact absurd (hsub_m he_in) (Set.disjoint_right.mp hDisj_TK hep)
      · exact hsub_p

  have hCycEdgeProps : ∀ {cyc : List (Fin N₂)},
      3 ≤ cyc.length → cyc.Nodup →
      ∀ {d : Fin N₂ × Fin N₂}, d ∈ cut2eCycleDirEdges cyc →
        d.1 ∈ cyc ∧ d.2 ∈ cyc ∧ d.1 ≠ d.2 := by
    intro cyc hlen3 hnodup d hd
    simp only [cut2eCycleDirEdges, List.mem_map, List.mem_finRange, true_and] at hd
    obtain ⟨idx, rfl⟩ := hd
    refine ⟨List.getElem_mem idx.isLt, List.getElem_mem _, ?_⟩
    intro heq
    have hidx_eq := (hnodup.getElem_inj_iff).mp heq
    have hlt : idx.val < cyc.length := idx.isLt
    by_cases h1 : idx.val + 1 < cyc.length
    · rw [Nat.mod_eq_of_lt h1] at hidx_eq
      omega
    · have hlast : idx.val + 1 = cyc.length := by omega
      rw [hlast, Nat.mod_self] at hidx_eq
      omega

  have hBdryDirDecomp : ∀ {u v : Fin N₂},
      ((u, v) ∈ bdryDir ∨ (v, u) ∈ bdryDir) →
      u ≠ v ∧ (pFund u).1 = (pFund v).1 ∧
      ((u ∈ cyc₂_m ∧ v ∈ cyc₂_m ∧
          ∃ d ∈ cut2eCycleDirEdges cyc₂_m, ({u, v} : Finset (Fin N₂)) = {d.1, d.2}) ∨
       (u ∈ cyc₂_p ∧ v ∈ cyc₂_p ∧
          ∃ d ∈ cut2eCycleDirEdges cyc₂_p, ({u, v} : Finset (Fin N₂)) = {d.1, d.2})) := by
    have hOne : ∀ {x y : Fin N₂}, (x, y) ∈ bdryDir →
        x ≠ y ∧ (pFund x).1 = (pFund y).1 ∧
        ((x ∈ cyc₂_m ∧ y ∈ cyc₂_m ∧
            ∃ d ∈ cut2eCycleDirEdges cyc₂_m, ({x, y} : Finset (Fin N₂)) = {d.1, d.2}) ∨
         (x ∈ cyc₂_p ∧ y ∈ cyc₂_p ∧
            ∃ d ∈ cut2eCycleDirEdges cyc₂_p, ({x, y} : Finset (Fin N₂)) = {d.1, d.2})) := by
      intro x y hxy
      simp only [bdryDir, List.mem_append, List.mem_map, Prod.swap] at hxy
      rcases hxy with hp | ⟨d, hd, heq⟩
      · obtain ⟨hxm, hym, hne⟩ := hCycEdgeProps hLen_p hNodup_p hp
        refine ⟨hne, ?_, Or.inr ⟨hxm, hym, (x, y), hp, rfl⟩⟩
        rw [(hpFund_p x).mpr hxm, (hpFund_p y).mpr hym]
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        obtain ⟨hd1, hd2, hne⟩ := hCycEdgeProps hLen_m hNodup_m hd
        refine ⟨hne.symm, ?_, Or.inl ⟨hd2, hd1, d, hd, Finset.pair_comm d.2 d.1⟩⟩
        rw [(hpFund_m d.2).mpr hd2, (hpFund_m d.1).mpr hd1]
    intro u v huv
    rcases huv with h1 | h2
    · exact hOne h1
    · obtain ⟨hne, hx_eq, hcases⟩ := hOne h2
      refine ⟨hne.symm, hx_eq.symm, ?_⟩
      rcases hcases with ⟨hvm, hum, d, hd, hpair⟩ | ⟨hvp, hup, d, hd, hpair⟩
      · exact Or.inl ⟨hum, hvm, d, hd, (Finset.pair_comm u v).trans hpair⟩
      · exact Or.inr ⟨hup, hvp, d, hd, (Finset.pair_comm u v).trans hpair⟩

  have hThreeBdryDecomp : ∀ {v_u v_v : Fin K'.n} {f : Finset (Fin K'.n)},
      v_u ≠ v_v → v_u ∈ C'₂ → v_v ∈ C'₂ →
      K'.isBdryFace f → ({v_u, v_v} : Finset (Fin K'.n)) ⊆ f →
      ∃ w_f : Fin K'.n, w_f ∉ C'₂ ∧ f \ C'₂ = {w_f} ∧ f = {v_u, v_v, w_f} := by
    intro v_u v_v f hne hvuC hvvC hfb hsub
    have hsub_inter : ({v_u, v_v} : Finset (Fin K'.n)) ⊆ f ∩ C'₂ :=
      Finset.subset_inter hsub (by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hvuC
        · rw [Finset.mem_singleton.mp hz']; exact hvvC)
    have hcard_pair : ({v_u, v_v} : Finset (Fin K'.n)).card = 2 := Finset.card_pair hne
    have hle_inter : 2 ≤ (f ∩ C'₂).card := hcard_pair ▸ Finset.card_le_card hsub_inter
    have hsdiff_ne : (f \ C'₂).Nonempty := Finset.sdiff_nonempty.mpr (hBdryFaceNotSubC2 hfb)
    have hle_sdiff : 1 ≤ (f \ C'₂).card := Finset.one_le_card.mpr hsdiff_ne
    have hsum := Finset.card_inter_add_card_sdiff f C'₂
    rw [hfb.1] at hsum
    have hinter_card : (f ∩ C'₂).card = 2 := by omega
    have hsdiff_card : (f \ C'₂).card = 1 := by omega
    have hinter_eq : f ∩ C'₂ = {v_u, v_v} :=
      (Finset.eq_of_subset_of_card_le hsub_inter (by rw [hinter_card, hcard_pair])).symm
    obtain ⟨w_f, hw_f⟩ := Finset.card_eq_one.mp hsdiff_card
    have hw_in_sdiff : w_f ∈ f \ C'₂ := by rw [hw_f]; exact Finset.mem_singleton_self w_f
    have hw_notC : w_f ∉ C'₂ := (Finset.mem_sdiff.mp hw_in_sdiff).2
    refine ⟨w_f, hw_notC, hw_f, ?_⟩
    ext z
    by_cases hzC : z ∈ C'₂
    · have hzf : z ∈ f ↔ z ∈ f ∩ C'₂ := by simp [hzC]
      rw [hzf, hinter_eq]
      have hzw : z ≠ w_f := fun h => hw_notC (h ▸ hzC)
      simp [hzw]
    · have hzf : z ∈ f ↔ z ∈ f \ C'₂ := by simp [hzC]
      rw [hzf, hw_f]
      have hzu : z ≠ v_u := fun h => hzC (h ▸ hvuC)
      have hzv : z ≠ v_v := fun h => hzC (h ▸ hvvC)
      simp [hzu, hzv]

  have hEdgeFaceUniq : ∀ (u v : Fin N₂) (b : Bool),
      ((u, v) ∈ bdryDir ∨ (v, u) ∈ bdryDir) →
      ∃ f_end : Finset (Fin K'.n),
        (∃ w₀ : Fin K'.n, w₀ ∉ C'₂ ∧ cut2cSidePred h' c₁ b w₀ ∧
          f_end = {vMap u, vMap v, w₀}) ∧
        K'.isBdryFace f_end ∧
        (∀ f' : Finset (Fin K'.n),
          K'.isBdryFace f' →
          ({vMap u, vMap v} : Finset (Fin K'.n)) ⊆ f' →
          (∀ w ∈ f' \ C'₂, cut2cSidePred h' c₁ b w) →
          f' = f_end) := by
    intro u v b hbd
    obtain ⟨huv_ne, _, hcases⟩ := hBdryDirDecomp hbd
    let v_u := vMap u
    let v_v := vMap v
    have hv_ne : v_u ≠ v_v := fun h => huv_ne (hInj_vMap h)
    have hvuC : v_u ∈ C'₂ := hvMap_mem u
    have hvvC : v_v ∈ C'₂ := hvMap_mem v
    have hex_neg_pos : ∃ f_neg f_pos : Finset (Fin K'.n),
        K'.isBdryFace f_neg ∧ K'.isBdryFace f_pos ∧
        ({v_u, v_v} : Finset (Fin K'.n)) ⊆ f_neg ∧
        ({v_u, v_v} : Finset (Fin K'.n)) ⊆ f_pos ∧
        (∀ w ∈ f_neg \ C'₂, h' w < c₁) ∧ (∀ w ∈ f_pos \ C'₂, c₁ < h' w) := by
      rcases hcases with ⟨_, _, d, hd, hpair⟩ | ⟨_, _, d, hd, hpair⟩
      · obtain ⟨fn, fp, hfn, hfp, _, _, hsubn, hsubp, hn, hp⟩ := hBdryCycM d hd
        have hp_img : ({v_u, v_v} : Finset (Fin K'.n)) = {vMap d.1, vMap d.2} := by
          simpa [v_u, v_v] using congrArg (fun s : Finset (Fin N₂) => s.image vMap) hpair
        exact ⟨fn, fp, hfn, hfp, hp_img ▸ hsubn, hp_img ▸ hsubp, hn, hp⟩
      · obtain ⟨fn, fp, hfn, hfp, _, _, hsubn, hsubp, hn, hp⟩ := hBdryCycP d hd
        have hp_img : ({v_u, v_v} : Finset (Fin K'.n)) = {vMap d.1, vMap d.2} := by
          simpa [v_u, v_v] using congrArg (fun s : Finset (Fin N₂) => s.image vMap) hpair
        exact ⟨fn, fp, hfn, hfp, hp_img ▸ hsubn, hp_img ▸ hsubp, hn, hp⟩
    obtain ⟨f_neg, f_pos, hfb_neg, hfb_pos, hsub_neg, hsub_pos, hlt_neg, hgt_pos⟩ := hex_neg_pos
    obtain ⟨w_neg, hw_negC, hsdiff_neg, hfn_eq⟩ :=
      hThreeBdryDecomp hv_ne hvuC hvvC hfb_neg hsub_neg
    obtain ⟨w_pos, hw_posC, hsdiff_pos, hfp_eq⟩ :=
      hThreeBdryDecomp hv_ne hvuC hvvC hfb_pos hsub_pos
    have hw_neg_lt : h' w_neg < c₁ :=
      hlt_neg w_neg (by rw [hsdiff_neg]; exact Finset.mem_singleton_self w_neg)
    have hw_pos_gt : c₁ < h' w_pos :=
      hgt_pos w_pos (by rw [hsdiff_pos]; exact Finset.mem_singleton_self w_pos)
    have hw_ne_np : w_neg ≠ w_pos := by
      intro h; rw [h] at hw_neg_lt; linarith
    
    have hvu_bdry : ∃ f : Finset (Fin K'.n), K'.isBdryFace f ∧ v_u ∈ f :=
      ⟨f_neg, hfb_neg, hsub_neg (Finset.mem_insert_self v_u {v_v})⟩
    let lkTris := (K'.tets.filter (fun t => decide (v_u ∈ zhTetFinset t))).map
      (fun t => zhTetFinset t \ {v_u})
    obtain ⟨hDisk, hLkBdry, _⟩ := (hVertLink v_u).2 hvu_bdry
    have hMemBdryEdge : ∀ x : Fin K'.n, x ∉ C'₂ → K'.isBdryFace {v_u, v_v, x} →
        ({v_v, x} : Finset (Fin K'.n)) ∈ surf2BdryEdges K'.n lkTris := by
      intro x hxC hfb_x
      have hvx_ne : v_v ≠ x := fun h => hxC (h ▸ hvvC)
      have hux_ne : v_u ≠ x := fun h => hxC (h ▸ hvuC)
      rw [hLkBdry]
      refine ⟨Finset.card_pair hvx_ne, ?_, hfb_x⟩
      simp [hv_ne, hux_ne]
    have he_neg_bdry : ({v_v, w_neg} : Finset (Fin K'.n)) ∈ surf2BdryEdges K'.n lkTris :=
      hMemBdryEdge w_neg hw_negC (hfn_eq ▸ hfb_neg)
    have hvv_vert : v_v ∈ surf2Verts K'.n lkTris := by
      have he_edge : ({v_v, w_neg} : Finset (Fin K'.n)) ∈ surf2Edges K'.n lkTris :=
        (Finset.mem_filter.mp he_neg_bdry).1
      obtain ⟨_, g, hg_in, hsub_g⟩ := (Finset.mem_filter.mp he_edge).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v_v, g, hg_in,
        hsub_g (Finset.mem_insert_self v_v {w_neg})⟩
    let lkEdges := (lkTris.filter (fun g => decide (v_v ∈ g))).map (fun g => g \ {v_v})
    let lkVerts := Finset.univ.filter (fun y : Fin K'.n => ∃ s ∈ lkEdges, y ∈ s)
    let S_deg1 := lkVerts.filter (fun y => (lkEdges.filter (fun s => decide (y ∈ s))).length = 1)
    have hDiskVert := (hDisk.2.2.2.2.1 v_v hvv_vert).2.1
      ⟨{v_v, w_neg}, he_neg_bdry, Finset.mem_insert_self v_v {w_neg}⟩
    have hSdeg1_card : S_deg1.card = 2 := hDiskVert.1
    have hInSdeg1 : ∀ x : Fin K'.n, x ∉ C'₂ → K'.isBdryFace {v_u, v_v, x} → x ∈ S_deg1 := by
      intro x hxC hfb_x
      have hx_ne_vv : x ≠ v_v := fun h => hxC (h ▸ hvvC)
      have he_bdry := hMemBdryEdge x hxC hfb_x
      obtain ⟨he_edge, hlen_one⟩ := Finset.mem_filter.mp he_bdry
      obtain ⟨_, g₀, hg₀_in, hsub_g₀⟩ := (Finset.mem_filter.mp he_edge).2
      have hvv_g₀ : v_v ∈ g₀ := hsub_g₀ (Finset.mem_insert_self v_v {x})
      have hx_g₀ : x ∈ g₀ := hsub_g₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self x))
      have hx_lkVert : x ∈ lkVerts := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, g₀ \ {v_v}, ?_, ?_⟩
        · exact List.mem_map.mpr ⟨g₀, List.mem_filter.mpr ⟨hg₀_in, decide_eq_true hvv_g₀⟩, rfl⟩
        · exact Finset.mem_sdiff.mpr ⟨hx_g₀, fun h => hx_ne_vv (Finset.mem_singleton.mp h)⟩
      have hlen_eq : (lkEdges.filter (fun s => decide (x ∈ s))).length =
          (lkTris.filter (fun g => decide (({v_v, x} : Finset (Fin K'.n)) ⊆ g))).length := by
        dsimp only [lkEdges]
        rw [List.filter_map, List.length_map, List.filter_filter]
        refine congrArg List.length (congrArg (fun p => List.filter p lkTris) (funext fun g => ?_))
        by_cases hvv : v_v ∈ g
        · by_cases hxg : x ∈ g
          · have hsub_pair : ({v_v, x} : Finset (Fin K'.n)) ⊆ g := by
              intro z hz
              rcases Finset.mem_insert.mp hz with hzv | hz'
              · rw [hzv]; exact hvv
              · rw [Finset.mem_singleton.mp hz']; exact hxg
            simp [hvv, hxg, hx_ne_vv, hsub_pair]
          · have hnot_sub : ¬ (({v_v, x} : Finset (Fin K'.n)) ⊆ g) := fun hs =>
              hxg (hs (Finset.mem_insert_of_mem (Finset.mem_singleton_self x)))
            simp [hvv, hxg, hnot_sub]
        · have hnot_sub : ¬ (({v_v, x} : Finset (Fin K'.n)) ⊆ g) := fun hs =>
            hvv (hs (Finset.mem_insert_self v_v {x}))
          simp [hvv, hnot_sub]
      exact Finset.mem_filter.mpr ⟨hx_lkVert, hlen_eq.trans hlen_one⟩
    have hPairSub : ({w_neg, w_pos} : Finset (Fin K'.n)) ⊆ S_deg1 := by
      intro z hz
      rcases Finset.mem_insert.mp hz with hzw | hz'
      · rw [hzw]
        exact hInSdeg1 w_neg hw_negC (hfn_eq ▸ hfb_neg)
      · rw [Finset.mem_singleton.mp hz']
        exact hInSdeg1 w_pos hw_posC (hfp_eq ▸ hfb_pos)
    have hSdeg1_eq : S_deg1 = {w_neg, w_pos} :=
      (Finset.eq_of_subset_of_card_le hPairSub
        (by rw [hSdeg1_card, Finset.card_pair hw_ne_np])).symm
    cases b
    · refine ⟨f_neg, ⟨w_neg, hw_negC, hw_neg_lt, hfn_eq⟩, hfb_neg, fun f' hfb' hsub' hside' => ?_⟩
      obtain ⟨w', hw'C, hsdiff', hf'_eq⟩ := hThreeBdryDecomp hv_ne hvuC hvvC hfb' hsub'
      have hw'_in : w' ∈ ({w_neg, w_pos} : Finset (Fin K'.n)) :=
        hSdeg1_eq ▸ hInSdeg1 w' hw'C (hf'_eq ▸ hfb')
      have hw'_lt : h' w' < c₁ :=
        hside' w' (by rw [hsdiff']; exact Finset.mem_singleton_self w')
      rcases Finset.mem_insert.mp hw'_in with rfl | hw'_pos
      · exact hf'_eq.trans hfn_eq.symm
      · rw [Finset.mem_singleton.mp hw'_pos] at hw'_lt
        linarith
    · refine ⟨f_pos, ⟨w_pos, hw_posC, hw_pos_gt, hfp_eq⟩, hfb_pos, fun f' hfb' hsub' hside' => ?_⟩
      obtain ⟨w', hw'C, hsdiff', hf'_eq⟩ := hThreeBdryDecomp hv_ne hvuC hvvC hfb' hsub'
      have hw'_in : w' ∈ ({w_neg, w_pos} : Finset (Fin K'.n)) :=
        hSdeg1_eq ▸ hInSdeg1 w' hw'C (hf'_eq ▸ hfb')
      have hw'_gt : c₁ < h' w' :=
        hside' w' (by rw [hsdiff']; exact Finset.mem_singleton_self w')
      rcases Finset.mem_insert.mp hw'_in with rfl | hw'_pos
      · linarith
      · rw [Finset.mem_singleton.mp hw'_pos] at hf'_eq
        exact hf'_eq.trans hfp_eq.symm

  
  have hAddCircleEqIff : ∀ a b : ℝ,
      (QuotientAddGroup.mk a : AddCircle (1 : ℝ)) = QuotientAddGroup.mk b ↔
        ∃ n : ℤ, a - b = (n : ℝ) := by
    intro a b
    rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, AddCircle.coe_eq_zero_iff]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n, by simpa [zsmul_eq_mul, mul_one] using hn.symm⟩
    · rintro ⟨n, hn⟩
      exact ⟨n, by simpa [zsmul_eq_mul, mul_one] using hn.symm⟩

  have hAddCircleInjLtOne : ∀ {x y : ℝ},
      (QuotientAddGroup.mk (s₂ * x) : AddCircle (1 : ℝ)) = QuotientAddGroup.mk (s₂ * y) →
      |x - y| < 1 → x = y := by
    intro x y hmk hlt
    obtain ⟨n, hn⟩ := (hAddCircleEqIff (s₂ * x) (s₂ * y)).mp hmk
    have hmul : s₂ * (x - y) = (n : ℝ) := by linarith
    have habs : |(n : ℝ)| < 1 := by
      rw [← hmul, abs_mul, hs₂_abs, one_mul]
      exact hlt
    obtain ⟨hlo, hhi⟩ := abs_lt.mp habs
    have hn_lo : (-1 : ℤ) < n := by exact_mod_cast hlo
    have hn_hi : n < (1 : ℤ) := by exact_mod_cast hhi
    have hn0 : n = 0 := by omega
    rw [hn0, Int.cast_zero] at hmul
    rcases mul_eq_zero.mp hmul with hs0 | hxy0
    · exact absurd hs0 hs₂_ne
    · linarith

  have hTetReadoutInv : ∀ {t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n},
      t ∈ K'.tets →
      ∀ {w : Fin K'.n → ℝ}, w ∈ zhSimplexCarrier K'.n (zhTetFinset t) →
        mheTetReadout t w ∈ stdTetSet3 ∧ zhStdTetEmbed K'.n t (mheTetReadout t w) = w := by
    intro t ht w hw
    have hcard4 : (zhTetFinset t).card = 4 := hTetCard4 t ht
    have hcard_le3 : ∀ a b c : Fin K'.n, ({a, b, c} : Finset (Fin K'.n)).card ≤ 3 := by
      intro a b c
      calc ({a, b, c} : Finset (Fin K'.n)).card
          ≤ ({b, c} : Finset (Fin K'.n)).card + 1 := Finset.card_insert_le a {b, c}
        _ ≤ ({c} : Finset (Fin K'.n)).card + 1 + 1 :=
            Nat.add_le_add_right (Finset.card_insert_le b {c}) 1
        _ = 3 := by simp
    have h01 : t.1 ≠ t.2.1 := by
      intro h
      have heq : zhTetFinset t = {t.2.1, t.2.2.1, t.2.2.2} := by
        ext z; simp [zhTetFinset, h]
      have hle := hcard_le3 t.2.1 t.2.2.1 t.2.2.2
      rw [← heq, hcard4] at hle; omega
    have h02 : t.1 ≠ t.2.2.1 := by
      intro h
      have heq : zhTetFinset t = {t.2.1, t.2.2.1, t.2.2.2} := by
        ext z; simp [zhTetFinset, h]
      have hle := hcard_le3 t.2.1 t.2.2.1 t.2.2.2
      rw [← heq, hcard4] at hle; omega
    have h03 : t.1 ≠ t.2.2.2 := by
      intro h
      have heq : zhTetFinset t = {t.2.1, t.2.2.1, t.2.2.2} := by
        ext z; simp [zhTetFinset, h]
      have hle := hcard_le3 t.2.1 t.2.2.1 t.2.2.2
      rw [← heq, hcard4] at hle; omega
    have h12 : t.2.1 ≠ t.2.2.1 := by
      intro h
      have heq : zhTetFinset t = {t.1, t.2.2.1, t.2.2.2} := by
        ext z; simp [zhTetFinset, h]
      have hle := hcard_le3 t.1 t.2.2.1 t.2.2.2
      rw [← heq, hcard4] at hle; omega
    have h13 : t.2.1 ≠ t.2.2.2 := by
      intro h
      have heq : zhTetFinset t = {t.1, t.2.2.1, t.2.2.2} := by
        ext z; simp [zhTetFinset, h]
      have hle := hcard_le3 t.1 t.2.2.1 t.2.2.2
      rw [← heq, hcard4] at hle; omega
    have h23 : t.2.2.1 ≠ t.2.2.2 := by
      intro h
      have heq : zhTetFinset t = {t.1, t.2.1, t.2.2.2} := by
        ext z; simp [zhTetFinset, h]
      have hle := hcard_le3 t.1 t.2.1 t.2.2.2
      rw [← heq, hcard4] at hle; omega
    have hsum_tet : w t.1 + (w t.2.1 + (w t.2.2.1 + w t.2.2.2)) = 1 := by
      have hsub_sum : ∑ i ∈ zhTetFinset t, w i = ∑ i : Fin K'.n, w i :=
        Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hw.2.2 i hi)
      rw [hw.2.1] at hsub_sum
      dsimp only [zhTetFinset] at hsub_sum
      rw [Finset.sum_insert (by simp [h01, h02, h03]),
          Finset.sum_insert (by simp [h12, h13]),
          Finset.sum_insert (by simp [h23]),
          Finset.sum_singleton] at hsub_sum
      exact hsub_sum
    have hq0 : (mheTetReadout t w) 0 = w t.2.1 := by
      simp [mheTetReadout, BraidClosure.mkR3]
    have hq1 : (mheTetReadout t w) 1 = w t.2.2.1 := by
      simp [mheTetReadout, BraidClosure.mkR3]
    have hq2 : (mheTetReadout t w) 2 = w t.2.2.2 := by
      simp [mheTetReadout, BraidClosure.mkR3, (by decide : (2 : ℕ) ≠ 0), (by decide : (2 : ℕ) ≠ 1)]
    refine ⟨?_, ?_⟩
    · simp only [stdTetSet3, Set.mem_setOf_eq, hq0, hq1, hq2]
      exact ⟨hw.1 t.2.1, hw.1 t.2.2.1, hw.1 t.2.2.2, by linarith [hw.1 t.1]⟩
    · ext i
      simp only [zhStdTetEmbed, zhTetBaryComb, hq0, hq1, hq2,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1_w : 1 - w t.2.1 - w t.2.2.1 - w t.2.2.2 = w t.1 := by linarith
      rw [h1_w]
      by_cases hi0 : i = t.1
      · subst hi0
        simp [Pi.single_eq_same, Pi.single_eq_of_ne h01, Pi.single_eq_of_ne h02,
          Pi.single_eq_of_ne h03]
      · by_cases hi1 : i = t.2.1
        · subst hi1
          simp [Pi.single_eq_same, Pi.single_eq_of_ne hi0, Pi.single_eq_of_ne h12,
            Pi.single_eq_of_ne h13]
        · by_cases hi2 : i = t.2.2.1
          · subst hi2
            simp [Pi.single_eq_same, Pi.single_eq_of_ne hi0, Pi.single_eq_of_ne hi1,
              Pi.single_eq_of_ne h23]
          · by_cases hi3 : i = t.2.2.2
            · subst hi3
              simp [Pi.single_eq_same, Pi.single_eq_of_ne hi0, Pi.single_eq_of_ne hi1,
                Pi.single_eq_of_ne hi2]
            · have hnot : i ∉ zhTetFinset t := by simp [zhTetFinset, hi0, hi1, hi2, hi3]
              simp [Pi.single_eq_of_ne hi0, Pi.single_eq_of_ne hi1,
                Pi.single_eq_of_ne hi2, Pi.single_eq_of_ne hi3, hw.2.2 i hnot]

  have hmAffSub : ∀ (m : R3 →ᵃ[ℝ] ℝ) (x y : R3),
      m x - m y = m.linear x - m.linear y := by
    intro m x y
    have hx : m (x +ᵥ (0 : R3)) = m.linear x +ᵥ m 0 := m.map_vadd 0 x
    have hy : m (y +ᵥ (0 : R3)) = m.linear y +ᵥ m 0 := m.map_vadd 0 y
    simp only [vadd_eq_add, add_zero] at hx hy
    linarith

  have hex_mAut : ∃ (mOfTet : (t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) →
        t ∈ K'.tets → R3 →ᵃ[ℝ] ℝ)
      (A_ut : Fin N₂ → (t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) →
        t ∈ K'.tets → (Fin K'.n → ℝ) → ℝ),
      (∀ (t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) (ht : t ∈ K'.tets),
        (∀ u ∈ stdTetSet3, ∀ v ∈ stdTetSet3, |mOfTet t ht u - mOfTet t ht v| < 1 / 8) ∧
        (∀ u ∈ stdTetSet3, y₂' (zhStdTetEmbed K'.n t u) = QuotientAddGroup.mk (mOfTet t ht u))) ∧
      (∀ (u : Fin N₂) (t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n)
        (ht : t ∈ K'.tets) (w₁ w₂ : Fin K'.n → ℝ),
        A_ut u t ht w₁ - A_ut u t ht w₂ =
          s₂ * (mOfTet t ht (mheTetReadout t w₁) - mOfTet t ht (mheTetReadout t w₂))) ∧
      (∀ (u : Fin N₂) (t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n)
        (ht : t ∈ K'.tets) (a c : ℝ) (x₀ x₁ : Fin K'.n → ℝ),
        a + c = 1 →
        A_ut u t ht (a • x₀ + c • x₁) = a * A_ut u t ht x₀ + c * A_ut u t ht x₁) ∧
      (∀ (u : Fin N₂) (t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n)
        (ht : t ∈ K'.tets) (α₀ α₁ α₂ : ℝ) (x₀ x₁ x₂ : Fin K'.n → ℝ),
        α₀ + α₁ + α₂ = 1 →
        A_ut u t ht (α₀ • x₀ + α₁ • x₁ + α₂ • x₂) =
          α₀ * A_ut u t ht x₀ + α₁ * A_ut u t ht x₁ + α₂ * A_ut u t ht x₂) ∧
      (∀ (u : Fin N₂), (u ∈ cyc₂_m ∨ u ∈ cyc₂_p) →
        ∀ (t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) (ht : t ∈ K'.tets),
          vMap u ∈ zhTetFinset t →
          A_ut u t ht (Pi.single (vMap u) (1 : ℝ)) = (pFund u).2 ∧
          (∀ w ∈ zhSimplexCarrier K'.n (zhTetFinset t),
            |A_ut u t ht w - (pFund u).2| < 1 / 8 ∧
            y₂' w = QuotientAddGroup.mk (s₂ * A_ut u t ht w))) := by
    let mOfTet : (t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) → t ∈ K'.tets → R3 →ᵃ[ℝ] ℝ :=
      fun t ht => Classical.choose (Classical.choose_spec (hTetLift t ht))
    have hmProps : ∀ (t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) (ht : t ∈ K'.tets),
        (∀ u ∈ stdTetSet3, ∀ v ∈ stdTetSet3, |mOfTet t ht u - mOfTet t ht v| < 1 / 8) ∧
        (∀ u ∈ stdTetSet3, y₂' (zhStdTetEmbed K'.n t u) = QuotientAddGroup.mk (mOfTet t ht u)) := by
      intro t ht
      obtain ⟨h1, h2⟩ := Classical.choose_spec (Classical.choose_spec (hTetLift t ht))
      exact ⟨fun u hu v hv => (h1 u hu v hv).2, fun u hu => (h2 u hu).2⟩
    let A_ut : Fin N₂ → (t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) →
        t ∈ K'.tets → (Fin K'.n → ℝ) → ℝ :=
      fun u t ht w =>
        (pFund u).2 + s₂ * ((mOfTet t ht).linear (mheTetReadout t w) -
          (mOfTet t ht).linear (mheTetReadout t (Pi.single (vMap u) (1 : ℝ))))
    refine ⟨mOfTet, A_ut, hmProps, ?_, ?_, ?_, ?_⟩
    · intro u t ht w₁ w₂
      dsimp only [A_ut]
      calc ((pFund u).2 + s₂ * ((mOfTet t ht).linear (mheTetReadout t w₁) -
              (mOfTet t ht).linear (mheTetReadout t (Pi.single (vMap u) 1)))) -
            ((pFund u).2 + s₂ * ((mOfTet t ht).linear (mheTetReadout t w₂) -
              (mOfTet t ht).linear (mheTetReadout t (Pi.single (vMap u) 1))))
          = s₂ * ((mOfTet t ht).linear (mheTetReadout t w₁) -
              (mOfTet t ht).linear (mheTetReadout t w₂)) := by ring
        _ = s₂ * (mOfTet t ht (mheTetReadout t w₁) -
              mOfTet t ht (mheTetReadout t w₂)) := by rw [← hmAffSub]
    · intro u t ht a c x₀ x₁ hac
      dsimp only [A_ut]
      simp only [map_add, map_smul, smul_eq_mul]
      calc (pFund u).2 + s₂ * ((a * (mOfTet t ht).linear (mheTetReadout t x₀) +
              c * (mOfTet t ht).linear (mheTetReadout t x₁)) -
              (mOfTet t ht).linear (mheTetReadout t (Pi.single (vMap u) 1)))
          = (a + c) * (pFund u).2 + s₂ * ((a * (mOfTet t ht).linear (mheTetReadout t x₀) +
              c * (mOfTet t ht).linear (mheTetReadout t x₁)) -
              (a + c) * (mOfTet t ht).linear (mheTetReadout t (Pi.single (vMap u) 1))) := by
            rw [hac]; ring
        _ = _ := by ring
    · intro u t ht α₀ α₁ α₂ x₀ x₁ x₂ hsum
      dsimp only [A_ut]
      simp only [map_add, map_smul, smul_eq_mul]
      calc (pFund u).2 + s₂ * ((α₀ * (mOfTet t ht).linear (mheTetReadout t x₀) +
              α₁ * (mOfTet t ht).linear (mheTetReadout t x₁) +
              α₂ * (mOfTet t ht).linear (mheTetReadout t x₂)) -
              (mOfTet t ht).linear (mheTetReadout t (Pi.single (vMap u) 1)))
          = (α₀ + α₁ + α₂) * (pFund u).2 + s₂ * ((α₀ * (mOfTet t ht).linear (mheTetReadout t x₀) +
              α₁ * (mOfTet t ht).linear (mheTetReadout t x₁) +
              α₂ * (mOfTet t ht).linear (mheTetReadout t x₂)) -
              (α₀ + α₁ + α₂) * (mOfTet t ht).linear (mheTetReadout t (Pi.single (vMap u) 1))) := by
            rw [hsum]; ring
        _ = _ := by ring
    · intro u hu_bdry t ht hvu_t
      obtain ⟨hm_dist, hm_y2⟩ := hmProps t ht
      obtain ⟨hq_u, hemb_u⟩ := hTetReadoutInv ht (hSingleCarrier hvu_t)
      refine ⟨by simp [A_ut], fun w hw => ?_⟩
      obtain ⟨hq_w, hemb_w⟩ := hTetReadoutInv ht hw
      have hAut_eq : A_ut u t ht w = (pFund u).2 +
          s₂ * (mOfTet t ht (mheTetReadout t w) -
            mOfTet t ht (mheTetReadout t (Pi.single (vMap u) 1))) := by
        dsimp only [A_ut]
        rw [← hmAffSub]
      refine ⟨?_, ?_⟩
      · rw [hAut_eq, add_sub_cancel_left, abs_mul, hs₂_abs, one_mul]
        exact hm_dist _ hq_w _ hq_u
      · have hy2_u :
            (QuotientAddGroup.mk (mOfTet t ht (mheTetReadout t (Pi.single (vMap u) 1))) :
              AddCircle (1 : ℝ)) =
            QuotientAddGroup.mk (s₂ * (pFund u).2) :=
          (hm_y2 _ hq_u).symm.trans ((congrArg y₂' hemb_u).trans ((hVertBdry u).2.2.2 hu_bdry))
        obtain ⟨n₀, hn₀⟩ := (hAddCircleEqIff _ _).mp hy2_u.symm
        have hy2_w : y₂' w = QuotientAddGroup.mk (mOfTet t ht (mheTetReadout t w)) :=
          (congrArg y₂' hemb_w.symm).trans (hm_y2 _ hq_w)
        rw [hy2_w]
        refine ((hAddCircleEqIff _ _).mpr ⟨n₀, ?_⟩).symm
        rw [hAut_eq]
        calc s₂ * ((pFund u).2 + s₂ * (mOfTet t ht (mheTetReadout t w) -
                mOfTet t ht (mheTetReadout t (Pi.single (vMap u) 1)))) -
              mOfTet t ht (mheTetReadout t w)
            = s₂ * (pFund u).2 - mOfTet t ht (mheTetReadout t (Pi.single (vMap u) 1)) +
              (s₂ * s₂ - 1) * (mOfTet t ht (mheTetReadout t w) -
                mOfTet t ht (mheTetReadout t (Pi.single (vMap u) 1))) := by ring
          _ = (n₀ : ℝ) := by rw [hs₂_sq, hn₀]; ring
  obtain ⟨mOfTet, A_ut, hmOfTetProps, hAut_sub, hAut_combo2, hAut_combo3, hAut_props⟩ := hex_mAut

  have hex_Zstar : ∃ Z_star : Fin N₂ → (Fin K'.n → ℝ) → ℝ,
      ∀ (u : Fin N₂), (u ∈ cyc₂_m ∨ u ∈ cyc₂_p) →
      ∀ (t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) (ht : t ∈ K'.tets),
        vMap u ∈ zhTetFinset t →
        ∀ w ∈ zhSimplexCarrier K'.n (zhTetFinset t),
          Z_star u w = A_ut u t ht w := by
    let Z_s : Fin N₂ → (Fin K'.n → ℝ) → ℝ := fun u w =>
      @dite ℝ ((u ∈ cyc₂_m ∨ u ∈ cyc₂_p) ∧
          ∃ t ∈ K'.tets, vMap u ∈ zhTetFinset t ∧ w ∈ zhSimplexCarrier K'.n (zhTetFinset t))
        (Classical.propDecidable _)
        (fun h =>
          let t := Classical.choose h.2
          let ht := (Classical.choose_spec h.2).1
          A_ut u t ht w)
        (fun _ => (pFund u).2)
    refine ⟨Z_s, fun u hu_bdry t ht hvu_t w hw => ?_⟩
    have hex : (u ∈ cyc₂_m ∨ u ∈ cyc₂_p) ∧
        ∃ t' ∈ K'.tets, vMap u ∈ zhTetFinset t' ∧ w ∈ zhSimplexCarrier K'.n (zhTetFinset t') :=
      ⟨hu_bdry, t, ht, hvu_t, hw⟩
    dsimp only [Z_s]
    rw [dif_pos hex]
    let t₀_c := Classical.choose hex.2
    obtain ⟨ht₀_c, hvu_c, hw_c⟩ := Classical.choose_spec hex.2
    obtain ⟨hb1, hy1⟩ := (hAut_props u hu_bdry t₀_c ht₀_c hvu_c).2 w hw_c
    obtain ⟨hb2, hy2⟩ := (hAut_props u hu_bdry t ht hvu_t).2 w hw
    refine hAddCircleInjLtOne (hy1.symm.trans hy2) ?_
    rcases abs_lt.mp hb1 with ⟨h1a, h1b⟩
    rcases abs_lt.mp hb2 with ⟨h2a, h2b⟩
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  obtain ⟨Z_star, hZstar_eq_Aut⟩ := hex_Zstar

  
  have hPickVert : ∀ {x y z : Fin N₂} {kx ky kz km : ℤ} {M : ℝ × ℝ},
      x ≠ y → x ≠ z →
      M = cut2eAddZ1 (pFund x) km →
      M ∈ ({cut2eAddZ1 (pFund x) kx, cut2eAddZ1 (pFund y) ky, cut2eAddZ1 (pFund z) kz} :
        Set (ℝ × ℝ)) →
      M = cut2eAddZ1 (pFund x) kx := by
    intro x y z kx ky kz km M hxy hxz hM hMem
    rcases hMem with h1 | h2 | h3
    · exact h1
    · exfalso; exact hxy (hLiftInj x y km ky (hM.symm.trans h2)).1
    · exfalso; exact hxz (hLiftInj x z km kz (hM.symm.trans h3)).1

  have hTriLiftDetEq : ∀ {a b c : Fin N₂} {P Q R : ℝ × ℝ}
      {ka kb kc : ℤ} {τ : CombTri N₂} {k : ℤ},
      τ ∈ tris₂ →
      P = cut2eAddZ1 (pFund a) ka →
      Q = cut2eAddZ1 (pFund b) kb →
      R = cut2eAddZ1 (pFund c) kc →
      (a, b, c) ∈ [(τ.1, τ.2.1, τ.2.2), (τ.2.1, τ.2.2, τ.1), (τ.2.2, τ.1, τ.2.1)] →
      tri2Verts (cut2eLiftTri2D pFund sh₁ sh₂ τ k) = {P, Q, R} →
      det2D ((cut2eLiftTri2D pFund sh₁ sh₂ τ k).2.1 - (cut2eLiftTri2D pFund sh₁ sh₂ τ k).1)
            ((cut2eLiftTri2D pFund sh₁ sh₂ τ k).2.2 - (cut2eLiftTri2D pFund sh₁ sh₂ τ k).1) =
        det2D (Q - P) (R - P) := by
    intro a b c P Q R ka kb kc τ k hτ hP hQ hR hmem hverts
    obtain ⟨hne12, hne23, hne31⟩ := hTriDistinct τ hτ
    let T := cut2eLiftTri2D pFund sh₁ sh₂ τ k
    have hT1_in : T.1 ∈ ({P, Q, R} : Set (ℝ × ℝ)) := by
      rw [← hverts]; exact Set.mem_insert T.1 _
    have hT2_in : T.2.1 ∈ ({P, Q, R} : Set (ℝ × ℝ)) := by
      rw [← hverts]; exact Set.mem_insert_of_mem _ (Set.mem_insert T.2.1 _)
    have hT3_in : T.2.2 ∈ ({P, Q, R} : Set (ℝ × ℝ)) := by
      rw [← hverts]
      exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton T.2.2))
    have hSet1 : ({P, Q, R} : Set (ℝ × ℝ)) =
        {cut2eAddZ1 (pFund a) ka, cut2eAddZ1 (pFund b) kb, cut2eAddZ1 (pFund c) kc} := by
      rw [hP, hQ, hR]
    have hSet2 : ({P, Q, R} : Set (ℝ × ℝ)) =
        {cut2eAddZ1 (pFund b) kb, cut2eAddZ1 (pFund c) kc, cut2eAddZ1 (pFund a) ka} := by
      rw [hP, hQ, hR]; ext z; simp; tauto
    have hSet3 : ({P, Q, R} : Set (ℝ × ℝ)) =
        {cut2eAddZ1 (pFund c) kc, cut2eAddZ1 (pFund a) ka, cut2eAddZ1 (pFund b) kb} := by
      rw [hP, hQ, hR]; ext z; simp; tauto
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with heq1 | heq2 | heq3
    · obtain ⟨rfl, hbc⟩ := Prod.mk.inj heq1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hbc
      have h1 : T.1 = P := (hPickVert hne12 hne31.symm rfl (hSet1 ▸ hT1_in)).trans hP.symm
      have h2 : T.2.1 = Q := (hPickVert hne23 hne12.symm rfl (hSet2 ▸ hT2_in)).trans hQ.symm
      have h3 : T.2.2 = R := (hPickVert hne31 hne23.symm rfl (hSet3 ▸ hT3_in)).trans hR.symm
      change det2D (T.2.1 - T.1) (T.2.2 - T.1) = _
      rw [h1, h2, h3]
    · obtain ⟨rfl, hbc⟩ := Prod.mk.inj heq2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hbc
      have h1 : T.1 = R := (hPickVert hne12 hne31.symm rfl (hSet3 ▸ hT1_in)).trans hR.symm
      have h2 : T.2.1 = P := (hPickVert hne23 hne12.symm rfl (hSet1 ▸ hT2_in)).trans hP.symm
      have h3 : T.2.2 = Q := (hPickVert hne31 hne23.symm rfl (hSet2 ▸ hT3_in)).trans hQ.symm
      change det2D (T.2.1 - T.1) (T.2.2 - T.1) = _
      rw [h1, h2, h3]
      dsimp [det2D]; ring
    · obtain ⟨rfl, hbc⟩ := Prod.mk.inj heq3
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hbc
      have h1 : T.1 = Q := (hPickVert hne12 hne31.symm rfl (hSet2 ▸ hT1_in)).trans hQ.symm
      have h2 : T.2.1 = R := (hPickVert hne23 hne12.symm rfl (hSet3 ▸ hT2_in)).trans hR.symm
      have h3 : T.2.2 = P := (hPickVert hne31 hne23.symm rfl (hSet1 ▸ hT3_in)).trans hP.symm
      change det2D (T.2.1 - T.1) (T.2.2 - T.1) = _
      rw [h1, h2, h3]
      dsimp [det2D]; ring

  have hZstar_bdry_edge : ∀ (u : Fin N₂) (i : Fin (usOf u).length),
      let v := (usOf u)[i.val]'i.isLt
      let B := cut2eAddZ1 (pFund v) (shOf u i)
      ((u, v) ∈ bdryDir ∨ (v, u) ∈ bdryDir) →
      ∀ (t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) (ht : t ∈ K'.tets),
      ∀ w₀ ∈ zhTetFinset t \ C'₂,
        ({vMap u, vMap v, w₀} : Finset (Fin K'.n)) ⊆ zhTetFinset t →
        Z_star u (Pi.single (vMap v) (1 : ℝ)) = B.2 ∧
        (∀ w ∈ zhSimplexCarrier K'.n (zhTetFinset t),
          Z_star v w = Z_star u w - (shOf u i : ℝ)) ∧
        |Z_star u (cut2cFlagPt K'.n h' c₁ δ C'₂ {vMap u, vMap v, w₀}) -
            ((pFund u).2 + B.2) / 2| < (1 / 64) * |B.2 - (pFund u).2| := by
    intro u i v B hbd t ht w₀ hw₀_sdiff hsub_t
    obtain ⟨huv_ne, hx_eq, hcases⟩ := hBdryDirDecomp hbd
    have hu_bdry : u ∈ cyc₂_m ∨ u ∈ cyc₂_p := by
      rcases hcases with ⟨hum, _, _⟩ | ⟨hup, _, _⟩
      · exact Or.inl hum
      · exact Or.inr hup
    have hv_bdry : v ∈ cyc₂_m ∨ v ∈ cyc₂_p := by
      rcases hcases with ⟨_, hvm, _⟩ | ⟨_, hvp, _⟩
      · exact Or.inl hvm
      · exact Or.inr hvp
    have hv_ne : vMap u ≠ vMap v := fun h => huv_ne (hInj_vMap h)
    have hvu_t : vMap u ∈ zhTetFinset t :=
      hsub_t (Finset.mem_insert_self (vMap u) {vMap v, w₀})
    have hvv_t : vMap v ∈ zhTetFinset t :=
      hsub_t (Finset.mem_insert_of_mem (Finset.mem_insert_self (vMap v) {w₀}))
    have hw₀_t : w₀ ∈ zhTetFinset t := (Finset.mem_sdiff.mp hw₀_sdiff).1
    have hw₀_notC : w₀ ∉ C'₂ := (Finset.mem_sdiff.mp hw₀_sdiff).2
    have hne_C2 : (zhTetFinset t ∩ C'₂).Nonempty :=
      ⟨vMap u, Finset.mem_inter.mpr ⟨hvu_t, hvMap_mem u⟩⟩
    have h3δ_w₀ : 3 * δ ≤ |h' w₀ - c₁| := (hTetNearC2 t ht hne_C2).2.2.1 w₀ hw₀_sdiff
    
    have hev_tet : Pi.single (vMap v) (1 : ℝ) ∈ zhSimplexCarrier K'.n (zhTetFinset t) :=
      hSingleCarrier hvv_t
    have hZu_ev_eq : Z_star u (Pi.single (vMap v) (1 : ℝ)) =
        A_ut u t ht (Pi.single (vMap v) (1 : ℝ)) :=
      hZstar_eq_Aut u hu_bdry t ht hvu_t _ hev_tet
    obtain ⟨hAut_ev_lt, hy2_ev⟩ := (hAut_props u hu_bdry t ht hvu_t).2 _ hev_tet
    have hy2_ev_B : y₂' (Pi.single (vMap v) (1 : ℝ)) = QuotientAddGroup.mk (s₂ * B.2) := by
      rw [(hVertBdry v).2.2.2 hv_bdry]
      rcases hs₂_pm with rfl | rfl
      · refine (hAddCircleEqIff _ _).mpr ⟨-(shOf u i), ?_⟩
        dsimp only [B, cut2eAddZ1]
        push_cast
        ring
      · refine (hAddCircleEqIff _ _).mpr ⟨shOf u i, ?_⟩
        dsimp only [B, cut2eAddZ1]
        push_cast
        ring
    have hBz_lt : |(B - pFund u).2| < 1 / 3 := (hFanDistSymm u i).2.1
    have hZu_ev_B : Z_star u (Pi.single (vMap v) (1 : ℝ)) = B.2 := by
      rw [hZu_ev_eq]
      refine hAddCircleInjLtOne (hy2_ev.symm.trans hy2_ev_B) ?_
      change |A_ut u t ht (Pi.single (vMap v) (1 : ℝ)) - B.2| < 1
      have hBz_lt' : |B.2 - (pFund u).2| < 1 / 3 := hBz_lt
      rcases abs_lt.mp hAut_ev_lt with ⟨ha1, ha2⟩
      rcases abs_lt.mp hBz_lt' with ⟨hb1, hb2⟩
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    
    have hShiftTet : ∀ w ∈ zhSimplexCarrier K'.n (zhTetFinset t),
        Z_star v w = Z_star u w - (shOf u i : ℝ) := by
      intro w hw
      rw [hZstar_eq_Aut v hv_bdry t ht hvv_t w hw,
          hZstar_eq_Aut u hu_bdry t ht hvu_t w hw]
      have hsub_eq : A_ut v t ht w - A_ut v t ht (Pi.single (vMap v) 1) =
          A_ut u t ht w - A_ut u t ht (Pi.single (vMap v) 1) :=
        (hAut_sub v t ht w _).trans (hAut_sub u t ht w _).symm
      have hv_self : A_ut v t ht (Pi.single (vMap v) 1) = (pFund v).2 :=
        (hAut_props v hv_bdry t ht hvv_t).1
      have hu_ev : A_ut u t ht (Pi.single (vMap v) 1) = (pFund v).2 + (shOf u i : ℝ) := by
        rw [← hZu_ev_eq, hZu_ev_B]; rfl
      linarith
    
    refine ⟨hZu_ev_B, hShiftTet, ?_⟩
    have hcu_tet : cut2cCrossPt K'.n h' c₁ δ (vMap u) w₀ ∈
        zhSimplexCarrier K'.n (zhTetFinset t) :=
      hCarrierMono (by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hvu_t
        · rw [Finset.mem_singleton.mp hz']; exact hw₀_t) (hCrossCarrier h3δ_w₀)
    have hcv_tet : cut2cCrossPt K'.n h' c₁ δ (vMap v) w₀ ∈
        zhSimplexCarrier K'.n (zhTetFinset t) :=
      hCarrierMono (by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hvv_t
        · rw [Finset.mem_singleton.mp hz']; exact hw₀_t) (hCrossCarrier h3δ_w₀)
    have hflag_eq := hFlagEq hv_ne (hvMap_mem u) (hvMap_mem v) hw₀_notC
    have hflag_tet : cut2cFlagPt K'.n h' c₁ δ C'₂ {vMap u, vMap v, w₀} ∈
        zhSimplexCarrier K'.n (zhTetFinset t) := by
      rw [hflag_eq]
      exact hConvCarrier _ hcu_tet hcv_tet (by norm_num) (by norm_num) (by norm_num)
    let lam := δ / |h' w₀ - c₁|
    have hden_pos : 0 < |h' w₀ - c₁| := by linarith
    have hlam_pos : 0 < lam := div_pos hδ_pos hden_pos
    have hZ_flag_diff : Z_star u (cut2cFlagPt K'.n h' c₁ δ C'₂ {vMap u, vMap v, w₀}) -
          ((pFund u).2 + B.2) / 2 =
        (1 / 2 : ℝ) * (lam * (A_ut u t ht (Pi.single w₀ 1) - (pFund u).2)) +
        (1 / 2 : ℝ) * (lam * (A_ut u t ht (Pi.single w₀ 1) - B.2)) := by
      rw [hZstar_eq_Aut u hu_bdry t ht hvu_t _ hflag_tet, hflag_eq,
          hAut_combo2 u t ht (1 / 2) (1 / 2) _ _ (by norm_num)]
      dsimp only [cut2cCrossPt]
      rw [hAut_combo2 u t ht (1 - lam) lam _ _ (by ring),
          hAut_combo2 u t ht (1 - lam) lam _ _ (by ring),
          (hAut_props u hu_bdry t ht hvu_t).1, ← hZu_ev_eq, hZu_ev_B]
      dsimp only [lam]
      ring
    obtain ⟨hq_u, hemb_u⟩ := hTetReadoutInv ht (hSingleCarrier hvu_t)
    obtain ⟨hq_v, hemb_v⟩ := hTetReadoutInv ht hev_tet
    obtain ⟨hq_w₀, hemb_w₀⟩ := hTetReadoutInv ht (hSingleCarrier hw₀_t)
    have hdiff_wu : |A_ut u t ht (Pi.single w₀ 1) - (pFund u).2| =
        |mOfTet t ht (mheTetReadout t (Pi.single w₀ 1)) -
          mOfTet t ht (mheTetReadout t (Pi.single (vMap u) 1))| := by
      rw [← (hAut_props u hu_bdry t ht hvu_t).1, hAut_sub, abs_mul, hs₂_abs, one_mul]
    have hdiff_wv : |A_ut u t ht (Pi.single w₀ 1) - B.2| =
        |mOfTet t ht (mheTetReadout t (Pi.single w₀ 1)) -
          mOfTet t ht (mheTetReadout t (Pi.single (vMap v) 1))| := by
      rw [← hZu_ev_B, hZu_ev_eq, hAut_sub, abs_mul, hs₂_abs, one_mul]
    have habs_le : |Z_star u (cut2cFlagPt K'.n h' c₁ δ C'₂ {vMap u, vMap v, w₀}) -
          ((pFund u).2 + B.2) / 2| ≤
        (1 / 2 : ℝ) * (lam * |mOfTet t ht (mheTetReadout t (Pi.single w₀ 1)) -
          mOfTet t ht (mheTetReadout t (Pi.single (vMap u) 1))|) +
        (1 / 2 : ℝ) * (lam * |mOfTet t ht (mheTetReadout t (Pi.single w₀ 1)) -
          mOfTet t ht (mheTetReadout t (Pi.single (vMap v) 1))|) := by
      rw [hZ_flag_diff]
      calc |(1 / 2 : ℝ) * (lam * (A_ut u t ht (Pi.single w₀ 1) - (pFund u).2)) +
              (1 / 2 : ℝ) * (lam * (A_ut u t ht (Pi.single w₀ 1) - B.2))|
          ≤ |(1 / 2 : ℝ) * (lam * (A_ut u t ht (Pi.single w₀ 1) - (pFund u).2))| +
            |(1 / 2 : ℝ) * (lam * (A_ut u t ht (Pi.single w₀ 1) - B.2))| := abs_add_le _ _
        _ = _ := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul,
                abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
                abs_of_pos hlam_pos, hdiff_wu, hdiff_wv]
    
    have hLen_us3 : 3 ≤ (usOf u).length := (hFanLink u).1
    have hi_end : i.val = 0 ∨ i.val = (usOf u).length - 1 := by
      rcases (hFanLink u).2.2.2 with ⟨hnotm, hnotp, _⟩ | ⟨_, hint, _, _, _⟩
      · exfalso; exact hu_bdry.elim hnotm hnotp
      · by_contra hnot_end
        push_neg at hnot_end
        obtain ⟨hnotm, hnotp⟩ := hint i hnot_end.1 hnot_end.2
        exact hv_bdry.elim hnotm hnotp
    have hB1_eq : B.1 = (pFund u).1 := hx_eq.symm
    have hWedgeTau : ∃ (τ_in : CombTri N₂) (k_in : ℤ),
        τ_in ∈ tris₂ ∧ u ∈ dTriFinset τ_in ∧ v ∈ dTriFinset τ_in ∧
        0 < |B.2 - (pFund u).2| ∧
        let T := cut2eLiftTri2D pFund sh₁ sh₂ τ_in k_in
        0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) ∧
        det2D (T.2.1 - T.1) (T.2.2 - T.1) < (1 / 8 : ℝ) * |B.2 - (pFund u).2| := by
      have hv_def : (usOf u)[i.val]'i.isLt = v := rfl
      rcases hi_end with hi0 | hiL
      · have hi_lt : i.val + 1 < (usOf u).length := by omega
        obtain ⟨hdet_pos, τ_in, hτ_in, k_in, hcyc, hverts⟩ :=
          hFanTriLift u i (Or.inr hi_lt)
        let j_idx : Fin (usOf u).length :=
          ⟨(i.val + 1) % (usOf u).length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
        let C_ot := cut2eAddZ1 (pFund ((usOf u)[j_idx.val]'j_idx.isLt)) (shOf u j_idx)
        have hTdet := hTriLiftDetEq hτ_in (a := u) (ka := 0)
          (by simp [cut2eAddZ1]) rfl rfl hcyc hverts
        have hdet_prod : det2D (B - pFund u) (C_ot - pFund u) =
            -(B.2 - (pFund u).2) * (C_ot - pFund u).1 := by
          dsimp [det2D]; rw [hB1_eq]; ring
        have hBz_ne : B.2 - (pFund u).2 ≠ 0 := by
          intro hz; rw [hz] at hdet_prod; norm_num at hdet_prod; linarith
        have hBz_pos : 0 < |B.2 - (pFund u).2| := abs_pos.mpr hBz_ne
        have hdet_abs : det2D (B - pFund u) (C_ot - pFund u) =
            |B.2 - (pFund u).2| * |(C_ot - pFund u).1| := by
          calc det2D (B - pFund u) (C_ot - pFund u)
              = |det2D (B - pFund u) (C_ot - pFund u)| := (abs_of_pos hdet_pos).symm
            _ = |-(B.2 - (pFund u).2) * (C_ot - pFund u).1| := by rw [hdet_prod]
            _ = |B.2 - (pFund u).2| * |(C_ot - pFund u).1| := by rw [abs_mul, abs_neg]
        have hCx_lt : |(C_ot - pFund u).1| < 1 / 8 := (hFanDistSymm u j_idx).1
        have huv_in : u ∈ dTriFinset τ_in ∧ v ∈ dTriFinset τ_in := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hcyc
          rcases hcyc with h1 | h2 | h3
          · obtain ⟨rfl, hbc⟩ := Prod.mk.inj h1; obtain ⟨hvb, _⟩ := Prod.mk.inj hbc
            have hv_τ : v = τ_in.2.1 := hv_def.symm.trans hvb
            exact ⟨by simp [dTriFinset], by simp [dTriFinset, hv_τ]⟩
          · obtain ⟨rfl, hbc⟩ := Prod.mk.inj h2; obtain ⟨hvb, _⟩ := Prod.mk.inj hbc
            have hv_τ : v = τ_in.2.2 := hv_def.symm.trans hvb
            exact ⟨by simp [dTriFinset], by simp [dTriFinset, hv_τ]⟩
          · obtain ⟨rfl, hbc⟩ := Prod.mk.inj h3; obtain ⟨hvb, _⟩ := Prod.mk.inj hbc
            have hv_τ : v = τ_in.1 := hv_def.symm.trans hvb
            exact ⟨by simp [dTriFinset], by simp [dTriFinset, hv_τ]⟩
        exact ⟨τ_in, k_in, hτ_in, huv_in.1, huv_in.2, hBz_pos,
          by rw [hTdet]; exact hdet_pos, by rw [hTdet, hdet_abs]; nlinarith⟩
      · let i_prev : Fin (usOf u).length := ⟨(usOf u).length - 2, by omega⟩
        have hip_lt : i_prev.val + 1 < (usOf u).length := by dsimp [i_prev]; omega
        obtain ⟨hdet_pos, τ_in, hτ_in, k_in, hcyc, hverts⟩ :=
          hFanTriLift u i_prev (Or.inr hip_lt)
        let j_idx : Fin (usOf u).length :=
          ⟨(i_prev.val + 1) % (usOf u).length, Nat.mod_lt _ (Nat.zero_lt_of_lt i_prev.isLt)⟩
        have hj_val : (i_prev.val + 1) % (usOf u).length = i.val := by
          rw [Nat.mod_eq_of_lt hip_lt, hiL]
          change (usOf u).length - 2 + 1 = (usOf u).length - 1
          omega
        have hj_eq_i : j_idx = i := Fin.ext hj_val
        let C_ot := cut2eAddZ1 (pFund ((usOf u)[i_prev.val]'i_prev.isLt)) (shOf u i_prev)
        have hB_j : cut2eAddZ1
            (pFund ((usOf u)[(i_prev.val + 1) % (usOf u).length]'
              (Nat.mod_lt _ (Nat.zero_lt_of_lt i_prev.isLt))))
            (shOf u ⟨(i_prev.val + 1) % (usOf u).length,
              Nat.mod_lt _ (Nat.zero_lt_of_lt i_prev.isLt)⟩) = B :=
          congrArg (fun k : Fin (usOf u).length =>
            cut2eAddZ1 (pFund ((usOf u)[k.val]'k.isLt)) (shOf u k)) hj_eq_i
        have hdet_pos' : 0 < det2D (C_ot - pFund u) (B - pFund u) := by
          simpa only [hB_j] using hdet_pos
        have hverts' : tri2Verts (cut2eLiftTri2D pFund sh₁ sh₂ τ_in k_in) =
            {pFund u, C_ot, B} := by
          simpa only [hB_j] using hverts
        have hcyc' : (u, (usOf u)[i_prev.val]'i_prev.isLt, v) ∈
            [(τ_in.1, τ_in.2.1, τ_in.2.2), (τ_in.2.1, τ_in.2.2, τ_in.1),
             (τ_in.2.2, τ_in.1, τ_in.2.1)] := by
          have hv_j : (usOf u)[(i_prev.val + 1) % (usOf u).length]'
              (Nat.mod_lt _ (Nat.zero_lt_of_lt i_prev.isLt)) = v :=
            congrArg (fun k : Fin (usOf u).length => (usOf u)[k.val]'k.isLt) hj_eq_i
          simpa only [hv_j] using hcyc
        have hTdet := hTriLiftDetEq hτ_in (a := u) (ka := 0)
          (by simp [cut2eAddZ1]) rfl rfl hcyc' hverts'
        have hdet_prod : det2D (C_ot - pFund u) (B - pFund u) =
            (C_ot - pFund u).1 * (B.2 - (pFund u).2) := by
          dsimp [det2D]; rw [hB1_eq]; ring
        have hBz_ne : B.2 - (pFund u).2 ≠ 0 := by
          intro hz; rw [hz] at hdet_prod; norm_num at hdet_prod; linarith
        have hBz_pos : 0 < |B.2 - (pFund u).2| := abs_pos.mpr hBz_ne
        have hdet_abs : det2D (C_ot - pFund u) (B - pFund u) =
            |(C_ot - pFund u).1| * |B.2 - (pFund u).2| := by
          calc det2D (C_ot - pFund u) (B - pFund u)
              = |det2D (C_ot - pFund u) (B - pFund u)| := (abs_of_pos hdet_pos').symm
            _ = |(C_ot - pFund u).1 * (B.2 - (pFund u).2)| := by rw [hdet_prod]
            _ = |(C_ot - pFund u).1| * |B.2 - (pFund u).2| := abs_mul _ _
        have hCx_lt : |(C_ot - pFund u).1| < 1 / 8 := (hFanDistSymm u i_prev).1
        have huv_in : u ∈ dTriFinset τ_in ∧ v ∈ dTriFinset τ_in := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hcyc'
          rcases hcyc' with h1 | h2 | h3
          · obtain ⟨rfl, hbc⟩ := Prod.mk.inj h1; obtain ⟨_, hvc⟩ := Prod.mk.inj hbc
            exact ⟨by simp [dTriFinset], by simp [dTriFinset, hvc]⟩
          · obtain ⟨rfl, hbc⟩ := Prod.mk.inj h2; obtain ⟨_, hvc⟩ := Prod.mk.inj hbc
            exact ⟨by simp [dTriFinset], by simp [dTriFinset, hvc]⟩
          · obtain ⟨rfl, hbc⟩ := Prod.mk.inj h3; obtain ⟨_, hvc⟩ := Prod.mk.inj hbc
            exact ⟨by simp [dTriFinset], by simp [dTriFinset, hvc]⟩
        exact ⟨τ_in, k_in, hτ_in, huv_in.1, huv_in.2, hBz_pos,
          by rw [hTdet]; exact hdet_pos', by rw [hTdet, hdet_abs]; nlinarith⟩
    obtain ⟨τ_in, k_in, hτ_in, hu_τ, hv_τ, hBz_pos, hTdet_pos, hTdet_lt⟩ := hWedgeTau
    let T_in := cut2eLiftTri2D pFund sh₁ sh₂ τ_in k_in
    have hShear_u := hShear u k_in τ_in hτ_in hu_τ t ht hvu_t w₀ hw₀_sdiff
      (AffineMap.const ℝ R3 0) (mOfTet t ht) (hmOfTetProps t ht).2
      _ hq_u _ hq_w₀ hemb_u hemb_w₀
    have hShear_v := hShear v k_in τ_in hτ_in hv_τ t ht hvv_t w₀ hw₀_sdiff
      (AffineMap.const ℝ R3 0) (mOfTet t ht) (hmOfTetProps t ht).2
      _ hq_v _ hq_w₀ hemb_v hemb_w₀
    have hDenom_ge1 : 1 ≤ 1 + |(T_in.2.1 - T_in.1).1| + |(T_in.2.1 - T_in.1).2| +
        |(T_in.2.2 - T_in.1).1| + |(T_in.2.2 - T_in.1).2| := by
      have h1 := abs_nonneg (T_in.2.1 - T_in.1).1
      have h2 := abs_nonneg (T_in.2.1 - T_in.1).2
      have h3 := abs_nonneg (T_in.2.2 - T_in.1).1
      have h4 := abs_nonneg (T_in.2.2 - T_in.1).2
      linarith
    have hRhs_le : (1 / 16 : ℝ) * det2D (T_in.2.1 - T_in.1) (T_in.2.2 - T_in.1) /
        (1 + |(T_in.2.1 - T_in.1).1| + |(T_in.2.1 - T_in.1).2| +
          |(T_in.2.2 - T_in.1).1| + |(T_in.2.2 - T_in.1).2|) ≤
        (1 / 16 : ℝ) * det2D (T_in.2.1 - T_in.1) (T_in.2.2 - T_in.1) :=
      div_le_self (by linarith) hDenom_ge1
    dsimp only [lam] at habs_le
    linarith

  
  have hex_fEnd : ∃ fEndChoice : (u v : Fin N₂) → (b : Bool) →
      ((u, v) ∈ bdryDir ∨ (v, u) ∈ bdryDir) → Finset (Fin K'.n),
      ∀ (u v : Fin N₂) (b : Bool) (hbd : (u, v) ∈ bdryDir ∨ (v, u) ∈ bdryDir),
        (∃ w₀ : Fin K'.n, w₀ ∉ C'₂ ∧ cut2cSidePred h' c₁ b w₀ ∧
          fEndChoice u v b hbd = {vMap u, vMap v, w₀}) ∧
        K'.isBdryFace (fEndChoice u v b hbd) ∧
        (∀ f' : Finset (Fin K'.n),
          K'.isBdryFace f' →
          ({vMap u, vMap v} : Finset (Fin K'.n)) ⊆ f' →
          (∀ w ∈ f' \ C'₂, cut2cSidePred h' c₁ b w) →
          f' = fEndChoice u v b hbd) :=
    ⟨fun u v b hbd => Classical.choose (hEdgeFaceUniq u v b hbd),
     fun u v b hbd => Classical.choose_spec (hEdgeFaceUniq u v b hbd)⟩
  obtain ⟨fEndChoice, hfEndSpec⟩ := hex_fEnd

  have hex_mBot : ∃ mBotZ : Fin N₂ → Fin N₂ → Bool → ℝ,
      (∀ (u v : Fin N₂) (b : Bool) (hbd : (u, v) ∈ bdryDir ∨ (v, u) ∈ bdryDir),
        mBotZ u v b = Z_star u (cut2cFlagPt K'.n h' c₁ δ C'₂ (fEndChoice u v b hbd))) ∧
      (∀ (u : Fin N₂) (i : Fin (usOf u).length) (b : Bool),
        ¬ ((u, (usOf u)[i.val]'i.isLt) ∈ bdryDir ∨ ((usOf u)[i.val]'i.isLt, u) ∈ bdryDir) →
        mBotZ u ((usOf u)[i.val]'i.isLt) b =
          ((pFund u).2 + (cut2eAddZ1 (pFund ((usOf u)[i.val]'i.isLt)) (shOf u i)).2) / 2) := by
    let mB : Fin N₂ → Fin N₂ → Bool → ℝ := fun u v b =>
      if hbd : (u, v) ∈ bdryDir ∨ (v, u) ∈ bdryDir then
        Z_star u (cut2cFlagPt K'.n h' c₁ δ C'₂ (fEndChoice u v b hbd))
      else
        @dite ℝ (∃ i : Fin (usOf u).length, (usOf u)[i.val]'i.isLt = v)
          (Classical.propDecidable _)
          (fun hmem =>
            let i := Classical.choose hmem
            ((pFund u).2 + (cut2eAddZ1 (pFund v) (shOf u i)).2) / 2)
          (fun _ => 0)
    refine ⟨mB, fun u v b hbd => dif_pos hbd, fun u i b hnot => ?_⟩
    have hex_i : ∃ j : Fin (usOf u).length, (usOf u)[j.val]'j.isLt = (usOf u)[i.val]'i.isLt :=
      ⟨i, rfl⟩
    dsimp only [mB]
    rw [dif_neg hnot, dif_pos hex_i]
    have hj_eq : Classical.choose hex_i = i :=
      Fin.ext (((hFanLink u).2.1.getElem_inj_iff).mp (Classical.choose_spec hex_i))
    rw [hj_eq]
  obtain ⟨mBotZ, hmBot_bd, hmBot_nbd⟩ := hex_mBot

  have hex_pVert : ∃ pVertZ : Fin N₂ → Fin K'.n → ℝ,
      ∀ (u : Fin N₂) (w : Fin K'.n),
        pVertZ u w = Z_star u (cut2cCrossPt K'.n h' c₁ δ (vMap u) w) :=
    ⟨fun u w => Z_star u (cut2cCrossPt K'.n h' c₁ δ (vMap u) w), fun _ _ => rfl⟩
  obtain ⟨pVertZ, hpVert_def⟩ := hex_pVert

  refine ⟨mBotZ, pVertZ, ?_, ?_⟩

  
  · intro u i b
    let v := (usOf u)[i.val]'i.isLt
    let B := cut2eAddZ1 (pFund v) (shOf u i)
    refine ⟨fun hbd => ?_, fun hnbd => hmBot_nbd u i b (fun h => h.elim hnbd.1 hnbd.2)⟩
    have hm_uv : mBotZ u v b =
        Z_star u (cut2cFlagPt K'.n h' c₁ δ C'₂ (fEndChoice u v b hbd)) :=
      hmBot_bd u v b hbd
    have hm_vu : mBotZ v u b =
        Z_star v (cut2cFlagPt K'.n h' c₁ δ C'₂ (fEndChoice v u b hbd.symm)) :=
      hmBot_bd v u b hbd.symm
    obtain ⟨⟨w₀, hw₀_notC, hw₀_side, hf_eq⟩, hfb_uv, hf_uniq⟩ := hfEndSpec u v b hbd
    obtain ⟨t, ht_in, hf_sub_t, _⟩ := hBdryFaceTetUniq hfb_uv
    have hsub_t' : ({vMap u, vMap v, w₀} : Finset (Fin K'.n)) ⊆ zhTetFinset t :=
      hf_eq ▸ hf_sub_t
    have hw₀_sdiff : w₀ ∈ zhTetFinset t \ C'₂ :=
      Finset.mem_sdiff.mpr ⟨hsub_t' hMem13_3, hw₀_notC⟩
    obtain ⟨hZu_ev, hShift_t, hShear_bd⟩ := hZstar_bdry_edge u i hbd t ht_in w₀ hw₀_sdiff hsub_t'
    
    have hf_symm : fEndChoice u v b hbd = fEndChoice v u b hbd.symm := by
      refine (hfEndSpec v u b hbd.symm).2.2 (fEndChoice u v b hbd) hfb_uv ?_ ?_
      · rw [Finset.pair_comm, hf_eq]
        exact hSub13_pair
      · intro z hz
        obtain ⟨hz_in, hz_notC⟩ := Finset.mem_sdiff.mp hz
        rw [hf_eq] at hz_in
        rcases Finset.mem_insert.mp hz_in with rfl | hz1
        · exact absurd (hvMap_mem u) hz_notC
        · rcases Finset.mem_insert.mp hz1 with rfl | hz2
          · exact absurd (hvMap_mem v) hz_notC
          · rw [Finset.mem_singleton.mp hz2]; exact hw₀_side
    have huv_ne : u ≠ v := (hBdryDirDecomp hbd).1
    have hv_ne : vMap u ≠ vMap v := fun h => huv_ne (hInj_vMap h)
    have hvu_t : vMap u ∈ zhTetFinset t := hsub_t' hMem13_1
    have hvv_t : vMap v ∈ zhTetFinset t := hsub_t' hMem13_2
    have hne_C2 : (zhTetFinset t ∩ C'₂).Nonempty :=
      ⟨vMap u, Finset.mem_inter.mpr ⟨hvu_t, hvMap_mem u⟩⟩
    have h3δ_w₀ : 3 * δ ≤ |h' w₀ - c₁| := (hTetNearC2 t ht_in hne_C2).2.2.1 w₀ hw₀_sdiff
    have hflag_carrier_f : cut2cFlagPt K'.n h' c₁ δ C'₂ (fEndChoice u v b hbd) ∈
        zhSimplexCarrier K'.n (fEndChoice u v b hbd) := by
      rw [hf_eq, hFlagEq hv_ne (hvMap_mem u) (hvMap_mem v) hw₀_notC]
      exact hConvCarrier _
        (hCarrierMono hSub13_first (hCrossCarrier h3δ_w₀))
        (hCarrierMono hSub13_second (hCrossCarrier h3δ_w₀))
        (by norm_num) (by norm_num) (by norm_num)
    refine ⟨by rw [hm_uv, hf_eq]; exact hShear_bd, ?_, ?_⟩
    · rw [hm_vu, ← hf_symm, hm_uv]
      exact hShift_t _ (hCarrierMono hf_sub_t hflag_carrier_f)
    · intro f_end hfb_end hsub_end hside_end α₀ α₁ α₂ hα0 hα1 hα2 hsum
      have hf_end_eq : f_end = fEndChoice u v b hbd :=
        hf_uniq f_end hfb_end hsub_end hside_end
      subst hf_end_eq
      let w := α₀ • Pi.single (vMap u) 1 + α₁ • simpBarycenter K'.n {vMap u, vMap v} +
               α₂ • cut2cFlagPt K'.n h' c₁ δ C'₂ (fEndChoice u v b hbd)
      have hbary_f : simpBarycenter K'.n {vMap u, vMap v} ∈
          zhSimplexCarrier K'.n (fEndChoice u v b hbd) := by
        rw [hBaryPair hv_ne]
        exact hConvCarrier _
          (hSingleCarrier (hsub_end (Finset.mem_insert_self _ _)))
          (hSingleCarrier (hsub_end (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
          (by norm_num) (by norm_num) (by norm_num)
      have hw_f : w ∈ zhSimplexCarrier K'.n (fEndChoice u v b hbd) :=
        hCombo3Carrier (hSingleCarrier (hsub_end (Finset.mem_insert_self _ _)))
          hbary_f hflag_carrier_f hα0 hα1 hα2 hsum
      have hw_t : w ∈ zhSimplexCarrier K'.n (zhTetFinset t) := hCarrierMono hf_sub_t hw_f
      obtain ⟨hCompM, hCompP⟩ :=
        hBdryFaceComp u hfb_end (hsub_end (Finset.mem_insert_self _ _))
      have hu_bdry : u ∈ cyc₂_m ∨ u ∈ cyc₂_p := by
        rcases (hBdryDirDecomp hbd).2.2 with ⟨hum, _, _⟩ | ⟨hup, _, _⟩
        · exact Or.inl hum
        · exact Or.inr hup
      refine ⟨fun hum => hCompM hum hw_f, fun hup => hCompP hup hw_f, ?_, ?_⟩
      · rw [(hTetNearC2 t ht_in hne_C2).2.2.2.1 w hw_t]
        congr 1
        rw [← hH_def w]
        dsimp only [w]
        rw [hH_combo3, hH_single, hH_on_C2 _ (hvMap_mem u),
            hH_baryPair hv_ne (hvMap_mem u) (hvMap_mem v),
            hf_eq, hH_flag hv_ne (hvMap_mem u) (hvMap_mem v) hw₀_notC hw₀_side]
        calc α₀ * c₁ + α₁ * c₁ + α₂ * (c₁ + (if b then 1 else -1) * δ)
            = (α₀ + α₁ + α₂) * c₁ + (if b then 1 else -1) * δ * α₂ := by ring
          _ = c₁ + (if b then 1 else -1) * δ * α₂ := by rw [hsum, one_mul]
      · rw [(hAut_props u hu_bdry t ht_in hvu_t).2 w hw_t |>.2]
        congr 2
        dsimp only [w]
        rw [hAut_combo3 u t ht_in α₀ α₁ α₂ _ _ _ hsum,
            (hAut_props u hu_bdry t ht_in hvu_t).1,
            hBaryPair hv_ne, hAut_combo2 u t ht_in (1 / 2) (1 / 2) _ _ (by norm_num),
            (hAut_props u hu_bdry t ht_in hvu_t).1,
            ← hZstar_eq_Aut u hu_bdry t ht_in hvu_t (Pi.single (vMap v) 1)
              (hSingleCarrier hvv_t),
            hZu_ev,
            ← hZstar_eq_Aut u hu_bdry t ht_in hvu_t _ (hCarrierMono hf_sub_t hflag_carrier_f),
            ← hm_uv]
        ring

  
  · intro u hu_bdry b h0 hL bChain hbChain
    let sgn_x : ℝ := if u ∈ cyc₂_m then 1 else -1
    let u₀ := (usOf u)[0]'h0
    let u_k := (usOf u)[(usOf u).length - 1]'hL
    let B₀ := cut2eAddZ1 (pFund u₀) (shOf u ⟨0, h0⟩)
    let B_k := cut2eAddZ1 (pFund u_k) (shOf u ⟨(usOf u).length - 1, hL⟩)
    obtain ⟨hbLen1, hbNodup, hbPred, hbFace0, hbFaceL, hbFaceMid, _hbFaceIff⟩ := hbChain
    have hLen_us3 : 3 ≤ (usOf u).length := (hFanLink u).1
    rcases (hFanLink u).2.2.2 with ⟨hnotm, hnotp, _⟩ | ⟨_, hint_us, hbd0_fn, hbdL_fn, _⟩
    · exfalso; exact hu_bdry.elim hnotm hnotp
    have hbd0 : (u, u₀) ∈ bdryDir ∨ (u₀, u) ∈ bdryDir := hbd0_fn h0
    have hbdL : (u, u_k) ∈ bdryDir ∨ (u_k, u) ∈ bdryDir := hbdL_fn hL

    
    have hbVertTet : ∀ r : Fin bChain.length,
        ∃ t ∈ K'.tets, vMap u ∈ zhTetFinset t ∧ bChain[r.val]'r.isLt ∈ zhTetFinset t := by
      intro r
      by_cases hr0 : r.val = 0
      · have hw0 : 0 < bChain.length := Nat.zero_lt_of_lt r.isLt
        obtain ⟨t, ht_in, hf_sub, _⟩ := hBdryFaceTetUniq (hbFace0 hw0)
        refine ⟨t, ht_in, hf_sub hMem13_1, ?_⟩
        have hget : bChain[r.val]'r.isLt = bChain[0]'hw0 := by congr 1
        rw [hget]
        exact hf_sub hMem13_3
      · have hprev : r.val - 1 + 1 < bChain.length := by have := r.isLt; omega
        obtain ⟨t, ht_in, hf_sub, _⟩ := hBdryFaceTetUniq (hbFaceMid (r.val - 1) hprev)
        refine ⟨t, ht_in, hf_sub hMem13_1, ?_⟩
        have hget : bChain[r.val]'r.isLt = bChain[r.val - 1 + 1]'hprev := by
          congr 1; omega
        rw [hget]
        exact hf_sub hMem13_3

    
    have hProx : ∀ r : Fin bChain.length,
        |pVertZ u (bChain[r.val]'r.isLt) - (pFund u).2| < 1 / 8 := by
      intro r
      obtain ⟨t, ht_in, hvu_t, hbr_t⟩ := hbVertTet r
      have hbr_mem : bChain[r.val]'r.isLt ∈ bChain := List.getElem_mem r.isLt
      have hbr_notC : bChain[r.val]'r.isLt ∉ C'₂ := (hbPred _ hbr_mem).1
      have hne_C2 : (zhTetFinset t ∩ C'₂).Nonempty :=
        ⟨vMap u, Finset.mem_inter.mpr ⟨hvu_t, hvMap_mem u⟩⟩
      have h3δ : 3 * δ ≤ |h' (bChain[r.val]'r.isLt) - c₁| :=
        (hTetNearC2 t ht_in hne_C2).2.2.1 _ (Finset.mem_sdiff.mpr ⟨hbr_t, hbr_notC⟩)
      have hcr_tet : cut2cCrossPt K'.n h' c₁ δ (vMap u) (bChain[r.val]'r.isLt) ∈
          zhSimplexCarrier K'.n (zhTetFinset t) :=
        hCarrierMono (by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hvu_t
          · rw [Finset.mem_singleton.mp hz']; exact hbr_t) (hCrossCarrier h3δ)
      rw [hpVert_def u _, hZstar_eq_Aut u hu_bdry t ht_in hvu_t _ hcr_tet]
      exact ((hAut_props u hu_bdry t ht_in hvu_t).2 _ hcr_tet).1

    
    have hArcSimp : ∀ (r : ℕ) (hr : r + 1 < bChain.length),
        ∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
          let w := α₀ • Pi.single (vMap u) 1 +
                   α₁ • cut2cCrossPt K'.n h' c₁ δ (vMap u) (bChain[r]'(Nat.lt_of_succ_lt hr)) +
                   α₂ • cut2cCrossPt K'.n h' c₁ δ (vMap u) (bChain[r + 1]'hr)
          (u ∈ cyc₂_m → w ∈ T_K'_m) ∧ (u ∈ cyc₂_p → w ∈ T_K'_p) ∧
          ψ' w = QuotientAddGroup.mk (c₁ + (if b then 1 else -1) * δ * (α₁ + α₂)) ∧
          y₂' w = QuotientAddGroup.mk (s₂ * (α₀ * (pFund u).2 +
            α₁ * pVertZ u (bChain[r]'(Nat.lt_of_succ_lt hr)) +
            α₂ * pVertZ u (bChain[r + 1]'hr))) := by
      intro r hr α₀ α₁ α₂ hα0 hα1 hα2 hsum
      let wr := bChain[r]'(Nat.lt_of_succ_lt hr)
      let wr1 := bChain[r + 1]'hr
      let f_r : Finset (Fin K'.n) := {vMap u, wr, wr1}
      have hfb_r : K'.isBdryFace f_r := hbFaceMid r hr
      obtain ⟨t, ht_in, hf_sub, _⟩ := hBdryFaceTetUniq hfb_r
      have hvu_f : vMap u ∈ f_r := hMem13_1
      have hwr_f : wr ∈ f_r := hMem13_2
      have hwr1_f : wr1 ∈ f_r := hMem13_3
      have hvu_t : vMap u ∈ zhTetFinset t := hf_sub hvu_f
      have hne_C2 : (zhTetFinset t ∩ C'₂).Nonempty :=
        ⟨vMap u, Finset.mem_inter.mpr ⟨hvu_t, hvMap_mem u⟩⟩
      obtain ⟨hwr_notC, hwr_side⟩ := hbPred wr (List.getElem_mem (Nat.lt_of_succ_lt hr))
      obtain ⟨hwr1_notC, hwr1_side⟩ := hbPred wr1 (List.getElem_mem hr)
      have h3δ_r : 3 * δ ≤ |h' wr - c₁| :=
        (hTetNearC2 t ht_in hne_C2).2.2.1 wr (Finset.mem_sdiff.mpr ⟨hf_sub hwr_f, hwr_notC⟩)
      have h3δ_r1 : 3 * δ ≤ |h' wr1 - c₁| :=
        (hTetNearC2 t ht_in hne_C2).2.2.1 wr1 (Finset.mem_sdiff.mpr ⟨hf_sub hwr1_f, hwr1_notC⟩)
      have hcr_f : cut2cCrossPt K'.n h' c₁ δ (vMap u) wr ∈ zhSimplexCarrier K'.n f_r :=
        hCarrierMono hSub13_pair (hCrossCarrier h3δ_r)
      have hcr1_f : cut2cCrossPt K'.n h' c₁ δ (vMap u) wr1 ∈ zhSimplexCarrier K'.n f_r :=
        hCarrierMono hSub13_first (hCrossCarrier h3δ_r1)
      let w := α₀ • Pi.single (vMap u) 1 +
               α₁ • cut2cCrossPt K'.n h' c₁ δ (vMap u) wr +
               α₂ • cut2cCrossPt K'.n h' c₁ δ (vMap u) wr1
      have hw_f : w ∈ zhSimplexCarrier K'.n f_r :=
        hCombo3Carrier (hSingleCarrier hvu_f) hcr_f hcr1_f hα0 hα1 hα2 hsum
      have hw_t : w ∈ zhSimplexCarrier K'.n (zhTetFinset t) := hCarrierMono hf_sub hw_f
      obtain ⟨hCompM, hCompP⟩ := hBdryFaceComp u hfb_r hvu_f
      refine ⟨fun hum => hCompM hum hw_f, fun hup => hCompP hup hw_f, ?_, ?_⟩
      · rw [(hTetNearC2 t ht_in hne_C2).2.2.2.1 w hw_t]
        congr 1
        rw [← hH_def w]
        dsimp only [w]
        rw [hH_combo3, hH_single, hH_on_C2 _ (hvMap_mem u),
            hH_cross (hvMap_mem u) hwr_side, hH_cross (hvMap_mem u) hwr1_side]
        calc α₀ * c₁ + α₁ * (c₁ + (if b then 1 else -1) * δ) +
              α₂ * (c₁ + (if b then 1 else -1) * δ)
            = (α₀ + α₁ + α₂) * c₁ + (if b then 1 else -1) * δ * (α₁ + α₂) := by ring
          _ = c₁ + (if b then 1 else -1) * δ * (α₁ + α₂) := by rw [hsum, one_mul]
      · rw [(hAut_props u hu_bdry t ht_in hvu_t).2 w hw_t |>.2]
        congr 2
        dsimp only [w]
        rw [hAut_combo3 u t ht_in α₀ α₁ α₂ _ _ _ hsum,
            (hAut_props u hu_bdry t ht_in hvu_t).1,
            hpVert_def u wr,
            hZstar_eq_Aut u hu_bdry t ht_in hvu_t _ (hCarrierMono hf_sub hcr_f),
            hpVert_def u wr1,
            hZstar_eq_Aut u hu_bdry t ht_in hvu_t _ (hCarrierMono hf_sub hcr1_f)]

    
    have hCornerSimp : ∀ w₀ : Fin K'.n,
        ∀ u_end ∈ ({u₀, u_k} : Set (Fin N₂)),
        w₀ ∈ bChain → K'.isBdryFace {vMap u, vMap u_end, w₀} →
        ∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ + α₁ + α₂ = 1 →
          let w := α₀ • Pi.single (vMap u) 1 + α₁ • cut2cCrossPt K'.n h' c₁ δ (vMap u) w₀ +
                   α₂ • cut2cFlagPt K'.n h' c₁ δ C'₂ {vMap u, vMap u_end, w₀}
          (u ∈ cyc₂_m → w ∈ T_K'_m) ∧ (u ∈ cyc₂_p → w ∈ T_K'_p) ∧
          ψ' w = QuotientAddGroup.mk (c₁ + (if b then 1 else -1) * δ * (α₁ + α₂)) ∧
          y₂' w = QuotientAddGroup.mk
            (s₂ * (α₀ * (pFund u).2 + α₁ * pVertZ u w₀ + α₂ * mBotZ u u_end b)) := by
      intro w₀ u_end hu_end hw₀_mem hfb_c α₀ α₁ α₂ hα0 hα1 hα2 hsum
      have hbd_end : (u, u_end) ∈ bdryDir ∨ (u_end, u) ∈ bdryDir := by
        rcases hu_end with rfl | rfl
        · exact hbd0
        · exact hbdL
      have hu_ne_end : u ≠ u_end := (hBdryDirDecomp hbd_end).1
      have hv_ne_end : vMap u ≠ vMap u_end := fun h => hu_ne_end (hInj_vMap h)
      obtain ⟨hw₀_notC, hw₀_side⟩ := hbPred w₀ hw₀_mem
      let f_c : Finset (Fin K'.n) := {vMap u, vMap u_end, w₀}
      have hf_c_eq_choice : f_c = fEndChoice u u_end b hbd_end := by
        refine (hfEndSpec u u_end b hbd_end).2.2 f_c hfb_c hSub13_pair ?_
        intro z hz
        obtain ⟨hz_in, hz_notC⟩ := Finset.mem_sdiff.mp hz
        rcases Finset.mem_insert.mp hz_in with rfl | hz1
        · exact absurd (hvMap_mem u) hz_notC
        · rcases Finset.mem_insert.mp hz1 with rfl | hz2
          · exact absurd (hvMap_mem u_end) hz_notC
          · rw [Finset.mem_singleton.mp hz2]; exact hw₀_side
      have hmBot_end : mBotZ u u_end b =
          Z_star u (cut2cFlagPt K'.n h' c₁ δ C'₂ f_c) := by
        rw [hmBot_bd u u_end b hbd_end, ← hf_c_eq_choice]
      obtain ⟨t, ht_in, hf_sub, _⟩ := hBdryFaceTetUniq hfb_c
      have hvu_f : vMap u ∈ f_c := hMem13_1
      have hw₀_f : w₀ ∈ f_c := hMem13_3
      have hvu_t : vMap u ∈ zhTetFinset t := hf_sub hvu_f
      have hne_C2 : (zhTetFinset t ∩ C'₂).Nonempty :=
        ⟨vMap u, Finset.mem_inter.mpr ⟨hvu_t, hvMap_mem u⟩⟩
      have h3δ_w₀ : 3 * δ ≤ |h' w₀ - c₁| :=
        (hTetNearC2 t ht_in hne_C2).2.2.1 w₀ (Finset.mem_sdiff.mpr ⟨hf_sub hw₀_f, hw₀_notC⟩)
      have hcr_f : cut2cCrossPt K'.n h' c₁ δ (vMap u) w₀ ∈ zhSimplexCarrier K'.n f_c :=
        hCarrierMono hSub13_first (hCrossCarrier h3δ_w₀)
      have hcr_end_f : cut2cCrossPt K'.n h' c₁ δ (vMap u_end) w₀ ∈ zhSimplexCarrier K'.n f_c :=
        hCarrierMono hSub13_second (hCrossCarrier h3δ_w₀)
      have hflag_f : cut2cFlagPt K'.n h' c₁ δ C'₂ f_c ∈ zhSimplexCarrier K'.n f_c := by
        dsimp only [f_c]
        rw [hFlagEq hv_ne_end (hvMap_mem u) (hvMap_mem u_end) hw₀_notC]
        exact hConvCarrier _ hcr_f hcr_end_f (by norm_num) (by norm_num) (by norm_num)
      let w := α₀ • Pi.single (vMap u) 1 + α₁ • cut2cCrossPt K'.n h' c₁ δ (vMap u) w₀ +
               α₂ • cut2cFlagPt K'.n h' c₁ δ C'₂ f_c
      have hw_f : w ∈ zhSimplexCarrier K'.n f_c :=
        hCombo3Carrier (hSingleCarrier hvu_f) hcr_f hflag_f hα0 hα1 hα2 hsum
      have hw_t : w ∈ zhSimplexCarrier K'.n (zhTetFinset t) := hCarrierMono hf_sub hw_f
      obtain ⟨hCompM, hCompP⟩ := hBdryFaceComp u hfb_c hvu_f
      refine ⟨fun hum => hCompM hum hw_f, fun hup => hCompP hup hw_f, ?_, ?_⟩
      · rw [(hTetNearC2 t ht_in hne_C2).2.2.2.1 w hw_t]
        congr 1
        rw [← hH_def w]
        dsimp only [w]
        rw [hH_combo3, hH_single, hH_on_C2 _ (hvMap_mem u),
            hH_cross (hvMap_mem u) hw₀_side,
            hH_flag hv_ne_end (hvMap_mem u) (hvMap_mem u_end) hw₀_notC hw₀_side]
        calc α₀ * c₁ + α₁ * (c₁ + (if b then 1 else -1) * δ) +
              α₂ * (c₁ + (if b then 1 else -1) * δ)
            = (α₀ + α₁ + α₂) * c₁ + (if b then 1 else -1) * δ * (α₁ + α₂) := by ring
          _ = c₁ + (if b then 1 else -1) * δ * (α₁ + α₂) := by rw [hsum, one_mul]
      · rw [(hAut_props u hu_bdry t ht_in hvu_t).2 w hw_t |>.2]
        congr 2
        dsimp only [w]
        rw [hAut_combo3 u t ht_in α₀ α₁ α₂ _ _ _ hsum,
            (hAut_props u hu_bdry t ht_in hvu_t).1,
            hpVert_def u w₀,
            hZstar_eq_Aut u hu_bdry t ht_in hvu_t _ (hCarrierMono hf_sub hcr_f),
            hmBot_end,
            hZstar_eq_Aut u hu_bdry t ht_in hvu_t _ (hCarrierMono hf_sub hflag_f)]

    
    have hsgn_sq : sgn_x * sgn_x = 1 := by
      dsimp only [sgn_x]; split_ifs <;> norm_num
    have hsgn_ne : sgn_x ≠ 0 := by
      dsimp only [sgn_x]; split_ifs <;> norm_num

    have hIntNeighborXPos : ∀ idx : Fin (usOf u).length,
        idx.val ≠ 0 → idx.val ≠ (usOf u).length - 1 →
        0 < sgn_x * ((cut2eAddZ1 (pFund ((usOf u)[idx.val]'idx.isLt)) (shOf u idx)).1 -
          (pFund u).1) := by
      intro idx hne0 hneL
      obtain ⟨hnotm, hnotp⟩ := hint_us idx hne0 hneL
      let v_in := (usOf u)[idx.val]'idx.isLt
      obtain ⟨hlo, hhi, _, _⟩ := hpFundBounds v_in
      have hne_lo : (pFund v_in).1 ≠ -(1 / 8 : ℝ) := fun h => hnotm ((hpFund_m v_in).mp h)
      have hne_hi : (pFund v_in).1 ≠ (1 / 8 : ℝ) := fun h => hnotp ((hpFund_p v_in).mp h)
      have hlt_lo : -(1 / 8 : ℝ) < (pFund v_in).1 := lt_of_le_of_ne hlo hne_lo.symm
      have hlt_hi : (pFund v_in).1 < (1 / 8 : ℝ) := lt_of_le_of_ne hhi hne_hi
      dsimp only [sgn_x, cut2eAddZ1]
      by_cases hum : u ∈ cyc₂_m
      · rw [if_pos hum, (hpFund_m u).mpr hum]; linarith
      · have hup : u ∈ cyc₂_p := hu_bdry.resolve_left hum
        rw [if_neg hum, (hpFund_p u).mpr hup]; linarith

    have hStep0 : ∀ hw0 : 0 < bChain.length,
        0 < sgn_x * (pVertZ u (bChain[0]'hw0) - mBotZ u u₀ b) := by
      intro hw0
      
      let i₁ : Fin (usOf u).length := ⟨1, by omega⟩
      have hx1_pos : 0 < sgn_x *
          ((cut2eAddZ1 (pFund ((usOf u)[i₁.val]'i₁.isLt)) (shOf u i₁)).1 - (pFund u).1) :=
        hIntNeighborXPos i₁ (by dsimp [i₁]; omega) (by dsimp [i₁]; omega)
      have h0_lt1 : (0 : ℕ) + 1 < (usOf u).length := by omega
      have hdet01 := (hFanTriLift u ⟨0, h0⟩ (Or.inr h0_lt1)).1
      have hj01 : (⟨((⟨0, h0⟩ : Fin (usOf u).length).val + 1) % (usOf u).length,
          Nat.mod_lt _ (Nat.zero_lt_of_lt h0)⟩ : Fin (usOf u).length) = i₁ := by
        apply Fin.ext
        change (0 + 1) % (usOf u).length = 1
        exact Nat.mod_eq_of_lt h0_lt1
      have hC01_eq : cut2eAddZ1
          (pFund ((usOf u)[((⟨0, h0⟩ : Fin (usOf u).length).val + 1) % (usOf u).length]'
            (Nat.mod_lt _ (Nat.zero_lt_of_lt h0))))
          (shOf u ⟨((⟨0, h0⟩ : Fin (usOf u).length).val + 1) % (usOf u).length,
            Nat.mod_lt _ (Nat.zero_lt_of_lt h0)⟩) =
          cut2eAddZ1 (pFund ((usOf u)[i₁.val]'i₁.isLt)) (shOf u i₁) :=
        congrArg (fun k : Fin (usOf u).length =>
          cut2eAddZ1 (pFund ((usOf u)[k.val]'k.isLt)) (shOf u k)) hj01
      have hB0_x : B₀.1 = (pFund u).1 := (hBdryDirDecomp hbd0).2.1.symm
      have hdet01_eq : det2D (B₀ - pFund u)
          (cut2eAddZ1 (pFund ((usOf u)[i₁.val]'i₁.isLt)) (shOf u i₁) - pFund u) =
          (sgn_x * ((pFund u).2 - B₀.2)) *
          (sgn_x * ((cut2eAddZ1 (pFund ((usOf u)[i₁.val]'i₁.isLt)) (shOf u i₁)).1 -
            (pFund u).1)) := by
        calc det2D (B₀ - pFund u)
              (cut2eAddZ1 (pFund ((usOf u)[i₁.val]'i₁.isLt)) (shOf u i₁) - pFund u)
            = ((pFund u).2 - B₀.2) *
              ((cut2eAddZ1 (pFund ((usOf u)[i₁.val]'i₁.isLt)) (shOf u i₁)).1 - (pFund u).1) := by
              dsimp [det2D]; rw [hB0_x]; ring
          _ = (sgn_x * sgn_x) * (((pFund u).2 - B₀.2) *
              ((cut2eAddZ1 (pFund ((usOf u)[i₁.val]'i₁.isLt)) (shOf u i₁)).1 - (pFund u).1)) := by
              rw [hsgn_sq, one_mul]
          _ = _ := by ring
      have hdet01' : 0 < det2D (B₀ - pFund u)
          (cut2eAddZ1 (pFund ((usOf u)[i₁.val]'i₁.isLt)) (shOf u i₁) - pFund u) := by
        simpa only [hC01_eq] using hdet01
      rw [hdet01_eq] at hdet01'
      have hz0_pos : 0 < sgn_x * ((pFund u).2 - B₀.2) := by nlinarith
      
      let b₀ := bChain[0]'hw0
      let f₀ : Finset (Fin K'.n) := {vMap u, vMap u₀, b₀}
      have hfb₀ : K'.isBdryFace f₀ := hbFace0 hw0
      obtain ⟨hb₀_notC, hb₀_side⟩ := hbPred b₀ (List.getElem_mem hw0)
      have hu_ne_0 : u ≠ u₀ := (hBdryDirDecomp hbd0).1
      have hv_ne_0 : vMap u ≠ vMap u₀ := fun h => hu_ne_0 (hInj_vMap h)
      have hf₀_choice : f₀ = fEndChoice u u₀ b hbd0 := by
        refine (hfEndSpec u u₀ b hbd0).2.2 f₀ hfb₀ hSub13_pair ?_
        intro z hz
        obtain ⟨hz_in, hz_notC⟩ := Finset.mem_sdiff.mp hz
        rcases Finset.mem_insert.mp hz_in with rfl | hz1
        · exact absurd (hvMap_mem u) hz_notC
        · rcases Finset.mem_insert.mp hz1 with rfl | hz2
          · exact absurd (hvMap_mem u₀) hz_notC
          · rw [Finset.mem_singleton.mp hz2]; exact hb₀_side
      obtain ⟨t, ht_in, hf_sub, _⟩ := hBdryFaceTetUniq hfb₀
      have hvu_t : vMap u ∈ zhTetFinset t := hf_sub hMem13_1
      have hb₀_sdiff : b₀ ∈ zhTetFinset t \ C'₂ :=
        Finset.mem_sdiff.mpr ⟨hf_sub hMem13_3, hb₀_notC⟩
      obtain ⟨hZu_ev0, _, _⟩ := hZstar_bdry_edge u ⟨0, h0⟩ hbd0 t ht_in b₀ hb₀_sdiff hf_sub
      have hne_C2 : (zhTetFinset t ∩ C'₂).Nonempty :=
        ⟨vMap u, Finset.mem_inter.mpr ⟨hvu_t, hvMap_mem u⟩⟩
      have h3δ₀ : 3 * δ ≤ |h' b₀ - c₁| := (hTetNearC2 t ht_in hne_C2).2.2.1 b₀ hb₀_sdiff
      have hden_pos : 0 < |h' b₀ - c₁| := by linarith
      let lam₀ := δ / |h' b₀ - c₁|
      have hlam_lt1 : lam₀ < 1 := by
        dsimp only [lam₀]; rw [div_lt_one hden_pos]; linarith
      have hcr_u_t : cut2cCrossPt K'.n h' c₁ δ (vMap u) b₀ ∈
          zhSimplexCarrier K'.n (zhTetFinset t) :=
        hCarrierMono (hSub13_first.trans hf_sub) (hCrossCarrier h3δ₀)
      have hcr_0_t : cut2cCrossPt K'.n h' c₁ δ (vMap u₀) b₀ ∈
          zhSimplexCarrier K'.n (zhTetFinset t) :=
        hCarrierMono (hSub13_second.trans hf_sub) (hCrossCarrier h3δ₀)
      have hflag_eq0 := hFlagEq hv_ne_0 (hvMap_mem u) (hvMap_mem u₀) hb₀_notC
      have hflag_t : cut2cFlagPt K'.n h' c₁ δ C'₂ f₀ ∈
          zhSimplexCarrier K'.n (zhTetFinset t) := by
        dsimp only [f₀]; rw [hflag_eq0]
        exact hConvCarrier _ hcr_u_t hcr_0_t (by norm_num) (by norm_num) (by norm_num)
      have hmBot_eq0 : mBotZ u u₀ b = Z_star u (cut2cFlagPt K'.n h' c₁ δ C'₂ f₀) := by
        rw [hmBot_bd u u₀ b hbd0, ← hf₀_choice]
      have hcancel0 : pVertZ u b₀ - mBotZ u u₀ b =
          ((1 - lam₀) / 2) * ((pFund u).2 - B₀.2) := by
        rw [hpVert_def u b₀, hmBot_eq0,
            hZstar_eq_Aut u hu_bdry t ht_in hvu_t _ hcr_u_t,
            hZstar_eq_Aut u hu_bdry t ht_in hvu_t _ hflag_t]
        dsimp only [f₀]
        rw [hflag_eq0, hAut_combo2 u t ht_in (1 / 2) (1 / 2) _ _ (by norm_num)]
        dsimp only [cut2cCrossPt]
        rw [hAut_combo2 u t ht_in (1 - lam₀) lam₀ _ _ (by ring),
            hAut_combo2 u t ht_in (1 - lam₀) lam₀ _ _ (by ring),
            (hAut_props u hu_bdry t ht_in hvu_t).1,
            ← hZstar_eq_Aut u hu_bdry t ht_in hvu_t (Pi.single (vMap u₀) 1)
              (hSingleCarrier (hf_sub hMem13_2)),
            hZu_ev0]
        dsimp only [lam₀]; ring
      rw [hcancel0]
      nlinarith

    have hStepL : ∀ hwL : bChain.length - 1 < bChain.length,
        0 < sgn_x * (mBotZ u u_k b - pVertZ u (bChain[bChain.length - 1]'hwL)) := by
      intro hwL
      
      let i_prev : Fin (usOf u).length := ⟨(usOf u).length - 2, by omega⟩
      have hxprev_pos : 0 < sgn_x *
          ((cut2eAddZ1 (pFund ((usOf u)[i_prev.val]'i_prev.isLt)) (shOf u i_prev)).1 -
            (pFund u).1) :=
        hIntNeighborXPos i_prev (by dsimp [i_prev]; omega) (by dsimp [i_prev]; omega)
      have hip_lt : i_prev.val + 1 < (usOf u).length := by dsimp [i_prev]; omega
      have hdetL := (hFanTriLift u i_prev (Or.inr hip_lt)).1
      have hjL : (⟨(i_prev.val + 1) % (usOf u).length,
          Nat.mod_lt _ (Nat.zero_lt_of_lt i_prev.isLt)⟩ : Fin (usOf u).length) =
          ⟨(usOf u).length - 1, hL⟩ := by
        apply Fin.ext
        simp only [Fin.val_mk]
        rw [Nat.mod_eq_of_lt hip_lt]
        change (usOf u).length - 2 + 1 = (usOf u).length - 1
        omega
      have hBk_eq : cut2eAddZ1
          (pFund ((usOf u)[(i_prev.val + 1) % (usOf u).length]'
            (Nat.mod_lt _ (Nat.zero_lt_of_lt i_prev.isLt))))
          (shOf u ⟨(i_prev.val + 1) % (usOf u).length,
            Nat.mod_lt _ (Nat.zero_lt_of_lt i_prev.isLt)⟩) = B_k :=
        congrArg (fun k : Fin (usOf u).length =>
          cut2eAddZ1 (pFund ((usOf u)[k.val]'k.isLt)) (shOf u k)) hjL
      have hBk_x : B_k.1 = (pFund u).1 := (hBdryDirDecomp hbdL).2.1.symm
      have hdetL_eq : det2D
          (cut2eAddZ1 (pFund ((usOf u)[i_prev.val]'i_prev.isLt)) (shOf u i_prev) - pFund u)
          (B_k - pFund u) =
          (sgn_x * ((cut2eAddZ1 (pFund ((usOf u)[i_prev.val]'i_prev.isLt)) (shOf u i_prev)).1 -
            (pFund u).1)) *
          (sgn_x * (B_k.2 - (pFund u).2)) := by
        calc det2D
              (cut2eAddZ1 (pFund ((usOf u)[i_prev.val]'i_prev.isLt)) (shOf u i_prev) - pFund u)
              (B_k - pFund u)
            = ((cut2eAddZ1 (pFund ((usOf u)[i_prev.val]'i_prev.isLt)) (shOf u i_prev)).1 -
                (pFund u).1) * (B_k.2 - (pFund u).2) := by
              dsimp [det2D]; rw [hBk_x]; ring
          _ = (sgn_x * sgn_x) *
              (((cut2eAddZ1 (pFund ((usOf u)[i_prev.val]'i_prev.isLt)) (shOf u i_prev)).1 -
                (pFund u).1) * (B_k.2 - (pFund u).2)) := by
              rw [hsgn_sq, one_mul]
          _ = _ := by ring
      have hdetL' : 0 < det2D
          (cut2eAddZ1 (pFund ((usOf u)[i_prev.val]'i_prev.isLt)) (shOf u i_prev) - pFund u)
          (B_k - pFund u) := by
        simpa only [hBk_eq] using hdetL
      rw [hdetL_eq] at hdetL'
      have hzL_pos : 0 < sgn_x * (B_k.2 - (pFund u).2) := by nlinarith
      
      let b_L := bChain[bChain.length - 1]'hwL
      let f_L : Finset (Fin K'.n) := {vMap u, vMap u_k, b_L}
      have hfb_L : K'.isBdryFace f_L := hbFaceL hwL
      obtain ⟨hbL_notC, hbL_side⟩ := hbPred b_L (List.getElem_mem hwL)
      have hu_ne_L : u ≠ u_k := (hBdryDirDecomp hbdL).1
      have hv_ne_L : vMap u ≠ vMap u_k := fun h => hu_ne_L (hInj_vMap h)
      have hfL_choice : f_L = fEndChoice u u_k b hbdL := by
        refine (hfEndSpec u u_k b hbdL).2.2 f_L hfb_L hSub13_pair ?_
        intro z hz
        obtain ⟨hz_in, hz_notC⟩ := Finset.mem_sdiff.mp hz
        rcases Finset.mem_insert.mp hz_in with rfl | hz1
        · exact absurd (hvMap_mem u) hz_notC
        · rcases Finset.mem_insert.mp hz1 with rfl | hz2
          · exact absurd (hvMap_mem u_k) hz_notC
          · rw [Finset.mem_singleton.mp hz2]; exact hbL_side
      obtain ⟨t, ht_in, hf_sub, _⟩ := hBdryFaceTetUniq hfb_L
      have hvu_t : vMap u ∈ zhTetFinset t := hf_sub hMem13_1
      have hbL_sdiff : b_L ∈ zhTetFinset t \ C'₂ :=
        Finset.mem_sdiff.mpr ⟨hf_sub hMem13_3, hbL_notC⟩
      obtain ⟨hZu_evL, _, _⟩ :=
        hZstar_bdry_edge u ⟨(usOf u).length - 1, hL⟩ hbdL t ht_in b_L hbL_sdiff hf_sub
      have hne_C2 : (zhTetFinset t ∩ C'₂).Nonempty :=
        ⟨vMap u, Finset.mem_inter.mpr ⟨hvu_t, hvMap_mem u⟩⟩
      have h3δ_L : 3 * δ ≤ |h' b_L - c₁| := (hTetNearC2 t ht_in hne_C2).2.2.1 b_L hbL_sdiff
      have hden_pos : 0 < |h' b_L - c₁| := by linarith
      let lam_L := δ / |h' b_L - c₁|
      have hlam_lt1 : lam_L < 1 := by
        dsimp only [lam_L]; rw [div_lt_one hden_pos]; linarith
      have hcr_u_t : cut2cCrossPt K'.n h' c₁ δ (vMap u) b_L ∈
          zhSimplexCarrier K'.n (zhTetFinset t) :=
        hCarrierMono (hSub13_first.trans hf_sub) (hCrossCarrier h3δ_L)
      have hcr_L_t : cut2cCrossPt K'.n h' c₁ δ (vMap u_k) b_L ∈
          zhSimplexCarrier K'.n (zhTetFinset t) :=
        hCarrierMono (hSub13_second.trans hf_sub) (hCrossCarrier h3δ_L)
      have hflag_eqL := hFlagEq hv_ne_L (hvMap_mem u) (hvMap_mem u_k) hbL_notC
      have hflag_t : cut2cFlagPt K'.n h' c₁ δ C'₂ f_L ∈
          zhSimplexCarrier K'.n (zhTetFinset t) := by
        dsimp only [f_L]; rw [hflag_eqL]
        exact hConvCarrier _ hcr_u_t hcr_L_t (by norm_num) (by norm_num) (by norm_num)
      have hmBot_eqL : mBotZ u u_k b = Z_star u (cut2cFlagPt K'.n h' c₁ δ C'₂ f_L) := by
        rw [hmBot_bd u u_k b hbdL, ← hfL_choice]
      have hcancelL : mBotZ u u_k b - pVertZ u b_L =
          ((1 - lam_L) / 2) * (B_k.2 - (pFund u).2) := by
        rw [hpVert_def u b_L, hmBot_eqL,
            hZstar_eq_Aut u hu_bdry t ht_in hvu_t _ hcr_u_t,
            hZstar_eq_Aut u hu_bdry t ht_in hvu_t _ hflag_t]
        dsimp only [f_L]
        rw [hflag_eqL, hAut_combo2 u t ht_in (1 / 2) (1 / 2) _ _ (by norm_num)]
        dsimp only [cut2cCrossPt]
        rw [hAut_combo2 u t ht_in (1 - lam_L) lam_L _ _ (by ring),
            hAut_combo2 u t ht_in (1 - lam_L) lam_L _ _ (by ring),
            (hAut_props u hu_bdry t ht_in hvu_t).1,
            ← hZstar_eq_Aut u hu_bdry t ht_in hvu_t (Pi.single (vMap u_k) 1)
              (hSingleCarrier (hf_sub hMem13_2)),
            hZu_evL]
        dsimp only [lam_L]; ring
      rw [hcancelL]
      nlinarith

    
    let T_side : Set (Fin K'.n → ℝ) := if u ∈ cyc₂_m then T_K'_m else T_K'_p
    have hInj_side : Set.InjOn (fun w => (ψ' w, y₂' w)) T_side := by
      dsimp only [T_side]
      split_ifs
      · exact hInj_TKm
      · exact hInj_TKp

    have hVTurn : ∀ {P_A P_B P_C : Fin K'.n → ℝ} {z_A z_B z_C : ℝ},
        (∀ α ∈ Set.Icc (0 : ℝ) 1,
          let w₁ := (1 - α) • P_A + α • P_B
          w₁ ∈ T_side ∧
          ψ' w₁ = QuotientAddGroup.mk (c₁ + (if b then 1 else -1) * δ) ∧
          y₂' w₁ = QuotientAddGroup.mk (s₂ * ((1 - α) * z_A + α * z_B))) →
        (∀ β ∈ Set.Icc (0 : ℝ) 1,
          let w₂ := (1 - β) • P_B + β • P_C
          w₂ ∈ T_side ∧
          ψ' w₂ = QuotientAddGroup.mk (c₁ + (if b then 1 else -1) * δ) ∧
          y₂' w₂ = QuotientAddGroup.mk (s₂ * ((1 - β) * z_B + β * z_C))) →
        (∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ β ∈ Set.Icc (0 : ℝ) 1,
          (1 - α) • P_A + α • P_B = (1 - β) • P_B + β • P_C → α = 1 ∧ β = 0) →
        0 < sgn_x * (z_B - z_A) →
        0 < sgn_x * (z_C - z_B) := by
      intro P_A P_B P_C z_A z_B z_C hSeg1 hSeg2 hSep hPos1
      by_contra hNotPos2
      push_neg at hNotPos2
      by_cases hCB_eq : z_C = z_B
      · obtain ⟨hm1, hψ1, hy1⟩ := hSeg1 1 ⟨by norm_num, by norm_num⟩
        obtain ⟨hm2, hψ2, hy2⟩ := hSeg2 1 ⟨by norm_num, by norm_num⟩
        have hpair : (ψ' ((1 - (1 : ℝ)) • P_A + (1 : ℝ) • P_B),
            y₂' ((1 - (1 : ℝ)) • P_A + (1 : ℝ) • P_B)) =
            (ψ' ((1 - (1 : ℝ)) • P_B + (1 : ℝ) • P_C),
             y₂' ((1 - (1 : ℝ)) • P_B + (1 : ℝ) • P_C)) := by
          ext
          · exact hψ1.trans hψ2.symm
          · rw [hy1, hy2, hCB_eq]; ring_nf
        have hw_eq := hInj_side hm1 hm2 hpair
        have h10 := (hSep 1 ⟨by norm_num, by norm_num⟩ 1 ⟨by norm_num, by norm_num⟩ hw_eq).2
        norm_num at h10
      · have hBA_ne : z_B - z_A ≠ 0 := by
          intro hz; rw [hz] at hPos1; norm_num at hPos1
        have hBC_ne : z_B - z_C ≠ 0 := sub_ne_zero.mpr (Ne.symm hCB_eq)
        let D₁ := sgn_x * (z_B - z_A)
        let D₂ := sgn_x * (z_B - z_C)
        have hD1_pos : 0 < D₁ := hPos1
        have hD2_nn : 0 ≤ D₂ := by dsimp [D₂]; linarith
        have hD2_ne : D₂ ≠ 0 := mul_ne_zero hsgn_ne hBC_ne
        have hD2_pos : 0 < D₂ := lt_of_le_of_ne hD2_nn hD2_ne.symm
        by_cases hle : D₂ ≤ D₁
        · let α : ℝ := 1 - D₂ / D₁
          have hdiv_pos : 0 < D₂ / D₁ := div_pos hD2_pos hD1_pos
          have hdiv_le1 : D₂ / D₁ ≤ 1 := (div_le_one hD1_pos).mpr hle
          have hα_mem : α ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [α]; linarith, by dsimp [α]; linarith⟩
          obtain ⟨hm1, hψ1, hy1⟩ := hSeg1 α hα_mem
          obtain ⟨hm2, hψ2, hy2⟩ := hSeg2 1 ⟨by norm_num, by norm_num⟩
          have hz_eq : (1 - α) * z_A + α * z_B = (1 - (1 : ℝ)) * z_B + (1 : ℝ) * z_C := by
            have hratio : D₂ / D₁ = (z_B - z_C) / (z_B - z_A) :=
              mul_div_mul_left (z_B - z_C) (z_B - z_A) hsgn_ne
            dsimp only [α]
            rw [hratio]
            field_simp [hBA_ne]
            ring
          have hpair : (ψ' ((1 - α) • P_A + α • P_B), y₂' ((1 - α) • P_A + α • P_B)) =
              (ψ' ((1 - (1 : ℝ)) • P_B + (1 : ℝ) • P_C),
               y₂' ((1 - (1 : ℝ)) • P_B + (1 : ℝ) • P_C)) := by
            ext
            · exact hψ1.trans hψ2.symm
            · rw [hy1, hy2, hz_eq]
          have hw_eq := hInj_side hm1 hm2 hpair
          have h10 := (hSep α hα_mem 1 ⟨by norm_num, by norm_num⟩ hw_eq).2
          norm_num at h10
        · have hlt : D₁ < D₂ := lt_of_not_ge hle
          let β : ℝ := D₁ / D₂
          have hβ_pos : 0 < β := div_pos hD1_pos hD2_pos
          have hβ_lt1 : β < 1 := (div_lt_one hD2_pos).mpr hlt
          have hβ_mem : β ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hβ_pos, le_of_lt hβ_lt1⟩
          obtain ⟨hm1, hψ1, hy1⟩ := hSeg1 0 ⟨by norm_num, by norm_num⟩
          obtain ⟨hm2, hψ2, hy2⟩ := hSeg2 β hβ_mem
          have hz_eq : (1 - (0 : ℝ)) * z_A + (0 : ℝ) * z_B = (1 - β) * z_B + β * z_C := by
            have hratio : β = (z_B - z_A) / (z_B - z_C) :=
              mul_div_mul_left (z_B - z_A) (z_B - z_C) hsgn_ne
            rw [hratio]
            field_simp [hBC_ne]
            ring
          have hpair : (ψ' ((1 - (0 : ℝ)) • P_A + (0 : ℝ) • P_B),
              y₂' ((1 - (0 : ℝ)) • P_A + (0 : ℝ) • P_B)) =
              (ψ' ((1 - β) • P_B + β • P_C), y₂' ((1 - β) • P_B + β • P_C)) := by
            ext
            · exact hψ1.trans hψ2.symm
            · rw [hy1, hy2, hz_eq]
          have hw_eq := hInj_side hm1 hm2 hpair
          have h01 := (hSep 0 ⟨by norm_num, by norm_num⟩ β hβ_mem hw_eq).1
          norm_num at h01

    
    have hArcMono : ∀ (r : ℕ) (hr : r + 1 < bChain.length),
        0 < sgn_x * (pVertZ u (bChain[r + 1]'hr) -
          pVertZ u (bChain[r]'(Nat.lt_of_succ_lt hr))) := by
      intro r
      induction r with
      | zero =>
        intro hr
        have hw0 : 0 < bChain.length := Nat.lt_of_succ_lt hr
        let b₀ := bChain[0]'hw0
        let b₁ := bChain[1]'hr
        let P_A := cut2cFlagPt K'.n h' c₁ δ C'₂ {vMap u, vMap u₀, b₀}
        let P_B := cut2cCrossPt K'.n h' c₁ δ (vMap u) b₀
        let P_C := cut2cCrossPt K'.n h' c₁ δ (vMap u) b₁
        refine hVTurn (P_A := P_A) (P_B := P_B) (P_C := P_C)
          (z_A := mBotZ u u₀ b) (z_B := pVertZ u b₀) (z_C := pVertZ u b₁) ?_ ?_ ?_
          (by simpa using hStep0 hw0)
        · intro α hα
          have hcs := hCornerSimp b₀ u₀ (Set.mem_insert u₀ _) (List.getElem_mem hw0)
            (hbFace0 hw0) 0 α (1 - α) le_rfl hα.1 (by linarith [hα.2]) (by ring)
          have hw_eq : (0 : ℝ) • Pi.single (vMap u) 1 + α • P_B + (1 - α) • P_A =
              (1 - α) • P_A + α • P_B := by
            ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          refine ⟨?_, ?_, ?_⟩
          · dsimp only [T_side]
            split_ifs with hum
            · rw [← hw_eq]; exact hcs.1 hum
            · rw [← hw_eq]; exact hcs.2.1 (hu_bdry.resolve_left hum)
          · rw [← hw_eq, hcs.2.2.1]; congr 1; ring
          · rw [← hw_eq, hcs.2.2.2]; congr 1; ring
        · intro β hβ
          have has := hArcSimp 0 hr 0 (1 - β) β le_rfl (by linarith [hβ.2]) hβ.1 (by ring)
          have hw_eq : (0 : ℝ) • Pi.single (vMap u) 1 + (1 - β) • P_B + β • P_C =
              (1 - β) • P_B + β • P_C := by
            ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          refine ⟨?_, ?_, ?_⟩
          · dsimp only [T_side]
            split_ifs with hum
            · rw [← hw_eq]; exact has.1 hum
            · rw [← hw_eq]; exact has.2.1 (hu_bdry.resolve_left hum)
          · rw [← hw_eq, has.2.2.1]; congr 1; ring
          · rw [← hw_eq, has.2.2.2]; congr 1; ring
        · intro α _ β _ hEq
          have hu_ne_0 : u ≠ u₀ := (hBdryDirDecomp hbd0).1
          have hv_ne_0 : vMap u ≠ vMap u₀ := fun h => hu_ne_0 (hInj_vMap h)
          obtain ⟨hb₀_notC, _⟩ := hbPred b₀ (List.getElem_mem hw0)
          obtain ⟨hb₁_notC, _⟩ := hbPred b₁ (List.getElem_mem hr)
          obtain ⟨t, ht_in, hf_sub, _⟩ := hBdryFaceTetUniq (hbFaceMid 0 hr)
          have hne_C2 : (zhTetFinset t ∩ C'₂).Nonempty :=
            ⟨vMap u, Finset.mem_inter.mpr ⟨hf_sub hMem13_1, hvMap_mem u⟩⟩
          have h3δ₀ : 3 * δ ≤ |h' b₀ - c₁| :=
            (hTetNearC2 t ht_in hne_C2).2.2.1 b₀
              (Finset.mem_sdiff.mpr ⟨hf_sub hMem13_2, hb₀_notC⟩)
          have h3δ₁ : 3 * δ ≤ |h' b₁ - c₁| :=
            (hTetNearC2 t ht_in hne_C2).2.2.1 b₁
              (Finset.mem_sdiff.mpr ⟨hf_sub hMem13_3, hb₁_notC⟩)
          have hlam0_lt1 : δ / |h' b₀ - c₁| < 1 :=
            (div_lt_one (by linarith)).mpr (by linarith)
          have hlam1_pos : 0 < δ / |h' b₁ - c₁| := div_pos hδ_pos (by linarith)
          have hv0_ne_b0 : vMap u₀ ≠ b₀ := fun h => hb₀_notC (h ▸ hvMap_mem u₀)
          have hv0_ne_b1 : vMap u₀ ≠ b₁ := fun h => hb₁_notC (h ▸ hvMap_mem u₀)
          have hvu_ne_b1 : b₁ ≠ vMap u := fun h => hb₁_notC (h ▸ hvMap_mem u)
          have hb1_ne_b0 : b₁ ≠ b₀ := by
            intro h
            have hidx := (hbNodup.getElem_inj_iff).mp h
            omega
          
          have hEval0 := congrFun hEq (vMap u₀)
          have hPA_v0 : P_A (vMap u₀) = (1 - δ / |h' b₀ - c₁|) / 2 := by
            dsimp only [P_A]
            rw [hFlagEq hv_ne_0 (hvMap_mem u) (hvMap_mem u₀) hb₀_notC]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              hCrossEvalOther hv_ne_0.symm hv0_ne_b0, hCrossEvalFirst hv0_ne_b0]
            ring
          have hPB_v0 : P_B (vMap u₀) = 0 := hCrossEvalOther hv_ne_0.symm hv0_ne_b0
          have hPC_v0 : P_C (vMap u₀) = 0 := hCrossEvalOther hv_ne_0.symm hv0_ne_b1
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hPA_v0, hPB_v0, hPC_v0] at hEval0
          have hα1 : α = 1 := by nlinarith
          
          have hEval1 := congrFun hEq b₁
          have hPA_b1 : P_A b₁ = 0 := by
            dsimp only [P_A]
            rw [hFlagEq hv_ne_0 (hvMap_mem u) (hvMap_mem u₀) hb₀_notC]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              hCrossEvalOther hvu_ne_b1 hb1_ne_b0, hCrossEvalOther hv0_ne_b1.symm hb1_ne_b0]
            ring
          have hPB_b1 : P_B b₁ = 0 := hCrossEvalOther hvu_ne_b1 hb1_ne_b0
          have hPC_b1 : P_C b₁ = δ / |h' b₁ - c₁| := hCrossEvalSecond hvu_ne_b1
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hPA_b1, hPB_b1, hPC_b1] at hEval1
          have hβ0 : β = 0 := by nlinarith
          exact ⟨hα1, hβ0⟩
      | succ r ih =>
        intro hr'
        have hr : r + 1 < bChain.length := Nat.lt_of_succ_lt hr'
        have hr0 : r < bChain.length := Nat.lt_of_succ_lt hr
        let wA := bChain[r]'hr0
        let wB := bChain[r + 1]'hr
        let wC := bChain[r + 2]'hr'
        let P_A := cut2cCrossPt K'.n h' c₁ δ (vMap u) wA
        let P_B := cut2cCrossPt K'.n h' c₁ δ (vMap u) wB
        let P_C := cut2cCrossPt K'.n h' c₁ δ (vMap u) wC
        refine hVTurn (P_A := P_A) (P_B := P_B) (P_C := P_C)
          (z_A := pVertZ u wA) (z_B := pVertZ u wB) (z_C := pVertZ u wC) ?_ ?_ ?_ (ih hr)
        · intro α hα
          have has := hArcSimp r hr 0 (1 - α) α le_rfl (by linarith [hα.2]) hα.1 (by ring)
          have hw_eq : (0 : ℝ) • Pi.single (vMap u) 1 + (1 - α) • P_A + α • P_B =
              (1 - α) • P_A + α • P_B := by
            ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          refine ⟨?_, ?_, ?_⟩
          · dsimp only [T_side]
            split_ifs with hum
            · rw [← hw_eq]; exact has.1 hum
            · rw [← hw_eq]; exact has.2.1 (hu_bdry.resolve_left hum)
          · rw [← hw_eq, has.2.2.1]; congr 1; ring
          · rw [← hw_eq, has.2.2.2]; congr 1; ring
        · intro β hβ
          have has := hArcSimp (r + 1) hr' 0 (1 - β) β le_rfl (by linarith [hβ.2]) hβ.1 (by ring)
          have hw_eq : (0 : ℝ) • Pi.single (vMap u) 1 + (1 - β) • P_B + β • P_C =
              (1 - β) • P_B + β • P_C := by
            ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          refine ⟨?_, ?_, ?_⟩
          · dsimp only [T_side]
            split_ifs with hum
            · rw [← hw_eq]; exact has.1 hum
            · rw [← hw_eq]; exact has.2.1 (hu_bdry.resolve_left hum)
          · rw [← hw_eq, has.2.2.1]; congr 1; ring
          · rw [← hw_eq, has.2.2.2]; congr 1; ring
        · intro α _ β _ hEq
          obtain ⟨hwA_notC, _⟩ := hbPred wA (List.getElem_mem hr0)
          obtain ⟨hwB_notC, _⟩ := hbPred wB (List.getElem_mem hr)
          obtain ⟨hwC_notC, _⟩ := hbPred wC (List.getElem_mem hr')
          obtain ⟨tA, htA, hvu_tA, hwA_tA⟩ := hbVertTet ⟨r, hr0⟩
          obtain ⟨tC, htC, hvu_tC, hwC_tC⟩ := hbVertTet ⟨r + 2, hr'⟩
          have h3δA : 3 * δ ≤ |h' wA - c₁| :=
            (hTetNearC2 tA htA ⟨vMap u, Finset.mem_inter.mpr ⟨hvu_tA, hvMap_mem u⟩⟩).2.2.1 wA
              (Finset.mem_sdiff.mpr ⟨hwA_tA, hwA_notC⟩)
          have h3δC : 3 * δ ≤ |h' wC - c₁| :=
            (hTetNearC2 tC htC ⟨vMap u, Finset.mem_inter.mpr ⟨hvu_tC, hvMap_mem u⟩⟩).2.2.1 wC
              (Finset.mem_sdiff.mpr ⟨hwC_tC, hwC_notC⟩)
          have hlamA_pos : 0 < δ / |h' wA - c₁| := div_pos hδ_pos (by linarith)
          have hlamC_pos : 0 < δ / |h' wC - c₁| := div_pos hδ_pos (by linarith)
          have hwA_ne_u : wA ≠ vMap u := fun h => hwA_notC (h ▸ hvMap_mem u)
          have hwC_ne_u : wC ≠ vMap u := fun h => hwC_notC (h ▸ hvMap_mem u)
          have hwA_ne_B : wA ≠ wB := fun h => by
            have := (hbNodup.getElem_inj_iff).mp h; omega
          have hwA_ne_C : wA ≠ wC := fun h => by
            have := (hbNodup.getElem_inj_iff).mp h; omega
          have hwC_ne_B : wC ≠ wB := fun h => by
            have := (hbNodup.getElem_inj_iff).mp h; omega
          
          have hEvalA := congrFun hEq wA
          have hPA_A : P_A wA = δ / |h' wA - c₁| := hCrossEvalSecond hwA_ne_u
          have hPB_A : P_B wA = 0 := hCrossEvalOther hwA_ne_u hwA_ne_B
          have hPC_A : P_C wA = 0 := hCrossEvalOther hwA_ne_u hwA_ne_C
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hPA_A, hPB_A, hPC_A] at hEvalA
          have hα1 : α = 1 := by nlinarith
          
          have hEvalC := congrFun hEq wC
          have hPA_C : P_A wC = 0 := hCrossEvalOther hwC_ne_u hwA_ne_C.symm
          have hPB_C : P_B wC = 0 := hCrossEvalOther hwC_ne_u hwC_ne_B
          have hPC_C : P_C wC = δ / |h' wC - c₁| := hCrossEvalSecond hwC_ne_u
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hPA_C, hPB_C, hPC_C] at hEvalC
          have hβ0 : β = 0 := by nlinarith
          exact ⟨hα1, hβ0⟩

    exact ⟨hProx, hStep0, fun r hr => ⟨hArcMono r hr, hArcSimp r hr⟩, hStepL, hCornerSimp⟩

