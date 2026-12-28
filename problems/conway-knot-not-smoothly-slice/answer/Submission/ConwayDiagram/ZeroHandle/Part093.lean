import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part091
import Submission.ConwayDiagram.ZeroHandle.Part092

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem fc1tp_lids_preconn_and_bicollar_incomp : ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (K : ZHCombMan3)
      (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₀ C₁ : Finset (Fin K.n))
      (σ_side : Fin K.n → ℤ)
      (W_loop : List (Fin K.n))
      (N₂ : ℕ) (tris₂ : List (CombTri N₂))
      (K' : ZHCombMan3)
      (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (σ'_side : Fin K'.n → ℤ)
      (vMap : Fin N₂ → Fin K'.n)
      (emb_out : {w : Fin K.n // w ∉ C₁} → Fin K'.n)
      (M₁ : ZHCombMan3)
      (ι₁ : (Fin M₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (T_minus T_plus B_in₁ : Set (Fin M₁.n → ℝ)),
      IsClosedOriSurf2 N₂ tris₂ →
      (tris₂.map dTriFinset).Nodup →
      IsPreconnected K.carrier →
      3 ≤ W_loop.length →
      (∀ k : Fin W_loop.length,
        ¬ (W_loop[k.val]'k.isLt ∈ X₀ ∧
           W_loop[(k.val + 1) % W_loop.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) ∈ X₀)) →
      C₁ ⊆ X₀ →
      fc1WalkCrossMod2 C₁ σ_side W_loop = 1 →
      IsFC1TPPushforwardSpec W₁₁ t₀ K ι_K X₀ C₁ σ_side W_loop N₂ tris₂
        K' ι_K' σ'_side vMap emb_out →
      IsFC1TPCutGeomSpec K' ι_K' σ'_side vMap M₁ ι₁ T_minus T_plus B_in₁ →
      fc1tDualBicollarSet K' ι_K' vMap ⊆ W₁₁.carrier →
      (∀ γ₀ : ℝ → (Fin W₁₁.n → ℝ),
        ContinuousOn γ₀ (Set.Icc (0 : ℝ) 1) →
        γ₀ 0 = γ₀ 1 →
        Set.MapsTo γ₀ (Set.Icc (0 : ℝ) 1)
          (ι_K' '' surf2Carrier K'.n
            (tris₂.map (fun τ => ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n))))) →
        IsZHNullhomotopicLoopIn W₁₁.carrier γ₀ →
        IsZHNullhomotopicLoopIn
          (ι_K' '' surf2Carrier K'.n
            (tris₂.map (fun τ => ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n))))) γ₀) →
      IsPreconnected M₁.carrier ∧
      (∀ γ : ℝ → (Fin W₁₁.n → ℝ),
        ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
        γ 0 = γ 1 →
        Set.MapsTo γ (Set.Icc (0 : ℝ) 1) (fc1tDualBicollarSet K' ι_K' vMap) →
        IsZHNullhomotopicLoopIn W₁₁.carrier γ →
        IsZHNullhomotopicLoopIn (fc1tDualBicollarSet K' ι_K' vMap) γ) :=
by
  intro W₁₁ t₀ K ι_K X₀ C₁ σ_side W_loop N₂ tris₂ K' ι_K' σ'_side vMap emb_out
    M₁ ι₁ T_minus T_plus B_in₁
    hOri2 hNodup2 hPre_K hW_len hW_no_adj hC1_sub_X0 hWalkC1
    hPush hCutGeom hX1_sub_W11 hIncomp_surf
  
  have hComp_carr : ∀ (M : ZHCombMan3), IsCompact M.carrier := by
    intro M
    let boxM : Set (Fin M.n → ℝ) := Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1)
    have hComp_box : IsCompact boxM := isCompact_univ_pi (fun _ => isCompact_Icc)
    have hComp_simp : ∀ f : Finset (Fin M.n), IsCompact (zhSimplexCarrier M.n f) := by
      intro f
      have hCl_f : IsClosed (zhSimplexCarrier M.n f) := by
        have hEq : zhSimplexCarrier M.n f =
            ((⋂ i : Fin M.n, {w : Fin M.n → ℝ | 0 ≤ w i}) ∩ {w | ∑ i : Fin M.n, w i = 1}) ∩
            (⋂ i : Fin M.n, {w : Fin M.n → ℝ | i ∉ f → w i = 0}) := by
          ext w
          simp only [zhSimplexCarrier, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, and_assoc]
        rw [hEq]
        refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
          (isClosed_eq (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const)).inter
          (isClosed_iInter fun i => ?_)
        by_cases hi : i ∉ f
        · have hSetEq : {w : Fin M.n → ℝ | i ∉ f → w i = 0} = {w : Fin M.n → ℝ | w i = 0} := by
            ext w; simp [hi]
          rw [hSetEq]; exact isClosed_eq (continuous_apply i) continuous_const
        · have hSetEq : {w : Fin M.n → ℝ | i ∉ f → w i = 0} = Set.univ := by
            ext w; simp [hi]
          rw [hSetEq]; exact isClosed_univ
      refine IsCompact.of_isClosed_subset hComp_box hCl_f ?_
      intro w hw i _
      exact ⟨hw.1 i, hw.2.1 ▸ Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)⟩
    have hEq_M : M.carrier =
        ⋃ t ∈ ({t | t ∈ M.tets} : Set (Fin M.n × Fin M.n × Fin M.n × Fin M.n)),
          zhSimplexCarrier M.n (zhTetFinset t) := by
      ext w; simp [ZHCombMan3.carrier]
    rw [hEq_M]
    exact M.tets.finite_toSet.isCompact_biUnion (fun t _ => hComp_simp (zhTetFinset t))

  
  have hLid : ∀ (posSide : Bool),
      (fc1tDualLidSet K' ι_K' σ'_side vMap posSide).Nonempty ∧
      IsPreconnected (fc1tDualLidSet K' ι_K' σ'_side vMap posSide) := by
    intro posSide
    have hTwo : IsFC1TTwoSidedTorusInMan3 K' ι_K' σ'_side N₂ tris₂ vMap := hPush.1
    obtain ⟨_, hTris2_ne, hTris2_nd, hTriDistinct, hDirEdges_nd, _, hVertFan, hSurfConn⟩ := id hOri2
    obtain ⟨hFC1, _, hInj_vMap, hNoAllC, hFull2, hFull3, hSides, hNoBdry,
      hZeroIff, hSignPM, hNoMix⟩ := id hTwo
    obtain ⟨hTets_ne, hMapTet_nd, hTetCard4, _, hFace12, _, hVertLink⟩ := id hFC1
    have hInjOnOfMapNodup : ∀ {α β : Type} {g : α → β} {l : List α},
        (l.map g).Nodup → ∀ a ∈ l, ∀ b ∈ l, g a = g b → a = b := by
      intro α β g l hnd
      induction l with
      | nil => intro a ha; cases ha
      | cons x xs ih =>
        rw [List.map_cons, List.nodup_cons] at hnd
        intro a ha b hb hgab
        rcases List.mem_cons.mp ha with rfl | ha' <;>
        rcases List.mem_cons.mp hb with rfl | hb'
        · rfl
        · exfalso; exact hnd.1 (hgab ▸ List.mem_map_of_mem hb')
        · exfalso; exact hnd.1 (hgab.symm ▸ List.mem_map_of_mem ha')
        · exact ih hnd.2 a ha' b hb' hgab
    have hPairwiseNe : ∀ {α : Type} {R : α → α → Prop} {l : List α},
        (∀ x y, R x y → R y x) → List.Pairwise R l →
        ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b := by
      intro α R l hSymm hPW
      induction hPW with
      | nil => intro a ha; cases ha
      | @cons x xs hx _ ih =>
        intro a ha b hb hne
        rcases List.mem_cons.mp ha with rfl | ha' <;>
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact absurd rfl hne
        · exact hx b hb'
        · exact hSymm _ _ (hx a ha')
        · exact ih a ha' b hb' hne
    have hFilterFilter : ∀ {α : Type} (l : List α) (p q r : α → Bool),
        (∀ x ∈ l, (p x && q x) = r x) → (l.filter p).filter q = l.filter r := by
      intro α l p q r hcongr
      induction l with
      | nil => rfl
      | cons x xs ih =>
        have hx := hcongr x List.mem_cons_self
        have hxs := ih (fun y hy => hcongr y (List.mem_cons_of_mem x hy))
        by_cases hp : p x = true
        · by_cases hq : q x = true
          · have hr : r x = true := by rw [← hx, hp, hq]; rfl
            simp [List.filter, hp, hq, hr, hxs]
          · have hq' : q x = false := Bool.eq_false_iff.mpr hq
            have hr : r x = false := by rw [← hx, hp, hq']; rfl
            simp [List.filter, hp, hq', hr, hxs]
        · have hp' : p x = false := Bool.eq_false_iff.mpr hp
          have hr : r x = false := by rw [← hx, hp']; rfl
          simp [List.filter, hp', hr, hxs]
    have hTets_nd : K'.tets.Nodup := List.Nodup.of_map zhTetFinset hMapTet_nd
    let C'₁ : Finset (Fin K'.n) := Finset.univ.image vMap
    let sgn : ℤ := if posSide then 1 else -1
    let L_sgn : Set (Fin W₁₁.n → ℝ) := fc1tDualLidSet K' ι_K' σ'_side vMap posSide
    let p_tet : (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) → (Fin W₁₁.n → ℝ) :=
      fun t => ι_K' (simpBarycenter K'.n (zhTetFinset t))
    let T_sgn : (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) → Prop :=
      fun t => t ∈ K'.tets ∧ (zhTetFinset t ∩ C'₁).Nonempty ∧ ∃ w ∈ zhTetFinset t, σ'_side w = sgn
    let LidConn : (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) →
        (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) → Prop :=
      fun t₁ t₂ => ∃ Q : Set (Fin W₁₁.n → ℝ),
        Q ⊆ L_sgn ∧ IsPreconnected Q ∧ p_tet t₁ ∈ Q ∧ p_tet t₂ ∈ Q
    have hSgn_ne0 : sgn ≠ 0 := by cases posSide <;> decide
    have hNotC_of_sgn : ∀ w : Fin K'.n, σ'_side w = sgn → w ∉ C'₁ := by
      intro w hw hc
      exact hSgn_ne0 (hw.symm.trans ((hZeroIff w).mpr hc))
    have hPureSign : ∀ t, T_sgn t → ∀ v ∈ zhTetFinset t, v ∉ C'₁ → σ'_side v = sgn := by
      rintro t ⟨ht, hne, w, hw_t, hw_sgn⟩ v hv_t hv_notC
      have hv_pm := hSignPM t ht hne v hv_t hv_notC
      cases posSide
      · dsimp [sgn] at hw_sgn ⊢
        rcases hv_pm with hneg | hpos
        · exact hneg
        · exfalso; exact hNoMix t ht hne ⟨⟨w, hw_t, hw_sgn⟩, ⟨v, hv_t, hpos⟩⟩
      · dsimp [sgn] at hw_sgn ⊢
        rcases hv_pm with hneg | hpos
        · exfalso; exact hNoMix t ht hne ⟨⟨v, hv_t, hneg⟩, ⟨w, hw_t, hw_sgn⟩⟩
        · exact hpos
    have hLidConn_symm : ∀ {t₁ t₂}, LidConn t₁ t₂ → LidConn t₂ t₁ := by
      rintro t₁ t₂ ⟨Q, hQL, hPreQ, h1, h2⟩
      exact ⟨Q, hQL, hPreQ, h2, h1⟩
    have hLidConn_trans : ∀ {t₁ t₂ t₃}, LidConn t₁ t₂ → LidConn t₂ t₃ → LidConn t₁ t₃ := by
      rintro t₁ t₂ t₃ ⟨Q₁, hQ1L, hPre1, h11, h12⟩ ⟨Q₂, hQ2L, hPre2, h22, h23⟩
      exact ⟨Q₁ ∪ Q₂, Set.union_subset hQ1L hQ2L,
        hPre1.union (p_tet t₂) h12 h22 hPre2, Or.inl h11, Or.inr h23⟩
    have hLidTri : ∀ (u : Fin N₂) (w : Fin K'.n) (s₂ : Finset (Fin K'.n))
        (t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n),
        t ∈ K'.tets → σ'_side w = sgn →
        ({vMap u, w} : Finset (Fin K'.n)) ⊂ s₂ → s₂ ⊂ zhTetFinset t →
        let Δ := ι_K' '' convexHull ℝ ({simpBarycenter K'.n {vMap u, w},
          simpBarycenter K'.n s₂, simpBarycenter K'.n (zhTetFinset t)} : Set (Fin K'.n → ℝ))
        Δ ⊆ L_sgn ∧ IsPreconnected Δ ∧
        ι_K' (simpBarycenter K'.n {vMap u, w}) ∈ Δ ∧ p_tet t ∈ Δ ∧ T_sgn t := by
      intro u w s₂ t ht hw_sgn hs12 hs23 Δ
      have hvu_t : vMap u ∈ zhTetFinset t :=
        hs23.subset (hs12.subset (by simp))
      have hw_t : w ∈ zhTetFinset t :=
        hs23.subset (hs12.subset (by simp))
      refine ⟨?_, ((convex_convexHull ℝ _).linear_image ι_K').isPreconnected,
        Set.mem_image_of_mem ι_K' (subset_convexHull ℝ _ (by simp)),
        Set.mem_image_of_mem ι_K' (subset_convexHull ℝ _ (by simp)),
        ⟨ht, ⟨vMap u, Finset.mem_inter.mpr ⟨hvu_t, Finset.mem_image_of_mem vMap (Finset.mem_univ u)⟩⟩,
          w, hw_t, hw_sgn⟩⟩
      intro x hx
      exact ⟨u, w, s₂, t, ht, hw_sgn, hs12, hs23, hx⟩
    have hBridgeA : ∀ (t₁ t₂ : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n)
        (u : Fin N₂) (w : Fin K'.n),
        t₁ ∈ K'.tets → t₂ ∈ K'.tets → σ'_side w = sgn →
        ({vMap u, w} : Finset (Fin K'.n)) ⊆ zhTetFinset t₁ →
        ({vMap u, w} : Finset (Fin K'.n)) ⊆ zhTetFinset t₂ →
        LidConn t₁ t₂ := by
      intro t₁ t₂ u w ht₁ ht₂ hw_sgn hsub₁ hsub₂
      have hvu_ne : vMap u ≠ w := fun heq =>
        hNotC_of_sgn w hw_sgn (heq ▸ Finset.mem_image_of_mem vMap (Finset.mem_univ u))
      have hpair_card : ({vMap u, w} : Finset (Fin K'.n)).card = 2 := Finset.card_pair hvu_ne
      have hMakeTri : ∀ (t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n),
          t ∈ K'.tets → ({vMap u, w} : Finset (Fin K'.n)) ⊆ zhTetFinset t →
          ∃ Q : Set (Fin W₁₁.n → ℝ), Q ⊆ L_sgn ∧ IsPreconnected Q ∧
            ι_K' (simpBarycenter K'.n {vMap u, w}) ∈ Q ∧ p_tet t ∈ Q := by
        intro t ht hsub
        have hsdiff_pos : 0 < (zhTetFinset t \ {vMap u, w}).card := by
          rw [Finset.card_sdiff_of_subset hsub, hTetCard4 t ht, hpair_card]; omega
        obtain ⟨y, hy⟩ := Finset.card_pos.mp hsdiff_pos
        obtain ⟨hy_t, hy_not⟩ := Finset.mem_sdiff.mp hy
        let s₂ := insert y ({vMap u, w} : Finset (Fin K'.n))
        have hs₂_card : s₂.card = 3 := by
          rw [Finset.card_insert_of_notMem hy_not, hpair_card]
        have hs12 : ({vMap u, w} : Finset (Fin K'.n)) ⊂ s₂ := Finset.ssubset_insert hy_not
        have hs23 : s₂ ⊂ zhTetFinset t := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.insert_subset hy_t hsub, fun heq => ?_⟩
          have := congrArg Finset.card heq
          have := hTetCard4 t ht; omega
        obtain ⟨hSubL, hPre, hq, hp, _⟩ := hLidTri u w s₂ t ht hw_sgn hs12 hs23
        exact ⟨_, hSubL, hPre, hq, hp⟩
      obtain ⟨Q₁, hQ1L, hPre1, hq1, hp1⟩ := hMakeTri t₁ ht₁ hsub₁
      obtain ⟨Q₂, hQ2L, hPre2, hq2, hp2⟩ := hMakeTri t₂ ht₂ hsub₂
      exact ⟨Q₁ ∪ Q₂, Set.union_subset hQ1L hQ2L,
        hPre1.union _ hq1 hq2 hPre2, Or.inl hp1, Or.inr hp2⟩
    have hLidConn_refl : ∀ t, T_sgn t → LidConn t t ∧ p_tet t ∈ L_sgn := by
      rintro t ⟨ht, ⟨v₀, hv₀⟩, w, hw_t, hw_sgn⟩
      obtain ⟨hv₀_t, hv₀_C⟩ := Finset.mem_inter.mp hv₀
      obtain ⟨u₀, _, rfl⟩ := Finset.mem_image.mp hv₀_C
      have hsub : ({vMap u₀, w} : Finset (Fin K'.n)) ⊆ zhTetFinset t := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hconn := hBridgeA t t u₀ w ht ht hw_sgn hsub hsub
      rcases hconn with ⟨Q, hQL, hPreQ, hp, _⟩
      exact ⟨⟨Q, hQL, hPreQ, hp, hp⟩, hQL hp⟩
    let f_of : CombTri N₂ → Finset (Fin K'.n) :=
      fun τ => {vMap τ.1, vMap τ.2.1, vMap τ.2.2}
    have hf_card3 : ∀ τ ∈ tris₂, (f_of τ).card = 3 ∧ f_of τ ⊆ C'₁ := by
      intro τ hτ
      obtain ⟨h12, h23, h31⟩ := hTriDistinct τ hτ
      have hv12 : vMap τ.1 ≠ vMap τ.2.1 := fun h => h12 (hInj_vMap h)
      have hv23 : vMap τ.2.1 ≠ vMap τ.2.2 := fun h => h23 (hInj_vMap h)
      have hv13 : vMap τ.1 ≠ vMap τ.2.2 := fun h => h31 (hInj_vMap h).symm
      refine ⟨?_, ?_⟩
      · change (insert (vMap τ.1) ({vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n))).card = 3
        rw [Finset.card_insert_of_notMem (by simp [hv12, hv13]), Finset.card_pair hv23]
      · intro x hx
        simp only [f_of, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;>
          exact Finset.mem_image_of_mem vMap (Finset.mem_univ _)
    let t_def := K'.tets.head hTets_ne
    let t_neg_of : CombTri N₂ → (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) := fun τ =>
      by classical exact if hτ : τ ∈ tris₂ then Classical.choose (hSides τ hτ).1 else t_def
    let t_pos_of : CombTri N₂ → (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) := fun τ =>
      by classical exact if hτ : τ ∈ tris₂ then Classical.choose (hSides τ hτ).2 else t_def
    let t_can : CombTri N₂ → (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) :=
      fun τ => if posSide then t_pos_of τ else t_neg_of τ
    have ht_neg_spec : ∀ τ ∈ tris₂,
        t_neg_of τ ∈ K'.tets ∧ f_of τ ⊆ zhTetFinset (t_neg_of τ) ∧
        ∃ w ∈ zhTetFinset (t_neg_of τ) \ f_of τ,
          σ'_side w = -1 ∧ zhTetFinset (t_neg_of τ) = insert w (f_of τ) := by
      intro τ hτ
      have hd : t_neg_of τ = Classical.choose (hSides τ hτ).1 := dif_pos hτ
      obtain ⟨ht, hf_sub, hsign⟩ := Classical.choose_spec (hSides τ hτ).1
      rw [← hd] at ht hf_sub hsign
      have hsdiff_card : (zhTetFinset (t_neg_of τ) \ f_of τ).card = 1 := by
        rw [Finset.card_sdiff_of_subset hf_sub, hTetCard4 _ ht, (hf_card3 τ hτ).1]
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hsdiff_card
      have hw_mem : w ∈ zhTetFinset (t_neg_of τ) \ f_of τ := hw ▸ Finset.mem_singleton_self w
      obtain ⟨hw_t, hw_notf⟩ := Finset.mem_sdiff.mp hw_mem
      have heq_ins : zhTetFinset (t_neg_of τ) = insert w (f_of τ) := by
        symm
        refine Finset.eq_of_subset_of_card_le (Finset.insert_subset hw_t hf_sub) ?_
        rw [hTetCard4 _ ht, Finset.card_insert_of_notMem hw_notf, (hf_card3 τ hτ).1]
      exact ⟨ht, hf_sub, w, hw_mem, hsign w hw_mem, heq_ins⟩
    have ht_pos_spec : ∀ τ ∈ tris₂,
        t_pos_of τ ∈ K'.tets ∧ f_of τ ⊆ zhTetFinset (t_pos_of τ) ∧
        ∃ w ∈ zhTetFinset (t_pos_of τ) \ f_of τ,
          σ'_side w = 1 ∧ zhTetFinset (t_pos_of τ) = insert w (f_of τ) := by
      intro τ hτ
      have hd : t_pos_of τ = Classical.choose (hSides τ hτ).2 := dif_pos hτ
      obtain ⟨ht, hf_sub, hsign, _⟩ := Classical.choose_spec (hSides τ hτ).2
      rw [← hd] at ht hf_sub hsign
      have hsdiff_card : (zhTetFinset (t_pos_of τ) \ f_of τ).card = 1 := by
        rw [Finset.card_sdiff_of_subset hf_sub, hTetCard4 _ ht, (hf_card3 τ hτ).1]
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hsdiff_card
      have hw_mem : w ∈ zhTetFinset (t_pos_of τ) \ f_of τ := hw ▸ Finset.mem_singleton_self w
      obtain ⟨hw_t, hw_notf⟩ := Finset.mem_sdiff.mp hw_mem
      have heq_ins : zhTetFinset (t_pos_of τ) = insert w (f_of τ) := by
        symm
        refine Finset.eq_of_subset_of_card_le (Finset.insert_subset hw_t hf_sub) ?_
        rw [hTetCard4 _ ht, Finset.card_insert_of_notMem hw_notf, (hf_card3 τ hτ).1]
      exact ⟨ht, hf_sub, w, hw_mem, hsign w hw_mem, heq_ins⟩
    have ht_can_spec : ∀ τ ∈ tris₂,
        t_can τ ∈ K'.tets ∧ f_of τ ⊆ zhTetFinset (t_can τ) ∧ T_sgn (t_can τ) ∧
        ∃ w ∈ zhTetFinset (t_can τ) \ f_of τ,
          σ'_side w = sgn ∧ zhTetFinset (t_can τ) = insert w (f_of τ) := by
      intro τ hτ
      cases posSide
      · dsimp [t_can, sgn]
        obtain ⟨ht, hf_sub, w, hw_sd, hw_sgn, hins⟩ := ht_neg_spec τ hτ
        have hvu : vMap τ.1 ∈ zhTetFinset (t_neg_of τ) ∩ C'₁ :=
          Finset.mem_inter.mpr ⟨hf_sub (by simp [f_of]),
            Finset.mem_image_of_mem vMap (Finset.mem_univ _)⟩
        exact ⟨ht, hf_sub, ⟨ht, ⟨vMap τ.1, hvu⟩, w, (Finset.mem_sdiff.mp hw_sd).1, hw_sgn⟩,
          w, hw_sd, hw_sgn, hins⟩
      · dsimp [t_can, sgn]
        obtain ⟨ht, hf_sub, w, hw_sd, hw_sgn, hins⟩ := ht_pos_spec τ hτ
        have hvu : vMap τ.1 ∈ zhTetFinset (t_pos_of τ) ∩ C'₁ :=
          Finset.mem_inter.mpr ⟨hf_sub (by simp [f_of]),
            Finset.mem_image_of_mem vMap (Finset.mem_univ _)⟩
        exact ⟨ht, hf_sub, ⟨ht, ⟨vMap τ.1, hvu⟩, w, (Finset.mem_sdiff.mp hw_sd).1, hw_sgn⟩,
          w, hw_sd, hw_sgn, hins⟩
    have ht_can_uniq : ∀ τ ∈ tris₂, ∀ t ∈ K'.tets,
        f_of τ ⊆ zhTetFinset t → T_sgn t → t = t_can τ := by
      intro τ hτ t ht hf_sub hTsgn
      obtain ⟨ht_n, hfn, wn, hwn_sd, hwn_sgn, hins_n⟩ := ht_neg_spec τ hτ
      obtain ⟨ht_p, hfp, wp, hwp_sd, hwp_sgn, hins_p⟩ := ht_pos_spec τ hτ
      have hnp_ne : t_neg_of τ ≠ t_pos_of τ := by
        intro heq
        have hwn_p : wn ∈ zhTetFinset (t_pos_of τ) := heq ▸ (Finset.mem_sdiff.mp hwn_sd).1
        rw [hins_p] at hwn_p
        rcases Finset.mem_insert.mp hwn_p with rfl | hwn_f
        · linarith
        · exact (Finset.mem_sdiff.mp hwn_sd).2 hwn_f
      let F_list := K'.tets.filter (fun t' => decide (f_of τ ⊆ zhTetFinset t'))
      have hlen12 := hFace12 (f_of τ) (hf_card3 τ hτ).1 ⟨t, ht, hf_sub⟩
      have hcard_le2 : F_list.toFinset.card ≤ 2 := by
        rw [List.toFinset_card_of_nodup (hTets_nd.filter _)]
        rcases hlen12 with h1 | h2 <;> omega
      have hpair_sub : ({t_neg_of τ, t_pos_of τ} : Finset _) ⊆ F_list.toFinset := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [List.mem_toFinset, List.mem_filter]
        rcases hx with rfl | rfl
        · exact ⟨ht_n, decide_eq_true hfn⟩
        · exact ⟨ht_p, decide_eq_true hfp⟩
      have hF_eq : F_list.toFinset = {t_neg_of τ, t_pos_of τ} :=
        (Finset.eq_of_subset_of_card_le hpair_sub
          (hcard_le2.trans (by rw [Finset.card_pair hnp_ne]))).symm
      have ht_in_pair : t ∈ ({t_neg_of τ, t_pos_of τ} : Finset _) := by
        rw [← hF_eq, List.mem_toFinset, List.mem_filter]
        exact ⟨ht, decide_eq_true hf_sub⟩
      obtain ⟨_, _, w, hw_t, hw_sgn⟩ := hTsgn
      have hw_notf : w ∉ f_of τ := fun hwf => hNotC_of_sgn w hw_sgn ((hf_card3 τ hτ).2 hwf)
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht_in_pair
      cases posSide
      · dsimp [t_can]; dsimp [sgn] at hw_sgn
        rcases ht_in_pair with rfl | rfl
        · rfl
        · exfalso
          rw [hins_p] at hw_t
          rcases Finset.mem_insert.mp hw_t with rfl | hwf
          · linarith
          · exact hw_notf hwf
      · dsimp [t_can]; dsimp [sgn] at hw_sgn
        rcases ht_in_pair with rfl | rfl
        · exfalso
          rw [hins_n] at hw_t
          rcases Finset.mem_insert.mp hw_t with rfl | hwf
          · linarith
          · exact hw_notf hwf
        · rfl
    have hArrowToTri : ∀ (u : Fin N₂) (p : Fin N₂ × Fin N₂),
        p ∈ combLinkArrows tris₂ u →
        ∃ τ ∈ tris₂, dTriFinset τ = {u, p.1, p.2} := by
      intro u p hp
      obtain ⟨τ, hτ, hopt⟩ := List.mem_filterMap.mp hp
      refine ⟨τ, hτ, ?_⟩
      by_cases h1 : u = τ.1
      · rw [if_pos h1, Option.some.injEq] at hopt
        rw [← hopt, h1]
        ext x; simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton]
      · rw [if_neg h1] at hopt
        by_cases h2 : u = τ.2.1
        · rw [if_pos h2, Option.some.injEq] at hopt
          rw [← hopt, h2]
          ext x; simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
        · rw [if_neg h2] at hopt
          by_cases h3 : u = τ.2.2
          · rw [if_pos h3, Option.some.injEq] at hopt
            rw [← hopt, h3]
            ext x; simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
          · rw [if_neg h3] at hopt; cases hopt
    have hTriToArrow : ∀ (u : Fin N₂) (τ : CombTri N₂),
        τ ∈ tris₂ → u ∈ dTriFinset τ →
        ∃ p ∈ combLinkArrows tris₂ u, dTriFinset τ = {u, p.1, p.2} := by
      intro u τ hτ hu
      by_cases h1 : u = τ.1
      · refine ⟨(τ.2.1, τ.2.2), List.mem_filterMap.mpr ⟨τ, hτ, by rw [if_pos h1]⟩, ?_⟩
        rw [h1]; ext x; simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton]
      · by_cases h2 : u = τ.2.1
        · refine ⟨(τ.2.2, τ.1), List.mem_filterMap.mpr ⟨τ, hτ, by rw [if_neg h1, if_pos h2]⟩, ?_⟩
          rw [h2]; ext x; simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
        · have h3 : u = τ.2.2 := by
            simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl
            · exact absurd rfl h1
            · exact absurd rfl h2
            · rfl
          refine ⟨(τ.1, τ.2.1),
            List.mem_filterMap.mpr ⟨τ, hτ, by rw [if_neg h1, if_neg h2, if_pos h3]⟩, ?_⟩
          rw [h3]; ext x; simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
    have hStop : ∀ t, T_sgn t → ∃ τ' ∈ tris₂, LidConn t (t_can τ') := by
      intro t hTsgn
      obtain ⟨ht, ⟨v₀, hv₀_inter⟩, _⟩ := id hTsgn
      obtain ⟨hv₀_t, hv₀_C⟩ := Finset.mem_inter.mp hv₀_inter
      obtain ⟨u₀, _, hvu₀⟩ := Finset.mem_image.mp hv₀_C
      obtain ⟨us₀, _, _, hk3_0, hPerm₀⟩ := hVertFan u₀
      have h0_lt : 0 < us₀.length := by omega
      have harr₀ : (us₀[0]'h0_lt, us₀[1 % us₀.length]'(Nat.mod_lt _ h0_lt)) ∈
          combLinkArrows tris₂ u₀ := by
        refine hPerm₀.mem_iff.mpr ?_
        rw [List.mem_map]
        exact ⟨⟨0, h0_lt⟩, List.mem_finRange _, rfl⟩
      obtain ⟨τ_u0, hτ_u0, hdTri_u0⟩ := hArrowToTri u₀ _ harr₀
      have hu₀_in_τ : u₀ ∈ dTriFinset τ_u0 := by rw [hdTri_u0]; simp
      have hv₀_in_f : v₀ ∈ f_of τ_u0 := by
        rw [← hvu₀]
        simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hu₀_in_τ
        rcases hu₀_in_τ with rfl | rfl | rfl <;> simp [f_of]
      obtain ⟨ht_u0, hf_u0_sub, hTsgn_u0, _⟩ := ht_can_spec τ_u0 hτ_u0
      have hv₀_in_tcan : v₀ ∈ zhTetFinset (t_can τ_u0) := hf_u0_sub hv₀_in_f
      have hv₀_noBdry : ∀ f_b : Finset (Fin K'.n), K'.isBdryFace f_b → v₀ ∉ f_b :=
        hNoBdry t ht ⟨v₀, hv₀_inter⟩ v₀ hv₀_t
      let lkTris := (K'.tets.filter (fun t' => decide (v₀ ∈ zhTetFinset t'))).map
        (fun t' => zhTetFinset t' \ {v₀})
      obtain ⟨hClosedLk, hConnLk, _⟩ := (hVertLink v₀).1 hv₀_noBdry
      let S_v0 : (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) → Prop :=
        fun t' => t' ∈ K'.tets ∧ v₀ ∈ zhTetFinset t'
      let DualAdj : (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) →
          (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) → Prop :=
        fun t₁ t₂ => S_v0 t₁ ∧ S_v0 t₂ ∧
          ∃ e : Finset (Fin K'.n), e.card = 2 ∧
            e ⊆ (zhTetFinset t₁ \ {v₀}) ∩ (zhTetFinset t₂ \ {v₀})
      have hShareVertDual : ∀ (x : Fin K'.n) (t₁ t₂ : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n),
          S_v0 t₁ → S_v0 t₂ →
          x ∈ zhTetFinset t₁ \ {v₀} → x ∈ zhTetFinset t₂ \ {v₀} →
          Relation.ReflTransGen DualAdj t₁ t₂ := by
        intro x t₁ t₂ hS1 hS2 hx1 hx2
        have hg1_lk : zhTetFinset t₁ \ {v₀} ∈ lkTris :=
          List.mem_map.mpr ⟨t₁, List.mem_filter.mpr ⟨hS1.1, decide_eq_true hS1.2⟩, rfl⟩
        have hx_verts : x ∈ surf2Verts K'.n lkTris :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ x, zhTetFinset t₁ \ {v₀}, hg1_lk, hx1⟩
        let lkEdges_x := (lkTris.filter (fun g => decide (x ∈ g))).map (fun g => g \ {x})
        let lkVerts_x := Finset.univ.filter (fun y => ∃ s ∈ lkEdges_x, y ∈ s)
        have hConn_x : IsSimpleGraphConn lkVerts_x lkEdges_x := (hClosedLk.2.2.2.2 x hx_verts).1
        have hPickY : ∀ t' : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n,
            S_v0 t' → x ∈ zhTetFinset t' \ {v₀} →
            ∃ y ∈ (zhTetFinset t' \ {v₀}) \ {x}, y ∈ lkVerts_x := by
          intro t' hS' hx'
          have hg'_card : (zhTetFinset t' \ {v₀}).card = 3 := by
            rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hS'.2),
              hTetCard4 t' hS'.1, Finset.card_singleton]
          have hsd_pos : 0 < ((zhTetFinset t' \ {v₀}) \ {x}).card := by
            rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hx'),
              hg'_card, Finset.card_singleton]; omega
          obtain ⟨y, hy⟩ := Finset.card_pos.mp hsd_pos
          have hg'_lk : zhTetFinset t' \ {v₀} ∈ lkTris :=
            List.mem_map.mpr ⟨t', List.mem_filter.mpr ⟨hS'.1, decide_eq_true hS'.2⟩, rfl⟩
          have hs_mem : (zhTetFinset t' \ {v₀}) \ {x} ∈ lkEdges_x :=
            List.mem_map.mpr ⟨zhTetFinset t' \ {v₀},
              List.mem_filter.mpr ⟨hg'_lk, decide_eq_true hx'⟩, rfl⟩
          exact ⟨y, hy, Finset.mem_filter.mpr ⟨Finset.mem_univ y, _, hs_mem, hy⟩⟩
        have hStepXY : ∀ (y : Fin K'.n) (ta tb : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n),
            S_v0 ta → S_v0 tb →
            x ∈ zhTetFinset ta \ {v₀} → x ∈ zhTetFinset tb \ {v₀} →
            y ∈ (zhTetFinset ta \ {v₀}) \ {x} → y ∈ (zhTetFinset tb \ {v₀}) \ {x} →
            DualAdj ta tb := by
          intro y ta tb hSa hSb hxa hxb hya hyb
          have hxy_ne : x ≠ y := fun heq =>
            (Finset.mem_sdiff.mp hya).2 (Finset.mem_singleton.mpr heq.symm)
          refine ⟨hSa, hSb, {x, y}, Finset.card_pair hxy_ne, ?_⟩
          intro z hz
          rw [Finset.mem_inter]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact ⟨hxa, hxb⟩
          · exact ⟨(Finset.mem_sdiff.mp hya).1, (Finset.mem_sdiff.mp hyb).1⟩
        have hWalk_x : ∀ a b : Fin K'.n,
            Relation.ReflTransGen (fun a b => ∃ s ∈ lkEdges_x, a ∈ s ∧ b ∈ s) a b →
            ∀ ta tb : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n,
              S_v0 ta → S_v0 tb →
              x ∈ zhTetFinset ta \ {v₀} → x ∈ zhTetFinset tb \ {v₀} →
              a ∈ (zhTetFinset ta \ {v₀}) \ {x} → b ∈ (zhTetFinset tb \ {v₀}) \ {x} →
              Relation.ReflTransGen DualAdj ta tb := by
          intro a b hrel
          induction hrel using Relation.ReflTransGen.head_induction_on with
          | refl =>
            intro ta tb hSa hSb hxa hxb ha hb
            exact Relation.ReflTransGen.single (hStepXY b ta tb hSa hSb hxa hxb ha hb)
          | @head a c hstep _ ih =>
            intro ta tb hSa hSb hxa hxb ha hb
            obtain ⟨s, hs_lkE, ha_s, hc_s⟩ := hstep
            obtain ⟨g_s, hg_filt, rfl⟩ := List.mem_map.mp hs_lkE
            obtain ⟨hg_lk, hx_g_dec⟩ := List.mem_filter.mp hg_filt
            have hx_g : x ∈ g_s := of_decide_eq_true hx_g_dec
            obtain ⟨ts, hts_filt, rfl⟩ := List.mem_map.mp hg_lk
            obtain ⟨hts_tets, hv₀_ts_dec⟩ := List.mem_filter.mp hts_filt
            have hSts : S_v0 ts := ⟨hts_tets, of_decide_eq_true hv₀_ts_dec⟩
            exact Relation.ReflTransGen.head
              (hStepXY a ta ts hSa hSts hxa hx_g ha ha_s)
              (ih ts tb hSts hSb hx_g hxb hc_s hb)
        obtain ⟨y₁, hy₁_sd, hy₁_lk⟩ := hPickY t₁ hS1 hx1
        obtain ⟨y₂, hy₂_sd, hy₂_lk⟩ := hPickY t₂ hS2 hx2
        exact hWalk_x y₁ y₂ (hConn_x.2 y₁ hy₁_lk y₂ hy₂_lk) t₁ t₂ hS1 hS2 hx1 hx2 hy₁_sd hy₂_sd
      have hWalkLk : ∀ p q : Fin K'.n,
          Relation.ReflTransGen (fun p q => ∃ g ∈ lkTris, p ∈ g ∧ q ∈ g) p q →
          ∀ tp tq : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n,
            S_v0 tp → S_v0 tq →
            p ∈ zhTetFinset tp \ {v₀} → q ∈ zhTetFinset tq \ {v₀} →
            Relation.ReflTransGen DualAdj tp tq := by
        intro p q hrel
        induction hrel using Relation.ReflTransGen.head_induction_on with
        | refl =>
          intro tp tq hSp hSq hp hq
          exact hShareVertDual q tp tq hSp hSq hp hq
        | @head p r hstep _ ih =>
          intro tp tq hSp hSq hp hq
          obtain ⟨g, hg_lk, hp_g, hr_g⟩ := hstep
          obtain ⟨tg, htg_filt, rfl⟩ := List.mem_map.mp hg_lk
          obtain ⟨htg_tets, hv₀_tg_dec⟩ := List.mem_filter.mp htg_filt
          have hStg : S_v0 tg := ⟨htg_tets, of_decide_eq_true hv₀_tg_dec⟩
          exact (hShareVertDual p tp tg hSp hStg hp hp_g).trans
            (ih tg tq hStg hSq hr_g hq)
      have hPickX : ∀ t' : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n,
          S_v0 t' → ∃ x ∈ zhTetFinset t' \ {v₀}, x ∈ surf2Verts K'.n lkTris := by
        intro t' hS'
        have hpos : 0 < (zhTetFinset t' \ {v₀}).card := by
          rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hS'.2),
            hTetCard4 t' hS'.1, Finset.card_singleton]; omega
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
        have hg_lk : zhTetFinset t' \ {v₀} ∈ lkTris :=
          List.mem_map.mpr ⟨t', List.mem_filter.mpr ⟨hS'.1, decide_eq_true hS'.2⟩, rfl⟩
        exact ⟨x, hx, Finset.mem_filter.mpr ⟨Finset.mem_univ x, _, hg_lk, hx⟩⟩
      obtain ⟨x₁, hx₁_sd, hx₁_lk⟩ := hPickX t ⟨ht, hv₀_t⟩
      obtain ⟨x₂, hx₂_sd, hx₂_lk⟩ := hPickX (t_can τ_u0) ⟨ht_u0, hv₀_in_tcan⟩
      have hDualPath : Relation.ReflTransGen DualAdj t (t_can τ_u0) :=
        hWalkLk x₁ x₂ (hConnLk.2 x₁ hx₁_lk x₂ hx₂_lk)
          t (t_can τ_u0) ⟨ht, hv₀_t⟩ ⟨ht_u0, hv₀_in_tcan⟩ hx₁_sd hx₂_sd
      have hStopInd : ∀ ta, Relation.ReflTransGen DualAdj ta (t_can τ_u0) →
          T_sgn ta → ∃ τ' ∈ tris₂, LidConn ta (t_can τ') := by
        intro ta hpath
        induction hpath using Relation.ReflTransGen.head_induction_on with
        | refl =>
          intro _
          exact ⟨τ_u0, hτ_u0, (hLidConn_refl (t_can τ_u0) hTsgn_u0).1⟩
        | @head ta tb hadj _ ih =>
          intro hT_ta
          obtain ⟨hSa, hSb, e, he_card, he_sub⟩ := hadj
          by_cases heC : e ⊆ C'₁
          · have hv₀_not_e : v₀ ∉ e := fun hve =>
              (Finset.mem_sdiff.mp (Finset.mem_inter.mp (he_sub hve)).1).2
                (Finset.mem_singleton_self v₀)
            let f' := insert v₀ e
            have hf'_card : f'.card = 3 := by
              rw [Finset.card_insert_of_notMem hv₀_not_e, he_card]
            have hf'_subC : f' ⊆ C'₁ := Finset.insert_subset hv₀_C heC
            have hf'_sub_ta : f' ⊆ zhTetFinset ta :=
              Finset.insert_subset hSa.2
                (fun z hz => (Finset.mem_sdiff.mp (Finset.mem_inter.mp (he_sub hz)).1).1)
            obtain ⟨τ', hτ', hf'_eq⟩ := hFull3 f' hf'_card hf'_subC ⟨ta, hSa.1, hf'_sub_ta⟩
            have hta_eq : ta = t_can τ' :=
              ht_can_uniq τ' hτ' ta hSa.1 (by dsimp only [f_of]; rwa [← hf'_eq]) hT_ta
            exact ⟨τ', hτ', hta_eq ▸ (hLidConn_refl ta hT_ta).1⟩
          · obtain ⟨w, hw_e, hw_notC⟩ := Finset.not_subset.mp heC
            have hw_ta : w ∈ zhTetFinset ta :=
              (Finset.mem_sdiff.mp (Finset.mem_inter.mp (he_sub hw_e)).1).1
            have hw_tb : w ∈ zhTetFinset tb :=
              (Finset.mem_sdiff.mp (Finset.mem_inter.mp (he_sub hw_e)).2).1
            have hw_sgn : σ'_side w = sgn := hPureSign ta hT_ta w hw_ta hw_notC
            have hsub_a : ({vMap u₀, w} : Finset (Fin K'.n)) ⊆ zhTetFinset ta := by
              rw [hvu₀]
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl; exact hSa.2; exact hw_ta
            have hsub_b : ({vMap u₀, w} : Finset (Fin K'.n)) ⊆ zhTetFinset tb := by
              rw [hvu₀]
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl; exact hSb.2; exact hw_tb
            have hT_tb : T_sgn tb :=
              ⟨hSb.1, ⟨v₀, Finset.mem_inter.mpr ⟨hSb.2, hv₀_C⟩⟩, w, hw_tb, hw_sgn⟩
            obtain ⟨τ', hτ', hConn_b⟩ := ih hT_tb
            exact ⟨τ', hτ', hLidConn_trans (hBridgeA ta tb u₀ w hSa.1 hSb.1 hw_sgn hsub_a hsub_b) hConn_b⟩
      exact hStopInd t hDualPath hTsgn
    have hEdgeConn : ∀ (τ₁ τ₂ : CombTri N₂),
        τ₁ ∈ tris₂ → τ₂ ∈ tris₂ → τ₁ ≠ τ₂ →
        ∀ (u v : Fin N₂), u ≠ v →
          ({u, v} : Finset (Fin N₂)) ⊆ dTriFinset τ₁ →
          ({u, v} : Finset (Fin N₂)) ⊆ dTriFinset τ₂ →
          LidConn (t_can τ₁) (t_can τ₂) := by
      intro τ₁ τ₂ hτ₁ hτ₂ hτ_ne u v huv_ne huv₁ huv₂
      let dir3 : CombTri N₂ → List (Fin N₂ × Fin N₂) :=
        fun τ => [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)]
      have hPW_dir : List.Pairwise (Function.onFun List.Disjoint dir3) tris₂ :=
        (List.nodup_flatMap.mp hDirEdges_nd).2
      have hDisj_dir : ∀ a ∈ tris₂, ∀ b ∈ tris₂, a ≠ b → List.Disjoint (dir3 a) (dir3 b) :=
        hPairwiseNe (R := Function.onFun List.Disjoint dir3)
          (fun _ _ h z hz1 hz2 => h hz2 hz1) hPW_dir
      have hMemDir3 : ∀ τ ∈ tris₂, ({u, v} : Finset (Fin N₂)) ⊆ dTriFinset τ →
          (u, v) ∈ dir3 τ ∨ (v, u) ∈ dir3 τ := by
        intro τ _ hsub
        have hu_m : u ∈ dTriFinset τ := hsub (by simp)
        have hv_m : v ∈ dTriFinset τ := hsub (by simp)
        simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hu_m hv_m
        dsimp only [dir3]
        rcases hu_m with rfl | rfl | rfl <;> rcases hv_m with hveq | hveq | hveq
        · exact absurd hveq.symm huv_ne
        · rw [hveq]; simp
        · rw [hveq]; simp
        · rw [hveq]; simp
        · exact absurd hveq.symm huv_ne
        · rw [hveq]; simp
        · rw [hveq]; simp
        · rw [hveq]; simp
        · exact absurd hveq.symm huv_ne
      have hAtMost2 : ∀ τ₃ ∈ tris₂, ({u, v} : Finset (Fin N₂)) ⊆ dTriFinset τ₃ →
          τ₃ = τ₁ ∨ τ₃ = τ₂ := by
        intro τ₃ hτ₃ huv₃
        by_contra hnot
        push_neg at hnot
        obtain ⟨hne31, hne32⟩ := hnot
        rcases hMemDir3 τ₁ hτ₁ huv₁ with h1 | h1 <;>
        rcases hMemDir3 τ₂ hτ₂ huv₂ with h2 | h2 <;>
        rcases hMemDir3 τ₃ hτ₃ huv₃ with h3 | h3
        · exact hDisj_dir τ₁ hτ₁ τ₂ hτ₂ hτ_ne h1 h2
        · exact hDisj_dir τ₁ hτ₁ τ₂ hτ₂ hτ_ne h1 h2
        · exact hDisj_dir τ₁ hτ₁ τ₃ hτ₃ hne31.symm h1 h3
        · exact hDisj_dir τ₂ hτ₂ τ₃ hτ₃ hne32.symm h2 h3
        · exact hDisj_dir τ₂ hτ₂ τ₃ hτ₃ hne32.symm h2 h3
        · exact hDisj_dir τ₁ hτ₁ τ₃ hτ₃ hne31.symm h1 h3
        · exact hDisj_dir τ₁ hτ₁ τ₂ hτ₂ hτ_ne h1 h2
        · exact hDisj_dir τ₁ hτ₁ τ₂ hτ₂ hτ_ne h1 h2
      have hdTri_card3 : ∀ τ ∈ tris₂, (dTriFinset τ).card = 3 := by
        intro τ hτ
        obtain ⟨h12, h23, h31⟩ := hTriDistinct τ hτ
        have h13 : τ.1 ≠ τ.2.2 := h31.symm
        change (insert τ.1 ({τ.2.1, τ.2.2} : Finset (Fin N₂))).card = 3
        rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
      have hThirdVert : ∀ τ ∈ tris₂, ({u, v} : Finset (Fin N₂)) ⊆ dTriFinset τ →
          ∃ c ∈ dTriFinset τ \ {u, v}, dTriFinset τ = {u, v, c} := by
        intro τ hτ hsub
        have hsd1 : (dTriFinset τ \ {u, v}).card = 1 := by
          rw [Finset.card_sdiff_of_subset hsub, hdTri_card3 τ hτ, Finset.card_pair huv_ne]
        obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hsd1
        have hc_sd : c ∈ dTriFinset τ \ {u, v} := hc_eq ▸ Finset.mem_singleton_self c
        obtain ⟨hc_t, hc_not⟩ := Finset.mem_sdiff.mp hc_sd
        refine ⟨c, hc_sd, ?_⟩
        symm
        have heq_ins : ({u, v, c} : Finset (Fin N₂)) = insert c {u, v} := by
          ext a; simp; tauto
        rw [heq_ins]
        refine Finset.eq_of_subset_of_card_le (Finset.insert_subset hc_t hsub) ?_
        rw [hdTri_card3 τ hτ, Finset.card_insert_of_notMem hc_not, Finset.card_pair huv_ne]
      obtain ⟨c₁, hc₁_sd, hdTri₁_eq⟩ := hThirdVert τ₁ hτ₁ huv₁
      obtain ⟨c₂, hc₂_sd, hdTri₂_eq⟩ := hThirdVert τ₂ hτ₂ huv₂
      have hc12_ne : c₁ ≠ c₂ := by
        intro heq
        apply hτ_ne
        apply hInjOnOfMapNodup hNodup2 τ₁ hτ₁ τ₂ hτ₂
        rw [hdTri₁_eq, hdTri₂_eq, heq]
      let x_u := vMap u
      let x_v := vMap v
      let z₁ := vMap c₁
      let z₂ := vMap c₂
      have hxu_xv_ne : x_u ≠ x_v := fun h => huv_ne (hInj_vMap h)
      have hz12_ne : z₁ ≠ z₂ := fun h => hc12_ne (hInj_vMap h)
      have hz1_not_uv : z₁ ∉ ({x_u, x_v} : Finset (Fin K'.n)) := by
        intro hz
        have hc1_not := (Finset.mem_sdiff.mp hc₁_sd).2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with h | h
        · exact hc1_not (by simp [hInj_vMap h])
        · exact hc1_not (by simp [hInj_vMap h])
      have hz2_not_uv : z₂ ∉ ({x_u, x_v} : Finset (Fin K'.n)) := by
        intro hz
        have hc2_not := (Finset.mem_sdiff.mp hc₂_sd).2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with h | h
        · exact hc2_not (by simp [hInj_vMap h])
        · exact hc2_not (by simp [hInj_vMap h])
      have hf_eq_img : ∀ τ : CombTri N₂, f_of τ = (dTriFinset τ).image vMap := by
        intro τ; ext a; simp [f_of, dTriFinset]
      have hf₁_eq : f_of τ₁ = {x_u, x_v, z₁} := by rw [hf_eq_img, hdTri₁_eq]; simp [x_u, x_v, z₁]
      have hf₂_eq : f_of τ₂ = {x_u, x_v, z₂} := by rw [hf_eq_img, hdTri₂_eq]; simp [x_u, x_v, z₂]
      obtain ⟨ht₁, hf₁_sub, hT₁, w₁, hw₁_sd, hw₁_sgn, hins₁⟩ := ht_can_spec τ₁ hτ₁
      obtain ⟨ht₂, hf₂_sub, hT₂, w₂, hw₂_sd, hw₂_sgn, hins₂⟩ := ht_can_spec τ₂ hτ₂
      by_cases hw_eq : w₁ = w₂
      · have hsub₁ : ({vMap u, w₁} : Finset (Fin K'.n)) ⊆ zhTetFinset (t_can τ₁) := by
          intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl
          · exact hf₁_sub (by rw [hf₁_eq]; simp [x_u])
          · exact (Finset.mem_sdiff.mp hw₁_sd).1
        have hsub₂ : ({vMap u, w₁} : Finset (Fin K'.n)) ⊆ zhTetFinset (t_can τ₂) := by
          rw [hw_eq]
          intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl
          · exact hf₂_sub (by rw [hf₂_eq]; simp [x_u])
          · exact (Finset.mem_sdiff.mp hw₂_sd).1
        exact hBridgeA (t_can τ₁) (t_can τ₂) u w₁ ht₁ ht₂ hw₁_sgn hsub₁ hsub₂
      · let T_uv := K'.tets.filter (fun t => decide (({x_u, x_v} : Finset (Fin K'.n)) ⊆ zhTetFinset t))
        let E_uv_list := T_uv.map (fun t => zhTetFinset t \ {x_u, x_v})
        let E_uv : Finset (Finset (Fin K'.n)) := E_uv_list.toFinset
        have hTuv_nd : T_uv.Nodup := hTets_nd.filter _
        have hEuv_nd : E_uv_list.Nodup := by
          refine List.Nodup.map_on ?_ hTuv_nd
          intro ta hta tb htb heq_sd
          have hsub_a : ({x_u, x_v} : Finset (Fin K'.n)) ⊆ zhTetFinset ta :=
            of_decide_eq_true (List.mem_filter.mp hta).2
          have hsub_b : ({x_u, x_v} : Finset (Fin K'.n)) ⊆ zhTetFinset tb :=
            of_decide_eq_true (List.mem_filter.mp htb).2
          have heq_tet : zhTetFinset ta = zhTetFinset tb := by
            rw [← Finset.sdiff_union_of_subset hsub_a, ← Finset.sdiff_union_of_subset hsub_b, heq_sd]
          exact hInjOnOfMapNodup hMapTet_nd ta (List.mem_filter.mp hta).1 tb (List.mem_filter.mp htb).1 heq_tet
        have hDeg2 : ∀ y : Fin K'.n, (∃ s ∈ E_uv, y ∈ s) → (E_uv.filter (fun s => y ∈ s)).card = 2 := by
          rintro y ⟨s₀, hs₀, hy_s₀⟩
          rw [List.mem_toFinset, List.mem_map] at hs₀
          obtain ⟨t₀, ht₀_filt, rfl⟩ := hs₀
          obtain ⟨ht₀_tets, hsub₀_dec⟩ := List.mem_filter.mp ht₀_filt
          have hsub₀ : ({x_u, x_v} : Finset (Fin K'.n)) ⊆ zhTetFinset t₀ := of_decide_eq_true hsub₀_dec
          obtain ⟨hy_t₀, hy_not_uv⟩ := Finset.mem_sdiff.mp hy_s₀
          let g_y : Finset (Fin K'.n) := insert y {x_u, x_v}
          have hgy_card : g_y.card = 3 := by
            rw [Finset.card_insert_of_notMem hy_not_uv, Finset.card_pair hxu_xv_ne]
          have hgy_sub₀ : g_y ⊆ zhTetFinset t₀ := Finset.insert_subset hy_t₀ hsub₀
          have hxu_C : x_u ∈ zhTetFinset t₀ ∩ C'₁ :=
            Finset.mem_inter.mpr ⟨hsub₀ (by simp), Finset.mem_image_of_mem vMap (Finset.mem_univ u)⟩
          have hnot_bdry : ¬ K'.isBdryFace g_y :=
            fun hbdry => hNoBdry t₀ ht₀_tets ⟨x_u, hxu_C⟩ x_u (hsub₀ (by simp)) g_y hbdry (by simp [g_y])
          have hlen_ne1 : (K'.tets.filter (fun t => decide (g_y ⊆ zhTetFinset t))).length ≠ 1 :=
            fun h1 => hnot_bdry ⟨hgy_card, h1⟩
          have hlen_eq2 : (K'.tets.filter (fun t => decide (g_y ⊆ zhTetFinset t))).length = 2 := by
            rcases hFace12 g_y hgy_card ⟨t₀, ht₀_tets, hgy_sub₀⟩ with h1 | h2
            · exact absurd h1 hlen_ne1
            · exact h2
          have hfin_eq : E_uv.filter (fun s => y ∈ s) =
              (E_uv_list.filter (fun s => decide (y ∈ s))).toFinset := by
            ext s; simp [E_uv]
          rw [hfin_eq, List.toFinset_card_of_nodup (hEuv_nd.filter _)]
          have hmap_filt : E_uv_list.filter (fun s => decide (y ∈ s)) =
              (T_uv.filter (fun t => decide (y ∈ zhTetFinset t \ {x_u, x_v}))).map
                (fun t => zhTetFinset t \ {x_u, x_v}) := by
            dsimp [E_uv_list]
            rw [List.filter_map]
            rfl
          rw [hmap_filt, List.length_map]
          have hff : T_uv.filter (fun t => decide (y ∈ zhTetFinset t \ {x_u, x_v})) =
              K'.tets.filter (fun t => decide (g_y ⊆ zhTetFinset t)) := by
            refine hFilterFilter K'.tets _ _ _ (fun t _ => ?_)
            by_cases h1 : ({x_u, x_v} : Finset (Fin K'.n)) ⊆ zhTetFinset t
            · by_cases h2 : y ∈ zhTetFinset t \ {x_u, x_v}
              · have h3 : g_y ⊆ zhTetFinset t := Finset.insert_subset (Finset.mem_sdiff.mp h2).1 h1
                simp [h1, h2, h3]
              · have h3 : ¬ (g_y ⊆ zhTetFinset t) := fun h3 =>
                  h2 (Finset.mem_sdiff.mpr ⟨h3 (by simp [g_y]), hy_not_uv⟩)
                simp [h1, h2, h3]
            · have h3 : ¬ (g_y ⊆ zhTetFinset t) := fun h3 =>
                h1 (fun a ha => h3 (Finset.mem_insert_of_mem ha))
              simp [h1, h3]
          rw [hff, hlen_eq2]
        let s₁_star : Finset (Fin K'.n) := {z₁, w₁}
        let s₂_star : Finset (Fin K'.n) := {z₂, w₂}
        have hs1_eq_sd : zhTetFinset (t_can τ₁) \ {x_u, x_v} = s₁_star := by
          have hw1_not_uv : w₁ ∉ ({x_u, x_v} : Finset (Fin K'.n)) :=
            fun hw => (Finset.mem_sdiff.mp hw₁_sd).2 (by rw [hf₁_eq]; simp at hw ⊢; tauto)
          rw [hins₁, hf₁_eq]
          ext a; simp only [s₁_star, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl, hnot⟩
            · exact Or.inr rfl
            · exact absurd (Or.inl rfl) hnot
            · exact absurd (Or.inr rfl) hnot
            · exact Or.inl rfl
          · rintro (rfl | rfl)
            · exact ⟨Or.inr (Or.inr (Or.inr rfl)), by simpa using hz1_not_uv⟩
            · exact ⟨Or.inl rfl, by simpa using hw1_not_uv⟩
        have hs2_eq_sd : zhTetFinset (t_can τ₂) \ {x_u, x_v} = s₂_star := by
          have hw2_not_uv : w₂ ∉ ({x_u, x_v} : Finset (Fin K'.n)) :=
            fun hw => (Finset.mem_sdiff.mp hw₂_sd).2 (by rw [hf₂_eq]; simp at hw ⊢; tauto)
          rw [hins₂, hf₂_eq]
          ext a; simp only [s₂_star, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl | rfl, hnot⟩
            · exact Or.inr rfl
            · exact absurd (Or.inl rfl) hnot
            · exact absurd (Or.inr rfl) hnot
            · exact Or.inl rfl
          · rintro (rfl | rfl)
            · exact ⟨Or.inr (Or.inr (Or.inr rfl)), by simpa using hz2_not_uv⟩
            · exact ⟨Or.inl rfl, by simpa using hw2_not_uv⟩
        have hs1_mem : s₁_star ∈ E_uv := by
          rw [List.mem_toFinset, List.mem_map]
          refine ⟨t_can τ₁, List.mem_filter.mpr ⟨ht₁, decide_eq_true ?_⟩, hs1_eq_sd⟩
          exact (by rw [hf₁_eq]; intro a ha; simp at ha ⊢; tauto : ({x_u, x_v} : Finset _) ⊆ f_of τ₁).trans hf₁_sub
        have hs2_mem : s₂_star ∈ E_uv := by
          rw [List.mem_toFinset, List.mem_map]
          refine ⟨t_can τ₂, List.mem_filter.mpr ⟨ht₂, decide_eq_true ?_⟩, hs2_eq_sd⟩
          exact (by rw [hf₂_eq]; intro a ha; simp at ha ⊢; tauto : ({x_u, x_v} : Finset _) ⊆ f_of τ₂).trans hf₂_sub
        let V_sgn : Finset (Fin K'.n) :=
          Finset.univ.filter (fun y => σ'_side y = sgn ∧ ∃ s ∈ E_uv, y ∈ s)
        let E_pure : Finset (Finset (Fin K'.n)) := E_uv.filter (fun s => s ⊆ V_sgn)
        have hw1_Vsgn : w₁ ∈ V_sgn :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ w₁, hw₁_sgn, s₁_star, hs1_mem, by simp [s₁_star]⟩
        have hw2_Vsgn : w₂ ∈ V_sgn :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ w₂, hw₂_sgn, s₂_star, hs2_mem, by simp [s₂_star]⟩
        have hs1_not_pure : s₁_star ∉ E_pure := by
          intro h
          have hz1_V : z₁ ∈ V_sgn := (Finset.mem_filter.mp h).2 (by simp [s₁_star])
          exact hNotC_of_sgn z₁ (Finset.mem_filter.mp hz1_V).2.1
            (Finset.mem_image_of_mem vMap (Finset.mem_univ c₁))
        have hs2_not_pure : s₂_star ∉ E_pure := by
          intro h
          have hz2_V : z₂ ∈ V_sgn := (Finset.mem_filter.mp h).2 (by simp [s₂_star])
          exact hNotC_of_sgn z₂ (Finset.mem_filter.mp hz2_V).2.1
            (Finset.mem_image_of_mem vMap (Finset.mem_univ c₂))
        have hEdgeClassify : ∀ y ∈ V_sgn, ∀ s ∈ E_uv, y ∈ s →
            s ∈ E_pure ∨ (y = w₁ ∧ s = s₁_star) ∨ (y = w₂ ∧ s = s₂_star) := by
          intro y hy_V s hs_E hy_s
          obtain ⟨_, hy_sgn, _⟩ := Finset.mem_filter.mp hy_V
          have hy_notC : y ∉ C'₁ := hNotC_of_sgn y hy_sgn
          have hs_mem' : s ∈ E_uv_list := List.mem_toFinset.mp hs_E
          obtain ⟨t, ht_filt, rfl⟩ := List.mem_map.mp hs_mem'
          obtain ⟨ht_tets, hsub_dec⟩ := List.mem_filter.mp ht_filt
          have hsub_uv : ({x_u, x_v} : Finset (Fin K'.n)) ⊆ zhTetFinset t := of_decide_eq_true hsub_dec
          have hs_card2 : (zhTetFinset t \ {x_u, x_v}).card = 2 := by
            rw [Finset.card_sdiff_of_subset hsub_uv, hTetCard4 t ht_tets, Finset.card_pair hxu_xv_ne]
          have hsd_y : ((zhTetFinset t \ {x_u, x_v}).erase y).card = 1 := by
            rw [Finset.card_erase_of_mem hy_s, hs_card2]
          obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hsd_y
          have hq_mem_er : q ∈ (zhTetFinset t \ {x_u, x_v}).erase y :=
            hq_eq ▸ Finset.mem_singleton_self q
          obtain ⟨hq_ne_y, hq_s⟩ := Finset.mem_erase.mp hq_mem_er
          have hs_pair : zhTetFinset t \ {x_u, x_v} = {y, q} := by
            rw [← Finset.insert_erase hy_s, hq_eq]
          have hTt : T_sgn t :=
            ⟨ht_tets, ⟨x_u, Finset.mem_inter.mpr ⟨hsub_uv (by simp),
              Finset.mem_image_of_mem vMap (Finset.mem_univ u)⟩⟩,
              y, (Finset.mem_sdiff.mp hy_s).1, hy_sgn⟩
          by_cases hqC : q ∈ C'₁
          · right
            obtain ⟨hq_t, hq_not_uv⟩ := Finset.mem_sdiff.mp hq_s
            let fq : Finset (Fin K'.n) := insert q {x_u, x_v}
            have hfq_card : fq.card = 3 := by
              rw [Finset.card_insert_of_notMem hq_not_uv, Finset.card_pair hxu_xv_ne]
            have hfq_subC : fq ⊆ C'₁ := by
              intro a ha; simp only [fq, Finset.mem_insert, Finset.mem_singleton] at ha
              rcases ha with rfl | rfl | rfl
              · exact hqC
              · exact Finset.mem_image_of_mem vMap (Finset.mem_univ u)
              · exact Finset.mem_image_of_mem vMap (Finset.mem_univ v)
            have hfq_sub_t : fq ⊆ zhTetFinset t := Finset.insert_subset hq_t hsub_uv
            obtain ⟨τ₃, hτ₃, hfq_eq⟩ := hFull3 fq hfq_card hfq_subC ⟨t, ht_tets, hfq_sub_t⟩
            have huv_sub₃ : ({u, v} : Finset (Fin N₂)) ⊆ dTriFinset τ₃ := by
              intro b hb
              have hvb_fq : vMap b ∈ f_of τ₃ := by
                dsimp only [f_of]
                rw [← hfq_eq]
                simp only [Finset.mem_insert, Finset.mem_singleton] at hb
                rcases hb with rfl | rfl <;> simp [fq, x_u, x_v]
              simp only [f_of, Finset.mem_insert, Finset.mem_singleton] at hvb_fq
              rcases hvb_fq with h | h | h <;> simp [dTriFinset, hInj_vMap h]
            have ht_eq_can3 : t = t_can τ₃ :=
              ht_can_uniq τ₃ hτ₃ t ht_tets (by dsimp only [f_of]; rwa [← hfq_eq]) hTt
            rcases hAtMost2 τ₃ hτ₃ huv_sub₃ with hτ3_eq | hτ3_eq
            · left
              rw [hτ3_eq] at ht_eq_can3
              subst ht_eq_can3
              have hs_eq1 : zhTetFinset (t_can τ₁) \ {x_u, x_v} = s₁_star := hs1_eq_sd
              refine ⟨?_, hs_eq1⟩
              have hy_in1 : y ∈ s₁_star := hs_eq1 ▸ hy_s
              simp only [s₁_star, Finset.mem_insert, Finset.mem_singleton] at hy_in1
              rcases hy_in1 with rfl | rfl
              · exact absurd (Finset.mem_image_of_mem vMap (Finset.mem_univ c₁)) hy_notC
              · rfl
            · right
              rw [hτ3_eq] at ht_eq_can3
              subst ht_eq_can3
              have hs_eq2 : zhTetFinset (t_can τ₂) \ {x_u, x_v} = s₂_star := hs2_eq_sd
              refine ⟨?_, hs_eq2⟩
              have hy_in2 : y ∈ s₂_star := hs_eq2 ▸ hy_s
              simp only [s₂_star, Finset.mem_insert, Finset.mem_singleton] at hy_in2
              rcases hy_in2 with rfl | rfl
              · exact absurd (Finset.mem_image_of_mem vMap (Finset.mem_univ c₂)) hy_notC
              · rfl
          · left
            have hq_sgn : σ'_side q = sgn :=
              hPureSign t hTt q (Finset.mem_sdiff.mp hq_s).1 hqC
            have hq_V : q ∈ V_sgn :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq_sgn, _, hs_E, hq_s⟩
            refine Finset.mem_filter.mpr ⟨hs_E, ?_⟩
            rw [hs_pair]
            intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
            rcases ha with rfl | rfl; exact hy_V; exact hq_V
        have hDegPure_w1 : (E_pure.filter (fun s => w₁ ∈ s)).card = 1 := by
          have hSetEq : E_uv.filter (fun s => w₁ ∈ s) =
              insert s₁_star (E_pure.filter (fun s => w₁ ∈ s)) := by
            ext s; simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨hsE, hw1s⟩
              rcases hEdgeClassify w₁ hw1_Vsgn s hsE hw1s with hp | ⟨_, rfl⟩ | ⟨heq, _⟩
              · exact Or.inr ⟨hp, hw1s⟩
              · exact Or.inl rfl
              · exact absurd heq hw_eq
            · rintro (rfl | ⟨hp, hw1s⟩)
              · exact ⟨hs1_mem, by simp [s₁_star]⟩
              · exact ⟨(Finset.mem_filter.mp hp).1, hw1s⟩
          have hnot : s₁_star ∉ E_pure.filter (fun s => w₁ ∈ s) :=
            fun h => hs1_not_pure (Finset.mem_filter.mp h).1
          have h2 := hDeg2 w₁ ⟨s₁_star, hs1_mem, by simp [s₁_star]⟩
          rw [hSetEq, Finset.card_insert_of_notMem hnot] at h2
          omega
        have hDegPure_int : ∀ y ∈ V_sgn, y ≠ w₁ → y ≠ w₂ →
            (E_pure.filter (fun s => y ∈ s)).card = 2 := by
          intro y hy_V hne1 hne2
          have hSetEq : E_pure.filter (fun s => y ∈ s) = E_uv.filter (fun s => y ∈ s) := by
            ext s; simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hp, hys⟩; exact ⟨(Finset.mem_filter.mp hp).1, hys⟩
            · rintro ⟨hsE, hys⟩
              rcases hEdgeClassify y hy_V s hsE hys with hp | ⟨heq, _⟩ | ⟨heq, _⟩
              · exact ⟨hp, hys⟩
              · exact absurd heq hne1
              · exact absurd heq hne2
          rw [hSetEq]
          exact hDeg2 y (Finset.mem_filter.mp hy_V).2.2
        let PureAdj : Fin K'.n → Fin K'.n → Prop :=
          fun a b => ∃ s ∈ E_pure, a ∈ s ∧ b ∈ s
        let C_w1 : Finset (Fin K'.n) :=
          @Finset.filter _ (fun y => Relation.ReflTransGen PureAdj w₁ y) (Classical.decPred _) V_sgn
        have hw1_Cw1 : w₁ ∈ C_w1 := by
          rw [@Finset.mem_filter _ _ (Classical.decPred _)]
          exact ⟨hw1_Vsgn, Relation.ReflTransGen.refl⟩
        have hw2_Cw1 : w₂ ∈ C_w1 := by
          by_contra hw2_not
          have hOddSum : ∑ y ∈ C_w1, (E_pure.filter (fun s => y ∈ s)).card =
              1 + 2 * (C_w1.erase w₁).card := by
            rw [← Finset.add_sum_erase C_w1 _ hw1_Cw1, hDegPure_w1]
            have hRest : ∀ y ∈ C_w1.erase w₁, (E_pure.filter (fun s => y ∈ s)).card = 2 := by
              intro y hy_er
              obtain ⟨hy_ne1, hy_C⟩ := Finset.mem_erase.mp hy_er
              have hy_V : y ∈ V_sgn :=
                (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hy_C |>.1
              have hy_ne2 : y ≠ w₂ := fun heq => hw2_not (heq ▸ hy_C)
              exact hDegPure_int y hy_V hy_ne1 hy_ne2
            rw [Finset.sum_congr rfl hRest, Finset.sum_const, smul_eq_mul, mul_comm]
          have hEvenEach : ∀ s ∈ E_pure,
              (C_w1.filter (fun y => y ∈ s)).card =
                2 * ((C_w1.filter (fun y => y ∈ s)).card / 2) := by
            intro s hs_p
            obtain ⟨hs_E, hs_subV⟩ := Finset.mem_filter.mp hs_p
            obtain ⟨t, ht_filt, hs_def⟩ := List.mem_map.mp (List.mem_toFinset.mp hs_E)
            obtain ⟨ht_tets, hsub_dec⟩ := List.mem_filter.mp ht_filt
            have hs_card2 : s.card = 2 := by
              rw [← hs_def, Finset.card_sdiff_of_subset (of_decide_eq_true hsub_dec),
                hTetCard4 t ht_tets, Finset.card_pair hxu_xv_ne]
            obtain ⟨a, b, hab_ne, rfl⟩ := Finset.card_eq_two.mp hs_card2
            have ha_V : a ∈ V_sgn := hs_subV (by simp)
            have hb_V : b ∈ V_sgn := hs_subV (by simp)
            by_cases ha_C : a ∈ C_w1
            · have ha_rel : Relation.ReflTransGen PureAdj w₁ a :=
                (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp ha_C |>.2
              have hb_rel : Relation.ReflTransGen PureAdj w₁ b :=
                ha_rel.tail ⟨{a, b}, hs_p, by simp, by simp⟩
              have hb_C : b ∈ C_w1 :=
                (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hb_V, hb_rel⟩
              have hfeq : C_w1.filter (fun y => y ∈ ({a, b} : Finset (Fin K'.n))) = {a, b} := by
                ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · exact fun h => h.2
                · rintro (rfl | rfl); exact ⟨ha_C, Or.inl rfl⟩; exact ⟨hb_C, Or.inr rfl⟩
              rw [hfeq, Finset.card_pair hab_ne]
            · have hb_notC : b ∉ C_w1 := by
                intro hb_C
                have hb_rel : Relation.ReflTransGen PureAdj w₁ b :=
                  (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hb_C |>.2
                have ha_rel : Relation.ReflTransGen PureAdj w₁ a :=
                  hb_rel.tail ⟨{a, b}, hs_p, by simp, by simp⟩
                exact ha_C ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨ha_V, ha_rel⟩)
              have hfeq : C_w1.filter (fun y => y ∈ ({a, b} : Finset (Fin K'.n))) = ∅ := by
                ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
                  Finset.notMem_empty, iff_false, not_and]
                rintro hC (rfl | rfl)
                · exact ha_C hC
                · exact hb_notC hC
              rw [hfeq, Finset.card_empty]
          have hDblCount : ∑ y ∈ C_w1, (E_pure.filter (fun s => y ∈ s)).card =
              2 * ∑ s ∈ E_pure, ((C_w1.filter (fun y => y ∈ s)).card / 2) := by
            have h1 : ∀ y ∈ C_w1, (E_pure.filter (fun s => y ∈ s)).card =
                ∑ s ∈ E_pure, if y ∈ s then 1 else 0 := by
              intro y _; simp
            have h2 : ∀ s ∈ E_pure, (∑ y ∈ C_w1, if y ∈ s then 1 else 0) =
                (C_w1.filter (fun y => y ∈ s)).card := by
              intro s _; simp; congr 1
            rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_congr rfl h2,
              Finset.sum_congr rfl hEvenEach, ← Finset.mul_sum]
          omega
        have hw12_rel : Relation.ReflTransGen PureAdj w₁ w₂ :=
          (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hw2_Cw1 |>.2
        have hWalkPure : ∀ a b : Fin K'.n,
            Relation.ReflTransGen PureAdj a b →
            σ'_side a = sgn →
            ∀ ta tb : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n,
              ta ∈ K'.tets → tb ∈ K'.tets →
              ({vMap u, a} : Finset (Fin K'.n)) ⊆ zhTetFinset ta →
              ({vMap u, b} : Finset (Fin K'.n)) ⊆ zhTetFinset tb →
              LidConn ta tb := by
          intro a b hrel
          induction hrel using Relation.ReflTransGen.head_induction_on with
          | refl =>
            intro ha_sgn ta tb hta htb hsub_a hsub_b
            exact hBridgeA ta tb u b hta htb ha_sgn hsub_a hsub_b
          | @head a c hstep _ ih =>
            intro ha_sgn ta tb hta htb hsub_a hsub_b
            obtain ⟨s, hs_p, ha_s, hc_s⟩ := hstep
            obtain ⟨hs_E, hs_subV⟩ := Finset.mem_filter.mp hs_p
            have hc_sgn : σ'_side c = sgn := (Finset.mem_filter.mp (hs_subV hc_s)).2.1
            obtain ⟨ts, hts_filt, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs_E)
            obtain ⟨hts_tets, hsub_uv_dec⟩ := List.mem_filter.mp hts_filt
            have hxu_ts : vMap u ∈ zhTetFinset ts :=
              (of_decide_eq_true hsub_uv_dec) (by simp [x_u])
            have hua_ts : ({vMap u, a} : Finset (Fin K'.n)) ⊆ zhTetFinset ts := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl; exact hxu_ts; exact (Finset.mem_sdiff.mp ha_s).1
            have huc_ts : ({vMap u, c} : Finset (Fin K'.n)) ⊆ zhTetFinset ts := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl; exact hxu_ts; exact (Finset.mem_sdiff.mp hc_s).1
            exact hLidConn_trans
              (hBridgeA ta ts u a hta hts_tets ha_sgn hsub_a hua_ts)
              (ih hc_sgn ts tb hts_tets htb huc_ts hsub_b)
        have hsub1 : ({vMap u, w₁} : Finset (Fin K'.n)) ⊆ zhTetFinset (t_can τ₁) := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact hf₁_sub (by rw [hf₁_eq]; simp [x_u])
          · exact (Finset.mem_sdiff.mp hw₁_sd).1
        have hsub2 : ({vMap u, w₂} : Finset (Fin K'.n)) ⊆ zhTetFinset (t_can τ₂) := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact hf₂_sub (by rw [hf₂_eq]; simp [x_u])
          · exact (Finset.mem_sdiff.mp hw₂_sd).1
        exact hWalkPure w₁ w₂ hw12_rel hw₁_sgn (t_can τ₁) (t_can τ₂) ht₁ ht₂ hsub1 hsub2
    have hVertShareConn : ∀ (u : Fin N₂) (τ_a τ_b : CombTri N₂),
        τ_a ∈ tris₂ → τ_b ∈ tris₂ →
        u ∈ dTriFinset τ_a → u ∈ dTriFinset τ_b →
        LidConn (t_can τ_a) (t_can τ_b) := by
      intro u τ_a τ_b hτ_a hτ_b hu_a hu_b
      obtain ⟨us, _, hu_not_us, hk3, hPerm⟩ := hVertFan u
      have hk_pos : 0 < us.length := by omega
      have hFanEx : ∀ (i : ℕ) (hi : i < us.length),
          ∃ τ ∈ tris₂, dTriFinset τ =
            {u, us[i]'hi, us[(i + 1) % us.length]'(Nat.mod_lt _ hk_pos)} := by
        intro i hi
        have harr : (us[i]'hi, us[(i + 1) % us.length]'(Nat.mod_lt _ hk_pos)) ∈
            combLinkArrows tris₂ u := by
          refine hPerm.mem_iff.mpr ?_
          rw [List.mem_map]
          exact ⟨⟨i, hi⟩, List.mem_finRange _, rfl⟩
        exact hArrowToTri u _ harr
      let τ_fan : (i : ℕ) → i < us.length → CombTri N₂ :=
        fun i hi => Classical.choose (hFanEx i hi)
      have hτ_fan_spec : ∀ (i : ℕ) (hi : i < us.length),
          τ_fan i hi ∈ tris₂ ∧
          dTriFinset (τ_fan i hi) =
            {u, us[i]'hi, us[(i + 1) % us.length]'(Nat.mod_lt _ hk_pos)} :=
        fun i hi => Classical.choose_spec (hFanEx i hi)
      have hAdjStep : ∀ (m : ℕ) (hm1 : m + 1 < us.length),
          LidConn (t_can (τ_fan m (Nat.lt_of_succ_lt hm1))) (t_can (τ_fan (m + 1) hm1)) := by
        intro m hm1
        have hm0 : m < us.length := Nat.lt_of_succ_lt hm1
        obtain ⟨hτ_m, hd_m⟩ := hτ_fan_spec m hm0
        obtain ⟨hτ_m1, hd_m1⟩ := hτ_fan_spec (m + 1) hm1
        by_cases heq : τ_fan m hm0 = τ_fan (m + 1) hm1
        · rw [heq]; exact (hLidConn_refl _ (ht_can_spec _ hτ_m1).2.2.1).1
        · let v_mid := us[m + 1]'hm1
          have huv_ne : u ≠ v_mid := fun h => hu_not_us (h ▸ List.getElem_mem hm1)
          have hmod_eq : (m + 1) % us.length = m + 1 := Nat.mod_eq_of_lt hm1
          have hsub_m : ({u, v_mid} : Finset (Fin N₂)) ⊆ dTriFinset (τ_fan m hm0) := by
            rw [hd_m]
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
            rcases hz with rfl | rfl
            · exact Or.inl rfl
            · right; right; simp [v_mid, hmod_eq]
          have hsub_m1 : ({u, v_mid} : Finset (Fin N₂)) ⊆ dTriFinset (τ_fan (m + 1) hm1) := by
            rw [hd_m1]
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
            rcases hz with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
          exact hEdgeConn _ _ hτ_m hτ_m1 heq u v_mid huv_ne hsub_m hsub_m1
      have hChainStep : ∀ (d i : ℕ) (hid : i + d < us.length),
          LidConn (t_can (τ_fan i (by omega))) (t_can (τ_fan (i + d) hid)) := by
        intro d
        induction d with
        | zero =>
          intro i hi0
          exact (hLidConn_refl _ (ht_can_spec _ (hτ_fan_spec i hi0).1).2.2.1).1
        | succ d ih =>
          intro i hid1
          have hid : i + d < us.length := by omega
          exact hLidConn_trans (ih i hid) (hAdjStep (i + d) hid1)
      have hIdxOf : ∀ τ ∈ tris₂, u ∈ dTriFinset τ →
          ∃ (i : ℕ) (hi : i < us.length), τ = τ_fan i hi := by
        intro τ hτ hu_τ
        obtain ⟨p, hp_arr, hd_eq⟩ := hTriToArrow u τ hτ hu_τ
        obtain ⟨idx, _, hp_eq⟩ := List.mem_map.mp (hPerm.mem_iff.mp hp_arr)
        refine ⟨idx.val, idx.isLt, ?_⟩
        apply hInjOnOfMapNodup hNodup2 τ hτ (τ_fan idx.val idx.isLt)
          (hτ_fan_spec idx.val idx.isLt).1
        rw [hd_eq, (hτ_fan_spec idx.val idx.isLt).2, ← hp_eq]
      obtain ⟨i₁, hi₁, rfl⟩ := hIdxOf τ_a hτ_a hu_a
      obtain ⟨i₂, hi₂, rfl⟩ := hIdxOf τ_b hτ_b hu_b
      rcases le_total i₁ i₂ with hle | hle
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
        exact hChainStep d i₁ hi₂
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
        exact hLidConn_symm (hChainStep d i₂ hi₁)
    have hDirEdgeTri : ∀ x y : Fin N₂,
        ((x, y) ∈ combDirEdges tris₂ ∨ (y, x) ∈ combDirEdges tris₂) →
        ∃ τ ∈ tris₂, x ∈ dTriFinset τ ∧ y ∈ dTriFinset τ := by
      intro x y hxy
      have hOne : ∀ a b : Fin N₂, (a, b) ∈ combDirEdges tris₂ →
          ∃ τ ∈ tris₂, a ∈ dTriFinset τ ∧ b ∈ dTriFinset τ := by
        intro a b hab
        obtain ⟨τ, hτ, hmem⟩ := List.mem_flatMap.mp hab
        refine ⟨τ, hτ, ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          exact ⟨by simp [dTriFinset], by simp [dTriFinset]⟩
      rcases hxy with h | h
      · exact hOne x y h
      · obtain ⟨τ, hτ, hy, hx⟩ := hOne y x h
        exact ⟨τ, hτ, hx, hy⟩
    have hAllTriConn : ∀ τ_a ∈ tris₂, ∀ τ_b ∈ tris₂, LidConn (t_can τ_a) (t_can τ_b) := by
      have hInd : ∀ x y : Fin N₂,
          Relation.ReflTransGen
            (fun a b => (a, b) ∈ combDirEdges tris₂ ∨ (b, a) ∈ combDirEdges tris₂) x y →
          ∀ τ_x ∈ tris₂, ∀ τ_y ∈ tris₂,
            x ∈ dTriFinset τ_x → y ∈ dTriFinset τ_y →
            LidConn (t_can τ_x) (t_can τ_y) := by
        intro x y hrel
        induction hrel using Relation.ReflTransGen.head_induction_on with
        | refl =>
          intro τ_x hτ_x τ_y hτ_y hx hy
          exact hVertShareConn y τ_x τ_y hτ_x hτ_y hx hy
        | @head x z hstep _ ih =>
          intro τ_x hτ_x τ_y hτ_y hx hy
          obtain ⟨τ_e, hτ_e, hx_e, hz_e⟩ := hDirEdgeTri x z hstep
          exact hLidConn_trans
            (hVertShareConn x τ_x τ_e hτ_x hτ_e hx hx_e)
            (ih τ_e hτ_e τ_y hτ_y hz_e hy)
      intro τ_a hτ_a τ_b hτ_b
      exact hInd τ_a.1 τ_b.1 (hSurfConn τ_a.1 τ_b.1)
        τ_a hτ_a τ_b hτ_b (by simp [dTriFinset]) (by simp [dTriFinset])
    let τ₀ := tris₂.head hTris2_ne
    have hτ₀ : τ₀ ∈ tris₂ := List.head_mem hTris2_ne
    let p_base := p_tet (t_can τ₀)
    have hp_base_mem : p_base ∈ L_sgn :=
      (hLidConn_refl (t_can τ₀) (ht_can_spec τ₀ hτ₀).2.2.1).2
    have hStarToBase : ∀ z ∈ L_sgn, ∃ Q : Set (Fin W₁₁.n → ℝ),
        Q ⊆ L_sgn ∧ IsPreconnected Q ∧ p_base ∈ Q ∧ z ∈ Q := by
      rintro z ⟨u, w, s₂, t, ht, hw_sgn, hs12, hs23, hz_Δ⟩
      obtain ⟨hΔ_sub, hPre_Δ, _, hp_Δ, hTt⟩ := hLidTri u w s₂ t ht hw_sgn hs12 hs23
      obtain ⟨τ', hτ', hConn_t⟩ := hStop t hTt
      have hConn_0 : LidConn t (t_can τ₀) :=
        hLidConn_trans hConn_t (hAllTriConn τ' hτ' τ₀ hτ₀)
      obtain ⟨Q₀, hQ0_sub, hPre_Q0, hp_t_Q0, hp_base_Q0⟩ := hConn_0
      exact ⟨Q₀ ∪ _, Set.union_subset hQ0_sub hΔ_sub,
        hPre_Q0.union (p_tet t) hp_t_Q0 hp_Δ hPre_Δ,
        Or.inl hp_base_Q0, Or.inr hz_Δ⟩
    refine ⟨⟨p_base, hp_base_mem⟩, ?_⟩
    intro U V hU hV hCov ⟨x, hxL, hxU⟩ ⟨y, hyL, hyV⟩
    rcases hCov hp_base_mem with hbU | hbV
    · obtain ⟨Q_y, hQy_sub, hPre_Qy, hb_Qy, hy_Qy⟩ := hStarToBase y hyL
      obtain ⟨q, hq_Qy, hq_UV⟩ :=
        hPre_Qy U V hU hV (hQy_sub.trans hCov) ⟨p_base, hb_Qy, hbU⟩ ⟨y, hy_Qy, hyV⟩
      exact ⟨q, hQy_sub hq_Qy, hq_UV⟩
    · obtain ⟨Q_x, hQx_sub, hPre_Qx, hb_Qx, hx_Qx⟩ := hStarToBase x hxL
      obtain ⟨q, hq_Qx, hq_UV⟩ :=
        hPre_Qx U V hU hV (hQx_sub.trans hCov) ⟨x, hx_Qx, hxU⟩ ⟨p_base, hb_Qx, hbV⟩
      exact ⟨q, hQx_sub hq_Qx, hq_UV⟩

  obtain ⟨hNe_neg, hPre_neg⟩ := hLid false
  obtain ⟨hNe_pos, hPre_pos⟩ := hLid true

  
  have hPre_M1 : IsPreconnected M₁.carrier := by
    obtain ⟨hTwo, hImg_K'_carr, _, _, _, _, _, hEmb_out_spec, hWalkPush⟩ := id hPush
    obtain ⟨hFC1_K', _, _, _, _, _, _, _, hZeroIff, _, _⟩ := id hTwo
    obtain ⟨hFC1_M1, hInj_ι1, hComp_X1, hUnion_K',
      _, _, _, _, _, _, hBdry_M1, _, hInter_X1M1, hTm_eq, hTp_eq,
      hSeg_out, hSeg_lid⟩ := id hCutGeom
    let Y : Set (Fin W₁₁.n → ℝ) := ι₁ '' M₁.carrier
    have hCont_ι1 : Continuous ι₁ := ι₁.continuous_of_finiteDimensional
    have hComp_M1 : IsCompact M₁.carrier := hComp_carr M₁
    have hCl_Y : IsClosed Y := (hComp_M1.image hCont_ι1).isClosed
    have hBdry_sub_M1 : M₁.bdryCarrier ⊆ M₁.carrier := by
      rintro w ⟨f, ⟨_, hlen⟩, hw_f⟩
      cases hfl : M₁.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) with
      | nil => rw [hfl] at hlen; contradiction
      | cons t rest =>
        have ht_mem : t ∈ M₁.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) := by
          rw [hfl]; exact List.mem_cons_self
        obtain ⟨ht_tets, hf_sub_dec⟩ := List.mem_filter.mp ht_mem
        have hf_sub : f ⊆ zhTetFinset t := of_decide_eq_true hf_sub_dec
        exact ⟨t, ht_tets, hw_f.1, hw_f.2.1, fun i hi => hw_f.2.2 i (fun hf => hi (hf_sub hf))⟩
    let L_neg := fc1tDualLidSet K' ι_K' σ'_side vMap false
    let L_pos := fc1tDualLidSet K' ι_K' σ'_side vMap true
    have hLneg_sub_Y : L_neg ⊆ Y := by
      dsimp only [L_neg, Y]
      rw [← hTm_eq]
      exact Set.image_mono (fun w hw => hBdry_sub_M1 (by rw [hBdry_M1]; exact Or.inl (Or.inl hw)))
    have hLpos_sub_Y : L_pos ⊆ Y := by
      dsimp only [L_pos, Y]
      rw [← hTp_eq]
      exact Set.image_mono (fun w hw => hBdry_sub_M1 (by rw [hBdry_M1]; exact Or.inl (Or.inr hw)))
    have hPre_Y : IsPreconnected Y := by
      intro U V hU hV hY_cov hYU hYV
      by_contra hNotInter
      rw [Set.not_nonempty_iff_eq_empty] at hNotInter
      let A : Set (Fin W₁₁.n → ℝ) := Y ∩ U
      let B : Set (Fin W₁₁.n → ℝ) := Y ∩ V
      have hAB_union : A ∪ B = Y := by
        ext x; constructor
        · rintro (hx | hx); exact hx.1; exact hx.1
        · intro hxY
          rcases hY_cov hxY with hxU | hxV
          · exact Or.inl ⟨hxY, hxU⟩
          · exact Or.inr ⟨hxY, hxV⟩
      have hAB_disj : Disjoint A B := by
        rw [Set.disjoint_left]
        intro x hxA hxB
        have hx : x ∈ Y ∩ (U ∩ V) := ⟨hxA.1, hxA.2, hxB.2⟩
        rw [hNotInter] at hx
        exact hx
      have hCl_A : IsClosed A := by
        have hEq : A = Y ∩ Vᶜ := by
          ext x; constructor
          · intro hx; exact ⟨hx.1, fun hxV => Set.disjoint_left.mp hAB_disj hx ⟨hx.1, hxV⟩⟩
          · rintro ⟨hxY, hxV⟩
            rcases hY_cov hxY with hxU | hxV'
            · exact ⟨hxY, hxU⟩
            · exact absurd hxV' hxV
        rw [hEq]
        exact hCl_Y.inter (isClosed_compl_iff.mpr hV)
      have hCl_B : IsClosed B := by
        have hEq : B = Y ∩ Uᶜ := by
          ext x; constructor
          · intro hx; exact ⟨hx.1, fun hxU => Set.disjoint_left.mp hAB_disj ⟨hx.1, hxU⟩ hx⟩
          · rintro ⟨hxY, hxU⟩
            rcases hY_cov hxY with hxU' | hxV
            · exact absurd hxU' hxU
            · exact ⟨hxY, hxV⟩
        rw [hEq]
        exact hCl_Y.inter (isClosed_compl_iff.mpr hU)
      have hLid_dich : ∀ (L : Set (Fin W₁₁.n → ℝ)), L ⊆ Y → IsPreconnected L → L ⊆ A ∨ L ⊆ B := by
        intro L hLY hPreL
        by_cases hLU : (L ∩ U).Nonempty
        · by_cases hLV : (L ∩ V).Nonempty
          · exfalso
            obtain ⟨z, hzL, hzUV⟩ := hPreL U V hU hV (hLY.trans hY_cov) hLU hLV
            have hz : z ∈ Y ∩ (U ∩ V) := ⟨hLY hzL, hzUV⟩
            rw [hNotInter] at hz; exact hz
          · left
            intro z hzL
            rcases hY_cov (hLY hzL) with hzU | hzV
            · exact ⟨hLY hzL, hzU⟩
            · exact absurd ⟨z, hzL, hzV⟩ hLV
        · right
          intro z hzL
          rcases hY_cov (hLY hzL) with hzU | hzV
          · exact absurd ⟨z, hzL, hzU⟩ hLU
          · exact ⟨hLY hzL, hzV⟩
      have hSameSide_false : ∀ (A' B' : Set (Fin W₁₁.n → ℝ)),
          A' ∪ B' = Y → Disjoint A' B' → IsClosed A' → IsClosed B' →
          A'.Nonempty → B'.Nonempty → L_neg ⊆ A' → L_pos ⊆ A' → False := by
        intro A' B' hU_AB hD_AB hClA' hClB' hNeA' hNeB' hLnA hLpA
        let X₁ := fc1tDualBicollarSet K' ι_K' vMap
        let Z := ι_K' '' K'.carrier
        have hPre_Z : IsPreconnected Z := by
          dsimp only [Z]
          rw [hImg_K'_carr]
          exact hPre_K.image ι_K ι_K.continuous_of_finiteDimensional.continuousOn
        have hInter_sub : X₁ ∩ Y ⊆ A' := by
          have hEq : X₁ ∩ Y = L_neg ∪ L_pos := by
            change X₁ ∩ (ι₁ '' M₁.carrier) = L_neg ∪ L_pos
            rw [hInter_X1M1, Set.image_union, hTm_eq, hTp_eq]
          rw [hEq]
          exact Set.union_subset hLnA hLpA
        let C_A := A' ∪ X₁
        have hCl_CA : IsClosed C_A := hClA'.union hComp_X1.isClosed
        have hCA_CB_union : C_A ∪ B' = Z := by
          calc (A' ∪ X₁) ∪ B' = X₁ ∪ (A' ∪ B') := by ac_rfl
            _ = X₁ ∪ Y := by rw [hU_AB]
            _ = Z := hUnion_K'
        have hCA_CB_disj : Disjoint C_A B' := by
          rw [Set.disjoint_left]
          rintro z (hzA | hzX) hzB
          · exact Set.disjoint_left.mp hD_AB hzA hzB
          · have hzY : z ∈ Y := hU_AB ▸ Or.inr hzB
            exact Set.disjoint_left.mp hD_AB (hInter_sub ⟨hzX, hzY⟩) hzB
        have hZ_cov : Z ⊆ B'ᶜ ∪ C_Aᶜ := by
          intro z hzZ
          rw [← hCA_CB_union] at hzZ
          rcases hzZ with hzCA | hzB
          · exact Or.inl (fun hzB => Set.disjoint_left.mp hCA_CB_disj hzCA hzB)
          · exact Or.inr (fun hzCA => Set.disjoint_left.mp hCA_CB_disj hzCA hzB)
        obtain ⟨a₀, ha₀⟩ := hNeA'
        obtain ⟨b₀, hb₀⟩ := hNeB'
        have ha₀Z : a₀ ∈ Z := hCA_CB_union ▸ Or.inl (Or.inl ha₀)
        have hb₀Z : b₀ ∈ Z := hCA_CB_union ▸ Or.inr hb₀
        have hZ_U : (Z ∩ B'ᶜ).Nonempty :=
          ⟨a₀, ha₀Z, fun hb => Set.disjoint_left.mp hCA_CB_disj (Or.inl ha₀) hb⟩
        have hZ_V : (Z ∩ C_Aᶜ).Nonempty :=
          ⟨b₀, hb₀Z, fun hc => Set.disjoint_left.mp hCA_CB_disj hc hb₀⟩
        obtain ⟨z, hzZ, hzNotB, hzNotCA⟩ :=
          hPre_Z B'ᶜ C_Aᶜ (isOpen_compl_iff.mpr hClB') (isOpen_compl_iff.mpr hCl_CA)
            hZ_cov hZ_U hZ_V
        rw [← hCA_CB_union] at hzZ
        rcases hzZ with hzCA | hzB
        · exact hzNotCA hzCA
        · exact hzNotB hzB
      have hOppSide_false : ∀ (A' B' : Set (Fin W₁₁.n → ℝ)),
          A' ∪ B' = Y → Disjoint A' B' → IsClosed A' → IsClosed B' →
          L_neg ⊆ A' → L_pos ⊆ B' → False := by
        intro A' B' hU_AB hD_AB hClA' hClB' hLnA hLpB
        let C'₁ : Finset (Fin K'.n) := Finset.univ.image vMap
        let p : {w : Fin K.n // w ∉ C₁} → (Fin W₁₁.n → ℝ) :=
          fun x => ι_K' (Pi.single (emb_out x) 1)
        have hp_mem : ∀ x : {w : Fin K.n // w ∉ C₁}, p x ∈ Y := by
          intro x
          obtain ⟨t', ht', hx_t'⟩ := hFC1_K'.2.2.2.1 (emb_out x)
          have hx_sdiff : emb_out x ∈ zhTetFinset t' \ C'₁ :=
            Finset.mem_sdiff.mpr ⟨hx_t', (hEmb_out_spec x).1⟩
          exact hSeg_out t' ht' (emb_out x) hx_sdiff (emb_out x) hx_sdiff
            (left_mem_segment ℝ _ _)
        have hConnConst : ∀ (S : Set (Fin W₁₁.n → ℝ)),
            S ⊆ Y → IsPreconnected S → ∀ y₁ ∈ S, ∀ y₂ ∈ S, (y₁ ∈ B' ↔ y₂ ∈ B') := by
          intro S hSY hPreS
          have hScov : S ⊆ B'ᶜ ∪ A'ᶜ := by
            intro z hzS
            have hzY : z ∈ A' ∪ B' := hU_AB.symm ▸ hSY hzS
            rcases hzY with hzA | hzB
            · exact Or.inl (fun hzB => Set.disjoint_left.mp hD_AB hzA hzB)
            · exact Or.inr (fun hzA => Set.disjoint_left.mp hD_AB hzA hzB)
          have hHelper : ∀ y₁ ∈ S, ∀ y₂ ∈ S, y₁ ∈ B' → y₂ ∈ B' := by
            intro y₁ hy₁ y₂ hy₂ hy₁B
            by_contra hy₂NotB
            have hy₂A : y₂ ∈ A' := by
              have hy₂Y : y₂ ∈ A' ∪ B' := hU_AB.symm ▸ hSY hy₂
              rcases hy₂Y with h | h
              · exact h
              · exact absurd h hy₂NotB
            obtain ⟨z, hzS, hzNotB, hzNotA⟩ :=
              hPreS B'ᶜ A'ᶜ (isOpen_compl_iff.mpr hClB') (isOpen_compl_iff.mpr hClA') hScov
                ⟨y₂, hy₂, hy₂NotB⟩ ⟨y₁, hy₁, fun hA => Set.disjoint_left.mp hD_AB hA hy₁B⟩
            have hzY : z ∈ A' ∪ B' := hU_AB.symm ▸ hSY hzS
            rcases hzY with h | h
            · exact hzNotA h
            · exact hzNotB h
          intro y₁ hy₁ y₂ hy₂
          exact ⟨hHelper y₁ hy₁ y₂ hy₂, hHelper y₂ hy₂ y₁ hy₁⟩
        let _ : DecidablePred (· ∈ B') := Classical.decPred _
        let φ : {w : Fin K.n // w ∉ C₁} → ZMod 2 := fun x =>
          if p x ∈ B' then 1 else 0
        have hStepConst : ∀ (k : Fin W_loop.length)
            (hc : W_loop[k.val]'k.isLt ∉ C₁)
            (hn : W_loop[(k.val + 1) % W_loop.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) ∉ C₁),
            φ ⟨W_loop[k.val]'k.isLt, hc⟩ =
              φ ⟨W_loop[(k.val + 1) % W_loop.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)), hn⟩ := by
          intro k hc hn
          obtain ⟨t', ht', hsub⟩ := (hWalkPush k).1 hc hn
          let x₁ : {w : Fin K.n // w ∉ C₁} := ⟨W_loop[k.val]'k.isLt, hc⟩
          let x₂ : {w : Fin K.n // w ∉ C₁} :=
            ⟨W_loop[(k.val + 1) % W_loop.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)), hn⟩
          have hx₁_sd : emb_out x₁ ∈ zhTetFinset t' \ C'₁ :=
            Finset.mem_sdiff.mpr ⟨hsub (by simp [x₁]), (hEmb_out_spec x₁).1⟩
          have hx₂_sd : emb_out x₂ ∈ zhTetFinset t' \ C'₁ :=
            Finset.mem_sdiff.mpr ⟨hsub (by simp [x₂]), (hEmb_out_spec x₂).1⟩
          have hSegY : segment ℝ (p x₁) (p x₂) ⊆ Y := hSeg_out t' ht' _ hx₁_sd _ hx₂_sd
          have hiff := hConnConst _ hSegY (convex_segment _ _).isPreconnected
            (p x₁) (left_mem_segment ℝ _ _) (p x₂) (right_mem_segment ℝ _ _)
          change (if p x₁ ∈ B' then (1 : ZMod 2) else 0) = (if p x₂ ∈ B' then 1 else 0)
          by_cases h1 : p x₁ ∈ B'
          · have h2 : p x₂ ∈ B' := hiff.mp h1
            rw [if_pos h1, if_pos h2]
          · have h2 : p x₂ ∉ B' := fun h2 => h1 (hiff.mpr h2)
            rw [if_neg h1, if_neg h2]
        have hLidPin : ∀ (w : Fin K.n) (hw : w ∉ C₁) (u : Fin N₂)
            (t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n),
            t ∈ K'.tets →
            σ'_side (emb_out ⟨w, hw⟩) = σ_side w →
            (σ_side w = -1 ∨ σ_side w = 1) →
            ({vMap u, emb_out ⟨w, hw⟩} : Finset (Fin K'.n)) ⊆ zhTetFinset t →
            φ ⟨w, hw⟩ = if σ_side w = 1 then 1 else 0 := by
          intro w hw u t ht hσ_eq hσ_pm hsub_t
          let xw : {v : Fin K.n // v ∉ C₁} := ⟨w, hw⟩
          have hxw_notC : emb_out xw ∉ C'₁ := (hEmb_out_spec xw).1
          have hxw_sd : emb_out xw ∈ zhTetFinset t \ C'₁ :=
            Finset.mem_sdiff.mpr ⟨hsub_t (by simp [xw]), hxw_notC⟩
          let q := ι_K' (simpBarycenter K'.n {vMap u, emb_out xw})
          have hSegY : segment ℝ (p xw) q ⊆ Y := hSeg_lid t ht u (emb_out xw) hxw_sd hsub_t
          have hiff := hConnConst _ hSegY (convex_segment _ _).isPreconnected
            (p xw) (left_mem_segment ℝ _ _) q (right_mem_segment ℝ _ _)
          have hvu_ne : vMap u ≠ emb_out xw := fun heq =>
            hxw_notC (heq ▸ Finset.mem_image_of_mem vMap (Finset.mem_univ u))
          have hpair_card : ({vMap u, emb_out xw} : Finset (Fin K'.n)).card = 2 :=
            Finset.card_pair hvu_ne
          have ht_card : (zhTetFinset t).card = 4 := hFC1_K'.2.2.1 t ht
          have hsdiff_pos : 0 < (zhTetFinset t \ {vMap u, emb_out xw}).card := by
            rw [Finset.card_sdiff_of_subset hsub_t, ht_card, hpair_card]; omega
          obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp hsdiff_pos
          obtain ⟨hy₀_t, hy₀_not⟩ := Finset.mem_sdiff.mp hy₀
          let s₂ := insert y₀ ({vMap u, emb_out xw} : Finset (Fin K'.n))
          have hs₂_card : s₂.card = 3 := by
            rw [Finset.card_insert_of_notMem hy₀_not, hpair_card]
          have hs12 : ({vMap u, emb_out xw} : Finset (Fin K'.n)) ⊂ s₂ :=
            Finset.ssubset_insert hy₀_not
          have hs23 : s₂ ⊂ zhTetFinset t := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.insert_subset hy₀_t hsub_t, fun heq => ?_⟩
            have := congrArg Finset.card heq; omega
          have hq_hull : simpBarycenter K'.n {vMap u, emb_out xw} ∈
              convexHull ℝ ({simpBarycenter K'.n {vMap u, emb_out xw},
                simpBarycenter K'.n s₂,
                simpBarycenter K'.n (zhTetFinset t)} : Set (Fin K'.n → ℝ)) :=
            subset_convexHull ℝ _ (by simp)
          change (if p xw ∈ B' then (1 : ZMod 2) else 0) = if σ_side w = 1 then 1 else 0
          rcases hσ_pm with hneg | hpos
          · have hq_Lneg : q ∈ L_neg :=
              ⟨u, emb_out xw, s₂, t, ht, hσ_eq.trans hneg, hs12, hs23,
                Set.mem_image_of_mem ι_K' hq_hull⟩
            have hq_notB : q ∉ B' := fun hqB => Set.disjoint_left.mp hD_AB (hLnA hq_Lneg) hqB
            have hp_notB : p xw ∉ B' := fun hpB => hq_notB (hiff.mp hpB)
            rw [if_neg hp_notB, hneg]; simp
          · have hq_Lpos : q ∈ L_pos :=
              ⟨u, emb_out xw, s₂, t, ht, hσ_eq.trans hpos, hs12, hs23,
                Set.mem_image_of_mem ι_K' hq_hull⟩
            have hq_B : q ∈ B' := hLpB hq_Lpos
            have hp_B : p xw ∈ B' := hiff.mpr hq_B
            rw [if_pos hp_B, hpos]; simp
        let L := W_loop.length
        have hL_pos : 0 < L := by dsimp [L]; omega
        have hNextNotC : ∀ (k : Fin L),
            W_loop[k.val]'k.isLt ∈ C₁ →
            W_loop[(k.val + 1) % L]'(Nat.mod_lt _ hL_pos) ∉ C₁ := by
          intro k hc hn
          exact hW_no_adj k ⟨hC1_sub_X0 hc, hC1_sub_X0 hn⟩
        let ψ : Fin L → ZMod 2 := fun k =>
          if hc : W_loop[k.val]'k.isLt ∉ C₁ then
            φ ⟨W_loop[k.val]'k.isLt, hc⟩
          else
            φ ⟨W_loop[(k.val + 1) % L]'(Nat.mod_lt _ hL_pos),
              hNextNotC k (Decidable.of_not_not hc)⟩
        have hψ_at_next : ∀ (k : Fin L)
            (hn : W_loop[(k.val + 1) % L]'(Nat.mod_lt _ hL_pos) ∉ C₁),
            ψ k = φ ⟨W_loop[(k.val + 1) % L]'(Nat.mod_lt _ hL_pos), hn⟩ := by
          intro k hn
          dsimp only [ψ]
          by_cases hc : W_loop[k.val]'k.isLt ∉ C₁
          · rw [dif_pos hc]
            exact hStepConst k hc hn
          · rw [dif_neg hc]
        have hPrevNext : ∀ k : Fin L, ((k.val + L - 1) % L + 1) % L = k.val := by
          intro k
          have hk : k.val < L := k.isLt
          by_cases hk0 : k.val = 0
          · rw [hk0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L),
              show L - 1 + 1 = L by omega, Nat.mod_self]
          · rw [show k.val + L - 1 = L + (k.val - 1) by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : k.val - 1 < L),
              show k.val - 1 + 1 = k.val by omega, Nat.mod_eq_of_lt hk]
        have hNextPrev : ∀ m : Fin L, ((m.val + 1) % L + L - 1) % L = m.val := by
          intro m
          have hm : m.val < L := m.isLt
          by_cases hml : m.val + 1 = L
          · rw [hml, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L)]
            omega
          · rw [Nat.mod_eq_of_lt (by omega : m.val + 1 < L),
              show m.val + 1 + L - 1 = L + m.val by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt hm]
        let shiftPrev : Fin L ≃ Fin L :=
          { toFun := fun k => ⟨(k.val + L - 1) % L, Nat.mod_lt _ hL_pos⟩
            invFun := fun m => ⟨(m.val + 1) % L, Nat.mod_lt _ hL_pos⟩
            left_inv := fun k => Fin.ext (hPrevNext k)
            right_inv := fun m => Fin.ext (hNextPrev m) }
        let P_cross : Fin L → Prop := fun k =>
          W_loop[k.val]'k.isLt ∈ C₁ ∧
          σ_side (W_loop[(k.val + L - 1) % L]'(Nat.mod_lt _ hL_pos)) *
            σ_side (W_loop[(k.val + 1) % L]'(Nat.mod_lt _ hL_pos)) = -1
        have hDiff_eq : ∀ k : Fin L,
            ψ k - ψ (shiftPrev k) = if decide (P_cross k) then (1 : ZMod 2) else 0 := by
          intro k
          let prev := W_loop[(k.val + L - 1) % L]'(Nat.mod_lt _ hL_pos)
          let cur  := W_loop[k.val]'k.isLt
          let next := W_loop[(k.val + 1) % L]'(Nat.mod_lt _ hL_pos)
          have h_idx_eq : ((shiftPrev k).val + 1) % L = k.val := hPrevNext k
          have h_get_eq : W_loop[((shiftPrev k).val + 1) % L]'(Nat.mod_lt _ hL_pos) = cur := by
            simp only [cur, h_idx_eq]
          by_cases hc : cur ∈ C₁
          · obtain ⟨hp, hn, u_p, u_n, t_p, t_n, htp, htn, hσp_eq, hσn_eq, hσp_pm, hσn_pm,
              hsub_p, hsub_n⟩ := (hWalkPush k).2 hc
            have hψ_prev : ψ (shiftPrev k) = φ ⟨prev, hp⟩ := by
              dsimp only [ψ]
              exact dif_pos hp
            have hψ_cur : ψ k = φ ⟨next, hn⟩ := hψ_at_next k hn
            rw [hψ_prev, hψ_cur,
              hLidPin prev hp u_p t_p htp hσp_eq hσp_pm hsub_p,
              hLidPin next hn u_n t_n htn hσn_eq hσn_pm hsub_n]
            change ((if σ_side next = 1 then (1 : ZMod 2) else 0) -
                (if σ_side prev = 1 then (1 : ZMod 2) else 0)) =
              if decide (cur ∈ C₁ ∧ σ_side prev * σ_side next = -1) then (1 : ZMod 2) else 0
            rcases hσp_pm with hp1 | hp1 <;> rcases hσn_pm with hn1 | hn1 <;>
              · rw [hp1, hn1]
                simp [hc]
          · have hψ_cur : ψ k = φ ⟨cur, hc⟩ := by
              dsimp only [ψ]; exact dif_pos hc
            have hc' : W_loop[((shiftPrev k).val + 1) % L]'(Nat.mod_lt _ hL_pos) ∉ C₁ := by
              rwa [h_get_eq]
            have hψ_prev : ψ (shiftPrev k) = φ ⟨cur, hc⟩ := by
              rw [hψ_at_next (shiftPrev k) hc']
              congr 1; exact Subtype.ext h_get_eq
            rw [hψ_cur, hψ_prev, sub_self]
            have hnc : ¬ P_cross k := fun hP => hc hP.1
            simp [hnc]
        have hSum0 : (∑ k : Fin L, (ψ k - ψ (shiftPrev k))) = 0 := by
          rw [Finset.sum_sub_distrib, Equiv.sum_comp shiftPrev ψ, sub_self]
        have hSumCross : (∑ k : Fin L, (if decide (P_cross k) then (1 : ZMod 2) else 0)) =
            fc1WalkCrossMod2 C₁ σ_side W_loop := by
          have h1 : (∑ k : Fin L, (if decide (P_cross k) then (1 : ZMod 2) else 0)) =
              ((Finset.univ.filter (fun k : Fin L => decide (P_cross k) = true)).card : ZMod 2) := by
            simp [Finset.sum_boole]
          have hnd : ((List.finRange L).filter (fun k => decide (P_cross k))).Nodup :=
            (List.nodup_finRange L).filter _
          have hfin : ((List.finRange L).filter (fun k => decide (P_cross k))).toFinset =
              Finset.univ.filter (fun k : Fin L => decide (P_cross k) = true) := by
            ext k; simp
          rw [h1, ← hfin, List.toFinset_card_of_nodup hnd]
          rfl
        have h01 : (0 : ZMod 2) = 1 := by
          calc (0 : ZMod 2) = ∑ k : Fin L, (ψ k - ψ (shiftPrev k)) := hSum0.symm
            _ = ∑ k : Fin L, (if decide (P_cross k) then (1 : ZMod 2) else 0) :=
              Finset.sum_congr rfl (fun k _ => hDiff_eq k)
            _ = fc1WalkCrossMod2 C₁ σ_side W_loop := hSumCross
            _ = 1 := hWalkC1
        exact zero_ne_one h01
      rcases hLid_dich L_neg hLneg_sub_Y hPre_neg with hLnA | hLnB <;>
      rcases hLid_dich L_pos hLpos_sub_Y hPre_pos with hLpA | hLpB
      · exact hSameSide_false A B hAB_union hAB_disj hCl_A hCl_B hYU hYV hLnA hLpA
      · exact hOppSide_false A B hAB_union hAB_disj hCl_A hCl_B hLnA hLpB
      · exact hOppSide_false B A (Set.union_comm A B ▸ hAB_union) hAB_disj.symm hCl_B hCl_A hLnB hLpA
      · exact hSameSide_false B A (Set.union_comm A B ▸ hAB_union) hAB_disj.symm hCl_B hCl_A hYV hYU hLnB hLpB
    let e_M1 : ↥M₁.carrier ≃ ↥Y :=
      Equiv.ofBijective
        (fun x => ⟨ι₁ x.1, Set.mem_image_of_mem ι₁ x.2⟩)
        ⟨fun x₁ x₂ h => Subtype.ext (hInj_ι1 x₁.2 x₂.2 (Subtype.ext_iff.mp h)),
         fun ⟨y, x, hx, hy⟩ => ⟨⟨x, hx⟩, Subtype.ext hy⟩⟩
    have hCont_e : Continuous ⇑e_M1 := (hCont_ι1.comp continuous_subtype_val).subtype_mk _
    haveI : CompactSpace ↥M₁.carrier := isCompact_iff_compactSpace.mp hComp_M1
    have hCont_symm : Continuous ⇑e_M1.symm := hCont_e.continuous_symm_of_equiv_compact_to_t2
    let g_inv : ↥Y → (Fin M₁.n → ℝ) := fun y => (e_M1.symm y).1
    have hCont_ginv : Continuous g_inv := continuous_subtype_val.comp hCont_symm
    haveI : PreconnectedSpace ↥Y := isPreconnected_iff_preconnectedSpace.mp hPre_Y
    have hPre_univY : IsPreconnected (Set.univ : Set ↥Y) := isPreconnected_univ
    have hImg_eq : g_inv '' Set.univ = M₁.carrier := by
      ext x; constructor
      · rintro ⟨y, _, rfl⟩; exact (e_M1.symm y).2
      · intro hx
        refine ⟨e_M1 ⟨x, hx⟩, Set.mem_univ _, ?_⟩
        change (e_M1.symm (e_M1 ⟨x, hx⟩)).1 = x
        rw [e_M1.symm_apply_apply]
    rw [← hImg_eq]
    exact hPre_univY.image g_inv hCont_ginv.continuousOn

  
  refine ⟨hPre_M1, ?_⟩
  intro γ hCont_γ hLoop_γ hMaps_γ hNull_W
  have hTwo : IsFC1TTwoSidedTorusInMan3 K' ι_K' σ'_side N₂ tris₂ vMap := hPush.1
  obtain ⟨hFC1_K', hInj_K', hInj_vMap, hNoAllC, hFull2, hFull3, hSides, _, _, _, _⟩ := id hTwo
  let C'₁ : Finset (Fin K'.n) := Finset.univ.image vMap
  let F'₁ := tris₂.map (fun τ => ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n)))
  let X₁ := fc1tDualBicollarSet K' ι_K' vMap
  let N_sd : Set (Fin K'.n → ℝ) :=
    {z : Fin K'.n → ℝ | z ∈ K'.carrier ∧ ∃ u : Fin N₂, ∀ i : Fin K'.n, z i ≤ z (vMap u)}
  have hSimpConv : ∀ (s : Finset (Fin K'.n)), Convex ℝ (zhSimplexCarrier K'.n s) := by
    intro s x hx y hy a b ha hb hab
    refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hx.2.1, hy.2.1, ← add_mul, hab, one_mul]
    · intro i hi; simp [hx.2.2 i hi, hy.2.2 i hi]
  have hBaryInSimp : ∀ (s t_set : Finset (Fin K'.n)),
      s.Nonempty → s ⊆ t_set → simpBarycenter K'.n s ∈ zhSimplexCarrier K'.n t_set := by
    intro s t_set hs_ne hs_sub
    have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs_ne.card_pos
    refine ⟨fun i => ?_, ?_, ?_⟩
    · dsimp [simpBarycenter]; split_ifs
      · exact div_nonneg zero_le_one (le_of_lt hcard_pos)
      · exact le_rfl
    · dsimp [simpBarycenter]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      exact mul_one_div_cancel (ne_of_gt hcard_pos)
    · intro i hi
      have hi_s : i ∉ s := fun his => hi (hs_sub his)
      simp [simpBarycenter, hi_s]
  have hSort3 : ∀ (z : Fin K'.n → ℝ) (a b c : Fin K'.n),
      a ≠ b → a ≠ c → b ≠ c →
      ∃ x₁ x₂ x₃ : Fin K'.n,
        x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧
        ({x₁, x₂, x₃} : Finset (Fin K'.n)) = {a, b, c} ∧
        z x₃ ≤ z x₂ ∧ z x₂ ≤ z x₁ := by
    intro z a b c hab hac hbc
    rcases le_total (z a) (z b) with h_ab | h_ba
    · rcases le_total (z b) (z c) with h_bc | h_cb
      · refine ⟨c, b, a, hbc.symm, hac.symm, hab.symm, ?_, h_ab, h_bc⟩
        ext x; simp; tauto
      · rcases le_total (z a) (z c) with h_ac | h_ca
        · refine ⟨b, c, a, hbc, hab.symm, hac.symm, ?_, h_ac, h_cb⟩
          ext x; simp; tauto
        · refine ⟨b, a, c, hab.symm, hbc, hac, ?_, h_ca, h_ab⟩
          ext x; simp; tauto
    · rcases le_total (z a) (z c) with h_ac | h_ca
      · refine ⟨c, a, b, hac.symm, hbc.symm, hab, ?_, h_ba, h_ac⟩
        ext x; simp; tauto
      · rcases le_total (z b) (z c) with h_bc | h_cb
        · refine ⟨a, c, b, hac, hab, hbc.symm, ?_, h_bc, h_ca⟩
          ext x; simp; tauto
        · refine ⟨a, b, c, hab, hac, hbc, rfl, h_cb, h_ba⟩
  have hX1_eq_Nsd : X₁ = ι_K' '' N_sd := by
    ext x; constructor
    · rintro ⟨u, s₁, s₂, t, ht, hs01, hs12, hs23, z, hz_hull, rfl⟩
      refine Set.mem_image_of_mem ι_K' ?_
      have hs0_sub : ({vMap u} : Finset (Fin K'.n)) ⊆ zhTetFinset t :=
        hs01.subset.trans (hs12.subset.trans hs23.subset)
      have hs1_sub : s₁ ⊆ zhTetFinset t := hs12.subset.trans hs23.subset
      have hs2_sub : s₂ ⊆ zhTetFinset t := hs23.subset
      let M_u : Set (Fin K'.n → ℝ) := {w | ∀ i : Fin K'.n, w i ≤ w (vMap u)}
      have hConv_Mu : Convex ℝ M_u := by
        intro w₁ hw₁ w₂ hw₂ a b ha hb _ i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (hw₁ i) ha)
          (mul_le_mul_of_nonneg_left (hw₂ i) hb)
      have hBaryMu : ∀ (s : Finset (Fin K'.n)), vMap u ∈ s → simpBarycenter K'.n s ∈ M_u := by
        intro s hus i
        dsimp only [simpBarycenter]
        rw [if_pos hus]
        split_ifs
        · exact le_rfl
        · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
      have hvu_s1 : vMap u ∈ s₁ := hs01.subset (Finset.mem_singleton_self _)
      have hvu_s2 : vMap u ∈ s₂ := hs12.subset hvu_s1
      have hvu_t : vMap u ∈ zhTetFinset t := hs23.subset hvu_s2
      have hSub : convexHull ℝ ({simpBarycenter K'.n {vMap u}, simpBarycenter K'.n s₁,
          simpBarycenter K'.n s₂, simpBarycenter K'.n (zhTetFinset t)} : Set (Fin K'.n → ℝ)) ⊆
          zhSimplexCarrier K'.n (zhTetFinset t) ∩ M_u := by
        refine convexHull_min ?_ ((hSimpConv (zhTetFinset t)).inter hConv_Mu)
        rintro w (rfl | rfl | rfl | rfl)
        · exact ⟨hBaryInSimp _ _ ⟨vMap u, Finset.mem_singleton_self _⟩ hs0_sub,
            hBaryMu _ (Finset.mem_singleton_self _)⟩
        · exact ⟨hBaryInSimp _ _ ⟨vMap u, hvu_s1⟩ hs1_sub, hBaryMu _ hvu_s1⟩
        · exact ⟨hBaryInSimp _ _ ⟨vMap u, hvu_s2⟩ hs2_sub, hBaryMu _ hvu_s2⟩
        · exact ⟨hBaryInSimp _ _ ⟨vMap u, hvu_t⟩ Finset.Subset.rfl, hBaryMu _ hvu_t⟩
      obtain ⟨hz_simp, hz_Mu⟩ := hSub hz_hull
      exact ⟨⟨t, ht, hz_simp⟩, u, hz_Mu⟩
    · rintro ⟨z, ⟨⟨t, ht, hz_nn, hz_sum, hz_supp⟩, u, hz_max⟩, rfl⟩
      have hvu_mem : vMap u ∈ zhTetFinset t := by
        by_contra hnot
        have hzu0 : z (vMap u) = 0 := hz_supp (vMap u) hnot
        have hall0 : ∀ i : Fin K'.n, z i = 0 :=
          fun i => le_antisymm ((hz_max i).trans (le_of_eq hzu0)) (hz_nn i)
        have hsum0 : (∑ i : Fin K'.n, z i) = 0 := Finset.sum_eq_zero (fun i _ => hall0 i)
        linarith
      have ht_card : (zhTetFinset t).card = 4 := hFC1_K'.2.2.1 t ht
      have her_card : ((zhTetFinset t).erase (vMap u)).card = 3 := by
        rw [Finset.card_erase_of_mem hvu_mem, ht_card]
      obtain ⟨a, b, c, hab, hac, hbc, her_eq⟩ := Finset.card_eq_three.mp her_card
      obtain ⟨x₁, x₂, x₃, hx12, hx13, hx23, hset_abc, hz32, hz21⟩ := hSort3 z a b c hab hac hbc
      have hux1 : vMap u ≠ x₁ := by
        intro heq
        have : x₁ ∈ (zhTetFinset t).erase (vMap u) := by rw [her_eq, ← hset_abc]; simp
        exact (Finset.mem_erase.mp this).1 heq.symm
      have hux2 : vMap u ≠ x₂ := by
        intro heq
        have : x₂ ∈ (zhTetFinset t).erase (vMap u) := by rw [her_eq, ← hset_abc]; simp
        exact (Finset.mem_erase.mp this).1 heq.symm
      have hux3 : vMap u ≠ x₃ := by
        intro heq
        have : x₃ ∈ (zhTetFinset t).erase (vMap u) := by rw [her_eq, ← hset_abc]; simp
        exact (Finset.mem_erase.mp this).1 heq.symm
      have ht_eq : zhTetFinset t = {vMap u, x₁, x₂, x₃} := by
        rw [← Finset.insert_erase hvu_mem, her_eq, ← hset_abc]
      let s₀ : Finset (Fin K'.n) := {vMap u}
      let s₁ : Finset (Fin K'.n) := {vMap u, x₁}
      let s₂ : Finset (Fin K'.n) := {vMap u, x₁, x₂}
      let s₃ : Finset (Fin K'.n) := zhTetFinset t
      have hs0_card : s₀.card = 1 := Finset.card_singleton _
      have hs1_card : s₁.card = 2 := Finset.card_pair hux1
      have hs2_card : s₂.card = 3 := by
        change (insert (vMap u) ({x₁, x₂} : Finset (Fin K'.n))).card = 3
        rw [Finset.card_insert_of_notMem (by simp [hux1, hux2]), Finset.card_pair hx12]
      have hs3_card : s₃.card = 4 := ht_card
      have hs01 : s₀ ⊂ s₁ := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨by intro i hi; simp [s₀, s₁] at hi ⊢; exact Or.inl hi, fun h => ?_⟩
        have := congrArg Finset.card h; omega
      have hs12 : s₁ ⊂ s₂ := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨by intro i hi; simp [s₁, s₂] at hi ⊢; tauto, fun h => ?_⟩
        have := congrArg Finset.card h; omega
      have hs23 : s₂ ⊂ s₃ := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨by intro i hi; dsimp only [s₃]; rw [ht_eq]; simp [s₂] at hi ⊢; tauto, fun h => ?_⟩
        have := congrArg Finset.card h; omega
      let w4 : Fin 4 → ℝ := ![z (vMap u) - z x₁, 2 * (z x₁ - z x₂), 3 * (z x₂ - z x₃), 4 * z x₃]
      let p4 : Fin 4 → (Fin K'.n → ℝ) :=
        ![simpBarycenter K'.n s₀, simpBarycenter K'.n s₁,
          simpBarycenter K'.n s₂, simpBarycenter K'.n s₃]
      have hw4_nn : ∀ r ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ w4 r := by
        intro r _
        fin_cases r <;> dsimp [w4] <;> linarith [hz_max x₁, hz_nn x₃]
      have hsum_tet : z (vMap u) + z x₁ + z x₂ + z x₃ = 1 := by
        have h1 : ∑ i ∈ zhTetFinset t, z i = ∑ i : Fin K'.n, z i :=
          Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hz_supp i hi)
        rw [ht_eq] at h1
        rw [Finset.sum_insert (by simp [hux1, hux2, hux3]),
          Finset.sum_insert (by simp [hx12, hx13]),
          Finset.sum_insert (by simp [hx23]), Finset.sum_singleton] at h1
        linarith [h1.trans hz_sum]
      have hw4_sum : ∑ r ∈ (Finset.univ : Finset (Fin 4)), w4 r = 1 := by
        rw [Fin.sum_univ_four]; dsimp [w4]; linarith
      let H_set : Set (Fin K'.n → ℝ) :=
        {simpBarycenter K'.n s₀, simpBarycenter K'.n s₁,
         simpBarycenter K'.n s₂, simpBarycenter K'.n s₃}
      have hp4_mem : ∀ r ∈ (Finset.univ : Finset (Fin 4)), p4 r ∈ convexHull ℝ H_set := by
        intro r _
        apply subset_convexHull ℝ H_set
        fin_cases r <;> simp [p4, H_set]
      have hComb_mem : (∑ r ∈ Finset.univ, w4 r • p4 r) ∈ convexHull ℝ H_set :=
        (convex_convexHull ℝ H_set).sum_mem hw4_nn hw4_sum hp4_mem
      have hComb_eq : (∑ r ∈ Finset.univ, w4 r • p4 r) = z := by
        ext i
        rw [Fin.sum_univ_four]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        dsimp [w4, p4]
        by_cases hi_u : i = vMap u
        · rw [hi_u]
          have h0 : simpBarycenter K'.n s₀ (vMap u) = 1 := by simp [simpBarycenter, s₀]
          have h1 : simpBarycenter K'.n s₁ (vMap u) = 1 / 2 := by simp [simpBarycenter, s₁, hs1_card]
          have h2 : simpBarycenter K'.n s₂ (vMap u) = 1 / 3 := by simp [simpBarycenter, s₂, hs2_card]
          have h3 : simpBarycenter K'.n s₃ (vMap u) = 1 / 4 := by
            simp [simpBarycenter, s₃, hvu_mem, ht_card]
          rw [h0, h1, h2, h3]; ring
        · by_cases hi_1 : i = x₁
          · have h0 : simpBarycenter K'.n s₀ x₁ = 0 := by
              rw [← hi_1]; simp [simpBarycenter, s₀, hi_u]
            have h1 : simpBarycenter K'.n s₁ x₁ = 1 / 2 := by simp [simpBarycenter, s₁, hs1_card]
            have h2 : simpBarycenter K'.n s₂ x₁ = 1 / 3 := by simp [simpBarycenter, s₂, hs2_card]
            have h3 : simpBarycenter K'.n s₃ x₁ = 1 / 4 := by
              have hx1_t : x₁ ∈ s₃ := by change x₁ ∈ zhTetFinset t; rw [ht_eq]; simp
              simp [simpBarycenter, hx1_t, s₃, ht_card]
            rw [hi_1, h0, h1, h2, h3]; ring
          · by_cases hi_2 : i = x₂
            · have h0 : simpBarycenter K'.n s₀ x₂ = 0 := by
                rw [← hi_2]; simp [simpBarycenter, s₀, hi_u]
              have h1 : simpBarycenter K'.n s₁ x₂ = 0 := by
                rw [← hi_2]; simp [simpBarycenter, s₁, hi_u, hi_1]
              have h2 : simpBarycenter K'.n s₂ x₂ = 1 / 3 := by simp [simpBarycenter, s₂, hs2_card]
              have h3 : simpBarycenter K'.n s₃ x₂ = 1 / 4 := by
                have hx2_t : x₂ ∈ s₃ := by change x₂ ∈ zhTetFinset t; rw [ht_eq]; simp
                simp [simpBarycenter, hx2_t, s₃, ht_card]
              rw [hi_2, h0, h1, h2, h3]; ring
            · by_cases hi_3 : i = x₃
              · have h0 : simpBarycenter K'.n s₀ x₃ = 0 := by
                  rw [← hi_3]; simp [simpBarycenter, s₀, hi_u]
                have h1 : simpBarycenter K'.n s₁ x₃ = 0 := by
                  rw [← hi_3]; simp [simpBarycenter, s₁, hi_u, hi_1]
                have h2 : simpBarycenter K'.n s₂ x₃ = 0 := by
                  rw [← hi_3]; simp [simpBarycenter, s₂, hi_u, hi_1, hi_2]
                have h3 : simpBarycenter K'.n s₃ x₃ = 1 / 4 := by
                  have hx3_t : x₃ ∈ s₃ := by change x₃ ∈ zhTetFinset t; rw [ht_eq]; simp
                  simp [simpBarycenter, hx3_t, s₃, ht_card]
                rw [hi_3, h0, h1, h2, h3]; ring
              · have hi_not_t : i ∉ zhTetFinset t := by
                  rw [ht_eq]; simp [hi_u, hi_1, hi_2, hi_3]
                have h0 : simpBarycenter K'.n s₀ i = 0 := by simp [simpBarycenter, s₀, hi_u]
                have h1 : simpBarycenter K'.n s₁ i = 0 := by simp [simpBarycenter, s₁, hi_u, hi_1]
                have h2 : simpBarycenter K'.n s₂ i = 0 := by
                  simp [simpBarycenter, s₂, hi_u, hi_1, hi_2]
                have h3 : simpBarycenter K'.n s₃ i = 0 := by
                  simp [simpBarycenter, s₃, hi_not_t]
                rw [h0, h1, h2, h3, hz_supp i hi_not_t]; ring
      rw [hComb_eq] at hComb_mem
      exact ⟨u, s₁, s₂, t, ht, hs01, hs12, hs23, Set.mem_image_of_mem ι_K' hComb_mem⟩
  have hSurf_sub_Nsd : surf2Carrier K'.n F'₁ ⊆ N_sd := by
    rintro w ⟨f, hf, hw_nn, hw_sum, hw_supp⟩
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hf
    obtain ⟨_, ⟨t_pos, ht_pos, hf_sub, _, _⟩⟩ := hSides τ hτ
    have hw_carr : w ∈ K'.carrier :=
      ⟨t_pos, ht_pos, hw_nn, hw_sum, fun i hi => hw_supp i (fun hif => hi (hf_sub hif))⟩
    refine ⟨hw_carr, ?_⟩
    rcases le_total (w (vMap τ.1)) (w (vMap τ.2.1)) with h12 | h21
    · rcases le_total (w (vMap τ.2.1)) (w (vMap τ.2.2)) with h23 | h32
      · refine ⟨τ.2.2, fun i => ?_⟩
        by_cases hi : i ∈ ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n))
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl | rfl <;> linarith
        · rw [hw_supp i hi]; exact hw_nn _
      · refine ⟨τ.2.1, fun i => ?_⟩
        by_cases hi : i ∈ ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n))
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl | rfl <;> linarith
        · rw [hw_supp i hi]; exact hw_nn _
    · rcases le_total (w (vMap τ.1)) (w (vMap τ.2.2)) with h13 | h31
      · refine ⟨τ.2.2, fun i => ?_⟩
        by_cases hi : i ∈ ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n))
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl | rfl <;> linarith
        · rw [hw_supp i hi]; exact hw_nn _
      · refine ⟨τ.1, fun i => ?_⟩
        by_cases hi : i ∈ ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n))
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl | rfl <;> linarith
        · rw [hw_supp i hi]; exact hw_nn _
  let sumC : (Fin K'.n → ℝ) → ℝ := fun z => ∑ j ∈ C'₁, z j
  let r_C : (Fin K'.n → ℝ) → (Fin K'.n → ℝ) :=
    fun z i => if i ∈ C'₁ then z i / sumC z else 0
  have hCont_sumC : Continuous sumC := continuous_finset_sum _ (fun j _ => continuous_apply j)
  have hsumC_ge : ∀ z ∈ N_sd, (1 / 4 : ℝ) ≤ sumC z := by
    rintro z ⟨⟨t, ht, hz_nn, hz_sum, hz_supp⟩, u, hz_max⟩
    have ht_card : (zhTetFinset t).card = 4 := hFC1_K'.2.2.1 t ht
    have hsum_t : ∑ i ∈ zhTetFinset t, z i = 1 :=
      (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hz_supp i hi)).trans hz_sum
    have hle_4 : (1 : ℝ) ≤ 4 * z (vMap u) := by
      have hle : ∑ i ∈ zhTetFinset t, z i ≤ ∑ _i ∈ zhTetFinset t, z (vMap u) :=
        Finset.sum_le_sum (fun i _ => hz_max i)
      rw [hsum_t, Finset.sum_const, ht_card, nsmul_eq_mul] at hle
      norm_num at hle
      linarith
    have hzu_le : z (vMap u) ≤ sumC z :=
      Finset.single_le_sum (fun j _ => hz_nn j) (Finset.mem_image_of_mem vMap (Finset.mem_univ u))
    linarith
  have hContOn_rC : ContinuousOn r_C N_sd := by
    rw [continuousOn_pi]
    intro i
    by_cases hi : i ∈ C'₁
    · simp only [r_C, hi, ↓reduceIte]
      refine (continuous_apply i).continuousOn.div hCont_sumC.continuousOn ?_
      intro z hz; linarith [hsumC_ge z hz]
    · simp only [r_C, hi, ↓reduceIte]
      exact continuousOn_const
  have hrC_props : ∀ z ∈ N_sd,
      r_C z ∈ surf2Carrier K'.n F'₁ ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, (1 - s) • z + s • r_C z ∈ N_sd := by
    rintro z (hz_Nsd : z ∈ N_sd)
    have hsumC_pos : 0 < sumC z := by linarith [hsumC_ge z hz_Nsd]
    have hsumC_ne : sumC z ≠ 0 := ne_of_gt hsumC_pos
    rcases hz_Nsd with ⟨⟨t, ht, hz_nn, hz_sum, hz_supp⟩, u, hz_max⟩
    have hvu_mem : vMap u ∈ zhTetFinset t := by
      by_contra hnot
      have hzu0 : z (vMap u) = 0 := hz_supp (vMap u) hnot
      have hall0 : ∀ i : Fin K'.n, z i = 0 :=
        fun i => le_antisymm ((hz_max i).trans (le_of_eq hzu0)) (hz_nn i)
      have hsum0 : (∑ i : Fin K'.n, z i) = 0 := Finset.sum_eq_zero (fun i _ => hall0 i)
      linarith
    let s_C : Finset (Fin K'.n) := zhTetFinset t ∩ C'₁
    have hvu_sC : vMap u ∈ s_C :=
      Finset.mem_inter.mpr ⟨hvu_mem, Finset.mem_image_of_mem vMap (Finset.mem_univ u)⟩
    have hsC_pos : 0 < s_C.card := Finset.card_pos.mpr ⟨vMap u, hvu_sC⟩
    have ht_card : (zhTetFinset t).card = 4 := hFC1_K'.2.2.1 t ht
    have hsC_lt4 : s_C.card < 4 := by
      have hsub : s_C ⊆ zhTetFinset t := Finset.inter_subset_left
      have hle : s_C.card ≤ 4 := ht_card ▸ Finset.card_le_card hsub
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hlt
      · exfalso
        have hEq : s_C = zhTetFinset t :=
          Finset.eq_of_subset_of_card_le hsub (by rw [ht_card, heq])
        exact hNoAllC t ht (hEq ▸ Finset.inter_subset_right)
    have hex_f : ∃ f ∈ F'₁, s_C ⊆ f := by
      have hcases : s_C.card = 1 ∨ s_C.card = 2 ∨ s_C.card = 3 := by omega
      rcases hcases with hc1 | hc2 | hc3
      · have hsC_eq : s_C = {vMap u} :=
          (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hvu_sC)
            (by simp [hc1])).symm
        obtain ⟨us, _, _, hk3, hPerm⟩ := hOri2.2.2.2.2.2.2.1 u
        have h0 : 0 < us.length := by omega
        have hmem_arr : (us[0]'h0, us[1 % us.length]'(Nat.mod_lt _ h0)) ∈
            combLinkArrows tris₂ u := by
          refine hPerm.mem_iff.mpr ?_
          rw [List.mem_map]
          exact ⟨⟨0, h0⟩, List.mem_finRange _, rfl⟩
        obtain ⟨τ, hτ, hopt⟩ := List.mem_filterMap.mp hmem_arr
        have hu_in_τ : vMap u ∈ ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n)) := by
          by_cases h1 : u = τ.1
          · rw [h1]; simp
          · rw [if_neg h1] at hopt
            by_cases h2 : u = τ.2.1
            · rw [h2]; simp
            · rw [if_neg h2] at hopt
              by_cases h3 : u = τ.2.2
              · rw [h3]; simp
              · rw [if_neg h3] at hopt; cases hopt
        exact ⟨{vMap τ.1, vMap τ.2.1, vMap τ.2.2}, List.mem_map_of_mem hτ,
          hsC_eq ▸ Finset.singleton_subset_iff.mpr hu_in_τ⟩
      · obtain ⟨τ, hτ, hsub⟩ :=
          hFull2 s_C hc2 Finset.inter_subset_right ⟨t, ht, Finset.inter_subset_left⟩
        exact ⟨{vMap τ.1, vMap τ.2.1, vMap τ.2.2}, List.mem_map_of_mem hτ, hsub⟩
      · obtain ⟨τ, hτ, hsC_eq⟩ :=
          hFull3 s_C hc3 Finset.inter_subset_right ⟨t, ht, Finset.inter_subset_left⟩
        exact ⟨{vMap τ.1, vMap τ.2.1, vMap τ.2.2}, List.mem_map_of_mem hτ, hsC_eq.subset⟩
    obtain ⟨f, hf, hsC_sub_f⟩ := hex_f
    have hrC_nn : ∀ i : Fin K'.n, 0 ≤ r_C z i := by
      intro i; dsimp only [r_C]; split_ifs
      · exact div_nonneg (hz_nn i) (le_of_lt hsumC_pos)
      · exact le_rfl
    have hrC_sum : ∑ i : Fin K'.n, r_C z i = 1 := by
      dsimp only [r_C]
      rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div]
      exact div_self hsumC_ne
    have hrC_supp_sC : ∀ i : Fin K'.n, i ∉ s_C → r_C z i = 0 := by
      intro i hi
      dsimp only [r_C]
      by_cases hiC : i ∈ C'₁
      · rw [if_pos hiC]
        have hi_not_t : i ∉ zhTetFinset t := fun hit => hi (Finset.mem_inter.mpr ⟨hit, hiC⟩)
        rw [hz_supp i hi_not_t, zero_div]
      · rw [if_neg hiC]
    have hrC_surf : r_C z ∈ surf2Carrier K'.n F'₁ :=
      ⟨f, hf, hrC_nn, hrC_sum, fun i hif => hrC_supp_sC i (fun hisC => hif (hsC_sub_f hisC))⟩
    have hrC_tet : r_C z ∈ zhSimplexCarrier K'.n (zhTetFinset t) :=
      ⟨hrC_nn, hrC_sum, fun i hit => hrC_supp_sC i (fun hisC => hit (Finset.mem_inter.mp hisC).1)⟩
    refine ⟨hrC_surf, fun s ⟨hs0, hs1⟩ => ?_⟩
    have hzs_tet : (1 - s) • z + s • r_C z ∈ zhSimplexCarrier K'.n (zhTetFinset t) :=
      hSimpConv (zhTetFinset t) ⟨hz_nn, hz_sum, hz_supp⟩ hrC_tet
        (sub_nonneg.mpr hs1) hs0 (by ring)
    refine ⟨⟨t, ht, hzs_tet⟩, u, fun i => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hvu_C : vMap u ∈ C'₁ := Finset.mem_image_of_mem vMap (Finset.mem_univ u)
    have hrC_vu : r_C z (vMap u) = z (vMap u) / sumC z := if_pos hvu_C
    rw [hrC_vu]
    by_cases hiC : i ∈ C'₁
    · have hrC_i : r_C z i = z i / sumC z := if_pos hiC
      rw [hrC_i]
      have hfac_nn : 0 ≤ 1 - s + s / sumC z :=
        add_nonneg (sub_nonneg.mpr hs1) (div_nonneg hs0 (le_of_lt hsumC_pos))
      calc (1 - s) * z i + s * (z i / sumC z)
          = (1 - s + s / sumC z) * z i := by ring
        _ ≤ (1 - s + s / sumC z) * z (vMap u) := mul_le_mul_of_nonneg_left (hz_max i) hfac_nn
        _ = (1 - s) * z (vMap u) + s * (z (vMap u) / sumC z) := by ring
    · have hrC_i : r_C z i = 0 := if_neg hiC
      rw [hrC_i, mul_zero, add_zero]
      have h1 : (1 - s) * z i ≤ (1 - s) * z (vMap u) :=
        mul_le_mul_of_nonneg_left (hz_max i) (sub_nonneg.mpr hs1)
      have h2 : 0 ≤ s * (z (vMap u) / sumC z) :=
        mul_nonneg hs0 (div_nonneg (hz_nn _) (le_of_lt hsumC_pos))
      linarith
  have hComp_K' : IsCompact K'.carrier := hComp_carr K'
  have hNsd_sub_K' : N_sd ⊆ K'.carrier := fun _ hz => hz.1
  have hX1_sub_imgK' : X₁ ⊆ ι_K' '' K'.carrier := by
    rw [hX1_eq_Nsd]; exact Set.image_mono hNsd_sub_K'
  let Z' := ι_K' '' K'.carrier
  let e_K' : ↥K'.carrier ≃ ↥Z' :=
    Equiv.ofBijective
      (fun x => ⟨ι_K' x.1, Set.mem_image_of_mem ι_K' x.2⟩)
      ⟨fun x₁ x₂ h => Subtype.ext (hInj_K' x₁.2 x₂.2 (Subtype.ext_iff.mp h)),
       fun ⟨y, x, hx, hy⟩ => ⟨⟨x, hx⟩, Subtype.ext hy⟩⟩
  have hCont_ιK' : Continuous ι_K' := ι_K'.continuous_of_finiteDimensional
  have hCont_eK' : Continuous ⇑e_K' := (hCont_ιK'.comp continuous_subtype_val).subtype_mk _
  haveI : CompactSpace ↥K'.carrier := isCompact_iff_compactSpace.mp hComp_K'
  have hCont_symmK' : Continuous ⇑e_K'.symm := hCont_eK'.continuous_symm_of_equiv_compact_to_t2
  have hClamp_mem : ∀ t : ℝ, max (0 : ℝ) (min 1 t) ∈ Set.Icc (0 : ℝ) 1 :=
    fun t => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let g_sub : ℝ → ↥Z' :=
    fun t => ⟨γ (max 0 (min 1 t)), hX1_sub_imgK' (hMaps_γ (hClamp_mem t))⟩
  have hCont_gsub : Continuous g_sub :=
    (hCont_γ.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      hClamp_mem).subtype_mk _
  let γ' : ℝ → (Fin K'.n → ℝ) := fun t => (e_K'.symm (g_sub t)).1
  have hCont_γ' : ContinuousOn γ' (Set.Icc (0 : ℝ) 1) :=
    (continuous_subtype_val.comp (hCont_symmK'.comp hCont_gsub)).continuousOn
  have hLoop_γ' : γ' 0 = γ' 1 := by
    have hg01 : g_sub 0 = g_sub 1 := by
      apply Subtype.ext
      change γ (max 0 (min 1 0)) = γ (max 0 (min 1 1))
      norm_num
      exact hLoop_γ
    dsimp [γ']; rw [hg01]
  have hPush_γ' : ∀ t ∈ Set.Icc (0 : ℝ) 1, ι_K' (γ' t) = γ t := by
    intro t ht
    have h_app : (e_K' (e_K'.symm (g_sub t))).1 = (g_sub t).1 :=
      congrArg Subtype.val (e_K'.apply_symm_apply (g_sub t))
    have h_cl : max (0 : ℝ) (min 1 t) = t := by
      rw [min_eq_right ht.2, max_eq_right ht.1]
    change (e_K' (e_K'.symm (g_sub t))).1 = γ t
    rw [h_app]
    change γ (max 0 (min 1 t)) = γ t
    rw [h_cl]
  have hMaps_γ'_Nsd : Set.MapsTo γ' (Set.Icc (0 : ℝ) 1) N_sd := by
    intro t ht
    have hγt_X1 : γ t ∈ ι_K' '' N_sd := hX1_eq_Nsd ▸ hMaps_γ ht
    obtain ⟨z, hz_Nsd, hz_eq⟩ := hγt_X1
    have hγ'_K' : γ' t ∈ K'.carrier := (e_K'.symm (g_sub t)).2
    have heq : γ' t = z := hInj_K' hγ'_K' hz_Nsd.1 ((hPush_γ' t ht).trans hz_eq.symm)
    exact heq ▸ hz_Nsd
  let γ_surf : ℝ → (Fin W₁₁.n → ℝ) := fun t => ι_K' (r_C (γ' t))
  have hContOn_rC_γ' : ContinuousOn (fun t : ℝ => r_C (γ' t)) (Set.Icc (0 : ℝ) 1) :=
    hContOn_rC.comp hCont_γ' hMaps_γ'_Nsd
  have hCont_γsurf : ContinuousOn γ_surf (Set.Icc (0 : ℝ) 1) :=
    hCont_ιK'.comp_continuousOn hContOn_rC_γ'
  have hLoop_γsurf : γ_surf 0 = γ_surf 1 := by dsimp [γ_surf]; rw [hLoop_γ']
  have hMaps_γsurf : Set.MapsTo γ_surf (Set.Icc (0 : ℝ) 1) (ι_K' '' surf2Carrier K'.n F'₁) :=
    fun t ht => Set.mem_image_of_mem ι_K' (hrC_props (γ' t) (hMaps_γ'_Nsd ht)).1
  let H_ret : ℝ × ℝ → (Fin W₁₁.n → ℝ) :=
    fun st => ι_K' ((1 - st.1) • γ' st.2 + st.1 • r_C (γ' st.2))
  let sq01 : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hCont_Hret : ContinuousOn H_ret sq01 := by
    have h1 : ContinuousOn (fun st : ℝ × ℝ => (1 - st.1) • γ' st.2) sq01 :=
      (continuousOn_const.sub continuous_fst.continuousOn).smul
        (hCont_γ'.comp continuous_snd.continuousOn (fun _ hp => hp.2))
    have h2 : ContinuousOn (fun st : ℝ × ℝ => st.1 • r_C (γ' st.2)) sq01 :=
      continuous_fst.continuousOn.smul
        (hContOn_rC_γ'.comp continuous_snd.continuousOn (fun _ hp => hp.2))
    exact hCont_ιK'.comp_continuousOn (h1.add h2)
  have hMem_Hret_X1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, H_ret (s, t) ∈ X₁ := by
    intro s hs t ht
    rw [hX1_eq_Nsd]
    exact Set.mem_image_of_mem ι_K' ((hrC_props (γ' t) (hMaps_γ'_Nsd ht)).2 s hs)
  have hLoop_Hret : ∀ s ∈ Set.Icc (0 : ℝ) 1, H_ret (s, 0) = H_ret (s, 1) := by
    intro s _; dsimp [H_ret]; rw [hLoop_γ']
  have hConcat : ∀ (S : Set (Fin W₁₁.n → ℝ)) (α₁ α₂ : ℝ → (Fin W₁₁.n → ℝ))
      (H₁ : ℝ × ℝ → (Fin W₁₁.n → ℝ)),
      ContinuousOn H₁ sq01 →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, H₁ (s, t) ∈ S) →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, H₁ (s, 0) = H₁ (s, 1)) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, H₁ (0, t) = α₁ t ∧ H₁ (1, t) = α₂ t) →
      IsZHNullhomotopicLoopIn S α₂ →
      IsZHNullhomotopicLoopIn S α₁ := by
    intro S α₁ α₂ H₁ hC1 hM1 hL1 hE1 ⟨H₂, p₀, hp₀, hC2, hM2, hL2, hE2⟩
    let H_comb : ℝ × ℝ → (Fin W₁₁.n → ℝ) :=
      fun st => if st.1 ≤ (1 / 2 : ℝ) then H₁ (2 * st.1, st.2) else H₂ (2 * st.1 - 1, st.2)
    let sq_lo : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) 1
    let sq_hi : Set (ℝ × ℝ) := Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
    have hUnion_sq : sq01 = sq_lo ∪ sq_hi := by
      ext ⟨s, t⟩
      simp only [sq01, sq_lo, sq_hi, Set.mem_prod, Set.mem_union, Set.mem_Icc]
      constructor
      · rintro ⟨⟨hs0, hs1⟩, ht⟩
        rcases le_total s (1 / 2) with hle | hge
        · exact Or.inl ⟨⟨hs0, hle⟩, ht⟩
        · exact Or.inr ⟨⟨hge, hs1⟩, ht⟩
      · rintro (⟨⟨hs0, hs12⟩, ht⟩ | ⟨⟨hs12, hs1⟩, ht⟩)
        · exact ⟨⟨hs0, by linarith⟩, ht⟩
        · exact ⟨⟨by linarith, hs1⟩, ht⟩
    have hCont_comb : ContinuousOn H_comb sq01 := by
      rw [hUnion_sq]
      refine ContinuousOn.union_of_isClosed ?_ ?_
        (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc)
      · have hMap_lo : ContinuousOn (fun st : ℝ × ℝ => (2 * st.1, st.2)) sq_lo :=
          ((continuousOn_const.mul continuous_fst.continuousOn).prodMk continuous_snd.continuousOn)
        refine (hC1.comp hMap_lo ?_).congr ?_
        · rintro ⟨s, t⟩ ⟨⟨hs0, hs12⟩, ht⟩
          exact ⟨⟨by linarith, by linarith⟩, ht⟩
        · rintro ⟨s, t⟩ ⟨⟨_, hs12⟩, _⟩
          dsimp [H_comb]; rw [if_pos hs12]
      · have hMap_hi : ContinuousOn (fun st : ℝ × ℝ => (2 * st.1 - 1, st.2)) sq_hi :=
          (((continuousOn_const.mul continuous_fst.continuousOn).sub continuousOn_const).prodMk
            continuous_snd.continuousOn)
        refine (hC2.comp hMap_hi ?_).congr ?_
        · rintro ⟨s, t⟩ ⟨⟨hs12, hs1⟩, ht⟩
          exact ⟨⟨by linarith, by linarith⟩, ht⟩
        · rintro ⟨s, t⟩ ⟨⟨hs12, _⟩, ht⟩
          dsimp [H_comb]
          split_ifs with hle
          · have hs_eq : s = 1 / 2 := le_antisymm hle hs12
            subst hs_eq; norm_num
            exact (hE1 t ht).2.trans (hE2 t ht).1.symm
          · rfl
    refine ⟨H_comb, p₀, hp₀, hCont_comb, ?_, ?_, ?_⟩
    · intro s ⟨hs0, hs1⟩ t ht
      dsimp [H_comb]
      split_ifs with hle
      · exact hM1 (2 * s) ⟨by linarith, by linarith⟩ t ht
      · exact hM2 (2 * s - 1) ⟨by linarith, by linarith⟩ t ht
    · intro s ⟨hs0, hs1⟩
      dsimp [H_comb]
      split_ifs with hle
      · exact hL1 (2 * s) ⟨by linarith, by linarith⟩
      · exact hL2 (2 * s - 1) ⟨by linarith, by linarith⟩
    · intro t ht
      refine ⟨?_, ?_⟩
      · dsimp [H_comb]; norm_num; exact (hE1 t ht).1
      · dsimp [H_comb]; norm_num; exact (hE2 t ht).2
  let H_rev : ℝ × ℝ → (Fin W₁₁.n → ℝ) := fun st => H_ret (1 - st.1, st.2)
  have hCont_Hrev : ContinuousOn H_rev sq01 := by
    refine hCont_Hret.comp
      ((continuousOn_const.sub continuous_fst.continuousOn).prodMk continuous_snd.continuousOn) ?_
    rintro ⟨s, t⟩ ⟨⟨hs0, hs1⟩, ht⟩
    exact ⟨⟨by linarith, by linarith⟩, ht⟩
  have hNull_surf_W : IsZHNullhomotopicLoopIn W₁₁.carrier γ_surf := by
    refine hConcat W₁₁.carrier γ_surf γ H_rev hCont_Hrev
      (fun s ⟨hs0, hs1⟩ t ht => hX1_sub_W11 (hMem_Hret_X1 (1 - s) ⟨by linarith, by linarith⟩ t ht))
      (fun s ⟨hs0, hs1⟩ => hLoop_Hret (1 - s) ⟨by linarith, by linarith⟩)
      (fun t ht => ?_) hNull_W
    refine ⟨?_, ?_⟩
    · dsimp [H_rev, H_ret, γ_surf]; simp
    · dsimp [H_rev, H_ret]; simp [hPush_γ' t ht]
  obtain ⟨H_surf, p_surf, hp_surf, hCont_Hsurf, hMem_Hsurf, hLoop_Hsurf, hEnds_Hsurf⟩ :=
    hIncomp_surf γ_surf hCont_γsurf hLoop_γsurf hMaps_γsurf hNull_surf_W
  have hSurfImg_sub_X1 : ι_K' '' surf2Carrier K'.n F'₁ ⊆ X₁ := by
    rw [hX1_eq_Nsd]; exact Set.image_mono hSurf_sub_Nsd
  have hNull_surf_X1 : IsZHNullhomotopicLoopIn X₁ γ_surf :=
    ⟨H_surf, p_surf, hSurfImg_sub_X1 hp_surf, hCont_Hsurf,
      fun s hs t ht => hSurfImg_sub_X1 (hMem_Hsurf s hs t ht), hLoop_Hsurf, hEnds_Hsurf⟩
  refine hConcat X₁ γ γ_surf H_ret hCont_Hret hMem_Hret_X1 hLoop_Hret (fun t ht => ?_) hNull_surf_X1
  refine ⟨?_, ?_⟩
  · dsimp [H_ret]; simp [hPush_γ' t ht]
  · dsimp [H_ret, γ_surf]; simp


theorem fc1t_pushforward_and_local_sd_rel_cut : ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (K : ZHCombMan3)
      (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus_K : Finset (Fin K.n))
      (X₀ : Finset (Fin K.n))
      (σ_side : Fin K.n → ℤ)
      (W_loop : List (Fin K.n))
      (C₁ : Finset (Fin K.n))
      (tris_ori : List (CombTri C₁.card))
      (N₂ : ℕ) (tris₂ : List (CombTri N₂))
      (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin C₁.card → ℝ)),
      IsZHOrientablePLMan3 W₁₁ →
      W₁₁.bdryCarrier = ∅ →
      IsPreconnected W₁₁.carrier →
      t₀ ∈ W₁₁.tets →
      IsFC1SliceState W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop →
      IsFC1TSelectedTorus W₁₁ K ι_K X₀ σ_side W_loop C₁ tris_ori →
      IsFC1TSurfRefinement tris_ori N₂ tris₂ ι_surf →
      ∃ (K' : ZHCombMan3)
        (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (σ'_side : Fin K'.n → ℤ)
        (vMap : Fin N₂ → Fin K'.n)
        (M₁ : ZHCombMan3)
        (ι₁ : (Fin M₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (T_minus T_plus B_in₁ : Set (Fin M₁.n → ℝ))
        (f_minus₁ : Finset (Fin M₁.n)),
        let X₁ := fc1tDualBicollarSet K' ι_K' vMap
        IsFC1TTwoSidedTorusInMan3 K' ι_K' σ'_side N₂ tris₂ vMap ∧
        IsFC1CombMan3 M₁ ∧
        IsPreconnected M₁.carrier ∧
        Set.InjOn ι₁ M₁.carrier ∧
        IsCompact X₁ ∧
        Disjoint X₁ (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (3 / 8)) ∧
        Disjoint (ι₁ '' M₁.carrier) (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet (1 / 4)) ∧
        X₁ ∪ (ι₁ '' M₁.carrier) ∪ (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (1 / 4)) = W₁₁.carrier ∧
        IsClosed T_minus ∧
        IsClosed T_plus ∧
        IsClosed B_in₁ ∧
        Disjoint T_minus T_plus ∧
        Disjoint T_minus B_in₁ ∧
        Disjoint T_plus B_in₁ ∧
        M₁.bdryCarrier = T_minus ∪ T_plus ∪ B_in₁ ∧
        ι₁ '' B_in₁ = zhStdTetEmbed W₁₁.n t₀ '' wtBdryHomTet (1 / 4) ∧
        M₁.isBdryFace f_minus₁ ∧
        zhSimplexCarrier M₁.n f_minus₁ ⊆ B_in₁ ∧
        ι₁ '' zhSimplexCarrier M₁.n f_minus₁ =
          zhStdTetEmbed W₁₁.n t₀ '' convexHull ℝ
            {wtInnerTetVert 0, wtInnerTetVert 1, wtInnerTetVert 2} ∧
        (∃ A_m₁ : R3 →ᵃ[ℝ] (Fin M₁.n → ℝ),
          ∀ u ∈ convexHull ℝ {wtInnerTetVert 0, wtInnerTetVert 1, wtInnerTetVert 2},
            A_m₁ u ∈ zhSimplexCarrier M₁.n f_minus₁ ∧
            ι₁ (A_m₁ u) = zhStdTetEmbed W₁₁.n t₀ u) ∧
        X₁ ∩ (ι₁ '' M₁.carrier) = ι₁ '' (T_minus ∪ T_plus) ∧
        ι₁ '' T_minus = fc1tDualLidSet K' ι_K' σ'_side vMap false ∧
        ι₁ '' T_plus = fc1tDualLidSet K' ι_K' σ'_side vMap true ∧
        (∀ γ : ℝ → (Fin W₁₁.n → ℝ),
          ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
          γ 0 = γ 1 →
          Set.MapsTo γ (Set.Icc (0 : ℝ) 1) X₁ →
          IsZHNullhomotopicLoopIn W₁₁.carrier γ →
          IsZHNullhomotopicLoopIn X₁ γ) :=
by
  classical
  intro W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop C₁ tris_ori N₂ tris₂ ι_surf
    _hMan_W11 _hBdry_W11 _hPre_W11 ht0 hState hSel hRef
  obtain ⟨_, hPre_K, hInj_K, hImg_K_carr, hImg_K_bdry, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hW_len, hW_steps, _⟩ := id hState
  obtain ⟨_, hC1_sub_X0, _, _, _, hOri1, hNodup1, _, _, _, _, _, _, hWalkC1, hIncomp_F1⟩ := id hSel
  have hOri2 : IsClosedOriSurf2 N₂ tris₂ := hRef.1
  have hNodup2 : (tris₂.map dTriFinset).Nodup := hRef.2.1
  have hPatch : IsFC1TSurfPatchSpec tris_ori N₂ tris₂ ι_surf :=
    fc1tp_surf_refinement_patch_disk_and_bdry C₁.card tris_ori N₂ tris₂ ι_surf
      hOri1 hNodup1 hRef
  obtain ⟨K', ι_K', σ'_side, vMap, emb_out, hPush⟩ :=
    fc1tp_zero_bary_pushforward_man3 W₁₁ t₀ K ι_K f_minus_K X₀ σ_side W_loop
      C₁ tris_ori N₂ tris₂ ι_surf hState hSel hRef hPatch
  obtain ⟨hTwoSided, hImg_K'_carr, hImg_K'_bdry, hImg_F'1, hStarDisj38,
    ⟨f_minus_K', hf_K'_bdry, _, hf_K'_img, A_mK', hA_mK'⟩, _, _, _⟩ := id hPush
  obtain ⟨hFC1_K', _, _, hNoSubC'1, _, _, _, hStarNoBdry, _, _, _⟩ := id hTwoSided
  obtain ⟨K_sd, ι_sd, sOf, hSd⟩ :=
    fc1tp_local_sd_rel_subdiv K' (Finset.univ.image vMap) hFC1_K' hNoSubC'1 hStarNoBdry
  obtain ⟨_, _, _, _, hsOf_bary, _, _, _, _, _, _⟩ := id hSd
  obtain ⟨M₁, ι₁, T_minus, T_plus, B_in₁, r_cut, hCutGeom, hr_cut_eval, hBdryMap⟩ :=
    fc1tp_dual_bicollar_cut_man3 W₁₁.n K' ι_K' σ'_side N₂ tris₂ vMap
      K_sd ι_sd sOf hOri2 hNodup2 hTwoSided hSd
  obtain ⟨hFC1_M1, hInj_ι1, hComp_X1, hUnion_K',
    hCl_Tm, hCl_Tp, hCl_Bin1, hDisj_TmTp, hDisj_TmBin, hDisj_TpBin,
    hBdry_M1, hImg_Bin1_K', hInter_X1M1, hTm_eq, hTp_eq, _, _⟩ := id hCutGeom

  
  obtain ⟨f_minus₁, hf_minus1_bdry, hf_minus1_sub, hVertLift, _, hf_minus1_img_K'⟩ :=
    hBdryMap f_minus_K' hf_K'_bdry
  have hf_minus1_img :
      ι₁ '' zhSimplexCarrier M₁.n f_minus₁ =
        zhStdTetEmbed W₁₁.n t₀ '' convexHull ℝ
          {wtInnerTetVert 0, wtInnerTetVert 1, wtInnerTetVert 2} :=
    hf_minus1_img_K'.trans hf_K'_img
  let m_of : {v : Fin K'.n // v ∈ f_minus_K'} → Fin M₁.n :=
    fun x => r_cut (Classical.choose (hVertLift x.1 x.2))
  have hm_of_mem : ∀ x : {v : Fin K'.n // v ∈ f_minus_K'}, m_of x ∈ f_minus₁ :=
    fun x => (Classical.choose_spec (hVertLift x.1 x.2)).2
  have hm_of_eval : ∀ x : {v : Fin K'.n // v ∈ f_minus_K'},
      ι₁ (Pi.single (m_of x) 1) = ι_K' (Pi.single x.1 1) := by
    intro x
    let q_x := Classical.choose (hVertLift x.1 x.2)
    have hq_spec : sOf q_x.1 = {x.1} := (Classical.choose_spec (hVertLift x.1 x.2)).1
    have h1 : ι₁ (Pi.single (m_of x) 1) = ι_K' (ι_sd (Pi.single q_x.1 1)) := hr_cut_eval q_x
    have h2 : ι_sd (Pi.single q_x.1 1) = simpBarycenter K'.n (sOf q_x.1) := (hsOf_bary q_x.1).2.2
    have h3 : simpBarycenter K'.n ({x.1} : Finset (Fin K'.n)) = Pi.single x.1 1 := by
      ext i
      simp [simpBarycenter, Pi.single_apply]
    rw [h1, h2, hq_spec, h3]
  let e_M1 : Fin M₁.n → (Fin M₁.n → ℝ) := fun j => Pi.single j (1 : ℝ)
  let L_lift : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin M₁.n → ℝ) :=
    { toFun := fun w => ∑ x : {v : Fin K'.n // v ∈ f_minus_K'}, w x.1 • e_M1 (m_of x)
      map_add' := fun w₁ w₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c w => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }
  have hL_lift_props : ∀ w ∈ zhSimplexCarrier K'.n f_minus_K',
      L_lift w ∈ zhSimplexCarrier M₁.n f_minus₁ ∧ ι₁ (L_lift w) = ι_K' w := by
    intro w hw
    rcases hw with ⟨hw_nn, hw_sum, hw_supp⟩
    have hw_sub_sum : ∑ x : {v : Fin K'.n // v ∈ f_minus_K'}, w x.1 = 1 := by
      have h_att : ∑ x : {v : Fin K'.n // v ∈ f_minus_K'}, w x.1 = ∑ v ∈ f_minus_K', w v := by
        simpa using (Finset.sum_attach f_minus_K' w)
      rw [h_att, ← hw_sum]
      exact Finset.sum_subset (Finset.subset_univ f_minus_K') (fun v _ hv => hw_supp v hv)
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro j
      change 0 ≤ (∑ x : {v : Fin K'.n // v ∈ f_minus_K'}, w x.1 • e_M1 (m_of x)) j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_nonneg (fun x _ => mul_nonneg (hw_nn x.1) ?_)
      dsimp [e_M1]
      by_cases hj : j = m_of x <;> simp [Pi.single_apply, hj]
    · change (∑ j : Fin M₁.n, (∑ x : {v : Fin K'.n // v ∈ f_minus_K'}, w x.1 • e_M1 (m_of x)) j) = 1
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      have h_inner : ∀ x : {v : Fin K'.n // v ∈ f_minus_K'},
          (∑ j : Fin M₁.n, w x.1 * e_M1 (m_of x) j) = w x.1 := by
        intro x
        rw [← Finset.mul_sum]
        have hs1 : (∑ j : Fin M₁.n, e_M1 (m_of x) j) = 1 := by
          rw [Finset.sum_eq_single (m_of x)]
          · simp [e_M1]
          · intro b _ hb; simp [e_M1, Pi.single_apply, hb]
          · intro h_abs; exact False.elim (h_abs (Finset.mem_univ _))
        rw [hs1, mul_one]
      simp_rw [h_inner]
      exact hw_sub_sum
    · intro j hj_not
      change (∑ x : {v : Fin K'.n // v ∈ f_minus_K'}, w x.1 • e_M1 (m_of x)) j = 0
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero (fun x _ => ?_)
      have hne : j ≠ m_of x := fun heq => hj_not (heq ▸ hm_of_mem x)
      simp [e_M1, Pi.single_apply, hne]
    · change ι₁ (∑ x : {v : Fin K'.n // v ∈ f_minus_K'}, w x.1 • e_M1 (m_of x)) = ι_K' w
      rw [map_sum]
      simp_rw [map_smul]
      have hm_eval' : ∀ x : {v : Fin K'.n // v ∈ f_minus_K'},
          ι₁ (e_M1 (m_of x)) = ι_K' (Pi.single x.1 1) := hm_of_eval
      simp_rw [hm_eval', ← map_smul, ← map_sum]
      congr 1
      ext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      by_cases hi : i ∈ f_minus_K'
      · rw [Finset.sum_eq_single (⟨i, hi⟩ : {v : Fin K'.n // v ∈ f_minus_K'})]
        · simp
        · intro b _ hb
          have hne : i ≠ b.1 := fun h => hb (Subtype.ext h.symm)
          simp [hne]
        · intro h_abs
          exact False.elim (h_abs (Finset.mem_univ _))
      · rw [hw_supp i hi]
        refine Finset.sum_eq_zero (fun b _ => ?_)
        have hne : i ≠ b.1 := fun h => hi (h ▸ b.2)
        simp [hne]
  have hAm1 : ∃ A_m₁ : R3 →ᵃ[ℝ] (Fin M₁.n → ℝ),
      ∀ u ∈ convexHull ℝ {wtInnerTetVert 0, wtInnerTetVert 1, wtInnerTetVert 2},
        A_m₁ u ∈ zhSimplexCarrier M₁.n f_minus₁ ∧
        ι₁ (A_m₁ u) = zhStdTetEmbed W₁₁.n t₀ u := by
    refine ⟨L_lift.toAffineMap.comp A_mK', fun u hu => ?_⟩
    obtain ⟨hu_mem, hu_eq⟩ := hA_mK' u hu
    obtain ⟨hL_mem, hL_eq⟩ := hL_lift_props (A_mK' u) hu_mem
    exact ⟨hL_mem, hL_eq.trans hu_eq⟩

  
  let X₁ : Set (Fin W₁₁.n → ℝ) := fc1tDualBicollarSet K' ι_K' vMap
  have hSimpConv : ∀ (n : ℕ) (s : Finset (Fin n)), Convex ℝ (zhSimplexCarrier n s) := by
    intro n s x hx y hy a b ha hb hab
    refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hx.2.1, hy.2.1, ← add_mul, hab, one_mul]
    · intro i hi
      simp [hx.2.2 i hi, hy.2.2 i hi]
  have hBaryInSimp : ∀ (n : ℕ) (s t_set : Finset (Fin n)),
      s.Nonempty → s ⊆ t_set → simpBarycenter n s ∈ zhSimplexCarrier n t_set := by
    intro n s t_set hs_ne hs_sub
    have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs_ne.card_pos
    refine ⟨fun i => ?_, ?_, ?_⟩
    · dsimp [simpBarycenter]
      split_ifs
      · exact div_nonneg zero_le_one (le_of_lt hcard_pos)
      · exact le_rfl
    · dsimp [simpBarycenter]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      exact mul_one_div_cancel (ne_of_gt hcard_pos)
    · intro i hi
      have hi_s : i ∉ s := fun his => hi (hs_sub his)
      simp [simpBarycenter, hi_s]
  have hDisj_X1 : Disjoint X₁ (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (3 / 8)) := by
    rw [Set.disjoint_left]
    rintro x ⟨u, s₁, s₂, t', ht', hs01, hs12, hs23, hx_hull⟩ hx_tet
    have hs0_sub : ({vMap u} : Finset (Fin K'.n)) ⊆ zhTetFinset t' :=
      hs01.subset.trans (hs12.subset.trans hs23.subset)
    have hs1_sub : s₁ ⊆ zhTetFinset t' := hs12.subset.trans hs23.subset
    have hs2_sub : s₂ ⊆ zhTetFinset t' := hs23.subset
    have hs1_ne : s₁.Nonempty := ⟨vMap u, hs01.subset (Finset.mem_singleton_self _)⟩
    have hs2_ne : s₂.Nonempty := hs1_ne.mono hs12.subset
    have ht'_ne : (zhTetFinset t').Nonempty := hs2_ne.mono hs23.subset
    have hSubSimp :
        convexHull ℝ ({simpBarycenter K'.n {vMap u}, simpBarycenter K'.n s₁,
          simpBarycenter K'.n s₂, simpBarycenter K'.n (zhTetFinset t')} : Set (Fin K'.n → ℝ)) ⊆
          zhSimplexCarrier K'.n (zhTetFinset t') := by
      refine convexHull_min ?_ (hSimpConv K'.n (zhTetFinset t'))
      rintro z (rfl | rfl | rfl | rfl)
      · exact hBaryInSimp K'.n {vMap u} (zhTetFinset t') (Finset.singleton_nonempty _) hs0_sub
      · exact hBaryInSimp K'.n s₁ (zhTetFinset t') hs1_ne hs1_sub
      · exact hBaryInSimp K'.n s₂ (zhTetFinset t') hs2_ne hs2_sub
      · exact hBaryInSimp K'.n (zhTetFinset t') (zhTetFinset t') ht'_ne Finset.Subset.rfl
    have hx_simp : x ∈ ι_K' '' zhSimplexCarrier K'.n (zhTetFinset t') :=
      Set.image_mono hSubSimp hx_hull
    have hInter_ne : (zhTetFinset t' ∩ Finset.univ.image vMap).Nonempty :=
      ⟨vMap u, Finset.mem_inter.mpr ⟨hs0_sub (Finset.mem_singleton_self _),
        Finset.mem_image_of_mem vMap (Finset.mem_univ u)⟩⟩
    exact Set.disjoint_left.mp (hStarDisj38 t' ht' hInter_ne) hx_simp hx_tet
  have hUnion_diff :
      X₁ ∪ (ι₁ '' M₁.carrier) =
        W₁₁.carrier \ (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet (1 / 4)) :=
    hUnion_K'.trans (hImg_K'_carr.trans hImg_K_carr)
  have hX1_sub_W11 : X₁ ⊆ W₁₁.carrier := by
    intro x hx
    have hx_u : x ∈ X₁ ∪ (ι₁ '' M₁.carrier) := Or.inl hx
    rw [hUnion_diff] at hx_u
    exact hx_u.1
  have hDisj_M1 : Disjoint (ι₁ '' M₁.carrier) (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet (1 / 4)) := by
    rw [Set.disjoint_left]
    intro x hx hx_open
    have hx_u : x ∈ X₁ ∪ (ι₁ '' M₁.carrier) := Or.inr hx
    rw [hUnion_diff] at hx_u
    exact hx_u.2 hx_open
  have hOpenSubClosed14 : wtOpenHomTet (1 / 4) ⊆ wtClosedHomTet (1 / 4) := by
    rintro u ⟨v, ⟨hv0, hv1, hv2, hv_sum⟩, rfl⟩
    exact ⟨v, ⟨le_of_lt hv0, le_of_lt hv1, le_of_lt hv2, le_of_lt hv_sum⟩, rfl⟩
  have hClosedSubStd14 : wtClosedHomTet (1 / 4) ⊆ stdTetSet3 := by
    rintro u ⟨v, ⟨hv0, hv1, hv2, hv_sum⟩, rfl⟩
    have hb0 : wtBary3 0 = 1 / 4 := rfl
    have hb1 : wtBary3 1 = 1 / 4 := rfl
    have hb2 : wtBary3 2 = 1 / 4 := rfl
    have hu0 : ((1 - (1 / 4 : ℝ)) • wtBary3 + (1 / 4 : ℝ) • v) 0 =
        (3 / 4 : ℝ) * wtBary3 0 + (1 / 4 : ℝ) * v 0 := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hu1 : ((1 - (1 / 4 : ℝ)) • wtBary3 + (1 / 4 : ℝ) • v) 1 =
        (3 / 4 : ℝ) * wtBary3 1 + (1 / 4 : ℝ) * v 1 := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hu2 : ((1 - (1 / 4 : ℝ)) • wtBary3 + (1 / 4 : ℝ) • v) 2 =
        (3 / 4 : ℝ) * wtBary3 2 + (1 / 4 : ℝ) * v 2 := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hu0, hb0]; linarith
    · rw [hu1, hb1]; linarith
    · rw [hu2, hb2]; linarith
    · rw [hu0, hu1, hu2, hb0, hb1, hb2]; linarith
  have hStdInW11 : zhStdTetEmbed W₁₁.n t₀ '' stdTetSet3 ⊆ W₁₁.carrier := by
    rintro w ⟨u, ⟨hu0, hu1, hu2, hu_sum⟩, rfl⟩
    let e_W : Fin W₁₁.n → (Fin W₁₁.n → ℝ) := fun v => Pi.single v (1 : ℝ)
    have hEmb : zhStdTetEmbed W₁₁.n t₀ u =
        (1 - u 0 - u 1 - u 2) • e_W t₀.1 +
        u 0 • e_W t₀.2.1 +
        u 1 • e_W t₀.2.2.1 +
        u 2 • e_W t₀.2.2.2 := rfl
    have hSumSingle : ∀ v : Fin W₁₁.n, (∑ x : Fin W₁₁.n, e_W v x) = 1 := by
      intro v
      rw [Finset.sum_eq_single v]
      · simp [e_W]
      · intro b _ hb; simp [e_W, Pi.single_apply, hb]
      · intro h_abs; exact False.elim (h_abs (Finset.mem_univ _))
    refine ⟨t₀, ht0, ?_, ?_, ?_⟩
    · intro i
      rw [hEmb]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hp : ∀ v : Fin W₁₁.n, (0 : ℝ) ≤ e_W v i := by
        intro v; dsimp [e_W]; by_cases hv : i = v <;> simp [Pi.single_apply, hv]
      have h0 : 0 ≤ 1 - u 0 - u 1 - u 2 := by linarith
      exact add_nonneg
        (add_nonneg
          (add_nonneg (mul_nonneg h0 (hp t₀.1)) (mul_nonneg hu0 (hp t₀.2.1)))
          (mul_nonneg hu1 (hp t₀.2.2.1)))
        (mul_nonneg hu2 (hp t₀.2.2.2))
    · rw [hEmb]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hSumSingle, mul_one]
      ring
    · intro i hi
      have hn1 : i ≠ t₀.1 := fun h => hi (by simp [zhTetFinset, h])
      have hn2 : i ≠ t₀.2.1 := fun h => hi (by simp [zhTetFinset, h])
      have hn3 : i ≠ t₀.2.2.1 := fun h => hi (by simp [zhTetFinset, h])
      have hn4 : i ≠ t₀.2.2.2 := fun h => hi (by simp [zhTetFinset, h])
      rw [hEmb]
      simp [e_W, Pi.single_apply, hn1, hn2, hn3, hn4]
  have hUnion_W11 :
      X₁ ∪ (ι₁ '' M₁.carrier) ∪ (zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (1 / 4)) =
        W₁₁.carrier := by
    rw [hUnion_diff]
    have hOpenImgSub :
        zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet (1 / 4) ⊆
          zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (1 / 4) :=
      Set.image_mono hOpenSubClosed14
    have hClosedImgSub :
        zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (1 / 4) ⊆ W₁₁.carrier :=
      (Set.image_mono hClosedSubStd14).trans hStdInW11
    ext x
    constructor
    · rintro (hx | hx)
      · exact hx.1
      · exact hClosedImgSub hx
    · intro hx
      by_cases hx_cl : x ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet (1 / 4)
      · exact Or.inr hx_cl
      · exact Or.inl ⟨hx, fun hx_op => hx_cl (hOpenImgSub hx_op)⟩
  have hImg_Bin1 : ι₁ '' B_in₁ = zhStdTetEmbed W₁₁.n t₀ '' wtBdryHomTet (1 / 4) :=
    hImg_Bin1_K'.trans (hImg_K'_bdry.trans hImg_K_bdry)

  
  let F₁ := (fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C₁))
  let F'₁ := tris₂.map (fun τ => ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n)))
  let S₁ : Set (Fin K.n → ℝ) := surf2Carrier K.n F₁
  have hS1_sub_K : S₁ ⊆ K.carrier := by
    rintro w ⟨f, hf, hw⟩
    have hf_surf : f ∈ fc1SurfTris K X₀ := (List.mem_filter.mp hf).1
    have hf_ex : ∃ t ∈ K.tets, f ⊆ zhTetFinset t :=
      of_decide_eq_true (List.mem_filter.mp hf_surf).2
    obtain ⟨t, ht, hf_sub⟩ := hf_ex
    exact ⟨t, ht, hw.1, hw.2.1, fun i hi => hw.2.2 i (fun hif => hi (hf_sub hif))⟩
  have hInj_S1 : Set.InjOn ι_K S₁ := hInj_K.mono hS1_sub_K
  have hComp_S1 : IsCompact S₁ := by
    let boxK : Set (Fin K.n → ℝ) := Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1)
    have hComp_box : IsCompact boxK := isCompact_univ_pi (fun _ => isCompact_Icc)
    have hComp_simp : ∀ f : Finset (Fin K.n), IsCompact (simplexCarrier K.n f) := by
      intro f
      have hCl_f : IsClosed (simplexCarrier K.n f) := by
        have hEq : simplexCarrier K.n f =
            ((⋂ i : Fin K.n, {w : Fin K.n → ℝ | 0 ≤ w i}) ∩ {w | ∑ i : Fin K.n, w i = 1}) ∩
            (⋂ i : Fin K.n, {w : Fin K.n → ℝ | i ∉ f → w i = 0}) := by
          ext w
          simp only [simplexCarrier, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, and_assoc]
        rw [hEq]
        refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
          (isClosed_eq (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const)).inter
          (isClosed_iInter fun i => ?_)
        by_cases hi : i ∉ f
        · have hSetEq : {w : Fin K.n → ℝ | i ∉ f → w i = 0} = {w : Fin K.n → ℝ | w i = 0} := by
            ext w; simp [hi]
          rw [hSetEq]
          exact isClosed_eq (continuous_apply i) continuous_const
        · have hSetEq : {w : Fin K.n → ℝ | i ∉ f → w i = 0} = Set.univ := by
            ext w; simp [hi]
          rw [hSetEq]
          exact isClosed_univ
      refine IsCompact.of_isClosed_subset hComp_box hCl_f ?_
      intro w hw i _
      refine ⟨hw.1 i, ?_⟩
      rw [← hw.2.1]
      exact Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
    have hEq_S1 : S₁ = ⋃ f ∈ ({f | f ∈ F₁} : Set (Finset (Fin K.n))), simplexCarrier K.n f := by
      ext w
      simp [S₁, surf2Carrier]
    rw [hEq_S1]
    exact F₁.finite_toSet.isCompact_biUnion (fun f _ => hComp_simp f)
  have hIncomp_F'1 : ∀ γ₀ : ℝ → (Fin W₁₁.n → ℝ),
      ContinuousOn γ₀ (Set.Icc (0 : ℝ) 1) →
      γ₀ 0 = γ₀ 1 →
      Set.MapsTo γ₀ (Set.Icc (0 : ℝ) 1) (ι_K' '' surf2Carrier K'.n F'₁) →
      IsZHNullhomotopicLoopIn W₁₁.carrier γ₀ →
      IsZHNullhomotopicLoopIn (ι_K' '' surf2Carrier K'.n F'₁) γ₀ := by
    intro γ₀ hCont₀ hLoop₀ hMaps₀ hNull₀
    have hMaps_S1 : Set.MapsTo γ₀ (Set.Icc (0 : ℝ) 1) (ι_K '' S₁) := by
      intro t ht
      rw [← hImg_F'1]
      exact hMaps₀ ht
    let f_res : S₁ → (ι_K '' S₁) := fun x => ⟨ι_K x.1, Set.mem_image_of_mem ι_K x.2⟩
    have hf_bij : Function.Bijective f_res :=
      ⟨fun x₁ x₂ h => Subtype.ext (hInj_S1 x₁.2 x₂.2 (Subtype.ext_iff.mp h)),
       fun ⟨y, x, hx, hy⟩ => ⟨⟨x, hx⟩, Subtype.ext hy⟩⟩
    let e_S1 : S₁ ≃ (ι_K '' S₁) := Equiv.ofBijective f_res hf_bij
    have hCont_e : Continuous e_S1 :=
      (ι_K.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _
    haveI : CompactSpace S₁ := isCompact_iff_compactSpace.mp hComp_S1
    have hCont_symm : Continuous e_S1.symm := hCont_e.continuous_symm_of_equiv_compact_to_t2
    have hClamp_mem : ∀ t : ℝ, max (0 : ℝ) (min 1 t) ∈ Set.Icc (0 : ℝ) 1 :=
      fun t => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    let g_sub : ℝ → (ι_K '' S₁) := fun t => ⟨γ₀ (max 0 (min 1 t)), hMaps_S1 (hClamp_mem t)⟩
    have hCont_gsub : Continuous g_sub :=
      (hCont₀.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
        hClamp_mem).subtype_mk _
    let γ_K : ℝ → (Fin K.n → ℝ) := fun t => (e_S1.symm (g_sub t)).1
    have hCont_γK : ContinuousOn γ_K (Set.Icc (0 : ℝ) 1) :=
      (continuous_subtype_val.comp (hCont_symm.comp hCont_gsub)).continuousOn
    have hLoop_γK : γ_K 0 = γ_K 1 := by
      have hg01 : g_sub 0 = g_sub 1 := by
        apply Subtype.ext
        change γ₀ (max 0 (min 1 0)) = γ₀ (max 0 (min 1 1))
        norm_num
        exact hLoop₀
      dsimp [γ_K]
      rw [hg01]
    have hMaps_γK : Set.MapsTo γ_K (Set.Icc (0 : ℝ) 1) S₁ :=
      fun t _ => (e_S1.symm (g_sub t)).2
    have hPush_γK : ∀ t ∈ Set.Icc (0 : ℝ) 1, ι_K (γ_K t) = γ₀ t := by
      intro t ht
      have h_app : (e_S1 (e_S1.symm (g_sub t))).1 = (g_sub t).1 :=
        congrArg Subtype.val (e_S1.apply_symm_apply (g_sub t))
      have h_cl : max (0 : ℝ) (min 1 t) = t := by
        rw [min_eq_right ht.2, max_eq_right ht.1]
      change (e_S1 (e_S1.symm (g_sub t))).1 = γ₀ t
      rw [h_app]
      change γ₀ (max 0 (min 1 t)) = γ₀ t
      rw [h_cl]
    have hNull_push : IsZHNullhomotopicLoopIn W₁₁.carrier (ι_K ∘ γ_K) := by
      rcases hNull₀ with ⟨H₀, p₀, hp₀, hCont_H0, hMem_H0, hLoop_H0, hEnds_H0⟩
      refine ⟨H₀, p₀, hp₀, hCont_H0, hMem_H0, hLoop_H0, fun t ht => ?_⟩
      obtain ⟨h0, h1⟩ := hEnds_H0 t ht
      exact ⟨h0.trans (hPush_γK t ht).symm, h1⟩
    obtain ⟨H_K, p_K, hp_K, hCont_HK, hMem_HK, hLoop_HK, hEnds_HK⟩ :=
      hIncomp_F1 γ_K hCont_γK hLoop_γK hMaps_γK hNull_push
    rw [hImg_F'1]
    refine ⟨fun st => ι_K (H_K st), ι_K p_K, Set.mem_image_of_mem ι_K hp_K,
      ι_K.continuous_of_finiteDimensional.comp_continuousOn hCont_HK,
      fun s hs t ht => Set.mem_image_of_mem ι_K (hMem_HK s hs t ht),
      fun s hs => congrArg ι_K (hLoop_HK s hs),
      fun t ht => ?_⟩
    obtain ⟨h0, h1⟩ := hEnds_HK t ht
    exact ⟨(congrArg ι_K h0).trans (hPush_γK t ht), congrArg ι_K h1⟩
  have hW_no_adj : ∀ k : Fin W_loop.length,
      ¬ (W_loop[k.val]'k.isLt ∈ X₀ ∧
         W_loop[(k.val + 1) % W_loop.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) ∈ X₀) :=
    fun k => (hW_steps k).2
  obtain ⟨hPre_M1, hX1_incomp⟩ :=
    fc1tp_lids_preconn_and_bicollar_incomp W₁₁ t₀ K ι_K X₀ C₁ σ_side W_loop
      N₂ tris₂ K' ι_K' σ'_side vMap emb_out M₁ ι₁ T_minus T_plus B_in₁
      hOri2 hNodup2 hPre_K hW_len hW_no_adj hC1_sub_X0 hWalkC1
      hPush hCutGeom hX1_sub_W11 hIncomp_F'1
  exact ⟨K', ι_K', σ'_side, vMap, M₁, ι₁, T_minus, T_plus, B_in₁, f_minus₁,
    hTwoSided, hFC1_M1, hPre_M1, hInj_ι1, hComp_X1, hDisj_X1, hDisj_M1, hUnion_W11,
    hCl_Tm, hCl_Tp, hCl_Bin1, hDisj_TmTp, hDisj_TmBin, hDisj_TpBin, hBdry_M1,
    hImg_Bin1, hf_minus1_bdry, hf_minus1_sub, hf_minus1_img, hAm1, hInter_X1M1,
    hTm_eq, hTp_eq, hX1_incomp⟩


theorem fc1cl_edge_link_chain_exists_and_unique : ∀ {n_amb : ℕ} (K' : ZHCombMan3)
    (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin n_amb → ℝ))
    (σ'_side : Fin K'.n → ℤ)
    (N₂ : ℕ) (tris₂ : List (CombTri N₂))
    (vMap : Fin N₂ → Fin K'.n),
    IsFC1TTwoSidedTorusInMan3 K' ι_K' σ'_side N₂ tris₂ vMap →
    IsClosedOriSurf2 N₂ tris₂ →
    (tris₂.map dTriFinset).Nodup →
    ∀ u v : Fin N₂, (u, v) ∈ combDirEdges tris₂ → ∀ b : Bool,
      (∃ tChain wChain, IsFC1CEdgeLinkChain K' σ'_side N₂ tris₂ vMap u v b tChain wChain) ∧
      (∀ t₁ w₁ t₂ w₂,
        IsFC1CEdgeLinkChain K' σ'_side N₂ tris₂ vMap u v b t₁ w₁ →
        IsFC1CEdgeLinkChain K' σ'_side N₂ tris₂ vMap u v b t₂ w₂ →
        t₁ = t₂ ∧ w₁ = w₂) :=
by
  classical
  intro n_amb K' ι_K' σ'_side N₂ tris₂ vMap hTwoSided hOri hNodup u v huv b
  rcases hTwoSided with ⟨hMan, _hInj_ι, hInj_vMap, _hNoSub4, _hFullEdge, hFullFace,
    hSeed, hIntC, hSigZero, hSigPM, hNoStrad⟩
  rcases hMan with ⟨_hTetsNe, hTetsMapNd, hTetCard4, hVertInTet, hFaceMult, _hOriCancel, hVertLinks⟩
  rcases hOri with ⟨_hN2Pos, _hTrisNe, _hTrisNd, hTriDist, hDirEdgesNd, hDirEdgesSymm, _hLinkPerm, _hSurfConn⟩
  let sgn : ℤ := if b then 1 else -1
  let sgn_opp : ℤ := if b then -1 else 1
  let C'₁ : Finset (Fin K'.n) := Finset.univ.image vMap
  have hsgn_ne_zero : sgn ≠ 0 := by dsimp [sgn]; cases b <;> decide
  have hsgn_opp_ne_zero : sgn_opp ≠ 0 := by dsimp [sgn_opp]; cases b <;> decide
  have hsgn_ne_opp : sgn ≠ sgn_opp := by dsimp [sgn, sgn_opp]; cases b <;> decide

  
  have hCard3 : ∀ {α : Type} [DecidableEq α] {x y z : α},
      x ≠ y → x ≠ z → y ≠ z → ({x, y, z} : Finset α).card = 3 := by
    intro α _ x y z hxy hxz hyz
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]

  have hNodupMapInj : ∀ {α β : Type} (f : α → β) {L : List α},
      (L.map f).Nodup → ∀ {x y : α}, x ∈ L → y ∈ L → f x = f y → x = y := by
    intro α β f L hnd
    induction L with
    | nil => intro x _ hx; cases hx
    | cons hd tl ih =>
      rw [List.map_cons, List.nodup_cons] at hnd
      intro x y hx hy hfeq
      rcases List.mem_cons.mp hx with rfl | hxtl <;> rcases List.mem_cons.mp hy with rfl | hytl
      · rfl
      · exfalso; exact hnd.1 (hfeq ▸ List.mem_map_of_mem hytl)
      · exfalso; exact hnd.1 (hfeq.symm ▸ List.mem_map_of_mem hxtl)
      · exact ih hnd.2 hxtl hytl hfeq

  have hNodupLen2Mem : ∀ {α : Type} [DecidableEq α] {L : List α} {a c x : α},
      L.Nodup → L.length ≤ 2 → a ∈ L → c ∈ L → a ≠ c → x ∈ L → x = a ∨ x = c := by
    intro α _ L a c x hnd hlen ha hc hac hx
    by_contra hnot
    rcases not_or.mp hnot with ⟨hxa, hxc⟩
    have hsub : ({x, a, c} : Finset α) ⊆ L.toFinset := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [List.mem_toFinset]
      rcases hz with rfl | rfl | rfl <;> assumption
    have hle := Finset.card_le_card hsub
    rw [hCard3 hxa hxc hac, List.toFinset_card_of_nodup hnd] at hle
    omega

  have hNodupLen2Pigeon : ∀ {α : Type} [DecidableEq α] {L : List α} {a b₁ b₂ : α},
      L.Nodup → L.length ≤ 2 → a ∈ L → b₁ ∈ L → b₂ ∈ L → b₁ ≠ a → b₂ ≠ a → b₁ = b₂ := by
    intro α _ L a b₁ b₂ hnd hlen ha hb₁ hb₂ hb₁a hb₂a
    rcases hNodupLen2Mem hnd hlen ha hb₁ hb₁a.symm hb₂ with rfl | rfl
    · exact False.elim (hb₂a rfl)
    · rfl

  
  have hDirUniq : ∀ {L : List (CombTri N₂)}, (combDirEdges L).Nodup →
      ∀ {τ₁ τ₂ : CombTri N₂} {p : Fin N₂ × Fin N₂},
        τ₁ ∈ L → τ₂ ∈ L →
        p ∈ [(τ₁.1, τ₁.2.1), (τ₁.2.1, τ₁.2.2), (τ₁.2.2, τ₁.1)] →
        p ∈ [(τ₂.1, τ₂.2.1), (τ₂.2.1, τ₂.2.2), (τ₂.2.2, τ₂.1)] →
        τ₁ = τ₂ := by
    intro L hnd
    induction L with
    | nil => intro τ₁ _ _ h1; cases h1
    | cons hd tl ih =>
      unfold combDirEdges at hnd
      rw [List.flatMap_cons, List.nodup_append] at hnd
      rcases hnd with ⟨_, hnd_tl, hdisj⟩
      intro τ₁ τ₂ p h1 h2 hp1 hp2
      rcases List.mem_cons.mp h1 with rfl | h1tl <;> rcases List.mem_cons.mp h2 with rfl | h2tl
      · rfl
      · exfalso
        exact hdisj p hp1 p (List.mem_flatMap.mpr ⟨τ₂, h2tl, hp2⟩) rfl
      · exfalso
        exact hdisj p hp2 p (List.mem_flatMap.mpr ⟨τ₁, h1tl, hp1⟩) rfl
      · exact ih hnd_tl h1tl h2tl hp1 hp2

  have hvu : (v, u) ∈ combDirEdges tris₂ := hDirEdgesSymm (u, v) huv
  obtain ⟨τ_L, hτ_L, huv_L⟩ :
      ∃ τ_L ∈ tris₂, (u, v) ∈ [(τ_L.1, τ_L.2.1), (τ_L.2.1, τ_L.2.2), (τ_L.2.2, τ_L.1)] :=
    List.mem_flatMap.mp huv
  obtain ⟨τ_R, hτ_R, hvu_R⟩ :
      ∃ τ_R ∈ tris₂, (v, u) ∈ [(τ_R.1, τ_R.2.1), (τ_R.2.1, τ_R.2.2), (τ_R.2.2, τ_R.1)] :=
    List.mem_flatMap.mp hvu

  have hτ_L_uniq : ∀ τ ∈ tris₂,
      (u, v) ∈ [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)] → τ = τ_L :=
    fun τ hτ hp => hDirUniq hDirEdgesNd hτ hτ_L hp huv_L
  have hτ_R_uniq : ∀ τ ∈ tris₂,
      (v, u) ∈ [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)] → τ = τ_R :=
    fun τ hτ hp => hDirUniq hDirEdgesNd hτ hτ_R hp hvu_R

  have hTriThird : ∀ {τ : CombTri N₂} {a c : Fin N₂}, τ ∈ tris₂ →
      (a, c) ∈ [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)] →
      ∃ y : Fin N₂, a ≠ c ∧ y ≠ a ∧ y ≠ c ∧ dTriFinset τ = {a, c, y} := by
    intro τ a c hτ hmem
    have hd := hTriDist τ hτ
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨τ.2.2, hd.1, hd.2.2, hd.2.1.symm, rfl⟩
    · refine ⟨τ.1, hd.2.1, hd.1, hd.2.2.symm, ?_⟩
      ext x; simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
    · refine ⟨τ.2.1, hd.2.2, hd.2.1, hd.1.symm, ?_⟩
      ext x; simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton]; tauto

  obtain ⟨y_L, hu_ne_v, hyL_u, hyL_v, hdTri_L⟩ := hTriThird hτ_L huv_L
  obtain ⟨y_R, _, hyR_v, hyR_u, hdTri_R0⟩ := hTriThird hτ_R hvu_R
  have hdTri_R : dTriFinset τ_R = {u, v, y_R} := by
    rw [hdTri_R0]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

  have hyR_ne_yL : y_R ≠ y_L := by
    intro heq
    have hSetEq : dTriFinset τ_R = dTriFinset τ_L := by rw [hdTri_R, hdTri_L, heq]
    have hTauEq : τ_R = τ_L := hNodupMapInj dTriFinset hNodup hτ_R hτ_L hSetEq
    rw [hTauEq] at hvu_R
    have hd := hTriDist τ_L hτ_L
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at huv_L hvu_R
    rcases huv_L with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hvu_R with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hd.1 h1.symm
    · exact hd.2.2 h2.symm
    · exact hd.2.1 h1
    · exact hd.2.2 h1
    · exact hd.2.1 h1.symm
    · exact hd.1 h2.symm
    · exact hd.2.1 h2.symm
    · exact hd.1 h1
    · exact hd.2.2 h1.symm

  have hSubEdgeDich : ∀ τ ∈ tris₂, u ∈ dTriFinset τ → v ∈ dTriFinset τ → τ = τ_L ∨ τ = τ_R := by
    intro τ hτ hu_in hv_in
    simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hu_in hv_in
    rcases hu_in with rfl | rfl | rfl <;> rcases hv_in with hv1 | hv2 | hv3
    · exact False.elim (hu_ne_v hv1.symm)
    · left; exact hτ_L_uniq τ hτ (by simp [hv2])
    · right; exact hτ_R_uniq τ hτ (by simp [hv3])
    · right; exact hτ_R_uniq τ hτ (by simp [hv1])
    · exact False.elim (hu_ne_v hv2.symm)
    · left; exact hτ_L_uniq τ hτ (by simp [hv3])
    · left; exact hτ_L_uniq τ hτ (by simp [hv1])
    · right; exact hτ_R_uniq τ hτ (by simp [hv2])
    · exact False.elim (hu_ne_v hv3.symm)

  let v_u : Fin K'.n := vMap u
  let v_v : Fin K'.n := vMap v
  let v_R : Fin K'.n := vMap y_R
  let v_L : Fin K'.n := vMap y_L
  let f_R : Finset (Fin K'.n) := {vMap τ_R.1, vMap τ_R.2.1, vMap τ_R.2.2}
  let f_L : Finset (Fin K'.n) := {vMap τ_L.1, vMap τ_L.2.1, vMap τ_L.2.2}

  have hv_uv : v_u ≠ v_v := fun h => hu_ne_v (hInj_vMap h)
  have hvR_u : v_R ≠ v_u := fun h => hyR_u (hInj_vMap h)
  have hvR_v : v_R ≠ v_v := fun h => hyR_v (hInj_vMap h)
  have hvL_u : v_L ≠ v_u := fun h => hyL_u (hInj_vMap h)
  have hvL_v : v_L ≠ v_v := fun h => hyL_v (hInj_vMap h)
  have hvR_L : v_R ≠ v_L := fun h => hyR_ne_yL (hInj_vMap h)

  have hv_u_inC : v_u ∈ C'₁ := Finset.mem_image_of_mem vMap (Finset.mem_univ u)
  have hv_v_inC : v_v ∈ C'₁ := Finset.mem_image_of_mem vMap (Finset.mem_univ v)
  have hv_R_inC : v_R ∈ C'₁ := Finset.mem_image_of_mem vMap (Finset.mem_univ y_R)
  have hv_L_inC : v_L ∈ C'₁ := Finset.mem_image_of_mem vMap (Finset.mem_univ y_L)

  have hfR_eq : f_R = {v_u, v_v, v_R} := by
    have hImg : f_R = (dTriFinset τ_R).image vMap := by
      simp [f_R, dTriFinset]
    rw [hImg, hdTri_R]
    simp [v_u, v_v, v_R]
  have hfL_eq : f_L = {v_u, v_v, v_L} := by
    have hImg : f_L = (dTriFinset τ_L).image vMap := by
      simp [f_L, dTriFinset]
    rw [hImg, hdTri_L]
    simp [v_u, v_v, v_L]
  have hfR_card : f_R.card = 3 := by rw [hfR_eq]; exact hCard3 hv_uv hvR_u.symm hvR_v.symm
  have hfL_card : f_L.card = 3 := by rw [hfL_eq]; exact hCard3 hv_uv hvL_u.symm hvL_v.symm
  have hfR_subC : f_R ⊆ C'₁ := by
    rw [hfR_eq]; intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hfL_subC : f_L ⊆ C'₁ := by
    rw [hfL_eq]; intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption

  
  have hSeedPair : ∀ (τ : CombTri N₂), τ ∈ tris₂ →
      let f : Finset (Fin K'.n) := {vMap τ.1, vMap τ.2.1, vMap τ.2.2}
      f.card = 3 →
      ∃ (t_b t_opp : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) (w_b w_opp : Fin K'.n),
        t_b ∈ K'.tets ∧ t_opp ∈ K'.tets ∧
        zhTetFinset t_b = f ∪ {w_b} ∧
        zhTetFinset t_opp = f ∪ {w_opp} ∧
        σ'_side w_b = sgn ∧ w_b ∉ C'₁ ∧
        σ'_side w_opp = sgn_opp ∧ w_opp ∉ C'₁ := by
    intro τ hτ f hf_card
    obtain ⟨⟨t_neg, ht_neg, hf_neg, hw_neg⟩, ⟨t_pos, ht_pos, hf_pos, hw_pos, _⟩⟩ := hSeed τ hτ
    have hcd_neg : (zhTetFinset t_neg \ f).card = 1 := by
      rw [Finset.card_sdiff_of_subset hf_neg, hTetCard4 t_neg ht_neg, hf_card]
    obtain ⟨w_neg, hw_neg_eq⟩ := Finset.card_eq_one.mp hcd_neg
    have hset_neg : zhTetFinset t_neg = f ∪ {w_neg} := by
      rw [← hw_neg_eq, Finset.union_sdiff_of_subset hf_neg]
    have hsig_neg : σ'_side w_neg = -1 :=
      hw_neg w_neg (hw_neg_eq ▸ Finset.mem_singleton_self w_neg)
    have hcd_pos : (zhTetFinset t_pos \ f).card = 1 := by
      rw [Finset.card_sdiff_of_subset hf_pos, hTetCard4 t_pos ht_pos, hf_card]
    obtain ⟨w_pos, hw_pos_eq⟩ := Finset.card_eq_one.mp hcd_pos
    have hset_pos : zhTetFinset t_pos = f ∪ {w_pos} := by
      rw [← hw_pos_eq, Finset.union_sdiff_of_subset hf_pos]
    have hsig_pos : σ'_side w_pos = 1 :=
      hw_pos w_pos (hw_pos_eq ▸ Finset.mem_singleton_self w_pos)
    cases b
    · refine ⟨t_neg, t_pos, w_neg, w_pos, ht_neg, ht_pos, hset_neg, hset_pos,
        hsig_neg, ?_, hsig_pos, ?_⟩
      · intro hc; have := (hSigZero w_neg).mpr hc; omega
      · intro hc; have := (hSigZero w_pos).mpr hc; omega
    · refine ⟨t_pos, t_neg, w_pos, w_neg, ht_pos, ht_neg, hset_pos, hset_neg,
        hsig_pos, ?_, hsig_neg, ?_⟩
      · intro hc; have := (hSigZero w_pos).mpr hc; omega
      · intro hc; have := (hSigZero w_neg).mpr hc; omega

  obtain ⟨t_R, t_R_opp, w_R, w_R_opp, ht_R_mem, ht_R_opp_mem,
    ht_R_set, ht_R_opp_set, hw_R_sgn, hw_R_notC, hw_R_opp_sgn, hw_R_opp_notC⟩ :=
    hSeedPair τ_R hτ_R hfR_card
  change zhTetFinset t_R = f_R ∪ {w_R} at ht_R_set
  change zhTetFinset t_R_opp = f_R ∪ {w_R_opp} at ht_R_opp_set
  obtain ⟨t_L, t_L_opp, w_L, w_L_opp, ht_L_mem, ht_L_opp_mem,
    ht_L_set, ht_L_opp_set, hw_L_sgn, hw_L_notC, hw_L_opp_sgn, hw_L_opp_notC⟩ :=
    hSeedPair τ_L hτ_L hfL_card
  change zhTetFinset t_L = f_L ∪ {w_L} at ht_L_set
  change zhTetFinset t_L_opp = f_L ∪ {w_L_opp} at ht_L_opp_set

  let E_uv : List (Finset (Fin K'.n)) :=
    (K'.tets.filter (fun t => decide (({v_u, v_v} : Finset (Fin K'.n)) ⊆ zhTetFinset t))).map
      (fun t => zhTetFinset t \ {v_u, v_v})
  let V_uv : Finset (Fin K'.n) :=
    Finset.univ.filter (fun z => ∃ s ∈ E_uv, z ∈ s)

  have hvu_in_tR : v_u ∈ zhTetFinset t_R := by
    rw [ht_R_set, hfR_eq]; simp
  have hvv_in_tR : v_v ∈ zhTetFinset t_R := by
    rw [ht_R_set, hfR_eq]; simp
  have hNoBdry_vu : ∀ f : Finset (Fin K'.n), K'.isBdryFace f → v_u ∉ f :=
    hIntC t_R ht_R_mem ⟨v_u, Finset.mem_inter.mpr ⟨hvu_in_tR, hv_u_inC⟩⟩ v_u hvu_in_tR

  let lkTris : List (Finset (Fin K'.n)) :=
    (K'.tets.filter (fun t => decide (v_u ∈ zhTetFinset t))).map
      (fun t => zhTetFinset t \ {v_u})
  have hSurf_vu : IsClosedCombSurf2 K'.n lkTris :=
    ((hVertLinks v_u).1 hNoBdry_vu).1
  have hvv_in_lkVerts : v_v ∈ surf2Verts K'.n lkTris := by
    unfold surf2Verts
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ v_v, zhTetFinset t_R \ {v_u}, ?_, ?_⟩
    · exact List.mem_map.mpr ⟨t_R, List.mem_filter.mpr ⟨ht_R_mem, decide_eq_true hvu_in_tR⟩, rfl⟩
    · exact Finset.mem_sdiff.mpr ⟨hvv_in_tR, Finset.notMem_singleton.mpr hv_uv.symm⟩

  have hLkEdgesEq :
      ((lkTris.filter (fun f => decide (v_v ∈ f))).map (fun f => f \ {v_v})) = E_uv := by
    have hGen : ∀ L : List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n),
        ((((L.filter (fun t => decide (v_u ∈ zhTetFinset t))).map
          (fun t => zhTetFinset t \ {v_u})).filter (fun f => decide (v_v ∈ f))).map
            (fun f => f \ {v_v})) =
        (L.filter (fun t => decide (({v_u, v_v} : Finset (Fin K'.n)) ⊆ zhTetFinset t))).map
          (fun t => zhTetFinset t \ {v_u, v_v}) := by
      intro L
      induction L with
      | nil => rfl
      | cons t tl ih =>
        by_cases h1 : v_u ∈ zhTetFinset t
        · by_cases h2 : v_v ∈ zhTetFinset t
          · have h2' : v_v ∈ zhTetFinset t \ {v_u} :=
              Finset.mem_sdiff.mpr ⟨h2, Finset.notMem_singleton.mpr hv_uv.symm⟩
            have h12 : ({v_u, v_v} : Finset (Fin K'.n)) ⊆ zhTetFinset t := by
              intro z hz
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact h1
              · rw [Finset.mem_singleton.mp hz']; exact h2
            simp only [List.filter_cons, decide_eq_true h1, decide_eq_true h2',
              decide_eq_true h12, ↓reduceIte, List.map_cons, ih]
            congr 1
            ext z
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            tauto
          · have h2' : v_v ∉ zhTetFinset t \ {v_u} := fun hm => h2 (Finset.mem_sdiff.mp hm).1
            have h12 : ¬ (({v_u, v_v} : Finset (Fin K'.n)) ⊆ zhTetFinset t) :=
              fun hsub => h2 (hsub (by simp))
            simp only [List.filter_cons, decide_eq_true h1, decide_eq_false h2',
              decide_eq_false h12, Bool.false_eq_true, ↓reduceIte, List.map_cons, ih]
        · have h12 : ¬ (({v_u, v_v} : Finset (Fin K'.n)) ⊆ zhTetFinset t) :=
            fun hsub => h1 (hsub (by simp))
          simp only [List.filter_cons, decide_eq_false h1, decide_eq_false h12,
            Bool.false_eq_true, ↓reduceIte, ih]
    exact hGen K'.tets

  obtain ⟨hConn_uv, hDeg2_uv⟩ :
      IsSimpleGraphConn V_uv E_uv ∧
      ∀ z ∈ V_uv, (E_uv.filter (fun s => decide (z ∈ s))).length = 2 := by
    have h5 := hSurf_vu.2.2.2.2 v_v hvv_in_lkVerts
    simpa only [hLkEdgesEq] using h5

  have hLift_Euv : ∀ s ∈ E_uv,
      s.card = 2 ∧ ∃ t ∈ K'.tets,
        ({v_u, v_v} : Finset (Fin K'.n)) ⊆ zhTetFinset t ∧
        s = zhTetFinset t \ {v_u, v_v} ∧
        zhTetFinset t = {v_u, v_v} ∪ s := by
    intro s hs
    rcases List.mem_map.mp hs with ⟨t, ht_filt, rfl⟩
    rcases List.mem_filter.mp ht_filt with ⟨ht_mem, ht_sub_b⟩
    have ht_sub : ({v_u, v_v} : Finset (Fin K'.n)) ⊆ zhTetFinset t := of_decide_eq_true ht_sub_b
    have hcard : (zhTetFinset t \ {v_u, v_v}).card = 2 := by
      rw [Finset.card_sdiff_of_subset ht_sub, hTetCard4 t ht_mem, Finset.card_pair hv_uv]
    exact ⟨hcard, t, ht_mem, ht_sub, rfl, (Finset.union_sdiff_of_subset ht_sub).symm⟩

  have hNd_Euv : E_uv.Nodup := by
    let T_uv := K'.tets.filter (fun t => decide (({v_u, v_v} : Finset (Fin K'.n)) ⊆ zhTetFinset t))
    have hSubNd : (T_uv.map zhTetFinset).Nodup :=
      ((List.filter_sublist).map zhTetFinset).nodup hTetsMapNd
    have hMapEq : E_uv.map (fun s => ({v_u, v_v} : Finset (Fin K'.n)) ∪ s) =
        T_uv.map zhTetFinset := by
      dsimp only [E_uv, T_uv]
      rw [List.map_map]
      refine List.map_congr_left ?_
      intro t ht
      exact Finset.union_sdiff_of_subset (of_decide_eq_true (List.mem_filter.mp ht).2)
    rw [← hMapEq] at hSubNd
    exact List.Nodup.of_map _ hSubNd

  
  let V_b : Finset (Fin K'.n) := V_uv.filter (fun w => w ∉ C'₁ ∧ σ'_side w = sgn)

  have hWingEdgeMem : ∀ {t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n} {v_y w : Fin K'.n},
      t ∈ K'.tets →
      v_y ≠ v_u → v_y ≠ v_v → w ∉ C'₁ →
      zhTetFinset t = {v_u, v_v, v_y} ∪ {w} →
      ({v_y, w} : Finset (Fin K'.n)) ∈ E_uv := by
    intro t v_y w ht hvy_u hvy_v hw_notC ht_eq
    have hw_u : w ≠ v_u := fun h => hw_notC (h ▸ hv_u_inC)
    have hw_v : w ≠ v_v := fun h => hw_notC (h ▸ hv_v_inC)
    have hsub : ({v_u, v_v} : Finset (Fin K'.n)) ⊆ zhTetFinset t := by
      rw [ht_eq]; intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hsdiff : zhTetFinset t \ {v_u, v_v} = {v_y, w} := by
      rw [ht_eq]
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨((rfl | rfl | rfl) | rfl), hnu⟩
        · exact False.elim (hnu (Or.inl rfl))
        · exact False.elim (hnu (Or.inr rfl))
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inl (Or.inr (Or.inr rfl)), by tauto⟩
        · exact ⟨Or.inr rfl, by tauto⟩
    rw [← hsdiff]
    exact List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true hsub⟩, rfl⟩

  have he_R_in : ({v_R, w_R} : Finset (Fin K'.n)) ∈ E_uv :=
    hWingEdgeMem ht_R_mem hvR_u hvR_v hw_R_notC (by rwa [← hfR_eq])
  have he_R_opp_in : ({v_R, w_R_opp} : Finset (Fin K'.n)) ∈ E_uv :=
    hWingEdgeMem ht_R_opp_mem hvR_u hvR_v hw_R_opp_notC (by rwa [← hfR_eq])
  have he_L_in : ({v_L, w_L} : Finset (Fin K'.n)) ∈ E_uv :=
    hWingEdgeMem ht_L_mem hvL_u hvL_v hw_L_notC (by rwa [← hfL_eq])
  have he_L_opp_in : ({v_L, w_L_opp} : Finset (Fin K'.n)) ∈ E_uv :=
    hWingEdgeMem ht_L_opp_mem hvL_u hvL_v hw_L_opp_notC (by rwa [← hfL_eq])

  have hvR_in_Vuv : v_R ∈ V_uv :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, {v_R, w_R}, he_R_in, by simp⟩
  have hvL_in_Vuv : v_L ∈ V_uv :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, {v_L, w_L}, he_L_in, by simp⟩
  have hwR_in_Vb : w_R ∈ V_b :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, {v_R, w_R}, he_R_in, by simp⟩,
      hw_R_notC, hw_R_sgn⟩
  have hwL_in_Vb : w_L ∈ V_b :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, {v_L, w_L}, he_L_in, by simp⟩,
      hw_L_notC, hw_L_sgn⟩
  have hvR_not_Vb : v_R ∉ V_b := fun h => (Finset.mem_filter.mp h).2.1 hv_R_inC
  have hvL_not_Vb : v_L ∉ V_b := fun h => (Finset.mem_filter.mp h).2.1 hv_L_inC

  have hWingPinR : ∀ s ∈ E_uv, v_R ∈ s → (s ∩ V_b).Nonempty →
      s = ({v_R, w_R} : Finset (Fin K'.n)) := by
    intro s hs hvR_s ⟨x, hx⟩
    have hx_s : x ∈ s := (Finset.mem_inter.mp hx).1
    have hx_Vb : x ∈ V_b := (Finset.mem_inter.mp hx).2
    let L_R := E_uv.filter (fun e => decide (v_R ∈ e))
    have hLR_nd : L_R.Nodup := hNd_Euv.filter _
    have hLR_len : L_R.length ≤ 2 := le_of_eq (hDeg2_uv v_R hvR_in_Vuv)
    have h1 : ({v_R, w_R} : Finset (Fin K'.n)) ∈ L_R :=
      List.mem_filter.mpr ⟨he_R_in, decide_eq_true (by simp)⟩
    have h2 : ({v_R, w_R_opp} : Finset (Fin K'.n)) ∈ L_R :=
      List.mem_filter.mpr ⟨he_R_opp_in, decide_eq_true (by simp)⟩
    have h12_ne : ({v_R, w_R} : Finset (Fin K'.n)) ≠ {v_R, w_R_opp} := by
      intro heq
      have hw_mem : w_R ∈ ({v_R, w_R_opp} : Finset (Fin K'.n)) := heq ▸ (by simp)
      rcases Finset.mem_insert.mp hw_mem with hwv | hww
      · exact hw_R_notC (hwv ▸ hv_R_inC)
      · rw [Finset.mem_singleton.mp hww, hw_R_opp_sgn] at hw_R_sgn
        exact hsgn_ne_opp hw_R_sgn.symm
    have hs_LR : s ∈ L_R := List.mem_filter.mpr ⟨hs, decide_eq_true hvR_s⟩
    rcases hNodupLen2Mem hLR_nd hLR_len h1 h2 h12_ne hs_LR with rfl | rfl
    · rfl
    · exfalso
      rcases Finset.mem_insert.mp hx_s with rfl | hx_opp
      · exact hvR_not_Vb hx_Vb
      · rw [Finset.mem_singleton.mp hx_opp] at hx_Vb
        exact hsgn_ne_opp ((Finset.mem_filter.mp hx_Vb).2.2.symm.trans hw_R_opp_sgn)

  have hWingPinL : ∀ s ∈ E_uv, v_L ∈ s → (s ∩ V_b).Nonempty →
      s = ({v_L, w_L} : Finset (Fin K'.n)) := by
    intro s hs hvL_s ⟨x, hx⟩
    have hx_s : x ∈ s := (Finset.mem_inter.mp hx).1
    have hx_Vb : x ∈ V_b := (Finset.mem_inter.mp hx).2
    let L_L := E_uv.filter (fun e => decide (v_L ∈ e))
    have hLL_nd : L_L.Nodup := hNd_Euv.filter _
    have hLL_len : L_L.length ≤ 2 := le_of_eq (hDeg2_uv v_L hvL_in_Vuv)
    have h1 : ({v_L, w_L} : Finset (Fin K'.n)) ∈ L_L :=
      List.mem_filter.mpr ⟨he_L_in, decide_eq_true (by simp)⟩
    have h2 : ({v_L, w_L_opp} : Finset (Fin K'.n)) ∈ L_L :=
      List.mem_filter.mpr ⟨he_L_opp_in, decide_eq_true (by simp)⟩
    have h12_ne : ({v_L, w_L} : Finset (Fin K'.n)) ≠ {v_L, w_L_opp} := by
      intro heq
      have hw_mem : w_L ∈ ({v_L, w_L_opp} : Finset (Fin K'.n)) := heq ▸ (by simp)
      rcases Finset.mem_insert.mp hw_mem with hwv | hww
      · exact hw_L_notC (hwv ▸ hv_L_inC)
      · rw [Finset.mem_singleton.mp hww, hw_L_opp_sgn] at hw_L_sgn
        exact hsgn_ne_opp hw_L_sgn.symm
    have hs_LL : s ∈ L_L := List.mem_filter.mpr ⟨hs, decide_eq_true hvL_s⟩
    rcases hNodupLen2Mem hLL_nd hLL_len h1 h2 h12_ne hs_LL with rfl | rfl
    · rfl
    · exfalso
      rcases Finset.mem_insert.mp hx_s with rfl | hx_opp
      · exact hvL_not_Vb hx_Vb
      · rw [Finset.mem_singleton.mp hx_opp] at hx_Vb
        exact hsgn_ne_opp ((Finset.mem_filter.mp hx_Vb).2.2.symm.trans hw_L_opp_sgn)

  have hFullLinkC : ∀ z ∈ V_uv, z ∈ C'₁ → z = v_R ∨ z = v_L := by
    intro z hz_V hz_C
    obtain ⟨s, hs_E, hz_s⟩ := (Finset.mem_filter.mp hz_V).2
    obtain ⟨_, t, ht_mem, ht_sub, rfl, _⟩ := hLift_Euv s hs_E
    have hz_in_t : z ∈ zhTetFinset t := (Finset.mem_sdiff.mp hz_s).1
    have hz_not_uv : z ∉ ({v_u, v_v} : Finset (Fin K'.n)) := (Finset.mem_sdiff.mp hz_s).2
    have hzu : z ≠ v_u := fun h => hz_not_uv (by simp [h])
    have hzv : z ≠ v_v := fun h => hz_not_uv (by simp [h])
    rcases Finset.mem_image.mp hz_C with ⟨y, _, rfl⟩
    let f : Finset (Fin K'.n) := {v_u, v_v, vMap y}
    have hf_card : f.card = 3 := hCard3 hv_uv hzu.symm hzv.symm
    have hf_subC : f ⊆ C'₁ := by
      intro x hx
      simp only [f, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hv_u_inC
      · exact hv_v_inC
      · exact Finset.mem_image_of_mem vMap (Finset.mem_univ y)
    have hf_sub_t : f ⊆ zhTetFinset t := by
      intro x hx
      simp only [f, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ht_sub (by simp)
      · exact ht_sub (by simp)
      · exact hz_in_t
    obtain ⟨τ, hτ_in, hf_eq_τ⟩ := hFullFace f hf_card hf_subC ⟨t, ht_mem, hf_sub_t⟩
    have hPreEq : ({u, v, y} : Finset (Fin N₂)) = dTriFinset τ := by
      ext a
      have hiff := Finset.ext_iff.mp hf_eq_τ (vMap a)
      simpa only [f, v_u, v_v, dTriFinset, Finset.mem_insert, Finset.mem_singleton,
        hInj_vMap.eq_iff] using hiff
    have hu_in_τ : u ∈ dTriFinset τ := hPreEq ▸ (by simp)
    have hv_in_τ : v ∈ dTriFinset τ := hPreEq ▸ (by simp)
    have hy_u : y ≠ u := fun h => hzu (congrArg vMap h)
    have hy_v : y ≠ v := fun h => hzv (congrArg vMap h)
    rcases hSubEdgeDich τ hτ_in hu_in_τ hv_in_τ with rfl | rfl
    · right
      rw [hdTri_L] at hPreEq
      have hy_mem : y ∈ ({u, v, y_L} : Finset (Fin N₂)) := hPreEq ▸ (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy_mem
      rcases hy_mem with rfl | rfl | rfl
      · exact False.elim (hy_u rfl)
      · exact False.elim (hy_v rfl)
      · rfl
    · left
      rw [hdTri_R] at hPreEq
      have hy_mem : y ∈ ({u, v, y_R} : Finset (Fin N₂)) := hPreEq ▸ (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy_mem
      rcases hy_mem with rfl | rfl | rfl
      · exact False.elim (hy_u rfl)
      · exact False.elim (hy_v rfl)
      · rfl

  have hBridgeIso : ∀ s ∈ E_uv, (s ∩ V_b).Nonempty →
      s ⊆ V_b ∨ s = ({v_R, w_R} : Finset (Fin K'.n)) ∨ s = ({v_L, w_L} : Finset (Fin K'.n)) := by
    intro s hs hne
    by_cases hHasC : ∃ z ∈ s, z ∈ C'₁
    · rcases hHasC with ⟨z, hz_s, hz_C⟩
      have hz_V : z ∈ V_uv := Finset.mem_filter.mpr ⟨Finset.mem_univ z, s, hs, hz_s⟩
      rcases hFullLinkC z hz_V hz_C with rfl | rfl
      · exact Or.inr (Or.inl (hWingPinR s hs hz_s hne))
      · exact Or.inr (Or.inr (hWingPinL s hs hz_s hne))
    · left
      have hNoC : ∀ z ∈ s, z ∉ C'₁ := fun z hzs hzC => hHasC ⟨z, hzs, hzC⟩
      obtain ⟨w, hw⟩ := hne
      have hw_s : w ∈ s := (Finset.mem_inter.mp hw).1
      have hw_Vb : w ∈ V_b := (Finset.mem_inter.mp hw).2
      have hw_sgn : σ'_side w = sgn := (Finset.mem_filter.mp hw_Vb).2.2
      obtain ⟨_, t, ht_mem, ht_sub, rfl, _⟩ := hLift_Euv s hs
      have hne_tC : (zhTetFinset t ∩ C'₁).Nonempty :=
        ⟨v_u, Finset.mem_inter.mpr ⟨ht_sub (by simp), hv_u_inC⟩⟩
      have hw_t : w ∈ zhTetFinset t := (Finset.mem_sdiff.mp hw_s).1
      intro z hz_s
      have hz_V : z ∈ V_uv := Finset.mem_filter.mpr ⟨Finset.mem_univ z, _, hs, hz_s⟩
      have hz_notC : z ∉ C'₁ := hNoC z hz_s
      have hz_t : z ∈ zhTetFinset t := (Finset.mem_sdiff.mp hz_s).1
      have hz_pm := hSigPM t ht_mem hne_tC z hz_t hz_notC
      have hz_sgn : σ'_side z = sgn := by
        cases b
        · rcases hz_pm with hzm | hzp
          · exact hzm
          · exfalso
            exact hNoStrad t ht_mem hne_tC ⟨⟨w, hw_t, hw_sgn⟩, ⟨z, hz_t, hzp⟩⟩
        · rcases hz_pm with hzm | hzp
          · exfalso
            exact hNoStrad t ht_mem hne_tC ⟨⟨z, hz_t, hzm⟩, ⟨w, hw_t, hw_sgn⟩⟩
          · exact hzp
      exact Finset.mem_filter.mpr ⟨hz_V, hz_notC, hz_sgn⟩

  
  let S_tot : Finset (Finset (Fin K'.n)) := E_uv.toFinset
  let S'_b : Finset (Finset (Fin K'.n)) := S_tot.filter (fun s => s ⊆ V_b)
  let e_R : Finset (Fin K'.n) := {v_R, w_R}
  let e_L : Finset (Fin K'.n) := {v_L, w_L}

  have hDegStot : ∀ z ∈ V_uv, (S_tot.filter (fun s => z ∈ s)).card = 2 := by
    intro z hz
    have hEqFin : S_tot.filter (fun s => z ∈ s) = (E_uv.filter (fun s => decide (z ∈ s))).toFinset := by
      ext s
      simp [S_tot]
    rw [hEqFin, List.toFinset_card_of_nodup (hNd_Euv.filter _)]
    exact hDeg2_uv z hz

  have he_RL_ne : e_R ≠ e_L := by
    intro heq
    have hvR_mem : v_R ∈ e_L := heq ▸ (by simp [e_R] : v_R ∈ e_R)
    dsimp [e_L] at hvR_mem
    rcases Finset.mem_insert.mp hvR_mem with h1 | h2
    · exact hvR_L h1
    · rw [Finset.mem_singleton.mp h2] at hvR_not_Vb
      exact hvR_not_Vb hwL_in_Vb

  have he_R_not_Sb : e_R ∉ S'_b := by
    intro h
    have hsub := (Finset.mem_filter.mp h).2
    exact hvR_not_Vb (hsub (by simp [e_R]))

  have he_L_not_Sb : e_L ∉ S'_b := by
    intro h
    have hsub := (Finset.mem_filter.mp h).2
    exact hvL_not_Vb (hsub (by simp [e_L]))

  have hDegVb : ∀ w ∈ V_b,
      (S'_b.filter (fun s => w ∈ s)).card +
        (if w = w_R then 1 else 0) + (if w = w_L then 1 else 0) = 2 := by
    intro w hw
    have hw_Vuv : w ∈ V_uv := (Finset.mem_filter.mp hw).1
    let B_R : Finset (Finset (Fin K'.n)) := if w = w_R then {e_R} else ∅
    let B_L : Finset (Finset (Fin K'.n)) := if w = w_L then {e_L} else ∅
    have hDecomp : S_tot.filter (fun s => w ∈ s) =
        (S'_b.filter (fun s => w ∈ s) ∪ B_R) ∪ B_L := by
      ext s
      rw [Finset.mem_filter, Finset.mem_union, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hs_tot, hw_s⟩
        have hs_E : s ∈ E_uv := List.mem_toFinset.mp hs_tot
        have hne : (s ∩ V_b).Nonempty := ⟨w, Finset.mem_inter.mpr ⟨hw_s, hw⟩⟩
        rcases hBridgeIso s hs_E hne with hsub | rfl | rfl
        · exact Or.inl (Or.inl ⟨Finset.mem_filter.mpr ⟨hs_tot, hsub⟩, hw_s⟩)
        · left; right
          have hw_eq : w = w_R := by
            rcases Finset.mem_insert.mp hw_s with rfl | hw'
            · exact False.elim (hvR_not_Vb hw)
            · exact Finset.mem_singleton.mp hw'
          dsimp [B_R]
          simp only [hw_eq, ↓reduceIte, Finset.mem_singleton]
          rfl
        · right
          have hw_eq : w = w_L := by
            rcases Finset.mem_insert.mp hw_s with rfl | hw'
            · exact False.elim (hvL_not_Vb hw)
            · exact Finset.mem_singleton.mp hw'
          dsimp [B_L]
          simp only [hw_eq, ↓reduceIte, Finset.mem_singleton]
          rfl
      · rintro ((⟨hs_Sb, hw_s⟩ | hBR) | hBL)
        · exact ⟨(Finset.mem_filter.mp hs_Sb).1, hw_s⟩
        · dsimp only [B_R] at hBR
          split_ifs at hBR with hweq
          · subst hweq
            rw [Finset.mem_singleton.mp hBR]
            exact ⟨List.mem_toFinset.mpr he_R_in, by simp [e_R]⟩
          · exact False.elim (Finset.notMem_empty s hBR)
        · dsimp only [B_L] at hBL
          split_ifs at hBL with hweq
          · subst hweq
            rw [Finset.mem_singleton.mp hBL]
            exact ⟨List.mem_toFinset.mpr he_L_in, by simp [e_L]⟩
          · exact False.elim (Finset.notMem_empty s hBL)
    have hDisj1 : Disjoint (S'_b.filter (fun s => w ∈ s)) B_R := by
      rw [Finset.disjoint_right]
      intro s hs_BR hs_Sb
      dsimp only [B_R] at hs_BR
      split_ifs at hs_BR
      · rw [Finset.mem_singleton.mp hs_BR] at hs_Sb
        exact he_R_not_Sb (Finset.mem_filter.mp hs_Sb).1
      · exact Finset.notMem_empty s hs_BR
    have hDisj2 : Disjoint (S'_b.filter (fun s => w ∈ s) ∪ B_R) B_L := by
      rw [Finset.disjoint_right]
      intro s hs_BL hs_u
      dsimp only [B_L] at hs_BL
      split_ifs at hs_BL
      · rw [Finset.mem_singleton.mp hs_BL] at hs_u
        rcases Finset.mem_union.mp hs_u with hs_Sb | hs_BR
        · exact he_L_not_Sb (Finset.mem_filter.mp hs_Sb).1
        · dsimp only [B_R] at hs_BR
          split_ifs at hs_BR
          · exact he_RL_ne (Finset.mem_singleton.mp hs_BR).symm
          · exact Finset.notMem_empty _ hs_BR
      · exact Finset.notMem_empty s hs_BL
    have hCardBR : B_R.card = (if w = w_R then 1 else 0) := by
      dsimp only [B_R]; split_ifs <;> simp
    have hCardBL : B_L.card = (if w = w_L then 1 else 0) := by
      dsimp only [B_L]; split_ifs <;> simp
    have h2 := hDegStot w hw_Vuv
    rw [hDecomp, Finset.card_union_of_disjoint hDisj2, Finset.card_union_of_disjoint hDisj1,
      hCardBR, hCardBL] at h2
    exact h2

  let Adj_b : Fin K'.n → Fin K'.n → Prop :=
    fun a c => a ∈ V_b ∧ c ∈ V_b ∧ ({a, c} : Finset (Fin K'.n)) ∈ S'_b
  let A : Finset (Fin K'.n) := V_b.filter (fun z => Relation.ReflTransGen Adj_b w_R z)

  have hwR_in_A : w_R ∈ A :=
    Finset.mem_filter.mpr ⟨hwR_in_Vb, Relation.ReflTransGen.refl⟩

  have hA_closed : ∀ s ∈ S'_b, ∀ a ∈ s, a ∈ A → s ⊆ A := by
    intro s hs a ha_s ha_A z hz_s
    by_cases hza : z = a
    · exact hza ▸ ha_A
    · have hs_tot : s ∈ S_tot := (Finset.mem_filter.mp hs).1
      have hs_Vb : s ⊆ V_b := (Finset.mem_filter.mp hs).2
      have hs_card : s.card = 2 := (hLift_Euv s (List.mem_toFinset.mp hs_tot)).1
      have hpair_eq : ({a, z} : Finset (Fin K'.n)) = s := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact ha_s
          · rw [Finset.mem_singleton.mp hx']; exact hz_s
        · rw [hs_card, Finset.card_pair (Ne.symm hza)]
      have hAdj : Adj_b a z := ⟨hs_Vb ha_s, hs_Vb hz_s, hpair_eq.symm ▸ hs⟩
      exact Finset.mem_filter.mpr ⟨hs_Vb hz_s,
        Relation.ReflTransGen.tail (Finset.mem_filter.mp ha_A).2 hAdj⟩

  have hwL_in_A : w_L ∈ A := by
    let S_A := S'_b.filter (fun s => s ⊆ A)
    have hFiltEq : ∀ w ∈ A, S'_b.filter (fun s => w ∈ s) = S_A.filter (fun s => w ∈ s) := by
      intro w hwA
      ext s
      simp only [S_A, Finset.mem_filter]
      exact ⟨fun ⟨hs, hws⟩ => ⟨⟨hs, hA_closed s hs w hws hwA⟩, hws⟩,
             fun ⟨⟨hs, _⟩, hws⟩ => ⟨hs, hws⟩⟩
    have hDoubleSum : (∑ w ∈ A, (S'_b.filter (fun s => w ∈ s)).card) = 2 * S_A.card := by
      calc ∑ w ∈ A, (S'_b.filter (fun s => w ∈ s)).card
          = ∑ w ∈ A, (S_A.filter (fun s => w ∈ s)).card :=
            Finset.sum_congr rfl (fun w hw => congrArg Finset.card (hFiltEq w hw))
        _ = ∑ w ∈ A, ∑ s ∈ S_A, (if w ∈ s then 1 else 0) := by
            refine Finset.sum_congr rfl (fun w _ => Finset.card_filter _ _)
        _ = ∑ s ∈ S_A, ∑ w ∈ A, (if w ∈ s then 1 else 0) := Finset.sum_comm
        _ = ∑ s ∈ S_A, (A.filter (fun w => w ∈ s)).card := by
            refine Finset.sum_congr rfl (fun s _ => (Finset.card_filter _ _).symm)
        _ = ∑ s ∈ S_A, 2 := by
            refine Finset.sum_congr rfl ?_
            intro s hs
            have hs_A : s ⊆ A := (Finset.mem_filter.mp hs).2
            have hs_tot : s ∈ S_tot := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1
            have hAf : A.filter (fun w => w ∈ s) = s := by
              ext w
              simp only [Finset.mem_filter]
              exact ⟨fun h => h.2, fun h => ⟨hs_A h, h⟩⟩
            rw [hAf, (hLift_Euv s (List.mem_toFinset.mp hs_tot)).1]
        _ = 2 * S_A.card := by simp [Nat.mul_comm]
    have hSumDeg :
        (∑ w ∈ A, ((S'_b.filter (fun s => w ∈ s)).card +
          (if w = w_R then 1 else 0) + (if w = w_L then 1 else 0))) = 2 * A.card := by
      calc ∑ w ∈ A, ((S'_b.filter (fun s => w ∈ s)).card +
            (if w = w_R then 1 else 0) + (if w = w_L then 1 else 0))
          = ∑ _w ∈ A, 2 :=
            Finset.sum_congr rfl (fun w hw => hDegVb w (Finset.mem_filter.mp hw).1)
        _ = 2 * A.card := by simp [Nat.mul_comm]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hDoubleSum,
      Finset.sum_ite_eq' A w_R (fun _ => 1), Finset.sum_ite_eq' A w_L (fun _ => 1)] at hSumDeg
    simp only [hwR_in_A, ↓reduceIte] at hSumDeg
    by_contra hwL_not
    simp only [hwL_not, ↓reduceIte] at hSumDeg
    omega

  have hReach : Relation.ReflTransGen Adj_b w_R w_L := (Finset.mem_filter.mp hwL_in_A).2

  have hWalkEx : ∀ z : Fin K'.n, Relation.ReflTransGen Adj_b z w_L → z ∈ V_b →
      ∃ p : List (Fin K'.n),
        1 ≤ p.length ∧
        p.Nodup ∧
        (∀ h0 : 0 < p.length, p[0]'h0 = z) ∧
        (∀ hL : p.length - 1 < p.length, p[p.length - 1]'hL = w_L) ∧
        (∀ w ∈ p, w ∈ V_b) ∧
        (∀ r : ℕ, ∀ hr : r + 1 < p.length,
          ({p[r]'(Nat.lt_of_succ_lt hr), p[r + 1]'hr} : Finset (Fin K'.n)) ∈ S'_b) := by
    intro z hR
    refine Relation.ReflTransGen.head_induction_on hR ?_ ?_
    · intro _
      refine ⟨[w_L], by simp, List.nodup_singleton w_L, ?_, ?_, ?_, ?_⟩
      · intro _; rfl
      · intro _; rfl
      · intro w hw; rw [List.mem_singleton.mp hw]; exact hwL_in_Vb
      · intro r hr; simp at hr
    · intro a c hAdj _ ih ha_Vb
      obtain ⟨p', hp'_len, hp'_nd, hp'_0, hp'_L, hp'_sub, hp'_step⟩ := ih hAdj.2.1
      by_cases ha_in : a ∈ p'
      · let k := p'.idxOf a
        have hk_lt : k < p'.length := List.idxOf_lt_length_of_mem ha_in
        have hp'k : p'[k]'hk_lt = a := List.getElem_idxOf hk_lt
        let p := p'.drop k
        refine ⟨p, ?_, (List.drop_sublist k p').nodup hp'_nd, ?_, ?_, ?_, ?_⟩
        · dsimp [p]; rw [List.length_drop]; omega
        · intro h0
          dsimp [p]
          rw [List.getElem_drop]
          simpa only [Nat.add_zero] using hp'k
        · intro hL
          dsimp [p] at hL ⊢
          rw [List.getElem_drop]
          have hIdx : k + ((p'.drop k).length - 1) = p'.length - 1 := by
            rw [List.length_drop]; omega
          have hLt' : p'.length - 1 < p'.length := by omega
          have hCongr : p'[k + ((p'.drop k).length - 1)]'(by rw [hIdx]; exact hLt') =
              p'[p'.length - 1]'hLt' := by simp only [hIdx]
          exact hCongr.trans (hp'_L hLt')
        · intro w hw
          exact hp'_sub w (List.mem_of_mem_drop hw)
        · intro r hr
          dsimp [p] at hr ⊢
          rw [List.getElem_drop, List.getElem_drop]
          have hkr : (k + r) + 1 < p'.length := by rw [List.length_drop] at hr; omega
          have hEq1 : p'[k + (r + 1)]'(by omega) = p'[(k + r) + 1]'hkr := by
            have hIdxEq : k + (r + 1) = (k + r) + 1 := by omega
            simp only [hIdxEq]
          rw [hEq1]
          exact hp'_step (k + r) hkr
      · refine ⟨a :: p', by simp, List.nodup_cons.mpr ⟨ha_in, hp'_nd⟩, ?_, ?_, ?_, ?_⟩
        · intro _; rfl
        · intro hL
          have hp'_pos : 0 < p'.length := by omega
          have hIdx : (a :: p').length - 1 = (p'.length - 1) + 1 := by simp; omega
          have hCongr : (a :: p')[(a :: p').length - 1]'hL =
              (a :: p')[(p'.length - 1) + 1]'(by simp; omega) := by simp only [hIdx]
          rw [hCongr, List.getElem_cons_succ]
          exact hp'_L (by omega)
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | hwp'
          · exact ha_Vb
          · exact hp'_sub w hwp'
        · intro r hr
          rcases r with _ | r'
          · simp only [List.getElem_cons_zero, List.getElem_cons_succ]
            rw [hp'_0 (by omega)]
            exact hAdj.2.2
          · simp only [List.getElem_cons_succ]
            exact hp'_step r' (by simp at hr; omega)

  obtain ⟨wChain, hw_len, hw_nd, hw_0, hw_last, hw_sub_Vb, hw_step_Sb⟩ :=
    hWalkEx w_R hReach hwR_in_Vb

  let W : Finset (Fin K'.n) := wChain.toFinset

  have hSatW : ∀ s ∈ S'_b, (s ∩ W).Nonempty →
      ∃ r : ℕ, ∃ hr : r + 1 < wChain.length,
        s = ({wChain[r]'(Nat.lt_of_succ_lt hr), wChain[r + 1]'hr} : Finset (Fin K'.n)) := by
    intro s hs ⟨w, hw⟩
    have hw_s : w ∈ s := (Finset.mem_inter.mp hw).1
    have hw_in : w ∈ wChain := List.mem_toFinset.mp (Finset.mem_inter.mp hw).2
    obtain ⟨k, hk_lt, rfl⟩ := List.mem_iff_getElem.mp hw_in
    have hs_filt : s ∈ S'_b.filter (fun s' => wChain[k]'hk_lt ∈ s') :=
      Finset.mem_filter.mpr ⟨hs, hw_s⟩
    by_cases hm1 : wChain.length = 1
    · exfalso
      have hk0 : k = 0 := by omega
      have hw0_eq : wChain[k]'hk_lt = w_R := by
        have h : wChain[k]'hk_lt = wChain[0]'(by omega) := by simp only [hk0]
        exact h.trans (hw_0 (by omega))
      have hwR_eq_wL : w_R = w_L := by
        have h1 := hw_0 (by omega)
        have h2 := hw_last (by omega)
        simp only [hm1, Nat.sub_self] at h2
        exact h1.symm.trans h2
      have hDeg0 := hDegVb w_R hwR_in_Vb
      have hIfR : (if w_R = w_R then 1 else 0) = 1 := by simp
      have hIfL : (if w_R = w_L then 1 else 0) = 1 := by simp [hwR_eq_wL]
      rw [hIfR, hIfL] at hDeg0
      have hCard0 : (S'_b.filter (fun s' => w_R ∈ s')).card = 0 := by omega
      rw [hw0_eq] at hs_filt
      have hPos : 0 < (S'_b.filter (fun s' => w_R ∈ s')).card := Finset.card_pos.mpr ⟨s, hs_filt⟩
      omega
    · have hm2 : 2 ≤ wChain.length := by omega
      have hwR_ne_wL : w_R ≠ w_L := by
        rw [← hw_0 (by omega), ← hw_last (by omega)]
        intro heq
        have hIdx := (hw_nd.getElem_inj_iff).mp heq
        omega
      by_cases hk0 : k = 0
      · subst hk0
        have hw0_eq : wChain[0]'hk_lt = w_R := hw_0 hk_lt
        rw [hw0_eq] at hs_filt
        have hDeg := hDegVb w_R hwR_in_Vb
        simp only [↓reduceIte, hwR_ne_wL] at hDeg
        have hCard1 : (S'_b.filter (fun s' => w_R ∈ s')).card ≤ 1 := by omega
        let e0 : Finset (Fin K'.n) := {wChain[0]'(by omega), wChain[1]'(by omega)}
        have he0_filt : e0 ∈ S'_b.filter (fun s' => w_R ∈ s') :=
          Finset.mem_filter.mpr ⟨hw_step_Sb 0 (by omega), by simp [e0, hw0_eq]⟩
        exact ⟨0, by omega, Finset.card_le_one.mp hCard1 s hs_filt e0 he0_filt⟩
      · by_cases hkL : k = wChain.length - 1
        · have hwL_eq : wChain[k]'hk_lt = w_L := by
            have h : wChain[k]'hk_lt = wChain[wChain.length - 1]'(by omega) := by simp only [hkL]
            exact h.trans (hw_last (by omega))
          rw [hwL_eq] at hs_filt
          have hDeg := hDegVb w_L hwL_in_Vb
          simp only [↓reduceIte, hwR_ne_wL.symm] at hDeg
          have hCard1 : (S'_b.filter (fun s' => w_L ∈ s')).card ≤ 1 := by omega
          let r_last := wChain.length - 2
          have hr_last : r_last + 1 < wChain.length := by dsimp [r_last]; omega
          have hr_succ : r_last + 1 = wChain.length - 1 := by dsimp [r_last]; omega
          let eL' : Finset (Fin K'.n) := {wChain[r_last]'(by omega), wChain[r_last + 1]'hr_last}
          have heL'_wL : w_L ∈ eL' := by
            dsimp [eL']
            rw [Finset.mem_insert, Finset.mem_singleton]
            right
            have h : wChain[r_last + 1]'hr_last = wChain[wChain.length - 1]'(by omega) := by
              simp only [hr_succ]
            exact (h.trans (hw_last (by omega))).symm
          have heL'_filt : eL' ∈ S'_b.filter (fun s' => w_L ∈ s') :=
            Finset.mem_filter.mpr ⟨hw_step_Sb r_last hr_last, heL'_wL⟩
          exact ⟨r_last, hr_last, Finset.card_le_one.mp hCard1 s hs_filt eL' heL'_filt⟩
        · have hk_ne_R : wChain[k]'hk_lt ≠ w_R := by
            rw [← hw_0 (by omega)]
            intro heq
            exact hk0 ((hw_nd.getElem_inj_iff).mp heq)
          have hk_ne_L : wChain[k]'hk_lt ≠ w_L := by
            rw [← hw_last (by omega)]
            intro heq
            exact hkL ((hw_nd.getElem_inj_iff).mp heq)
          have hDeg := hDegVb (wChain[k]'hk_lt) (hw_sub_Vb _ (List.getElem_mem hk_lt))
          simp only [hk_ne_R, hk_ne_L, ↓reduceIte] at hDeg
          have hk_prev : (k - 1) + 1 < wChain.length := by omega
          have hk_next : k + 1 < wChain.length := by omega
          let e_prev : Finset (Fin K'.n) :=
            {wChain[k - 1]'(Nat.lt_of_succ_lt hk_prev), wChain[(k - 1) + 1]'hk_prev}
          let e_next : Finset (Fin K'.n) :=
            {wChain[k]'(Nat.lt_of_succ_lt hk_next), wChain[k + 1]'hk_next}
          have hIdxPrev : (k - 1) + 1 = k := by omega
          have he_prev_filt : e_prev ∈ S'_b.filter (fun s' => wChain[k]'hk_lt ∈ s') := by
            refine Finset.mem_filter.mpr ⟨hw_step_Sb (k - 1) hk_prev, ?_⟩
            dsimp [e_prev]
            rw [Finset.mem_insert, Finset.mem_singleton]
            right
            simp only [hIdxPrev]
          have he_next_filt : e_next ∈ S'_b.filter (fun s' => wChain[k]'hk_lt ∈ s') :=
            Finset.mem_filter.mpr ⟨hw_step_Sb k hk_next, by simp [e_next]⟩
          have he_ne : e_prev ≠ e_next := by
            intro heq
            have hmem : wChain[k - 1]'(Nat.lt_of_succ_lt hk_prev) ∈ e_next :=
              heq ▸ (by simp [e_prev])
            dsimp [e_next] at hmem
            rcases Finset.mem_insert.mp hmem with h1 | h2
            · have := (hw_nd.getElem_inj_iff).mp h1; omega
            · have := (hw_nd.getElem_inj_iff).mp (Finset.mem_singleton.mp h2); omega
          have hDeg2 : (S'_b.filter (fun s' => wChain[k]'hk_lt ∈ s')).card = 2 := by omega
          have hPairEq : ({e_prev, e_next} : Finset (Finset (Fin K'.n))) =
              S'_b.filter (fun s' => wChain[k]'hk_lt ∈ s') := by
            refine Finset.eq_of_subset_of_card_le ?_ ?_
            · intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact he_prev_filt
              · rw [Finset.mem_singleton.mp hx']; exact he_next_filt
            · rw [hDeg2, Finset.card_pair he_ne]
          rw [← hPairEq] at hs_filt
          rcases Finset.mem_insert.mp hs_filt with rfl | hs_next
          · exact ⟨k - 1, hk_prev, rfl⟩
          · exact ⟨k, hk_next, Finset.mem_singleton.mp hs_next⟩

  have hwR_in_W : w_R ∈ W := by
    rw [List.mem_toFinset, ← hw_0 (by omega)]
    exact List.getElem_mem (by omega)
  have hwL_in_W : w_L ∈ W := by
    rw [List.mem_toFinset, ← hw_last (by omega)]
    exact List.getElem_mem (by omega)

  have hVb_sub_W : V_b ⊆ W := by
    intro z₀ hz₀_Vb
    by_contra hz₀_notW
    let B := V_b \ W
    have hz₀_B : z₀ ∈ B := Finset.mem_sdiff.mpr ⟨hz₀_Vb, hz₀_notW⟩
    have hB_closed : ∀ a y : Fin K'.n,
        (∃ s ∈ E_uv, a ∈ s ∧ y ∈ s) → a ∈ B → y ∈ B := by
      rintro a y ⟨s, hs_E, ha_s, hy_s⟩ ha_B
      have ha_Vb : a ∈ V_b := (Finset.mem_sdiff.mp ha_B).1
      have ha_notW : a ∉ W := (Finset.mem_sdiff.mp ha_B).2
      have hne : (s ∩ V_b).Nonempty := ⟨a, Finset.mem_inter.mpr ⟨ha_s, ha_Vb⟩⟩
      rcases hBridgeIso s hs_E hne with hs_sub | rfl | rfl
      · have hs_Sb : s ∈ S'_b := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hs_E, hs_sub⟩
        refine Finset.mem_sdiff.mpr ⟨hs_sub hy_s, ?_⟩
        intro hy_W
        obtain ⟨r, hr, hs_eq⟩ := hSatW s hs_Sb ⟨y, Finset.mem_inter.mpr ⟨hy_s, hy_W⟩⟩
        rw [hs_eq] at ha_s
        rcases Finset.mem_insert.mp ha_s with rfl | ha_r1
        · exact ha_notW (List.mem_toFinset.mpr (List.getElem_mem (Nat.lt_of_succ_lt hr)))
        · rw [Finset.mem_singleton.mp ha_r1] at ha_notW
          exact ha_notW (List.mem_toFinset.mpr (List.getElem_mem hr))
      · exfalso
        rcases Finset.mem_insert.mp ha_s with rfl | ha_wR
        · exact hvR_not_Vb ha_Vb
        · rw [Finset.mem_singleton.mp ha_wR] at ha_notW
          exact ha_notW hwR_in_W
      · exfalso
        rcases Finset.mem_insert.mp ha_s with rfl | ha_wL
        · exact hvL_not_Vb ha_Vb
        · rw [Finset.mem_singleton.mp ha_wL] at ha_notW
          exact ha_notW hwL_in_W
    have hz₀_Vuv : z₀ ∈ V_uv := (Finset.mem_filter.mp hz₀_Vb).1
    have hPath := hConn_uv.2 z₀ hz₀_Vuv v_R hvR_in_Vuv
    have hvR_in_B : v_R ∈ B := by
      refine Relation.ReflTransGen.head_induction_on hPath ?_ ?_ hz₀_B
      · exact fun h => h
      · intro a c hstep _ ih ha_B
        exact ih (hB_closed a c hstep ha_B)
    exact hvR_not_Vb (Finset.mem_sdiff.mp hvR_in_B).1

  
  have hMidTetEx : ∀ i : Fin (wChain.length - 1),
      ∃ t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n,
        t ∈ K'.tets ∧ zhTetFinset t =
          {v_u, v_v, wChain[i.val]'(by omega), wChain[i.val + 1]'(by omega)} := by
    intro i
    have hr : i.val + 1 < wChain.length := by omega
    have hs_Sb := hw_step_Sb i.val hr
    have hs_E : ({wChain[i.val]'(Nat.lt_of_succ_lt hr), wChain[i.val + 1]'hr} : Finset (Fin K'.n)) ∈ E_uv :=
      List.mem_toFinset.mp (Finset.mem_filter.mp hs_Sb).1
    obtain ⟨_, t, ht_mem, _, _, ht_union⟩ := hLift_Euv _ hs_E
    refine ⟨t, ht_mem, ?_⟩
    rw [ht_union]
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto

  obtain ⟨t_mid, ht_mid_spec⟩ := Classical.axiomOfChoice hMidTetEx
  have ht_mid_mem : ∀ i : Fin (wChain.length - 1), t_mid i ∈ K'.tets :=
    fun i => (ht_mid_spec i).1
  have ht_mid_set : ∀ i : Fin (wChain.length - 1),
      zhTetFinset (t_mid i) =
        {v_u, v_v, wChain[i.val]'(by omega), wChain[i.val + 1]'(by omega)} :=
    fun i => (ht_mid_spec i).2

  obtain ⟨tChain, htChain_def⟩ :
      ∃ tChain : List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n),
        tChain = [t_R] ++ List.ofFn t_mid ++ [t_L] := ⟨_, rfl⟩

  have ht_len : tChain.length = wChain.length + 1 := by
    simp only [htChain_def, List.length_append, List.length_singleton, List.length_ofFn]
    omega

  have ht_get_0 : ∀ h0 : 0 < tChain.length, tChain[0]'h0 = t_R := by
    intro _
    simp [htChain_def]

  have ht_get_mid : ∀ (r : ℕ) (hr : r + 1 < wChain.length) (htr : r + 1 < tChain.length),
      tChain[r + 1]'htr = t_mid ⟨r, by omega⟩ := by
    intro r hr htr
    have hEq : tChain = t_R :: (List.ofFn t_mid ++ [t_L]) := htChain_def
    have htr' : r + 1 < (t_R :: (List.ofFn t_mid ++ [t_L])).length := hEq ▸ htr
    have htr_tail : r < (List.ofFn t_mid ++ [t_L]).length := by
      rw [List.length_cons] at htr'; omega
    calc tChain[r + 1]'htr
        = (t_R :: (List.ofFn t_mid ++ [t_L]))[r + 1]'htr' := by simp only [hEq]
      _ = (List.ofFn t_mid ++ [t_L])[r]'htr_tail :=
          List.getElem_cons_succ _ _ _ _
      _ = (List.ofFn t_mid)[r]'(by rw [List.length_ofFn]; omega) :=
          List.getElem_append_left (by rw [List.length_ofFn]; omega)
      _ = t_mid ⟨r, by omega⟩ := List.getElem_ofFn _

  have ht_get_last : ∀ hL : tChain.length - 1 < tChain.length,
      tChain[tChain.length - 1]'hL = t_L := by
    intro hL
    have hIdx : ([t_R] ++ List.ofFn t_mid).length ≤ tChain.length - 1 := by
      simp only [ht_len, List.length_append, List.length_singleton, List.length_ofFn]; omega
    have hSub : (tChain.length - 1) - ([t_R] ++ List.ofFn t_mid).length = 0 := by
      simp only [ht_len, List.length_append, List.length_singleton, List.length_ofFn]; omega
    have hL' : tChain.length - 1 < (([t_R] ++ List.ofFn t_mid) ++ [t_L]).length :=
      htChain_def ▸ hL
    calc tChain[tChain.length - 1]'hL
        = (([t_R] ++ List.ofFn t_mid) ++ [t_L])[tChain.length - 1]'hL' := by
            simp only [htChain_def]
      _ = [t_L][(tChain.length - 1) - ([t_R] ++ List.ofFn t_mid).length]'(by
            rw [hSub]; exact Nat.zero_lt_one) :=
            List.getElem_append_right hIdx
      _ = t_L := by simp only [hSub, List.getElem_singleton]

  have ht_mem_iff : ∀ t, t ∈ tChain ↔ (t = t_R ∨ (∃ i, t = t_mid i) ∨ t = t_L) := by
    intro t
    rw [htChain_def, List.mem_append, List.mem_append, List.mem_singleton, List.mem_singleton,
      List.mem_ofFn]
    constructor
    · rintro ((rfl | ⟨i, rfl⟩) | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨i, rfl⟩)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | ⟨i, rfl⟩ | rfl)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr ⟨i, rfl⟩)
      · exact Or.inr rfl

  clear htChain_def ht_mid_spec hMidTetEx hWalkEx hReach hwL_in_A hA_closed hwR_in_A Adj_b A
    hDegVb he_L_not_Sb he_R_not_Sb he_RL_ne hDegStot e_R e_L lkTris hSurf_vu hvv_in_lkVerts
    hLkEdgesEq hConn_uv hDeg2_uv hNd_Euv

  have ht_R_set4 : zhTetFinset t_R = {vMap τ_R.1, vMap τ_R.2.1, vMap τ_R.2.2, w_R} := by
    rw [ht_R_set]
    ext x
    dsimp only [f_R]
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => by rcases h with (rfl | rfl | rfl) | rfl <;> simp,
           fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩

  have ht_L_set4 : zhTetFinset t_L = {vMap τ_L.1, vMap τ_L.2.1, vMap τ_L.2.2, w_L} := by
    rw [ht_L_set]
    ext x
    dsimp only [f_L]
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => by rcases h with (rfl | rfl | rfl) | rfl <;> simp,
           fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩

  have hChainValid : IsFC1CEdgeLinkChain K' σ'_side N₂ tris₂ vMap u v b tChain wChain := by
    refine ⟨huv, by omega, ht_len.symm, ?_, hw_nd, ?_, ?_, ?_, ?_, ?_⟩
    · 
      rw [List.nodup_iff_injective_getElem]
      have hLtFalse : ∀ {i j : ℕ} (hi : i < tChain.length) (hj : j < tChain.length),
          i < j → zhTetFinset (tChain[i]'hi) = zhTetFinset (tChain[j]'hj) → False := by
        intro i j hi hj hij hSetEq
        by_cases hi0 : i = 0
        · subst hi0
          have hvR_in_j : v_R ∈ zhTetFinset (tChain[j]'hj) := by
            rw [← hSetEq, ht_get_0 hi, ht_R_set, hfR_eq]
            simp
          by_cases hjL : j = tChain.length - 1
          · have hEqJ : tChain[j]'hj = tChain[tChain.length - 1]'(by omega) := by simp only [hjL]
            rw [hEqJ, ht_get_last, ht_L_set, hfL_eq] at hvR_in_j
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hvR_in_j
            rcases hvR_in_j with (h1 | h2 | h3) | h4
            · exact hvR_u h1
            · exact hvR_v h2
            · exact hvR_L h3
            · exact hw_L_notC (h4 ▸ hv_R_inC)
          · let r := j - 1
            have hr_eq : r + 1 = j := by dsimp [r]; omega
            have hr_lt : r + 1 < wChain.length := by omega
            have hEqJ : tChain[j]'hj = tChain[r + 1]'(by omega) := by simp only [hr_eq]
            rw [hEqJ, ht_get_mid r hr_lt, ht_mid_set] at hvR_in_j
            simp only [Finset.mem_insert, Finset.mem_singleton] at hvR_in_j
            rcases hvR_in_j with h1 | h2 | h3 | h4
            · exact hvR_u h1
            · exact hvR_v h2
            · exact (Finset.mem_filter.mp (hw_sub_Vb _ (List.getElem_mem _))).2.1 (h3 ▸ hv_R_inC)
            · exact (Finset.mem_filter.mp (hw_sub_Vb _ (List.getElem_mem _))).2.1 (h4 ▸ hv_R_inC)
        · by_cases hjL : j = tChain.length - 1
          · have hvL_in_i : v_L ∈ zhTetFinset (tChain[i]'hi) := by
              have hEqJ : tChain[j]'hj = tChain[tChain.length - 1]'(by omega) := by simp only [hjL]
              rw [hSetEq, hEqJ, ht_get_last, ht_L_set, hfL_eq]
              simp
            let r := i - 1
            have hr_eq : r + 1 = i := by dsimp [r]; omega
            have hr_lt : r + 1 < wChain.length := by omega
            have hEqI : tChain[i]'hi = tChain[r + 1]'(by omega) := by simp only [hr_eq]
            rw [hEqI, ht_get_mid r hr_lt, ht_mid_set] at hvL_in_i
            simp only [Finset.mem_insert, Finset.mem_singleton] at hvL_in_i
            rcases hvL_in_i with h1 | h2 | h3 | h4
            · exact hvL_u h1
            · exact hvL_v h2
            · exact (Finset.mem_filter.mp (hw_sub_Vb _ (List.getElem_mem _))).2.1 (h3 ▸ hv_L_inC)
            · exact (Finset.mem_filter.mp (hw_sub_Vb _ (List.getElem_mem _))).2.1 (h4 ▸ hv_L_inC)
          · let r₁ := i - 1
            let r₂ := j - 1
            have hr₁_eq : r₁ + 1 = i := by dsimp [r₁]; omega
            have hr₂_eq : r₂ + 1 = j := by dsimp [r₂]; omega
            have hr₁_lt : r₁ + 1 < wChain.length := by omega
            have hr₂_lt : r₂ + 1 < wChain.length := by omega
            have hEqI : tChain[i]'hi = tChain[r₁ + 1]'(by omega) := by simp only [hr₁_eq]
            have hEqJ : tChain[j]'hj = tChain[r₂ + 1]'(by omega) := by simp only [hr₂_eq]
            rw [hEqI, hEqJ, ht_get_mid r₁ hr₁_lt, ht_get_mid r₂ hr₂_lt,
              ht_mid_set, ht_mid_set] at hSetEq
            have hmem : wChain[r₁]'(by omega) ∈
                ({v_u, v_v, wChain[r₂]'(by omega), wChain[r₂ + 1]'hr₂_lt} : Finset (Fin K'.n)) :=
              hSetEq ▸ (by simp)
            have hw₁_notC : wChain[r₁]'(by omega) ∉ C'₁ :=
              (Finset.mem_filter.mp (hw_sub_Vb _ (List.getElem_mem _))).2.1
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h1 | h2 | h3 | h4
            · exact hw₁_notC (h1 ▸ hv_u_inC)
            · exact hw₁_notC (h2 ▸ hv_v_inC)
            · have := (hw_nd.getElem_inj_iff).mp h3; omega
            · have := (hw_nd.getElem_inj_iff).mp h4; omega
      intro ⟨i, hi⟩ ⟨j, hj⟩ hEq
      simp only [List.length_map] at hi hj
      simp only [List.getElem_map] at hEq
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact False.elim (hLtFalse hi hj hlt hEq)
      · rfl
      · exact False.elim (hLtFalse hj hi hgt hEq.symm)
    · 
      intro w hw
      exact (Finset.mem_filter.mp (hw_sub_Vb w hw)).2
    · 
      intro t
      constructor
      · rintro ⟨ht_in, ht_sub, z, hz_sdiff, hz_sgn⟩
        have hz_t : z ∈ zhTetFinset t := (Finset.mem_sdiff.mp hz_sdiff).1
        have hz_notC : z ∉ C'₁ := (Finset.mem_sdiff.mp hz_sdiff).2
        let s := zhTetFinset t \ {v_u, v_v}
        have hs_E : s ∈ E_uv :=
          List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht_in, decide_eq_true ht_sub⟩, rfl⟩
        have hz_s : z ∈ s := Finset.mem_sdiff.mpr ⟨hz_t, by
          intro huv_mem
          rcases Finset.mem_insert.mp huv_mem with rfl | hz_vv
          · exact hz_notC hv_u_inC
          · rw [Finset.mem_singleton.mp hz_vv] at hz_notC
            exact hz_notC hv_v_inC⟩
        have hz_Vb : z ∈ V_b := Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ z, s, hs_E, hz_s⟩, hz_notC, hz_sgn⟩
        rcases hBridgeIso s hs_E ⟨z, Finset.mem_inter.mpr ⟨hz_s, hz_Vb⟩⟩ with hs_sub | hs_R | hs_L
        · have hs_Sb : s ∈ S'_b := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hs_E, hs_sub⟩
          obtain ⟨r, hr, hs_eq⟩ :=
            hSatW s hs_Sb ⟨z, Finset.mem_inter.mpr ⟨hz_s, hVb_sub_W hz_Vb⟩⟩
          have ht_set_eq : zhTetFinset t = zhTetFinset (t_mid ⟨r, by omega⟩) := by
            rw [ht_mid_set, ← Finset.union_sdiff_of_subset ht_sub]
            change ({v_u, v_v} : Finset (Fin K'.n)) ∪ s = _
            rw [hs_eq]
            ext x
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun h => by rcases h with (rfl | rfl) | (rfl | rfl) <;> simp,
                   fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩
          have ht_eq := hNodupMapInj zhTetFinset hTetsMapNd ht_in (ht_mid_mem ⟨r, by omega⟩) ht_set_eq
          exact (ht_mem_iff t).mpr (Or.inr (Or.inl ⟨⟨r, by omega⟩, ht_eq⟩))
        · have ht_set_eq : zhTetFinset t = zhTetFinset t_R := by
            rw [ht_R_set, hfR_eq, ← Finset.union_sdiff_of_subset ht_sub]
            change ({v_u, v_v} : Finset (Fin K'.n)) ∪ s = _
            rw [hs_R]
            ext x
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun h => by rcases h with (rfl | rfl) | (rfl | rfl) <;> simp,
                   fun h => by rcases h with (rfl | rfl | rfl) | rfl <;> simp⟩
          have ht_eq := hNodupMapInj zhTetFinset hTetsMapNd ht_in ht_R_mem ht_set_eq
          exact (ht_mem_iff t).mpr (Or.inl ht_eq)
        · have ht_set_eq : zhTetFinset t = zhTetFinset t_L := by
            rw [ht_L_set, hfL_eq, ← Finset.union_sdiff_of_subset ht_sub]
            change ({v_u, v_v} : Finset (Fin K'.n)) ∪ s = _
            rw [hs_L]
            ext x
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun h => by rcases h with (rfl | rfl) | (rfl | rfl) <;> simp,
                   fun h => by rcases h with (rfl | rfl | rfl) | rfl <;> simp⟩
          have ht_eq := hNodupMapInj zhTetFinset hTetsMapNd ht_in ht_L_mem ht_set_eq
          exact (ht_mem_iff t).mpr (Or.inr (Or.inr ht_eq))
      · intro ht_mem
        rcases (ht_mem_iff t).mp ht_mem with rfl | ⟨i, rfl⟩ | rfl
        · refine ⟨ht_R_mem, ?_, w_R, ?_, hw_R_sgn⟩
          · rw [ht_R_set, hfR_eq]
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · simp [v_u]
            · rw [Finset.mem_singleton.mp hx']; simp [v_v]
          · exact Finset.mem_sdiff.mpr ⟨by rw [ht_R_set]; simp, hw_R_notC⟩
        · have hw_i_Vb := hw_sub_Vb _ (List.getElem_mem (by omega : i.val < wChain.length))
          refine ⟨ht_mid_mem i, ?_, wChain[i.val]'(by omega), ?_,
            (Finset.mem_filter.mp hw_i_Vb).2.2⟩
          · rw [ht_mid_set i]
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · simp [v_u]
            · rw [Finset.mem_singleton.mp hx']; simp [v_v]
          · exact Finset.mem_sdiff.mpr ⟨by rw [ht_mid_set i]; simp,
              (Finset.mem_filter.mp hw_i_Vb).2.1⟩
        · refine ⟨ht_L_mem, ?_, w_L, ?_, hw_L_sgn⟩
          · rw [ht_L_set, hfL_eq]
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · simp [v_u]
            · rw [Finset.mem_singleton.mp hx']; simp [v_v]
          · exact Finset.mem_sdiff.mpr ⟨by rw [ht_L_set]; simp, hw_L_notC⟩
    · 
      intro τ_R' hτ_R' hvu_R' h0 hw0
      rw [hτ_R_uniq τ_R' hτ_R' hvu_R', ht_get_0 h0, hw_0 hw0]
      exact ht_R_set4
    · 
      intro r hr htr
      rw [ht_get_mid r hr htr, ht_mid_set ⟨r, by omega⟩]
    · 
      intro τ_L' hτ_L' huv_L' hL hwL
      rw [hτ_L_uniq τ_L' hτ_L' huv_L', ht_get_last hL, hw_last hwL]
      exact ht_L_set4

  constructor
  · exact ⟨tChain, wChain, hChainValid⟩
  · 
    clear hChainValid ht_L_set4 ht_R_set4 ht_mem_iff ht_get_last ht_get_mid ht_get_0 ht_len
      tChain ht_mid_set ht_mid_mem t_mid hVb_sub_W hwL_in_W hwR_in_W hSatW W
      hw_step_Sb hw_sub_Vb hw_last hw_0 hw_nd hw_len wChain S'_b S_tot
      hBridgeIso hFullLinkC hWingPinL hWingPinR hvL_not_Vb hvR_not_Vb hwL_in_Vb hwR_in_Vb
      hvL_in_Vuv hvR_in_Vuv he_L_opp_in he_L_in he_R_opp_in he_R_in hWingEdgeMem V_b
      hLift_Euv hNoBdry_vu hvv_in_tR hvu_in_tR V_uv E_uv
    intro t₁ w₁ t₂ w₂ hC₁ hC₂
    rcases hC₁ with ⟨_, ht₁_len2, hlen₁, ht₁_map_nd, hw₁_nd, hw₁_out, ht₁_iff, h₁_first, h₁_mid, h₁_last⟩
    rcases hC₂ with ⟨_, ht₂_len2, hlen₂, ht₂_map_nd, hw₂_nd, hw₂_out, ht₂_iff, h₂_first, h₂_mid, h₂_last⟩

    have ht₁_nd : t₁.Nodup := List.Nodup.of_map zhTetFinset ht₁_map_nd
    have ht₂_nd : t₂.Nodup := List.Nodup.of_map zhTetFinset ht₂_map_nd
    have ht_toFinset_eq : t₁.toFinset = t₂.toFinset := by
      ext t
      rw [List.mem_toFinset, List.mem_toFinset, ← ht₁_iff t, ← ht₂_iff t]
    have ht_len_eq : t₁.length = t₂.length := by
      rw [← List.toFinset_card_of_nodup ht₁_nd, ht_toFinset_eq, List.toFinset_card_of_nodup ht₂_nd]
    have hw_len_eq : w₁.length = w₂.length := by omega

    have hv_u_in_fR : v_u ∈ f_R := by rw [hfR_eq]; simp
    have hv_v_in_fR : v_v ∈ f_R := by rw [hfR_eq]; simp
    have hv_u_in_fL : v_u ∈ f_L := by rw [hfL_eq]; simp
    have hv_v_in_fL : v_v ∈ f_L := by rw [hfL_eq]; simp
    have hSubInsert4 : ∀ {x₁ x₂ x₃ x₄ y : Fin K'.n},
        y ∈ ({x₁, x₂, x₃} : Finset (Fin K'.n)) →
        y ∈ ({x₁, x₂, x₃, x₄} : Finset (Fin K'.n)) := by
      intro x₁ x₂ x₃ x₄ y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢
      rcases hy with rfl | rfl | rfl <;> simp

    have hTetsNd : K'.tets.Nodup := List.Nodup.of_map zhTetFinset hTetsMapNd
    have hFacePigeon : ∀ (g : Finset (Fin K'.n))
        (a b₁ b₂ : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n),
        g.card = 3 →
        a ∈ K'.tets → b₁ ∈ K'.tets → b₂ ∈ K'.tets →
        g ⊆ zhTetFinset a → g ⊆ zhTetFinset b₁ → g ⊆ zhTetFinset b₂ →
        b₁ ≠ a → b₂ ≠ a → b₁ = b₂ := by
      intro g a b₁ b₂ hg_card ha hb₁ hb₂ hga hgb₁ hgb₂ hb₁a hb₂a
      let L_g := K'.tets.filter (fun t => decide (g ⊆ zhTetFinset t))
      have hLg_nd : L_g.Nodup := hTetsNd.filter _
      have hLg_len : L_g.length ≤ 2 := by
        dsimp only [L_g]
        rcases hFaceMult g hg_card ⟨a, ha, hga⟩ with h1 | h2 <;> omega
      exact hNodupLen2Pigeon hLg_nd hLg_len
        (List.mem_filter.mpr ⟨ha, decide_eq_true hga⟩)
        (List.mem_filter.mpr ⟨hb₁, decide_eq_true hgb₁⟩)
        (List.mem_filter.mpr ⟨hb₂, decide_eq_true hgb₂⟩)
        hb₁a hb₂a

    have hStepSync : ∀ r : ℕ, ∀ hr₁ : r < w₁.length, ∀ hr₂ : r < w₂.length,
        ∀ htr₁ : r < t₁.length, ∀ htr₂ : r < t₂.length,
        t₁[r]'htr₁ = t₂[r]'htr₂ ∧ w₁[r]'hr₁ = w₂[r]'hr₂ := by
      intro r
      induction r with
      | zero =>
        intro hr₁ hr₂ htr₁ htr₂
        have ht₁0_mem : t₁[0]'htr₁ ∈ K'.tets := ((ht₁_iff _).mpr (List.getElem_mem htr₁)).1
        have ht₂0_mem : t₂[0]'htr₂ ∈ K'.tets := ((ht₂_iff _).mpr (List.getElem_mem htr₂)).1
        have hset₁ : zhTetFinset (t₁[0]'htr₁) = {vMap τ_R.1, vMap τ_R.2.1, vMap τ_R.2.2, w₁[0]'hr₁} :=
          h₁_first τ_R hτ_R hvu_R htr₁ hr₁
        have hset₂ : zhTetFinset (t₂[0]'htr₂) = {vMap τ_R.1, vMap τ_R.2.1, vMap τ_R.2.2, w₂[0]'hr₂} :=
          h₂_first τ_R hτ_R hvu_R htr₂ hr₂
        have hfR_sub₁ : f_R ⊆ zhTetFinset (t₁[0]'htr₁) := by
          rw [hset₁]; exact fun _ hx => hSubInsert4 hx
        have hfR_sub₂ : f_R ⊆ zhTetFinset (t₂[0]'htr₂) := by
          rw [hset₂]; exact fun _ hx => hSubInsert4 hx
        have hfR_sub_opp : f_R ⊆ zhTetFinset t_R_opp := by rw [ht_R_opp_set]; exact Finset.subset_union_left
        have hw₁0_out := hw₁_out (w₁[0]'hr₁) (List.getElem_mem hr₁)
        have hw₂0_out := hw₂_out (w₂[0]'hr₂) (List.getElem_mem hr₂)
        have hne₁_opp : t₁[0]'htr₁ ≠ t_R_opp := by
          intro heq
          have hw_in : w₁[0]'hr₁ ∈ zhTetFinset t_R_opp := by
            rw [← heq, hset₁]; simp
          rw [ht_R_opp_set] at hw_in
          rcases Finset.mem_union.mp hw_in with h_in_fR | h_eq_opp
          · exact hw₁0_out.1 (hfR_subC h_in_fR)
          · rw [Finset.mem_singleton.mp h_eq_opp] at hw₁0_out
            exact hsgn_ne_opp (hw₁0_out.2.symm.trans hw_R_opp_sgn)
        have hne₂_opp : t₂[0]'htr₂ ≠ t_R_opp := by
          intro heq
          have hw_in : w₂[0]'hr₂ ∈ zhTetFinset t_R_opp := by
            rw [← heq, hset₂]; simp
          rw [ht_R_opp_set] at hw_in
          rcases Finset.mem_union.mp hw_in with h_in_fR | h_eq_opp
          · exact hw₂0_out.1 (hfR_subC h_in_fR)
          · rw [Finset.mem_singleton.mp h_eq_opp] at hw₂0_out
            exact hsgn_ne_opp (hw₂0_out.2.symm.trans hw_R_opp_sgn)
        have ht0_eq : t₁[0]'htr₁ = t₂[0]'htr₂ :=
          hFacePigeon f_R t_R_opp (t₁[0]'htr₁) (t₂[0]'htr₂) hfR_card
            ht_R_opp_mem ht₁0_mem ht₂0_mem hfR_sub_opp hfR_sub₁ hfR_sub₂ hne₁_opp hne₂_opp
        have hw0_eq : w₁[0]'hr₁ = w₂[0]'hr₂ := by
          have hw_in : w₁[0]'hr₁ ∈ zhTetFinset (t₂[0]'htr₂) := by
            rw [← ht0_eq, hset₁]; simp
          rw [hset₂] at hw_in
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
          rcases hw_in with h1 | h2 | h3 | h4
          · exact False.elim (hw₁0_out.1 (h1 ▸ Finset.mem_image_of_mem vMap (Finset.mem_univ _)))
          · exact False.elim (hw₁0_out.1 (h2 ▸ Finset.mem_image_of_mem vMap (Finset.mem_univ _)))
          · exact False.elim (hw₁0_out.1 (h3 ▸ Finset.mem_image_of_mem vMap (Finset.mem_univ _)))
          · exact h4
        exact ⟨ht0_eq, hw0_eq⟩
      | succ r ih =>
        intro hr₁ hr₂ htr₁ htr₂
        obtain ⟨ht_r, hw_r⟩ := ih (Nat.lt_of_succ_lt hr₁) (Nat.lt_of_succ_lt hr₂)
          (Nat.lt_of_succ_lt htr₁) (Nat.lt_of_succ_lt htr₂)
        let w := w₁[r]'(Nat.lt_of_succ_lt hr₁)
        have hw_out := hw₁_out w (List.getElem_mem _)
        let g_r : Finset (Fin K'.n) := {v_u, v_v, w}
        have hgr_card : g_r.card = 3 :=
          hCard3 hv_uv (fun h => hw_out.1 (h ▸ hv_u_inC)) (fun h => hw_out.1 (h ▸ hv_v_inC))
        have ht₁r_mem : t₁[r]'(Nat.lt_of_succ_lt htr₁) ∈ K'.tets :=
          ((ht₁_iff _).mpr (List.getElem_mem _)).1
        have ht₁s_mem : t₁[r + 1]'htr₁ ∈ K'.tets := ((ht₁_iff _).mpr (List.getElem_mem _)).1
        have ht₂s_mem : t₂[r + 1]'htr₂ ∈ K'.tets := ((ht₂_iff _).mpr (List.getElem_mem _)).1
        have hgr_sub_r : g_r ⊆ zhTetFinset (t₁[r]'(Nat.lt_of_succ_lt htr₁)) := by
          rcases r with _ | r'
          · rw [h₁_first τ_R hτ_R hvu_R (Nat.lt_of_succ_lt htr₁) (Nat.lt_of_succ_lt hr₁)]
            intro z hz
            simp only [g_r, Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl
            · exact hSubInsert4 hv_u_in_fR
            · exact hSubInsert4 hv_v_in_fR
            · simp [w]
          · rw [h₁_mid r' (Nat.lt_of_succ_lt hr₁) (Nat.lt_of_succ_lt htr₁)]
            intro z hz
            simp only [g_r, Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl <;> simp [v_u, v_v, w]
        have hset₁s := h₁_mid r hr₁ htr₁
        have hset₂s := h₂_mid r hr₂ htr₂
        have hgr_sub₁ : g_r ⊆ zhTetFinset (t₁[r + 1]'htr₁) := by
          rw [hset₁s]; intro z hz
          simp only [g_r, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> simp [v_u, v_v, w]
        have hgr_sub₂ : g_r ⊆ zhTetFinset (t₂[r + 1]'htr₂) := by
          rw [hset₂s, ← hw_r]; intro z hz
          simp only [g_r, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> simp [v_u, v_v, w]
        have hne₁ : t₁[r + 1]'htr₁ ≠ t₁[r]'(Nat.lt_of_succ_lt htr₁) := by
          intro heq; have := (ht₁_nd.getElem_inj_iff).mp heq; omega
        have hne₂ : t₂[r + 1]'htr₂ ≠ t₁[r]'(Nat.lt_of_succ_lt htr₁) := by
          rw [ht_r]; intro heq; have := (ht₂_nd.getElem_inj_iff).mp heq; omega
        have hts_eq : t₁[r + 1]'htr₁ = t₂[r + 1]'htr₂ :=
          hFacePigeon g_r (t₁[r]'(Nat.lt_of_succ_lt htr₁)) (t₁[r + 1]'htr₁) (t₂[r + 1]'htr₂)
            hgr_card ht₁r_mem ht₁s_mem ht₂s_mem hgr_sub_r hgr_sub₁ hgr_sub₂ hne₁ hne₂
        have hws_eq : w₁[r + 1]'hr₁ = w₂[r + 1]'hr₂ := by
          have hw₁s_out := hw₁_out (w₁[r + 1]'hr₁) (List.getElem_mem hr₁)
          have hmem : w₁[r + 1]'hr₁ ∈ zhTetFinset (t₂[r + 1]'htr₂) := by
            rw [← hts_eq, hset₁s]; simp
          rw [hset₂s, ← hw_r] at hmem
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h1 | h2 | h3 | h4
          · exact False.elim (hw₁s_out.1 (h1 ▸ hv_u_inC))
          · exact False.elim (hw₁s_out.1 (h2 ▸ hv_v_inC))
          · exfalso; have := (hw₁_nd.getElem_inj_iff).mp h3; omega
          · exact h4
        exact ⟨hts_eq, hws_eq⟩

    have hw_eq : w₁ = w₂ :=
      List.ext_getElem hw_len_eq (fun i hi₁ hi₂ =>
        (hStepSync i hi₁ hi₂ (by omega) (by omega)).2)

    have ht_last_eq :
        t₁[t₁.length - 1]'(by omega) = t₂[t₂.length - 1]'(by omega) := by
      let r := w₁.length - 1
      have hr₁ : r < w₁.length := by dsimp [r]; omega
      have hr₂ : r < w₂.length := by dsimp [r]; omega
      have htr₁ : r < t₁.length := by omega
      have htr₂ : r < t₂.length := by omega
      obtain ⟨ht_r, hw_r⟩ := hStepSync r hr₁ hr₂ htr₁ htr₂
      let w := w₁[r]'hr₁
      have hw_out := hw₁_out w (List.getElem_mem hr₁)
      let g_r : Finset (Fin K'.n) := {v_u, v_v, w}
      have hgr_card : g_r.card = 3 :=
        hCard3 hv_uv (fun h => hw_out.1 (h ▸ hv_u_inC)) (fun h => hw_out.1 (h ▸ hv_v_inC))
      have ht₁r_mem : t₁[r]'htr₁ ∈ K'.tets := ((ht₁_iff _).mpr (List.getElem_mem htr₁)).1
      have ht₁L_mem : t₁[t₁.length - 1]'(by omega) ∈ K'.tets :=
        ((ht₁_iff _).mpr (List.getElem_mem _)).1
      have ht₂L_mem : t₂[t₂.length - 1]'(by omega) ∈ K'.tets :=
        ((ht₂_iff _).mpr (List.getElem_mem _)).1
      have hgr_sub_r : g_r ⊆ zhTetFinset (t₁[r]'htr₁) := by
        by_cases hr0 : r = 0
        · have hEqT : t₁[r]'htr₁ = t₁[0]'(by omega) := by simp only [hr0]
          have hEqW : w = w₁[0]'(by omega) := by dsimp [w]; simp only [hr0]
          rw [hEqT, h₁_first τ_R hτ_R hvu_R (by omega) (by omega)]
          intro z hz
          simp only [g_r, hEqW, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact hSubInsert4 hv_u_in_fR
          · exact hSubInsert4 hv_v_in_fR
          · simp
        · let r' := r - 1
          have hr'_eq : r' + 1 = r := by dsimp [r']; omega
          have hEqT : t₁[r]'htr₁ = t₁[r' + 1]'(by omega) := by simp only [hr'_eq]
          have hEqW : w = w₁[r' + 1]'(by omega) := by dsimp [w]; simp only [hr'_eq]
          rw [hEqT, h₁_mid r' (by omega) (by omega)]
          intro z hz
          simp only [g_r, hEqW, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> simp [v_u, v_v]
      have hgr_sub₁ : g_r ⊆ zhTetFinset (t₁[t₁.length - 1]'(by omega)) := by
        rw [h₁_last τ_L hτ_L huv_L (by omega) hr₁]
        intro z hz
        simp only [g_r, w, r, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact hSubInsert4 hv_u_in_fL
        · exact hSubInsert4 hv_v_in_fL
        · simp
      have hgr_sub₂ : g_r ⊆ zhTetFinset (t₂[t₂.length - 1]'(by omega)) := by
        have hw₂_idx : w₂[w₂.length - 1]'(by omega) = w := by
          have h : w₂[w₂.length - 1]'(by omega) = w₂[r]'hr₂ := by simp only [r, hw_len_eq]
          exact h.trans hw_r.symm
        rw [h₂_last τ_L hτ_L huv_L (by omega) (by omega), hw₂_idx]
        intro z hz
        simp only [g_r, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact hSubInsert4 hv_u_in_fL
        · exact hSubInsert4 hv_v_in_fL
        · simp
      have hne₁ : t₁[t₁.length - 1]'(by omega) ≠ t₁[r]'htr₁ := by
        intro heq; have := (ht₁_nd.getElem_inj_iff).mp heq; dsimp [r] at this; omega
      have hne₂ : t₂[t₂.length - 1]'(by omega) ≠ t₁[r]'htr₁ := by
        rw [ht_r]; intro heq; have := (ht₂_nd.getElem_inj_iff).mp heq; dsimp [r] at this; omega
      exact hFacePigeon g_r (t₁[r]'htr₁) (t₁[t₁.length - 1]'(by omega))
        (t₂[t₂.length - 1]'(by omega)) hgr_card ht₁r_mem ht₁L_mem ht₂L_mem
        hgr_sub_r hgr_sub₁ hgr_sub₂ hne₁ hne₂

    have ht_eq : t₁ = t₂ := by
      refine List.ext_getElem ht_len_eq (fun i hi₁ hi₂ => ?_)
      by_cases hiw : i < w₁.length
      · exact (hStepSync i hiw (by omega) hi₁ hi₂).1
      · have hiL₁ : i = t₁.length - 1 := by omega
        have hiL₂ : i = t₂.length - 1 := by omega
        have h1 : t₁[i]'hi₁ = t₁[t₁.length - 1]'(by omega) := by simp only [hiL₁]
        have h2 : t₂[i]'hi₂ = t₂[t₂.length - 1]'(by omega) := by simp only [hiL₂]
        rw [h1, h2]
        exact ht_last_eq

    exact ⟨ht_eq, hw_eq⟩


theorem fc1cl_hemisphere_link_euler_and_int_conn : ∀ {n_amb : ℕ} (K' : ZHCombMan3)
    (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin n_amb → ℝ))
    (σ'_side : Fin K'.n → ℤ)
    (N₂ : ℕ) (tris₂ : List (CombTri N₂))
    (vMap : Fin N₂ → Fin K'.n),
    IsFC1TTwoSidedTorusInMan3 K' ι_K' σ'_side N₂ tris₂ vMap →
    IsClosedOriSurf2 N₂ tris₂ →
    (tris₂.map dTriFinset).Nodup →
    ∀ (u : Fin N₂) (b : Bool) (us : List (Fin N₂)),
      3 ≤ us.length → us.Nodup → u ∉ us →
      (combLinkArrows tris₂ u).Perm ((List.finRange us.length).map fun i =>
        (us[i.val]'i.isLt,
         us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) →
      IsFC1CLHemiLinkSpec K' σ'_side vMap u b us :=
by
  have pillar3_f2_euler_le_one : ∀ (N : ℕ) (tris : List (Finset (Fin N))),
      tris.Nodup →
      (∀ f ∈ tris, f.card = 3) →
      IsSimpleGraphConn (surf2Verts N tris) tris →
      (surf2BdryEdges N tris).Nonempty →
      (∀ f₁ ∈ tris, ∀ f₂ ∈ tris,
        Relation.ReflTransGen
          (fun g₁ g₂ => g₁ ∈ tris ∧ g₂ ∈ tris ∧
            ∃ e ∈ surf2Edges N tris, e ⊆ g₁ ∧ e ⊆ g₂ ∧
              (tris.filter (fun f => decide (e ⊆ f))).length = 2) f₁ f₂) →
      ((surf2Verts N tris).card : ℤ) - ((surf2Edges N tris).card : ℤ) + (tris.length : ℤ) ≤ 1 := by
    intro N tris hNd hCard3 hConn hBdryNe hDualConn
    classical
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let V : Finset (Fin N) := surf2Verts N tris
    let E : Finset (Finset (Fin N)) := surf2Edges N tris
    let F : Finset (Finset (Fin N)) := tris.toFinset
    have hF_card : F.card = tris.length := List.toFinset_card_of_nodup hNd
    let d2 : (↥F → ZMod 2) →ₗ[ZMod 2] (↥E → ZMod 2) := {
      toFun := fun φ e => ∑ f : ↥F, if e.1 ⊆ f.1 then φ f else 0
      map_add' := fun φ₁ φ₂ => by
        ext e
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun f _ => ?_
        split_ifs <;> ring
      map_smul' := fun c φ => by
        ext e
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        split_ifs <;> ring
    }
    let d1 : (↥E → ZMod 2) →ₗ[ZMod 2] (↥V → ZMod 2) := {
      toFun := fun ψ v => ∑ e : ↥E, if v.1 ∈ e.1 then ψ e else 0
      map_add' := fun ψ₁ ψ₂ => by
        ext v
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs <;> ring
      map_smul' := fun c ψ => by
        ext v
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs <;> ring
    }
    let aug : (↥V → ZMod 2) →ₗ[ZMod 2] ZMod 2 := {
      toFun := fun x => ∑ v : ↥V, x v
      map_add' := fun x₁ x₂ => by simp only [Pi.add_apply, Finset.sum_add_distrib]
      map_smul' := fun c x => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    }
    have hRange_le_ker : LinearMap.range d2 ≤ LinearMap.ker d1 := by
      rintro _ ⟨φ, rfl⟩
      rw [LinearMap.mem_ker]
      ext v
      simp only [Pi.zero_apply]
      change (∑ e : ↥E, if v.1 ∈ e.1 then (∑ f : ↥F, if e.1 ⊆ f.1 then φ f else 0) else 0) = 0
      have hRewrite : (∑ e : ↥E, if v.1 ∈ e.1 then (∑ f : ↥F, if e.1 ⊆ f.1 then φ f else 0) else 0) =
          ∑ e : ↥E, ∑ f : ↥F, if v.1 ∈ e.1 ∧ e.1 ⊆ f.1 then φ f else 0 := by
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases hv : v.1 ∈ e.1
        · simp [hv]
        · simp [hv]
      rw [hRewrite, Finset.sum_comm]
      refine Finset.sum_eq_zero fun f _ => ?_
      have hf_tris : f.1 ∈ tris := List.mem_toFinset.mp f.2
      have hf_card : f.1.card = 3 := hCard3 f.1 hf_tris
      by_cases hv_f : v.1 ∈ f.1
      · have hEr_card : (f.1.erase v.1).card = 2 := by
          rw [Finset.card_erase_of_mem hv_f, hf_card]
        obtain ⟨a, d, had_ne, hEr_eq⟩ := Finset.card_eq_two.mp hEr_card
        have hva : v.1 ≠ a := by
          intro h; subst h
          have : v.1 ∈ f.1.erase v.1 := by rw [hEr_eq]; simp
          exact Finset.notMem_erase v.1 f.1 this
        have hvd : v.1 ≠ d := by
          intro h; subst h
          have : v.1 ∈ f.1.erase v.1 := by rw [hEr_eq]; simp
          exact Finset.notMem_erase v.1 f.1 this
        have ha_f : a ∈ f.1 := Finset.mem_of_mem_erase (by rw [hEr_eq]; simp)
        have hd_f : d ∈ f.1 := Finset.mem_of_mem_erase (by rw [hEr_eq]; simp)
        let e₁ : Finset (Fin N) := {v.1, a}
        let e₂ : Finset (Fin N) := {v.1, d}
        have he₁_sub : e₁ ⊆ f.1 := by
          intro x hx; simp only [e₁, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have he₂_sub : e₂ ⊆ f.1 := by
          intro x hx; simp only [e₂, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have he₁_E : e₁ ∈ E := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Finset.card_pair hva, f.1, hf_tris, he₁_sub⟩
        have he₂_E : e₂ ∈ E := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Finset.card_pair hvd, f.1, hf_tris, he₂_sub⟩
        let E₁ : ↥E := ⟨e₁, he₁_E⟩
        let E₂ : ↥E := ⟨e₂, he₂_E⟩
        have hE12_ne : E₁ ≠ E₂ := by
          intro hEq
          have hSetEq : ({v.1, a} : Finset (Fin N)) = {v.1, d} := congrArg Subtype.val hEq
          have ha_in : a ∈ ({v.1, d} : Finset (Fin N)) := by rw [← hSetEq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in
          rcases ha_in with rfl | rfl
          · exact hva rfl
          · exact had_ne rfl
        rw [← Finset.sum_subset (Finset.subset_univ ({E₁, E₂} : Finset ↥E))]
        · rw [Finset.sum_pair hE12_ne]
          have h1 : v.1 ∈ E₁.1 ∧ E₁.1 ⊆ f.1 := ⟨by simp [E₁, e₁], he₁_sub⟩
          have h2 : v.1 ∈ E₂.1 ∧ E₂.1 ⊆ f.1 := ⟨by simp [E₂, e₂], he₂_sub⟩
          simp only [h1, h2, and_self, ↓reduceIte]
          exact CharTwo.add_self_eq_zero (φ f)
        · intro e _ he_not
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he_not
          split_ifs with hcond
          · exfalso
            rcases hcond with ⟨hv_e, he_sub⟩
            have he_card2 : e.1.card = 2 := (Finset.mem_filter.mp e.2).2.1
            have hEe_card1 : (e.1.erase v.1).card = 1 := by
              rw [Finset.card_erase_of_mem hv_e, he_card2]
            obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hEe_card1
            have hw_in : w ∈ f.1.erase v.1 := by
              have hw_er : w ∈ e.1.erase v.1 := by rw [hw_eq]; simp
              exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw_er).1,
                he_sub (Finset.mem_of_mem_erase hw_er)⟩
            rw [hEr_eq] at hw_in
            have he_eq : e.1 = {v.1, w} := by
              rw [← Finset.insert_erase hv_e, hw_eq]
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
            rcases hw_in with rfl | rfl
            · exact he_not.1 (Subtype.ext he_eq)
            · exact he_not.2 (Subtype.ext he_eq)
          · rfl
      · refine Finset.sum_eq_zero fun e _ => ?_
        split_ifs with hcond
        · exfalso; exact hv_f (hcond.2 hcond.1)
        · rfl
    have hSe_card : ∀ e : ↥E,
        ((Finset.univ : Finset ↥F).filter (fun f : ↥F => e.1 ⊆ f.1)).card =
          (tris.filter (fun f => decide (e.1 ⊆ f))).length := by
      intro e
      let S_e := (Finset.univ : Finset ↥F).filter (fun f : ↥F => e.1 ⊆ f.1)
      let L_e := tris.filter (fun f => decide (e.1 ⊆ f))
      have hLe_nd : L_e.Nodup := hNd.filter _
      have hImg : S_e.image Subtype.val = L_e.toFinset := by
        ext g
        simp only [S_e, L_e, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro ⟨⟨f, hfF⟩, hef, rfl⟩
          exact ⟨List.mem_toFinset.mp hfF, hef⟩
        · rintro ⟨hg_tris, heg⟩
          exact ⟨⟨g, List.mem_toFinset.mpr hg_tris⟩, heg, rfl⟩
      calc S_e.card = (S_e.image Subtype.val).card :=
            (Finset.card_image_of_injective S_e Subtype.val_injective).symm
        _ = L_e.toFinset.card := by rw [hImg]
        _ = L_e.length := List.toFinset_card_of_nodup hLe_nd
    have hd2_inj : Function.Injective d2 := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro φ hφ
      rw [LinearMap.mem_ker] at hφ
      have hEvalZero : ∀ e : ↥E,
          ∑ f ∈ (Finset.univ : Finset ↥F).filter (fun f : ↥F => e.1 ⊆ f.1), φ f = 0 := by
        intro e
        rw [Finset.sum_filter]
        exact congrFun hφ e
      have hStepEq : ∀ g₁ g₂ : Finset (Fin N),
          (hg₁ : g₁ ∈ tris) → (hg₂ : g₂ ∈ tris) →
          (∃ e ∈ E, e ⊆ g₁ ∧ e ⊆ g₂ ∧ (tris.filter (fun f => decide (e ⊆ f))).length = 2) →
          φ ⟨g₁, List.mem_toFinset.mpr hg₁⟩ = φ ⟨g₂, List.mem_toFinset.mpr hg₂⟩ := by
        intro g₁ g₂ hg₁ hg₂ ⟨e, heE, heg₁, heg₂, hlen2⟩
        by_cases hgg : g₁ = g₂
        · subst hgg; rfl
        · let f₁ : ↥F := ⟨g₁, List.mem_toFinset.mpr hg₁⟩
          let f₂ : ↥F := ⟨g₂, List.mem_toFinset.mpr hg₂⟩
          have hf12_ne : f₁ ≠ f₂ := fun h => hgg (congrArg Subtype.val h)
          let S_e := (Finset.univ : Finset ↥F).filter (fun f : ↥F => e ⊆ f.1)
          have hSub : ({f₁, f₂} : Finset ↥F) ⊆ S_e := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;>
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
          have hCardSe : S_e.card = 2 := by
            simpa [S_e] using hSe_card ⟨e, heE⟩ |>.trans hlen2
          have hEqSe : ({f₁, f₂} : Finset ↥F) = S_e :=
            Finset.eq_of_subset_of_card_le hSub (by rw [hCardSe, Finset.card_pair hf12_ne])
          have hSum0 : φ f₁ + φ f₂ = 0 := by
            have h0 : ∑ f ∈ S_e, φ f = 0 := hEvalZero ⟨e, heE⟩
            rw [← hEqSe, Finset.sum_pair hf12_ne] at h0
            exact h0
          calc φ f₁ = φ f₁ + (φ f₂ + φ f₂) := by rw [CharTwo.add_self_eq_zero, add_zero]
            _ = (φ f₁ + φ f₂) + φ f₂ := by ring
            _ = φ f₂ := by rw [hSum0, zero_add]
      have hConst : ∀ f₁ f₂ : ↥F, φ f₁ = φ f₂ := by
        intro f₁ f₂
        have hWalk := hDualConn f₁.1 (List.mem_toFinset.mp f₁.2) f₂.1 (List.mem_toFinset.mp f₂.2)
        have hGen : ∀ g₁ g₂ : Finset (Fin N),
            Relation.ReflTransGen
              (fun a b => a ∈ tris ∧ b ∈ tris ∧
                ∃ e ∈ E, e ⊆ a ∧ e ⊆ b ∧ (tris.filter (fun f => decide (e ⊆ f))).length = 2) g₁ g₂ →
            ∀ (hg₁ : g₁ ∈ tris) (hg₂ : g₂ ∈ tris),
              φ ⟨g₁, List.mem_toFinset.mpr hg₁⟩ = φ ⟨g₂, List.mem_toFinset.mpr hg₂⟩ := by
          intro g₁ g₂ hw
          induction hw with
          | refl => intro _ _; rfl
          | tail _ hstep ih =>
            rcases hstep with ⟨hb_tris, hc_tris, hex⟩
            intro hg₁ hg₂
            exact (ih hg₁ hb_tris).trans (hStepEq _ _ hb_tris hg₂ hex)
        exact hGen f₁.1 f₂.1 hWalk (List.mem_toFinset.mp f₁.2) (List.mem_toFinset.mp f₂.2)
      obtain ⟨e₀, he₀_bdry⟩ := hBdryNe
      have he₀_filt := Finset.mem_filter.mp he₀_bdry
      have he₀_E : e₀ ∈ E := he₀_filt.1
      have he₀_len1 : (tris.filter (fun f => decide (e₀ ⊆ f))).length = 1 := he₀_filt.2
      have hCard1 : ((Finset.univ : Finset ↥F).filter (fun f : ↥F => e₀ ⊆ f.1)).card = 1 :=
        (hSe_card ⟨e₀, he₀_E⟩).trans he₀_len1
      obtain ⟨f₀, hf₀_eq⟩ := Finset.card_eq_one.mp hCard1
      have hφ_f0 : φ f₀ = 0 := by
        have h0 : ∑ f ∈ (Finset.univ : Finset ↥F).filter (fun f : ↥F => e₀ ⊆ f.1), φ f = 0 :=
          hEvalZero ⟨e₀, he₀_E⟩
        rw [hf₀_eq, Finset.sum_singleton] at h0
        exact h0
      ext f
      rw [hConst f f₀, hφ_f0]
      rfl
    obtain ⟨v₀, hv₀⟩ := hConn.1
    let u₀ : ↥V := ⟨v₀, hv₀⟩
    let singleV : ↥V → (↥V → ZMod 2) := fun v => Pi.single v 1
    have hEdgeRange : ∀ a d : ↥V, (∃ f ∈ tris, a.1 ∈ f ∧ d.1 ∈ f) →
        singleV a + singleV d ∈ LinearMap.range d1 := by
      intro a d ⟨f, hf_tris, ha_f, hd_f⟩
      by_cases had : a = d
      · subst had
        have hZero : singleV a + singleV a = 0 := by
          ext v; simp [singleV, CharTwo.add_self_eq_zero]
        rw [hZero]
        exact Submodule.zero_mem _
      · have had_val : a.1 ≠ d.1 := fun h => had (Subtype.ext h)
        let e : Finset (Fin N) := {a.1, d.1}
        have he_sub : e ⊆ f := by
          intro x hx; simp only [e, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have he_E : e ∈ E := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Finset.card_pair had_val, f, hf_tris, he_sub⟩
        refine ⟨Pi.single ⟨e, he_E⟩ 1, ?_⟩
        ext v
        change (∑ e' : ↥E, if v.1 ∈ e'.1 then (Pi.single ⟨e, he_E⟩ (1 : ZMod 2) : ↥E → ZMod 2) e' else 0) =
          singleV a v + singleV d v
        rw [Finset.sum_eq_single ⟨e, he_E⟩]
        · simp only [singleV, Pi.single_eq_same, Pi.single_apply]
          have hv_mem : v.1 ∈ e ↔ v = a ∨ v = d := by
            simp only [e, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]
          by_cases hva : v = a
          · subst hva; simp [e, had]
          · by_cases hvd : v = d
            · subst hvd; simp [e, hva]
            · have hnot : v.1 ∉ e := by rw [hv_mem]; tauto
              simp [hva, hvd, hnot]
        · intro e' _ he'_ne
          simp [Pi.single_eq_of_ne he'_ne]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    have hWalkRange : ∀ v : ↥V, singleV u₀ + singleV v ∈ LinearMap.range d1 := by
      intro v
      have hWalk := hConn.2 v₀ hv₀ v.1 v.2
      have hGen : ∀ w : Fin N,
          Relation.ReflTransGen (fun a b => ∃ c ∈ tris, a ∈ c ∧ b ∈ c) v₀ w →
          ∀ hw : w ∈ V, singleV u₀ + singleV ⟨w, hw⟩ ∈ LinearMap.range d1 := by
        intro w hw_walk
        induction hw_walk with
        | refl =>
          intro _
          have hZero : singleV u₀ + singleV u₀ = 0 := by
            ext z; simp [singleV, CharTwo.add_self_eq_zero]
          rw [hZero]
          exact Submodule.zero_mem _
        | @tail b c _ hstep ih =>
          rcases hstep with ⟨f, hf_tris, hb_f, hc_f⟩
          intro hc_V
          have hb_V : b ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf_tris, hb_f⟩
          let ub : ↥V := ⟨b, hb_V⟩
          let uc : ↥V := ⟨c, hc_V⟩
          have h1 : singleV u₀ + singleV ub ∈ LinearMap.range d1 := ih hb_V
          have h2 : singleV ub + singleV uc ∈ LinearMap.range d1 :=
            hEdgeRange ub uc ⟨f, hf_tris, hb_f, hc_f⟩
          have hSum := Submodule.add_mem _ h1 h2
          have hCancel : (singleV u₀ + singleV ub) + (singleV ub + singleV uc) =
              singleV u₀ + singleV uc := by
            ext z
            simp only [Pi.add_apply]
            calc (singleV u₀ z + singleV ub z) + (singleV ub z + singleV uc z)
                = singleV u₀ z + singleV uc z + (singleV ub z + singleV ub z) := by ring
              _ = singleV u₀ z + singleV uc z := by rw [CharTwo.add_self_eq_zero, add_zero]
          rwa [hCancel] at hSum
      exact hGen v.1 hWalk v.2
    have hKer_le_range : LinearMap.ker aug ≤ LinearMap.range d1 := by
      intro x hx
      rw [LinearMap.mem_ker] at hx
      have hMem : (∑ v : ↥V, x v • (singleV v + singleV u₀)) ∈ LinearMap.range d1 := by
        refine Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ (x v) ?_
        rw [add_comm]
        exact hWalkRange v
      have hEqX : (∑ v : ↥V, x v • (singleV v + singleV u₀)) = x := by
        ext w
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add,
          Finset.sum_add_distrib, ← Finset.sum_mul]
        have hAug0 : (∑ v : ↥V, x v) = 0 := hx
        rw [hAug0, zero_mul, add_zero]
        rw [Finset.sum_eq_single w]
        · simp [singleV]
        · intro v _ hvw
          simp [singleV, Pi.single_eq_of_ne (Ne.symm hvw)]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
      rwa [hEqX] at hMem
    have hDimF : Module.finrank (ZMod 2) (↥F → ZMod 2) = F.card := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    have hDimE : Module.finrank (ZMod 2) (↥E → ZMod 2) = E.card := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    have hDimV : Module.finrank (ZMod 2) (↥V → ZMod 2) = V.card := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    have hRk_d2 : Module.finrank (ZMod 2) ↥(LinearMap.range d2) = tris.length := by
      rw [LinearMap.finrank_range_of_inj hd2_inj, hDimF, hF_card]
    have hF_le_ker1 : tris.length ≤ Module.finrank (ZMod 2) ↥(LinearMap.ker d1) := by
      rw [← hRk_d2]
      exact Submodule.finrank_mono hRange_le_ker
    have hKerAug_le_rk1 :
        Module.finrank (ZMod 2) ↥(LinearMap.ker aug) ≤
          Module.finrank (ZMod 2) ↥(LinearMap.range d1) :=
      Submodule.finrank_mono hKer_le_range
    have hRN_d1 :
        Module.finrank (ZMod 2) ↥(LinearMap.range d1) +
          Module.finrank (ZMod 2) ↥(LinearMap.ker d1) = (surf2Edges N tris).card := by
      rw [LinearMap.finrank_range_add_finrank_ker, hDimE]
    have hRN_aug :
        Module.finrank (ZMod 2) ↥(LinearMap.range aug) +
          Module.finrank (ZMod 2) ↥(LinearMap.ker aug) = (surf2Verts N tris).card := by
      rw [LinearMap.finrank_range_add_finrank_ker, hDimV]
    have hRk_aug_le : Module.finrank (ZMod 2) ↥(LinearMap.range aug) ≤ 1 := by
      calc Module.finrank (ZMod 2) ↥(LinearMap.range aug)
          ≤ Module.finrank (ZMod 2) (ZMod 2) := Submodule.finrank_le _
        _ = 1 := Module.finrank_self (ZMod 2)
    omega
  have pillar2_chordless_hemi_conn : ∀ (N : ℕ) (lkTris D_c D_opp : List (Finset (Fin N)))
      (cyc : List (Fin N)),
      IsClosedCombSurf2 N lkTris →
      IsSimpleGraphConn (surf2Verts N lkTris) lkTris →
      3 ≤ cyc.length →
      cyc.Nodup →
      lkTris.Perm (D_c ++ D_opp) →
      D_c ≠ [] →
      (∀ f ∈ D_c, ¬ (f ⊆ cyc.toFinset)) →
      surf2Verts N D_c ∩ surf2Verts N D_opp = cyc.toFinset →
      surf2BdryEdges N D_c =
        ((List.finRange cyc.length).map (fun i =>
          ({cyc[i.val]'i.isLt,
            cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))} :
            Finset (Fin N)))).toFinset →
      surf2BdryEdges N D_opp = surf2BdryEdges N D_c →
      (∀ e ∈ surf2Edges N D_c, e ⊆ cyc.toFinset ↔ e ∈ surf2BdryEdges N D_c) →
      (∀ e ∈ surf2Edges N D_opp, e ⊆ cyc.toFinset ↔ e ∈ surf2BdryEdges N D_opp) →
      IsSimpleGraphConn (surf2Verts N D_c) D_c ∧
      (∀ f₁ ∈ D_c, ∀ f₂ ∈ D_c,
        Relation.ReflTransGen
          (fun g₁ g₂ => g₁ ∈ D_c ∧ g₂ ∈ D_c ∧
            ∃ e ∈ surf2Edges N D_c, e ⊆ g₁ ∧ e ⊆ g₂ ∧ ¬ (e ⊆ cyc.toFinset)) f₁ f₂) ∧
      (surf2Verts N D_c \ cyc.toFinset).Nonempty ∧
      (∀ w₁ ∈ surf2Verts N D_c \ cyc.toFinset, ∀ w₂ ∈ surf2Verts N D_c \ cyc.toFinset,
        Relation.ReflTransGen
          (fun a d => a ∈ surf2Verts N D_c \ cyc.toFinset ∧
            d ∈ surf2Verts N D_c \ cyc.toFinset ∧ ∃ f ∈ D_c, a ∈ f ∧ d ∈ f) w₁ w₂) := by
    intro N lkTris D_c D_opp cyc hClosed hConnLk hk3 hCycNd hPerm hDcNe hNotSub_c
      hInterV hBdry_c hBdry_opp hChord_c hChord_opp
    classical
    have hNd_lk : lkTris.Nodup := hClosed.2.1
    have hCard3_lk : ∀ f ∈ lkTris, f.card = 3 := hClosed.2.2.1
    have hAppNd : (D_c ++ D_opp).Nodup := hPerm.nodup_iff.mp hNd_lk
    have hDc_nd : D_c.Nodup := (List.nodup_append.mp hAppNd).1
    have hDisj_lists : ∀ f ∈ D_c, f ∉ D_opp :=
      fun f hf hc => (List.nodup_append.mp hAppNd).2.2 f hf f hc rfl
    have hMemSplit : ∀ f, f ∈ lkTris ↔ f ∈ D_c ∨ f ∈ D_opp :=
      fun f => hPerm.mem_iff.trans List.mem_append
    have hDc_sub_lk : ∀ f ∈ D_c, f ∈ lkTris := fun f hf => (hMemSplit f).mpr (Or.inl hf)
    have hVc_sub_Vlk : surf2Verts N D_c ⊆ surf2Verts N lkTris := by
      intro v hv
      rcases (Finset.mem_filter.mp hv).2 with ⟨f, hf, hvf⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hDc_sub_lk f hf, hvf⟩
    have hVint_ne : (surf2Verts N D_c \ cyc.toFinset).Nonempty := by
      obtain ⟨f₀, hf₀⟩ := List.exists_mem_of_ne_nil D_c hDcNe
      obtain ⟨w₀, hw₀_f, hw₀_notB⟩ := Finset.not_subset.mp (hNotSub_c f₀ hf₀)
      exact ⟨w₀, Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₀, hf₀, hw₀_f⟩, hw₀_notB⟩⟩
    have hVc_ne : (surf2Verts N D_c).Nonempty := by
      rcases hVint_ne with ⟨w₀, hw₀⟩
      exact ⟨w₀, (Finset.mem_sdiff.mp hw₀).1⟩
    let Adj_c : Fin N → Fin N → Prop := fun a d => ∃ f ∈ D_c, a ∈ f ∧ d ∈ f
    have hAdj_symm : ∀ a d, Relation.ReflTransGen Adj_c a d → Relation.ReflTransGen Adj_c d a := by
      intro a d h
      induction h with
      | refl => exact .refl
      | tail _ hs ih =>
        rcases hs with ⟨f, hf, h1, h2⟩
        exact (Relation.ReflTransGen.single ⟨f, hf, h2, h1⟩).trans ih
    have hB_step : ∀ (m : ℕ) (hm : m < cyc.length),
        Adj_c (cyc[m]'hm) (cyc[(m + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hm))) := by
      intro m hm
      let e_m : Finset (Fin N) :=
        {cyc[m]'hm, cyc[(m + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hm))}
      have he_bdry : e_m ∈ surf2BdryEdges N D_c := by
        rw [hBdry_c, List.mem_toFinset, List.mem_map]
        exact ⟨⟨m, hm⟩, List.mem_finRange _, rfl⟩
      have he_edge : e_m ∈ surf2Edges N D_c := (Finset.mem_filter.mp he_bdry).1
      rcases (Finset.mem_filter.mp he_edge).2.2 with ⟨f, hf, hef⟩
      exact ⟨f, hf, hef (by simp [e_m]), hef (by simp [e_m])⟩
    have hB_from0 : ∀ (m : ℕ) (hm : m < cyc.length),
        Relation.ReflTransGen Adj_c (cyc[0]'(by omega)) (cyc[m]'hm) := by
      intro m
      induction m with
      | zero => intro _; exact .refl
      | succ m ih =>
        intro hm1
        have hm : m < cyc.length := Nat.lt_of_succ_lt hm1
        have hmod : (m + 1) % cyc.length = m + 1 := Nat.mod_eq_of_lt hm1
        have hstep := hB_step m hm
        have hEq : cyc[(m + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hm)) = cyc[m + 1]'hm1 := by
          simp only [hmod]
        rw [hEq] at hstep
        exact (ih hm).tail hstep
    have hB_conn : ∀ b₁ ∈ cyc.toFinset, ∀ b₂ ∈ cyc.toFinset, Relation.ReflTransGen Adj_c b₁ b₂ := by
      intro b₁ hb₁ b₂ hb₂
      obtain ⟨m₁, hm₁, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hb₁)
      obtain ⟨m₂, hm₂, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hb₂)
      exact (hAdj_symm _ _ (hB_from0 m₁ hm₁)).trans (hB_from0 m₂ hm₂)
    have hConn_c : IsSimpleGraphConn (surf2Verts N D_c) D_c := by
      refine ⟨hVc_ne, ?_⟩
      intro x hx y hy
      have hWalk := hConnLk.2 x (hVc_sub_Vlk hx) y (hVc_sub_Vlk hy)
      have hLift : ∀ z : Fin N,
          Relation.ReflTransGen (fun a b => ∃ f ∈ lkTris, a ∈ f ∧ b ∈ f) x z →
          (z ∈ surf2Verts N D_c → Relation.ReflTransGen Adj_c x z) ∧
          (z ∉ surf2Verts N D_c → ∃ b₀ ∈ cyc.toFinset, Relation.ReflTransGen Adj_c x b₀) := by
        intro z hz_walk
        induction hz_walk with
        | refl =>
          exact ⟨fun _ => .refl, fun hnx => False.elim (hnx hx)⟩
        | @tail z₁ z₂ _ hstep ih =>
          rcases hstep with ⟨f, hf_lk, hz₁_f, hz₂_f⟩
          rcases (hMemSplit f).mp hf_lk with hf_c | hf_opp
          · have hz₁_Vc : z₁ ∈ surf2Verts N D_c :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf_c, hz₁_f⟩
            have hz₂_Vc : z₂ ∈ surf2Verts N D_c :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf_c, hz₂_f⟩
            exact ⟨fun _ => (ih.1 hz₁_Vc).tail ⟨f, hf_c, hz₁_f, hz₂_f⟩,
              fun hnz₂ => False.elim (hnz₂ hz₂_Vc)⟩
          · have hz₁_Vopp : z₁ ∈ surf2Verts N D_opp :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf_opp, hz₁_f⟩
            have hz₂_Vopp : z₂ ∈ surf2Verts N D_opp :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf_opp, hz₂_f⟩
            have hBridge : ∃ b₁ ∈ cyc.toFinset, Relation.ReflTransGen Adj_c x b₁ := by
              by_cases hz₁_Vc : z₁ ∈ surf2Verts N D_c
              · have hz₁_B : z₁ ∈ cyc.toFinset := by
                  rw [← hInterV]; exact Finset.mem_inter.mpr ⟨hz₁_Vc, hz₁_Vopp⟩
                exact ⟨z₁, hz₁_B, ih.1 hz₁_Vc⟩
              · exact ih.2 hz₁_Vc
            obtain ⟨b₁, hb₁_B, hxb₁⟩ := hBridge
            refine ⟨fun hz₂_Vc => ?_, fun _ => ⟨b₁, hb₁_B, hxb₁⟩⟩
            have hz₂_B : z₂ ∈ cyc.toFinset := by
              rw [← hInterV]; exact Finset.mem_inter.mpr ⟨hz₂_Vc, hz₂_Vopp⟩
            exact hxb₁.trans (hB_conn b₁ hb₁_B z₂ hz₂_B)
      exact (hLift y hWalk).1 hy
    let DualAdj : Finset (Fin N) → Finset (Fin N) → Prop :=
      fun g₁ g₂ => g₁ ∈ D_c ∧ g₂ ∈ D_c ∧
        ∃ e ∈ surf2Edges N D_c, e ⊆ g₁ ∧ e ⊆ g₂ ∧ ¬ (e ⊆ cyc.toFinset)
    have hStarDual : ∀ z ∈ surf2Verts N D_c, ∀ f₁ ∈ D_c, ∀ f₂ ∈ D_c,
        z ∈ f₁ → z ∈ f₂ → Relation.ReflTransGen DualAdj f₁ f₂ := by
      intro z hz_Vc f₁ hf₁ f₂ hf₂ hz_f1 hz_f2
      have hz_lk : z ∈ surf2Verts N lkTris := hVc_sub_Vlk hz_Vc
      let lkEdges : List (Finset (Fin N)) :=
        (lkTris.filter (fun f => decide (z ∈ f))).map (fun f => f \ {z})
      let lkVerts : Finset (Fin N) := Finset.univ.filter (fun w => ∃ s ∈ lkEdges, w ∈ s)
      obtain ⟨hLkConn, hLkDeg2⟩ := hClosed.2.2.2.2 z hz_lk
      have hShareNotB : ∀ g₁ ∈ D_c, ∀ g₂ ∈ D_c, ∀ w : Fin N,
          z ∈ g₁ → z ∈ g₂ → w ∈ g₁ → w ∈ g₂ → w ≠ z → ¬ (({z, w} : Finset (Fin N)) ⊆ cyc.toFinset) →
          DualAdj g₁ g₂ := by
        intro g₁ hg₁ g₂ hg₂ w hzg₁ hzg₂ hwg₁ hwg₂ hwz hnotB
        let e : Finset (Fin N) := {z, w}
        have he_g1 : e ⊆ g₁ := by
          intro x hx; simp only [e, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have he_g2 : e ⊆ g₂ := by
          intro x hx; simp only [e, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have he_edge : e ∈ surf2Edges N D_c := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Finset.card_pair hwz.symm, g₁, hg₁, he_g1⟩
        exact ⟨hg₁, hg₂, e, he_edge, he_g1, he_g2, hnotB⟩
      have hLkEdges_iff : ∀ s : Finset (Fin N),
          s ∈ lkEdges ↔ (s.card = 2 ∧ z ∉ s ∧ insert z s ∈ lkTris) := by
        intro s
        constructor
        · intro hs
          rcases List.mem_map.mp hs with ⟨f, hf_filt, rfl⟩
          have hf_lk : f ∈ lkTris := (List.mem_filter.mp hf_filt).1
          have hz_f : z ∈ f := of_decide_eq_true (List.mem_filter.mp hf_filt).2
          refine ⟨?_, by simp, ?_⟩
          · rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hz_f, hCard3_lk f hf_lk]
          · rw [Finset.sdiff_singleton_eq_erase, Finset.insert_erase hz_f]
            exact hf_lk
        · rintro ⟨_, hz_not_s, hIns_lk⟩
          refine List.mem_map.mpr ⟨insert z s,
            List.mem_filter.mpr ⟨hIns_lk, decide_eq_true (Finset.mem_insert_self z s)⟩, ?_⟩
          rw [Finset.sdiff_singleton_eq_erase, Finset.erase_insert hz_not_s]
      have hLkEdges_nd : lkEdges.Nodup := by
        refine List.Nodup.map_on ?_ (hNd_lk.filter _)
        intro g₁ hg₁ g₂ hg₂ hEq
        have hz₁ : z ∈ g₁ := of_decide_eq_true (List.mem_filter.mp hg₁).2
        have hz₂ : z ∈ g₂ := of_decide_eq_true (List.mem_filter.mp hg₂).2
        calc g₁ = insert z (g₁ \ {z}) := by
              rw [Finset.sdiff_singleton_eq_erase, Finset.insert_erase hz₁]
          _ = insert z (g₂ \ {z}) := by rw [hEq]
          _ = g₂ := by rw [Finset.sdiff_singleton_eq_erase, Finset.insert_erase hz₂]
      have hMemLkVerts : ∀ {g : Finset (Fin N)} {w : Fin N},
          g ∈ lkTris → z ∈ g → w ∈ g → w ≠ z → w ∈ lkVerts := by
        intro g w hg hzg hwg hwz
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, g \ {z},
          List.mem_map.mpr ⟨g, List.mem_filter.mpr ⟨hg, decide_eq_true hzg⟩, rfl⟩,
          Finset.mem_sdiff.mpr ⟨hwg, Finset.notMem_singleton.mpr hwz⟩⟩
      have hLkVertNeZ : ∀ w ∈ lkVerts, w ≠ z := by
        intro w hw
        rcases (Finset.mem_filter.mp hw).2 with ⟨s, hs, hws⟩
        intro rfl
        exact ((hLkEdges_iff s).mp hs).2.1 hws
      by_cases hz_B : z ∈ cyc.toFinset
      · let k := cyc.length
        obtain ⟨i_val, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hz_B)
        let i : Fin k := ⟨i_val, hi_lt⟩
        let i_prev : Fin k := ⟨(i.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
        let i_next : Fin k := ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
        have hi_prev_succ : (i_prev.val + 1) % k = i.val := by
          dsimp only [i_prev]
          by_cases h0 : i.val = 0
          · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < k),
                Nat.sub_add_cancel (by omega : 1 ≤ k), Nat.mod_self]
          · have h1 : i.val + k - 1 = (i.val - 1) + k := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 1 < k),
                Nat.sub_add_cancel (by omega : 1 ≤ i.val), Nat.mod_eq_of_lt i.isLt]
        have hi_prev_uniq : ∀ j : Fin k, (j.val + 1) % k = i.val → j = i_prev := by
          intro j hj
          apply Fin.ext
          dsimp only [i_prev]
          by_cases hj1 : j.val + 1 < k
          · rw [Nat.mod_eq_of_lt hj1] at hj
            have h2 : i.val + k - 1 = j.val + k := by omega
            rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
          · have hjk : j.val + 1 = k := by omega
            have hmod0 : (j.val + 1) % k = 0 := by rw [hjk, Nat.mod_self]
            rw [hmod0] at hj
            rw [← hj, Nat.zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < k)]
            omega
        have hi_prev_ne : i_prev ≠ i := by
          intro h
          have hv : i_prev.val = i.val := congrArg Fin.val h
          rw [hv] at hi_prev_succ
          by_cases h1 : i.val + 1 < k
          · rw [Nat.mod_eq_of_lt h1] at hi_prev_succ; omega
          · have hk_eq : i.val + 1 = k := by omega
            rw [hk_eq, Nat.mod_self] at hi_prev_succ; omega
        have hi_next_ne : i_next ≠ i := by
          intro h
          have hv : (i.val + 1) % k = i.val := congrArg Fin.val h
          by_cases h1 : i.val + 1 < k
          · rw [Nat.mod_eq_of_lt h1] at hv; omega
          · have hk_eq : i.val + 1 = k := by omega
            rw [hk_eq, Nat.mod_self] at hv; omega
        have hpn_ne : i_prev ≠ i_next := by
          intro h
          have hv : i_prev.val = (i.val + 1) % k := congrArg Fin.val h
          dsimp only [i_prev] at hv
          by_cases h0 : i.val = 0
          · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < k),
                Nat.mod_eq_of_lt (by omega : 1 < k)] at hv
            omega
          · have h1 : i.val + k - 1 = (i.val - 1) + k := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 1 < k)] at hv
            by_cases h2 : i.val + 1 < k
            · rw [Nat.mod_eq_of_lt h2] at hv; omega
            · have hk_eq : i.val + 1 = k := by omega
              rw [hk_eq, Nat.mod_self] at hv; omega
        let y_prev : Fin N := cyc[i_prev.val]'i_prev.isLt
        let y_next : Fin N := cyc[i_next.val]'i_next.isLt
        have hy_prev_B : y_prev ∈ cyc.toFinset := List.mem_toFinset.mpr (List.getElem_mem _)
        have hy_next_B : y_next ∈ cyc.toFinset := List.mem_toFinset.mpr (List.getElem_mem _)
        have hy_prev_ne_z : y_prev ≠ z := by
          rw [← hi_eq]
          intro h
          exact hi_prev_ne (Fin.ext ((hCycNd.getElem_inj_iff).mp h))
        have hy_next_ne_z : y_next ≠ z := by
          rw [← hi_eq]
          intro h
          exact hi_next_ne (Fin.ext ((hCycNd.getElem_inj_iff).mp h))
        have hy_pn_ne : y_prev ≠ y_next := by
          intro h
          exact hpn_ne (Fin.ext ((hCycNd.getElem_inj_iff).mp h))
        have hPrevBdry : ({z, y_prev} : Finset (Fin N)) ∈ surf2BdryEdges N D_c := by
          rw [Finset.pair_comm, hBdry_c, List.mem_toFinset, List.mem_map]
          refine ⟨i_prev, List.mem_finRange _, ?_⟩
          have hEqZ : cyc[(i_prev.val + 1) % k]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i_prev.isLt)) = z := by
            simp only [hi_prev_succ]; exact hi_eq
          rw [hEqZ]
        have hNextBdry : ({z, y_next} : Finset (Fin N)) ∈ surf2BdryEdges N D_c := by
          rw [hBdry_c, List.mem_toFinset, List.mem_map]
          refine ⟨i, List.mem_finRange _, ?_⟩
          simp only [i, hi_eq, y_next, i_next, k]
        have hBdryAtZ : ∀ y : Fin N, y ≠ z →
            (({z, y} : Finset (Fin N)) ∈ surf2BdryEdges N D_c ↔ y = y_prev ∨ y = y_next) := by
          intro y hyz
          constructor
          · intro hmem
            rw [hBdry_c, List.mem_toFinset, List.mem_map] at hmem
            rcases hmem with ⟨j, _, hj_eq⟩
            have hz_in : z ∈ ({cyc[j.val]'j.isLt,
                cyc[(j.val + 1) % k]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))} : Finset (Fin N)) := by
              rw [hj_eq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in
            rcases hz_in with hz_j | hz_j1
            · have hij : i = j := Fin.ext ((hCycNd.getElem_inj_iff).mp (hi_eq.trans hz_j))
              subst hij
              have hy_in : y ∈ ({z, y_next} : Finset (Fin N)) := by
                rw [← hi_eq]
                dsimp only [y_next, i_next, i, k]
                rw [hj_eq]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy_in
              rcases hy_in with rfl | rfl
              · exact False.elim (hyz rfl)
              · exact Or.inr rfl
            · have hj1_idx : i.val = (j.val + 1) % k :=
                (hCycNd.getElem_inj_iff).mp (hi_eq.trans hz_j1)
              have hj_prev : j = i_prev := hi_prev_uniq j hj1_idx.symm
              subst hj_prev
              have hy_in : y ∈ ({y_prev, z} : Finset (Fin N)) := by
                have hEqZ : cyc[(i_prev.val + 1) % k]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i_prev.isLt)) = z := by
                  simp only [hi_prev_succ]; exact hi_eq
                rw [← hEqZ, hj_eq]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy_in
              rcases hy_in with rfl | rfl
              · exact Or.inl rfl
              · exact False.elim (hyz rfl)
          · rintro (rfl | rfl)
            · exact hPrevBdry
            · exact hNextBdry
        have hLkB_sub : ∀ y ∈ lkVerts, y ∈ cyc.toFinset → y = y_prev ∨ y = y_next := by
          intro y hy_lk hy_B
          have hyz : y ≠ z := hLkVertNeZ y hy_lk
          rcases (Finset.mem_filter.mp hy_lk).2 with ⟨s, hs_lk, hys⟩
          obtain ⟨_, _, hIns_lk⟩ := (hLkEdges_iff s).mp hs_lk
          have hzy_sub : ({z, y} : Finset (Fin N)) ⊆ insert z s := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with hxz | hxy
            · rw [hxz]; exact Finset.mem_insert_self z s
            · rw [hxy]; exact Finset.mem_insert_of_mem hys
          have hzy_B : ({z, y} : Finset (Fin N)) ⊆ cyc.toFinset := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hzy_bdry : ({z, y} : Finset (Fin N)) ∈ surf2BdryEdges N D_c := by
            rcases (hMemSplit (insert z s)).mp hIns_lk with hc | hopp
            · have hEdge : ({z, y} : Finset (Fin N)) ∈ surf2Edges N D_c :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hyz.symm, insert z s, hc, hzy_sub⟩
              exact (hChord_c _ hEdge).mp hzy_B
            · have hEdge : ({z, y} : Finset (Fin N)) ∈ surf2Edges N D_opp :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hyz.symm, insert z s, hopp, hzy_sub⟩
              rw [← hBdry_opp]
              exact (hChord_opp _ hEdge).mp hzy_B
          exact (hBdryAtZ y hyz).mp hzy_bdry
        let V_c' : Finset (Fin N) := lkVerts.filter (fun w => w ∈ surf2Verts N D_c \ cyc.toFinset)
        have hPinBdryNbr : ∀ y₀ : Fin N, y₀ ∈ cyc.toFinset → y₀ ≠ z →
            ({z, y₀} : Finset (Fin N)) ∈ surf2BdryEdges N D_c →
            ∃ w₀ : Fin N, w₀ ∈ V_c' ∧ ({y₀, w₀} : Finset (Fin N)) ∈ lkEdges ∧ y₀ ∈ lkVerts ∧
              (∀ w ∈ V_c', ({y₀, w} : Finset (Fin N)) ∈ lkEdges ↔ w = w₀) := by
          intro y₀ hy₀_B hy₀_z hzy₀_bdry
          have hlen1 : (D_c.filter (fun f => decide (({z, y₀} : Finset (Fin N)) ⊆ f))).length = 1 :=
            (Finset.mem_filter.mp hzy₀_bdry).2
          obtain ⟨f₀, hf₀_list⟩ := List.length_eq_one_iff.mp hlen1
          have hf₀_mem_filt : f₀ ∈ D_c.filter (fun f => decide (({z, y₀} : Finset (Fin N)) ⊆ f)) := by
            rw [hf₀_list]; simp
          have hf₀_Dc : f₀ ∈ D_c := (List.mem_filter.mp hf₀_mem_filt).1
          have hzy₀_sub : ({z, y₀} : Finset (Fin N)) ⊆ f₀ :=
            of_decide_eq_true (List.mem_filter.mp hf₀_mem_filt).2
          have hf₀_uniq : ∀ f ∈ D_c, ({z, y₀} : Finset (Fin N)) ⊆ f → f = f₀ := by
            intro f hf hsub
            have hmem : f ∈ D_c.filter (fun g => decide (({z, y₀} : Finset (Fin N)) ⊆ g)) :=
              List.mem_filter.mpr ⟨hf, decide_eq_true hsub⟩
            rw [hf₀_list] at hmem
            exact List.mem_singleton.mp hmem
          have hf₀_card3 : f₀.card = 3 := hCard3_lk f₀ (hDc_sub_lk f₀ hf₀_Dc)
          have hSdiff1 : (f₀ \ {z, y₀}).card = 1 := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hzy₀_sub, hf₀_card3,
                Finset.card_pair hy₀_z.symm]
          obtain ⟨w₀, hw₀_eq⟩ := Finset.card_eq_one.mp hSdiff1
          have hw₀_in_sdiff : w₀ ∈ f₀ \ {z, y₀} := by rw [hw₀_eq]; simp
          have hw₀_f0 : w₀ ∈ f₀ := (Finset.mem_sdiff.mp hw₀_in_sdiff).1
          have hw₀_not_zy0 : w₀ ∉ ({z, y₀} : Finset (Fin N)) := (Finset.mem_sdiff.mp hw₀_in_sdiff).2
          have hw₀_z : w₀ ≠ z := fun h => hw₀_not_zy0 (by simp [h])
          have hw₀_y0 : w₀ ≠ y₀ := fun h => hw₀_not_zy0 (by simp [h])
          have hf₀_eq : f₀ = {z, y₀, w₀} := by
            ext x
            constructor
            · intro hx
              by_cases hx_zy : x ∈ ({z, y₀} : Finset (Fin N))
              · simp only [Finset.mem_insert, Finset.mem_singleton] at hx_zy ⊢; tauto
              · have hx_sd : x ∈ f₀ \ {z, y₀} := Finset.mem_sdiff.mpr ⟨hx, hx_zy⟩
                rw [hw₀_eq, Finset.mem_singleton] at hx_sd
                simp [hx_sd]
            · intro hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl
              · exact hzy₀_sub (by simp)
              · exact hzy₀_sub (by simp)
              · exact hw₀_f0
          have hw₀_notB : w₀ ∉ cyc.toFinset := by
            intro hwB
            apply hNotSub_c f₀ hf₀_Dc
            rw [hf₀_eq]
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          have hw₀_lk : w₀ ∈ lkVerts :=
            hMemLkVerts (hDc_sub_lk f₀ hf₀_Dc) (hzy₀_sub (by simp)) hw₀_f0 hw₀_z
          have hy₀_lk : y₀ ∈ lkVerts :=
            hMemLkVerts (hDc_sub_lk f₀ hf₀_Dc) (hzy₀_sub (by simp)) (hzy₀_sub (by simp)) hy₀_z
          have hw₀_Vc' : w₀ ∈ V_c' := Finset.mem_filter.mpr ⟨hw₀_lk,
            Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₀, hf₀_Dc, hw₀_f0⟩, hw₀_notB⟩⟩
          have hs₀_lk : ({y₀, w₀} : Finset (Fin N)) ∈ lkEdges := by
            rw [hLkEdges_iff]
            refine ⟨Finset.card_pair hw₀_y0.symm, ?_, ?_⟩
            · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨hy₀_z.symm, hw₀_z.symm⟩
            · rw [← hf₀_eq]
              exact hDc_sub_lk f₀ hf₀_Dc
          refine ⟨w₀, hw₀_Vc', hs₀_lk, hy₀_lk, ?_⟩
          intro w hw_Vc'
          constructor
          · intro hsw_lk
            obtain ⟨_, _, hIns_lk⟩ := (hLkEdges_iff _).mp hsw_lk
            have hw_sdiff : w ∈ surf2Verts N D_c \ cyc.toFinset := (Finset.mem_filter.mp hw_Vc').2
            have hw_Vc : w ∈ surf2Verts N D_c := (Finset.mem_sdiff.mp hw_sdiff).1
            have hw_notB : w ∉ cyc.toFinset := (Finset.mem_sdiff.mp hw_sdiff).2
            have hIns_Dc : insert z ({y₀, w} : Finset (Fin N)) ∈ D_c := by
              rcases (hMemSplit _).mp hIns_lk with hc | hopp
              · exact hc
              · exfalso
                have hw_Vopp : w ∈ surf2Verts N D_opp :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hopp, by simp⟩
                have hw_B : w ∈ cyc.toFinset := by
                  rw [← hInterV]; exact Finset.mem_inter.mpr ⟨hw_Vc, hw_Vopp⟩
                exact hw_notB hw_B
            have hEqF0 : insert z ({y₀, w} : Finset (Fin N)) = f₀ :=
              hf₀_uniq _ hIns_Dc (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto)
            have hw_in_f0 : w ∈ ({z, y₀, w₀} : Finset (Fin N)) := by
              rw [← hf₀_eq, ← hEqF0]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in_f0
            rcases hw_in_f0 with rfl | rfl | rfl
            · exact False.elim (hw_notB hz_B)
            · exact False.elim (hw_notB hy₀_B)
            · rfl
          · rintro rfl; exact hs₀_lk
        obtain ⟨w_prev, hw_prev_Vc', hs_prev_lk, hy_prev_lk, hw_prev_iff⟩ :=
          hPinBdryNbr y_prev hy_prev_B hy_prev_ne_z hPrevBdry
        obtain ⟨w_next, hw_next_Vc', hs_next_lk, _, hw_next_iff⟩ :=
          hPinBdryNbr y_next hy_next_B hy_next_ne_z hNextBdry
        let E_c' : List (Finset (Fin N)) := lkEdges.filter (fun s => decide (s ⊆ V_c'))
        have hy_prev_not_Vc' : y_prev ∉ V_c' := by
          intro h
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).2).2 hy_prev_B
        have hy_next_not_Vc' : y_next ∉ V_c' := by
          intro h
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).2).2 hy_next_B
        have hs_prev_not_Ec : ({y_prev, w_prev} : Finset (Fin N)) ∉ E_c'.toFinset := by
          rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
          rintro ⟨_, hsub⟩
          exact hy_prev_not_Vc' (hsub (by simp))
        have hs_next_not_Ec : ({y_next, w_next} : Finset (Fin N)) ∉ E_c'.toFinset := by
          rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
          rintro ⟨_, hsub⟩
          exact hy_next_not_Vc' (hsub (by simp))
        have hs_pn_ne : ({y_prev, w_prev} : Finset (Fin N)) ≠ {y_next, w_next} := by
          intro hEq
          have hy_in : y_prev ∈ ({y_next, w_next} : Finset (Fin N)) := by rw [← hEq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy_in
          rcases hy_in with h1 | h2
          · exact hy_pn_ne h1
          · rw [← h2] at hw_next_Vc'
            exact hy_prev_not_Vc' hw_next_Vc'
        have hClassifyEdge : ∀ w ∈ V_c', ∀ s : Finset (Fin N),
            (s ∈ lkEdges ∧ w ∈ s) ↔
              (s ∈ E_c' ∧ w ∈ s) ∨
              (w = w_prev ∧ s = {y_prev, w_prev}) ∨
              (w = w_next ∧ s = {y_next, w_next}) := by
          intro w hw_Vc' s
          constructor
          · rintro ⟨hs_lk, hws⟩
            obtain ⟨hs_card2, _, hIns_lk⟩ := (hLkEdges_iff s).mp hs_lk
            have hw_sdiff := (Finset.mem_filter.mp hw_Vc').2
            have hw_Vc := (Finset.mem_sdiff.mp hw_sdiff).1
            have hw_notB := (Finset.mem_sdiff.mp hw_sdiff).2
            have hIns_Dc : insert z s ∈ D_c := by
              rcases (hMemSplit _).mp hIns_lk with hc | hopp
              · exact hc
              · exfalso
                have hw_Vopp : w ∈ surf2Verts N D_opp :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hopp, Finset.mem_insert_of_mem hws⟩
                have hw_B : w ∈ cyc.toFinset := by
                  rw [← hInterV]; exact Finset.mem_inter.mpr ⟨hw_Vc, hw_Vopp⟩
                exact hw_notB hw_B
            have hEr1 : (s.erase w).card = 1 := by
              rw [Finset.card_erase_of_mem hws, hs_card2]
            obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hEr1
            have hs_eq : s = {w, x} := by rw [← Finset.insert_erase hws, hx_eq]
            have hxs : x ∈ s := by rw [hs_eq]; simp
            have hx_lk : x ∈ lkVerts := Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hs_lk, hxs⟩
            have hx_Vc : x ∈ surf2Verts N D_c := Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, insert z s, hIns_Dc, Finset.mem_insert_of_mem hxs⟩
            by_cases hx_B : x ∈ cyc.toFinset
            · rcases hLkB_sub x hx_lk hx_B with rfl | rfl
              · have hs_comm : s = {y_prev, w} := by rw [hs_eq, Finset.pair_comm]
                rw [hs_comm] at hs_lk
                have hww : w = w_prev := (hw_prev_iff w hw_Vc').mp hs_lk
                exact Or.inr (Or.inl ⟨hww, by rw [hs_comm, hww]⟩)
              · have hs_comm : s = {y_next, w} := by rw [hs_eq, Finset.pair_comm]
                rw [hs_comm] at hs_lk
                have hww : w = w_next := (hw_next_iff w hw_Vc').mp hs_lk
                exact Or.inr (Or.inr ⟨hww, by rw [hs_comm, hww]⟩)
            · have hx_Vc' : x ∈ V_c' :=
                Finset.mem_filter.mpr ⟨hx_lk, Finset.mem_sdiff.mpr ⟨hx_Vc, hx_B⟩⟩
              have hs_sub : s ⊆ V_c' := by
                rw [hs_eq]
                intro u hu
                simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                rcases hu with rfl | rfl <;> assumption
              exact Or.inl ⟨List.mem_filter.mpr ⟨hs_lk, decide_eq_true hs_sub⟩, hws⟩
          · rintro (⟨hs_Ec, hws⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨(List.mem_filter.mp hs_Ec).1, hws⟩
            · exact ⟨hs_prev_lk, by simp⟩
            · exact ⟨hs_next_lk, by simp⟩
        have hDegId : ∀ w ∈ V_c',
            (E_c'.toFinset.filter (fun s => w ∈ s)).card +
              (if w = w_prev then 1 else 0) + (if w = w_next then 1 else 0) = 2 := by
          intro w hw_Vc'
          have hw_lk : w ∈ lkVerts := (Finset.mem_filter.mp hw_Vc').1
          let S_w : Finset (Finset (Fin N)) := lkEdges.toFinset.filter (fun s => w ∈ s)
          let D_w : Finset (Finset (Fin N)) := E_c'.toFinset.filter (fun s => w ∈ s)
          have hSw_card : S_w.card = 2 := by
            have hEqTF : S_w = (lkEdges.filter (fun s => decide (w ∈ s))).toFinset := by
              ext s; simp [S_w]
            rw [hEqTF, List.toFinset_card_of_nodup (hLkEdges_nd.filter _)]
            exact hLkDeg2 w hw_lk
          have hp_not_Dw : ({y_prev, w_prev} : Finset (Fin N)) ∉ D_w :=
            fun h => hs_prev_not_Ec (Finset.mem_filter.mp h).1
          have hn_not_Dw : ({y_next, w_next} : Finset (Fin N)) ∉ D_w :=
            fun h => hs_next_not_Ec (Finset.mem_filter.mp h).1
          by_cases hwp : w = w_prev <;> by_cases hwn : w = w_next
          · have hSw_eq : S_w = insert {y_prev, w_prev} (insert {y_next, w_next} D_w) := by
              ext s
              simp only [S_w, D_w, Finset.mem_insert, Finset.mem_filter, List.mem_toFinset]
              rw [hClassifyEdge w hw_Vc' s]
              constructor
              · rintro (h1 | ⟨_, h2⟩ | ⟨_, h3⟩)
                · exact Or.inr (Or.inr h1)
                · exact Or.inl h2
                · exact Or.inr (Or.inl h3)
              · rintro (h2 | h3 | h1)
                · exact Or.inr (Or.inl ⟨hwp, h2⟩)
                · exact Or.inr (Or.inr ⟨hwn, h3⟩)
                · exact Or.inl h1
            have hp_not_ins : ({y_prev, w_prev} : Finset (Fin N)) ∉ insert {y_next, w_next} D_w := by
              simp only [Finset.mem_insert, not_or]
              exact ⟨hs_pn_ne, hp_not_Dw⟩
            have hCards : S_w.card = D_w.card + 2 := by
              rw [hSw_eq, Finset.card_insert_of_notMem hp_not_ins,
                  Finset.card_insert_of_notMem hn_not_Dw]
            have hIfP : (if w = w_prev then 1 else 0) = 1 := by split_ifs; rfl
            have hIfN : (if w = w_next then 1 else 0) = 1 := by split_ifs; rfl
            rw [hIfP, hIfN]
            change D_w.card + 1 + 1 = 2
            omega
          · have hSw_eq : S_w = insert {y_prev, w_prev} D_w := by
              ext s
              simp only [S_w, D_w, Finset.mem_insert, Finset.mem_filter, List.mem_toFinset]
              rw [hClassifyEdge w hw_Vc' s]
              constructor
              · rintro (h1 | ⟨_, h2⟩ | ⟨hc, _⟩)
                · exact Or.inr h1
                · exact Or.inl h2
                · exact False.elim (hwn hc)
              · rintro (h2 | h1)
                · exact Or.inr (Or.inl ⟨hwp, h2⟩)
                · exact Or.inl h1
            have hCards : S_w.card = D_w.card + 1 := by
              rw [hSw_eq, Finset.card_insert_of_notMem hp_not_Dw]
            have hIfP : (if w = w_prev then 1 else 0) = 1 := by split_ifs; rfl
            have hIfN : (if w = w_next then 1 else 0) = 0 := by split_ifs; rfl
            rw [hIfP, hIfN]
            change D_w.card + 1 + 0 = 2
            omega
          · have hSw_eq : S_w = insert {y_next, w_next} D_w := by
              ext s
              simp only [S_w, D_w, Finset.mem_insert, Finset.mem_filter, List.mem_toFinset]
              rw [hClassifyEdge w hw_Vc' s]
              constructor
              · rintro (h1 | ⟨hc, _⟩ | ⟨_, h3⟩)
                · exact Or.inr h1
                · exact False.elim (hwp hc)
                · exact Or.inl h3
              · rintro (h3 | h1)
                · exact Or.inr (Or.inr ⟨hwn, h3⟩)
                · exact Or.inl h1
            have hCards : S_w.card = D_w.card + 1 := by
              rw [hSw_eq, Finset.card_insert_of_notMem hn_not_Dw]
            have hIfP : (if w = w_prev then 1 else 0) = 0 := by split_ifs; rfl
            have hIfN : (if w = w_next then 1 else 0) = 1 := by split_ifs; rfl
            rw [hIfP, hIfN]
            change D_w.card + 0 + 1 = 2
            omega
          · have hSw_eq : S_w = D_w := by
              ext s
              simp only [S_w, D_w, Finset.mem_filter, List.mem_toFinset]
              rw [hClassifyEdge w hw_Vc' s]
              constructor
              · rintro (h1 | ⟨hc, _⟩ | ⟨hc, _⟩)
                · exact h1
                · exact False.elim (hwp hc)
                · exact False.elim (hwn hc)
              · intro h1; exact Or.inl h1
            have hCards : S_w.card = D_w.card := by rw [hSw_eq]
            have hIfP : (if w = w_prev then 1 else 0) = 0 := by split_ifs; rfl
            have hIfN : (if w = w_next then 1 else 0) = 0 := by split_ifs; rfl
            rw [hIfP, hIfN]
            change D_w.card + 0 + 0 = 2
            omega
        let Adj_Ec : Fin N → Fin N → Prop := fun a d => ∃ s ∈ E_c', a ∈ s ∧ d ∈ s
        have hAdjEc_symm : ∀ a d, Relation.ReflTransGen Adj_Ec a d → Relation.ReflTransGen Adj_Ec d a := by
          intro a d h
          induction h with
          | refl => exact .refl
          | tail _ hs ih =>
            rcases hs with ⟨s, hs_mem, h1, h2⟩
            exact (Relation.ReflTransGen.single ⟨s, hs_mem, h2, h1⟩).trans ih
        let A : Finset (Fin N) := V_c'.filter (fun w => Relation.ReflTransGen Adj_Ec w_prev w)
        let E_A : Finset (Finset (Fin N)) := E_c'.toFinset.filter (fun s => s ⊆ A)
        have hw_prev_A : w_prev ∈ A := Finset.mem_filter.mpr ⟨hw_prev_Vc', .refl⟩
        have hA_closed : ∀ s ∈ E_c', ∀ w ∈ A, w ∈ s → s ⊆ A := by
          intro s hs w hw_A hws u hus
          have hs_Vc' : s ⊆ V_c' := of_decide_eq_true (List.mem_filter.mp hs).2
          exact Finset.mem_filter.mpr ⟨hs_Vc' hus,
            (Finset.mem_filter.mp hw_A).2.tail ⟨s, hs, hws, hus⟩⟩
        have hDoubleCount : ∑ w ∈ A, (E_c'.toFinset.filter (fun s => w ∈ s)).card = 2 * E_A.card := by
          have hEach : ∀ w ∈ A, (E_c'.toFinset.filter (fun s => w ∈ s)).card =
              ∑ s ∈ E_A, if w ∈ s then 1 else 0 := by
            intro w hw_A
            have hFiltEq : E_c'.toFinset.filter (fun s => w ∈ s) = E_A.filter (fun s => w ∈ s) := by
              ext s
              simp only [E_A, Finset.mem_filter, List.mem_toFinset]
              constructor
              · rintro ⟨hs, hws⟩
                exact ⟨⟨hs, hA_closed s hs w hw_A hws⟩, hws⟩
              · rintro ⟨⟨hs, _⟩, hws⟩
                exact ⟨hs, hws⟩
            rw [hFiltEq, Finset.card_eq_sum_ones, Finset.sum_filter]
          rw [Finset.sum_congr rfl hEach, Finset.sum_comm]
          have hEachEdge : ∀ s ∈ E_A, (∑ w ∈ A, if w ∈ s then 1 else 0) = 2 := by
            intro s hs_EA
            have hs_Ec : s ∈ E_c' := List.mem_toFinset.mp (Finset.mem_filter.mp hs_EA).1
            have hs_subA : s ⊆ A := (Finset.mem_filter.mp hs_EA).2
            have hs_card2 : s.card = 2 := ((hLkEdges_iff s).mp (List.mem_filter.mp hs_Ec).1).1
            rw [← Finset.sum_filter]
            have hAFilt : A.filter (fun w => w ∈ s) = s := by
              ext w; simp only [Finset.mem_filter]
              exact ⟨fun h => h.2, fun h => ⟨hs_subA h, h⟩⟩
            rw [hAFilt, Finset.sum_const, smul_eq_mul, mul_one, hs_card2]
          rw [Finset.sum_congr rfl hEachEdge, Finset.sum_const, smul_eq_mul, mul_comm]
        have hSumDegA :
            (∑ w ∈ A, (E_c'.toFinset.filter (fun s => w ∈ s)).card) +
            (∑ w ∈ A, if w = w_prev then 1 else 0) +
            (∑ w ∈ A, if w = w_next then 1 else 0) = 2 * A.card := by
          calc (∑ w ∈ A, (E_c'.toFinset.filter (fun s => w ∈ s)).card) +
                (∑ w ∈ A, if w = w_prev then 1 else 0) +
                (∑ w ∈ A, if w = w_next then 1 else 0)
              = ∑ w ∈ A, ((E_c'.toFinset.filter (fun s => w ∈ s)).card +
                  (if w = w_prev then 1 else 0) + (if w = w_next then 1 else 0)) := by
                  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            _ = ∑ _w ∈ A, 2 := Finset.sum_congr rfl fun w hw =>
                  hDegId w (Finset.mem_filter.mp hw).1
            _ = 2 * A.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        have hSumPrev : (∑ w ∈ A, if w = w_prev then 1 else 0) = 1 := by
          rw [Finset.sum_eq_single w_prev]
          · simp
          · intro w _ hne; simp [hne]
          · intro hnot; exact False.elim (hnot hw_prev_A)
        have hw_next_A : w_next ∈ A := by
          by_contra hnotA
          have hSumNext0 : (∑ w ∈ A, if w = w_next then 1 else 0) = 0 := by
            refine Finset.sum_eq_zero fun w hw => ?_
            have hne : w ≠ w_next := fun h => hnotA (h ▸ hw)
            simp [hne]
          rw [hDoubleCount, hSumPrev, hSumNext0] at hSumDegA
          omega
        have hVc'_sub_A : ∀ w ∈ V_c', w ∈ A := by
          intro w_out hw_out_Vc'
          by_contra hw_out_notA
          have hw_out_lk : w_out ∈ lkVerts := (Finset.mem_filter.mp hw_out_Vc').1
          have hWalk := hLkConn.2 w_out hw_out_lk y_prev hy_prev_lk
          have hTrap : ∀ u : Fin N,
              Relation.ReflTransGen (fun a b => ∃ s ∈ lkEdges, a ∈ s ∧ b ∈ s) w_out u →
              u ∈ V_c' ∧ u ∉ A := by
            intro u hu_walk
            induction hu_walk with
            | refl => exact ⟨hw_out_Vc', hw_out_notA⟩
            | @tail u₁ u₂ _ hstep ih =>
              rcases hstep with ⟨s, hs_lk, hu₁_s, hu₂_s⟩
              rcases ih with ⟨hu₁_Vc', hu₁_notA⟩
              have hu₁_ne_p : u₁ ≠ w_prev := fun h => hu₁_notA (h ▸ hw_prev_A)
              have hu₁_ne_n : u₁ ≠ w_next := fun h => hu₁_notA (h ▸ hw_next_A)
              have hs_class := (hClassifyEdge u₁ hu₁_Vc' s).mp ⟨hs_lk, hu₁_s⟩
              rcases hs_class with ⟨hs_Ec, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
              · have hs_Vc' : s ⊆ V_c' := of_decide_eq_true (List.mem_filter.mp hs_Ec).2
                refine ⟨hs_Vc' hu₂_s, ?_⟩
                intro hu₂_A
                exact hu₁_notA (hA_closed s hs_Ec u₂ hu₂_A hu₂_s hu₁_s)
              · exact False.elim (hu₁_ne_p h1)
              · exact False.elim (hu₁_ne_n h2)
          exact hy_prev_not_Vc' (hTrap y_prev hWalk).1
        obtain ⟨w₁, hw₁_f1, hw₁_notB⟩ := Finset.not_subset.mp (hNotSub_c f₁ hf₁)
        obtain ⟨w₂, hw₂_f2, hw₂_notB⟩ := Finset.not_subset.mp (hNotSub_c f₂ hf₂)
        have hw₁_z : w₁ ≠ z := fun h => hw₁_notB (h ▸ hz_B)
        have hw₂_z : w₂ ≠ z := fun h => hw₂_notB (h ▸ hz_B)
        have hw₁_Vc' : w₁ ∈ V_c' := Finset.mem_filter.mpr
          ⟨hMemLkVerts (hDc_sub_lk f₁ hf₁) hz_f1 hw₁_f1 hw₁_z,
           Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₁, hf₁, hw₁_f1⟩, hw₁_notB⟩⟩
        have hw₂_Vc' : w₂ ∈ V_c' := Finset.mem_filter.mpr
          ⟨hMemLkVerts (hDc_sub_lk f₂ hf₂) hz_f2 hw₂_f2 hw₂_z,
           Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₂, hf₂, hw₂_f2⟩, hw₂_notB⟩⟩
        have hEcWalk : Relation.ReflTransGen Adj_Ec w₁ w₂ :=
          (hAdjEc_symm _ _ (Finset.mem_filter.mp (hVc'_sub_A w₁ hw₁_Vc')).2).trans
            (Finset.mem_filter.mp (hVc'_sub_A w₂ hw₂_Vc')).2
        have hStepStar : ∀ w : Fin N,
            Relation.ReflTransGen Adj_Ec w₁ w →
            w ∈ V_c' →
            ∀ g ∈ D_c, z ∈ g → w ∈ g → Relation.ReflTransGen DualAdj f₁ g := by
          intro w hw_walk
          induction hw_walk with
          | refl =>
            intro hw_in g hg hzg hwg
            have hw_nb : w₁ ∉ cyc.toFinset := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw_in).2).2
            exact Relation.ReflTransGen.single
              (hShareNotB f₁ hf₁ g hg w₁ hz_f1 hzg hw₁_f1 hwg hw₁_z
                (fun hsub => hw_nb (hsub (by simp))))
          | @tail a d _ hstep ih =>
            rcases hstep with ⟨s, hs_Ec, ha_s, hd_s⟩
            intro hd_Vc' g hg hzg hdg
            have hs_Vc' : s ⊆ V_c' := of_decide_eq_true (List.mem_filter.mp hs_Ec).2
            have ha_Vc' : a ∈ V_c' := hs_Vc' ha_s
            obtain ⟨_, _, hIns_lk⟩ := (hLkEdges_iff s).mp (List.mem_filter.mp hs_Ec).1
            have ha_sdiff := (Finset.mem_filter.mp ha_Vc').2
            have hIns_Dc : insert z s ∈ D_c := by
              rcases (hMemSplit _).mp hIns_lk with hc | hopp
              · exact hc
              · exfalso
                have ha_Vopp : a ∈ surf2Verts N D_opp :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hopp, Finset.mem_insert_of_mem ha_s⟩
                have ha_B : a ∈ cyc.toFinset := by
                  rw [← hInterV]; exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp ha_sdiff).1, ha_Vopp⟩
                exact (Finset.mem_sdiff.mp ha_sdiff).2 ha_B
            have h1 := ih ha_Vc' (insert z s) hIns_Dc (Finset.mem_insert_self z s)
              (Finset.mem_insert_of_mem ha_s)
            have hd_z : d ≠ z := hLkVertNeZ d (Finset.mem_filter.mp hd_Vc').1
            have hd_nb : d ∉ cyc.toFinset := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hd_Vc').2).2
            have h2 := hShareNotB (insert z s) hIns_Dc g hg d
              (Finset.mem_insert_self z s) hzg (Finset.mem_insert_of_mem hd_s) hdg hd_z
              (fun hsub => hd_nb (hsub (by simp)))
            exact h1.tail h2
        exact hStepStar w₂ hEcWalk hw₂_Vc' f₂ hf₂ hz_f2 hw₂_f2
      · have hAllDc : ∀ s ∈ lkEdges, insert z s ∈ D_c := by
          intro s hs
          obtain ⟨_, _, hIns_lk⟩ := (hLkEdges_iff s).mp hs
          rcases (hMemSplit _).mp hIns_lk with hc | hopp
          · exact hc
          · exfalso
            have hz_Vopp : z ∈ surf2Verts N D_opp :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hopp, Finset.mem_insert_self z s⟩
            have hz_inB : z ∈ cyc.toFinset := by
              rw [← hInterV]; exact Finset.mem_inter.mpr ⟨hz_Vc, hz_Vopp⟩
            exact hz_B hz_inB
        have hEr1 : (f₁.erase z).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem hz_f1, hCard3_lk f₁ (hDc_sub_lk f₁ hf₁)]
          omega
        have hEr2 : (f₂.erase z).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem hz_f2, hCard3_lk f₂ (hDc_sub_lk f₂ hf₂)]
          omega
        obtain ⟨w₁, hw₁_er⟩ := hEr1
        obtain ⟨w₂, hw₂_er⟩ := hEr2
        have hw₁_lk : w₁ ∈ lkVerts := hMemLkVerts (hDc_sub_lk f₁ hf₁) hz_f1
          (Finset.mem_of_mem_erase hw₁_er) (Finset.mem_erase.mp hw₁_er).1
        have hw₂_lk : w₂ ∈ lkVerts := hMemLkVerts (hDc_sub_lk f₂ hf₂) hz_f2
          (Finset.mem_of_mem_erase hw₂_er) (Finset.mem_erase.mp hw₂_er).1
        have hWalk := hLkConn.2 w₁ hw₁_lk w₂ hw₂_lk
        have hStepStar : ∀ w : Fin N,
            Relation.ReflTransGen (fun a b => ∃ s ∈ lkEdges, a ∈ s ∧ b ∈ s) w₁ w →
            w ∈ lkVerts →
            ∀ g ∈ D_c, z ∈ g → w ∈ g → Relation.ReflTransGen DualAdj f₁ g := by
          intro w hw_walk
          induction hw_walk with
          | refl =>
            intro hw_in g hg hzg hwg
            exact Relation.ReflTransGen.single
              (hShareNotB f₁ hf₁ g hg w₁ hz_f1 hzg (Finset.mem_of_mem_erase hw₁_er) hwg
                (hLkVertNeZ w₁ hw_in) (fun hsub => hz_B (hsub (by simp))))
          | @tail a d _ hstep ih =>
            rcases hstep with ⟨s, hs_lk, ha_s, hd_s⟩
            intro hd_lk g hg hzg hdg
            have ha_lk : a ∈ lkVerts := Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hs_lk, ha_s⟩
            have hIns_Dc : insert z s ∈ D_c := hAllDc s hs_lk
            have h1 := ih ha_lk (insert z s) hIns_Dc (Finset.mem_insert_self z s)
              (Finset.mem_insert_of_mem ha_s)
            have h2 := hShareNotB (insert z s) hIns_Dc g hg d
              (Finset.mem_insert_self z s) hzg (Finset.mem_insert_of_mem hd_s) hdg
              (hLkVertNeZ d hd_lk) (fun hsub => hz_B (hsub (by simp)))
            exact h1.tail h2
        exact hStepStar w₂ hWalk hw₂_lk f₂ hf₂ hz_f2 (Finset.mem_of_mem_erase hw₂_er)
    have hDualConn : ∀ f₁ ∈ D_c, ∀ f₂ ∈ D_c, Relation.ReflTransGen DualAdj f₁ f₂ := by
      intro f₁ hf₁ f₂ hf₂
      have hf₁_ne : f₁.Nonempty := Finset.card_pos.mp (by rw [hCard3_lk f₁ (hDc_sub_lk f₁ hf₁)]; omega)
      have hf₂_ne : f₂.Nonempty := Finset.card_pos.mp (by rw [hCard3_lk f₂ (hDc_sub_lk f₂ hf₂)]; omega)
      obtain ⟨z₁, hz₁_f1⟩ := hf₁_ne
      obtain ⟨z₂, hz₂_f2⟩ := hf₂_ne
      have hz₁_Vc : z₁ ∈ surf2Verts N D_c :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₁, hf₁, hz₁_f1⟩
      have hz₂_Vc : z₂ ∈ surf2Verts N D_c :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₂, hf₂, hz₂_f2⟩
      have hWalk := hConn_c.2 z₁ hz₁_Vc z₂ hz₂_Vc
      have hStepVert : ∀ z : Fin N,
          Relation.ReflTransGen Adj_c z₁ z →
          ∀ g ∈ D_c, z ∈ g → Relation.ReflTransGen DualAdj f₁ g := by
        intro z hz_walk
        induction hz_walk with
        | refl =>
          intro g hg hzg
          exact hStarDual z₁ hz₁_Vc f₁ hf₁ g hg hz₁_f1 hzg
        | @tail a d _ hstep ih =>
          rcases hstep with ⟨f_br, hf_br, ha_br, hd_br⟩
          intro g hg hdg
          have hd_Vc : d ∈ surf2Verts N D_c :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, f_br, hf_br, hd_br⟩
          exact (ih f_br hf_br ha_br).trans (hStarDual d hd_Vc f_br hf_br g hg hd_br hdg)
      exact hStepVert z₂ hWalk f₂ hf₂ hz₂_f2
    let V_int : Finset (Fin N) := surf2Verts N D_c \ cyc.toFinset
    let R_int : Fin N → Fin N → Prop :=
      fun a d => a ∈ V_int ∧ d ∈ V_int ∧ ∃ f ∈ D_c, a ∈ f ∧ d ∈ f
    have hIntConn : ∀ w₁ ∈ V_int, ∀ w₂ ∈ V_int, Relation.ReflTransGen R_int w₁ w₂ := by
      intro w₁ hw₁ w₂ hw₂
      rcases (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw₁).1).2 with ⟨f_in, hf_in, hw₁_fin⟩
      rcases (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw₂).1).2 with ⟨f_out, hf_out, hw₂_fout⟩
      have hWalk := hDualConn f_in hf_in f_out hf_out
      have hPropInt : ∀ g : Finset (Fin N),
          Relation.ReflTransGen DualAdj f_in g →
          ∃ w' ∈ g, w' ∈ V_int ∧ Relation.ReflTransGen R_int w₁ w' := by
        intro g hg_walk
        induction hg_walk with
        | refl => exact ⟨w₁, hw₁_fin, hw₁, .refl⟩
        | @tail g₁ g₂ _ hstep ih =>
          rcases ih with ⟨w', hw'_g1, hw'_int, hw₁_w'⟩
          rcases hstep with ⟨hg₁_Dc, _, e, _, he_g1, he_g2, he_notB⟩
          obtain ⟨w_e, hwe_e, hwe_notB⟩ := Finset.not_subset.mp he_notB
          have hwe_int : w_e ∈ V_int := Finset.mem_sdiff.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, g₁, hg₁_Dc, he_g1 hwe_e⟩, hwe_notB⟩
          exact ⟨w_e, he_g2 hwe_e, hwe_int,
            hw₁_w'.tail ⟨hw'_int, hwe_int, g₁, hg₁_Dc, hw'_g1, he_g1 hwe_e⟩⟩
      obtain ⟨w', hw'_fout, hw'_int, hw₁_w'⟩ := hPropInt f_out hWalk
      exact hw₁_w'.tail ⟨hw'_int, hw₂, f_out, hf_out, hw'_fout, hw₂_fout⟩
    exact ⟨hConn_c, hDualConn, hVint_ne, hIntConn⟩
  intro n_amb K' ι_K' σ'_side N₂ tris₂ vMap hTwoSided hOri _hNodup2 u b us hk3 hus_nd hu_not hPermArrows
  classical
  rcases hTwoSided with ⟨hMan, _hInjIota, hvMap_inj, hNoTetSub, hEdgeFull, hFaceFull,
    hTwoCollar, hNoBdry, _hZeroIff, hOutSign, hNoBothSigns⟩
  rcases hMan with ⟨_hTetsNe, hTetsNd, hTetCard4, hVertInTet, _hFace12, _hOriCancel, hVertLink⟩
  have hTriDist : ∀ t ∈ tris₂, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := hOri.2.2.2.1
  let v_u : Fin K'.n := vMap u
  let C'₁ : Finset (Fin K'.n) := Finset.univ.image vMap
  let B_u : Finset (Fin K'.n) := (us.map vMap).toFinset
  let D_of : Bool → List (Finset (Fin K'.n)) := fun c => fc1clHemiTris K' σ'_side vMap u c
  let sgn_of : Bool → ℤ := fun c => if c then 1 else -1
  let lkTris : List (Finset (Fin K'.n)) :=
    (K'.tets.filter (fun t => decide (v_u ∈ zhTetFinset t))).map (fun t => zhTetFinset t \ {v_u})
  have hv_u_C : v_u ∈ C'₁ := Finset.mem_image_of_mem vMap (Finset.mem_univ u)
  obtain ⟨t₀, ht₀_mem, hv_t0⟩ := hVertInTet v_u
  have hv_no_bdry : ∀ f : Finset (Fin K'.n), K'.isBdryFace f → v_u ∉ f :=
    hNoBdry t₀ ht₀_mem ⟨v_u, Finset.mem_inter.mpr ⟨hv_t0, hv_u_C⟩⟩ v_u hv_t0
  obtain ⟨hClosedLk, hConnLk, hChiLk⟩ := (hVertLink v_u).1 hv_no_bdry
  change IsClosedCombSurf2 K'.n lkTris at hClosedLk
  change IsSimpleGraphConn (surf2Verts K'.n lkTris) lkTris at hConnLk
  change ((surf2Verts K'.n lkTris).card : ℤ) - ((surf2Edges K'.n lkTris).card : ℤ) +
    (lkTris.length : ℤ) = 2 at hChiLk
  have hInsertVu : ∀ t, v_u ∈ zhTetFinset t → insert v_u (zhTetFinset t \ {v_u}) = zhTetFinset t := by
    intro t hv
    rw [Finset.sdiff_singleton_eq_erase, Finset.insert_erase hv]
  have hTetInj : ∀ ⦃t₁⦄, t₁ ∈ K'.tets → ∀ ⦃t₂⦄, t₂ ∈ K'.tets →
      zhTetFinset t₁ = zhTetFinset t₂ → t₁ = t₂ :=
    List.inj_on_of_nodup_map hTetsNd
  have hTetsListNd : K'.tets.Nodup := List.Nodup.of_map zhTetFinset hTetsNd
  have hD_nd : ∀ c : Bool, (D_of c).Nodup := by
    intro c
    refine List.Nodup.map_on ?_ (hTetsListNd.filter _)
    intro t₁ ht₁ t₂ ht₂ hEq
    have hv₁ : v_u ∈ zhTetFinset t₁ := (of_decide_eq_true (List.mem_filter.mp ht₁).2).1
    have hv₂ : v_u ∈ zhTetFinset t₂ := (of_decide_eq_true (List.mem_filter.mp ht₂).2).1
    apply hTetInj (List.mem_filter.mp ht₁).1 (List.mem_filter.mp ht₂).1
    rw [← hInsertVu t₁ hv₁, hEq, hInsertVu t₂ hv₂]
  have hD_tri_props : ∀ (c : Bool), ∀ f ∈ D_of c,
      f.card = 3 ∧ v_u ∉ f ∧ ¬ (f ⊆ C'₁) ∧ ∀ z ∈ f \ C'₁, σ'_side z = sgn_of c := by
    intro c f hf
    rcases List.mem_map.mp hf with ⟨t, ht_filt, rfl⟩
    have ht_mem : t ∈ K'.tets := (List.mem_filter.mp ht_filt).1
    obtain ⟨hv_t, w_s, hw_s_t, hw_s_sgn⟩ := of_decide_eq_true (List.mem_filter.mp ht_filt).2
    have hIntNe : (zhTetFinset t ∩ C'₁).Nonempty :=
      ⟨v_u, Finset.mem_inter.mpr ⟨hv_t, hv_u_C⟩⟩
    refine ⟨?_, by simp [v_u], ?_, ?_⟩
    · rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hv_t, hTetCard4 t ht_mem]
    · intro hsub
      obtain ⟨w₀, hw₀_t, hw₀_notC⟩ := Finset.not_subset.mp (hNoTetSub t ht_mem)
      have hw₀_ne : w₀ ≠ v_u := fun h => hw₀_notC (h ▸ hv_u_C)
      exact hw₀_notC (hsub (Finset.mem_sdiff.mpr ⟨hw₀_t, Finset.notMem_singleton.mpr hw₀_ne⟩))
    · intro z hz_sdiff
      have hz_t : z ∈ zhTetFinset t := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hz_sdiff).1).1
      have hz_notC : z ∉ C'₁ := (Finset.mem_sdiff.mp hz_sdiff).2
      have hz_pm := hOutSign t ht_mem hIntNe z hz_t hz_notC
      have hNoBoth := hNoBothSigns t ht_mem hIntNe
      cases c
      · dsimp [sgn_of] at hw_s_sgn ⊢
        rcases hz_pm with hneg | hpos
        · exact hneg
        · exact False.elim (hNoBoth ⟨⟨w_s, hw_s_t, hw_s_sgn⟩, ⟨z, hz_t, hpos⟩⟩)
      · dsimp [sgn_of] at hw_s_sgn ⊢
        rcases hz_pm with hneg | hpos
        · exact False.elim (hNoBoth ⟨⟨z, hz_t, hneg⟩, ⟨w_s, hw_s_t, hw_s_sgn⟩⟩)
        · exact hpos
  have hDisjD : ∀ f ∈ D_of true, ∀ g ∈ D_of false, f ≠ g := by
    intro f hf g hg hEq
    rcases List.mem_map.mp hf with ⟨t₁, ht₁_filt, rfl⟩
    rcases List.mem_map.mp hg with ⟨t₂, ht₂_filt, rfl⟩
    have ht₁_mem : t₁ ∈ K'.tets := (List.mem_filter.mp ht₁_filt).1
    obtain ⟨hv₁, w₁, hw₁_t, hw₁_sgn⟩ := of_decide_eq_true (List.mem_filter.mp ht₁_filt).2
    obtain ⟨hv₂, w₂, hw₂_t, hw₂_sgn⟩ := of_decide_eq_true (List.mem_filter.mp ht₂_filt).2
    have hTetEq : zhTetFinset t₁ = zhTetFinset t₂ := by
      have hEq' : zhTetFinset t₁ \ {v_u} = zhTetFinset t₂ \ {v_u} := hEq
      rw [← hInsertVu t₁ hv₁, hEq', hInsertVu t₂ hv₂]
    have hIntNe : (zhTetFinset t₁ ∩ C'₁).Nonempty :=
      ⟨v_u, Finset.mem_inter.mpr ⟨hv₁, hv_u_C⟩⟩
    exact hNoBothSigns t₁ ht₁_mem hIntNe ⟨⟨w₂, hTetEq.symm ▸ hw₂_t, hw₂_sgn⟩, ⟨w₁, hw₁_t, hw₁_sgn⟩⟩
  have hAppNd : (D_of true ++ D_of false).Nodup :=
    List.nodup_append.mpr ⟨hD_nd true, hD_nd false, hDisjD⟩
  have hPermAll : lkTris.Perm (D_of true ++ D_of false) := by
    refine (List.perm_ext_iff_of_nodup hClosedLk.2.1 hAppNd).mpr ?_
    intro f
    rw [List.mem_append]
    constructor
    · intro hf_lk
      rcases List.mem_map.mp hf_lk with ⟨t, ht_filt, rfl⟩
      have ht_mem : t ∈ K'.tets := (List.mem_filter.mp ht_filt).1
      have hv_t : v_u ∈ zhTetFinset t := of_decide_eq_true (List.mem_filter.mp ht_filt).2
      obtain ⟨w₀, hw₀_t, hw₀_notC⟩ := Finset.not_subset.mp (hNoTetSub t ht_mem)
      have hIntNe : (zhTetFinset t ∩ C'₁).Nonempty :=
        ⟨v_u, Finset.mem_inter.mpr ⟨hv_t, hv_u_C⟩⟩
      rcases hOutSign t ht_mem hIntNe w₀ hw₀_t hw₀_notC with hneg | hpos
      · exact Or.inr (List.mem_map.mpr ⟨t,
          List.mem_filter.mpr ⟨ht_mem, decide_eq_true ⟨hv_t, w₀, hw₀_t, hneg⟩⟩, rfl⟩)
      · exact Or.inl (List.mem_map.mpr ⟨t,
          List.mem_filter.mpr ⟨ht_mem, decide_eq_true ⟨hv_t, w₀, hw₀_t, hpos⟩⟩, rfl⟩)
    · rintro (hf_t | hf_f)
      · rcases List.mem_map.mp hf_t with ⟨t, ht_filt, rfl⟩
        exact List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨(List.mem_filter.mp ht_filt).1,
          decide_eq_true (of_decide_eq_true (List.mem_filter.mp ht_filt).2).1⟩, rfl⟩
      · rcases List.mem_map.mp hf_f with ⟨t, ht_filt, rfl⟩
        exact List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨(List.mem_filter.mp ht_filt).1,
          decide_eq_true (of_decide_eq_true (List.mem_filter.mp ht_filt).2).1⟩, rfl⟩
  have hD_sub_lk : ∀ (c : Bool), ∀ f ∈ D_of c, f ∈ lkTris := by
    intro c f hf
    rw [hPermAll.mem_iff, List.mem_append]
    cases c
    · exact Or.inr hf
    · exact Or.inl hf
  have hCycNd : (us.map vMap).Nodup := hus_nd.map hvMap_inj
  have hBu_card : B_u.card = us.length := by
    dsimp [B_u]
    rw [List.toFinset_card_of_nodup hCycNd, List.length_map]
  have hBu_sub_C : B_u ⊆ C'₁ := by
    intro y hy
    rcases List.mem_map.mp (List.mem_toFinset.mp hy) with ⟨x, _, rfl⟩
    exact Finset.mem_image_of_mem vMap (Finset.mem_univ x)
  have hvu_not_Bu : v_u ∉ B_u := by
    intro h
    rcases List.mem_map.mp (List.mem_toFinset.mp h) with ⟨x, hx_us, hEq⟩
    exact hu_not (hvMap_inj hEq ▸ hx_us)
  have hArrowFwd : ∀ i : Fin us.length, ∃ τ ∈ tris₂,
      ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n)) =
        {v_u, vMap (us[i.val]'i.isLt),
         vMap (us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))} := by
    intro i
    let a := us[i.val]'i.isLt
    let d := us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
    have had_mem : (a, d) ∈ combLinkArrows tris₂ u := by
      rw [hPermArrows.mem_iff, List.mem_map]
      exact ⟨i, List.mem_finRange _, rfl⟩
    rcases List.mem_filterMap.mp had_mem with ⟨τ, hτ, hOpt⟩
    refine ⟨τ, hτ, ?_⟩
    split_ifs at hOpt with h1 h2 h3
    · injection hOpt with hp
      rcases Prod.mk.inj hp with ⟨ha, hd⟩
      dsimp only [a, d, v_u] at ha hd ⊢
      rw [← h1, ha, hd]
    · injection hOpt with hp
      rcases Prod.mk.inj hp with ⟨ha, hd⟩
      dsimp only [a, d, v_u] at ha hd ⊢
      rw [← h2, ha, hd]
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · injection hOpt with hp
      rcases Prod.mk.inj hp with ⟨ha, hd⟩
      dsimp only [a, d, v_u] at ha hd ⊢
      rw [← h3, ha, hd]
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hArrowBwd : ∀ τ ∈ tris₂, u ∈ dTriFinset τ →
      ∃ i : Fin us.length,
        dTriFinset τ =
          {u, us[i.val]'i.isLt,
           us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))} ∧
        ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n)) =
          {v_u, vMap (us[i.val]'i.isLt),
           vMap (us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))} := by
    intro τ hτ hu_in
    have hex_arrow : ∃ p ∈ combLinkArrows tris₂ u,
        dTriFinset τ = {u, p.1, p.2} ∧
        ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n)) = {v_u, vMap p.1, vMap p.2} := by
      by_cases h1 : u = τ.1
      · refine ⟨(τ.2.1, τ.2.2), List.mem_filterMap.mpr ⟨τ, hτ, by split_ifs; rfl⟩, ?_, ?_⟩
        · subst h1; rfl
        · subst h1; rfl
      · by_cases h2 : u = τ.2.1
        · refine ⟨(τ.2.2, τ.1), List.mem_filterMap.mpr ⟨τ, hτ, by split_ifs; rfl⟩, ?_, ?_⟩
          · subst h2; ext x; simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
          · subst h2; ext x; simp only [v_u, Finset.mem_insert, Finset.mem_singleton]; tauto
        · have h3 : u = τ.2.2 := by
            simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hu_in
            rcases hu_in with h | h | h
            · exact False.elim (h1 h)
            · exact False.elim (h2 h)
            · exact h
          refine ⟨(τ.1, τ.2.1), List.mem_filterMap.mpr ⟨τ, hτ, by split_ifs; rfl⟩, ?_, ?_⟩
          · subst h3; ext x; simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
          · subst h3; ext x; simp only [v_u, Finset.mem_insert, Finset.mem_singleton]; tauto
    rcases hex_arrow with ⟨⟨a, d⟩, had_mem, hTriEq, hvTriEq⟩
    rw [hPermArrows.mem_iff, List.mem_map] at had_mem
    rcases had_mem with ⟨i, _, hi_eq⟩
    rcases Prod.mk.inj hi_eq with ⟨rfl, rfl⟩
    exact ⟨i, hTriEq, hvTriEq⟩
  have hCollarTri : ∀ (c : Bool) (i : Fin us.length), ∃ g ∈ D_of c,
      ({vMap (us[i.val]'i.isLt),
        vMap (us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))} :
        Finset (Fin K'.n)) ⊆ g := by
    intro c i
    obtain ⟨τ, hτ, hf_eq⟩ := hArrowFwd i
    let f_τ : Finset (Fin K'.n) := {vMap τ.1, vMap τ.2.1, vMap τ.2.2}
    rcases hTriDist τ hτ with ⟨hd12, hd23, hd31⟩
    have hf_card3 : f_τ.card = 3 := by
      have hn1 : vMap τ.1 ∉ ({vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hd12 (hvMap_inj h), fun h => hd31 (hvMap_inj h).symm⟩
      rw [Finset.card_insert_of_notMem hn1,
          Finset.card_pair (fun h => hd23 (hvMap_inj h))]
    have ha_ne_vu : vMap (us[i.val]'i.isLt) ≠ v_u :=
      fun h => hu_not (hvMap_inj h ▸ List.getElem_mem _)
    have hd_ne_vu : vMap (us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) ≠ v_u :=
      fun h => hu_not (hvMap_inj h ▸ List.getElem_mem _)
    cases c
    · obtain ⟨t_neg, ht_neg, hf_sub, hw_sgn⟩ := (hTwoCollar τ hτ).1
      have hSd1 : (zhTetFinset t_neg \ f_τ).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hf_sub, hTetCard4 t_neg ht_neg, hf_card3]
      obtain ⟨w_n, hwn_eq⟩ := Finset.card_eq_one.mp hSd1
      have hwn_in : w_n ∈ zhTetFinset t_neg \ f_τ := by rw [hwn_eq]; simp
      have hvu_t : v_u ∈ zhTetFinset t_neg := hf_sub (by rw [hf_eq]; simp)
      refine ⟨zhTetFinset t_neg \ {v_u}, List.mem_map.mpr ⟨t_neg,
        List.mem_filter.mpr ⟨ht_neg, decide_eq_true ⟨hvu_t, w_n,
          (Finset.mem_sdiff.mp hwn_in).1, hw_sgn w_n hwn_in⟩⟩, rfl⟩, ?_⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_sdiff.mpr ⟨hf_sub (by rw [hf_eq]; simp), Finset.notMem_singleton.mpr ha_ne_vu⟩
      · exact Finset.mem_sdiff.mpr ⟨hf_sub (by rw [hf_eq]; simp), Finset.notMem_singleton.mpr hd_ne_vu⟩
    · obtain ⟨t_pos, ht_pos, hf_sub, hw_sgn, _⟩ := (hTwoCollar τ hτ).2
      have hSd1 : (zhTetFinset t_pos \ f_τ).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hf_sub, hTetCard4 t_pos ht_pos, hf_card3]
      obtain ⟨w_p, hwp_eq⟩ := Finset.card_eq_one.mp hSd1
      have hwp_in : w_p ∈ zhTetFinset t_pos \ f_τ := by rw [hwp_eq]; simp
      have hvu_t : v_u ∈ zhTetFinset t_pos := hf_sub (by rw [hf_eq]; simp)
      refine ⟨zhTetFinset t_pos \ {v_u}, List.mem_map.mpr ⟨t_pos,
        List.mem_filter.mpr ⟨ht_pos, decide_eq_true ⟨hvu_t, w_p,
          (Finset.mem_sdiff.mp hwp_in).1, hw_sgn w_p hwp_in⟩⟩, rfl⟩, ?_⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_sdiff.mpr ⟨hf_sub (by rw [hf_eq]; simp), Finset.notMem_singleton.mpr ha_ne_vu⟩
      · exact Finset.mem_sdiff.mpr ⟨hf_sub (by rw [hf_eq]; simp), Finset.notMem_singleton.mpr hd_ne_vu⟩
  have hD_ne : ∀ c : Bool, D_of c ≠ [] := by
    intro c hnil
    obtain ⟨g, hg, _⟩ := hCollarTri c ⟨0, by omega⟩
    rw [hnil] at hg
    exact List.not_mem_nil hg
  have hBu_sub_V : ∀ c : Bool, B_u ⊆ surf2Verts K'.n (D_of c) := by
    intro c y hy
    rcases List.mem_map.mp (List.mem_toFinset.mp hy) with ⟨x, hx_us, rfl⟩
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx_us
    obtain ⟨g, hg, hsub⟩ := hCollarTri c ⟨idx, hidx⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, g, hg, hsub (by simp)⟩
  have hInterC : ∀ c : Bool, surf2Verts K'.n (D_of c) ∩ C'₁ = B_u := by
    intro c
    ext y
    constructor
    · intro hy
      rcases Finset.mem_inter.mp hy with ⟨hy_V, hy_C⟩
      rcases (Finset.mem_filter.mp hy_V).2 with ⟨f, hf_Dc, hy_f⟩
      rcases List.mem_map.mp hf_Dc with ⟨t, ht_filt, rfl⟩
      have ht_mem : t ∈ K'.tets := (List.mem_filter.mp ht_filt).1
      have hv_t : v_u ∈ zhTetFinset t := (of_decide_eq_true (List.mem_filter.mp ht_filt).2).1
      have hy_t : y ∈ zhTetFinset t := (Finset.mem_sdiff.mp hy_f).1
      have hy_ne_vu : y ≠ v_u := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hy_f).2
      let e : Finset (Fin K'.n) := {v_u, y}
      have he_subC : e ⊆ C'₁ := by
        intro z hz; simp only [e, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have he_subT : e ⊆ zhTetFinset t := by
        intro z hz; simp only [e, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      obtain ⟨τ, hτ, he_sub_τ⟩ := hEdgeFull e (Finset.card_pair hy_ne_vu.symm) he_subC ⟨t, ht_mem, he_subT⟩
      rcases Finset.mem_image.mp hy_C with ⟨x, _, rfl⟩
      have hu_in_τ : u ∈ dTriFinset τ := by
        have hv_in : vMap u ∈ ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n)) :=
          he_sub_τ (by simp [e, v_u])
        simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hv_in ⊢
        rcases hv_in with h | h | h
        · exact Or.inl (hvMap_inj h)
        · exact Or.inr (Or.inl (hvMap_inj h))
        · exact Or.inr (Or.inr (hvMap_inj h))
      obtain ⟨i, _, hvTriEq⟩ := hArrowBwd τ hτ hu_in_τ
      have hx_in : vMap x ∈ ({v_u, vMap (us[i.val]'i.isLt),
          vMap (us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))} :
          Finset (Fin K'.n)) := by
        rw [← hvTriEq]
        exact he_sub_τ (by simp [e])
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in
      rcases hx_in with h1 | h2 | h3
      · exact False.elim (hy_ne_vu h1)
      · rw [h2]; exact List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem _))
      · rw [h3]; exact List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem _))
    · intro hy
      exact Finset.mem_inter.mpr ⟨hBu_sub_V c hy, hBu_sub_C hy⟩
  have hVint_iff : ∀ (c : Bool) (w : Fin K'.n),
      w ∈ surf2Verts K'.n (D_of c) \ B_u ↔
        (w ∉ C'₁ ∧ σ'_side w = sgn_of c ∧ ∃ f ∈ D_of c, w ∈ f) := by
    intro c w
    constructor
    · intro hw
      rcases Finset.mem_sdiff.mp hw with ⟨hw_V, hw_notBu⟩
      have hw_notC : w ∉ C'₁ := by
        intro hwC
        apply hw_notBu
        rw [← hInterC c]
        exact Finset.mem_inter.mpr ⟨hw_V, hwC⟩
      rcases (Finset.mem_filter.mp hw_V).2 with ⟨f, hf_Dc, hw_f⟩
      have hw_sgn : σ'_side w = sgn_of c :=
        (hD_tri_props c f hf_Dc).2.2.2 w (Finset.mem_sdiff.mpr ⟨hw_f, hw_notC⟩)
      exact ⟨hw_notC, hw_sgn, f, hf_Dc, hw_f⟩
    · rintro ⟨hw_notC, _, f, hf_Dc, hw_f⟩
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf_Dc, hw_f⟩,
        fun hwBu => hw_notC (hBu_sub_C hwBu)⟩
  have hInterV_both : surf2Verts K'.n (D_of true) ∩ surf2Verts K'.n (D_of false) = B_u := by
    ext w
    constructor
    · intro hw
      rcases Finset.mem_inter.mp hw with ⟨hw_t, hw_f⟩
      by_contra hw_notBu
      have h1 : σ'_side w = 1 :=
        ((hVint_iff true w).mp (Finset.mem_sdiff.mpr ⟨hw_t, hw_notBu⟩)).2.1
      have h2 : σ'_side w = -1 :=
        ((hVint_iff false w).mp (Finset.mem_sdiff.mpr ⟨hw_f, hw_notBu⟩)).2.1
      omega
    · intro hw
      exact Finset.mem_inter.mpr ⟨hBu_sub_V true hw, hBu_sub_V false hw⟩
  let e_cyc : Fin us.length → Finset (Fin K'.n) := fun i =>
    {vMap (us[i.val]'i.isLt),
     vMap (us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))}
  let E_cyc : Finset (Finset (Fin K'.n)) := ((List.finRange us.length).map e_cyc).toFinset
  have he_cyc_card2 : ∀ i : Fin us.length, (e_cyc i).card = 2 := by
    intro i
    apply Finset.card_pair
    intro hEq
    have hIdx : i.val = (i.val + 1) % us.length :=
      (hus_nd.getElem_inj_iff).mp (hvMap_inj hEq)
    by_cases h1 : i.val + 1 < us.length
    · rw [Nat.mod_eq_of_lt h1] at hIdx; omega
    · have hk_eq : i.val + 1 = us.length := by omega
      rw [hk_eq, Nat.mod_self] at hIdx; omega
  have he_cyc_inj : Function.Injective e_cyc := by
    intro i j hEq
    let i' : Fin us.length := ⟨(i.val + 1) % us.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
    let j' : Fin us.length := ⟨(j.val + 1) % us.length, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩
    have hii' : i ≠ i' := by
      intro h
      have hv : i.val = (i.val + 1) % us.length := congrArg Fin.val h
      by_cases h1 : i.val + 1 < us.length
      · rw [Nat.mod_eq_of_lt h1] at hv; omega
      · have hk_eq : i.val + 1 = us.length := by omega
        rw [hk_eq, Nat.mod_self] at hv; omega
    have hi_in : vMap (us[i.val]'i.isLt) ∈ e_cyc j := by rw [← hEq]; simp [e_cyc]
    simp only [e_cyc, Finset.mem_insert, Finset.mem_singleton] at hi_in
    rcases hi_in with h1 | h2
    · exact Fin.ext ((hus_nd.getElem_inj_iff).mp (hvMap_inj h1))
    · exfalso
      have hij' : i.val = j'.val := (hus_nd.getElem_inj_iff).mp (hvMap_inj h2)
      have hi'_in : vMap (us[i'.val]'i'.isLt) ∈ e_cyc j := by rw [← hEq]; simp [e_cyc, i']
      simp only [e_cyc, Finset.mem_insert, Finset.mem_singleton] at hi'_in
      rcases hi'_in with h3 | h4
      · have hi'j : i'.val = j.val := (hus_nd.getElem_inj_iff).mp (hvMap_inj h3)
        dsimp only [i', j'] at hij' hi'j
        by_cases hj1 : j.val + 1 < us.length
        · rw [Nat.mod_eq_of_lt hj1] at hij'
          by_cases hi1 : i.val + 1 < us.length
          · rw [Nat.mod_eq_of_lt hi1] at hi'j; omega
          · have hk_eq : i.val + 1 = us.length := by omega
            rw [hk_eq, Nat.mod_self] at hi'j; omega
        · have hjk : j.val + 1 = us.length := by omega
          rw [hjk, Nat.mod_self] at hij'
          rw [hij', Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < us.length)] at hi'j
          omega
      · have hi'j' : i'.val = j'.val := (hus_nd.getElem_inj_iff).mp (hvMap_inj h4)
        exact hii' (Fin.ext (hij'.trans hi'j'.symm))
  have hEcyc_card : E_cyc.card = us.length := by
    dsimp [E_cyc]
    rw [List.toFinset_card_of_nodup ((List.nodup_finRange _).map he_cyc_inj),
        List.length_map, List.length_finRange]
  have hEcyc_sub_edges : ∀ c : Bool, E_cyc ⊆ surf2Edges K'.n (D_of c) := by
    intro c e he
    rcases List.mem_map.mp (List.mem_toFinset.mp he) with ⟨i, _, rfl⟩
    obtain ⟨g, hg, hsub⟩ := hCollarTri c i
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_cyc_card2 i, g, hg, hsub⟩
  have hSubBu_iff_Ecyc : ∀ (c : Bool), ∀ e ∈ surf2Edges K'.n (D_of c),
      e ⊆ B_u ↔ e ∈ E_cyc := by
    intro c e he_edge
    constructor
    · intro he_sub_Bu
      obtain ⟨he_card2, f, hf_Dc, he_sub_f⟩ := (Finset.mem_filter.mp he_edge).2
      rcases List.mem_map.mp hf_Dc with ⟨t, ht_filt, rfl⟩
      have ht_mem : t ∈ K'.tets := (List.mem_filter.mp ht_filt).1
      have hv_t : v_u ∈ zhTetFinset t := (of_decide_eq_true (List.mem_filter.mp ht_filt).2).1
      have hvu_not_e : v_u ∉ e := fun h => hvu_not_Bu (he_sub_Bu h)
      have hIns_card3 : (insert v_u e).card = 3 := by
        rw [Finset.card_insert_of_notMem hvu_not_e, he_card2]
      have hIns_subC : insert v_u e ⊆ C'₁ := by
        intro x hx; simp only [Finset.mem_insert] at hx
        rcases hx with rfl | hxe
        · exact hv_u_C
        · exact hBu_sub_C (he_sub_Bu hxe)
      have hIns_subT : insert v_u e ⊆ zhTetFinset t := by
        intro x hx; simp only [Finset.mem_insert] at hx
        rcases hx with rfl | hxe
        · exact hv_t
        · exact (Finset.mem_sdiff.mp (he_sub_f hxe)).1
      obtain ⟨τ, hτ, hIns_eq⟩ := hFaceFull (insert v_u e) hIns_card3 hIns_subC ⟨t, ht_mem, hIns_subT⟩
      have hu_in_τ : u ∈ dTriFinset τ := by
        have hv_in : vMap u ∈ ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n)) := by
          rw [← hIns_eq]; exact Finset.mem_insert_self v_u e
        simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hv_in ⊢
        rcases hv_in with h | h | h
        · exact Or.inl (hvMap_inj h)
        · exact Or.inr (Or.inl (hvMap_inj h))
        · exact Or.inr (Or.inr (hvMap_inj h))
      obtain ⟨i, _, hvTriEq⟩ := hArrowBwd τ hτ hu_in_τ
      have hIns_eq2 : insert v_u e = insert v_u (e_cyc i) := hIns_eq.trans hvTriEq
      have hecyc_sub_Bu : e_cyc i ⊆ B_u := by
        intro x hx
        simp only [e_cyc, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;>
          exact List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem _))
      have hvu_not_ecyc : v_u ∉ e_cyc i := fun h => hvu_not_Bu (hecyc_sub_Bu h)
      have he_eq : e = e_cyc i := by
        rw [← Finset.erase_insert hvu_not_e, hIns_eq2, Finset.erase_insert hvu_not_ecyc]
      rw [he_eq]
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩)
    · intro he_Ecyc
      rcases List.mem_map.mp (List.mem_toFinset.mp he_Ecyc) with ⟨i, _, rfl⟩
      intro x hx
      simp only [e_cyc, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;>
        exact List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem _))
  have hEdges_sub_lk : ∀ c : Bool, surf2Edges K'.n (D_of c) ⊆ surf2Edges K'.n lkTris := by
    intro c e he
    rcases (Finset.mem_filter.mp he).2 with ⟨hc2, f, hf, hef⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc2, f, hD_sub_lk c f hf, hef⟩
  have hMultSum : ∀ e ∈ surf2Edges K'.n lkTris,
      ((D_of true).filter (fun f => decide (e ⊆ f))).length +
        ((D_of false).filter (fun f => decide (e ⊆ f))).length = 2 := by
    intro e he_lk
    have h2 := hClosedLk.2.2.2.1 e he_lk
    have hPermF := hPermAll.filter (fun f => decide (e ⊆ f))
    have hLen := hPermF.length_eq
    rw [List.filter_append, List.length_append] at hLen
    omega
  have hEdgeProps : ∀ (c : Bool), ∀ e ∈ surf2Edges K'.n (D_of c),
      (e ⊆ B_u ↔ e ∈ surf2BdryEdges K'.n (D_of c)) ∧
      (¬ (e ⊆ B_u) → ((D_of c).filter (fun f => decide (e ⊆ f))).length = 2) := by
    intro c e he_c
    have hSum2 := hMultSum e (hEdges_sub_lk c he_c)
    by_cases hsub : e ⊆ B_u
    · have he_Ecyc : e ∈ E_cyc := (hSubBu_iff_Ecyc c e he_c).mp hsub
      have he_t : e ∈ surf2Edges K'.n (D_of true) := hEcyc_sub_edges true he_Ecyc
      have he_f : e ∈ surf2Edges K'.n (D_of false) := hEcyc_sub_edges false he_Ecyc
      rcases (Finset.mem_filter.mp he_t).2.2 with ⟨f₁, hf₁, hef₁⟩
      rcases (Finset.mem_filter.mp he_f).2.2 with ⟨f₂, hf₂, hef₂⟩
      have hpos_t : 0 < ((D_of true).filter (fun f => decide (e ⊆ f))).length :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨hf₁, decide_eq_true hef₁⟩)
      have hpos_f : 0 < ((D_of false).filter (fun f => decide (e ⊆ f))).length :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨hf₂, decide_eq_true hef₂⟩)
      have hlen1 : ((D_of c).filter (fun f => decide (e ⊆ f))).length = 1 := by
        cases c <;> omega
      have he_bdry : e ∈ surf2BdryEdges K'.n (D_of c) :=
        Finset.mem_filter.mpr ⟨he_c, hlen1⟩
      exact ⟨⟨fun _ => he_bdry, fun _ => hsub⟩, fun hn => False.elim (hn hsub)⟩
    · obtain ⟨w, hwe, hw_notBu⟩ := Finset.not_subset.mp hsub
      rcases (Finset.mem_filter.mp he_c).2.2 with ⟨f₀, hf₀, hef₀⟩
      have hw_Vint : w ∈ surf2Verts K'.n (D_of c) \ B_u := Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₀, hf₀, hef₀ hwe⟩, hw_notBu⟩
      obtain ⟨hw_notC, hw_sgn, _⟩ := (hVint_iff c w).mp hw_Vint
      have hOppNil : (D_of (!c)).filter (fun f => decide (e ⊆ f)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro g hg hdec
        have heg : e ⊆ g := of_decide_eq_true hdec
        have hw_sgn2 : σ'_side w = sgn_of (!c) :=
          (hD_tri_props (!c) g hg).2.2.2 w (Finset.mem_sdiff.mpr ⟨heg hwe, hw_notC⟩)
        have hEqSgn : sgn_of c = sgn_of (!c) := hw_sgn.symm.trans hw_sgn2
        cases c <;> dsimp [sgn_of] at hEqSgn <;> omega
      have hOppLen0 : ((D_of (!c)).filter (fun f => decide (e ⊆ f))).length = 0 := by
        rw [hOppNil]; rfl
      have hlen2 : ((D_of c).filter (fun f => decide (e ⊆ f))).length = 2 := by
        cases c <;> simp only [Bool.not_true, Bool.not_false] at hOppLen0 <;> omega
      have he_not_bdry : e ∉ surf2BdryEdges K'.n (D_of c) := by
        intro hb
        have h1 := (Finset.mem_filter.mp hb).2
        omega
      exact ⟨⟨fun h => False.elim (hsub h), fun hb => False.elim (he_not_bdry hb)⟩,
        fun _ => hlen2⟩
  have hBdry_eq_Ecyc : ∀ c : Bool, surf2BdryEdges K'.n (D_of c) = E_cyc := by
    intro c
    ext e
    by_cases he : e ∈ surf2Edges K'.n (D_of c)
    · rw [← (hEdgeProps c e he).1, hSubBu_iff_Ecyc c e he]
    · constructor
      · intro hb; exact False.elim (he (Finset.mem_filter.mp hb).1)
      · intro hE; exact False.elim (he (hEcyc_sub_edges c hE))
  have hUnionV : surf2Verts K'.n (D_of true) ∪ surf2Verts K'.n (D_of false) =
      surf2Verts K'.n lkTris := by
    ext w
    simp only [surf2Verts, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨f, hf, hwf⟩ | ⟨f, hf, hwf⟩)
      · exact ⟨f, hD_sub_lk true f hf, hwf⟩
      · exact ⟨f, hD_sub_lk false f hf, hwf⟩
    · rintro ⟨f, hf_lk, hwf⟩
      rw [hPermAll.mem_iff, List.mem_append] at hf_lk
      rcases hf_lk with hf_t | hf_f
      · exact Or.inl ⟨f, hf_t, hwf⟩
      · exact Or.inr ⟨f, hf_f, hwf⟩
  have hUnionE : surf2Edges K'.n (D_of true) ∪ surf2Edges K'.n (D_of false) =
      surf2Edges K'.n lkTris := by
    ext e
    simp only [surf2Edges, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨hc2, f, hf, hef⟩ | ⟨hc2, f, hf, hef⟩)
      · exact ⟨hc2, f, hD_sub_lk true f hf, hef⟩
      · exact ⟨hc2, f, hD_sub_lk false f hf, hef⟩
    · rintro ⟨hc2, f, hf_lk, hef⟩
      rw [hPermAll.mem_iff, List.mem_append] at hf_lk
      rcases hf_lk with hf_t | hf_f
      · exact Or.inl ⟨hc2, f, hf_t, hef⟩
      · exact Or.inr ⟨hc2, f, hf_f, hef⟩
  have hInterE : surf2Edges K'.n (D_of true) ∩ surf2Edges K'.n (D_of false) = E_cyc := by
    ext e
    constructor
    · intro he
      rcases Finset.mem_inter.mp he with ⟨he_t, he_f⟩
      rw [← hSubBu_iff_Ecyc true e he_t]
      by_contra hnot
      have hlen2 := (hEdgeProps true e he_t).2 hnot
      have hSum2 := hMultSum e (hEdges_sub_lk true he_t)
      rcases (Finset.mem_filter.mp he_f).2.2 with ⟨g, hg, heg⟩
      have hpos_f : 0 < ((D_of false).filter (fun f => decide (e ⊆ f))).length :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨hg, decide_eq_true heg⟩)
      omega
    · intro he
      exact Finset.mem_inter.mpr ⟨hEcyc_sub_edges true he, hEcyc_sub_edges false he⟩
  have hLenSum : (D_of true).length + (D_of false).length = lkTris.length := by
    have h := hPermAll.length_eq
    rw [List.length_append] at h
    omega
  have hCardVSum : (surf2Verts K'.n (D_of true)).card + (surf2Verts K'.n (D_of false)).card =
      (surf2Verts K'.n lkTris).card + us.length := by
    have h := Finset.card_union_add_card_inter
      (surf2Verts K'.n (D_of true)) (surf2Verts K'.n (D_of false))
    rw [hUnionV, hInterV_both, hBu_card] at h
    omega
  have hCardESum : (surf2Edges K'.n (D_of true)).card + (surf2Edges K'.n (D_of false)).card =
      (surf2Edges K'.n lkTris).card + us.length := by
    have h := Finset.card_union_add_card_inter
      (surf2Edges K'.n (D_of true)) (surf2Edges K'.n (D_of false))
    rw [hUnionE, hInterE, hEcyc_card] at h
    omega
  have hChiSum :
      (((surf2Verts K'.n (D_of true)).card : ℤ) -
        ((surf2Edges K'.n (D_of true)).card : ℤ) + ((D_of true).length : ℤ)) +
      (((surf2Verts K'.n (D_of false)).card : ℤ) -
        ((surf2Edges K'.n (D_of false)).card : ℤ) + ((D_of false).length : ℤ)) = 2 := by
    omega
  let cyc : List (Fin K'.n) := us.map vMap
  have hCycLen : cyc.length = us.length := List.length_map vMap
  have hBdryCyc : ∀ c : Bool, surf2BdryEdges K'.n (D_of c) =
      ((List.finRange cyc.length).map (fun i =>
        ({cyc[i.val]'i.isLt,
          cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))} :
          Finset (Fin K'.n)))).toFinset := by
    intro c
    rw [hBdry_eq_Ecyc c]
    ext e
    simp only [E_cyc, e_cyc, cyc, List.mem_toFinset, List.mem_map, List.mem_finRange,
      true_and, List.getElem_map, List.length_map]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨⟨i.val, by rw [List.length_map]; exact i.isLt⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨⟨i.val, by simpa [List.length_map] using i.isLt⟩, rfl⟩
  have hSideConnAndEuler : ∀ c : Bool,
      (((surf2Verts K'.n (D_of c)).card : ℤ) -
        ((surf2Edges K'.n (D_of c)).card : ℤ) + ((D_of c).length : ℤ) ≤ 1) ∧
      (surf2Verts K'.n (D_of c) \ B_u).Nonempty ∧
      (∀ w₁ ∈ surf2Verts K'.n (D_of c) \ B_u, ∀ w₂ ∈ surf2Verts K'.n (D_of c) \ B_u,
        Relation.ReflTransGen
          (fun a d => a ∈ surf2Verts K'.n (D_of c) \ B_u ∧
            d ∈ surf2Verts K'.n (D_of c) \ B_u ∧ ∃ f ∈ D_of c, a ∈ f ∧ d ∈ f) w₁ w₂) := by
    intro c
    have hPerm_c : lkTris.Perm (D_of c ++ D_of (!c)) := by
      cases c
      · exact hPermAll.trans List.perm_append_comm
      · exact hPermAll
    have hInterV_c : surf2Verts K'.n (D_of c) ∩ surf2Verts K'.n (D_of (!c)) = cyc.toFinset := by
      change surf2Verts K'.n (D_of c) ∩ surf2Verts K'.n (D_of (!c)) = B_u
      cases c
      · rw [Finset.inter_comm]; exact hInterV_both
      · exact hInterV_both
    have hNotSubBu : ∀ f ∈ D_of c, ¬ (f ⊆ cyc.toFinset) :=
      fun f hf hsub => (hD_tri_props c f hf).2.2.1 (hsub.trans hBu_sub_C)
    obtain ⟨hConn_c, hDualInt_c, hVintNe_c, hIntConn_c⟩ :=
      pillar2_chordless_hemi_conn K'.n lkTris (D_of c) (D_of (!c)) cyc
        hClosedLk hConnLk (by rw [hCycLen]; exact hk3) hCycNd hPerm_c (hD_ne c)
        hNotSubBu hInterV_c (hBdryCyc c)
        (by rw [hBdry_eq_Ecyc (!c), hBdry_eq_Ecyc c])
        (fun e he => (hEdgeProps c e he).1)
        (fun e he => (hEdgeProps (!c) e he).1)
    have hBdryNe_c : (surf2BdryEdges K'.n (D_of c)).Nonempty :=
      Finset.card_pos.mp (by rw [hBdry_eq_Ecyc c, hEcyc_card]; omega)
    have hDualMult2_c : ∀ f₁ ∈ D_of c, ∀ f₂ ∈ D_of c,
        Relation.ReflTransGen
          (fun g₁ g₂ => g₁ ∈ D_of c ∧ g₂ ∈ D_of c ∧
            ∃ e ∈ surf2Edges K'.n (D_of c), e ⊆ g₁ ∧ e ⊆ g₂ ∧
              ((D_of c).filter (fun f => decide (e ⊆ f))).length = 2) f₁ f₂ := by
      intro f₁ hf₁ f₂ hf₂
      have hWalk := hDualInt_c f₁ hf₁ f₂ hf₂
      have hLift : ∀ g : Finset (Fin K'.n),
          Relation.ReflTransGen
            (fun g₁ g₂ => g₁ ∈ D_of c ∧ g₂ ∈ D_of c ∧
              ∃ e ∈ surf2Edges K'.n (D_of c), e ⊆ g₁ ∧ e ⊆ g₂ ∧ ¬ (e ⊆ cyc.toFinset)) f₁ g →
          Relation.ReflTransGen
            (fun g₁ g₂ => g₁ ∈ D_of c ∧ g₂ ∈ D_of c ∧
              ∃ e ∈ surf2Edges K'.n (D_of c), e ⊆ g₁ ∧ e ⊆ g₂ ∧
                ((D_of c).filter (fun f => decide (e ⊆ f))).length = 2) f₁ g := by
        intro g hw
        induction hw with
        | refl => exact .refl
        | tail _ hstep ih =>
          rcases hstep with ⟨hg₁, hg₂, e, he, heg₁, heg₂, hnotB⟩
          exact ih.tail ⟨hg₁, hg₂, e, he, heg₁, heg₂, (hEdgeProps c e he).2 hnotB⟩
      exact hLift f₂ hWalk
    have hChiLe1_c :=
      pillar3_f2_euler_le_one K'.n (D_of c) (hD_nd c)
        (fun f hf => (hD_tri_props c f hf).1) hConn_c hBdryNe_c hDualMult2_c
    exact ⟨hChiLe1_c, hVintNe_c, hIntConn_c⟩
  have hChiLe_t := (hSideConnAndEuler true).1
  have hChiLe_f := (hSideConnAndEuler false).1
  have hChiEq1 :
      ((surf2Verts K'.n (D_of b)).card : ℤ) -
        ((surf2Edges K'.n (D_of b)).card : ℤ) + ((D_of b).length : ℤ) = 1 := by
    cases b <;> omega
  exact ⟨hD_ne b, hD_nd b, hD_tri_props b, hInterC b, hBu_sub_V b, hBu_card,
    hVint_iff b, hBdry_eq_Ecyc b,
    by rw [hBdry_eq_Ecyc b, hEcyc_card],
    hEdgeProps b, hChiEq1,
    (hSideConnAndEuler b).2.1, (hSideConnAndEuler b).2.2⟩

