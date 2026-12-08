import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part075
import Submission.ConwayDiagram.ZeroHandle.Part078

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem fc1spg_pigeonhole_relabel_to_strict_decomp : ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (K₁ : ZHCombMan3)
      (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus₁ X₀₁ C_star : Finset (Fin K₁.n))
      (σ₁ : Fin K₁.n → ℤ)
      (W₁ : List (Fin K₁.n))
      (K₂ : ZHCombMan3)
      (ι_K₂ : (Fin K₂.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus_K₂ X₀₂ : Finset (Fin K₂.n))
      (σ_side₂ : Fin K₂.n → ℤ)
      (W_loop₂ : List (Fin K₂.n))
      (ι_ref₂ : (Fin K₂.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ))
      (X₀_ref₂ C_star_ref₂ : Finset (Fin K₂.n)),
      IsFC1SliceState W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁ →
      IsFC1SliceState W₁₁ t₀ K₂ ι_K₂ f_minus_K₂ X₀₂ σ_side₂ W_loop₂ →
      (∀ w : Fin K₂.n → ℝ, ι_K₂ w = ι₁ (ι_ref₂ w)) →
      FC1SPGDecompWithWitness K₁ X₀₁ C_star K₂ X₀₂ ι_ref₂ X₀_ref₂ C_star_ref₂ →
      X₀₂.card = X₀_ref₂.card →
      (X₀₂ \ X₀_ref₂).card *
        ((((Finset.biUnion ((fc1SurfComps K₂ X₀_ref₂).erase C_star_ref₂) id).powersetCard 3).card).factorial + 1) ≤
        (Finset.univ \ (X₀₂ ∪ X₀_ref₂)).card →
      ∃ (K'' : ZHCombMan3)
        (ι_K'' : (Fin K''.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (f_minus_K'' X₀'' : Finset (Fin K''.n))
        (σ_side'' : Fin K''.n → ℤ)
        (W_loop'' : List (Fin K''.n))
        (ι_ref'' : (Fin K''.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ)),
        IsFC1SliceState W₁₁ t₀ K'' ι_K'' f_minus_K'' X₀'' σ_side'' W_loop'' ∧
        FC1SSurgeredSurfaceDecomp K₁ X₀₁ C_star K'' X₀'' ι_ref'' :=
by
  have hS1 : ∀ (N : ℕ) (X₁ X₂ V_byst : Finset (Fin N)),
      X₁.card = X₂.card →
      V_byst ⊆ X₁ ∩ X₂ →
      (X₁ \ X₂).card * ((((V_byst.powersetCard 3).card).factorial) + 1) ≤
        (Finset.univ \ (X₁ ∪ X₂)).card →
      ∃ π : Equiv.Perm (Fin N),
        (∀ v ∈ X₁ ∩ X₂, π v = v) ∧
        ∀ (P : Finset (Fin N) → Bool) (C_r : Finset (Fin N)),
          C_r ⊆ V_byst →
          (((X₁.image π).powersetCard 3).toList.filter P).filter (fun f => decide (f ⊆ C_r)) =
            (((X₂.image π).powersetCard 3).toList.filter P).filter (fun f => decide (f ⊆ C_r)) := by
    classical
    intro N X₁ X₂ V_byst hCardEq hVbyst_sub hFreeBound
    let I : Finset (Fin N) := X₁ ∩ X₂
    let D₁ : Finset (Fin N) := X₁ \ X₂
    let D₂ : Finset (Fin N) := X₂ \ X₁
    let F_free : Finset (Fin N) := Finset.univ \ (X₁ ∪ X₂)
    let d : ℕ := D₁.card
    let T_byst : Finset (Finset (Fin N)) := V_byst.powersetCard 3
    let R : ℕ := (T_byst.card).factorial
    have hCardD₂ : D₂.card = d := by
      have h1 : D₁.card + I.card = X₁.card := Finset.card_sdiff_add_card_inter X₁ X₂
      have h2 : D₂.card + (X₂ ∩ X₁).card = X₂.card := Finset.card_sdiff_add_card_inter X₂ X₁
      rw [Finset.inter_comm] at h2
      dsimp only [d, I, D₁, D₂] at h1 h2 ⊢
      omega
    let e_free : ↥F_free ≃ Fin F_free.card := F_free.equivFin
    have hBoundIdx : ∀ (j : Fin (R + 1)) (r : Fin d), j.val * d + r.val < F_free.card := by
      intro j r
      have hj : (j.val + 1) * d ≤ (R + 1) * d :=
        Nat.mul_le_mul_right d (Nat.succ_le_of_lt j.isLt)
      have hr : j.val * d + r.val < (j.val + 1) * d := by
        rw [Nat.add_one_mul]
        exact Nat.add_lt_add_left r.isLt (j.val * d)
      have hcomm : (R + 1) * d = d * (R + 1) := Nat.mul_comm _ _
      exact lt_of_lt_of_le hr (le_trans hj (hcomm ▸ hFreeBound))
    let emb_free : Fin (R + 1) → Fin d → Fin N :=
      fun j r => (e_free.symm ⟨j.val * d + r.val, hBoundIdx j r⟩).1
    let U : Fin (R + 1) → Finset (Fin N) :=
      fun j => Finset.univ.image (emb_free j)
    have hU_sub : ∀ j : Fin (R + 1), U j ⊆ F_free := by
      intro j x hx
      rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
      exact (e_free.symm ⟨j.val * d + r.val, hBoundIdx j r⟩).2
    have hU_card : ∀ j : Fin (R + 1), (U j).card = d := by
      intro j
      have hInj : Function.Injective (emb_free j) := by
        intro r₁ r₂ hEq
        have hSub : e_free.symm ⟨j.val * d + r₁.val, hBoundIdx j r₁⟩ =
            e_free.symm ⟨j.val * d + r₂.val, hBoundIdx j r₂⟩ := Subtype.ext hEq
        have hFin : (⟨j.val * d + r₁.val, hBoundIdx j r₁⟩ : Fin F_free.card) =
            ⟨j.val * d + r₂.val, hBoundIdx j r₂⟩ := e_free.symm.injective hSub
        have hVal : j.val * d + r₁.val = j.val * d + r₂.val := congrArg Fin.val hFin
        exact Fin.ext (by omega)
      dsimp only [U]
      rw [Finset.card_image_of_injective _ hInj, Finset.card_fin]
    have hU_disj : ∀ j₁ j₂ : Fin (R + 1), j₁ ≠ j₂ → Disjoint (U j₁) (U j₂) := by
      intro j₁ j₂ hne
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases Finset.mem_image.mp hx₁ with ⟨r₁, _, rfl⟩
      rcases Finset.mem_image.mp hx₂ with ⟨r₂, _, hEq⟩
      have hSub := e_free.symm.injective (Subtype.ext hEq)
      have hVal : j₂.val * d + r₂.val = j₁.val * d + r₁.val := congrArg Fin.val hSub
      have hne_val : j₁.val ≠ j₂.val := fun hv => hne (Fin.ext hv)
      rcases Nat.lt_or_gt_of_ne hne_val with hlt | hgt
      · have hle : (j₁.val + 1) * d ≤ j₂.val * d := Nat.mul_le_mul_right d hlt
        rw [Nat.add_one_mul] at hle
        have hr₁ := r₁.isLt
        omega
      · have hle : (j₂.val + 1) * d ≤ j₁.val * d := Nat.mul_le_mul_right d hgt
        rw [Nat.add_one_mul] at hle
        have hr₂ := r₂.isLt
        omega
    let S : Fin (R + 1) → Finset (Fin N) := fun j => I ∪ U j
    let F_byst : Fin (R + 1) → List (Finset (Fin N)) :=
      fun j => ((S j).powersetCard 3).toList.filter (fun f => decide (f ⊆ V_byst))
    let P_perms : Finset (List (Finset (Fin N))) := (T_byst.toList.permutations).toFinset
    have hMapsPerms : Set.MapsTo F_byst (↑(Finset.univ : Finset (Fin (R + 1)))) (↑P_perms) := by
      intro j _
      rw [Finset.mem_coe, List.mem_toFinset, List.mem_permutations]
      have hNodup₁ : (F_byst j).Nodup :=
        List.Nodup.filter _ ((S j).powersetCard 3).nodup_toList
      have hNodup₂ : T_byst.toList.Nodup := T_byst.nodup_toList
      rw [List.perm_ext_iff_of_nodup hNodup₁ hNodup₂]
      intro f
      simp only [F_byst, T_byst, List.mem_filter, Finset.mem_toList, Finset.mem_powersetCard,
        decide_eq_true_eq]
      constructor
      · rintro ⟨⟨_, hc⟩, hsub⟩
        exact ⟨hsub, hc⟩
      · rintro ⟨hsub, hc⟩
        have hSubS : V_byst ⊆ S j := Finset.Subset.trans hVbyst_sub Finset.subset_union_left
        exact ⟨⟨Finset.Subset.trans hsub hSubS, hc⟩, hsub⟩
    have hCardPermsLt : P_perms.card < (Finset.univ : Finset (Fin (R + 1))).card := by
      have hle1 : P_perms.card ≤ (T_byst.toList.permutations).length := List.toFinset_card_le _
      rw [List.length_permutations, Finset.length_toList] at hle1
      rw [Finset.card_fin]
      dsimp only [R]
      omega
    obtain ⟨j₁, _, j₂, _, hj_ne, hFbyst_eq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hCardPermsLt hMapsPerms
    have hSwap : ∀ (A B : Finset (Fin N)), Disjoint A B → A.card = B.card →
        ∃ τ : Equiv.Perm (Fin N),
          A.image τ = B ∧ (∀ x, x ∉ A → x ∉ B → τ x = x) := by
      intro A B hDisjAB hCardAB
      let eAB : ↥A ≃ ↥B := A.equivFin.trans (B.equivFinOfCardEq hCardAB.symm).symm
      let f_sw : Fin N → Fin N := fun x =>
        if hA : x ∈ A then (eAB ⟨x, hA⟩).1
        else if hB : x ∈ B then (eAB.symm ⟨x, hB⟩).1
        else x
      have hf_inv : ∀ x : Fin N, f_sw (f_sw x) = x := by
        intro x
        by_cases hA : x ∈ A
        · have hfx : f_sw x = (eAB ⟨x, hA⟩).1 := by
            dsimp only [f_sw]; simp only [hA, ↓reduceDIte]
          rw [hfx]
          have hyB : (eAB ⟨x, hA⟩).1 ∈ B := (eAB ⟨x, hA⟩).2
          have hyNotA : (eAB ⟨x, hA⟩).1 ∉ A := Finset.disjoint_right.mp hDisjAB hyB
          dsimp only [f_sw]
          simp only [hyNotA, ↓reduceDIte, hyB]
          exact congrArg Subtype.val (eAB.symm_apply_apply ⟨x, hA⟩)
        · by_cases hB : x ∈ B
          · have hfx : f_sw x = (eAB.symm ⟨x, hB⟩).1 := by
              dsimp only [f_sw]; simp only [hA, ↓reduceDIte, hB]
            rw [hfx]
            have hzA : (eAB.symm ⟨x, hB⟩).1 ∈ A := (eAB.symm ⟨x, hB⟩).2
            dsimp only [f_sw]
            simp only [hzA, ↓reduceDIte]
            exact congrArg Subtype.val (eAB.apply_symm_apply ⟨x, hB⟩)
          · have hfx : f_sw x = x := by dsimp only [f_sw]; simp only [hA, hB, ↓reduceDIte]
            rw [hfx, hfx]
      let τ : Equiv.Perm (Fin N) :=
        { toFun := f_sw, invFun := f_sw, left_inv := hf_inv, right_inv := hf_inv }
      refine ⟨τ, ?_, ?_⟩
      · ext y
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨x, hxA, rfl⟩
          change f_sw x ∈ B
          dsimp only [f_sw]
          simp only [hxA, ↓reduceDIte]
          exact (eAB ⟨x, hxA⟩).2
        · intro hyB
          refine ⟨(eAB.symm ⟨y, hyB⟩).1, (eAB.symm ⟨y, hyB⟩).2, ?_⟩
          change f_sw (eAB.symm ⟨y, hyB⟩).1 = y
          dsimp only [f_sw]
          simp only [(eAB.symm ⟨y, hyB⟩).2, ↓reduceDIte]
          exact congrArg Subtype.val (eAB.apply_symm_apply ⟨y, hyB⟩)
      · intro x hxA hxB
        change f_sw x = x
        dsimp only [f_sw]
        simp only [hxA, hxB, ↓reduceDIte]
    have hDisj_D₁_U₁ : Disjoint D₁ (U j₁) := by
      rw [Finset.disjoint_left]
      intro x hxD hxU
      have hxF := hU_sub j₁ hxU
      simp only [F_free, D₁, Finset.mem_sdiff, Finset.mem_union] at hxD hxF
      exact hxF.2 (Or.inl hxD.1)
    have hDisj_D₂_U₂ : Disjoint D₂ (U j₂) := by
      rw [Finset.disjoint_left]
      intro x hxD hxU
      have hxF := hU_sub j₂ hxU
      simp only [F_free, D₂, Finset.mem_sdiff, Finset.mem_union] at hxD hxF
      exact hxF.2 (Or.inr hxD.1)
    obtain ⟨τ₁, hImg_D₁, hFix_τ₁⟩ := hSwap D₁ (U j₁) hDisj_D₁_U₁ (hU_card j₁).symm
    obtain ⟨τ₂, hImg_D₂, hFix_τ₂⟩ := hSwap D₂ (U j₂) hDisj_D₂_U₂ (hCardD₂.trans (hU_card j₂).symm)
    let π : Equiv.Perm (Fin N) := τ₁.trans τ₂
    have hFix_img : ∀ (M A B : Finset (Fin N)) (τ : Equiv.Perm (Fin N)),
        (∀ x ∈ M, x ∉ A ∧ x ∉ B) → (∀ x, x ∉ A → x ∉ B → τ x = x) → M.image τ = M := by
      intro M A B τ hDisjM hFix
      ext x
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨y, hyM, rfl⟩
        rcases hDisjM y hyM with ⟨hyA, hyB⟩
        rwa [hFix y hyA hyB]
      · intro hxM
        rcases hDisjM x hxM with ⟨hxA, hxB⟩
        exact ⟨x, hxM, hFix x hxA hxB⟩
    have hFixI : ∀ v ∈ I, π v = v := by
      intro v hv
      rcases Finset.mem_inter.mp hv with ⟨hv1, hv2⟩
      have hv_not_D1 : v ∉ D₁ := fun h => (Finset.mem_sdiff.mp h).2 hv2
      have hv_not_D2 : v ∉ D₂ := fun h => (Finset.mem_sdiff.mp h).2 hv1
      have hv_not_U1 : v ∉ U j₁ := fun h =>
        (Finset.mem_sdiff.mp (hU_sub j₁ h)).2 (Finset.mem_union_left _ hv1)
      have hv_not_U2 : v ∉ U j₂ := fun h =>
        (Finset.mem_sdiff.mp (hU_sub j₂ h)).2 (Finset.mem_union_left _ hv1)
      change τ₂ (τ₁ v) = v
      rw [hFix_τ₁ v hv_not_D1 hv_not_U1, hFix_τ₂ v hv_not_D2 hv_not_U2]
    have hImg_I_τ₁ : I.image τ₁ = I := by
      refine hFix_img I D₁ (U j₁) τ₁ (fun v hv => ?_) hFix_τ₁
      rcases Finset.mem_inter.mp hv with ⟨hv1, hv2⟩
      exact ⟨fun h => (Finset.mem_sdiff.mp h).2 hv2,
        fun h => (Finset.mem_sdiff.mp (hU_sub j₁ h)).2 (Finset.mem_union_left _ hv1)⟩
    have hImg_I_τ₂ : I.image τ₂ = I := by
      refine hFix_img I D₂ (U j₂) τ₂ (fun v hv => ?_) hFix_τ₂
      rcases Finset.mem_inter.mp hv with ⟨hv1, hv2⟩
      exact ⟨fun h => (Finset.mem_sdiff.mp h).2 hv1,
        fun h => (Finset.mem_sdiff.mp (hU_sub j₂ h)).2 (Finset.mem_union_left _ hv1)⟩
    have hImg_U1_τ₂ : (U j₁).image τ₂ = U j₁ := by
      refine hFix_img (U j₁) D₂ (U j₂) τ₂ (fun v hv => ?_) hFix_τ₂
      have hvF := Finset.mem_sdiff.mp (hU_sub j₁ hv)
      exact ⟨fun h => hvF.2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp h).1),
        Finset.disjoint_left.mp (hU_disj j₁ j₂ hj_ne) hv⟩
    have hImg_D2_τ₁ : D₂.image τ₁ = D₂ := by
      refine hFix_img D₂ D₁ (U j₁) τ₁ (fun v hv => ?_) hFix_τ₁
      rcases Finset.mem_sdiff.mp hv with ⟨hv2, hnv1⟩
      exact ⟨fun h => hnv1 (Finset.mem_sdiff.mp h).1,
        fun h => (Finset.mem_sdiff.mp (hU_sub j₁ h)).2 (Finset.mem_union_right _ hv2)⟩
    have hImg_X1 : X₁.image π = S j₁ := by
      have hX1_decomp : X₁ = D₁ ∪ I := (Finset.sdiff_union_inter X₁ X₂).symm
      have hComp : X₁.image π = (X₁.image τ₁).image τ₂ := by
        ext y; simp [π]
      rw [hComp, hX1_decomp, Finset.image_union, hImg_D₁, hImg_I_τ₁,
        Finset.image_union, hImg_U1_τ₂, hImg_I_τ₂, Finset.union_comm]
    have hImg_X2 : X₂.image π = S j₂ := by
      have hX2_decomp : X₂ = D₂ ∪ I := by
        have h := (Finset.sdiff_union_inter X₂ X₁).symm
        rwa [Finset.inter_comm] at h
      have hComp : X₂.image π = (X₂.image τ₁).image τ₂ := by
        ext y; simp [π]
      rw [hComp, hX2_decomp, Finset.image_union, hImg_D2_τ₁, hImg_I_τ₁,
        Finset.image_union, hImg_D₂, hImg_I_τ₂, Finset.union_comm]
    refine ⟨π, hFixI, ?_⟩
    intro P C_r hCr_sub
    let Q : Finset (Fin N) → Bool := fun f => decide (f ⊆ C_r)
    let B : Finset (Fin N) → Bool := fun f => decide (f ⊆ V_byst)
    have hBoolId : (fun f => (Q f && P f) && B f) = (fun f => Q f && P f) := by
      funext f
      by_cases hQ : f ⊆ C_r
      · have hB : f ⊆ V_byst := Finset.Subset.trans hQ hCr_sub
        simp [Q, B, hQ, hB]
      · simp [Q, hQ]
    change (((X₁.image π).powersetCard 3).toList.filter P).filter Q =
      (((X₂.image π).powersetCard 3).toList.filter P).filter Q
    rw [hImg_X1, hImg_X2, List.filter_filter, List.filter_filter, ← hBoolId]
    have h1 : ((S j₁).powersetCard 3).toList.filter (fun f => (Q f && P f) && B f) =
        (F_byst j₁).filter (fun f => Q f && P f) := by
      dsimp only [F_byst]
      rw [List.filter_filter]
    have h2 : ((S j₂).powersetCard 3).toList.filter (fun f => (Q f && P f) && B f) =
        (F_byst j₂).filter (fun f => Q f && P f) := by
      dsimp only [F_byst]
      rw [List.filter_filter]
    rw [h1, h2, hFbyst_eq]
  have hSurfSpec : FC1SPGRSurfPermSpec := by
    classical
    have hContPush : ∀ {N : ℕ} (π : Equiv.Perm (Fin N)), Continuous (fc1spgrPushLin π) :=
      fun π => continuous_pi (fun u => continuous_apply (π.symm u))
    have hContPull : ∀ {N : ℕ} (π : Equiv.Perm (Fin N)), Continuous (fc1spgrPullLin π) :=
      fun π => continuous_pi (fun v => continuous_apply (π v))
    have hPullPush : ∀ {N : ℕ} (π : Equiv.Perm (Fin N)) (z : Fin N → ℝ),
        fc1spgrPullLin π (fc1spgrPushLin π z) = z := by
      intro N π z; ext v; exact congrArg z (π.symm_apply_apply v)
    have hPushPull : ∀ {N : ℕ} (π : Equiv.Perm (Fin N)) (w : Fin N → ℝ),
        fc1spgrPushLin π (fc1spgrPullLin π w) = w := by
      intro N π w; ext u; exact congrArg w (π.apply_symm_apply u)
    have hSinglePull : ∀ {N : ℕ} (π : Equiv.Perm (Fin N)) (u : Fin N),
        fc1spgrPullLin π (Pi.single u (1 : ℝ)) = Pi.single (π.symm u) (1 : ℝ) := by
      intro N π u; ext v
      have heq : (π v = u) ↔ (v = π.symm u) :=
        ⟨fun h => by rw [← h, π.symm_apply_apply], fun h => by rw [h, π.apply_symm_apply]⟩
      simp only [fc1spgrPullLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, heq]
    have hSinglePush : ∀ {N : ℕ} (π : Equiv.Perm (Fin N)) (v : Fin N),
        fc1spgrPushLin π (Pi.single v (1 : ℝ)) = Pi.single (π v) (1 : ℝ) := by
      intro N π v; ext u
      simp only [fc1spgrPushLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply,
        Equiv.symm_apply_eq]
    have hMapsSimpPush : ∀ {N : ℕ} (π : Equiv.Perm (Fin N)) (s : Finset (Fin N)),
        Set.MapsTo (fc1spgrPushLin π) (simplexCarrier N s) (simplexCarrier N (s.image π)) := by
      intro N π s z hz
      refine ⟨fun u => hz.1 (π.symm u), ?_, ?_⟩
      · change ∑ u : Fin N, z (π.symm u) = 1
        rw [Equiv.sum_comp π.symm z]
        exact hz.2.1
      · intro u hu
        exact hz.2.2 (π.symm u) (fun hm => hu (by simpa using Finset.mem_image_of_mem π hm))
    have hImgSymm : ∀ {N : ℕ} (π : Equiv.Perm (Fin N)) (s : Finset (Fin N)),
        (s.image π).image π.symm = s := by
      intro N π s; ext x; simp
    have hImgSymm' : ∀ {N : ℕ} (π : Equiv.Perm (Fin N)) (s' : Finset (Fin N)),
        (s'.image π.symm).image π = s' := by
      intro N π s'; ext x; simp
    have hSimpEq : ∀ {N : ℕ} (π : Equiv.Perm (Fin N)) (s : Finset (Fin N)),
        simplexCarrier N (s.image π) = (fc1spgrPushLin π) '' simplexCarrier N s := by
      intro N π s
      ext w
      constructor
      · intro hw
        have hw_pull : fc1spgrPullLin π w ∈ simplexCarrier N s := by
          have h1 := hMapsSimpPush π.symm (s.image π) hw
          rwa [hImgSymm π s] at h1
        exact ⟨fc1spgrPullLin π w, hw_pull, hPushPull π w⟩
      · rintro ⟨z, hz, rfl⟩
        exact hMapsSimpPush π s hz
    have hRTGMap : ∀ {α β : Type} {R₁ : α → α → Prop} {R₂ : β → β → Prop} (g : α → β),
        (∀ a b, R₁ a b → R₂ (g a) (g b)) →
        ∀ a b, Relation.ReflTransGen R₁ a b → Relation.ReflTransGen R₂ (g a) (g b) := by
      intro α β R₁ R₂ g hStep a b hRel
      induction hRel with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hbc ih => exact Relation.ReflTransGen.tail ih (hStep _ _ hbc)
    constructor
    · intro N π
      dsimp only
      refine ⟨hContPull π, hContPush π, hPullPush π, hPushPull π, hSinglePull π, hSinglePush π,
        ?_, ?_, ?_⟩
      · intro s
        have hs := hSimpEq π s
        refine ⟨hs, hs, ?_⟩
        ext z
        constructor
        · rintro ⟨w, hw, rfl⟩
          change w ∈ simplexCarrier N (s.image π) at hw
          rw [hs] at hw
          rcases hw with ⟨z₀, hz₀, rfl⟩
          rwa [hPullPush π z₀]
        · intro hz
          exact ⟨fc1spgrPushLin π z, by change _ ∈ simplexCarrier N _; rw [hs]; exact ⟨z, hz, rfl⟩,
            hPullPush π z⟩
      · intro S γ
        constructor
        · rintro ⟨H', p₀', ⟨p₀, hp₀, rfl⟩, hContH', hMemH', hPerH', hEndsH'⟩
          refine ⟨fc1spgrPullLin π ∘ H', p₀, hp₀, (hContPull π).comp_continuousOn hContH',
            ?_, ?_, ?_⟩
          · intro s hs t ht
            rcases hMemH' s hs t ht with ⟨z, hz, hEq⟩
            change fc1spgrPullLin π (H' (s, t)) ∈ S
            rw [← hEq, hPullPush π z]
            exact hz
          · intro s hs
            exact congrArg (fc1spgrPullLin π) (hPerH' s hs)
          · intro t ht
            rcases hEndsH' t ht with ⟨h0, h1⟩
            exact ⟨by change fc1spgrPullLin π (H' (0, t)) = γ t; rw [h0]; exact hPullPush π (γ t),
                   by change fc1spgrPullLin π (H' (1, t)) = p₀; rw [h1]; exact hPullPush π p₀⟩
        · rintro ⟨H, p₀, hp₀, hContH, hMemH, hPerH, hEndsH⟩
          refine ⟨fc1spgrPushLin π ∘ H, fc1spgrPushLin π p₀, ⟨p₀, hp₀, rfl⟩,
            (hContPush π).comp_continuousOn hContH, ?_, ?_, ?_⟩
          · intro s hs t ht
            exact ⟨H (s, t), hMemH s hs t ht, rfl⟩
          · intro s hs
            exact congrArg (fc1spgrPushLin π) (hPerH s hs)
          · intro t ht
            rcases hEndsH t ht with ⟨h0, h1⟩
            exact ⟨congrArg (fc1spgrPushLin π) h0, congrArg (fc1spgrPushLin π) h1⟩
      · intro tris tris' hPerm
        have hPermSymm : List.Perm tris (tris'.map (fun f' => f'.image π.symm)) := by
          have hm := hPerm.map (fun f' : Finset (Fin N) => f'.image π.symm)
          have hId : (tris.map (fun f => f.image π)).map (fun f' => f'.image π.symm) = tris := by
            rw [List.map_map]
            have hfn : ((fun f' : Finset (Fin N) => f'.image π.symm) ∘ (fun f => f.image π)) = id := by
              funext f; exact hImgSymm π f
            rw [hfn, List.map_id]
          rw [hId] at hm
          exact hm.symm
        have hFilterSubLen : ∀ {L L' : List (Finset (Fin N))} (σ : Equiv.Perm (Fin N)),
            List.Perm L' (L.map (fun f => f.image σ)) →
            ∀ s' : Finset (Fin N),
              (L'.filter (fun f' => decide (s' ⊆ f'))).length =
                (L.filter (fun f => decide (s'.image σ.symm ⊆ f))).length := by
          intro L L' σ hP s'
          rw [(hP.filter _).length_eq, List.filter_map, List.length_map]
          congr 2
          funext f
          have hiff : (s' ⊆ f.image σ) ↔ (s'.image σ.symm ⊆ f) := by
            constructor
            · intro h x hx
              rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
              rcases Finset.mem_image.mp (h hy) with ⟨z, hz, hzy⟩
              have hz_eq : σ.symm y = z := by rw [← hzy, σ.symm_apply_apply]
              rwa [hz_eq]
            · intro h y hy
              have hmem : σ.symm y ∈ f := h (Finset.mem_image_of_mem σ.symm hy)
              simpa using Finset.mem_image_of_mem σ hmem
          exact decide_eq_decide.mpr hiff
        have hVertsGen : ∀ {L L' : List (Finset (Fin N))} (σ : Equiv.Perm (Fin N)),
            List.Perm L' (L.map (fun f => f.image σ)) →
            surf2Verts N L' = (surf2Verts N L).image σ := by
          intro L L' σ hP
          ext v'
          simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            hP.mem_iff, List.mem_map]
          constructor
          · rintro ⟨_, ⟨f, hf, rfl⟩, hv'⟩
            rcases Finset.mem_image.mp hv' with ⟨v, hv, rfl⟩
            exact ⟨v, ⟨f, hf, hv⟩, rfl⟩
          · rintro ⟨v, ⟨f, hf, hv⟩, rfl⟩
            exact ⟨f.image σ, ⟨f, hf, rfl⟩, Finset.mem_image_of_mem σ hv⟩
        have hEdgesGen : ∀ {L L' : List (Finset (Fin N))} (σ : Equiv.Perm (Fin N)),
            List.Perm L' (L.map (fun f => f.image σ)) →
            surf2Edges N L' = (surf2Edges N L).image (fun e => e.image σ) := by
          intro L L' σ hP
          ext e'
          simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            hP.mem_iff, List.mem_map]
          constructor
          · rintro ⟨hcard, _, ⟨f, hf, rfl⟩, hsub⟩
            refine ⟨e'.image σ.symm, ⟨?_, f, hf, ?_⟩, hImgSymm' σ e'⟩
            · rw [Finset.card_image_of_injective _ σ.symm.injective]; exact hcard
            · intro x hx
              rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
              rcases Finset.mem_image.mp (hsub hy) with ⟨z, hz, hzy⟩
              rwa [← hzy, σ.symm_apply_apply]
          · rintro ⟨e, ⟨hcard, f, hf, hsub⟩, rfl⟩
            refine ⟨by rw [Finset.card_image_of_injective _ σ.injective]; exact hcard,
              f.image σ, ⟨f, hf, rfl⟩, Finset.image_subset_image hsub⟩
        have hBdryGen : ∀ {L L' : List (Finset (Fin N))} (σ : Equiv.Perm (Fin N)),
            List.Perm L' (L.map (fun f => f.image σ)) →
            surf2BdryEdges N L' = (surf2BdryEdges N L).image (fun e => e.image σ) := by
          intro L L' σ hP
          ext e'
          simp only [surf2BdryEdges, Finset.mem_filter, Finset.mem_image, hEdgesGen σ hP]
          constructor
          · rintro ⟨⟨e, he, rfl⟩, hlen⟩
            rw [hFilterSubLen σ hP (e.image σ), hImgSymm σ e] at hlen
            exact ⟨e, ⟨he, hlen⟩, rfl⟩
          · rintro ⟨e, ⟨he, hlen⟩, rfl⟩
            refine ⟨⟨e, he, rfl⟩, ?_⟩
            rw [hFilterSubLen σ hP (e.image σ), hImgSymm σ e]
            exact hlen
        have hConnImp : ∀ {L L' : List (Finset (Fin N))} (σ : Equiv.Perm (Fin N)),
            List.Perm L' (L.map (fun f => f.image σ)) →
            ∀ verts : Finset (Fin N),
              IsSimpleGraphConn verts L → IsSimpleGraphConn (verts.image σ) L' := by
          intro L L' σ hP verts hConn
          refine ⟨hConn.1.image σ, ?_⟩
          intro u' hu' v' hv'
          rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
          rcases Finset.mem_image.mp hv' with ⟨v, hv, rfl⟩
          refine hRTGMap σ ?_ u v (hConn.2 u hu v hv)
          rintro a b ⟨c, hc, ha, hb⟩
          exact ⟨c.image σ, hP.mem_iff.mpr (List.mem_map.mpr ⟨c, hc, rfl⟩),
            Finset.mem_image_of_mem σ ha, Finset.mem_image_of_mem σ hb⟩
        have hConnIff : ∀ verts : Finset (Fin N),
            IsSimpleGraphConn (verts.image π) tris' ↔ IsSimpleGraphConn verts tris := by
          intro verts
          constructor
          · intro h'
            have hback := hConnImp π.symm hPermSymm (verts.image π) h'
            rwa [hImgSymm π verts] at hback
          · exact hConnImp π hPerm verts
        have hVerts := hVertsGen π hPerm
        have hEdges := hEdgesGen π hPerm
        have hBdry := hBdryGen π hPerm
        have hCarr : surf2Carrier N tris' = (fc1spgrPushLin π) '' surf2Carrier N tris := by
          ext w'
          simp only [surf2Carrier, Set.mem_ofPred_eq, Set.mem_image, hPerm.mem_iff, List.mem_map]
          constructor
          · rintro ⟨_, ⟨f, hf, rfl⟩, hw'⟩
            rw [hSimpEq π f] at hw'
            rcases hw' with ⟨z, hz, rfl⟩
            exact ⟨z, ⟨f, hf, hz⟩, rfl⟩
          · rintro ⟨z, ⟨f, hf, hz⟩, rfl⟩
            refine ⟨f.image π, ⟨f, hf, rfl⟩, ?_⟩
            rw [hSimpEq π f]
            exact ⟨z, hz, rfl⟩
        have hLkPerm : ∀ v : Fin N,
            List.Perm
              ((tris'.filter (fun f' => decide (π v ∈ f'))).map (fun f' => f' \ {π v}))
              (((tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})).map
                (fun s => s.image π)) := by
          intro v
          have hp1 := (hPerm.filter (fun f' : Finset (Fin N) => decide (π v ∈ f'))).map
            (fun f' : Finset (Fin N) => f' \ {π v})
          have hEqRhs : ((tris.map (fun f => f.image π)).filter (fun f' => decide (π v ∈ f'))).map
              (fun f' => f' \ {π v}) =
              ((tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})).map
                (fun s => s.image π) := by
            rw [List.filter_map, List.map_map, List.map_map]
            have hpred : ((fun f' : Finset (Fin N) => decide (π v ∈ f')) ∘
                (fun f : Finset (Fin N) => f.image π)) =
                (fun f => decide (v ∈ f)) := by
              funext f
              simp [π.injective.eq_iff]
            have hmap : ((fun f' : Finset (Fin N) => f' \ {π v}) ∘
                (fun f : Finset (Fin N) => f.image π)) =
                ((fun s : Finset (Fin N) => s.image π) ∘ (fun f => f \ {v})) := by
              funext f
              ext x
              simp only [Function.comp_apply, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_image]
              constructor
              · rintro ⟨⟨u, hu, rfl⟩, hne⟩
                exact ⟨u, ⟨hu, fun huv => hne (congrArg π huv)⟩, rfl⟩
              · rintro ⟨u, ⟨hu, hne⟩, rfl⟩
                exact ⟨⟨u, hu, rfl⟩, fun hp => hne (π.injective hp)⟩
            rw [hpred, hmap]
          rwa [hEqRhs] at hp1
        have hLkDeg : ∀ (v u : Fin N),
            (((tris'.filter (fun f' => decide (π v ∈ f'))).map (fun f' => f' \ {π v})).filter
              (fun s' => decide (π u ∈ s'))).length =
            (((tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})).filter
              (fun s => decide (u ∈ s))).length := by
          intro v u
          have hsub_u : ∀ (L : List (Finset (Fin N))) (x : Fin N),
              L.filter (fun s => decide (x ∈ s)) = L.filter (fun s => decide ({x} ⊆ s)) := by
            intro L x; congr 1; funext s; simp
          rw [hsub_u _ (π u), hsub_u _ u, hFilterSubLen π (hLkPerm v) {π u}]
          have hsing : ({π u} : Finset (Fin N)).image π.symm = {u} := by simp
          rw [hsing]
        have hNeImp : tris ≠ [] → tris' ≠ [] := by
          intro hNe hNil
          have hlen := hPerm.length_eq
          rw [hNil, List.length_nil, List.length_map] at hlen
          exact hNe (List.eq_nil_of_length_eq_zero hlen.symm)
        refine ⟨hVerts, hEdges, hBdry, hCarr, hConnIff, ?_, ?_, ?_⟩
        · rintro ⟨hNe, hNodup, hCard3, hEdge2, hLk⟩
          refine ⟨hNeImp hNe,
            hPerm.nodup_iff.mpr (hNodup.map (Finset.image_injective π.injective)),
            ?_, ?_, ?_⟩
          · intro f' hf'
            rcases List.mem_map.mp (hPerm.mem_iff.mp hf') with ⟨f, hf, rfl⟩
            rw [Finset.card_image_of_injective _ π.injective]
            exact hCard3 f hf
          · intro e' he'
            rw [hEdges] at he'
            rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
            rw [hFilterSubLen π hPerm (e.image π), hImgSymm π e]
            exact hEdge2 e he
          · intro v' hv'
            rw [hVerts] at hv'
            rcases Finset.mem_image.mp hv' with ⟨v, hv, rfl⟩
            rcases hLk v hv with ⟨hLkConn, hLkD2⟩
            let lkEdges := (tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
            let lkEdges' := (tris'.filter (fun f' => decide (π v ∈ f'))).map (fun f' => f' \ {π v})
            have hVertsLk : surf2Verts N lkEdges' = (surf2Verts N lkEdges).image π :=
              hVertsGen π (hLkPerm v)
            refine ⟨?_, ?_⟩
            · change IsSimpleGraphConn (surf2Verts N lkEdges') lkEdges'
              rw [hVertsLk]
              exact hConnImp π (hLkPerm v) (surf2Verts N lkEdges) hLkConn
            · intro u' hu'
              change u' ∈ surf2Verts N lkEdges' at hu'
              rw [hVertsLk] at hu'
              rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
              change (lkEdges'.filter (fun s' => decide (π u ∈ s'))).length = 2
              rw [hLkDeg v u]
              exact hLkD2 u hu
        · rintro ⟨hNe, hNodup, hCard3, hEdge12, hLk, hConn, hBdryNe, hBdryConn, hEuler⟩
          refine ⟨hNeImp hNe,
            hPerm.nodup_iff.mpr (hNodup.map (Finset.image_injective π.injective)),
            ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro f' hf'
            rcases List.mem_map.mp (hPerm.mem_iff.mp hf') with ⟨f, hf, rfl⟩
            rw [Finset.card_image_of_injective _ π.injective]
            exact hCard3 f hf
          · intro e' he'
            rw [hEdges] at he'
            rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
            rw [hFilterSubLen π hPerm (e.image π), hImgSymm π e]
            exact hEdge12 e he
          · intro v' hv'
            rw [hVerts] at hv'
            rcases Finset.mem_image.mp hv' with ⟨v, hv, rfl⟩
            rcases hLk v hv with ⟨hLkConn, hLkBdry, hLkInt⟩
            let lkEdges := (tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
            let lkEdges' := (tris'.filter (fun f' => decide (π v ∈ f'))).map (fun f' => f' \ {π v})
            have hVertsLk : surf2Verts N lkEdges' = (surf2Verts N lkEdges).image π :=
              hVertsGen π (hLkPerm v)
            have hBdryMemIff : (∃ e' ∈ surf2BdryEdges N tris', π v ∈ e') ↔
                (∃ e ∈ surf2BdryEdges N tris, v ∈ e) := by
              constructor
              · rintro ⟨e', he', hmem⟩
                rw [hBdry] at he'
                rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
                exact ⟨e, he, by simpa [Finset.mem_image, π.injective.eq_iff] using hmem⟩
              · rintro ⟨e, he, hv_e⟩
                exact ⟨e.image π, hBdry ▸ Finset.mem_image_of_mem _ he,
                  Finset.mem_image_of_mem π hv_e⟩
            refine ⟨?_, ?_, ?_⟩
            · change IsSimpleGraphConn (surf2Verts N lkEdges') lkEdges'
              rw [hVertsLk]
              exact hConnImp π (hLkPerm v) (surf2Verts N lkEdges) hLkConn
            · intro hEx'
              rcases hLkBdry (hBdryMemIff.mp hEx') with ⟨hCardDeg1, hDeg12⟩
              refine ⟨?_, ?_⟩
              · change ((surf2Verts N lkEdges').filter
                    (fun u' => (lkEdges'.filter (fun s' => decide (u' ∈ s'))).length = 1)).card = 2
                have hFiltEq :
                    (surf2Verts N lkEdges').filter
                      (fun u' => (lkEdges'.filter (fun s' => decide (u' ∈ s'))).length = 1) =
                    ((surf2Verts N lkEdges).filter
                      (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).image π := by
                  rw [hVertsLk]
                  ext u'
                  simp only [Finset.mem_filter, Finset.mem_image]
                  constructor
                  · rintro ⟨⟨u, hu, rfl⟩, hd⟩
                    rw [hLkDeg v u] at hd
                    exact ⟨u, ⟨hu, hd⟩, rfl⟩
                  · rintro ⟨u, ⟨hu, hd⟩, rfl⟩
                    exact ⟨⟨u, hu, rfl⟩, by rw [hLkDeg v u]; exact hd⟩
                rw [hFiltEq, Finset.card_image_of_injective _ π.injective]
                exact hCardDeg1
              · intro u' hu'
                change u' ∈ surf2Verts N lkEdges' at hu'
                rw [hVertsLk] at hu'
                rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
                change (lkEdges'.filter (fun s' => decide (π u ∈ s'))).length = 1 ∨
                  (lkEdges'.filter (fun s' => decide (π u ∈ s'))).length = 2
                rw [hLkDeg v u]
                exact hDeg12 u hu
            · intro hNotEx' u' hu'
              change u' ∈ surf2Verts N lkEdges' at hu'
              rw [hVertsLk] at hu'
              rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
              change (lkEdges'.filter (fun s' => decide (π u ∈ s'))).length = 2
              rw [hLkDeg v u]
              exact hLkInt (fun hex => hNotEx' (hBdryMemIff.mpr hex)) u hu
          · rw [hVerts]
            exact (hConnIff _).mpr hConn
          · rw [hBdry]
            exact hBdryNe.image _
          · intro u' hu' v' hv'
            rw [hBdry] at hu' hv'
            rcases hu' with ⟨_, ha_u, hu'_mem⟩
            rcases Finset.mem_image.mp ha_u with ⟨eu, heu, rfl⟩
            rcases Finset.mem_image.mp hu'_mem with ⟨u, hu_eu, rfl⟩
            rcases hv' with ⟨_, ha_v, hv'_mem⟩
            rcases Finset.mem_image.mp ha_v with ⟨ev, hev, rfl⟩
            rcases Finset.mem_image.mp hv'_mem with ⟨v, hv_ev, rfl⟩
            refine hRTGMap π ?_ u v (hBdryConn u ⟨eu, heu, hu_eu⟩ v ⟨ev, hev, hv_ev⟩)
            rintro a b ⟨e, he, ha, hb⟩
            exact ⟨e.image π, hBdry ▸ Finset.mem_image_of_mem _ he,
              Finset.mem_image_of_mem π ha, Finset.mem_image_of_mem π hb⟩
          · rw [hVerts, hEdges, Finset.card_image_of_injective _ π.injective,
              Finset.card_image_of_injective _ (Finset.image_injective π.injective),
              hPerm.length_eq, List.length_map]
            exact hEuler
        · rintro ⟨hNe, hNodup, hCard3, hEdge12, hBdryNe, hConn, hDual, φ, ψ,
            hContφ, hContψ, hMapsφ, hMapsψ, hLeft, hRight⟩
          refine ⟨hNeImp hNe,
            hPerm.nodup_iff.mpr (hNodup.map (Finset.image_injective π.injective)),
            ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro f' hf'
            rcases List.mem_map.mp (hPerm.mem_iff.mp hf') with ⟨f, hf, rfl⟩
            rw [Finset.card_image_of_injective _ π.injective]
            exact hCard3 f hf
          · intro e' he'
            rw [hEdges] at he'
            rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
            rw [hFilterSubLen π hPerm (e.image π), hImgSymm π e]
            exact hEdge12 e he
          · rw [hBdry]
            exact hBdryNe.image _
          · rw [hVerts]
            exact (hConnIff _).mpr hConn
          · intro f₁' hf₁' f₂' hf₂'
            rcases List.mem_map.mp (hPerm.mem_iff.mp hf₁') with ⟨f₁, hf₁, rfl⟩
            rcases List.mem_map.mp (hPerm.mem_iff.mp hf₂') with ⟨f₂, hf₂, rfl⟩
            refine hRTGMap (fun s : Finset (Fin N) => s.image π) ?_ f₁ f₂ (hDual f₁ hf₁ f₂ hf₂)
            rintro a b ⟨ha, hb, hcard2⟩
            have hInter : a.image π ∩ b.image π = (a ∩ b).image π := by
              ext x
              simp only [Finset.mem_inter, Finset.mem_image]
              constructor
              · rintro ⟨⟨u, hu, rfl⟩, ⟨v, hv, hvu⟩⟩
                have huv := π.injective hvu
                subst huv
                exact ⟨v, ⟨hu, hv⟩, rfl⟩
              · rintro ⟨u, ⟨hu, hv⟩, rfl⟩
                exact ⟨⟨u, hu, rfl⟩, ⟨u, hv, rfl⟩⟩
            exact ⟨hPerm.mem_iff.mpr (List.mem_map.mpr ⟨a, ha, rfl⟩),
              hPerm.mem_iff.mpr (List.mem_map.mpr ⟨b, hb, rfl⟩),
              by rw [hInter, Finset.card_image_of_injective _ π.injective]; exact hcard2⟩
          · have hMapsPullCarr : Set.MapsTo (fc1spgrPullLin π)
                (surf2Carrier N tris') (surf2Carrier N tris) := by
              rw [hCarr]
              rintro _ ⟨z, hz, rfl⟩
              rwa [hPullPush π z]
            refine ⟨φ ∘ fc1spgrPullLin π, fc1spgrPushLin π ∘ ψ,
              hContφ.comp (hContPull π).continuousOn hMapsPullCarr,
              (hContPush π).comp_continuousOn hContψ,
              hMapsφ.comp hMapsPullCarr,
              ?_, ?_, ?_⟩
            · intro p hp
              rw [hCarr]
              exact ⟨ψ p, hMapsψ hp, rfl⟩
            · intro w' hw'
              rw [hCarr] at hw'
              rcases hw' with ⟨z, hz, rfl⟩
              change fc1spgrPushLin π (ψ (φ (fc1spgrPullLin π (fc1spgrPushLin π z)))) =
                fc1spgrPushLin π z
              rw [hPullPush π z, hLeft z hz]
            · intro p hp
              change φ (fc1spgrPullLin π (fc1spgrPushLin π (ψ p))) = p
              rw [hPullPush π (ψ p), hRight p hp]
    · intro K π X
      dsimp only
      let K'' := fc1spgrPermMan K π
      have hTetImg : ∀ t : Fin K.n × Fin K.n × Fin K.n × Fin K.n,
          zhTetFinset (zhRefMapTet4 π t) = (zhTetFinset t).image π := by
        intro t; ext x; simp [zhTetFinset, zhRefMapTet4]
      have hMemTris : ∀ f'' : Finset (Fin K.n),
          f'' ∈ fc1SurfTris K'' (X.image π) ↔ f''.image π.symm ∈ fc1SurfTris K X := by
        intro f''
        simp only [fc1SurfTris, K'', fc1spgrPermMan, List.mem_filter, Finset.mem_toList,
          Finset.mem_powersetCard, decide_eq_true_eq]
        constructor
        · rintro ⟨⟨hsubX, hcard⟩, t'', ht'', hsubT⟩
          rcases List.mem_map.mp ht'' with ⟨t, ht, rfl⟩
          rw [hTetImg t] at hsubT
          refine ⟨⟨?_, ?_⟩, t, ht, ?_⟩
          · intro u hu
            rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩
            rcases Finset.mem_image.mp (hsubX hw) with ⟨z, hz, hzw⟩
            rwa [← hzw, π.symm_apply_apply]
          · rw [Finset.card_image_of_injective _ π.symm.injective]; exact hcard
          · intro u hu
            rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩
            rcases Finset.mem_image.mp (hsubT hw) with ⟨z, hz, hzw⟩
            rwa [← hzw, π.symm_apply_apply]
        · rintro ⟨⟨hsubX, hcard⟩, t, ht, hsubT⟩
          have hf''_eq : f'' = (f''.image π.symm).image π := (hImgSymm' π f'').symm
          refine ⟨⟨?_, ?_⟩, zhRefMapTet4 π t, List.mem_map_of_mem ht, ?_⟩
          · rw [hf''_eq]; exact Finset.image_subset_image hsubX
          · rw [hf''_eq, Finset.card_image_of_injective _ π.injective]; exact hcard
          · rw [hTetImg t, hf''_eq]; exact Finset.image_subset_image hsubT
      have hPermTris : List.Perm (fc1SurfTris K'' (X.image π))
          ((fc1SurfTris K X).map (fun f => f.image π)) := by
        have hN1 : (fc1SurfTris K'' (X.image π)).Nodup :=
          List.Nodup.filter _ ((X.image π).powersetCard 3).nodup_toList
        have hN2 : ((fc1SurfTris K X).map (fun f => f.image π)).Nodup :=
          (List.Nodup.filter _ (X.powersetCard 3).nodup_toList).map
            (Finset.image_injective π.injective)
        refine (List.perm_ext_iff_of_nodup hN1 hN2).mpr (fun f'' => ?_)
        rw [hMemTris f'', List.mem_map]
        constructor
        · intro hm
          exact ⟨f''.image π.symm, hm, hImgSymm' π f''⟩
        · rintro ⟨f, hf, rfl⟩
          rwa [hImgSymm π f]
      have hComps : fc1SurfComps K'' (X.image π) =
          (fc1SurfComps K X).image (fun C => C.image π) := by
        have hAdjIff : ∀ u v : Fin K.n,
            fc1SurfAdj (fc1SurfTris K'' (X.image π)) (π u) (π v) ↔
              fc1SurfAdj (fc1SurfTris K X) u v := by
          intro u v
          simp only [fc1SurfAdj, hPermTris.mem_iff, List.mem_map]
          constructor
          · rintro ⟨_, ⟨f, hf, rfl⟩, hu, hv⟩
            exact ⟨f, hf, by simpa [Finset.mem_image, π.injective.eq_iff] using hu,
              by simpa [Finset.mem_image, π.injective.eq_iff] using hv⟩
          · rintro ⟨f, hf, hu, hv⟩
            exact ⟨f.image π, ⟨f, hf, rfl⟩,
              Finset.mem_image_of_mem π hu, Finset.mem_image_of_mem π hv⟩
        have hCompEq : ∀ v : Fin K.n,
            fc1CompVerts K'' (X.image π) (π v) = (fc1CompVerts K X v).image π := by
          intro v
          ext u'
          rw [Finset.mem_image]
          unfold fc1CompVerts
          rw [@Finset.mem_filter]
          constructor
          · rintro ⟨hu'_X, hrel⟩
            rcases Finset.mem_image.mp hu'_X with ⟨u, hu, rfl⟩
            refine ⟨u, (@Finset.mem_filter _ _ _ _ _).mpr ⟨hu, ?_⟩, rfl⟩
            have hrel_symm := hRTGMap π.symm
              (fun a' b' hab => by
                have ha : π (π.symm a') = a' := π.apply_symm_apply a'
                have hb : π (π.symm b') = b' := π.apply_symm_apply b'
                exact (hAdjIff (π.symm a') (π.symm b')).mp (by rwa [ha, hb]))
              (π v) (π u) hrel
            simpa [π.symm_apply_apply] using hrel_symm
          · rintro ⟨u, hu_mem, rfl⟩
            rcases (@Finset.mem_filter _ _ _ _ _).mp hu_mem with ⟨hu, hrel⟩
            exact ⟨Finset.mem_image_of_mem π hu,
              hRTGMap π (fun a b hab => (hAdjIff a b).mpr hab) v u hrel⟩
        ext C''
        simp only [fc1SurfComps, Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
          exact ⟨fc1CompVerts K X v, ⟨v, hv, rfl⟩, (hCompEq v).symm⟩
        · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
          exact ⟨π v, ⟨v, hv, rfl⟩, hCompEq v⟩
      exact ⟨hMemTris, hPermTris, hComps⟩
  have hS3 : ∀ (W₁₁ : ZHCombMan3) (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (K₂ : ZHCombMan3) (ι_K₂ : (Fin K₂.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus_K₂ X₀₂ : Finset (Fin K₂.n)) (σ_side₂ : Fin K₂.n → ℤ)
      (W_loop₂ : List (Fin K₂.n)) (π : Equiv.Perm (Fin K₂.n)),
      IsFC1SliceState W₁₁ t₀ K₂ ι_K₂ f_minus_K₂ X₀₂ σ_side₂ W_loop₂ →
      IsFC1SliceState W₁₁ t₀ (fc1spgrPermMan K₂ π)
        (ι_K₂.comp (fc1spgrPullLin π))
        (f_minus_K₂.image π) (X₀₂.image π)
        (fun u => σ_side₂ (π.symm u)) (W_loop₂.map π) := by
    classical
    intro W₁₁ t₀ K₂ ι_K₂ f_minus_K₂ X₀₂ σ_side₂ W_loop₂ π hState₂
    let K'' := fc1spgrPermMan K₂ π
    let pull_π := fc1spgrPullLin π
    let push_π := fc1spgrPushLin π
    let ι_K'' := ι_K₂.comp pull_π
    let f_minus_K'' := f_minus_K₂.image π
    let X₀'' := X₀₂.image π
    let σ_side'' : Fin K₂.n → ℤ := fun u => σ_side₂ (π.symm u)
    let W_loop'' := W_loop₂.map π
    rcases hSurfSpec.1 K₂.n π with
      ⟨hContPull, hContPush, hPullPush, hPushPull, _hSinglePull, _hSinglePush,
       hSimpSpec, _hNullSpec, hSurfPerm⟩
    rcases hSurfSpec.2 K₂ π X₀₂ with ⟨hMemSurfX0, hPermSurfX0, _hCompsX0⟩
    rcases hSurfPerm _ _ hPermSurfX0 with
      ⟨hVertsX0, hEdgesX0, _hBdryX0, _hCarrX0, _hConnX0, hClosedX0, _hDiskX0, _hPatchX0⟩
    rcases hState₂ with
      ⟨hMan₂, hPre₂, hInj₂, hImgCarr₂, hImgBdry₂, hBdryFm₂, hSubFm₂, hImgFm₂, hAm₂,
       hSurfCl₂, hSurfVerts₂, hNoTetSub₂, hSurfEdges₂, hTetDisjBdry₂,
       hSigZero₂, hSigpm₂, hSigNoMix₂, hTwoSided₂,
       hWalkLen₂, hWalkEdges₂, hWalkCross₂⟩
    have hImgSymm : ∀ s : Finset (Fin K₂.n), (s.image π).image π.symm = s := by
      intro s; ext x; simp
    have hImgSymm' : ∀ s' : Finset (Fin K₂.n), (s'.image π.symm).image π = s' := by
      intro s'; ext x; simp
    have hTetImg : ∀ t : Fin K₂.n × Fin K₂.n × Fin K₂.n × Fin K₂.n,
        zhTetFinset (zhRefMapTet4 π t) = (zhTetFinset t).image π := by
      intro t; ext x; simp [zhTetFinset, zhRefMapTet4]
    have hMapTetInj : Function.Injective (zhRefMapTet4 π) := by
      intro t₁ t₂ hEq
      rcases t₁ with ⟨a₁, b₁, c₁, d₁⟩
      rcases t₂ with ⟨a₂, b₂, c₂, d₂⟩
      dsimp [zhRefMapTet4] at hEq
      rcases Prod.mk.inj hEq with ⟨h1, h234⟩
      rcases Prod.mk.inj h234 with ⟨h2, h34⟩
      rcases Prod.mk.inj h34 with ⟨h3, h4⟩
      rw [π.injective h1, π.injective h2, π.injective h3, π.injective h4]
    have hTetFiltLen : ∀ s'' : Finset (Fin K₂.n),
        (K''.tets.filter (fun t'' => decide (s'' ⊆ zhTetFinset t''))).length =
          (K₂.tets.filter (fun t => decide (s''.image π.symm ⊆ zhTetFinset t))).length := by
      intro s''
      change ((K₂.tets.map (zhRefMapTet4 π)).filter _).length = _
      rw [List.filter_map, List.length_map]
      congr 2
      funext t
      have hiff : (s'' ⊆ zhTetFinset (zhRefMapTet4 π t)) ↔ (s''.image π.symm ⊆ zhTetFinset t) := by
        rw [hTetImg t]
        constructor
        · intro h x hx
          rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
          rcases Finset.mem_image.mp (h hy) with ⟨z, hz, hzy⟩
          rwa [← hzy, π.symm_apply_apply]
        · intro h y hy
          have hm := h (Finset.mem_image_of_mem π.symm hy)
          simpa using Finset.mem_image_of_mem π hm
      exact decide_eq_decide.mpr hiff
    have hBdryFaceIff : ∀ f'' : Finset (Fin K₂.n),
        K''.isBdryFace f'' ↔ K₂.isBdryFace (f''.image π.symm) := by
      intro f''
      unfold ZHCombMan3.isBdryFace
      have hlen : (K''.tets.filter (fun t => decide (f'' ⊆ zhTetFinset t))).length =
          (K₂.tets.filter (fun t => decide (f''.image π.symm ⊆ zhTetFinset t))).length := by
        convert hTetFiltLen f''
      rw [Finset.card_image_of_injective _ π.symm.injective, hlen]
    have hSimpMemIff : ∀ (w'' : Fin K₂.n → ℝ) (s'' : Finset (Fin K₂.n)),
        w'' ∈ zhSimplexCarrier K₂.n s'' ↔ pull_π w'' ∈ zhSimplexCarrier K₂.n (s''.image π.symm) := by
      intro w'' s''
      have hs : s'' = (s''.image π.symm).image π := (hImgSymm' s'').symm
      conv_lhs => rw [hs]
      rw [(hSimpSpec (s''.image π.symm)).2.1]
      constructor
      · rintro ⟨z, hz, rfl⟩
        rwa [hPullPush z]
      · intro hp
        exact ⟨pull_π w'', hp, hPushPull w''⟩
    have hCarrEq : K''.carrier = push_π '' K₂.carrier := by
      ext w''
      simp only [ZHCombMan3.carrier, K'', fc1spgrPermMan, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨t'', ht'', hw''⟩
        rcases List.mem_map.mp ht'' with ⟨t, ht, rfl⟩
        rw [hTetImg t, (hSimpSpec (zhTetFinset t)).2.1] at hw''
        rcases hw'' with ⟨z, hz, rfl⟩
        exact ⟨z, ⟨t, ht, hz⟩, rfl⟩
      · rintro ⟨z, ⟨t, ht, hz⟩, rfl⟩
        refine ⟨zhRefMapTet4 π t, List.mem_map_of_mem ht, ?_⟩
        rw [hTetImg t, (hSimpSpec (zhTetFinset t)).2.1]
        exact ⟨z, hz, rfl⟩
    have hBdryCarrEq : K''.bdryCarrier = push_π '' K₂.bdryCarrier := by
      ext w''
      simp only [ZHCombMan3.bdryCarrier, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨f'', hf'', hw''⟩
        have hf := (hBdryFaceIff f'').mp hf''
        have hw := (hSimpMemIff w'' f'').mp hw''
        exact ⟨pull_π w'', ⟨f''.image π.symm, hf, hw⟩, hPushPull w''⟩
      · rintro ⟨z, ⟨f, hf, hz⟩, rfl⟩
        refine ⟨f.image π, (hBdryFaceIff (f.image π)).mpr (by rwa [hImgSymm f]), ?_⟩
        rw [(hSimpSpec f).2.1]
        exact ⟨z, hz, rfl⟩
    have hImgComp : ∀ S : Set (Fin K₂.n → ℝ), ι_K'' '' (push_π '' S) = ι_K₂ '' S := by
      intro S
      ext y
      simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨z, hz, by change ι_K₂ z = ι_K₂ (pull_π (push_π z)); rw [hPullPush z]⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨push_π z, ⟨z, hz, rfl⟩, by change ι_K₂ (pull_π (push_π z)) = ι_K₂ z; rw [hPullPush z]⟩
    have hMan'' : IsFC1CombMan3 K'' := by
      rcases hMan₂ with ⟨hNe₂, hNodup₂, hCard4₂, hCov₂, hMult₂, hOri₂, hLinks₂⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro hNil
        exact hNe₂ (List.map_eq_nil_iff.mp hNil)
      · change ((K₂.tets.map (zhRefMapTet4 π)).map zhTetFinset).Nodup
        rw [List.map_map]
        have hfn : (zhTetFinset ∘ zhRefMapTet4 π) =
            ((fun s : Finset (Fin K₂.n) => s.image π) ∘ zhTetFinset) := by
          funext t; exact hTetImg t
        rw [hfn, ← List.map_map]
        exact hNodup₂.map (Finset.image_injective π.injective)
      · intro t'' ht''
        rcases List.mem_map.mp ht'' with ⟨t, ht, rfl⟩
        rw [hTetImg t, Finset.card_image_of_injective _ π.injective]
        exact hCard4₂ t ht
      · intro v''
        obtain ⟨t, ht, hv⟩ := hCov₂ (π.symm v'')
        refine ⟨zhRefMapTet4 π t, List.mem_map_of_mem ht, ?_⟩
        rw [hTetImg t]
        simpa using Finset.mem_image_of_mem π hv
      · intro f'' hf'' ⟨t'', ht'', hsub⟩
        rcases List.mem_map.mp ht'' with ⟨t, ht, rfl⟩
        rw [hTetImg t] at hsub
        rw [hTetFiltLen f'']
        refine hMult₂ (f''.image π.symm)
          (by rw [Finset.card_image_of_injective _ π.symm.injective]; exact hf'')
          ⟨t, ht, ?_⟩
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
        rcases Finset.mem_image.mp (hsub hy) with ⟨z, hz, hzy⟩
        rwa [← hzy, π.symm_apply_apply]
      · intro t₁'' ht₁'' t₂'' ht₂'' hne'' a b c
        rcases List.mem_map.mp ht₁'' with ⟨t₁, ht₁, rfl⟩
        rcases List.mem_map.mp ht₂'' with ⟨t₂, ht₂, rfl⟩
        have hne : t₁ ≠ t₂ := fun h => hne'' (congrArg (zhRefMapTet4 π) h)
        have hCyc : ∀ x y z : Fin K₂.n,
            zhEvenCycle3 (π x) (π y) (π z) a b c =
              zhEvenCycle3 x y z (π.symm a) (π.symm b) (π.symm c) := by
          intro x y z
          have heq : ∀ p q : Fin K₂.n, (p = π q) ↔ (π.symm p = q) := fun p q =>
            ⟨fun h => by rw [h, π.symm_apply_apply], fun h => by rw [← h, π.apply_symm_apply]⟩
          simp only [zhEvenCycle3, heq]
        have hOriEq : ∀ t : Fin K₂.n × Fin K₂.n × Fin K₂.n × Fin K₂.n,
            zhTetHasOrientedFace (zhRefMapTet4 π t) a b c =
              zhTetHasOrientedFace t (π.symm a) (π.symm b) (π.symm c) := by
          intro t
          simp only [zhTetHasOrientedFace, zhRefMapTet4, hCyc]
        rw [hOriEq t₁, hOriEq t₂]
        exact hOri₂ t₁ ht₁ t₂ ht₂ hne (π.symm a) (π.symm b) (π.symm c)
      · intro v''
        let v := π.symm v''
        have hv_eq : v'' = π v := (π.apply_symm_apply v'').symm
        let lkTris₂ := (K₂.tets.filter (fun t => decide (v ∈ zhTetFinset t))).map
          (fun t => zhTetFinset t \ {v})
        let lkTris'' := (K''.tets.filter (fun t'' => decide (v'' ∈ zhTetFinset t''))).map
          (fun t'' => zhTetFinset t'' \ {v''})
        have hLkEq : lkTris'' = lkTris₂.map (fun s => s.image π) := by
          dsimp only [lkTris'', lkTris₂, K'', fc1spgrPermMan]
          rw [List.filter_map, List.map_map, List.map_map]
          have hpred : ((fun t'' => decide (v'' ∈ zhTetFinset t'')) ∘ zhRefMapTet4 π) =
              (fun t => decide (v ∈ zhTetFinset t)) := by
            funext t
            rw [Function.comp_apply, hTetImg t, hv_eq]
            simp [π.injective.eq_iff]
          have hmap : ((fun t'' => zhTetFinset t'' \ {v''}) ∘ zhRefMapTet4 π) =
              ((fun s : Finset (Fin K₂.n) => s.image π) ∘ (fun t => zhTetFinset t \ {v})) := by
            funext t
            ext x
            simp only [Function.comp_apply, hTetImg t, hv_eq, Finset.mem_sdiff, Finset.mem_singleton,
              Finset.mem_image]
            constructor
            · rintro ⟨⟨u, hu, rfl⟩, hne⟩
              exact ⟨u, ⟨hu, fun huv => hne (congrArg π huv)⟩, rfl⟩
            · rintro ⟨u, ⟨hu, hne⟩, rfl⟩
              exact ⟨⟨u, hu, rfl⟩, fun hp => hne (π.injective hp)⟩
          rw [hpred, hmap]
        have hPermLk : List.Perm lkTris'' (lkTris₂.map (fun s => s.image π)) :=
          hLkEq ▸ List.Perm.refl _
        rcases hSurfPerm lkTris₂ lkTris'' hPermLk with
          ⟨hLkVerts, hLkEdges, hLkBdry, _hLkCarr, hLkConn, hLkCl, hLkDisk, _hLkPatch⟩
        rcases hLinks₂ v with ⟨hInt₂, hBdry₂⟩
        refine ⟨?_, ?_⟩
        · intro hNoBdry''
          have hNoBdry₂ : ∀ f : Finset (Fin K₂.n), K₂.isBdryFace f → v ∉ f := by
            intro f hf hv_f
            have hf'' : K''.isBdryFace (f.image π) := by
              rw [hBdryFaceIff, hImgSymm f]; exact hf
            exact hNoBdry'' (f.image π) hf'' (hv_eq ▸ Finset.mem_image_of_mem π hv_f)
          rcases hInt₂ hNoBdry₂ with ⟨hCl₂, hConn₂, hEul₂⟩
          refine ⟨hLkCl hCl₂, ?_, ?_⟩
          · change IsSimpleGraphConn (surf2Verts K₂.n lkTris'') lkTris''
            rw [hLkVerts]
            exact (hLkConn _).mpr hConn₂
          · change ((surf2Verts K₂.n lkTris'').card : ℤ) -
              ((surf2Edges K₂.n lkTris'').card : ℤ) + (lkTris''.length : ℤ) = 2
            rw [hLkVerts, hLkEdges, hLkEq,
              Finset.card_image_of_injective _ π.injective,
              Finset.card_image_of_injective _ (Finset.image_injective π.injective),
              List.length_map]
            exact hEul₂
        · rintro ⟨f'', hf'', hv''_f⟩
          have hex₂ : ∃ f : Finset (Fin K₂.n), K₂.isBdryFace f ∧ v ∈ f :=
            ⟨f''.image π.symm, (hBdryFaceIff f'').mp hf'',
              Finset.mem_image_of_mem π.symm hv''_f⟩
          rcases hBdry₂ hex₂ with ⟨hDisk₂, hBdryEdgesIff₂, hStarBdry₂⟩
          refine ⟨hLkDisk hDisk₂, ?_, ?_⟩
          · intro e''
            change e'' ∈ surf2BdryEdges K₂.n lkTris'' ↔ _
            rw [hLkBdry]
            constructor
            · intro he''
              rcases Finset.mem_image.mp he'' with ⟨e, he, rfl⟩
              rcases (hBdryEdgesIff₂ e).mp he with ⟨he_card, hv_not_e, hInsBdry⟩
              refine ⟨by rw [Finset.card_image_of_injective _ π.injective]; exact he_card,
                by rw [hv_eq]; simpa [Finset.mem_image, π.injective.eq_iff] using hv_not_e, ?_⟩
              rw [hBdryFaceIff, hv_eq, ← Finset.image_insert, hImgSymm]
              exact hInsBdry
            · rintro ⟨he''_card, hv''_not, hIns''⟩
              refine Finset.mem_image.mpr ⟨e''.image π.symm, (hBdryEdgesIff₂ _).mpr ⟨?_, ?_, ?_⟩, hImgSymm' e''⟩
              · rw [Finset.card_image_of_injective _ π.symm.injective]; exact he''_card
              · intro hmem
                rcases Finset.mem_image.mp hmem with ⟨x, hx, hxv⟩
                have hxv' : x = v'' := by rw [hv_eq, ← hxv, π.apply_symm_apply]
                exact hv''_not (hxv' ▸ hx)
              · rw [hBdryFaceIff] at hIns''
                have hInsEq : (insert v'' e'').image π.symm = insert v (e''.image π.symm) := by
                  ext x; simp [v]
                rwa [hInsEq] at hIns''
          · ext w''
            have hStarMem : w'' ∈ K''.closedStar v'' ↔ pull_π w'' ∈ K₂.closedStar v := by
              simp only [ZHCombMan3.closedStar, K'', fc1spgrPermMan, Set.mem_ofPred_eq]
              constructor
              · rintro ⟨t'', ht'', hv_t, hw_t⟩
                rcases List.mem_map.mp ht'' with ⟨t, ht, rfl⟩
                rw [hTetImg t, hv_eq] at hv_t
                have hv_in : v ∈ zhTetFinset t := by
                  simpa [Finset.mem_image, π.injective.eq_iff] using hv_t
                have hw_in : pull_π w'' ∈ zhSimplexCarrier K₂.n (zhTetFinset t) := by
                  have hm := (hSimpMemIff w'' (zhTetFinset (zhRefMapTet4 π t))).mp hw_t
                  rwa [hTetImg t, hImgSymm] at hm
                exact ⟨t, ht, hv_in, hw_in⟩
              · rintro ⟨t, ht, hv_in, hw_in⟩
                refine ⟨zhRefMapTet4 π t, List.mem_map_of_mem ht, ?_, ?_⟩
                · rw [hTetImg t, hv_eq]; exact Finset.mem_image_of_mem π hv_in
                · rw [hTetImg t, (hSimpSpec (zhTetFinset t)).2.1]
                  exact ⟨pull_π w'', hw_in, hPushPull w''⟩
            have hBdryMem : w'' ∈ K''.bdryCarrier ↔ pull_π w'' ∈ K₂.bdryCarrier := by
              rw [hBdryCarrEq]
              constructor
              · rintro ⟨z, hz, rfl⟩; rwa [hPullPush z]
              · intro hp; exact ⟨pull_π w'', hp, hPushPull w''⟩
            have hRhsMem : (∃ f'' : Finset (Fin K₂.n), K''.isBdryFace f'' ∧ v'' ∈ f'' ∧
                w'' ∈ zhSimplexCarrier K₂.n f'') ↔
                (∃ f : Finset (Fin K₂.n), K₂.isBdryFace f ∧ v ∈ f ∧
                  pull_π w'' ∈ zhSimplexCarrier K₂.n f) := by
              constructor
              · rintro ⟨f'', hf'', hv_f'', hw_f''⟩
                exact ⟨f''.image π.symm, (hBdryFaceIff f'').mp hf'',
                  Finset.mem_image_of_mem π.symm hv_f'',
                  (hSimpMemIff w'' f'').mp hw_f''⟩
              · rintro ⟨f, hf, hv_f, hw_f⟩
                refine ⟨f.image π, (hBdryFaceIff _).mpr (by rwa [hImgSymm]),
                  hv_eq ▸ Finset.mem_image_of_mem π hv_f, ?_⟩
                rw [(hSimpSpec f).2.1]
                exact ⟨pull_π w'', hw_f, hPushPull w''⟩
            simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
            rw [hStarMem, hBdryMem, hRhsMem]
            exact Set.ext_iff.mp hStarBdry₂ (pull_π w'')
    refine ⟨hMan'', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hCarrEq]
      exact hPre₂.image push_π hContPush.continuousOn
    · intro w₁ hw₁ w₂ hw₂ hEq
      rw [hCarrEq] at hw₁ hw₂
      rcases hw₁ with ⟨z₁, hz₁, rfl⟩
      rcases hw₂ with ⟨z₂, hz₂, rfl⟩
      change ι_K₂ (pull_π (push_π z₁)) = ι_K₂ (pull_π (push_π z₂)) at hEq
      rw [hPullPush z₁, hPullPush z₂] at hEq
      rw [hInj₂ hz₁ hz₂ hEq]
    · rw [hCarrEq, hImgComp]; exact hImgCarr₂
    · rw [hBdryCarrEq, hImgComp]; exact hImgBdry₂
    · rw [hBdryFaceIff, hImgSymm]; exact hBdryFm₂
    · change zhSimplexCarrier K₂.n (f_minus_K₂.image π) ⊆ K''.bdryCarrier
      rw [(hSimpSpec f_minus_K₂).2.1, hBdryCarrEq]
      exact Set.image_mono hSubFm₂
    · change ι_K'' '' zhSimplexCarrier K₂.n (f_minus_K₂.image π) = _
      rw [(hSimpSpec f_minus_K₂).2.1, hImgComp]
      exact hImgFm₂
    · obtain ⟨A_mK₂, hAmK₂⟩ := hAm₂
      refine ⟨push_π.toAffineMap.comp A_mK₂, fun u hu => ?_⟩
      rcases hAmK₂ u hu with ⟨hMemFm, hEqEmb⟩
      refine ⟨?_, ?_⟩
      · change push_π (A_mK₂ u) ∈ zhSimplexCarrier K₂.n (f_minus_K₂.image π)
        rw [(hSimpSpec f_minus_K₂).2.1]
        exact ⟨A_mK₂ u, hMemFm, rfl⟩
      · change ι_K₂ (pull_π (push_π (A_mK₂ u))) = zhStdTetEmbed W₁₁.n t₀ u
        rw [hPullPush (A_mK₂ u), hEqEmb]
    · exact hClosedX0 hSurfCl₂
    · change surf2Verts K₂.n (fc1SurfTris K'' (X₀₂.image π)) = X₀₂.image π
      rw [hVertsX0, hSurfVerts₂]
    · intro t'' ht'' hSub''
      rcases List.mem_map.mp ht'' with ⟨t, ht, rfl⟩
      rw [hTetImg t] at hSub''
      exact hNoTetSub₂ t ht (fun x hx => by
        have hm := hSub'' (Finset.mem_image_of_mem π hx)
        simpa [π.injective.eq_iff] using hm)
    · intro e'' he''_card he''_sub ⟨t'', ht'', he''_tet⟩
      rcases List.mem_map.mp ht'' with ⟨t, ht, rfl⟩
      rw [hTetImg t] at he''_tet
      change e'' ∈ surf2Edges K₂.n (fc1SurfTris K'' (X₀₂.image π))
      rw [hEdgesX0]
      refine Finset.mem_image.mpr ⟨e''.image π.symm, hSurfEdges₂ _ ?_ ?_ ⟨t, ht, ?_⟩, hImgSymm' e''⟩
      · rw [Finset.card_image_of_injective _ π.symm.injective]; exact he''_card
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
        rcases Finset.mem_image.mp (he''_sub hy) with ⟨z, hz, hzy⟩
        rwa [← hzy, π.symm_apply_apply]
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
        rcases Finset.mem_image.mp (he''_tet hy) with ⟨z, hz, hzy⟩
        rwa [← hzy, π.symm_apply_apply]
    · intro t'' ht'' ⟨v'', hv''⟩
      rcases List.mem_map.mp ht'' with ⟨t, ht, rfl⟩
      rcases Finset.mem_inter.mp hv'' with ⟨hv_t'', hv_X''⟩
      rw [hTetImg t] at hv_t''
      rcases Finset.mem_image.mp hv_t'' with ⟨v, hv_t, rfl⟩
      have hv_X : v ∈ X₀₂ := by simpa [X₀'', π.injective.eq_iff] using hv_X''
      rcases hTetDisjBdry₂ t ht ⟨v, Finset.mem_inter.mpr ⟨hv_t, hv_X⟩⟩ with ⟨hDisjT, hNoBdryT⟩
      refine ⟨?_, ?_⟩
      · change Disjoint (ι_K'' '' zhSimplexCarrier K₂.n (zhTetFinset (zhRefMapTet4 π t))) _
        rw [hTetImg t, (hSimpSpec (zhTetFinset t)).2.1, hImgComp]
        exact hDisjT
      · intro u'' hu'' f'' hf'' hu_f''
        rw [hTetImg t] at hu''
        rcases Finset.mem_image.mp hu'' with ⟨u, hu_t, rfl⟩
        exact hNoBdryT u hu_t (f''.image π.symm) ((hBdryFaceIff f'').mp hf'')
          (by simpa using Finset.mem_image_of_mem π.symm hu_f'')
    · intro u''
      change σ_side₂ (π.symm u'') = 0 ↔ u'' ∈ X₀₂.image π
      rw [hSigZero₂ (π.symm u''), Finset.mem_image]
      constructor
      · intro h; exact ⟨π.symm u'', h, π.apply_symm_apply u''⟩
      · rintro ⟨x, hx, rfl⟩; simpa using hx
    · intro t'' ht'' ⟨v'', hv''⟩ u'' hu''_t hu''_notX
      rcases List.mem_map.mp ht'' with ⟨t, ht, rfl⟩
      rcases Finset.mem_inter.mp hv'' with ⟨hv_t'', hv_X''⟩
      rw [hTetImg t] at hv_t'' hu''_t
      rcases Finset.mem_image.mp hv_t'' with ⟨v, hv_t, rfl⟩
      have hv_X : v ∈ X₀₂ := by simpa [X₀'', π.injective.eq_iff] using hv_X''
      rcases Finset.mem_image.mp hu''_t with ⟨u, hu_t, rfl⟩
      have hu_notX : u ∉ X₀₂ := fun huX => hu''_notX (Finset.mem_image_of_mem π huX)
      change σ_side₂ (π.symm (π u)) = -1 ∨ σ_side₂ (π.symm (π u)) = 1
      rw [π.symm_apply_apply]
      exact hSigpm₂ t ht ⟨v, Finset.mem_inter.mpr ⟨hv_t, hv_X⟩⟩ u hu_t hu_notX
    · intro t'' ht'' ⟨v'', hv''⟩ ⟨⟨u'', hu''_t, hu''_neg⟩, ⟨w'', hw''_t, hw''_pos⟩⟩
      rcases List.mem_map.mp ht'' with ⟨t, ht, rfl⟩
      rcases Finset.mem_inter.mp hv'' with ⟨hv_t'', hv_X''⟩
      rw [hTetImg t] at hv_t'' hu''_t hw''_t
      rcases Finset.mem_image.mp hv_t'' with ⟨v, hv_t, rfl⟩
      have hv_X : v ∈ X₀₂ := by simpa [X₀'', π.injective.eq_iff] using hv_X''
      rcases Finset.mem_image.mp hu''_t with ⟨u, hu_t, rfl⟩
      rcases Finset.mem_image.mp hw''_t with ⟨w, hw_t, rfl⟩
      change σ_side₂ (π.symm (π u)) = -1 at hu''_neg
      change σ_side₂ (π.symm (π w)) = 1 at hw''_pos
      rw [π.symm_apply_apply] at hu''_neg hw''_pos
      exact hSigNoMix₂ t ht ⟨v, Finset.mem_inter.mpr ⟨hv_t, hv_X⟩⟩
        ⟨⟨u, hu_t, hu''_neg⟩, ⟨w, hw_t, hw''_pos⟩⟩
    · intro f'' hf''
      have hf : f''.image π.symm ∈ fc1SurfTris K₂ X₀₂ := (hMemSurfX0 f'').mp hf''
      rcases hTwoSided₂ (f''.image π.symm) hf with
        ⟨⟨t_neg, ht_neg, hsub_neg, hsig_neg⟩, ⟨t_pos, ht_pos, hsub_pos, hsig_pos⟩⟩
      have hf''_eq : f'' = (f''.image π.symm).image π := (hImgSymm' f'').symm
      refine ⟨⟨zhRefMapTet4 π t_neg, List.mem_map_of_mem ht_neg, ?_, ?_⟩,
              ⟨zhRefMapTet4 π t_pos, List.mem_map_of_mem ht_pos, ?_, ?_⟩⟩
      · rw [hTetImg t_neg, hf''_eq]; exact Finset.image_subset_image hsub_neg
      · intro u'' hu''
        rcases Finset.mem_sdiff.mp hu'' with ⟨hu_t, hu_not_f⟩
        rw [hTetImg t_neg] at hu_t
        rcases Finset.mem_image.mp hu_t with ⟨u, hu_in_t, rfl⟩
        change σ_side₂ (π.symm (π u)) = -1
        rw [π.symm_apply_apply]
        exact hsig_neg u (Finset.mem_sdiff.mpr ⟨hu_in_t, fun huf =>
          hu_not_f (by rw [hf''_eq]; exact Finset.mem_image_of_mem π huf)⟩)
      · rw [hTetImg t_pos, hf''_eq]; exact Finset.image_subset_image hsub_pos
      · intro u'' hu''
        rcases Finset.mem_sdiff.mp hu'' with ⟨hu_t, hu_not_f⟩
        rw [hTetImg t_pos] at hu_t
        rcases Finset.mem_image.mp hu_t with ⟨u, hu_in_t, rfl⟩
        change σ_side₂ (π.symm (π u)) = 1
        rw [π.symm_apply_apply]
        exact hsig_pos u (Finset.mem_sdiff.mpr ⟨hu_in_t, fun huf =>
          hu_not_f (by rw [hf''_eq]; exact Finset.mem_image_of_mem π huf)⟩)
    · rw [List.length_map]
      exact hWalkLen₂
    · intro k
      let kval : ℕ := k.val
      have hk_lt : kval < (W_loop₂.map π).length := k.isLt
      have hLenEq : (W_loop₂.map π).length = W_loop₂.length := List.length_map _
      have hk₂ : kval < W_loop₂.length := hLenEq ▸ hk_lt
      rcases hWalkEdges₂ ⟨kval, hk₂⟩ with ⟨⟨t, ht, hPairSub⟩, hNotBothX⟩
      have hu_eq : (W_loop₂.map π)[k.val]'k.isLt = π (W_loop₂[kval]'hk₂) := List.getElem_map _
      have hv_eq : (W_loop₂.map π)[(k.val + 1) % (W_loop₂.map π).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
          π (W_loop₂[(kval + 1) % W_loop₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk₂))) := by
        have hmod : (kval + 1) % (W_loop₂.map π).length = (kval + 1) % W_loop₂.length := by rw [hLenEq]
        change (W_loop₂.map π)[(kval + 1) % (W_loop₂.map π).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hk_lt)) = _
        simp only [List.getElem_map, hmod]
      dsimp only
      rw [hu_eq, hv_eq]
      refine ⟨⟨zhRefMapTet4 π t, List.mem_map_of_mem ht, ?_⟩, ?_⟩
      · rw [hTetImg t]
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx1
        · exact Finset.mem_image_of_mem π (hPairSub (Finset.mem_insert_self _ _))
        · rw [Finset.mem_singleton.mp hx1]
          exact Finset.mem_image_of_mem π (hPairSub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      · rintro ⟨huX, hvX⟩
        exact hNotBothX ⟨by simpa [Finset.mem_image, π.injective.eq_iff] using huX,
          by simpa [Finset.mem_image, π.injective.eq_iff] using hvX⟩
    · have hFinFilter : ∀ {M L : ℕ} (h : M = L) (p : Fin M → Bool) (q : Fin L → Bool),
          (∀ k : Fin M, p k = q (Fin.cast h k)) →
          ((List.finRange M).filter p).length = ((List.finRange L).filter q).length := by
        rintro M _ rfl p q hpq
        congr 2
        funext k
        exact hpq k
      have hLenEq : W_loop''.length = W_loop₂.length := List.length_map _
      have hCrossEq : fc1WalkCrossMod2 X₀'' σ_side'' W_loop'' =
          fc1WalkCrossMod2 X₀₂ σ_side₂ W_loop₂ := by
        dsimp only [fc1WalkCrossMod2]
        congr 1
        refine hFinFilter hLenEq _ _ (fun k => ?_)
        let k₂ : Fin W_loop₂.length := Fin.cast hLenEq k
        have hk_val : k₂.val = k.val := rfl
        have hprev : W_loop''[(k.val + W_loop''.length - 1) % W_loop''.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
            π (W_loop₂[(k₂.val + W_loop₂.length - 1) % W_loop₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₂.isLt))) := by
          simp only [W_loop'', List.getElem_map, hLenEq, hk_val]
        have hcur : W_loop''[k.val]'k.isLt = π (W_loop₂[k₂.val]'k₂.isLt) := by
          simp only [W_loop'', List.getElem_map, hk_val]
        have hnext : W_loop''[(k.val + 1) % W_loop''.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) =
            π (W_loop₂[(k₂.val + 1) % W_loop₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₂.isLt))) := by
          simp only [W_loop'', List.getElem_map, hLenEq, hk_val]
        rw [hprev, hcur, hnext]
        simp only [σ_side'', X₀'', π.symm_apply_apply, Finset.mem_image, π.injective.eq_iff,
          exists_eq_right]
        rfl
      change fc1WalkCrossMod2 X₀'' σ_side'' W_loop'' = 1
      rw [hCrossEq, hWalkCross₂]
  have hS4 : ∀ (K₁ : ZHCombMan3) (X₀₁ C_star : Finset (Fin K₁.n))
      (K₂ : ZHCombMan3) (X₀₂ : Finset (Fin K₂.n))
      (ι_ref₂ : (Fin K₂.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ))
      (X₀_ref₂ C_star_ref₂ : Finset (Fin K₂.n)) (π : Equiv.Perm (Fin K₂.n)),
      FC1SPGDecompWithWitness K₁ X₀₁ C_star K₂ X₀₂ ι_ref₂ X₀_ref₂ C_star_ref₂ →
      (∀ v ∈ Finset.biUnion ((fc1SurfComps K₂ X₀_ref₂).erase C_star_ref₂) id, π v = v) →
      (∀ (P : Finset (Fin K₂.n) → Bool) (C_r : Finset (Fin K₂.n)),
        C_r ⊆ Finset.biUnion ((fc1SurfComps K₂ X₀_ref₂).erase C_star_ref₂) id →
        (((X₀₂.image π).powersetCard 3).toList.filter P).filter (fun f => decide (f ⊆ C_r)) =
          (((X₀_ref₂.image π).powersetCard 3).toList.filter P).filter (fun f => decide (f ⊆ C_r))) →
      FC1SSurgeredSurfaceDecomp K₁ X₀₁ C_star (fc1spgrPermMan K₂ π)
        (X₀₂.image π) (ι_ref₂.comp (fc1spgrPullLin π)) := by
    classical
    intro K₁ X₀₁ C_star K₂ X₀₂ ι_ref₂ X₀_ref₂ C_star_ref₂ π hDec₂ hFixByst hFilterEq
    let K'' := fc1spgrPermMan K₂ π
    let pull_π := fc1spgrPullLin π
    let push_π := fc1spgrPushLin π
    let ι_ref'' := ι_ref₂.comp pull_π
    let X₀'' := X₀₂.image π
    let X₀_ref'' := X₀_ref₂.image π
    let C_star_ref'' := C_star_ref₂.image π
    let V_byst := Finset.biUnion ((fc1SurfComps K₂ X₀_ref₂).erase C_star_ref₂) id
    rcases hSurfSpec.1 K₂.n π with
      ⟨hContPull, hContPush, hPullPush, _hPushPull, hSinglePull, _hSinglePush,
       hSimpSpec, hNullSpec, hSurfPerm⟩
    rcases hSurfSpec.2 K₂ π X₀_ref₂ with ⟨hMemRef, hPermRef, hCompsRef⟩
    rcases hSurfSpec.2 K₂ π X₀₂ with ⟨_hMemX0, hPermX0, hCompsX0⟩
    rcases hSurfPerm _ _ hPermRef with
      ⟨hVertsRef, hEdgesRef, _hBdryRef, _hCarrRef, _hConnRef, hClosedRef, _hDiskRef, _hPatchRef⟩
    rcases hDec₂ with
      ⟨hCstar₁, hInjRef₂, hImgRef₂, hCstarRef₂,
       tris_rem, tris_A_left, tris_A_right, tris_D_neg, tris_D_pos,
       R_neg, R_pos, I₁, I₂, γ_neg, γ_pos,
       hClRef₂, hSurfVRef₂, _hNoTetRef₂, hVertBij₂, hEdgeSub₂, hFacePatch₂,
       hFaceUniq₂, hEdgeDich₂, hVertDich₂, hCstarCarr₂, hBystPerm₂,
       _hPadPost₂, _hPadPre₂, hPatchBundle₂⟩
    have hImgSymm : ∀ s : Finset (Fin K₂.n), (s.image π).image π.symm = s := by
      intro s; ext x; simp
    have hImgSymm' : ∀ s' : Finset (Fin K₂.n), (s'.image π.symm).image π = s' := by
      intro s'; ext x; simp
    have hTetImg : ∀ t : Fin K₂.n × Fin K₂.n × Fin K₂.n × Fin K₂.n,
        zhTetFinset (zhRefMapTet4 π t) = (zhTetFinset t).image π := by
      intro t; ext x; simp [zhTetFinset, zhRefMapTet4]
    have hCarrEq : K''.carrier = push_π '' K₂.carrier := by
      ext w''
      simp only [ZHCombMan3.carrier, K'', fc1spgrPermMan, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨t'', ht'', hw''⟩
        rcases List.mem_map.mp ht'' with ⟨t, ht, rfl⟩
        rw [hTetImg t, (hSimpSpec (zhTetFinset t)).2.1] at hw''
        rcases hw'' with ⟨z, hz, rfl⟩
        exact ⟨z, ⟨t, ht, hz⟩, rfl⟩
      · rintro ⟨z, ⟨t, ht, hz⟩, rfl⟩
        refine ⟨zhRefMapTet4 π t, List.mem_map_of_mem ht, ?_⟩
        rw [hTetImg t, (hSimpSpec (zhTetFinset t)).2.1]
        exact ⟨z, hz, rfl⟩
    have hImgComp : ∀ S : Set (Fin K₂.n → ℝ), ι_ref'' '' (push_π '' S) = ι_ref₂ '' S := by
      intro S
      ext y
      simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨z, hz, by change ι_ref₂ z = ι_ref₂ (pull_π (push_π z)); rw [hPullPush z]⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨push_π z, ⟨z, hz, rfl⟩, by change ι_ref₂ (pull_π (push_π z)) = ι_ref₂ z; rw [hPullPush z]⟩
    have hSimpImgRef : ∀ s'' : Finset (Fin K₂.n),
        ι_ref'' '' zhSimplexCarrier K₂.n s'' = ι_ref₂ '' zhSimplexCarrier K₂.n (s''.image π.symm) := by
      intro s''
      have hs : s'' = (s''.image π.symm).image π := (hImgSymm' s'').symm
      conv_lhs => rw [hs]
      rw [(hSimpSpec (s''.image π.symm)).2.1, hImgComp]
    have hSimpImgRefFwd : ∀ s : Finset (Fin K₂.n),
        ι_ref'' '' zhSimplexCarrier K₂.n (s.image π) = ι_ref₂ '' zhSimplexCarrier K₂.n s := by
      intro s
      rw [(hSimpSpec s).2.1, hImgComp]
    have hSingleRef : ∀ v'' : Fin K₂.n,
        ι_ref'' (Pi.single v'' (1 : ℝ)) = ι_ref₂ (Pi.single (π.symm v'') (1 : ℝ)) := by
      intro v''
      change ι_ref₂ (pull_π (Pi.single v'' (1 : ℝ))) = _
      rw [hSinglePull v'']
    refine ⟨hCstar₁, ?_, ?_, ?_⟩
    · intro w₁ hw₁ w₂ hw₂ hEq
      rw [hCarrEq] at hw₁ hw₂
      rcases hw₁ with ⟨z₁, hz₁, rfl⟩
      rcases hw₂ with ⟨z₂, hz₂, rfl⟩
      change ι_ref₂ (pull_π (push_π z₁)) = ι_ref₂ (pull_π (push_π z₂)) at hEq
      rw [hPullPush z₁, hPullPush z₂] at hEq
      rw [hInjRef₂ hz₁ hz₂ hEq]
    · rw [hCarrEq, hImgComp]; exact hImgRef₂
    · let gImg : Finset (Fin K₂.n) → Finset (Fin K₂.n) := fun s => s.image π
      have hgInj : Function.Injective gImg := Finset.image_injective π.injective
      let tris_rem'' := tris_rem.map gImg
      let tris_A_left'' := tris_A_left.map gImg
      let tris_A_right'' := tris_A_right.map gImg
      let tris_D_neg'' := tris_D_neg.map gImg
      let tris_D_pos'' := tris_D_pos.map gImg
      let R_neg'' := R_neg.image gImg
      let R_pos'' := R_pos.image gImg
      let I₁'' := I₁.image gImg
      let I₂'' := I₂.image gImg
      let γ_neg'' := push_π ∘ γ_neg
      let γ_pos'' := push_π ∘ γ_pos
      refine ⟨X₀_ref'', tris_rem'', tris_A_left'', tris_A_right'', tris_D_neg'', tris_D_pos'',
        R_neg'', R_pos'', I₁'', I₂'', γ_neg'', γ_pos'',
        hClosedRef hClRef₂,
        by change surf2Verts K₂.n (fc1SurfTris K'' X₀_ref'') = X₀_ref''; rw [hVertsRef, hSurfVRef₂],
        ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro v_old hv_old
        obtain ⟨v_new, ⟨hv_mem, hv_eq⟩, hv_uniq⟩ := hVertBij₂ v_old hv_old
        refine ⟨π v_new, ⟨Finset.mem_image_of_mem π hv_mem, ?_⟩, ?_⟩
        · rw [hSingleRef (π v_new), π.symm_apply_apply]; exact hv_eq
        · rintro u'' ⟨hu''_mem, hu''_eq⟩
          rcases Finset.mem_image.mp hu''_mem with ⟨u, hu_mem, rfl⟩
          rw [hSingleRef (π u), π.symm_apply_apply] at hu''_eq
          exact congrArg π (hv_uniq u ⟨hu_mem, hu''_eq⟩)
      · intro e_old he_old
        rcases hEdgeSub₂ e_old he_old with ⟨hE_ne, hV_card⟩
        let E_sub₂ := (surf2Edges K₂.n (fc1SurfTris K₂ X₀_ref₂)).filter
          (fun e' => ι_ref₂ '' zhSimplexCarrier K₂.n e' ⊆ zhSimplexCarrier K₁.n e_old)
        let V_sub₂ := X₀_ref₂.filter
          (fun v' => ι_ref₂ (Pi.single v' 1) ∈ zhSimplexCarrier K₁.n e_old)
        have hE_eq : (surf2Edges K₂.n (fc1SurfTris K'' X₀_ref'')).filter
            (fun e'' => ι_ref'' '' zhSimplexCarrier K₂.n e'' ⊆ zhSimplexCarrier K₁.n e_old) =
            E_sub₂.image gImg := by
          rw [hEdgesRef]
          ext e''
          simp only [E_sub₂, gImg, Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨⟨e, he, rfl⟩, hsub⟩
            rw [hSimpImgRefFwd e] at hsub
            exact ⟨e, ⟨he, hsub⟩, rfl⟩
          · rintro ⟨e, ⟨he, hsub⟩, rfl⟩
            exact ⟨⟨e, he, rfl⟩, by rw [hSimpImgRefFwd e]; exact hsub⟩
        have hV_eq : X₀_ref''.filter
            (fun v'' => ι_ref'' (Pi.single v'' 1) ∈ zhSimplexCarrier K₁.n e_old) =
            V_sub₂.image π := by
          ext v''
          simp only [X₀_ref'', V_sub₂, Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨⟨v, hv, rfl⟩, hmem⟩
            rw [hSingleRef (π v), π.symm_apply_apply] at hmem
            exact ⟨v, ⟨hv, hmem⟩, rfl⟩
          · rintro ⟨v, ⟨hv, hmem⟩, rfl⟩
            exact ⟨⟨v, hv, rfl⟩, by rw [hSingleRef (π v), π.symm_apply_apply]; exact hmem⟩
        dsimp only
        change ((surf2Edges K₂.n (fc1SurfTris K'' X₀_ref'')).filter _).Nonempty ∧ _
        rw [hE_eq, hV_eq, Finset.card_image_of_injective _ π.injective,
          Finset.card_image_of_injective _ hgInj]
        exact ⟨hE_ne.image gImg, hV_card⟩
      · intro f_old hf_old
        rcases hFacePatch₂ f_old hf_old with ⟨hPatch_f₂, hVerts_f₂, hEdges_f₂⟩
        let tris_f₂ := (fc1SurfTris K₂ X₀_ref₂).filter
          (fun f' => decide (ι_ref₂ '' zhSimplexCarrier K₂.n f' ⊆ zhSimplexCarrier K₁.n f_old))
        let tris_f'' := (fc1SurfTris K'' X₀_ref'').filter
          (fun f'' => decide (ι_ref'' '' zhSimplexCarrier K₂.n f'' ⊆ zhSimplexCarrier K₁.n f_old))
        have hPerm_f : List.Perm tris_f'' (tris_f₂.map gImg) := by
          have hp := hPermRef.filter
            (fun f'' : Finset (Fin K₂.n) =>
              decide (ι_ref'' '' zhSimplexCarrier K₂.n f'' ⊆ zhSimplexCarrier K₁.n f_old))
          have hEqMap : ((fc1SurfTris K₂ X₀_ref₂).map (fun f => f.image π)).filter
              (fun f'' => decide (ι_ref'' '' zhSimplexCarrier K₂.n f'' ⊆ zhSimplexCarrier K₁.n f_old)) =
              tris_f₂.map gImg := by
            rw [List.filter_map]
            congr 2
            funext f
            simp only [Function.comp_apply, hSimpImgRefFwd f]
          rwa [hEqMap] at hp
        rcases hSurfPerm tris_f₂ tris_f'' hPerm_f with
          ⟨hVf, hEf, _hBf, _hCf, _hConnf, _hClf, _hDf, hPf⟩
        dsimp only
        change IsFC1SContractiblePatch K₂.n tris_f'' ∧
          surf2Verts K₂.n tris_f'' = _ ∧ surf2Edges K₂.n tris_f'' = _
        refine ⟨hPf hPatch_f₂, ?_, ?_⟩
        · rw [hVf, hVerts_f₂]
          ext v''
          simp only [X₀_ref'', Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro ⟨v, ⟨hv, hmem⟩, rfl⟩
            exact ⟨⟨v, hv, rfl⟩, by rw [hSingleRef (π v), π.symm_apply_apply]; exact hmem⟩
          · rintro ⟨⟨v, hv, rfl⟩, hmem⟩
            rw [hSingleRef (π v), π.symm_apply_apply] at hmem
            exact ⟨v, ⟨hv, hmem⟩, rfl⟩
        · rw [hEf, hEdges_f₂, hEdgesRef]
          ext e''
          simp only [Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro ⟨e, ⟨he, hsub⟩, rfl⟩
            exact ⟨⟨e, he, rfl⟩, by rw [hSimpImgRefFwd e]; exact hsub⟩
          · rintro ⟨⟨e, he, rfl⟩, hsub⟩
            rw [hSimpImgRefFwd e] at hsub
            exact ⟨e, ⟨he, hsub⟩, rfl⟩
      · intro f'' hf''
        have hf : f''.image π.symm ∈ fc1SurfTris K₂ X₀_ref₂ := (hMemRef f'').mp hf''
        change ∃! f_old ∈ fc1SurfTris K₁ X₀₁,
          ι_ref'' '' zhSimplexCarrier K₂.n f'' ⊆ zhSimplexCarrier K₁.n f_old
        rw [hSimpImgRef f'']
        exact hFaceUniq₂ (f''.image π.symm) hf
      · intro e'' he''
        change e'' ∈ surf2Edges K₂.n (fc1SurfTris K'' X₀_ref'') at he''
        rw [hEdgesRef] at he''
        rcases Finset.mem_image.mp he'' with ⟨e, he, rfl⟩
        change (∃! e_old ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀₁),
            ι_ref'' '' zhSimplexCarrier K₂.n (e.image π) ⊆ zhSimplexCarrier K₁.n e_old) ∨
          ((¬ ∃ e_old ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀₁),
              ι_ref'' '' zhSimplexCarrier K₂.n (e.image π) ⊆ zhSimplexCarrier K₁.n e_old) ∧
            ∃! f_old ∈ fc1SurfTris K₁ X₀₁,
              ι_ref'' '' zhSimplexCarrier K₂.n (e.image π) ⊆ zhSimplexCarrier K₁.n f_old)
        rw [hSimpImgRefFwd e]
        exact hEdgeDich₂ e he
      · intro v'' hv''
        rcases Finset.mem_image.mp hv'' with ⟨v, hv, rfl⟩
        rw [hSingleRef (π v), π.symm_apply_apply]
        exact hVertDich₂ v hv
      · refine ⟨C_star_ref'', ?_, ?_, ?_, ?_⟩
        · rw [hCompsRef]
          exact Finset.mem_image_of_mem gImg hCstarRef₂
        · let tris_pre₂ := (fc1SurfTris K₂ X₀_ref₂).filter (fun f => decide (f ⊆ C_star_ref₂))
          let tris_pre'' := (fc1SurfTris K'' X₀_ref'').filter (fun f'' => decide (f'' ⊆ C_star_ref''))
          have hPermPre : List.Perm tris_pre'' (tris_pre₂.map gImg) := by
            have hp := hPermRef.filter (fun f'' : Finset (Fin K₂.n) => decide (f'' ⊆ C_star_ref''))
            have hEqMap : ((fc1SurfTris K₂ X₀_ref₂).map (fun f => f.image π)).filter
                (fun f'' => decide (f'' ⊆ C_star_ref'')) = tris_pre₂.map gImg := by
              rw [List.filter_map]
              congr 2
              funext f
              simp only [Function.comp_apply, C_star_ref'',
                Finset.image_subset_image_iff π.injective]
            rwa [hEqMap] at hp
          have hCarrPre := (hSurfPerm tris_pre₂ tris_pre'' hPermPre).2.2.2.1
          change ι_ref'' '' surf2Carrier K₂.n tris_pre'' = _
          rw [hCarrPre, hImgComp]
          exact hCstarCarr₂
        · intro C_r'' hCr''_mem hCr''_ne
          rw [hCompsRef] at hCr''_mem
          rcases Finset.mem_image.mp hCr''_mem with ⟨C_r, hCr_mem, rfl⟩
          have hCr_ne : C_r ≠ C_star_ref₂ := fun h => hCr''_ne (congrArg gImg h)
          rcases hBystPerm₂ C_r hCr_mem hCr_ne with ⟨hCr_in_X0₂, _⟩
          have hCr_sub_byst : C_r ⊆ V_byst :=
            Finset.subset_biUnion_of_mem id (Finset.mem_erase.mpr ⟨hCr_ne, hCr_mem⟩)
          have hCr_fixed : C_r.image π = C_r := by
            ext x
            simp only [Finset.mem_image]
            constructor
            · rintro ⟨y, hy, rfl⟩
              rwa [hFixByst y (hCr_sub_byst hy)]
            · intro hx
              exact ⟨x, hx, hFixByst x (hCr_sub_byst hx)⟩
          refine ⟨?_, ?_⟩
          · rw [hCompsX0]
            exact Finset.mem_image_of_mem gImg hCr_in_X0₂
          · rw [hCr_fixed]
            unfold fc1SurfTris
            exact hFilterEq (fun f => decide (∃ t'' ∈ K''.tets, f ⊆ zhTetFinset t'')) C_r hCr_sub_byst
        · dsimp only at hPatchBundle₂ ⊢
          rcases hPatchBundle₂ with
            ⟨hRemNe₂, hPDneg₂, hPDpos₂, hPAleft₂, hPAright₂,
             hPermPreDecomp₂, hPermPostDecomp₂, hDisjVD₂,
             hRnegNe₂, hRposNe₂, hDisjR₂, hCardBiRneg₂, hCardBiRpos₂, hDisjBiR₂,
             hVRemA₂, hVRemD₂, hERemA₂, hERemD₂, hSubRneg₂, hSubRpos₂,
             hI1Ne₂, hI2Ne₂, hDisjI₂, hDisjBiI₂, hCardBiI1₂, hCardBiI2₂,
             hVALR₂, hEALR₂, hDisjALRFin₂,
             hContGneg₂, hPerGneg₂, hMapsGneg₂, hEssGneg₂,
             hContGpos₂, hPerGpos₂, hMapsGpos₂, hEssGpos₂,
             hRetrNeg₂, hRetrPos₂⟩
          let postComps₂ := (fc1SurfComps K₂ X₀₂).filter
            (fun C' => C' ∉ (fc1SurfComps K₂ X₀_ref₂).erase C_star_ref₂)
          let postComps'' := (fc1SurfComps K'' X₀'').filter
            (fun C'' => C'' ∉ (fc1SurfComps K'' X₀_ref'').erase C_star_ref'')
          have hPostCompsEq : postComps'' = postComps₂.image gImg := by
            dsimp only [postComps'', postComps₂]
            rw [hCompsX0, hCompsRef]
            ext C''
            simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_erase, C_star_ref'']
            constructor
            · rintro ⟨⟨C, hC, rfl⟩, hnot⟩
              refine ⟨C, ⟨hC, fun h => hnot ⟨fun hEq => h.1 (hgInj hEq), C, h.2, rfl⟩⟩, rfl⟩
            · rintro ⟨C, ⟨hC, hnot⟩, rfl⟩
              refine ⟨⟨C, hC, rfl⟩, ?_⟩
              rintro ⟨hne, C₂, hC₂, hEq⟩
              have hCC₂ := hgInj hEq
              subst hCC₂
              exact hnot ⟨fun h => hne (congrArg gImg h), hC₂⟩
          let tris_pre₂ := (fc1SurfTris K₂ X₀_ref₂).filter (fun f => decide (f ⊆ C_star_ref₂))
          let tris_pre'' := (fc1SurfTris K'' X₀_ref'').filter (fun f'' => decide (f'' ⊆ C_star_ref''))
          have hPermPre : List.Perm tris_pre'' (tris_pre₂.map gImg) := by
            have hp := hPermRef.filter (fun f'' : Finset (Fin K₂.n) => decide (f'' ⊆ C_star_ref''))
            have hEqMap : ((fc1SurfTris K₂ X₀_ref₂).map (fun f => f.image π)).filter
                (fun f'' => decide (f'' ⊆ C_star_ref'')) = tris_pre₂.map gImg := by
              rw [List.filter_map]
              congr 2; funext f
              simp only [Function.comp_apply, C_star_ref'',
                Finset.image_subset_image_iff π.injective]
            rwa [hEqMap] at hp
          let tris_post₂ := (fc1SurfTris K₂ X₀₂).filter
            (fun f => decide (∃ C' ∈ postComps₂, f ⊆ C'))
          let tris_post'' := (fc1SurfTris K'' X₀'').filter
            (fun f'' => decide (∃ C'' ∈ postComps'', f'' ⊆ C''))
          have hPermPost : List.Perm tris_post'' (tris_post₂.map gImg) := by
            have hp := hPermX0.filter
              (fun f'' : Finset (Fin K₂.n) => decide (∃ C'' ∈ postComps'', f'' ⊆ C''))
            have hEqMap : ((fc1SurfTris K₂ X₀₂).map (fun f => f.image π)).filter
                (fun f'' => decide (∃ C'' ∈ postComps'', f'' ⊆ C'')) = tris_post₂.map gImg := by
              rw [List.filter_map]
              congr 2; funext f
              simp only [Function.comp_apply, hPostCompsEq, Finset.mem_image]
              apply decide_eq_decide.mpr
              constructor
              · rintro ⟨_, ⟨C, hC, rfl⟩, hsub⟩
                exact ⟨C, hC, (Finset.image_subset_image_iff π.injective).mp hsub⟩
              · rintro ⟨C, hC, hsub⟩
                exact ⟨gImg C, ⟨C, hC, rfl⟩, Finset.image_subset_image hsub⟩
            rwa [hEqMap] at hp
          have hMapSurf : ∀ L : List (Finset (Fin K₂.n)),
              surf2Verts K₂.n (L.map gImg) = (surf2Verts K₂.n L).image π ∧
              surf2Edges K₂.n (L.map gImg) = (surf2Edges K₂.n L).image gImg ∧
              surf2Carrier K₂.n (L.map gImg) = push_π '' surf2Carrier K₂.n L ∧
              (IsFC1SContractiblePatch K₂.n L → IsFC1SContractiblePatch K₂.n (L.map gImg)) := by
            intro L
            rcases hSurfPerm L (L.map gImg) (List.Perm.refl _) with
              ⟨hV, hE, _, hC, _, _, _, hP⟩
            exact ⟨hV, hE, hC, hP⟩
          have hBiUnionImg : ∀ M : Finset (Finset (Fin K₂.n)),
              Finset.biUnion (M.image gImg) id = (Finset.biUnion M id).image π := by
            intro M
            ext x
            simp only [Finset.mem_biUnion, Finset.mem_image, id_eq, gImg]
            constructor
            · rintro ⟨_, ⟨e, he, rfl⟩, hx⟩
              rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
              exact ⟨u, ⟨e, he, hu⟩, rfl⟩
            · rintro ⟨u, ⟨e, he, hu⟩, rfl⟩
              exact ⟨e.image π, ⟨e, he, rfl⟩, Finset.mem_image_of_mem π hu⟩
          have hInterImg : ∀ {α β : Type} [DecidableEq α] [DecidableEq β]
              (f : α → β) (hf : Function.Injective f) (A B : Finset α),
              A.image f ∩ B.image f = (A ∩ B).image f := by
            intro α β _ _ f hf A B
            ext y
            simp only [Finset.mem_inter, Finset.mem_image]
            constructor
            · rintro ⟨⟨a₁, ha₁, rfl⟩, ⟨a₂, ha₂, hEq⟩⟩
              have ha := hf hEq; subst ha
              exact ⟨a₂, ⟨ha₁, ha₂⟩, rfl⟩
            · rintro ⟨a, ⟨ha, hb⟩, rfl⟩
              exact ⟨⟨a, ha, rfl⟩, ⟨a, hb, rfl⟩⟩
          have hDisjImg : ∀ {α β : Type} [DecidableEq α] [DecidableEq β]
              (f : α → β), Function.Injective f → ∀ {A B : Finset α},
              Disjoint A B → Disjoint (A.image f) (B.image f) := by
            intro α β _ _ f hf A B hD
            rw [Finset.disjoint_left] at hD ⊢
            intro y hyA hyB
            rcases Finset.mem_image.mp hyA with ⟨a, ha, rfl⟩
            rcases Finset.mem_image.mp hyB with ⟨b, hb, hab⟩
            exact hD ha (hf hab ▸ hb)
          have hRetrTrans : ∀ (L_rem L_D : List (Finset (Fin K₂.n))),
              (∃ p ∈ surf2Carrier K₂.n L_D \ surf2Carrier K₂.n L_rem,
                ∃ r : (Fin K₂.n → ℝ) → (Fin K₂.n → ℝ),
                  ContinuousOn r (surf2Carrier K₂.n L_D \ {p}) ∧
                  Set.MapsTo r (surf2Carrier K₂.n L_D \ {p})
                    (surf2Carrier K₂.n L_rem ∩ surf2Carrier K₂.n L_D) ∧
                  (∀ w ∈ surf2Carrier K₂.n L_rem ∩ surf2Carrier K₂.n L_D, r w = w)) →
              ∃ p'' ∈ surf2Carrier K₂.n (L_D.map gImg) \ surf2Carrier K₂.n (L_rem.map gImg),
                ∃ r'' : (Fin K₂.n → ℝ) → (Fin K₂.n → ℝ),
                  ContinuousOn r'' (surf2Carrier K₂.n (L_D.map gImg) \ {p''}) ∧
                  Set.MapsTo r'' (surf2Carrier K₂.n (L_D.map gImg) \ {p''})
                    (surf2Carrier K₂.n (L_rem.map gImg) ∩ surf2Carrier K₂.n (L_D.map gImg)) ∧
                  (∀ w'' ∈ surf2Carrier K₂.n (L_rem.map gImg) ∩ surf2Carrier K₂.n (L_D.map gImg),
                    r'' w'' = w'') := by
            intro L_rem L_D ⟨p, ⟨hpD, hpNotRem⟩, r, hContR, hMapsR, hIdR⟩
            rw [(hMapSurf L_rem).2.2.1, (hMapSurf L_D).2.2.1]
            refine ⟨push_π p, ⟨⟨p, hpD, rfl⟩, ?_⟩, fun w'' => push_π (r (pull_π w'')), ?_, ?_, ?_⟩
            · rintro ⟨z, hz, hEq⟩
              have hpz : z = p := by
                calc z = pull_π (push_π z) := (hPullPush z).symm
                  _ = pull_π (push_π p) := congrArg pull_π hEq
                  _ = p := hPullPush p
              exact hpNotRem (hpz ▸ hz)
            · have hMapsDom : Set.MapsTo pull_π
                  ((push_π '' surf2Carrier K₂.n L_D) \ {push_π p})
                  (surf2Carrier K₂.n L_D \ {p}) := by
                rintro _ ⟨⟨z, hz, rfl⟩, hne⟩
                rw [hPullPush z]
                exact ⟨hz, fun hzp => hne (congrArg push_π hzp)⟩
              exact hContPush.comp_continuousOn (hContR.comp hContPull.continuousOn hMapsDom)
            · rintro _ ⟨⟨z, hz, rfl⟩, hne⟩
              have hzp : z ≠ p := fun h => hne (congrArg push_π h)
              rcases hMapsR ⟨hz, hzp⟩ with ⟨hr1, hr2⟩
              change push_π (r (pull_π (push_π z))) ∈ _
              rw [hPullPush z]
              exact ⟨⟨r z, hr1, rfl⟩, ⟨r z, hr2, rfl⟩⟩
            · rintro _ ⟨⟨z₁, hz₁, rfl⟩, ⟨z₂, hz₂, hEq⟩⟩
              have hz12 : z₂ = z₁ := by
                calc z₂ = pull_π (push_π z₂) := (hPullPush z₂).symm
                  _ = pull_π (push_π z₁) := congrArg pull_π hEq
                  _ = z₁ := hPullPush z₁
              subst hz12
              change push_π (r (pull_π (push_π z₂))) = push_π z₂
              rw [hPullPush z₂, hIdR z₂ ⟨hz₁, hz₂⟩]
          refine ⟨fun hNil => hRemNe₂ (List.map_eq_nil_iff.mp hNil),
            (hMapSurf tris_D_neg).2.2.2 hPDneg₂,
            (hMapSurf tris_D_pos).2.2.2 hPDpos₂,
            (hMapSurf tris_A_left).2.2.2 hPAleft₂,
            (hMapSurf tris_A_right).2.2.2 hPAright₂,
            ?_, ?_, ?_,
            hRnegNe₂.image gImg, hRposNe₂.image gImg,
            hDisjImg gImg hgInj hDisjR₂,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
            hI1Ne₂.image gImg, hI2Ne₂.image gImg,
            hDisjImg gImg hgInj hDisjI₂,
            ?_, ?_, ?_, ?_, ?_, ?_,
            hContPush.comp_continuousOn hContGneg₂,
            congrArg push_π hPerGneg₂, ?_, ?_,
            hContPush.comp_continuousOn hContGpos₂,
            congrArg push_π hPerGpos₂, ?_, ?_,
            hRetrTrans tris_rem tris_D_neg hRetrNeg₂,
            hRetrTrans tris_rem tris_D_pos hRetrPos₂⟩
          · have hm := hPermPreDecomp₂.map gImg
            simp only [List.map_append] at hm
            exact hPermPre.trans hm
          · have hm := hPermPostDecomp₂.map gImg
            simp only [List.map_append] at hm
            exact hPermPost.trans hm
          · change Disjoint (surf2Verts K₂.n (tris_D_neg.map gImg))
              (surf2Verts K₂.n (tris_D_pos.map gImg))
            rw [(hMapSurf tris_D_neg).1, (hMapSurf tris_D_pos).1]
            exact hDisjImg π π.injective hDisjVD₂
          · rw [hBiUnionImg R_neg, Finset.card_image_of_injective _ π.injective,
              Finset.card_image_of_injective _ hgInj]
            exact hCardBiRneg₂
          · rw [hBiUnionImg R_pos, Finset.card_image_of_injective _ π.injective,
              Finset.card_image_of_injective _ hgInj]
            exact hCardBiRpos₂
          · rw [hBiUnionImg R_neg, hBiUnionImg R_pos]
            exact hDisjImg π π.injective hDisjBiR₂
          · change surf2Verts K₂.n (tris_rem.map gImg) ∩
                surf2Verts K₂.n (tris_A_left.map gImg ++ tris_A_right.map gImg) =
              Finset.biUnion (R_neg.image gImg ∪ R_pos.image gImg) id
            rw [← List.map_append, (hMapSurf tris_rem).1,
              (hMapSurf (tris_A_left ++ tris_A_right)).1,
              hInterImg π π.injective, ← Finset.image_union, hBiUnionImg, hVRemA₂]
          · change surf2Verts K₂.n (tris_rem.map gImg) ∩
                surf2Verts K₂.n (tris_D_neg.map gImg ++ tris_D_pos.map gImg) =
              Finset.biUnion (R_neg.image gImg ∪ R_pos.image gImg) id
            rw [← List.map_append, (hMapSurf tris_rem).1,
              (hMapSurf (tris_D_neg ++ tris_D_pos)).1,
              hInterImg π π.injective, ← Finset.image_union, hBiUnionImg, hVRemD₂]
          · change surf2Edges K₂.n (tris_rem.map gImg) ∩
                surf2Edges K₂.n (tris_A_left.map gImg ++ tris_A_right.map gImg) =
              R_neg.image gImg ∪ R_pos.image gImg
            rw [← List.map_append, (hMapSurf tris_rem).2.1,
              (hMapSurf (tris_A_left ++ tris_A_right)).2.1,
              hInterImg gImg hgInj, ← Finset.image_union, hERemA₂]
          · change surf2Edges K₂.n (tris_rem.map gImg) ∩
                surf2Edges K₂.n (tris_D_neg.map gImg ++ tris_D_pos.map gImg) =
              R_neg.image gImg ∪ R_pos.image gImg
            rw [← List.map_append, (hMapSurf tris_rem).2.1,
              (hMapSurf (tris_D_neg ++ tris_D_pos)).2.1,
              hInterImg gImg hgInj, ← Finset.image_union, hERemD₂]
          · intro e'' he''
            rcases Finset.mem_image.mp he'' with ⟨e, he, rfl⟩
            change gImg e ∈ surf2Edges K₂.n (tris_D_neg.map gImg)
            rw [(hMapSurf tris_D_neg).2.1]
            exact Finset.mem_image_of_mem gImg (hSubRneg₂ e he)
          · intro e'' he''
            rcases Finset.mem_image.mp he'' with ⟨e, he, rfl⟩
            change gImg e ∈ surf2Edges K₂.n (tris_D_pos.map gImg)
            rw [(hMapSurf tris_D_pos).2.1]
            exact Finset.mem_image_of_mem gImg (hSubRpos₂ e he)
          · rw [hBiUnionImg I₁, hBiUnionImg I₂]
            exact hDisjImg π π.injective hDisjBiI₂
          · rw [hBiUnionImg I₁, Finset.card_image_of_injective _ π.injective,
              Finset.card_image_of_injective _ hgInj]
            exact hCardBiI1₂
          · rw [hBiUnionImg I₂, Finset.card_image_of_injective _ π.injective,
              Finset.card_image_of_injective _ hgInj]
            exact hCardBiI2₂
          · change surf2Verts K₂.n (tris_A_left.map gImg) ∩
                surf2Verts K₂.n (tris_A_right.map gImg) =
              Finset.biUnion (I₁.image gImg ∪ I₂.image gImg) id
            rw [(hMapSurf tris_A_left).1, (hMapSurf tris_A_right).1,
              hInterImg π π.injective, ← Finset.image_union, hBiUnionImg, hVALR₂]
          · change surf2Edges K₂.n (tris_A_left.map gImg) ∩
                surf2Edges K₂.n (tris_A_right.map gImg) =
              I₁.image gImg ∪ I₂.image gImg
            rw [(hMapSurf tris_A_left).2.1, (hMapSurf tris_A_right).2.1,
              hInterImg gImg hgInj, ← Finset.image_union, hEALR₂]
          · dsimp only [tris_A_left'', tris_A_right'']
            rw [Finset.disjoint_left]
            intro x hxL hxR
            rcases List.mem_map.mp (List.mem_toFinset.mp hxL) with ⟨a, ha, rfl⟩
            rcases List.mem_map.mp (List.mem_toFinset.mp hxR) with ⟨b, hb, hab⟩
            exact Finset.disjoint_left.mp hDisjALRFin₂
              (List.mem_toFinset.mpr ha) (hgInj hab ▸ List.mem_toFinset.mpr hb)
          · intro t ht
            rcases hMapsGneg₂ ht with ⟨hm1, hm2⟩
            change push_π (γ_neg t) ∈
              surf2Carrier K₂.n (tris_rem.map gImg) ∩ surf2Carrier K₂.n (tris_D_neg.map gImg)
            rw [(hMapSurf tris_rem).2.2.1, (hMapSurf tris_D_neg).2.2.1]
            exact ⟨⟨γ_neg t, hm1, rfl⟩, ⟨γ_neg t, hm2, rfl⟩⟩
          · change ¬ IsZHNullhomotopicLoopIn (surf2Carrier K₂.n (tris_rem.map gImg)) (push_π ∘ γ_neg)
            rw [(hMapSurf tris_rem).2.2.1, hNullSpec]
            exact hEssGneg₂
          · intro t ht
            rcases hMapsGpos₂ ht with ⟨hm1, hm2⟩
            change push_π (γ_pos t) ∈
              surf2Carrier K₂.n (tris_rem.map gImg) ∩ surf2Carrier K₂.n (tris_D_pos.map gImg)
            rw [(hMapSurf tris_rem).2.2.1, (hMapSurf tris_D_pos).2.2.1]
            exact ⟨⟨γ_pos t, hm1, rfl⟩, ⟨γ_pos t, hm2, rfl⟩⟩
          · change ¬ IsZHNullhomotopicLoopIn (surf2Carrier K₂.n (tris_rem.map gImg)) (push_π ∘ γ_pos)
            rw [(hMapSurf tris_rem).2.2.1, hNullSpec]
            exact hEssGpos₂
  intro W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ C_star σ₁ W₁ K₂ ι_K₂ f_minus_K₂ X₀₂ σ_side₂ W_loop₂
    ι_ref₂ X₀_ref₂ C_star_ref₂ _hState₁ hState₂ _hCompat hDec₂ hCardEq hFreeBound
  let V_byst : Finset (Fin K₂.n) := Finset.biUnion ((fc1SurfComps K₂ X₀_ref₂).erase C_star_ref₂) id
  have hCompSub : ∀ (X C : Finset (Fin K₂.n)), C ∈ fc1SurfComps K₂ X → C ⊆ X := by
    intro X C hC x hx
    rcases Finset.mem_image.mp hC with ⟨v, _, rfl⟩
    unfold fc1CompVerts at hx
    exact ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hx).1
  have hVbyst_sub : V_byst ⊆ X₀₂ ∩ X₀_ref₂ := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, hBystPerm₂, _, _, _⟩ := hDec₂
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨C_r, hCr_er, hxC⟩
    rcases Finset.mem_erase.mp hCr_er with ⟨hCr_ne, hCr_mem⟩
    exact Finset.mem_inter.mpr
      ⟨hCompSub X₀₂ C_r (hBystPerm₂ C_r hCr_mem hCr_ne).1 hxC,
       hCompSub X₀_ref₂ C_r hCr_mem hxC⟩
  obtain ⟨π, hFixInter, hFilterEq⟩ :=
    hS1 K₂.n X₀₂ X₀_ref₂ V_byst hCardEq hVbyst_sub hFreeBound
  refine ⟨fc1spgrPermMan K₂ π,
    ι_K₂.comp (fc1spgrPullLin π),
    f_minus_K₂.image π,
    X₀₂.image π,
    fun u => σ_side₂ (π.symm u),
    W_loop₂.map π,
    ι_ref₂.comp (fc1spgrPullLin π),
    hS3 W₁₁ t₀ K₂ ι_K₂ f_minus_K₂ X₀₂ σ_side₂ W_loop₂ π hState₂,
    hS4 K₁ X₀₁ C_star K₂ X₀₂ ι_ref₂ X₀_ref₂ C_star_ref₂ π hDec₂
      (fun v hv => hFixInter v (hVbyst_sub hv)) hFilterEq⟩


theorem fc1sa_stellar_equalize_and_pigeonhole_relabel : ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (K₁ : ZHCombMan3)
      (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus₁ : Finset (Fin K₁.n))
      (X₀₁ C_star : Finset (Fin K₁.n))
      (σ₁ : Fin K₁.n → ℤ)
      (W₁ : List (Fin K₁.n))
      (K' : ZHCombMan3)
      (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus_K' : Finset (Fin K'.n))
      (X₀' : Finset (Fin K'.n))
      (σ_side' : Fin K'.n → ℤ)
      (W_loop' : List (Fin K'.n))
      (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ)),
      IsFC1SliceState W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁ →
      IsFC1SliceState W₁₁ t₀ K' ι_K' f_minus_K' X₀' σ_side' W_loop' →
      (∀ w : Fin K'.n → ℝ, ι_K' w = ι₁ (ι_ref w)) →
      FC1SASurgeredDecompPermSpec K₁ X₀₁ C_star K' X₀' ι_ref →
      ∃ (K'' : ZHCombMan3)
        (ι_K'' : (Fin K''.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (f_minus_K'' : Finset (Fin K''.n))
        (X₀'' : Finset (Fin K''.n))
        (σ_side'' : Fin K''.n → ℤ)
        (W_loop'' : List (Fin K''.n))
        (ι_ref'' : (Fin K''.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ)),
        IsFC1SliceState W₁₁ t₀ K'' ι_K'' f_minus_K'' X₀'' σ_side'' W_loop'' ∧
        FC1SSurgeredSurfaceDecomp K₁ X₀₁ C_star K'' X₀'' ι_ref'' :=
by
  intro W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ C_star σ₁ W₁
    K' ι_K' f_minus_K' X₀' σ_side' W_loop' ι_ref
    hState₁ hState' hFac' hPermSpec
  have hShellSpec : FC1SPGStellarShellSpec := fc1spg_interior_face_stellar_shell
  obtain ⟨K₁', ι_K₁', f_minus_K₁', X₀₁', σ_side₁', W_loop₁', ι_ref₁',
      X₀_ref₁', C_star_ref₁', hSt₁', hFac₁', hDec₁', hCardEq₁'⟩ :=
    fc1spg_equalize_surface_cardinalities hShellSpec W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ C_star σ₁ W₁
      K' ι_K' f_minus_K' X₀' σ_side' W_loop' ι_ref
      hState₁ hState' hFac' hPermSpec
  let V_byst₁' : Finset (Fin K₁'.n) :=
    Finset.biUnion ((fc1SurfComps K₁' X₀_ref₁').erase C_star_ref₁') id
  let M : ℕ :=
    (X₀₁' \ X₀_ref₁').card * (((V_byst₁'.powersetCard 3).card).factorial + 1)
  obtain ⟨K₂, ι_K₂, f_minus_K₂, X₀₂, σ_side₂, W_loop₂, ι_ref₂,
      X₀_ref₂, C_star_ref₂, hSt₂, hFac₂, hDec₂,
      hC1, hC2, hDiffEq, hBystEq, hPadLe⟩ :=
    fc1spg_nonsurface_vertex_padding hShellSpec W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ C_star σ₁ W₁
      K₁' ι_K₁' f_minus_K₁' X₀₁' σ_side₁' W_loop₁' ι_ref₁' X₀_ref₁' C_star_ref₁' M
      hState₁ hSt₁' hFac₁' hDec₁'
  have hCardEq₂ : X₀₂.card = X₀_ref₂.card :=
    hC1.trans (hCardEq₁'.trans hC2.symm)
  let V_byst₂ : Finset (Fin K₂.n) :=
    Finset.biUnion ((fc1SurfComps K₂ X₀_ref₂).erase C_star_ref₂) id
  have hPowCardEq : (V_byst₂.powersetCard 3).card = (V_byst₁'.powersetCard 3).card := by
    rw [Finset.card_powersetCard, Finset.card_powersetCard]
    exact congrArg (fun k => Nat.choose k 3) hBystEq
  have hPadLe₂ :
      (X₀₂ \ X₀_ref₂).card * (((V_byst₂.powersetCard 3).card).factorial + 1) ≤
        (Finset.univ \ (X₀₂ ∪ X₀_ref₂)).card := by
    dsimp only [M, V_byst₁', V_byst₂] at hPadLe hPowCardEq ⊢
    rw [hDiffEq, hPowCardEq]
    exact hPadLe
  exact fc1spg_pigeonhole_relabel_to_strict_decomp W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ C_star σ₁ W₁
    K₂ ι_K₂ f_minus_K₂ X₀₂ σ_side₂ W_loop₂ ι_ref₂ X₀_ref₂ C_star_ref₂
    hState₁ hSt₂ hFac₂ hDec₂ hCardEq₂ hPadLe₂


theorem fc1s_arrangement_one_sided_2handle_surgery : (∀ K : ZHCombMan3, IsZHOrientablePLMan3 K ↔ IsFC1CombMan3 K) →
    (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
    ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (K₁ : ZHCombMan3)
      (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus₁ : Finset (Fin K₁.n))
      (X₀₁ : Finset (Fin K₁.n))
      (σ₁ : Fin K₁.n → ℤ)
      (W₁ : List (Fin K₁.n))
      (C_star : Finset (Fin K₁.n))
      (ε_star : ℤ)
      (α₁ η_col δ_sep : ℝ)
      (E_safe : R3 → (Fin K₁.n → ℝ))
      (cells_E : List PolyCell3)
      (t_of_cell : PolyCell3 → (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n)),
      IsZHOrientablePLMan3 W₁₁ →
      W₁₁.bdryCarrier = ∅ →
      t₀ ∈ W₁₁.tets →
      IsFC1SliceState W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁ →
      FC1SBdryStarIsolated W₁₁ t₀ K₁ ι₁ →
      FC1SSafe2HandleSpec W₁₁ t₀ K₁ ι₁ X₀₁ σ₁ C_star ε_star
        α₁ η_col δ_sep E_safe cells_E t_of_cell →
      ∃ (K' : ZHCombMan3)
        (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
        (f_minus_K' : Finset (Fin K'.n))
        (X₀' : Finset (Fin K'.n))
        (σ_side' : Fin K'.n → ℤ)
        (W_loop' : List (Fin K'.n))
        (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ)),
        IsFC1SliceState W₁₁ t₀ K' ι_K' f_minus_K' X₀' σ_side' W_loop' ∧
        FC1SSurgeredSurfaceDecomp K₁ X₀₁ C_star K' X₀' ι_ref :=
by
  intro hEquiv hArr W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁ C_star ε_star α₁ η_col δ_sep
    E_safe cells_E t_of_cell hMan_W11 hBdry_W11 ht0 hState₁ hIso₁ hSafe
  have hDiskParam : CombDisk2SquareParamProp := comb_disk2_square_pl_param
  obtain ⟨δ_surg, hδ_surg, hCoreAll⟩ :=
    fc1sa_one_sided_surgery_surface_and_signs hArr W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁
      C_star ε_star α₁ η_col δ_sep E_safe cells_E t_of_cell
      hMan_W11 hBdry_W11 ht0 hState₁ hIso₁ hSafe
  obtain ⟨δ_fine, hδ_fine_pos, hδ_fine_le, hPermAll⟩ :=
    fc1sa_surgered_surface_patch_decomposition_perm hArr W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁
      C_star ε_star α₁ η_col δ_sep E_safe cells_E t_of_cell δ_surg
      hState₁ hSafe hδ_surg
  have hShell₁ : IsFC1iManifoldShell W₁₁ t₀ K₁ ι₁ f_minus₁ := by
    rcases hState₁ with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  obtain ⟨M_grid, ℒ, K', ι_K', f_minus_K', ι_ref, hArrFine⟩ :=
    fc1sa_bdry_preserving_arr_refinement_man3 hDiskParam hEquiv hArr W₁₁ t₀ K₁ ι₁ f_minus₁
      δ_fine (fc1saHandleFuncs E_safe cells_E t_of_cell)
      hMan_W11 hBdry_W11 ht0 hShell₁ hIso₁ hδ_fine_pos
  have hArrSurg : FC1SABdryPreservingArrSpec W₁₁ t₀ K₁ ι₁ f_minus₁ δ_surg
      (fc1saHandleFuncs E_safe cells_E t_of_cell) M_grid ℒ K' ι_K' f_minus_K' ι_ref := by
    rcases hArrFine with
      ⟨ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14⟩
    refine ⟨ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ?_, ?_, ha14⟩
    · intro t ht
      obtain ⟨hGrid, emb_t, hInjEmb, hPosEmb, hLocEmb, hOpenEmb⟩ := ha12 t ht
      refine ⟨hGrid, emb_t, hInjEmb, hPosEmb, ?_, hOpenEmb⟩
      intro s_loc hs_loc
      obtain ⟨hTetMem, hDistFine⟩ := hLocEmb s_loc hs_loc
      exact ⟨hTetMem, fun u hu v hv => lt_of_lt_of_le (hDistFine u hu v hv) hδ_fine_le⟩
    · intro t' ht' hNotSub
      obtain ⟨hDistFine, hIntEx⟩ := ha13 t' ht' hNotSub
      exact ⟨fun u hu v hv => lt_of_lt_of_le (hDistFine u hu v hv) hδ_fine_le, hIntEx⟩
  have hCore : FC1SASurgeryCoreSpec W₁₁ t₀ K₁ X₀₁ σ₁ ε_star η_col E_safe K' ι_K' ι_ref :=
    hCoreAll M_grid ℒ K' ι_K' f_minus_K' ι_ref hArrSurg
  obtain ⟨W_loop', hLenW, hEdgesW, hCrossW⟩ :=
    fc1sa_zmod2_cocycle_and_walk_rerouting W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁
      C_star ε_star α₁ η_col δ_sep E_safe cells_E t_of_cell
      δ_surg M_grid ℒ K' ι_K' f_minus_K' ι_ref
      hState₁ hSafe hArrSurg hCore
  have hPermSpec : FC1SASurgeredDecompPermSpec K₁ X₀₁ C_star K'
      (fc1saX0Prime K₁ X₀₁ E_safe K' ι_ref) ι_ref :=
    hPermAll M_grid ℒ K' ι_K' f_minus_K' ι_ref hArrFine hCore
  have hState' : IsFC1SliceState W₁₁ t₀ K' ι_K' f_minus_K'
      (fc1saX0Prime K₁ X₀₁ E_safe K' ι_ref)
      (fc1saSigmaPrime K₁ X₀₁ σ₁ ε_star η_col E_safe K' ι_ref) W_loop' := by
    rcases hArrFine.1 with ⟨hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9⟩
    rcases hCore with ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, _⟩
    exact ⟨hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9,
      hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9,
      hLenW, hEdgesW, hCrossW⟩
  exact fc1sa_stellar_equalize_and_pigeonhole_relabel W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ C_star σ₁ W₁
    K' ι_K' f_minus_K'
    (fc1saX0Prime K₁ X₀₁ E_safe K' ι_ref)
    (fc1saSigmaPrime K₁ X₀₁ σ₁ ε_star η_col E_safe K' ι_ref)
    W_loop' ι_ref
    hState₁ hState' hArrFine.2.2.2.2.1 hPermSpec


theorem fc1ed_contractible_patch_euler_one : ∀ (N : ℕ) (tris : List (Finset (Fin N))),
      IsFC1SContractiblePatch N tris →
      fc1edSurfChi N tris = 1 :=
by
  intro N tris hPatch
  rcases hPatch with ⟨hNe, hNodup, hCard3, hEdgeMult, hBdryNe, hSkelConn, hDualConn,
    φ, ψ, hCont_φ, hCont_ψ, hMaps_φ, hMaps_ψ, hLeft_ψφ, _hRight_φψ⟩
  have hZ2_self : ∀ x : ZMod 2, x + x = 0 := CharTwo.add_self_eq_zero
  have hZ2_sub : ∀ x y : ZMod 2, x - y = x + y := CharTwo.sub_eq_add
  have hZ2_eq_of_add : ∀ x y : ZMod 2, x + y = 0 → x = y :=
    fun _ _ h => CharTwo.add_eq_zero.mp h
  have hZ2_alg1 : ∀ r c e : ZMod 2, (r + (c + e)) + (r + c) = e := by decide
  have hZ2_alg2 : ∀ r e : ZMod 2, (r + e) + r = e := by decide
  have hZ2_alg3 : ∀ p11 p10 p01 p00 : ZMod 2,
      p11 + p01 = (p01 + p00) + (p10 + p00) + (p11 + p10) := by decide
  have hZ2_alg4 : ∀ x y z : ZMod 2, x + z = (y + z) + (x + y) := by decide
  have hZ2_alg5 : ∀ g_next g_cur e_next e_cur e_u : ZMod 2,
      (g_next + e_next) + (e_u + (e_cur + (g_next + g_cur) + e_next)) =
        (g_cur + e_cur) + e_u := by decide
  have hZ2_alg6 : ∀ pv euv : ZMod 2, euv = pv + (pv + euv) := by decide

  
  
  
  have hH1 : HasTrivialSurf2ZMod2H1 N tris := by
    intro ε hDiag hSymm hTri
    have hChain3 : ∀ f ∈ tris, ∀ x ∈ f, ∀ y ∈ f, ∀ z ∈ f, ε x z = ε x y + ε y z := by
      intro f hf x hx y hy z hz
      exact (hZ2_eq_of_add (ε x y + ε y z) (ε x z) (hTri f hf x hx y hy z hz)).symm
    have hChain4 : ∀ f ∈ tris, ∀ x ∈ f, ∀ y ∈ f, ∀ z ∈ f, ∀ w ∈ f,
        ε x w = ε x y + ε y z + ε z w := by
      intro f hf x hx y hy z hz w hw
      rw [hChain3 f hf x hx y hy w hw, hChain3 f hf y hy z hz w hw, add_assoc]
    obtain ⟨f_init, hf_init⟩ : ∃ f, f ∈ tris := List.exists_mem_of_ne_nil tris hNe
    have hf_init_pos : 0 < f_init.card := by rw [hCard3 f_init hf_init]; omega
    obtain ⟨v₀, _⟩ := Finset.card_pos.mp hf_init_pos
    have hSqEq : closedSquare2 1 = Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
      ext ⟨x, y⟩
      simp only [closedSquare2, Set.mem_setOf_eq, Set.mem_prod, Set.mem_Icc, abs_le]
    have hCompSq : IsCompact (closedSquare2 1) := by
      rw [hSqEq]
      exact isCompact_Icc.prod isCompact_Icc
    obtain ⟨δ₁, hδ₁_pos, hδ₁_spec⟩ :=
      Metric.uniformContinuousOn_iff.mp
        (hCompSq.uniformContinuousOn_of_continuous hCont_ψ) (1 / 12 : ℝ) (by norm_num)
    let M : ℕ := Nat.ceil (4 / δ₁) + 1
    have hM_ge1 : 1 ≤ M := by omega
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    have h4M_lt_δ₁ : 4 / (M : ℝ) < δ₁ := by
      have hceil : 4 / δ₁ ≤ (Nat.ceil (4 / δ₁) : ℝ) := Nat.le_ceil (4 / δ₁)
      have hltM : 4 / δ₁ < (M : ℝ) := by
        have hsucc : ((Nat.ceil (4 / δ₁) : ℕ) : ℝ) < (M : ℝ) := by
          exact_mod_cast Nat.lt_succ_self (Nat.ceil (4 / δ₁))
        linarith
      rw [div_lt_iff₀ hM_pos]
      rw [div_lt_iff₀ hδ₁_pos] at hltM
      linarith
    let g1 : ℕ → ℝ := fun a => -1 + 2 * (a : ℝ) / (M : ℝ)
    let g : ℕ × ℕ → ℝ × ℝ := fun p => (g1 p.1, g1 p.2)
    have hg1_abs : ∀ a : ℕ, a ≤ M → |g1 a| ≤ 1 := by
      intro a ha
      have ha_le : (a : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr ha
      have hdiv_nonneg : 0 ≤ 2 * (a : ℝ) / (M : ℝ) := by positivity
      have hdiv_le2 : 2 * (a : ℝ) / (M : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hM_pos]; linarith
      dsimp only [g1]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hg_mem : ∀ a b : ℕ, a ≤ M → b ≤ M → g (a, b) ∈ closedSquare2 1 :=
      fun a b ha hb => ⟨hg1_abs a ha, hg1_abs b hb⟩
    have hExistsHeavy : ∀ w ∈ surf2Carrier N tris, ∃ u : Fin N, (1 / 3 : ℝ) ≤ w u := by
      rintro w ⟨f, hf_mem, _, hw_sum, hw_supp⟩
      by_contra h_none
      push_neg at h_none
      have hf_card : f.card = 3 := hCard3 f hf_mem
      have hf_ne : f.Nonempty := Finset.card_pos.mp (by omega)
      have hsum_f : (∑ i ∈ f, w i) = 1 := by
        rw [Finset.sum_subset (Finset.subset_univ f) (fun i _ hi => hw_supp i hi)]
        exact hw_sum
      have hsum_lt : (∑ i ∈ f, w i) < ∑ _i ∈ f, (1 / 3 : ℝ) :=
        Finset.sum_lt_sum_of_nonempty hf_ne (fun i _ => h_none i)
      have hsum_const : (∑ _i ∈ f, (1 / 3 : ℝ)) = 1 := by
        rw [Finset.sum_const, hf_card]; norm_num
      linarith
    let ν : ℕ × ℕ → Fin N := fun p =>
      if hp : p.1 ≤ M ∧ p.2 ≤ M then
        Classical.choose (hExistsHeavy (ψ (g p)) (hMaps_ψ (hg_mem p.1 p.2 hp.1 hp.2)))
      else v₀
    have hν_heavy : ∀ a b : ℕ, a ≤ M → b ≤ M → (1 / 3 : ℝ) ≤ ψ (g (a, b)) (ν (a, b)) := by
      intro a b ha hb
      have hp : (a, b).1 ≤ M ∧ (a, b).2 ≤ M := ⟨ha, hb⟩
      dsimp only [ν]
      rw [dif_pos hp]
      exact Classical.choose_spec (hExistsHeavy (ψ (g (a, b))) (hMaps_ψ (hg_mem a b ha hb)))
    have hNearMem : ∀ (a₀ b₀ : ℕ) (f₀ : Finset (Fin N)) (p : ℝ × ℝ) (x : Fin N),
        a₀ ≤ M → b₀ ≤ M →
        ψ (g (a₀, b₀)) ∈ simplexCarrier N f₀ →
        p ∈ closedSquare2 1 →
        dist (g (a₀, b₀)) p < δ₁ →
        (1 / 3 : ℝ) ≤ ψ p x →
        x ∈ f₀ := by
      intro a₀ b₀ f₀ p x ha₀ hb₀ hz₀ hp hdist hpx
      have hdist_ψ : dist (ψ (g (a₀, b₀))) (ψ p) < 1 / 12 :=
        hδ₁_spec (g (a₀, b₀)) (hg_mem a₀ b₀ ha₀ hb₀) p hp hdist
      have hcoord : |ψ (g (a₀, b₀)) x - ψ p x| < 1 / 12 := by
        rw [← Real.dist_eq]
        exact lt_of_le_of_lt (dist_le_pi_dist (ψ (g (a₀, b₀))) (ψ p) x) hdist_ψ
      have hz_pos : 0 < ψ (g (a₀, b₀)) x := by
        linarith [(abs_lt.mp hcoord).1]
      by_contra hx_not
      have hz_zero : ψ (g (a₀, b₀)) x = 0 := hz₀.2.2 x hx_not
      linarith
    have hg1_nbr : ∀ a₀ a₁ : ℕ, a₀ ≤ a₁ + 1 → a₁ ≤ a₀ + 1 →
        dist (g1 a₀) (g1 a₁) ≤ 2 / (M : ℝ) := by
      intro a₀ a₁ h01 h10
      rw [Real.dist_eq]
      have hdiff : g1 a₀ - g1 a₁ = 2 * ((a₀ : ℝ) - (a₁ : ℝ)) / (M : ℝ) := by
        dsimp only [g1]; ring
      rw [hdiff, abs_div, abs_of_pos hM_pos]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hM_pos)
      have ha01 : (a₀ : ℝ) ≤ (a₁ : ℝ) + 1 := by exact_mod_cast h01
      have ha10 : (a₁ : ℝ) ≤ (a₀ : ℝ) + 1 := by exact_mod_cast h10
      rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]
      have habs : |(a₀ : ℝ) - (a₁ : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    have hg_nbr_dist : ∀ a₀ b₀ a₁ b₁ : ℕ,
        a₀ ≤ a₁ + 1 → a₁ ≤ a₀ + 1 → b₀ ≤ b₁ + 1 → b₁ ≤ b₀ + 1 →
        dist (g (a₀, b₀)) (g (a₁, b₁)) < δ₁ := by
      intro a₀ b₀ a₁ b₁ ha01 ha10 hb01 hb10
      have hle : dist (g (a₀, b₀)) (g (a₁, b₁)) ≤ 2 / (M : ℝ) := by
        rw [Prod.dist_eq]
        exact max_le (hg1_nbr a₀ a₁ ha01 ha10) (hg1_nbr b₀ b₁ hb01 hb10)
      have h2lt4 : 2 / (M : ℝ) < 4 / (M : ℝ) := by
        rw [div_lt_div_iff_of_pos_right hM_pos]; norm_num
      exact lt_of_le_of_lt hle (lt_trans h2lt4 h4M_lt_δ₁)

    let Φ_grid : ℕ → ℕ → ZMod 2 := fun a b =>
      (∑ i ∈ Finset.range a, ε (ν (i, 0)) (ν (i + 1, 0))) +
      (∑ j ∈ Finset.range b, ε (ν (a, j)) (ν (a, j + 1)))
    have hVertSucc : ∀ a b : ℕ, Φ_grid a (b + 1) + Φ_grid a b = ε (ν (a, b)) (ν (a, b + 1)) := by
      intro a b
      dsimp only [Φ_grid]
      rw [Finset.sum_range_succ]
      exact hZ2_alg1 _ _ _
    have hVertNbr : ∀ a b₀ b₁ : ℕ, b₀ ≤ b₁ + 1 → b₁ ≤ b₀ + 1 →
        Φ_grid a b₁ + Φ_grid a b₀ = ε (ν (a, b₀)) (ν (a, b₁)) := by
      intro a b₀ b₁ h01 h10
      have hcases : b₁ = b₀ ∨ b₁ = b₀ + 1 ∨ b₀ = b₁ + 1 := by omega
      rcases hcases with rfl | rfl | rfl
      · rw [hZ2_self, hDiag]
      · exact hVertSucc a b₀
      · rw [add_comm, hVertSucc a b₁, hSymm]
    have hHorizSucc : ∀ b : ℕ, b ≤ M → ∀ a : ℕ, a + 1 ≤ M →
        Φ_grid (a + 1) b + Φ_grid a b = ε (ν (a, b)) (ν (a + 1, b)) := by
      intro b
      induction b with
      | zero =>
        intro _ a _
        simp only [Φ_grid, Finset.sum_range_zero, add_zero, Finset.sum_range_succ]
        exact hZ2_alg2 _ _
      | succ b ih =>
        intro hb1 a ha1
        have hb : b ≤ M := by omega
        have ha : a ≤ M := by omega
        have h_ih : Φ_grid (a + 1) b + Φ_grid a b = ε (ν (a, b)) (ν (a + 1, b)) := ih hb a ha1
        obtain ⟨f₀, hf₀_mem, hz₀⟩ := hMaps_ψ (hg_mem a b ha hb)
        have h_v00 : ν (a, b) ∈ f₀ :=
          hNearMem a b f₀ (g (a, b)) (ν (a, b)) ha hb hz₀
            (hg_mem a b ha hb) (by rw [dist_self]; exact hδ₁_pos) (hν_heavy a b ha hb)
        have h_v10 : ν (a + 1, b) ∈ f₀ :=
          hNearMem a b f₀ (g (a + 1, b)) (ν (a + 1, b)) ha hb hz₀
            (hg_mem (a + 1) b ha1 hb)
            (hg_nbr_dist a b (a + 1) b (by omega) (by omega) (by omega) (by omega))
            (hν_heavy (a + 1) b ha1 hb)
        have h_v01 : ν (a, b + 1) ∈ f₀ :=
          hNearMem a b f₀ (g (a, b + 1)) (ν (a, b + 1)) ha hb hz₀
            (hg_mem a (b + 1) ha hb1)
            (hg_nbr_dist a b a (b + 1) (by omega) (by omega) (by omega) (by omega))
            (hν_heavy a (b + 1) ha hb1)
        have h_v11 : ν (a + 1, b + 1) ∈ f₀ :=
          hNearMem a b f₀ (g (a + 1, b + 1)) (ν (a + 1, b + 1)) ha hb hz₀
            (hg_mem (a + 1) (b + 1) ha1 hb1)
            (hg_nbr_dist a b (a + 1) (b + 1) (by omega) (by omega) (by omega) (by omega))
            (hν_heavy (a + 1) (b + 1) ha1 hb1)
        have h4 := hChain4 f₀ hf₀_mem _ h_v01 _ h_v00 _ h_v10 _ h_v11
        rw [hSymm (ν (a, b + 1)) (ν (a, b)), ← h_ih, ← hVertSucc a b, ← hVertSucc (a + 1) b] at h4
        rw [h4]
        exact hZ2_alg3 _ _ _ _
    have hGridStep : ∀ a₀ b₀ a₁ b₁ : ℕ,
        a₀ ≤ M → b₀ ≤ M → a₁ ≤ M → b₁ ≤ M →
        a₀ ≤ a₁ + 1 → a₁ ≤ a₀ + 1 → b₀ ≤ b₁ + 1 → b₁ ≤ b₀ + 1 →
        Φ_grid a₁ b₁ + Φ_grid a₀ b₀ = ε (ν (a₀, b₀)) (ν (a₁, b₁)) := by
      intro a₀ b₀ a₁ b₁ ha₀ hb₀ ha₁ hb₁ ha01 ha10 hb01 hb10
      have hH : Φ_grid a₁ b₀ + Φ_grid a₀ b₀ = ε (ν (a₀, b₀)) (ν (a₁, b₀)) := by
        have hcases : a₁ = a₀ ∨ a₁ = a₀ + 1 ∨ a₀ = a₁ + 1 := by omega
        rcases hcases with rfl | rfl | rfl
        · rw [hZ2_self, hDiag]
        · exact hHorizSucc b₀ hb₀ a₀ ha₁
        · rw [add_comm, hHorizSucc b₀ hb₀ a₁ ha₀, hSymm]
      have hV : Φ_grid a₁ b₁ + Φ_grid a₁ b₀ = ε (ν (a₁, b₀)) (ν (a₁, b₁)) :=
        hVertNbr a₁ b₀ b₁ hb01 hb10
      obtain ⟨f₀, hf₀_mem, hz₀⟩ := hMaps_ψ (hg_mem a₀ b₀ ha₀ hb₀)
      have hv_a0b0 : ν (a₀, b₀) ∈ f₀ :=
        hNearMem a₀ b₀ f₀ (g (a₀, b₀)) (ν (a₀, b₀)) ha₀ hb₀ hz₀
          (hg_mem a₀ b₀ ha₀ hb₀) (by rw [dist_self]; exact hδ₁_pos) (hν_heavy a₀ b₀ ha₀ hb₀)
      have hv_a1b0 : ν (a₁, b₀) ∈ f₀ :=
        hNearMem a₀ b₀ f₀ (g (a₁, b₀)) (ν (a₁, b₀)) ha₀ hb₀ hz₀
          (hg_mem a₁ b₀ ha₁ hb₀)
          (hg_nbr_dist a₀ b₀ a₁ b₀ ha01 ha10 (by omega) (by omega))
          (hν_heavy a₁ b₀ ha₁ hb₀)
      have hv_a1b1 : ν (a₁, b₁) ∈ f₀ :=
        hNearMem a₀ b₀ f₀ (g (a₁, b₁)) (ν (a₁, b₁)) ha₀ hb₀ hz₀
          (hg_mem a₁ b₁ ha₁ hb₁)
          (hg_nbr_dist a₀ b₀ a₁ b₁ ha01 ha10 hb01 hb10)
          (hν_heavy a₁ b₁ ha₁ hb₁)
      have h3 := hChain3 f₀ hf₀_mem _ hv_a0b0 _ hv_a1b0 _ hv_a1b1
      rw [h3, ← hH, ← hV]
      exact hZ2_alg4 _ _ _

    let snap1 : ℝ → ℕ := fun t => min M (Int.floor ((M : ℝ) * (t + 1) / 2 + 1 / 2)).toNat
    let snap : ℝ × ℝ → ℕ × ℕ := fun p => (snap1 p.1, snap1 p.2)
    have hsnap1_le : ∀ t : ℝ, snap1 t ≤ M := fun _ => Nat.min_le_left _ _
    have hsnap1_dist : ∀ t : ℝ, |t| ≤ 1 → dist (g1 (snap1 t)) t ≤ 1 / (M : ℝ) := by
      intro t ht
      rcases abs_le.mp ht with ⟨ht_lo, ht_hi⟩
      let x : ℝ := (M : ℝ) * (t + 1) / 2
      have hx_lo : 0 ≤ x := by
        dsimp only [x]
        have ht1_lo : 0 ≤ t + 1 := by linarith
        positivity
      have hx_hi : x ≤ (M : ℝ) := by
        dsimp only [x]
        have h1 : t + 1 ≤ 2 := by linarith
        nlinarith
      let kz : ℤ := Int.floor (x + 1 / 2)
      have hkz_nonneg : 0 ≤ kz := Int.floor_nonneg.mpr (by linarith)
      have hkz_le_real : (kz : ℝ) ≤ x + 1 / 2 := Int.floor_le (x + 1 / 2)
      have hkz_gt_real : x + 1 / 2 < (kz : ℝ) + 1 := Int.lt_floor_add_one (x + 1 / 2)
      have hkz_lt_M1 : kz < (M : ℤ) + 1 := by
        have h_cast : (kz : ℝ) < (((M : ℤ) + 1 : ℤ) : ℝ) := by
          push_cast; linarith
        exact Int.cast_lt.mp h_cast
      have hkz_toNat_int : ((kz.toNat : ℕ) : ℤ) = kz := Int.toNat_of_nonneg hkz_nonneg
      have hkz_toNat_le : kz.toNat ≤ M := by omega
      have hsnap_eq : snap1 t = kz.toNat := by
        dsimp only [snap1, kz, x]
        exact Nat.min_eq_right hkz_toNat_le
      have hsnap_real : ((snap1 t : ℕ) : ℝ) = (kz : ℝ) := by
        rw [hsnap_eq]
        exact_mod_cast hkz_toNat_int
      have hdiff_eq : g1 (snap1 t) - t = 2 * ((kz : ℝ) - x) / (M : ℝ) := by
        dsimp only [g1, x]
        rw [hsnap_real]
        field_simp [ne_of_gt hM_pos]
        ring
      rw [Real.dist_eq, hdiff_eq, abs_div, abs_of_pos hM_pos]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hM_pos)
      rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]
      have habs : |(kz : ℝ) - x| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    have hsnap_dist : ∀ p ∈ closedSquare2 1, dist (g (snap p)) p ≤ 1 / (M : ℝ) := by
      intro p hp
      rw [Prod.dist_eq]
      exact max_le (hsnap1_dist p.1 hp.1) (hsnap1_dist p.2 hp.2)
    have hg1_lt4_nbr : ∀ a a' : ℕ, dist (g1 a) (g1 a') < 4 / (M : ℝ) →
        a ≤ a' + 1 ∧ a' ≤ a + 1 := by
      intro a a' hlt
      rw [Real.dist_eq] at hlt
      have hdiff : g1 a - g1 a' = 2 * ((a : ℝ) - (a' : ℝ)) / (M : ℝ) := by
        dsimp only [g1]; ring
      rw [hdiff, abs_div, abs_of_pos hM_pos, div_lt_div_iff_of_pos_right hM_pos,
        abs_mul, show |(2 : ℝ)| = 2 by norm_num] at hlt
      have habs : |(a : ℝ) - (a' : ℝ)| < 2 := by linarith
      rcases abs_lt.mp habs with ⟨hlo, hhi⟩
      by_contra hbad
      have hbad2 : a' + 2 ≤ a ∨ a + 2 ≤ a' := by omega
      rcases hbad2 with h1 | h2
      · have h1r : (a' : ℝ) + 2 ≤ (a : ℝ) := by exact_mod_cast h1
        linarith
      · have h2r : (a : ℝ) + 2 ≤ (a' : ℝ) := by exact_mod_cast h2
        linarith

    let eReal : Fin N → (Fin N → ℝ) := fun u i => if i = u then 1 else 0
    have heReal_sum : ∀ u : Fin N, (∑ i : Fin N, eReal u i) = 1 := by
      intro u
      simp [eReal]
    let φ_pot : Fin N → ZMod 2 := fun u =>
      let s := snap (φ (eReal u))
      Φ_grid s.1 s.2 + ε (ν s) u
    refine ⟨φ_pot, ?_⟩
    intro f_star hf_star u hu v hv
    by_cases huv : u = v
    · subst huv
      rw [hDiag u, sub_self]
    · let γ : ℝ → (Fin N → ℝ) := fun t i => (1 - t) * eReal u i + t * eReal v i
      have hγ_0 : γ 0 = eReal u := by ext i; simp [γ]
      have hγ_1 : γ 1 = eReal v := by ext i; simp [γ]
      have hγ_simpl : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ simplexCarrier N f_star := by
        intro t ht
        refine ⟨?_, ?_, ?_⟩
        · intro i
          have h1 : 0 ≤ 1 - t := by linarith [ht.2]
          have h2 : 0 ≤ t := ht.1
          have heu : 0 ≤ eReal u i := by dsimp only [eReal]; split_ifs <;> norm_num
          have hev : 0 ≤ eReal v i := by dsimp only [eReal]; split_ifs <;> norm_num
          dsimp only [γ]
          positivity
        · dsimp only [γ]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            heReal_sum u, heReal_sum v]
          ring
        · intro i hi_not
          have hiu : i ≠ u := fun h => hi_not (h ▸ hu)
          have hiv : i ≠ v := fun h => hi_not (h ▸ hv)
          dsimp only [γ, eReal]
          rw [if_neg hiu, if_neg hiv]
          ring
      have hγ_surf : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ surf2Carrier N tris :=
        fun t ht => ⟨f_star, hf_star, hγ_simpl t ht⟩
      have hCont_γ : Continuous γ :=
        continuous_pi fun i =>
          ((continuous_const.sub continuous_id).mul continuous_const).add
            (continuous_id.mul continuous_const)
      let γ_til : ℝ → ℝ × ℝ := fun t => φ (γ t)
      have hCont_γtil : ContinuousOn γ_til (Set.Icc (0 : ℝ) 1) :=
        hCont_φ.comp hCont_γ.continuousOn (fun t ht => hγ_surf t ht)
      have hMaps_γtil : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ_til t ∈ closedSquare2 1 :=
        fun t ht => hMaps_φ (hγ_surf t ht)
      obtain ⟨δ₂, hδ₂_pos, hδ₂_spec⟩ :=
        Metric.uniformContinuousOn_iff.mp
          (isCompact_Icc.uniformContinuousOn_of_continuous hCont_γtil)
          (2 / (M : ℝ)) (by positivity)
      let L : ℕ := Nat.ceil (1 / δ₂) + 1
      have hL_ge1 : 1 ≤ L := by omega
      have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
      have h1L_lt_δ₂ : 1 / (L : ℝ) < δ₂ := by
        have hceil : 1 / δ₂ ≤ (Nat.ceil (1 / δ₂) : ℝ) := Nat.le_ceil (1 / δ₂)
        have hltL : 1 / δ₂ < (L : ℝ) := by
          have hsucc : ((Nat.ceil (1 / δ₂) : ℕ) : ℝ) < (L : ℝ) := by
            exact_mod_cast Nat.lt_succ_self (Nat.ceil (1 / δ₂))
          linarith
        rw [div_lt_iff₀ hL_pos]
        rw [div_lt_iff₀ hδ₂_pos] at hltL
        linarith
      let tPt : ℕ → ℝ := fun k => (k : ℝ) / (L : ℝ)
      let ab : ℕ → ℕ × ℕ := fun k => snap (γ_til (tPt k))
      let cVert : ℕ → Fin N := fun k => if 2 * k ≤ L then u else v
      let β_pt : ℕ → ZMod 2 := fun k => Φ_grid (ab k).1 (ab k).2 + ε (ν (ab k)) (cVert k)
      let I_inv : ℕ → ZMod 2 := fun k => β_pt k + ε u (cVert k)
      have htPt_mem : ∀ k : ℕ, k ≤ L → tPt k ∈ Set.Icc (0 : ℝ) 1 := by
        intro k hk
        refine ⟨by dsimp only [tPt]; positivity, ?_⟩
        dsimp only [tPt]
        rw [div_le_one hL_pos]
        exact Nat.cast_le.mpr hk
      have hcVert_mem : ∀ k : ℕ, cVert k ∈ f_star := by
        intro k; dsimp only [cVert]; split_ifs; exact hu; exact hv
      have hcVert_heavy : ∀ k : ℕ, k ≤ L → (1 / 3 : ℝ) ≤ ψ (γ_til (tPt k)) (cVert k) := by
        intro k hk
        have hψ_eq : ψ (γ_til (tPt k)) = γ (tPt k) := hLeft_ψφ (γ (tPt k)) (hγ_surf (tPt k) (htPt_mem k hk))
        rw [hψ_eq]
        by_cases hk2 : 2 * k ≤ L
        · have hc : cVert k = u := if_pos hk2
          rw [hc]
          dsimp only [γ, eReal, tPt]
          rw [if_pos rfl, if_neg huv]
          have h2k : 2 * (k : ℝ) ≤ (L : ℝ) := by exact_mod_cast hk2
          have hkL : (k : ℝ) / (L : ℝ) ≤ 1 / 2 := by
            rw [div_le_iff₀ hL_pos]; linarith
          linarith
        · have hc : cVert k = v := if_neg hk2
          rw [hc]
          dsimp only [γ, eReal, tPt]
          rw [if_neg (Ne.symm huv), if_pos rfl]
          have h2k : (L : ℝ) < 2 * (k : ℝ) := by
            have hnat : L < 2 * k := by omega
            exact_mod_cast hnat
          have hkL : 1 / 2 < (k : ℝ) / (L : ℝ) := by
            rw [lt_div_iff₀ hL_pos]; linarith
          linarith
      have hInvConst : ∀ k : ℕ, k ≤ L → I_inv k = I_inv 0 := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ih =>
          intro hk1
          have hk : k ≤ L := by omega
          rw [← ih hk]
          have htdist : dist (tPt k) (tPt (k + 1)) < δ₂ := by
            rw [Real.dist_eq]
            have hdiff : tPt k - tPt (k + 1) = -(1 / (L : ℝ)) := by
              dsimp only [tPt]; push_cast; ring
            rw [hdiff, abs_neg, abs_of_pos (by positivity)]
            exact h1L_lt_δ₂
          have hγdist : dist (γ_til (tPt k)) (γ_til (tPt (k + 1))) < 2 / (M : ℝ) :=
            hδ₂_spec (tPt k) (htPt_mem k hk) (tPt (k + 1)) (htPt_mem (k + 1) hk1) htdist
          have hp_mem : γ_til (tPt k) ∈ closedSquare2 1 := hMaps_γtil (tPt k) (htPt_mem k hk)
          have hq_mem : γ_til (tPt (k + 1)) ∈ closedSquare2 1 :=
            hMaps_γtil (tPt (k + 1)) (htPt_mem (k + 1) hk1)
          have hd_p : dist (g (ab k)) (γ_til (tPt k)) ≤ 1 / (M : ℝ) := hsnap_dist _ hp_mem
          have hd_q : dist (g (ab (k + 1))) (γ_til (tPt (k + 1))) ≤ 1 / (M : ℝ) :=
            hsnap_dist _ hq_mem
          have hd_pq_snap : dist (g (ab k)) (g (ab (k + 1))) < 4 / (M : ℝ) :=
            calc dist (g (ab k)) (g (ab (k + 1)))
                ≤ dist (g (ab k)) (γ_til (tPt k)) + dist (γ_til (tPt k)) (g (ab (k + 1))) :=
                  dist_triangle _ _ _
              _ ≤ dist (g (ab k)) (γ_til (tPt k)) +
                    (dist (γ_til (tPt k)) (γ_til (tPt (k + 1))) +
                      dist (γ_til (tPt (k + 1))) (g (ab (k + 1)))) :=
                  add_le_add le_rfl (dist_triangle _ _ _)
              _ = dist (g (ab k)) (γ_til (tPt k)) +
                    (dist (γ_til (tPt k)) (γ_til (tPt (k + 1))) +
                      dist (g (ab (k + 1))) (γ_til (tPt (k + 1)))) := by
                  rw [dist_comm (γ_til (tPt (k + 1))) (g (ab (k + 1)))]
              _ < 1 / (M : ℝ) + (2 / (M : ℝ) + 1 / (M : ℝ)) :=
                  add_lt_add_of_le_of_lt hd_p (add_lt_add_of_lt_of_le hγdist hd_q)
              _ = 4 / (M : ℝ) := by ring
          rw [Prod.dist_eq] at hd_pq_snap
          have ha_nbr := hg1_lt4_nbr (ab k).1 (ab (k + 1)).1
            (lt_of_le_of_lt (le_max_left _ _) hd_pq_snap)
          have hb_nbr := hg1_lt4_nbr (ab k).2 (ab (k + 1)).2
            (lt_of_le_of_lt (le_max_right _ _) hd_pq_snap)
          have hak_le : (ab k).1 ≤ M := hsnap1_le _
          have hbk_le : (ab k).2 ≤ M := hsnap1_le _
          have hak1_le : (ab (k + 1)).1 ≤ M := hsnap1_le _
          have hbk1_le : (ab (k + 1)).2 ≤ M := hsnap1_le _
          have hG := hGridStep (ab k).1 (ab k).2 (ab (k + 1)).1 (ab (k + 1)).2
            hak_le hbk_le hak1_le hbk1_le ha_nbr.1 ha_nbr.2 hb_nbr.1 hb_nbr.2
          obtain ⟨f_k, hf_k_mem, hz_k⟩ := hMaps_ψ (hg_mem (ab k).1 (ab k).2 hak_le hbk_le)
          have hνk_in : ν (ab k) ∈ f_k :=
            hNearMem (ab k).1 (ab k).2 f_k (g (ab k)) (ν (ab k)) hak_le hbk_le hz_k
              (hg_mem (ab k).1 (ab k).2 hak_le hbk_le)
              (by rw [dist_self]; exact hδ₁_pos)
              (hν_heavy (ab k).1 (ab k).2 hak_le hbk_le)
          have hνk1_in : ν (ab (k + 1)) ∈ f_k :=
            hNearMem (ab k).1 (ab k).2 f_k (g (ab (k + 1))) (ν (ab (k + 1))) hak_le hbk_le hz_k
              (hg_mem (ab (k + 1)).1 (ab (k + 1)).2 hak1_le hbk1_le)
              (hg_nbr_dist (ab k).1 (ab k).2 (ab (k + 1)).1 (ab (k + 1)).2
                ha_nbr.1 ha_nbr.2 hb_nbr.1 hb_nbr.2)
              (hν_heavy (ab (k + 1)).1 (ab (k + 1)).2 hak1_le hbk1_le)
          have h1lt4 : 1 / (M : ℝ) < 4 / (M : ℝ) := by
            rw [div_lt_div_iff_of_pos_right hM_pos]; norm_num
          have h3lt4 : 3 / (M : ℝ) < 4 / (M : ℝ) := by
            rw [div_lt_div_iff_of_pos_right hM_pos]; norm_num
          have hck_in : cVert k ∈ f_k :=
            hNearMem (ab k).1 (ab k).2 f_k (γ_til (tPt k)) (cVert k) hak_le hbk_le hz_k hp_mem
              (lt_of_le_of_lt hd_p (lt_trans h1lt4 h4M_lt_δ₁))
              (hcVert_heavy k hk)
          have hd_gq : dist (g (ab k)) (γ_til (tPt (k + 1))) < δ₁ := by
            have hlt3 : dist (g (ab k)) (γ_til (tPt (k + 1))) < 3 / (M : ℝ) :=
              calc dist (g (ab k)) (γ_til (tPt (k + 1)))
                  ≤ dist (g (ab k)) (γ_til (tPt k)) +
                      dist (γ_til (tPt k)) (γ_til (tPt (k + 1))) :=
                    dist_triangle _ _ _
                _ < 1 / (M : ℝ) + 2 / (M : ℝ) := add_lt_add_of_le_of_lt hd_p hγdist
                _ = 3 / (M : ℝ) := by ring
            exact lt_trans hlt3 (lt_trans h3lt4 h4M_lt_δ₁)
          have hck1_in : cVert (k + 1) ∈ f_k :=
            hNearMem (ab k).1 (ab k).2 f_k (γ_til (tPt (k + 1))) (cVert (k + 1))
              hak_le hbk_le hz_k hq_mem hd_gq (hcVert_heavy (k + 1) hk1)
          have h4 := hChain4 f_k hf_k_mem _ hck_in _ hνk_in _ hνk1_in _ hck1_in
          rw [hSymm (cVert k) (ν (ab k)), ← hG] at h4
          have h3 := hChain3 f_star hf_star u hu (cVert k) (hcVert_mem k)
            (cVert (k + 1)) (hcVert_mem (k + 1))
          dsimp only [I_inv, β_pt]
          rw [h3, h4]
          exact hZ2_alg5 _ _ _ _ _
      have hEqL0 : I_inv L = I_inv 0 := hInvConst L le_rfl
      have hI0 : I_inv 0 = φ_pot u := by
        dsimp only [I_inv, β_pt, ab, γ_til, tPt, cVert, φ_pot]
        rw [Nat.cast_zero, zero_div, hγ_0, if_pos (Nat.zero_le L), hDiag u, add_zero]
      have hIL : I_inv L = φ_pot v + ε u v := by
        have hnot2L : ¬ (2 * L ≤ L) := by omega
        dsimp only [I_inv, β_pt, ab, γ_til, tPt, cVert, φ_pot]
        rw [div_self (ne_of_gt hL_pos), hγ_1, if_neg hnot2L]
      rw [hI0, hIL] at hEqL0
      rw [hZ2_sub, ← hEqL0]
      exact hZ2_alg6 _ _

  
  
  
  let E_K : Finset (Finset (Fin N)) := surf2Edges N tris
  let F_K : Finset (Finset (Fin N)) := tris.toFinset
  have hSurj : ∀ c : Finset (Fin N) → ZMod 2, ∃ β : Finset (Fin N) → ZMod 2,
      ∀ f ∈ tris, c f = ∑ e ∈ E_K, if e ⊆ f then β e else 0 := by
    let cobdry : (Finset (Fin N) → ZMod 2) → Finset (Fin N) → ZMod 2 :=
      fun β f => ∑ e ∈ E_K, if e ⊆ f then β e else 0
    let indE : Finset (Fin N) → Finset (Fin N) → ZMod 2 :=
      fun e_star e => if e = e_star then 1 else 0
    have hCobdryAdd : ∀ (β₁ β₂ : Finset (Fin N) → ZMod 2) (f : Finset (Fin N)),
        cobdry (fun e => β₁ e + β₂ e) f = cobdry β₁ f + cobdry β₂ f := by
      intro β₁ β₂ f
      dsimp only [cobdry]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      split_ifs <;> simp
    have hCobdryInd : ∀ e_star ∈ E_K, ∀ f : Finset (Fin N),
        cobdry (indE e_star) f = if e_star ⊆ f then 1 else 0 := by
      intro e_star he_star f
      dsimp only [cobdry, indE]
      rw [Finset.sum_eq_single e_star]
      · simp
      · intro e _ hne
        rw [if_neg hne, ite_self]
      · intro hnot
        exact absurd he_star hnot
    have hMultCard : ∀ e : Finset (Fin N),
        (F_K.filter (fun f => e ⊆ f)).card =
          (tris.filter (fun f => decide (e ⊆ f))).length := by
      intro e
      have hSetEq : F_K.filter (fun f => e ⊆ f) =
          (tris.filter (fun f => decide (e ⊆ f))).toFinset := by
        ext g
        simp [F_K]
      rw [hSetEq]
      exact List.toFinset_card_of_nodup (hNodup.filter _)
    obtain ⟨e₀, he₀_bdry⟩ := hBdryNe
    obtain ⟨he₀_edge, he₀_len⟩ := Finset.mem_filter.mp he₀_bdry
    have he₀_card1 : (F_K.filter (fun f => e₀ ⊆ f)).card = 1 := by
      rw [hMultCard e₀]; exact he₀_len
    obtain ⟨f₀, hf₀_filt⟩ := Finset.card_eq_one.mp he₀_card1
    have hf₀_in_filt : f₀ ∈ F_K.filter (fun f => e₀ ⊆ f) := by
      rw [hf₀_filt]; exact Finset.mem_singleton_self f₀
    have hf₀_tris : f₀ ∈ tris := List.mem_toFinset.mp (Finset.mem_filter.mp hf₀_in_filt).1
    have hBase : ∃ β₀ : Finset (Fin N) → ZMod 2,
        ∀ g ∈ tris, cobdry β₀ g = if g = f₀ then 1 else 0 := by
      refine ⟨indE e₀, ?_⟩
      intro g hg
      rw [hCobdryInd e₀ he₀_edge g]
      have hg_FK : g ∈ F_K := List.mem_toFinset.mpr hg
      have hiff : e₀ ⊆ g ↔ g = f₀ := by
        constructor
        · intro hsub
          have hmem : g ∈ F_K.filter (fun f => e₀ ⊆ f) := Finset.mem_filter.mpr ⟨hg_FK, hsub⟩
          rw [hf₀_filt] at hmem
          exact Finset.mem_singleton.mp hmem
        · rintro rfl
          exact (Finset.mem_filter.mp hf₀_in_filt).2
      by_cases hgf : g = f₀
      · rw [if_pos hgf, if_pos (hiff.mpr hgf)]
      · rw [if_neg hgf, if_neg (fun hs => hgf (hiff.mp hs))]
    have hDualStep : ∀ a b : Finset (Fin N),
        a ∈ tris → b ∈ tris → (a ∩ b).card = 2 →
        (∃ β_a : Finset (Fin N) → ZMod 2, ∀ g ∈ tris, cobdry β_a g = if g = a then 1 else 0) →
        (∃ β_b : Finset (Fin N) → ZMod 2, ∀ g ∈ tris, cobdry β_b g = if g = b then 1 else 0) := by
      intro a b ha hb hcard_ab ⟨β_a, hβ_a⟩
      have hab_ne : a ≠ b := by
        intro heq
        subst heq
        rw [Finset.inter_self, hCard3 a ha] at hcard_ab
        omega
      let e : Finset (Fin N) := a ∩ b
      have he_edge : e ∈ E_K :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ e, hcard_ab, a, ha, Finset.inter_subset_left⟩
      have ha_filt : a ∈ F_K.filter (fun f => e ⊆ f) :=
        Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ha, Finset.inter_subset_left⟩
      have hb_filt : b ∈ F_K.filter (fun f => e ⊆ f) :=
        Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hb, Finset.inter_subset_right⟩
      have hpair_sub : ({a, b} : Finset (Finset (Fin N))) ⊆ F_K.filter (fun f => e ⊆ f) := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx_b
        · exact ha_filt
        · rw [Finset.mem_singleton.mp hx_b]; exact hb_filt
      have hfilt_le2 : (F_K.filter (fun f => e ⊆ f)).card ≤ 2 := by
        rw [hMultCard e]
        rcases hEdgeMult e he_edge with h1 | h2 <;> omega
      have hpair_card : ({a, b} : Finset (Finset (Fin N))).card = 2 := Finset.card_pair hab_ne
      have hfilt_eq : ({a, b} : Finset (Finset (Fin N))) = F_K.filter (fun f => e ⊆ f) :=
        Finset.eq_of_subset_of_card_le hpair_sub (by omega)
      refine ⟨fun x => β_a x + indE e x, ?_⟩
      intro g hg
      rw [hCobdryAdd β_a (indE e) g, hβ_a g hg, hCobdryInd e he_edge g]
      have hg_FK : g ∈ F_K := List.mem_toFinset.mpr hg
      have he_iff : e ⊆ g ↔ g = a ∨ g = b := by
        constructor
        · intro hsub
          have hmem : g ∈ F_K.filter (fun f => e ⊆ f) := Finset.mem_filter.mpr ⟨hg_FK, hsub⟩
          rw [← hfilt_eq] at hmem
          rcases Finset.mem_insert.mp hmem with rfl | hb'
          · exact Or.inl rfl
          · exact Or.inr (Finset.mem_singleton.mp hb')
        · rintro (rfl | rfl)
          · exact Finset.inter_subset_left
          · exact Finset.inter_subset_right
      by_cases hga : g = a
      · subst hga
        rw [if_pos rfl, if_pos (he_iff.mpr (Or.inl rfl)), if_neg hab_ne, hZ2_self]
      · by_cases hgb : g = b
        · subst hgb
          rw [if_neg hga, if_pos (he_iff.mpr (Or.inr rfl)), if_pos rfl, zero_add]
        · have hnot : ¬ (e ⊆ g) := fun hs => (he_iff.mp hs).elim hga hgb
          rw [if_neg hga, if_neg hnot, if_neg hgb, add_zero]
    have hAllInd : ∀ f : Finset (Fin N),
        Relation.ReflTransGen (fun a b => a ∈ tris ∧ b ∈ tris ∧ (a ∩ b).card = 2) f₀ f →
        ∃ β_f : Finset (Fin N) → ZMod 2, ∀ g ∈ tris, cobdry β_f g = if g = f then 1 else 0 := by
      intro f hWalk
      induction hWalk with
      | refl => exact hBase
      | tail _ hStep ih => exact hDualStep _ _ hStep.1 hStep.2.1 hStep.2.2 ih
    have hIndSub : ∀ h : ↥F_K,
        ∃ β_h : Finset (Fin N) → ZMod 2, ∀ g ∈ tris, cobdry β_h g = if g = h.1 then 1 else 0 :=
      fun h => hAllInd h.1 (hDualConn f₀ hf₀_tris h.1 (List.mem_toFinset.mp h.2))
    let B : ↥F_K → Finset (Fin N) → ZMod 2 := fun h => Classical.choose (hIndSub h)
    have hB_spec : ∀ (h : ↥F_K), ∀ g ∈ tris, cobdry (B h) g = if g = h.1 then 1 else 0 :=
      fun h => Classical.choose_spec (hIndSub h)
    intro c
    refine ⟨fun e => ∑ h : ↥F_K, c h.1 * B h e, ?_⟩
    intro f hf
    have hf_FK : f ∈ F_K := List.mem_toFinset.mpr hf
    have h1 : (∑ e ∈ E_K, if e ⊆ f then (∑ h : ↥F_K, c h.1 * B h e) else 0) =
        ∑ e ∈ E_K, ∑ h : ↥F_K, (if e ⊆ f then c h.1 * B h e else 0) := by
      refine Finset.sum_congr rfl (fun e _ => ?_)
      split_ifs <;> simp
    rw [h1, Finset.sum_comm]
    have h2 : (∑ h : ↥F_K, ∑ e ∈ E_K, (if e ⊆ f then c h.1 * B h e else 0)) =
        ∑ h : ↥F_K, c h.1 * cobdry (B h) f := by
      refine Finset.sum_congr rfl (fun h _ => ?_)
      dsimp only [cobdry]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      split_ifs <;> ring
    rw [h2]
    have h3 : (∑ h : ↥F_K, c h.1 * cobdry (B h) f) =
        ∑ h : ↥F_K, c h.1 * (if f = h.1 then 1 else 0) :=
      Finset.sum_congr rfl (fun h _ => by rw [hB_spec h f hf])
    rw [h3, Finset.sum_eq_single (⟨f, hf_FK⟩ : ↥F_K)]
    · simp
    · intro h _ hne
      have hval_ne : f ≠ h.1 := fun heq => hne (Subtype.ext heq.symm)
      rw [if_neg hval_ne, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot

  
  
  
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let V_K : Finset (Fin N) := surf2Verts N tris
  have hFK_card : F_K.card = tris.length := List.toFinset_card_of_nodup hNodup
  let d₀ : (↥V_K → ZMod 2) →ₗ[ZMod 2] (↥E_K → ZMod 2) := {
    toFun := fun α e => ∑ v : ↥V_K, if v.1 ∈ e.1 then α v else 0
    map_add' := fun α₁ α₂ => by
      ext e
      simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      split_ifs <;> simp
    map_smul' := fun r α => by
      ext e
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      split_ifs <;> ring
  }
  let d₁ : (↥E_K → ZMod 2) →ₗ[ZMod 2] (↥F_K → ZMod 2) := {
    toFun := fun β f => ∑ e : ↥E_K, if e.1 ⊆ f.1 then β e else 0
    map_add' := fun β₁ β₂ => by
      ext f
      simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      split_ifs <;> simp
    map_smul' := fun r β => by
      ext f
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      split_ifs <;> ring
  }
  have hEdgePairSum : ∀ (α : ↥V_K → ZMod 2) (u v : Fin N) (huv : u ≠ v)
      (hu : u ∈ V_K) (hv : v ∈ V_K) (e : ↥E_K),
      e.1 = ({u, v} : Finset (Fin N)) →
      d₀ α e = α ⟨u, hu⟩ + α ⟨v, hv⟩ := by
    intro α u v huv hu hv e he_eq
    change (∑ x : ↥V_K, if x.1 ∈ e.1 then α x else 0) = α ⟨u, hu⟩ + α ⟨v, hv⟩
    rw [he_eq]
    have hsub_ne : (⟨u, hu⟩ : ↥V_K) ≠ ⟨v, hv⟩ := fun h => huv (congrArg Subtype.val h)
    have hRewrite : (∑ x : ↥V_K, if x.1 ∈ ({u, v} : Finset (Fin N)) then α x else 0) =
        ∑ x ∈ ({⟨u, hu⟩, ⟨v, hv⟩} : Finset ↥V_K), α x := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Subtype.ext_iff]
    rw [hRewrite, Finset.sum_pair hsub_ne]

  have hExact1 : LinearMap.ker d₁ = LinearMap.range d₀ := by
    apply le_antisymm
    · 
      intro β hβ_ker
      rw [LinearMap.mem_ker] at hβ_ker
      let evalSet : Finset (Fin N) → ZMod 2 := fun s => if hs : s ∈ E_K then β ⟨s, hs⟩ else 0
      let ε : Fin N → Fin N → ZMod 2 := fun u v => evalSet {u, v}
      have hε_diag : ∀ u : Fin N, ε u u = 0 := by
        intro u
        dsimp only [ε, evalSet]
        rw [dif_neg]
        intro hmem
        have hcard2 : ({u, u} : Finset (Fin N)).card = 2 := (Finset.mem_filter.mp hmem).2.1
        rw [Finset.pair_eq_singleton, Finset.card_singleton] at hcard2
        omega
      have hε_symm : ∀ u v : Fin N, ε u v = ε v u :=
        fun u v => congrArg evalSet (Finset.pair_comm u v)
      have hε_tri : ∀ f ∈ tris, ∀ u ∈ f, ∀ v ∈ f, ∀ w ∈ f, ε u v + ε v w + ε u w = 0 := by
        intro f hf u hu v hv w hw
        by_cases huv : u = v
        · subst huv; rw [hε_diag, zero_add, hZ2_self]
        · by_cases hvw : v = w
          · subst hvw; rw [hε_diag, add_zero, hZ2_self]
          · by_cases huw : u = w
            · subst huw; rw [hε_symm v u, hZ2_self, hε_diag, add_zero]
            · have hf_sub : ({u, v, w} : Finset (Fin N)) ⊆ f := by
                intro x hx
                rcases Finset.mem_insert.mp hx with rfl | hx2
                · exact hu
                · rcases Finset.mem_insert.mp hx2 with rfl | hx3
                  · exact hv
                  · rw [Finset.mem_singleton.mp hx3]; exact hw
              have hu_notin : u ∉ ({v, w} : Finset (Fin N)) := by
                simp [huv, huw]
              have h3card : ({u, v, w} : Finset (Fin N)).card = 3 := by
                rw [Finset.card_insert_of_notMem hu_notin, Finset.card_pair hvw]
              have hf_eq : ({u, v, w} : Finset (Fin N)) = f :=
                Finset.eq_of_subset_of_card_le hf_sub (by rw [hCard3 f hf, h3card])
              let e₁ : Finset (Fin N) := {u, v}
              let e₂ : Finset (Fin N) := {v, w}
              let e₃ : Finset (Fin N) := {u, w}
              have he₁_sub : e₁ ⊆ f := by
                rw [← hf_eq]; intro x hx
                simp only [e₁, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
                tauto
              have he₂_sub : e₂ ⊆ f := by
                rw [← hf_eq]; intro x hx
                simp only [e₂, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
                tauto
              have he₃_sub : e₃ ⊆ f := by
                rw [← hf_eq]; intro x hx
                simp only [e₃, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
                tauto
              have he₁ : e₁ ∈ E_K :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair huv, f, hf, he₁_sub⟩
              have he₂ : e₂ ∈ E_K :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hvw, f, hf, he₂_sub⟩
              have he₃ : e₃ ∈ E_K :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair huw, f, hf, he₃_sub⟩
              have he12 : e₁ ≠ e₂ := by
                intro h
                have hu_in : u ∈ e₂ := h ▸ Finset.mem_insert_self u {v}
                rcases Finset.mem_insert.mp hu_in with rfl | hu_w
                · exact huv rfl
                · exact huw (Finset.mem_singleton.mp hu_w)
              have he13 : e₁ ≠ e₃ := by
                intro h
                have hv_in : v ∈ e₃ := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
                rcases Finset.mem_insert.mp hv_in with rfl | hv_w
                · exact huv rfl
                · exact hvw (Finset.mem_singleton.mp hv_w)
              have he23 : e₂ ≠ e₃ := by
                intro h
                have hv_in : v ∈ e₃ := h ▸ Finset.mem_insert_self v {w}
                rcases Finset.mem_insert.mp hv_in with rfl | hv_w
                · exact huv rfl
                · exact hvw (Finset.mem_singleton.mp hv_w)
              have hf_FK : f ∈ F_K := List.mem_toFinset.mpr hf
              have hd1_zero : d₁ β ⟨f, hf_FK⟩ = 0 := by rw [hβ_ker]; rfl
              have hd1_eval : d₁ β ⟨f, hf_FK⟩ =
                  ∑ s ∈ E_K.filter (fun s => s ⊆ f), evalSet s := by
                change (∑ e : ↥E_K, if e.1 ⊆ f then β e else 0) = _
                have hcoe : (∑ e : ↥E_K, if e.1 ⊆ f then β e else 0) =
                    ∑ e : ↥E_K, if e.1 ⊆ f then evalSet e.1 else 0 :=
                  Finset.sum_congr rfl (fun e _ => by dsimp only [evalSet]; rw [dif_pos e.2])
                rw [hcoe]
                have hsort := Finset.sum_coe_sort E_K (fun s => if s ⊆ f then evalSet s else 0)
                rw [hsort, Finset.sum_filter]
              have hFiltEq : E_K.filter (fun s => s ⊆ f) = {e₁, e₂, e₃} := by
                ext s
                simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨hs_EK, hs_sub⟩
                  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp hs_EK).2.1
                  rw [← hf_eq] at hs_sub
                  have hx : x ∈ ({u, v, w} : Finset (Fin N)) :=
                    hs_sub (Finset.mem_insert_self x {y})
                  have hy : y ∈ ({u, v, w} : Finset (Fin N)) :=
                    hs_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
                  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
                    rw [hx, hy] at hxy ⊢
                  · exact absurd rfl hxy
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inr rfl)
                  · exact Or.inl (Finset.pair_comm v u)
                  · exact absurd rfl hxy
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inr (Or.inr (Finset.pair_comm w u))
                  · exact Or.inr (Or.inl (Finset.pair_comm w v))
                  · exact absurd rfl hxy
                · rintro (rfl | rfl | rfl)
                  · exact ⟨he₁, he₁_sub⟩
                  · exact ⟨he₂, he₂_sub⟩
                  · exact ⟨he₃, he₃_sub⟩
              have he1_notin : e₁ ∉ ({e₂, e₃} : Finset (Finset (Fin N))) := by
                simp [he12, he13]
              rw [hd1_eval, hFiltEq, Finset.sum_insert he1_notin, Finset.sum_pair he23] at hd1_zero
              dsimp only [ε]
              rw [← add_assoc] at hd1_zero
              exact hd1_zero
      obtain ⟨φ₀, hφ₀⟩ := hH1 ε hε_diag hε_symm hε_tri
      refine ⟨fun v => φ₀ v.1, ?_⟩
      ext e
      obtain ⟨_, he_card, f, hf, he_sub⟩ := Finset.mem_filter.mp e.2
      obtain ⟨u, v, huv, he_eq⟩ := Finset.card_eq_two.mp he_card
      have hu_f : u ∈ f := he_sub (he_eq ▸ Finset.mem_insert_self u {v})
      have hv_f : v ∈ f :=
        he_sub (he_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
      have hu_V : u ∈ V_K := Finset.mem_filter.mpr ⟨Finset.mem_univ u, f, hf, hu_f⟩
      have hv_V : v ∈ V_K := Finset.mem_filter.mpr ⟨Finset.mem_univ v, f, hf, hv_f⟩
      rw [hEdgePairSum (fun x => φ₀ x.1) u v huv hu_V hv_V e he_eq]
      have hφ_uv : ε u v = φ₀ v - φ₀ u := hφ₀ f hf u hu_f v hv_f
      have hβ_eq : ε u v = β e := by
        dsimp only [ε, evalSet]
        have he_mem : ({u, v} : Finset (Fin N)) ∈ E_K := he_eq ▸ e.2
        rw [dif_pos he_mem]
        exact congrArg β (Subtype.ext he_eq.symm)
      rw [← hβ_eq, hφ_uv, hZ2_sub, add_comm]
    · 
      rintro _ ⟨α, rfl⟩
      rw [LinearMap.mem_ker]
      ext f
      change (∑ e : ↥E_K, if e.1 ⊆ f.1 then (∑ v : ↥V_K, if v.1 ∈ e.1 then α v else 0) else 0) = 0
      have h1 : (∑ e : ↥E_K,
          if e.1 ⊆ f.1 then (∑ v : ↥V_K, if v.1 ∈ e.1 then α v else 0) else 0) =
          ∑ e : ↥E_K, ∑ v : ↥V_K, if e.1 ⊆ f.1 ∧ v.1 ∈ e.1 then α v else 0 := by
        refine Finset.sum_congr rfl (fun e _ => ?_)
        by_cases hsub : e.1 ⊆ f.1
        · rw [if_pos hsub]
          refine Finset.sum_congr rfl (fun v _ => ?_)
          simp [hsub]
        · rw [if_neg hsub]
          symm
          refine Finset.sum_eq_zero (fun v _ => ?_)
          simp [hsub]
      rw [h1, Finset.sum_comm]
      refine Finset.sum_eq_zero (fun v _ => ?_)
      by_cases hv_in : v.1 ∈ f.1
      · have hf_tris : f.1 ∈ tris := List.mem_toFinset.mp f.2
        have hcard_er : (f.1.erase v.1).card = 2 := by
          rw [Finset.card_erase_of_mem hv_in, hCard3 f.1 hf_tris]
        obtain ⟨u₁, u₂, hu12, hf_er⟩ := Finset.card_eq_two.mp hcard_er
        have hu₁_er : u₁ ∈ f.1.erase v.1 := hf_er ▸ Finset.mem_insert_self u₁ {u₂}
        have hu₂_er : u₂ ∈ f.1.erase v.1 :=
          hf_er ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂)
        have hu₁_ne : u₁ ≠ v.1 := (Finset.mem_erase.mp hu₁_er).1
        have hu₁_in : u₁ ∈ f.1 := (Finset.mem_erase.mp hu₁_er).2
        have hu₂_ne : u₂ ≠ v.1 := (Finset.mem_erase.mp hu₂_er).1
        have hu₂_in : u₂ ∈ f.1 := (Finset.mem_erase.mp hu₂_er).2
        let e₁ : Finset (Fin N) := {v.1, u₁}
        let e₂ : Finset (Fin N) := {v.1, u₂}
        have he₁_sub : e₁ ⊆ f.1 := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hv_in
          · rw [Finset.mem_singleton.mp hx']; exact hu₁_in
        have he₂_sub : e₂ ⊆ f.1 := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hv_in
          · rw [Finset.mem_singleton.mp hx']; exact hu₂_in
        have he₁_EK : e₁ ∈ E_K := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.card_pair hu₁_ne.symm, f.1, hf_tris, he₁_sub⟩
        have he₂_EK : e₂ ∈ E_K := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.card_pair hu₂_ne.symm, f.1, hf_tris, he₂_sub⟩
        have he12_ne : (⟨e₁, he₁_EK⟩ : ↥E_K) ≠ ⟨e₂, he₂_EK⟩ := by
          intro h
          have heq : e₁ = e₂ := congrArg Subtype.val h
          have hu₁_in_e₂ : u₁ ∈ e₂ :=
            heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₁)
          rcases Finset.mem_insert.mp hu₁_in_e₂ with hu₁_v | hu₁_u₂
          · exact hu₁_ne hu₁_v
          · exact hu12 (Finset.mem_singleton.mp hu₁_u₂)
        have hPairFilt : (∑ e : ↥E_K, if e.1 ⊆ f.1 ∧ v.1 ∈ e.1 then α v else 0) =
            ∑ e ∈ ({⟨e₁, he₁_EK⟩, ⟨e₂, he₂_EK⟩} : Finset ↥E_K), α v := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Subtype.ext_iff]
          constructor
          · rintro ⟨he_sub, hv_e⟩
            obtain ⟨a, b, hab, he_ab⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp e.2).2.1
            rw [he_ab] at hv_e he_sub ⊢
            rcases Finset.mem_insert.mp hv_e with hva | hv_b
            · have hb_er : b ∈ f.1.erase v.1 := by
                refine Finset.mem_erase.mpr ⟨?_, he_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))⟩
                rw [hva]; exact hab.symm
              rw [hf_er] at hb_er
              rcases Finset.mem_insert.mp hb_er with hbu1 | hb_u2
              · rw [← hva, hbu1]; exact Or.inl rfl
              · rw [← hva, Finset.mem_singleton.mp hb_u2]; exact Or.inr rfl
            · have hv_eq_b : v.1 = b := Finset.mem_singleton.mp hv_b
              have ha_er : a ∈ f.1.erase v.1 := by
                refine Finset.mem_erase.mpr ⟨?_, he_sub (Finset.mem_insert_self a {b})⟩
                rw [hv_eq_b]; exact hab
              rw [hf_er] at ha_er
              rcases Finset.mem_insert.mp ha_er with hau1 | ha_u2
              · rw [← hv_eq_b, hau1]; exact Or.inl (Finset.pair_comm u₁ v.1)
              · rw [← hv_eq_b, Finset.mem_singleton.mp ha_u2]
                exact Or.inr (Finset.pair_comm u₂ v.1)
          · rintro (heq1 | heq2)
            · rw [heq1]; exact ⟨he₁_sub, Finset.mem_insert_self v.1 {u₁}⟩
            · rw [heq2]; exact ⟨he₂_sub, Finset.mem_insert_self v.1 {u₂}⟩
        rw [hPairFilt, Finset.sum_pair he12_ne, hZ2_self]
      · refine Finset.sum_eq_zero (fun e _ => ?_)
        rw [if_neg]
        rintro ⟨he_sub, hv_e⟩
        exact hv_in (he_sub hv_e)

  obtain ⟨v₀_vert, hv₀_V⟩ := hSkelConn.1
  let v₀_sub : ↥V_K := ⟨v₀_vert, hv₀_V⟩
  have hConstKer : ∀ c : ZMod 2, (fun _ : ↥V_K => c) ∈ LinearMap.ker d₀ := by
    intro c
    rw [LinearMap.mem_ker]
    ext e
    obtain ⟨_, he_card, f, hf, he_sub⟩ := Finset.mem_filter.mp e.2
    obtain ⟨u, v, huv, he_eq⟩ := Finset.card_eq_two.mp he_card
    have hu_V : u ∈ V_K :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ u, f, hf, he_sub (he_eq ▸ Finset.mem_insert_self u {v})⟩
    have hv_V : v ∈ V_K :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, f, hf,
        he_sub (he_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))⟩
    rw [hEdgePairSum (fun _ => c) u v huv hu_V hv_V e he_eq, hZ2_self]
    rfl
  have hKerConst : ∀ α ∈ LinearMap.ker d₀, ∀ v : ↥V_K, α v = α v₀_sub := by
    intro α hα_ker
    rw [LinearMap.mem_ker] at hα_ker
    have hStepEq : ∀ a b : Fin N, ∀ ha : a ∈ V_K, ∀ hb : b ∈ V_K,
        (∃ g ∈ tris, a ∈ g ∧ b ∈ g) → α ⟨a, ha⟩ = α ⟨b, hb⟩ := by
      intro a b ha hb ⟨g, hg, ha_g, hb_g⟩
      by_cases hab : a = b
      · exact congrArg α (Subtype.ext hab)
      · have he_sub : ({a, b} : Finset (Fin N)) ⊆ g := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact ha_g
          · rw [Finset.mem_singleton.mp hx']; exact hb_g
        have he_EK : ({a, b} : Finset (Fin N)) ∈ E_K :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hab, g, hg, he_sub⟩
        have hd0_z : d₀ α ⟨{a, b}, he_EK⟩ = 0 := by rw [hα_ker]; rfl
        rw [hEdgePairSum α a b hab ha hb ⟨{a, b}, he_EK⟩ rfl] at hd0_z
        exact hZ2_eq_of_add _ _ hd0_z
    have hWalkEq : ∀ x : Fin N,
        Relation.ReflTransGen (fun a b => ∃ g ∈ tris, a ∈ g ∧ b ∈ g) v₀_vert x →
        ∀ hx : x ∈ V_K, α ⟨x, hx⟩ = α v₀_sub := by
      intro x hWalk
      induction hWalk with
      | refl =>
        intro hx
        exact congrArg α (Subtype.ext rfl)
      | tail _ hStep ih =>
        intro hx
        obtain ⟨g, hg, hb_g, hx_g⟩ := hStep
        have hb_V : _ ∈ V_K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, g, hg, hb_g⟩
        exact (hStepEq _ _ hx hb_V ⟨g, hg, hx_g, hb_g⟩).trans (ih hb_V)
    intro v
    exact hWalkEq v.1 (hSkelConn.2 v₀_vert hv₀_V v.1 v.2) v.2
  let e_ker : ZMod 2 ≃ₗ[ZMod 2] ↥(LinearMap.ker d₀) := {
    toFun := fun c => ⟨fun _ => c, hConstKer c⟩
    invFun := fun α => α.1 v₀_sub
    map_add' := fun _ _ => by ext v; rfl
    map_smul' := fun _ _ => by ext v; rfl
    left_inv := fun _ => rfl
    right_inv := fun α => Subtype.ext (funext fun v => (hKerConst α.1 α.2 v).symm)
  }
  have hFinrankKer0 : Module.finrank (ZMod 2) (LinearMap.ker d₀) = 1 := by
    rw [← e_ker.finrank_eq, Module.finrank_self]
  have hDimV : Module.finrank (ZMod 2) (↥V_K → ZMod 2) = V_K.card := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  have hDimE : Module.finrank (ZMod 2) (↥E_K → ZMod 2) = E_K.card := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  have hDimF : Module.finrank (ZMod 2) (↥F_K → ZMod 2) = F_K.card := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  have hRk0 : Module.finrank (ZMod 2) (LinearMap.range d₀) + 1 = V_K.card := by
    have hrn0 := LinearMap.finrank_range_add_finrank_ker d₀
    rw [hFinrankKer0, hDimV] at hrn0
    exact hrn0
  have hRange1Top : LinearMap.range d₁ = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    let c : Finset (Fin N) → ZMod 2 := fun f => if hf : f ∈ F_K then y ⟨f, hf⟩ else 0
    obtain ⟨β_ext, hβ_ext⟩ := hSurj c
    refine ⟨fun e => β_ext e.1, ?_⟩
    ext f
    have hf_tris : f.1 ∈ tris := List.mem_toFinset.mp f.2
    change (∑ e : ↥E_K, if e.1 ⊆ f.1 then β_ext e.1 else 0) = y f
    have hsort := Finset.sum_coe_sort E_K (fun s => if s ⊆ f.1 then β_ext s else 0)
    rw [hsort, ← hβ_ext f.1 hf_tris]
    dsimp only [c]
    rw [dif_pos f.2]
  have hFinrankRange1 : Module.finrank (ZMod 2) (LinearMap.range d₁) = tris.length := by
    rw [hRange1Top, finrank_top, hDimF, hFK_card]
  have hRk1 : tris.length + Module.finrank (ZMod 2) (LinearMap.range d₀) = E_K.card := by
    have hrn1 := LinearMap.finrank_range_add_finrank_ker d₁
    rw [hFinrankRange1, hExact1, hDimE] at hrn1
    exact hrn1
  unfold fc1edSurfChi
  change (V_K.card : ℤ) - (E_K.card : ℤ) + (tris.length : ℤ) = 1
  omega


theorem fc1ed_refinement_and_surgery_euler_jump : (∀ (N : ℕ) (tris : List (Finset (Fin N))),
      IsFC1SContractiblePatch N tris → fc1edSurfChi N tris = 1) →
    ∀ (K₁ : ZHCombMan3)
      (X₀₁ C_star : Finset (Fin K₁.n))
      (K' : ZHCombMan3)
      (X₀' : Finset (Fin K'.n))
      (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ)),
      IsClosedCombSurf2 K₁.n (fc1SurfTris K₁ X₀₁) →
      surf2Verts K₁.n (fc1SurfTris K₁ X₀₁) = X₀₁ →
      IsClosedCombSurf2 K'.n (fc1SurfTris K' X₀') →
      surf2Verts K'.n (fc1SurfTris K' X₀') = X₀' →
      FC1SSurgeredSurfaceDecomp K₁ X₀₁ C_star K' X₀' ι_ref →
      ∃ (bystanders postComps : Finset (Finset (Fin K'.n)))
        (C'_neg C'_pos : Finset (Fin K'.n))
        (tris_rem tris_D_neg tris_D_pos : List (Finset (Fin K'.n)))
        (γ_neg γ_pos : ℝ → (Fin K'.n → ℝ))
        (p_neg p_pos : Fin K'.n → ℝ)
        (r_neg r_pos : (Fin K'.n → ℝ) → (Fin K'.n → ℝ)),
        Disjoint bystanders postComps ∧
        fc1SurfComps K' X₀' = bystanders ∪ postComps ∧
        (∑ C_r ∈ bystanders, (fc1CompGenus K' X₀' C_r) ^ 2) +
          (fc1CompGenus K₁ X₀₁ C_star) ^ 2 = fc1GenusSqSum K₁ X₀₁ ∧
        C'_neg ∈ postComps ∧
        C'_pos ∈ postComps ∧
        postComps = ({C'_neg, C'_pos} : Finset (Finset (Fin K'.n))) ∧
        (∑ C' ∈ postComps, fc1edCompChi K' X₀' C') = fc1edCompChi K₁ X₀₁ C_star + 2 ∧
        (let trisC_neg := (fc1SurfTris K' X₀').filter (fun f => decide (f ⊆ C'_neg))
         let trisC_pos := (fc1SurfTris K' X₀').filter (fun f => decide (f ⊆ C'_pos))
         (∀ f ∈ tris_D_neg, f ∈ trisC_neg) ∧
         (∀ f ∈ tris_D_pos, f ∈ trisC_pos) ∧
         (C'_neg ≠ C'_pos →
           (∀ f ∈ trisC_neg, f ∈ tris_rem ∨ f ∈ tris_D_neg) ∧
           (∀ f ∈ trisC_pos, f ∈ tris_rem ∨ f ∈ tris_D_pos)) ∧
         ContinuousOn γ_neg (Set.Icc (0 : ℝ) 1) ∧
         γ_neg 0 = γ_neg 1 ∧
         Set.MapsTo γ_neg (Set.Icc (0 : ℝ) 1)
           (surf2Carrier K'.n tris_rem ∩ surf2Carrier K'.n tris_D_neg) ∧
         ¬ IsZHNullhomotopicLoopIn (surf2Carrier K'.n tris_rem) γ_neg ∧
         p_neg ∈ surf2Carrier K'.n tris_D_neg \ surf2Carrier K'.n tris_rem ∧
         ContinuousOn r_neg (surf2Carrier K'.n tris_D_neg \ {p_neg}) ∧
         Set.MapsTo r_neg (surf2Carrier K'.n tris_D_neg \ {p_neg})
           (surf2Carrier K'.n tris_rem ∩ surf2Carrier K'.n tris_D_neg) ∧
         (∀ w ∈ surf2Carrier K'.n tris_rem ∩ surf2Carrier K'.n tris_D_neg, r_neg w = w) ∧
         ContinuousOn γ_pos (Set.Icc (0 : ℝ) 1) ∧
         γ_pos 0 = γ_pos 1 ∧
         Set.MapsTo γ_pos (Set.Icc (0 : ℝ) 1)
           (surf2Carrier K'.n tris_rem ∩ surf2Carrier K'.n tris_D_pos) ∧
         ¬ IsZHNullhomotopicLoopIn (surf2Carrier K'.n tris_rem) γ_pos ∧
         p_pos ∈ surf2Carrier K'.n tris_D_pos \ surf2Carrier K'.n tris_rem ∧
         ContinuousOn r_pos (surf2Carrier K'.n tris_D_pos \ {p_pos}) ∧
         Set.MapsTo r_pos (surf2Carrier K'.n tris_D_pos \ {p_pos})
           (surf2Carrier K'.n tris_rem ∩ surf2Carrier K'.n tris_D_pos) ∧
         (∀ w ∈ surf2Carrier K'.n tris_rem ∩ surf2Carrier K'.n tris_D_pos, r_pos w = w)) :=
by
  intro hPatchChi K₁ X₀₁ C_star K' X₀' ι_ref
    hClosed₁ hVerts₁ hClosed' hVerts' hSurg
  rcases hSurg with ⟨hCstar, hInj_ref, _hImg_ref,
    X₀_ref, tris_rem, tris_A_left, tris_A_right, tris_D_neg, tris_D_pos,
    R_neg, R_pos, I₁, I₂, γ_neg, γ_pos,
    hClosed_ref, hVerts_ref, hCorner, hEdgeSub, hTriPatch, hUniqueTri,
    _hClause11, _hClause12,
    C_star_ref, hCstar_ref, hStarCarr, hBystPres, hSurgRest⟩
  rcases hSurgRest with ⟨_htris_rem_ne,
    hPatch_Dneg, hPatch_Dpos, hPatch_Aleft, hPatch_Aright,
    hPerm_pre, hPerm_post, hDisj_Dverts,
    _hRneg_ne, _hRpos_ne, _hDisj_R, _hCard_Rneg, _hCard_Rpos, _hDisj_Rverts,
    hVinter_pre, hVinter_post, hEinter_pre, hEinter_post,
    hRneg_sub, hRpos_sub,
    _hI1_ne, _hI2_ne, hDisj_I, hDisj_Iverts, hCard_I1, hCard_I2,
    hVinter_A, hEinter_A, _hDisj_Atris,
    hCont_neg, hLoop_neg, hMaps_neg, hEss_neg,
    hCont_pos, hLoop_pos, hMaps_pos, hEss_pos,
    ⟨p_neg, hp_neg, r_neg, hrCont_neg, hrMaps_neg, hrId_neg⟩,
    ⟨p_pos, hp_pos, r_pos, hrCont_pos, hrMaps_pos, hrId_pos⟩⟩

  
  have hAdjSymm : ∀ {N : ℕ} {tris : List (Finset (Fin N))} {a b : Fin N},
      fc1SurfAdj tris a b → fc1SurfAdj tris b a := by
    rintro _ _ _ _ ⟨f, hf, ha, hb⟩
    exact ⟨f, hf, hb, ha⟩

  have hWalkSymm : ∀ {N : ℕ} {tris : List (Finset (Fin N))} {a b : Fin N},
      Relation.ReflTransGen (fc1SurfAdj tris) a b →
      Relation.ReflTransGen (fc1SurfAdj tris) b a := by
    intro N tris a b hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.head (hAdjSymm hbc) ih

  have hTriMemProps : ∀ (M : ZHCombMan3) (X : Finset (Fin M.n)) (f : Finset (Fin M.n)),
      f ∈ fc1SurfTris M X →
      f ⊆ X ∧ f.card = 3 ∧ ∃ t ∈ M.tets, f ⊆ zhTetFinset t := by
    intro M X f hf
    unfold fc1SurfTris at hf
    rcases List.mem_filter.mp hf with ⟨hf_pow, ht_dec⟩
    rcases Finset.mem_powersetCard.mp (Finset.mem_toList.mp hf_pow) with ⟨hfX, hf3⟩
    exact ⟨hfX, hf3, of_decide_eq_true ht_dec⟩

  have hCompBasic : ∀ (M : ZHCombMan3) (X C : Finset (Fin M.n)),
      C ∈ fc1SurfComps M X →
      C.Nonempty ∧ C ⊆ X ∧ ∀ v ∈ C, fc1CompVerts M X v = C := by
    intro M X C hC
    rcases Finset.mem_image.mp hC with ⟨u₀, hu₀X, rfl⟩
    have hu₀_mem : u₀ ∈ fc1CompVerts M X u₀ := by
      unfold fc1CompVerts
      exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
        ⟨hu₀X, Relation.ReflTransGen.refl⟩
    refine ⟨⟨u₀, hu₀_mem⟩, ?_, ?_⟩
    · intro w hw
      unfold fc1CompVerts at hw
      exact ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hw).1
    · intro v hv
      unfold fc1CompVerts at hv ⊢
      have hv_walk : Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris M X)) u₀ v :=
        ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hv).2
      ext w
      simp only [@Finset.mem_filter _ _ (Classical.decPred _)]
      constructor
      · rintro ⟨hwX, hvw⟩
        exact ⟨hwX, hv_walk.trans hvw⟩
      · rintro ⟨hwX, huw⟩
        exact ⟨hwX, (hWalkSymm hv_walk).trans huw⟩

  have hCompEqOfInter : ∀ (M : ZHCombMan3) (X C₁ C₂ : Finset (Fin M.n)) (v : Fin M.n),
      C₁ ∈ fc1SurfComps M X → C₂ ∈ fc1SurfComps M X → v ∈ C₁ → v ∈ C₂ → C₁ = C₂ := by
    intro M X C₁ C₂ v hC₁ hC₂ hv₁ hv₂
    rw [← (hCompBasic M X C₁ hC₁).2.2 v hv₁, ← (hCompBasic M X C₂ hC₂).2.2 v hv₂]

  have hCompDisj : ∀ (M : ZHCombMan3) (X C₁ C₂ : Finset (Fin M.n)),
      C₁ ∈ fc1SurfComps M X → C₂ ∈ fc1SurfComps M X → C₁ ≠ C₂ → Disjoint C₁ C₂ := by
    intro M X C₁ C₂ hC₁ hC₂ hNe
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    exact hNe (hCompEqOfInter M X C₁ C₂ v hC₁ hC₂ hv₁ hv₂)

  have hTriSubComp : ∀ (M : ZHCombMan3) (X C f : Finset (Fin M.n)) (a : Fin M.n),
      C ∈ fc1SurfComps M X → f ∈ fc1SurfTris M X → a ∈ f → a ∈ C → f ⊆ C := by
    intro M X C f a hC hf ha_f ha_C b hb_f
    rw [← (hCompBasic M X C hC).2.2 a ha_C]
    unfold fc1CompVerts
    exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
      ⟨(hTriMemProps M X f hf).1 hb_f, Relation.ReflTransGen.single ⟨f, hf, ha_f, hb_f⟩⟩

  have hCompSurfVerts : ∀ (M : ZHCombMan3) (X C : Finset (Fin M.n)),
      surf2Verts M.n (fc1SurfTris M X) = X →
      C ∈ fc1SurfComps M X →
      surf2Verts M.n ((fc1SurfTris M X).filter (fun f => decide (f ⊆ C))) = C := by
    intro M X C hV hC
    ext v
    simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_filter,
      decide_eq_true_eq]
    constructor
    · rintro ⟨f, ⟨_, hfC⟩, hvf⟩
      exact hfC hvf
    · intro hvC
      have hvX : v ∈ surf2Verts M.n (fc1SurfTris M X) := by
        rw [hV]
        exact (hCompBasic M X C hC).2.1 hvC
      simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and] at hvX
      rcases hvX with ⟨f, hf, hvf⟩
      exact ⟨f, ⟨hf, hTriSubComp M X C f v hC hf hvf hvC⟩, hvf⟩

  
  have hSingleInSimplex : ∀ (N : ℕ) (s : Finset (Fin N)) (v : Fin N),
      v ∈ s → Pi.single v (1 : ℝ) ∈ zhSimplexCarrier N s := by
    intro N s v hvs
    refine ⟨?_, ?_, ?_⟩
    · intro i
      by_cases h : i = v
      · subst h; simp
      · rw [Pi.single_eq_of_ne h]
    · rw [Fintype.sum_eq_single v (fun i hi => Pi.single_eq_of_ne hi 1), Pi.single_eq_same]
    · intro i his
      have hne : i ≠ v := fun h => his (h ▸ hvs)
      exact Pi.single_eq_of_ne hne 1

  have hSimplexMono : ∀ (N : ℕ) {s₁ s₂ : Finset (Fin N)},
      s₁ ⊆ s₂ → zhSimplexCarrier N s₁ ⊆ zhSimplexCarrier N s₂ := by
    intro N s₁ s₂ hsub w hw
    exact ⟨hw.1, hw.2.1, fun i hi2 => hw.2.2 i (fun hi1 => hi2 (hsub hi1))⟩

  have hRefTriInCarrier : ∀ {f' : Finset (Fin K'.n)},
      f' ∈ fc1SurfTris K' X₀_ref → zhSimplexCarrier K'.n f' ⊆ K'.carrier := by
    intro f' hf' w hw
    rcases (hTriMemProps K' X₀_ref f' hf').2.2 with ⟨t, ht, hf_sub⟩
    exact ⟨t, ht, hSimplexMono K'.n hf_sub hw⟩

  have hRefVertInCarrier : ∀ {v' : Fin K'.n},
      v' ∈ X₀_ref → Pi.single v' (1 : ℝ) ∈ K'.carrier := by
    intro v' hv'
    have hv_sv : v' ∈ surf2Verts K'.n (fc1SurfTris K' X₀_ref) := hVerts_ref.symm ▸ hv'
    simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and] at hv_sv
    rcases hv_sv with ⟨f', hf', hvf'⟩
    exact hRefTriInCarrier hf' (hSingleInSimplex K'.n f' v' hvf')

  let vSupp : Fin K'.n → Finset (Fin K₁.n) := fun v' =>
    @Finset.filter (Fin K₁.n) (fun i => ι_ref (Pi.single v' 1) i ≠ 0)
      (Classical.decPred _) Finset.univ

  let refComp : Finset (Fin K₁.n) → Finset (Fin K'.n) := fun C =>
    X₀_ref.filter (fun v' => vSupp v' ⊆ C)

  have mem_vSupp : ∀ (v' : Fin K'.n) (i : Fin K₁.n),
      i ∈ vSupp v' ↔ ι_ref (Pi.single v' 1) i ≠ 0 := by
    intro v' i
    dsimp only [vSupp]
    simp only [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_univ, true_and]

  have hRefVertOldTri : ∀ {v' : Fin K'.n}, v' ∈ X₀_ref →
      ∃ f_old ∈ fc1SurfTris K₁ X₀₁,
        ι_ref (Pi.single v' 1) ∈ zhSimplexCarrier K₁.n f_old := by
    intro v' hv'
    have hv_sv : v' ∈ surf2Verts K'.n (fc1SurfTris K' X₀_ref) := hVerts_ref.symm ▸ hv'
    simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and] at hv_sv
    rcases hv_sv with ⟨f', hf', hvf'⟩
    rcases (hUniqueTri f' hf').exists with ⟨f_old, hf_old, hImg_sub⟩
    exact ⟨f_old, hf_old, hImg_sub ⟨Pi.single v' 1, hSingleInSimplex K'.n f' v' hvf', rfl⟩⟩

  have hvSupp_nonempty : ∀ {v' : Fin K'.n}, v' ∈ X₀_ref → (vSupp v').Nonempty := by
    intro v' hv'
    rcases hRefVertOldTri hv' with ⟨f_old, _, hw_carr⟩
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    have hZero : ∀ i : Fin K₁.n, ι_ref (Pi.single v' 1) i = 0 := by
      intro i
      by_contra hne
      have hi : i ∈ vSupp v' := (mem_vSupp v' i).mpr hne
      rw [hEmpty] at hi
      exact Finset.notMem_empty i hi
    have hSum0 : ∑ i : Fin K₁.n, ι_ref (Pi.single v' 1) i = 0 :=
      Finset.sum_eq_zero (fun i _ => hZero i)
    linarith [hw_carr.2.1, hSum0]

  have hvSupp_carr_iff : ∀ {v' : Fin K'.n}, v' ∈ X₀_ref →
      ∀ (s : Finset (Fin K₁.n)),
        ι_ref (Pi.single v' 1) ∈ zhSimplexCarrier K₁.n s ↔ vSupp v' ⊆ s := by
    intro v' hv' s
    rcases hRefVertOldTri hv' with ⟨f_old, _, hw_carr⟩
    constructor
    · intro hws i hi
      by_contra his
      exact (mem_vSupp v' i).mp hi (hws.2.2 i his)
    · intro hsub
      refine ⟨hw_carr.1, hw_carr.2.1, fun i his => ?_⟩
      by_contra hne
      exact his (hsub ((mem_vSupp v' i).mpr hne))

  have hvSupp_eq_singleton_iff : ∀ {v' : Fin K'.n}, v' ∈ X₀_ref →
      ∀ (a : Fin K₁.n),
        ι_ref (Pi.single v' 1) = Pi.single a 1 ↔ vSupp v' = {a} := by
    intro v' hv' a
    constructor
    · intro hEq
      ext i
      rw [mem_vSupp, hEq, Finset.mem_singleton]
      by_cases hia : i = a
      · subst hia; simp
      · simp [hia]
    · intro hSing
      have hw_a : ι_ref (Pi.single v' 1) ∈ zhSimplexCarrier K₁.n {a} :=
        (hvSupp_carr_iff hv' {a}).mpr (le_of_eq hSing)
      have hwa_eq : ι_ref (Pi.single v' 1) a = 1 := by
        have hsum := hw_a.2.1
        rw [Fintype.sum_eq_single a (fun i hia => hw_a.2.2 i (Finset.notMem_singleton.mpr hia))]
          at hsum
        exact hsum
      funext i
      by_cases hia : i = a
      · subst hia; rw [hwa_eq, Pi.single_eq_same]
      · rw [hw_a.2.2 i (Finset.notMem_singleton.mpr hia), Pi.single_eq_of_ne hia]

  have hCarrSub_iff : ∀ {s' : Finset (Fin K'.n)}, s' ⊆ X₀_ref →
      ∀ (s : Finset (Fin K₁.n)),
        ι_ref '' zhSimplexCarrier K'.n s' ⊆ zhSimplexCarrier K₁.n s ↔
          s'.biUnion vSupp ⊆ s := by
    intro s' hs' s
    rw [Finset.biUnion_subset]
    constructor
    · intro hImg v' hv'
      exact (hvSupp_carr_iff (hs' hv') s).mp
        (hImg ⟨Pi.single v' 1, hSingleInSimplex K'.n s' v' hv', rfl⟩)
    · rintro hVerts _ ⟨z, hz, rfl⟩
      have hz_decomp : z = ∑ v' ∈ s', (z v') • Pi.single v' (1 : ℝ) := by
        funext j
        rw [Finset.sum_apply]
        simp only [Pi.smul_apply, smul_eq_mul]
        by_cases hj : j ∈ s'
        · rw [Finset.sum_eq_single j]
          · simp
          · intro v' _ hvj
            rw [Pi.single_eq_of_ne (Ne.symm hvj), mul_zero]
          · intro hj_not; exact False.elim (hj_not hj)
        · rw [hz.2.2 j hj, Finset.sum_eq_zero]
          intro v' hv'
          have hjv : j ≠ v' := fun h => hj (h ▸ hv')
          rw [Pi.single_eq_of_ne hjv, mul_zero]
      have hMap : ι_ref z = ∑ v' ∈ s', (z v') • ι_ref (Pi.single v' 1) := by
        conv_lhs => rw [hz_decomp]
        rw [map_sum]
        exact Finset.sum_congr rfl (fun v' _ => map_smul ι_ref (z v') (Pi.single v' 1))
      have hz_sum_s' : ∑ v' ∈ s', z v' = 1 := by
        have hsub_sum : ∑ v' ∈ s', z v' = ∑ v' : Fin K'.n, z v' :=
          Finset.sum_subset (Finset.subset_univ s') (fun v' _ hv' => hz.2.2 v' hv')
        rw [hsub_sum, hz.2.1]
      refine ⟨?_, ?_, ?_⟩
      · intro i
        rw [hMap, Finset.sum_apply]
        refine Finset.sum_nonneg (fun v' hv' => ?_)
        simp only [Pi.smul_apply, smul_eq_mul]
        exact mul_nonneg (hz.1 v') (((hvSupp_carr_iff (hs' hv') s).mpr (hVerts v' hv')).1 i)
      · rw [hMap]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_comm]
        have hEach : ∀ v' ∈ s',
            (∑ i : Fin K₁.n, z v' * ι_ref (Pi.single v' 1) i) = z v' := by
          intro v' hv'
          rw [← Finset.mul_sum, ((hvSupp_carr_iff (hs' hv') s).mpr (hVerts v' hv')).2.1, mul_one]
        rw [Finset.sum_congr rfl hEach, hz_sum_s']
      · intro i his
        rw [hMap, Finset.sum_apply]
        refine Finset.sum_eq_zero (fun v' hv' => ?_)
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [((hvSupp_carr_iff (hs' hv') s).mpr (hVerts v' hv')).2.2 i his, mul_zero]

  have hEdgeSuppCard : ∀ {e' : Finset (Fin K'.n)},
      e' ∈ surf2Edges K'.n (fc1SurfTris K' X₀_ref) →
      e' ⊆ X₀_ref ∧ ((e'.biUnion vSupp).card = 2 ∨ (e'.biUnion vSupp).card = 3) := by
    intro e' he'
    simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at he'
    rcases he' with ⟨he'_card, f', hf', he'_sub⟩
    have hf'_X : f' ⊆ X₀_ref := (hTriMemProps K' X₀_ref f' hf').1
    have he'_X : e' ⊆ X₀_ref := he'_sub.trans hf'_X
    rcases (hUniqueTri f' hf').exists with ⟨f_old, hf_old, hImg_sub⟩
    have hf_old3 : f_old.card = 3 := (hTriMemProps K₁ X₀₁ f_old hf_old).2.1
    have hSe_sub : e'.biUnion vSupp ⊆ f_old :=
      (Finset.biUnion_subset.mpr (fun u hu => Finset.subset_biUnion_of_mem vSupp (he'_sub hu))).trans
        ((hCarrSub_iff hf'_X f_old).mp hImg_sub)
    have hCard_le3 : (e'.biUnion vSupp).card ≤ 3 :=
      hf_old3 ▸ Finset.card_le_card hSe_sub
    have hCard_ge2 : 2 ≤ (e'.biUnion vSupp).card := by
      by_contra hlt2
      rcases Finset.card_eq_two.mp he'_card with ⟨u', v', huv_ne, rfl⟩
      have hu'_X : u' ∈ X₀_ref := he'_X (Finset.mem_insert_self u' {v'})
      have hv'_X : v' ∈ X₀_ref :=
        he'_X (Finset.mem_insert_of_mem (Finset.mem_singleton_self v'))
      have hu_sub : vSupp u' ⊆ ({u', v'} : Finset (Fin K'.n)).biUnion vSupp :=
        Finset.subset_biUnion_of_mem vSupp (Finset.mem_insert_self u' {v'})
      have hv_sub : vSupp v' ⊆ ({u', v'} : Finset (Fin K'.n)).biUnion vSupp :=
        Finset.subset_biUnion_of_mem vSupp
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self v'))
      have hu_pos : 1 ≤ (vSupp u').card := Finset.one_le_card.mpr (hvSupp_nonempty hu'_X)
      have hSe_le1 : (({u', v'} : Finset (Fin K'.n)).biUnion vSupp).card ≤ 1 := by omega
      have hSe_eq1 : (({u', v'} : Finset (Fin K'.n)).biUnion vSupp).card = 1 :=
        le_antisymm hSe_le1 (le_trans hu_pos (Finset.card_le_card hu_sub))
      rcases Finset.card_eq_one.mp hSe_eq1 with ⟨a, ha_eq⟩
      have hu_eq : vSupp u' = {a} := by
        apply Finset.eq_of_subset_of_card_le (ha_eq ▸ hu_sub)
        rw [Finset.card_singleton]; exact hu_pos
      have hv_pos : 1 ≤ (vSupp v').card := Finset.one_le_card.mpr (hvSupp_nonempty hv'_X)
      have hv_eq : vSupp v' = {a} := by
        apply Finset.eq_of_subset_of_card_le (ha_eq ▸ hv_sub)
        rw [Finset.card_singleton]; exact hv_pos
      have hImg_u : ι_ref (Pi.single u' 1) = Pi.single a 1 :=
        (hvSupp_eq_singleton_iff hu'_X a).mpr hu_eq
      have hImg_v : ι_ref (Pi.single v' 1) = Pi.single a 1 :=
        (hvSupp_eq_singleton_iff hv'_X a).mpr hv_eq
      have hSingleEq :=
        hInj_ref (hRefVertInCarrier hu'_X) (hRefVertInCarrier hv'_X) (hImg_u.trans hImg_v.symm)
      have hEval := congr_fun hSingleEq u'
      rw [Pi.single_eq_same, Pi.single_eq_of_ne huv_ne] at hEval
      norm_num at hEval
    exact ⟨he'_X, by omega⟩

  
  have hPatchWalkLift : ∀ {f_old : Finset (Fin K₁.n)}, f_old ∈ fc1SurfTris K₁ X₀₁ →
      ∀ {v₁' v₂' : Fin K'.n}, v₁' ∈ X₀_ref → v₂' ∈ X₀_ref →
        vSupp v₁' ⊆ f_old → vSupp v₂' ⊆ f_old →
        Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris K' X₀_ref)) v₁' v₂' := by
    intro f_old hf_old v₁' v₂' hv₁ hv₂ hs₁ hs₂
    have hTP := hTriPatch f_old hf_old
    have hConn := hTP.1.2.2.2.2.2.1.2
    have hVertEq := hTP.2.1
    have hm₁ : v₁' ∈ surf2Verts K'.n ((fc1SurfTris K' X₀_ref).filter
        (fun f' => @decide (ι_ref '' zhSimplexCarrier K'.n f' ⊆ zhSimplexCarrier K₁.n f_old)
          (Classical.propDecidable _))) := by
      rw [hVertEq]
      exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
        ⟨hv₁, (hvSupp_carr_iff hv₁ f_old).mpr hs₁⟩
    have hm₂ : v₂' ∈ surf2Verts K'.n ((fc1SurfTris K' X₀_ref).filter
        (fun f' => @decide (ι_ref '' zhSimplexCarrier K'.n f' ⊆ zhSimplexCarrier K₁.n f_old)
          (Classical.propDecidable _))) := by
      rw [hVertEq]
      exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
        ⟨hv₂, (hvSupp_carr_iff hv₂ f_old).mpr hs₂⟩
    refine Relation.ReflTransGen.mono (fun a b hab => ?_) _ _ (hConn v₁' hm₁ v₂' hm₂)
    rcases hab with ⟨c, hc, ha, hb⟩
    exact ⟨c, (List.mem_filter.mp hc).1, ha, hb⟩

  have hrefComp_mem : ∀ {C : Finset (Fin K₁.n)},
      C ∈ fc1SurfComps K₁ X₀₁ → refComp C ∈ fc1SurfComps K' X₀_ref := by
    intro C hC
    rcases (hCompBasic K₁ X₀₁ C hC).1 with ⟨u₀, hu₀C⟩
    have hu₀X : u₀ ∈ X₀₁ := (hCompBasic K₁ X₀₁ C hC).2.1 hu₀C
    rcases (hCorner u₀ hu₀X).exists with ⟨v₀', hv₀'_X, hv₀'_img⟩
    have hv₀'_supp : vSupp v₀' = {u₀} := (hvSupp_eq_singleton_iff hv₀'_X u₀).mp hv₀'_img
    have hEqComp : refComp C = fc1CompVerts K' X₀_ref v₀' := by
      apply Finset.Subset.antisymm
      · intro v' hv'
        rcases Finset.mem_filter.mp hv' with ⟨hv'_X, hv'_subC⟩
        have hv_sv : v' ∈ surf2Verts K'.n (fc1SurfTris K' X₀_ref) := hVerts_ref.symm ▸ hv'_X
        simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and] at hv_sv
        rcases hv_sv with ⟨f', hf', hvf'⟩
        rcases (hUniqueTri f' hf').exists with ⟨f_old, hf_old, hImg_sub⟩
        have hv_sub_fold : vSupp v' ⊆ f_old :=
          (Finset.subset_biUnion_of_mem vSupp hvf').trans
            ((hCarrSub_iff (hTriMemProps K' X₀_ref f' hf').1 f_old).mp hImg_sub)
        rcases hvSupp_nonempty hv'_X with ⟨x, hx_supp⟩
        have hx_fold : x ∈ f_old := hv_sub_fold hx_supp
        have hx_C : x ∈ C := hv'_subC hx_supp
        have hx_walk : Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris K₁ X₀₁)) u₀ x := by
          have hx_comp : x ∈ fc1CompVerts K₁ X₀₁ u₀ := by
            rw [(hCompBasic K₁ X₀₁ C hC).2.2 u₀ hu₀C]
            exact hx_C
          unfold fc1CompVerts at hx_comp
          exact ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hx_comp).2
        have hCornerWalk : ∀ {y : Fin K₁.n},
            Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris K₁ X₀₁)) u₀ y →
            ∀ {vy' : Fin K'.n}, vy' ∈ X₀_ref → vSupp vy' = {y} →
            Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris K' X₀_ref)) v₀' vy' := by
          intro y huy
          induction huy with
          | refl =>
            intro vy' hvy'_X hvy'_supp
            have hvy'_img : ι_ref (Pi.single vy' 1) = Pi.single u₀ 1 :=
              (hvSupp_eq_singleton_iff hvy'_X u₀).mpr hvy'_supp
            have hEq_v : vy' = v₀' :=
              (hCorner u₀ hu₀X).unique ⟨hvy'_X, hvy'_img⟩ ⟨hv₀'_X, hv₀'_img⟩
            subst hEq_v
            exact Relation.ReflTransGen.refl
          | @tail b c _ hbc ih =>
            intro vc' hvc'_X hvc'_supp
            rcases hbc with ⟨g_old, hg_old, hb_g, hc_g⟩
            have hb_X : b ∈ X₀₁ := (hTriMemProps K₁ X₀₁ g_old hg_old).1 hb_g
            rcases (hCorner b hb_X).exists with ⟨vb', hvb'_X, hvb'_img⟩
            have hvb'_supp : vSupp vb' = {b} :=
              (hvSupp_eq_singleton_iff hvb'_X b).mp hvb'_img
            have h1 := ih hvb'_X hvb'_supp
            have h2 := hPatchWalkLift hg_old hvb'_X hvc'_X
              (hvb'_supp.symm ▸ Finset.singleton_subset_iff.mpr hb_g)
              (hvc'_supp.symm ▸ Finset.singleton_subset_iff.mpr hc_g)
            exact h1.trans h2
        have hx_X : x ∈ X₀₁ := (hCompBasic K₁ X₀₁ C hC).2.1 hx_C
        rcases (hCorner x hx_X).exists with ⟨vx', hvx'_X, hvx'_img⟩
        have hvx'_supp : vSupp vx' = {x} := (hvSupp_eq_singleton_iff hvx'_X x).mp hvx'_img
        have hWalk1 := hCornerWalk hx_walk hvx'_X hvx'_supp
        have hWalk2 := hPatchWalkLift hf_old hvx'_X hv'_X
          (hvx'_supp.symm ▸ Finset.singleton_subset_iff.mpr hx_fold) hv_sub_fold
        unfold fc1CompVerts
        exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
          ⟨hv'_X, hWalk1.trans hWalk2⟩
      · intro v' hv'
        unfold fc1CompVerts at hv'
        rcases (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hv' with ⟨hv'_X, hWalk⟩
        refine Finset.mem_filter.mpr ⟨hv'_X, ?_⟩
        have hPreserve : ∀ {a' b' : Fin K'.n},
            Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris K' X₀_ref)) a' b' →
            a' ∈ X₀_ref → vSupp a' ⊆ C → vSupp b' ⊆ C := by
          intro a' b' hab
          induction hab with
          | refl => intro _ ha_sub; exact ha_sub
          | @tail c' d' _ hcd ih =>
            intro ha_X ha_sub
            rcases hcd with ⟨f', hf', hc_f', hd_f'⟩
            have hf'_X : f' ⊆ X₀_ref := (hTriMemProps K' X₀_ref f' hf').1
            have hc_X : c' ∈ X₀_ref := hf'_X hc_f'
            have hc_sub : vSupp c' ⊆ C := ih ha_X ha_sub
            rcases (hUniqueTri f' hf').exists with ⟨f_old, hf_old, hImg_sub⟩
            have hf'_fold : f'.biUnion vSupp ⊆ f_old := (hCarrSub_iff hf'_X f_old).mp hImg_sub
            rcases hvSupp_nonempty hc_X with ⟨y, hy_supp⟩
            have hy_fold : y ∈ f_old :=
              hf'_fold (Finset.mem_biUnion.mpr ⟨c', hc_f', hy_supp⟩)
            have hfold_C : f_old ⊆ C :=
              hTriSubComp K₁ X₀₁ C f_old y hC hf_old hy_fold (hc_sub hy_supp)
            exact (Finset.subset_biUnion_of_mem vSupp hd_f').trans (hf'_fold.trans hfold_C)
        exact hPreserve hWalk hv₀'_X (hv₀'_supp.symm ▸ Finset.singleton_subset_iff.mpr hu₀C)
    rw [hEqComp]
    exact Finset.mem_image_of_mem _ hv₀'_X

  have hrefComp_inj : ∀ {C₁ C₂ : Finset (Fin K₁.n)},
      C₁ ∈ fc1SurfComps K₁ X₀₁ → C₂ ∈ fc1SurfComps K₁ X₀₁ →
      refComp C₁ = refComp C₂ → C₁ = C₂ := by
    intro C₁ C₂ hC₁ hC₂ hEq
    rcases (hCompBasic K₁ X₀₁ C₁ hC₁).1 with ⟨u₁, hu₁C₁⟩
    have hu₁X : u₁ ∈ X₀₁ := (hCompBasic K₁ X₀₁ C₁ hC₁).2.1 hu₁C₁
    rcases (hCorner u₁ hu₁X).exists with ⟨v₁', hv₁'_X, hv₁'_img⟩
    have hv₁'_supp : vSupp v₁' = {u₁} := (hvSupp_eq_singleton_iff hv₁'_X u₁).mp hv₁'_img
    have hv₁'_in1 : v₁' ∈ refComp C₁ :=
      Finset.mem_filter.mpr ⟨hv₁'_X, hv₁'_supp.symm ▸ Finset.singleton_subset_iff.mpr hu₁C₁⟩
    rw [hEq] at hv₁'_in1
    have hu₁C₂ : u₁ ∈ C₂ :=
      Finset.singleton_subset_iff.mp (hv₁'_supp ▸ (Finset.mem_filter.mp hv₁'_in1).2)
    exact hCompEqOfInter K₁ X₀₁ C₁ C₂ u₁ hC₁ hC₂ hu₁C₁ hu₁C₂

  have hrefComp_surj : ∀ {C_r : Finset (Fin K'.n)},
      C_r ∈ fc1SurfComps K' X₀_ref →
      ∃ C ∈ fc1SurfComps K₁ X₀₁, refComp C = C_r := by
    intro C_r hCr
    rcases (hCompBasic K' X₀_ref C_r hCr).1 with ⟨v₀', hv₀'_Cr⟩
    have hv₀'_X : v₀' ∈ X₀_ref := (hCompBasic K' X₀_ref C_r hCr).2.1 hv₀'_Cr
    have hv_sv : v₀' ∈ surf2Verts K'.n (fc1SurfTris K' X₀_ref) := hVerts_ref.symm ▸ hv₀'_X
    simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and] at hv_sv
    rcases hv_sv with ⟨f', hf', hvf'⟩
    rcases (hUniqueTri f' hf').exists with ⟨f_old, hf_old, hImg_sub⟩
    have hv₀'_fold : vSupp v₀' ⊆ f_old :=
      (Finset.subset_biUnion_of_mem vSupp hvf').trans
        ((hCarrSub_iff (hTriMemProps K' X₀_ref f' hf').1 f_old).mp hImg_sub)
    rcases hvSupp_nonempty hv₀'_X with ⟨x₀, hx₀_supp⟩
    have hx₀_fold : x₀ ∈ f_old := hv₀'_fold hx₀_supp
    have hx₀_X : x₀ ∈ X₀₁ := (hTriMemProps K₁ X₀₁ f_old hf_old).1 hx₀_fold
    let C := fc1CompVerts K₁ X₀₁ x₀
    have hC_mem : C ∈ fc1SurfComps K₁ X₀₁ := Finset.mem_image_of_mem _ hx₀_X
    have hx₀_C : x₀ ∈ C := by
      dsimp only [C]; unfold fc1CompVerts
      exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
        ⟨hx₀_X, Relation.ReflTransGen.refl⟩
    have hfold_C : f_old ⊆ C := hTriSubComp K₁ X₀₁ C f_old x₀ hC_mem hf_old hx₀_fold hx₀_C
    have hv₀'_refC : v₀' ∈ refComp C :=
      Finset.mem_filter.mpr ⟨hv₀'_X, hv₀'_fold.trans hfold_C⟩
    exact ⟨C, hC_mem,
      hCompEqOfInter K' X₀_ref (refComp C) C_r v₀' (hrefComp_mem hC_mem) hCr hv₀'_refC hv₀'_Cr⟩

  have hrefComp_star : refComp C_star = C_star_ref := by
    rcases (hCompBasic K₁ X₀₁ C_star hCstar).1 with ⟨u_s, hu_s_C⟩
    have hu_s_X : u_s ∈ X₀₁ := (hCompBasic K₁ X₀₁ C_star hCstar).2.1 hu_s_C
    rcases (hCorner u_s hu_s_X).exists with ⟨v_s', hv_s'_X, hv_s'_img⟩
    have hv_s'_supp : vSupp v_s' = {u_s} :=
      (hvSupp_eq_singleton_iff hv_s'_X u_s).mp hv_s'_img
    have hu_sv : u_s ∈ surf2Verts K₁.n (fc1SurfTris K₁ X₀₁) := hVerts₁.symm ▸ hu_s_X
    simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and] at hu_sv
    rcases hu_sv with ⟨f_s, hf_s, hu_fs⟩
    have hfs_sub : f_s ⊆ C_star :=
      hTriSubComp K₁ X₀₁ C_star f_s u_s hCstar hf_s hu_fs hu_s_C
    have hPtInOld : Pi.single u_s (1 : ℝ) ∈
        surf2Carrier K₁.n ((fc1SurfTris K₁ X₀₁).filter (fun f => decide (f ⊆ C_star))) := by
      refine ⟨f_s, List.mem_filter.mpr ⟨hf_s, decide_eq_true hfs_sub⟩, ?_⟩
      exact hSingleInSimplex K₁.n f_s u_s hu_fs
    rw [← hStarCarr] at hPtInOld
    rcases hPtInOld with ⟨z, ⟨f', hf'_filt, hz_f'⟩, hz_img⟩
    rcases List.mem_filter.mp hf'_filt with ⟨hf'_mem, hf'_sub_dec⟩
    have hf'_sub : f' ⊆ C_star_ref := of_decide_eq_true hf'_sub_dec
    have hz_carr : z ∈ K'.carrier := hRefTriInCarrier hf'_mem hz_f'
    have hz_eq : z = Pi.single v_s' 1 :=
      hInj_ref hz_carr (hRefVertInCarrier hv_s'_X) (hz_img.trans hv_s'_img.symm)
    have hvs_in_f' : v_s' ∈ f' := by
      by_contra hnot
      have h0 : z v_s' = 0 := hz_f'.2.2 v_s' hnot
      rw [hz_eq, Pi.single_eq_same] at h0
      norm_num at h0
    have hvs_in_star_ref : v_s' ∈ C_star_ref := hf'_sub hvs_in_f'
    have hvs_in_ref_star : v_s' ∈ refComp C_star :=
      Finset.mem_filter.mpr
        ⟨hv_s'_X, hv_s'_supp.symm ▸ Finset.singleton_subset_iff.mpr hu_s_C⟩
    exact hCompEqOfInter K' X₀_ref (refComp C_star) C_star_ref v_s'
      (hrefComp_mem hCstar) hCstar_ref hvs_in_ref_star hvs_in_star_ref

  
  have hRefChiGen : ∀ {C : Finset (Fin K₁.n)}, C ∈ fc1SurfComps K₁ X₀₁ →
      fc1edCompChi K' X₀_ref (refComp C) = fc1edCompChi K₁ X₀₁ C ∧
      fc1CompGenus K' X₀_ref (refComp C) = fc1CompGenus K₁ X₀₁ C := by
    intro C hC
    let C_r := refComp C
    have hCr_comp : C_r ∈ fc1SurfComps K' X₀_ref := hrefComp_mem hC
    let tris_C := (fc1SurfTris K₁ X₀₁).filter (fun f => decide (f ⊆ C))
    let F_old := tris_C.toFinset
    let E_old := surf2Edges K₁.n tris_C
    let tris_Cr := (fc1SurfTris K' X₀_ref).filter (fun f' => decide (f' ⊆ C_r))
    let F_new := tris_Cr.toFinset
    let E_new := surf2Edges K'.n tris_Cr

    have hFold_card : F_old.card = tris_C.length :=
      List.toFinset_card_of_nodup (hClosed₁.2.1.filter _)
    have hFnew_card : F_new.card = tris_Cr.length :=
      List.toFinset_card_of_nodup (hClosed_ref.2.1.filter _)

    have hFold_mem : ∀ {f : Finset (Fin K₁.n)},
        f ∈ F_old ↔ f ∈ fc1SurfTris K₁ X₀₁ ∧ f ⊆ C := by
      intro f
      simp only [F_old, tris_C, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]

    have hEold_mem : ∀ {e : Finset (Fin K₁.n)},
        e ∈ E_old ↔ e ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀₁) ∧ e ⊆ C := by
      intro e
      simp only [E_old, surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and,
        tris_C, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨he2, f, ⟨hf, hfC⟩, hef⟩
        exact ⟨⟨he2, f, hf, hef⟩, hef.trans hfC⟩
      · rintro ⟨⟨he2, f, hf, hef⟩, heC⟩
        have he_ne : e.Nonempty := Finset.card_pos.mp (by omega)
        rcases he_ne with ⟨x, hxe⟩
        exact ⟨he2, f, ⟨hf, hTriSubComp K₁ X₀₁ C f x hC hf (hef hxe) (heC hxe)⟩, hef⟩

    have hCr_sub_iff : ∀ {s' : Finset (Fin K'.n)},
        s' ⊆ C_r ↔ s' ⊆ X₀_ref ∧ s'.biUnion vSupp ⊆ C := by
      intro s'
      rw [Finset.biUnion_subset]
      constructor
      · intro hs'
        refine ⟨fun v' hv' => (Finset.mem_filter.mp (hs' hv')).1,
          fun v' hv' => (Finset.mem_filter.mp (hs' hv')).2⟩
      · rintro ⟨hs'X, hs'C⟩ v' hv'
        exact Finset.mem_filter.mpr ⟨hs'X hv', hs'C v' hv'⟩

    have hFnew_mem : ∀ {f' : Finset (Fin K'.n)},
        f' ∈ F_new ↔ f' ∈ fc1SurfTris K' X₀_ref ∧ f'.biUnion vSupp ⊆ C := by
      intro f'
      simp only [F_new, tris_Cr, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      rw [hCr_sub_iff]
      constructor
      · rintro ⟨hf', _, hsub⟩; exact ⟨hf', hsub⟩
      · rintro ⟨hf', hsub⟩; exact ⟨hf', (hTriMemProps K' X₀_ref f' hf').1, hsub⟩

    have hEnew_mem : ∀ {e' : Finset (Fin K'.n)},
        e' ∈ E_new ↔ e' ∈ surf2Edges K'.n (fc1SurfTris K' X₀_ref) ∧ e'.biUnion vSupp ⊆ C := by
      intro e'
      simp only [E_new, surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and,
        tris_Cr, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨he'2, f', ⟨hf', hf'Cr⟩, he'f'⟩
        exact ⟨⟨he'2, f', hf', he'f'⟩, (hCr_sub_iff.mp (he'f'.trans hf'Cr)).2⟩
      · rintro ⟨⟨he'2, f', hf', he'f'⟩, he'C⟩
        have he'_ne : e'.Nonempty := Finset.card_pos.mp (by omega)
        rcases he'_ne with ⟨u', hu'e'⟩
        have hf'_X : f' ⊆ X₀_ref := (hTriMemProps K' X₀_ref f' hf').1
        have hu'_Cr : u' ∈ C_r := Finset.mem_filter.mpr
          ⟨hf'_X (he'f' hu'e'), (Finset.subset_biUnion_of_mem vSupp hu'e').trans he'C⟩
        exact ⟨he'2, f', ⟨hf', hTriSubComp K' X₀_ref C_r f' u' hCr_comp hf' (he'f' hu'e') hu'_Cr⟩,
          he'f'⟩

    
    have hCornerDegEq : ∀ {x : Fin K₁.n}, x ∈ C →
        (F_old.filter (fun f => x ∈ f)).card = (E_old.filter (fun e => x ∈ e)).card := by
      intro x hxC
      let F_x := F_old.filter (fun f => x ∈ f)
      let E_x := E_old.filter (fun e => x ∈ e)
      have hSwap :
          (∑ f ∈ F_x, ∑ e ∈ E_x, if e ⊆ f then (1 : ℕ) else 0) =
          (∑ e ∈ E_x, ∑ f ∈ F_x, if e ⊆ f then (1 : ℕ) else 0) := Finset.sum_comm
      have hLhs : (∑ f ∈ F_x, ∑ e ∈ E_x, if e ⊆ f then (1 : ℕ) else 0) = 2 * F_x.card := by
        have hEachF : ∀ f ∈ F_x,
            (∑ e ∈ E_x, if e ⊆ f then (1 : ℕ) else 0) = 2 := by
          intro f hf
          rw [← Finset.card_filter]
          rcases Finset.mem_filter.mp hf with ⟨hf_old, hxf⟩
          rcases hFold_mem.mp hf_old with ⟨hf_surf, hf_C⟩
          have hf3 : f.card = 3 := (hTriMemProps K₁ X₀₁ f hf_surf).2.1
          have herase2 : (f.erase x).card = 2 := by
            rw [Finset.card_erase_of_mem hxf, hf3]
          rcases Finset.card_eq_two.mp herase2 with ⟨y, z, hyz_ne, herase_eq⟩
          have hy_er : y ∈ f.erase x := herase_eq ▸ Finset.mem_insert_self y {z}
          have hz_er : z ∈ f.erase x :=
            herase_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z)
          have hyx : y ≠ x := (Finset.mem_erase.mp hy_er).1
          have hyf : y ∈ f := (Finset.mem_erase.mp hy_er).2
          have hzx : z ≠ x := (Finset.mem_erase.mp hz_er).1
          have hzf : z ∈ f := (Finset.mem_erase.mp hz_er).2
          let e₁ : Finset (Fin K₁.n) := {x, y}
          let e₂ : Finset (Fin K₁.n) := {x, z}
          have he₁₂_ne : e₁ ≠ e₂ := by
            intro hEq
            have hy_e₂ : y ∈ e₂ := hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
            rcases Finset.mem_insert.mp hy_e₂ with hy_eq_x | hy_eq_z
            · exact hyx hy_eq_x
            · exact hyz_ne (Finset.mem_singleton.mp hy_eq_z)
          have hPairEq : E_x.filter (fun e => e ⊆ f) = ({e₁, e₂} : Finset _) := by
            ext e
            simp only [Finset.mem_filter, E_x, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨⟨he_old, hxe⟩, hef⟩
              have he2 : e.card = 2 := (hEold_mem.mp he_old).1 |> fun h => by
                simp only [surf2Edges, Finset.mem_filter] at h; exact h.2.1
              have her1 : (e.erase x).card = 1 := by
                rw [Finset.card_erase_of_mem hxe, he2]
              rcases Finset.card_eq_one.mp her1 with ⟨w, hw_eq⟩
              have hw_er : w ∈ f.erase x :=
                Finset.erase_subset_erase x hef (hw_eq ▸ Finset.mem_singleton_self w)
              rw [herase_eq] at hw_er
              have he_ins : e = {x, w} := by
                rw [← Finset.insert_erase hxe, hw_eq]
              rcases Finset.mem_insert.mp hw_er with rfl | hwz
              · exact Or.inl he_ins
              · rw [Finset.mem_singleton.mp hwz] at he_ins
                exact Or.inr he_ins
            · rintro (rfl | rfl)
              · have he1_sub : e₁ ⊆ f := by
                  intro u hu
                  rcases Finset.mem_insert.mp hu with rfl | huy
                  · exact hxf
                  · exact Finset.mem_singleton.mp huy ▸ hyf
                refine ⟨⟨hEold_mem.mpr ⟨?_, he1_sub.trans hf_C⟩, Finset.mem_insert_self x {y}⟩,
                  he1_sub⟩
                simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨Finset.card_pair hyx.symm, f, hf_surf, he1_sub⟩
              · have he2_sub : e₂ ⊆ f := by
                  intro u hu
                  rcases Finset.mem_insert.mp hu with rfl | huz
                  · exact hxf
                  · exact Finset.mem_singleton.mp huz ▸ hzf
                refine ⟨⟨hEold_mem.mpr ⟨?_, he2_sub.trans hf_C⟩, Finset.mem_insert_self x {z}⟩,
                  he2_sub⟩
                simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨Finset.card_pair hzx.symm, f, hf_surf, he2_sub⟩
          rw [hPairEq, Finset.card_pair he₁₂_ne]
        rw [Finset.sum_congr rfl hEachF, Finset.sum_const, smul_eq_mul, mul_comm]
      have hRhs : (∑ e ∈ E_x, ∑ f ∈ F_x, if e ⊆ f then (1 : ℕ) else 0) = 2 * E_x.card := by
        have hEachE : ∀ e ∈ E_x,
            (∑ f ∈ F_x, if e ⊆ f then (1 : ℕ) else 0) = 2 := by
          intro e he
          rw [← Finset.card_filter]
          rcases Finset.mem_filter.mp he with ⟨he_old, hxe⟩
          rcases hEold_mem.mp he_old with ⟨he_surf, _⟩
          have hFiltEq : F_x.filter (fun f => e ⊆ f) =
              ((fc1SurfTris K₁ X₀₁).filter (fun f => decide (e ⊆ f))).toFinset := by
            ext f
            simp only [Finset.mem_filter, F_x, hFold_mem, List.mem_toFinset, List.mem_filter,
              decide_eq_true_eq]
            constructor
            · rintro ⟨⟨⟨hf_s, _⟩, _⟩, hef⟩
              exact ⟨hf_s, hef⟩
            · rintro ⟨hf_s, hef⟩
              exact ⟨⟨⟨hf_s, hTriSubComp K₁ X₀₁ C f x hC hf_s (hef hxe) hxC⟩, hef hxe⟩, hef⟩
          rw [hFiltEq, List.toFinset_card_of_nodup (hClosed₁.2.1.filter _)]
          exact hClosed₁.2.2.2.1 e he_surf
        rw [Finset.sum_congr rfl hEachE, Finset.sum_const, smul_eq_mul, mul_comm]
      dsimp only [F_x, E_x] at hSwap hLhs hRhs
      omega

    
    let tris_f : Finset (Fin K₁.n) → List (Finset (Fin K'.n)) := fun f_old =>
      (fc1SurfTris K' X₀_ref).filter
        (fun f' => @decide (ι_ref '' zhSimplexCarrier K'.n f' ⊆ zhSimplexCarrier K₁.n f_old)
          (Classical.propDecidable _))
    let E_sub : Finset (Fin K₁.n) → Finset (Finset (Fin K'.n)) := fun e_old =>
      @Finset.filter _ (fun e' => ι_ref '' zhSimplexCarrier K'.n e' ⊆ zhSimplexCarrier K₁.n e_old)
        (Classical.decPred _) (surf2Edges K'.n (fc1SurfTris K' X₀_ref))
    let V_sub : Finset (Fin K₁.n) → Finset (Fin K'.n) := fun e_old =>
      @Finset.filter _ (fun v' => ι_ref (Pi.single v' 1) ∈ zhSimplexCarrier K₁.n e_old)
        (Classical.decPred _) X₀_ref

    
    have hTriSum :
        (∑ f_old ∈ F_old, ((tris_f f_old).length : ℤ)) = (F_new.card : ℤ) := by
      have hL : ∀ f_old ∈ F_old,
          ((tris_f f_old).length : ℤ) =
            ∑ f' ∈ F_new, if f'.biUnion vSupp ⊆ f_old then (1 : ℤ) else 0 := by
        intro f_old hf_old
        rw [Finset.sum_boole]
        rcases hFold_mem.mp hf_old with ⟨_, hf_C⟩
        have hSetEq : F_new.filter (fun f' => f'.biUnion vSupp ⊆ f_old) =
            (tris_f f_old).toFinset := by
          ext f'
          simp only [Finset.mem_filter, hFnew_mem, tris_f, List.mem_toFinset, List.mem_filter,
            @decide_eq_true_eq _ (Classical.propDecidable _)]
          constructor
          · rintro ⟨⟨hf', _⟩, hsub⟩
            exact ⟨hf', (hCarrSub_iff (hTriMemProps K' X₀_ref f' hf').1 f_old).mpr hsub⟩
          · rintro ⟨hf', hImg⟩
            have hsub := (hCarrSub_iff (hTriMemProps K' X₀_ref f' hf').1 f_old).mp hImg
            exact ⟨⟨hf', hsub.trans hf_C⟩, hsub⟩
        rw [hSetEq, List.toFinset_card_of_nodup (hClosed_ref.2.1.filter _)]
      rw [Finset.sum_congr rfl hL, Finset.sum_comm]
      have hR : ∀ f' ∈ F_new,
          (∑ f_old ∈ F_old, if f'.biUnion vSupp ⊆ f_old then (1 : ℤ) else 0) = 1 := by
        intro f' hf'
        rw [Finset.sum_boole]
        rcases hFnew_mem.mp hf' with ⟨hf'_surf, hf'_C⟩
        have hf'_X : f' ⊆ X₀_ref := (hTriMemProps K' X₀_ref f' hf'_surf).1
        rcases hUniqueTri f' hf'_surf with ⟨f_old₀, ⟨hf₀_surf, hf₀_img⟩, hf₀_uniq⟩
        have hf'_ne : f'.Nonempty := Finset.card_pos.mp
          (by linarith [(hTriMemProps K' X₀_ref f' hf'_surf).2.1])
        rcases hf'_ne with ⟨v', hv'f'⟩
        rcases hvSupp_nonempty (hf'_X hv'f') with ⟨x, hx_supp⟩
        have hfx : x ∈ f'.biUnion vSupp := Finset.mem_biUnion.mpr ⟨v', hv'f', hx_supp⟩
        have hf₀_sub : f'.biUnion vSupp ⊆ f_old₀ := (hCarrSub_iff hf'_X f_old₀).mp hf₀_img
        have hf₀_C : f_old₀ ⊆ C :=
          hTriSubComp K₁ X₀₁ C f_old₀ x hC hf₀_surf (hf₀_sub hfx) (hf'_C hfx)
        have hSingEq : F_old.filter (fun f_old => f'.biUnion vSupp ⊆ f_old) = {f_old₀} := by
          ext f_old
          simp only [Finset.mem_filter, hFold_mem, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨hf_s, _⟩, hsub⟩
            exact hf₀_uniq f_old ⟨hf_s, (hCarrSub_iff hf'_X f_old).mpr hsub⟩
          · rintro rfl
            exact ⟨⟨hf₀_surf, hf₀_C⟩, hf₀_sub⟩
        rw [hSingEq, Finset.card_singleton, Nat.cast_one]
      rw [Finset.sum_congr rfl hR, Finset.sum_const, nsmul_eq_mul, mul_one]

    
    have hEdgeSum :
        (∑ f_old ∈ F_old, ((surf2Edges K'.n (tris_f f_old)).card : ℤ)) -
        (∑ e_old ∈ E_old, ((E_sub e_old).card : ℤ)) = (E_new.card : ℤ) := by
      have hEF : ∀ f_old ∈ F_old,
          ((surf2Edges K'.n (tris_f f_old)).card : ℤ) =
            ∑ e' ∈ E_new, if e'.biUnion vSupp ⊆ f_old then (1 : ℤ) else 0 := by
        intro f_old hf_old
        rw [Finset.sum_boole]
        rcases hFold_mem.mp hf_old with ⟨hf_surf, hf_C⟩
        have hSetEq : surf2Edges K'.n (tris_f f_old) =
            E_new.filter (fun e' => e'.biUnion vSupp ⊆ f_old) := by
          rw [(hTriPatch f_old hf_surf).2.2]
          ext e'
          simp only [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_filter, hEnew_mem]
          constructor
          · rintro ⟨he'_surf, hImg⟩
            have hsub := (hCarrSub_iff (hEdgeSuppCard he'_surf).1 f_old).mp hImg
            exact ⟨⟨he'_surf, hsub.trans hf_C⟩, hsub⟩
          · rintro ⟨⟨he'_surf, _⟩, hsub⟩
            exact ⟨he'_surf, (hCarrSub_iff (hEdgeSuppCard he'_surf).1 f_old).mpr hsub⟩
        rw [hSetEq]
      have hEE : ∀ e_old ∈ E_old,
          ((E_sub e_old).card : ℤ) =
            ∑ e' ∈ E_new, if e'.biUnion vSupp ⊆ e_old then (1 : ℤ) else 0 := by
        intro e_old he_old
        rw [Finset.sum_boole]
        rcases hEold_mem.mp he_old with ⟨_, he_C⟩
        have hSetEq : E_sub e_old = E_new.filter (fun e' => e'.biUnion vSupp ⊆ e_old) := by
          ext e'
          dsimp only [E_sub]
          simp only [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_filter, hEnew_mem]
          constructor
          · rintro ⟨he'_surf, hImg⟩
            have hsub := (hCarrSub_iff (hEdgeSuppCard he'_surf).1 e_old).mp hImg
            exact ⟨⟨he'_surf, hsub.trans he_C⟩, hsub⟩
          · rintro ⟨⟨he'_surf, _⟩, hsub⟩
            exact ⟨he'_surf, (hCarrSub_iff (hEdgeSuppCard he'_surf).1 e_old).mpr hsub⟩
        rw [hSetEq]
      rw [Finset.sum_congr rfl hEF, Finset.sum_congr rfl hEE,
        Finset.sum_comm (s := F_old), Finset.sum_comm (s := E_old), ← Finset.sum_sub_distrib]
      have hPtEdge : ∀ e' ∈ E_new,
          (∑ x ∈ F_old, if e'.biUnion vSupp ⊆ x then (1 : ℤ) else 0) -
          (∑ x ∈ E_old, if e'.biUnion vSupp ⊆ x then (1 : ℤ) else 0) = 1 := by
        intro e' he'
        rw [Finset.sum_boole, Finset.sum_boole]
        rcases hEnew_mem.mp he' with ⟨he'_surf, he'_C⟩
        let S_e := e'.biUnion vSupp
        
        have he'_mem_edges : e' ∈ surf2Edges K'.n tris_Cr := he'
        simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at he'_mem_edges
        rcases he'_mem_edges with ⟨_, f', hf'_Cr, he'_f'⟩
        have hf'_surf : f' ∈ fc1SurfTris K' X₀_ref := (List.mem_filter.mp hf'_Cr).1
        rcases (hUniqueTri f' hf'_surf).exists with ⟨f_old₀, hf₀_surf, hf₀_img⟩
        have hSe_sub_f₀ : S_e ⊆ f_old₀ :=
          (Finset.biUnion_subset.mpr
            (fun u hu => Finset.subset_biUnion_of_mem vSupp (he'_f' hu))).trans
            ((hCarrSub_iff (hTriMemProps K' X₀_ref f' hf'_surf).1 f_old₀).mp hf₀_img)
        rcases hEdgeSuppCard he'_surf with ⟨_, hCard2 | hCard3⟩
        · 
          have hSe_ne : S_e.Nonempty := Finset.card_pos.mp (by dsimp [S_e]; omega)
          rcases hSe_ne with ⟨x, hxSe⟩
          have hf₀_C : f_old₀ ⊆ C :=
            hTriSubComp K₁ X₀₁ C f_old₀ x hC hf₀_surf (hSe_sub_f₀ hxSe) (he'_C hxSe)
          have hSe_surfE : S_e ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀₁) := by
            simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hCard2, f_old₀, hf₀_surf, hSe_sub_f₀⟩
          have hSe_Eold : S_e ∈ E_old := hEold_mem.mpr ⟨hSe_surfE, he'_C⟩
          have hE_eq : E_old.filter (fun e_old => S_e ⊆ e_old) = {S_e} := by
            ext e_old
            simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨he_old, hsub⟩
              have he2 : e_old.card = 2 := by
                have hs := (hEold_mem.mp he_old).1
                simp only [surf2Edges, Finset.mem_filter] at hs; exact hs.2.1
              exact (Finset.eq_of_subset_of_card_le hsub (by dsimp [S_e]; omega)).symm
            · rintro rfl; exact ⟨hSe_Eold, Finset.Subset.rfl⟩
          have hF_eq : F_old.filter (fun f_old => S_e ⊆ f_old) =
              ((fc1SurfTris K₁ X₀₁).filter (fun f_old => decide (S_e ⊆ f_old))).toFinset := by
            ext f_old
            simp only [Finset.mem_filter, hFold_mem, List.mem_toFinset, List.mem_filter,
              decide_eq_true_eq]
            constructor
            · rintro ⟨⟨hf_s, _⟩, hsub⟩; exact ⟨hf_s, hsub⟩
            · rintro ⟨hf_s, hsub⟩
              exact ⟨⟨hf_s, hTriSubComp K₁ X₀₁ C f_old x hC hf_s (hsub hxSe) (he'_C hxSe)⟩, hsub⟩
          change ((F_old.filter (fun f_old => S_e ⊆ f_old)).card : ℤ) -
            ((E_old.filter (fun e_old => S_e ⊆ e_old)).card : ℤ) = 1
          rw [hE_eq, Finset.card_singleton, hF_eq,
            List.toFinset_card_of_nodup (hClosed₁.2.1.filter _),
            hClosed₁.2.2.2.1 S_e hSe_surfE]
          norm_num
        · 
          have hf₀3 : f_old₀.card = 3 := (hTriMemProps K₁ X₀₁ f_old₀ hf₀_surf).2.1
          have hSe_eq_f₀ : S_e = f_old₀ :=
            Finset.eq_of_subset_of_card_le hSe_sub_f₀ (by dsimp [S_e]; omega)
          have hSe_Fold : S_e ∈ F_old := hFold_mem.mpr ⟨hSe_eq_f₀ ▸ hf₀_surf, he'_C⟩
          have hF_eq : F_old.filter (fun f_old => S_e ⊆ f_old) = {S_e} := by
            ext f_old
            simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨hf_old, hsub⟩
              have hf3 : f_old.card = 3 :=
                (hTriMemProps K₁ X₀₁ f_old (hFold_mem.mp hf_old).1).2.1
              exact (Finset.eq_of_subset_of_card_le hsub (by dsimp [S_e]; omega)).symm
            · rintro rfl; exact ⟨hSe_Fold, Finset.Subset.rfl⟩
          have hE_eq : E_old.filter (fun e_old => S_e ⊆ e_old) = ∅ := by
            ext e_old
            simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro he_old hsub
            have he2 : e_old.card = 2 := by
              have hs := (hEold_mem.mp he_old).1
              simp only [surf2Edges, Finset.mem_filter] at hs; exact hs.2.1
            have hle := Finset.card_le_card hsub
            dsimp [S_e] at hle
            omega
          change ((F_old.filter (fun f_old => S_e ⊆ f_old)).card : ℤ) -
            ((E_old.filter (fun e_old => S_e ⊆ e_old)).card : ℤ) = 1
          rw [hF_eq, Finset.card_singleton, hE_eq, Finset.card_empty]
          norm_num
      rw [Finset.sum_congr rfl hPtEdge, Finset.sum_const, nsmul_eq_mul, mul_one]

    
    have hVertSum :
        (∑ f_old ∈ F_old, ((surf2Verts K'.n (tris_f f_old)).card : ℤ)) -
        (∑ e_old ∈ E_old, ((V_sub e_old).card : ℤ)) + (C.card : ℤ) = (C_r.card : ℤ) := by
      have hVF : ∀ f_old ∈ F_old,
          ((surf2Verts K'.n (tris_f f_old)).card : ℤ) =
            ∑ v' ∈ C_r, if vSupp v' ⊆ f_old then (1 : ℤ) else 0 := by
        intro f_old hf_old
        rw [Finset.sum_boole]
        rcases hFold_mem.mp hf_old with ⟨hf_surf, hf_C⟩
        have hSetEq : surf2Verts K'.n (tris_f f_old) =
            C_r.filter (fun v' => vSupp v' ⊆ f_old) := by
          rw [(hTriPatch f_old hf_surf).2.1]
          ext v'
          dsimp only [C_r, refComp]
          simp only [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_filter]
          constructor
          · rintro ⟨hv'X, hcarr⟩
            have hsub := (hvSupp_carr_iff hv'X f_old).mp hcarr
            exact ⟨⟨hv'X, hsub.trans hf_C⟩, hsub⟩
          · rintro ⟨⟨hv'X, _⟩, hsub⟩
            exact ⟨hv'X, (hvSupp_carr_iff hv'X f_old).mpr hsub⟩
        rw [hSetEq]
      have hVE : ∀ e_old ∈ E_old,
          ((V_sub e_old).card : ℤ) =
            ∑ v' ∈ C_r, if vSupp v' ⊆ e_old then (1 : ℤ) else 0 := by
        intro e_old he_old
        rw [Finset.sum_boole]
        rcases hEold_mem.mp he_old with ⟨_, he_C⟩
        have hSetEq : V_sub e_old = C_r.filter (fun v' => vSupp v' ⊆ e_old) := by
          ext v'
          dsimp only [V_sub, C_r, refComp]
          simp only [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_filter]
          constructor
          · rintro ⟨hv'X, hcarr⟩
            have hsub := (hvSupp_carr_iff hv'X e_old).mp hcarr
            exact ⟨⟨hv'X, hsub.trans he_C⟩, hsub⟩
          · rintro ⟨⟨hv'X, _⟩, hsub⟩
            exact ⟨hv'X, (hvSupp_carr_iff hv'X e_old).mpr hsub⟩
        rw [hSetEq]
      have hVOld : (C.card : ℤ) =
          ∑ v' ∈ C_r, ∑ x ∈ C, if vSupp v' = {x} then (1 : ℤ) else 0 := by
        rw [Finset.sum_comm]
        have hEachX : ∀ x ∈ C,
            (∑ v' ∈ C_r, if vSupp v' = {x} then (1 : ℤ) else 0) = 1 := by
          intro x hxC
          rw [Finset.sum_boole]
          have hxX : x ∈ X₀₁ := (hCompBasic K₁ X₀₁ C hC).2.1 hxC
          rcases hCorner x hxX with ⟨v₀', ⟨hv₀'X, hv₀'img⟩, hv₀'uniq⟩
          have hv₀'supp : vSupp v₀' = {x} := (hvSupp_eq_singleton_iff hv₀'X x).mp hv₀'img
          have hSingEq : C_r.filter (fun v' => vSupp v' = {x}) = {v₀'} := by
            ext v'
            dsimp only [C_r, refComp]
            simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨⟨hv'X, _⟩, hsupp⟩
              exact hv₀'uniq v' ⟨hv'X, (hvSupp_eq_singleton_iff hv'X x).mpr hsupp⟩
            · rintro rfl
              exact ⟨⟨hv₀'X, hv₀'supp.symm ▸ Finset.singleton_subset_iff.mpr hxC⟩, hv₀'supp⟩
          rw [hSingEq, Finset.card_singleton, Nat.cast_one]
        rw [Finset.sum_congr rfl hEachX, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [Finset.sum_congr rfl hVF, Finset.sum_congr rfl hVE, hVOld,
        Finset.sum_comm (s := F_old), Finset.sum_comm (s := E_old),
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      have hPtVert : ∀ v' ∈ C_r,
          ((∑ x ∈ F_old, if vSupp v' ⊆ x then (1 : ℤ) else 0) -
           (∑ x ∈ E_old, if vSupp v' ⊆ x then (1 : ℤ) else 0)) +
          (∑ x ∈ C, if vSupp v' = {x} then (1 : ℤ) else 0) = 1 := by
        intro v' hv'
        rw [Finset.sum_boole, Finset.sum_boole, Finset.sum_boole]
        rcases Finset.mem_filter.mp hv' with ⟨hv'X, hv'C⟩
        let S := vSupp v'
        have hv_sv : v' ∈ surf2Verts K'.n tris_Cr := by
          rw [hCompSurfVerts K' X₀_ref C_r hVerts_ref hCr_comp]
          exact hv'
        simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and] at hv_sv
        rcases hv_sv with ⟨f', hf'_Cr, hv'f'⟩
        have hf'_surf : f' ∈ fc1SurfTris K' X₀_ref := (List.mem_filter.mp hf'_Cr).1
        rcases (hUniqueTri f' hf'_surf).exists with ⟨f_old₀, hf₀_surf, hf₀_img⟩
        have hS_sub_f₀ : S ⊆ f_old₀ :=
          (Finset.subset_biUnion_of_mem vSupp hv'f').trans
            ((hCarrSub_iff (hTriMemProps K' X₀_ref f' hf'_surf).1 f_old₀).mp hf₀_img)
        have hf₀3 : f_old₀.card = 3 := (hTriMemProps K₁ X₀₁ f_old₀ hf₀_surf).2.1
        have hS_ge1 : 1 ≤ S.card := Finset.one_le_card.mpr (hvSupp_nonempty hv'X)
        have hS_le3 : S.card ≤ 3 := hf₀3 ▸ Finset.card_le_card hS_sub_f₀
        have hS_cases : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
        rcases hS_cases with hS1 | hS2 | hS3
        · 
          rcases Finset.card_eq_one.mp hS1 with ⟨x₀, hx₀_eq⟩
          have hx₀_C : x₀ ∈ C := by
            apply hv'C
            change x₀ ∈ S
            rw [hx₀_eq]
            exact Finset.mem_singleton_self x₀
          have hF_eq : F_old.filter (fun f_old => S ⊆ f_old) =
              F_old.filter (fun f_old => x₀ ∈ f_old) := by
            ext f_old
            simp only [Finset.mem_filter, S, hx₀_eq, Finset.singleton_subset_iff]
          have hE_eq : E_old.filter (fun e_old => S ⊆ e_old) =
              E_old.filter (fun e_old => x₀ ∈ e_old) := by
            ext e_old
            simp only [Finset.mem_filter, S, hx₀_eq, Finset.singleton_subset_iff]
          have hC_eq : C.filter (fun x => S = {x}) = {x₀} := by
            ext x
            simp only [Finset.mem_filter, S, hx₀_eq, Finset.singleton_inj, Finset.mem_singleton]
            exact ⟨fun h => h.2.symm, fun h => ⟨h ▸ hx₀_C, h.symm⟩⟩
          change (((F_old.filter (fun f_old => S ⊆ f_old)).card : ℤ) -
            ((E_old.filter (fun e_old => S ⊆ e_old)).card : ℤ)) +
            ((C.filter (fun x => S = {x})).card : ℤ) = 1
          rw [hF_eq, hE_eq, hC_eq, Finset.card_singleton, hCornerDegEq hx₀_C]
          norm_num
        · 
          rcases hvSupp_nonempty hv'X with ⟨x₀, hx₀S⟩
          have hf₀_C : f_old₀ ⊆ C :=
            hTriSubComp K₁ X₀₁ C f_old₀ x₀ hC hf₀_surf (hS_sub_f₀ hx₀S) (hv'C hx₀S)
          have hS_surfE : S ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀₁) := by
            simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hS2, f_old₀, hf₀_surf, hS_sub_f₀⟩
          have hS_Eold : S ∈ E_old := hEold_mem.mpr ⟨hS_surfE, hv'C⟩
          have hE_eq : E_old.filter (fun e_old => S ⊆ e_old) = {S} := by
            ext e_old
            simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨he_old, hsub⟩
              have he2 : e_old.card = 2 := by
                have hs := (hEold_mem.mp he_old).1
                simp only [surf2Edges, Finset.mem_filter] at hs; exact hs.2.1
              exact (Finset.eq_of_subset_of_card_le hsub (by dsimp [S] at hS2 ⊢; omega)).symm
            · rintro rfl; exact ⟨hS_Eold, Finset.Subset.rfl⟩
          have hF_eq : F_old.filter (fun f_old => S ⊆ f_old) =
              ((fc1SurfTris K₁ X₀₁).filter (fun f_old => decide (S ⊆ f_old))).toFinset := by
            ext f_old
            simp only [Finset.mem_filter, hFold_mem, List.mem_toFinset, List.mem_filter,
              decide_eq_true_eq]
            constructor
            · rintro ⟨⟨hf_s, _⟩, hsub⟩; exact ⟨hf_s, hsub⟩
            · rintro ⟨hf_s, hsub⟩
              exact ⟨⟨hf_s, hTriSubComp K₁ X₀₁ C f_old x₀ hC hf_s (hsub hx₀S) (hv'C hx₀S)⟩, hsub⟩
          have hC_eq : C.filter (fun x => S = {x}) = ∅ := by
            ext x
            simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro _ hEq
            have hc := congr_arg Finset.card hEq
            rw [Finset.card_singleton] at hc
            omega
          change (((F_old.filter (fun f_old => S ⊆ f_old)).card : ℤ) -
            ((E_old.filter (fun e_old => S ⊆ e_old)).card : ℤ)) +
            ((C.filter (fun x => S = {x})).card : ℤ) = 1
          rw [hE_eq, Finset.card_singleton, hF_eq,
            List.toFinset_card_of_nodup (hClosed₁.2.1.filter _),
            hClosed₁.2.2.2.1 S hS_surfE, hC_eq, Finset.card_empty]
          norm_num
        · 
          have hS_eq_f₀ : S = f_old₀ :=
            Finset.eq_of_subset_of_card_le hS_sub_f₀ (by dsimp [S] at hS3 ⊢; omega)
          have hS_Fold : S ∈ F_old := hFold_mem.mpr ⟨hS_eq_f₀ ▸ hf₀_surf, hv'C⟩
          have hF_eq : F_old.filter (fun f_old => S ⊆ f_old) = {S} := by
            ext f_old
            simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨hf_old, hsub⟩
              have hf3 : f_old.card = 3 :=
                (hTriMemProps K₁ X₀₁ f_old (hFold_mem.mp hf_old).1).2.1
              exact (Finset.eq_of_subset_of_card_le hsub (by dsimp [S] at hS3 ⊢; omega)).symm
            · rintro rfl; exact ⟨hS_Fold, Finset.Subset.rfl⟩
          have hE_eq : E_old.filter (fun e_old => S ⊆ e_old) = ∅ := by
            ext e_old
            simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro he_old hsub
            have he2 : e_old.card = 2 := by
              have hs := (hEold_mem.mp he_old).1
              simp only [surf2Edges, Finset.mem_filter] at hs; exact hs.2.1
            have hle := Finset.card_le_card hsub
            dsimp [S] at hS3 hle
            omega
          have hC_eq : C.filter (fun x => S = {x}) = ∅ := by
            ext x
            simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro _ hEq
            have hc := congr_arg Finset.card hEq
            rw [Finset.card_singleton] at hc
            omega
          change (((F_old.filter (fun f_old => S ⊆ f_old)).card : ℤ) -
            ((E_old.filter (fun e_old => S ⊆ e_old)).card : ℤ)) +
            ((C.filter (fun x => S = {x})).card : ℤ) = 1
          rw [hF_eq, Finset.card_singleton, hE_eq, Finset.card_empty, hC_eq, Finset.card_empty]
          norm_num
      rw [Finset.sum_congr rfl hPtVert, Finset.sum_const, nsmul_eq_mul, mul_one]

    
    have hSumPatch1 :
        (∑ f_old ∈ F_old, ((surf2Verts K'.n (tris_f f_old)).card : ℤ)) -
        (∑ f_old ∈ F_old, ((surf2Edges K'.n (tris_f f_old)).card : ℤ)) +
        (∑ f_old ∈ F_old, ((tris_f f_old).length : ℤ)) = (F_old.card : ℤ) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      have hEach : ∀ f_old ∈ F_old,
          (((surf2Verts K'.n (tris_f f_old)).card : ℤ) -
           ((surf2Edges K'.n (tris_f f_old)).card : ℤ)) +
          ((tris_f f_old).length : ℤ) = 1 := by
        intro f_old hf_old
        exact hPatchChi K'.n (tris_f f_old) (hTriPatch f_old (hFold_mem.mp hf_old).1).1
      rw [Finset.sum_congr rfl hEach, Finset.sum_const, nsmul_eq_mul, mul_one]

    have hSumEdge1 :
        (∑ e_old ∈ E_old, ((V_sub e_old).card : ℤ)) -
        (∑ e_old ∈ E_old, ((E_sub e_old).card : ℤ)) = (E_old.card : ℤ) := by
      rw [← Finset.sum_sub_distrib]
      have hEach : ∀ e_old ∈ E_old,
          ((V_sub e_old).card : ℤ) - ((E_sub e_old).card : ℤ) = 1 := by
        intro e_old he_old
        have hCard := (hEdgeSub e_old (hEold_mem.mp he_old).1).2
        change ((V_sub e_old).card : ℤ) - ((E_sub e_old).card : ℤ) = 1
        have hCast : ((V_sub e_old).card : ℤ) = ((E_sub e_old).card : ℤ) + 1 := by
          exact_mod_cast hCard
        linarith
      rw [Finset.sum_congr rfl hEach, Finset.sum_const, nsmul_eq_mul, mul_one]

    have hChiEq : fc1edCompChi K' X₀_ref C_r = fc1edCompChi K₁ X₀₁ C := by
      unfold fc1edCompChi
      change (C_r.card : ℤ) - (E_new.card : ℤ) + (tris_Cr.length : ℤ) =
        (C.card : ℤ) - (E_old.card : ℤ) + (tris_C.length : ℤ)
      rw [← hFold_card, ← hFnew_card]
      linarith [hTriSum, hEdgeSum, hVertSum, hSumPatch1, hSumEdge1]

    refine ⟨hChiEq, ?_⟩
    unfold fc1CompGenus
    change ((2 - fc1edCompChi K' X₀_ref C_r) / 2).toNat =
      ((2 - fc1edCompChi K₁ X₀₁ C) / 2).toNat
    rw [hChiEq]

  
  let bystanders : Finset (Finset (Fin K'.n)) := (fc1SurfComps K' X₀_ref).erase C_star_ref
  let postComps : Finset (Finset (Fin K'.n)) :=
    (fc1SurfComps K' X₀').filter (fun C' => C' ∉ bystanders)
  let tris_pre := (fc1SurfTris K' X₀_ref).filter (fun f => decide (f ⊆ C_star_ref))
  let tris_post := (fc1SurfTris K' X₀').filter (fun f => decide (∃ C' ∈ postComps, f ⊆ C'))

  have hDisj_bp : Disjoint bystanders postComps :=
    Finset.disjoint_left.mpr (fun _ hb hp => (Finset.mem_filter.mp hp).2 hb)

  have hCompsEq : fc1SurfComps K' X₀' = bystanders ∪ postComps := by
    ext C'
    simp only [Finset.mem_union]
    constructor
    · intro hC'
      by_cases hb : C' ∈ bystanders
      · exact Or.inl hb
      · exact Or.inr (Finset.mem_filter.mpr ⟨hC', hb⟩)
    · rintro (hb | hp)
      · rcases Finset.mem_erase.mp hb with ⟨hNe, hMem⟩
        exact (hBystPres C' hMem hNe).1
      · exact (Finset.mem_filter.mp hp).1

  have hBystSum :
      (∑ C_r ∈ bystanders, (fc1CompGenus K' X₀' C_r) ^ 2) +
        (fc1CompGenus K₁ X₀₁ C_star) ^ 2 = fc1GenusSqSum K₁ X₀₁ := by
    unfold fc1GenusSqSum
    rw [← Finset.sum_erase_add (fc1SurfComps K₁ X₀₁)
      (fun C => (fc1CompGenus K₁ X₀₁ C) ^ 2) hCstar]
    congr 1
    symm
    refine Finset.sum_bij (fun C _ => refComp C) ?_ ?_ ?_ ?_
    · intro C hC_er
      rcases Finset.mem_erase.mp hC_er with ⟨hNe, hC_mem⟩
      refine Finset.mem_erase.mpr ⟨?_, hrefComp_mem hC_mem⟩
      intro hEqStar
      rw [← hrefComp_star] at hEqStar
      exact hNe (hrefComp_inj hC_mem hCstar hEqStar)
    · intro C₁ hC₁ C₂ hC₂ hEq
      exact hrefComp_inj (Finset.mem_of_mem_erase hC₁) (Finset.mem_of_mem_erase hC₂) hEq
    · intro C_r hCr_er
      rcases Finset.mem_erase.mp hCr_er with ⟨hNe, hCr_mem⟩
      rcases hrefComp_surj hCr_mem with ⟨C, hC_mem, rfl⟩
      refine ⟨C, Finset.mem_erase.mpr ⟨?_, hC_mem⟩, rfl⟩
      rintro rfl
      exact hNe hrefComp_star
    · intro C hC_er
      rcases Finset.mem_erase.mp hC_er with ⟨hNe, hC_mem⟩
      have hCr_ne : refComp C ≠ C_star_ref := by
        intro hEqStar
        rw [← hrefComp_star] at hEqStar
        exact hNe (hrefComp_inj hC_mem hCstar hEqStar)
      have hTrisEq := (hBystPres (refComp C) (hrefComp_mem hC_mem) hCr_ne).2
      have hGenPres : fc1CompGenus K' X₀' (refComp C) = fc1CompGenus K' X₀_ref (refComp C) := by
        unfold fc1CompGenus
        rw [hTrisEq]
      rw [hGenPres, (hRefChiGen hC_mem).2]

  
  have hSurfChiAppend : ∀ (L₁ L₂ : List (Finset (Fin K'.n))),
      fc1edSurfChi K'.n (L₁ ++ L₂) =
        fc1edSurfChi K'.n L₁ + fc1edSurfChi K'.n L₂ -
          (((surf2Verts K'.n L₁ ∩ surf2Verts K'.n L₂).card : ℤ) -
           ((surf2Edges K'.n L₁ ∩ surf2Edges K'.n L₂).card : ℤ)) := by
    intro L₁ L₂
    have hV : surf2Verts K'.n (L₁ ++ L₂) = surf2Verts K'.n L₁ ∪ surf2Verts K'.n L₂ := by
      ext v
      simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_append,
        Finset.mem_union]
      constructor
      · rintro ⟨f, hf | hf, hv⟩
        · exact Or.inl ⟨f, hf, hv⟩
        · exact Or.inr ⟨f, hf, hv⟩
      · rintro (⟨f, hf, hv⟩ | ⟨f, hf, hv⟩)
        · exact ⟨f, Or.inl hf, hv⟩
        · exact ⟨f, Or.inr hf, hv⟩
    have hE : surf2Edges K'.n (L₁ ++ L₂) = surf2Edges K'.n L₁ ∪ surf2Edges K'.n L₂ := by
      ext e
      simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_append,
        Finset.mem_union]
      constructor
      · rintro ⟨he2, f, hf | hf, hef⟩
        · exact Or.inl ⟨he2, f, hf, hef⟩
        · exact Or.inr ⟨he2, f, hf, hef⟩
      · rintro (⟨he2, f, hf, hef⟩ | ⟨he2, f, hf, hef⟩)
        · exact ⟨he2, f, Or.inl hf, hef⟩
        · exact ⟨he2, f, Or.inr hf, hef⟩
    have hVC : ((surf2Verts K'.n L₁ ∪ surf2Verts K'.n L₂).card : ℤ) +
        ((surf2Verts K'.n L₁ ∩ surf2Verts K'.n L₂).card : ℤ) =
        ((surf2Verts K'.n L₁).card : ℤ) + ((surf2Verts K'.n L₂).card : ℤ) := by
      exact_mod_cast Finset.card_union_add_card_inter (surf2Verts K'.n L₁) (surf2Verts K'.n L₂)
    have hEC : ((surf2Edges K'.n L₁ ∪ surf2Edges K'.n L₂).card : ℤ) +
        ((surf2Edges K'.n L₁ ∩ surf2Edges K'.n L₂).card : ℤ) =
        ((surf2Edges K'.n L₁).card : ℤ) + ((surf2Edges K'.n L₂).card : ℤ) := by
      exact_mod_cast Finset.card_union_add_card_inter (surf2Edges K'.n L₁) (surf2Edges K'.n L₂)
    unfold fc1edSurfChi
    rw [hV, hE, List.length_append, Nat.cast_add]
    linarith

  have hSurfChiPerm : ∀ {M₁ M₂ : List (Finset (Fin K'.n))},
      List.Perm M₁ M₂ → fc1edSurfChi K'.n M₁ = fc1edSurfChi K'.n M₂ := by
    intro M₁ M₂ hP
    have hV : surf2Verts K'.n M₁ = surf2Verts K'.n M₂ := by
      ext v
      simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
      exact exists_congr (fun f => and_congr_left (fun _ => hP.mem_iff))
    have hE : surf2Edges K'.n M₁ = surf2Edges K'.n M₂ := by
      ext e
      simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_congr_right (fun _ => exists_congr (fun f => and_congr_left (fun _ => hP.mem_iff)))
    unfold fc1edSurfChi
    rw [hV, hE, hP.length_eq]

  have hChiA : fc1edSurfChi K'.n (tris_A_left ++ tris_A_right) = 0 := by
    rw [hSurfChiAppend, hPatchChi K'.n tris_A_left hPatch_Aleft,
      hPatchChi K'.n tris_A_right hPatch_Aright, hVinter_A, hEinter_A]
    have hVI : (Finset.biUnion (I₁ ∪ I₂) id).card = I₁.card + I₂.card + 2 := by
      rw [Finset.union_biUnion, Finset.card_union_of_disjoint hDisj_Iverts, hCard_I1, hCard_I2]
      omega
    have hEI : (I₁ ∪ I₂).card = I₁.card + I₂.card :=
      Finset.card_union_of_disjoint hDisj_I
    rw [hVI, hEI]
    push_cast
    ring

  have hChiD : fc1edSurfChi K'.n (tris_D_neg ++ tris_D_pos) = 2 := by
    rw [hSurfChiAppend, hPatchChi K'.n tris_D_neg hPatch_Dneg,
      hPatchChi K'.n tris_D_pos hPatch_Dpos]
    have hVD : surf2Verts K'.n tris_D_neg ∩ surf2Verts K'.n tris_D_pos = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.mp hDisj_Dverts
    have hED : surf2Edges K'.n tris_D_neg ∩ surf2Edges K'.n tris_D_pos = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      rcases Finset.mem_inter.mp he with ⟨he₁, he₂⟩
      simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
      rcases he₁ with ⟨he2, f₁, hf₁, hef₁⟩
      rcases he₂ with ⟨_, f₂, hf₂, hef₂⟩
      rcases Finset.card_pos.mp (by omega : 0 < e.card) with ⟨v, hve⟩
      have hv_in : v ∈ surf2Verts K'.n tris_D_neg ∩ surf2Verts K'.n tris_D_pos := by
        simp only [Finset.mem_inter, surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨f₁, hf₁, hef₁ hve⟩, ⟨f₂, hf₂, hef₂ hve⟩⟩
      rw [hVD] at hv_in
      exact Finset.notMem_empty v hv_in
    rw [hVD, hED, Finset.card_empty]
    norm_num

  have hPreChiEq : fc1edSurfChi K'.n tris_pre = fc1edCompChi K' X₀_ref C_star_ref := by
    unfold fc1edSurfChi fc1edCompChi
    dsimp only [tris_pre]
    rw [hCompSurfVerts K' X₀_ref C_star_ref hVerts_ref hCstar_ref]

  have hPostChiEq :
      fc1edSurfChi K'.n tris_post = ∑ C' ∈ postComps, fc1edCompChi K' X₀' C' := by
    let trisC_of : Finset (Fin K'.n) → List (Finset (Fin K'.n)) := fun C' =>
      (fc1SurfTris K' X₀').filter (fun f => decide (f ⊆ C'))
    have hPostMem : ∀ {C' : Finset (Fin K'.n)}, C' ∈ postComps → C' ∈ fc1SurfComps K' X₀' :=
      fun h => (Finset.mem_filter.mp h).1
    have hV_bi : surf2Verts K'.n tris_post = postComps.biUnion id := by
      ext v
      simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and, tris_post,
        List.mem_filter, decide_eq_true_eq, Finset.mem_biUnion, id_eq]
      constructor
      · rintro ⟨f, ⟨_, C', hC', hfC'⟩, hvf⟩
        exact ⟨C', hC', hfC' hvf⟩
      · rintro ⟨C', hC', hvC'⟩
        have hv_sv : v ∈ surf2Verts K'.n (trisC_of C') := by
          rw [hCompSurfVerts K' X₀' C' hVerts' (hPostMem hC')]
          exact hvC'
        simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and, trisC_of,
          List.mem_filter, decide_eq_true_eq] at hv_sv
        rcases hv_sv with ⟨f, ⟨hf, hfC'⟩, hvf⟩
        exact ⟨f, ⟨hf, C', hC', hfC'⟩, hvf⟩
    have hV_card : (surf2Verts K'.n tris_post).card = ∑ C' ∈ postComps, C'.card := by
      rw [hV_bi]
      exact Finset.card_biUnion
        (fun C₁ hC₁ C₂ hC₂ hNe => hCompDisj K' X₀' C₁ C₂ (hPostMem hC₁) (hPostMem hC₂) hNe)
    have hE_bi : surf2Edges K'.n tris_post =
        postComps.biUnion (fun C' => surf2Edges K'.n (trisC_of C')) := by
      ext e
      simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and, tris_post, trisC_of,
        List.mem_filter, decide_eq_true_eq, Finset.mem_biUnion]
      constructor
      · rintro ⟨he2, f, ⟨hf, C', hC', hfC'⟩, hef⟩
        exact ⟨C', hC', he2, f, ⟨hf, hfC'⟩, hef⟩
      · rintro ⟨C', hC', he2, f, ⟨hf, hfC'⟩, hef⟩
        exact ⟨he2, f, ⟨hf, C', hC', hfC'⟩, hef⟩
    have hE_card : (surf2Edges K'.n tris_post).card =
        ∑ C' ∈ postComps, (surf2Edges K'.n (trisC_of C')).card := by
      rw [hE_bi, Finset.card_biUnion]
      intro C₁ hC₁ C₂ hC₂ hNe
      refine Finset.disjoint_left.mpr (fun e he₁ he₂ => ?_)
      simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and, trisC_of,
        List.mem_filter, decide_eq_true_eq] at he₁ he₂
      rcases he₁ with ⟨he2, f₁, ⟨_, hf₁⟩, hef₁⟩
      rcases he₂ with ⟨_, f₂, ⟨_, hf₂⟩, hef₂⟩
      rcases Finset.card_pos.mp (by omega : 0 < e.card) with ⟨v, hve⟩
      exact Finset.disjoint_left.mp
        (hCompDisj K' X₀' C₁ C₂ (hPostMem hC₁) (hPostMem hC₂) hNe)
        (hf₁ (hef₁ hve)) (hf₂ (hef₂ hve))
    have hF_bi : tris_post.toFinset = postComps.biUnion (fun C' => (trisC_of C').toFinset) := by
      ext f
      simp only [tris_post, trisC_of, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
        Finset.mem_biUnion]
      exact ⟨fun ⟨hf, C', hC', hfC'⟩ => ⟨C', hC', hf, hfC'⟩,
        fun ⟨C', hC', hf, hfC'⟩ => ⟨hf, C', hC', hfC'⟩⟩
    have hF_len : tris_post.length = ∑ C' ∈ postComps, (trisC_of C').length := by
      rw [← List.toFinset_card_of_nodup (hClosed'.2.1.filter _), hF_bi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl (fun C' _ => ?_)
        exact List.toFinset_card_of_nodup (hClosed'.2.1.filter _)
      · intro C₁ hC₁ C₂ hC₂ hNe
        refine Finset.disjoint_left.mpr (fun f hf₁ hf₂ => ?_)
        simp only [trisC_of, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hf₁ hf₂
        have hf3 : f.card = 3 := (hTriMemProps K' X₀' f hf₁.1).2.1
        rcases Finset.card_pos.mp (by omega : 0 < f.card) with ⟨v, hvf⟩
        exact Finset.disjoint_left.mp
          (hCompDisj K' X₀' C₁ C₂ (hPostMem hC₁) (hPostMem hC₂) hNe) (hf₁.2 hvf) (hf₂.2 hvf)
    unfold fc1edSurfChi fc1edCompChi
    rw [hV_card, hE_card, hF_len, Nat.cast_sum, Nat.cast_sum, Nat.cast_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]

  have hChiJump :
      (∑ C' ∈ postComps, fc1edCompChi K' X₀' C') = fc1edCompChi K₁ X₀₁ C_star + 2 := by
    have hPreExp := hSurfChiPerm hPerm_pre
    rw [hSurfChiAppend, hChiA, hVinter_pre, hEinter_pre] at hPreExp
    have hPostExp := hSurfChiPerm hPerm_post
    rw [hSurfChiAppend, hChiD, hVinter_post, hEinter_post] at hPostExp
    have hStarChi : fc1edCompChi K' X₀_ref C_star_ref = fc1edCompChi K₁ X₀₁ C_star := by
      rw [← hrefComp_star]
      exact (hRefChiGen hCstar).1
    linarith [hPreChiEq, hPostChiEq, hPreExp, hPostExp, hStarChi]

  
  have hSubPost : ∀ {f : Finset (Fin K'.n)},
      f ∈ tris_rem ++ (tris_D_neg ++ tris_D_pos) →
      f ∈ fc1SurfTris K' X₀' ∧ ∃ C' ∈ postComps, f ⊆ C' := by
    intro f hf
    have hfp : f ∈ tris_post := hPerm_post.mem_iff.mpr hf
    rcases List.mem_filter.mp hfp with ⟨hf_surf, hEx_dec⟩
    exact ⟨hf_surf, of_decide_eq_true hEx_dec⟩

  rcases List.exists_mem_of_ne_nil tris_D_neg hPatch_Dneg.1 with ⟨f_neg₀, hf_neg₀⟩
  rcases Finset.card_pos.mp (by linarith [hPatch_Dneg.2.2.1 f_neg₀ hf_neg₀] : 0 < f_neg₀.card)
    with ⟨v_neg, hv_neg_f₀⟩
  let C'_neg := fc1CompVerts K' X₀' v_neg

  have hNegPost : C'_neg ∈ postComps := by
    rcases (hSubPost (List.mem_append_right _ (List.mem_append_left _ hf_neg₀))).2
      with ⟨C', hC'_post, hf_sub⟩
    have hv_C' : v_neg ∈ C' := hf_sub hv_neg_f₀
    have hEq : C'_neg = C' :=
      (hCompBasic K' X₀' C' (Finset.mem_filter.mp hC'_post).1).2.2 v_neg hv_C'
    rwa [hEq]

  have hSub_Dneg : ∀ f ∈ tris_D_neg,
      f ∈ (fc1SurfTris K' X₀').filter (fun f => decide (f ⊆ C'_neg)) := by
    intro f hf
    have hf_surf : f ∈ fc1SurfTris K' X₀' :=
      (hSubPost (List.mem_append_right _ (List.mem_append_left _ hf))).1
    refine List.mem_filter.mpr ⟨hf_surf, decide_eq_true ?_⟩
    intro u hu
    have hv_sv : v_neg ∈ surf2Verts K'.n tris_D_neg := by
      simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨f_neg₀, hf_neg₀, hv_neg_f₀⟩
    have hu_sv : u ∈ surf2Verts K'.n tris_D_neg := by
      simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨f, hf, hu⟩
    have hWalkD := hPatch_Dneg.2.2.2.2.2.1.2 v_neg hv_sv u hu_sv
    have hWalkSurf : Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris K' X₀')) v_neg u := by
      refine Relation.ReflTransGen.mono (fun a b hab => ?_) _ _ hWalkD
      rcases hab with ⟨g, hg, ha, hb⟩
      exact ⟨g, (hSubPost (List.mem_append_right _ (List.mem_append_left _ hg))).1, ha, hb⟩
    dsimp only [C'_neg]
    unfold fc1CompVerts
    exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
      ⟨(hTriMemProps K' X₀' f hf_surf).1 hu, hWalkSurf⟩

  rcases List.exists_mem_of_ne_nil tris_D_pos hPatch_Dpos.1 with ⟨f_pos₀, hf_pos₀⟩
  rcases Finset.card_pos.mp (by linarith [hPatch_Dpos.2.2.1 f_pos₀ hf_pos₀] : 0 < f_pos₀.card)
    with ⟨v_pos, hv_pos_f₀⟩
  let C'_pos := fc1CompVerts K' X₀' v_pos

  have hPosPost : C'_pos ∈ postComps := by
    rcases (hSubPost (List.mem_append_right _ (List.mem_append_right _ hf_pos₀))).2
      with ⟨C', hC'_post, hf_sub⟩
    have hv_C' : v_pos ∈ C' := hf_sub hv_pos_f₀
    have hEq : C'_pos = C' :=
      (hCompBasic K' X₀' C' (Finset.mem_filter.mp hC'_post).1).2.2 v_pos hv_C'
    rwa [hEq]

  have hSub_Dpos : ∀ f ∈ tris_D_pos,
      f ∈ (fc1SurfTris K' X₀').filter (fun f => decide (f ⊆ C'_pos)) := by
    intro f hf
    have hf_surf : f ∈ fc1SurfTris K' X₀' :=
      (hSubPost (List.mem_append_right _ (List.mem_append_right _ hf))).1
    refine List.mem_filter.mpr ⟨hf_surf, decide_eq_true ?_⟩
    intro u hu
    have hv_sv : v_pos ∈ surf2Verts K'.n tris_D_pos := by
      simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨f_pos₀, hf_pos₀, hv_pos_f₀⟩
    have hu_sv : u ∈ surf2Verts K'.n tris_D_pos := by
      simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨f, hf, hu⟩
    have hWalkD := hPatch_Dpos.2.2.2.2.2.1.2 v_pos hv_sv u hu_sv
    have hWalkSurf : Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris K' X₀')) v_pos u := by
      refine Relation.ReflTransGen.mono (fun a b hab => ?_) _ _ hWalkD
      rcases hab with ⟨g, hg, ha, hb⟩
      exact ⟨g, (hSubPost (List.mem_append_right _ (List.mem_append_right _ hg))).1, ha, hb⟩
    dsimp only [C'_pos]
    unfold fc1CompVerts
    exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
      ⟨(hTriMemProps K' X₀' f hf_surf).1 hu, hWalkSurf⟩

  have hPreConn : ∀ {u w : Fin K'.n}, u ∈ C_star_ref → w ∈ C_star_ref →
      Relation.ReflTransGen (fc1SurfAdj tris_pre) u w := by
    intro u w hu hw
    have hw_comp : w ∈ fc1CompVerts K' X₀_ref u := by
      rw [(hCompBasic K' X₀_ref C_star_ref hCstar_ref).2.2 u hu]
      exact hw
    unfold fc1CompVerts at hw_comp
    have hWalk := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hw_comp).2
    clear hw hw_comp
    induction hWalk with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c hub hbc ih =>
      rcases hbc with ⟨g, hg_surf, hb_g, hc_g⟩
      have hb_X : b ∈ X₀_ref := (hTriMemProps K' X₀_ref g hg_surf).1 hb_g
      have hb_star : b ∈ C_star_ref := by
        rw [← (hCompBasic K' X₀_ref C_star_ref hCstar_ref).2.2 u hu]
        unfold fc1CompVerts
        exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hb_X, hub⟩
      have hg_sub : g ⊆ C_star_ref :=
        hTriSubComp K' X₀_ref C_star_ref g b hCstar_ref hg_surf hb_g hb_star
      exact ih.tail ⟨g, List.mem_filter.mpr ⟨hg_surf, decide_eq_true hg_sub⟩, hb_g, hc_g⟩

  let V_A := surf2Verts K'.n (tris_A_left ++ tris_A_right)
  have hFirstExit : ∀ {a b : Fin K'.n},
      Relation.ReflTransGen (fc1SurfAdj tris_pre) a b →
      a ∈ surf2Verts K'.n tris_rem →
      b ∈ V_A →
      ∃ z ∈ surf2Verts K'.n tris_rem ∩ V_A,
        Relation.ReflTransGen (fc1SurfAdj tris_rem) a z := by
    intro a b hab
    refine Relation.ReflTransGen.head_induction_on hab ?_ ?_
    · intro hb_rem hb_VA
      exact ⟨b, Finset.mem_inter.mpr ⟨hb_rem, hb_VA⟩, Relation.ReflTransGen.refl⟩
    · intro x c hxc _ ih hx_rem hb_VA
      by_cases hx_VA : x ∈ V_A
      · exact ⟨x, Finset.mem_inter.mpr ⟨hx_rem, hx_VA⟩, Relation.ReflTransGen.refl⟩
      · rcases hxc with ⟨g, hg_pre, hx_g, hc_g⟩
        have hg_rem : g ∈ tris_rem := by
          rcases List.mem_append.mp (hPerm_pre.mem_iff.mp hg_pre) with hg_r | hg_A
          · exact hg_r
          · exfalso
            apply hx_VA
            simp only [V_A, surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨g, hg_A, hx_g⟩
        have hc_rem : c ∈ surf2Verts K'.n tris_rem := by
          simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨g, hg_rem, hc_g⟩
        rcases ih hc_rem hb_VA with ⟨z, hz_mem, hcz⟩
        exact ⟨z, hz_mem, Relation.ReflTransGen.head ⟨g, hg_rem, hx_g, hc_g⟩ hcz⟩

  have hPostPair : postComps = ({C'_neg, C'_pos} : Finset (Finset (Fin K'.n))) := by
    ext C'
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hC'_post
      have hC'_comp : C' ∈ fc1SurfComps K' X₀' := (Finset.mem_filter.mp hC'_post).1
      rcases (hCompBasic K' X₀' C' hC'_comp).1 with ⟨u₀, hu₀C'⟩
      have hu₀_sv : u₀ ∈ surf2Verts K'.n
          ((fc1SurfTris K' X₀').filter (fun f => decide (f ⊆ C'))) := by
        rw [hCompSurfVerts K' X₀' C' hVerts' hC'_comp]
        exact hu₀C'
      simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_filter,
        decide_eq_true_eq] at hu₀_sv
      rcases hu₀_sv with ⟨f₀, ⟨hf₀_surf, hf₀C'⟩, hu₀_f₀⟩
      have hf₀_post : f₀ ∈ tris_post :=
        List.mem_filter.mpr ⟨hf₀_surf, decide_eq_true ⟨C', hC'_post, hf₀C'⟩⟩
      rcases List.mem_append.mp (hPerm_post.mem_iff.mp hf₀_post) with hf₀_rem | hf₀_D
      · 
        have hf₀_pre : f₀ ∈ tris_pre :=
          hPerm_pre.mem_iff.mpr (List.mem_append_left _ hf₀_rem)
        have hu₀_star : u₀ ∈ C_star_ref :=
          (of_decide_eq_true (List.mem_filter.mp hf₀_pre).2) hu₀_f₀
        have hu₀_rem : u₀ ∈ surf2Verts K'.n tris_rem := by
          simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨f₀, hf₀_rem, hu₀_f₀⟩
        rcases List.exists_mem_of_ne_nil tris_A_left hPatch_Aleft.1 with ⟨f_A, hf_A⟩
        rcases Finset.card_pos.mp
          (by linarith [hPatch_Aleft.2.2.1 f_A hf_A] : 0 < f_A.card) with ⟨w_A, hw_A_fA⟩
        have hf_A_pre : f_A ∈ tris_pre :=
          hPerm_pre.mem_iff.mpr (List.mem_append_right _ (List.mem_append_left _ hf_A))
        have hw_A_star : w_A ∈ C_star_ref :=
          (of_decide_eq_true (List.mem_filter.mp hf_A_pre).2) hw_A_fA
        have hw_A_VA : w_A ∈ V_A := by
          simp only [V_A, surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨f_A, List.mem_append_left _ hf_A, hw_A_fA⟩
        rcases hFirstExit (hPreConn hu₀_star hw_A_star) hu₀_rem hw_A_VA with ⟨z, hz_inter, huz⟩
        have hz_rem : z ∈ surf2Verts K'.n tris_rem := (Finset.mem_inter.mp hz_inter).1
        simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and] at hz_rem
        rcases hz_rem with ⟨g_z, hg_z_rem, hz_gz⟩
        have hz_X' : z ∈ X₀' :=
          (hTriMemProps K' X₀' g_z (hSubPost (List.mem_append_left _ hg_z_rem)).1).1 hz_gz
        have huz_surf : Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris K' X₀')) u₀ z := by
          refine Relation.ReflTransGen.mono (fun a b hab => ?_) _ _ huz
          rcases hab with ⟨g, hg, ha, hb⟩
          exact ⟨g, (hSubPost (List.mem_append_left _ hg)).1, ha, hb⟩
        have hz_C' : z ∈ C' := by
          rw [← (hCompBasic K' X₀' C' hC'_comp).2.2 u₀ hu₀C']
          unfold fc1CompVerts
          exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hz_X', huz_surf⟩
        have hz_R : z ∈ Finset.biUnion (R_neg ∪ R_pos) id := by
          rwa [← hVinter_pre]
        rcases Finset.mem_biUnion.mp hz_R with ⟨e_r, he_r, hz_er⟩
        rcases Finset.mem_union.mp he_r with he_neg | he_pos
        · have he_D := hRneg_sub e_r he_neg
          simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at he_D
          rcases he_D with ⟨_, f_d, hf_d, he_fd⟩
          have hz_neg : z ∈ C'_neg :=
            (of_decide_eq_true (List.mem_filter.mp (hSub_Dneg f_d hf_d)).2) (he_fd hz_er)
          exact Or.inl (hCompEqOfInter K' X₀' C' C'_neg z
            hC'_comp (Finset.mem_filter.mp hNegPost).1 hz_C' hz_neg)
        · have he_D := hRpos_sub e_r he_pos
          simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at he_D
          rcases he_D with ⟨_, f_d, hf_d, he_fd⟩
          have hz_pos : z ∈ C'_pos :=
            (of_decide_eq_true (List.mem_filter.mp (hSub_Dpos f_d hf_d)).2) (he_fd hz_er)
          exact Or.inr (hCompEqOfInter K' X₀' C' C'_pos z
            hC'_comp (Finset.mem_filter.mp hPosPost).1 hz_C' hz_pos)
      · rcases List.mem_append.mp hf₀_D with hf₀_Dneg | hf₀_Dpos
        · have hu₀_neg : u₀ ∈ C'_neg :=
            (of_decide_eq_true (List.mem_filter.mp (hSub_Dneg f₀ hf₀_Dneg)).2) hu₀_f₀
          exact Or.inl (hCompEqOfInter K' X₀' C' C'_neg u₀
            hC'_comp (Finset.mem_filter.mp hNegPost).1 hu₀C' hu₀_neg)
        · have hu₀_pos : u₀ ∈ C'_pos :=
            (of_decide_eq_true (List.mem_filter.mp (hSub_Dpos f₀ hf₀_Dpos)).2) hu₀_f₀
          exact Or.inr (hCompEqOfInter K' X₀' C' C'_pos u₀
            hC'_comp (Finset.mem_filter.mp hPosPost).1 hu₀C' hu₀_pos)
    · rintro (rfl | rfl)
      · exact hNegPost
      · exact hPosPost

  have hSepTris : C'_neg ≠ C'_pos →
      (∀ f ∈ (fc1SurfTris K' X₀').filter (fun f => decide (f ⊆ C'_neg)),
        f ∈ tris_rem ∨ f ∈ tris_D_neg) ∧
      (∀ f ∈ (fc1SurfTris K' X₀').filter (fun f => decide (f ⊆ C'_pos)),
        f ∈ tris_rem ∨ f ∈ tris_D_pos) := by
    intro hNe
    have hDisjNP : Disjoint C'_neg C'_pos :=
      hCompDisj K' X₀' C'_neg C'_pos
        (Finset.mem_filter.mp hNegPost).1 (Finset.mem_filter.mp hPosPost).1 hNe
    constructor
    · intro f hf
      rcases List.mem_filter.mp hf with ⟨hf_surf, hf_dec⟩
      have hf_sub : f ⊆ C'_neg := of_decide_eq_true hf_dec
      have hf_post : f ∈ tris_post :=
        List.mem_filter.mpr ⟨hf_surf, decide_eq_true ⟨C'_neg, hNegPost, hf_sub⟩⟩
      rcases List.mem_append.mp (hPerm_post.mem_iff.mp hf_post) with hf_rem | hf_D
      · exact Or.inl hf_rem
      · rcases List.mem_append.mp hf_D with hf_Dn | hf_Dp
        · exact Or.inr hf_Dn
        · exfalso
          have hf3 : f.card = 3 := (hTriMemProps K' X₀' f hf_surf).2.1
          rcases Finset.card_pos.mp (by omega : 0 < f.card) with ⟨v, hvf⟩
          exact Finset.disjoint_left.mp hDisjNP (hf_sub hvf)
            ((of_decide_eq_true (List.mem_filter.mp (hSub_Dpos f hf_Dp)).2) hvf)
    · intro f hf
      rcases List.mem_filter.mp hf with ⟨hf_surf, hf_dec⟩
      have hf_sub : f ⊆ C'_pos := of_decide_eq_true hf_dec
      have hf_post : f ∈ tris_post :=
        List.mem_filter.mpr ⟨hf_surf, decide_eq_true ⟨C'_pos, hPosPost, hf_sub⟩⟩
      rcases List.mem_append.mp (hPerm_post.mem_iff.mp hf_post) with hf_rem | hf_D
      · exact Or.inl hf_rem
      · rcases List.mem_append.mp hf_D with hf_Dn | hf_Dp
        · exfalso
          have hf3 : f.card = 3 := (hTriMemProps K' X₀' f hf_surf).2.1
          rcases Finset.card_pos.mp (by omega : 0 < f.card) with ⟨v, hvf⟩
          exact Finset.disjoint_left.mp hDisjNP
            ((of_decide_eq_true (List.mem_filter.mp (hSub_Dneg f hf_Dn)).2) hvf) (hf_sub hvf)
        · exact Or.inr hf_Dp

  exact ⟨bystanders, postComps, C'_neg, C'_pos,
    tris_rem, tris_D_neg, tris_D_pos,
    γ_neg, γ_pos, p_neg, p_pos, r_neg, r_pos,
    hDisj_bp, hCompsEq, hBystSum, hNegPost, hPosPost, hPostPair, hChiJump,
    hSub_Dneg, hSub_Dpos, hSepTris,
    hCont_neg, hLoop_neg, hMaps_neg, hEss_neg, hp_neg, hrCont_neg, hrMaps_neg, hrId_neg,
    hCont_pos, hLoop_pos, hMaps_pos, hEss_pos, hp_pos, hrCont_pos, hrMaps_pos, hrId_pos⟩

