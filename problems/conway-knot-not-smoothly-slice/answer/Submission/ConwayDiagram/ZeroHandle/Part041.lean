import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part034
import Submission.ConwayDiagram.ZeroHandle.Part037
import Submission.ConwayDiagram.ZeroHandle.Part040

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem ssbc_wall_lid_seam_euler_jump_two : SSBCConvexSimpEulerOneProp →
    ∀ (n_N n' : ℕ)
      (C' : Set (Fin n' → ℝ))
      (π' : (Fin n' → ℝ) →ₗ[ℝ] (Fin n_N → ℝ))
      (S_a : Set (Fin n_N → ℝ))
      (E_hat : R3 → (Fin n_N → ℝ))
      (S_orig_a : PBTCCombSurf2)
      (ι_orig_a : Fin S_orig_a.n → Fin n')
      (m' : ℕ)
      (S_fam' : Fin m' → PBTCCombSurf2)
      (ι_fam' : (j' : Fin m') → Fin (S_fam' j').n → Fin n')
      (F_a : Finset (Fin m')),
      Set.InjOn π' C' →
      ContinuousOn E_hat ssbcPlugBox →
      Set.InjOn E_hat ssbcPlugBox →
      (∀ x ∈ ssbcPlugBox, max (|x 0|) (|x 1|) = 3 / 2 → E_hat x ∈ S_a) →
      (∀ w ∈ S_a ∩ E_hat '' ssbcPlugBox,
        ∃ x ∈ ssbcPlugBox, max (|x 0|) (|x 1|) = 3 / 2 ∧ E_hat x = w) →
      IsPBTCClosedOrientSurf2 S_orig_a →
      Function.Injective ι_orig_a →
      Set.MapsTo (pbtcPushLinear ι_orig_a) S_orig_a.carrier C' →
      π' '' (pbtcPushLinear ι_orig_a '' S_orig_a.carrier) = S_a →
      (∀ j' ∈ F_a,
        IsPBTCClosedOrientSurf2 (S_fam' j') ∧
        Function.Injective (ι_fam' j') ∧
        Set.MapsTo (pbtcPushLinear (ι_fam' j')) (S_fam' j').carrier C') →
      (∀ j₁' ∈ F_a, ∀ j₂' ∈ F_a, j₁' ≠ j₂' →
        Disjoint (pbtcPushLinear (ι_fam' j₁') '' (S_fam' j₁').carrier)
                 (pbtcPushLinear (ι_fam' j₂') '' (S_fam' j₂').carrier)) →
      (let X_rem := S_a \ E_hat '' {x ∈ ssbcPlugBox | |x 2| < 1 / 2}
       let T_orig : Finset (Finset (Fin n')) :=
         (S_orig_a.tris.map (fun f => (pbtcTriFinset f).image ι_orig_a)).toFinset
       let T_surg : Finset (Finset (Fin n')) :=
         F_a.biUnion (fun j' =>
           ((S_fam' j').tris.map (fun f => (pbtcTriFinset f).image (ι_fam' j'))).toFinset)
       (⋃ j' ∈ F_a, π' '' (pbtcPushLinear (ι_fam' j') '' (S_fam' j').carrier)) =
         X_rem ∪ E_hat '' ssbcLidPos ∪ E_hat '' ssbcLidNeg ∧
       ∀ s : Finset (Fin n'),
         (s ∈ T_orig ↔
           (s ∈ T_surg ∧ π' '' zhSimplexCarrier n' s ⊆ X_rem) ∨
           (s ∈ T_orig ∧ π' '' zhSimplexCarrier n' s ⊆ E_hat '' ssbcMidWall)) ∧
         (s ∈ T_surg ↔
           (s ∈ T_orig ∧ π' '' zhSimplexCarrier n' s ⊆ X_rem) ∨
           (s ∈ T_surg ∧
             (π' '' zhSimplexCarrier n' s ⊆ E_hat '' ssbcLidPos ∨
              π' '' zhSimplexCarrier n' s ⊆ E_hat '' ssbcLidNeg))) ∧
         (s ∈ T_orig →
           ¬ (π' '' zhSimplexCarrier n' s ⊆ X_rem ∧
              π' '' zhSimplexCarrier n' s ⊆ E_hat '' ssbcMidWall)) ∧
         (s ∈ T_surg →
           ¬ (π' '' zhSimplexCarrier n' s ⊆ X_rem ∧
              (π' '' zhSimplexCarrier n' s ⊆ E_hat '' ssbcLidPos ∨
               π' '' zhSimplexCarrier n' s ⊆ E_hat '' ssbcLidNeg))) ∧
         (s ∈ T_orig → π' '' zhSimplexCarrier n' s ⊆ E_hat '' ssbcMidWall →
           ∃ k : Fin 2, ∃ sgn ∈ ({(-1 : ℝ), 1} : Set ℝ),
             π' '' zhSimplexCarrier n' s ⊆
               E_hat '' {x ∈ ssbcMidWall | x k.castSucc = sgn * (3 / 2 : ℝ)}) ∧
         (s ∈ T_surg →
           (π' '' zhSimplexCarrier n' s ⊆ E_hat '' ssbcLidPos ∨
            π' '' zhSimplexCarrier n' s ⊆ E_hat '' ssbcLidNeg) →
           ∀ x₁ ∈ ssbcPlugBox, ∀ x₂ ∈ ssbcPlugBox,
             E_hat x₁ ∈ π' '' zhSimplexCarrier n' s →
             E_hat x₂ ∈ π' '' zhSimplexCarrier n' s →
             ∀ α ∈ Set.Icc (0 : ℝ) 1,
               E_hat ((1 - α) • x₁ + α • x₂) = (1 - α) • E_hat x₁ + α • E_hat x₂) ∧
         (s ∈ T_orig → π' '' zhSimplexCarrier n' s ⊆ E_hat '' ssbcMidWall →
           ∀ x₁ ∈ ssbcPlugBox, ∀ x₂ ∈ ssbcPlugBox,
             E_hat x₁ ∈ π' '' zhSimplexCarrier n' s →
             E_hat x₂ ∈ π' '' zhSimplexCarrier n' s →
             ∀ α ∈ Set.Icc (0 : ℝ) 1,
               E_hat ((1 - α) • x₁ + α • x₂) = (1 - α) • E_hat x₁ + α • E_hat x₂)) →
      ∑ j' ∈ F_a, pecsSurfEuler (S_fam' j') = pecsSurfEuler S_orig_a + 2 :=
by
  
  
  
  have hMkR3_0 : ∀ x y z : ℝ, BraidClosure.mkR3 x y z 0 = x :=
    fun x y z => by simp [BraidClosure.mkR3]
  have hMkR3_1 : ∀ x y z : ℝ, BraidClosure.mkR3 x y z 1 = y :=
    fun x y z => by simp [BraidClosure.mkR3]
  have hMkR3_2 : ∀ x y z : ℝ, BraidClosure.mkR3 x y z 2 = z :=
    fun x y z => by simp [BraidClosure.mkR3]
  have hR3_ext : ∀ {u v : R3}, u 0 = v 0 → u 1 = v 1 → u 2 = v 2 → u = v := by
    intro u v h0 h1 h2
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hCont_mkR3 : ∀ {α : Type} [TopologicalSpace α] {f g h : α → ℝ},
      Continuous f → Continuous g → Continuous h →
      Continuous (fun a => BraidClosure.mkR3 (f a) (g a) (h a)) := by
    intro α _ f g h hf hg hh
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp [hf, hg, hh]
  have hPlugConv : Convex ℝ ssbcPlugBox := by
    intro x hx y hy a b ha hb hab
    have hCoord : ∀ i : Fin 3, {B : ℝ} → |x i| ≤ B → |y i| ≤ B → |(a • x + b • y) i| ≤ B := by
      intro i B hxi hyi
      change |a * x i + b * y i| ≤ B
      have h1 : |a * x i + b * y i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at h1
      have h2 : a * |x i| + b * |y i| ≤ a * B + b * B :=
        add_le_add (mul_le_mul_of_nonneg_left hxi ha) (mul_le_mul_of_nonneg_left hyi hb)
      have h3 : a * B + b * B = B := by linear_combination B * hab
      linarith
    refine ⟨max_le ?_ ?_, ?_⟩
    · exact hCoord 0 (le_trans (le_max_left _ _) hx.1) (le_trans (le_max_left _ _) hy.1)
    · exact hCoord 1 (le_trans (le_max_right _ _) hx.1) (le_trans (le_max_right _ _) hy.1)
    · exact hCoord 2 hx.2 hy.2
  have hSingleMemSimp : ∀ {n : ℕ} {s : Finset (Fin n)} {v : Fin n},
      v ∈ s → Pi.single v (1 : ℝ) ∈ zhSimplexCarrier n s := by
    intro n s v hv
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · simp only [Pi.single_apply]; split_ifs <;> norm_num
    · simp [Pi.single_apply]
    · have hne : i ≠ v := fun h => hi (h ▸ hv)
      simp [hne]
  have hPairMemSimp : ∀ {n : ℕ} {s : Finset (Fin n)} {u v : Fin n},
      u ∈ s → v ∈ s → ∀ {α : ℝ}, α ∈ Set.Icc (0 : ℝ) 1 →
        (1 - α) • Pi.single u (1 : ℝ) + α • Pi.single v (1 : ℝ) ∈ zhSimplexCarrier n s := by
    intro n s u v hu hv α hα
    rcases hα with ⟨hα0, hα1⟩
    have h1α : 0 ≤ 1 - α := by linarith
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      split_ifs <;> nlinarith
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp [Pi.single_apply]
    · have hiu : i ≠ u := fun h => hi (h ▸ hu)
      have hiv : i ≠ v := fun h => hi (h ▸ hv)
      simp [hiu, hiv]
  have hVertMemCarr : ∀ {n : ℕ} {T : Finset (Finset (Fin n))} {v : Fin n},
      v ∈ ssbcComplexVerts T → Pi.single v (1 : ℝ) ∈ ssbcComplexCarrier n T := by
    intro n T v hv
    rcases Finset.mem_biUnion.mp hv with ⟨s, hs, hvs⟩
    exact Set.mem_iUnion₂.mpr ⟨s, hs, hSingleMemSimp hvs⟩
  have hEulerDisjVerts : ∀ {n : ℕ} {A B : Finset (Finset (Fin n))},
      Disjoint (ssbcComplexVerts A) (ssbcComplexVerts B) →
      (∀ s ∈ A, s.Nonempty) →
      ssbcComplexEuler (A ∪ B) = ssbcComplexEuler A + ssbcComplexEuler B := by
    intro n A B hDisjV hNeA
    have hVU : ssbcComplexVerts (A ∪ B) = ssbcComplexVerts A ∪ ssbcComplexVerts B :=
      Finset.union_biUnion
    have hEU : ssbcComplexEdges (A ∪ B) = ssbcComplexEdges A ∪ ssbcComplexEdges B :=
      Finset.union_biUnion
    have hDisjE : Disjoint (ssbcComplexEdges A) (ssbcComplexEdges B) := by
      rw [Finset.disjoint_left]
      intro e heA heB
      rcases Finset.mem_biUnion.mp heA with ⟨sA, hsA, he_sA⟩
      rcases Finset.mem_biUnion.mp heB with ⟨sB, hsB, he_sB⟩
      rcases Finset.mem_powersetCard.mp he_sA with ⟨he_subA, he_card⟩
      rcases Finset.mem_powersetCard.mp he_sB with ⟨he_subB, _⟩
      have hne : e.Nonempty := Finset.card_pos.mp (by omega)
      rcases hne with ⟨u, hu⟩
      exact Finset.disjoint_left.mp hDisjV
        (Finset.mem_biUnion.mpr ⟨sA, hsA, he_subA hu⟩)
        (Finset.mem_biUnion.mpr ⟨sB, hsB, he_subB hu⟩)
    have hDisjT : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro s hsA hsB
      rcases hNeA s hsA with ⟨u, hu⟩
      exact Finset.disjoint_left.mp hDisjV
        (Finset.mem_biUnion.mpr ⟨s, hsA, hu⟩)
        (Finset.mem_biUnion.mpr ⟨s, hsB, hu⟩)
    unfold ssbcComplexEuler
    rw [hVU, hEU, Finset.card_union_of_disjoint hDisjV,
        Finset.card_union_of_disjoint hDisjE, Finset.card_union_of_disjoint hDisjT]
    push_cast
    ring

  
  
  
  have hPushSingle : ∀ (n' : ℕ) (S : PBTCCombSurf2) (ι : Fin S.n → Fin n'),
      IsPBTCClosedOrientSurf2 S → Function.Injective ι →
      let T_S : Finset (Finset (Fin n')) :=
        (S.tris.map (fun f => (pbtcTriFinset f).image ι)).toFinset
      (∀ s ∈ T_S, s.card = 3) ∧
      pbtcPushLinear ι '' S.carrier = ssbcComplexCarrier n' T_S ∧
      ssbcComplexEuler T_S = pecsSurfEuler S ∧
      (∀ e ∈ ssbcComplexEdges T_S, (T_S.filter (fun s => e ⊆ s)).card = 2) := by
    intro n' S ι hOri hInj T_S
    have hSimpPush : ∀ c : Finset (Fin S.n),
        pbtcPushLinear ι '' zhSimplexCarrier S.n c = zhSimplexCarrier n' (c.image ι) := by
      intro c
      ext w'
      constructor
      · rintro ⟨u, ⟨hu0, hu1, hus⟩, rfl⟩
        refine ⟨fun k => ?_, ?_, fun k hk => ?_⟩
        · change 0 ≤ (∑ i : Fin S.n, u i • Pi.single (ι i) (1 : ℝ)) k
          rw [Finset.sum_apply]
          refine Finset.sum_nonneg fun i _ => ?_
          simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
          split_ifs <;> linarith [hu0 i]
        · change ∑ k : Fin n', (∑ i : Fin S.n, u i • Pi.single (ι i) (1 : ℝ)) k = 1
          trans ∑ k : Fin n', ∑ i : Fin S.n, u i * (if k = ι i then (1 : ℝ) else 0)
          · refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_apply]
            exact Finset.sum_congr rfl fun i _ => by simp [Pi.single_apply]
          · rw [Finset.sum_comm]
            trans ∑ i : Fin S.n, u i
            · exact Finset.sum_congr rfl fun i _ => by simp
            · exact hu1
        · change (∑ i : Fin S.n, u i • Pi.single (ι i) (1 : ℝ)) k = 0
          rw [Finset.sum_apply]
          refine Finset.sum_eq_zero fun i _ => ?_
          simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
          split_ifs with hik
          · subst hik
            have hi_not : i ∉ c := fun hi => hk (Finset.mem_image_of_mem ι hi)
            rw [hus i hi_not, zero_mul]
          · ring
      · rintro ⟨hw0, hw1, hws⟩
        let u : Fin S.n → ℝ := fun i => w' (ι i)
        refine ⟨u, ⟨fun i => hw0 (ι i), ?_, fun i hi => ?_⟩, ?_⟩
        · have hImgEq : ∑ i : Fin S.n, w' (ι i) = ∑ k ∈ Finset.univ.image ι, w' k :=
            (Finset.sum_image (fun i _ j _ h => hInj h)).symm
          have hSubEq : ∑ k ∈ Finset.univ.image ι, w' k = ∑ k : Fin n', w' k := by
            refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk_not => ?_
            refine hws k fun hk_in => hk_not ?_
            rcases Finset.mem_image.mp hk_in with ⟨i, _, rfl⟩
            exact Finset.mem_image_of_mem ι (Finset.mem_univ i)
          exact hImgEq.trans (hSubEq.trans hw1)
        · refine hws (ι i) fun hmem => hi ?_
          rcases Finset.mem_image.mp hmem with ⟨j, hj, hEq⟩
          exact hInj hEq ▸ hj
        · ext k
          change (∑ i : Fin S.n, w' (ι i) • Pi.single (ι i) (1 : ℝ)) k = w' k
          rw [Finset.sum_apply]
          by_cases hk : ∃ i : Fin S.n, ι i = k
          · rcases hk with ⟨i₀, rfl⟩
            trans ∑ i : Fin S.n, if i = i₀ then w' (ι i₀) else 0
            · refine Finset.sum_congr rfl fun i _ => ?_
              by_cases hi : i = i₀
              · subst hi; simp
              · have hne : ι i₀ ≠ ι i := fun h => hi (hInj h.symm)
                simp [hne, hi]
            · simp
          · push_neg at hk
            have hL : ∑ x : Fin S.n, (w' (ι x) • Pi.single (ι x) (1 : ℝ)) k = 0 := by
              refine Finset.sum_eq_zero fun i _ => ?_
              have hne : k ≠ ι i := (hk i).symm
              simp [hne]
            have hk_not : k ∉ c.image ι := by
              intro hmem
              rcases Finset.mem_image.mp hmem with ⟨i, _, hEq⟩
              exact hk i hEq
            rw [hL, hws k hk_not]
    have hCard3 : ∀ s ∈ T_S, s.card = 3 := by
      intro s hs
      rcases List.mem_map.mp (List.mem_toFinset.mp hs) with ⟨f, hf, rfl⟩
      rw [Finset.card_image_of_injective _ hInj]
      exact hOri.2.2.1 f hf
    have hCarrEq : pbtcPushLinear ι '' S.carrier = ssbcComplexCarrier n' T_S := by
      ext w'
      simp only [PBTCCombSurf2.carrier, ssbcComplexCarrier, Set.mem_image, Set.mem_setOf_eq,
        Set.mem_iUnion, T_S, List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨u, ⟨f, hf, hu⟩, rfl⟩
        refine ⟨(pbtcTriFinset f).image ι, ⟨f, hf, rfl⟩, ?_⟩
        rw [← hSimpPush]
        exact ⟨u, hu, rfl⟩
      · rintro ⟨_, ⟨f, hf, rfl⟩, hw'⟩
        rw [← hSimpPush] at hw'
        rcases hw' with ⟨u, hu, rfl⟩
        exact ⟨u, ⟨f, hf, hu⟩, rfl⟩
    have hL_eq : S.tris.map (fun f => (pbtcTriFinset f).image ι) =
        (S.tris.map pbtcTriFinset).map (Finset.image ι) := by
      rw [List.map_map]; rfl
    have hNodupL : (S.tris.map (fun f => (pbtcTriFinset f).image ι)).Nodup := by
      rw [hL_eq]
      exact hOri.2.1.map (Finset.image_injective hInj)
    have hCardT : T_S.card = S.tris.length := by
      dsimp only [T_S]
      rw [List.toFinset_card_of_nodup hNodupL, List.length_map]
    have hVertsEq : ssbcComplexVerts T_S = Finset.univ.image ι := by
      ext x
      simp only [ssbcComplexVerts, T_S, Finset.mem_biUnion, List.mem_toFinset, List.mem_map,
        id_eq, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, ⟨f, _, rfl⟩, hx⟩
        rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
        exact ⟨u, rfl⟩
      · rintro ⟨u, rfl⟩
        rcases hOri.2.2.2.1 u with ⟨f, hf, hu⟩
        exact ⟨(pbtcTriFinset f).image ι, ⟨f, hf, rfl⟩, Finset.mem_image_of_mem ι hu⟩
    have hCardV : (ssbcComplexVerts T_S).card = S.n := by
      rw [hVertsEq, Finset.card_image_of_injective _ hInj, Finset.card_univ, Fintype.card_fin]
    have hEdgesEq : ssbcComplexEdges T_S = S.edgeSet.image (Finset.image ι) := by
      ext e'
      simp only [ssbcComplexEdges, T_S, Finset.mem_biUnion, List.mem_toFinset, List.mem_map,
        Finset.mem_powersetCard, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨f, hf, rfl⟩, he'_sub, he'_card⟩
        let e₀ : Finset (Fin S.n) := (pbtcTriFinset f).filter (fun u => ι u ∈ e')
        have he₀_img : e₀.image ι = e' := by
          ext x
          simp only [e₀, Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro ⟨u, ⟨_, hxu⟩, rfl⟩; exact hxu
          · intro hx
            rcases Finset.mem_image.mp (he'_sub hx) with ⟨u, hu, rfl⟩
            exact ⟨u, ⟨hu, hx⟩, rfl⟩
        have he₀_card : e₀.card = 2 := by
          have h1 : (e₀.image ι).card = e'.card := congrArg Finset.card he₀_img
          rw [Finset.card_image_of_injective _ hInj, he'_card] at h1
          exact h1
        have he₀_sub : e₀ ⊆ pbtcTriFinset f := Finset.filter_subset _ _
        have he₀_mem : e₀ ∈ S.edgeSet := by
          simp only [PBTCCombSurf2.edgeSet, Finset.mem_filter, Finset.mem_powersetCard]
          have hf_mem : f ∈ S.tris.filter (fun g => decide (e₀ ⊆ pbtcTriFinset g)) :=
            List.mem_filter.mpr ⟨hf, decide_eq_true he₀_sub⟩
          exact ⟨⟨Finset.subset_univ _, he₀_card⟩, List.length_pos_of_mem hf_mem⟩
        exact ⟨e₀, he₀_mem, he₀_img⟩
      · rintro ⟨e₀, he₀, rfl⟩
        simp only [PBTCCombSurf2.edgeSet, Finset.mem_filter, Finset.mem_powersetCard] at he₀
        rcases List.exists_mem_of_length_pos he₀.2 with ⟨f, hf_filt⟩
        rcases List.mem_filter.mp hf_filt with ⟨hf, he₀_sub_dec⟩
        have he₀_sub : e₀ ⊆ pbtcTriFinset f := of_decide_eq_true he₀_sub_dec
        refine ⟨(pbtcTriFinset f).image ι, ⟨f, hf, rfl⟩,
          Finset.image_subset_image he₀_sub, ?_⟩
        rw [Finset.card_image_of_injective _ hInj]
        exact he₀.1.2
    have hCardE : (ssbcComplexEdges T_S).card = S.edgeSet.card := by
      rw [hEdgesEq, Finset.card_image_of_injective _ (Finset.image_injective hInj)]
    have hEuler : ssbcComplexEuler T_S = pecsSurfEuler S := by
      unfold ssbcComplexEuler pecsSurfEuler
      rw [hCardV, hCardE, hCardT]
    have hDeg2 : ∀ e' ∈ ssbcComplexEdges T_S, (T_S.filter (fun s => e' ⊆ s)).card = 2 := by
      intro e' he'
      rw [hEdgesEq] at he'
      rcases Finset.mem_image.mp he' with ⟨e₀, he₀, rfl⟩
      let L' := S.tris.map (fun f => (pbtcTriFinset f).image ι)
      let L_filt := L'.filter (fun s => decide (e₀.image ι ⊆ s))
      have hNodupFilt : L_filt.Nodup := hNodupL.filter _
      have hToFin : L_filt.toFinset = T_S.filter (fun s => e₀.image ι ⊆ s) := by
        ext s
        simp [L_filt, L', T_S]
      rw [← hToFin, List.toFinset_card_of_nodup hNodupFilt]
      dsimp only [L_filt, L']
      rw [List.filter_map, List.length_map]
      have hPredEq :
          (fun f : Fin S.n × Fin S.n × Fin S.n =>
            decide (e₀.image ι ⊆ (pbtcTriFinset f).image ι)) =
          (fun f => decide (e₀ ⊆ pbtcTriFinset f)) := by
        funext f
        simp [Finset.image_subset_image_iff hInj]
      change (List.filter (fun f => decide (e₀.image ι ⊆ (pbtcTriFinset f).image ι)) S.tris).length = 2
      rw [hPredEq]
      exact hOri.2.2.2.2.1 e₀ he₀
    exact ⟨hCard3, hCarrEq, hEuler, hDeg2⟩

  have hPushFam : ∀ (n' m' : ℕ) (S_fam' : Fin m' → PBTCCombSurf2)
      (ι_fam' : (j' : Fin m') → Fin (S_fam' j').n → Fin n') (F_a : Finset (Fin m')),
      (∀ j' ∈ F_a, IsPBTCClosedOrientSurf2 (S_fam' j') ∧ Function.Injective (ι_fam' j')) →
      (∀ j₁' ∈ F_a, ∀ j₂' ∈ F_a, j₁' ≠ j₂' →
        Disjoint (pbtcPushLinear (ι_fam' j₁') '' (S_fam' j₁').carrier)
                 (pbtcPushLinear (ι_fam' j₂') '' (S_fam' j₂').carrier)) →
      let T_surg : Finset (Finset (Fin n')) :=
        F_a.biUnion (fun j' =>
          ((S_fam' j').tris.map (fun f => (pbtcTriFinset f).image (ι_fam' j'))).toFinset)
      (∀ s ∈ T_surg, s.card = 3) ∧
      (⋃ j' ∈ F_a, pbtcPushLinear (ι_fam' j') '' (S_fam' j').carrier) =
        ssbcComplexCarrier n' T_surg ∧
      ssbcComplexEuler T_surg = ∑ j' ∈ F_a, pecsSurfEuler (S_fam' j') ∧
      (∀ e ∈ ssbcComplexEdges T_surg, (T_surg.filter (fun s => e ⊆ s)).card = 2) := by
    intro n' m' S_fam' ι_fam' F_a hProps hDisj T_surg
    let T' : Fin m' → Finset (Finset (Fin n')) :=
      fun j' => ((S_fam' j').tris.map (fun f => (pbtcTriFinset f).image (ι_fam' j'))).toFinset
    have hEach := fun j' (hj' : j' ∈ F_a) =>
      hPushSingle n' (S_fam' j') (ι_fam' j') (hProps j' hj').1 (hProps j' hj').2
    have hCard3 : ∀ s ∈ T_surg, s.card = 3 := by
      intro s hs
      rcases Finset.mem_biUnion.mp hs with ⟨j', hj', hsj⟩
      exact (hEach j' hj').1 s hsj
    have hCarrEq : (⋃ j' ∈ F_a, pbtcPushLinear (ι_fam' j') '' (S_fam' j').carrier) =
        ssbcComplexCarrier n' T_surg := by
      ext w'
      simp only [Set.mem_iUnion, ssbcComplexCarrier, T_surg, Finset.mem_biUnion]
      constructor
      · rintro ⟨j', hj', hw'⟩
        rw [(hEach j' hj').2.1] at hw'
        rcases Set.mem_iUnion₂.mp hw' with ⟨s, hs, hws⟩
        exact ⟨s, ⟨j', hj', hs⟩, hws⟩
      · rintro ⟨s, ⟨j', hj', hs⟩, hws⟩
        refine ⟨j', hj', ?_⟩
        rw [(hEach j' hj').2.1]
        exact Set.mem_iUnion₂.mpr ⟨s, hs, hws⟩
    have hDisjV : ∀ j₁' ∈ F_a, ∀ j₂' ∈ F_a, j₁' ≠ j₂' →
        Disjoint (ssbcComplexVerts (T' j₁')) (ssbcComplexVerts (T' j₂')) := by
      intro j₁' hj₁' j₂' hj₂' hne
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      have hw₁ : Pi.single v (1 : ℝ) ∈ pbtcPushLinear (ι_fam' j₁') '' (S_fam' j₁').carrier := by
        rw [(hEach j₁' hj₁').2.1]; exact hVertMemCarr hv₁
      have hw₂ : Pi.single v (1 : ℝ) ∈ pbtcPushLinear (ι_fam' j₂') '' (S_fam' j₂').carrier := by
        rw [(hEach j₂' hj₂').2.1]; exact hVertMemCarr hv₂
      exact Set.disjoint_left.mp (hDisj j₁' hj₁' j₂' hj₂' hne) hw₁ hw₂
    have hDisjE : (F_a : Set (Fin m')).PairwiseDisjoint (fun j' => ssbcComplexEdges (T' j')) := by
      intro j₁' hj₁' j₂' hj₂' hne
      change Disjoint (ssbcComplexEdges (T' j₁')) (ssbcComplexEdges (T' j₂'))
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      rcases Finset.mem_biUnion.mp he₁ with ⟨s₁, hs₁, he_s₁⟩
      rcases Finset.mem_biUnion.mp he₂ with ⟨s₂, hs₂, he_s₂⟩
      rcases Finset.mem_powersetCard.mp he_s₁ with ⟨hsub₁, hcard⟩
      rcases Finset.mem_powersetCard.mp he_s₂ with ⟨hsub₂, _⟩
      rcases Finset.card_pos.mp (by omega : 0 < e.card) with ⟨u, hu⟩
      exact Finset.disjoint_left.mp (hDisjV j₁' hj₁' j₂' hj₂' hne)
        (Finset.mem_biUnion.mpr ⟨s₁, hs₁, hsub₁ hu⟩)
        (Finset.mem_biUnion.mpr ⟨s₂, hs₂, hsub₂ hu⟩)
    have hDisjT : (F_a : Set (Fin m')).PairwiseDisjoint T' := by
      intro j₁' hj₁' j₂' hj₂' hne
      change Disjoint (T' j₁') (T' j₂')
      rw [Finset.disjoint_left]
      intro s hs₁ hs₂
      have hcard3 : s.card = 3 := (hEach j₁' hj₁').1 s hs₁
      rcases Finset.card_pos.mp (by omega : 0 < s.card) with ⟨u, hu⟩
      exact Finset.disjoint_left.mp (hDisjV j₁' hj₁' j₂' hj₂' hne)
        (Finset.mem_biUnion.mpr ⟨s, hs₁, hu⟩)
        (Finset.mem_biUnion.mpr ⟨s, hs₂, hu⟩)
    have hV_bi : ssbcComplexVerts T_surg = F_a.biUnion (fun j' => ssbcComplexVerts (T' j')) := by
      dsimp only [ssbcComplexVerts, T_surg, T']
      exact Finset.biUnion_biUnion _ _ _
    have hE_bi : ssbcComplexEdges T_surg = F_a.biUnion (fun j' => ssbcComplexEdges (T' j')) := by
      dsimp only [ssbcComplexEdges, T_surg, T']
      exact Finset.biUnion_biUnion _ _ _
    have hEuler : ssbcComplexEuler T_surg = ∑ j' ∈ F_a, pecsSurfEuler (S_fam' j') := by
      unfold ssbcComplexEuler
      rw [hV_bi, hE_bi, Finset.card_biUnion hDisjV, Finset.card_biUnion hDisjE,
          Finset.card_biUnion hDisjT]
      push_cast
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j' hj' => ?_
      exact (hEach j' hj').2.2.1
    have hDeg2 : ∀ e ∈ ssbcComplexEdges T_surg, (T_surg.filter (fun s => e ⊆ s)).card = 2 := by
      intro e he
      rw [hE_bi] at he
      rcases Finset.mem_biUnion.mp he with ⟨j₀', hj₀', he₀⟩
      rcases Finset.mem_biUnion.mp he₀ with ⟨s₀, hs₀, he_s₀⟩
      rcases Finset.mem_powersetCard.mp he_s₀ with ⟨hsub₀, hcard⟩
      rcases Finset.card_pos.mp (by omega : 0 < e.card) with ⟨u, hu⟩
      have hu_V₀ : u ∈ ssbcComplexVerts (T' j₀') :=
        Finset.mem_biUnion.mpr ⟨s₀, hs₀, hsub₀ hu⟩
      have hFiltEq : T_surg.filter (fun s => e ⊆ s) = (T' j₀').filter (fun s => e ⊆ s) := by
        ext s
        simp only [Finset.mem_filter, T_surg, Finset.mem_biUnion]
        constructor
        · rintro ⟨⟨j', hj', hs⟩, he_s⟩
          by_cases hEq : j' = j₀'
          · subst hEq; exact ⟨hs, he_s⟩
          · exfalso
            exact Finset.disjoint_left.mp (hDisjV j' hj' j₀' hj₀' hEq)
              (Finset.mem_biUnion.mpr ⟨s, hs, he_s hu⟩) hu_V₀
        · rintro ⟨hs, he_s⟩
          exact ⟨⟨j₀', hj₀', hs⟩, he_s⟩
      rw [hFiltEq]
      exact (hEach j₀' hj₀').2.2.2 e he₀
    exact ⟨hCard3, hCarrEq, hEuler, hDeg2⟩

  
  
  
  have hSimpExpand3 : ∀ {n' : ℕ} {s : Finset (Fin n')} {v₀ v₁ v₂ : Fin n'},
      v₀ ≠ v₁ → v₀ ≠ v₂ → v₁ ≠ v₂ → s = {v₀, v₁, v₂} →
      ∀ w ∈ zhSimplexCarrier n' s,
        w v₀ + w v₁ + w v₂ = 1 ∧
        w = w v₀ • Pi.single v₀ (1 : ℝ) + w v₁ • Pi.single v₁ (1 : ℝ) +
            w v₂ • Pi.single v₂ (1 : ℝ) ∧
        ∀ {E : Type} [AddCommMonoid E] [Module ℝ E] (g : Fin n' → E),
          ∑ i : Fin n', w i • g i = w v₀ • g v₀ + w v₁ • g v₁ + w v₂ • g v₂ := by
    intro n' s v₀ v₁ v₂ h01 h02 h12 hs_eq w ⟨_, hw1, hws⟩
    have hv₀_not : v₀ ∉ ({v₁, v₂} : Finset (Fin n')) := by simp [h01, h02]
    have hv₁_not : v₁ ∉ ({v₂} : Finset (Fin n')) := by simp [h12]
    have hSum1 : w v₀ + w v₁ + w v₂ = 1 := by
      have hSub : ∑ i ∈ s, w i = ∑ i : Fin n', w i :=
        Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => hws i hi)
      rw [hs_eq, Finset.sum_insert hv₀_not, Finset.sum_insert hv₁_not, Finset.sum_singleton,
          ← add_assoc] at hSub
      exact hSub.trans hw1
    have hSumG : ∀ {E : Type} [AddCommMonoid E] [Module ℝ E] (g : Fin n' → E),
        ∑ i : Fin n', w i • g i = w v₀ • g v₀ + w v₁ • g v₁ + w v₂ • g v₂ := by
      intro E _ _ g
      have hSub : ∑ i ∈ s, w i • g i = ∑ i : Fin n', w i • g i := by
        refine Finset.sum_subset (Finset.subset_univ s) fun i _ hi => ?_
        rw [hws i hi, zero_smul]
      rw [← hSub, hs_eq, Finset.sum_insert hv₀_not, Finset.sum_insert hv₁_not,
          Finset.sum_singleton, add_assoc]
    have hW_eq : w = w v₀ • Pi.single v₀ (1 : ℝ) + w v₁ • Pi.single v₁ (1 : ℝ) +
        w v₂ • Pi.single v₂ (1 : ℝ) := by
      have hBasis : w = ∑ i : Fin n', w i • Pi.single i (1 : ℝ) := by
        ext k
        rw [Finset.sum_apply]
        simp [Pi.single_apply]
      exact hBasis.trans (hSumG (fun i => Pi.single i (1 : ℝ)))
    exact ⟨hSum1, hW_eq, hSumG⟩

  have hBary3_Ehat : ∀ {n_N n' : ℕ} (π' : (Fin n' → ℝ) →ₗ[ℝ] (Fin n_N → ℝ))
      (E_hat : R3 → (Fin n_N → ℝ)) (s : Finset (Fin n'))
      (v₀ v₁ v₂ : Fin n') (x₀ x₁ x₂ : R3),
      v₀ ≠ v₁ → v₀ ≠ v₂ → v₁ ≠ v₂ → s = {v₀, v₁, v₂} →
      x₀ ∈ ssbcPlugBox → x₁ ∈ ssbcPlugBox → x₂ ∈ ssbcPlugBox →
      E_hat x₀ = π' (Pi.single v₀ 1) →
      E_hat x₁ = π' (Pi.single v₁ 1) →
      E_hat x₂ = π' (Pi.single v₂ 1) →
      (∀ y₁ ∈ ssbcPlugBox, ∀ y₂ ∈ ssbcPlugBox,
        E_hat y₁ ∈ π' '' zhSimplexCarrier n' s →
        E_hat y₂ ∈ π' '' zhSimplexCarrier n' s →
        ∀ α ∈ Set.Icc (0 : ℝ) 1,
          E_hat ((1 - α) • y₁ + α • y₂) = (1 - α) • E_hat y₁ + α • E_hat y₂) →
      ∀ w ∈ zhSimplexCarrier n' s,
        w v₀ • x₀ + w v₁ • x₁ + w v₂ • x₂ ∈ ssbcPlugBox ∧
        E_hat (w v₀ • x₀ + w v₁ • x₁ + w v₂ • x₂) = π' w := by
    intro n_N n' π' E_hat s v₀ v₁ v₂ x₀ x₁ x₂ h01 h02 h12 hs_eq
      hx₀ hx₁ hx₂ hEx₀ hEx₁ hEx₂ hAff w hw
    rcases hSimpExpand3 h01 h02 h12 hs_eq w hw with ⟨hSum1, hW_eq, _⟩
    have hw0_nn : 0 ≤ w v₀ := hw.1 v₀
    have hw1_nn : 0 ≤ w v₁ := hw.1 v₁
    have hw2_nn : 0 ≤ w v₂ := hw.1 v₂
    have hv₀_mem : v₀ ∈ s := by simp [hs_eq]
    have hv₁_mem : v₁ ∈ s := by simp [hs_eq]
    have hv₂_mem : v₂ ∈ s := by simp [hs_eq]
    have hEx₀_in : E_hat x₀ ∈ π' '' zhSimplexCarrier n' s :=
      ⟨Pi.single v₀ 1, hSingleMemSimp hv₀_mem, hEx₀.symm⟩
    have hEx₁_in : E_hat x₁ ∈ π' '' zhSimplexCarrier n' s :=
      ⟨Pi.single v₁ 1, hSingleMemSimp hv₁_mem, hEx₁.symm⟩
    have hEx₂_in : E_hat x₂ ∈ π' '' zhSimplexCarrier n' s :=
      ⟨Pi.single v₂ 1, hSingleMemSimp hv₂_mem, hEx₂.symm⟩
    have hPiW : π' w = w v₀ • E_hat x₀ + w v₁ • E_hat x₁ + w v₂ • E_hat x₂ := by
      conv_lhs => rw [hW_eq]
      rw [map_add, map_add, map_smul, map_smul, map_smul, hEx₀, hEx₁, hEx₂]
    by_cases h12_zero : w v₁ + w v₂ = 0
    · have hw1_z : w v₁ = 0 := by linarith
      have hw2_z : w v₂ = 0 := by linarith
      have hw0_1 : w v₀ = 1 := by linarith
      rw [hw0_1, hw1_z, hw2_z, one_smul, zero_smul, zero_smul, add_zero, add_zero]
      rw [hPiW, hw0_1, hw1_z, hw2_z, one_smul, zero_smul, zero_smul, add_zero, add_zero]
      exact ⟨hx₀, rfl⟩
    · have h12_pos : 0 < w v₁ + w v₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12_zero)
      let α : ℝ := w v₁ + w v₂
      let β : ℝ := w v₂ / (w v₁ + w v₂)
      have hα_mem : α ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [α]; linarith, by dsimp [α]; linarith⟩
      have hβ_mem : β ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hw2_nn (le_of_lt h12_pos), (div_le_one h12_pos).mpr (by linarith)⟩
      have h1α : 1 - α = w v₀ := by dsimp [α]; linarith
      have hα1β : α * (1 - β) = w v₁ := by
        dsimp [α, β]; field_simp [h12_zero]; ring
      have hαβ : α * β = w v₂ := by
        dsimp [α, β]; field_simp [h12_zero]
      let y₁₂ : R3 := (1 - β) • x₁ + β • x₂
      have hy₁₂_plug : y₁₂ ∈ ssbcPlugBox :=
        hPlugConv hx₁ hx₂ (by linarith [hβ_mem.2]) hβ_mem.1 (by ring)
      have hEy₁₂_eq : E_hat y₁₂ = (1 - β) • E_hat x₁ + β • E_hat x₂ :=
        hAff x₁ hx₁ x₂ hx₂ hEx₁_in hEx₂_in β hβ_mem
      have hEy₁₂_in : E_hat y₁₂ ∈ π' '' zhSimplexCarrier n' s := by
        refine ⟨(1 - β) • Pi.single v₁ (1 : ℝ) + β • Pi.single v₂ (1 : ℝ),
          hPairMemSimp hv₁_mem hv₂_mem hβ_mem, ?_⟩
        rw [map_add, map_smul, map_smul, ← hEx₁, ← hEx₂, ← hEy₁₂_eq]
      have hCombEq : (1 - α) • x₀ + α • y₁₂ = w v₀ • x₀ + w v₁ • x₁ + w v₂ • x₂ := by
        dsimp only [y₁₂]
        rw [smul_add, smul_smul, smul_smul, h1α, hα1β, hαβ, add_assoc]
      rw [← hCombEq]
      have hPlug_all : (1 - α) • x₀ + α • y₁₂ ∈ ssbcPlugBox :=
        hPlugConv hx₀ hy₁₂_plug (by linarith [hα_mem.2]) hα_mem.1 (by ring)
      refine ⟨hPlug_all, ?_⟩
      rw [hAff x₀ hx₀ y₁₂ hy₁₂_plug hEx₀_in hEy₁₂_in α hα_mem, hEy₁₂_eq,
          smul_add, smul_smul, smul_smul, h1α, hα1β, hαβ, hPiW, add_assoc]

  
  
  
  have hRectPatch : ∀ (hConvProp : SSBCConvexSimpEulerOneProp)
      (n_N n' : ℕ) (C' : Set (Fin n' → ℝ)) (π' : (Fin n' → ℝ) →ₗ[ℝ] (Fin n_N → ℝ))
      (E_hat : R3 → (Fin n_N → ℝ)) (L : ℝ × ℝ → R3) (proj : R3 → ℝ × ℝ)
      (a₁ b₁ a₂ b₂ : ℝ) (T_P : Finset (Finset (Fin n'))),
      Set.InjOn π' C' →
      ContinuousOn E_hat ssbcPlugBox →
      Set.InjOn E_hat ssbcPlugBox →
      Continuous L →
      (∀ p : ℝ × ℝ, proj (L p) = p) →
      (∀ p₁ p₂ : ℝ × ℝ, ∀ α : ℝ, L ((1 - α) • p₁ + α • p₂) = (1 - α) • L p₁ + α • L p₂) →
      a₁ < b₁ → a₂ < b₂ →
      L '' (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) ⊆ ssbcPlugBox →
      (∀ s ∈ T_P, s.card = 3 ∧ zhSimplexCarrier n' s ⊆ C') →
      π' '' ssbcComplexCarrier n' T_P ⊆ E_hat '' (L '' (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂)) →
      E_hat '' (L '' (Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂)) ⊆ π' '' ssbcComplexCarrier n' T_P →
      (∀ s ∈ T_P, ∀ x₁ ∈ ssbcPlugBox, ∀ x₂ ∈ ssbcPlugBox,
        E_hat x₁ ∈ π' '' zhSimplexCarrier n' s →
        E_hat x₂ ∈ π' '' zhSimplexCarrier n' s →
        ∀ α ∈ Set.Icc (0 : ℝ) 1,
          E_hat ((1 - α) • x₁ + α • x₂) = (1 - α) • E_hat x₁ + α • E_hat x₂) →
      π' '' ssbcComplexCarrier n' T_P = E_hat '' (L '' (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂)) ∧
      ssbcComplexEuler T_P = 1 := by
    intro hConvProp n_N n' C' π' E_hat L proj a₁ b₁ a₂ b₂ T_P
      hInj_π' hCont_Ehat hInj_Ehat hCont_L hProjL hAff_L ha₁ ha₂ hL_plug
      hT_P hSub_closed hSup_open hAff_Ehat
    let R_open : Set (ℝ × ℝ) := Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂
    let R_closed : Set (ℝ × ℝ) := Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂
    have hConv_R : Convex ℝ R_closed := (convex_Icc a₁ b₁).prod (convex_Icc a₂ b₂)
    have hCompactSimp : ∀ s : Finset (Fin n'), IsCompact (zhSimplexCarrier n' s) := by
      intro s
      have hCompactBox : IsCompact (Set.univ.pi (fun _ : Fin n' => Set.Icc (0 : ℝ) 1)) :=
        isCompact_univ_pi (fun _ => isCompact_Icc)
      have hClosedSimp : IsClosed (zhSimplexCarrier n' s) := by
        have hEq : zhSimplexCarrier n' s =
            (⋂ i : Fin n', {w : Fin n' → ℝ | 0 ≤ w i}) ∩
            {w : Fin n' → ℝ | ∑ i : Fin n', w i = 1} ∩
            (⋂ i : Fin n', ⋂ (_ : i ∉ s), {w : Fin n' → ℝ | w i = 0}) := by
          ext w
          simp [zhSimplexCarrier, and_assoc]
        rw [hEq]
        refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
          (isClosed_eq (continuous_finset_sum _ fun i _ => continuous_apply i)
            continuous_const)).inter ?_
        exact isClosed_iInter fun i =>
          isClosed_iInter fun _ => isClosed_eq (continuous_apply i) continuous_const
      refine IsCompact.of_isClosed_subset hCompactBox hClosedSimp fun w ⟨hw0, hw1, _⟩ i _ => ?_
      refine ⟨hw0 i, ?_⟩
      have hle : w i ≤ ∑ j : Fin n', w j :=
        Finset.single_le_sum (fun j _ => hw0 j) (Finset.mem_univ i)
      linarith
    have hCompactCarr : IsCompact (ssbcComplexCarrier n' T_P) :=
      T_P.finite_toSet.isCompact_biUnion fun s _ => hCompactSimp s
    let K_img : Set (Fin n_N → ℝ) := π' '' ssbcComplexCarrier n' T_P
    have hClosed_K : IsClosed K_img :=
      (hCompactCarr.image π'.continuous_of_finiteDimensional).isClosed
    let p_mid : ℝ × ℝ := ((a₁ + b₁) / 2, (a₂ + b₂) / 2)
    have hp_mid_open : p_mid ∈ R_open := ⟨⟨by dsimp [p_mid]; linarith, by dsimp [p_mid]; linarith⟩,
      ⟨by dsimp [p_mid]; linarith, by dsimp [p_mid]; linarith⟩⟩
    have hp_mid_closed : p_mid ∈ R_closed :=
      ⟨⟨le_of_lt hp_mid_open.1.1, le_of_lt hp_mid_open.1.2⟩,
       ⟨le_of_lt hp_mid_open.2.1, le_of_lt hp_mid_open.2.2⟩⟩
    have hNonempty_TP : T_P.Nonempty := by
      have hMem : E_hat (L p_mid) ∈ K_img :=
        hSup_open ⟨L p_mid, ⟨p_mid, hp_mid_open, rfl⟩, rfl⟩
      rcases hMem with ⟨w, hw, _⟩
      rcases Set.mem_iUnion₂.mp hw with ⟨s, hs, _⟩
      exact ⟨s, hs⟩
    have hCovEq : K_img = E_hat '' (L '' R_closed) := by
      refine Set.Subset.antisymm hSub_closed ?_
      rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      let γ : ℝ → ℝ × ℝ := fun t => (1 - t) • p_mid + t • p
      let φ : ℝ → (Fin n_N → ℝ) := fun t => E_hat (L (γ t))
      have hCont_γ : Continuous γ :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      have hMaps_γ : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ R_closed := fun t ⟨ht0, ht1⟩ =>
        hConv_R hp_mid_closed hp (by linarith) ht0 (by ring)
      have hMaps_Lγ : Set.MapsTo (fun t => L (γ t)) (Set.Icc (0 : ℝ) 1) ssbcPlugBox :=
        fun t ht => hL_plug ⟨γ t, hMaps_γ t ht, rfl⟩
      have hCont_φ : ContinuousOn φ (Set.Icc (0 : ℝ) 1) :=
        hCont_Ehat.comp (hCont_L.comp hCont_γ).continuousOn hMaps_Lγ
      have hIco_sub : φ '' Set.Ico (0 : ℝ) 1 ⊆ K_img := by
        rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
        have hγ_open : γ t ∈ R_open := by
          have h1t : 0 < 1 - t := by linarith
          refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
          · change a₁ < (1 - t) * p_mid.1 + t * p.1
            nlinarith [hp_mid_open.1.1, hp.1.1]
          · change (1 - t) * p_mid.1 + t * p.1 < b₁
            nlinarith [hp_mid_open.1.2, hp.1.2]
          · change a₂ < (1 - t) * p_mid.2 + t * p.2
            nlinarith [hp_mid_open.2.1, hp.2.1]
          · change (1 - t) * p_mid.2 + t * p.2 < b₂
            nlinarith [hp_mid_open.2.2, hp.2.2]
        exact hSup_open ⟨L (γ t), ⟨γ t, hγ_open, rfl⟩, rfl⟩
      have hClosIco : closure (Set.Ico (0 : ℝ) 1) = Set.Icc (0 : ℝ) 1 :=
        closure_Ico (by norm_num : (0 : ℝ) ≠ 1)
      have hCont_clos : ContinuousOn φ (closure (Set.Ico (0 : ℝ) 1)) := by
        rwa [hClosIco]
      have hMem1 : φ 1 ∈ φ '' closure (Set.Ico (0 : ℝ) 1) := by
        rw [hClosIco]
        exact ⟨1, ⟨by norm_num, by norm_num⟩, rfl⟩
      have hInClos : φ 1 ∈ K_img := by
        have h1 := hCont_clos.image_closure hMem1
        have h2 : closure (φ '' Set.Ico (0 : ℝ) 1) ⊆ K_img := by
          rw [← hClosed_K.closure_eq]
          exact closure_mono hIco_sub
        exact h2 h1
      have hφ1 : φ 1 = E_hat (L p) := by
        dsimp only [φ, γ]
        rw [sub_self, zero_smul, one_smul, zero_add]
      rwa [hφ1] at hInClos
    refine ⟨hCovEq, ?_⟩
    have hVertPre : ∀ v ∈ ssbcComplexVerts T_P,
        ∃ p ∈ R_closed, E_hat (L p) = π' (Pi.single v 1) := by
      intro v hv
      have hMem : π' (Pi.single v 1) ∈ K_img := ⟨Pi.single v 1, hVertMemCarr hv, rfl⟩
      rw [hCovEq] at hMem
      rcases hMem with ⟨_, ⟨p, hp, rfl⟩, hEq⟩
      exact ⟨p, hp, hEq⟩
    let pos : Fin n' → ℝ × ℝ := fun i =>
      if hi : i ∈ ssbcComplexVerts T_P then Classical.choose (hVertPre i hi) else (0, 0)
    have hPos_spec : ∀ i ∈ ssbcComplexVerts T_P,
        pos i ∈ R_closed ∧ E_hat (L (pos i)) = π' (Pi.single i 1) := by
      intro i hi
      dsimp only [pos]
      rw [dif_pos hi]
      exact Classical.choose_spec (hVertPre i hi)
    let geom : (Fin n' → ℝ) → ℝ × ℝ := fun w => ∑ i : Fin n', w i • pos i
    have hL_aff3 : ∀ (p₀ p₁ p₂ : ℝ × ℝ) (c₀ c₁ c₂ : ℝ),
        0 ≤ c₁ → 0 ≤ c₂ → c₀ + c₁ + c₂ = 1 →
        L (c₀ • p₀ + c₁ • p₁ + c₂ • p₂) = c₀ • L p₀ + c₁ • L p₁ + c₂ • L p₂ := by
      intro p₀ p₁ p₂ c₀ c₁ c₂ hc1_nn hc2_nn hc
      by_cases h12 : c₁ + c₂ = 0
      · have hc1_0 : c₁ = 0 := by linarith
        have hc2_0 : c₂ = 0 := by linarith
        have hc0_1 : c₀ = 1 := by linarith
        simp [hc0_1, hc1_0, hc2_0]
      · let β : ℝ := c₂ / (c₁ + c₂)
        have hc₀ : c₀ = 1 - (c₁ + c₂) := by linarith
        have hc₁ : (c₁ + c₂) * (1 - β) = c₁ := by dsimp [β]; field_simp [h12]; ring
        have hc₂ : (c₁ + c₂) * β = c₂ := by dsimp [β]; field_simp [h12]
        have hSplit : c₀ • p₀ + c₁ • p₁ + c₂ • p₂ =
            (1 - (c₁ + c₂)) • p₀ + (c₁ + c₂) • ((1 - β) • p₁ + β • p₂) := by
          rw [smul_add, smul_smul, smul_smul, ← hc₀, hc₁, hc₂, add_assoc]
        rw [hSplit, hAff_L, hAff_L, smul_add, smul_smul, smul_smul, ← hc₀, hc₁, hc₂, add_assoc]
    have hGeom_spec : ∀ w ∈ ssbcComplexCarrier n' T_P,
        geom w ∈ R_closed ∧ E_hat (L (geom w)) = π' w := by
      intro w hw
      rcases Set.mem_iUnion₂.mp hw with ⟨s, hs, hws⟩
      rcases Finset.card_eq_three.mp (hT_P s hs).1 with ⟨v₀, v₁, v₂, h01, h02, h12, hs_eq⟩
      have hv₀_V : v₀ ∈ ssbcComplexVerts T_P :=
        Finset.mem_biUnion.mpr ⟨s, hs, by simp [hs_eq]⟩
      have hv₁_V : v₁ ∈ ssbcComplexVerts T_P :=
        Finset.mem_biUnion.mpr ⟨s, hs, by simp [hs_eq]⟩
      have hv₂_V : v₂ ∈ ssbcComplexVerts T_P :=
        Finset.mem_biUnion.mpr ⟨s, hs, by simp [hs_eq]⟩
      rcases hPos_spec v₀ hv₀_V with ⟨hp₀, hEp₀⟩
      rcases hPos_spec v₁ hv₁_V with ⟨hp₁, hEp₁⟩
      rcases hPos_spec v₂ hv₂_V with ⟨hp₂, hEp₂⟩
      rcases hSimpExpand3 h01 h02 h12 hs_eq w hws with ⟨hSum1, _, hSumG⟩
      have hGeomEq : geom w = w v₀ • pos v₀ + w v₁ • pos v₁ + w v₂ • pos v₂ := hSumG pos
      have hGeom_R : geom w ∈ R_closed := by
        rw [hGeomEq]
        by_cases h12_z : w v₁ + w v₂ = 0
        · have hw1_z : w v₁ = 0 := by linarith [hws.1 v₁, hws.1 v₂]
          have hw2_z : w v₂ = 0 := by linarith [hws.1 v₁, hws.1 v₂]
          have hw0_1 : w v₀ = 1 := by linarith
          rw [hw0_1, hw1_z, hw2_z, one_smul, zero_smul, zero_smul, add_zero, add_zero]
          exact hp₀
        · have h12_pos : 0 < w v₁ + w v₂ :=
            lt_of_le_of_ne (by linarith [hws.1 v₁, hws.1 v₂]) (Ne.symm h12_z)
          let β : ℝ := w v₂ / (w v₁ + w v₂)
          have hβ0 : 0 ≤ β := div_nonneg (hws.1 v₂) (le_of_lt h12_pos)
          have hβ1 : β ≤ 1 := (div_le_one h12_pos).mpr (by linarith [hws.1 v₁])
          have hq12 : (1 - β) • pos v₁ + β • pos v₂ ∈ R_closed :=
            hConv_R hp₁ hp₂ (by linarith) hβ0 (by ring)
          have hRew : w v₀ • pos v₀ + w v₁ • pos v₁ + w v₂ • pos v₂ =
              w v₀ • pos v₀ + (w v₁ + w v₂) • ((1 - β) • pos v₁ + β • pos v₂) := by
            rw [smul_add, smul_smul, smul_smul]
            have hc1 : (w v₁ + w v₂) * (1 - β) = w v₁ := by dsimp [β]; field_simp [h12_z]; ring
            have hc2 : (w v₁ + w v₂) * β = w v₂ := by dsimp [β]; field_simp [h12_z]
            rw [hc1, hc2, add_assoc]
          rw [hRew]
          exact hConv_R hp₀ hq12 (hws.1 v₀) (le_of_lt h12_pos) (by linarith)
      refine ⟨hGeom_R, ?_⟩
      rw [hGeomEq, hL_aff3 (pos v₀) (pos v₁) (pos v₂) (w v₀) (w v₁) (w v₂)
        (hws.1 v₁) (hws.1 v₂) hSum1]
      exact (hBary3_Ehat π' E_hat s v₀ v₁ v₂ (L (pos v₀)) (L (pos v₁)) (L (pos v₂))
        h01 h02 h12 hs_eq
        (hL_plug ⟨pos v₀, hp₀, rfl⟩) (hL_plug ⟨pos v₁, hp₁, rfl⟩) (hL_plug ⟨pos v₂, hp₂, rfl⟩)
        hEp₀ hEp₁ hEp₂ (hAff_Ehat s hs) w hws).2
    have hCarrSubC' : ssbcComplexCarrier n' T_P ⊆ C' := by
      intro w hw
      rcases Set.mem_iUnion₂.mp hw with ⟨s, hs, hws⟩
      exact (hT_P s hs).2 hws
    have hInj_geom : Set.InjOn geom (ssbcComplexCarrier n' T_P) := by
      intro w₁ hw₁ w₂ hw₂ hEq
      have hπ_eq : π' w₁ = π' w₂ := by
        rw [← (hGeom_spec w₁ hw₁).2, hEq, (hGeom_spec w₂ hw₂).2]
      exact hInj_π' (hCarrSubC' hw₁) (hCarrSubC' hw₂) hπ_eq
    have hImg_geom : geom '' ssbcComplexCarrier n' T_P = R_closed := by
      refine Set.Subset.antisymm ?_ ?_
      · rintro _ ⟨w, hw, rfl⟩
        exact (hGeom_spec w hw).1
      · intro p hp
        have hMem : E_hat (L p) ∈ K_img := by
          rw [hCovEq]
          exact ⟨L p, ⟨p, hp, rfl⟩, rfl⟩
        rcases hMem with ⟨w, hw, hπw⟩
        refine ⟨w, hw, ?_⟩
        have hEL : E_hat (L (geom w)) = E_hat (L p) :=
          (hGeom_spec w hw).2.trans hπw
        have hL_eq : L (geom w) = L p :=
          hInj_Ehat (hL_plug ⟨geom w, (hGeom_spec w hw).1, rfl⟩) (hL_plug ⟨p, hp, rfl⟩) hEL
        calc geom w = proj (L (geom w)) := (hProjL (geom w)).symm
          _ = proj (L p) := by rw [hL_eq]
          _ = p := hProjL p
    have hConv_img : Convex ℝ (geom '' ssbcComplexCarrier n' T_P) := by
      rw [hImg_geom]
      exact hConv_R
    exact hConvProp n' T_P pos hNonempty_TP (fun s hs => (hT_P s hs).1) hInj_geom hConv_img

  
  
  
  have hWallEulerZero : ∀ (n_N n' : ℕ) (C' : Set (Fin n' → ℝ))
      (π' : (Fin n' → ℝ) →ₗ[ℝ] (Fin n_N → ℝ))
      (E_hat : R3 → (Fin n_N → ℝ)) (T_wall : Finset (Finset (Fin n'))),
      Set.InjOn π' C' →
      Set.InjOn E_hat ssbcPlugBox →
      (∀ s ∈ T_wall, s.card = 3 ∧ zhSimplexCarrier n' s ⊆ C') →
      (∀ s ∈ T_wall, ∃ k : Fin 2, ∃ sgn ∈ ({(-1 : ℝ), 1} : Set ℝ),
        π' '' zhSimplexCarrier n' s ⊆
          E_hat '' {x ∈ ssbcMidWall | x k.castSucc = sgn * (3 / 2 : ℝ)}) →
      (∀ s ∈ T_wall, ∀ x₁ ∈ ssbcPlugBox, ∀ x₂ ∈ ssbcPlugBox,
        E_hat x₁ ∈ π' '' zhSimplexCarrier n' s →
        E_hat x₂ ∈ π' '' zhSimplexCarrier n' s →
        ∀ α ∈ Set.Icc (0 : ℝ) 1,
          E_hat ((1 - α) • x₁ + α • x₂) = (1 - α) • E_hat x₁ + α • E_hat x₂) →
      (∀ (k : Fin 2) (sgn : ℝ), sgn ∈ ({(-1 : ℝ), 1} : Set ℝ) →
        ∀ T_f : Finset (Finset (Fin n')),
          (∀ s, s ∈ T_f ↔ s ∈ T_wall ∧
            π' '' zhSimplexCarrier n' s ⊆
              E_hat '' {x ∈ ssbcMidWall | x k.castSucc = sgn * (3 / 2 : ℝ)}) →
          π' '' ssbcComplexCarrier n' T_f =
            E_hat '' {x ∈ ssbcMidWall | x k.castSucc = sgn * (3 / 2 : ℝ)} ∧
          ssbcComplexEuler T_f = 1) →
      π' '' ssbcComplexCarrier n' T_wall = E_hat '' ssbcMidWall ∧
      ssbcComplexEuler T_wall = 0 := by
    intro n_N n' C' π' E_hat T_wall hInj_π' hInj_Ehat hTw_card hLoc hAff_w hFace
    let W : Fin 2 → ℝ → Set R3 :=
      fun k sgn => {x ∈ ssbcMidWall | x k.castSucc = sgn * (3 / 2 : ℝ)}
    have hMidSubPlug : ssbcMidWall ⊆ ssbcPlugBox := by
      rintro x ⟨hmax, hz⟩
      exact ⟨by linarith, by linarith⟩
    have hWSubPlug : ∀ k sgn, W k sgn ⊆ ssbcPlugBox :=
      fun k sgn x hx => hMidSubPlug hx.1
    let T_face : Fin 2 → ℝ → Finset (Finset (Fin n')) :=
      fun k sgn => @Finset.filter _ (fun s => π' '' zhSimplexCarrier n' s ⊆ E_hat '' W k sgn)
        (Classical.decPred _) T_wall
    have hMemFace : ∀ (k : Fin 2) (sgn : ℝ) (s : Finset (Fin n')),
        s ∈ T_face k sgn ↔ s ∈ T_wall ∧ π' '' zhSimplexCarrier n' s ⊆ E_hat '' W k sgn := by
      intro k sgn s
      exact @Finset.mem_filter _ _ (Classical.decPred _) _ _
    have hFaceSpec : ∀ (k : Fin 2) {sgn : ℝ}, sgn ∈ ({(-1 : ℝ), 1} : Set ℝ) →
        π' '' ssbcComplexCarrier n' (T_face k sgn) = E_hat '' W k sgn ∧
        ssbcComplexEuler (T_face k sgn) = 1 :=
      fun k {sgn} hsgn => hFace k sgn hsgn (T_face k sgn) (hMemFace k sgn)
    let T_EW : Finset (Finset (Fin n')) := T_face 0 1 ∪ T_face 0 (-1)
    let T_NS : Finset (Finset (Fin n')) := T_face 1 1 ∪ T_face 1 (-1)
    have hTw_eq : T_wall = T_EW ∪ T_NS := by
      ext s
      simp only [T_EW, T_NS, Finset.mem_union, hMemFace]
      constructor
      · intro hs
        rcases hLoc s hs with ⟨k, sgn, hsgn, hsub⟩
        fin_cases k
        · rcases hsgn with rfl | rfl
          · exact Or.inl (Or.inr ⟨hs, hsub⟩)
          · exact Or.inl (Or.inl ⟨hs, hsub⟩)
        · rcases hsgn with rfl | rfl
          · exact Or.inr (Or.inr ⟨hs, hsub⟩)
          · exact Or.inr (Or.inl ⟨hs, hsub⟩)
      · rintro ((⟨hs, _⟩ | ⟨hs, _⟩) | (⟨hs, _⟩ | ⟨hs, _⟩)) <;> exact hs
    have hMidUnion : ssbcMidWall = (W 0 1 ∪ W 0 (-1)) ∪ (W 1 1 ∪ W 1 (-1)) := by
      ext x
      simp only [W, Set.mem_union, Set.mem_setOf_eq, Fin.castSucc_zero, Fin.castSucc_one]
      constructor
      · intro hx
        have hmax : max (|x 0|) (|x 1|) = 3 / 2 := hx.1
        have hle0 : |x 0| ≤ 3 / 2 := by rw [← hmax]; exact le_max_left _ _
        have hle1 : |x 1| ≤ 3 / 2 := by rw [← hmax]; exact le_max_right _ _
        have hge : 3 / 2 ≤ max (|x 0|) (|x 1|) := le_of_eq hmax.symm
        rcases le_max_iff.mp hge with h0_ge | h1_ge
        · have h0_abs : |x 0| = 3 / 2 := le_antisymm hle0 h0_ge
          rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 3 / 2)).mp h0_abs with hpos | hneg
          · exact Or.inl (Or.inl ⟨hx, by linarith⟩)
          · exact Or.inl (Or.inr ⟨hx, by linarith⟩)
        · have h1_abs : |x 1| = 3 / 2 := le_antisymm hle1 h1_ge
          rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 3 / 2)).mp h1_abs with hpos | hneg
          · exact Or.inr (Or.inl ⟨hx, by linarith⟩)
          · exact Or.inr (Or.inr ⟨hx, by linarith⟩)
      · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | (⟨hx, _⟩ | ⟨hx, _⟩)) <;> exact hx
    have hCarrUnion : ∀ A B : Finset (Finset (Fin n')),
        ssbcComplexCarrier n' (A ∪ B) = ssbcComplexCarrier n' A ∪ ssbcComplexCarrier n' B := by
      intro A B
      ext w
      simp [ssbcComplexCarrier, or_and_right, exists_or]
    have hWallCov : π' '' ssbcComplexCarrier n' T_wall = E_hat '' ssbcMidWall := by
      rw [hTw_eq, hCarrUnion, hCarrUnion, hCarrUnion, Set.image_union, Set.image_union,
          Set.image_union, (hFaceSpec 0 (by simp : (1 : ℝ) ∈ _)).1,
          (hFaceSpec 0 (by simp : (-1 : ℝ) ∈ _)).1,
          (hFaceSpec 1 (by simp : (1 : ℝ) ∈ _)).1,
          (hFaceSpec 1 (by simp : (-1 : ℝ) ∈ _)).1,
          hMidUnion, Set.image_union, Set.image_union, Set.image_union]
    refine ⟨hWallCov, ?_⟩
    
    have hOppDisjV : ∀ k : Fin 2,
        Disjoint (ssbcComplexVerts (T_face k 1)) (ssbcComplexVerts (T_face k (-1))) := by
      intro k
      rw [Finset.disjoint_left]
      intro v hv1 hvm1
      have hp1 : π' (Pi.single v 1) ∈ E_hat '' W k 1 := by
        rw [← (hFaceSpec k (by simp)).1]; exact ⟨Pi.single v 1, hVertMemCarr hv1, rfl⟩
      have hpm1 : π' (Pi.single v 1) ∈ E_hat '' W k (-1) := by
        rw [← (hFaceSpec k (by simp)).1]; exact ⟨Pi.single v 1, hVertMemCarr hvm1, rfl⟩
      rcases hp1 with ⟨x₁, hx₁, hEq₁⟩
      rcases hpm1 with ⟨x₂, hx₂, hEq₂⟩
      have hx_eq : x₁ = x₂ := hInj_Ehat (hWSubPlug _ _ hx₁) (hWSubPlug _ _ hx₂) (hEq₁.trans hEq₂.symm)
      have hc1 : x₁ k.castSucc = 1 * (3 / 2 : ℝ) := hx₁.2
      have hc2 : x₂ k.castSucc = (-1) * (3 / 2 : ℝ) := hx₂.2
      rw [hx_eq, hc2] at hc1
      norm_num at hc1
    have hFaceNe : ∀ (k : Fin 2) (sgn : ℝ) (s : Finset (Fin n')),
        s ∈ T_face k sgn → s.Nonempty := by
      intro k sgn s hs
      have hc : s.card = 3 := (hTw_card s ((hMemFace k sgn s).mp hs).1).1
      exact Finset.card_pos.mp (by omega)
    have hEuler_EW : ssbcComplexEuler T_EW = 2 := by
      dsimp only [T_EW]
      rw [hEulerDisjVerts (hOppDisjV 0) (hFaceNe 0 1),
          (hFaceSpec 0 (by simp)).2, (hFaceSpec 0 (by simp)).2]
      norm_num
    have hEuler_NS : ssbcComplexEuler T_NS = 2 := by
      dsimp only [T_NS]
      rw [hEulerDisjVerts (hOppDisjV 1) (hFaceNe 1 1),
          (hFaceSpec 1 (by simp)).2, (hFaceSpec 1 (by simp)).2]
      norm_num
    
    have hNoIntVert : ∀ {s : Finset (Fin n')} {u m v : Fin n'} {x_u x_m x_v : R3},
        s ∈ T_wall → u ∈ s → v ∈ s → m ≠ u → m ≠ v → Pi.single m (1 : ℝ) ∈ C' →
        x_u ∈ ssbcPlugBox → x_m ∈ ssbcPlugBox → x_v ∈ ssbcPlugBox →
        E_hat x_u = π' (Pi.single u 1) →
        E_hat x_m = π' (Pi.single m 1) →
        E_hat x_v = π' (Pi.single v 1) →
        x_u 0 = x_m 0 → x_v 0 = x_m 0 →
        x_u 1 = x_m 1 → x_v 1 = x_m 1 →
        x_u 2 < x_m 2 → x_m 2 < x_v 2 → False := by
      intro s u m v x_u x_m x_v hs hu hv hmu hmv hmC hxu hxm hxv
        hExu hExm hExv h0u h0v h1u h1v hzu hzv
      let α : ℝ := (x_m 2 - x_u 2) / (x_v 2 - x_u 2)
      have hdiff : 0 < x_v 2 - x_u 2 := by linarith
      have hα : α ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith) (le_of_lt hdiff), (div_le_one hdiff).mpr (by linarith)⟩
      have hx_comb : (1 - α) • x_u + α • x_v = x_m := by
        refine hR3_ext ?_ ?_ ?_
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h0u, h0v]; ring
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h1u, h1v]; ring
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          dsimp [α]
          field_simp [ne_of_gt hdiff]
          ring
      have hEu_in : E_hat x_u ∈ π' '' zhSimplexCarrier n' s :=
        ⟨Pi.single u 1, hSingleMemSimp hu, hExu.symm⟩
      have hEv_in : E_hat x_v ∈ π' '' zhSimplexCarrier n' s :=
        ⟨Pi.single v 1, hSingleMemSimp hv, hExv.symm⟩
      have hAffEq := hAff_w s hs x_u hxu x_v hxv hEu_in hEv_in α hα
      rw [hx_comb, hExm, hExu, hExv, ← map_smul, ← map_smul, ← map_add] at hAffEq
      have hw_mem : (1 - α) • Pi.single u (1 : ℝ) + α • Pi.single v (1 : ℝ) ∈ C' :=
        (hTw_card s hs).2 (hPairMemSimp hu hv hα)
      have hVecEq : Pi.single m (1 : ℝ) =
          (1 - α) • Pi.single u (1 : ℝ) + α • Pi.single v (1 : ℝ) :=
        hInj_π' hmC hw_mem hAffEq
      have hEval := congrArg (fun f : Fin n' → ℝ => f m) hVecEq
      simp [hmu, hmv] at hEval
    have hVertInC' : ∀ v ∈ ssbcComplexVerts T_wall, Pi.single v (1 : ℝ) ∈ C' := by
      intro v hv
      rcases Finset.mem_biUnion.mp hv with ⟨s, hs, hvs⟩
      exact (hTw_card s hs).2 (hSingleMemSimp hvs)
    
    have hNo3Corner : ∀ (ε₀ ε₁ : ℝ),
        ∀ s ∈ T_wall, ¬ (∀ v ∈ s, π' (Pi.single v 1) ∈ E_hat '' (W 0 ε₀ ∩ W 1 ε₁)) := by
      intro ε₀ ε₁ s hs hAll
      rcases Finset.card_eq_three.mp (hTw_card s hs).1 with ⟨v₀, v₁, v₂, h01, h02, h12, hs_eq⟩
      have hv₀ : v₀ ∈ s := by simp [hs_eq]
      have hv₁ : v₁ ∈ s := by simp [hs_eq]
      have hv₂ : v₂ ∈ s := by simp [hs_eq]
      rcases hAll v₀ hv₀ with ⟨x₀, ⟨hx₀A, hx₀B⟩, hEx₀⟩
      rcases hAll v₁ hv₁ with ⟨x₁, ⟨hx₁A, hx₁B⟩, hEx₁⟩
      rcases hAll v₂ hv₂ with ⟨x₂, ⟨hx₂A, hx₂B⟩, hEx₂⟩
      have hx₀_plug : x₀ ∈ ssbcPlugBox := hWSubPlug 0 ε₀ hx₀A
      have hx₁_plug : x₁ ∈ ssbcPlugBox := hWSubPlug 0 ε₀ hx₁A
      have hx₂_plug : x₂ ∈ ssbcPlugBox := hWSubPlug 0 ε₀ hx₂A
      have hx₀_0 : x₀ 0 = ε₀ * (3 / 2 : ℝ) := hx₀A.2
      have hx₁_0 : x₁ 0 = ε₀ * (3 / 2 : ℝ) := hx₁A.2
      have hx₂_0 : x₂ 0 = ε₀ * (3 / 2 : ℝ) := hx₂A.2
      have hx₀_1 : x₀ 1 = ε₁ * (3 / 2 : ℝ) := hx₀B.2
      have hx₁_1 : x₁ 1 = ε₁ * (3 / 2 : ℝ) := hx₁B.2
      have hx₂_1 : x₂ 1 = ε₁ * (3 / 2 : ℝ) := hx₂B.2
      have hZ_ne : ∀ {u v : Fin n'} {xu xv : R3},
          u ∈ s → v ∈ s → u ≠ v →
          E_hat xu = π' (Pi.single u 1) → E_hat xv = π' (Pi.single v 1) →
          xu 0 = ε₀ * (3 / 2 : ℝ) → xv 0 = ε₀ * (3 / 2 : ℝ) →
          xu 1 = ε₁ * (3 / 2 : ℝ) → xv 1 = ε₁ * (3 / 2 : ℝ) →
          xu 2 ≠ xv 2 := by
        intro u v xu xv hu hv huv hEu hEv h0u h0v h1u h1v hzEq
        have hxEq : xu = xv := hR3_ext (h0u.trans h0v.symm) (h1u.trans h1v.symm) hzEq
        have hπEq : π' (Pi.single u 1) = π' (Pi.single v 1) := by
          rw [← hEu, hxEq, hEv]
        have hSingEq : (Pi.single u (1 : ℝ) : Fin n' → ℝ) = Pi.single v (1 : ℝ) :=
          hInj_π' ((hTw_card s hs).2 (hSingleMemSimp hu))
            ((hTw_card s hs).2 (hSingleMemSimp hv)) hπEq
        have hEval := congrArg (fun f : Fin n' → ℝ => f u) hSingEq
        simp [huv] at hEval
      have hz01 : x₀ 2 ≠ x₁ 2 := hZ_ne hv₀ hv₁ h01 hEx₀ hEx₁ hx₀_0 hx₁_0 hx₀_1 hx₁_1
      have hz02 : x₀ 2 ≠ x₂ 2 := hZ_ne hv₀ hv₂ h02 hEx₀ hEx₂ hx₀_0 hx₂_0 hx₀_1 hx₂_1
      have hz12 : x₁ 2 ≠ x₂ 2 := hZ_ne hv₁ hv₂ h12 hEx₁ hEx₂ hx₁_0 hx₂_0 hx₁_1 hx₂_1
      have hmC0 : Pi.single v₀ (1 : ℝ) ∈ C' := (hTw_card s hs).2 (hSingleMemSimp hv₀)
      have hmC1 : Pi.single v₁ (1 : ℝ) ∈ C' := (hTw_card s hs).2 (hSingleMemSimp hv₁)
      have hmC2 : Pi.single v₂ (1 : ℝ) ∈ C' := (hTw_card s hs).2 (hSingleMemSimp hv₂)
      rcases lt_or_gt_of_ne hz01 with h01_lt | h10_lt
      · rcases lt_or_gt_of_ne hz12 with h12_lt | h21_lt
        · exact hNoIntVert hs hv₀ hv₂ h01.symm h12 hmC1 hx₀_plug hx₁_plug hx₂_plug
            hEx₀ hEx₁ hEx₂ (hx₀_0.trans hx₁_0.symm) (hx₂_0.trans hx₁_0.symm)
            (hx₀_1.trans hx₁_1.symm) (hx₂_1.trans hx₁_1.symm) h01_lt h12_lt
        · rcases lt_or_gt_of_ne hz02 with h02_lt | h20_lt
          · exact hNoIntVert hs hv₀ hv₁ h02.symm h12.symm hmC2 hx₀_plug hx₂_plug hx₁_plug
              hEx₀ hEx₂ hEx₁ (hx₀_0.trans hx₂_0.symm) (hx₁_0.trans hx₂_0.symm)
              (hx₀_1.trans hx₂_1.symm) (hx₁_1.trans hx₂_1.symm) h02_lt h21_lt
          · exact hNoIntVert hs hv₂ hv₁ h02 h01 hmC0 hx₂_plug hx₀_plug hx₁_plug
              hEx₂ hEx₀ hEx₁ (hx₂_0.trans hx₀_0.symm) (hx₁_0.trans hx₀_0.symm)
              (hx₂_1.trans hx₀_1.symm) (hx₁_1.trans hx₀_1.symm) h20_lt h01_lt
      · rcases lt_or_gt_of_ne hz02 with h02_lt | h20_lt
        · exact hNoIntVert hs hv₁ hv₂ h01 h02 hmC0 hx₁_plug hx₀_plug hx₂_plug
            hEx₁ hEx₀ hEx₂ (hx₁_0.trans hx₀_0.symm) (hx₂_0.trans hx₀_0.symm)
            (hx₁_1.trans hx₀_1.symm) (hx₂_1.trans hx₀_1.symm) h10_lt h02_lt
        · rcases lt_or_gt_of_ne hz12 with h12_lt | h21_lt
          · exact hNoIntVert hs hv₁ hv₀ h12.symm h02.symm hmC2 hx₁_plug hx₂_plug hx₀_plug
              hEx₁ hEx₂ hEx₀ (hx₁_0.trans hx₂_0.symm) (hx₀_0.trans hx₂_0.symm)
              (hx₁_1.trans hx₂_1.symm) (hx₀_1.trans hx₂_1.symm) h12_lt h20_lt
          · exact hNoIntVert hs hv₂ hv₀ h12 h01.symm hmC1 hx₂_plug hx₁_plug hx₀_plug
              hEx₂ hEx₁ hEx₀ (hx₂_0.trans hx₁_0.symm) (hx₀_0.trans hx₁_0.symm)
              (hx₂_1.trans hx₁_1.symm) (hx₀_1.trans hx₁_1.symm) h21_lt h10_lt
    have hDisj_EW_NS : Disjoint T_EW T_NS := by
      rw [Finset.disjoint_left]
      intro s hsEW hsNS
      have hPerPair : ∀ ε₀ ε₁ : ℝ, ¬ (s ∈ T_face 0 ε₀ ∧ s ∈ T_face 1 ε₁) := by
        intro ε₀ ε₁ ⟨hs0, hs1⟩
        rcases (hMemFace 0 ε₀ s).mp hs0 with ⟨hs_wall, hsub0⟩
        rcases (hMemFace 1 ε₁ s).mp hs1 with ⟨_, hsub1⟩
        refine hNo3Corner ε₀ ε₁ s hs_wall fun v hv => ?_
        have hp0 : π' (Pi.single v 1) ∈ E_hat '' W 0 ε₀ :=
          hsub0 ⟨Pi.single v 1, hSingleMemSimp hv, rfl⟩
        have hp1 : π' (Pi.single v 1) ∈ E_hat '' W 1 ε₁ :=
          hsub1 ⟨Pi.single v 1, hSingleMemSimp hv, rfl⟩
        rcases hp0 with ⟨x₀, hx₀, hEq0⟩
        rcases hp1 with ⟨x₁, hx₁, hEq1⟩
        have hxEq : x₀ = x₁ :=
          hInj_Ehat (hWSubPlug _ _ hx₀) (hWSubPlug _ _ hx₁) (hEq0.trans hEq1.symm)
        exact ⟨x₀, ⟨hx₀, hxEq ▸ hx₁⟩, hEq0⟩
      simp only [T_EW, T_NS, Finset.mem_union] at hsEW hsNS
      rcases hsEW with hs0p | hs0n <;> rcases hsNS with hs1p | hs1n
      · exact hPerPair 1 1 ⟨hs0p, hs1p⟩
      · exact hPerPair 1 (-1) ⟨hs0p, hs1n⟩
      · exact hPerPair (-1) 1 ⟨hs0n, hs1p⟩
      · exact hPerPair (-1) (-1) ⟨hs0n, hs1n⟩
    
    have hCornerChain : ∀ {ε₀ ε₁ : ℝ},
        ε₀ ∈ ({(-1 : ℝ), 1} : Set ℝ) → ε₁ ∈ ({(-1 : ℝ), 1} : Set ℝ) →
        (ssbcComplexVerts (T_face 0 ε₀) ∩ ssbcComplexVerts (T_face 1 ε₁)).card =
          (ssbcComplexEdges (T_face 0 ε₀) ∩ ssbcComplexEdges (T_face 1 ε₁)).card + 1 := by
      intro ε₀ ε₁ hε₀ hε₁
      let A := T_face 0 ε₀
      let B := T_face 1 ε₁
      let V_cor := ssbcComplexVerts A ∩ ssbcComplexVerts B
      let E_cor := ssbcComplexEdges A ∩ ssbcComplexEdges B
      let C_seg : Set R3 := W 0 ε₀ ∩ W 1 ε₁
      let γ_C : ℝ → R3 := fun z => BraidClosure.mkR3 (ε₀ * (3 / 2)) (ε₁ * (3 / 2)) z
      have hAbsε₀ : |ε₀| = 1 := by rcases hε₀ with rfl | rfl <;> norm_num
      have hAbsε₁ : |ε₁| = 1 := by rcases hε₁ with rfl | rfl <;> norm_num
      have hγ_mem : ∀ {z : ℝ}, z ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) → γ_C z ∈ C_seg := by
        intro z hz
        have h0 : (γ_C z) 0 = ε₀ * (3 / 2) := hMkR3_0 _ _ _
        have h1 : (γ_C z) 1 = ε₁ * (3 / 2) := hMkR3_1 _ _ _
        have h2 : (γ_C z) 2 = z := hMkR3_2 _ _ _
        have hmax : max (|(γ_C z) 0|) (|(γ_C z) 1|) = 3 / 2 := by
          rw [h0, h1, abs_mul, abs_mul, hAbsε₀, hAbsε₁]
          norm_num
        have hz_abs : |(γ_C z) 2| ≤ 1 / 2 := by rw [h2]; exact abs_le.mpr hz
        exact ⟨⟨⟨hmax, hz_abs⟩, h0⟩, ⟨⟨hmax, hz_abs⟩, h1⟩⟩
      have hSeg_param : ∀ x ∈ C_seg, x 2 ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ∧ γ_C (x 2) = x := by
        rintro x ⟨⟨⟨_, hz⟩, h0⟩, ⟨_, h1⟩⟩
        refine ⟨abs_le.mp hz, hR3_ext ?_ ?_ ?_⟩
        · exact (hMkR3_0 _ _ _).trans h0.symm
        · exact (hMkR3_1 _ _ _).trans h1.symm
        · exact hMkR3_2 _ _ _
      have hPullB : ∀ {w : Fin n' → ℝ}, w ∈ C' → π' w ∈ E_hat '' W 1 ε₁ →
          w ∈ ssbcComplexCarrier n' B := by
        intro w hwC hπw
        rw [← (hFaceSpec 1 hε₁).1] at hπw
        rcases hπw with ⟨w', hw'B, hEq⟩
        rcases Set.mem_iUnion₂.mp hw'B with ⟨sB, hsB, hwsB⟩
        have hw'C : w' ∈ C' := (hTw_card sB ((hMemFace 1 ε₁ sB).mp hsB).1).2 hwsB
        have hEqW : w = w' := hInj_π' hwC hw'C hEq.symm
        exact hEqW ▸ hw'B
      have hV_cor_iff : ∀ v ∈ ssbcComplexVerts A,
          v ∈ V_cor ↔ ∃ z ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
            E_hat (γ_C z) = π' (Pi.single v 1) := by
        intro v hvA
        have hvTw : v ∈ ssbcComplexVerts T_wall := by
          rcases Finset.mem_biUnion.mp hvA with ⟨s, hs, hvs⟩
          exact Finset.mem_biUnion.mpr ⟨s, ((hMemFace 0 ε₀ s).mp hs).1, hvs⟩
        constructor
        · intro hv
          have hvB : v ∈ ssbcComplexVerts B := (Finset.mem_inter.mp hv).2
          have hpA : π' (Pi.single v 1) ∈ E_hat '' W 0 ε₀ := by
            rw [← (hFaceSpec 0 hε₀).1]; exact ⟨Pi.single v 1, hVertMemCarr hvA, rfl⟩
          have hpB : π' (Pi.single v 1) ∈ E_hat '' W 1 ε₁ := by
            rw [← (hFaceSpec 1 hε₁).1]; exact ⟨Pi.single v 1, hVertMemCarr hvB, rfl⟩
          rcases hpA with ⟨x₀, hx₀, hEq0⟩
          rcases hpB with ⟨x₁, hx₁, hEq1⟩
          have hxEq : x₀ = x₁ :=
            hInj_Ehat (hWSubPlug _ _ hx₀) (hWSubPlug _ _ hx₁) (hEq0.trans hEq1.symm)
          have hxC : x₀ ∈ C_seg := ⟨hx₀, hxEq ▸ hx₁⟩
          rcases hSeg_param x₀ hxC with ⟨hz, hγx⟩
          exact ⟨x₀ 2, hz, hγx.symm ▸ hEq0⟩
        · rintro ⟨z, hz, hEq⟩
          refine Finset.mem_inter.mpr ⟨hvA, ?_⟩
          have hInB : Pi.single v (1 : ℝ) ∈ ssbcComplexCarrier n' B :=
            hPullB (hVertInC' v hvTw) ⟨γ_C z, (hγ_mem hz).2, hEq⟩
          rcases Set.mem_iUnion₂.mp hInB with ⟨sB, hsB, hvsB⟩
          have hv_in_sB : v ∈ sB := by
            by_contra hnot
            have h0 := hvsB.2.2 v hnot
            simp at h0
          exact Finset.mem_biUnion.mpr ⟨sB, hsB, hv_in_sB⟩
      let z_of : Fin n' → ℝ := fun v =>
        @dite ℝ (∃ z ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), E_hat (γ_C z) = π' (Pi.single v 1))
          (Classical.propDecidable _) (fun hv => Classical.choose hv) (fun _ => 0)
      have hz_spec : ∀ v ∈ V_cor,
          z_of v ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ∧
          E_hat (γ_C (z_of v)) = π' (Pi.single v 1) := by
        intro v hv
        have hvA : v ∈ ssbcComplexVerts A := (Finset.mem_inter.mp hv).1
        have hex := (hV_cor_iff v hvA).mp hv
        dsimp only [z_of]
        rw [@dif_pos _ (Classical.propDecidable _) hex]
        exact Classical.choose_spec hex
      have hInj_z : Set.InjOn z_of (V_cor : Set (Fin n')) := by
        intro u hu v hv hzEq
        have huTw : u ∈ ssbcComplexVerts T_wall := by
          rcases Finset.mem_biUnion.mp (Finset.mem_inter.mp hu).1 with ⟨s, hs, hus⟩
          exact Finset.mem_biUnion.mpr ⟨s, ((hMemFace 0 ε₀ s).mp hs).1, hus⟩
        have hvTw : v ∈ ssbcComplexVerts T_wall := by
          rcases Finset.mem_biUnion.mp (Finset.mem_inter.mp hv).1 with ⟨s, hs, hvs⟩
          exact Finset.mem_biUnion.mpr ⟨s, ((hMemFace 0 ε₀ s).mp hs).1, hvs⟩
        have hπEq : π' (Pi.single u 1) = π' (Pi.single v 1) := by
          rw [← (hz_spec u hu).2, hzEq, (hz_spec v hv).2]
        have hSingEq : (Pi.single u (1 : ℝ) : Fin n' → ℝ) = Pi.single v (1 : ℝ) :=
          hInj_π' (hVertInC' u huTw) (hVertInC' v hvTw) hπEq
        by_contra huv
        have hEval := congrArg (fun f : Fin n' → ℝ => f u) hSingEq
        simp [huv] at hEval
      have hE_cor_eq : E_cor = (ssbcComplexEdges A).filter (fun e => e ⊆ V_cor) := by
        ext e
        simp only [E_cor, Finset.mem_inter, Finset.mem_filter]
        constructor
        · rintro ⟨heA, heB⟩
          refine ⟨heA, fun u hu => Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
          · rcases Finset.mem_biUnion.mp heA with ⟨sA, hsA, hesA⟩
            exact Finset.mem_biUnion.mpr ⟨sA, hsA, (Finset.mem_powersetCard.mp hesA).1 hu⟩
          · rcases Finset.mem_biUnion.mp heB with ⟨sB, hsB, hesB⟩
            exact Finset.mem_biUnion.mpr ⟨sB, hsB, (Finset.mem_powersetCard.mp hesB).1 hu⟩
        · rintro ⟨heA, heSub⟩
          refine ⟨heA, ?_⟩
          rcases Finset.mem_biUnion.mp heA with ⟨sA, hsA, hesA⟩
          rcases Finset.mem_powersetCard.mp hesA with ⟨he_sA, he_card⟩
          rcases Finset.card_eq_two.mp he_card with ⟨u, v, huv, rfl⟩
          have hu_cor : u ∈ V_cor := heSub (by simp)
          have hv_cor : v ∈ V_cor := heSub (by simp)
          have hsA_tw : sA ∈ T_wall := ((hMemFace 0 ε₀ sA).mp hsA).1
          have hu_sA : u ∈ sA := he_sA (by simp)
          have hv_sA : v ∈ sA := he_sA (by simp)
          rcases hz_spec u hu_cor with ⟨hzu, hExu⟩
          rcases hz_spec v hv_cor with ⟨hzv, hExv⟩
          let z_m : ℝ := (1 / 2 : ℝ) * z_of u + (1 / 2 : ℝ) * z_of v
          have hzm : z_m ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) :=
            ⟨by dsimp [z_m]; linarith [hzu.1, hzv.1], by dsimp [z_m]; linarith [hzu.2, hzv.2]⟩
          have hγ_mid : (1 - (1 / 2 : ℝ)) • γ_C (z_of u) + (1 / 2 : ℝ) • γ_C (z_of v) = γ_C z_m := by
            refine hR3_ext ?_ ?_ ?_
            · simp only [γ_C, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMkR3_0]; ring
            · simp only [γ_C, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMkR3_1]; ring
            · simp only [γ_C, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMkR3_2]; dsimp [z_m]; ring
          have hAffMid := hAff_w sA hsA_tw (γ_C (z_of u)) (hWSubPlug 0 ε₀ (hγ_mem hzu).1)
            (γ_C (z_of v)) (hWSubPlug 0 ε₀ (hγ_mem hzv).1)
            ⟨Pi.single u 1, hSingleMemSimp hu_sA, hExu.symm⟩
            ⟨Pi.single v 1, hSingleMemSimp hv_sA, hExv.symm⟩
            (1 / 2 : ℝ) ⟨by norm_num, by norm_num⟩
          rw [hγ_mid, hExu, hExv, ← map_smul, ← map_smul, ← map_add] at hAffMid
          let w_mid : Fin n' → ℝ :=
            (1 - (1 / 2 : ℝ)) • Pi.single u (1 : ℝ) + (1 / 2 : ℝ) • Pi.single v (1 : ℝ)
          have hw_mid_C : w_mid ∈ C' :=
            (hTw_card sA hsA_tw).2 (hPairMemSimp hu_sA hv_sA ⟨by norm_num, by norm_num⟩)
          have hAffMid' : E_hat (γ_C z_m) = π' w_mid := hAffMid
          have hw_inB : w_mid ∈ ssbcComplexCarrier n' B :=
            hPullB hw_mid_C ⟨γ_C z_m, (hγ_mem hzm).2, hAffMid'⟩
          rcases Set.mem_iUnion₂.mp hw_inB with ⟨sB, hsB, hwsB⟩
          have hu_sB : u ∈ sB := by
            by_contra hnot
            have h0 := hwsB.2.2 u hnot
            simp [w_mid, huv] at h0
            norm_num at h0
          have hv_sB : v ∈ sB := by
            by_contra hnot
            have h0 := hwsB.2.2 v hnot
            simp [w_mid, huv.symm] at h0
          exact Finset.mem_biUnion.mpr ⟨sB, hsB,
            Finset.mem_powersetCard.mpr ⟨by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption,
              Finset.card_pair huv⟩⟩
      let _ : DecidableEq ℝ := Classical.decEq ℝ
      let Z_cor : Finset ℝ := V_cor.image z_of
      have hMemZ : ∀ z : ℝ, z ∈ Z_cor ↔ ∃ v ∈ V_cor, z_of v = z :=
        fun z => Finset.mem_image
      
      have hBaryCorner : ∀ z ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
          (z = -(1 / 2 : ℝ) → z ∈ Z_cor) ∧
          (z = (1 / 2 : ℝ) → z ∈ Z_cor) ∧
          (z ∉ Z_cor → ∃ u ∈ V_cor, ∃ v ∈ V_cor, {u, v} ∈ E_cor ∧ z_of u < z ∧ z < z_of v) := by
        intro z hz
        have hInA : E_hat (γ_C z) ∈ π' '' ssbcComplexCarrier n' A := by
          rw [(hFaceSpec 0 hε₀).1]
          exact ⟨γ_C z, (hγ_mem hz).1, rfl⟩
        rcases hInA with ⟨w, hwA, hπw⟩
        rcases Set.mem_iUnion₂.mp hwA with ⟨s, hsA, hws⟩
        rcases (hMemFace 0 ε₀ s).mp hsA with ⟨hs_tw, hs_sub⟩
        rcases Finset.card_eq_three.mp (hTw_card s hs_tw).1 with ⟨v₀, v₁, v₂, h01, h02, h12, hs_eq⟩
        have hv₀_s : v₀ ∈ s := by simp [hs_eq]
        have hv₁_s : v₁ ∈ s := by simp [hs_eq]
        have hv₂_s : v₂ ∈ s := by simp [hs_eq]
        rcases hs_sub ⟨Pi.single v₀ 1, hSingleMemSimp hv₀_s, rfl⟩ with ⟨y₀, hy₀, hEy₀⟩
        rcases hs_sub ⟨Pi.single v₁ 1, hSingleMemSimp hv₁_s, rfl⟩ with ⟨y₁, hy₁, hEy₁⟩
        rcases hs_sub ⟨Pi.single v₂ 1, hSingleMemSimp hv₂_s, rfl⟩ with ⟨y₂, hy₂, hEy₂⟩
        rcases hSimpExpand3 h01 h02 h12 hs_eq w hws with ⟨hSum1, _, _⟩
        have hBary := (hBary3_Ehat π' E_hat s v₀ v₁ v₂ y₀ y₁ y₂ h01 h02 h12 hs_eq
          (hWSubPlug 0 ε₀ hy₀) (hWSubPlug 0 ε₀ hy₁) (hWSubPlug 0 ε₀ hy₂)
          hEy₀ hEy₁ hEy₂ (hAff_w s hs_tw) w hws)
        have hY_eq : w v₀ • y₀ + w v₁ • y₁ + w v₂ • y₂ = γ_C z :=
          hInj_Ehat hBary.1 (hWSubPlug 0 ε₀ (hγ_mem hz).1) (hBary.2.trans hπw)
        have hCoord1 := congrArg (fun x : R3 => x 1) hY_eq
        simp only [γ_C, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMkR3_1] at hCoord1
        have hCoord2 := congrArg (fun x : R3 => x 2) hY_eq
        simp only [γ_C, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMkR3_2] at hCoord2
        have hGap1 : ∀ y ∈ W 0 ε₀, 0 ≤ 3 / 2 - ε₁ * y 1 := by
          intro y hy
          have hy1 : |y 1| ≤ 3 / 2 := by rw [← hy.1.1]; exact le_max_right _ _
          rcases abs_le.mp hy1 with ⟨hlo, hhi⟩
          rcases hε₁ with rfl | rfl <;> linarith
        have hε₁_sq : ε₁ * ε₁ = 1 := by rcases hε₁ with rfl | rfl <;> norm_num
        have hSumGap1 : w v₀ * (3 / 2 - ε₁ * y₀ 1) + w v₁ * (3 / 2 - ε₁ * y₁ 1) +
            w v₂ * (3 / 2 - ε₁ * y₂ 1) = 0 := by
          linear_combination (3 / 2 : ℝ) * hSum1 - ε₁ * hCoord1 - (3 / 2 : ℝ) * hε₁_sq
        have hg0 : 0 ≤ w v₀ * (3 / 2 - ε₁ * y₀ 1) := mul_nonneg (hws.1 v₀) (hGap1 y₀ hy₀)
        have hg1 : 0 ≤ w v₁ * (3 / 2 - ε₁ * y₁ 1) := mul_nonneg (hws.1 v₁) (hGap1 y₁ hy₁)
        have hg2 : 0 ≤ w v₂ * (3 / 2 - ε₁ * y₂ 1) := mul_nonneg (hws.1 v₂) (hGap1 y₂ hy₂)
        have hPosToCor : ∀ {v : Fin n'} {y : R3},
            v ∈ s → y ∈ W 0 ε₀ → E_hat y = π' (Pi.single v 1) →
            w v * (3 / 2 - ε₁ * y 1) = 0 → 0 < w v →
            v ∈ V_cor ∧ y 2 = z_of v := by
          intro v y hvs hy hEy hprod hw_pos
          have hgap0 : 3 / 2 - ε₁ * y 1 = 0 :=
            (mul_eq_zero.mp hprod).resolve_left (ne_of_gt hw_pos)
          have hy1_eq : y 1 = ε₁ * (3 / 2 : ℝ) := by
            rcases hε₁ with rfl | rfl <;> linarith
          have hyC : y ∈ C_seg := ⟨hy, ⟨hy.1, hy1_eq⟩⟩
          rcases hSeg_param y hyC with ⟨hyz, hγy⟩
          have hvA : v ∈ ssbcComplexVerts A := Finset.mem_biUnion.mpr ⟨s, hsA, hvs⟩
          have hvCor : v ∈ V_cor := (hV_cor_iff v hvA).mpr ⟨y 2, hyz, hγy.symm ▸ hEy⟩
          have hγEq : γ_C (z_of v) = y :=
            hInj_Ehat (hWSubPlug 0 ε₀ (hγ_mem (hz_spec v hvCor).1).1) (hWSubPlug 0 ε₀ hy)
              ((hz_spec v hvCor).2.trans hEy.symm)
          have hzEq : z_of v = y 2 := by
            have := congrArg (fun x : R3 => x 2) hγEq
            rwa [hMkR3_2] at this
          exact ⟨hvCor, hzEq.symm⟩
        have hp0 : w v₀ * (3 / 2 - ε₁ * y₀ 1) = 0 := by linarith
        have hp1 : w v₁ * (3 / 2 - ε₁ * y₁ 1) = 0 := by linarith
        have hp2 : w v₂ * (3 / 2 - ε₁ * y₂ 1) = 0 := by linarith
        have hNotAllPos : ¬ (0 < w v₀ ∧ 0 < w v₁ ∧ 0 < w v₂) := by
          rintro ⟨hw0p, hw1p, hw2p⟩
          have hc0 := (hPosToCor hv₀_s hy₀ hEy₀ hp0 hw0p).1
          have hc1 := (hPosToCor hv₁_s hy₁ hEy₁ hp1 hw1p).1
          have hc2 := (hPosToCor hv₂_s hy₂ hEy₂ hp2 hw2p).1
          refine hNo3Corner ε₀ ε₁ s hs_tw fun v hv => ?_
          have hvCor : v ∈ V_cor := by
            rw [hs_eq] at hv; simp at hv; rcases hv with rfl | rfl | rfl <;> assumption
          exact ⟨γ_C (z_of v), hγ_mem (hz_spec v hvCor).1, (hz_spec v hvCor).2⟩
        have hy0_z : -(1 / 2 : ℝ) ≤ y₀ 2 ∧ y₀ 2 ≤ 1 / 2 := abs_le.mp hy₀.1.2
        have hy1_z : -(1 / 2 : ℝ) ≤ y₁ 2 ∧ y₁ 2 ≤ 1 / 2 := abs_le.mp hy₁.1.2
        have hy2_z : -(1 / 2 : ℝ) ≤ y₂ 2 ∧ y₂ 2 ≤ 1 / 2 := abs_le.mp hy₂.1.2
        refine ⟨?_, ?_, ?_⟩
        · intro hz_lo
          have hSumLo : w v₀ * (y₀ 2 + 1 / 2) + w v₁ * (y₁ 2 + 1 / 2) +
              w v₂ * (y₂ 2 + 1 / 2) = 0 := by linarith
          have hl0 : 0 ≤ w v₀ * (y₀ 2 + 1 / 2) := mul_nonneg (hws.1 v₀) (by linarith)
          have hl1 : 0 ≤ w v₁ * (y₁ 2 + 1 / 2) := mul_nonneg (hws.1 v₁) (by linarith)
          have hl2 : 0 ≤ w v₂ * (y₂ 2 + 1 / 2) := mul_nonneg (hws.1 v₂) (by linarith)
          have hexPos : 0 < w v₀ ∨ 0 < w v₁ ∨ 0 < w v₂ := by
            by_contra hnone; push_neg at hnone; linarith
          rcases hexPos with hw0p | hw1p | hw2p
          · rcases hPosToCor hv₀_s hy₀ hEy₀ hp0 hw0p with ⟨hvC, hyz⟩
            have h0 : w v₀ * (y₀ 2 + 1 / 2) = 0 := by linarith
            have hz0 : y₀ 2 = -(1 / 2 : ℝ) := by
              have := (mul_eq_zero.mp h0).resolve_left (ne_of_gt hw0p); linarith
            exact (hMemZ z).mpr ⟨v₀, hvC, by linarith⟩
          · rcases hPosToCor hv₁_s hy₁ hEy₁ hp1 hw1p with ⟨hvC, hyz⟩
            have h0 : w v₁ * (y₁ 2 + 1 / 2) = 0 := by linarith
            have hz0 : y₁ 2 = -(1 / 2 : ℝ) := by
              have := (mul_eq_zero.mp h0).resolve_left (ne_of_gt hw1p); linarith
            exact (hMemZ z).mpr ⟨v₁, hvC, by linarith⟩
          · rcases hPosToCor hv₂_s hy₂ hEy₂ hp2 hw2p with ⟨hvC, hyz⟩
            have h0 : w v₂ * (y₂ 2 + 1 / 2) = 0 := by linarith
            have hz0 : y₂ 2 = -(1 / 2 : ℝ) := by
              have := (mul_eq_zero.mp h0).resolve_left (ne_of_gt hw2p); linarith
            exact (hMemZ z).mpr ⟨v₂, hvC, by linarith⟩
        · intro hz_hi
          have hSumHi : w v₀ * (1 / 2 - y₀ 2) + w v₁ * (1 / 2 - y₁ 2) +
              w v₂ * (1 / 2 - y₂ 2) = 0 := by linarith
          have hh0 : 0 ≤ w v₀ * (1 / 2 - y₀ 2) := mul_nonneg (hws.1 v₀) (by linarith)
          have hh1 : 0 ≤ w v₁ * (1 / 2 - y₁ 2) := mul_nonneg (hws.1 v₁) (by linarith)
          have hh2 : 0 ≤ w v₂ * (1 / 2 - y₂ 2) := mul_nonneg (hws.1 v₂) (by linarith)
          have hexPos : 0 < w v₀ ∨ 0 < w v₁ ∨ 0 < w v₂ := by
            by_contra hnone; push_neg at hnone; linarith
          rcases hexPos with hw0p | hw1p | hw2p
          · rcases hPosToCor hv₀_s hy₀ hEy₀ hp0 hw0p with ⟨hvC, hyz⟩
            have h0 : w v₀ * (1 / 2 - y₀ 2) = 0 := by linarith
            have hz0 : y₀ 2 = (1 / 2 : ℝ) := by
              have := (mul_eq_zero.mp h0).resolve_left (ne_of_gt hw0p); linarith
            exact (hMemZ z).mpr ⟨v₀, hvC, by linarith⟩
          · rcases hPosToCor hv₁_s hy₁ hEy₁ hp1 hw1p with ⟨hvC, hyz⟩
            have h0 : w v₁ * (1 / 2 - y₁ 2) = 0 := by linarith
            have hz0 : y₁ 2 = (1 / 2 : ℝ) := by
              have := (mul_eq_zero.mp h0).resolve_left (ne_of_gt hw1p); linarith
            exact (hMemZ z).mpr ⟨v₁, hvC, by linarith⟩
          · rcases hPosToCor hv₂_s hy₂ hEy₂ hp2 hw2p with ⟨hvC, hyz⟩
            have h0 : w v₂ * (1 / 2 - y₂ 2) = 0 := by linarith
            have hz0 : y₂ 2 = (1 / 2 : ℝ) := by
              have := (mul_eq_zero.mp h0).resolve_left (ne_of_gt hw2p); linarith
            exact (hMemZ z).mpr ⟨v₂, hvC, by linarith⟩
        · intro hz_not
          have hTwoCase : ∀ {u v : Fin n'} {yu yv : R3},
              u ∈ s → v ∈ s → u ≠ v →
              u ∈ V_cor → v ∈ V_cor →
              yu 2 = z_of u → yv 2 = z_of v →
              0 < w u → 0 < w v → w u + w v = 1 →
              w u * yu 2 + w v * yv 2 = z →
              ∃ a ∈ V_cor, ∃ b ∈ V_cor, {a, b} ∈ E_cor ∧ z_of a < z ∧ z < z_of b := by
            intro u v yu yv hus hvs huv huC hvC hyuz hyvz hwu hwv hwuv hz_comb
            rw [hyuz, hyvz] at hz_comb
            have he_mem : {u, v} ∈ E_cor := by
              rw [hE_cor_eq]
              refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨s, hsA,
                Finset.mem_powersetCard.mpr ⟨by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption,
                  Finset.card_pair huv⟩⟩, ?_⟩
              intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
            have hz_ne : z_of u ≠ z_of v := fun hEq => huv (hInj_z huC hvC hEq)
            rcases lt_or_gt_of_ne hz_ne with hlt | hgt
            · have hd1 : z - z_of u = w v * (z_of v - z_of u) := by
                linear_combination -hz_comb + z_of u * hwuv
              have hd2 : z_of v - z = w u * (z_of v - z_of u) := by
                linear_combination hz_comb - z_of v * hwuv
              exact ⟨u, huC, v, hvC, he_mem,
                by linarith [mul_pos hwv (sub_pos.mpr hlt)],
                by linarith [mul_pos hwu (sub_pos.mpr hlt)]⟩
            · rw [Finset.pair_comm] at he_mem
              have hd1 : z - z_of v = w u * (z_of u - z_of v) := by
                linear_combination -hz_comb + z_of v * hwuv
              have hd2 : z_of u - z = w v * (z_of u - z_of v) := by
                linear_combination hz_comb - z_of u * hwuv
              exact ⟨v, hvC, u, huC, he_mem,
                by linarith [mul_pos hwu (sub_pos.mpr hgt)],
                by linarith [mul_pos hwv (sub_pos.mpr hgt)]⟩
          have hw0_zero_or : w v₀ = 0 ∨ w v₁ = 0 ∨ w v₂ = 0 := by
            by_contra hnz
            push_neg at hnz
            exact hNotAllPos ⟨lt_of_le_of_ne (hws.1 v₀) hnz.1.symm,
              lt_of_le_of_ne (hws.1 v₁) hnz.2.1.symm,
              lt_of_le_of_ne (hws.1 v₂) hnz.2.2.symm⟩
          rcases hw0_zero_or with hw0z | hw1z | hw2z
          · have hc2 : w v₁ * y₁ 2 + w v₂ * y₂ 2 = z := by
              have h := hCoord2; rw [hw0z, zero_mul, zero_add] at h; exact h
            have hw1_ne : w v₁ ≠ 0 := by
              intro hw1z
              have hw2_1 : w v₂ = 1 := by linarith
              rcases hPosToCor hv₂_s hy₂ hEy₂ hp2 (by linarith) with ⟨hv2C, hy2z⟩
              have hz_eq : z_of v₂ = z := by
                have h := hc2; rw [hw1z, hw2_1, zero_mul, one_mul, zero_add, hy2z] at h; exact h
              exact hz_not ((hMemZ z).mpr ⟨v₂, hv2C, hz_eq⟩)
            have hw2_ne : w v₂ ≠ 0 := by
              intro hw2z
              have hw1_1 : w v₁ = 1 := by linarith
              rcases hPosToCor hv₁_s hy₁ hEy₁ hp1 (by linarith) with ⟨hv1C, hy1z⟩
              have hz_eq : z_of v₁ = z := by
                have h := hc2; rw [hw1_1, hw2z, one_mul, zero_mul, add_zero, hy1z] at h; exact h
              exact hz_not ((hMemZ z).mpr ⟨v₁, hv1C, hz_eq⟩)
            have hw1p : 0 < w v₁ := lt_of_le_of_ne (hws.1 v₁) hw1_ne.symm
            have hw2p : 0 < w v₂ := lt_of_le_of_ne (hws.1 v₂) hw2_ne.symm
            rcases hPosToCor hv₁_s hy₁ hEy₁ hp1 hw1p with ⟨hv1C, hy1z⟩
            rcases hPosToCor hv₂_s hy₂ hEy₂ hp2 hw2p with ⟨hv2C, hy2z⟩
            exact hTwoCase hv₁_s hv₂_s h12 hv1C hv2C hy1z hy2z hw1p hw2p (by linarith) hc2
          · have hc2 : w v₀ * y₀ 2 + w v₂ * y₂ 2 = z := by
              have h := hCoord2; rw [hw1z, zero_mul, add_zero] at h; exact h
            have hw0_ne : w v₀ ≠ 0 := by
              intro hw0z
              have hw2_1 : w v₂ = 1 := by linarith
              rcases hPosToCor hv₂_s hy₂ hEy₂ hp2 (by linarith) with ⟨hv2C, hy2z⟩
              have hz_eq : z_of v₂ = z := by
                have h := hc2; rw [hw0z, hw2_1, zero_mul, one_mul, zero_add, hy2z] at h; exact h
              exact hz_not ((hMemZ z).mpr ⟨v₂, hv2C, hz_eq⟩)
            have hw2_ne : w v₂ ≠ 0 := by
              intro hw2z
              have hw0_1 : w v₀ = 1 := by linarith
              rcases hPosToCor hv₀_s hy₀ hEy₀ hp0 (by linarith) with ⟨hv0C, hy0z⟩
              have hz_eq : z_of v₀ = z := by
                have h := hc2; rw [hw0_1, hw2z, one_mul, zero_mul, add_zero, hy0z] at h; exact h
              exact hz_not ((hMemZ z).mpr ⟨v₀, hv0C, hz_eq⟩)
            have hw0p : 0 < w v₀ := lt_of_le_of_ne (hws.1 v₀) hw0_ne.symm
            have hw2p : 0 < w v₂ := lt_of_le_of_ne (hws.1 v₂) hw2_ne.symm
            rcases hPosToCor hv₀_s hy₀ hEy₀ hp0 hw0p with ⟨hv0C, hy0z⟩
            rcases hPosToCor hv₂_s hy₂ hEy₂ hp2 hw2p with ⟨hv2C, hy2z⟩
            exact hTwoCase hv₀_s hv₂_s h02 hv0C hv2C hy0z hy2z hw0p hw2p (by linarith) hc2
          · have hc2 : w v₀ * y₀ 2 + w v₁ * y₁ 2 = z := by
              have h := hCoord2; rw [hw2z, zero_mul, add_zero] at h; exact h
            have hw0_ne : w v₀ ≠ 0 := by
              intro hw0z
              have hw1_1 : w v₁ = 1 := by linarith
              rcases hPosToCor hv₁_s hy₁ hEy₁ hp1 (by linarith) with ⟨hv1C, hy1z⟩
              have hz_eq : z_of v₁ = z := by
                have h := hc2; rw [hw0z, hw1_1, zero_mul, one_mul, zero_add, hy1z] at h; exact h
              exact hz_not ((hMemZ z).mpr ⟨v₁, hv1C, hz_eq⟩)
            have hw1_ne : w v₁ ≠ 0 := by
              intro hw1z
              have hw0_1 : w v₀ = 1 := by linarith
              rcases hPosToCor hv₀_s hy₀ hEy₀ hp0 (by linarith) with ⟨hv0C, hy0z⟩
              have hz_eq : z_of v₀ = z := by
                have h := hc2; rw [hw0_1, hw1z, one_mul, zero_mul, add_zero, hy0z] at h; exact h
              exact hz_not ((hMemZ z).mpr ⟨v₀, hv0C, hz_eq⟩)
            have hw0p : 0 < w v₀ := lt_of_le_of_ne (hws.1 v₀) hw0_ne.symm
            have hw1p : 0 < w v₁ := lt_of_le_of_ne (hws.1 v₁) hw1_ne.symm
            rcases hPosToCor hv₀_s hy₀ hEy₀ hp0 hw0p with ⟨hv0C, hy0z⟩
            rcases hPosToCor hv₁_s hy₁ hEy₁ hp1 hw1p with ⟨hv1C, hy1z⟩
            exact hTwoCase hv₀_s hv₁_s h01 hv0C hv1C hy0z hy1z hw0p hw1p (by linarith) hc2
      
      have hCardZ : Z_cor.card = V_cor.card :=
        Finset.card_image_of_injOn hInj_z
      have hLoZ : -(1 / 2 : ℝ) ∈ Z_cor :=
        (hBaryCorner (-(1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩).1 rfl
      have hHiZ : (1 / 2 : ℝ) ∈ Z_cor :=
        (hBaryCorner (1 / 2 : ℝ) ⟨by norm_num, by norm_num⟩).2.1 rfl
      have hCardZ_ge2 : 2 ≤ Z_cor.card :=
        Finset.one_lt_card.mpr ⟨-(1 / 2 : ℝ), hLoZ, (1 / 2 : ℝ), hHiZ, by norm_num⟩
      let k_c : ℕ := Z_cor.card - 1
      have hk_c : Z_cor.card = k_c + 1 := by omega
      let iso : Fin (k_c + 1) ≃o ↥Z_cor := Z_cor.orderIsoOfFin hk_c
      have hIsoVert : ∀ i : Fin (k_c + 1), ∃ v ∈ V_cor, z_of v = (iso i).1 :=
        fun i => (hMemZ (iso i).1).mp (iso i).2
      let u_seq : Fin (k_c + 1) → Fin n' := fun i => Classical.choose (hIsoVert i)
      have hu_spec : ∀ i : Fin (k_c + 1), u_seq i ∈ V_cor ∧ z_of (u_seq i) = (iso i).1 :=
        fun i => Classical.choose_spec (hIsoVert i)
      have hu_lt_iff : ∀ i j : Fin (k_c + 1), i < j ↔ z_of (u_seq i) < z_of (u_seq j) := by
        intro i j
        rw [(hu_spec i).2, (hu_spec j).2]
        exact iso.lt_iff_lt.symm
      have hu_inj : Function.Injective u_seq := by
        intro i j hEq
        have hzEq : (iso i).1 = (iso j).1 := by
          rw [← (hu_spec i).2, hEq, (hu_spec j).2]
        exact iso.injective (Subtype.ext hzEq)
      have hu_surj : ∀ v ∈ V_cor, ∃ i : Fin (k_c + 1), u_seq i = v := by
        intro v hv
        have hz_mem : z_of v ∈ Z_cor := (hMemZ (z_of v)).mpr ⟨v, hv, rfl⟩
        let i := iso.symm ⟨z_of v, hz_mem⟩
        refine ⟨i, hInj_z (hu_spec i).1 hv ?_⟩
        rw [(hu_spec i).2]
        change (iso (iso.symm ⟨z_of v, hz_mem⟩)).1 = z_of v
        simp
      have hAdjOnly : ∀ a b : Fin (k_c + 1),
          {u_seq a, u_seq b} ∈ E_cor → a < b → b.val = a.val + 1 := by
        intro a b he hab
        by_contra hne
        have hgap : a.val + 1 < b.val := by
          have : a.val < b.val := hab
          omega
        let m_idx : Fin (k_c + 1) := ⟨a.val + 1, by omega⟩
        have ham : a < m_idx := show a.val < a.val + 1 by omega
        have hmb : m_idx < b := hgap
        have hza_m : z_of (u_seq a) < z_of (u_seq m_idx) := (hu_lt_iff a m_idx).mp ham
        have hzm_b : z_of (u_seq m_idx) < z_of (u_seq b) := (hu_lt_iff m_idx b).mp hmb
        rw [hE_cor_eq] at he
        rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp he).1 with ⟨s, hsA, hes⟩
        have hs_tw : s ∈ T_wall := ((hMemFace 0 ε₀ s).mp hsA).1
        have he_sub : {u_seq a, u_seq b} ⊆ s := (Finset.mem_powersetCard.mp hes).1
        have hua_s : u_seq a ∈ s := he_sub (by simp)
        have hub_s : u_seq b ∈ s := he_sub (by simp)
        have hma : u_seq m_idx ≠ u_seq a := fun h => by
          have := hu_inj h; exact absurd (congrArg Fin.val this) (by dsimp [m_idx]; omega)
        have hmb_ne : u_seq m_idx ≠ u_seq b := fun h => by
          have := hu_inj h; exact absurd (congrArg Fin.val this) (by dsimp [m_idx]; omega)
        have hum_Tw : u_seq m_idx ∈ ssbcComplexVerts T_wall := by
          rcases Finset.mem_biUnion.mp (Finset.mem_inter.mp (hu_spec m_idx).1).1 with ⟨s', hs', hus'⟩
          exact Finset.mem_biUnion.mpr ⟨s', ((hMemFace 0 ε₀ s').mp hs').1, hus'⟩
        rcases hz_spec (u_seq a) (hu_spec a).1 with ⟨hza_Icc, hExa⟩
        rcases hz_spec (u_seq m_idx) (hu_spec m_idx).1 with ⟨hzm_Icc, hExm⟩
        rcases hz_spec (u_seq b) (hu_spec b).1 with ⟨hzb_Icc, hExb⟩
        exact hNoIntVert hs_tw hua_s hub_s hma hmb_ne (hVertInC' _ hum_Tw)
          (hWSubPlug 0 ε₀ (hγ_mem hza_Icc).1)
          (hWSubPlug 0 ε₀ (hγ_mem hzm_Icc).1)
          (hWSubPlug 0 ε₀ (hγ_mem hzb_Icc).1)
          hExa hExm hExb
          (by simp [γ_C, hMkR3_0]) (by simp [γ_C, hMkR3_0])
          (by simp [γ_C, hMkR3_1]) (by simp [γ_C, hMkR3_1])
          (by simpa [γ_C, hMkR3_2] using hza_m)
          (by simpa [γ_C, hMkR3_2] using hzm_b)
      let edgeOf : Fin k_c → Finset (Fin n') := fun i => {u_seq i.castSucc, u_seq i.succ}
      have hEdgeOf_inj : Function.Injective edgeOf := by
        intro i j hEq
        have hi_mem : u_seq i.castSucc ∈ edgeOf j := by
          rw [← hEq]; simp [edgeOf]
        have hi_succ : u_seq i.succ ∈ edgeOf j := by
          rw [← hEq]; simp [edgeOf]
        simp only [edgeOf, Finset.mem_insert, Finset.mem_singleton, hu_inj.eq_iff] at hi_mem hi_succ
        rcases hi_mem with h1 | h1
        · exact Fin.ext (by have := congrArg Fin.val h1; simpa using this)
        · exfalso
          have hv1 : i.val = j.val + 1 := congrArg Fin.val h1
          rcases hi_succ with h2 | h2
          · have hv2 : i.val + 1 = j.val := congrArg Fin.val h2; omega
          · have hv2 : i.val + 1 = j.val + 1 := congrArg Fin.val h2; omega
      have hImgEdge : Finset.univ.image edgeOf = E_cor := by
        ext e
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩
          let z_mid : ℝ := (z_of (u_seq i.castSucc) + z_of (u_seq i.succ)) / 2
          have hlt_i : z_of (u_seq i.castSucc) < z_of (u_seq i.succ) :=
            (hu_lt_iff i.castSucc i.succ).mp Fin.castSucc_lt_succ
          have hz_i0 := (hz_spec (u_seq i.castSucc) (hu_spec i.castSucc).1).1
          have hz_i1 := (hz_spec (u_seq i.succ) (hu_spec i.succ).1).1
          have hz_mid_Icc : z_mid ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) :=
            ⟨by dsimp [z_mid]; linarith [hz_i0.1, hz_i1.1],
             by dsimp [z_mid]; linarith [hz_i0.2, hz_i1.2]⟩
          have hz_mid_not : z_mid ∉ Z_cor := by
            intro hmem
            rcases (hMemZ z_mid).mp hmem with ⟨v, hv, hzv⟩
            rcases hu_surj v hv with ⟨r, rfl⟩
            have h1 : z_of (u_seq i.castSucc) < z_of (u_seq r) := by
              rw [hzv]; dsimp [z_mid]; linarith
            have h2 : z_of (u_seq r) < z_of (u_seq i.succ) := by
              rw [hzv]; dsimp [z_mid]; linarith
            have hr1 : i.val < r.val := (hu_lt_iff i.castSucc r).mpr h1
            have hr2 : r.val < i.val + 1 := (hu_lt_iff r i.succ).mpr h2
            omega
          rcases (hBaryCorner z_mid hz_mid_Icc).2.2 hz_mid_not with ⟨u, huC, v, hvC, he_uv, hzu, hzv⟩
          rcases hu_surj u huC with ⟨a, rfl⟩
          rcases hu_surj v hvC with ⟨b, rfl⟩
          have hab : a < b := (hu_lt_iff a b).mpr (lt_trans hzu hzv)
          have hba1 : b.val = a.val + 1 := hAdjOnly a b he_uv hab
          have ha_lt : a < i.succ := (hu_lt_iff a i.succ).mpr (lt_trans hzu (by dsimp [z_mid]; linarith))
          have hi_lt : i.castSucc < b :=
            (hu_lt_iff i.castSucc b).mpr (lt_trans (by dsimp [z_mid]; linarith) hzv)
          have ha_eq : a.val = i.val := by
            have : a.val < i.val + 1 := ha_lt
            have : i.val < b.val := hi_lt
            omega
          have hb_eq : b.val = i.val + 1 := by omega
          have ha_fin : a = i.castSucc := Fin.ext ha_eq
          have hb_fin : b = i.succ := Fin.ext hb_eq
          simpa [edgeOf, ha_fin, hb_fin] using he_uv
        · intro he
          have he' := he
          rw [hE_cor_eq] at he'
          rcases Finset.mem_filter.mp he' with ⟨heA, heSub⟩
          rcases Finset.mem_biUnion.mp heA with ⟨s, _, hes⟩
          rcases Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hes).2 with ⟨x, y, hxy, rfl⟩
          rcases hu_surj x (heSub (by simp)) with ⟨a, rfl⟩
          rcases hu_surj y (heSub (by simp)) with ⟨b, rfl⟩
          have hab_ne : a ≠ b := fun h => hxy (congrArg u_seq h)
          rcases lt_or_gt_of_ne hab_ne with hab | hba
          · have hba1 : b.val = a.val + 1 := hAdjOnly a b he hab
            let i : Fin k_c := ⟨a.val, by omega⟩
            have ha_i : i.castSucc = a := Fin.ext rfl
            have hb_i : i.succ = b := Fin.ext hba1.symm
            exact ⟨i, by simp [edgeOf, ha_i, hb_i]⟩
          · rw [Finset.pair_comm] at he ⊢
            have hab1 : a.val = b.val + 1 := hAdjOnly b a he hba
            let i : Fin k_c := ⟨b.val, by omega⟩
            have hb_i : i.castSucc = b := Fin.ext rfl
            have ha_i : i.succ = a := Fin.ext hab1.symm
            exact ⟨i, by simp [edgeOf, hb_i, ha_i]⟩
      have hCardE_cor : E_cor.card = k_c := by
        rw [← hImgEdge, Finset.card_image_of_injective _ hEdgeOf_inj, Finset.card_univ, Fintype.card_fin]
      rw [← hCardZ, hk_c, hCardE_cor]
    
    have hInter4 : ∀ {α : Type} [DecidableEq α] (A₁ A₂ B₁ B₂ : Finset α),
        Disjoint A₁ A₂ → Disjoint B₁ B₂ →
        ((A₁ ∪ A₂) ∩ (B₁ ∪ B₂)).card =
          (A₁ ∩ B₁).card + (A₁ ∩ B₂).card + (A₂ ∩ B₁).card + (A₂ ∩ B₂).card := by
      intro α _ A₁ A₂ B₁ B₂ hDA hDB
      have hEq : (A₁ ∪ A₂) ∩ (B₁ ∪ B₂) =
          ((A₁ ∩ B₁) ∪ (A₁ ∩ B₂)) ∪ ((A₂ ∩ B₁) ∪ (A₂ ∩ B₂)) := by
        ext x; simp only [Finset.mem_inter, Finset.mem_union]; tauto
      have hD1 : Disjoint (A₁ ∩ B₁) (A₁ ∩ B₂) :=
        hDB.mono Finset.inter_subset_right Finset.inter_subset_right
      have hD2 : Disjoint (A₂ ∩ B₁) (A₂ ∩ B₂) :=
        hDB.mono Finset.inter_subset_right Finset.inter_subset_right
      have hD12 : Disjoint ((A₁ ∩ B₁) ∪ (A₁ ∩ B₂)) ((A₂ ∩ B₁) ∪ (A₂ ∩ B₂)) := by
        refine hDA.mono ?_ ?_
        · exact Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
        · exact Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
      rw [hEq, Finset.card_union_of_disjoint hD12, Finset.card_union_of_disjoint hD1,
          Finset.card_union_of_disjoint hD2, ← add_assoc]
    have hDisjE_Opp : ∀ k : Fin 2,
        Disjoint (ssbcComplexEdges (T_face k 1)) (ssbcComplexEdges (T_face k (-1))) := by
      intro k
      rw [Finset.disjoint_left]
      intro e he1 hem1
      rcases Finset.mem_biUnion.mp he1 with ⟨s1, hs1, hes1⟩
      rcases Finset.mem_biUnion.mp hem1 with ⟨s2, hs2, hes2⟩
      rcases Finset.mem_powersetCard.mp hes1 with ⟨hsub1, hcard⟩
      rcases Finset.mem_powersetCard.mp hes2 with ⟨hsub2, _⟩
      rcases Finset.card_pos.mp (by omega : 0 < e.card) with ⟨u, hu⟩
      exact Finset.disjoint_left.mp (hOppDisjV k)
        (Finset.mem_biUnion.mpr ⟨s1, hs1, hsub1 hu⟩)
        (Finset.mem_biUnion.mpr ⟨s2, hs2, hsub2 hu⟩)
    have hV_EW_NS : (ssbcComplexVerts T_EW ∩ ssbcComplexVerts T_NS).card =
        (ssbcComplexEdges T_EW ∩ ssbcComplexEdges T_NS).card + 4 := by
      have hVEW : ssbcComplexVerts T_EW =
          ssbcComplexVerts (T_face 0 1) ∪ ssbcComplexVerts (T_face 0 (-1)) := Finset.union_biUnion
      have hVNS : ssbcComplexVerts T_NS =
          ssbcComplexVerts (T_face 1 1) ∪ ssbcComplexVerts (T_face 1 (-1)) := Finset.union_biUnion
      have hEEW : ssbcComplexEdges T_EW =
          ssbcComplexEdges (T_face 0 1) ∪ ssbcComplexEdges (T_face 0 (-1)) := Finset.union_biUnion
      have hENS : ssbcComplexEdges T_NS =
          ssbcComplexEdges (T_face 1 1) ∪ ssbcComplexEdges (T_face 1 (-1)) := Finset.union_biUnion
      rw [hVEW, hVNS, hEEW, hENS,
          hInter4 _ _ _ _ (hOppDisjV 0) (hOppDisjV 1),
          hInter4 _ _ _ _ (hDisjE_Opp 0) (hDisjE_Opp 1),
          hCornerChain (by simp : (1 : ℝ) ∈ _) (by simp : (1 : ℝ) ∈ _),
          hCornerChain (by simp : (1 : ℝ) ∈ _) (by simp : (-1 : ℝ) ∈ _),
          hCornerChain (by simp : (-1 : ℝ) ∈ _) (by simp : (1 : ℝ) ∈ _),
          hCornerChain (by simp : (-1 : ℝ) ∈ _) (by simp : (-1 : ℝ) ∈ _)]
      omega
    have hV_ie := Finset.card_union_add_card_inter (ssbcComplexVerts T_EW) (ssbcComplexVerts T_NS)
    have hE_ie := Finset.card_union_add_card_inter (ssbcComplexEdges T_EW) (ssbcComplexEdges T_NS)
    have hV_tw : ssbcComplexVerts T_wall = ssbcComplexVerts T_EW ∪ ssbcComplexVerts T_NS := by
      rw [hTw_eq]; exact Finset.union_biUnion
    have hE_tw : ssbcComplexEdges T_wall = ssbcComplexEdges T_EW ∪ ssbcComplexEdges T_NS := by
      rw [hTw_eq]; exact Finset.union_biUnion
    have hT_tw : T_wall.card = T_EW.card + T_NS.card := by
      rw [hTw_eq, Finset.card_union_of_disjoint hDisj_EW_NS]
    unfold ssbcComplexEuler at hEuler_EW hEuler_NS ⊢
    rw [hV_tw, hE_tw, hT_tw]
    have hV_ie_z : ((ssbcComplexVerts T_EW ∪ ssbcComplexVerts T_NS).card : ℤ) +
        ((ssbcComplexVerts T_EW ∩ ssbcComplexVerts T_NS).card : ℤ) =
        ((ssbcComplexVerts T_EW).card : ℤ) + ((ssbcComplexVerts T_NS).card : ℤ) := by
      exact_mod_cast hV_ie
    have hE_ie_z : ((ssbcComplexEdges T_EW ∪ ssbcComplexEdges T_NS).card : ℤ) +
        ((ssbcComplexEdges T_EW ∩ ssbcComplexEdges T_NS).card : ℤ) =
        ((ssbcComplexEdges T_EW).card : ℤ) + ((ssbcComplexEdges T_NS).card : ℤ) := by
      exact_mod_cast hE_ie
    have hDiff_z : ((ssbcComplexVerts T_EW ∩ ssbcComplexVerts T_NS).card : ℤ) =
        ((ssbcComplexEdges T_EW ∩ ssbcComplexEdges T_NS).card : ℤ) + 4 := by
      exact_mod_cast hV_EW_NS
    push_cast
    linarith

  
  
  
  have hSeamDiff : ∀ (n' : ℕ) (T_orig T_surg T_rem T_wall T_lid : Finset (Finset (Fin n'))),
      T_orig = T_rem ∪ T_wall →
      Disjoint T_rem T_wall →
      T_surg = T_rem ∪ T_lid →
      Disjoint T_rem T_lid →
      (∀ e ∈ ssbcComplexEdges T_orig, (T_orig.filter (fun s => e ⊆ s)).card = 2) →
      (∀ e ∈ ssbcComplexEdges T_surg, (T_surg.filter (fun s => e ⊆ s)).card = 2) →
      ssbcComplexVerts T_rem ∩ ssbcComplexVerts T_wall =
        ssbcComplexVerts T_rem ∩ ssbcComplexVerts T_lid →
      ssbcComplexEuler T_surg - ssbcComplexEuler T_orig =
        ssbcComplexEuler T_lid - ssbcComplexEuler T_wall := by
    intro n' T_orig T_surg T_rem T_wall T_lid
      hOrig_eq hDisj_rw hSurg_eq hDisj_rl hDeg_orig hDeg_surg hVert_seam
    have hEdgeMemIff : ∀ (T : Finset (Finset (Fin n'))) (e : Finset (Fin n')),
        e.card = 2 → (e ∈ ssbcComplexEdges T ↔ 0 < (T.filter (fun s => e ⊆ s)).card) := by
      intro T e hcard
      simp only [ssbcComplexEdges, Finset.mem_biUnion, Finset.mem_powersetCard,
        Finset.card_pos, Finset.Nonempty, Finset.mem_filter]
      exact ⟨fun ⟨s, hs, hsub, _⟩ => ⟨s, hs, hsub⟩, fun ⟨s, hs, hsub⟩ => ⟨s, hs, hsub, hcard⟩⟩
    have hEdge_seam : ssbcComplexEdges T_rem ∩ ssbcComplexEdges T_wall =
        ssbcComplexEdges T_rem ∩ ssbcComplexEdges T_lid := by
      ext e
      simp only [Finset.mem_inter]
      refine and_congr_right fun he_rem => ?_
      have he_card : e.card = 2 := by
        rcases Finset.mem_biUnion.mp he_rem with ⟨s, _, hes⟩
        exact (Finset.mem_powersetCard.mp hes).2
      have he_orig : e ∈ ssbcComplexEdges T_orig := by
        rw [hOrig_eq, show ssbcComplexEdges (T_rem ∪ T_wall) =
          ssbcComplexEdges T_rem ∪ ssbcComplexEdges T_wall from Finset.union_biUnion]
        exact Finset.mem_union_left _ he_rem
      have he_surg : e ∈ ssbcComplexEdges T_surg := by
        rw [hSurg_eq, show ssbcComplexEdges (T_rem ∪ T_lid) =
          ssbcComplexEdges T_rem ∪ ssbcComplexEdges T_lid from Finset.union_biUnion]
        exact Finset.mem_union_left _ he_rem
      have hSum_orig : (T_rem.filter (fun s => e ⊆ s)).card +
          (T_wall.filter (fun s => e ⊆ s)).card = 2 := by
        have h := hDeg_orig e he_orig
        rw [hOrig_eq, Finset.filter_union,
            Finset.card_union_of_disjoint (hDisj_rw.mono (Finset.filter_subset _ _)
              (Finset.filter_subset _ _))] at h
        exact h
      have hSum_surg : (T_rem.filter (fun s => e ⊆ s)).card +
          (T_lid.filter (fun s => e ⊆ s)).card = 2 := by
        have h := hDeg_surg e he_surg
        rw [hSurg_eq, Finset.filter_union,
            Finset.card_union_of_disjoint (hDisj_rl.mono (Finset.filter_subset _ _)
              (Finset.filter_subset _ _))] at h
        exact h
      have hEqDeg : (T_wall.filter (fun s => e ⊆ s)).card =
          (T_lid.filter (fun s => e ⊆ s)).card := by omega
      rw [hEdgeMemIff T_wall e he_card, hEdgeMemIff T_lid e he_card, hEqDeg]
    have hVO : ssbcComplexVerts T_orig = ssbcComplexVerts T_rem ∪ ssbcComplexVerts T_wall := by
      rw [hOrig_eq]; exact Finset.union_biUnion
    have hVS : ssbcComplexVerts T_surg = ssbcComplexVerts T_rem ∪ ssbcComplexVerts T_lid := by
      rw [hSurg_eq]; exact Finset.union_biUnion
    have hEO : ssbcComplexEdges T_orig = ssbcComplexEdges T_rem ∪ ssbcComplexEdges T_wall := by
      rw [hOrig_eq]; exact Finset.union_biUnion
    have hES : ssbcComplexEdges T_surg = ssbcComplexEdges T_rem ∪ ssbcComplexEdges T_lid := by
      rw [hSurg_eq]; exact Finset.union_biUnion
    have hTO : T_orig.card = T_rem.card + T_wall.card := by
      rw [hOrig_eq, Finset.card_union_of_disjoint hDisj_rw]
    have hTS : T_surg.card = T_rem.card + T_lid.card := by
      rw [hSurg_eq, Finset.card_union_of_disjoint hDisj_rl]
    have hVie1 : ((ssbcComplexVerts T_rem ∪ ssbcComplexVerts T_wall).card : ℤ) +
        ((ssbcComplexVerts T_rem ∩ ssbcComplexVerts T_wall).card : ℤ) =
        ((ssbcComplexVerts T_rem).card : ℤ) + ((ssbcComplexVerts T_wall).card : ℤ) := by
      exact_mod_cast Finset.card_union_add_card_inter _ _
    have hVie2 : ((ssbcComplexVerts T_rem ∪ ssbcComplexVerts T_lid).card : ℤ) +
        ((ssbcComplexVerts T_rem ∩ ssbcComplexVerts T_lid).card : ℤ) =
        ((ssbcComplexVerts T_rem).card : ℤ) + ((ssbcComplexVerts T_lid).card : ℤ) := by
      exact_mod_cast Finset.card_union_add_card_inter _ _
    have hEie1 : ((ssbcComplexEdges T_rem ∪ ssbcComplexEdges T_wall).card : ℤ) +
        ((ssbcComplexEdges T_rem ∩ ssbcComplexEdges T_wall).card : ℤ) =
        ((ssbcComplexEdges T_rem).card : ℤ) + ((ssbcComplexEdges T_wall).card : ℤ) := by
      exact_mod_cast Finset.card_union_add_card_inter _ _
    have hEie2 : ((ssbcComplexEdges T_rem ∪ ssbcComplexEdges T_lid).card : ℤ) +
        ((ssbcComplexEdges T_rem ∩ ssbcComplexEdges T_lid).card : ℤ) =
        ((ssbcComplexEdges T_rem).card : ℤ) + ((ssbcComplexEdges T_lid).card : ℤ) := by
      exact_mod_cast Finset.card_union_add_card_inter _ _
    unfold ssbcComplexEuler
    rw [hVO, hVS, hEO, hES, hTO, hTS]
    rw [hVert_seam] at hVie1
    rw [hEdge_seam] at hEie1
    push_cast
    linarith

  
  
  
  intro hConvProp n_N n' C' π' S_a E_hat S_orig_a ι_orig_a m' S_fam' ι_fam' F_a
    hInj_π' hCont_Ehat hInj_Ehat hWall_fwd hWall_conv
    hOri_orig hInj_orig hMaps_orig hCarr_orig hFam_props hFam_disj hSurg

  let X_rem : Set (Fin n_N → ℝ) := S_a \ E_hat '' {x ∈ ssbcPlugBox | |x 2| < 1 / 2}
  let T_orig : Finset (Finset (Fin n')) :=
    (S_orig_a.tris.map (fun f => (pbtcTriFinset f).image ι_orig_a)).toFinset
  let T_surg : Finset (Finset (Fin n')) :=
    F_a.biUnion (fun j' =>
      ((S_fam' j').tris.map (fun f => (pbtcTriFinset f).image (ι_fam' j'))).toFinset)

  rcases hSurg with ⟨hSurg_union, hD⟩

  
  rcases hPushSingle n' S_orig_a ι_orig_a hOri_orig hInj_orig with
    ⟨hCard_orig, hCarrEq_orig, hEuler_orig, hDeg_orig⟩
  rcases hPushFam n' m' S_fam' ι_fam' F_a
    (fun j' hj' => ⟨(hFam_props j' hj').1, (hFam_props j' hj').2.1⟩) hFam_disj with
    ⟨hCard_surg, hCarrEq_surg, hEuler_surg, hDeg_surg⟩

  have hOrig_in_C' : ∀ s ∈ T_orig, zhSimplexCarrier n' s ⊆ C' := by
    intro s hs w hw
    have hMem : w ∈ pbtcPushLinear ι_orig_a '' S_orig_a.carrier := by
      rw [hCarrEq_orig]; exact Set.mem_iUnion₂.mpr ⟨s, hs, hw⟩
    exact hMaps_orig.image_subset hMem

  have hSurg_in_C' : ∀ s ∈ T_surg, zhSimplexCarrier n' s ⊆ C' := by
    intro s hs w hw
    have hMem : w ∈ ⋃ j' ∈ F_a, pbtcPushLinear (ι_fam' j') '' (S_fam' j').carrier := by
      rw [hCarrEq_surg]; exact Set.mem_iUnion₂.mpr ⟨s, hs, hw⟩
    rcases Set.mem_iUnion₂.mp hMem with ⟨j', hj', hwj⟩
    exact (hFam_props j' hj').2.2.image_subset hwj

  have hImg_orig : π' '' ssbcComplexCarrier n' T_orig = S_a := by
    rw [← hCarrEq_orig]; exact hCarr_orig

  have hImg_surg : π' '' ssbcComplexCarrier n' T_surg =
      X_rem ∪ E_hat '' ssbcLidPos ∪ E_hat '' ssbcLidNeg := by
    rw [← hCarrEq_surg, Set.image_iUnion]
    simp_rw [Set.image_iUnion]
    exact hSurg_union

  
  have hPlug_Xrem : ∀ x ∈ ssbcPlugBox,
      E_hat x ∈ X_rem ↔ max (|x 0|) (|x 1|) = 3 / 2 ∧ 1 / 2 ≤ |x 2| := by
    intro x hx
    simp only [X_rem, Set.mem_diff, Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hSa, hNotMid⟩
      rcases hWall_conv (E_hat x) ⟨hSa, x, hx, rfl⟩ with ⟨x', hx', hmax', hEq⟩
      have hxx' : x' = x := hInj_Ehat hx' hx hEq
      subst hxx'
      refine ⟨hmax', le_of_not_gt fun hlt => hNotMid ⟨x', ⟨hx, hlt⟩, rfl⟩⟩
    · rintro ⟨hmax, hge⟩
      refine ⟨hWall_fwd x hx hmax, ?_⟩
      rintro ⟨y, ⟨hy, hlt⟩, hEq⟩
      have hyx : y = x := hInj_Ehat hy hx hEq
      subst hyx
      linarith

  have hLidPosSubPlug : ssbcLidPos ⊆ ssbcPlugBox := by
    rintro x ⟨hmax, hz⟩
    exact ⟨by linarith, by rw [hz]; norm_num⟩
  have hLidNegSubPlug : ssbcLidNeg ⊆ ssbcPlugBox := by
    rintro x ⟨hmax, hz⟩
    exact ⟨by linarith, by rw [hz]; norm_num⟩
  have hMidWallSubPlug : ssbcMidWall ⊆ ssbcPlugBox := by
    rintro x ⟨hmax, hz⟩
    exact ⟨by linarith, by linarith⟩

  
  let T_rem : Finset (Finset (Fin n')) :=
    @Finset.filter _ (fun s => π' '' zhSimplexCarrier n' s ⊆ X_rem) (Classical.decPred _) T_orig
  let T_wall : Finset (Finset (Fin n')) :=
    @Finset.filter _ (fun s => π' '' zhSimplexCarrier n' s ⊆ E_hat '' ssbcMidWall)
      (Classical.decPred _) T_orig
  let T_lid_pos : Finset (Finset (Fin n')) :=
    @Finset.filter _ (fun s => π' '' zhSimplexCarrier n' s ⊆ E_hat '' ssbcLidPos)
      (Classical.decPred _) T_surg
  let T_lid_neg : Finset (Finset (Fin n')) :=
    @Finset.filter _ (fun s => π' '' zhSimplexCarrier n' s ⊆ E_hat '' ssbcLidNeg)
      (Classical.decPred _) T_surg
  let T_lid : Finset (Finset (Fin n')) := T_lid_pos ∪ T_lid_neg

  have hMem_rem : ∀ s, s ∈ T_rem ↔ s ∈ T_orig ∧ π' '' zhSimplexCarrier n' s ⊆ X_rem :=
    fun _ => @Finset.mem_filter _ _ (Classical.decPred _) _ _
  have hMem_wall : ∀ s, s ∈ T_wall ↔ s ∈ T_orig ∧ π' '' zhSimplexCarrier n' s ⊆ E_hat '' ssbcMidWall :=
    fun _ => @Finset.mem_filter _ _ (Classical.decPred _) _ _
  have hMem_lpos : ∀ s, s ∈ T_lid_pos ↔ s ∈ T_surg ∧ π' '' zhSimplexCarrier n' s ⊆ E_hat '' ssbcLidPos :=
    fun _ => @Finset.mem_filter _ _ (Classical.decPred _) _ _
  have hMem_lneg : ∀ s, s ∈ T_lid_neg ↔ s ∈ T_surg ∧ π' '' zhSimplexCarrier n' s ⊆ E_hat '' ssbcLidNeg :=
    fun _ => @Finset.mem_filter _ _ (Classical.decPred _) _ _

  have hOrig_part : T_orig = T_rem ∪ T_wall := by
    ext s
    simp only [Finset.mem_union, hMem_rem, hMem_wall]
    constructor
    · intro hs
      rcases (hD s).1.mp hs with ⟨_, hsub⟩ | ⟨_, hsub⟩
      · exact Or.inl ⟨hs, hsub⟩
      · exact Or.inr ⟨hs, hsub⟩
    · rintro (⟨hs, _⟩ | ⟨hs, _⟩) <;> exact hs

  have hDisj_rw : Disjoint T_rem T_wall := by
    rw [Finset.disjoint_left]
    intro s hsR hsW
    rcases (hMem_rem s).mp hsR with ⟨hsO, hsubR⟩
    rcases (hMem_wall s).mp hsW with ⟨_, hsubW⟩
    exact (hD s).2.2.1 hsO ⟨hsubR, hsubW⟩

  have hRem_surg_iff : ∀ s, s ∈ T_rem ↔ s ∈ T_surg ∧ π' '' zhSimplexCarrier n' s ⊆ X_rem := by
    intro s
    rw [hMem_rem]
    constructor
    · rintro ⟨hsO, hsubR⟩
      rcases (hD s).1.mp hsO with ⟨hsS, _⟩ | ⟨_, hsubW⟩
      · exact ⟨hsS, hsubR⟩
      · exact False.elim ((hD s).2.2.1 hsO ⟨hsubR, hsubW⟩)
    · rintro ⟨hsS, hsubR⟩
      rcases (hD s).2.1.mp hsS with ⟨hsO, _⟩ | ⟨_, hsubL⟩
      · exact ⟨hsO, hsubR⟩
      · exact False.elim ((hD s).2.2.2.1 hsS ⟨hsubR, hsubL⟩)

  have hSurg_part : T_surg = T_rem ∪ T_lid := by
    ext s
    simp only [T_lid, Finset.mem_union, hRem_surg_iff, hMem_lpos, hMem_lneg]
    constructor
    · intro hs
      rcases (hD s).2.1.mp hs with ⟨_, hsubR⟩ | ⟨_, hsubP | hsubN⟩
      · exact Or.inl ⟨hs, hsubR⟩
      · exact Or.inr (Or.inl ⟨hs, hsubP⟩)
      · exact Or.inr (Or.inr ⟨hs, hsubN⟩)
    · rintro (⟨hs, _⟩ | ⟨hs, _⟩ | ⟨hs, _⟩) <;> exact hs

  have hDisj_rl : Disjoint T_rem T_lid := by
    rw [Finset.disjoint_left]
    intro s hsR hsL
    rcases (hRem_surg_iff s).mp hsR with ⟨hsS, hsubR⟩
    simp only [T_lid, Finset.mem_union, hMem_lpos, hMem_lneg] at hsL
    rcases hsL with ⟨_, hsubP⟩ | ⟨_, hsubN⟩
    · exact (hD s).2.2.2.1 hsS ⟨hsubR, Or.inl hsubP⟩
    · exact (hD s).2.2.2.1 hsS ⟨hsubR, Or.inr hsubN⟩

  
  let L_lid : ℝ → (ℝ × ℝ) → R3 := fun z_sgn p => BraidClosure.mkR3 p.1 p.2 (z_sgn * (1 / 2))
  let proj_xy : R3 → ℝ × ℝ := fun x => (x 0, x 1)
  have hCont_Llid : ∀ z_sgn : ℝ, Continuous (L_lid z_sgn) :=
    fun _ => hCont_mkR3 continuous_fst continuous_snd continuous_const
  have hProj_Llid : ∀ z_sgn : ℝ, ∀ p : ℝ × ℝ, proj_xy (L_lid z_sgn p) = p := by
    intro z_sgn ⟨p1, p2⟩
    dsimp only [proj_xy, L_lid]
    rw [hMkR3_0, hMkR3_1]
  have hAff_Llid : ∀ z_sgn : ℝ, ∀ p₁ p₂ : ℝ × ℝ, ∀ α : ℝ,
      L_lid z_sgn ((1 - α) • p₁ + α • p₂) = (1 - α) • L_lid z_sgn p₁ + α • L_lid z_sgn p₂ := by
    intro z_sgn p₁ p₂ α
    refine hR3_ext ?_ ?_ ?_
    · simp [L_lid, hMkR3_0]
    · simp [L_lid, hMkR3_1]
    · simp only [L_lid, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMkR3_2]; ring

  have hLidPos_img : L_lid 1 '' (Set.Icc (-(3 / 2 : ℝ)) (3 / 2) ×ˢ Set.Icc (-(3 / 2 : ℝ)) (3 / 2)) =
      ssbcLidPos := by
    ext x
    simp only [Set.mem_image, Set.mem_prod, Set.mem_Icc, ssbcLidPos, Set.mem_setOf_eq]
    constructor
    · rintro ⟨⟨p1, p2⟩, ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩, rfl⟩
      dsimp only [L_lid]
      rw [hMkR3_0, hMkR3_1, hMkR3_2]
      exact ⟨max_le (abs_le.mpr ⟨h1a, h1b⟩) (abs_le.mpr ⟨h2a, h2b⟩), by ring⟩
    · rintro ⟨hmax, hz⟩
      rcases abs_le.mp (le_trans (le_max_left _ _) hmax) with ⟨h0a, h0b⟩
      rcases abs_le.mp (le_trans (le_max_right _ _) hmax) with ⟨h1a, h1b⟩
      refine ⟨(x 0, x 1), ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩, hR3_ext ?_ ?_ ?_⟩
      · exact hMkR3_0 _ _ _
      · exact hMkR3_1 _ _ _
      · exact (hMkR3_2 _ _ _).trans (by linarith)

  have hLidNeg_img : L_lid (-1) '' (Set.Icc (-(3 / 2 : ℝ)) (3 / 2) ×ˢ Set.Icc (-(3 / 2 : ℝ)) (3 / 2)) =
      ssbcLidNeg := by
    ext x
    simp only [Set.mem_image, Set.mem_prod, Set.mem_Icc, ssbcLidNeg, Set.mem_setOf_eq]
    constructor
    · rintro ⟨⟨p1, p2⟩, ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩, rfl⟩
      dsimp only [L_lid]
      rw [hMkR3_0, hMkR3_1, hMkR3_2]
      exact ⟨max_le (abs_le.mpr ⟨h1a, h1b⟩) (abs_le.mpr ⟨h2a, h2b⟩), by ring⟩
    · rintro ⟨hmax, hz⟩
      rcases abs_le.mp (le_trans (le_max_left _ _) hmax) with ⟨h0a, h0b⟩
      rcases abs_le.mp (le_trans (le_max_right _ _) hmax) with ⟨h1a, h1b⟩
      refine ⟨(x 0, x 1), ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩, hR3_ext ?_ ?_ ?_⟩
      · exact hMkR3_0 _ _ _
      · exact hMkR3_1 _ _ _
      · exact (hMkR3_2 _ _ _).trans (by linarith)

  have hLidPos_spec : π' '' ssbcComplexCarrier n' T_lid_pos = E_hat '' ssbcLidPos ∧
      ssbcComplexEuler T_lid_pos = 1 := by
    rw [← hLidPos_img]
    refine hRectPatch hConvProp n_N n' C' π' E_hat (L_lid 1) proj_xy
      (-(3 / 2)) (3 / 2) (-(3 / 2)) (3 / 2) T_lid_pos
      hInj_π' hCont_Ehat hInj_Ehat (hCont_Llid 1) (hProj_Llid 1) (hAff_Llid 1)
      (by norm_num) (by norm_num) (by rw [hLidPos_img]; exact hLidPosSubPlug)
      (fun s hs => ⟨hCard_surg s ((hMem_lpos s).mp hs).1, hSurg_in_C' s ((hMem_lpos s).mp hs).1⟩)
      ?_ ?_ ?_
    · rw [hLidPos_img]
      rintro _ ⟨w, hw, rfl⟩
      rcases Set.mem_iUnion₂.mp hw with ⟨s, hs, hws⟩
      exact ((hMem_lpos s).mp hs).2 ⟨w, hws, rfl⟩
    · rintro _ ⟨_, ⟨p, ⟨⟨hp1a, hp1b⟩, ⟨hp2a, hp2b⟩⟩, rfl⟩, rfl⟩
      let x := L_lid 1 p
      have hx_lid : x ∈ ssbcLidPos := by
        rw [← hLidPos_img]
        exact ⟨p, ⟨⟨le_of_lt hp1a, le_of_lt hp1b⟩, ⟨le_of_lt hp2a, le_of_lt hp2b⟩⟩, rfl⟩
      have hx_plug : x ∈ ssbcPlugBox := hLidPosSubPlug hx_lid
      have hmax_lt : max (|x 0|) (|x 1|) < 3 / 2 := by
        dsimp only [x, L_lid]
        rw [hMkR3_0, hMkR3_1]
        exact max_lt (abs_lt.mpr ⟨hp1a, hp1b⟩) (abs_lt.mpr ⟨hp2a, hp2b⟩)
      have hInSurg : E_hat x ∈ π' '' ssbcComplexCarrier n' T_surg := by
        rw [hImg_surg]
        exact Or.inl (Or.inr ⟨x, hx_lid, rfl⟩)
      rcases hInSurg with ⟨w, hw, hEq⟩
      rcases Set.mem_iUnion₂.mp hw with ⟨s, hsS, hws⟩
      have hs_cases : s ∈ T_rem ∨ s ∈ T_lid_pos ∨ s ∈ T_lid_neg := by
        rw [hSurg_part] at hsS
        simp only [T_lid, Finset.mem_union] at hsS
        tauto
      rcases hs_cases with hsR | hsP | hsN
      · exfalso
        have hInRem : E_hat x ∈ X_rem :=
          ((hMem_rem s).mp hsR).2 ⟨w, hws, hEq⟩
        have hmax_eq := ((hPlug_Xrem x hx_plug).mp hInRem).1
        linarith
      · exact ⟨w, Set.mem_iUnion₂.mpr ⟨s, hsP, hws⟩, hEq⟩
      · exfalso
        have hInNeg : E_hat x ∈ E_hat '' ssbcLidNeg :=
          ((hMem_lneg s).mp hsN).2 ⟨w, hws, hEq⟩
        rcases hInNeg with ⟨y, hy, hEy⟩
        have hxy : y = x := hInj_Ehat (hLidNegSubPlug hy) hx_plug hEy
        have hx2 : x 2 = 1 / 2 := hx_lid.2
        have hy2 : y 2 = -(1 / 2) := hy.2
        rw [hxy, hx2] at hy2
        norm_num at hy2
    · intro s hs
      rcases (hMem_lpos s).mp hs with ⟨hsS, hsubP⟩
      exact (hD s).2.2.2.2.2.1 hsS (Or.inl hsubP)

  have hLidNeg_spec : π' '' ssbcComplexCarrier n' T_lid_neg = E_hat '' ssbcLidNeg ∧
      ssbcComplexEuler T_lid_neg = 1 := by
    rw [← hLidNeg_img]
    refine hRectPatch hConvProp n_N n' C' π' E_hat (L_lid (-1)) proj_xy
      (-(3 / 2)) (3 / 2) (-(3 / 2)) (3 / 2) T_lid_neg
      hInj_π' hCont_Ehat hInj_Ehat (hCont_Llid (-1)) (hProj_Llid (-1)) (hAff_Llid (-1))
      (by norm_num) (by norm_num) (by rw [hLidNeg_img]; exact hLidNegSubPlug)
      (fun s hs => ⟨hCard_surg s ((hMem_lneg s).mp hs).1, hSurg_in_C' s ((hMem_lneg s).mp hs).1⟩)
      ?_ ?_ ?_
    · rw [hLidNeg_img]
      rintro _ ⟨w, hw, rfl⟩
      rcases Set.mem_iUnion₂.mp hw with ⟨s, hs, hws⟩
      exact ((hMem_lneg s).mp hs).2 ⟨w, hws, rfl⟩
    · rintro _ ⟨_, ⟨p, ⟨⟨hp1a, hp1b⟩, ⟨hp2a, hp2b⟩⟩, rfl⟩, rfl⟩
      let x := L_lid (-1) p
      have hx_lid : x ∈ ssbcLidNeg := by
        rw [← hLidNeg_img]
        exact ⟨p, ⟨⟨le_of_lt hp1a, le_of_lt hp1b⟩, ⟨le_of_lt hp2a, le_of_lt hp2b⟩⟩, rfl⟩
      have hx_plug : x ∈ ssbcPlugBox := hLidNegSubPlug hx_lid
      have hmax_lt : max (|x 0|) (|x 1|) < 3 / 2 := by
        dsimp only [x, L_lid]
        rw [hMkR3_0, hMkR3_1]
        exact max_lt (abs_lt.mpr ⟨hp1a, hp1b⟩) (abs_lt.mpr ⟨hp2a, hp2b⟩)
      have hInSurg : E_hat x ∈ π' '' ssbcComplexCarrier n' T_surg := by
        rw [hImg_surg]
        exact Or.inr ⟨x, hx_lid, rfl⟩
      rcases hInSurg with ⟨w, hw, hEq⟩
      rcases Set.mem_iUnion₂.mp hw with ⟨s, hsS, hws⟩
      have hs_cases : s ∈ T_rem ∨ s ∈ T_lid_pos ∨ s ∈ T_lid_neg := by
        rw [hSurg_part] at hsS
        simp only [T_lid, Finset.mem_union] at hsS
        tauto
      rcases hs_cases with hsR | hsP | hsN
      · exfalso
        have hInRem : E_hat x ∈ X_rem :=
          ((hMem_rem s).mp hsR).2 ⟨w, hws, hEq⟩
        have hmax_eq := ((hPlug_Xrem x hx_plug).mp hInRem).1
        linarith
      · exfalso
        have hInPos : E_hat x ∈ E_hat '' ssbcLidPos :=
          ((hMem_lpos s).mp hsP).2 ⟨w, hws, hEq⟩
        rcases hInPos with ⟨y, hy, hEy⟩
        have hxy : y = x := hInj_Ehat (hLidPosSubPlug hy) hx_plug hEy
        have hx2 : x 2 = -(1 / 2) := hx_lid.2
        have hy2 : y 2 = 1 / 2 := hy.2
        rw [hxy, hx2] at hy2
        norm_num at hy2
      · exact ⟨w, Set.mem_iUnion₂.mpr ⟨s, hsN, hws⟩, hEq⟩
    · intro s hs
      rcases (hMem_lneg s).mp hs with ⟨hsS, hsubN⟩
      exact (hD s).2.2.2.2.2.1 hsS (Or.inr hsubN)

  have hDisjV_lids : Disjoint (ssbcComplexVerts T_lid_pos) (ssbcComplexVerts T_lid_neg) := by
    rw [Finset.disjoint_left]
    intro v hvP hvN
    have hpP : π' (Pi.single v 1) ∈ E_hat '' ssbcLidPos := by
      rw [← hLidPos_spec.1]; exact ⟨Pi.single v 1, hVertMemCarr hvP, rfl⟩
    have hpN : π' (Pi.single v 1) ∈ E_hat '' ssbcLidNeg := by
      rw [← hLidNeg_spec.1]; exact ⟨Pi.single v 1, hVertMemCarr hvN, rfl⟩
    rcases hpP with ⟨x₁, hx₁, hEq1⟩
    rcases hpN with ⟨x₂, hx₂, hEq2⟩
    have hxEq : x₁ = x₂ :=
      hInj_Ehat (hLidPosSubPlug hx₁) (hLidNegSubPlug hx₂) (hEq1.trans hEq2.symm)
    have h1 : x₁ 2 = 1 / 2 := hx₁.2
    have h2 : x₂ 2 = -(1 / 2) := hx₂.2
    rw [hxEq, h2] at h1
    norm_num at h1

  have hEuler_lid : ssbcComplexEuler T_lid = 2 := by
    dsimp only [T_lid]
    rw [hEulerDisjVerts hDisjV_lids (fun s hs => Finset.card_pos.mp (by
          have := hCard_surg s ((hMem_lpos s).mp hs).1; omega)),
        hLidPos_spec.2, hLidNeg_spec.2]
    norm_num

  have hImg_lid : π' '' ssbcComplexCarrier n' T_lid =
      E_hat '' ssbcLidPos ∪ E_hat '' ssbcLidNeg := by
    have hCU : ssbcComplexCarrier n' T_lid =
        ssbcComplexCarrier n' T_lid_pos ∪ ssbcComplexCarrier n' T_lid_neg := by
      ext w; simp [T_lid, ssbcComplexCarrier, or_and_right, exists_or]
    rw [hCU, Set.image_union, hLidPos_spec.1, hLidNeg_spec.1]

  
  have hWall_spec : π' '' ssbcComplexCarrier n' T_wall = E_hat '' ssbcMidWall ∧
      ssbcComplexEuler T_wall = 0 := by
    refine hWallEulerZero n_N n' C' π' E_hat T_wall
      hInj_π' hInj_Ehat
      (fun s hs => ⟨hCard_orig s ((hMem_wall s).mp hs).1, hOrig_in_C' s ((hMem_wall s).mp hs).1⟩)
      (fun s hs => (hD s).2.2.2.2.1 ((hMem_wall s).mp hs).1 ((hMem_wall s).mp hs).2)
      (fun s hs => (hD s).2.2.2.2.2.2 ((hMem_wall s).mp hs).1 ((hMem_wall s).mp hs).2)
      ?_
    intro k sgn hsgn T_f hTf_iff
    have hAbsSgn : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    have hk_cases : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    rcases hk_cases with rfl | rfl
    · 
      let L₀ : ℝ × ℝ → R3 := fun p => BraidClosure.mkR3 (sgn * (3 / 2)) p.1 p.2
      let proj₀ : R3 → ℝ × ℝ := fun x => (x 1, x 2)
      have hW0_img : L₀ '' (Set.Icc (-(3 / 2 : ℝ)) (3 / 2) ×ˢ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) =
          {x ∈ ssbcMidWall | x (0 : Fin 2).castSucc = sgn * (3 / 2 : ℝ)} := by
        ext x
        simp only [Set.mem_image, Set.mem_prod, Set.mem_Icc, ssbcMidWall, Set.mem_setOf_eq,
          Fin.castSucc_zero]
        constructor
        · rintro ⟨⟨p1, p2⟩, ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩, rfl⟩
          dsimp only [L₀]
          rw [hMkR3_0, hMkR3_1, hMkR3_2]
          have h0_abs : |sgn * (3 / 2 : ℝ)| = 3 / 2 := by rw [abs_mul, hAbsSgn]; norm_num
          have h1_abs : |p1| ≤ 3 / 2 := abs_le.mpr ⟨h1a, h1b⟩
          refine ⟨⟨?_, abs_le.mpr ⟨h2a, h2b⟩⟩, rfl⟩
          rw [h0_abs, max_eq_left h1_abs]
        · rintro ⟨⟨hmax, hz⟩, hx0⟩
          have h1_abs : |x 1| ≤ 3 / 2 := by rw [← hmax]; exact le_max_right _ _
          rcases abs_le.mp h1_abs with ⟨h1a, h1b⟩
          rcases abs_le.mp hz with ⟨h2a, h2b⟩
          refine ⟨(x 1, x 2), ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩, hR3_ext ?_ ?_ ?_⟩
          · exact (hMkR3_0 _ _ _).trans hx0.symm
          · exact hMkR3_1 _ _ _
          · exact hMkR3_2 _ _ _
      rw [← hW0_img]
      refine hRectPatch hConvProp n_N n' C' π' E_hat L₀ proj₀
        (-(3 / 2)) (3 / 2) (-(1 / 2)) (1 / 2) T_f
        hInj_π' hCont_Ehat hInj_Ehat
        (hCont_mkR3 continuous_const continuous_fst continuous_snd)
        (fun ⟨p1, p2⟩ => by dsimp [proj₀, L₀]; rw [hMkR3_1, hMkR3_2])
        (fun p₁ p₂ α => hR3_ext
          (by simp only [L₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMkR3_0]; ring)
          (by simp [L₀, hMkR3_1])
          (by simp [L₀, hMkR3_2]))
        (by norm_num) (by norm_num)
        (by rw [hW0_img]; exact fun x hx => hMidWallSubPlug hx.1)
        (fun s hs => by
          have hsW := ((hTf_iff s).mp hs).1
          exact ⟨hCard_orig s ((hMem_wall s).mp hsW).1, hOrig_in_C' s ((hMem_wall s).mp hsW).1⟩)
        ?_ ?_ ?_
      · rw [hW0_img]
        rintro _ ⟨w, hw, rfl⟩
        rcases Set.mem_iUnion₂.mp hw with ⟨s, hs, hws⟩
        exact ((hTf_iff s).mp hs).2 ⟨w, hws, rfl⟩
      · rintro _ ⟨_, ⟨p, ⟨⟨hp1a, hp1b⟩, ⟨hp2a, hp2b⟩⟩, rfl⟩, rfl⟩
        let x := L₀ p
        have hx_W : x ∈ {y ∈ ssbcMidWall | y (0 : Fin 2).castSucc = sgn * (3 / 2 : ℝ)} := by
          rw [← hW0_img]
          exact ⟨p, ⟨⟨le_of_lt hp1a, le_of_lt hp1b⟩, ⟨le_of_lt hp2a, le_of_lt hp2b⟩⟩, rfl⟩
        have hx_plug : x ∈ ssbcPlugBox := hMidWallSubPlug hx_W.1
        have hx1_lt : |x 1| < 3 / 2 := by
          dsimp only [x, L₀]; rw [hMkR3_1]; exact abs_lt.mpr ⟨hp1a, hp1b⟩
        have hx2_lt : |x 2| < 1 / 2 := by
          dsimp only [x, L₀]; rw [hMkR3_2]; exact abs_lt.mpr ⟨hp2a, hp2b⟩
        have hInOrig : E_hat x ∈ π' '' ssbcComplexCarrier n' T_orig := by
          rw [hImg_orig]; exact hWall_fwd x hx_plug hx_W.1.1
        rcases hInOrig with ⟨w, hw, hEq⟩
        rcases Set.mem_iUnion₂.mp hw with ⟨s, hsO, hws⟩
        have hs_cases : s ∈ T_rem ∨ s ∈ T_wall := by
          rw [hOrig_part] at hsO; exact Finset.mem_union.mp hsO
        rcases hs_cases with hsR | hsW
        · exfalso
          have hInRem : E_hat x ∈ X_rem := ((hMem_rem s).mp hsR).2 ⟨w, hws, hEq⟩
          have hge := ((hPlug_Xrem x hx_plug).mp hInRem).2
          linarith
        · rcases (hMem_wall s).mp hsW with ⟨_, hsubW⟩
          rcases (hD s).2.2.2.2.1 hsO hsubW with ⟨k', sgn', hsgn', hsubFace⟩
          have hEx_in : E_hat x ∈ E_hat '' {y ∈ ssbcMidWall | y k'.castSucc = sgn' * (3 / 2 : ℝ)} :=
            hsubFace ⟨w, hws, hEq⟩
          rcases hEx_in with ⟨y, hy, hEy⟩
          have hyx : y = x := hInj_Ehat (hMidWallSubPlug hy.1) hx_plug hEy
          subst hyx
          have hk'_cases : k' = 0 ∨ k' = 1 := by fin_cases k' <;> simp
          rcases hk'_cases with rfl | rfl
          · have hx0_eq : sgn * (3 / 2 : ℝ) = sgn' * (3 / 2 : ℝ) :=
              hx_W.2.symm.trans hy.2
            have hsgn_eq : sgn' = sgn := by linarith
            subst hsgn_eq
            have hsTf : s ∈ T_f := (hTf_iff s).mpr ⟨hsW, hsubFace⟩
            exact ⟨w, Set.mem_iUnion₂.mpr ⟨s, hsTf, hws⟩, hEq⟩
          · exfalso
            have hx1_eq : x 1 = sgn' * (3 / 2 : ℝ) := hy.2
            have hAbsSgn' : |sgn'| = 1 := by rcases hsgn' with rfl | rfl <;> norm_num
            have hx1_abs : |x 1| = 3 / 2 := by rw [hx1_eq, abs_mul, hAbsSgn']; norm_num
            linarith
      · intro s hs
        rcases (hMem_wall s).mp ((hTf_iff s).mp hs).1 with ⟨hsO, hsubW⟩
        exact (hD s).2.2.2.2.2.2 hsO hsubW
    · 
      let L₁ : ℝ × ℝ → R3 := fun p => BraidClosure.mkR3 p.1 (sgn * (3 / 2)) p.2
      let proj₁ : R3 → ℝ × ℝ := fun x => (x 0, x 2)
      have hW1_img : L₁ '' (Set.Icc (-(3 / 2 : ℝ)) (3 / 2) ×ˢ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) =
          {x ∈ ssbcMidWall | x (1 : Fin 2).castSucc = sgn * (3 / 2 : ℝ)} := by
        ext x
        simp only [Set.mem_image, Set.mem_prod, Set.mem_Icc, ssbcMidWall, Set.mem_setOf_eq,
          Fin.castSucc_one]
        constructor
        · rintro ⟨⟨p1, p2⟩, ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩, rfl⟩
          dsimp only [L₁]
          rw [hMkR3_0, hMkR3_1, hMkR3_2]
          have h1_abs : |sgn * (3 / 2 : ℝ)| = 3 / 2 := by rw [abs_mul, hAbsSgn]; norm_num
          have h0_abs : |p1| ≤ 3 / 2 := abs_le.mpr ⟨h1a, h1b⟩
          refine ⟨⟨?_, abs_le.mpr ⟨h2a, h2b⟩⟩, rfl⟩
          rw [h1_abs, max_eq_right h0_abs]
        · rintro ⟨⟨hmax, hz⟩, hx1⟩
          have h0_abs : |x 0| ≤ 3 / 2 := by rw [← hmax]; exact le_max_left _ _
          rcases abs_le.mp h0_abs with ⟨h0a, h0b⟩
          rcases abs_le.mp hz with ⟨h2a, h2b⟩
          refine ⟨(x 0, x 2), ⟨⟨h0a, h0b⟩, ⟨h2a, h2b⟩⟩, hR3_ext ?_ ?_ ?_⟩
          · exact hMkR3_0 _ _ _
          · exact (hMkR3_1 _ _ _).trans hx1.symm
          · exact hMkR3_2 _ _ _
      rw [← hW1_img]
      refine hRectPatch hConvProp n_N n' C' π' E_hat L₁ proj₁
        (-(3 / 2)) (3 / 2) (-(1 / 2)) (1 / 2) T_f
        hInj_π' hCont_Ehat hInj_Ehat
        (hCont_mkR3 continuous_fst continuous_const continuous_snd)
        (fun ⟨p1, p2⟩ => by dsimp [proj₁, L₁]; rw [hMkR3_0, hMkR3_2])
        (fun p₁ p₂ α => hR3_ext
          (by simp [L₁, hMkR3_0])
          (by simp only [L₁, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hMkR3_1]; ring)
          (by simp [L₁, hMkR3_2]))
        (by norm_num) (by norm_num)
        (by rw [hW1_img]; exact fun x hx => hMidWallSubPlug hx.1)
        (fun s hs => by
          have hsW := ((hTf_iff s).mp hs).1
          exact ⟨hCard_orig s ((hMem_wall s).mp hsW).1, hOrig_in_C' s ((hMem_wall s).mp hsW).1⟩)
        ?_ ?_ ?_
      · rw [hW1_img]
        rintro _ ⟨w, hw, rfl⟩
        rcases Set.mem_iUnion₂.mp hw with ⟨s, hs, hws⟩
        exact ((hTf_iff s).mp hs).2 ⟨w, hws, rfl⟩
      · rintro _ ⟨_, ⟨p, ⟨⟨hp1a, hp1b⟩, ⟨hp2a, hp2b⟩⟩, rfl⟩, rfl⟩
        let x := L₁ p
        have hx_W : x ∈ {y ∈ ssbcMidWall | y (1 : Fin 2).castSucc = sgn * (3 / 2 : ℝ)} := by
          rw [← hW1_img]
          exact ⟨p, ⟨⟨le_of_lt hp1a, le_of_lt hp1b⟩, ⟨le_of_lt hp2a, le_of_lt hp2b⟩⟩, rfl⟩
        have hx_plug : x ∈ ssbcPlugBox := hMidWallSubPlug hx_W.1
        have hx0_lt : |x 0| < 3 / 2 := by
          dsimp only [x, L₁]; rw [hMkR3_0]; exact abs_lt.mpr ⟨hp1a, hp1b⟩
        have hx2_lt : |x 2| < 1 / 2 := by
          dsimp only [x, L₁]; rw [hMkR3_2]; exact abs_lt.mpr ⟨hp2a, hp2b⟩
        have hInOrig : E_hat x ∈ π' '' ssbcComplexCarrier n' T_orig := by
          rw [hImg_orig]; exact hWall_fwd x hx_plug hx_W.1.1
        rcases hInOrig with ⟨w, hw, hEq⟩
        rcases Set.mem_iUnion₂.mp hw with ⟨s, hsO, hws⟩
        have hs_cases : s ∈ T_rem ∨ s ∈ T_wall := by
          rw [hOrig_part] at hsO; exact Finset.mem_union.mp hsO
        rcases hs_cases with hsR | hsW
        · exfalso
          have hInRem : E_hat x ∈ X_rem := ((hMem_rem s).mp hsR).2 ⟨w, hws, hEq⟩
          have hge := ((hPlug_Xrem x hx_plug).mp hInRem).2
          linarith
        · rcases (hMem_wall s).mp hsW with ⟨_, hsubW⟩
          rcases (hD s).2.2.2.2.1 hsO hsubW with ⟨k', sgn', hsgn', hsubFace⟩
          have hEx_in : E_hat x ∈ E_hat '' {y ∈ ssbcMidWall | y k'.castSucc = sgn' * (3 / 2 : ℝ)} :=
            hsubFace ⟨w, hws, hEq⟩
          rcases hEx_in with ⟨y, hy, hEy⟩
          have hyx : y = x := hInj_Ehat (hMidWallSubPlug hy.1) hx_plug hEy
          subst hyx
          have hk'_cases : k' = 0 ∨ k' = 1 := by fin_cases k' <;> simp
          rcases hk'_cases with rfl | rfl
          · exfalso
            have hx0_eq : x 0 = sgn' * (3 / 2 : ℝ) := hy.2
            have hAbsSgn' : |sgn'| = 1 := by rcases hsgn' with rfl | rfl <;> norm_num
            have hx0_abs : |x 0| = 3 / 2 := by rw [hx0_eq, abs_mul, hAbsSgn']; norm_num
            linarith
          · have hx1_eq : sgn * (3 / 2 : ℝ) = sgn' * (3 / 2 : ℝ) :=
              hx_W.2.symm.trans hy.2
            have hsgn_eq : sgn' = sgn := by linarith
            subst hsgn_eq
            have hsTf : s ∈ T_f := (hTf_iff s).mpr ⟨hsW, hsubFace⟩
            exact ⟨w, Set.mem_iUnion₂.mpr ⟨s, hsTf, hws⟩, hEq⟩
      · intro s hs
        rcases (hMem_wall s).mp ((hTf_iff s).mp hs).1 with ⟨hsO, hsubW⟩
        exact (hD s).2.2.2.2.2.2 hsO hsubW

  
  have hSeamSet_eq : X_rem ∩ E_hat '' ssbcMidWall =
      X_rem ∩ (E_hat '' ssbcLidPos ∪ E_hat '' ssbcLidNeg) := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_union]
    refine and_congr_right fun hw_rem => ?_
    constructor
    · rintro ⟨x, hx_mid, rfl⟩
      have hge := ((hPlug_Xrem x (hMidWallSubPlug hx_mid)).mp hw_rem).2
      have hz_abs : |x 2| = 1 / 2 := le_antisymm hx_mid.2 hge
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp hz_abs with hpos | hneg
      · exact Or.inl ⟨x, ⟨le_of_eq hx_mid.1, hpos⟩, rfl⟩
      · exact Or.inr ⟨x, ⟨le_of_eq hx_mid.1, hneg⟩, rfl⟩
    · rintro (⟨x, hx_pos, rfl⟩ | ⟨x, hx_neg, rfl⟩)
      · have hmax := ((hPlug_Xrem x (hLidPosSubPlug hx_pos)).mp hw_rem).1
        exact ⟨x, ⟨hmax, by rw [hx_pos.2]; norm_num⟩, rfl⟩
      · have hmax := ((hPlug_Xrem x (hLidNegSubPlug hx_neg)).mp hw_rem).1
        exact ⟨x, ⟨hmax, by rw [hx_neg.2]; norm_num⟩, rfl⟩

  have hPullVert : ∀ {T_sub : Finset (Finset (Fin n'))} {v : Fin n'},
      (∀ s ∈ T_sub, zhSimplexCarrier n' s ⊆ C') →
      Pi.single v (1 : ℝ) ∈ C' →
      π' (Pi.single v 1) ∈ π' '' ssbcComplexCarrier n' T_sub →
      v ∈ ssbcComplexVerts T_sub := by
    intro T_sub v hSubC hvC hMem
    rcases hMem with ⟨w, hw, hEq⟩
    rcases Set.mem_iUnion₂.mp hw with ⟨s, hs, hws⟩
    have hwC : w ∈ C' := hSubC s hs hws
    have hSingEq : Pi.single v (1 : ℝ) = w := hInj_π' hvC hwC hEq.symm
    have hvs : v ∈ s := by
      by_contra hnot
      have h0 := hws.2.2 v hnot
      rw [← hSingEq] at h0
      simp at h0
    exact Finset.mem_biUnion.mpr ⟨s, hs, hvs⟩

  have hVert_seam : ssbcComplexVerts T_rem ∩ ssbcComplexVerts T_wall =
      ssbcComplexVerts T_rem ∩ ssbcComplexVerts T_lid := by
    ext v
    simp only [Finset.mem_inter]
    refine and_congr_right fun hv_rem => ?_
    rcases Finset.mem_biUnion.mp hv_rem with ⟨sR, hsR, hvsR⟩
    rcases (hMem_rem sR).mp hsR with ⟨hsRO, hsubR⟩
    have hvC : Pi.single v (1 : ℝ) ∈ C' := hOrig_in_C' sR hsRO (hSingleMemSimp hvsR)
    have hπv_rem : π' (Pi.single v 1) ∈ X_rem :=
      hsubR ⟨Pi.single v 1, hSingleMemSimp hvsR, rfl⟩
    have hWallSubC : ∀ s ∈ T_wall, zhSimplexCarrier n' s ⊆ C' :=
      fun s hs => hOrig_in_C' s ((hMem_wall s).mp hs).1
    have hLidSubC : ∀ s ∈ T_lid, zhSimplexCarrier n' s ⊆ C' := by
      intro s hs
      simp only [T_lid, Finset.mem_union, hMem_lpos, hMem_lneg] at hs
      rcases hs with ⟨hsS, _⟩ | ⟨hsS, _⟩ <;> exact hSurg_in_C' s hsS
    constructor
    · intro hv_wall
      have hπv_wall : π' (Pi.single v 1) ∈ E_hat '' ssbcMidWall := by
        rw [← hWall_spec.1]; exact ⟨Pi.single v 1, hVertMemCarr hv_wall, rfl⟩
      have hInLidImg : π' (Pi.single v 1) ∈ π' '' ssbcComplexCarrier n' T_lid := by
        rw [hImg_lid]
        exact ((Set.ext_iff.mp hSeamSet_eq _).mp ⟨hπv_rem, hπv_wall⟩).2
      exact hPullVert hLidSubC hvC hInLidImg
    · intro hv_lid
      have hπv_lid : π' (Pi.single v 1) ∈ E_hat '' ssbcLidPos ∪ E_hat '' ssbcLidNeg := by
        rw [← hImg_lid]; exact ⟨Pi.single v 1, hVertMemCarr hv_lid, rfl⟩
      have hInWallImg : π' (Pi.single v 1) ∈ π' '' ssbcComplexCarrier n' T_wall := by
        rw [hWall_spec.1]
        exact ((Set.ext_iff.mp hSeamSet_eq _).mpr ⟨hπv_rem, hπv_lid⟩).2
      exact hPullVert hWallSubC hvC hInWallImg

  
  have hDiff := hSeamDiff n' T_orig T_surg T_rem T_wall T_lid
    hOrig_part hDisj_rw hSurg_part hDisj_rl hDeg_orig hDeg_surg hVert_seam
  rw [hEuler_surg, hEuler_orig, hEuler_lid, hWall_spec.2] at hDiff
  linarith


theorem ssbc_punctured_lid_sphere_pinch_refute : PECSPunctured2SphereContractibleProp →
    ∀ (n_N : ℕ)
      (S_a : Set (Fin n_N → ℝ))
      (E_hat : R3 → (Fin n_N → ℝ))
      (z_sgn : ℝ)
      (S₀ : PBTCCombSurf2)
      (Φ₀ : (Fin S₀.n → ℝ) →ₗ[ℝ] (Fin n_N → ℝ)),
      z_sgn ∈ ({(-1 : ℝ), 1} : Set ℝ) →
      ContinuousOn E_hat ssbcPlugBox →
      Set.InjOn E_hat ssbcPlugBox →
      (∀ x ∈ ssbcPlugBox, max (|x 0|) (|x 1|) = 3 / 2 → E_hat x ∈ S_a) →
      (∀ w ∈ S_a ∩ E_hat '' ssbcPlugBox,
        ∃ x ∈ ssbcPlugBox, max (|x 0|) (|x 1|) = 3 / 2 ∧ E_hat x = w) →
      ¬ IsZHNullhomotopicLoopIn S_a
          (fun t => E_hat (BraidClosure.mkR3
            ((3 / 2 : ℝ) * zhSqRim t 0) ((3 / 2 : ℝ) * zhSqRim t 1) (z_sgn * (1 / 2 : ℝ)))) →
      Set.InjOn Φ₀ S₀.carrier →
      E_hat '' ssbcLidSet z_sgn ⊆ Φ₀ '' S₀.carrier →
      (let X_rem := S_a \ E_hat '' {x ∈ ssbcPlugBox | |x 2| < 1 / 2}
       ∀ f ∈ S₀.tris,
         Φ₀ '' zhSimplexCarrier S₀.n (pbtcTriFinset f) ⊆ X_rem ∨
         (Φ₀ '' zhSimplexCarrier S₀.n (pbtcTriFinset f) ⊆ E_hat '' ssbcLidSet z_sgn ∧
          ∀ x₁ ∈ ssbcPlugBox, ∀ x₂ ∈ ssbcPlugBox,
            E_hat x₁ ∈ Φ₀ '' zhSimplexCarrier S₀.n (pbtcTriFinset f) →
            E_hat x₂ ∈ Φ₀ '' zhSimplexCarrier S₀.n (pbtcTriFinset f) →
            ∀ α ∈ Set.Icc (0 : ℝ) 1,
              E_hat ((1 - α) • x₁ + α • x₂) = (1 - α) • E_hat x₁ + α • E_hat x₂)) →
      ¬ IsPBTCComb2Sphere S₀ :=
by
  classical
  intro hSphereContr n_N S_a E_hat z_sgn S₀ Φ₀
    hz hCont_Ehat hInj_Ehat hWall_fwd hWall_conv hNotNull hInj_Φ₀ hLid_sub hTriDich hSph
  have hz_abs : |z_sgn * (1 / 2 : ℝ)| = 1 / 2 := by
    rcases Set.mem_insert_iff.mp hz with rfl | hz1
    · norm_num
    · rw [Set.mem_singleton_iff.mp hz1]; norm_num
  have hCoord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hContMk : ∀ {α : Type} [TopologicalSpace α] (f₀ f₁ f₂ : α → ℝ),
      Continuous f₀ → Continuous f₁ → Continuous f₂ →
      Continuous (fun a => BraidClosure.mkR3 (f₀ a) (f₁ a) (f₂ a)) := by
    intro α _ f₀ f₁ f₂ hf₀ hf₁ hf₂
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · simpa [BraidClosure.mkR3] using hf₀
    · simpa [BraidClosure.mkR3] using hf₁
    · simpa [BraidClosure.mkR3] using hf₂

  let L : Set R3 := ssbcLidSet z_sgn
  let B_L : Set R3 := {x ∈ L | max (|x 0|) (|x 1|) = 3 / 2}
  have hLid_plug : L ⊆ ssbcPlugBox := by
    rintro x ⟨hxy, hx2⟩
    refine ⟨by linarith, ?_⟩
    rw [hx2, hz_abs]
    norm_num
  have hClosed_L : IsClosed L :=
    (isClosed_le ((hCoord 0).abs.max (hCoord 1).abs) continuous_const).inter
      (isClosed_eq (hCoord 2) continuous_const)
  have hClosed_BL : IsClosed B_L :=
    hClosed_L.inter (isClosed_eq ((hCoord 0).abs.max (hCoord 1).abs) continuous_const)
  have hComp_L : IsCompact L := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 3) hClosed_L ?_
    rintro x ⟨hxy, hx2⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hx0 : |x 0| ≤ 3 / 2 := le_trans (le_max_left _ _) hxy
    have hx1 : |x 1| ≤ 3 / 2 := le_trans (le_max_right _ _) hxy
    have hx2_abs : |x 2| = 1 / 2 := by rw [hx2, hz_abs]
    have hsq0 : |x 0| ^ 2 ≤ 9 / 4 := by nlinarith [abs_nonneg (x 0)]
    have hsq1 : |x 1| ^ 2 ≤ 9 / 4 := by nlinarith [abs_nonneg (x 1)]
    have hsq2 : |x 2| ^ 2 = 1 / 4 := by rw [hx2_abs]; norm_num
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
    nlinarith [norm_nonneg x]
  have hComp_BL : IsCompact B_L :=
    IsCompact.of_isClosed_subset hComp_L hClosed_BL (Set.sep_subset _ _)
  have hLidConv : ∀ {x y : R3} {α : ℝ}, x ∈ L → y ∈ L → α ∈ Set.Icc (0 : ℝ) 1 →
      (1 - α) • x + α • y ∈ L := by
    rintro x y α ⟨hx_m, hx2⟩ ⟨hy_m, hy2⟩ ⟨hα0, hα1⟩
    have h1α0 : 0 ≤ 1 - α := by linarith
    have hc : ∀ k : Fin 3, |((1 - α) • x + α • y) k| ≤ (1 - α) * |x k| + α * |y k| := by
      intro k
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc |(1 - α) * x k + α * y k|
          ≤ |(1 - α) * x k| + |α * y k| := abs_add_le _ _
        _ = (1 - α) * |x k| + α * |y k| := by
            rw [abs_mul, abs_mul, abs_of_nonneg h1α0, abs_of_nonneg hα0]
    have hx0 : |x 0| ≤ 3 / 2 := le_trans (le_max_left _ _) hx_m
    have hx1 : |x 1| ≤ 3 / 2 := le_trans (le_max_right _ _) hx_m
    have hy0 : |y 0| ≤ 3 / 2 := le_trans (le_max_left _ _) hy_m
    have hy1 : |y 1| ≤ 3 / 2 := le_trans (le_max_right _ _) hy_m
    refine ⟨max_le ?_ ?_, ?_⟩
    · calc |((1 - α) • x + α • y) 0|
          ≤ (1 - α) * |x 0| + α * |y 0| := hc 0
        _ ≤ (1 - α) * (3 / 2) + α * (3 / 2) := by nlinarith
        _ = 3 / 2 := by ring
    · calc |((1 - α) • x + α • y) 1|
          ≤ (1 - α) * |x 1| + α * |y 1| := hc 1
        _ ≤ (1 - α) * (3 / 2) + α * (3 / 2) := by nlinarith
        _ = 3 / 2 := by ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx2, hy2]
      ring

  
  have hRim1 : Continuous (fun t : ℝ =>
      if t ≤ 3 / 4 then BraidClosure.mkR3 (-1) (5 - 8 * t) 0
      else BraidClosure.mkR3 (-7 + 8 * t) (-1) 0) := by
    refine continuous_if_le continuous_id continuous_const
      (hContMk _ _ _ (by fun_prop) (by fun_prop) (by fun_prop)).continuousOn
      (hContMk _ _ _ (by fun_prop) (by fun_prop) (by fun_prop)).continuousOn ?_
    intro t ht
    have ht' : t = 3 / 4 := ht
    rw [ht']; ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> norm_num
  have hRim2 : Continuous (fun t : ℝ =>
      if t ≤ 1 / 2 then BraidClosure.mkR3 (3 - 8 * t) 1 0
      else if t ≤ 3 / 4 then BraidClosure.mkR3 (-1) (5 - 8 * t) 0
      else BraidClosure.mkR3 (-7 + 8 * t) (-1) 0) := by
    refine continuous_if_le continuous_id continuous_const
      (hContMk _ _ _ (by fun_prop) (by fun_prop) (by fun_prop)).continuousOn
      hRim1.continuousOn ?_
    intro t ht
    have ht' : t = 1 / 2 := ht
    rw [ht']; ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> norm_num
  have hCont_rim : Continuous zhSqRim := by
    unfold zhSqRim
    refine continuous_if_le continuous_id continuous_const
      (hContMk _ _ _ (by fun_prop) (by fun_prop) (by fun_prop)).continuousOn
      hRim2.continuousOn ?_
    intro t ht
    have ht' : t = 1 / 4 := ht
    rw [ht']; ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> norm_num
  have hRim_per : zhSqRim 0 = zhSqRim 1 := by
    ext i; fin_cases i <;> simp [zhSqRim, BraidClosure.mkR3] <;> norm_num
  have hRim_max : ∀ t ∈ Set.Icc (0 : ℝ) 1, max (|zhSqRim t 0|) (|zhSqRim t 1|) = 1 := by
    rintro t ⟨ht0, ht1⟩
    unfold zhSqRim
    split_ifs with h14 h12 h34
    · have h0 : BraidClosure.mkR3 1 (-1 + 8 * t) 0 0 = 1 := by simp [BraidClosure.mkR3]
      have h1' : BraidClosure.mkR3 1 (-1 + 8 * t) 0 1 = -1 + 8 * t := by simp [BraidClosure.mkR3]
      rw [h0, h1', abs_one]
      exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
    · have h0 : BraidClosure.mkR3 (3 - 8 * t) 1 0 0 = 3 - 8 * t := by simp [BraidClosure.mkR3]
      have h1' : BraidClosure.mkR3 (3 - 8 * t) 1 0 1 = 1 := by simp [BraidClosure.mkR3]
      rw [h0, h1', abs_one]
      exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)
    · have h0 : BraidClosure.mkR3 (-1) (5 - 8 * t) 0 0 = -1 := by simp [BraidClosure.mkR3]
      have h1' : BraidClosure.mkR3 (-1) (5 - 8 * t) 0 1 = 5 - 8 * t := by simp [BraidClosure.mkR3]
      rw [h0, h1', abs_neg, abs_one]
      exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
    · have h0 : BraidClosure.mkR3 (-7 + 8 * t) (-1) 0 0 = -7 + 8 * t := by simp [BraidClosure.mkR3]
      have h1' : BraidClosure.mkR3 (-7 + 8 * t) (-1) 0 1 = -1 := by simp [BraidClosure.mkR3]
      rw [h0, h1', abs_neg, abs_one]
      exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)

  let x_rim : ℝ → R3 := fun t =>
    BraidClosure.mkR3 ((3 / 2 : ℝ) * zhSqRim t 0) ((3 / 2 : ℝ) * zhSqRim t 1) (z_sgn * (1 / 2 : ℝ))
  let γ_lid : ℝ → (Fin n_N → ℝ) := fun t => E_hat (x_rim t)
  have hCont_xrim : Continuous x_rim :=
    hContMk _ _ _
      (continuous_const.mul ((hCoord 0).comp hCont_rim))
      (continuous_const.mul ((hCoord 1).comp hCont_rim))
      continuous_const
  have hxrim_per : x_rim 0 = x_rim 1 := by
    dsimp [x_rim]; rw [hRim_per]
  have hxrim_BL : ∀ t ∈ Set.Icc (0 : ℝ) 1, x_rim t ∈ B_L := by
    intro t ht
    have hx0 : (x_rim t) 0 = (3 / 2 : ℝ) * zhSqRim t 0 := by simp [x_rim, BraidClosure.mkR3]
    have hx1 : (x_rim t) 1 = (3 / 2 : ℝ) * zhSqRim t 1 := by simp [x_rim, BraidClosure.mkR3]
    have hx2 : (x_rim t) 2 = z_sgn * (1 / 2 : ℝ) := by simp [x_rim, BraidClosure.mkR3]
    have hm : max (|(x_rim t) 0|) (|(x_rim t) 1|) = 3 / 2 := by
      rw [hx0, hx1, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2),
        ← mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3 / 2), hRim_max t ht, mul_one]
    exact ⟨⟨le_of_eq hm, hx2⟩, hm⟩

  
  have hCont_Φ₀ : Continuous Φ₀ := Φ₀.continuous_of_finiteDimensional
  have hSingleMem : ∀ {s : Finset (Fin S₀.n)} {v : Fin S₀.n},
      v ∈ s → Pi.single v (1 : ℝ) ∈ zhSimplexCarrier S₀.n s := by
    intro s v hv
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · simp only [Pi.single_apply]; split_ifs <;> norm_num
    · simp [Pi.single_apply]
    · have hne : i ≠ v := fun h => hi (h ▸ hv)
      simp [hne]
  have hSimpConv : ∀ {s : Finset (Fin S₀.n)} {u w : Fin S₀.n → ℝ} {α : ℝ},
      u ∈ zhSimplexCarrier S₀.n s → w ∈ zhSimplexCarrier S₀.n s → α ∈ Set.Icc (0 : ℝ) 1 →
      (1 - α) • u + α • w ∈ zhSimplexCarrier S₀.n s := by
    rintro s u w α ⟨hu0, hu1, hus⟩ ⟨hw0, hw1, hws⟩ ⟨hα0, hα1⟩
    have h1α0 : 0 ≤ 1 - α := by linarith
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [hu0 i, hw0 i]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hu1, hw1]
      ring
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hus i hi, hws i hi]
      ring
  have hCompSimp : ∀ s : Finset (Fin S₀.n), IsCompact (zhSimplexCarrier S₀.n s) := by
    intro s
    have hClosed : IsClosed (zhSimplexCarrier S₀.n s) := by
      have h1 : IsClosed {w : Fin S₀.n → ℝ | ∀ i : Fin S₀.n, 0 ≤ w i} := by
        have hEq : {w : Fin S₀.n → ℝ | ∀ i : Fin S₀.n, 0 ≤ w i} =
            ⋂ i : Fin S₀.n, {w : Fin S₀.n → ℝ | 0 ≤ w i} := by ext w; simp
        rw [hEq]
        exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
      have h2 : IsClosed {w : Fin S₀.n → ℝ | ∑ i : Fin S₀.n, w i = 1} :=
        isClosed_eq (by fun_prop) continuous_const
      have h3 : IsClosed {w : Fin S₀.n → ℝ | ∀ i : Fin S₀.n, i ∉ s → w i = 0} := by
        have hEq : {w : Fin S₀.n → ℝ | ∀ i : Fin S₀.n, i ∉ s → w i = 0} =
            ⋂ i : Fin S₀.n, {w : Fin S₀.n → ℝ | i ∉ s → w i = 0} := by ext w; simp
        rw [hEq]
        refine isClosed_iInter fun i => ?_
        by_cases hi : i ∈ s
        · have hU : {w : Fin S₀.n → ℝ | i ∉ s → w i = 0} = Set.univ := by ext w; simp [hi]
          rw [hU]; exact isClosed_univ
        · have hZ : {w : Fin S₀.n → ℝ | i ∉ s → w i = 0} = {w : Fin S₀.n → ℝ | w i = 0} := by
            ext w; simp [hi]
          rw [hZ]; exact isClosed_eq (continuous_apply i) continuous_const
      exact h1.inter (h2.inter h3)
    refine IsCompact.of_isClosed_subset
      (isCompact_univ_pi fun _ : Fin S₀.n => isCompact_Icc (a := (0 : ℝ)) (b := 1)) hClosed ?_
    rintro w ⟨hw0, hw1, _⟩ i _
    exact ⟨hw0 i, hw1 ▸ Finset.single_le_sum (fun j _ => hw0 j) (Finset.mem_univ i)⟩
  have hComp_CS : IsCompact S₀.carrier := by
    have hEq : S₀.carrier = ⋃ f ∈ S₀.tris.toFinset, zhSimplexCarrier S₀.n (pbtcTriFinset f) := by
      ext w; simp [PBTCCombSurf2.carrier]
    rw [hEq]
    exact S₀.tris.toFinset.finite_toSet.isCompact_biUnion fun f _ => hCompSimp (pbtcTriFinset f)

  let X_rem : Set (Fin n_N → ℝ) := S_a \ E_hat '' {x ∈ ssbcPlugBox | |x 2| < 1 / 2}
  let K₁ : Set (Fin n_N → ℝ) := (Φ₀ '' S₀.carrier) ∩ X_rem
  let K₂ : Set (Fin n_N → ℝ) := E_hat '' L
  have hSeam : X_rem ∩ K₂ = E_hat '' B_L := by
    ext w
    constructor
    · rintro ⟨⟨hw_Sa, _⟩, ⟨x, hx_L, rfl⟩⟩
      have hx_plug : x ∈ ssbcPlugBox := hLid_plug hx_L
      rcases hWall_conv (E_hat x) ⟨hw_Sa, ⟨x, hx_plug, rfl⟩⟩ with ⟨y, hy_plug, hy_max, hy_eq⟩
      have hyx : y = x := hInj_Ehat hy_plug hx_plug hy_eq
      subst hyx
      exact ⟨y, ⟨hx_L, hy_max⟩, rfl⟩
    · rintro ⟨x, ⟨hx_L, hx_max⟩, rfl⟩
      have hx_plug : x ∈ ssbcPlugBox := hLid_plug hx_L
      refine ⟨⟨hWall_fwd x hx_plug hx_max, ?_⟩, ⟨x, hx_L, rfl⟩⟩
      rintro ⟨y, ⟨hy_plug, hy2⟩, hy_eq⟩
      have hyx : y = x := hInj_Ehat hy_plug hx_plug hy_eq
      subst hyx
      have hx2_abs : |y 2| = 1 / 2 := by rw [hx_L.2, hz_abs]
      linarith
  have hCover : Φ₀ '' S₀.carrier ⊆ K₁ ∪ K₂ := by
    rintro _ ⟨u, ⟨f, hf, hu_f⟩, rfl⟩
    rcases hTriDich f hf with hRem | ⟨hLid, _⟩
    · exact Or.inl ⟨⟨u, ⟨f, hf, hu_f⟩, rfl⟩, hRem ⟨u, hu_f, rfl⟩⟩
    · exact Or.inr (hLid ⟨u, hu_f, rfl⟩)
  have hClosed_K2 : IsClosed K₂ :=
    (hComp_L.image_of_continuousOn (hCont_Ehat.mono hLid_plug)).isClosed
  have hClosed_K1 : IsClosed K₁ := by
    let T_rem : Finset (Fin S₀.n × Fin S₀.n × Fin S₀.n) :=
      S₀.tris.toFinset.filter (fun f => Φ₀ '' zhSimplexCarrier S₀.n (pbtcTriFinset f) ⊆ X_rem)
    have hK1_eq : K₁ =
        (⋃ f ∈ T_rem, Φ₀ '' zhSimplexCarrier S₀.n (pbtcTriFinset f)) ∪ E_hat '' B_L := by
      ext w
      constructor
      · rintro ⟨⟨u, ⟨f, hf, hu_f⟩, rfl⟩, hw_rem⟩
        by_cases hSub : Φ₀ '' zhSimplexCarrier S₀.n (pbtcTriFinset f) ⊆ X_rem
        · left
          refine Set.mem_iUnion₂.mpr ⟨f, ?_, ⟨u, hu_f, rfl⟩⟩
          exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hf, hSub⟩
        · right
          rcases hTriDich f hf with hRem | ⟨hLid, _⟩
          · exact False.elim (hSub hRem)
          · rw [← hSeam]
            exact ⟨hw_rem, hLid ⟨u, hu_f, rfl⟩⟩
      · rintro (hw_T | hw_B)
        · rcases Set.mem_iUnion₂.mp hw_T with ⟨f, hf_T, ⟨u, hu_f, rfl⟩⟩
          rcases Finset.mem_filter.mp hf_T with ⟨hf_mem, hSub⟩
          exact ⟨⟨u, ⟨f, List.mem_toFinset.mp hf_mem, hu_f⟩, rfl⟩, hSub ⟨u, hu_f, rfl⟩⟩
        · have hw_seam : w ∈ X_rem ∩ K₂ := by rwa [hSeam]
          exact ⟨hLid_sub hw_seam.2, hw_seam.1⟩
    rw [hK1_eq]
    have hComp1 : IsCompact (⋃ f ∈ T_rem, Φ₀ '' zhSimplexCarrier S₀.n (pbtcTriFinset f)) :=
      T_rem.finite_toSet.isCompact_biUnion fun f _ => (hCompSimp (pbtcTriFinset f)).image hCont_Φ₀
    have hComp2 : IsCompact (E_hat '' B_L) :=
      hComp_BL.image_of_continuousOn (hCont_Ehat.mono ((Set.sep_subset _ _).trans hLid_plug))
    exact (hComp1.union hComp2).isClosed

  
  let x_c : R3 := BraidClosure.mkR3 0 0 (z_sgn * (1 / 2 : ℝ))
  have hxc_L : x_c ∈ L := by
    refine ⟨?_, by simp [x_c, BraidClosure.mkR3]⟩
    have h0 : x_c 0 = 0 := by simp [x_c, BraidClosure.mkR3]
    have h1 : x_c 1 = 0 := by simp [x_c, BraidClosure.mkR3]
    rw [h0, h1]; norm_num
  have hxc_not_rem : E_hat x_c ∉ X_rem := by
    intro hmem
    have hBL : E_hat x_c ∈ E_hat '' B_L := by
      rw [← hSeam]
      exact ⟨hmem, ⟨x_c, hxc_L, rfl⟩⟩
    rcases hBL with ⟨y, ⟨hy_L, hy_max⟩, hy_eq⟩
    have hyx : y = x_c := hInj_Ehat (hLid_plug hy_L) (hLid_plug hxc_L) hy_eq
    subst hyx
    have h0 : x_c 0 = 0 := by simp [x_c, BraidClosure.mkR3]
    have h1 : x_c 1 = 0 := by simp [x_c, BraidClosure.mkR3]
    rw [h0, h1] at hy_max
    norm_num at hy_max
  rcases hLid_sub ⟨x_c, hxc_L, rfl⟩ with ⟨u_c, ⟨f₀, hf₀, huc_f0⟩, huc_eq⟩
  have hLidBranch_f0 :
      Φ₀ '' zhSimplexCarrier S₀.n (pbtcTriFinset f₀) ⊆ E_hat '' L ∧
      ∀ x₁ ∈ ssbcPlugBox, ∀ x₂ ∈ ssbcPlugBox,
        E_hat x₁ ∈ Φ₀ '' zhSimplexCarrier S₀.n (pbtcTriFinset f₀) →
        E_hat x₂ ∈ Φ₀ '' zhSimplexCarrier S₀.n (pbtcTriFinset f₀) →
        ∀ α ∈ Set.Icc (0 : ℝ) 1,
          E_hat ((1 - α) • x₁ + α • x₂) = (1 - α) • E_hat x₁ + α • E_hat x₂ := by
    rcases hTriDich f₀ hf₀ with hRem | hLidB
    · exfalso
      exact hxc_not_rem (hRem ⟨u_c, huc_f0, huc_eq⟩)
    · exact hLidB
  rcases hLidBranch_f0 with ⟨hSub_f0, hAff_f0⟩

  have hCard_f0 : (pbtcTriFinset f₀).card = 3 := hSph.1.2.2.1 f₀ hf₀
  have hv01 : f₀.1 ≠ f₀.2.1 := by
    intro h
    have hEq : pbtcTriFinset f₀ = {f₀.2.1, f₀.2.2} := by ext u; simp [pbtcTriFinset, h]
    have hle : (pbtcTriFinset f₀).card ≤ 2 := hEq ▸ Finset.card_le_two
    omega
  have hv12 : f₀.2.1 ≠ f₀.2.2 := by
    intro h
    have hEq : pbtcTriFinset f₀ = {f₀.1, f₀.2.2} := by ext u; simp [pbtcTriFinset, h]
    have hle : (pbtcTriFinset f₀).card ≤ 2 := hEq ▸ Finset.card_le_two
    omega
  have hv02 : f₀.1 ≠ f₀.2.2 := by
    intro h
    have hEq : pbtcTriFinset f₀ = {f₀.2.1, f₀.2.2} := by
      ext u; simp [pbtcTriFinset, h]
    have hle : (pbtcTriFinset f₀).card ≤ 2 := hEq ▸ Finset.card_le_two
    omega
  let v_of : Fin 3 → Fin S₀.n := fun r =>
    if r = 0 then f₀.1 else if r = 1 then f₀.2.1 else f₀.2.2
  have hv_mem : ∀ r : Fin 3, v_of r ∈ pbtcTriFinset f₀ := by
    intro r; fin_cases r <;> simp [v_of, pbtcTriFinset]
  have hInj_v : Function.Injective v_of := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [v_of] at hij
    · rfl
    · exact False.elim (hv01 hij)
    · exact False.elim (hv02 hij)
    · exact False.elim (hv01 hij.symm)
    · rfl
    · exact False.elim (hv12 hij)
    · exact False.elim (hv02 hij.symm)
    · exact False.elim (hv12 hij.symm)
    · rfl

  rcases hSub_f0 ⟨Pi.single f₀.1 (1 : ℝ), hSingleMem (by simp [pbtcTriFinset]), rfl⟩ with
    ⟨x₀, hx₀_L, hx₀_eq⟩
  rcases hSub_f0 ⟨Pi.single f₀.2.1 (1 : ℝ), hSingleMem (by simp [pbtcTriFinset]), rfl⟩ with
    ⟨x₁, hx₁_L, hx₁_eq⟩
  rcases hSub_f0 ⟨Pi.single f₀.2.2 (1 : ℝ), hSingleMem (by simp [pbtcTriFinset]), rfl⟩ with
    ⟨x₂, hx₂_L, hx₂_eq⟩
  let x_v : Fin 3 → R3 := fun r => if r = 0 then x₀ else if r = 1 then x₁ else x₂
  have hx_L : ∀ r : Fin 3, x_v r ∈ L := by
    intro r; fin_cases r
    · exact hx₀_L
    · exact hx₁_L
    · exact hx₂_L
  have hEx : ∀ r : Fin 3, E_hat (x_v r) = Φ₀ (Pi.single (v_of r) (1 : ℝ)) := by
    intro r; fin_cases r
    · exact hx₀_eq
    · exact hx₁_eq
    · exact hx₂_eq

  let u_12 : Fin S₀.n → ℝ :=
    (1 - (1 / 2 : ℝ)) • Pi.single f₀.2.1 (1 : ℝ) + (1 / 2 : ℝ) • Pi.single f₀.2.2 (1 : ℝ)
  have hu12_f0 : u_12 ∈ zhSimplexCarrier S₀.n (pbtcTriFinset f₀) :=
    hSimpConv (hSingleMem (by simp [pbtcTriFinset]))
      (hSingleMem (by simp [pbtcTriFinset])) ⟨by norm_num, by norm_num⟩
  let b₀ : Fin S₀.n → ℝ := pecsTriBary S₀.n f₀
  have hb₀_decomp : b₀ = (1 - (2 / 3 : ℝ)) • Pi.single f₀.1 (1 : ℝ) + (2 / 3 : ℝ) • u_12 := by
    ext i
    simp only [b₀, pecsTriBary, u_12, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hb₀_f0 : b₀ ∈ zhSimplexCarrier S₀.n (pbtcTriFinset f₀) := by
    rw [hb₀_decomp]
    exact hSimpConv (hSingleMem (by simp [pbtcTriFinset])) hu12_f0 ⟨by norm_num, by norm_num⟩
  have hb₀_CS : b₀ ∈ S₀.carrier := ⟨f₀, hf₀, hb₀_f0⟩

  let m_12 : R3 := (1 - (1 / 2 : ℝ)) • x₁ + (1 / 2 : ℝ) • x₂
  let q₀ : R3 := (1 - (2 / 3 : ℝ)) • x₀ + (2 / 3 : ℝ) • m_12
  have hm12_L : m_12 ∈ L := hLidConv hx₁_L hx₂_L ⟨by norm_num, by norm_num⟩
  have hq₀_L : q₀ ∈ L := hLidConv hx₀_L hm12_L ⟨by norm_num, by norm_num⟩
  have hEm12 : E_hat m_12 = Φ₀ u_12 := by
    calc E_hat m_12
        = (1 - (1 / 2 : ℝ)) • E_hat x₁ + (1 / 2 : ℝ) • E_hat x₂ :=
          hAff_f0 x₁ (hLid_plug hx₁_L) x₂ (hLid_plug hx₂_L)
            ⟨Pi.single f₀.2.1 1, hSingleMem (by simp [pbtcTriFinset]), hx₁_eq.symm⟩
            ⟨Pi.single f₀.2.2 1, hSingleMem (by simp [pbtcTriFinset]), hx₂_eq.symm⟩
            (1 / 2) ⟨by norm_num, by norm_num⟩
      _ = Φ₀ u_12 := by
          rw [hx₁_eq, hx₂_eq]
          simp [u_12, map_add, map_smul]
  have hEq₀ : E_hat q₀ = Φ₀ b₀ := by
    calc E_hat q₀
        = (1 - (2 / 3 : ℝ)) • E_hat x₀ + (2 / 3 : ℝ) • E_hat m_12 :=
          hAff_f0 x₀ (hLid_plug hx₀_L) m_12 (hLid_plug hm12_L)
            ⟨Pi.single f₀.1 1, hSingleMem (by simp [pbtcTriFinset]), hx₀_eq.symm⟩
            ⟨u_12, hu12_f0, hEm12.symm⟩
            (2 / 3) ⟨by norm_num, by norm_num⟩
      _ = Φ₀ b₀ := by
          rw [hx₀_eq, hEm12, hb₀_decomp]
          simp [map_add, map_smul]

  have hq₀_coord : ∀ i : Fin 3, q₀ i = (1 / 3 : ℝ) * (x₀ i + x₁ i + x₂ i) := by
    intro i
    dsimp [q₀, m_12]
    ring
  have hOrder3 : ∀ t : Fin 3 → ℝ,
      ∃ a b c : Fin 3, c ≠ a ∧ c ≠ b ∧ t a ≤ t c ∧ t c ≤ t b := by
    intro t
    rcases le_total (t 0) (t 1) with h01 | h10
    · rcases le_total (t 1) (t 2) with h12 | h21
      · exact ⟨0, 2, 1, by decide, by decide, h01, h12⟩
      · rcases le_total (t 0) (t 2) with h02 | h20
        · exact ⟨0, 1, 2, by decide, by decide, h02, h21⟩
        · exact ⟨2, 1, 0, by decide, by decide, h20, h01⟩
    · rcases le_total (t 0) (t 2) with h02 | h20
      · exact ⟨1, 2, 0, by decide, by decide, h10, h02⟩
      · rcases le_total (t 1) (t 2) with h12 | h21
        · exact ⟨1, 0, 2, by decide, by decide, h12, h20⟩
        · exact ⟨2, 0, 1, by decide, by decide, h21, h10⟩
  have hq₀_int : ∀ k : Fin 3, (k = 0 ∨ k = 1) → |q₀ k| < 3 / 2 := by
    intro k hk
    have hqk_le : |q₀ k| ≤ 3 / 2 := by
      rcases hk with rfl | rfl
      · exact le_trans (le_max_left _ _) hq₀_L.1
      · exact le_trans (le_max_right _ _) hq₀_L.1
    rcases lt_or_eq_of_le hqk_le with hlt | hEq_abs
    · exact hlt
    · exfalso
      have hxk_le : ∀ r : Fin 3, -(3 / 2 : ℝ) ≤ x_v r k ∧ x_v r k ≤ 3 / 2 := by
        intro r
        have habs : |x_v r k| ≤ 3 / 2 := by
          rcases hk with rfl | rfl
          · exact le_trans (le_max_left _ _) (hx_L r).1
          · exact le_trans (le_max_right _ _) (hx_L r).1
        exact abs_le.mp habs
      have hSame_k : x₀ k = x₁ k ∧ x₁ k = x₂ k := by
        have hc0 := hxk_le 0; have hc1 := hxk_le 1; have hc2 := hxk_le 2
        dsimp [x_v] at hc0 hc1 hc2
        have hqk_val := hq₀_coord k
        rcases le_or_gt 0 (q₀ k) with hnonneg | hneg
        · have hqk_pos : q₀ k = 3 / 2 := by rwa [abs_of_nonneg hnonneg] at hEq_abs
          exact ⟨by linarith, by linarith⟩
        · have hqk_neg : q₀ k = -(3 / 2) := by
            have := abs_of_neg hneg; linarith
          exact ⟨by linarith, by linarith⟩
      let k' : Fin 3 := if k = 0 then 1 else 0
      have hSame_other : ∀ i : Fin 3, i ≠ k' → ∀ r s : Fin 3, x_v r i = x_v s i := by
        intro i hi r s
        have h012 : x₀ i = x₁ i ∧ x₁ i = x₂ i := by
          rcases hk with rfl | rfl
          · fin_cases i
            · exact hSame_k
            · exact False.elim (hi rfl)
            · exact ⟨hx₀_L.2.trans hx₁_L.2.symm, hx₁_L.2.trans hx₂_L.2.symm⟩
          · fin_cases i
            · exact False.elim (hi rfl)
            · exact hSame_k
            · exact ⟨hx₀_L.2.trans hx₁_L.2.symm, hx₁_L.2.trans hx₂_L.2.symm⟩
        fin_cases r <;> fin_cases s <;> dsimp [x_v] <;> linarith [h012.1, h012.2]
      rcases hOrder3 (fun r => x_v r k') with ⟨a, b, c, hca, hcb, hta_c, htc_b⟩
      let α : ℝ := if x_v a k' = x_v b k' then 0 else (x_v c k' - x_v a k') / (x_v b k' - x_v a k')
      have hα_mem : α ∈ Set.Icc (0 : ℝ) 1 := by
        dsimp [α]
        split_ifs with heq
        · exact ⟨by norm_num, by norm_num⟩
        · have hpos : 0 < x_v b k' - x_v a k' := by
            have hle : x_v a k' ≤ x_v b k' := le_trans hta_c htc_b
            exact sub_pos.mpr (lt_of_le_of_ne hle heq)
          exact ⟨div_nonneg (by linarith) (le_of_lt hpos), (div_le_one hpos).mpr (by linarith)⟩
      have hComb_x : (1 - α) • x_v a + α • x_v b = x_v c := by
        ext i
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        by_cases hik : i = k'
        · subst hik
          dsimp [α]
          split_ifs with heq
          · linarith
          · have hne : x_v b k' - x_v a k' ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
            field_simp [hne]
            ring
        · rw [hSame_other i hik a c, hSame_other i hik b c]
          ring
      let u_ab : Fin S₀.n → ℝ :=
        (1 - α) • Pi.single (v_of a) (1 : ℝ) + α • Pi.single (v_of b) (1 : ℝ)
      have hu_ab_CS : u_ab ∈ S₀.carrier :=
        ⟨f₀, hf₀, hSimpConv (hSingleMem (hv_mem a)) (hSingleMem (hv_mem b)) hα_mem⟩
      have huc_CS : Pi.single (v_of c) (1 : ℝ) ∈ S₀.carrier :=
        ⟨f₀, hf₀, hSingleMem (hv_mem c)⟩
      have hΦ_eq : Φ₀ (Pi.single (v_of c) (1 : ℝ)) = Φ₀ u_ab := by
        calc Φ₀ (Pi.single (v_of c) (1 : ℝ))
            = E_hat (x_v c) := (hEx c).symm
          _ = E_hat ((1 - α) • x_v a + α • x_v b) := by rw [hComb_x]
          _ = (1 - α) • E_hat (x_v a) + α • E_hat (x_v b) :=
              hAff_f0 (x_v a) (hLid_plug (hx_L a)) (x_v b) (hLid_plug (hx_L b))
                ⟨Pi.single (v_of a) 1, hSingleMem (hv_mem a), (hEx a).symm⟩
                ⟨Pi.single (v_of b) 1, hSingleMem (hv_mem b), (hEx b).symm⟩
                α hα_mem
          _ = Φ₀ u_ab := by
              rw [hEx a, hEx b]
              simp [u_ab, map_add, map_smul]
      have hu_eq : Pi.single (v_of c) (1 : ℝ) = u_ab := hInj_Φ₀ huc_CS hu_ab_CS hΦ_eq
      have hval := congr_fun hu_eq (v_of c)
      have hvca : v_of c ≠ v_of a := fun h => hca (hInj_v h)
      have hvcb : v_of c ≠ v_of b := fun h => hcb (hInj_v h)
      simp [u_ab, hvca, hvcb] at hval
  have hq₀_0 : |q₀ 0| < 3 / 2 := hq₀_int 0 (Or.inl rfl)
  have hq₀_1 : |q₀ 1| < 3 / 2 := hq₀_int 1 (Or.inr rfl)

  
  let g1D : ℝ → ℝ → ℝ → ℝ → ℝ := fun v cp cn t => max ((t - v) / cp) ((v - t) / cn)
  have hg_nonneg : ∀ {v : ℝ}, |v| < 3 / 2 → ∀ t : ℝ,
      0 ≤ g1D v (3 / 2 - v) (3 / 2 + v) t := by
    intro v hv t
    rcases abs_lt.mp hv with ⟨hvn, hvp⟩
    rcases le_total v t with hle | hle
    · exact le_trans (div_nonneg (by linarith) (by linarith)) (le_max_left _ _)
    · exact le_trans (div_nonneg (by linarith) (by linarith)) (le_max_right _ _)
  have hg_zero : ∀ {v : ℝ}, |v| < 3 / 2 → ∀ {t : ℝ},
      g1D v (3 / 2 - v) (3 / 2 + v) t ≤ 0 → t = v := by
    intro v hv t hle
    rcases abs_lt.mp hv with ⟨hvn, hvp⟩
    have h1 : (t - v) / (3 / 2 - v) ≤ 0 := le_trans (le_max_left _ _) hle
    have h2 : (v - t) / (3 / 2 + v) ≤ 0 := le_trans (le_max_right _ _) hle
    have h1' : t - v ≤ 0 := by
      have := (div_le_iff₀ (by linarith : 0 < 3 / 2 - v)).mp h1; linarith
    have h2' : v - t ≤ 0 := by
      have := (div_le_iff₀ (by linarith : 0 < 3 / 2 + v)).mp h2; linarith
    linarith
  have hg_le_one : ∀ {v : ℝ}, |v| < 3 / 2 → ∀ t : ℝ,
      g1D v (3 / 2 - v) (3 / 2 + v) t ≤ 1 ↔ |t| ≤ 3 / 2 := by
    intro v hv t
    rcases abs_lt.mp hv with ⟨hvn, hvp⟩
    dsimp [g1D]
    rw [max_le_iff, div_le_one (by linarith), div_le_one (by linarith), abs_le]
    constructor <;> (intro h; exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩)
  have hg_lt_one : ∀ {v : ℝ}, |v| < 3 / 2 → ∀ t : ℝ,
      g1D v (3 / 2 - v) (3 / 2 + v) t < 1 ↔ |t| < 3 / 2 := by
    intro v hv t
    rcases abs_lt.mp hv with ⟨hvn, hvp⟩
    dsimp [g1D]
    rw [max_lt_iff, div_lt_one (by linarith), div_lt_one (by linarith), abs_lt]
    constructor <;> (intro h; exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩)
  have hg_homog : ∀ (v cp cn c t : ℝ), 0 ≤ c →
      g1D v cp cn (v + c * (t - v)) = c * g1D v cp cn t := by
    intro v cp cn c t hc
    dsimp [g1D]
    rw [mul_max_of_nonneg _ _ hc]
    congr 1 <;> ring

  let μ : R3 → ℝ := fun x =>
    max (g1D (q₀ 0) (3 / 2 - q₀ 0) (3 / 2 + q₀ 0) (x 0))
        (g1D (q₀ 1) (3 / 2 - q₀ 1) (3 / 2 + q₀ 1) (x 1))
  have hCont_μ : Continuous μ := by
    refine Continuous.max ?_ ?_
    · exact (((hCoord 0).sub continuous_const).div_const _).max
        ((continuous_const.sub (hCoord 0)).div_const _)
    · exact (((hCoord 1).sub continuous_const).div_const _).max
        ((continuous_const.sub (hCoord 1)).div_const _)
  have hμ_pos : ∀ x ∈ L \ {q₀}, 0 < μ x := by
    rintro x ⟨hx_L, hx_ne⟩
    have h0 : 0 ≤ μ x := le_trans (hg_nonneg hq₀_0 (x 0)) (le_max_left _ _)
    rcases lt_or_eq_of_le h0 with hpos | hzero
    · exact hpos
    · exfalso
      have hle0 : μ x ≤ 0 := le_of_eq hzero.symm
      have hx0 : x 0 = q₀ 0 := hg_zero hq₀_0 (le_trans (le_max_left _ _) hle0)
      have hx1 : x 1 = q₀ 1 := hg_zero hq₀_1 (le_trans (le_max_right _ _) hle0)
      have hx2 : x 2 = q₀ 2 := hx_L.2.trans hq₀_L.2.symm
      apply hx_ne
      ext i; fin_cases i
      · exact hx0
      · exact hx1
      · exact hx2
  have hμ_eq_one : ∀ y : R3, μ y = 1 ↔ max (|y 0|) (|y 1|) = 3 / 2 := by
    intro y
    have hle : μ y ≤ 1 ↔ max (|y 0|) (|y 1|) ≤ 3 / 2 := by
      change max (g1D (q₀ 0) (3 / 2 - q₀ 0) (3 / 2 + q₀ 0) (y 0))
          (g1D (q₀ 1) (3 / 2 - q₀ 1) (3 / 2 + q₀ 1) (y 1)) ≤ 1 ↔ max (|y 0|) (|y 1|) ≤ 3 / 2
      rw [max_le_iff, hg_le_one hq₀_0, hg_le_one hq₀_1]
      exact max_le_iff.symm
    have hlt : μ y < 1 ↔ max (|y 0|) (|y 1|) < 3 / 2 := by
      change max (g1D (q₀ 0) (3 / 2 - q₀ 0) (3 / 2 + q₀ 0) (y 0))
          (g1D (q₀ 1) (3 / 2 - q₀ 1) (3 / 2 + q₀ 1) (y 1)) < 1 ↔ max (|y 0|) (|y 1|) < 3 / 2
      rw [max_lt_iff, hg_lt_one hq₀_0, hg_lt_one hq₀_1]
      exact max_lt_iff.symm
    constructor
    · intro h1
      have hm_le : max (|y 0|) (|y 1|) ≤ 3 / 2 := hle.mp (le_of_eq h1)
      have hm_nlt : ¬ (max (|y 0|) (|y 1|) < 3 / 2) := fun h => (ne_of_lt (hlt.mpr h)) h1
      linarith
    · intro hm1
      have hμ_le : μ y ≤ 1 := hle.mpr (le_of_eq hm1)
      have hμ_nlt : ¬ (μ y < 1) := fun h => (ne_of_lt (hlt.mp h)) hm1
      linarith
  have hμ_homog : ∀ (c : ℝ) (x : R3), 0 ≤ c → μ (q₀ + c • (x - q₀)) = c * μ x := by
    intro c x hc
    change max (g1D (q₀ 0) (3 / 2 - q₀ 0) (3 / 2 + q₀ 0) (q₀ 0 + c * (x 0 - q₀ 0)))
        (g1D (q₀ 1) (3 / 2 - q₀ 1) (3 / 2 + q₀ 1) (q₀ 1 + c * (x 1 - q₀ 1))) =
      c * max (g1D (q₀ 0) (3 / 2 - q₀ 0) (3 / 2 + q₀ 0) (x 0))
        (g1D (q₀ 1) (3 / 2 - q₀ 1) (3 / 2 + q₀ 1) (x 1))
    rw [hg_homog _ _ _ c (x 0) hc, hg_homog _ _ _ c (x 1) hc, ← mul_max_of_nonneg _ _ hc]

  let r : R3 → R3 := fun x => q₀ + (μ x)⁻¹ • (x - q₀)
  have hCont_r : ContinuousOn r (L \ {q₀}) :=
    continuousOn_const.add
      ((hCont_μ.continuousOn.inv₀ fun x hx => ne_of_gt (hμ_pos x hx)).smul
        (continuous_id.sub continuous_const).continuousOn)
  have hr_BL : ∀ x ∈ L \ {q₀}, r x ∈ B_L := by
    intro x hx
    have hpos : 0 < μ x := hμ_pos x hx
    have hμ_rx : μ (r x) = 1 := by
      dsimp [r]
      rw [hμ_homog (μ x)⁻¹ x (inv_nonneg.mpr (le_of_lt hpos)), inv_mul_cancel₀ (ne_of_gt hpos)]
    have hm : max (|(r x) 0|) (|(r x) 1|) = 3 / 2 := (hμ_eq_one (r x)).mp hμ_rx
    have hr2 : (r x) 2 = z_sgn * (1 / 2 : ℝ) := by
      dsimp [r]
      simp only [hx.1.2, hq₀_L.2, sub_self, mul_zero, add_zero]
    exact ⟨⟨le_of_eq hm, hr2⟩, hm⟩
  have hr_fix : ∀ x ∈ B_L, r x = x := by
    rintro x ⟨_, hx_max⟩
    have hμ1 : μ x = 1 := (hμ_eq_one x).mpr hx_max
    dsimp [r]
    rw [hμ1, inv_one, one_smul, add_sub_cancel]

  
  let C_img : Set (Fin n_N → ℝ) := Φ₀ '' S₀.carrier
  have : CompactSpace ↥S₀.carrier := isCompact_iff_compactSpace.mp hComp_CS
  let g_Φ : ↥S₀.carrier → ↥C_img := fun u => ⟨Φ₀ u.1, ⟨u.1, u.2, rfl⟩⟩
  have hBij_Φ : Function.Bijective g_Φ := by
    refine ⟨fun u v huv => Subtype.ext (hInj_Φ₀ u.2 v.2 (Subtype.ext_iff.mp huv)), ?_⟩
    rintro ⟨w, u, hu, rfl⟩
    exact ⟨⟨u, hu⟩, rfl⟩
  have hCont_gΦ : Continuous g_Φ := (hCont_Φ₀.comp continuous_subtype_val).subtype_mk _
  let e_Φ : ↥S₀.carrier ≃ ↥C_img := Equiv.ofBijective g_Φ hBij_Φ
  have hCont_eΦ_symm : Continuous e_Φ.symm :=
    (show Continuous ⇑e_Φ from hCont_gΦ).continuous_symm_of_equiv_compact_to_t2

  have : CompactSpace ↥L := isCompact_iff_compactSpace.mp hComp_L
  let g_L : ↥L → ↥K₂ := fun x => ⟨E_hat x.1, ⟨x.1, x.2, rfl⟩⟩
  have hBij_L : Function.Bijective g_L := by
    refine ⟨fun x y hxy =>
      Subtype.ext (hInj_Ehat (hLid_plug x.2) (hLid_plug y.2) (Subtype.ext_iff.mp hxy)), ?_⟩
    rintro ⟨w, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have hCont_gL : Continuous g_L :=
    ((hCont_Ehat.mono hLid_plug).comp_continuous continuous_subtype_val (fun x => x.2)).subtype_mk _
  let e_L : ↥L ≃ ↥K₂ := Equiv.ofBijective g_L hBij_L
  have hCont_eL_symm : Continuous e_L.symm :=
    (show Continuous ⇑e_L from hCont_gL).continuous_symm_of_equiv_compact_to_t2

  let cl : ℝ → ℝ := fun t => max 0 (min 1 t)
  have hCont_cl : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
  have hcl_mem : ∀ t : ℝ, cl t ∈ Set.Icc (0 : ℝ) 1 :=
    fun t => ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hcl_id : ∀ t ∈ Set.Icc (0 : ℝ) 1, cl t = t := by
    rintro t ⟨ht0, ht1⟩
    dsimp [cl]
    rw [min_eq_right ht1, max_eq_right ht0]
  let γ_sub : ℝ → ↥C_img := fun t =>
    ⟨γ_lid (cl t), hLid_sub ⟨x_rim (cl t), (hxrim_BL (cl t) (hcl_mem t)).1, rfl⟩⟩
  have hCont_γsub : Continuous γ_sub :=
    (hCont_Ehat.comp_continuous (hCont_xrim.comp hCont_cl)
      (fun t => hLid_plug (hxrim_BL (cl t) (hcl_mem t)).1)).subtype_mk _
  let α₀ : ℝ → (Fin S₀.n → ℝ) := fun t => (e_Φ.symm (γ_sub t)).1
  have hCont_α₀ : Continuous α₀ := continuous_subtype_val.comp (hCont_eΦ_symm.comp hCont_γsub)
  have hα₀_per : α₀ 0 = α₀ 1 := by
    have h01 : γ_sub 0 = γ_sub 1 := by
      apply Subtype.ext
      dsimp [γ_sub, γ_lid]
      rw [hcl_id 0 ⟨by norm_num, by norm_num⟩, hcl_id 1 ⟨by norm_num, by norm_num⟩, hxrim_per]
    dsimp [α₀]; rw [h01]
  have hΦ_α₀ : ∀ t ∈ Set.Icc (0 : ℝ) 1, Φ₀ (α₀ t) = γ_lid t := by
    intro t ht
    have h1 : (e_Φ (e_Φ.symm (γ_sub t))).1 = (γ_sub t).1 :=
      congrArg Subtype.val (e_Φ.apply_symm_apply (γ_sub t))
    exact h1.trans (by dsimp [γ_sub]; rw [hcl_id t ht])
  have hMaps_α₀ : Set.MapsTo α₀ (Set.Icc (0 : ℝ) 1) (S₀.carrier \ {b₀}) := by
    intro t ht
    refine ⟨(e_Φ.symm (γ_sub t)).2, ?_⟩
    intro hEq_b0
    have hEq_E : E_hat (x_rim t) = E_hat q₀ := by
      calc E_hat (x_rim t) = γ_lid t := rfl
        _ = Φ₀ (α₀ t) := (hΦ_α₀ t ht).symm
        _ = Φ₀ b₀ := by rw [hEq_b0]
        _ = E_hat q₀ := hEq₀.symm
    have hxq : x_rim t = q₀ :=
      hInj_Ehat (hLid_plug (hxrim_BL t ht).1) (hLid_plug hq₀_L) hEq_E
    have hm1 : max (|(x_rim t) 0|) (|(x_rim t) 1|) = 3 / 2 := (hxrim_BL t ht).2
    have hm2 : max (|q₀ 0|) (|q₀ 1|) < 3 / 2 := max_lt hq₀_0 hq₀_1
    rw [hxq] at hm1
    linarith

  rcases (hSphereContr S₀ hSph).2 f₀ hf₀ α₀ hCont_α₀.continuousOn hα₀_per hMaps_α₀ with
    ⟨H_S, u_end, hu_end, hCont_HS, hMem_HS, hPer_HS, hEnds_HS⟩
  let Box : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hClosed_Box : IsClosed Box := isClosed_Icc.prod isClosed_Icc
  let H_punc : ℝ × ℝ → (Fin n_N → ℝ) := fun p => Φ₀ (H_S p)
  have hCont_Hpunc : ContinuousOn H_punc Box := hCont_Φ₀.comp_continuousOn hCont_HS
  have hHpunc_mem : ∀ p ∈ Box, H_punc p ∈ K₁ ∪ K₂ ∧ H_punc p ≠ E_hat q₀ := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    rcases hMem_HS s hs t ht with ⟨hCS, hne_b0⟩
    refine ⟨hCover ⟨H_S (s, t), hCS, rfl⟩, ?_⟩
    intro hEq_q0
    rw [hEq₀] at hEq_q0
    exact hne_b0 (hInj_Φ₀ hCS hb₀_CS hEq_q0)

  let A₁ : Set (ℝ × ℝ) := H_punc ⁻¹' K₁ ∩ Box
  let A₂ : Set (ℝ × ℝ) := H_punc ⁻¹' K₂ ∩ Box
  have hBox_union : Box = A₁ ∪ A₂ := by
    ext p
    constructor
    · intro hp
      rcases (hHpunc_mem p hp).1 with h1 | h2
      · exact Or.inl ⟨h1, hp⟩
      · exact Or.inr ⟨h2, hp⟩
    · rintro (⟨_, hp⟩ | ⟨_, hp⟩) <;> exact hp
  rcases continuousOn_iff_isClosed.mp hCont_Hpunc K₁ hClosed_K1 with ⟨U₁, hClosed_U1, hA1_eq⟩
  rcases continuousOn_iff_isClosed.mp hCont_Hpunc K₂ hClosed_K2 with ⟨U₂, hClosed_U2, hA2_eq⟩
  have hClosed_A1 : IsClosed A₁ := by
    change IsClosed (H_punc ⁻¹' K₁ ∩ Box)
    rw [hA1_eq]
    exact hClosed_U1.inter hClosed_Box
  have hClosed_A2 : IsClosed A₂ := by
    change IsClosed (H_punc ⁻¹' K₂ ∩ Box)
    rw [hA2_eq]
    exact hClosed_U2.inter hClosed_Box

  let F : (Fin n_N → ℝ) → (Fin n_N → ℝ) := fun w =>
    if hw : w ∈ K₂ then E_hat (r (e_L.symm ⟨w, hw⟩).1) else w
  let H_orig : ℝ × ℝ → (Fin n_N → ℝ) := fun p => F (H_punc p)
  have hHorig_eq_A1 : ∀ p ∈ A₁, H_orig p = H_punc p := by
    rintro p ⟨hp_K1, _⟩
    dsimp [H_orig, F]
    split_ifs with hw
    · have hw_BL : H_punc p ∈ E_hat '' B_L := by
        rw [← hSeam]
        exact ⟨hp_K1.2, hw⟩
      rcases hw_BL with ⟨y, hy_BL, hy_eq⟩
      let q_y : ↥L := ⟨y, hy_BL.1⟩
      have hEq_q : e_L q_y = ⟨H_punc p, hw⟩ := Subtype.ext hy_eq
      have hSymm_q : e_L.symm ⟨H_punc p, hw⟩ = q_y := by rw [← hEq_q, e_L.symm_apply_apply]
      rw [hSymm_q, show q_y.1 = y from rfl, hr_fix y hy_BL, hy_eq]
    · rfl
  have hCont_A1 : ContinuousOn H_orig A₁ :=
    (hCont_Hpunc.mono Set.inter_subset_right).congr (fun p hp => hHorig_eq_A1 p hp)

  let sub_A2 : ↥A₂ → ↥K₂ := fun p => ⟨H_punc p.1, p.2.1⟩
  have hCont_subA2 : Continuous sub_A2 :=
    ((hCont_Hpunc.mono Set.inter_subset_right).comp_continuous
      continuous_subtype_val (fun p => p.2)).subtype_mk _
  let x_A2 : ↥A₂ → R3 := fun p => (e_L.symm (sub_A2 p)).1
  have hCont_xA2 : Continuous x_A2 := continuous_subtype_val.comp (hCont_eL_symm.comp hCont_subA2)
  have hxA2_mem : ∀ p : ↥A₂, x_A2 p ∈ L \ {q₀} := by
    intro p
    refine ⟨(e_L.symm (sub_A2 p)).2, ?_⟩
    intro hEq_q0
    have hE_eq : E_hat (x_A2 p) = H_punc p.1 :=
      congrArg Subtype.val (e_L.apply_symm_apply (sub_A2 p))
    rw [hEq_q0] at hE_eq
    exact (hHpunc_mem p.1 p.2.2).2 hE_eq.symm
  have hCont_A2 : ContinuousOn H_orig A₂ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEq_res : A₂.domRestrict H_orig = fun p : ↥A₂ => E_hat (r (x_A2 p)) := by
      funext p
      exact dif_pos p.2.1
    rw [hEq_res]
    exact hCont_Ehat.comp_continuous
      (hCont_r.comp_continuous hCont_xA2 hxA2_mem)
      (fun p => hLid_plug (hr_BL (x_A2 p) (hxA2_mem p)).1)

  have hCont_Horig : ContinuousOn H_orig Box := by
    rw [hBox_union]
    exact ContinuousOn.union_of_isClosed hCont_A1 hCont_A2 hClosed_A1 hClosed_A2
  have hMem_Horig : ∀ p ∈ Box, H_orig p ∈ S_a := by
    intro p hp
    have hp_u : p ∈ A₁ ∪ A₂ := by rwa [← hBox_union]
    rcases hp_u with hp1 | hp2
    · rw [hHorig_eq_A1 p hp1]
      exact hp1.1.2.1
    · have hEq_p : H_orig p = E_hat (r (x_A2 ⟨p, hp2⟩)) := dif_pos hp2.1
      rw [hEq_p]
      rcases hr_BL (x_A2 ⟨p, hp2⟩) (hxA2_mem ⟨p, hp2⟩) with ⟨hr_L, hr_max⟩
      exact hWall_fwd _ (hLid_plug hr_L) hr_max

  let p_end : Fin n_N → ℝ := F (Φ₀ u_end)
  have hp10_Box : ((1 : ℝ), (0 : ℝ)) ∈ Box := ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hp_end_Sa : p_end ∈ S_a := by
    have h10 : H_orig (1, 0) = p_end := by
      dsimp [H_orig, H_punc, p_end]
      rw [(hEnds_HS 0 ⟨by norm_num, by norm_num⟩).2]
    rw [← h10]
    exact hMem_Horig (1, 0) hp10_Box

  apply hNotNull
  refine ⟨H_orig, p_end, hp_end_Sa, hCont_Horig, fun s hs t ht => hMem_Horig (s, t) ⟨hs, ht⟩, ?_, ?_⟩
  · intro s hs
    dsimp [H_orig, H_punc]
    rw [hPer_HS s hs]
  · intro t ht
    constructor
    · have hp0 : ((0 : ℝ), t) ∈ Box := ⟨⟨by norm_num, by norm_num⟩, ht⟩
      have hHp0 : H_punc (0, t) = γ_lid t := by
        dsimp [H_punc]
        rw [(hEnds_HS t ht).1, hΦ_α₀ t ht]
      have hγ_BL : γ_lid t ∈ E_hat '' B_L := ⟨x_rim t, hxrim_BL t ht, rfl⟩
      have hγ_seam : γ_lid t ∈ X_rem ∩ K₂ := by rwa [hSeam]
      have hp0_A1 : ((0 : ℝ), t) ∈ A₁ := by
        refine ⟨?_, hp0⟩
        change H_punc (0, t) ∈ K₁
        rw [hHp0]
        exact ⟨hLid_sub hγ_seam.2, hγ_seam.1⟩
      rw [hHorig_eq_A1 (0, t) hp0_A1, hHp0]
    · dsimp [H_orig, H_punc, p_end]
      rw [(hEnds_HS t ht).2]


theorem ssbc_surgered_wall_euler_jump_and_mu_drop : PECSPunctured2SphereContractibleProp →
    ∀ (N N' : ZHCombMan3)
      (π' : (Fin N'.n → ℝ) →ₗ[ℝ] (Fin N.n → ℝ))
      (m : ℕ)
      (S_fam : Fin m → PBTCCombSurf2)
      (ι_fam : (j : Fin m) → Fin (S_fam j).n → Fin N.n)
      (bic_fam : (j : Fin m) → (Fin (S_fam j).n → ℝ) × ℝ → (Fin N.n → ℝ))
      (u_N : Fin N.n → ℝ)
      (c_in c_out : ℝ)
      (j_a : Fin m)
      (E_N E_hat : R3 → (Fin N.n → ℝ))
      (X_0 : Set (Fin N.n → ℝ))
      (m' : ℕ)
      (S_fam' : Fin m' → PBTCCombSurf2)
      (ι_fam' : (j : Fin m') → Fin (S_fam' j).n → Fin N'.n)
      (origIdx : Fin m' → Fin m)
      (S_orig_a : PBTCCombSurf2)
      (ι_orig_a : Fin S_orig_a.n → Fin N'.n),
      Set.InjOn π' N'.carrier →
      (∀ j : Fin m,
        IsPBTCClosedOrientSurf2 (S_fam j) ∧
        IsPreconnected (S_fam j).carrier ∧
        Function.Injective (ι_fam j) ∧
        ContinuousOn (bic_fam j) ((S_fam j).carrier ×ˢ Set.Icc (-2 : ℝ) 2) ∧
        Set.InjOn (bic_fam j) ((S_fam j).carrier ×ˢ Set.Icc (-2 : ℝ) 2) ∧
        (∀ u ∈ (S_fam j).carrier, bic_fam j (u, 0) = pbtcPushLinear (ι_fam j) u)) →
      0 < pecsSurfCompMu (S_fam j_a) →
      IsSSBCValidPAHandle N m S_fam bic_fam u_N c_in c_out j_a E_N →
      ContinuousOn E_hat ssbcPlugBox →
      Set.InjOn E_hat ssbcPlugBox →
      (∀ x ∈ closedCube3 1, E_hat x = E_N x) →
      (∀ x ∈ ssbcPlugBox, max (|x 0|) (|x 1|) = 3 / 2 →
        E_hat x ∈ pbtcPushLinear (ι_fam j_a) '' (S_fam j_a).carrier) →
      (∀ w ∈ (pbtcPushLinear (ι_fam j_a) '' (S_fam j_a).carrier) ∩ E_hat '' ssbcPlugBox,
        ∃ x ∈ ssbcPlugBox, max (|x 0|) (|x 1|) = 3 / 2 ∧ E_hat x = w) →
      (∀ z_sgn ∈ ({(-1 : ℝ), 1} : Set ℝ), ∀ γ_lid : ℝ → (Fin N.n → ℝ),
        (∀ t ∈ Set.Icc (0 : ℝ) 1,
          γ_lid t = E_hat (BraidClosure.mkR3
            ((3 / 2 : ℝ) * zhSqRim t 0) ((3 / 2 : ℝ) * zhSqRim t 1) (z_sgn * (1 / 2 : ℝ)))) →
        IsZHNullhomotopicLoopIn (pbtcPushLinear (ι_fam j_a) '' (S_fam j_a).carrier) γ_lid →
        IsZHNullhomotopicLoopIn (bic_fam j_a '' ((S_fam j_a).carrier ×ˢ {(1 : ℝ)}))
          (fun t => E_N (zhSqRim t))) →
      (∀ j' : Fin m',
        IsPBTCClosedOrientSurf2 (S_fam' j') ∧
        IsPreconnected (S_fam' j').carrier ∧
        Function.Injective (ι_fam' j') ∧
        Set.MapsTo (pbtcPushLinear (ι_fam' j')) (S_fam' j').carrier N'.carrier) →
      (∀ j₁' j₂' : Fin m', j₁' ≠ j₂' →
        Disjoint (pbtcPushLinear (ι_fam' j₁') '' (S_fam' j₁').carrier)
                 (pbtcPushLinear (ι_fam' j₂') '' (S_fam' j₂').carrier)) →
      IsPBTCClosedOrientSurf2 S_orig_a →
      IsPreconnected S_orig_a.carrier →
      Function.Injective ι_orig_a →
      Set.MapsTo (pbtcPushLinear ι_orig_a) S_orig_a.carrier N'.carrier →
      π' '' (pbtcPushLinear ι_orig_a '' S_orig_a.carrier) =
        pbtcPushLinear (ι_fam j_a) '' (S_fam j_a).carrier →
      (∀ f' ∈ S_orig_a.tris, ∃ f ∈ (S_fam j_a).tris,
        π' '' (pbtcPushLinear ι_orig_a '' zhSimplexCarrier S_orig_a.n (pbtcTriFinset f')) ⊆
          pbtcPushLinear (ι_fam j_a) '' zhSimplexCarrier (S_fam j_a).n (pbtcTriFinset f)) →
      (∀ j : Fin m, j ≠ j_a →
        (∃! j' : Fin m', origIdx j' = j) ∧
        ∀ j' : Fin m', origIdx j' = j →
          π' '' (pbtcPushLinear (ι_fam' j') '' (S_fam' j').carrier) =
            pbtcPushLinear (ι_fam j) '' (S_fam j).carrier ∧
          ∀ f' ∈ (S_fam' j').tris, ∃ f ∈ (S_fam j).tris,
            π' '' (pbtcPushLinear (ι_fam' j') ''
              zhSimplexCarrier (S_fam' j').n (pbtcTriFinset f')) ⊆
              pbtcPushLinear (ι_fam j) '' zhSimplexCarrier (S_fam j).n (pbtcTriFinset f)) →
      (⋃ j' ∈ Finset.univ.filter (fun j' => origIdx j' = j_a),
        π' '' (pbtcPushLinear (ι_fam' j') '' (S_fam' j').carrier)) = X_0 →
      X_0 = (((pbtcPushLinear (ι_fam j_a) '' (S_fam j_a).carrier) \
          E_hat '' {x ∈ ssbcPlugBox | |x 2| < 1 / 2}) ∪
          E_hat '' ssbcLidPos ∪ E_hat '' ssbcLidNeg) →
      (∀ j' : Fin m', origIdx j' = j_a →
        (E_hat '' ssbcLidPos ⊆ π' '' (pbtcPushLinear (ι_fam' j') '' (S_fam' j').carrier) ∨
         E_hat '' ssbcLidNeg ⊆ π' '' (pbtcPushLinear (ι_fam' j') '' (S_fam' j').carrier))) →
      (let X_rem := (pbtcPushLinear (ι_fam j_a) '' (S_fam j_a).carrier) \
          E_hat '' {x ∈ ssbcPlugBox | |x 2| < 1 / 2}
       let tris_orig := S_orig_a.tris.map (fun f => (pbtcTriFinset f).image ι_orig_a)
       let tris_surg := (List.finRange m').flatMap (fun j' =>
          if origIdx j' = j_a then
            (S_fam' j').tris.map (fun f => (pbtcTriFinset f).image (ι_fam' j'))
          else [])
       ∀ s : Finset (Fin N'.n),
         (s ∈ tris_orig ↔
           (s ∈ tris_surg ∧ π' '' zhSimplexCarrier N'.n s ⊆ X_rem) ∨
           (s ∈ tris_orig ∧ π' '' zhSimplexCarrier N'.n s ⊆ E_hat '' ssbcMidWall)) ∧
         (s ∈ tris_surg ↔
           (s ∈ tris_orig ∧ π' '' zhSimplexCarrier N'.n s ⊆ X_rem) ∨
           (s ∈ tris_surg ∧
             (π' '' zhSimplexCarrier N'.n s ⊆ E_hat '' ssbcLidPos ∨
              π' '' zhSimplexCarrier N'.n s ⊆ E_hat '' ssbcLidNeg))) ∧
         (s ∈ tris_orig →
           ¬ (π' '' zhSimplexCarrier N'.n s ⊆ X_rem ∧
              π' '' zhSimplexCarrier N'.n s ⊆ E_hat '' ssbcMidWall)) ∧
         (s ∈ tris_surg →
           ¬ (π' '' zhSimplexCarrier N'.n s ⊆ X_rem ∧
              (π' '' zhSimplexCarrier N'.n s ⊆ E_hat '' ssbcLidPos ∨
               π' '' zhSimplexCarrier N'.n s ⊆ E_hat '' ssbcLidNeg))) ∧
         (s ∈ tris_orig → π' '' zhSimplexCarrier N'.n s ⊆ E_hat '' ssbcMidWall →
           ∃ k : Fin 2, ∃ sgn ∈ ({(-1 : ℝ), 1} : Set ℝ),
             π' '' zhSimplexCarrier N'.n s ⊆
               E_hat '' {x ∈ ssbcMidWall | x k.castSucc = sgn * (3 / 2 : ℝ)}) ∧
         (∀ s' ∈ tris_surg,
           (π' '' zhSimplexCarrier N'.n s' ⊆ E_hat '' ssbcLidPos ∨
            π' '' zhSimplexCarrier N'.n s' ⊆ E_hat '' ssbcLidNeg) →
           ∀ x₁ ∈ ssbcPlugBox, ∀ x₂ ∈ ssbcPlugBox,
             E_hat x₁ ∈ π' '' zhSimplexCarrier N'.n s' →
             E_hat x₂ ∈ π' '' zhSimplexCarrier N'.n s' →
             ∀ α ∈ Set.Icc (0 : ℝ) 1,
               E_hat ((1 - α) • x₁ + α • x₂) = (1 - α) • E_hat x₁ + α • E_hat x₂) ∧
         (∀ s' ∈ tris_orig,
           π' '' zhSimplexCarrier N'.n s' ⊆ E_hat '' ssbcMidWall →
           ∀ x₁ ∈ ssbcPlugBox, ∀ x₂ ∈ ssbcPlugBox,
             E_hat x₁ ∈ π' '' zhSimplexCarrier N'.n s' →
             E_hat x₂ ∈ π' '' zhSimplexCarrier N'.n s' →
             ∀ α ∈ Set.Icc (0 : ℝ) 1,
               E_hat ((1 - α) • x₁ + α • x₂) = (1 - α) • E_hat x₁ + α • E_hat x₂)) →
      pecsFamMu S_fam' < pecsFamMu S_fam :=
by
  intro hSphereContr N N' π' m S_fam ι_fam bic_fam u_N c_in c_out j_a E_N E_hat X_0
    m' S_fam' ι_fam' origIdx S_orig_a ι_orig_a
    hInj_π' hS_props hMu_pos hHandle hCont_Ehat hInj_Ehat _hEhat_cube hWall_fwd hWall_conv
    hCollarLoopTransfer hS'_props hDisj_S'
    hOri_origA _hPre_origA hInj_origA hMaps_origA hCarr_origA hTri_origA
    hInact_S' hUnion_X0 hX0_eq hLid_sub hTriDich

  have hConv : SSBCConvexSimpEulerOneProp := ssbc_convex_region_simplicial_euler_one
  have hEulerLe2 := pecs_surf2_euler_le_two_and_essential_loop.1

  let pullLin : ∀ {a b : ℕ}, (Fin a → Fin b) → ((Fin b → ℝ) →ₗ[ℝ] (Fin a → ℝ)) :=
    fun ι => {
      toFun := fun w i => w (ι i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
    }

  have hPullPush : ∀ {a b : ℕ} {ι : Fin a → Fin b},
      Function.Injective ι → ∀ u : Fin a → ℝ, pullLin ι (pbtcPushLinear ι u) = u := by
    intro a b ι hInj u
    ext i
    change (∑ k : Fin a, u k • Pi.single (ι k) (1 : ℝ)) (ι i) = u i
    rw [Finset.sum_apply]
    simp [Pi.single_apply, hInj.eq_iff]

  have hPullImg : ∀ {a b : ℕ} {ι : Fin a → Fin b},
      Function.Injective ι → ∀ A : Set (Fin a → ℝ),
        pullLin ι '' (pbtcPushLinear ι '' A) = A := by
    intro a b ι hInj A
    ext u
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, hEq⟩
      rw [hPullPush hInj v] at hEq
      rwa [← hEq]
    · intro hu
      exact ⟨pbtcPushLinear ι u, Set.mem_image_of_mem _ hu, hPullPush hInj u⟩

  have hPushPullOn : ∀ {a b : ℕ} {ι : Fin a → Fin b},
      Function.Injective ι → ∀ {A : Set (Fin a → ℝ)} {z : Fin b → ℝ},
        z ∈ pbtcPushLinear ι '' A → pbtcPushLinear ι (pullLin ι z) = z := by
    rintro a b ι hInj A _ ⟨u, _, rfl⟩
    rw [hPullPush hInj u]

  have hPushSimp : ∀ {a b : ℕ} (ι : Fin a → Fin b) (s₀ : Finset (Fin a)),
      pbtcPushLinear ι '' zhSimplexCarrier a s₀ ⊆ zhSimplexCarrier b (s₀.image ι) := by
    rintro a b ι s₀ _ ⟨u, ⟨hu0, hu1, hus⟩, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · intro k
      change 0 ≤ (∑ i : Fin a, u i • Pi.single (ι i) (1 : ℝ)) k
      rw [Finset.sum_apply]
      refine Finset.sum_nonneg fun i _ => ?_
      simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      split_ifs <;> linarith [hu0 i]
    · change ∑ k : Fin b, (∑ i : Fin a, u i • Pi.single (ι i) (1 : ℝ)) k = 1
      trans ∑ k : Fin b, ∑ i : Fin a, u i * (if k = ι i then (1 : ℝ) else 0)
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [Pi.single_apply]
      · rw [Finset.sum_comm]
        trans ∑ i : Fin a, u i
        · refine Finset.sum_congr rfl fun i _ => ?_
          simp
        · exact hu1
    · intro k hk
      change (∑ i : Fin a, u i • Pi.single (ι i) (1 : ℝ)) k = 0
      rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      split_ifs with hik
      · subst hik
        have hi_not : i ∉ s₀ := fun hi => hk (Finset.mem_image_of_mem ι hi)
        rw [hus i hi_not, zero_mul]
      · ring

  have hSingleMemSimp : ∀ {n : ℕ} {s₀ : Finset (Fin n)} {v : Fin n},
      v ∈ s₀ → Pi.single v (1 : ℝ) ∈ zhSimplexCarrier n s₀ := by
    intro n s₀ v hv
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · simp only [Pi.single_apply]
      split_ifs <;> norm_num
    · simp [Pi.single_apply]
    · have hne : i ≠ v := fun h => hi (h ▸ hv)
      simp [hne]

  have hRefEuler : ∀ (S' S : PBTCCombSurf2)
      (ι' : Fin S'.n → Fin N'.n) (ι : Fin S.n → Fin N.n),
      IsPBTCClosedOrientSurf2 S' →
      IsPBTCClosedOrientSurf2 S →
      Function.Injective ι' →
      Function.Injective ι →
      Set.MapsTo (pbtcPushLinear ι') S'.carrier N'.carrier →
      π' '' (pbtcPushLinear ι' '' S'.carrier) = pbtcPushLinear ι '' S.carrier →
      (∀ f' ∈ S'.tris, ∃ f ∈ S.tris,
        π' '' (pbtcPushLinear ι' '' zhSimplexCarrier S'.n (pbtcTriFinset f')) ⊆
          pbtcPushLinear ι '' zhSimplexCarrier S.n (pbtcTriFinset f)) →
      pecsSurfEuler S' = pecsSurfEuler S := by
    intro S' S ι' ι hOri' hOri hInj' hInj hMaps' hCarr hTri
    let Ψ : (Fin S'.n → ℝ) →ₗ[ℝ] (Fin S.n → ℝ) :=
      (pullLin ι).comp (π'.comp (pbtcPushLinear ι'))
    have hInjΨ : Set.InjOn Ψ S'.carrier := by
      intro u₁ hu₁ u₂ hu₂ hEq
      have hz₁_mem : π' (pbtcPushLinear ι' u₁) ∈ pbtcPushLinear ι '' S.carrier := by
        rw [← hCarr]
        exact Set.mem_image_of_mem π' (Set.mem_image_of_mem _ hu₁)
      have hz₂_mem : π' (pbtcPushLinear ι' u₂) ∈ pbtcPushLinear ι '' S.carrier := by
        rw [← hCarr]
        exact Set.mem_image_of_mem π' (Set.mem_image_of_mem _ hu₂)
      have hπ_eq : π' (pbtcPushLinear ι' u₁) = π' (pbtcPushLinear ι' u₂) := by
        calc π' (pbtcPushLinear ι' u₁)
            = pbtcPushLinear ι (pullLin ι (π' (pbtcPushLinear ι' u₁))) :=
              (hPushPullOn hInj hz₁_mem).symm
          _ = pbtcPushLinear ι (Ψ u₁) := rfl
          _ = pbtcPushLinear ι (Ψ u₂) := by rw [hEq]
          _ = π' (pbtcPushLinear ι' u₂) := hPushPullOn hInj hz₂_mem
      have hPush_eq : pbtcPushLinear ι' u₁ = pbtcPushLinear ι' u₂ :=
        hInj_π' (hMaps' hu₁) (hMaps' hu₂) hπ_eq
      calc u₁ = pullLin ι' (pbtcPushLinear ι' u₁) := (hPullPush hInj' u₁).symm
        _ = pullLin ι' (pbtcPushLinear ι' u₂) := by rw [hPush_eq]
        _ = u₂ := hPullPush hInj' u₂
    have hCarrΨ : Ψ '' S'.carrier = S.carrier := by
      change ((pullLin ι) ∘ (π' ∘ pbtcPushLinear ι')) '' S'.carrier = S.carrier
      rw [Set.image_comp, Set.image_comp, hCarr, hPullImg hInj]
    have hTriΨ : ∀ f' ∈ S'.tris, ∃ f ∈ S.tris,
        Ψ '' zhSimplexCarrier S'.n (pbtcTriFinset f') ⊆
          zhSimplexCarrier S.n (pbtcTriFinset f) := by
      intro f' hf'
      rcases hTri f' hf' with ⟨f, hf, hSub⟩
      refine ⟨f, hf, ?_⟩
      change ((pullLin ι) ∘ (π' ∘ pbtcPushLinear ι')) ''
        zhSimplexCarrier S'.n (pbtcTriFinset f') ⊆ _
      rw [Set.image_comp, Set.image_comp]
      exact (Set.image_mono hSub).trans (le_of_eq (hPullImg hInj _))
    exact ssbc_surf2_refinement_euler_eq hConv S' S Ψ hOri' hOri hInjΨ hCarrΨ hTriΨ

  have hEuler_origA : pecsSurfEuler S_orig_a = pecsSurfEuler (S_fam j_a) :=
    hRefEuler S_orig_a (S_fam j_a) ι_orig_a (ι_fam j_a)
      hOri_origA (hS_props j_a).1 hInj_origA (hS_props j_a).2.2.1
      hMaps_origA hCarr_origA hTri_origA

  let F_a : Finset (Fin m') := Finset.univ.filter (fun j' => origIdx j' = j_a)
  let F_inact : Finset (Fin m') := Finset.univ.filter (fun j' => ¬ origIdx j' = j_a)

  have hSum_inact :
      ∑ j' ∈ F_inact, pecsSurfCompMu (S_fam' j') =
        ∑ j ∈ Finset.univ.erase j_a, pecsSurfCompMu (S_fam j) := by
    refine Finset.sum_nbij origIdx ?_ ?_ ?_ ?_
    · intro j' hj'
      exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hj').2, Finset.mem_univ _⟩
    · intro j₁' hj₁' j₂' _ hEq
      have hj_ne : origIdx j₁' ≠ j_a := (Finset.mem_filter.mp hj₁').2
      rcases (hInact_S' (origIdx j₁') hj_ne).1 with ⟨j₀', _, hj₀'_uniq⟩
      exact (hj₀'_uniq j₁' rfl).trans (hj₀'_uniq j₂' hEq.symm).symm
    · intro j hj
      have hj_ne : j ≠ j_a := (Finset.mem_erase.mp hj).1
      rcases (hInact_S' j hj_ne).1 with ⟨j', hj'_eq, _⟩
      exact ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'_eq.symm ▸ hj_ne⟩, hj'_eq⟩
    · intro j' hj'
      have hj_ne : origIdx j' ≠ j_a := (Finset.mem_filter.mp hj').2
      rcases (hInact_S' (origIdx j') hj_ne).2 j' rfl with ⟨hCarr_j', hTri_j'⟩
      have hEqE : pecsSurfEuler (S_fam' j') = pecsSurfEuler (S_fam (origIdx j')) :=
        hRefEuler (S_fam' j') (S_fam (origIdx j')) (ι_fam' j') (ι_fam (origIdx j'))
          (hS'_props j').1 (hS_props (origIdx j')).1
          (hS'_props j').2.2.1 (hS_props (origIdx j')).2.2.1
          (hS'_props j').2.2.2 hCarr_j' hTri_j'
      unfold pecsSurfCompMu pecsSurfBetti1
      rw [hEqE]

  let S_a : Set (Fin N.n → ℝ) := pbtcPushLinear (ι_fam j_a) '' (S_fam j_a).carrier
  let X_rem : Set (Fin N.n → ℝ) := S_a \ E_hat '' {x ∈ ssbcPlugBox | |x 2| < 1 / 2}
  let Sigma' : Fin m' → Set (Fin N.n → ℝ) :=
    fun j' => π' '' (pbtcPushLinear (ι_fam' j') '' (S_fam' j').carrier)

  have hDisj_Sigma' : ∀ j₁' j₂' : Fin m', j₁' ≠ j₂' → Disjoint (Sigma' j₁') (Sigma' j₂') := by
    intro j₁' j₂' hne
    rw [Set.disjoint_left]
    rintro _ ⟨z₁, ⟨u₁, hu₁, rfl⟩, rfl⟩ ⟨z₂, ⟨u₂, hu₂, rfl⟩, hEq⟩
    have hz_eq : pbtcPushLinear (ι_fam' j₁') u₁ = pbtcPushLinear (ι_fam' j₂') u₂ :=
      hInj_π' ((hS'_props j₁').2.2.2 hu₁) ((hS'_props j₂').2.2.2 hu₂) hEq.symm
    exact Set.disjoint_left.mp (hDisj_S' j₁' j₂' hne)
      (Set.mem_image_of_mem _ hu₁) (hz_eq ▸ Set.mem_image_of_mem _ hu₂)

  let x_pos : R3 := BraidClosure.mkR3 0 0 (1 / 2)
  let x_neg : R3 := BraidClosure.mkR3 0 0 (-(1 / 2))
  have hx_pos_lid : x_pos ∈ ssbcLidPos := by
    dsimp [x_pos, ssbcLidPos]
    have h0 : BraidClosure.mkR3 0 0 (1 / 2) 0 = 0 := by simp [BraidClosure.mkR3]
    have h1 : BraidClosure.mkR3 0 0 (1 / 2) 1 = 0 := by simp [BraidClosure.mkR3]
    have h2 : BraidClosure.mkR3 0 0 (1 / 2) 2 = 1 / 2 := by simp [BraidClosure.mkR3]
    rw [h0, h1, h2]
    norm_num
  have hx_neg_lid : x_neg ∈ ssbcLidNeg := by
    dsimp [x_neg, ssbcLidNeg]
    have h0 : BraidClosure.mkR3 0 0 (-(1 / 2)) 0 = 0 := by simp [BraidClosure.mkR3]
    have h1 : BraidClosure.mkR3 0 0 (-(1 / 2)) 1 = 0 := by simp [BraidClosure.mkR3]
    have h2 : BraidClosure.mkR3 0 0 (-(1 / 2)) 2 = -(1 / 2) := by simp [BraidClosure.mkR3]
    rw [h0, h1, h2]
    norm_num

  have hp_pos_X0 : E_hat x_pos ∈ ⋃ j' ∈ F_a, Sigma' j' := by
    rw [hUnion_X0, hX0_eq]
    exact Or.inl (Or.inr (Set.mem_image_of_mem E_hat hx_pos_lid))
  have hp_neg_X0 : E_hat x_neg ∈ ⋃ j' ∈ F_a, Sigma' j' := by
    rw [hUnion_X0, hX0_eq]
    exact Or.inr (Set.mem_image_of_mem E_hat hx_neg_lid)

  rcases Set.mem_iUnion₂.mp hp_pos_X0 with ⟨j'_pos, hj'_pos_Fa, hp_pos_mem⟩
  rcases Set.mem_iUnion₂.mp hp_neg_X0 with ⟨j'_neg, hj'_neg_Fa, hp_neg_mem⟩

  have hFa_eq : F_a = {j'_pos, j'_neg} := by
    ext j'
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hj'
      have hj'_orig : origIdx j' = j_a := (Finset.mem_filter.mp hj').2
      rcases hLid_sub j' hj'_orig with hSubPos | hSubNeg
      · left
        by_contra hne
        exact Set.disjoint_left.mp (hDisj_Sigma' j' j'_pos hne)
          (hSubPos (Set.mem_image_of_mem E_hat hx_pos_lid)) hp_pos_mem
      · right
        by_contra hne
        exact Set.disjoint_left.mp (hDisj_Sigma' j' j'_neg hne)
          (hSubNeg (Set.mem_image_of_mem E_hat hx_neg_lid)) hp_neg_mem
    · rintro (rfl | rfl)
      · exact hj'_pos_Fa
      · exact hj'_neg_Fa

  let tris_orig : List (Finset (Fin N'.n)) :=
    S_orig_a.tris.map (fun f => (pbtcTriFinset f).image ι_orig_a)
  let tris_surg : List (Finset (Fin N'.n)) :=
    (List.finRange m').flatMap (fun j' =>
      if origIdx j' = j_a then
        (S_fam' j').tris.map (fun f => (pbtcTriFinset f).image (ι_fam' j'))
      else [])
  let T_orig : Finset (Finset (Fin N'.n)) := tris_orig.toFinset
  let T_surg : Finset (Finset (Fin N'.n)) :=
    F_a.biUnion (fun j' =>
      ((S_fam' j').tris.map (fun f => (pbtcTriFinset f).image (ι_fam' j'))).toFinset)

  have hMem_Torig : ∀ s : Finset (Fin N'.n), s ∈ T_orig ↔ s ∈ tris_orig :=
    fun s => List.mem_toFinset

  have hMem_Tsurg : ∀ s : Finset (Fin N'.n), s ∈ T_surg ↔ s ∈ tris_surg := by
    intro s
    simp only [T_surg, tris_surg, F_a, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, List.mem_toFinset, List.mem_flatMap, List.mem_finRange]
    constructor
    · rintro ⟨j', hj', hs⟩
      refine ⟨j', ?_⟩
      simp only [hj', ↓reduceIte]
      exact hs
    · rintro ⟨j', hs⟩
      by_cases hj' : origIdx j' = j_a
      · simp only [hj', ↓reduceIte] at hs
        exact ⟨j', hj', hs⟩
      · simp only [hj', ↓reduceIte] at hs
        cases hs

  have hEuler_jump :
      ∑ j' ∈ F_a, pecsSurfEuler (S_fam' j') = pecsSurfEuler (S_fam j_a) + 2 := by
    have hRaw := ssbc_wall_lid_seam_euler_jump_two hConv N.n N'.n N'.carrier π' S_a E_hat
      S_orig_a ι_orig_a m' S_fam' ι_fam' F_a
      hInj_π' hCont_Ehat hInj_Ehat hWall_fwd hWall_conv
      hOri_origA hInj_origA hMaps_origA hCarr_origA
      (fun j' _ => ⟨(hS'_props j').1, (hS'_props j').2.2.1, (hS'_props j').2.2.2⟩)
      (fun j₁' _ j₂' _ hne => hDisj_S' j₁' j₂' hne)
      ⟨hUnion_X0.trans hX0_eq, fun s => by
        have hD := hTriDich s
        have hD0 := hTriDich ∅
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hMem_Torig, hMem_Tsurg]
          exact hD.1
        · rw [hMem_Tsurg, hMem_Torig]
          exact hD.2.1
        · rw [hMem_Torig]
          exact hD.2.2.1
        · rw [hMem_Tsurg]
          exact hD.2.2.2.1
        · rw [hMem_Torig]
          exact hD.2.2.2.2.1
        · rw [hMem_Tsurg]
          exact hD0.2.2.2.2.2.1 s
        · rw [hMem_Torig]
          exact hD0.2.2.2.2.2.2 s⟩
    rwa [hEuler_origA] at hRaw

  have hChi_a_le : pecsSurfEuler (S_fam j_a) ≤ 2 :=
    hEulerLe2 (S_fam j_a) (hS_props j_a).1 (hS_props j_a).2.1
  let b_a : ℕ := pecsSurfBetti1 (S_fam j_a)
  have hb_a_int : (b_a : ℤ) = 2 - pecsSurfEuler (S_fam j_a) :=
    Int.toNat_of_nonneg (by linarith)
  have hb_a_pos : 1 ≤ b_a := by
    have hMu : 0 < (if b_a = 0 then 0 else 2 * b_a - 1) := hMu_pos
    by_cases hb0 : b_a = 0
    · simp [hb0] at hMu
    · omega
  have hMu_ja_eq : pecsSurfCompMu (S_fam j_a) = 2 * b_a - 1 := by
    change (if b_a = 0 then 0 else 2 * b_a - 1) = 2 * b_a - 1
    have hba_ne : b_a ≠ 0 := by omega
    simp only [hba_ne, ↓reduceIte]

  have hChi'_le : ∀ j' : Fin m', pecsSurfEuler (S_fam' j') ≤ 2 :=
    fun j' => hEulerLe2 (S_fam' j') (hS'_props j').1 (hS'_props j').2.1
  have hb'_int : ∀ j' : Fin m',
      (pecsSurfBetti1 (S_fam' j') : ℤ) = 2 - pecsSurfEuler (S_fam' j') :=
    fun j' => Int.toNat_of_nonneg (by linarith [hChi'_le j'])

  have hMu_active :
      ∑ j' ∈ F_a, pecsSurfCompMu (S_fam' j') < pecsSurfCompMu (S_fam j_a) := by
    by_cases hEq_pn : j'_pos = j'_neg
    · subst j'_neg
      have hFa_sing : F_a = {j'_pos} := by simpa using hFa_eq
      rw [hFa_sing, Finset.sum_singleton] at hEuler_jump ⊢
      let b' : ℕ := pecsSurfBetti1 (S_fam' j'_pos)
      have hb'_rel : (b' : ℤ) + 2 = (b_a : ℤ) := by
        have h1 : (b' : ℤ) = 2 - pecsSurfEuler (S_fam' j'_pos) := hb'_int j'_pos
        linarith
      have hb_nat : b' + 2 = b_a := by exact_mod_cast hb'_rel
      rw [hMu_ja_eq]
      change (if b' = 0 then 0 else 2 * b' - 1) < 2 * b_a - 1
      split_ifs <;> omega
    · rw [hFa_eq, Finset.sum_pair hEq_pn] at hEuler_jump ⊢
      let b_p : ℕ := pecsSurfBetti1 (S_fam' j'_pos)
      let b_n : ℕ := pecsSurfBetti1 (S_fam' j'_neg)
      have hb_sum_int : (b_p : ℤ) + (b_n : ℤ) = (b_a : ℤ) := by
        have hp_i : (b_p : ℤ) = 2 - pecsSurfEuler (S_fam' j'_pos) := hb'_int j'_pos
        have hn_i : (b_n : ℤ) = 2 - pecsSurfEuler (S_fam' j'_neg) := hb'_int j'_neg
        linarith
      have hb_sum : b_p + b_n = b_a := by exact_mod_cast hb_sum_int

      have hPos_sub : E_hat '' ssbcLidPos ⊆ Sigma' j'_pos := by
        have hj'_orig : origIdx j'_pos = j_a := (Finset.mem_filter.mp hj'_pos_Fa).2
        rcases hLid_sub j'_pos hj'_orig with hSub | hSub
        · exact hSub
        · exfalso
          exact Set.disjoint_left.mp (hDisj_Sigma' j'_pos j'_neg hEq_pn)
            (hSub (Set.mem_image_of_mem E_hat hx_neg_lid)) hp_neg_mem

      have hNeg_sub : E_hat '' ssbcLidNeg ⊆ Sigma' j'_neg := by
        have hj'_orig : origIdx j'_neg = j_a := (Finset.mem_filter.mp hj'_neg_Fa).2
        rcases hLid_sub j'_neg hj'_orig with hSub | hSub
        · exfalso
          exact Set.disjoint_left.mp (hDisj_Sigma' j'_pos j'_neg hEq_pn)
            hp_pos_mem (hSub (Set.mem_image_of_mem E_hat hx_pos_lid))
        · exact hSub

      have hDisj_pos_LidNeg : Disjoint (Sigma' j'_pos) (E_hat '' ssbcLidNeg) :=
        (hDisj_Sigma' j'_pos j'_neg hEq_pn).mono_right hNeg_sub
      have hDisj_neg_LidPos : Disjoint (Sigma' j'_neg) (E_hat '' ssbcLidPos) :=
        (hDisj_Sigma' j'_pos j'_neg hEq_pn).symm.mono_right hPos_sub

      have hLidSet1 : ssbcLidSet 1 = ssbcLidPos := by
        ext x
        simp only [ssbcLidSet, ssbcLidPos, one_mul]
      have hLidSetNeg1 : ssbcLidSet (-1) = ssbcLidNeg := by
        ext x
        simp only [ssbcLidSet, ssbcLidNeg, neg_one_mul]

      have hNotNull_lid : ∀ z_sgn ∈ ({(-1 : ℝ), 1} : Set ℝ),
          ¬ IsZHNullhomotopicLoopIn S_a
              (fun t => E_hat (BraidClosure.mkR3
                ((3 / 2 : ℝ) * zhSqRim t 0)
                ((3 / 2 : ℝ) * zhSqRim t 1)
                (z_sgn * (1 / 2 : ℝ)))) := by
        intro z_sgn hz hNull
        exact hHandle.2.2.2.2.2.2
          (hCollarLoopTransfer z_sgn hz _ (fun _ _ => rfl) hNull)

      have hInj_Φ : ∀ j' : Fin m',
          Set.InjOn (π'.comp (pbtcPushLinear (ι_fam' j'))) (S_fam' j').carrier := by
        intro j' u₁ hu₁ u₂ hu₂ hEq
        have hPush_eq : pbtcPushLinear (ι_fam' j') u₁ = pbtcPushLinear (ι_fam' j') u₂ :=
          hInj_π' ((hS'_props j').2.2.2 hu₁) ((hS'_props j').2.2.2 hu₂) hEq
        calc u₁ = pullLin (ι_fam' j') (pbtcPushLinear (ι_fam' j') u₁) :=
              (hPullPush (hS'_props j').2.2.1 u₁).symm
          _ = pullLin (ι_fam' j') (pbtcPushLinear (ι_fam' j') u₂) := by rw [hPush_eq]
          _ = u₂ := hPullPush (hS'_props j').2.2.1 u₂

      have hNotSph_pos : ¬ IsPBTCComb2Sphere (S_fam' j'_pos) := by
        let Φ_pos := π'.comp (pbtcPushLinear (ι_fam' j'_pos))
        have hCarr_pos : Φ_pos '' (S_fam' j'_pos).carrier = Sigma' j'_pos := by
          change (π' ∘ pbtcPushLinear (ι_fam' j'_pos)) '' (S_fam' j'_pos).carrier = Sigma' j'_pos
          rw [Set.image_comp]
        refine ssbc_punctured_lid_sphere_pinch_refute hSphereContr N.n S_a E_hat 1
          (S_fam' j'_pos) Φ_pos (by simp) hCont_Ehat hInj_Ehat hWall_fwd hWall_conv
          (hNotNull_lid 1 (by simp)) (hInj_Φ j'_pos)
          (by rwa [hLidSet1, hCarr_pos]) ?_
        dsimp only
        intro f hf
        let s : Finset (Fin N'.n) := (pbtcTriFinset f).image (ι_fam' j'_pos)
        have hs_surg : s ∈ tris_surg := by
          simp only [tris_surg, List.mem_flatMap, List.mem_finRange, true_and]
          refine ⟨j'_pos, ?_⟩
          have hj'_eq : origIdx j'_pos = j_a := (Finset.mem_filter.mp hj'_pos_Fa).2
          simp only [hj'_eq, ↓reduceIte]
          exact List.mem_map_of_mem hf
        have hSub_s : Φ_pos '' zhSimplexCarrier (S_fam' j'_pos).n (pbtcTriFinset f) ⊆
            π' '' zhSimplexCarrier N'.n s := by
          change (π' ∘ pbtcPushLinear (ι_fam' j'_pos)) ''
            zhSimplexCarrier (S_fam' j'_pos).n (pbtcTriFinset f) ⊆ _
          rw [Set.image_comp]
          exact Set.image_mono (hPushSimp (ι_fam' j'_pos) (pbtcTriFinset f))
        rcases ((hTriDich s).2.1.mp hs_surg) with ⟨_, hSubRem⟩ | ⟨_, hSubLid⟩
        · exact Or.inl (hSub_s.trans hSubRem)
        · right
          rcases hSubLid with hSubLidPos | hSubLidNeg
          · refine ⟨by rw [hLidSet1]; exact hSub_s.trans hSubLidPos, ?_⟩
            intro x₁ hx₁ x₂ hx₂ hEx₁ hEx₂ α hα
            exact (hTriDich ∅).2.2.2.2.2.1 s hs_surg (Or.inl hSubLidPos)
              x₁ hx₁ x₂ hx₂ (hSub_s hEx₁) (hSub_s hEx₂) α hα
          · exfalso
            have hv_simp : Pi.single f.1 (1 : ℝ) ∈
                zhSimplexCarrier (S_fam' j'_pos).n (pbtcTriFinset f) :=
              hSingleMemSimp (by simp [pbtcTriFinset])
            have hv_carr : Pi.single f.1 (1 : ℝ) ∈ (S_fam' j'_pos).carrier :=
              ⟨f, hf, hv_simp⟩
            have hw_Sigma : Φ_pos (Pi.single f.1 (1 : ℝ)) ∈ Sigma' j'_pos := by
              rw [← hCarr_pos]
              exact Set.mem_image_of_mem Φ_pos hv_carr
            have hw_Neg : Φ_pos (Pi.single f.1 (1 : ℝ)) ∈ E_hat '' ssbcLidNeg :=
              hSubLidNeg (hSub_s (Set.mem_image_of_mem Φ_pos hv_simp))
            exact Set.disjoint_left.mp hDisj_pos_LidNeg hw_Sigma hw_Neg

      have hNotSph_neg : ¬ IsPBTCComb2Sphere (S_fam' j'_neg) := by
        let Φ_neg := π'.comp (pbtcPushLinear (ι_fam' j'_neg))
        have hCarr_neg : Φ_neg '' (S_fam' j'_neg).carrier = Sigma' j'_neg := by
          change (π' ∘ pbtcPushLinear (ι_fam' j'_neg)) '' (S_fam' j'_neg).carrier = Sigma' j'_neg
          rw [Set.image_comp]
        refine ssbc_punctured_lid_sphere_pinch_refute hSphereContr N.n S_a E_hat (-1)
          (S_fam' j'_neg) Φ_neg (by simp) hCont_Ehat hInj_Ehat hWall_fwd hWall_conv
          (hNotNull_lid (-1) (by simp)) (hInj_Φ j'_neg)
          (by rwa [hLidSetNeg1, hCarr_neg]) ?_
        dsimp only
        intro f hf
        let s : Finset (Fin N'.n) := (pbtcTriFinset f).image (ι_fam' j'_neg)
        have hs_surg : s ∈ tris_surg := by
          simp only [tris_surg, List.mem_flatMap, List.mem_finRange, true_and]
          refine ⟨j'_neg, ?_⟩
          have hj'_eq : origIdx j'_neg = j_a := (Finset.mem_filter.mp hj'_neg_Fa).2
          simp only [hj'_eq, ↓reduceIte]
          exact List.mem_map_of_mem hf
        have hSub_s : Φ_neg '' zhSimplexCarrier (S_fam' j'_neg).n (pbtcTriFinset f) ⊆
            π' '' zhSimplexCarrier N'.n s := by
          change (π' ∘ pbtcPushLinear (ι_fam' j'_neg)) ''
            zhSimplexCarrier (S_fam' j'_neg).n (pbtcTriFinset f) ⊆ _
          rw [Set.image_comp]
          exact Set.image_mono (hPushSimp (ι_fam' j'_neg) (pbtcTriFinset f))
        rcases ((hTriDich s).2.1.mp hs_surg) with ⟨_, hSubRem⟩ | ⟨_, hSubLid⟩
        · exact Or.inl (hSub_s.trans hSubRem)
        · right
          rcases hSubLid with hSubLidPos | hSubLidNeg
          · exfalso
            have hv_simp : Pi.single f.1 (1 : ℝ) ∈
                zhSimplexCarrier (S_fam' j'_neg).n (pbtcTriFinset f) :=
              hSingleMemSimp (by simp [pbtcTriFinset])
            have hv_carr : Pi.single f.1 (1 : ℝ) ∈ (S_fam' j'_neg).carrier :=
              ⟨f, hf, hv_simp⟩
            have hw_Sigma : Φ_neg (Pi.single f.1 (1 : ℝ)) ∈ Sigma' j'_neg := by
              rw [← hCarr_neg]
              exact Set.mem_image_of_mem Φ_neg hv_carr
            have hw_Pos : Φ_neg (Pi.single f.1 (1 : ℝ)) ∈ E_hat '' ssbcLidPos :=
              hSubLidPos (hSub_s (Set.mem_image_of_mem Φ_neg hv_simp))
            exact Set.disjoint_left.mp hDisj_neg_LidPos hw_Sigma hw_Pos
          · refine ⟨by rw [hLidSetNeg1]; exact hSub_s.trans hSubLidNeg, ?_⟩
            intro x₁ hx₁ x₂ hx₂ hEx₁ hEx₂ α hα
            exact (hTriDich ∅).2.2.2.2.2.1 s hs_surg (Or.inr hSubLidNeg)
              x₁ hx₁ x₂ hx₂ (hSub_s hEx₁) (hSub_s hEx₂) α hα

      have hChi_pos_ne : pecsSurfEuler (S_fam' j'_pos) ≠ 2 :=
        fun h2 => hNotSph_pos ⟨(hS'_props j'_pos).1, (hS'_props j'_pos).2.1, h2⟩
      have hChi_neg_ne : pecsSurfEuler (S_fam' j'_neg) ≠ 2 :=
        fun h2 => hNotSph_neg ⟨(hS'_props j'_neg).1, (hS'_props j'_neg).2.1, h2⟩

      have hbp_pos : 1 ≤ b_p := by
        have h1 : (b_p : ℤ) = 2 - pecsSurfEuler (S_fam' j'_pos) := hb'_int j'_pos
        have hlt : pecsSurfEuler (S_fam' j'_pos) < 2 :=
          lt_of_le_of_ne (hChi'_le j'_pos) hChi_pos_ne
        omega
      have hbn_pos : 1 ≤ b_n := by
        have h1 : (b_n : ℤ) = 2 - pecsSurfEuler (S_fam' j'_neg) := hb'_int j'_neg
        have hlt : pecsSurfEuler (S_fam' j'_neg) < 2 :=
          lt_of_le_of_ne (hChi'_le j'_neg) hChi_neg_ne
        omega

      rw [hMu_ja_eq]
      change (if b_p = 0 then 0 else 2 * b_p - 1) +
        (if b_n = 0 then 0 else 2 * b_n - 1) < 2 * b_a - 1
      have hbp_ne : b_p ≠ 0 := by omega
      have hbn_ne : b_n ≠ 0 := by omega
      simp only [hbp_ne, hbn_ne, ↓reduceIte]
      omega

  calc pecsFamMu S_fam'
      = ∑ j' : Fin m', pecsSurfCompMu (S_fam' j') := rfl
    _ = ∑ j' ∈ F_a, pecsSurfCompMu (S_fam' j') +
        ∑ j' ∈ F_inact, pecsSurfCompMu (S_fam' j') :=
          (Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun j' : Fin m' => origIdx j' = j_a)
            (fun j' => pecsSurfCompMu (S_fam' j'))).symm
    _ < pecsSurfCompMu (S_fam j_a) +
        ∑ j ∈ Finset.univ.erase j_a, pecsSurfCompMu (S_fam j) := by
          rw [hSum_inact]
          exact Nat.add_lt_add_right hMu_active _
    _ = pecsFamMu S_fam :=
          Finset.add_sum_erase Finset.univ (fun j => pecsSurfCompMu (S_fam j))
            (Finset.mem_univ j_a)


theorem single_step_bicollar_cut_and_cup_handle_compression : ∀ (N : ZHCombMan3)
      (B_in B_out : Set (Fin N.n → ℝ))
      (m : ℕ)
      (S_fam : Fin m → PBTCCombSurf2)
      (ι_fam : (j : Fin m) → Fin (S_fam j).n → Fin N.n)
      (bic_fam : (j : Fin m) → (Fin (S_fam j).n → ℝ) × ℝ → (Fin N.n → ℝ))
      (U_in U_out : Set (Fin N.n → ℝ))
      (u_N : Fin N.n → ℝ)
      (c_in c_out : ℝ)
      (j_a : Fin m)
      (σ : ℝ)
      (γ₀ : ℝ → (Fin N.n → ℝ)),
      ZHCombLoopDiskProp →
      PECSPunctured2SphereContractibleProp →
      IsPECSStarAffineMan3 N →
      IsPECSSepBicollaredSurf N B_in B_out m S_fam ι_fam bic_fam U_in U_out →
      (∀ w ∈ B_in, pecsLinEval u_N w < c_in) →
      (∀ w ∈ B_out, c_out < pecsLinEval u_N w) →
      (∃ w₀ ∈ N.carrier, pecsLinEval u_N w₀ ∈ Set.Ioo c_in c_out ∧
        w₀ ∉ ⋃ j : Fin m, bic_fam j '' ((S_fam j).carrier ×ˢ Set.Icc (-2 : ℝ) 2)) →
      (∀ j : Fin m, ∀ q ∈ (S_fam j).carrier ×ˢ Set.Icc (-2 : ℝ) 2,
        pecsLinEval u_N (bic_fam j q) ∈ Set.Ioo c_in c_out) →
      (σ = -1 ∨ σ = 1) →
      0 < pecsSurfCompMu (S_fam j_a) →
      ContinuousOn γ₀ (Set.Icc (0 : ℝ) 1) →
      γ₀ 0 = γ₀ 1 →
      Set.MapsTo γ₀ (Set.Icc (0 : ℝ) 1) (bic_fam j_a '' ((S_fam j_a).carrier ×ˢ {σ})) →
      ¬ IsZHNullhomotopicLoopIn (bic_fam j_a '' ((S_fam j_a).carrier ×ˢ {σ})) γ₀ →
      IsZHNullhomotopicLoopIn
        ({w ∈ N.carrier | pecsLinEval u_N w ∈ Set.Ioo c_in c_out} \
          (⋃ j : Fin m, bic_fam j '' ((S_fam j).carrier ×ˢ Set.Ioo (-1 : ℝ) 1)))
        γ₀ →
      ∃ (N' : ZHCombMan3)
        (π' : (Fin N'.n → ℝ) →ₗ[ℝ] (Fin N.n → ℝ))
        (m' : ℕ)
        (S_fam' : Fin m' → PBTCCombSurf2)
        (ι_fam' : (j : Fin m') → Fin (S_fam' j).n → Fin N'.n)
        (bic_fam' : (j : Fin m') → (Fin (S_fam' j).n → ℝ) × ℝ → (Fin N'.n → ℝ))
        (U_in' U_out' : Set (Fin N'.n → ℝ)),
        IsPECSStarAffineMan3 N' ∧
        Set.InjOn π' N'.carrier ∧
        π' '' N'.carrier = N.carrier ∧
        π' '' N'.bdryCarrier = N.bdryCarrier ∧
        (∀ t' ∈ N'.tets, ∃ t ∈ N.tets,
          π' '' zhSimplexCarrier N'.n (zhTetFinset t') ⊆ zhSimplexCarrier N.n (zhTetFinset t)) ∧
        IsPECSSepBicollaredSurf N' (π' ⁻¹' B_in ∩ N'.carrier) (π' ⁻¹' B_out ∩ N'.carrier)
          m' S_fam' ι_fam' bic_fam' U_in' U_out' ∧
        pecsFamMu S_fam' < pecsFamMu S_fam ∧
        (∀ j : Fin m', ∀ q ∈ (S_fam' j).carrier ×ˢ Set.Icc (-2 : ℝ) 2,
          pecsLinEval u_N (π' (bic_fam' j q)) ∈ Set.Ioo c_in c_out) :=
by
  intro N B_in B_out m S_fam ι_fam bic_fam U_in U_out u_N c_in c_out j_a σ γ₀
    hLoop hSphereContr hStarN hSep hBin_lt hBout_gt hw₀_ex hBic_in hσ hMu_pos
    hCont_γ₀ hPer_γ₀ hMaps_γ₀ hNotNull_γ₀ hNull_γ₀

  
  have hNormExists :
      ∃ bic_norm : (j : Fin m) → (Fin (S_fam j).n → ℝ) × ℝ → (Fin N.n → ℝ),
        IsPECSSepBicollaredSurf N B_in B_out m S_fam ι_fam bic_norm U_in U_out ∧
        (∃ w₀ ∈ N.carrier, pecsLinEval u_N w₀ ∈ Set.Ioo c_in c_out ∧
          w₀ ∉ ⋃ j : Fin m, bic_norm j '' ((S_fam j).carrier ×ˢ Set.Icc (-2 : ℝ) 2)) ∧
        (∀ j : Fin m, ∀ q ∈ (S_fam j).carrier ×ˢ Set.Icc (-2 : ℝ) 2,
          pecsLinEval u_N (bic_norm j q) ∈ Set.Ioo c_in c_out) ∧
        Set.MapsTo γ₀ (Set.Icc (0 : ℝ) 1)
          (bic_norm j_a '' ((S_fam j_a).carrier ×ˢ {(1 : ℝ)})) ∧
        ¬ IsZHNullhomotopicLoopIn
          (bic_norm j_a '' ((S_fam j_a).carrier ×ˢ {(1 : ℝ)})) γ₀ ∧
        IsZHNullhomotopicLoopIn
          ({w ∈ N.carrier | pecsLinEval u_N w ∈ Set.Ioo c_in c_out} \
            (⋃ j : Fin m, bic_norm j '' ((S_fam j).carrier ×ˢ Set.Ioo (-1 : ℝ) 1)))
          γ₀ := by
    rcases hσ with rfl | rfl
    · classical
      let bic_norm : (j : Fin m) → (Fin (S_fam j).n → ℝ) × ℝ → (Fin N.n → ℝ) :=
        fun j q => if j = j_a then bic_fam j (q.1, -q.2) else bic_fam j q
      have hImg_symm : ∀ (j : Fin m) (I : Set ℝ), (∀ s : ℝ, -s ∈ I ↔ s ∈ I) →
          bic_norm j '' ((S_fam j).carrier ×ˢ I) = bic_fam j '' ((S_fam j).carrier ×ˢ I) := by
        intro j I hI
        by_cases hj : j = j_a
        · subst j
          ext w
          constructor
          · rintro ⟨⟨u, s⟩, ⟨hu, hs⟩, rfl⟩
            exact ⟨(u, -s), ⟨hu, (hI s).mpr hs⟩, by simp [bic_norm]⟩
          · rintro ⟨⟨u, s⟩, ⟨hu, hs⟩, rfl⟩
            exact ⟨(u, -s), ⟨hu, (hI s).mpr hs⟩, by simp [bic_norm]⟩
        · ext w
          simp [bic_norm, hj]
      have hImg_neg_ja : ∀ I : Set ℝ,
          bic_norm j_a '' ((S_fam j_a).carrier ×ˢ I) =
            bic_fam j_a '' ((S_fam j_a).carrier ×ˢ {s : ℝ | -s ∈ I}) := by
        intro I
        ext w
        constructor
        · rintro ⟨⟨u, s⟩, ⟨hu, hs⟩, rfl⟩
          exact ⟨(u, -s), ⟨hu, by simpa using hs⟩, by simp [bic_norm]⟩
        · rintro ⟨⟨u, s⟩, ⟨hu, hs⟩, rfl⟩
          exact ⟨(u, -s), ⟨hu, hs⟩, by simp [bic_norm]⟩
      have hImg_pos1 :
          bic_norm j_a '' ((S_fam j_a).carrier ×ˢ {(1 : ℝ)}) =
            bic_fam j_a '' ((S_fam j_a).carrier ×ˢ {(-1 : ℝ)}) := by
        rw [hImg_neg_ja]
        congr 2
        ext s
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor <;> (intro h; linarith)
      have hIcc2_eq : ∀ j : Fin m,
          bic_norm j '' ((S_fam j).carrier ×ˢ Set.Icc (-2 : ℝ) 2) =
            bic_fam j '' ((S_fam j).carrier ×ˢ Set.Icc (-2 : ℝ) 2) :=
        fun j => hImg_symm j _ (fun s => by simp only [Set.mem_Icc]; constructor <;> (intro h; exact ⟨by linarith, by linarith⟩))
      have hIoo1_eq : ∀ j : Fin m,
          bic_norm j '' ((S_fam j).carrier ×ˢ Set.Ioo (-1 : ℝ) 1) =
            bic_fam j '' ((S_fam j).carrier ×ˢ Set.Ioo (-1 : ℝ) 1) :=
        fun j => hImg_symm j _ (fun s => by simp only [Set.mem_Ioo]; constructor <;> (intro h; exact ⟨by linarith, by linarith⟩))
      have hIoo2_eq : ∀ j : Fin m,
          bic_norm j '' ((S_fam j).carrier ×ˢ Set.Ioo (-2 : ℝ) 2) =
            bic_fam j '' ((S_fam j).carrier ×ˢ Set.Ioo (-2 : ℝ) 2) :=
        fun j => hImg_symm j _ (fun s => by simp only [Set.mem_Ioo]; constructor <;> (intro h; exact ⟨by linarith, by linarith⟩))
      have hRefl_invol : ∀ x : R3, reflectZ (reflectZ x) = x := by
        intro x; ext i; fin_cases i <;> simp [reflectZ]
      have hRefl_norm : ∀ x : R3, ‖reflectZ x‖ = ‖x‖ := by
        intro x
        have hsq : ‖reflectZ x‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, Fin.sum_univ_three]
          simp [reflectZ]
        nlinarith [norm_nonneg (reflectZ x), norm_nonneg x]
      let eRefl : R3 ≃ₗᵢ[ℝ] R3 := {
        toFun := reflectZ
        map_add' := fun x y => by ext i; fin_cases i <;> (simp [reflectZ]; try ring)
        map_smul' := fun c x => by ext i; fin_cases i <;> simp [reflectZ]
        invFun := reflectZ
        left_inv := hRefl_invol
        right_inv := hRefl_invol
        norm_map' := hRefl_norm
      }
      let hHomeo : R3 ≃ₜ R3 := eRefl.toHomeomorph
      have hInner_refl : ∀ p x : R3, inner ℝ (reflectZ p) x = inner ℝ p (reflectZ x) := by
        intro p x
        rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
        simp [reflectZ]
      obtain ⟨hCl_in, hCl_out, hDisj_B, hUnion_B, hOpen_U, hDisj_U, hCompl_U,
        hSub_in, hSub_out, hSurf10, hDisj_bic, hSides_bic⟩ := hSep
      have hSep_norm : IsPECSSepBicollaredSurf N B_in B_out m S_fam ι_fam bic_norm U_in U_out := by
        refine ⟨hCl_in, hCl_out, hDisj_B, hUnion_B, hOpen_U, hDisj_U, hCompl_U,
          hSub_in, hSub_out, ?_, ?_, ?_⟩
        · intro j
          by_cases hj : j = j_a
          · subst j
            obtain ⟨hOri, hPre, hInj_ι, hTri_tet, hCont_b, hInj_b, hMaps_b,
              hBic0, hOp1, hOp2, hPA_prism, hSlice⟩ := hSurf10 j_a
            have hBic_eq : bic_norm j_a = fun q => bic_fam j_a (q.1, -q.2) := by
              funext q; simp [bic_norm]
            have hMaps_neg2 : Set.MapsTo (fun q : (Fin (S_fam j_a).n → ℝ) × ℝ => (q.1, -q.2))
                ((S_fam j_a).carrier ×ˢ Set.Icc (-2 : ℝ) 2)
                ((S_fam j_a).carrier ×ˢ Set.Icc (-2 : ℝ) 2) :=
              fun q hq => ⟨hq.1, by linarith [hq.2.2], by linarith [hq.2.1]⟩
            refine ⟨hOri, hPre, hInj_ι, hTri_tet, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hBic_eq]
              exact hCont_b.comp (continuous_fst.prodMk continuous_snd.neg).continuousOn hMaps_neg2
            · rw [hBic_eq]
              intro q₁ hq₁ q₂ hq₂ hEq
              rcases Prod.mk.inj (hInj_b (hMaps_neg2 hq₁) (hMaps_neg2 hq₂) hEq) with ⟨hfst, hsnd⟩
              exact Prod.ext hfst (by linarith)
            · rw [hBic_eq]
              exact hMaps_b.comp hMaps_neg2
            · intro u hu
              simp [bic_norm, hBic0 u hu]
            · rwa [hIoo1_eq j_a]
            · rwa [hIoo2_eq j_a]
            · intro f hf
              have hMaps_prism : Set.MapsTo reflectZ (pecsStdTriPrism3 (-2) 2) (pecsStdTriPrism3 (-2) 2) := by
                rintro x ⟨hx0, hx1, hsum, hlo, hhi⟩
                have hr0 : (reflectZ x) 0 = x 0 := by simp [reflectZ]
                have hr1 : (reflectZ x) 1 = x 1 := by simp [reflectZ]
                have hr2 : (reflectZ x) 2 = -(x 2) := by simp [reflectZ]
                refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
              have hFun_eq : (fun x : R3 => bic_norm j_a (pecsStdTriEmbed (S_fam j_a).n f x, x 2)) =
                  (fun y : R3 => bic_fam j_a (pecsStdTriEmbed (S_fam j_a).n f y, y 2)) ∘ reflectZ := by
                funext x
                have hr0 : (reflectZ x) 0 = x 0 := by simp [reflectZ]
                have hr1 : (reflectZ x) 1 = x 1 := by simp [reflectZ]
                have hr2 : (reflectZ x) 2 = -(x 2) := by simp [reflectZ]
                dsimp only [Function.comp_apply, bic_norm, pecsStdTriEmbed]
                rw [if_pos rfl, hr0, hr1, hr2]
              rw [hFun_eq]
              rcases hPA_prism f hf with ⟨hCont_ψ, cells, hPart, hAff⟩
              refine ⟨hCont_ψ.comp hHomeo.continuous.continuousOn hMaps_prism,
                cells.map reflectZPolyCell, ?_, ?_⟩
              · have hCell_eq : ∀ H : PolyCell3, polyCellSet (reflectZPolyCell H) = hHomeo '' polyCellSet H := by
                  intro H
                  ext x
                  constructor
                  · intro hx
                    refine ⟨reflectZ x, ?_, hRefl_invol x⟩
                    intro p hp
                    rw [← hInner_refl p.1 x]
                    exact hx (reflectZ p.1, p.2) (List.mem_map_of_mem hp)
                  · rintro ⟨y, hy, rfl⟩
                    intro q hq
                    rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
                    change inner ℝ (reflectZ p.1) (reflectZ y) ≤ p.2
                    rw [hInner_refl p.1 (reflectZ y), hRefl_invol y]
                    exact hy p hp
                refine ⟨?_, ?_, ?_⟩
                · intro H' hH'
                  rcases List.mem_map.mp hH' with ⟨H, hH, rfl⟩
                  rw [hCell_eq H, ← hHomeo.image_interior]
                  exact (hPart.1 H hH).image hHomeo
                · intro i j hij
                  have hi_lt : i.val < cells.length := by simpa using i.isLt
                  have hj_lt : j.val < cells.length := by simpa using j.isLt
                  have hij' : (⟨i.val, hi_lt⟩ : Fin cells.length) ≠ ⟨j.val, hj_lt⟩ := by
                    intro hEq; apply hij; exact Fin.ext (Fin.mk.inj hEq)
                  have hgi : (cells.map reflectZPolyCell)[i] = reflectZPolyCell (cells[i.val]'hi_lt) := by simp
                  have hgj : (cells.map reflectZPolyCell)[j] = reflectZPolyCell (cells[j.val]'hj_lt) := by simp
                  rw [hgi, hgj, hCell_eq, hCell_eq, ← hHomeo.image_interior, ← hHomeo.image_interior]
                  exact Set.disjoint_image_of_injective hHomeo.injective
                    (hPart.2.1 ⟨i.val, hi_lt⟩ ⟨j.val, hj_lt⟩ hij')
                · ext x
                  simp only [Set.mem_ofPred_eq, List.mem_map]
                  constructor
                  · intro hx
                    have hrx : reflectZ x ∈ pecsStdTriPrism3 (-2) 2 := hMaps_prism hx
                    rw [hPart.2.2] at hrx
                    rcases hrx with ⟨H, hH, hmem⟩
                    refine ⟨reflectZPolyCell H, ⟨H, hH, rfl⟩, ?_⟩
                    rw [hCell_eq H]
                    exact ⟨reflectZ x, hmem, hRefl_invol x⟩
                  · rintro ⟨_, ⟨H, hH, rfl⟩, hx⟩
                    rw [hCell_eq H] at hx
                    rcases hx with ⟨y, hy, rfl⟩
                    have hyP : y ∈ pecsStdTriPrism3 (-2) 2 := by rw [hPart.2.2]; exact ⟨H, hH, hy⟩
                    exact hMaps_prism hyP
              · intro H' hH'
                rcases List.mem_map.mp hH' with ⟨H, hH, rfl⟩
                rcases hAff H hH with ⟨A, hEqA⟩
                refine ⟨A.comp eRefl.toLinearMap.toAffineMap, ?_⟩
                intro x hx
                have hrx : reflectZ x ∈ polyCellSet H := by
                  intro p hp
                  rw [← hInner_refl p.1 x]
                  exact hx (reflectZ p.1, p.2) (List.mem_map_of_mem hp)
                exact hEqA hrx
            · intro s₀' hs₀'
              let s₀ : ℝ := -s₀'
              have hs₀ : s₀ ∈ ({(-1 : ℝ), 0, 1} : Set ℝ) := by
                rcases hs₀' with rfl | rfl | rfl <;> simp [s₀]
              have hs₀_bounds : -1 ≤ s₀ ∧ s₀ ≤ 1 := by
                rcases hs₀' with rfl | rfl | rfl <;> (dsimp [s₀]; constructor <;> norm_num)
              have hSing_eq : bic_norm j_a '' ((S_fam j_a).carrier ×ˢ {s₀'}) =
                  bic_fam j_a '' ((S_fam j_a).carrier ×ˢ {s₀}) := by
                rw [hImg_neg_ja]
                congr 2; ext t
                simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, s₀]
                constructor <;> (intro h; linarith)
              have hBand_eq : bic_norm j_a '' ((S_fam j_a).carrier ×ˢ Set.Icc (s₀' - 1) (s₀' + 1)) =
                  bic_fam j_a '' ((S_fam j_a).carrier ×ˢ Set.Icc (s₀ - 1) (s₀ + 1)) := by
                rw [hImg_neg_ja]
                congr 2; ext t
                simp only [Set.mem_ofPred_eq, Set.mem_Icc, s₀]
                constructor <;> (intro h; exact ⟨by linarith [h.2], by linarith [h.1]⟩)
              have hHalf_eq : bic_norm j_a '' ((S_fam j_a).carrier ×ˢ Set.Icc s₀' (s₀' + 1)) =
                  bic_fam j_a '' ((S_fam j_a).carrier ×ˢ Set.Icc (s₀ - 1) s₀) := by
                rw [hImg_neg_ja]
                congr 2; ext t
                simp only [Set.mem_ofPred_eq, Set.mem_Icc, s₀]
                constructor <;> (intro h; exact ⟨by linarith [h.2], by linarith [h.1]⟩)
              rcases hSlice s₀ hs₀ with ⟨hDisj_s₀, hStar_s₀⟩
              refine ⟨?_, ?_⟩
              · intro t ht
                rw [hSing_eq]
                exact hDisj_s₀ t ht
              · intro v hv
                rw [hSing_eq] at hv
                rcases hStar_s₀ v hv with ⟨hSub_star, slicePos, hv0, hInj_sl, hZero_sl, hPos_sl, ε, hε_pos, hBall_sl⟩
                refine ⟨by rwa [hBand_eq], fun i => reflectZ (slicePos i), ?_, ?_, ?_, ?_, ε, hε_pos, ?_⟩
                · dsimp only; rw [hv0]; ext i; fin_cases i <;> simp [reflectZ]
                · have hMap_eq : ∀ w : Fin N.n → ℝ,
                      (∑ i : Fin N.n, w i • reflectZ (slicePos i)) =
                        reflectZ (∑ i : Fin N.n, w i • slicePos i) := by
                    intro w
                    change ∑ i : Fin N.n, w i • eRefl (slicePos i) = eRefl (∑ i : Fin N.n, w i • slicePos i)
                    rw [map_sum]
                    exact Finset.sum_congr rfl fun i _ => (eRefl.map_smul (w i) (slicePos i)).symm
                  intro w₁ hw₁ w₂ hw₂ hEq
                  dsimp only at hEq
                  rw [hMap_eq w₁, hMap_eq w₂] at hEq
                  exact hInj_sl hw₁ hw₂ (eRefl.injective hEq)
                · intro w hw
                  have hMap2 : (∑ i : Fin N.n, w i • reflectZ (slicePos i)) 2 =
                      -((∑ i : Fin N.n, w i • slicePos i) 2) := by
                    have hMap_eq : (∑ i : Fin N.n, w i • reflectZ (slicePos i)) =
                        reflectZ (∑ i : Fin N.n, w i • slicePos i) := by
                      change ∑ i : Fin N.n, w i • eRefl (slicePos i) = eRefl (∑ i : Fin N.n, w i • slicePos i)
                      rw [map_sum]
                      exact Finset.sum_congr rfl fun i _ => (eRefl.map_smul (w i) (slicePos i)).symm
                    rw [hMap_eq]; simp [reflectZ]
                  rw [hMap2, neg_eq_zero, hSing_eq]
                  exact hZero_sl w hw
                · intro w hw
                  have hMap2 : (∑ i : Fin N.n, w i • reflectZ (slicePos i)) 2 =
                      -((∑ i : Fin N.n, w i • slicePos i) 2) := by
                    have hMap_eq : (∑ i : Fin N.n, w i • reflectZ (slicePos i)) =
                        reflectZ (∑ i : Fin N.n, w i • slicePos i) := by
                      change ∑ i : Fin N.n, w i • eRefl (slicePos i) = eRefl (∑ i : Fin N.n, w i • slicePos i)
                      rw [map_sum]
                      exact Finset.sum_congr rfl fun i _ => (eRefl.map_smul (w i) (slicePos i)).symm
                    rw [hMap_eq]; simp [reflectZ]
                  rw [hMap2, hHalf_eq]
                  set z := (∑ i : Fin N.n, w i • slicePos i) 2
                  constructor
                  · intro hz_neg
                    have hz_le : z ≤ 0 := by linarith
                    rcases eq_or_lt_of_le hz_le with hz0 | hz_lt
                    · rcases (hZero_sl w hw).mp hz0 with ⟨⟨u, t⟩, ⟨hu, ht_eq⟩, hw_eq⟩
                      have ht_s₀ : t = s₀ := ht_eq
                      exact ⟨(u, s₀), ⟨hu, by linarith, le_rfl⟩, ht_s₀ ▸ hw_eq⟩
                    · rcases hSub_star hw with ⟨⟨u, t⟩, ⟨hu, ht_lo, ht_hi⟩, hw_eq⟩
                      have hnot_ge : ¬ (0 ≤ z) := by linarith
                      have hnot_mem : w ∉ bic_fam j_a '' ((S_fam j_a).carrier ×ˢ Set.Icc s₀ (s₀ + 1)) :=
                        fun hm => hnot_ge ((hPos_sl w hw).mpr hm)
                      have ht_le : t ≤ s₀ := by
                        by_contra hgt
                        exact hnot_mem ⟨(u, t), ⟨hu, by linarith, ht_hi⟩, hw_eq⟩
                      exact ⟨(u, t), ⟨hu, ht_lo, ht_le⟩, hw_eq⟩
                  · rintro ⟨⟨u', t'⟩, ⟨hu', ht'_lo, ht'_hi⟩, hw_eq'⟩
                    by_contra hnot
                    have hz_pos : 0 < z := by linarith
                    have hz_nonneg : 0 ≤ z := le_of_lt hz_pos
                    rcases (hPos_sl w hw).mp hz_nonneg with ⟨⟨u'', t''⟩, ⟨hu'', ht''_lo, ht''_hi⟩, hw_eq''⟩
                    have hq' : (u', t') ∈ (S_fam j_a).carrier ×ˢ Set.Icc (-2 : ℝ) 2 :=
                      ⟨hu', by linarith [hs₀_bounds.1], by linarith [hs₀_bounds.2]⟩
                    have hq'' : (u'', t'') ∈ (S_fam j_a).carrier ×ˢ Set.Icc (-2 : ℝ) 2 :=
                      ⟨hu'', by linarith [hs₀_bounds.1], by linarith [hs₀_bounds.2]⟩
                    have hpair := hInj_b hq' hq'' (hw_eq'.trans hw_eq''.symm)
                    have ht_eq : t' = t'' := congrArg Prod.snd hpair
                    have ht_s₀ : t' = s₀ := by linarith
                    have hw_sing : w ∈ bic_fam j_a '' ((S_fam j_a).carrier ×ˢ {s₀}) :=
                      ⟨(u', s₀), ⟨hu', rfl⟩, ht_s₀ ▸ hw_eq'⟩
                    have hz0 : z = 0 := (hZero_sl w hw).mpr hw_sing
                    linarith
                · intro x hx
                  have hrx : reflectZ x ∈ Metric.ball (0 : R3) ε := by
                    rw [Metric.mem_ball, dist_zero_right, hRefl_norm]
                    simpa [Metric.mem_ball, dist_zero_right] using hx
                  rcases hBall_sl hrx with ⟨w, hw, hw_eq⟩
                  refine ⟨w, hw, ?_⟩
                  have hMap_eq : (∑ i : Fin N.n, w i • reflectZ (slicePos i)) =
                      reflectZ (∑ i : Fin N.n, w i • slicePos i) := by
                    change ∑ i : Fin N.n, w i • eRefl (slicePos i) = eRefl (∑ i : Fin N.n, w i • slicePos i)
                    rw [map_sum]
                    exact Finset.sum_congr rfl fun i _ => (eRefl.map_smul (w i) (slicePos i)).symm
                  dsimp only at hw_eq ⊢
                  rw [hMap_eq, hw_eq, hRefl_invol]
          · have hEq_j : bic_norm j = bic_fam j := by funext q; simp [bic_norm, hj]
            rw [hEq_j]
            exact hSurf10 j
        · intro j₁ j₂ hne
          rw [hIcc2_eq j₁, hIcc2_eq j₂]
          exact hDisj_bic j₁ j₂ hne
        · intro j
          by_cases hj : j = j_a
          · subst j
            rcases hSides_bic j_a with hSide1 | hSide2
            · right
              intro u hu
              refine ⟨?_, ?_⟩
              · intro s hs
                have hns : -s ∈ Set.Ioc (0 : ℝ) 2 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
                simpa [bic_norm] using (hSide1 u hu).2 (-s) hns
              · intro s hs
                have hns : -s ∈ Set.Ico (-2 : ℝ) 0 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
                simpa [bic_norm] using (hSide1 u hu).1 (-s) hns
            · left
              intro u hu
              refine ⟨?_, ?_⟩
              · intro s hs
                have hns : -s ∈ Set.Ioc (0 : ℝ) 2 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
                simpa [bic_norm] using (hSide2 u hu).2 (-s) hns
              · intro s hs
                have hns : -s ∈ Set.Ico (-2 : ℝ) 0 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
                simpa [bic_norm] using (hSide2 u hu).1 (-s) hns
          · have hEq_j : bic_norm j = bic_fam j := by funext q; simp [bic_norm, hj]
            rw [hEq_j]
            exact hSides_bic j
      refine ⟨bic_norm, hSep_norm, ?_, ?_, ?_, ?_, ?_⟩
      · rcases hw₀_ex with ⟨w₀, hw₀_carr, hw₀_eval, hw₀_not⟩
        refine ⟨w₀, hw₀_carr, hw₀_eval, ?_⟩
        intro hw₀_mem
        apply hw₀_not
        rcases Set.mem_iUnion.mp hw₀_mem with ⟨j, hj_mem⟩
        rw [hIcc2_eq j] at hj_mem
        exact Set.mem_iUnion.mpr ⟨j, hj_mem⟩
      · intro j q hq
        by_cases hj : j = j_a
        · subst j
          simp only [bic_norm, ↓reduceIte]
          exact hBic_in j_a (q.1, -q.2) ⟨hq.1, by linarith [hq.2.2], by linarith [hq.2.1]⟩
        · simp only [bic_norm, hj, ↓reduceIte]
          exact hBic_in j q hq
      · rwa [hImg_pos1]
      · rwa [hImg_pos1]
      · have hUnion_eq :
            (⋃ j : Fin m, bic_norm j '' ((S_fam j).carrier ×ˢ Set.Ioo (-1 : ℝ) 1)) =
              ⋃ j : Fin m, bic_fam j '' ((S_fam j).carrier ×ˢ Set.Ioo (-1 : ℝ) 1) :=
          Set.iUnion_congr hIoo1_eq
        rwa [hUnion_eq]
    · exact ⟨bic_fam, hSep, hw₀_ex, hBic_in, hMaps_γ₀, hNotNull_γ₀, hNull_γ₀⟩

  obtain ⟨bic_norm, hSep_norm, hw₀_norm, hBic_norm, hMaps_norm, hNotNull_norm, hNull_norm⟩ :=
    hNormExists

  
  have hOrientU :
      ∃ U_pos U_neg : Set (Fin N.n → ℝ),
        ((U_pos = U_out ∧ U_neg = U_in) ∨ (U_pos = U_in ∧ U_neg = U_out)) ∧
        (∀ u ∈ (S_fam j_a).carrier,
          (∀ s ∈ Set.Ico (-2 : ℝ) 0, bic_norm j_a (u, s) ∈ U_neg) ∧
          (∀ s ∈ Set.Ioc (0 : ℝ) 2, bic_norm j_a (u, s) ∈ U_pos)) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hSides_norm⟩ := hSep_norm
    rcases hSides_norm j_a with h1 | h2
    · exact ⟨U_out, U_in, Or.inl ⟨rfl, rfl⟩, h1⟩
    · exact ⟨U_in, U_out, Or.inr ⟨rfl, rfl⟩, h2⟩
  obtain ⟨U_pos, U_neg, hU_pair, hSides_ja⟩ := hOrientU

  
  obtain ⟨hUpgrade, hCutHandle⟩ := ssbc_star_affine_upgrade_and_cut_handle
  obtain ⟨E_N, hHandle⟩ :=
    hCutHandle N B_in B_out m S_fam ι_fam bic_norm U_in U_out u_N c_in c_out j_a γ₀
      hLoop hStarN hSep_norm hBin_lt hBout_gt hw₀_norm hBic_norm
      hCont_γ₀ hPer_γ₀ hMaps_norm hNotNull_norm hNull_norm

  
  obtain ⟨E_hat, X_0, S_all, U_pos_new, U_neg_new, B_all, π_surf, τ_B, Λ, hColSys⟩ :=
    ssbc_cup_plug_bicollar_and_rescaled_separation
      N B_in B_out m S_fam ι_fam bic_norm U_in U_out U_pos U_neg u_N c_in c_out j_a E_N
      hStarN hSep_norm hBic_norm hU_pair hSides_ja hHandle

  
  obtain ⟨N', π', m', S_fam', ι_fam', bic_fam', U_in', U_out', origIdx, S_orig_a, ι_orig_a,
    hStarN', hInj_π', hCarr_π', hBdry_π', hRef_π', hSep', hBic',
    hOri_origA, hPre_origA, hInj_origA, hMaps_origA, hCarr_origA, hTri_origA,
    hInact_S', hUnion_X0, hLid_sub, hTriDich⟩ :=
    ssbc_global_arrangement_refinement_and_surgered_slices
      hUpgrade N B_in B_out m S_fam ι_fam bic_norm U_in U_out U_pos U_neg u_N c_in c_out j_a
      E_N E_hat X_0 S_all U_pos_new U_neg_new B_all π_surf τ_B Λ
      hStarN hSep_norm hU_pair hColSys

  
  obtain ⟨hPA_Ehat, hInj_Ehat, hEhat_cube, _, hEhat_ann, _, hWall_fwd, hWall_conv,
    _, _, hX0_eq, _⟩ := hColSys
  obtain ⟨_, _, _, _, _, _, _, _, _, hSurf10_norm, _, _⟩ := hSep_norm
  have hSurf10' := hSep'.2.2.2.2.2.2.2.2.2.1
  have hDisj_bic' := hSep'.2.2.2.2.2.2.2.2.2.2.1

  have hCompSurf : ∀ S : PBTCCombSurf2, IsCompact S.carrier := by
    intro S
    classical
    have hSimp : ∀ s : Finset (Fin S.n), IsCompact (zhSimplexCarrier S.n s) := by
      intro s
      have hClosed : IsClosed (zhSimplexCarrier S.n s) := by
        have h1 : IsClosed {w : Fin S.n → ℝ | ∀ i : Fin S.n, 0 ≤ w i} := by
          rw [Set.ofPred_forall]
          exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
        have h2 : IsClosed {w : Fin S.n → ℝ | ∑ i : Fin S.n, w i = 1} :=
          isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
        have h3 : IsClosed {w : Fin S.n → ℝ | ∀ i : Fin S.n, i ∉ s → w i = 0} := by
          rw [Set.ofPred_forall]
          refine isClosed_iInter fun i => ?_
          by_cases hi : i ∈ s
          · have hEq : {w : Fin S.n → ℝ | i ∉ s → w i = 0} = Set.univ := by ext w; simp [hi]
            rw [hEq]; exact isClosed_univ
          · have hEq : {w : Fin S.n → ℝ | i ∉ s → w i = 0} = {w : Fin S.n → ℝ | w i = 0} := by
              ext w; simp [hi]
            rw [hEq]; exact isClosed_eq (continuous_apply i) continuous_const
        exact h1.inter (h2.inter h3)
      refine IsCompact.of_isClosed_subset
        (isCompact_univ_pi fun _ : Fin S.n => isCompact_Icc (a := (0 : ℝ)) (b := 1)) hClosed ?_
      rintro w ⟨hw0, hw1, _⟩ i _
      exact ⟨hw0 i, hw1 ▸ Finset.single_le_sum (fun j _ => hw0 j) (Finset.mem_univ i)⟩
    have hEq : S.carrier = ⋃ f ∈ S.tris.toFinset, zhSimplexCarrier S.n (pbtcTriFinset f) := by
      ext w; simp [PBTCCombSurf2.carrier]
    rw [hEq]
    exact S.tris.toFinset.finite_toSet.isCompact_biUnion fun f _ => hSimp (pbtcTriFinset f)

  have hCollarLoopTransfer :
      ∀ z_sgn ∈ ({(-1 : ℝ), 1} : Set ℝ), ∀ γ_lid : ℝ → (Fin N.n → ℝ),
        (∀ t ∈ Set.Icc (0 : ℝ) 1,
          γ_lid t = E_hat (BraidClosure.mkR3
            ((3 / 2 : ℝ) * zhSqRim t 0) ((3 / 2 : ℝ) * zhSqRim t 1) (z_sgn * (1 / 2 : ℝ)))) →
        IsZHNullhomotopicLoopIn (pbtcPushLinear (ι_fam j_a) '' (S_fam j_a).carrier) γ_lid →
        IsZHNullhomotopicLoopIn (bic_norm j_a '' ((S_fam j_a).carrier ×ˢ {(1 : ℝ)}))
          (fun t => E_N (zhSqRim t)) := by
    intro z_sgn hz γ_lid hγ_lid hNull_lid
    obtain ⟨_, _, _, _, hCont_ba, hInj_ba, _, hBic0_a, _, _, _, _⟩ := hSurf10_norm j_a
    have hEN_rim : ∀ x ∈ closedCube3 1, max (|x 0|) (|x 1|) = 1 →
        E_N x ∈ bic_norm j_a '' ((S_fam j_a).carrier ×ˢ {(1 : ℝ)}) :=
      hHandle.2.2.2.2.2.1
    have hContMk : ∀ {α : Type} [TopologicalSpace α] (f g h : α → ℝ),
        Continuous f → Continuous g → Continuous h →
          Continuous (fun a => BraidClosure.mkR3 (f a) (g a) (h a)) := by
      intro α _ f g h hf hg hh
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i <;> simpa [BraidClosure.mkR3]
    have hRim1 : Continuous (fun t : ℝ =>
        if t ≤ 3 / 4 then BraidClosure.mkR3 (-1) (5 - 8 * t) 0
        else BraidClosure.mkR3 (-7 + 8 * t) (-1) 0) := by
      refine continuous_if_le continuous_id continuous_const
        (hContMk _ _ _ (by fun_prop) (by fun_prop) (by fun_prop)).continuousOn
        (hContMk _ _ _ (by fun_prop) (by fun_prop) (by fun_prop)).continuousOn ?_
      intro t ht
      have ht' : t = 3 / 4 := ht
      rw [ht']; ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> norm_num
    have hRim2 : Continuous (fun t : ℝ =>
        if t ≤ 1 / 2 then BraidClosure.mkR3 (3 - 8 * t) 1 0
        else if t ≤ 3 / 4 then BraidClosure.mkR3 (-1) (5 - 8 * t) 0
        else BraidClosure.mkR3 (-7 + 8 * t) (-1) 0) := by
      refine continuous_if_le continuous_id continuous_const
        (hContMk _ _ _ (by fun_prop) (by fun_prop) (by fun_prop)).continuousOn
        hRim1.continuousOn ?_
      intro t ht
      have ht' : t = 1 / 2 := ht
      rw [ht']; ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> norm_num
    have hCont_rim : Continuous zhSqRim := by
      unfold zhSqRim
      refine continuous_if_le continuous_id continuous_const
        (hContMk _ _ _ (by fun_prop) (by fun_prop) (by fun_prop)).continuousOn
        hRim2.continuousOn ?_
      intro t ht
      have ht' : t = 1 / 4 := ht
      rw [ht']; ext i; fin_cases i <;> simp [BraidClosure.mkR3] <;> norm_num
    have hRim_per : zhSqRim 0 = zhSqRim 1 := by
      ext i; fin_cases i <;> simp [zhSqRim, BraidClosure.mkR3] <;> norm_num
    have hRim_spec : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        max (|zhSqRim t 0|) (|zhSqRim t 1|) = 1 ∧ zhSqRim t 2 = 0 := by
      rintro t ⟨ht0, ht1⟩
      unfold zhSqRim
      split_ifs with h14 h12 h34
      · have h0 : BraidClosure.mkR3 1 (-1 + 8 * t) 0 0 = 1 := by simp [BraidClosure.mkR3]
        have h1' : BraidClosure.mkR3 1 (-1 + 8 * t) 0 1 = -1 + 8 * t := by simp [BraidClosure.mkR3]
        have h2' : BraidClosure.mkR3 1 (-1 + 8 * t) 0 2 = 0 := by simp [BraidClosure.mkR3]
        rw [h0, h1', h2', abs_one]
        exact ⟨max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩), rfl⟩
      · have h0 : BraidClosure.mkR3 (3 - 8 * t) 1 0 0 = 3 - 8 * t := by simp [BraidClosure.mkR3]
        have h1' : BraidClosure.mkR3 (3 - 8 * t) 1 0 1 = 1 := by simp [BraidClosure.mkR3]
        have h2' : BraidClosure.mkR3 (3 - 8 * t) 1 0 2 = 0 := by simp [BraidClosure.mkR3]
        rw [h0, h1', h2', abs_one]
        exact ⟨max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩), rfl⟩
      · have h0 : BraidClosure.mkR3 (-1) (5 - 8 * t) 0 0 = -1 := by simp [BraidClosure.mkR3]
        have h1' : BraidClosure.mkR3 (-1) (5 - 8 * t) 0 1 = 5 - 8 * t := by simp [BraidClosure.mkR3]
        have h2' : BraidClosure.mkR3 (-1) (5 - 8 * t) 0 2 = 0 := by simp [BraidClosure.mkR3]
        rw [h0, h1', h2', abs_neg, abs_one]
        exact ⟨max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩), rfl⟩
      · have h0 : BraidClosure.mkR3 (-7 + 8 * t) (-1) 0 0 = -7 + 8 * t := by simp [BraidClosure.mkR3]
        have h1' : BraidClosure.mkR3 (-7 + 8 * t) (-1) 0 1 = -1 := by simp [BraidClosure.mkR3]
        have h2' : BraidClosure.mkR3 (-7 + 8 * t) (-1) 0 2 = 0 := by simp [BraidClosure.mkR3]
        rw [h0, h1', h2', abs_neg, abs_one]
        exact ⟨max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩), rfl⟩
    let Dom : Set ((Fin (S_fam j_a).n → ℝ) × ℝ) := (S_fam j_a).carrier ×ˢ Set.Icc (-1 : ℝ) 1
    let K_col : Set (Fin N.n → ℝ) := bic_norm j_a '' Dom
    let S_pos1 : Set (Fin N.n → ℝ) := bic_norm j_a '' ((S_fam j_a).carrier ×ˢ {(1 : ℝ)})
    have hSub_Dom : Dom ⊆ (S_fam j_a).carrier ×ˢ Set.Icc (-2 : ℝ) 2 :=
      Set.prod_mono Set.Subset.rfl (fun _ hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    have hComp_Dom : IsCompact Dom := (hCompSurf (S_fam j_a)).prod isCompact_Icc
    have : CompactSpace ↥Dom := isCompact_iff_compactSpace.mp hComp_Dom
    let g_col : ↥Dom → ↥K_col := fun x => ⟨bic_norm j_a x.1, ⟨x.1, x.2, rfl⟩⟩
    have hBij_g : Function.Bijective g_col := by
      refine ⟨?_, ?_⟩
      · intro x y hxy
        exact Subtype.ext (hInj_ba (hSub_Dom x.2) (hSub_Dom y.2) (Subtype.ext_iff.mp hxy))
      · rintro ⟨w, q, hq, rfl⟩
        exact ⟨⟨q, hq⟩, rfl⟩
    have hCont_g : Continuous g_col :=
      ((hCont_ba.mono hSub_Dom).comp_continuous continuous_subtype_val (fun x => x.2)).subtype_mk _
    let e_col : ↥Dom ≃ ↥K_col := Equiv.ofBijective g_col hBij_g
    have hCont_esymm : Continuous e_col.symm :=
      (show Continuous ⇑e_col from hCont_g).continuous_symm_of_equiv_compact_to_t2
    let R_sub : ↥K_col → (Fin N.n → ℝ) := fun w => bic_norm j_a ((e_col.symm w).1.1, (1 : ℝ))
    have hCont_Rsub : Continuous R_sub := by
      have hCont_pair : Continuous (fun w : ↥K_col => ((e_col.symm w).1.1, (1 : ℝ))) :=
        ((continuous_subtype_val.comp hCont_esymm).fst).prodMk continuous_const
      exact (hCont_ba.mono hSub_Dom).comp_continuous hCont_pair
        (fun w => ⟨(e_col.symm w).2.1, by norm_num, by norm_num⟩)
    have hRsub_mem : ∀ w : ↥K_col, R_sub w ∈ S_pos1 :=
      fun w => ⟨((e_col.symm w).1.1, 1), ⟨(e_col.symm w).2.1, rfl⟩, rfl⟩
    have hRsub_fix : ∀ w : ↥K_col, w.1 ∈ S_pos1 → R_sub w = w.1 := by
      intro w hw
      rcases hw with ⟨⟨u, s⟩, ⟨hu, hs_eq⟩, hw_eq⟩
      have hs1 : s = 1 := hs_eq
      subst hs1
      let q : ↥Dom := ⟨(u, 1), ⟨hu, by norm_num, by norm_num⟩⟩
      have hEq_q : e_col q = w := Subtype.ext hw_eq
      have hSymm_q : e_col.symm w = q := by rw [← hEq_q, e_col.symm_apply_apply]
      dsimp [R_sub]
      rw [hSymm_q]
      exact hw_eq
    rcases hNull_lid with ⟨H₀, p₀, hp₀_orig, hCont_H₀, hMem_H₀, hPer_H₀, hEnds_H₀⟩
    have hOrig_sub_Kcol : pbtcPushLinear (ι_fam j_a) '' (S_fam j_a).carrier ⊆ K_col := by
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨(u, 0), ⟨hu, by norm_num, by norm_num⟩, hBic0_a u hu⟩
    let x_ann : ℝ → ℝ → R3 := fun α t =>
      BraidClosure.mkR3 ((1 + (1 - α) / 2) * zhSqRim t 0)
                        ((1 + (1 - α) / 2) * zhSqRim t 1)
                        ((1 - α) * z_sgn * (1 / 2))
    have hCont_xann : Continuous (fun p : ℝ × ℝ => x_ann p.1 p.2) := by
      have h0 : Continuous (fun t : ℝ => zhSqRim t 0) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).comp hCont_rim
      have h1 : Continuous (fun t : ℝ => zhSqRim t 1) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).comp hCont_rim
      exact hContMk
        (fun p : ℝ × ℝ => (1 + (1 - p.1) / 2) * zhSqRim p.2 0)
        (fun p : ℝ × ℝ => (1 + (1 - p.1) / 2) * zhSqRim p.2 1)
        (fun p : ℝ × ℝ => (1 - p.1) * z_sgn * (1 / 2))
        ((by fun_prop : Continuous fun p : ℝ × ℝ => 1 + (1 - p.1) / 2).mul (h0.comp continuous_snd))
        ((by fun_prop : Continuous fun p : ℝ × ℝ => 1 + (1 - p.1) / 2).mul (h1.comp continuous_snd))
        (((continuous_const.sub continuous_fst).mul continuous_const).mul continuous_const)
    have hxann_plug : ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        x_ann α t ∈ ssbcPlugBox ∧ 1 ≤ max (|(x_ann α t) 0|) (|(x_ann α t) 1|) := by
      rintro α ⟨hα0, hα1⟩ t ht
      have hr_pos : 0 ≤ 1 + (1 - α) / 2 := by linarith
      have hmax_rim := (hRim_spec t ht).1
      have hx0 : (x_ann α t) 0 = (1 + (1 - α) / 2) * zhSqRim t 0 := by simp [x_ann, BraidClosure.mkR3]
      have hx1 : (x_ann α t) 1 = (1 + (1 - α) / 2) * zhSqRim t 1 := by simp [x_ann, BraidClosure.mkR3]
      have hx2 : (x_ann α t) 2 = (1 - α) * z_sgn * (1 / 2) := by simp [x_ann, BraidClosure.mkR3]
      have hmax_x : max (|(x_ann α t) 0|) (|(x_ann α t) 1|) = 1 + (1 - α) / 2 := by
        rw [hx0, hx1, abs_mul, abs_mul, abs_of_nonneg hr_pos, ← mul_max_of_nonneg _ _ hr_pos,
          hmax_rim, mul_one]
      have hz_abs : |z_sgn| = 1 := by rcases hz with rfl | rfl <;> norm_num
      have hx2_abs : |(x_ann α t) 2| ≤ 1 := by
        rw [hx2, abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - α), hz_abs]
        norm_num; linarith
      exact ⟨⟨by rw [hmax_x]; linarith, hx2_abs⟩, by rw [hmax_x]; linarith⟩
    let Box : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
    let B_lo : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) 1
    let B_hi : Set (ℝ × ℝ) := Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
    let H_raw : ℝ × ℝ → (Fin N.n → ℝ) := fun p =>
      if p.1 ≤ 1 / 2 then E_hat (x_ann (1 - 2 * p.1) p.2) else H₀ (2 * p.1 - 1, p.2)
    have hBox_union : Box = B_lo ∪ B_hi := by
      ext ⟨s, t⟩
      simp only [Box, B_lo, B_hi, Set.mem_prod, Set.mem_union, Set.mem_Icc]
      constructor
      · rintro ⟨⟨hs0, hs1⟩, ht⟩
        by_cases hs : s ≤ 1 / 2
        · exact Or.inl ⟨⟨hs0, hs⟩, ht⟩
        · exact Or.inr ⟨⟨by linarith, hs1⟩, ht⟩
      · rintro (⟨⟨hs0, hs12⟩, ht⟩ | ⟨⟨hs12, hs1⟩, ht⟩)
        · exact ⟨⟨hs0, by linarith⟩, ht⟩
        · exact ⟨⟨by linarith, hs1⟩, ht⟩
    have hCont_Hraw : ContinuousOn H_raw Box := by
      rw [hBox_union]
      refine ContinuousOn.union_of_isClosed ?_ ?_
        (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc)
      · have hCont_lo : ContinuousOn (fun p : ℝ × ℝ => E_hat (x_ann (1 - 2 * p.1) p.2)) B_lo := by
          refine hPA_Ehat.1.comp
            (hCont_xann.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (1 - 2 * p.1, p.2))).continuousOn ?_
          rintro ⟨s, t⟩ ⟨⟨hs0, hs12⟩, ht⟩
          exact (hxann_plug (1 - 2 * s) ⟨by linarith, by linarith⟩ t ht).1
        exact hCont_lo.congr (fun p hp => ite_eq_left_iff.mpr fun hnot => False.elim (hnot hp.1.2))
      · have hCont_hi : ContinuousOn (fun p : ℝ × ℝ => H₀ (2 * p.1 - 1, p.2)) B_hi := by
          refine hCont_H₀.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (2 * p.1 - 1, p.2)).continuousOn ?_
          rintro ⟨s, t⟩ ⟨⟨hs12, hs1⟩, ht⟩
          exact ⟨⟨by linarith, by linarith⟩, ht⟩
        refine hCont_hi.congr (fun p hp => ?_)
        dsimp [H_raw]
        split_ifs with hle
        · have h1 : 1 - 2 * p.1 = 0 := by linarith [hp.1.1]
          have h2 : 2 * p.1 - 1 = 0 := by linarith [hp.1.1]
          rw [h1, h2, (hEnds_H₀ p.2 hp.2).1, hγ_lid p.2 hp.2]
          congr 1
          ext i
          fin_cases i <;> (dsimp [x_ann, BraidClosure.mkR3]; ring)
        · rfl
    have hMaps_Hraw : Set.MapsTo H_raw Box K_col := by
      rintro ⟨s, t⟩ ⟨⟨hs0, hs1⟩, ht⟩
      dsimp [H_raw]
      split_ifs with hs12
      · rcases hxann_plug (1 - 2 * s) ⟨by linarith, by linarith⟩ t ht with ⟨hPlug, hGe1⟩
        exact hEhat_ann _ hPlug hGe1
      · exact hOrig_sub_Kcol (hMem_H₀ (2 * s - 1) ⟨by linarith, by linarith⟩ t ht)
    let p_end : ↥K_col := ⟨p₀, hOrig_sub_Kcol hp₀_orig⟩
    classical
    let H_fin : ℝ × ℝ → (Fin N.n → ℝ) := fun p =>
      if hp : p ∈ Box then R_sub ⟨H_raw p, hMaps_Hraw hp⟩ else R_sub p_end
    have hCont_Hfin : ContinuousOn H_fin Box := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hEq_res : Box.domRestrict H_fin = fun x : ↥Box => R_sub ⟨H_raw x.1, hMaps_Hraw x.2⟩ := by
        funext x; exact dif_pos x.2
      rw [hEq_res]
      exact hCont_Rsub.comp ((continuousOn_iff_continuous_domRestrict.mp hCont_Hraw).subtype_mk _)
    refine ⟨H_fin, R_sub p_end, hRsub_mem p_end, hCont_Hfin, ?_, ?_, ?_⟩
    · intro s hs t ht
      have hp : (s, t) ∈ Box := ⟨hs, ht⟩
      change dite ((s, t) ∈ Box) _ _ ∈ S_pos1
      rw [dif_pos hp]
      exact hRsub_mem _
    · intro s hs
      have hp0 : (s, (0 : ℝ)) ∈ Box := ⟨hs, by norm_num, by norm_num⟩
      have hp1 : (s, (1 : ℝ)) ∈ Box := ⟨hs, by norm_num, by norm_num⟩
      have hRaw_eq : H_raw (s, 0) = H_raw (s, 1) := by
        dsimp [H_raw]
        split_ifs with hs12
        · congr 1; dsimp [x_ann]; rw [hRim_per]
        · exact hPer_H₀ (2 * s - 1) ⟨by linarith [hs.1], by linarith [hs.2]⟩
      change dite ((s, (0 : ℝ)) ∈ Box) _ _ = dite ((s, (1 : ℝ)) ∈ Box) _ _
      rw [dif_pos hp0, dif_pos hp1]
      congr 1
      exact Subtype.ext hRaw_eq
    · intro t ht
      have hp0 : ((0 : ℝ), t) ∈ Box := ⟨⟨by norm_num, by norm_num⟩, ht⟩
      have hp1 : ((1 : ℝ), t) ∈ Box := ⟨⟨by norm_num, by norm_num⟩, ht⟩
      constructor
      · change dite (((0 : ℝ), t) ∈ Box) _ _ = E_N (zhSqRim t)
        rw [dif_pos hp0]
        have hrim_cube : zhSqRim t ∈ closedCube3 1 := by
          intro i
          rcases hRim_spec t ht with ⟨hmax, hz0⟩
          fin_cases i
          · exact le_trans (le_max_left _ _) (le_of_eq hmax)
          · exact le_trans (le_max_right _ _) (le_of_eq hmax)
          · change |zhSqRim t 2| ≤ 1; rw [hz0]; norm_num
        have hxann1 : x_ann (1 - 2 * (0 : ℝ)) t = zhSqRim t := by
          ext i
          rcases hRim_spec t ht with ⟨_, hz0⟩
          fin_cases i
          · simp [x_ann, BraidClosure.mkR3]
          · simp [x_ann, BraidClosure.mkR3]
          · change (x_ann (1 - 2 * 0) t) 2 = zhSqRim t 2
            rw [hz0]; simp [x_ann, BraidClosure.mkR3]
        have hRaw0 : H_raw (0, t) = E_N (zhSqRim t) := by
          dsimp [H_raw]
          rw [if_pos (by norm_num : (0 : ℝ) ≤ 1 / 2), hxann1, hEhat_cube (zhSqRim t) hrim_cube]
        have hMem_pos1 : H_raw (0, t) ∈ S_pos1 := by
          rw [hRaw0]
          exact hEN_rim (zhSqRim t) hrim_cube (hRim_spec t ht).1
        exact (hRsub_fix ⟨H_raw (0, t), hMaps_Hraw hp0⟩ hMem_pos1).trans hRaw0
      · change dite (((1 : ℝ), t) ∈ Box) _ _ = R_sub p_end
        rw [dif_pos hp1]
        have hRaw1 : H_raw (1, t) = p₀ := by
          dsimp [H_raw]
          rw [if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 1 / 2))]
          have h21 : (2 : ℝ) * 1 - 1 = 1 := by norm_num
          rw [h21, (hEnds_H₀ t ht).2]
        congr 1
        exact Subtype.ext hRaw1

  
  have hS_props : ∀ j : Fin m,
      IsPBTCClosedOrientSurf2 (S_fam j) ∧
      IsPreconnected (S_fam j).carrier ∧
      Function.Injective (ι_fam j) ∧
      ContinuousOn (bic_norm j) ((S_fam j).carrier ×ˢ Set.Icc (-2 : ℝ) 2) ∧
      Set.InjOn (bic_norm j) ((S_fam j).carrier ×ˢ Set.Icc (-2 : ℝ) 2) ∧
      (∀ u ∈ (S_fam j).carrier, bic_norm j (u, 0) = pbtcPushLinear (ι_fam j) u) := by
    intro j
    obtain ⟨h1, h2, h3, _, h5, h6, _, h8, _, _, _, _⟩ := hSurf10_norm j
    exact ⟨h1, h2, h3, h5, h6, h8⟩

  have hS'_props : ∀ j' : Fin m',
      IsPBTCClosedOrientSurf2 (S_fam' j') ∧
      IsPreconnected (S_fam' j').carrier ∧
      Function.Injective (ι_fam' j') ∧
      Set.MapsTo (pbtcPushLinear (ι_fam' j')) (S_fam' j').carrier N'.carrier := by
    intro j'
    obtain ⟨h1, h2, h3, _, _, _, hMaps_b', hBic0', _, _, _, _⟩ := hSurf10' j'
    refine ⟨h1, h2, h3, ?_⟩
    intro u hu
    rw [← hBic0' u hu]
    exact (hMaps_b' ⟨hu, by norm_num, by norm_num⟩).1

  have hDisj_S' : ∀ j₁' j₂' : Fin m', j₁' ≠ j₂' →
      Disjoint (pbtcPushLinear (ι_fam' j₁') '' (S_fam' j₁').carrier)
               (pbtcPushLinear (ι_fam' j₂') '' (S_fam' j₂').carrier) := by
    intro j₁' j₂' hne
    have hSub : ∀ j' : Fin m',
        pbtcPushLinear (ι_fam' j') '' (S_fam' j').carrier ⊆
          bic_fam' j' '' ((S_fam' j').carrier ×ˢ Set.Icc (-2 : ℝ) 2) := by
      rintro j' _ ⟨u, hu, rfl⟩
      obtain ⟨_, _, _, _, _, _, _, hBic0', _, _, _, _⟩ := hSurf10' j'
      exact ⟨(u, 0), ⟨hu, by norm_num, by norm_num⟩, hBic0' u hu⟩
    exact (hDisj_bic' j₁' j₂' hne).mono (hSub j₁') (hSub j₂')

  have hMu_drop : pecsFamMu S_fam' < pecsFamMu S_fam :=
    ssbc_surgered_wall_euler_jump_and_mu_drop
      hSphereContr N N' π' m S_fam ι_fam bic_norm u_N c_in c_out j_a E_N E_hat X_0
      m' S_fam' ι_fam' origIdx S_orig_a ι_orig_a
      hInj_π' hS_props hMu_pos hHandle hPA_Ehat.1 hInj_Ehat hEhat_cube hWall_fwd hWall_conv
      hCollarLoopTransfer hS'_props hDisj_S'
      hOri_origA hPre_origA hInj_origA hMaps_origA hCarr_origA hTri_origA
      hInact_S' hUnion_X0 hX0_eq hLid_sub hTriDich

  exact ⟨N', π', m', S_fam', ι_fam', bic_fam', U_in', U_out',
    hStarN', hInj_π', hCarr_π', hBdry_π', hRef_π', hSep', hMu_drop, hBic'⟩


theorem pbtc_comb_2sphere_puncture_is_disk2 : ∀ (S : PBTCCombSurf2), IsPBTCComb2Sphere S →
      ∃ f₀ ∈ S.tris,
        let tris_rem := (S.tris.erase f₀).map pbtcTriFinset
        let cyc := [f₀.1, f₀.2.1, f₀.2.2]
        IsCombDisk2 S.n tris_rem ∧
        IsBdryCycleWalk2 S.n tris_rem cyc ∧
        (pbtcTriFinset f₀).card = 3 ∧
        (∀ f ∈ S.tris, f ≠ f₀ → pbtcTriFinset f ∈ tris_rem ∧ ¬ (pbtcTriFinset f₀ ⊆ pbtcTriFinset f)) ∧
        S.carrier = surf2Carrier S.n tris_rem ∪ zhSimplexCarrier S.n (pbtcTriFinset f₀) ∧
        surf2Carrier S.n tris_rem ∩ zhSimplexCarrier S.n (pbtcTriFinset f₀) =
          surf2BdryCarrier S.n tris_rem ∧
        surf2BdryCarrier S.n tris_rem =
          zhSimplexCarrier S.n {f₀.1, f₀.2.1} ∪
          zhSimplexCarrier S.n {f₀.2.1, f₀.2.2} ∪
          zhSimplexCarrier S.n {f₀.2.2, f₀.1} :=
by
  intro S hSph
  rcases hSph with ⟨⟨hNeS, hNodupMap, hCard3S, hVertCov, hEdge2, _, hLkPre⟩, hPreS, hEulerS⟩
  obtain ⟨f₀, hf₀⟩ := List.exists_mem_of_ne_nil S.tris hNeS

  have hMapErase : ∀ {α β : Type} [DecidableEq α] [DecidableEq β]
      (g : α → β) (L : List α) (a : α),
      (L.map g).Nodup → a ∈ L → (L.erase a).map g = (L.map g).erase (g a) := by
    intro α β _ _ g L a
    induction L with
    | nil => intro _ ha; nomatch ha
    | cons x xs ih =>
      intro hnd ha
      rw [List.map_cons, List.nodup_cons] at hnd
      rcases hnd with ⟨hgx_not, hnd_xs⟩
      by_cases hxa : x = a
      · subst hxa
        simp only [List.erase_cons_head, List.map_cons]
      · have ha_xs : a ∈ xs := (List.mem_cons.mp ha).resolve_left (Ne.symm hxa)
        have hga_xs : g a ∈ xs.map g := List.mem_map_of_mem ha_xs
        have hg_ne : g x ≠ g a := fun hEq => hgx_not (hEq ▸ hga_xs)
        have hbx : (x == a) = false := beq_false_of_ne hxa
        have hbg : (g x == g a) = false := beq_false_of_ne hg_ne
        simp only [List.map_cons, List.erase_cons, hbx, hbg, Bool.false_eq_true, ↓reduceIte]
        congr 1
        exact ih hnd_xs ha_xs

  have hFilterErase : ∀ {γ : Type} [DecidableEq γ] (L : List γ) (a : γ) (p : γ → Bool),
      L.Nodup → a ∈ L →
      (L.erase a).filter p = if p a then (L.filter p).erase a else L.filter p := by
    intro γ _ L a p
    induction L with
    | nil => intro _ ha; nomatch ha
    | cons x xs ih =>
      intro hnd ha
      rw [List.nodup_cons] at hnd
      rcases hnd with ⟨_, hnd_xs⟩
      by_cases hxa : x = a
      · subst hxa
        rw [List.erase_cons_head]
        cases hpa : p x
        · simp [hpa]
        · simp [hpa, List.erase_cons_head]
      · have ha_xs : a ∈ xs := (List.mem_cons.mp ha).resolve_left (Ne.symm hxa)
        have hbx : (x == a) = false := beq_false_of_ne hxa
        have her_x : (x :: xs).erase a = x :: xs.erase a := by
          simp [hbx]
        rw [her_x]
        cases hpx : p x <;> cases hpa : p a <;>
          simp [hpx, hpa, hbx, ih hnd_xs ha_xs]

  have hSingleSame : ∀ (z : Fin S.n), (Pi.single z (1 : ℝ) : Fin S.n → ℝ) z = 1 :=
    fun z => Pi.single_eq_same (M := fun _ => ℝ) z (1 : ℝ)
  have hSingleNe : ∀ {i z : Fin S.n}, i ≠ z → (Pi.single z (1 : ℝ) : Fin S.n → ℝ) i = 0 :=
    fun h => Pi.single_eq_of_ne (M := fun _ => ℝ) h (1 : ℝ)

  have hSingleMem : ∀ {s : Finset (Fin S.n)} {z : Fin S.n},
      z ∈ s → (Pi.single z (1 : ℝ) : Fin S.n → ℝ) ∈ zhSimplexCarrier S.n s := by
    intro s z hzs
    refine ⟨?_, ?_, ?_⟩
    · intro i
      by_cases hiz : i = z
      · subst hiz; rw [hSingleSame]; norm_num
      · rw [hSingleNe hiz]
    · rw [Finset.sum_eq_single z]
      · exact hSingleSame z
      · intro i _ hiz; exact hSingleNe hiz
      · intro hz; exact False.elim (hz (Finset.mem_univ z))
    · intro i hi
      have hiz : i ≠ z := fun hEq => hi (hEq ▸ hzs)
      exact hSingleNe hiz

  have hPreToConn : ∀ (cells : List (Finset (Fin S.n))),
      cells ≠ [] →
      (∀ s ∈ cells, s.Nonempty) →
      IsPreconnected {w : Fin S.n → ℝ | ∃ s ∈ cells, w ∈ zhSimplexCarrier S.n s} →
      IsSimpleGraphConn (Finset.univ.filter (fun u : Fin S.n => ∃ s ∈ cells, u ∈ s)) cells := by
    intro cells hNe hNonempty hPre
    let V := Finset.univ.filter (fun u : Fin S.n => ∃ s ∈ cells, u ∈ s)
    let X : Set (Fin S.n → ℝ) := {w : Fin S.n → ℝ | ∃ s ∈ cells, w ∈ zhSimplexCarrier S.n s}
    let Adj : Fin S.n → Fin S.n → Prop := fun a b => ∃ c ∈ cells, a ∈ c ∧ b ∈ c
    refine ⟨?_, ?_⟩
    · obtain ⟨s₀, hs₀⟩ := List.exists_mem_of_ne_nil cells hNe
      obtain ⟨u₀, hu₀⟩ := hNonempty s₀ hs₀
      exact ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, s₀, hs₀, hu₀⟩⟩
    · intro u hu v hv
      by_contra hNotReach
      let C : Finset (Fin S.n) :=
        @Finset.filter (Fin S.n) (fun x => Relation.ReflTransGen Adj u x)
          (Classical.decPred _) Finset.univ
      have hMemC : ∀ x : Fin S.n, x ∈ C ↔ Relation.ReflTransGen Adj u x := by
        intro x
        simp only [C, @Finset.mem_filter, Finset.mem_univ, true_and]
      have huC : u ∈ C := (hMemC u).mpr Relation.ReflTransGen.refl
      have hvNotC : v ∉ C := fun hvC => hNotReach ((hMemC v).mp hvC)
      let f_C : (Fin S.n → ℝ) → ℝ := fun w => ∑ i ∈ C, w i
      have hCont_fC : Continuous f_C :=
        continuous_finsetSum C (fun i _ => continuous_apply i)
      let U₁ : Set (Fin S.n → ℝ) := {w | (1 / 2 : ℝ) < f_C w}
      let U₂ : Set (Fin S.n → ℝ) := {w | f_C w < (1 / 2 : ℝ)}
      have hOpen₁ : IsOpen U₁ := isOpen_lt continuous_const hCont_fC
      have hOpen₂ : IsOpen U₂ := isOpen_lt hCont_fC continuous_const
      have hDisj : Disjoint U₁ U₂ := by
        rw [Set.disjoint_left]
        intro w hw1 hw2
        change (1 / 2 : ℝ) < f_C w at hw1
        change f_C w < (1 / 2 : ℝ) at hw2
        linarith
      have hSubUnion : X ⊆ U₁ ∪ U₂ := by
        rintro w ⟨s, hs_mem, _, hw1, hws⟩
        by_cases hHit : ∃ x ∈ s, x ∈ C
        · rcases hHit with ⟨x, hxs, hxC⟩
          have hs_sub_C : s ⊆ C := by
            intro y hys
            exact (hMemC y).mpr
              (Relation.ReflTransGen.tail ((hMemC x).mp hxC) ⟨s, hs_mem, hxs, hys⟩)
          left
          change (1 / 2 : ℝ) < ∑ i ∈ C, w i
          have hSumEq : ∑ i ∈ C, w i = ∑ i : Fin S.n, w i :=
            Finset.sum_subset (Finset.subset_univ C) (fun i _ hiNotC =>
              hws i (fun his => hiNotC (hs_sub_C his)))
          rw [hSumEq, hw1]
          norm_num
        · right
          change ∑ i ∈ C, w i < (1 / 2 : ℝ)
          have hSumZero : ∑ i ∈ C, w i = 0 :=
            Finset.sum_eq_zero (fun i hiC => hws i (fun his => hHit ⟨i, his, hiC⟩))
          rw [hSumZero]
          norm_num
      rcases (Finset.mem_filter.mp hu).2 with ⟨s_u, hs_u, hus⟩
      have heu_X : Pi.single u (1 : ℝ) ∈ X := ⟨s_u, hs_u, hSingleMem hus⟩
      have heu_U₁ : Pi.single u (1 : ℝ) ∈ U₁ := by
        change (1 / 2 : ℝ) < ∑ i ∈ C, (Pi.single u (1 : ℝ) : Fin S.n → ℝ) i
        rw [Finset.sum_eq_single u (fun i _ hiu => hSingleNe hiu)
          (fun h => False.elim (h huC)), hSingleSame]
        norm_num
      have hSubU₁ : X ⊆ U₁ :=
        hPre.subset_left_of_subset_union hOpen₁ hOpen₂ hDisj hSubUnion
          ⟨Pi.single u (1 : ℝ), heu_X, heu_U₁⟩
      rcases (Finset.mem_filter.mp hv).2 with ⟨s_v, hs_v, hvs⟩
      have hev_U₁ : Pi.single v (1 : ℝ) ∈ U₁ := hSubU₁ ⟨s_v, hs_v, hSingleMem hvs⟩
      change (1 / 2 : ℝ) < ∑ i ∈ C, (Pi.single v (1 : ℝ) : Fin S.n → ℝ) i at hev_U₁
      have hev_zero : ∑ i ∈ C, (Pi.single v (1 : ℝ) : Fin S.n → ℝ) i = 0 := by
        refine Finset.sum_eq_zero (fun i hiC => ?_)
        have hiv : i ≠ v := fun hEq => hvNotC (hEq ▸ hiC)
        exact hSingleNe hiv
      rw [hev_zero] at hev_U₁
      linarith

  let a₀ : Fin S.n := f₀.1
  let a₁ : Fin S.n := f₀.2.1
  let a₂ : Fin S.n := f₀.2.2
  let τ₀ : Finset (Fin S.n) := pbtcTriFinset f₀
  let tris_all : List (Finset (Fin S.n)) := S.tris.map pbtcTriFinset
  let tris_rem : List (Finset (Fin S.n)) := (S.tris.erase f₀).map pbtcTriFinset
  let cyc : List (Fin S.n) := [a₀, a₁, a₂]

  have hτ₀_eq : τ₀ = {a₀, a₁, a₂} := rfl
  have hτ₀_card : τ₀.card = 3 := hCard3S f₀ hf₀
  have hτ₀_all : τ₀ ∈ tris_all := List.mem_map_of_mem hf₀
  have hRemEq : tris_rem = tris_all.erase τ₀ := hMapErase pbtcTriFinset S.tris f₀ hNodupMap hf₀
  have hRemNodup : tris_rem.Nodup := by rw [hRemEq]; exact hNodupMap.erase τ₀
  have hCard3All : ∀ c ∈ tris_all, c.card = 3 := by
    intro c hc
    rcases List.mem_map.mp hc with ⟨f, hf, rfl⟩
    exact hCard3S f hf
  have hRemCard3 : ∀ c ∈ tris_rem, c.card = 3 := by
    intro c hc
    rw [hRemEq] at hc
    exact hCard3All c (List.mem_of_mem_erase hc)

  have ha01 : a₀ ≠ a₁ := by
    intro hEq
    have hSub : τ₀ ⊆ {a₁, a₂} := by
      intro x hx
      simp only [hτ₀_eq, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl
      · exact Or.inl hEq
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hle : τ₀.card ≤ 2 :=
      le_trans (Finset.card_le_card hSub)
        (le_trans (Finset.card_insert_le _ _) (by simp))
    omega
  have ha12 : a₁ ≠ a₂ := by
    intro hEq
    have hSub : τ₀ ⊆ {a₀, a₂} := by
      intro x hx
      simp only [hτ₀_eq, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr hEq
      · exact Or.inr rfl
    have hle : τ₀.card ≤ 2 :=
      le_trans (Finset.card_le_card hSub)
        (le_trans (Finset.card_insert_le _ _) (by simp))
    omega
  have ha20 : a₂ ≠ a₀ := by
    intro hEq
    have hSub : τ₀ ⊆ {a₀, a₁} := by
      intro x hx
      simp only [hτ₀_eq, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inl hEq
    have hle : τ₀.card ≤ 2 :=
      le_trans (Finset.card_le_card hSub)
        (le_trans (Finset.card_insert_le _ _) (by simp))
    omega

  have hPair01 : ({a₀, a₁} : Finset (Fin S.n)).card = 2 := Finset.card_pair ha01
  have hPair12 : ({a₁, a₂} : Finset (Fin S.n)).card = 2 := Finset.card_pair ha12
  have hPair20 : ({a₂, a₀} : Finset (Fin S.n)).card = 2 := Finset.card_pair ha20

  have hSub2_iff : ∀ e : Finset (Fin S.n),
      (e.card = 2 ∧ e ⊆ τ₀) ↔ (e = {a₀, a₁} ∨ e = {a₁, a₂} ∨ e = {a₂, a₀}) := by
    intro e
    constructor
    · rintro ⟨he2, he_sub⟩
      by_cases ha2 : a₂ ∈ e
      · by_cases ha0 : a₀ ∈ e
        · by_cases ha1 : a₁ ∈ e
          · exfalso
            have hτ_sub : τ₀ ⊆ e := by
              intro x hx
              simp only [hτ₀_eq, Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl <;> assumption
            have := Finset.card_le_card hτ_sub
            omega
          · right; right
            refine Finset.eq_of_subset_of_card_le (fun x hxe => ?_) (by omega)
            have hxτ := he_sub hxe
            simp only [hτ₀_eq, Finset.mem_insert, Finset.mem_singleton] at hxτ ⊢
            rcases hxτ with rfl | rfl | rfl
            · exact Or.inr rfl
            · exact False.elim (ha1 hxe)
            · exact Or.inl rfl
        · right; left
          refine Finset.eq_of_subset_of_card_le (fun x hxe => ?_) (by omega)
          have hxτ := he_sub hxe
          simp only [hτ₀_eq, Finset.mem_insert, Finset.mem_singleton] at hxτ ⊢
          rcases hxτ with rfl | rfl | rfl
          · exact False.elim (ha0 hxe)
          · exact Or.inl rfl
          · exact Or.inr rfl
      · left
        refine Finset.eq_of_subset_of_card_le (fun x hxe => ?_) (by omega)
        have hxτ := he_sub hxe
        simp only [hτ₀_eq, Finset.mem_insert, Finset.mem_singleton] at hxτ ⊢
        rcases hxτ with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact False.elim (ha2 hxe)
    · rintro (rfl | rfl | rfl)
      · refine ⟨hPair01, fun x hx => ?_⟩
        simp only [hτ₀_eq, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        tauto
      · refine ⟨hPair12, fun x hx => ?_⟩
        simp only [hτ₀_eq, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        tauto
      · refine ⟨hPair20, fun x hx => ?_⟩
        simp only [hτ₀_eq, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        tauto

  have hMultAll : ∀ e : Finset (Fin S.n),
      (tris_all.filter (fun c => decide (e ⊆ c))).length =
        (S.tris.filter (fun f => decide (e ⊆ pbtcTriFinset f))).length := by
    intro e
    simp only [tris_all, List.filter_map, Function.comp_def, List.length_map]

  have hMemEdgeSet : ∀ e : Finset (Fin S.n),
      e ∈ S.edgeSet ↔ (e.card = 2 ∧ ∃ c ∈ tris_all, e ⊆ c) := by
    intro e
    simp [PBTCCombSurf2.edgeSet, Finset.mem_powersetCard, List.length_pos_iff_exists_mem, tris_all]

  have hEdge2All : ∀ e ∈ S.edgeSet,
      (tris_all.filter (fun c => decide (e ⊆ c))).length = 2 := by
    intro e he
    rw [hMultAll e]
    exact hEdge2 e he

  have hMultRemSub : ∀ e ∈ S.edgeSet, e ⊆ τ₀ →
      (tris_rem.filter (fun c => decide (e ⊆ c))).length = 1 := by
    intro e he hSub
    have hfilt := hFilterErase tris_all τ₀ (fun c => decide (e ⊆ c)) hNodupMap hτ₀_all
    have hdec : decide (e ⊆ τ₀) = true := decide_eq_true hSub
    rw [hRemEq, hfilt]
    simp only [hdec, ↓reduceIte]
    have hmem_filt : τ₀ ∈ tris_all.filter (fun c => decide (e ⊆ c)) :=
      List.mem_filter.mpr ⟨hτ₀_all, hdec⟩
    have hlen_er := List.length_erase_add_one hmem_filt
    have h2 := hEdge2All e he
    omega

  have hMultRemNotSub : ∀ e ∈ S.edgeSet, ¬ (e ⊆ τ₀) →
      (tris_rem.filter (fun c => decide (e ⊆ c))).length = 2 := by
    intro e he hNotSub
    have hfilt := hFilterErase tris_all τ₀ (fun c => decide (e ⊆ c)) hNodupMap hτ₀_all
    have hdec : decide (e ⊆ τ₀) = false := decide_eq_false hNotSub
    rw [hRemEq, hfilt, hdec]
    simp [hEdge2All e he]

  have hSurf2Edges : surf2Edges S.n tris_rem = S.edgeSet := by
    ext e
    simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and, hMemEdgeSet]
    constructor
    · rintro ⟨he2, c, hc_rem, hec⟩
      rw [hRemEq] at hc_rem
      exact ⟨he2, c, List.mem_of_mem_erase hc_rem, hec⟩
    · intro ⟨he2, hex⟩
      have he_S : e ∈ S.edgeSet := (hMemEdgeSet e).mpr ⟨he2, hex⟩
      have hpos : 0 < (tris_rem.filter (fun c => decide (e ⊆ c))).length := by
        by_cases hSub : e ⊆ τ₀
        · rw [hMultRemSub e he_S hSub]; norm_num
        · rw [hMultRemNotSub e he_S hSub]; norm_num
      obtain ⟨c, hc_filt⟩ := List.length_pos_iff_exists_mem.mp hpos
      rw [List.mem_filter, decide_eq_true_eq] at hc_filt
      exact ⟨he2, c, hc_filt.1, hc_filt.2⟩

  have hEdgeMult12 : ∀ e ∈ surf2Edges S.n tris_rem,
      (tris_rem.filter (fun c => decide (e ⊆ c))).length = 1 ∨
      (tris_rem.filter (fun c => decide (e ⊆ c))).length = 2 := by
    intro e he
    rw [hSurf2Edges] at he
    by_cases hSub : e ⊆ τ₀
    · exact Or.inl (hMultRemSub e he hSub)
    · exact Or.inr (hMultRemNotSub e he hSub)

  have hBdryMem : ∀ e : Finset (Fin S.n),
      e ∈ surf2BdryEdges S.n tris_rem ↔ (e = {a₀, a₁} ∨ e = {a₁, a₂} ∨ e = {a₂, a₀}) := by
    intro e
    rw [← hSub2_iff e]
    simp only [surf2BdryEdges, Finset.mem_filter, hSurf2Edges]
    constructor
    · rintro ⟨heS, hlen1⟩
      have he2 : e.card = 2 := ((hMemEdgeSet e).mp heS).1
      refine ⟨he2, ?_⟩
      by_contra hNotSub
      have hlen2 := hMultRemNotSub e heS hNotSub
      omega
    · rintro ⟨he2, hSub⟩
      have heS : e ∈ S.edgeSet := (hMemEdgeSet e).mpr ⟨he2, τ₀, hτ₀_all, hSub⟩
      exact ⟨heS, hMultRemSub e heS hSub⟩

  have hBdryNonempty : (surf2BdryEdges S.n tris_rem).Nonempty :=
    ⟨{a₀, a₁}, (hBdryMem {a₀, a₁}).mpr (Or.inl rfl)⟩

  have hRemNeNil : tris_rem ≠ [] := by
    intro hNil
    have he01 : {a₀, a₁} ∈ surf2Edges S.n tris_rem :=
      (Finset.mem_filter.mp ((hBdryMem {a₀, a₁}).mpr (Or.inl rfl))).1
    rcases (Finset.mem_filter.mp he01).2.2 with ⟨c, hc, _⟩
    rw [hNil] at hc
    nomatch hc

  have hBdryVertIff : ∀ v : Fin S.n,
      (∃ e ∈ surf2BdryEdges S.n tris_rem, v ∈ e) ↔ v ∈ τ₀ := by
    intro v
    constructor
    · rintro ⟨e, he, hve⟩
      exact ((hSub2_iff e).mpr ((hBdryMem e).mp he)).2 hve
    · intro hv
      simp only [hτ₀_eq, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact ⟨{a₀, a₁}, (hBdryMem {a₀, a₁}).mpr (Or.inl rfl), by simp⟩
      · exact ⟨{a₁, a₂}, (hBdryMem {a₁, a₂}).mpr (Or.inr (Or.inl rfl)), by simp⟩
      · exact ⟨{a₂, a₀}, (hBdryMem {a₂, a₀}).mpr (Or.inr (Or.inr rfl)), by simp⟩

  have hVertsRem : surf2Verts S.n tris_rem = Finset.univ := by
    ext v
    simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    obtain ⟨f, hf, hvf⟩ := hVertCov v
    have her_card : ((pbtcTriFinset f).erase v).card = 2 := by
      rw [Finset.card_erase_of_mem hvf, hCard3S f hf]
    obtain ⟨u, hu_er⟩ := Finset.card_pos.mp (show 0 < ((pbtcTriFinset f).erase v).card by omega)
    rcases Finset.mem_erase.mp hu_er with ⟨huv, huc⟩
    have hvu_edge : ({v, u} : Finset (Fin S.n)) ∈ S.edgeSet := by
      rw [hMemEdgeSet]
      refine ⟨Finset.card_pair huv.symm, pbtcTriFinset f, List.mem_map_of_mem hf, ?_⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    rw [← hSurf2Edges] at hvu_edge
    rcases (Finset.mem_filter.mp hvu_edge).2.2 with ⟨c', hc', hvuc'⟩
    exact ⟨c', hc', hvuc' (by simp)⟩

  have hEulerRem :
      ((surf2Verts S.n tris_rem).card : ℤ) - ((surf2Edges S.n tris_rem).card : ℤ) +
        (tris_rem.length : ℤ) = 1 := by
    have hV : (surf2Verts S.n tris_rem).card = S.n := by
      rw [hVertsRem, Finset.card_univ, Fintype.card_fin]
    have hE : (surf2Edges S.n tris_rem).card = S.edgeSet.card := by
      rw [hSurf2Edges]
    have hT : tris_rem.length + 1 = S.tris.length := by
      rw [hRemEq]
      have h1 := List.length_erase_add_one hτ₀_all
      have h2 : tris_all.length = S.tris.length := List.length_map _
      omega
    omega

  have hSkelConn : IsSimpleGraphConn (surf2Verts S.n tris_rem) tris_rem := by
    have hAllNe : tris_all ≠ [] := by
      intro hNil
      exact hNeS (List.map_eq_nil_iff.mp hNil)
    have hAllNonempty : ∀ c ∈ tris_all, c.Nonempty :=
      fun c hc => Finset.card_pos.mp (by have := hCard3All c hc; omega)
    have hCarrEq : {w : Fin S.n → ℝ | ∃ c ∈ tris_all, w ∈ zhSimplexCarrier S.n c} = S.carrier := by
      ext w
      simp [tris_all, PBTCCombSurf2.carrier]
    have hConnAll := hPreToConn tris_all hAllNe hAllNonempty (hCarrEq.symm ▸ hPreS)
    have hVertsAll : Finset.univ.filter (fun u : Fin S.n => ∃ c ∈ tris_all, u ∈ c) = Finset.univ := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      obtain ⟨f, hf, huf⟩ := hVertCov u
      exact ⟨pbtcTriFinset f, List.mem_map_of_mem hf, huf⟩
    refine ⟨⟨a₀, by rw [hVertsRem]; exact Finset.mem_univ a₀⟩, ?_⟩
    intro u _ v _
    have hPathAll : Relation.ReflTransGen (fun x y => ∃ c ∈ tris_all, x ∈ c ∧ y ∈ c) u v :=
      hConnAll.2 u (by rw [hVertsAll]; exact Finset.mem_univ u)
        v (by rw [hVertsAll]; exact Finset.mem_univ v)
    refine Relation.ReflTransGen.trans_induction_on hPathAll
      (fun _ => Relation.ReflTransGen.refl) ?_ (fun _ _ ih1 ih2 => ih1.trans ih2)
    rintro x y ⟨c, hc_all, hxc, hyc⟩
    by_cases hxy : x = y
    · subst hxy; exact Relation.ReflTransGen.refl
    · have hxy_edge : ({x, y} : Finset (Fin S.n)) ∈ S.edgeSet := by
        rw [hMemEdgeSet]
        refine ⟨Finset.card_pair hxy, c, hc_all, ?_⟩
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      rw [← hSurf2Edges] at hxy_edge
      rcases (Finset.mem_filter.mp hxy_edge).2.2 with ⟨c', hc', hxyc'⟩
      exact Relation.ReflTransGen.single ⟨c', hc', hxyc' (by simp), hxyc' (by simp)⟩

  have hBdryConn : ∀ u : Fin S.n, (∃ e ∈ surf2BdryEdges S.n tris_rem, u ∈ e) →
      ∀ v : Fin S.n, (∃ e ∈ surf2BdryEdges S.n tris_rem, v ∈ e) →
        Relation.ReflTransGen (fun a b => ∃ e ∈ surf2BdryEdges S.n tris_rem, a ∈ e ∧ b ∈ e) u v := by
    intro u hu v hv
    have huτ : u ∈ τ₀ := (hBdryVertIff u).mp hu
    have hvτ : v ∈ τ₀ := (hBdryVertIff v).mp hv
    by_cases huv : u = v
    · subst huv; exact Relation.ReflTransGen.refl
    · have huv_bdry : ({u, v} : Finset (Fin S.n)) ∈ surf2BdryEdges S.n tris_rem := by
        rw [hBdryMem, ← hSub2_iff]
        refine ⟨Finset.card_pair huv, fun z hz => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      exact Relation.ReflTransGen.single ⟨{u, v}, huv_bdry, by simp, by simp⟩

  have hWalk : IsBdryCycleWalk2 S.n tris_rem cyc := by
    dsimp only [IsBdryCycleWalk2, cyc]
    refine ⟨by simp, ?_, ?_, ?_⟩
    · simp [ha01, ha12, ha20.symm]
    · intro v
      rw [hBdryVertIff v]
      simp [hτ₀_eq]
    · intro k
      fin_cases k
      · simpa using (hBdryMem {a₀, a₁}).mpr (Or.inl rfl)
      · simpa using (hBdryMem {a₁, a₂}).mpr (Or.inr (Or.inl rfl))
      · simpa using (hBdryMem {a₂, a₀}).mpr (Or.inr (Or.inr rfl))

  have hLinks : ∀ v ∈ surf2Verts S.n tris_rem,
      let lkEdges := (tris_rem.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      IsSimpleGraphConn lkVerts lkEdges ∧
      ((∃ e ∈ surf2BdryEdges S.n tris_rem, v ∈ e) →
        (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
        ∀ u ∈ lkVerts,
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
      ((¬ ∃ e ∈ surf2BdryEdges S.n tris_rem, v ∈ e) →
        ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) := by
    intro v _
    let lkEdges := (tris_rem.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
    let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
    change IsSimpleGraphConn lkVerts lkEdges ∧
      ((∃ e ∈ surf2BdryEdges S.n tris_rem, v ∈ e) →
        (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
        ∀ u ∈ lkVerts,
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
      ((¬ ∃ e ∈ surf2BdryEdges S.n tris_rem, v ∈ e) →
        ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2)
    let lkAll := (tris_all.filter (fun c => decide (v ∈ c))).map (fun c => c \ {v})
    let lkVertsAll := Finset.univ.filter (fun u => ∃ s ∈ lkAll, u ∈ s)

    have hLkAllCard2 : ∀ s ∈ lkAll, s.card = 2 ∧ v ∉ s := by
      intro s hs
      rcases List.mem_map.mp hs with ⟨c, hc_filt, rfl⟩
      rw [List.mem_filter, decide_eq_true_eq] at hc_filt
      rcases hc_filt with ⟨hc_all, hvc⟩
      have hc3 := hCard3All c hc_all
      rw [Finset.sdiff_singleton_eq_erase]
      refine ⟨?_, Finset.notMem_erase v c⟩
      rw [Finset.card_erase_of_mem hvc, hc3]

    have hLkAllNodup : lkAll.Nodup := by
      refine (hNodupMap.filter (fun c => decide (v ∈ c))).map_on ?_
      intro c₁ hc₁ c₂ hc₂ hEq
      rw [List.mem_filter, decide_eq_true_eq] at hc₁ hc₂
      rw [Finset.sdiff_singleton_eq_erase, Finset.sdiff_singleton_eq_erase] at hEq
      calc c₁ = insert v (c₁.erase v) := (Finset.insert_erase hc₁.2).symm
        _ = insert v (c₂.erase v) := by rw [hEq]
        _ = c₂ := Finset.insert_erase hc₂.2

    have hLkAllDeg2 : ∀ u ∈ lkVertsAll,
        (lkAll.filter (fun s => decide (u ∈ s))).length = 2 := by
      intro u hu
      rcases (Finset.mem_filter.mp hu).2 with ⟨s_u, hs_u, hus⟩
      have hv_not_su : v ∉ s_u := (hLkAllCard2 s_u hs_u).2
      have huv : u ≠ v := fun hEq => hv_not_su (hEq ▸ hus)
      rcases List.mem_map.mp hs_u with ⟨c_u, hc_u_filt, rfl⟩
      rw [List.mem_filter, decide_eq_true_eq] at hc_u_filt
      have hu_cu : u ∈ c_u := (Finset.mem_sdiff.mp hus).1
      have hvu_edge : ({v, u} : Finset (Fin S.n)) ∈ S.edgeSet := by
        rw [hMemEdgeSet]
        refine ⟨Finset.card_pair huv.symm, c_u, hc_u_filt.1, ?_⟩
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hc_u_filt.2
        · exact hu_cu
      have hFiltEq :
          (tris_all.filter (fun c => decide (v ∈ c))).filter
            ((fun s => decide (u ∈ s)) ∘ (fun c => c \ {v})) =
          tris_all.filter (fun c => decide ({v, u} ⊆ c)) := by
        rw [List.filter_filter]
        refine List.filter_congr (fun c _ => ?_)
        rw [Bool.eq_iff_iff]
        simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq,
          Finset.mem_sdiff, Finset.mem_singleton,
          Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨by tauto, fun ⟨hvc, huc⟩ => by have := huv; tauto⟩
      change (((tris_all.filter (fun c => decide (v ∈ c))).map (fun c => c \ {v})).filter
        (fun s => decide (u ∈ s))).length = 2
      rw [List.filter_map, List.length_map, hFiltEq]
      exact hEdge2All {v, u} hvu_edge

    have hLkAllConn : IsSimpleGraphConn lkVertsAll lkAll := by
      have hLkAllNe : lkAll ≠ [] := by
        obtain ⟨f, hf, hvf⟩ := hVertCov v
        have hc_filt : pbtcTriFinset f ∈ tris_all.filter (fun c => decide (v ∈ c)) :=
          List.mem_filter.mpr ⟨List.mem_map_of_mem hf, decide_eq_true hvf⟩
        intro hNil
        have hMem : pbtcTriFinset f \ {v} ∈ lkAll := List.mem_map_of_mem hc_filt
        rw [hNil] at hMem
        nomatch hMem
      have hLkAllNonempty : ∀ s ∈ lkAll, s.Nonempty :=
        fun s hs => Finset.card_pos.mp (by rw [(hLkAllCard2 s hs).1]; norm_num)
      have hLkCarrEq : {w : Fin S.n → ℝ | ∃ s ∈ lkAll, w ∈ zhSimplexCarrier S.n s} =
          {w : Fin S.n → ℝ | ∃ f ∈ S.tris, v ∈ pbtcTriFinset f ∧
            w ∈ zhSimplexCarrier S.n (pbtcTriFinset f \ {v})} := by
        ext w
        simp only [lkAll, tris_all, Set.mem_ofPred_eq, List.mem_map, List.mem_filter,
          decide_eq_true_eq]
        constructor
        · rintro ⟨_, ⟨_, ⟨⟨f, hf, rfl⟩, hvf⟩, rfl⟩, hw⟩
          exact ⟨f, hf, hvf, hw⟩
        · rintro ⟨f, hf, hvf, hw⟩
          exact ⟨_, ⟨_, ⟨⟨f, hf, rfl⟩, hvf⟩, rfl⟩, hw⟩
      exact hPreToConn lkAll hLkAllNe hLkAllNonempty (hLkCarrEq.symm ▸ hLkPre v)

    by_cases hvτ : v ∈ τ₀
    · let s₀ : Finset (Fin S.n) := τ₀ \ {v}
      have hτ₀_filt : τ₀ ∈ tris_all.filter (fun c => decide (v ∈ c)) :=
        List.mem_filter.mpr ⟨hτ₀_all, decide_eq_true hvτ⟩
      have hs₀_all : s₀ ∈ lkAll := List.mem_map_of_mem hτ₀_filt
      have hs₀_card2 : s₀.card = 2 := (hLkAllCard2 s₀ hs₀_all).1
      obtain ⟨b₁, b₂, hb12, hs₀_eq⟩ := Finset.card_eq_two.mp hs₀_card2
      have hFiltRem :
          tris_rem.filter (fun f => decide (v ∈ f)) =
            (tris_all.filter (fun c => decide (v ∈ c))).erase τ₀ := by
        have h1 := hFilterErase tris_all τ₀ (fun c => decide (v ∈ c)) hNodupMap hτ₀_all
        have hdec : decide (v ∈ τ₀) = true := decide_eq_true hvτ
        rw [hRemEq, h1]
        simp only [hdec, ↓reduceIte]
      have hEdgesEq : lkEdges = lkAll.erase s₀ := by
        change (tris_rem.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v}) = lkAll.erase s₀
        rw [hFiltRem]
        exact hMapErase (fun c => c \ {v}) (tris_all.filter (fun c => decide (v ∈ c)))
          τ₀ hLkAllNodup hτ₀_filt
      have hLkEdgesNodup : lkEdges.Nodup := by
        rw [hEdgesEq]; exact hLkAllNodup.erase s₀
      have hDegSub : ∀ u : Fin S.n, u ∈ s₀ →
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 := by
        intro u hus₀
        have hu_all : u ∈ lkVertsAll :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ u, s₀, hs₀_all, hus₀⟩
        have h2 := hLkAllDeg2 u hu_all
        have h1 := hFilterErase lkAll s₀ (fun s => decide (u ∈ s)) hLkAllNodup hs₀_all
        have hdec : decide (u ∈ s₀) = true := decide_eq_true hus₀
        rw [hEdgesEq, h1]
        simp only [hdec, ↓reduceIte]
        have hs₀_f : s₀ ∈ lkAll.filter (fun s => decide (u ∈ s)) :=
          List.mem_filter.mpr ⟨hs₀_all, hdec⟩
        have hlen := List.length_erase_add_one hs₀_f
        omega
      have hDegNotSub : ∀ u ∈ lkVertsAll, u ∉ s₀ →
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 2 := by
        intro u hu_all hun
        have h2 := hLkAllDeg2 u hu_all
        have h1 := hFilterErase lkAll s₀ (fun s => decide (u ∈ s)) hLkAllNodup hs₀_all
        have hdec : decide (u ∈ s₀) = false := decide_eq_false hun
        rw [hEdgesEq, h1, hdec]
        simp [h2]
      have hVertsEq : lkVerts = lkVertsAll := by
        ext u
        simp only [lkVerts, lkVertsAll, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨s, hs, hus⟩
          rw [hEdgesEq] at hs
          exact ⟨s, List.mem_of_mem_erase hs, hus⟩
        · intro hex
          have hu_all : u ∈ lkVertsAll := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hex⟩
          have hpos : 0 < (lkEdges.filter (fun s => decide (u ∈ s))).length := by
            by_cases hus₀ : u ∈ s₀
            · rw [hDegSub u hus₀]; norm_num
            · rw [hDegNotSub u hu_all hus₀]; norm_num
          obtain ⟨s, hs_f⟩ := List.length_pos_iff_exists_mem.mp hpos
          rw [List.mem_filter, decide_eq_true_eq] at hs_f
          exact ⟨s, hs_f.1, hs_f.2⟩

      have hb₁_s₀ : b₁ ∈ s₀ := by rw [hs₀_eq]; simp
      have hb₂_s₀ : b₂ ∈ s₀ := by rw [hs₀_eq]; simp
      have hb₁_verts : b₁ ∈ lkVerts := by
        rw [hVertsEq]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ b₁, s₀, hs₀_all, hb₁_s₀⟩

      let AdjRem : Fin S.n → Fin S.n → Prop := fun x y => ∃ s ∈ lkEdges, x ∈ s ∧ y ∈ s
      have hAdjSymm : ∀ x y : Fin S.n, AdjRem x y → AdjRem y x := by
        rintro x y ⟨s, hs, hxs, hys⟩
        exact ⟨s, hs, hys, hxs⟩
      have hReachSymm : ∀ x y : Fin S.n,
          Relation.ReflTransGen AdjRem x y → Relation.ReflTransGen AdjRem y x := by
        intro x y hp
        exact Relation.ReflTransGen.trans_induction_on hp
          (fun _ => Relation.ReflTransGen.refl)
          (fun h => Relation.ReflTransGen.single (hAdjSymm _ _ h))
          (fun _ _ ih1 ih2 => ih2.trans ih1)

      have hReach_b12 : Relation.ReflTransGen AdjRem b₁ b₂ := by
        by_contra hNotReach12
        let C₁ : Finset (Fin S.n) :=
          @Finset.filter (Fin S.n) (fun x => Relation.ReflTransGen AdjRem b₁ x)
            (Classical.decPred _) lkVerts
        let E_rem : Finset (Finset (Fin S.n)) := lkEdges.toFinset
        have hMemC₁ : ∀ x : Fin S.n, x ∈ C₁ ↔ (x ∈ lkVerts ∧ Relation.ReflTransGen AdjRem b₁ x) := by
          intro x
          simp only [C₁, @Finset.mem_filter]
        have hb₁_C₁ : b₁ ∈ C₁ := (hMemC₁ b₁).mpr ⟨hb₁_verts, Relation.ReflTransGen.refl⟩
        have hb₂_not_C₁ : b₂ ∉ C₁ := fun h => hNotReach12 ((hMemC₁ b₂).mp h).2
        have hCardDeg : ∀ u : Fin S.n,
            (E_rem.filter (fun s => u ∈ s)).card =
              (lkEdges.filter (fun s => decide (u ∈ s))).length := by
          intro u
          have hSetEq : E_rem.filter (fun s => u ∈ s) =
              (lkEdges.filter (fun s => decide (u ∈ s))).toFinset := by
            ext s
            simp [E_rem]
          rw [hSetEq]
          exact List.toFinset_card_of_nodup (hLkEdgesNodup.filter _)
        let S_inc : ℕ := ∑ u ∈ C₁, ∑ s ∈ E_rem, (if u ∈ s then (1 : ℕ) else 0)
        have hRow : S_inc = 1 + (C₁.erase b₁).card * 2 := by
          dsimp only [S_inc]
          have hInner : ∀ u : Fin S.n,
              (∑ s ∈ E_rem, (if u ∈ s then (1 : ℕ) else 0)) =
                (lkEdges.filter (fun s => decide (u ∈ s))).length := by
            intro u
            simp only [Finset.sum_boole, Nat.cast_id, hCardDeg u]
          simp_rw [hInner]
          rw [← Finset.add_sum_erase C₁ _ hb₁_C₁, hDegSub b₁ hb₁_s₀]
          have hErase2 : ∀ u ∈ C₁.erase b₁,
              (lkEdges.filter (fun s => decide (u ∈ s))).length = 2 := by
            intro u hu_er
            rcases Finset.mem_erase.mp hu_er with ⟨hub₁, huC₁⟩
            have hu_all : u ∈ lkVertsAll := by
              rw [← hVertsEq]
              exact ((hMemC₁ u).mp huC₁).1
            have hub₂ : u ≠ b₂ := fun hEq => hb₂_not_C₁ (hEq ▸ huC₁)
            have hun_s₀ : u ∉ s₀ := by
              rw [hs₀_eq]
              simp [hub₁, hub₂]
            exact hDegNotSub u hu_all hun_s₀
          rw [Finset.sum_congr rfl hErase2, Finset.sum_const, smul_eq_mul]
        have hCol : 2 ∣ S_inc := by
          dsimp only [S_inc]
          rw [Finset.sum_comm]
          refine Finset.dvd_sum (fun s hsE => ?_)
          simp only [Finset.sum_boole, Nat.cast_id]
          have hs_rem : s ∈ lkEdges := List.mem_toFinset.mp hsE
          have hs_all : s ∈ lkAll := by
            rw [hEdgesEq] at hs_rem
            exact List.mem_of_mem_erase hs_rem
          obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (hLkAllCard2 s hs_all).1
          have hx_verts : x ∈ lkVerts :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ x, {x, y}, hs_rem, by simp⟩
          have hy_verts : y ∈ lkVerts :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ y, {x, y}, hs_rem, by simp⟩
          by_cases hxC : x ∈ C₁
          · have hyC : y ∈ C₁ := (hMemC₁ y).mpr ⟨hy_verts,
              Relation.ReflTransGen.tail ((hMemC₁ x).mp hxC).2 ⟨{x, y}, hs_rem, by simp, by simp⟩⟩
            have hFiltPair : C₁.filter (fun u => u ∈ ({x, y} : Finset (Fin S.n))) = {x, y} := by
              ext u
              simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              exact ⟨And.right, fun h => by rcases h with rfl | rfl <;> exact ⟨‹_›, by simp⟩⟩
            rw [hFiltPair, Finset.card_pair hxy]
          · have hyNotC : y ∉ C₁ := fun hyC => hxC ((hMemC₁ x).mpr ⟨hx_verts,
              Relation.ReflTransGen.tail ((hMemC₁ y).mp hyC).2 ⟨{x, y}, hs_rem, by simp, by simp⟩⟩)
            have hFiltEmpty : C₁.filter (fun u => u ∈ ({x, y} : Finset (Fin S.n))) = ∅ := by
              ext u
              simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
                Finset.notMem_empty, iff_false, not_and]
              rintro huC (rfl | rfl)
              · exact hxC huC
              · exact hyNotC huC
            rw [hFiltEmpty, Finset.card_empty]
            exact dvd_zero 2
        rcases hCol with ⟨k, hk⟩
        omega

      refine ⟨⟨⟨b₁, hb₁_verts⟩, ?_⟩, ?_, ?_⟩
      · intro u hu w hw
        have hPathAll := hLkAllConn.2 u (hVertsEq ▸ hu) w (hVertsEq ▸ hw)
        refine Relation.ReflTransGen.trans_induction_on hPathAll
          (fun _ => Relation.ReflTransGen.refl) ?_ (fun _ _ ih1 ih2 => ih1.trans ih2)
        rintro x y ⟨s, hs_all, hxs, hys⟩
        by_cases hxy : x = y
        · subst hxy; exact Relation.ReflTransGen.refl
        · by_cases hs_ne : s = s₀
          · subst hs_ne
            rw [hs₀_eq] at hxs hys
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxs hys
            rcases hxs with rfl | rfl <;> rcases hys with rfl | rfl
            · exact False.elim (hxy rfl)
            · exact hReach_b12
            · exact hReachSymm _ _ hReach_b12
            · exact False.elim (hxy rfl)
          · have hs_rem : s ∈ lkEdges := by
              rw [hEdgesEq]
              exact (List.mem_erase_of_ne hs_ne).mpr hs_all
            exact Relation.ReflTransGen.single ⟨s, hs_rem, hxs, hys⟩
      · intro _
        refine ⟨?_, ?_⟩
        · have hDeg1Eq :
              lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1) =
                s₀ := by
            ext u
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hu_v, hdeg1⟩
              by_contra hun
              have hdeg2 := hDegNotSub u (hVertsEq ▸ hu_v) hun
              omega
            · intro hus₀
              refine ⟨?_, hDegSub u hus₀⟩
              rw [hVertsEq]
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, s₀, hs₀_all, hus₀⟩
          rw [hDeg1Eq]
          exact hs₀_card2
        · intro u hu
          by_cases hus₀ : u ∈ s₀
          · exact Or.inl (hDegSub u hus₀)
          · exact Or.inr (hDegNotSub u (hVertsEq ▸ hu) hus₀)
      · intro hNoBdry
        exact False.elim (hNoBdry ((hBdryVertIff v).mpr hvτ))
    · have hFiltRem :
          tris_rem.filter (fun f => decide (v ∈ f)) =
            tris_all.filter (fun c => decide (v ∈ c)) := by
        have h1 := hFilterErase tris_all τ₀ (fun c => decide (v ∈ c)) hNodupMap hτ₀_all
        have hdec : decide (v ∈ τ₀) = false := decide_eq_false hvτ
        rw [hRemEq, h1, hdec]
        simp
      have hEdgesEq : lkEdges = lkAll :=
        congrArg (List.map (fun f => f \ {v})) hFiltRem
      have hVertsEq : lkVerts = lkVertsAll := by
        dsimp only [lkVerts, lkVertsAll]
        rw [hEdgesEq]
      refine ⟨by rw [hVertsEq, hEdgesEq]; exact hLkAllConn, ?_, ?_⟩
      · intro hBdry
        exact False.elim (hvτ ((hBdryVertIff v).mp hBdry))
      · intro _ u hu
        rw [hVertsEq] at hu
        rw [hEdgesEq]
        exact hLkAllDeg2 u hu

  have hTrisNodup : S.tris.Nodup := List.Nodup.of_map pbtcTriFinset hNodupMap
  have hTriInj : ∀ f₁ ∈ S.tris, ∀ f₂ ∈ S.tris,
      pbtcTriFinset f₁ = pbtcTriFinset f₂ → f₁ = f₂ :=
    (List.nodup_map_iff_inj_on hTrisNodup).mp hNodupMap

  have hRemNonSub : ∀ f ∈ S.tris, f ≠ f₀ →
      pbtcTriFinset f ∈ tris_rem ∧ ¬ (pbtcTriFinset f₀ ⊆ pbtcTriFinset f) := by
    intro f hf hne
    refine ⟨List.mem_map_of_mem ((List.mem_erase_of_ne hne).mpr hf), ?_⟩
    intro hSub
    have hEqFin : pbtcTriFinset f₀ = pbtcTriFinset f :=
      Finset.eq_of_subset_of_card_le hSub (by rw [hCard3S f hf, hCard3S f₀ hf₀])
    exact hne (hTriInj f hf f₀ hf₀ hEqFin.symm)

  have hSimpMono : ∀ {s₁ s₂ : Finset (Fin S.n)},
      s₁ ⊆ s₂ → simplexCarrier S.n s₁ ⊆ simplexCarrier S.n s₂ :=
    fun hs _ hw => ⟨hw.1, hw.2.1, fun i hi2 => hw.2.2 i (fun hi1 => hi2 (hs hi1))⟩

  have hSimpInter : ∀ (s₁ s₂ : Finset (Fin S.n)) {w : Fin S.n → ℝ},
      w ∈ simplexCarrier S.n s₁ → w ∈ simplexCarrier S.n s₂ →
        w ∈ simplexCarrier S.n (s₁ ∩ s₂) := by
    intro s₁ s₂ w hw1 hw2
    refine ⟨hw1.1, hw1.2.1, fun i hi => ?_⟩
    rw [Finset.mem_inter, not_and_or] at hi
    rcases hi with h1 | h2
    · exact hw1.2.2 i h1
    · exact hw2.2.2 i h2

  have hCarrUnion :
      S.carrier = surf2Carrier S.n tris_rem ∪ zhSimplexCarrier S.n τ₀ := by
    ext w
    constructor
    · rintro ⟨f, hf, hw⟩
      by_cases hff₀ : f = f₀
      · subst hff₀
        exact Or.inr hw
      · exact Or.inl ⟨pbtcTriFinset f, (hRemNonSub f hf hff₀).1, hw⟩
    · rintro (⟨c, hc, hw⟩ | hw)
      · rcases List.mem_map.mp hc with ⟨f, hf_er, rfl⟩
        exact ⟨f, List.mem_of_mem_erase hf_er, hw⟩
      · exact ⟨f₀, hf₀, hw⟩

  have hBdryCarrEq :
      surf2BdryCarrier S.n tris_rem =
        zhSimplexCarrier S.n {a₀, a₁} ∪
        zhSimplexCarrier S.n {a₁, a₂} ∪
        zhSimplexCarrier S.n {a₂, a₀} := by
    ext w
    simp only [surf2BdryCarrier, Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · rintro ⟨e, he, hw⟩
      rcases (hBdryMem e).mp he with rfl | rfl | rfl
      · exact Or.inl (Or.inl hw)
      · exact Or.inl (Or.inr hw)
      · exact Or.inr hw
    · rintro ((hw | hw) | hw)
      · exact ⟨{a₀, a₁}, (hBdryMem {a₀, a₁}).mpr (Or.inl rfl), hw⟩
      · exact ⟨{a₁, a₂}, (hBdryMem {a₁, a₂}).mpr (Or.inr (Or.inl rfl)), hw⟩
      · exact ⟨{a₂, a₀}, (hBdryMem {a₂, a₀}).mpr (Or.inr (Or.inr rfl)), hw⟩

  have hCarrInter :
      surf2Carrier S.n tris_rem ∩ zhSimplexCarrier S.n τ₀ =
        surf2BdryCarrier S.n tris_rem := by
    ext w
    constructor
    · rintro ⟨⟨c, hc_rem, hwc⟩, hwτ₀⟩
      have hw_inter : w ∈ simplexCarrier S.n (c ∩ τ₀) := hSimpInter c τ₀ hwc hwτ₀
      rcases List.mem_map.mp hc_rem with ⟨f, hf_er, rfl⟩
      have hf_mem : f ∈ S.tris := List.mem_of_mem_erase hf_er
      have hf_ne : f ≠ f₀ := ((List.Nodup.mem_erase_iff hTrisNodup).mp hf_er).1
      have hNotSub : ¬ (τ₀ ⊆ pbtcTriFinset f) := (hRemNonSub f hf_mem hf_ne).2
      rw [hBdryCarrEq]
      by_cases ha2 : a₂ ∈ pbtcTriFinset f
      · by_cases ha0 : a₀ ∈ pbtcTriFinset f
        · by_cases ha1 : a₁ ∈ pbtcTriFinset f
          · exfalso
            apply hNotSub
            intro x hx
            simp only [hτ₀_eq, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          · right
            refine hSimpMono (fun x hx => ?_) hw_inter
            rcases Finset.mem_inter.mp hx with ⟨hxf, hxτ⟩
            simp only [hτ₀_eq, Finset.mem_insert, Finset.mem_singleton] at hxτ ⊢
            rcases hxτ with rfl | rfl | rfl
            · exact Or.inr rfl
            · exact False.elim (ha1 hxf)
            · exact Or.inl rfl
        · left; right
          refine hSimpMono (fun x hx => ?_) hw_inter
          rcases Finset.mem_inter.mp hx with ⟨hxf, hxτ⟩
          simp only [hτ₀_eq, Finset.mem_insert, Finset.mem_singleton] at hxτ ⊢
          rcases hxτ with rfl | rfl | rfl
          · exact False.elim (ha0 hxf)
          · exact Or.inl rfl
          · exact Or.inr rfl
      · left; left
        refine hSimpMono (fun x hx => ?_) hw_inter
        rcases Finset.mem_inter.mp hx with ⟨hxf, hxτ⟩
        simp only [hτ₀_eq, Finset.mem_insert, Finset.mem_singleton] at hxτ ⊢
        rcases hxτ with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact False.elim (ha2 hxf)
    · rintro ⟨e, he, hw⟩
      have he_ed : e ∈ surf2Edges S.n tris_rem := (Finset.mem_filter.mp he).1
      rcases (Finset.mem_filter.mp he_ed).2.2 with ⟨c, hc, hec⟩
      have he_τ₀ : e ⊆ τ₀ := ((hSub2_iff e).mpr ((hBdryMem e).mp he)).2
      exact ⟨⟨c, hc, hSimpMono hec hw⟩, hSimpMono he_τ₀ hw⟩

  exact ⟨f₀, hf₀,
    ⟨hRemNeNil, hRemNodup, hRemCard3, hEdgeMult12, hLinks,
      hSkelConn, hBdryNonempty, hBdryConn, hEulerRem⟩,
    hWalk, hτ₀_card, hRemNonSub, hCarrUnion, hCarrInter, hBdryCarrEq⟩


theorem pbtc_sq_perim_cut_subdiv : ∀ (S : PBTCCombSurf2) (f₀ : Fin S.n × Fin S.n × Fin S.n),
      f₀ ∈ S.tris →
      (S.tris.map pbtcTriFinset).Nodup →
      (∀ f ∈ S.tris, (pbtcTriFinset f).card = 3) →
      let tris_rem := (S.tris.erase f₀).map pbtcTriFinset
      (∀ f ∈ S.tris, f ≠ f₀ → pbtcTriFinset f ∈ tris_rem ∧ ¬ (pbtcTriFinset f₀ ⊆ pbtcTriFinset f)) →
      surf2Carrier S.n tris_rem ∩ zhSimplexCarrier S.n (pbtcTriFinset f₀) =
        surf2BdryCarrier S.n tris_rem →
      ∀ (sqTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (Φ : ℝ × ℝ → (Fin S.n → ℝ)),
        IsSquareTri2 sqTris →
        Set.InjOn Φ (closedSquare2 1) →
        (∀ T ∈ sqTris,
          (∃ A : (ℝ × ℝ) →ᵃ[ℝ] (Fin S.n → ℝ), Set.EqOn Φ A (triHull2D T)) ∧
          (∃ g ∈ tris_rem, Φ '' (triHull2D T) ⊆ simplexCarrier S.n g)) →
        (∀ p ∈ closedSquare2 1, Φ p ∈ surf2BdryCarrier S.n tris_rem ↔ max (|p.1|) (|p.2|) = 1) →
        ∃ ts : Fin 4 → List ℝ, IsPBTCValidPerimCuts S.n f₀ Φ ts :=
by
  intro S f₀ _hf₀_mem hNodup _hCard tris_rem hRem hInter_rem
    sqTris Φ hSq hInj_Φ hAff_Φ hBdry_Φ
  have hTrisNodup : S.tris.Nodup := List.Nodup.of_map pbtcTriFinset hNodup
  have hMemTrisRem : ∀ g ∈ tris_rem, ∃ v ∈ pbtcTriFinset f₀, v ∉ g := by
    intro g hg
    rcases List.mem_map.mp hg with ⟨f, hf_erase, rfl⟩
    rcases hTrisNodup.mem_erase_iff.mp hf_erase with ⟨hf_ne, hf_mem⟩
    exact Finset.not_subset.mp (hRem f hf_mem hf_ne).2
  classical
  have hPerimCont : ∀ s : Fin 4, Continuous (pbtcCupPerimPt s) := by
    intro s
    fin_cases s <;> dsimp [pbtcCupPerimPt]
    · exact continuous_const.prodMk continuous_id
    · exact continuous_id.neg.prodMk continuous_const
    · exact continuous_const.prodMk continuous_id.neg
    · exact continuous_id.prodMk continuous_const
  have hPerimInj : ∀ s : Fin 4, Function.Injective (pbtcCupPerimPt s) := by
    intro s t₁ t₂ hEq
    fin_cases s <;> simp [pbtcCupPerimPt] at hEq <;> linarith
  have hPerimAff : ∀ (s : Fin 4) (t₀ t₁ a b : ℝ), a + b = 1 →
      pbtcCupPerimPt s (a * t₀ + b * t₁) = a • pbtcCupPerimPt s t₀ + b • pbtcCupPerimPt s t₁ := by
    intro s t₀ t₁ a b hab
    fin_cases s <;> ext <;> simp [pbtcCupPerimPt] <;> linarith
  have hPerimBdry : ∀ (s : Fin 4) {t : ℝ}, t ∈ Set.Icc (-1 : ℝ) 1 →
      pbtcCupPerimPt s t ∈ closedSquare2 1 ∧
      max (|(pbtcCupPerimPt s t).1|) (|(pbtcCupPerimPt s t).2|) = 1 := by
    intro s t ht
    have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨ht.1, ht.2⟩
    fin_cases s <;> simp [pbtcCupPerimPt, closedSquare2, ht_abs]
  let J (s : Fin 4) (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) : Set ℝ :=
    Set.Icc (-1 : ℝ) 1 ∩ (pbtcCupPerimPt s) ⁻¹' (triHull2D T)
  have hJ_compact : ∀ s T, IsCompact (J s T) := by
    intro s T
    have hFin : ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)).Finite :=
      ((Set.finite_singleton T.2.2).insert T.2.1).insert T.1
    have hCompTri : IsCompact (triHull2D T) :=
      Set.Finite.isCompact_convexHull ℝ hFin
    exact isCompact_Icc.inter_right (hCompTri.isClosed.preimage (hPerimCont s))
  have hJ_convex : ∀ s T, Convex ℝ (J s T) := by
    intro s T t₀ ht₀ t₁ ht₁ a b ha hb hab
    refine ⟨convex_Icc (-1 : ℝ) 1 ht₀.1 ht₁.1 ha hb hab, ?_⟩
    change pbtcCupPerimPt s (a * t₀ + b * t₁) ∈ triHull2D T
    rw [hPerimAff s t₀ t₁ a b hab]
    exact (convex_convexHull ℝ ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ))) ht₀.2 ht₁.2 ha hb hab
  have hJ_Icc : ∀ s T, (J s T).Nonempty →
      sInf (J s T) ∈ Set.Icc (-1 : ℝ) 1 ∧
      sSup (J s T) ∈ Set.Icc (-1 : ℝ) 1 ∧
      J s T = Set.Icc (sInf (J s T)) (sSup (J s T)) := by
    intro s T hNe
    have hLeast := (hJ_compact s T).isLeast_sInf hNe
    have hGreatest := (hJ_compact s T).isGreatest_sSup hNe
    refine ⟨hLeast.1.1, hGreatest.1.1, Set.Subset.antisymm ?_ ?_⟩
    · intro t ht
      exact ⟨hLeast.2 ht, hGreatest.2 ht⟩
    · exact (hJ_convex s T).ordConnected.out hLeast.1 hGreatest.1
  let rawCuts (s : Fin 4) : List ℝ :=
    (-1 : ℝ) :: (1 : ℝ) :: sqTris.flatMap (fun T =>
      if (J s T).Nonempty then [sInf (J s T), sSup (J s T)] else [])
  let P (s : Fin 4) : Finset ℝ := (rawCuts s).toFinset
  let ts (s : Fin 4) : List ℝ := (P s).sort (· ≤ ·)
  have hNegOne_P : ∀ s, (-1 : ℝ) ∈ P s := by
    intro s
    exact List.mem_toFinset.mpr List.mem_cons_self
  have hOne_P : ∀ s, (1 : ℝ) ∈ P s := by
    intro s
    exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ List.mem_cons_self)
  have hEnds_P : ∀ s T, T ∈ sqTris → (J s T).Nonempty →
      sInf (J s T) ∈ P s ∧ sSup (J s T) ∈ P s := by
    intro s T hT hNe
    constructor
    · refine List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_))
      exact List.mem_flatMap.mpr ⟨T, hT, by simp [hNe]⟩
    · refine List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_))
      exact List.mem_flatMap.mpr ⟨T, hT, by simp [hNe]⟩
  have hP_Icc : ∀ s x, x ∈ P s → x ∈ Set.Icc (-1 : ℝ) 1 := by
    intro s x hx
    rcases List.mem_cons.mp (List.mem_toFinset.mp hx) with rfl | hx1
    · constructor <;> norm_num
    · rcases List.mem_cons.mp hx1 with rfl | hx2
      · constructor <;> norm_num
      · rcases List.mem_flatMap.mp hx2 with ⟨T, _, hxT⟩
        by_cases hNe : (J s T).Nonempty
        · simp only [hNe, ↓reduceIte] at hxT
          rcases List.mem_cons.mp hxT with rfl | hxSup
          · exact (hJ_Icc s T hNe).1
          · rcases List.mem_singleton.mp hxSup with rfl
            exact (hJ_Icc s T hNe).2.1
        · simp only [hNe, ↓reduceIte] at hxT
          cases hxT
  refine ⟨ts, fun s => ?_⟩
  have hNodupL : (ts s).Nodup := (P s).sort_nodup (· ≤ ·)
  have hPairL : (ts s).Pairwise (· ≤ ·) := (P s).pairwise_sort (· ≤ ·)
  have hMemL : ∀ x, x ∈ ts s ↔ x ∈ P s := fun x => (P s).mem_sort (· ≤ ·)
  have hts_lt : ∀ (i j : ℕ) (hj : j < (ts s).length) (hij : i < j),
      (ts s)[i]'(Nat.lt_trans hij hj) < (ts s)[j]'hj := by
    intro i j hj hij
    have hi : i < (ts s).length := Nat.lt_trans hij hj
    have hle : (ts s)[i]'hi ≤ (ts s)[j]'hj := List.pairwise_iff_getElem.mp hPairL i j hi hj hij
    have hne : (ts s)[i]'hi ≠ (ts s)[j]'hj := (hNodupL.getElem_inj_iff).not.mpr (Nat.ne_of_lt hij)
    exact lt_of_le_of_ne hle hne
  have hts_le : ∀ (i j : ℕ) (hj : j < (ts s).length) (hij : i ≤ j),
      (ts s)[i]'(Nat.lt_of_le_of_lt hij hj) ≤ (ts s)[j]'hj := by
    intro i j hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (hts_lt i j hj hlt)
  obtain ⟨i₀, hi₀, hLi₀⟩ := List.mem_iff_getElem.mp ((hMemL (-1)).mpr (hNegOne_P s))
  obtain ⟨i₁, hi₁, hLi₁⟩ := List.mem_iff_getElem.mp ((hMemL 1).mpr (hOne_P s))
  have hi₀_ne_i₁ : i₀ ≠ i₁ := by
    intro hEq
    subst hEq
    linarith [hLi₀, hLi₁]
  have hLen2 : 2 ≤ (ts s).length := by omega
  have hFirst : ∀ h0 : 0 < (ts s).length, (ts s)[0]'h0 = -1 := by
    intro h0
    have hlo : (-1 : ℝ) ≤ (ts s)[0]'h0 := (hP_Icc s _ ((hMemL _).mp (List.getElem_mem h0))).1
    have hhi : (ts s)[0]'h0 ≤ (-1 : ℝ) := hLi₀ ▸ hts_le 0 i₀ hi₀ (Nat.zero_le i₀)
    exact le_antisymm hhi hlo
  have hLast : ∀ hL : (ts s).length - 1 < (ts s).length, (ts s)[(ts s).length - 1]'hL = 1 := by
    intro hL
    have hhi : (ts s)[(ts s).length - 1]'hL ≤ (1 : ℝ) :=
      (hP_Icc s _ ((hMemL _).mp (List.getElem_mem hL))).2
    have hlo : (1 : ℝ) ≤ (ts s)[(ts s).length - 1]'hL :=
      hLi₁ ▸ hts_le i₁ ((ts s).length - 1) hL (by omega)
    exact le_antisymm hhi hlo
  have hNoGap : ∀ (k : ℕ) (hk : k + 1 < (ts s).length) (x : ℝ), x ∈ P s →
      ¬ ((ts s)[k]'(Nat.lt_of_succ_lt hk) < x ∧ x < (ts s)[k + 1]'hk) := by
    intro k hk x hx ⟨hx_lo, hx_hi⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ((hMemL x).mpr hx)
    by_cases hjk : j ≤ k
    · exact not_le_of_gt hx_lo (hts_le j k (Nat.lt_of_succ_lt hk) hjk)
    · have hkj : k + 1 ≤ j := by omega
      exact not_le_of_gt hx_hi (hts_le (k + 1) j hj hkj)
  refine ⟨hLen2, hFirst, hLast, fun k hk => hts_lt k (k + 1) hk (Nat.lt_succ_self k), ?_⟩
  intro k hk
  have hk0 : k < (ts s).length := Nat.lt_of_succ_lt hk
  let t₀ := (ts s)[k]'hk0
  let t₁ := (ts s)[k + 1]'hk
  let p₀ := pbtcCupPerimPt s t₀
  let p₁ := pbtcCupPerimPt s t₁
  let w₀ := Φ p₀
  let w₁ := Φ p₁
  have ht₀_lt_t₁ : t₀ < t₁ := hts_lt k (k + 1) hk (Nat.lt_succ_self k)
  have ht₀_Icc : t₀ ∈ Set.Icc (-1 : ℝ) 1 := hP_Icc s t₀ ((hMemL t₀).mp (List.getElem_mem hk0))
  have ht₁_Icc : t₁ ∈ Set.Icc (-1 : ℝ) 1 := hP_Icc s t₁ ((hMemL t₁).mp (List.getElem_mem hk))
  let m : ℝ := (t₀ + t₁) / 2
  have hm_lo : t₀ < m := by dsimp [m]; linarith
  have hm_hi : m < t₁ := by dsimp [m]; linarith
  have hm_Icc : m ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ht₀_Icc.1], by linarith [ht₁_Icc.2]⟩
  have hm_sq : pbtcCupPerimPt s m ∈ closedSquare2 1 := (hPerimBdry s hm_Icc).1
  rw [hSq.2.2] at hm_sq
  rcases hm_sq with ⟨T_k, hTk_mem, hm_tri⟩
  have hNe_k : (J s T_k).Nonempty := ⟨m, hm_Icc, hm_tri⟩
  rcases hEnds_P s T_k hTk_mem hNe_k with ⟨ha_P, hb_P⟩
  have hJIcc_k := (hJ_Icc s T_k hNe_k).2.2
  have hm_ab : m ∈ Set.Icc (sInf (J s T_k)) (sSup (J s T_k)) := hJIcc_k ▸ ⟨hm_Icc, hm_tri⟩
  have ha_le_t₀ : sInf (J s T_k) ≤ t₀ := by
    by_contra hlt
    exact hNoGap k hk (sInf (J s T_k)) ha_P ⟨lt_of_not_ge hlt, lt_of_le_of_lt hm_ab.1 hm_hi⟩
  have ht₁_le_b : t₁ ≤ sSup (J s T_k) := by
    by_contra hlt
    exact hNoGap k hk (sSup (J s T_k)) hb_P ⟨lt_of_lt_of_le hm_lo hm_ab.2, lt_of_not_ge hlt⟩
  have hSubTri : ∀ t ∈ Set.Icc t₀ t₁, pbtcCupPerimPt s t ∈ triHull2D T_k := by
    intro t ht
    have ht_ab : t ∈ Set.Icc (sInf (J s T_k)) (sSup (J s T_k)) :=
      ⟨le_trans ha_le_t₀ ht.1, le_trans ht.2 ht₁_le_b⟩
    rw [← hJIcc_k] at ht_ab
    exact ht_ab.2
  have hp₀_tri : p₀ ∈ triHull2D T_k := hSubTri t₀ ⟨le_rfl, le_of_lt ht₀_lt_t₁⟩
  have hp₁_tri : p₁ ∈ triHull2D T_k := hSubTri t₁ ⟨le_of_lt ht₀_lt_t₁, le_rfl⟩
  obtain ⟨⟨A, hEqA⟩, ⟨g, hg_mem, hg_sub⟩⟩ := hAff_Φ T_k hTk_mem
  have hp₀_bdry := hPerimBdry s ht₀_Icc
  have hp₁_bdry := hPerimBdry s ht₁_Icc
  have hw₀_bdry : w₀ ∈ surf2BdryCarrier S.n tris_rem := (hBdry_Φ p₀ hp₀_bdry.1).mpr hp₀_bdry.2
  have hw₁_bdry : w₁ ∈ surf2BdryCarrier S.n tris_rem := (hBdry_Φ p₁ hp₁_bdry.1).mpr hp₁_bdry.2
  rw [← hInter_rem] at hw₀_bdry hw₁_bdry
  obtain ⟨v, hv_f₀, hv_not_g⟩ := hMemTrisRem g hg_mem
  have hw₀_g : w₀ ∈ simplexCarrier S.n g := hg_sub (Set.mem_image_of_mem Φ hp₀_tri)
  have hw₁_g : w₁ ∈ simplexCarrier S.n g := hg_sub (Set.mem_image_of_mem Φ hp₁_tri)
  refine ⟨?_, ?_, hw₀_bdry.2, hw₁_bdry.2, ⟨v, hv_f₀, hw₀_g.2.2 v hv_not_g, hw₁_g.2.2 v hv_not_g⟩⟩
  · intro α hα
    have htα : (1 - α) * t₀ + α * t₁ ∈ Set.Icc t₀ t₁ := by
      constructor <;> nlinarith [hα.1, hα.2, ht₀_lt_t₁]
    have hpα_tri : (1 - α) • p₀ + α • p₁ ∈ triHull2D T_k := by
      rw [← hPerimAff s t₀ t₁ (1 - α) α (by ring)]
      exact hSubTri _ htα
    calc Φ ((1 - α) • p₀ + α • p₁)
        = A ((1 - α) • p₀ + α • p₁) := hEqA hpα_tri
      _ = A (AffineMap.lineMap p₀ p₁ α) := by rw [AffineMap.lineMap_apply_module]
      _ = AffineMap.lineMap (A p₀) (A p₁) α := AffineMap.apply_lineMap A p₀ p₁ α
      _ = (1 - α) • A p₀ + α • A p₁ := AffineMap.lineMap_apply_module (A p₀) (A p₁) α
      _ = (1 - α) • w₀ + α • w₁ := by rw [← hEqA hp₀_tri, ← hEqA hp₁_tri]
  · intro hw_eq
    have hp_eq : p₀ = p₁ := hInj_Φ hp₀_bdry.1 hp₁_bdry.1 hw_eq
    have ht_eq : t₀ = t₁ := hPerimInj s hp_eq
    linarith [ht₀_lt_t₁]

