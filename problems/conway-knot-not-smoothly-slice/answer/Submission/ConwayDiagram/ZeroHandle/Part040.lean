import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part01
import Submission.ConwayDiagram.ZeroHandle.Part039

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem ssbc_surgered_component_pairing_and_tri_dichotomy : ∀ (N N' : ZHCombMan3)
      (π' : (Fin N'.n → ℝ) →ₗ[ℝ] (Fin N.n → ℝ))
      (B_in B_out : Set (Fin N.n → ℝ))
      (m : ℕ)
      (S_fam : Fin m → PBTCCombSurf2)
      (ι_fam : (j : Fin m) → Fin (S_fam j).n → Fin N.n)
      (bic_fam : (j : Fin m) → (Fin (S_fam j).n → ℝ) × ℝ → (Fin N.n → ℝ))
      (U_in U_out U_pos U_neg : Set (Fin N.n → ℝ))
      (u_N : Fin N.n → ℝ)
      (c_in c_out : ℝ)
      (j_a : Fin m)
      (E_N E_hat : R3 → (Fin N.n → ℝ))
      (X_0 S_all U_pos_new U_neg_new : Set (Fin N.n → ℝ))
      (B_all : (Fin N.n → ℝ) × ℝ → (Fin N.n → ℝ))
      (π_surf : (Fin N.n → ℝ) → (Fin N.n → ℝ))
      (τ_B : (Fin N.n → ℝ) → ℝ)
      (Λ : List (Fin N.n → ℝ))
      (m' : ℕ)
      (S_fam' : Fin m' → PBTCCombSurf2)
      (ι_fam' : (j : Fin m') → Fin (S_fam' j).n → Fin N'.n)
      (k_a : ℕ)
      (S_comp_a : Fin k_a → PBTCCombSurf2)
      (ι_comp_a : (i : Fin k_a) → Fin (S_comp_a i).n → Fin N'.n),
      IsPECSSepBicollaredSurf N B_in B_out m S_fam ι_fam bic_fam U_in U_out →
      IsSSBCRescaledSurgeredCollarSys N B_in B_out m S_fam ι_fam bic_fam U_pos U_neg
        u_N c_in c_out j_a E_N E_hat X_0 S_all U_pos_new U_neg_new B_all π_surf τ_B Λ →
      IsSSBCLambdaRefinement N Λ N' π' →
      IsSSBCExtractedSurfFam N' (π' ⁻¹' S_all ∩ N'.carrier) m' S_fam' ι_fam' →
      IsSSBCExtractedSurfFam N'
        (π' ⁻¹' (pbtcPushLinear (ι_fam j_a) '' (S_fam j_a).carrier) ∩ N'.carrier)
        k_a S_comp_a ι_comp_a →
      ∃ (origIdx : Fin m' → Fin m)
        (S_orig_a : PBTCCombSurf2)
        (ι_orig_a : Fin S_orig_a.n → Fin N'.n),
        IsPBTCClosedOrientSurf2 S_orig_a ∧
        IsPreconnected S_orig_a.carrier ∧
        Function.Injective ι_orig_a ∧
        Set.MapsTo (pbtcPushLinear ι_orig_a) S_orig_a.carrier N'.carrier ∧
        π' '' (pbtcPushLinear ι_orig_a '' S_orig_a.carrier) =
          pbtcPushLinear (ι_fam j_a) '' (S_fam j_a).carrier ∧
        (∀ f' ∈ S_orig_a.tris, ∃ f ∈ (S_fam j_a).tris,
          π' '' (pbtcPushLinear ι_orig_a '' zhSimplexCarrier S_orig_a.n (pbtcTriFinset f')) ⊆
            pbtcPushLinear (ι_fam j_a) '' zhSimplexCarrier (S_fam j_a).n (pbtcTriFinset f)) ∧
        (∀ j : Fin m, j ≠ j_a →
          (∃! j' : Fin m', origIdx j' = j) ∧
          ∀ j' : Fin m', origIdx j' = j →
            π' '' (pbtcPushLinear (ι_fam' j') '' (S_fam' j').carrier) =
              pbtcPushLinear (ι_fam j) '' (S_fam j).carrier ∧
            ∀ f' ∈ (S_fam' j').tris, ∃ f ∈ (S_fam j).tris,
              π' '' (pbtcPushLinear (ι_fam' j') ''
                zhSimplexCarrier (S_fam' j').n (pbtcTriFinset f')) ⊆
                pbtcPushLinear (ι_fam j) '' zhSimplexCarrier (S_fam j).n (pbtcTriFinset f)) ∧
        (⋃ j' ∈ Finset.univ.filter (fun j' => origIdx j' = j_a),
          π' '' (pbtcPushLinear (ι_fam' j') '' (S_fam' j').carrier)) = X_0 ∧
        (∀ j' : Fin m', origIdx j' = j_a →
          (E_hat '' ssbcLidPos ⊆ π' '' (pbtcPushLinear (ι_fam' j') '' (S_fam' j').carrier) ∨
           E_hat '' ssbcLidNeg ⊆ π' '' (pbtcPushLinear (ι_fam' j') '' (S_fam' j').carrier))) ∧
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
                 E_hat ((1 - α) • x₁ + α • x₂) = (1 - α) • E_hat x₁ + α • E_hat x₂)) :=
by
  classical
  intro N N' π' B_in B_out m S_fam ι_fam bic_fam U_in U_out U_pos U_neg
    u_N c_in c_out j_a E_N E_hat X_0 S_all U_pos_new U_neg_new B_all π_surf τ_B Λ
    m' S_fam' ι_fam' k_a S_comp_a ι_comp_a
    hSep hColSys hRef hExt_all hExt_origA
  rcases hSep with ⟨_, _, _, _, _, _, _, _, _, hSep_surf, hSep_disj, _⟩
  rcases hColSys with ⟨hPA_Ehat, hInj_Ehat, _, _, _, _,
    hWall_fwd, hWall_conv, hComp_X0, _, hX0_eq, hX0_path,
    hSall_eq, hDisj_X0_inact, _, _, hMaps_Ball, hBall0,
    _, _, _, _, _, _, _, _, _, _, _, hLamDich, _, _, hEhat_aff⟩
  rcases hRef with ⟨_, hInj_π', hCarr_π', _, hRef_tet, hRef_simp⟩

  let S_orig : Fin m → Set (Fin N.n → ℝ) :=
    fun j => pbtcPushLinear (ι_fam j) '' (S_fam j).carrier
  let X_rem : Set (Fin N.n → ℝ) :=
    S_orig j_a \ E_hat '' {x ∈ ssbcPlugBox | |x 2| < 1 / 2}

  have hPreconnSelect : ∀ {ι : Type} [DecidableEq ι] (I : Finset ι)
      (F : ι → Set (Fin N.n → ℝ)) (i₀ : ι) (Z : Set (Fin N.n → ℝ)),
      i₀ ∈ I →
      IsPreconnected Z →
      (∀ i ∈ I, IsClosed (F i)) →
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (F i) (F j)) →
      Z ⊆ (⋃ i ∈ I, F i) →
      (Z ∩ F i₀).Nonempty →
      Z ⊆ F i₀ := by
    intro ι _ I F i₀ Z hi₀ hPre hCl hDisj hCov hMeet
    let U : Set (Fin N.n → ℝ) := F i₀
    let V : Set (Fin N.n → ℝ) := ⋃ i ∈ I.erase i₀, F i
    have hClU : IsClosed U := hCl i₀ hi₀
    have hClV : IsClosed V :=
      (I.erase i₀).finite_toSet.isClosed_biUnion fun i hi =>
        hCl i (Finset.mem_of_mem_erase hi)
    have hSubUV : Z ⊆ U ∪ V := by
      intro z hz
      rcases Set.mem_iUnion₂.mp (hCov hz) with ⟨i, hiI, hzi⟩
      by_cases hii : i = i₀
      · subst hii; exact Or.inl hzi
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_erase.mpr ⟨hii, hiI⟩, hzi⟩)
    have hUV_disj : ∀ x, ¬ (x ∈ U ∧ x ∈ V) := by
      rintro x ⟨hxU, hxV⟩
      rcases Set.mem_iUnion₂.mp hxV with ⟨i, hi_er, hxi⟩
      rcases Finset.mem_erase.mp hi_er with ⟨hne, hiI⟩
      exact Set.disjoint_left.mp (hDisj i₀ hi₀ i hiI (Ne.symm hne)) hxU hxi
    have hInter : Z ∩ (U ∩ V) = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, hxU, hxV⟩
      exact hUV_disj x ⟨hxU, hxV⟩
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hPre U V hClU hClV hSubUV hInter with
      hZU | hZV
    · exact hZU
    · exfalso
      rcases hMeet with ⟨z₀, hz₀Z, hz₀U⟩
      exact hUV_disj z₀ ⟨hz₀U, hZV hz₀Z⟩

  have hCompSimp : ∀ (n₀ : ℕ) (s : Finset (Fin n₀)), IsCompact (zhSimplexCarrier n₀ s) := by
    intro n₀ s
    have hClosed : IsClosed (zhSimplexCarrier n₀ s) := by
      have hEq : zhSimplexCarrier n₀ s =
          (⋂ i : Fin n₀, {w : Fin n₀ → ℝ | 0 ≤ w i}) ∩
          ({w : Fin n₀ → ℝ | ∑ i : Fin n₀, w i = 1} ∩
           ⋂ i : Fin n₀, {w : Fin n₀ → ℝ | i ∉ s → w i = 0}) := by
        ext w
        simp [zhSimplexCarrier, and_assoc]
      rw [hEq]
      refine (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        ((isClosed_eq (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const).inter
         (isClosed_iInter fun i => ?_))
      by_cases hi : i ∈ s
      · simp [hi, isClosed_univ]
      · simpa [hi] using isClosed_eq (continuous_apply i) continuous_const
    refine IsCompact.of_isClosed_subset
      (isCompact_univ_pi fun _ : Fin n₀ => (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)))
      hClosed ?_
    intro w hw i _
    refine ⟨hw.1 i, ?_⟩
    have hle : w i ≤ ∑ k : Fin n₀, w k :=
      Finset.single_le_sum (fun k _ => hw.1 k) (Finset.mem_univ i)
    linarith [hw.2.1]

  have hCompSurf : ∀ S : PBTCCombSurf2, IsCompact S.carrier := by
    intro S
    have hEq : S.carrier = ⋃ f ∈ S.tris.toFinset, zhSimplexCarrier S.n (pbtcTriFinset f) := by
      ext w
      simp [PBTCCombSurf2.carrier]
    rw [hEq]
    exact S.tris.toFinset.finite_toSet.isCompact_biUnion fun f _ =>
      hCompSimp S.n (pbtcTriFinset f)

  have hSingleMemSimp : ∀ {n₀ : ℕ} {s : Finset (Fin n₀)} {v : Fin n₀},
      v ∈ s → Pi.single v (1 : ℝ) ∈ zhSimplexCarrier n₀ s := by
    intro n₀ s v hv
    refine ⟨?_, ?_, ?_⟩
    · intro i; simp only [Pi.single_apply]; split_ifs <;> norm_num
    · simp
    · intro i hi
      have hne : i ≠ v := fun hEq => hi (hEq ▸ hv)
      simp [hne]

  have hSurfNonempty : ∀ {S : PBTCCombSurf2}, IsPBTCClosedOrientSurf2 S → S.carrier.Nonempty := by
    intro S hS
    obtain ⟨f₀, hf₀⟩ := List.exists_mem_of_ne_nil S.tris hS.1
    refine ⟨Pi.single f₀.1 (1 : ℝ), f₀, hf₀, hSingleMemSimp ?_⟩
    simp [pbtcTriFinset]

  have hContPush : ∀ {m₀ n₀ : ℕ} (ι : Fin m₀ → Fin n₀), Continuous (pbtcPushLinear ι) := by
    intro m₀ n₀ ι
    change Continuous (fun u : Fin m₀ → ℝ => ∑ i : Fin m₀, u i • Pi.single (ι i) (1 : ℝ))
    exact continuous_finset_sum _ fun i _ => (continuous_apply i).smul continuous_const

  have hCont_π' : Continuous π' := π'.continuous_of_finiteDimensional

  have hPushSingle : ∀ {m₀ n₀ : ℕ} (ι : Fin m₀ → Fin n₀) (i : Fin m₀),
      pbtcPushLinear ι (Pi.single i (1 : ℝ)) = Pi.single (ι i) (1 : ℝ) := by
    intro m₀ n₀ ι i
    change (∑ k : Fin m₀, ((Pi.single i (1 : ℝ) : Fin m₀ → ℝ) k) •
        (Pi.single (ι k) (1 : ℝ) : Fin n₀ → ℝ)) =
      Pi.single (ι i) (1 : ℝ)
    simp [Pi.single_apply]

  have hPushSum : ∀ {m₀ n₀ : ℕ} (ι : Fin m₀ → Fin n₀) (u : Fin m₀ → ℝ),
      (∑ k : Fin n₀, pbtcPushLinear ι u k) = ∑ i : Fin m₀, u i := by
    intro m₀ n₀ ι u
    change (∑ k : Fin n₀, (∑ i : Fin m₀, u i • Pi.single (ι i) (1 : ℝ)) k) = ∑ i : Fin m₀, u i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum]
    have h1 : (∑ k : Fin n₀, (Pi.single (ι i) (1 : ℝ) : Fin n₀ → ℝ) k) = 1 := by simp
    rw [h1, mul_one]

  have hPushSimpEq : ∀ {m₀ n₀ : ℕ} {ι : Fin m₀ → Fin n₀}, Function.Injective ι →
      ∀ g : Finset (Fin m₀),
        pbtcPushLinear ι '' zhSimplexCarrier m₀ g = zhSimplexCarrier n₀ (g.image ι) := by
    intro m₀ n₀ ι hι g
    ext w
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · intro k
        change 0 ≤ (∑ i : Fin m₀, u i • Pi.single (ι i) (1 : ℝ)) k
        rw [Finset.sum_apply]
        refine Finset.sum_nonneg fun i _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        split_ifs
        · exact mul_nonneg (hu.1 i) zero_le_one
        · simp
      · rw [hPushSum ι u, hu.2.1]
      · intro k hk
        change (∑ i : Fin m₀, u i • Pi.single (ι i) (1 : ℝ)) k = 0
        rw [Finset.sum_apply]
        refine Finset.sum_eq_zero fun i _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        by_cases hig : i ∈ g
        · have hne : k ≠ ι i := fun hEq => hk (hEq ▸ Finset.mem_image_of_mem ι hig)
          rw [Pi.single_eq_of_ne hne, mul_zero]
        · rw [hu.2.2 i hig, zero_mul]
    · intro hw
      let u : Fin m₀ → ℝ := fun i => w (ι i)
      have hPush_u : pbtcPushLinear ι u = w := by
        ext k
        change (∑ i : Fin m₀, u i • Pi.single (ι i) (1 : ℝ)) k = w k
        rw [Finset.sum_apply]
        by_cases hk : ∃ i₀ : Fin m₀, ι i₀ = k
        · rcases hk with ⟨i₀, rfl⟩
          have hterm : ∀ x : Fin m₀,
              (u x • Pi.single (ι x) (1 : ℝ)) (ι i₀) = if x = i₀ then w (ι i₀) else 0 := by
            intro x
            by_cases hxi : x = i₀
            · subst hxi; simp [u, Pi.single_apply]
            · have hne : ι i₀ ≠ ι x := fun hEq => hxi (hι hEq.symm)
              simp [u, Pi.single_apply, hne, hxi]
          simp [hterm]
        · push_neg at hk
          have hsum0 : ∑ x : Fin m₀, (u x • Pi.single (ι x) (1 : ℝ)) k = 0 := by
            refine Finset.sum_eq_zero fun x _ => ?_
            have hne : k ≠ ι x := (hk x).symm
            simp [Pi.single_apply, hne]
          have hkg : k ∉ g.image ι := by
            intro hmem
            rcases Finset.mem_image.mp hmem with ⟨x, _, hEq⟩
            exact hk x hEq
          rw [hsum0, hw.2.2 k hkg]
      refine ⟨u, ⟨fun i => hw.1 (ι i), ?_, ?_⟩, hPush_u⟩
      · rw [← hPushSum ι u, hPush_u, hw.2.1]
      · intro i hig
        have h_not_img : ι i ∉ g.image ι := by
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨j, hjg, hEq⟩
          exact hig (hι hEq ▸ hjg)
        exact hw.2.2 (ι i) h_not_img

  have hImgPre : ∀ {A : Set (Fin N.n → ℝ)}, A ⊆ N.carrier →
      π' '' (π' ⁻¹' A ∩ N'.carrier) = A := by
    intro A hA
    ext z
    constructor
    · rintro ⟨w, ⟨hwA, _⟩, rfl⟩
      exact hwA
    · intro hz
      have hzN : z ∈ π' '' N'.carrier := by
        rw [hCarr_π']
        exact hA hz
      rcases hzN with ⟨w, hwN', rfl⟩
      exact ⟨w, ⟨hz, hwN'⟩, rfl⟩

  have hSorig_bic : ∀ j : Fin m,
      S_orig j ⊆ bic_fam j '' ((S_fam j).carrier ×ˢ Set.Icc (-2 : ℝ) 2) := by
    rintro j _ ⟨u, hu, rfl⟩
    obtain ⟨_, _, _, _, _, _, _, hBic0, _⟩ := hSep_surf j
    exact ⟨(u, 0), ⟨hu, by norm_num, by norm_num⟩, hBic0 u hu⟩

  have hSorig_sub : ∀ j : Fin m, S_orig j ⊆ N.carrier := by
    intro j w hw
    rcases hSorig_bic j hw with ⟨q, hq, rfl⟩
    obtain ⟨_, _, _, _, _, _, hMaps_b, _⟩ := hSep_surf j
    exact (hMaps_b hq).1

  have hSorig_ne : ∀ j : Fin m, (S_orig j).Nonempty :=
    fun j => (hSurfNonempty (hSep_surf j).1).image (pbtcPushLinear (ι_fam j))

  have hSorig_comp : ∀ j : Fin m, IsCompact (S_orig j) :=
    fun j => (hCompSurf (S_fam j)).image (hContPush (ι_fam j))

  have hSorig_closed : ∀ j : Fin m, IsClosed (S_orig j) :=
    fun j => (hSorig_comp j).isClosed

  have hSorig_pre : ∀ j : Fin m, IsPreconnected (S_orig j) :=
    fun j => (hSep_surf j).2.1.image _ (hContPush (ι_fam j)).continuousOn

  have hSorig_disj : ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → Disjoint (S_orig j₁) (S_orig j₂) :=
    fun j₁ j₂ hne => (hSep_disj j₁ j₂ hne).mono (hSorig_bic j₁) (hSorig_bic j₂)

  have hSall_sub : S_all ⊆ N.carrier := by
    intro p hp
    have hp0 : (p, (0 : ℝ)) ∈ S_all ×ˢ Set.Icc (-2 : ℝ) 2 := ⟨hp, by norm_num, by norm_num⟩
    rw [← hBall0 p hp]
    exact (hMaps_Ball hp0).1.1

  let D' : Fin k_a → Set (Fin N'.n → ℝ) :=
    fun i => pbtcPushLinear (ι_comp_a i) '' (S_comp_a i).carrier
  let D : Fin k_a → Set (Fin N.n → ℝ) := fun i => π' '' D' i
  have hD'_union : (⋃ i : Fin k_a, D' i) = π' ⁻¹' (S_orig j_a) ∩ N'.carrier :=
    hExt_origA.2.2.1
  have hD'_sub : ∀ i : Fin k_a, D' i ⊆ N'.carrier := by
    intro i w hw
    have hwU : w ∈ ⋃ r : Fin k_a, D' r := Set.mem_iUnion.mpr ⟨i, hw⟩
    rw [hD'_union] at hwU
    exact hwU.2
  have hD_union : (⋃ i : Fin k_a, D i) = S_orig j_a := by
    calc (⋃ i : Fin k_a, D i)
        = π' '' (⋃ i : Fin k_a, D' i) := Set.image_iUnion.symm
      _ = π' '' (π' ⁻¹' (S_orig j_a) ∩ N'.carrier) := by rw [hD'_union]
      _ = S_orig j_a := hImgPre (hSorig_sub j_a)
  have hD_ne : ∀ i : Fin k_a, (D i).Nonempty :=
    fun i => ((hSurfNonempty (hExt_origA.1 i).1).image _).image π'
  have hD_closed : ∀ i : Fin k_a, IsClosed (D i) :=
    fun i => (((hCompSurf (S_comp_a i)).image (hContPush (ι_comp_a i))).image hCont_π').isClosed
  have hD_disj : ∀ i₁ i₂ : Fin k_a, i₁ ≠ i₂ → Disjoint (D i₁) (D i₂) := by
    intro i₁ i₂ hne
    rw [Set.disjoint_left]
    rintro _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, hEq⟩
    have hw_eq : w₁ = w₂ := hInj_π' (hD'_sub i₁ hw₁) (hD'_sub i₂ hw₂) hEq.symm
    exact Set.disjoint_left.mp (hExt_origA.2.1 i₁ i₂ hne) hw₁ (hw_eq ▸ hw₂)
  have hk_a_pos : 0 < k_a := by
    refine Nat.pos_of_ne_zero fun hk0 => ?_
    subst hk0
    rcases hSorig_ne j_a with ⟨z, hz⟩
    rw [← hD_union] at hz
    rcases Set.mem_iUnion.mp hz with ⟨i, _⟩
    exact Fin.elim0 i
  let i₀ : Fin k_a := ⟨0, hk_a_pos⟩
  have hDi0_sub : D i₀ ⊆ S_orig j_a := by
    rw [← hD_union]
    exact Set.subset_iUnion D i₀
  have hSorig_sub_Di0 : S_orig j_a ⊆ D i₀ := by
    rcases hD_ne i₀ with ⟨z₀, hz₀⟩
    refine hPreconnSelect Finset.univ D i₀ (S_orig j_a) (Finset.mem_univ i₀)
      (hSorig_pre j_a) (fun i _ => hD_closed i) (fun i₁ _ i₂ _ hne => hD_disj i₁ i₂ hne) ?_
      ⟨z₀, hDi0_sub hz₀, hz₀⟩
    intro z hz
    rw [← hD_union] at hz
    rcases Set.mem_iUnion.mp hz with ⟨i, hzi⟩
    exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, hzi⟩
  have hDi0_eq : D i₀ = S_orig j_a := Set.Subset.antisymm hDi0_sub hSorig_sub_Di0
  have hUniq_ka : ∀ i : Fin k_a, i = i₀ := by
    intro i
    by_contra hne
    rcases hD_ne i with ⟨z, hzi⟩
    have hz_ja : z ∈ S_orig j_a := by
      rw [← hD_union]
      exact Set.mem_iUnion.mpr ⟨i, hzi⟩
    rw [← hDi0_eq] at hz_ja
    exact Set.disjoint_left.mp (hD_disj i i₀ hne) hzi hz_ja
  let S_orig_a : PBTCCombSurf2 := S_comp_a i₀
  let ι_orig_a : Fin S_orig_a.n → Fin N'.n := ι_comp_a i₀

  let C' : Fin m' → Set (Fin N'.n → ℝ) :=
    fun j' => pbtcPushLinear (ι_fam' j') '' (S_fam' j').carrier
  let C : Fin m' → Set (Fin N.n → ℝ) := fun j' => π' '' C' j'
  have hC'_union : (⋃ j' : Fin m', C' j') = π' ⁻¹' S_all ∩ N'.carrier := hExt_all.2.2.1
  have hC'_sub : ∀ j' : Fin m', C' j' ⊆ N'.carrier := by
    intro j' w hw
    have hwU : w ∈ ⋃ r : Fin m', C' r := Set.mem_iUnion.mpr ⟨j', hw⟩
    rw [hC'_union] at hwU
    exact hwU.2
  have hC_union : (⋃ j' : Fin m', C j') = S_all := by
    calc (⋃ j' : Fin m', C j')
        = π' '' (⋃ j' : Fin m', C' j') := Set.image_iUnion.symm
      _ = π' '' (π' ⁻¹' S_all ∩ N'.carrier) := by rw [hC'_union]
      _ = S_all := hImgPre hSall_sub
  have hC_ne : ∀ j' : Fin m', (C j').Nonempty :=
    fun j' => ((hSurfNonempty (hExt_all.1 j').1).image _).image π'
  have hC_closed : ∀ j' : Fin m', IsClosed (C j') :=
    fun j' => (((hCompSurf (S_fam' j')).image (hContPush (ι_fam' j'))).image hCont_π').isClosed
  have hC_pre : ∀ j' : Fin m', IsPreconnected (C j') :=
    fun j' => ((hExt_all.1 j').2.1.image _ (hContPush (ι_fam' j')).continuousOn).image
      π' hCont_π'.continuousOn
  have hC_disj : ∀ j₁' j₂' : Fin m', j₁' ≠ j₂' → Disjoint (C j₁') (C j₂') := by
    intro j₁' j₂' hne
    rw [Set.disjoint_left]
    rintro _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, hEq⟩
    have hw_eq : w₁ = w₂ := hInj_π' (hC'_sub j₁' hw₁) (hC'_sub j₂' hw₂) hEq.symm
    exact Set.disjoint_left.mp (hExt_all.2.1 j₁' j₂' hne) hw₁ (hw_eq ▸ hw₂)

  let Y : Fin m → Set (Fin N.n → ℝ) := fun j => if j = j_a then X_0 else S_orig j
  have hY_closed : ∀ j : Fin m, IsClosed (Y j) := by
    intro j
    dsimp [Y]
    split_ifs
    · exact hComp_X0.isClosed
    · exact hSorig_closed j
  have hY_disj : ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → Disjoint (Y j₁) (Y j₂) := by
    intro j₁ j₂ hne
    dsimp [Y]
    by_cases h1 : j₁ = j_a
    · have h2 : j₂ ≠ j_a := fun h2 => hne (h1.trans h2.symm)
      rw [if_pos h1, if_neg h2]
      refine hDisj_X0_inact.mono_right ?_
      intro z hz
      exact Set.mem_iUnion₂.mpr ⟨j₂, Finset.mem_erase.mpr ⟨h2, Finset.mem_univ j₂⟩, hz⟩
    · rw [if_neg h1]
      by_cases h2 : j₂ = j_a
      · rw [if_pos h2]
        refine hDisj_X0_inact.symm.mono_left ?_
        intro z hz
        exact Set.mem_iUnion₂.mpr ⟨j₁, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ j₁⟩, hz⟩
      · rw [if_neg h2]
        exact hSorig_disj j₁ j₂ hne
  have hY_union : (⋃ j : Fin m, Y j) = S_all := by
    rw [hSall_eq]
    ext z
    constructor
    · intro hz
      rcases Set.mem_iUnion.mp hz with ⟨j, hzj⟩
      dsimp [Y] at hzj
      by_cases hj : j = j_a
      · rw [if_pos hj] at hzj; exact Or.inl hzj
      · rw [if_neg hj] at hzj
        exact Or.inr (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, hzj⟩)
    · rintro (hzX | hzIn)
      · exact Set.mem_iUnion.mpr ⟨j_a, by dsimp [Y]; rwa [if_pos rfl]⟩
      · rcases Set.mem_iUnion₂.mp hzIn with ⟨j, hj_er, hzj⟩
        have hj : j ≠ j_a := (Finset.mem_erase.mp hj_er).1
        exact Set.mem_iUnion.mpr ⟨j, by dsimp [Y]; rwa [if_neg hj]⟩

  have hExOrig : ∀ j' : Fin m', ∃ j : Fin m, C j' ⊆ Y j := by
    intro j'
    rcases hC_ne j' with ⟨z₀, hz₀⟩
    have hz_all : z₀ ∈ S_all := by
      rw [← hC_union]
      exact Set.mem_iUnion.mpr ⟨j', hz₀⟩
    rw [← hY_union] at hz_all
    rcases Set.mem_iUnion.mp hz_all with ⟨j₀, hzj₀⟩
    refine ⟨j₀, hPreconnSelect Finset.univ Y j₀ (C j') (Finset.mem_univ j₀) (hC_pre j')
      (fun j _ => hY_closed j) (fun j₁ _ j₂ _ hne => hY_disj j₁ j₂ hne) ?_ ⟨z₀, hz₀, hzj₀⟩⟩
    intro z hz
    have hzS : z ∈ S_all := by rw [← hC_union]; exact Set.mem_iUnion.mpr ⟨j', hz⟩
    rw [← hY_union] at hzS
    rcases Set.mem_iUnion.mp hzS with ⟨j, hzj⟩
    exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_univ j, hzj⟩
  let origIdx : Fin m' → Fin m := fun j' => Classical.choose (hExOrig j')
  have hOrigSub : ∀ j' : Fin m', C j' ⊆ Y (origIdx j') :=
    fun j' => Classical.choose_spec (hExOrig j')
  have hOrigIff : ∀ (j' : Fin m') (j : Fin m), origIdx j' = j ↔ (C j' ∩ Y j).Nonempty := by
    intro j' j
    constructor
    · rintro rfl
      rcases hC_ne j' with ⟨z₀, hz₀⟩
      exact ⟨z₀, hz₀, hOrigSub j' hz₀⟩
    · rintro ⟨z, hzC, hzY⟩
      by_contra hne
      exact Set.disjoint_left.mp (hY_disj (origIdx j') j hne) (hOrigSub j' hzC) hzY

  have hFiberUnion : ∀ j : Fin m,
      (⋃ j' ∈ Finset.univ.filter (fun j' => origIdx j' = j), C j') = Y j := by
    intro j
    ext z
    constructor
    · intro hz
      rcases Set.mem_iUnion₂.mp hz with ⟨j', hj'_mem, hzj'⟩
      have hj'_eq : origIdx j' = j := (Finset.mem_filter.mp hj'_mem).2
      exact hj'_eq ▸ hOrigSub j' hzj'
    · intro hzY
      have hz_all : z ∈ S_all := by
        rw [← hY_union]
        exact Set.mem_iUnion.mpr ⟨j, hzY⟩
      rw [← hC_union] at hz_all
      rcases Set.mem_iUnion.mp hz_all with ⟨j', hzj'⟩
      have hj'_eq : origIdx j' = j := (hOrigIff j' j).mpr ⟨z, hzj', hzY⟩
      exact Set.mem_iUnion₂.mpr ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_univ j', hj'_eq⟩, hzj'⟩

  have hUnion_X0 :
      (⋃ j' ∈ Finset.univ.filter (fun j' => origIdx j' = j_a), C j') = X_0 := by
    simpa [Y] using hFiberUnion j_a

  have hInact_pair : ∀ j : Fin m, j ≠ j_a →
      (∃! j' : Fin m', origIdx j' = j) ∧ (∀ j' : Fin m', origIdx j' = j → C j' = S_orig j) := by
    intro j hj
    have hYj : Y j = S_orig j := if_neg hj
    rcases hSorig_ne j with ⟨w₀, hw₀⟩
    have hw₀_fib : w₀ ∈ ⋃ j' ∈ Finset.univ.filter (fun j' => origIdx j' = j), C j' := by
      rw [hFiberUnion j, hYj]
      exact hw₀
    rcases Set.mem_iUnion₂.mp hw₀_fib with ⟨j'₀, hj'₀_filt, hw₀_C⟩
    have hj'₀_eq : origIdx j'₀ = j := (Finset.mem_filter.mp hj'₀_filt).2
    have hSub_j0 : S_orig j ⊆ C j'₀ := by
      refine hPreconnSelect (Finset.univ.filter (fun j' => origIdx j' = j)) C j'₀ (S_orig j)
        hj'₀_filt (hSorig_pre j) (fun k' _ => hC_closed k')
        (fun k₁' _ k₂' _ hne => hC_disj k₁' k₂' hne) ?_ ⟨w₀, hw₀, hw₀_C⟩
      rw [hFiberUnion j, hYj]
    have hCj0_eq : C j'₀ = S_orig j :=
      Set.Subset.antisymm (by simpa [hj'₀_eq, hYj] using hOrigSub j'₀) hSub_j0
    have hUniq_j : ∀ k' : Fin m', origIdx k' = j → k' = j'₀ := by
      intro k' hk'
      by_contra hne
      rcases hC_ne k' with ⟨z, hzk'⟩
      have hz_orig : z ∈ S_orig j := by
        have hzY := hOrigSub k' hzk'
        rwa [hk', hYj] at hzY
      rw [← hCj0_eq] at hz_orig
      exact Set.disjoint_left.mp (hC_disj k' j'₀ hne) hzk' hz_orig
    exact ⟨⟨j'₀, hj'₀_eq, hUniq_j⟩, fun k' hk' => hUniq_j k' hk' ▸ hCj0_eq⟩

  have hAbsComb : ∀ {a b u v R : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → |u| ≤ R → |v| ≤ R →
      |a * u + b * v| ≤ R := by
    intro a b u v R ha hb hab hu hv
    rcases abs_le.mp hu with ⟨hu1, hu2⟩
    rcases abs_le.mp hv with ⟨hv1, hv2⟩
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

  have hConvPlug : Convex ℝ ssbcPlugBox := by
    intro x hx y hy a b ha hb hab
    have h0 := hAbsComb ha hb hab (le_trans (le_max_left _ _) hx.1)
      (le_trans (le_max_left _ _) hy.1)
    have h1 := hAbsComb ha hb hab (le_trans (le_max_right _ _) hx.1)
      (le_trans (le_max_right _ _) hy.1)
    have h2 := hAbsComb ha hb hab hx.2 hy.2
    refine ⟨max_le ?_ ?_, ?_⟩
    · simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using h0
    · simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using h1
    · simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using h2

  have hConvLid : ∀ z₀ : ℝ, Convex ℝ {x : R3 | max (|x 0|) (|x 1|) ≤ 3 / 2 ∧ x 2 = z₀} := by
    intro z₀ x hx y hy a b ha hb hab
    have h0 := hAbsComb ha hb hab (le_trans (le_max_left _ _) hx.1)
      (le_trans (le_max_left _ _) hy.1)
    have h1 := hAbsComb ha hb hab (le_trans (le_max_right _ _) hx.1)
      (le_trans (le_max_right _ _) hy.1)
    refine ⟨max_le ?_ ?_, ?_⟩
    · simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using h0
    · simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using h1
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx.2, hy.2]
      calc a * z₀ + b * z₀ = (a + b) * z₀ := by ring
        _ = z₀ := by rw [hab, one_mul]

  have hSub_lidPos_plug : ssbcLidPos ⊆ ssbcPlugBox := by
    intro x hx; refine ⟨by linarith [hx.1], ?_⟩; rw [hx.2]; norm_num
  have hSub_lidNeg_plug : ssbcLidNeg ⊆ ssbcPlugBox := by
    intro x hx; refine ⟨by linarith [hx.1], ?_⟩; rw [hx.2]; norm_num
  have hSub_midWall_plug : ssbcMidWall ⊆ ssbcPlugBox := by
    intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

  have hPre_lidPos : IsPreconnected (E_hat '' ssbcLidPos) :=
    (hConvLid (1 / 2)).isPreconnected.image E_hat (hPA_Ehat.1.mono hSub_lidPos_plug)
  have hPre_lidNeg : IsPreconnected (E_hat '' ssbcLidNeg) :=
    (hConvLid (-(1 / 2))).isPreconnected.image E_hat (hPA_Ehat.1.mono hSub_lidNeg_plug)
  have hSub_lidPos_X0 : E_hat '' ssbcLidPos ⊆ X_0 := by
    intro w hw; rw [hX0_eq]; exact Or.inl (Or.inr hw)
  have hSub_lidNeg_X0 : E_hat '' ssbcLidNeg ⊆ X_0 := by
    intro w hw; rw [hX0_eq]; exact Or.inr hw
  have hSub_Xrem_X0 : X_rem ⊆ X_0 := by
    intro w hw; rw [hX0_eq]; exact Or.inl (Or.inl hw)

  have hLid_sub : ∀ j' : Fin m', origIdx j' = j_a →
      E_hat '' ssbcLidPos ⊆ C j' ∨ E_hat '' ssbcLidNeg ⊆ C j' := by
    intro j' hj'
    let I_a : Finset (Fin m') := Finset.univ.filter (fun k' => origIdx k' = j_a)
    have hj'_Ia : j' ∈ I_a := Finset.mem_filter.mpr ⟨Finset.mem_univ j', hj'⟩
    rcases hC_ne j' with ⟨w₀, hw₀⟩
    have hw₀_X0 : w₀ ∈ X_0 := by
      have hwY := hOrigSub j' hw₀
      simpa [Y, hj'] using hwY
    obtain ⟨γ, hCont_γ, hMaps_γ, hγ0, hγ1⟩ := hX0_path w₀ hw₀_X0
    have hPγ_sub : γ '' Set.Icc (0 : ℝ) 1 ⊆ C j' := by
      refine hPreconnSelect I_a C j' (γ '' Set.Icc (0 : ℝ) 1) hj'_Ia
        (isPreconnected_Icc.image γ hCont_γ)
        (fun k' _ => hC_closed k') (fun k₁' _ k₂' _ hne => hC_disj k₁' k₂' hne) ?_
        ⟨w₀, ⟨0, ⟨by norm_num, by norm_num⟩, hγ0⟩, hw₀⟩
      rw [hUnion_X0]
      exact hMaps_γ.image_subset
    have hγ1_C : γ 1 ∈ C j' := hPγ_sub ⟨1, ⟨by norm_num, by norm_num⟩, rfl⟩
    rcases hγ1 with hPos | hNeg
    · left
      refine hPreconnSelect I_a C j' (E_hat '' ssbcLidPos) hj'_Ia hPre_lidPos
        (fun k' _ => hC_closed k') (fun k₁' _ k₂' _ hne => hC_disj k₁' k₂' hne) ?_
        ⟨γ 1, hPos, hγ1_C⟩
      rwa [hUnion_X0]
    · right
      refine hPreconnSelect I_a C j' (E_hat '' ssbcLidNeg) hj'_Ia hPre_lidNeg
        (fun k' _ => hC_closed k') (fun k₁' _ k₂' _ hne => hC_disj k₁' k₂' hne) ?_
        ⟨γ 1, hNeg, hγ1_C⟩
      rwa [hUnion_X0]

  let simpBary : Finset (Fin N'.n) → (Fin N'.n → ℝ) :=
    fun s i => if i ∈ s then (s.card : ℝ)⁻¹ else 0
  have hBaryMem : ∀ {s : Finset (Fin N'.n)}, s.Nonempty →
      simpBary s ∈ {w ∈ zhSimplexCarrier N'.n s | ∀ v ∈ s, 0 < w v} := by
    intro s hs
    have hpos : 0 < s.card := Finset.card_pos.mpr hs
    have hrpos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hpos
    have hrne : (s.card : ℝ) ≠ 0 := ne_of_gt hrpos
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro i
      dsimp [simpBary]
      split_ifs
      · exact inv_nonneg.mpr (le_of_lt hrpos)
      · exact le_rfl
    · dsimp [simpBary]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
        mul_inv_cancel₀ hrne]
    · intro i hi
      dsimp [simpBary]
      exact if_neg hi
    · intro v hv
      dsimp [simpBary]
      rw [if_pos hv]
      exact inv_pos.mpr hrpos

  have hPromoteClosed : ∀ {t' : Fin N'.n × Fin N'.n × Fin N'.n × Fin N'.n}
      {s : Finset (Fin N'.n)} {S₀ : Set (Fin N.n → ℝ)},
      t' ∈ N'.tets →
      s ⊆ zhTetFinset t' →
      s.Nonempty →
      IsClosed S₀ →
      (∀ t ∈ N.tets, ∀ P ⊆ zhSimplexCarrier N.n (zhTetFinset t),
        Convex ℝ P →
        (∀ ℓ ∈ Λ, (∀ w ∈ P, pecsLinEval ℓ w < 0) ∨ (∀ w ∈ P, pecsLinEval ℓ w = 0) ∨
          (∀ w ∈ P, 0 < pecsLinEval ℓ w)) →
        P ⊆ S₀ ∨ Disjoint P S₀) →
      π' (simpBary s) ∈ S₀ →
      π' '' zhSimplexCarrier N'.n s ⊆ S₀ := by
    intro t' s S₀ ht' hs_sub hs_ne hCl_S₀ hDich hb_S₀
    obtain ⟨t, ht, P_s, hPs_sub, hConv_Ps, hLam_Ps, hRel_Ps, hClos_Ps⟩ :=
      hRef_simp t' ht' s hs_sub hs_ne
    have hb_Ps : π' (simpBary s) ∈ P_s :=
      hRel_Ps (Set.mem_image_of_mem π' (hBaryMem hs_ne))
    rcases hDich t ht P_s hPs_sub hConv_Ps hLam_Ps with hSub | hDisj
    · exact hClos_Ps.trans (closure_minimal hSub hCl_S₀)
    · exfalso
      exact Set.disjoint_left.mp hDisj hb_Ps hb_S₀

  have hRefineTris : ∀ (S' : PBTCCombSurf2) (ι' : Fin S'.n → Fin N'.n) (j : Fin m),
      Function.Injective ι' →
      (∀ f' ∈ S'.tris, ∃ t' ∈ N'.tets, (pbtcTriFinset f').image ι' ⊆ zhTetFinset t') →
      π' '' (pbtcPushLinear ι' '' S'.carrier) = S_orig j →
      ∀ f' ∈ S'.tris, ∃ f ∈ (S_fam j).tris,
        π' '' (pbtcPushLinear ι' '' zhSimplexCarrier S'.n (pbtcTriFinset f')) ⊆
          pbtcPushLinear (ι_fam j) '' zhSimplexCarrier (S_fam j).n (pbtcTriFinset f) := by
    intro S' ι' j hInj_ι' hTet_S' hCarr_eq f' hf'
    let s : Finset (Fin N'.n) := (pbtcTriFinset f').image ι'
    have hs_eq : pbtcPushLinear ι' '' zhSimplexCarrier S'.n (pbtcTriFinset f') =
        zhSimplexCarrier N'.n s := hPushSimpEq hInj_ι' (pbtcTriFinset f')
    have hs_ne : s.Nonempty :=
      ⟨ι' f'.1, Finset.mem_image_of_mem ι' (by simp [pbtcTriFinset])⟩
    obtain ⟨t', ht', hs_sub⟩ := hTet_S' f' hf'
    have hb_carr : simpBary s ∈ pbtcPushLinear ι' '' S'.carrier := by
      have hb_s : simpBary s ∈ zhSimplexCarrier N'.n s := (hBaryMem hs_ne).1
      rw [← hs_eq] at hb_s
      rcases hb_s with ⟨u, hu, hEq⟩
      exact ⟨u, ⟨f', hf', hu⟩, hEq⟩
    have hb_orig : π' (simpBary s) ∈ S_orig j := by
      rw [← hCarr_eq]
      exact Set.mem_image_of_mem π' hb_carr
    rcases hb_orig with ⟨u₀, ⟨f, hf, hu₀⟩, hEq_u₀⟩
    refine ⟨f, hf, ?_⟩
    rw [hs_eq]
    have hCl_f : IsClosed
        (pbtcPushLinear (ι_fam j) '' zhSimplexCarrier (S_fam j).n (pbtcTriFinset f)) :=
      ((hCompSimp (S_fam j).n (pbtcTriFinset f)).image (hContPush (ι_fam j))).isClosed
    refine hPromoteClosed ht' hs_sub hs_ne hCl_f ?_ ⟨u₀, hu₀, hEq_u₀⟩
    intro t ht P hP_sub hConv_P hLam_P
    exact (hLamDich t ht P hP_sub hConv_P hLam_P).2.1 j f hf

  have hSorig_ja_eq : S_orig j_a = X_rem ∪ E_hat '' ssbcMidWall := by
    ext w
    constructor
    · intro hw
      by_cases hw_cut : w ∈ E_hat '' {x ∈ ssbcPlugBox | |x 2| < 1 / 2}
      · rcases hw_cut with ⟨x₁, ⟨hx₁_plug, hx₁_z⟩, rfl⟩
        obtain ⟨x₂, hx₂_plug, hx₂_r, hEq⟩ :=
          hWall_conv (E_hat x₁) ⟨hw, Set.mem_image_of_mem E_hat hx₁_plug⟩
        have hx_eq : x₂ = x₁ := hInj_Ehat hx₂_plug hx₁_plug hEq
        rw [hx_eq] at hx₂_r
        exact Or.inr ⟨x₁, ⟨hx₂_r, le_of_lt hx₁_z⟩, rfl⟩
      · exact Or.inl ⟨hw, hw_cut⟩
    · rintro (hw_rem | ⟨x, hx_wall, rfl⟩)
      · exact hw_rem.1
      · exact hWall_fwd x (hSub_midWall_plug hx_wall) hx_wall.1

  have hXrem_inter : X_rem = X_0 ∩ S_orig j_a := by
    ext w
    constructor
    · intro hw
      exact ⟨hSub_Xrem_X0 hw, hw.1⟩
    · rintro ⟨hw_X0, hw_orig⟩
      rw [hX0_eq] at hw_X0
      rcases hw_X0 with (hw_rem | ⟨x₁, hx₁, rfl⟩) | ⟨x₁, hx₁, rfl⟩
      · exact hw_rem
      · refine ⟨hw_orig, ?_⟩
        rintro ⟨x₂, ⟨hx₂_plug, hx₂_z⟩, hEq⟩
        have hx_eq : x₂ = x₁ := hInj_Ehat hx₂_plug (hSub_lidPos_plug hx₁) hEq
        rw [hx_eq, hx₁.2] at hx₂_z
        norm_num at hx₂_z
      · refine ⟨hw_orig, ?_⟩
        rintro ⟨x₂, ⟨hx₂_plug, hx₂_z⟩, hEq⟩
        have hx_eq : x₂ = x₁ := hInj_Ehat hx₂_plug (hSub_lidNeg_plug hx₁) hEq
        rw [hx_eq, hx₁.2] at hx₂_z
        norm_num at hx₂_z

  have hClosed_Xrem : IsClosed X_rem := by
    rw [hXrem_inter]
    exact hComp_X0.isClosed.inter (hSorig_closed j_a)

  have hContCoord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  have hCompCube2 : IsCompact (closedCube3 2) := by
    have hClosed2 : IsClosed (closedCube3 2) := by
      have hEq : closedCube3 2 = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 2} := by
        ext x; simp [closedCube3]
      rw [hEq]
      exact isClosed_iInter fun i => isClosed_le (hContCoord i).abs continuous_const
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 4) hClosed2 ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ 4 := by
      intro i
      have hi : |x i| ≤ 2 := hx i
      have h0 : 0 ≤ |x i| := abs_nonneg _
      nlinarith
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hsq0 := hsq 0
    have hsq1 := hsq 1
    have hsq2 := hsq 2
    have hnorm_nn : 0 ≤ ‖x‖ := norm_nonneg x
    nlinarith

  have hSub_plug_cube2 : ssbcPlugBox ⊆ closedCube3 2 := by
    intro x hx i
    fin_cases i
    · exact le_trans (le_max_left _ _) hx.1
    · exact le_trans (le_max_right _ _) hx.1
    · change |x 2| ≤ 2; linarith [hx.2]

  have hClosedImgPlug : ∀ {A : Set R3}, A ⊆ ssbcPlugBox → IsClosed A → IsClosed (E_hat '' A) := by
    intro A hA_sub hA_cl
    have hCompA : IsCompact A :=
      IsCompact.of_isClosed_subset hCompCube2 hA_cl (hA_sub.trans hSub_plug_cube2)
    exact (hCompA.image_of_continuousOn (hPA_Ehat.1.mono hA_sub)).isClosed

  have hClosed_midWall_R3 : IsClosed ssbcMidWall :=
    (isClosed_eq ((hContCoord 0).abs.max (hContCoord 1).abs) continuous_const).inter
      (isClosed_le (hContCoord 2).abs continuous_const)
  have hClosed_midWall : IsClosed (E_hat '' ssbcMidWall) :=
    hClosedImgPlug hSub_midWall_plug hClosed_midWall_R3
  have hClosed_lidPos : IsClosed (E_hat '' ssbcLidPos) :=
    hClosedImgPlug hSub_lidPos_plug
      ((isClosed_le ((hContCoord 0).abs.max (hContCoord 1).abs) continuous_const).inter
        (isClosed_eq (hContCoord 2) continuous_const))
  have hClosed_lidNeg : IsClosed (E_hat '' ssbcLidNeg) :=
    hClosedImgPlug hSub_lidNeg_plug
      ((isClosed_le ((hContCoord 0).abs.max (hContCoord 1).abs) continuous_const).inter
        (isClosed_eq (hContCoord 2) continuous_const))
  have hClosed_wallFace : ∀ (k : Fin 2) (sgn : ℝ),
      IsClosed (E_hat '' {x ∈ ssbcMidWall | x k.castSucc = sgn * (3 / 2 : ℝ)}) := by
    intro k sgn
    exact hClosedImgPlug (fun _ hx => hSub_midWall_plug hx.1)
      (hClosed_midWall_R3.inter (isClosed_eq (hContCoord k.castSucc) continuous_const))

  let tris_orig : List (Finset (Fin N'.n)) :=
    S_orig_a.tris.map (fun f => (pbtcTriFinset f).image ι_orig_a)
  let tris_surg : List (Finset (Fin N'.n)) :=
    (List.finRange m').flatMap (fun j' =>
      if origIdx j' = j_a then
        (S_fam' j').tris.map (fun f => (pbtcTriFinset f).image (ι_fam' j'))
      else [])
  let Valid3 : Finset (Fin N'.n) → Prop :=
    fun s => s.card = 3 ∧ ∃ t' ∈ N'.tets, s ⊆ zhTetFinset t'

  have hValid3_ne : ∀ {s : Finset (Fin N'.n)}, Valid3 s → s.Nonempty := by
    intro s hs
    exact Finset.card_pos.mp (by omega)

  have hSimpMono : ∀ {n₀ : ℕ} {s₁ s₂ : Finset (Fin n₀)}, s₁ ⊆ s₂ →
      zhSimplexCarrier n₀ s₁ ⊆ zhSimplexCarrier n₀ s₂ := by
    intro n₀ s₁ s₂ hsub w hw
    exact ⟨hw.1, hw.2.1, fun i hi => hw.2.2 i (fun his => hi (hsub his))⟩

  have hValid3_carr : ∀ {s : Finset (Fin N'.n)}, Valid3 s →
      zhSimplexCarrier N'.n s ⊆ N'.carrier := by
    rintro s ⟨_, t', ht', hs_sub⟩ w hw
    exact ⟨t', ht', hSimpMono hs_sub hw⟩

  have hValid3_pre : ∀ {s : Finset (Fin N'.n)} {A : Set (Fin N.n → ℝ)}, Valid3 s →
      (zhSimplexCarrier N'.n s ⊆ π' ⁻¹' A ∩ N'.carrier ↔
        π' '' zhSimplexCarrier N'.n s ⊆ A) := by
    intro s A hVal
    constructor
    · rintro h _ ⟨w, hw, rfl⟩
      exact (h hw).1
    · intro h w hw
      exact ⟨h (Set.mem_image_of_mem π' hw), hValid3_carr hVal hw⟩

  have hMemOrig : ∀ s : Finset (Fin N'.n),
      s ∈ tris_orig ↔ Valid3 s ∧ π' '' zhSimplexCarrier N'.n s ⊆ S_orig j_a := by
    intro s
    have hFlat_eq : s ∈ tris_orig ↔
        s ∈ (List.finRange k_a).flatMap (fun i =>
          (S_comp_a i).tris.map (fun f => (pbtcTriFinset f).image (ι_comp_a i))) := by
      constructor
      · intro hs
        exact List.mem_flatMap.mpr ⟨i₀, List.mem_finRange i₀, hs⟩
      · intro hs
        rcases List.mem_flatMap.mp hs with ⟨i, _, hi_map⟩
        rwa [hUniq_ka i] at hi_map
    rw [hFlat_eq, hExt_origA.2.2.2 s]
    constructor
    · rintro ⟨hc, ht, hsub⟩
      have hVal : Valid3 s := ⟨hc, ht⟩
      exact ⟨hVal, (hValid3_pre hVal).mp hsub⟩
    · rintro ⟨hVal, hsub⟩
      exact ⟨hVal.1, hVal.2, (hValid3_pre hVal).mpr hsub⟩

  have hMemSurg : ∀ s : Finset (Fin N'.n),
      s ∈ tris_surg ↔ Valid3 s ∧ π' '' zhSimplexCarrier N'.n s ⊆ X_0 := by
    intro s
    constructor
    · intro hs
      rcases List.mem_flatMap.mp hs with ⟨j', _, hj'_mem⟩
      by_cases hja : origIdx j' = j_a
      · rw [if_pos hja] at hj'_mem
        have hs_all : s ∈ (List.finRange m').flatMap (fun k' =>
            (S_fam' k').tris.map (fun f => (pbtcTriFinset f).image (ι_fam' k'))) :=
          List.mem_flatMap.mpr ⟨j', List.mem_finRange j', hj'_mem⟩
        rcases (hExt_all.2.2.2 s).mp hs_all with ⟨hc, ht, _⟩
        rcases List.mem_map.mp hj'_mem with ⟨f, hf, rfl⟩
        have hSub_C' : zhSimplexCarrier N'.n ((pbtcTriFinset f).image (ι_fam' j')) ⊆ C' j' := by
          rw [← hPushSimpEq (hExt_all.1 j').2.2.1 (pbtcTriFinset f)]
          rintro _ ⟨u, hu, rfl⟩
          exact ⟨u, ⟨f, hf, hu⟩, rfl⟩
        have hSub_X0 : π' '' zhSimplexCarrier N'.n ((pbtcTriFinset f).image (ι_fam' j')) ⊆ X_0 := by
          have hSub_Y := (Set.image_mono hSub_C').trans (hOrigSub j')
          simpa [Y, hja] using hSub_Y
        exact ⟨⟨hc, ht⟩, hSub_X0⟩
      · rw [if_neg hja] at hj'_mem
        cases hj'_mem
    · rintro ⟨hVal, hSub_X0⟩
      have hSub_Sall : π' '' zhSimplexCarrier N'.n s ⊆ S_all := by
        refine hSub_X0.trans ?_
        rw [hSall_eq]
        exact Set.subset_union_left
      have hs_all : s ∈ (List.finRange m').flatMap (fun k' =>
          (S_fam' k').tris.map (fun f => (pbtcTriFinset f).image (ι_fam' k'))) :=
        (hExt_all.2.2.2 s).mpr ⟨hVal.1, hVal.2, (hValid3_pre hVal).mpr hSub_Sall⟩
      rcases List.mem_flatMap.mp hs_all with ⟨j', _, hj'_map⟩
      rcases List.mem_map.mp hj'_map with ⟨f, hf, hs_eq⟩
      have hf1_mem : f.1 ∈ pbtcTriFinset f := by simp [pbtcTriFinset]
      let w₀ : Fin N'.n → ℝ := Pi.single (ι_fam' j' f.1) (1 : ℝ)
      have hw₀_C' : w₀ ∈ C' j' := by
        refine ⟨Pi.single f.1 (1 : ℝ), ⟨f, hf, hSingleMemSimp hf1_mem⟩, ?_⟩
        exact hPushSingle (ι_fam' j') f.1
      have hw₀_s : w₀ ∈ zhSimplexCarrier N'.n s := by
        rw [← hs_eq]
        exact hSingleMemSimp (Finset.mem_image_of_mem (ι_fam' j') hf1_mem)
      have hja : origIdx j' = j_a := by
        refine (hOrigIff j' j_a).mpr ⟨π' w₀, Set.mem_image_of_mem π' hw₀_C', ?_⟩
        simpa [Y] using hSub_X0 (Set.mem_image_of_mem π' hw₀_s)
      refine List.mem_flatMap.mpr ⟨j', List.mem_finRange j', ?_⟩
      rw [if_pos hja]
      exact hj'_map

  have hAffValid3 : ∀ (s' : Finset (Fin N'.n)), Valid3 s' →
      ∀ x₁ ∈ ssbcPlugBox, ∀ x₂ ∈ ssbcPlugBox,
        E_hat x₁ ∈ π' '' zhSimplexCarrier N'.n s' →
        E_hat x₂ ∈ π' '' zhSimplexCarrier N'.n s' →
        ∀ α ∈ Set.Icc (0 : ℝ) 1,
          E_hat ((1 - α) • x₁ + α • x₂) = (1 - α) • E_hat x₁ + α • E_hat x₂ := by
    rintro s' ⟨_, t', ht', hs'_sub⟩ x₁ hx₁ x₂ hx₂ hEx₁ hEx₂ α hα
    obtain ⟨t, ht, C_ch, hC_sub, _, hConv_C, hSub_C, hLam_C, _⟩ := hRef_tet t' ht'
    have hMono := Set.image_mono (f := π') (hSimpMono hs'_sub)
    exact hEhat_aff x₁ hx₁ x₂ hx₂
      ⟨t, ht, C_ch, hC_sub, hConv_C, hSub_C (hMono hEx₁), hSub_C (hMono hEx₂), hLam_C⟩ α hα

  have hSimpConv : ∀ {s : Finset (Fin N'.n)} {w₁ w₂ : Fin N'.n → ℝ} {α : ℝ},
      w₁ ∈ zhSimplexCarrier N'.n s →
      w₂ ∈ zhSimplexCarrier N'.n s →
      α ∈ Set.Icc (0 : ℝ) 1 →
      (1 - α) • w₁ + α • w₂ ∈ zhSimplexCarrier N'.n s := by
    intro s w₁ w₂ α hw₁ hw₂ hα
    have h1α : 0 ≤ 1 - α := by linarith [hα.2]
    refine ⟨?_, ?_, ?_⟩
    · intro i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg h1α (hw₁.1 i)) (mul_nonneg hα.1 (hw₂.1 i))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hw₁.2.1, hw₂.2.1]
      ring
    · intro i hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hw₁.2.2 i hi, hw₂.2.2 i hi]
      ring

  have hBetween : ∀ {s : Finset (Fin N'.n)} (hVal : Valid3 s)
      {v_a v_b v_c : Fin N'.n} (ha : v_a ∈ s) (hb : v_b ∈ s) (hc : v_c ∈ s)
      (hba : v_b ≠ v_a) (hbc : v_b ≠ v_c)
      {x_a x_b x_c : R3} (hxa : x_a ∈ ssbcPlugBox) (hxb : x_b ∈ ssbcPlugBox)
      (hxc : x_c ∈ ssbcPlugBox)
      (hEa : E_hat x_a = π' (Pi.single v_a (1 : ℝ)))
      (hEb : E_hat x_b = π' (Pi.single v_b (1 : ℝ)))
      (hEc : E_hat x_c = π' (Pi.single v_c (1 : ℝ)))
      (d : Fin 3)
      (hOther : ∀ i : Fin 3, i ≠ d → x_a i = x_b i ∧ x_b i = x_c i)
      (hOrd1 : x_a d ≤ x_b d) (hOrd2 : x_b d ≤ x_c d), False := by
    intro s hVal v_a v_b v_c ha hb hc hba hbc x_a x_b x_c hxa hxb hxc hEa hEb hEc d hOther
      hOrd1 hOrd2
    let α : ℝ := if x_c d = x_a d then 0 else (x_b d - x_a d) / (x_c d - x_a d)
    have hα : α ∈ Set.Icc (0 : ℝ) 1 := by
      dsimp [α]
      split_ifs with hca
      · exact ⟨by norm_num, by norm_num⟩
      · have hpos : 0 < x_c d - x_a d := by
          rcases lt_or_eq_of_le (le_trans hOrd1 hOrd2) with hlt | heq
          · linarith
          · exact False.elim (hca heq.symm)
        exact ⟨div_nonneg (by linarith) (le_of_lt hpos), (div_le_one hpos).mpr (by linarith)⟩
    have hComb_x : (1 - α) • x_a + α • x_c = x_b := by
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      by_cases hid : i = d
      · subst hid
        dsimp [α]
        split_ifs with hca
        · linarith
        · have hne : x_c i - x_a i ≠ 0 := sub_ne_zero.mpr hca
          calc (1 - (x_b i - x_a i) / (x_c i - x_a i)) * x_a i +
              (x_b i - x_a i) / (x_c i - x_a i) * x_c i
              = x_a i + (x_b i - x_a i) / (x_c i - x_a i) * (x_c i - x_a i) := by ring
            _ = x_a i + (x_b i - x_a i) := by rw [div_mul_cancel₀ _ hne]
            _ = x_b i := by ring
      · rcases hOther i hid with ⟨h1, h2⟩
        rw [h1, ← h2]
        ring
    let w_a : Fin N'.n → ℝ := Pi.single v_a (1 : ℝ)
    let w_b : Fin N'.n → ℝ := Pi.single v_b (1 : ℝ)
    let w_c : Fin N'.n → ℝ := Pi.single v_c (1 : ℝ)
    have hwa_s : w_a ∈ zhSimplexCarrier N'.n s := hSingleMemSimp ha
    have hwb_s : w_b ∈ zhSimplexCarrier N'.n s := hSingleMemSimp hb
    have hwc_s : w_c ∈ zhSimplexCarrier N'.n s := hSingleMemSimp hc
    have hAff := hAffValid3 s hVal x_a hxa x_c hxc
      ⟨w_a, hwa_s, hEa.symm⟩ ⟨w_c, hwc_s, hEc.symm⟩ α hα
    rw [hComb_x, hEb, hEa, hEc, ← map_smul, ← map_smul, ← map_add] at hAff
    have hw_eq : w_b = (1 - α) • w_a + α • w_c :=
      hInj_π' (hValid3_carr hVal hwb_s) (hValid3_carr hVal (hSimpConv hwa_s hwc_s hα)) hAff
    have heval := congrFun hw_eq v_b
    dsimp only [w_a, w_b, w_c] at heval
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_eq_same, Pi.single_eq_of_ne hba, Pi.single_eq_of_ne hbc] at heval
    linarith

  have hNoCollinear3 : ∀ {s : Finset (Fin N'.n)} (hVal : Valid3 s)
      {v₀ v₁ v₂ : Fin N'.n} (hv0 : v₀ ∈ s) (hv1 : v₁ ∈ s) (hv2 : v₂ ∈ s)
      (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h12 : v₁ ≠ v₂)
      {x₀ x₁ x₂ : R3} (hx0 : x₀ ∈ ssbcPlugBox) (hx1 : x₁ ∈ ssbcPlugBox)
      (hx2 : x₂ ∈ ssbcPlugBox)
      (hE0 : E_hat x₀ = π' (Pi.single v₀ (1 : ℝ)))
      (hE1 : E_hat x₁ = π' (Pi.single v₁ (1 : ℝ)))
      (hE2 : E_hat x₂ = π' (Pi.single v₂ (1 : ℝ)))
      (d : Fin 3)
      (hOther : ∀ i : Fin 3, i ≠ d → x₀ i = x₁ i ∧ x₁ i = x₂ i), False := by
    intro s hVal v₀ v₁ v₂ hv0 hv1 hv2 h01 h02 h12 x₀ x₁ x₂ hx0 hx1 hx2 hE0 hE1 hE2 d hOther
    rcases le_total (x₀ d) (x₁ d) with h01d | h10d
    · rcases le_total (x₁ d) (x₂ d) with h12d | h21d
      · exact hBetween hVal hv0 hv1 hv2 h01.symm h12 hx0 hx1 hx2 hE0 hE1 hE2 d hOther h01d h12d
      · rcases le_total (x₀ d) (x₂ d) with h02d | h20d
        · exact hBetween hVal hv0 hv2 hv1 h02.symm h12.symm hx0 hx2 hx1 hE0 hE2 hE1 d
            (fun i hi => ⟨(hOther i hi).1.trans (hOther i hi).2, (hOther i hi).2.symm⟩) h02d h21d
        · exact hBetween hVal hv2 hv0 hv1 h02 h01 hx2 hx0 hx1 hE2 hE0 hE1 d
            (fun i hi => ⟨((hOther i hi).1.trans (hOther i hi).2).symm, (hOther i hi).1⟩) h20d h01d
    · rcases le_total (x₀ d) (x₂ d) with h02d | h20d
      · exact hBetween hVal hv1 hv0 hv2 h01 h02 hx1 hx0 hx2 hE1 hE0 hE2 d
          (fun i hi => ⟨(hOther i hi).1.symm, (hOther i hi).1.trans (hOther i hi).2⟩) h10d h02d
      · rcases le_total (x₁ d) (x₂ d) with h12d | h21d
        · exact hBetween hVal hv1 hv2 hv0 h12.symm h02.symm hx1 hx2 hx0 hE1 hE2 hE0 d
            (fun i hi => ⟨(hOther i hi).2, ((hOther i hi).1.trans (hOther i hi).2).symm⟩) h12d h20d
        · exact hBetween hVal hv2 hv1 hv0 h12 h01.symm hx2 hx1 hx0 hE2 hE1 hE0 d
            (fun i hi => ⟨(hOther i hi).2.symm, (hOther i hi).1.symm⟩) h21d h10d

  refine ⟨origIdx, S_orig_a, ι_orig_a,
    (hExt_origA.1 i₀).1,
    (hExt_origA.1 i₀).2.1,
    (hExt_origA.1 i₀).2.2.1,
    fun u hu => hD'_sub i₀ (Set.mem_image_of_mem (pbtcPushLinear ι_orig_a) hu),
    hDi0_eq,
    hRefineTris S_orig_a ι_orig_a j_a (hExt_origA.1 i₀).2.2.1 (hExt_origA.1 i₀).2.2.2 hDi0_eq,
    ?_, hUnion_X0, hLid_sub, ?_⟩
  · intro j hj
    rcases hInact_pair j hj with ⟨hUniq, hCarr_j⟩
    refine ⟨hUniq, fun j' hj' => ⟨hCarr_j j' hj', ?_⟩⟩
    exact hRefineTris (S_fam' j') (ι_fam' j') j (hExt_all.1 j').2.2.1
      (hExt_all.1 j').2.2.2 (hCarr_j j' hj')
  · dsimp only
    intro s
    have hClause5 : s ∈ tris_orig → π' '' zhSimplexCarrier N'.n s ⊆ E_hat '' ssbcMidWall →
        ∃ k : Fin 2, ∃ sgn ∈ ({(-1 : ℝ), 1} : Set ℝ),
          π' '' zhSimplexCarrier N'.n s ⊆
            E_hat '' {x ∈ ssbcMidWall | x k.castSucc = sgn * (3 / 2 : ℝ)} := by
      intro hs hWall
      obtain ⟨hVal, _⟩ := (hMemOrig s).mp hs
      obtain ⟨t', ht', hs_sub⟩ := hVal.2
      have hs_ne : s.Nonempty := hValid3_ne hVal
      have hb_wall : π' (simpBary s) ∈ E_hat '' ssbcMidWall :=
        hWall (Set.mem_image_of_mem π' (hBaryMem hs_ne).1)
      rcases hb_wall with ⟨x, hx_wall, hx_eq⟩
      have hExKSgn : ∃ k : Fin 2, ∃ sgn ∈ ({(-1 : ℝ), 1} : Set ℝ),
          x k.castSucc = sgn * (3 / 2 : ℝ) := by
        have hk_ex : ∃ k : Fin 2, |x k.castSucc| = 3 / 2 := by
          rcases max_choice (|x 0|) (|x 1|) with h0 | h1
          · exact ⟨0, by change |x 0| = 3 / 2; linarith [hx_wall.1, h0]⟩
          · exact ⟨1, by change |x 1| = 3 / 2; linarith [hx_wall.1, h1]⟩
        rcases hk_ex with ⟨k, hk_abs⟩
        by_cases hnn : 0 ≤ x k.castSucc
        · rw [abs_of_nonneg hnn] at hk_abs
          exact ⟨k, 1, Or.inr rfl, by linarith⟩
        · rw [abs_of_neg (not_le.mp hnn)] at hk_abs
          exact ⟨k, -1, Or.inl rfl, by linarith⟩
      rcases hExKSgn with ⟨k, sgn, hsgn, hx_face⟩
      refine ⟨k, sgn, hsgn, ?_⟩
      refine hPromoteClosed ht' hs_sub hs_ne (hClosed_wallFace k sgn) ?_
        ⟨x, ⟨hx_wall, hx_face⟩, hx_eq⟩
      intro t ht P hP_sub hConv_P hLam_P
      exact (hLamDich t ht P hP_sub hConv_P hLam_P).2.2.1 k sgn hsgn
    refine ⟨?_, ?_, ?_, ?_, hClause5, ?_, ?_⟩
    · constructor
      · intro hs
        obtain ⟨hVal, hSub_ja⟩ := (hMemOrig s).mp hs
        obtain ⟨t', ht', hs_sub⟩ := hVal.2
        have hs_ne : s.Nonempty := hValid3_ne hVal
        have hb_ja : π' (simpBary s) ∈ S_orig j_a :=
          hSub_ja (Set.mem_image_of_mem π' (hBaryMem hs_ne).1)
        rw [hSorig_ja_eq] at hb_ja
        rcases hb_ja with hb_rem | hb_wall
        · left
          have hSub_rem : π' '' zhSimplexCarrier N'.n s ⊆ X_rem := by
            refine hPromoteClosed ht' hs_sub hs_ne hClosed_Xrem ?_ hb_rem
            intro t ht P hP_sub hConv_P hLam_P
            exact (hLamDich t ht P hP_sub hConv_P hLam_P).1 X_rem
              (Or.inr (Or.inr (Or.inl rfl)))
          exact ⟨(hMemSurg s).mpr ⟨hVal, hSub_rem.trans hSub_Xrem_X0⟩, hSub_rem⟩
        · right
          refine ⟨hs, hPromoteClosed ht' hs_sub hs_ne hClosed_midWall ?_ hb_wall⟩
          intro t ht P hP_sub hConv_P hLam_P
          exact (hLamDich t ht P hP_sub hConv_P hLam_P).1 (E_hat '' ssbcMidWall)
            (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · rintro (⟨hSurg, hSub_rem⟩ | ⟨hs, _⟩)
        · exact (hMemOrig s).mpr ⟨((hMemSurg s).mp hSurg).1, hSub_rem.trans Set.diff_subset⟩
        · exact hs
    · constructor
      · intro hs
        obtain ⟨hVal, hSub_X0⟩ := (hMemSurg s).mp hs
        obtain ⟨t', ht', hs_sub⟩ := hVal.2
        have hs_ne : s.Nonempty := hValid3_ne hVal
        have hb_X0 : π' (simpBary s) ∈ X_0 :=
          hSub_X0 (Set.mem_image_of_mem π' (hBaryMem hs_ne).1)
        rw [hX0_eq] at hb_X0
        rcases hb_X0 with (hb_rem | hb_pos) | hb_neg
        · left
          have hSub_rem : π' '' zhSimplexCarrier N'.n s ⊆ X_rem := by
            refine hPromoteClosed ht' hs_sub hs_ne hClosed_Xrem ?_ hb_rem
            intro t ht P hP_sub hConv_P hLam_P
            exact (hLamDich t ht P hP_sub hConv_P hLam_P).1 X_rem
              (Or.inr (Or.inr (Or.inl rfl)))
          exact ⟨(hMemOrig s).mpr ⟨hVal, hSub_rem.trans Set.diff_subset⟩, hSub_rem⟩
        · right
          refine ⟨hs, Or.inl (hPromoteClosed ht' hs_sub hs_ne hClosed_lidPos ?_ hb_pos)⟩
          intro t ht P hP_sub hConv_P hLam_P
          exact (hLamDich t ht P hP_sub hConv_P hLam_P).1 (E_hat '' ssbcLidPos)
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · right
          refine ⟨hs, Or.inr (hPromoteClosed ht' hs_sub hs_ne hClosed_lidNeg ?_ hb_neg)⟩
          intro t ht P hP_sub hConv_P hLam_P
          exact (hLamDich t ht P hP_sub hConv_P hLam_P).1 (E_hat '' ssbcLidNeg)
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · rintro (⟨hOrig, hSub_rem⟩ | ⟨hs, _⟩)
        · exact (hMemSurg s).mpr ⟨((hMemOrig s).mp hOrig).1, hSub_rem.trans hSub_Xrem_X0⟩
        · exact hs
    · rintro hs ⟨hRem, hWall⟩
      obtain ⟨hVal, _⟩ := (hMemOrig s).mp hs
      obtain ⟨k, sgn, _, hFace⟩ := hClause5 hs hWall
      obtain ⟨v₀, v₁, v₂, h01, h02, h12, hs_eq⟩ := Finset.card_eq_three.mp hVal.1
      have hv0 : v₀ ∈ s := by rw [hs_eq]; simp
      have hv1 : v₁ ∈ s := by rw [hs_eq]; simp
      have hv2 : v₂ ∈ s := by rw [hs_eq]; simp
      have hVertFace : ∀ v ∈ s, ∃ x ∈ ssbcMidWall,
          x k.castSucc = sgn * (3 / 2 : ℝ) ∧ E_hat x = π' (Pi.single v (1 : ℝ)) ∧
          (x 2 = 1 / 2 ∨ x 2 = -(1 / 2)) := by
        intro v hv
        have hp_mem : π' (Pi.single v (1 : ℝ)) ∈ π' '' zhSimplexCarrier N'.n s :=
          Set.mem_image_of_mem π' (hSingleMemSimp hv)
        rcases hFace hp_mem with ⟨x, ⟨hx_wall, hx_k⟩, hx_eq⟩
        have hx_rem : E_hat x ∈ X_rem := hx_eq ▸ hRem hp_mem
        have hx_ge : 1 / 2 ≤ |x 2| := by
          by_contra hlt
          exact hx_rem.2 ⟨x, ⟨hSub_midWall_plug hx_wall, not_le.mp hlt⟩, rfl⟩
        have hx_abs : |x 2| = 1 / 2 := le_antisymm hx_wall.2 hx_ge
        have hx_pm : x 2 = 1 / 2 ∨ x 2 = -(1 / 2) := by
          by_cases hnn : 0 ≤ x 2
          · left; rwa [abs_of_nonneg hnn] at hx_abs
          · right; rw [abs_of_neg (not_le.mp hnn)] at hx_abs; linarith
        exact ⟨x, hx_wall, hx_k, hx_eq, hx_pm⟩
      obtain ⟨x₀, hx0_w, hx0_k, hE0, hz0⟩ := hVertFace v₀ hv0
      obtain ⟨x₁, hx1_w, hx1_k, hE1, hz1⟩ := hVertFace v₁ hv1
      obtain ⟨x₂, hx2_w, hx2_k, hE2, hz2⟩ := hVertFace v₂ hv2
      have hOppPair : ∀ {v_a v_b : Fin N'.n} {x_a x_b : R3},
          v_a ∈ s → v_b ∈ s → x_a ∈ ssbcPlugBox → x_b ∈ ssbcPlugBox →
          E_hat x_a = π' (Pi.single v_a (1 : ℝ)) →
          E_hat x_b = π' (Pi.single v_b (1 : ℝ)) →
          (x_a 2 = 1 / 2 ∨ x_a 2 = -(1 / 2)) →
          (x_b 2 = 1 / 2 ∨ x_b 2 = -(1 / 2)) →
          x_a 2 ≠ x_b 2 → False := by
        intro v_a v_b x_a x_b hva hvb hxa hxb hEa hEb hza hzb hne_z
        have hsum_z : x_a 2 + x_b 2 = 0 := by
          rcases hza with h1 | h1 <;> rcases hzb with h2 | h2
          · exact False.elim (hne_z (h1.trans h2.symm))
          · linarith
          · linarith
          · exact False.elim (hne_z (h1.trans h2.symm))
        let m_ab : R3 := (1 - (1 / 2 : ℝ)) • x_a + (1 / 2 : ℝ) • x_b
        have hm_plug : m_ab ∈ ssbcPlugBox :=
          hConvPlug hxa hxb (by norm_num) (by norm_num) (by norm_num)
        have hm_z : |m_ab 2| < 1 / 2 := by
          have hm2 : m_ab 2 = 0 := by
            dsimp only [m_ab]
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            linarith
          rw [hm2]
          norm_num
        have hAff := hAffValid3 s hVal x_a hxa x_b hxb
          ⟨Pi.single v_a 1, hSingleMemSimp hva, hEa.symm⟩
          ⟨Pi.single v_b 1, hSingleMemSimp hvb, hEb.symm⟩
          (1 / 2 : ℝ) ⟨by norm_num, by norm_num⟩
        rw [hEa, hEb, ← map_smul, ← map_smul, ← map_add] at hAff
        have hm_in_rem : E_hat m_ab ∈ X_rem := by
          rw [hAff]
          exact hRem (Set.mem_image_of_mem π' (hSimpConv (hSingleMemSimp hva)
            (hSingleMemSimp hvb) ⟨by norm_num, by norm_num⟩))
        exact hm_in_rem.2 ⟨m_ab, ⟨hm_plug, hm_z⟩, rfl⟩
      by_cases h01_z : x₀ 2 = x₁ 2
      · by_cases h12_z : x₁ 2 = x₂ 2
        · fin_cases k
          · refine hNoCollinear3 hVal hv0 hv1 hv2 h01 h02 h12
              (hSub_midWall_plug hx0_w) (hSub_midWall_plug hx1_w) (hSub_midWall_plug hx2_w)
              hE0 hE1 hE2 1 ?_
            intro i hi
            fin_cases i
            · exact ⟨hx0_k.trans hx1_k.symm, hx1_k.trans hx2_k.symm⟩
            · exact False.elim (hi rfl)
            · exact ⟨h01_z, h12_z⟩
          · refine hNoCollinear3 hVal hv0 hv1 hv2 h01 h02 h12
              (hSub_midWall_plug hx0_w) (hSub_midWall_plug hx1_w) (hSub_midWall_plug hx2_w)
              hE0 hE1 hE2 0 ?_
            intro i hi
            fin_cases i
            · exact False.elim (hi rfl)
            · exact ⟨hx0_k.trans hx1_k.symm, hx1_k.trans hx2_k.symm⟩
            · exact ⟨h01_z, h12_z⟩
        · exact hOppPair hv1 hv2 (hSub_midWall_plug hx1_w) (hSub_midWall_plug hx2_w)
            hE1 hE2 hz1 hz2 h12_z
      · exact hOppPair hv0 hv1 (hSub_midWall_plug hx0_w) (hSub_midWall_plug hx1_w)
          hE0 hE1 hz0 hz1 h01_z
    · rintro hs ⟨hRem, hLids⟩
      obtain ⟨hVal, _⟩ := (hMemSurg s).mp hs
      have hLidExcl : ∀ z₀ : ℝ, |z₀| ≤ 1 →
          π' '' zhSimplexCarrier N'.n s ⊆
            E_hat '' {x : R3 | max (|x 0|) (|x 1|) ≤ 3 / 2 ∧ x 2 = z₀} → False := by
        intro z₀ hz₀ hSubLid
        have hLz_plug : {x : R3 | max (|x 0|) (|x 1|) ≤ 3 / 2 ∧ x 2 = z₀} ⊆ ssbcPlugBox := by
          intro x hx; refine ⟨by linarith [hx.1], ?_⟩; rwa [hx.2]
        obtain ⟨v₀, v₁, v₂, h01, h02, h12, hs_eq⟩ := Finset.card_eq_three.mp hVal.1
        have hv0 : v₀ ∈ s := by rw [hs_eq]; simp
        have hv1 : v₁ ∈ s := by rw [hs_eq]; simp
        have hv2 : v₂ ∈ s := by rw [hs_eq]; simp
        rcases hSubLid (Set.mem_image_of_mem π' (hSingleMemSimp hv0)) with ⟨x₀, hx0_L, hE0⟩
        rcases hSubLid (Set.mem_image_of_mem π' (hSingleMemSimp hv1)) with ⟨x₁, hx1_L, hE1⟩
        rcases hSubLid (Set.mem_image_of_mem π' (hSingleMemSimp hv2)) with ⟨x₂, hx2_L, hE2⟩
        have hx0_p : x₀ ∈ ssbcPlugBox := hLz_plug hx0_L
        have hx1_p : x₁ ∈ ssbcPlugBox := hLz_plug hx1_L
        have hx2_p : x₂ ∈ ssbcPlugBox := hLz_plug hx2_L
        let m₁₂ : R3 := (1 - (1 / 2 : ℝ)) • x₁ + (1 / 2 : ℝ) • x₂
        let q : R3 := (1 - (2 / 3 : ℝ)) • x₀ + (2 / 3 : ℝ) • m₁₂
        have hm12_p : m₁₂ ∈ ssbcPlugBox :=
          hConvPlug hx1_p hx2_p (by norm_num) (by norm_num) (by norm_num)
        have hq_p : q ∈ ssbcPlugBox :=
          hConvPlug hx0_p hm12_p (by norm_num) (by norm_num) (by norm_num)
        let w₀ : Fin N'.n → ℝ := Pi.single v₀ (1 : ℝ)
        let w₁ : Fin N'.n → ℝ := Pi.single v₁ (1 : ℝ)
        let w₂ : Fin N'.n → ℝ := Pi.single v₂ (1 : ℝ)
        let w₁₂ : Fin N'.n → ℝ := (1 - (1 / 2 : ℝ)) • w₁ + (1 / 2 : ℝ) • w₂
        let w_q : Fin N'.n → ℝ := (1 - (2 / 3 : ℝ)) • w₀ + (2 / 3 : ℝ) • w₁₂
        have hw0_s : w₀ ∈ zhSimplexCarrier N'.n s := hSingleMemSimp hv0
        have hw1_s : w₁ ∈ zhSimplexCarrier N'.n s := hSingleMemSimp hv1
        have hw2_s : w₂ ∈ zhSimplexCarrier N'.n s := hSingleMemSimp hv2
        have hw12_s : w₁₂ ∈ zhSimplexCarrier N'.n s :=
          hSimpConv hw1_s hw2_s ⟨by norm_num, by norm_num⟩
        have hwq_s : w_q ∈ zhSimplexCarrier N'.n s :=
          hSimpConv hw0_s hw12_s ⟨by norm_num, by norm_num⟩
        have hEm12 : E_hat m₁₂ = π' w₁₂ := by
          have h1 := hAffValid3 s hVal x₁ hx1_p x₂ hx2_p
            ⟨w₁, hw1_s, hE1.symm⟩ ⟨w₂, hw2_s, hE2.symm⟩ (1 / 2 : ℝ) ⟨by norm_num, by norm_num⟩
          rw [hE1, hE2, ← map_smul, ← map_smul, ← map_add] at h1
          exact h1
        have hEq_w : E_hat q = π' w_q := by
          have h2 := hAffValid3 s hVal x₀ hx0_p m₁₂ hm12_p
            ⟨w₀, hw0_s, hE0.symm⟩ ⟨w₁₂, hw12_s, hEm12.symm⟩ (2 / 3 : ℝ)
            ⟨by norm_num, by norm_num⟩
          rw [hE0, hEm12, ← map_smul, ← map_smul, ← map_add] at h2
          exact h2
        have hEq_ja : E_hat q ∈ S_orig j_a := by
          have hEq_rem : E_hat q ∈ X_rem := by
            rw [hEq_w]
            exact hRem (Set.mem_image_of_mem π' hwq_s)
          exact hEq_rem.1
        obtain ⟨q', hq'_p, hq'_r, hEq'⟩ :=
          hWall_conv (E_hat q) ⟨hEq_ja, Set.mem_image_of_mem E_hat hq_p⟩
        have hqq' : q' = q := hInj_Ehat hq'_p hq_p hEq'
        rw [hqq'] at hq'_r
        have hq_coord : ∀ i : Fin 3, q i = (x₀ i + x₁ i + x₂ i) / 3 := by
          intro i
          dsimp only [q, m₁₂]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        have hSqueeze : ∀ k_ax : Fin 3,
            |x₀ k_ax| ≤ 3 / 2 → |x₁ k_ax| ≤ 3 / 2 → |x₂ k_ax| ≤ 3 / 2 →
            |q k_ax| = 3 / 2 → x₀ k_ax = x₁ k_ax ∧ x₁ k_ax = x₂ k_ax := by
          intro k_ax hb0 hb1 hb2 hqk
          rcases abs_le.mp hb0 with ⟨h0a, h0b⟩
          rcases abs_le.mp hb1 with ⟨h1a, h1b⟩
          rcases abs_le.mp hb2 with ⟨h2a, h2b⟩
          have hqc := hq_coord k_ax
          by_cases hnn : 0 ≤ q k_ax
          · rw [abs_of_nonneg hnn] at hqk
            exact ⟨by linarith, by linarith⟩
          · rw [abs_of_neg (not_le.mp hnn)] at hqk
            exact ⟨by linarith, by linarith⟩
        rcases max_choice (|q 0|) (|q 1|) with hmax0 | hmax1
        · have hq0 : |q 0| = 3 / 2 := by linarith [hq'_r]
          have hEq0 := hSqueeze 0
            (le_trans (le_max_left _ _) hx0_L.1)
            (le_trans (le_max_left _ _) hx1_L.1)
            (le_trans (le_max_left _ _) hx2_L.1) hq0
          refine hNoCollinear3 hVal hv0 hv1 hv2 h01 h02 h12 hx0_p hx1_p hx2_p hE0 hE1 hE2 1 ?_
          intro i hi
          fin_cases i
          · exact hEq0
          · exact False.elim (hi rfl)
          · exact ⟨hx0_L.2.trans hx1_L.2.symm, hx1_L.2.trans hx2_L.2.symm⟩
        · have hq1 : |q 1| = 3 / 2 := by linarith [hq'_r]
          have hEq1 := hSqueeze 1
            (le_trans (le_max_right _ _) hx0_L.1)
            (le_trans (le_max_right _ _) hx1_L.1)
            (le_trans (le_max_right _ _) hx2_L.1) hq1
          refine hNoCollinear3 hVal hv0 hv1 hv2 h01 h02 h12 hx0_p hx1_p hx2_p hE0 hE1 hE2 0 ?_
          intro i hi
          fin_cases i
          · exact False.elim (hi rfl)
          · exact hEq1
          · exact ⟨hx0_L.2.trans hx1_L.2.symm, hx1_L.2.trans hx2_L.2.symm⟩
      rcases hLids with hPos | hNeg
      · exact hLidExcl (1 / 2) (by norm_num) hPos
      · exact hLidExcl (-(1 / 2)) (by norm_num) hNeg
    · intro s' hs' _ x₁ hx₁ x₂ hx₂ hEx₁ hEx₂ α hα
      exact hAffValid3 s' ((hMemSurg s').mp hs').1 x₁ hx₁ x₂ hx₂ hEx₁ hEx₂ α hα
    · intro s' hs' _ x₁ hx₁ x₂ hx₂ hEx₁ hEx₂ α hα
      exact hAffValid3 s' ((hMemOrig s').mp hs').1 x₁ hx₁ x₂ hx₂ hEx₁ hEx₂ α hα


theorem ssbc_global_arrangement_refinement_and_surgered_slices : SSBCStarAffineUpgradeProp →
    ∀ (N : ZHCombMan3)
      (B_in B_out : Set (Fin N.n → ℝ))
      (m : ℕ)
      (S_fam : Fin m → PBTCCombSurf2)
      (ι_fam : (j : Fin m) → Fin (S_fam j).n → Fin N.n)
      (bic_fam : (j : Fin m) → (Fin (S_fam j).n → ℝ) × ℝ → (Fin N.n → ℝ))
      (U_in U_out U_pos U_neg : Set (Fin N.n → ℝ))
      (u_N : Fin N.n → ℝ)
      (c_in c_out : ℝ)
      (j_a : Fin m)
      (E_N E_hat : R3 → (Fin N.n → ℝ))
      (X_0 S_all U_pos_new U_neg_new : Set (Fin N.n → ℝ))
      (B_all : (Fin N.n → ℝ) × ℝ → (Fin N.n → ℝ))
      (π_surf : (Fin N.n → ℝ) → (Fin N.n → ℝ))
      (τ_B : (Fin N.n → ℝ) → ℝ)
      (Λ : List (Fin N.n → ℝ)),
      IsPECSStarAffineMan3 N →
      IsPECSSepBicollaredSurf N B_in B_out m S_fam ι_fam bic_fam U_in U_out →
      ((U_pos = U_out ∧ U_neg = U_in) ∨ (U_pos = U_in ∧ U_neg = U_out)) →
      IsSSBCRescaledSurgeredCollarSys N B_in B_out m S_fam ι_fam bic_fam U_pos U_neg
        u_N c_in c_out j_a E_N E_hat X_0 S_all U_pos_new U_neg_new B_all π_surf τ_B Λ →
      ∃ (N' : ZHCombMan3)
        (π' : (Fin N'.n → ℝ) →ₗ[ℝ] (Fin N.n → ℝ))
        (m' : ℕ)
        (S_fam' : Fin m' → PBTCCombSurf2)
        (ι_fam' : (j : Fin m') → Fin (S_fam' j).n → Fin N'.n)
        (bic_fam' : (j : Fin m') → (Fin (S_fam' j).n → ℝ) × ℝ → (Fin N'.n → ℝ))
        (U_in' U_out' : Set (Fin N'.n → ℝ))
        (origIdx : Fin m' → Fin m)
        (S_orig_a : PBTCCombSurf2)
        (ι_orig_a : Fin S_orig_a.n → Fin N'.n),
        IsPECSStarAffineMan3 N' ∧
        Set.InjOn π' N'.carrier ∧
        π' '' N'.carrier = N.carrier ∧
        π' '' N'.bdryCarrier = N.bdryCarrier ∧
        (∀ t' ∈ N'.tets, ∃ t ∈ N.tets,
          π' '' zhSimplexCarrier N'.n (zhTetFinset t') ⊆ zhSimplexCarrier N.n (zhTetFinset t)) ∧
        IsPECSSepBicollaredSurf N' (π' ⁻¹' B_in ∩ N'.carrier) (π' ⁻¹' B_out ∩ N'.carrier)
          m' S_fam' ι_fam' bic_fam' U_in' U_out' ∧
        (∀ j : Fin m', ∀ q ∈ (S_fam' j).carrier ×ˢ Set.Icc (-2 : ℝ) 2,
          pecsLinEval u_N (π' (bic_fam' j q)) ∈ Set.Ioo c_in c_out) ∧
        IsPBTCClosedOrientSurf2 S_orig_a ∧
        IsPreconnected S_orig_a.carrier ∧
        Function.Injective ι_orig_a ∧
        Set.MapsTo (pbtcPushLinear ι_orig_a) S_orig_a.carrier N'.carrier ∧
        π' '' (pbtcPushLinear ι_orig_a '' S_orig_a.carrier) =
          pbtcPushLinear (ι_fam j_a) '' (S_fam j_a).carrier ∧
        (∀ f' ∈ S_orig_a.tris, ∃ f ∈ (S_fam j_a).tris,
          π' '' (pbtcPushLinear ι_orig_a '' zhSimplexCarrier S_orig_a.n (pbtcTriFinset f')) ⊆
            pbtcPushLinear (ι_fam j_a) '' zhSimplexCarrier (S_fam j_a).n (pbtcTriFinset f)) ∧
        (∀ j : Fin m, j ≠ j_a →
          (∃! j' : Fin m', origIdx j' = j) ∧
          ∀ j' : Fin m', origIdx j' = j →
            π' '' (pbtcPushLinear (ι_fam' j') '' (S_fam' j').carrier) =
              pbtcPushLinear (ι_fam j) '' (S_fam j).carrier ∧
            ∀ f' ∈ (S_fam' j').tris, ∃ f ∈ (S_fam j).tris,
              π' '' (pbtcPushLinear (ι_fam' j') ''
                zhSimplexCarrier (S_fam' j').n (pbtcTriFinset f')) ⊆
                pbtcPushLinear (ι_fam j) '' zhSimplexCarrier (S_fam j).n (pbtcTriFinset f)) ∧
        (⋃ j' ∈ Finset.univ.filter (fun j' => origIdx j' = j_a),
          π' '' (pbtcPushLinear (ι_fam' j') '' (S_fam' j').carrier)) = X_0 ∧
        (∀ j' : Fin m', origIdx j' = j_a →
          (E_hat '' ssbcLidPos ⊆ π' '' (pbtcPushLinear (ι_fam' j') '' (S_fam' j').carrier) ∨
           E_hat '' ssbcLidNeg ⊆ π' '' (pbtcPushLinear (ι_fam' j') '' (S_fam' j').carrier))) ∧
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
                 E_hat ((1 - α) • x₁ + α • x₂) = (1 - α) • E_hat x₁ + α • E_hat x₂)) :=
by
  intro hUpgrade N B_in B_out m S_fam ι_fam bic_fam U_in U_out U_pos U_neg
    u_N c_in c_out j_a E_N E_hat X_0 S_all U_pos_new U_neg_new B_all π_surf τ_B Λ
    hStarN hSep hU_pair hColSys
  obtain ⟨N', π', hRef⟩ :=
    ssbc_global_func_arrangement_man3_subdiv
      arrangement_face_poset_barycenters_and_carrier_bij hUpgrade N Λ hStarN
  have ⟨hStarN', hInj_π', hCarr_π', hBdry_π', hTet_C, _⟩ := hRef
  have hRef_tets :
      ∀ t' ∈ N'.tets, ∃ t ∈ N.tets,
        π' '' zhSimplexCarrier N'.n (zhTetFinset t') ⊆ zhSimplexCarrier N.n (zhTetFinset t) := by
    intro t' ht'
    obtain ⟨t, ht, C, hC_sub, _, _, hSub_C, _⟩ := hTet_C t' ht'
    exact ⟨t, ht, hSub_C.trans hC_sub⟩
  obtain ⟨hSlice_all, hSlice_origA, hLiftBic⟩ :=
    ssbc_collar_slice_stars_and_bicollar_lift
      N N' π' B_in B_out m S_fam ι_fam bic_fam U_in U_out U_pos U_neg
      u_N c_in c_out j_a E_N E_hat X_0 S_all U_pos_new U_neg_new B_all π_surf τ_B Λ
      hStarN hSep hU_pair hColSys hRef
  obtain ⟨m', S_fam', ι_fam', hExt_all⟩ :=
    ssbc_local_slice_comb_surf2_extraction N'
      (π' ⁻¹' S_all ∩ N'.carrier)
      (π' ⁻¹' (B_all '' (S_all ×ˢ Set.Icc (0 : ℝ) 1)) ∩ N'.carrier)
      hStarN'.1 hSlice_all
  obtain ⟨k_a, S_comp_a, ι_comp_a, hExt_origA⟩ :=
    ssbc_local_slice_comb_surf2_extraction N'
      (π' ⁻¹' (pbtcPushLinear (ι_fam j_a) '' (S_fam j_a).carrier) ∩ N'.carrier)
      (π' ⁻¹' (bic_fam j_a '' ((S_fam j_a).carrier ×ˢ Set.Icc (0 : ℝ) 1)) ∩ N'.carrier)
      hStarN'.1 hSlice_origA
  obtain ⟨bic_fam', U_in', U_out', hSep', hBic'⟩ :=
    hLiftBic m' S_fam' ι_fam' hExt_all
  obtain ⟨origIdx, S_orig_a, ι_orig_a,
      hC8, hC9, hC10, hC11, hC12, hC13, hC14, hC15, hC16, hC17⟩ :=
    ssbc_surgered_component_pairing_and_tri_dichotomy
      N N' π' B_in B_out m S_fam ι_fam bic_fam U_in U_out U_pos U_neg
      u_N c_in c_out j_a E_N E_hat X_0 S_all U_pos_new U_neg_new B_all π_surf τ_B Λ
      m' S_fam' ι_fam' k_a S_comp_a ι_comp_a
      hSep hColSys hRef hExt_all hExt_origA
  exact ⟨N', π', m', S_fam', ι_fam', bic_fam', U_in', U_out', origIdx, S_orig_a, ι_orig_a,
    hStarN', hInj_π', hCarr_π', hBdry_π', hRef_tets, hSep', hBic',
    hC8, hC9, hC10, hC11, hC12, hC13, hC14, hC15, hC16, hC17⟩


theorem ssbc_convex_region_simplicial_euler_one : SSBCConvexSimpEulerOneProp :=
by
  intro n T_Q pos
  dsimp only
  intro hT_ne hCard3 hInj hConv
  let V_Q : Finset (Fin n) := T_Q.biUnion id
  let E_Q : Finset (Finset (Fin n)) := T_Q.biUnion (fun s => s.powersetCard 2)
  let K_carr : Set (Fin n → ℝ) := ⋃ s ∈ T_Q, zhSimplexCarrier n s
  let geom : (Fin n → ℝ) → ℝ × ℝ := fun w => ∑ i : Fin n, w i • pos i
  let Q : Set (ℝ × ℝ) := geom '' K_carr
  change (V_Q.card : ℤ) - (E_Q.card : ℤ) + (T_Q.card : ℤ) = 1

  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

  
  
  
  let d0 : (↥V_Q → ZMod 2) →ₗ[ZMod 2] (↥E_Q → ZMod 2) := {
    toFun := fun f e => ∑ v : ↥V_Q, if v.1 ∈ e.1 then f v else 0
    map_add' := fun f g => by
      ext e
      simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
    map_smul' := fun r f => by
      ext e
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
  }
  let d1 : (↥E_Q → ZMod 2) →ₗ[ZMod 2] (↥T_Q → ZMod 2) := {
    toFun := fun α s => ∑ e : ↥E_Q, if e.1 ⊆ s.1 then α e else 0
    map_add' := fun α β => by
      ext s
      simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
    map_smul' := fun r α => by
      ext s
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
  }

  rcases hT_ne with ⟨s₀, hs₀⟩
  have hs₀_card : s₀.card = 3 := hCard3 s₀ hs₀
  have hn3 : 3 ≤ n := by
    have hle := s₀.card_le_univ
    rw [hs₀_card, Fintype.card_fin] at hle
    exact hle
  have hn_pos : 0 < n := by omega
  have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn_rne : (n : ℝ) ≠ 0 := ne_of_gt hn_rpos
  obtain ⟨v₀, hv₀_s₀⟩ : s₀.Nonempty := Finset.card_pos.mp (by omega)
  have hv₀ : v₀ ∈ V_Q := Finset.mem_biUnion.mpr ⟨s₀, hs₀, hv₀_s₀⟩

  have hEdgeSpec : ∀ e ∈ E_Q, e.card = 2 ∧ e ⊆ V_Q := by
    intro e he
    rcases Finset.mem_biUnion.mp he with ⟨s, hs, hes⟩
    rcases Finset.mem_powersetCard.mp hes with ⟨hes_sub, hcard⟩
    exact ⟨hcard, fun x hx => Finset.mem_biUnion.mpr ⟨s, hs, hes_sub hx⟩⟩

  have hPairMemEQ : ∀ {s : Finset (Fin n)} {u v : Fin n},
      s ∈ T_Q → u ∈ s → v ∈ s → u ≠ v → ({u, v} : Finset (Fin n)) ∈ E_Q := by
    intro s u v hs hu hv hne
    refine Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hne⟩⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hu
    · rw [Finset.mem_singleton.mp hx']; exact hv

  have hd0_pair : ∀ (f : ↥V_Q → ZMod 2) (e : ↥E_Q) (u v : Fin n)
      (hu : u ∈ V_Q) (hv : v ∈ V_Q),
      u ≠ v → e.1 = {u, v} → d0 f e = f ⟨u, hu⟩ + f ⟨v, hv⟩ := by
    intro f e u v hu hv hne he_eq
    change (∑ w : ↥V_Q, if w.1 ∈ e.1 then f w else 0) = f ⟨u, hu⟩ + f ⟨v, hv⟩
    rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun w : ↥V_Q => w.1 ∈ e.1) = {⟨u, hu⟩, ⟨v, hv⟩} := by
      ext ⟨w, hw⟩
      simp [he_eq]
    rw [hfilt, Finset.sum_pair (fun h => hne (Subtype.ext_iff.mp h))]

  have hd1_tri : ∀ (α : ↥E_Q → ZMod 2) (s : ↥T_Q) (u v w : Fin n)
      (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) (hs_eq : s.1 = {u, v, w})
      (he₁ : ({u, v} : Finset (Fin n)) ∈ E_Q)
      (he₂ : ({v, w} : Finset (Fin n)) ∈ E_Q)
      (he₃ : ({w, u} : Finset (Fin n)) ∈ E_Q),
      d1 α s = α ⟨{u, v}, he₁⟩ + α ⟨{v, w}, he₂⟩ + α ⟨{w, u}, he₃⟩ := by
    intro α s u v w huv hvw huw hs_eq he₁ he₂ he₃
    change (∑ e : ↥E_Q, if e.1 ⊆ s.1 then α e else 0) = _
    rw [← Finset.sum_filter]
    let c₁ : ↥E_Q := ⟨{u, v}, he₁⟩
    let c₂ : ↥E_Q := ⟨{v, w}, he₂⟩
    let c₃ : ↥E_Q := ⟨{w, u}, he₃⟩
    have hc₁₂ : c₁ ≠ c₂ := by
      intro h
      have hm : u ∈ ({v, w} : Finset (Fin n)) := by
        have h' : ({u, v} : Finset (Fin n)) = {v, w} := Subtype.ext_iff.mp h
        rw [← h']; simp
      rcases Finset.mem_insert.mp hm with rfl | hm'
      · exact huv rfl
      · exact huw (Finset.mem_singleton.mp hm')
    have hc₂₃ : c₂ ≠ c₃ := by
      intro h
      have hm : v ∈ ({w, u} : Finset (Fin n)) := by
        have h' : ({v, w} : Finset (Fin n)) = {w, u} := Subtype.ext_iff.mp h
        rw [← h']; simp
      rcases Finset.mem_insert.mp hm with rfl | hm'
      · exact hvw rfl
      · exact huv (Finset.mem_singleton.mp hm').symm
    have hc₁₃ : c₁ ≠ c₃ := by
      intro h
      have hm : v ∈ ({w, u} : Finset (Fin n)) := by
        have h' : ({u, v} : Finset (Fin n)) = {w, u} := Subtype.ext_iff.mp h
        rw [← h']; simp
      rcases Finset.mem_insert.mp hm with rfl | hm'
      · exact hvw rfl
      · exact huv (Finset.mem_singleton.mp hm').symm
    have hfilt : Finset.univ.filter (fun e : ↥E_Q => e.1 ⊆ s.1) = {c₁, c₂, c₃} := by
      ext ⟨e, he⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Subtype.mk.injEq, c₁, c₂, c₃]
      constructor
      · intro he_sub
        rw [hs_eq] at he_sub
        rcases Finset.card_eq_two.mp (hEdgeSpec e he).1 with ⟨a, b, hab, rfl⟩
        have ha : a = u ∨ a = v ∨ a = w := by
          have := he_sub (Finset.mem_insert_self a {b}); simpa using this
        have hb : b = u ∨ b = v ∨ b = w := by
          have := he_sub (by simp : b ∈ ({a, b} : Finset (Fin n))); simpa using this
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exact absurd rfl hab
        · left; rfl
        · right; right; exact Finset.pair_comm _ _
        · left; exact Finset.pair_comm _ _
        · exact absurd rfl hab
        · right; left; rfl
        · right; right; rfl
        · right; left; exact Finset.pair_comm _ _
        · exact absurd rfl hab
      · rintro (rfl | rfl | rfl) <;> (rw [hs_eq]; intro x hx; simp at hx ⊢; tauto)
    rw [hfilt, Finset.sum_insert (by simp [hc₁₂, hc₁₃]),
      Finset.sum_insert (by simp [hc₂₃]), Finset.sum_singleton, add_assoc]

  have hSumSingle : ∀ u : Fin n, (∑ i : Fin n, (Pi.single u (1 : ℝ) : Fin n → ℝ) i) = 1 := by
    intro u
    rw [Finset.sum_eq_single u]
    · simp
    · intro i _ hne; exact Pi.single_eq_of_ne hne 1
    · intro h; exact False.elim (h (Finset.mem_univ u))

  have hBary3Simp : ∀ {s : Finset (Fin n)} {u v w : Fin n} {a b c : ℝ},
      u ∈ s → v ∈ s → w ∈ s → 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c = 1 →
      a • Pi.single u (1 : ℝ) + b • Pi.single v (1 : ℝ) + c • Pi.single w (1 : ℝ) ∈
        zhSimplexCarrier n s := by
    intro s u v w a b c hu hv hw ha hb hc habc
    refine ⟨?_, ?_, ?_⟩
    · intro i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      split_ifs <;> linarith
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hSumSingle, mul_one]
      exact habc
    · intro i hi
      have hiu : i ≠ u := fun h => hi (h ▸ hu)
      have hiv : i ≠ v := fun h => hi (h ▸ hv)
      have hiw : i ≠ w := fun h => hi (h ▸ hw)
      simp [Pi.single_eq_of_ne hiu, Pi.single_eq_of_ne hiv, Pi.single_eq_of_ne hiw]

  have hSingleSimp : ∀ {s : Finset (Fin n)} {u : Fin n},
      u ∈ s → Pi.single u (1 : ℝ) ∈ zhSimplexCarrier n s := by
    intro s u hu
    simpa using hBary3Simp hu hu hu (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 0) (by ring)

  have hSingleMemK : ∀ {u : Fin n}, u ∈ V_Q → Pi.single u (1 : ℝ) ∈ K_carr := by
    intro u hu
    rcases Finset.mem_biUnion.mp hu with ⟨s, hs, hus⟩
    exact Set.mem_biUnion hs (hSingleSimp hus)

  have hBary3MemK : ∀ {s : Finset (Fin n)} {u v w : Fin n} {a b c : ℝ},
      s ∈ T_Q → u ∈ s → v ∈ s → w ∈ s → 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c = 1 →
      a • Pi.single u (1 : ℝ) + b • Pi.single v (1 : ℝ) + c • Pi.single w (1 : ℝ) ∈ K_carr :=
    fun hs hu hv hw ha hb hc habc =>
      Set.mem_biUnion hs (hBary3Simp hu hv hw ha hb hc habc)

  have hgeom_add : ∀ w₁ w₂ : Fin n → ℝ, geom (w₁ + w₂) = geom w₁ + geom w₂ := by
    intro w₁ w₂
    dsimp only [geom]
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]

  have hgeom_smul : ∀ (c : ℝ) (w : Fin n → ℝ), geom (c • w) = c • geom w := by
    intro c w
    dsimp only [geom]
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]

  have hgeom_single : ∀ u : Fin n, geom (Pi.single u (1 : ℝ)) = pos u := by
    intro u
    dsimp only [geom]
    rw [Finset.sum_eq_single u]
    · simp
    · intro i _ hne; simp [Pi.single_eq_of_ne hne]
    · intro h; exact False.elim (h (Finset.mem_univ u))

  have hPosMemQ : ∀ {u : Fin n}, u ∈ V_Q → pos u ∈ Q := by
    intro u hu
    exact ⟨Pi.single u 1, hSingleMemK hu, hgeom_single u⟩

  have hPosInj : ∀ {u v : Fin n}, u ∈ V_Q → v ∈ V_Q → pos u = pos v → u = v := by
    intro u v hu hv heq
    have h1 : geom (Pi.single u (1 : ℝ)) = geom (Pi.single v (1 : ℝ)) := by
      rw [hgeom_single, hgeom_single, heq]
    have h2 := hInj (hSingleMemK hu) (hSingleMemK hv) h1
    by_contra hne
    have h3 : (1 : ℝ) = (Pi.single v (1 : ℝ) : Fin n → ℝ) u := by
      simpa using congr_fun h2 u
    rw [Pi.single_eq_of_ne hne] at h3
    exact one_ne_zero h3

  have hCompSimp : ∀ s : Finset (Fin n), IsCompact (zhSimplexCarrier n s) := by
    intro s
    let Box : Set (Fin n → ℝ) := Set.univ.pi (fun _ : Fin n => Set.Icc (0 : ℝ) 1)
    have hCompBox : IsCompact Box := isCompact_univ_pi (fun _ => isCompact_Icc)
    have hClosed : IsClosed (zhSimplexCarrier n s) := by
      have hEq : zhSimplexCarrier n s =
          (⋂ i : Fin n, {w : Fin n → ℝ | 0 ≤ w i}) ∩
          {w : Fin n → ℝ | ∑ i : Fin n, w i = 1} ∩
          (⋂ i ∈ (Finset.univ \ s), {w : Fin n → ℝ | w i = 0}) := by
        ext w
        simp [zhSimplexCarrier, and_assoc]
      rw [hEq]
      refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (continuous_finset_sum Finset.univ fun i _ => continuous_apply i)
          continuous_const)).inter ?_
      exact isClosed_biInter fun i _ => isClosed_eq (continuous_apply i) continuous_const
    refine IsCompact.of_isClosed_subset hCompBox hClosed ?_
    intro w hw i _
    refine ⟨hw.1 i, ?_⟩
    calc w i ≤ ∑ j : Fin n, w j :=
          Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
      _ = 1 := hw.2.1

  have hCompK : IsCompact K_carr := T_Q.isCompact_biUnion (fun s _ => hCompSimp s)
  have hCont_geom : Continuous geom :=
    continuous_finset_sum Finset.univ (fun i _ => (continuous_apply i).smul continuous_const)
  haveI : CompactSpace ↥K_carr := isCompact_iff_compactSpace.mp hCompK
  let g_res : ↥K_carr → ↥Q := fun x => ⟨geom x.1, ⟨x.1, x.2, rfl⟩⟩
  have hCont_gres : Continuous g_res :=
    (hCont_geom.comp continuous_subtype_val).subtype_mk _
  have hBij_gres : Function.Bijective g_res := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      exact Subtype.ext (hInj x.2 y.2 (Subtype.ext_iff.mp hxy))
    · rintro ⟨_, w, hw, rfl⟩
      exact ⟨⟨w, hw⟩, rfl⟩
  let e_geom : ↥K_carr ≃ ↥Q := Equiv.ofBijective g_res hBij_gres
  have hCont_esymm : Continuous e_geom.symm :=
    (show Continuous ⇑e_geom from hCont_gres).continuous_symm_of_equiv_compact_to_t2
  let g_inv : ↥Q → (Fin n → ℝ) := fun p => (e_geom.symm p).1
  have hg_inv_mem : ∀ p : ↥Q, g_inv p ∈ K_carr := fun p => (e_geom.symm p).2
  have hg_inv_geom : ∀ (w : Fin n → ℝ) (hw : w ∈ K_carr) (hp : geom w ∈ Q),
      g_inv ⟨geom w, hp⟩ = w := by
    intro w hw hp
    have hEq : (⟨geom w, hp⟩ : ↥Q) = e_geom ⟨w, hw⟩ := Subtype.ext rfl
    dsimp only [g_inv]
    rw [hEq, e_geom.symm_apply_apply]
  have hCont_ginv : Continuous g_inv := continuous_subtype_val.comp hCont_esymm
  have hPreconnK : IsPreconnected K_carr := by
    haveI : PreconnectedSpace ↥Q := isPreconnected_iff_preconnectedSpace.mp hConv.isPreconnected
    have hImg : g_inv '' (Set.univ : Set ↥Q) = K_carr := by
      ext w
      simp only [Set.mem_image, Set.mem_univ, true_and]
      constructor
      · rintro ⟨p, rfl⟩
        exact hg_inv_mem p
      · intro hw
        exact ⟨⟨geom w, ⟨w, hw, rfl⟩⟩, hg_inv_geom w hw ⟨w, hw, rfl⟩⟩
    rw [← hImg]
    exact isPreconnected_univ.image g_inv hCont_ginv.continuousOn

  
  
  
  have hZ2_tri_cancel : ∀ a b c : ZMod 2, (a + b) + (b + c) + (c + a) = 0 := by
    intro a b c
    calc (a + b) + (b + c) + (c + a)
        = (a + a) + (b + b) + (c + c) := by ring
      _ = 0 := by simp [CharTwo.add_self_eq_zero]
  have hZ2_eq_of_add : ∀ a b : ZMod 2, a + b = 0 → a = b :=
    fun _ _ h => CharTwo.add_eq_zero.mp h

  have hRange0_le_Ker1 : LinearMap.range d0 ≤ LinearMap.ker d1 := by
    rintro _ ⟨f, rfl⟩
    rw [LinearMap.mem_ker]
    ext s
    rcases Finset.card_eq_three.mp (hCard3 s.1 s.2) with ⟨u, v, w, huv, huw, hvw, hs_eq⟩
    have hu : u ∈ V_Q := Finset.mem_biUnion.mpr ⟨s.1, s.2, by simp [hs_eq]⟩
    have hv : v ∈ V_Q := Finset.mem_biUnion.mpr ⟨s.1, s.2, by simp [hs_eq]⟩
    have hw : w ∈ V_Q := Finset.mem_biUnion.mpr ⟨s.1, s.2, by simp [hs_eq]⟩
    have he₁ := hPairMemEQ s.2 (by simp [hs_eq] : u ∈ s.1) (by simp [hs_eq] : v ∈ s.1) huv
    have he₂ := hPairMemEQ s.2 (by simp [hs_eq] : v ∈ s.1) (by simp [hs_eq] : w ∈ s.1) hvw
    have he₃ := hPairMemEQ s.2 (by simp [hs_eq] : w ∈ s.1) (by simp [hs_eq] : u ∈ s.1) huw.symm
    rw [hd1_tri (d0 f) s u v w huv hvw huw hs_eq he₁ he₂ he₃,
      hd0_pair f ⟨{u, v}, he₁⟩ u v hu hv huv rfl,
      hd0_pair f ⟨{v, w}, he₂⟩ v w hv hw hvw rfl,
      hd0_pair f ⟨{w, u}, he₃⟩ w u hw hu huw.symm rfl]
    exact hZ2_tri_cancel _ _ _

  let Adj : Fin n → Fin n → Prop := fun x y => ({x, y} : Finset (Fin n)) ∈ E_Q
  have hConnVQ : ∀ u ∈ V_Q, Relation.ReflTransGen Adj v₀ u := by
    intro u_targ hu_targ
    by_contra hNotConn
    let C : Finset (Fin n) :=
      @Finset.filter (Fin n) (fun v => Relation.ReflTransGen Adj v₀ v) (Classical.decPred _) V_Q
    have hMemC : ∀ x : Fin n, x ∈ C ↔ x ∈ V_Q ∧ Relation.ReflTransGen Adj v₀ x := by
      intro x
      exact @Finset.mem_filter _ _ (Classical.decPred _) _ _
    have hv₀_C : v₀ ∈ C := (hMemC v₀).mpr ⟨hv₀, Relation.ReflTransGen.refl⟩
    have hu_notC : u_targ ∉ C := fun h => hNotConn ((hMemC u_targ).mp h).2
    let f_C : (Fin n → ℝ) → ℝ := fun w => ∑ i ∈ C, w i
    have hCont_fC : Continuous f_C :=
      continuous_finset_sum C (fun i _ => continuous_apply i)
    let U₁ : Set (Fin n → ℝ) := {w | (1 / 2 : ℝ) < f_C w}
    let U₂ : Set (Fin n → ℝ) := {w | f_C w < (1 / 2 : ℝ)}
    have hOpen1 : IsOpen U₁ := isOpen_lt continuous_const hCont_fC
    have hOpen2 : IsOpen U₂ := isOpen_lt hCont_fC continuous_const
    have hDisj : Disjoint U₁ U₂ := by
      rw [Set.disjoint_left]
      intro w hw1 hw2
      change (1 / 2 : ℝ) < f_C w at hw1
      change f_C w < (1 / 2 : ℝ) at hw2
      linarith
    have hSubU : K_carr ⊆ U₁ ∪ U₂ := by
      intro w hw
      rcases Set.mem_iUnion₂.mp hw with ⟨s, hs, hws⟩
      by_cases hex : ∃ a ∈ s, a ∈ C
      · left
        rcases hex with ⟨a, ha_s, ha_C⟩
        have ha_rt : Relation.ReflTransGen Adj v₀ a := ((hMemC a).mp ha_C).2
        have hs_sub_C : s ⊆ C := by
          intro b hb_s
          by_cases hab : b = a
          · exact hab ▸ ha_C
          · have hAdj : Adj a b := hPairMemEQ hs ha_s hb_s (Ne.symm hab)
            exact (hMemC b).mpr
              ⟨Finset.mem_biUnion.mpr ⟨s, hs, hb_s⟩, Relation.ReflTransGen.tail ha_rt hAdj⟩
        have hf_eq1 : f_C w = 1 := by
          dsimp only [f_C]
          rw [Finset.sum_subset (Finset.subset_univ C)
            (fun i _ hiC => hws.2.2 i (fun his => hiC (hs_sub_C his)))]
          exact hws.2.1
        change (1 / 2 : ℝ) < f_C w
        linarith
      · right
        push_neg at hex
        have hf_eq0 : f_C w = 0 := by
          dsimp only [f_C]
          refine Finset.sum_eq_zero fun i hiC => hws.2.2 i (fun his => hex i his hiC)
        change f_C w < (1 / 2 : ℝ)
        linarith
    have hv₀_U1 : Pi.single v₀ (1 : ℝ) ∈ K_carr ∩ U₁ := by
      refine ⟨hSingleMemK hv₀, ?_⟩
      change (1 / 2 : ℝ) < ∑ i ∈ C, (Pi.single v₀ (1 : ℝ) : Fin n → ℝ) i
      rw [Finset.sum_eq_single v₀ (fun i _ hne => Pi.single_eq_of_ne hne 1)
        (fun h => False.elim (h hv₀_C))]
      simp; norm_num
    have hK_sub_U1 : K_carr ⊆ U₁ :=
      hPreconnK.subset_left_of_subset_union hOpen1 hOpen2 hDisj hSubU ⟨_, hv₀_U1⟩
    have hu_in_U1 : (1 / 2 : ℝ) < f_C (Pi.single u_targ (1 : ℝ)) :=
      hK_sub_U1 (hSingleMemK hu_targ)
    have hu_val0 : f_C (Pi.single u_targ (1 : ℝ)) = 0 := by
      dsimp only [f_C]
      refine Finset.sum_eq_zero fun i hiC => ?_
      have hne : i ≠ u_targ := fun h => hu_notC (h ▸ hiC)
      exact Pi.single_eq_of_ne hne 1
    linarith

  have hDim_ker0 : Module.finrank (ZMod 2) ↥(LinearMap.ker d0) = 1 := by
    let one_V : ↥V_Q → ZMod 2 := fun _ => 1
    have hone_ker : one_V ∈ LinearMap.ker d0 := by
      rw [LinearMap.mem_ker]
      ext e
      rcases Finset.card_eq_two.mp (hEdgeSpec e.1 e.2).1 with ⟨u, v, huv, he_eq⟩
      have hu : u ∈ V_Q := (hEdgeSpec e.1 e.2).2 (by simp [he_eq])
      have hv : v ∈ V_Q := (hEdgeSpec e.1 e.2).2 (by simp [he_eq])
      change (d0 one_V) e = 0
      rw [hd0_pair one_V e u v hu hv huv he_eq]
      exact CharTwo.add_self_eq_zero 1
    let k_one : ↥(LinearMap.ker d0) := ⟨one_V, hone_ker⟩
    have hk_one_ne : k_one ≠ 0 := by
      intro h0
      have hval : (k_one : ↥V_Q → ZMod 2) ⟨v₀, hv₀⟩ = 0 := by rw [h0]; rfl
      exact one_ne_zero hval
    rw [finrank_eq_one_iff_of_nonzero' k_one hk_one_ne]
    intro g
    refine ⟨g.1 ⟨v₀, hv₀⟩, ?_⟩
    ext ⟨u, hu⟩
    have hAdjEq : ∀ {x y : Fin n} (hx : x ∈ V_Q) (hy : y ∈ V_Q),
        Adj x y → g.1 ⟨x, hx⟩ = g.1 ⟨y, hy⟩ := by
      intro x y hx hy hAdj
      have hcard2 : ({x, y} : Finset (Fin n)).card = 2 := (hEdgeSpec _ hAdj).1
      have hxy : x ≠ y := by
        intro h; subst h; simp at hcard2
      have hd0_g : d0 g.1 ⟨{x, y}, hAdj⟩ = 0 := by
        have := LinearMap.mem_ker.mp g.2
        rw [this]; rfl
      rw [hd0_pair g.1 ⟨{x, y}, hAdj⟩ x y hx hy hxy rfl] at hd0_g
      exact hZ2_eq_of_add _ _ hd0_g
    have hConst : ∀ {z : Fin n}, Relation.ReflTransGen Adj v₀ z →
        ∀ hz : z ∈ V_Q, g.1 ⟨z, hz⟩ = g.1 ⟨v₀, hv₀⟩ := by
      intro z hrt
      induction hrt with
      | refl => intro _; rfl
      | @tail b_mid c_end _ hstep ih =>
        intro hz
        have hb : b_mid ∈ V_Q := (hEdgeSpec _ hstep).2 (Finset.mem_insert_self b_mid {c_end})
        exact (hAdjEq hb hz hstep).symm.trans (ih hb)
    change g.1 ⟨v₀, hv₀⟩ * 1 = g.1 ⟨u, hu⟩
    rw [mul_one, hConst (hConnVQ u hu) hu]

  
  
  
  have hTeleZ2 : ∀ (k : ℕ) (h : ℕ → ZMod 2),
      (∑ i ∈ Finset.range k, (h i + h (i + 1))) = h 0 + h k := by
    intro k h
    induction k with
    | zero =>
      simp [CharTwo.add_self_eq_zero]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      calc (h 0 + h k) + (h k + h (k + 1))
          = h 0 + (h k + h k) + h (k + 1) := by ring
        _ = h 0 + h (k + 1) := by rw [CharTwo.add_self_eq_zero, add_zero]

  have hZ2_four' : ∀ a b c d e : ZMod 2,
      a + b + c = 0 → c + d + e = 0 → a + d = e + b := by
    intro a b c d e h1 h2
    apply CharTwo.add_eq_zero.mp
    calc (a + d) + (e + b)
        = (a + d) + (e + b) + (c + c) := by rw [CharTwo.add_self_eq_zero, add_zero]
      _ = (a + b + c) + (c + d + e) := by ring
      _ = 0 := by rw [h1, h2, add_zero]

  have hKer1_le_Range0 : LinearMap.ker d1 ≤ LinearMap.range d0 := by
    intro α hα_mem
    have hα_ker : ∀ s : ↥T_Q, d1 α s = 0 := fun s => by
      rw [LinearMap.mem_ker.mp hα_mem]; rfl
    let evalPair : Finset (Fin n) → ZMod 2 :=
      fun p => if hp : p ∈ E_Q then α ⟨p, hp⟩ else 0
    let ε : Fin n → Fin n → ZMod 2 := fun u v => evalPair {u, v}
    have hε_diag : ∀ u : Fin n, ε u u = 0 := by
      intro u
      dsimp only [ε, evalPair]
      split_ifs with hp
      · exfalso
        have h2 := (hEdgeSpec {u, u} hp).1
        simp at h2
      · rfl
    have hε_symm : ∀ u v : Fin n, ε u v = ε v u := by
      intro u v
      dsimp only [ε]
      rw [Finset.pair_comm]
    have hε_tri : ∀ s ∈ T_Q, ∀ u ∈ s, ∀ v ∈ s, ∀ w ∈ s,
        ε u v + ε v w + ε w u = 0 := by
      intro s hs u hu v hv w hw
      by_cases huv : u = v
      · rw [huv, hε_diag, zero_add, hε_symm v w, CharTwo.add_self_eq_zero]
      · by_cases hvw : v = w
        · rw [hvw, hε_diag, add_zero, hε_symm w u, CharTwo.add_self_eq_zero]
        · by_cases huw : u = w
          · rw [← huw, hε_diag, add_zero, hε_symm v u, CharTwo.add_self_eq_zero]
          · have hs_eq : s = {u, v, w} := by
              symm
              refine Finset.eq_of_subset_of_card_le ?_ ?_
              · intro x hx
                rcases Finset.mem_insert.mp hx with rfl | hx'
                · exact hu
                · rcases Finset.mem_insert.mp hx' with rfl | hx''
                  · exact hv
                  · rw [Finset.mem_singleton.mp hx'']; exact hw
              · rw [hCard3 s hs, Finset.card_insert_of_notMem (by simp [huv, huw]),
                  Finset.card_insert_of_notMem (by simp [hvw]), Finset.card_singleton]
            have he₁ := hPairMemEQ hs hu hv huv
            have he₂ := hPairMemEQ hs hv hw hvw
            have he₃ := hPairMemEQ hs hw hu (Ne.symm huw)
            have hd := hd1_tri α ⟨s, hs⟩ u v w huv hvw huw hs_eq he₁ he₂ he₃
            rw [hα_ker ⟨s, hs⟩] at hd
            dsimp only [ε, evalPair]
            rw [dif_pos he₁, dif_pos he₂, dif_pos he₃]
            exact hd.symm
    have hε_four : ∀ s ∈ T_Q, ∀ x₀ ∈ s, ∀ x₁ ∈ s, ∀ y₀ ∈ s, ∀ y₁ ∈ s,
        ε x₀ y₀ + ε x₁ y₁ = ε x₀ x₁ + ε y₀ y₁ := by
      intro s hs x₀ hx₀ x₁ hx₁ y₀ hy₀ y₁ hy₁
      have h1 := hε_tri s hs x₀ hx₀ y₀ hy₀ y₁ hy₁
      have h2 := hε_tri s hs x₀ hx₀ y₁ hy₁ x₁ hx₁
      rw [hε_symm y₁ x₀] at h1
      rw [hε_symm x₁ x₀] at h2
      have h3 := hZ2_four' (ε x₀ y₀) (ε y₀ y₁) (ε x₀ y₁) (ε y₁ x₁) (ε x₀ x₁) h1 h2
      rwa [hε_symm y₁ x₁] at h3

    have hCompQ : IsCompact Q := hCompK.image hCont_geom
    haveI : CompactSpace ↥Q := isCompact_iff_compactSpace.mp hCompQ
    have hUC : UniformContinuous g_inv :=
      CompactSpace.uniformContinuous_of_continuous hCont_ginv
    let δ_n : ℝ := 1 / (2 * (n : ℝ))
    have hδ_pos : 0 < δ_n := by positivity
    obtain ⟨η, hη_pos, hη_uc⟩ := Metric.uniformContinuous_iff.mp hUC δ_n hδ_pos

    have hExistsHeavy : ∀ w ∈ K_carr, ∃ i : Fin n, 1 / (n : ℝ) ≤ w i := by
      intro w hw
      rcases Set.mem_iUnion₂.mp hw with ⟨s, _, hws⟩
      by_contra hAllLt
      push_neg at hAllLt
      have hUnivNe : (Finset.univ : Finset (Fin n)).Nonempty := ⟨v₀, Finset.mem_univ v₀⟩
      have hlt : ∑ i : Fin n, w i < ∑ _i : Fin n, (1 / (n : ℝ)) :=
        Finset.sum_lt_sum_of_nonempty hUnivNe (fun i _ => hAllLt i)
      rw [hws.2.1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one_div_cancel hn_rne] at hlt
      exact lt_irrefl 1 hlt

    let pickHeavy : (Fin n → ℝ) → Fin n := fun w =>
      letI := Classical.propDecidable
      if h : ∃ i : Fin n, 1 / (n : ℝ) ≤ w i then Classical.choose h else v₀
    have hHeavy_le : ∀ w ∈ K_carr, 1 / (n : ℝ) ≤ w (pickHeavy w) := by
      intro w hw
      dsimp only [pickHeavy]
      rw [dif_pos (hExistsHeavy w hw)]
      exact Classical.choose_spec (hExistsHeavy w hw)
    have hHeavy_pos : ∀ w ∈ K_carr, 0 < w (pickHeavy w) := by
      intro w hw
      exact lt_of_lt_of_le (by positivity) (hHeavy_le w hw)
    have hHeavy_single : ∀ {u : Fin n}, u ∈ V_Q → pickHeavy (Pi.single u (1 : ℝ)) = u := by
      intro u hu
      have hp := hHeavy_pos (Pi.single u (1 : ℝ)) (hSingleMemK hu)
      by_contra hne
      rw [Pi.single_eq_of_ne hne] at hp
      exact lt_irrefl 0 hp

    let B : ℝ := 1 + ∑ i : Fin n, ‖pos i‖
    have hB_pos : 0 < B := by
      have hnn : (0 : ℝ) ≤ ∑ i : Fin n, ‖pos i‖ :=
        Finset.sum_nonneg (fun i _ => norm_nonneg (pos i))
      dsimp only [B]; linarith
    have hPosNorm : ∀ i : Fin n, ‖pos i‖ ≤ B := by
      intro i
      have hle : ‖pos i‖ ≤ ∑ j : Fin n, ‖pos j‖ :=
        Finset.single_le_sum (fun j _ => norm_nonneg (pos j)) (Finset.mem_univ i)
      dsimp only [B]; linarith

    let M : ℕ := Nat.ceil (4 * B / η) + 1
    have hM_pos : 0 < (M : ℝ) := by positivity
    have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
    have hMesh_lt : 4 * B / (M : ℝ) < η := by
      have h1 : 4 * B / η < (M : ℝ) := by
        calc 4 * B / η ≤ (Nat.ceil (4 * B / η) : ℝ) := Nat.le_ceil _
          _ < (Nat.ceil (4 * B / η) : ℝ) + 1 := by linarith
          _ = (M : ℝ) := by dsimp only [M]; push_cast; rfl
      have h2 : 4 * B < (M : ℝ) * η := (div_lt_iff₀ hη_pos).mp h1
      exact (div_lt_iff₀ hM_pos).mpr (by linarith)

    have hSegQ : ∀ {p q : ℝ × ℝ}, p ∈ Q → q ∈ Q → ∀ {k : ℕ}, k ≤ M →
        (1 - (k : ℝ) / (M : ℝ)) • p + ((k : ℝ) / (M : ℝ)) • q ∈ Q := by
      intro p q hp hq k hk
      have hkM : (k : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hk
      have ht0 : 0 ≤ (k : ℝ) / (M : ℝ) := div_nonneg (Nat.cast_nonneg k) (le_of_lt hM_pos)
      have ht1 : (k : ℝ) / (M : ℝ) ≤ 1 := (div_le_one hM_pos).mpr hkM
      exact hConv hp hq (by linarith) ht0 (by ring)

    let rayPt : Fin n → ℕ → ℝ × ℝ := fun u a =>
      (1 - (a : ℝ) / (M : ℝ)) • pos u + ((a : ℝ) / (M : ℝ)) • pos v₀
    let W_ray : Fin n → ℕ → Fin n := fun u a =>
      if h : u ∈ V_Q ∧ a ≤ M then
        pickHeavy (g_inv ⟨rayPt u a, hSegQ (hPosMemQ h.1) (hPosMemQ hv₀) h.2⟩)
      else v₀
    let f : ↥V_Q → ZMod 2 := fun u =>
      ∑ a ∈ Finset.range M, ε (W_ray u.1 a) (W_ray u.1 (a + 1))

    refine ⟨f, ?_⟩
    ext e
    rcases Finset.mem_biUnion.mp e.2 with ⟨s_e, hs_e, he_pow⟩
    rcases Finset.mem_powersetCard.mp he_pow with ⟨he_sub_se, he_card2⟩
    rcases Finset.card_eq_two.mp he_card2 with ⟨u, v, huv, he_uv⟩
    have hu_se : u ∈ s_e := he_sub_se (by simp [he_uv])
    have hv_se : v ∈ s_e := he_sub_se (by simp [he_uv])
    have hu : u ∈ V_Q := Finset.mem_biUnion.mpr ⟨s_e, hs_e, hu_se⟩
    have hv : v ∈ V_Q := Finset.mem_biUnion.mpr ⟨s_e, hs_e, hv_se⟩
    rw [hd0_pair f e u v hu hv huv he_uv]
    have hα_eq_ε : α e = ε u v := by
      dsimp only [ε, evalPair]
      have huv_E : ({u, v} : Finset (Fin n)) ∈ E_Q := he_uv ▸ e.2
      rw [dif_pos huv_E]
      congr 1
      exact Subtype.ext he_uv
    rw [hα_eq_ε]

    let edgePt : ℕ → ℝ × ℝ := fun b =>
      (1 - (b : ℝ) / (M : ℝ)) • pos u + ((b : ℝ) / (M : ℝ)) • pos v
    have hEdgeNorm : ∀ {b : ℕ}, b ≤ M → ‖edgePt b‖ ≤ B := by
      intro b hb
      have hbM : (b : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hb
      have ht0 : 0 ≤ (b : ℝ) / (M : ℝ) := div_nonneg (Nat.cast_nonneg b) (le_of_lt hM_pos)
      have ht1 : 0 ≤ 1 - (b : ℝ) / (M : ℝ) := by
        have := (div_le_one hM_pos).mpr hbM; linarith
      calc ‖edgePt b‖
          ≤ ‖(1 - (b : ℝ) / (M : ℝ)) • pos u‖ + ‖((b : ℝ) / (M : ℝ)) • pos v‖ :=
            norm_add_le _ _
        _ = (1 - (b : ℝ) / (M : ℝ)) * ‖pos u‖ + ((b : ℝ) / (M : ℝ)) * ‖pos v‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ht1, Real.norm_of_nonneg ht0]
        _ ≤ (1 - (b : ℝ) / (M : ℝ)) * B + ((b : ℝ) / (M : ℝ)) * B :=
            add_le_add (mul_le_mul_of_nonneg_left (hPosNorm u) ht1)
              (mul_le_mul_of_nonneg_left (hPosNorm v) ht0)
        _ = B := by ring

    let conePt : ℕ → ℕ → ℝ × ℝ := fun a b =>
      (1 - (a : ℝ) / (M : ℝ)) • edgePt b + ((a : ℝ) / (M : ℝ)) • pos v₀
    have hConeMemQ : ∀ {a b : ℕ}, a ≤ M → b ≤ M → conePt a b ∈ Q :=
      fun ha hb => hSegQ (hSegQ (hPosMemQ hu) (hPosMemQ hv) hb) (hPosMemQ hv₀) ha

    let G : ℕ → ℕ → Fin n := fun a b =>
      if h : a ≤ M ∧ b ≤ M then
        pickHeavy (g_inv ⟨conePt a b, hConeMemQ h.1 h.2⟩)
      else v₀

    have hCol0 : ∀ {a : ℕ}, a ≤ M → G a 0 = W_ray u a := by
      intro a ha
      have h0 : 0 ≤ M := Nat.zero_le M
      dsimp only [G, W_ray]
      rw [dif_pos ⟨ha, h0⟩, dif_pos ⟨hu, ha⟩]
      congr 2
      ext <;> (dsimp only [conePt, edgePt, rayPt]; simp)

    have hColM : ∀ {a : ℕ}, a ≤ M → G a M = W_ray v a := by
      intro a ha
      dsimp only [G, W_ray]
      rw [dif_pos ⟨ha, le_rfl⟩, dif_pos ⟨hv, ha⟩]
      congr 2
      ext <;> (dsimp only [conePt, edgePt, rayPt]; rw [div_self hM_ne]; simp)

    have hRowM : ∀ {b : ℕ}, b ≤ M → G M b = v₀ := by
      intro b hb
      dsimp only [G]
      rw [dif_pos ⟨le_rfl, hb⟩]
      have hpt : conePt M b = geom (Pi.single v₀ (1 : ℝ)) := by
        rw [hgeom_single]
        ext <;> (dsimp only [conePt]; rw [div_self hM_ne]; simp)
      have hp_v₀ : geom (Pi.single v₀ (1 : ℝ)) ∈ Q := ⟨Pi.single v₀ 1, hSingleMemK hv₀, rfl⟩
      have hsub : (⟨conePt M b, hConeMemQ le_rfl hb⟩ : ↥Q) =
          ⟨geom (Pi.single v₀ (1 : ℝ)), hp_v₀⟩ := Subtype.ext hpt
      rw [hsub, hg_inv_geom (Pi.single v₀ (1 : ℝ)) (hSingleMemK hv₀) hp_v₀]
      exact hHeavy_single hv₀

    have hRow0_mem : ∀ {b : ℕ} (hb : b ≤ M),
        g_inv ⟨conePt 0 b, hConeMemQ (Nat.zero_le M) hb⟩ =
          (1 - (b : ℝ) / (M : ℝ)) • Pi.single u (1 : ℝ) +
          ((b : ℝ) / (M : ℝ)) • Pi.single v (1 : ℝ) := by
      intro b hb
      let w_b : Fin n → ℝ :=
        (1 - (b : ℝ) / (M : ℝ)) • Pi.single u (1 : ℝ) +
        ((b : ℝ) / (M : ℝ)) • Pi.single v (1 : ℝ)
      have hbM : (b : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hb
      have ht0 : 0 ≤ (b : ℝ) / (M : ℝ) := div_nonneg (Nat.cast_nonneg b) (le_of_lt hM_pos)
      have ht1 : 0 ≤ 1 - (b : ℝ) / (M : ℝ) := by
        have := (div_le_one hM_pos).mpr hbM; linarith
      have hw_K : w_b ∈ K_carr := by
        simpa [w_b] using hBary3MemK hs_e hu_se hv_se hv_se ht1 ht0
          (le_refl (0 : ℝ)) (by ring)
      have hgw : geom w_b = conePt 0 b := by
        dsimp only [w_b]
        rw [hgeom_add, hgeom_smul, hgeom_smul, hgeom_single, hgeom_single]
        ext <;> (dsimp only [conePt, edgePt]; simp)
      have hsub : (⟨conePt 0 b, hConeMemQ (Nat.zero_le M) hb⟩ : ↥Q) =
          ⟨geom w_b, ⟨w_b, hw_K, rfl⟩⟩ := Subtype.ext hgw.symm
      rw [hsub]
      exact hg_inv_geom w_b hw_K ⟨w_b, hw_K, rfl⟩

    have hG00 : G 0 0 = u := by
      dsimp only [G]
      rw [dif_pos ⟨Nat.zero_le M, Nat.zero_le M⟩, hRow0_mem (Nat.zero_le M)]
      simpa using hHeavy_single hu

    have hG0M : G 0 M = v := by
      dsimp only [G]
      rw [dif_pos ⟨Nat.zero_le M, le_rfl⟩, hRow0_mem le_rfl, div_self hM_ne]
      simpa using hHeavy_single hv

    have hG0b_uv : ∀ {b : ℕ}, b ≤ M → G 0 b = u ∨ G 0 b = v := by
      intro b hb
      have hw_pos : 0 < (g_inv ⟨conePt 0 b, hConeMemQ (Nat.zero_le M) hb⟩) (G 0 b) := by
        dsimp only [G]
        rw [dif_pos ⟨Nat.zero_le M, hb⟩]
        exact hHeavy_pos _ (hg_inv_mem _)
      rw [hRow0_mem hb] at hw_pos
      by_contra hnot
      push_neg at hnot
      simp [Pi.single_eq_of_ne hnot.1, Pi.single_eq_of_ne hnot.2] at hw_pos

    let R_row : ℕ → ZMod 2 := fun a =>
      ∑ b ∈ Finset.range M, ε (G a b) (G a (b + 1))

    have hRM_eq0 : R_row M = 0 := by
      dsimp only [R_row]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hb_lt : b < M := Finset.mem_range.mp hb
      rw [hRowM (le_of_lt hb_lt), hRowM (Nat.succ_le_of_lt hb_lt), hε_diag]

    have hR0_eq : R_row 0 = ε u v := by
      let ψ : Fin n → ZMod 2 := fun x => if x = v then ε u v else 0
      have hψ_uv : ∀ {x y : Fin n}, (x = u ∨ x = v) → (y = u ∨ y = v) →
          ε x y = ψ x + ψ y := by
        intro x y hx hy
        rcases hx with hxu | hxv <;> rcases hy with hyu | hyv
        · rw [hxu, hyu]; simp [ψ, huv, hε_diag]
        · rw [hxu, hyv]; simp [ψ, huv]
        · rw [hxv, hyu]; simp [ψ, huv, hε_symm v u]
        · rw [hxv, hyv]; simp [ψ, hε_diag, CharTwo.add_self_eq_zero]
      dsimp only [R_row]
      trans ∑ b ∈ Finset.range M, (ψ (G 0 b) + ψ (G 0 (b + 1)))
      · refine Finset.sum_congr rfl fun b hb => ?_
        have hb_lt : b < M := Finset.mem_range.mp hb
        exact hψ_uv (hG0b_uv (le_of_lt hb_lt)) (hG0b_uv (Nat.succ_le_of_lt hb_lt))
      · rw [hTeleZ2 M (fun b => ψ (G 0 b)), hG00, hG0M]
        simp [ψ, huv]

    have hSquareFour : ∀ {a b : ℕ}, a < M → b < M →
        ε (G a b) (G a (b + 1)) + ε (G (a + 1) b) (G (a + 1) (b + 1)) =
          ε (G a b) (G (a + 1) b) + ε (G a (b + 1)) (G (a + 1) (b + 1)) := by
      intro a b ha hb
      have ha_le : a ≤ M := le_of_lt ha
      have hb_le : b ≤ M := le_of_lt hb
      let p₀₀ : ↥Q := ⟨conePt a b, hConeMemQ ha_le hb_le⟩
      rcases Set.mem_iUnion₂.mp (hg_inv_mem p₀₀) with ⟨s_sq, hs_sq, hws_sq⟩
      have hCornerMem : ∀ {da db : ℕ}, da ≤ 1 → db ≤ 1 → G (a + da) (b + db) ∈ s_sq := by
        intro da db hda hdb
        have hada : a + da ≤ M := by omega
        have hbdb : b + db ≤ M := by omega
        let p₁₁ : ↥Q := ⟨conePt (a + da) (b + db), hConeMemQ hada hbdb⟩
        have hDiff : conePt a b - conePt (a + da) (b + db) =
            (-((da : ℝ) / (M : ℝ))) • (pos v₀ - edgePt b) +
            (-(1 - ((a + da : ℕ) : ℝ) / (M : ℝ)) * ((db : ℝ) / (M : ℝ))) •
              (pos v - pos u) := by
          ext <;>
            (dsimp only [conePt, edgePt]
             simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst,
               Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]
             push_cast
             ring)
        have hda_le : (da : ℝ) / (M : ℝ) ≤ 1 / (M : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hda) (le_of_lt hM_pos)
        have hdb_le : (db : ℝ) / (M : ℝ) ≤ 1 / (M : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hdb) (le_of_lt hM_pos)
        have hda_nn : 0 ≤ (da : ℝ) / (M : ℝ) := div_nonneg (Nat.cast_nonneg _) (le_of_lt hM_pos)
        have hdb_nn : 0 ≤ (db : ℝ) / (M : ℝ) := div_nonneg (Nat.cast_nonneg _) (le_of_lt hM_pos)
        have h1a_nn : 0 ≤ 1 - ((a + da : ℕ) : ℝ) / (M : ℝ) := by
          have := (div_le_one hM_pos).mpr (Nat.cast_le.mpr hada); linarith
        have h1a_le1 : 1 - ((a + da : ℕ) : ℝ) / (M : ℝ) ≤ 1 := by
          have : 0 ≤ ((a + da : ℕ) : ℝ) / (M : ℝ) :=
            div_nonneg (Nat.cast_nonneg _) (le_of_lt hM_pos)
          linarith
        have hv0_mb : ‖pos v₀ - edgePt b‖ ≤ 2 * B := by
          calc ‖pos v₀ - edgePt b‖ ≤ ‖pos v₀‖ + ‖edgePt b‖ := norm_sub_le _ _
            _ ≤ B + B := add_le_add (hPosNorm v₀) (hEdgeNorm hb_le)
            _ = 2 * B := by ring
        have hvu_norm : ‖pos v - pos u‖ ≤ 2 * B := by
          calc ‖pos v - pos u‖ ≤ ‖pos v‖ + ‖pos u‖ := norm_sub_le _ _
            _ ≤ B + B := add_le_add (hPosNorm v) (hPosNorm u)
            _ = 2 * B := by ring
        have hDistLt : dist p₀₀ p₁₁ < η := by
          rw [Subtype.dist_eq, dist_eq_norm]
          change ‖conePt a b - conePt (a + da) (b + db)‖ < η
          rw [hDiff]
          have ht₁ : ‖(-((da : ℝ) / (M : ℝ))) • (pos v₀ - edgePt b)‖ ≤ 2 * B / (M : ℝ) := by
            rw [norm_smul, norm_neg, Real.norm_of_nonneg hda_nn]
            calc ((da : ℝ) / (M : ℝ)) * ‖pos v₀ - edgePt b‖
                ≤ (1 / (M : ℝ)) * (2 * B) :=
                  mul_le_mul hda_le hv0_mb (norm_nonneg _) (by positivity)
              _ = 2 * B / (M : ℝ) := by ring
          have ht₂ : ‖(-(1 - ((a + da : ℕ) : ℝ) / (M : ℝ)) * ((db : ℝ) / (M : ℝ))) •
              (pos v - pos u)‖ ≤ 2 * B / (M : ℝ) := by
            rw [norm_smul, show -(1 - ((a + da : ℕ) : ℝ) / (M : ℝ)) * ((db : ℝ) / (M : ℝ)) =
                -((1 - ((a + da : ℕ) : ℝ) / (M : ℝ)) * ((db : ℝ) / (M : ℝ))) by ring,
              norm_neg, Real.norm_of_nonneg (mul_nonneg h1a_nn hdb_nn)]
            have hcoef : (1 - ((a + da : ℕ) : ℝ) / (M : ℝ)) * ((db : ℝ) / (M : ℝ)) ≤
                1 / (M : ℝ) := by
              calc (1 - ((a + da : ℕ) : ℝ) / (M : ℝ)) * ((db : ℝ) / (M : ℝ))
                  ≤ 1 * (1 / (M : ℝ)) := mul_le_mul h1a_le1 hdb_le hdb_nn zero_le_one
                _ = 1 / (M : ℝ) := one_mul _
            calc ((1 - ((a + da : ℕ) : ℝ) / (M : ℝ)) * ((db : ℝ) / (M : ℝ))) * ‖pos v - pos u‖
                ≤ (1 / (M : ℝ)) * (2 * B) :=
                  mul_le_mul hcoef hvu_norm (norm_nonneg _) (by positivity)
              _ = 2 * B / (M : ℝ) := by ring
          calc ‖(-((da : ℝ) / (M : ℝ))) • (pos v₀ - edgePt b) +
                (-(1 - ((a + da : ℕ) : ℝ) / (M : ℝ)) * ((db : ℝ) / (M : ℝ))) •
                  (pos v - pos u)‖
              ≤ 2 * B / (M : ℝ) + 2 * B / (M : ℝ) :=
                le_trans (norm_add_le _ _) (add_le_add ht₁ ht₂)
            _ = 4 * B / (M : ℝ) := by ring
            _ < η := hMesh_lt
        have hUC_step : dist (g_inv p₀₀) (g_inv p₁₁) < δ_n := hη_uc hDistLt
        let c := G (a + da) (b + db)
        have hc_eq : c = pickHeavy (g_inv p₁₁) := by
          dsimp only [c, G, p₁₁]
          rw [dif_pos ⟨hada, hbdb⟩]
        have hc_heavy : 2 * δ_n ≤ g_inv p₁₁ c := by
          rw [show 2 * δ_n = 1 / (n : ℝ) by dsimp only [δ_n]; ring, hc_eq]
          exact hHeavy_le _ (hg_inv_mem p₁₁)
        have hc_coord : |g_inv p₀₀ c - g_inv p₁₁ c| < δ_n :=
          lt_of_le_of_lt (dist_le_pi_dist (g_inv p₀₀) (g_inv p₁₁) c) hUC_step
        have hc_pos : 0 < g_inv p₀₀ c := by
          have := (abs_sub_lt_iff.mp hc_coord).2
          linarith
        by_contra hc_not
        have hc_zero : g_inv p₀₀ c = 0 := hws_sq.2.2 c hc_not
        linarith
      exact hε_four s_sq hs_sq
        (G a b) (by simpa using hCornerMem (Nat.zero_le 1) (Nat.zero_le 1))
        (G (a + 1) b) (by simpa using hCornerMem le_rfl (Nat.zero_le 1))
        (G a (b + 1)) (by simpa using hCornerMem (Nat.zero_le 1) le_rfl)
        (G (a + 1) (b + 1)) (by simpa using hCornerMem le_rfl le_rfl)

    have hRowStep : ∀ a ∈ Finset.range M,
        R_row a + R_row (a + 1) =
          ε (W_ray u a) (W_ray u (a + 1)) + ε (W_ray v a) (W_ray v (a + 1)) := by
      intro a ha_mem
      have ha_lt : a < M := Finset.mem_range.mp ha_mem
      dsimp only [R_row]
      rw [← Finset.sum_add_distrib]
      trans ∑ b ∈ Finset.range M,
          (ε (G a b) (G (a + 1) b) + ε (G a (b + 1)) (G (a + 1) (b + 1)))
      · exact Finset.sum_congr rfl fun b hb => hSquareFour ha_lt (Finset.mem_range.mp hb)
      · rw [hTeleZ2 M (fun b => ε (G a b) (G (a + 1) b)),
          hCol0 (le_of_lt ha_lt), hCol0 (Nat.succ_le_of_lt ha_lt),
          hColM (le_of_lt ha_lt), hColM (Nat.succ_le_of_lt ha_lt)]

    have hColSum : ∑ a ∈ Finset.range M, (R_row a + R_row (a + 1)) =
        f ⟨u, hu⟩ + f ⟨v, hv⟩ := by
      rw [Finset.sum_congr rfl hRowStep, Finset.sum_add_distrib]
    rw [hTeleZ2 M R_row, hR0_eq, hRM_eq0, add_zero] at hColSum
    exact hColSum.symm

  
  
  
  let det2 : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun a b => a.1 * b.2 - a.2 * b.1

  have hTriDetNe0 : ∀ {s : Finset (Fin n)} {u v w : Fin n},
      s ∈ T_Q → u ∈ s → v ∈ s → w ∈ s → u ≠ v → v ≠ w → u ≠ w →
      det2 (pos v - pos u) (pos w - pos u) ≠ 0 := by
    intro s u v w hs hu hv hw huv hvw huw hdet
    have hu_V : u ∈ V_Q := Finset.mem_biUnion.mpr ⟨s, hs, hu⟩
    have hv_V : v ∈ V_Q := Finset.mem_biUnion.mpr ⟨s, hs, hv⟩
    let x₁ : ℝ := (pos v).1 - (pos u).1
    let y₁ : ℝ := (pos v).2 - (pos u).2
    let x₂ : ℝ := (pos w).1 - (pos u).1
    let y₂ : ℝ := (pos w).2 - (pos u).2
    have hdet' : x₁ * y₂ - y₁ * x₂ = 0 := hdet
    have hKerVec : ∃ c₁ c₂ : ℝ, c₂ ≠ 0 ∧ c₁ * x₁ + c₂ * x₂ = 0 ∧ c₁ * y₁ + c₂ * y₂ = 0 := by
      by_cases hx₁ : x₁ = 0
      · have hy₁ : y₁ ≠ 0 := by
          intro hy₁
          apply huv
          apply hPosInj hu_V hv_V
          ext <;> [linarith [hx₁]; linarith [hy₁]]
        have hx₂ : x₂ = 0 := by
          have : -y₁ * x₂ = 0 := by
            have hd := hdet'
            rw [hx₁, zero_mul, zero_sub, neg_eq_zero] at hd
            rcases mul_eq_zero.mp hd with hy0 | hx0
            · exact False.elim (hy₁ hy0)
            · simp [hx0]
          rcases mul_eq_zero.mp this with hny | hx₂
          · exact False.elim (hy₁ (by linarith))
          · exact hx₂
        exact ⟨-y₂, y₁, hy₁, by simp [hx₁, hx₂], by ring⟩
      · exact ⟨-x₂, x₁, hx₁, by ring, by linarith [hdet']⟩
    rcases hKerVec with ⟨c₁, c₂, hc₂_ne, hkx, hky⟩
    let c₀ : ℝ := -(c₁ + c₂)
    let S_c : ℝ := |c₀| + |c₁| + |c₂|
    have hc₂_pos : 0 < |c₂| := abs_pos.mpr hc₂_ne
    have hSc_pos : 0 < S_c := by
      have := abs_nonneg c₀; have := abs_nonneg c₁
      dsimp only [S_c]; linarith
    let η_c : ℝ := 1 / (6 * S_c)
    have hηc_pos : 0 < η_c := by positivity
    have hBound : ∀ {c : ℝ}, |c| ≤ S_c → 0 ≤ 1 / 3 + η_c * c := by
      intro c hc
      have h1 : |η_c * c| ≤ 1 / 6 := by
        rw [abs_mul, abs_of_pos hηc_pos]
        calc η_c * |c| ≤ η_c * S_c := mul_le_mul_of_nonneg_left hc (le_of_lt hηc_pos)
          _ = 1 / 6 := by dsimp only [η_c]; field_simp [ne_of_gt hSc_pos]
      linarith [(abs_le.mp h1).1]
    let z₀ : Fin n → ℝ :=
      (1 / 3 : ℝ) • Pi.single u 1 + (1 / 3 : ℝ) • Pi.single v 1 + (1 / 3 : ℝ) • Pi.single w 1
    let z₁ : Fin n → ℝ :=
      (1 / 3 + η_c * c₀) • Pi.single u 1 +
      (1 / 3 + η_c * c₁) • Pi.single v 1 +
      (1 / 3 + η_c * c₂) • Pi.single w 1
    have hz₀_K : z₀ ∈ K_carr :=
      hBary3MemK hs hu hv hw (by norm_num) (by norm_num) (by norm_num) (by ring)
    have hz₁_K : z₁ ∈ K_carr :=
      hBary3MemK hs hu hv hw
        (hBound (by dsimp [S_c]; linarith [abs_nonneg c₁, abs_nonneg c₂]))
        (hBound (by dsimp [S_c]; linarith [abs_nonneg c₀, abs_nonneg c₂]))
        (hBound (by dsimp [S_c]; linarith [abs_nonneg c₀, abs_nonneg c₁]))
        (by dsimp [c₀]; ring)
    have hgeom_eq : geom z₁ = geom z₀ := by
      dsimp only [z₁, z₀]
      simp only [hgeom_add, hgeom_smul, hgeom_single]
      ext
      · change (1 / 3 + η_c * c₀) * (pos u).1 + (1 / 3 + η_c * c₁) * (pos v).1 +
            (1 / 3 + η_c * c₂) * (pos w).1 =
            (1 / 3) * (pos u).1 + (1 / 3) * (pos v).1 + (1 / 3) * (pos w).1
        have hlin : c₀ * (pos u).1 + c₁ * (pos v).1 + c₂ * (pos w).1 = 0 := by
          calc c₀ * (pos u).1 + c₁ * (pos v).1 + c₂ * (pos w).1
              = c₁ * x₁ + c₂ * x₂ := by dsimp [c₀, x₁, x₂]; ring
            _ = 0 := hkx
        linear_combination η_c * hlin
      · change (1 / 3 + η_c * c₀) * (pos u).2 + (1 / 3 + η_c * c₁) * (pos v).2 +
            (1 / 3 + η_c * c₂) * (pos w).2 =
            (1 / 3) * (pos u).2 + (1 / 3) * (pos v).2 + (1 / 3) * (pos w).2
        have hlin : c₀ * (pos u).2 + c₁ * (pos v).2 + c₂ * (pos w).2 = 0 := by
          calc c₀ * (pos u).2 + c₁ * (pos v).2 + c₂ * (pos w).2
              = c₁ * y₁ + c₂ * y₂ := by dsimp [c₀, y₁, y₂]; ring
            _ = 0 := hky
        linear_combination η_c * hlin
    have hz_eq : z₁ = z₀ := hInj hz₁_K hz₀_K hgeom_eq
    have hw_eval := congr_fun hz_eq w
    dsimp only [z₁, z₀] at hw_eval
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_eq_of_ne huw.symm, Pi.single_eq_of_ne hvw.symm, Pi.single_eq_same] at hw_eval
    have hmul0 : η_c * c₂ = 0 := by linarith
    exact mul_ne_zero (ne_of_gt hηc_pos) hc₂_ne hmul0

  have hOppDet : ∀ {s₁ s₂ : Finset (Fin n)} {u v w₁ w₂ : Fin n},
      s₁ ∈ T_Q → s₂ ∈ T_Q → s₁ ≠ s₂ →
      u ≠ v → u ≠ w₁ → v ≠ w₁ → u ≠ w₂ → v ≠ w₂ →
      s₁ = {u, v, w₁} → s₂ = {u, v, w₂} →
      det2 (pos v - pos u) (pos w₁ - pos u) *
        det2 (pos v - pos u) (pos w₂ - pos u) < 0 := by
    intro s₁ s₂ u v w₁ w₂ hs₁ hs₂ hs₁₂ huv huw₁ hvw₁ huw₂ hvw₂ hs₁_eq hs₂_eq
    have hw₁₂ : w₁ ≠ w₂ := fun h => hs₁₂ (by rw [hs₁_eq, hs₂_eq, h])
    let D₁ : ℝ := det2 (pos v - pos u) (pos w₁ - pos u)
    let D₂ : ℝ := det2 (pos v - pos u) (pos w₂ - pos u)
    have hD₁_ne : D₁ ≠ 0 :=
      hTriDetNe0 hs₁ (by simp [hs₁_eq]) (by simp [hs₁_eq]) (by simp [hs₁_eq]) huv hvw₁ huw₁
    have hD₂_ne : D₂ ≠ 0 :=
      hTriDetNe0 hs₂ (by simp [hs₂_eq]) (by simp [hs₂_eq]) (by simp [hs₂_eq]) huv hvw₂ huw₂
    by_contra hNotNeg
    have hD12_pos : 0 < D₁ * D₂ :=
      lt_of_le_of_ne (not_lt.mp hNotNeg) (Ne.symm (mul_ne_zero hD₁_ne hD₂_ne))
    let dx : ℝ := (pos v).1 - (pos u).1
    let dy : ℝ := (pos v).2 - (pos u).2
    let R2 : ℝ := dx ^ 2 + dy ^ 2
    have hR2_pos : 0 < R2 := by
      have hu_V : u ∈ V_Q := Finset.mem_biUnion.mpr ⟨s₁, hs₁, by simp [hs₁_eq]⟩
      have hv_V : v ∈ V_Q := Finset.mem_biUnion.mpr ⟨s₁, hs₁, by simp [hs₁_eq]⟩
      have hne_pos : pos v ≠ pos u := fun h => huv (hPosInj hv_V hu_V h).symm
      by_cases hdx : dx = 0
      · have hdy : dy ≠ 0 := fun hdy => hne_pos (by ext <;> [linarith [hdx]; linarith [hdy]])
        have : 0 < dy ^ 2 := sq_pos_of_ne_zero hdy
        dsimp only [R2]; linarith [sq_nonneg dx]
      · have : 0 < dx ^ 2 := sq_pos_of_ne_zero hdx
        dsimp only [R2]; linarith [sq_nonneg dy]
    let nx : ℝ := -D₁ * dy
    let ny : ℝ := D₁ * dx
    let dx₁ : ℝ := (pos w₁).1 - (pos u).1
    let dy₁ : ℝ := (pos w₁).2 - (pos u).2
    let dx₂ : ℝ := (pos w₂).1 - (pos u).1
    let dy₂ : ℝ := (pos w₂).2 - (pos u).2
    let lam₁ : ℝ := (nx * dy₁ - ny * dx₁) / D₁
    let gam₁ : ℝ := (D₁ * R2) / D₁
    let lam₂ : ℝ := (nx * dy₂ - ny * dx₂) / D₂
    let gam₂ : ℝ := (D₁ * R2) / D₂
    have hgam₁_pos : 0 < gam₁ := by
      dsimp only [gam₁]
      rw [mul_div_cancel_left₀ R2 hD₁_ne]
      exact hR2_pos
    have hgam₂_pos : 0 < gam₂ := by
      have hEq : gam₂ = ((D₁ * D₂) * R2) / (D₂ ^ 2) := by
        dsimp only [gam₂]; field_simp [hD₂_ne]
      rw [hEq]
      exact div_pos (mul_pos hD12_pos hR2_pos) (sq_pos_of_ne_zero hD₂_ne)
    have hCramer : ∀ (dxk dyk Dk : ℝ), Dk = dx * dyk - dy * dxk → Dk ≠ 0 →
        ((nx * dyk - ny * dxk) / Dk) * dx + ((D₁ * R2) / Dk) * dxk = nx ∧
        ((nx * dyk - ny * dxk) / Dk) * dy + ((D₁ * R2) / Dk) * dyk = ny := by
      intro dxk dyk Dk hDk hDk_ne
      constructor <;> (dsimp only [nx, ny, R2]; field_simp [hDk_ne]; rw [hDk]; ring)
    have hD₁_expand : D₁ = dx * dy₁ - dy * dx₁ := rfl
    have hD₂_expand : D₂ = dx * dy₂ - dy * dx₂ := rfl
    have hCr1 : lam₁ * dx + gam₁ * dx₁ = nx ∧ lam₁ * dy + gam₁ * dy₁ = ny :=
      hCramer dx₁ dy₁ D₁ hD₁_expand hD₁_ne
    have hCr2 : lam₂ * dx + gam₂ * dx₂ = nx ∧ lam₂ * dy + gam₂ * dy₂ = ny :=
      hCramer dx₂ dy₂ D₂ hD₂_expand hD₂_ne
    obtain ⟨hCr1x, hCr1y⟩ := hCr1
    obtain ⟨hCr2x, hCr2y⟩ := hCr2
    let S_d : ℝ := 1 + |lam₁| + gam₁ + |lam₂| + gam₂
    have hSd_pos : 0 < S_d := by
      have := abs_nonneg lam₁; have := abs_nonneg lam₂
      dsimp only [S_d]; linarith
    let δ : ℝ := 1 / (4 * S_d)
    have hδ_pos : 0 < δ := by positivity
    have hδ_bound : ∀ (l g : ℝ), 0 ≤ g → |l| + g ≤ S_d →
        0 ≤ 1 / 2 - δ * l - δ * g ∧ 0 ≤ 1 / 2 + δ * l ∧ 0 ≤ δ * g := by
      intro l g hg hle
      have hprod : δ * (|l| + g) ≤ 1 / 4 := by
        calc δ * (|l| + g) ≤ δ * S_d := mul_le_mul_of_nonneg_left hle (le_of_lt hδ_pos)
          _ = 1 / 4 := by dsimp only [δ]; field_simp [ne_of_gt hSd_pos]
      have hl1 : δ * l ≤ δ * |l| := mul_le_mul_of_nonneg_left (le_abs_self l) (le_of_lt hδ_pos)
      have hl2 : -(δ * |l|) ≤ δ * l := by
        have := mul_le_mul_of_nonneg_left (neg_le_abs l) (le_of_lt hδ_pos)
        linarith
      have hdg : 0 ≤ δ * g := mul_nonneg (le_of_lt hδ_pos) hg
      exact ⟨by linarith, by linarith, hdg⟩
    obtain ⟨ha₁, hb₁, hc₁⟩ := hδ_bound lam₁ gam₁ (le_of_lt hgam₁_pos)
      (by dsimp [S_d]; linarith [abs_nonneg lam₂])
    obtain ⟨ha₂, hb₂, hc₂⟩ := hδ_bound lam₂ gam₂ (le_of_lt hgam₂_pos)
      (by dsimp [S_d]; linarith [abs_nonneg lam₁])
    let z₁ : Fin n → ℝ :=
      (1 / 2 - δ * lam₁ - δ * gam₁) • Pi.single u 1 +
      (1 / 2 + δ * lam₁) • Pi.single v 1 +
      (δ * gam₁) • Pi.single w₁ 1
    let z₂ : Fin n → ℝ :=
      (1 / 2 - δ * lam₂ - δ * gam₂) • Pi.single u 1 +
      (1 / 2 + δ * lam₂) • Pi.single v 1 +
      (δ * gam₂) • Pi.single w₂ 1
    have hz₁_K : z₁ ∈ K_carr :=
      hBary3MemK hs₁ (by simp [hs₁_eq]) (by simp [hs₁_eq]) (by simp [hs₁_eq])
        ha₁ hb₁ hc₁ (by ring)
    have hz₂_K : z₂ ∈ K_carr :=
      hBary3MemK hs₂ (by simp [hs₂_eq]) (by simp [hs₂_eq]) (by simp [hs₂_eq])
        ha₂ hb₂ hc₂ (by ring)
    have hgeom_z : geom z₁ = geom z₂ := by
      dsimp only [z₁, z₂]
      simp only [hgeom_add, hgeom_smul, hgeom_single]
      ext
      · change (1 / 2 - δ * lam₁ - δ * gam₁) * (pos u).1 +
            (1 / 2 + δ * lam₁) * (pos v).1 + (δ * gam₁) * (pos w₁).1 =
            (1 / 2 - δ * lam₂ - δ * gam₂) * (pos u).1 +
            (1 / 2 + δ * lam₂) * (pos v).1 + (δ * gam₂) * (pos w₂).1
        have hL : (1 / 2 - δ * lam₁ - δ * gam₁) * (pos u).1 +
            (1 / 2 + δ * lam₁) * (pos v).1 + (δ * gam₁) * (pos w₁).1 =
            (1 / 2) * ((pos u).1 + (pos v).1) + δ * nx := by
          calc _ = (1 / 2) * ((pos u).1 + (pos v).1) + δ * (lam₁ * dx + gam₁ * dx₁) := by
                dsimp [dx, dx₁]; ring
            _ = (1 / 2) * ((pos u).1 + (pos v).1) + δ * nx := by rw [hCr1x]
        have hR : (1 / 2 - δ * lam₂ - δ * gam₂) * (pos u).1 +
            (1 / 2 + δ * lam₂) * (pos v).1 + (δ * gam₂) * (pos w₂).1 =
            (1 / 2) * ((pos u).1 + (pos v).1) + δ * nx := by
          calc _ = (1 / 2) * ((pos u).1 + (pos v).1) + δ * (lam₂ * dx + gam₂ * dx₂) := by
                dsimp [dx, dx₂]; ring
            _ = (1 / 2) * ((pos u).1 + (pos v).1) + δ * nx := by rw [hCr2x]
        rw [hL, hR]
      · change (1 / 2 - δ * lam₁ - δ * gam₁) * (pos u).2 +
            (1 / 2 + δ * lam₁) * (pos v).2 + (δ * gam₁) * (pos w₁).2 =
            (1 / 2 - δ * lam₂ - δ * gam₂) * (pos u).2 +
            (1 / 2 + δ * lam₂) * (pos v).2 + (δ * gam₂) * (pos w₂).2
        have hL : (1 / 2 - δ * lam₁ - δ * gam₁) * (pos u).2 +
            (1 / 2 + δ * lam₁) * (pos v).2 + (δ * gam₁) * (pos w₁).2 =
            (1 / 2) * ((pos u).2 + (pos v).2) + δ * ny := by
          calc _ = (1 / 2) * ((pos u).2 + (pos v).2) + δ * (lam₁ * dy + gam₁ * dy₁) := by
                dsimp [dy, dy₁]; ring
            _ = (1 / 2) * ((pos u).2 + (pos v).2) + δ * ny := by rw [hCr1y]
        have hR : (1 / 2 - δ * lam₂ - δ * gam₂) * (pos u).2 +
            (1 / 2 + δ * lam₂) * (pos v).2 + (δ * gam₂) * (pos w₂).2 =
            (1 / 2) * ((pos u).2 + (pos v).2) + δ * ny := by
          calc _ = (1 / 2) * ((pos u).2 + (pos v).2) + δ * (lam₂ * dy + gam₂ * dy₂) := by
                dsimp [dy, dy₂]; ring
            _ = (1 / 2) * ((pos u).2 + (pos v).2) + δ * ny := by rw [hCr2y]
        rw [hL, hR]
    have hz12 : z₁ = z₂ := hInj hz₁_K hz₂_K hgeom_z
    have hw₁_eval := congr_fun hz12 w₁
    dsimp only [z₁, z₂] at hw₁_eval
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_eq_of_ne huw₁.symm, Pi.single_eq_of_ne hvw₁.symm,
      Pi.single_eq_of_ne hw₁₂, Pi.single_eq_same] at hw₁_eval
    have hpos_prod : 0 < δ * gam₁ := mul_pos hδ_pos hgam₁_pos
    linarith

  have hRange1 : LinearMap.range d1 = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro x
    rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
    intro φ hφ
    have hφ_d1 : ∀ α : ↥E_Q → ZMod 2, φ (d1 α) = 0 :=
      fun α => (Submodule.mem_dualAnnihilator φ).mp hφ (d1 α) ⟨α, rfl⟩
    let β : ↥T_Q → ZMod 2 := fun s => φ (Pi.single s 1)
    have hφ_expand : ∀ y : ↥T_Q → ZMod 2, φ y = ∑ s : ↥T_Q, y s * β s := by
      intro y
      have hy_eq : y = ∑ s : ↥T_Q, y s • Pi.single s (1 : ZMod 2) := by
        ext t
        rw [Finset.sum_apply, Finset.sum_eq_single t]
        · simp
        · intro s _ hne; simp [Pi.single_eq_of_ne hne.symm]
        · intro h; exact False.elim (h (Finset.mem_univ t))
      conv_lhs => rw [hy_eq]
      rw [map_sum]
      exact Finset.sum_congr rfl fun s _ => by rw [map_smul, smul_eq_mul]

    have hEdgeZero : ∀ e : ↥E_Q, (∑ s : ↥T_Q, if e.1 ⊆ s.1 then β s else 0) = 0 := by
      intro e
      have h0 := hφ_d1 (Pi.single e 1)
      rw [hφ_expand] at h0
      trans ∑ s : ↥T_Q, d1 (Pi.single e 1) s * β s
      · refine Finset.sum_congr rfl fun s _ => ?_
        have hd1_single : d1 (Pi.single e 1) s = if e.1 ⊆ s.1 then 1 else 0 := by
          change (∑ e' : ↥E_Q, if e'.1 ⊆ s.1 then Pi.single e (1 : ZMod 2) e' else 0) = _
          rw [Finset.sum_eq_single e]
          · simp
          · intro e' _ hne; simp [Pi.single_eq_of_ne hne]
          · intro h; exact False.elim (h (Finset.mem_univ e))
        rw [hd1_single]
        split_ifs <;> simp
      · exact h0

    by_contra hφx_ne
    have hExistsβ : ∃ s₀ : ↥T_Q, β s₀ ≠ 0 := by
      by_contra hAll0
      push_neg at hAll0
      apply hφx_ne
      rw [hφ_expand]
      exact Finset.sum_eq_zero fun s _ => by rw [hAll0 s, mul_zero]
    rcases hExistsβ with ⟨s_init, hs_init_β⟩
    let S : Finset (Finset (Fin n)) :=
      (Finset.univ.filter (fun s : ↥T_Q => β s ≠ 0)).image Subtype.val
    have hMemS : ∀ s : Finset (Fin n), s ∈ S ↔ ∃ hs : s ∈ T_Q, β ⟨s, hs⟩ ≠ 0 := by
      intro s
      simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨s', hs'⟩, hβ, rfl⟩; exact ⟨hs', hβ⟩
      · rintro ⟨hs, hβ⟩; exact ⟨⟨s, hs⟩, hβ, rfl⟩
    have hS_sub : S ⊆ T_Q := fun s hs => ((hMemS s).mp hs).1
    have hS_ne : S.Nonempty := ⟨s_init.1, (hMemS s_init.1).mpr ⟨s_init.2, hs_init_β⟩⟩
    have hPartner : ∀ s₁ ∈ S, ∀ e ∈ E_Q, e ⊆ s₁ → ∃ s₂ ∈ S, s₂ ≠ s₁ ∧ e ⊆ s₂ := by
      intro s₁ hs₁ e he he_sub
      rcases (hMemS s₁).mp hs₁ with ⟨hs₁_T, hβ₁⟩
      by_contra hNoPartner
      push_neg at hNoPartner
      have hSum := hEdgeZero ⟨e, he⟩
      rw [Finset.sum_eq_single ⟨s₁, hs₁_T⟩] at hSum
      · simp only [he_sub, ↓reduceIte] at hSum
        exact hβ₁ hSum
      · intro s _ hs_ne
        split_ifs with hes
        · by_contra hβs
          have hs_S : s.1 ∈ S := (hMemS s.1).mpr ⟨s.2, hβs⟩
          have hs_val_ne : s.1 ≠ s₁ := fun h => hs_ne (Subtype.ext h)
          exact hNoPartner s.1 hs_S hs_val_ne hes
        · rfl
      · intro h; exact False.elim (h (Finset.mem_univ _))

    let V_S : Finset (Fin n) := S.biUnion id
    have hVS_sub : V_S ⊆ V_Q := fun v hv => by
      rcases Finset.mem_biUnion.mp hv with ⟨s, hs, hvs⟩
      exact Finset.mem_biUnion.mpr ⟨s, hS_sub hs, hvs⟩
    have hVS_ne : V_S.Nonempty := by
      rcases hS_ne with ⟨s, hs⟩
      obtain ⟨v, hv⟩ : s.Nonempty := Finset.card_pos.mp (by linarith [hCard3 s (hS_sub hs)])
      exact ⟨v, Finset.mem_biUnion.mpr ⟨s, hs, hv⟩⟩

    let slopeTerm : Fin n → Fin n → ℝ :=
      fun u v => |(pos u).1 - (pos v).1| / |(pos u).2 - (pos v).2|
    let M_slope : ℝ := 1 + ∑ u ∈ V_S, ∑ v ∈ V_S, slopeTerm u v
    have hTerm_nn : ∀ u v : Fin n, 0 ≤ slopeTerm u v :=
      fun u v => div_nonneg (abs_nonneg _) (abs_nonneg _)
    have hMslope_pos : 0 < M_slope := by
      have : (0 : ℝ) ≤ ∑ u ∈ V_S, ∑ v ∈ V_S, slopeTerm u v :=
        Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => hTerm_nn u v
      dsimp only [M_slope]; linarith
    let ℓ : (ℝ × ℝ) → ℝ := fun p => p.1 + M_slope * p.2
    have hℓ_inj : ∀ {u v : Fin n}, u ∈ V_S → v ∈ V_S → ℓ (pos u) = ℓ (pos v) → u = v := by
      intro u v hu hv hEq
      by_cases hdy : (pos u).2 = (pos v).2
      · have hdx : (pos u).1 = (pos v).1 := by
          dsimp only [ℓ] at hEq
          rw [hdy] at hEq
          linarith
        exact hPosInj (hVS_sub hu) (hVS_sub hv) (Prod.ext hdx hdy)
      · exfalso
        have hdy_ne : (pos u).2 - (pos v).2 ≠ 0 := sub_ne_zero.mpr hdy
        have hdy_pos : 0 < |(pos u).2 - (pos v).2| := abs_pos.mpr hdy_ne
        have hdx_eq : (pos u).1 - (pos v).1 = -M_slope * ((pos u).2 - (pos v).2) := by
          dsimp [ℓ] at hEq; linarith
        have habs_eq : |(pos u).1 - (pos v).1| = M_slope * |(pos u).2 - (pos v).2| := by
          rw [hdx_eq, abs_mul, abs_neg, abs_of_pos hMslope_pos]
        have hTerm_eq : slopeTerm u v = M_slope := by
          dsimp only [slopeTerm]
          rw [habs_eq, mul_div_cancel_right₀ M_slope (ne_of_gt hdy_pos)]
        have hle1 : slopeTerm u v ≤ ∑ w ∈ V_S, slopeTerm u w :=
          Finset.single_le_sum (fun w _ => hTerm_nn u w) hv
        have hle2 : ∑ w ∈ V_S, slopeTerm u w ≤ ∑ x ∈ V_S, ∑ w ∈ V_S, slopeTerm x w :=
          Finset.single_le_sum (fun x _ => Finset.sum_nonneg fun w _ => hTerm_nn x w) hu
        dsimp only [M_slope] at hTerm_eq
        linarith

    obtain ⟨v_max, hv_max_VS, hv_max_le⟩ := V_S.exists_max_image (fun v => ℓ (pos v)) hVS_ne
    let a_sl : Fin n → ℝ := fun u => ℓ (pos v_max) - ℓ (pos u)
    let b_sl : Fin n → ℝ :=
      fun u => -M_slope * ((pos u).1 - (pos v_max).1) + ((pos u).2 - (pos v_max).2)
    let σ_sl : Fin n → ℝ := fun u => b_sl u / a_sl u
    have ha_pos : ∀ {u : Fin n}, u ∈ V_S → u ≠ v_max → 0 < a_sl u := by
      intro u hu hne
      have hle : ℓ (pos u) ≤ ℓ (pos v_max) := hv_max_le u hu
      have hne_l : ℓ (pos u) ≠ ℓ (pos v_max) := fun h => hne (hℓ_inj hu hv_max_VS h)
      have hlt : ℓ (pos u) < ℓ (pos v_max) := lt_of_le_of_ne hle hne_l
      dsimp only [a_sl]; linarith

    have hSlopeId : ∀ {u w : Fin n}, a_sl u ≠ 0 → a_sl w ≠ 0 →
        a_sl u * a_sl w * (σ_sl u - σ_sl w) =
          (1 + M_slope ^ 2) * det2 (pos u - pos v_max) (pos w - pos v_max) := by
      intro u w hau haw
      dsimp only [σ_sl]
      rw [div_sub_div _ _ hau haw, mul_div_cancel₀ _ (mul_ne_zero hau haw)]
      dsimp only [a_sl, b_sl, ℓ, det2, Prod.fst_sub, Prod.snd_sub]
      ring

    let N_S : Finset (Fin n) :=
      (S.filter (fun s => v_max ∈ s)).biUnion (fun s => s.erase v_max)
    have hNS_ne : N_S.Nonempty := by
      rcases Finset.mem_biUnion.mp hv_max_VS with ⟨s_v, hs_v, hvm_s⟩
      dsimp only [id] at hvm_s
      have hc2 : (s_v.erase v_max).card = 2 := by
        rw [Finset.card_erase_of_mem hvm_s, hCard3 s_v (hS_sub hs_v)]
      obtain ⟨u₀, hu₀⟩ : (s_v.erase v_max).Nonempty := Finset.card_pos.mp (by omega)
      exact ⟨u₀, Finset.mem_biUnion.mpr ⟨s_v, Finset.mem_filter.mpr ⟨hs_v, hvm_s⟩, hu₀⟩⟩
    have hNS_spec : ∀ {u : Fin n}, u ∈ N_S → u ∈ V_S ∧ u ≠ v_max := by
      intro u hu
      rcases Finset.mem_biUnion.mp hu with ⟨s, hs_filt, hu_er⟩
      exact ⟨Finset.mem_biUnion.mpr ⟨s, (Finset.mem_filter.mp hs_filt).1,
        Finset.mem_of_mem_erase hu_er⟩, (Finset.mem_erase.mp hu_er).1⟩

    obtain ⟨u_max, hu_max_NS, hu_max_le⟩ := N_S.exists_max_image σ_sl hNS_ne
    rcases Finset.mem_biUnion.mp hu_max_NS with ⟨s₁, hs₁_filt, hu_max_er1⟩
    have hs₁_S : s₁ ∈ S := (Finset.mem_filter.mp hs₁_filt).1
    have hvm_s₁ : v_max ∈ s₁ := (Finset.mem_filter.mp hs₁_filt).2
    have hum_ne_vm : u_max ≠ v_max := (Finset.mem_erase.mp hu_max_er1).1
    have hum_s₁ : u_max ∈ s₁ := (Finset.mem_erase.mp hu_max_er1).2

    have hThirdVert : ∀ {s : Finset (Fin n)}, s ∈ S → v_max ∈ s → u_max ∈ s →
        ∃ w ∈ N_S, v_max ≠ w ∧ u_max ≠ w ∧ s = {v_max, u_max, w} := by
      intro s hs hvm_s hum_s
      have hum_er : u_max ∈ s.erase v_max := Finset.mem_erase.mpr ⟨hum_ne_vm, hum_s⟩
      have hc1 : ((s.erase v_max).erase u_max).card = 1 := by
        rw [Finset.card_erase_of_mem hum_er, Finset.card_erase_of_mem hvm_s,
          hCard3 s (hS_sub hs)]
      rcases Finset.card_eq_one.mp hc1 with ⟨w, hw_eq⟩
      have hw_mem2 : w ∈ (s.erase v_max).erase u_max := by rw [hw_eq]; simp
      have hw_ne_um : w ≠ u_max := (Finset.mem_erase.mp hw_mem2).1
      have hw_mem1 : w ∈ s.erase v_max := (Finset.mem_erase.mp hw_mem2).2
      have hw_ne_vm : w ≠ v_max := (Finset.mem_erase.mp hw_mem1).1
      have hw_NS : w ∈ N_S :=
        Finset.mem_biUnion.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, hvm_s⟩, hw_mem1⟩
      refine ⟨w, hw_NS, hw_ne_vm.symm, hw_ne_um.symm, ?_⟩
      ext z
      constructor
      · intro hz
        by_cases hzv : z = v_max
        · simp [hzv]
        · by_cases hzu : z = u_max
          · simp [hzu]
          · have hz2 : z ∈ (s.erase v_max).erase u_max :=
              Finset.mem_erase.mpr ⟨hzu, Finset.mem_erase.mpr ⟨hzv, hz⟩⟩
            rw [hw_eq] at hz2
            simp [Finset.mem_singleton.mp hz2]
      · intro hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hvm_s
        · rcases Finset.mem_insert.mp hz' with rfl | hz''
          · exact hum_s
          · rw [Finset.mem_singleton.mp hz'']
            exact (Finset.mem_erase.mp hw_mem1).2

    obtain ⟨w₁, hw₁_NS, hvm_ne_w₁, hum_ne_w₁, hs₁_eq⟩ := hThirdVert hs₁_S hvm_s₁ hum_s₁
    have ha_um : 0 < a_sl u_max := ha_pos (hNS_spec hu_max_NS).1 (hNS_spec hu_max_NS).2
    have ha_w₁ : 0 < a_sl w₁ := ha_pos (hNS_spec hw₁_NS).1 (hNS_spec hw₁_NS).2
    let D₁ : ℝ := det2 (pos u_max - pos v_max) (pos w₁ - pos v_max)
    have hD₁_ne : D₁ ≠ 0 :=
      hTriDetNe0 (hS_sub hs₁_S) (by simp [hs₁_eq]) (by simp [hs₁_eq]) (by simp [hs₁_eq])
        hum_ne_vm.symm hum_ne_w₁ hvm_ne_w₁
    have hD₁_pos : 0 < D₁ := by
      have hle_σ : 0 ≤ σ_sl u_max - σ_sl w₁ := sub_nonneg.mpr (hu_max_le w₁ hw₁_NS)
      have hprod_nn : 0 ≤ a_sl u_max * a_sl w₁ * (σ_sl u_max - σ_sl w₁) :=
        mul_nonneg (mul_nonneg (le_of_lt ha_um) (le_of_lt ha_w₁)) hle_σ
      rw [hSlopeId (ne_of_gt ha_um) (ne_of_gt ha_w₁)] at hprod_nn
      have h1M_pos : 0 < 1 + M_slope ^ 2 := by positivity
      have hD₁_nn : 0 ≤ D₁ := nonneg_of_mul_nonneg_right hprod_nn h1M_pos
      exact lt_of_le_of_ne hD₁_nn (Ne.symm hD₁_ne)

    have he_max_EQ : ({v_max, u_max} : Finset (Fin n)) ∈ E_Q :=
      hPairMemEQ (hS_sub hs₁_S) hvm_s₁ hum_s₁ hum_ne_vm.symm
    have he_max_sub : ({v_max, u_max} : Finset (Fin n)) ⊆ s₁ := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hvm_s₁
      · rw [Finset.mem_singleton.mp hz']; exact hum_s₁
    obtain ⟨s₂, hs₂_S, hs₂_ne_s₁, he_sub_s₂⟩ :=
      hPartner s₁ hs₁_S {v_max, u_max} he_max_EQ he_max_sub
    obtain ⟨w₂, hw₂_NS, hvm_ne_w₂, hum_ne_w₂, hs₂_eq⟩ :=
      hThirdVert hs₂_S (he_sub_s₂ (by simp)) (he_sub_s₂ (by simp))
    let D₂ : ℝ := det2 (pos u_max - pos v_max) (pos w₂ - pos v_max)
    have hOpp : D₁ * D₂ < 0 :=
      hOppDet (hS_sub hs₁_S) (hS_sub hs₂_S) hs₂_ne_s₁.symm
        hum_ne_vm.symm hvm_ne_w₁ hum_ne_w₁ hvm_ne_w₂ hum_ne_w₂ hs₁_eq hs₂_eq
    have hD₂_neg : D₂ < 0 := by nlinarith
    have ha_w₂ : 0 < a_sl w₂ := ha_pos (hNS_spec hw₂_NS).1 (hNS_spec hw₂_NS).2
    have hle_σ₂ : 0 ≤ σ_sl u_max - σ_sl w₂ := sub_nonneg.mpr (hu_max_le w₂ hw₂_NS)
    have hprod_nn₂ : 0 ≤ a_sl u_max * a_sl w₂ * (σ_sl u_max - σ_sl w₂) :=
      mul_nonneg (mul_nonneg (le_of_lt ha_um) (le_of_lt ha_w₂)) hle_σ₂
    rw [hSlopeId (ne_of_gt ha_um) (ne_of_gt ha_w₂)] at hprod_nn₂
    have h1M_pos : 0 < 1 + M_slope ^ 2 := by positivity
    have hprod_neg₂ : (1 + M_slope ^ 2) * D₂ < 0 := mul_neg_of_pos_of_neg h1M_pos hD₂_neg
    linarith

  
  
  
  have hKer1_eq : LinearMap.ker d1 = LinearMap.range d0 :=
    le_antisymm hKer1_le_Range0 hRange0_le_Ker1

  have hRN0 := LinearMap.finrank_range_add_finrank_ker d0
  rw [hDim_ker0, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hRN0

  have hRN1 := LinearMap.finrank_range_add_finrank_ker d1
  rw [hRange1, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
    Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hKer1_eq] at hRN1

  omega


theorem ssbc_surf2_refinement_euler_eq : SSBCConvexSimpEulerOneProp →
    ∀ (S' S : PBTCCombSurf2)
      (Ψ : (Fin S'.n → ℝ) →ₗ[ℝ] (Fin S.n → ℝ)),
      IsPBTCClosedOrientSurf2 S' →
      IsPBTCClosedOrientSurf2 S →
      Set.InjOn Ψ S'.carrier →
      Ψ '' S'.carrier = S.carrier →
      (∀ f' ∈ S'.tris, ∃ f ∈ S.tris,
        Ψ '' zhSimplexCarrier S'.n (pbtcTriFinset f') ⊆
          zhSimplexCarrier S.n (pbtcTriFinset f)) →
      pecsSurfEuler S' = pecsSurfEuler S :=
by
  classical
  intro hConvEuler S' S Ψ hOri' hOri hInj hCarr hTri
  rcases hOri' with ⟨_hNe', hNodup', hCard3', hVertCov', _hEdge2', _hDir', _hLk'⟩
  rcases hOri with ⟨_hNe, hNodup, hCard3, hVertCov, hEdge2, _hDir, _hLk⟩

  let L_all : List (Finset (Fin S.n)) := S.tris.map pbtcTriFinset
  let L_all' : List (Finset (Fin S'.n)) := S'.tris.map pbtcTriFinset
  let F : Finset (Finset (Fin S.n)) := L_all.toFinset
  let F' : Finset (Finset (Fin S'.n)) := L_all'.toFinset

  let refVerts : Finset (Fin S.n) → Finset (Fin S'.n) :=
    fun s => Finset.univ.filter (fun u' => Ψ (Pi.single u' (1 : ℝ)) ∈ zhSimplexCarrier S.n s)
  let refSimps : Finset (Finset (Fin S'.n)) → Finset (Fin S.n) → Finset (Finset (Fin S'.n)) :=
    fun K' s => K'.filter (fun σ' => Ψ '' zhSimplexCarrier S'.n σ' ⊆ zhSimplexCarrier S.n s)

  have hF_card : F.card = S.tris.length := by
    dsimp only [F, L_all]
    rw [List.toFinset_card_of_nodup hNodup, List.length_map]

  have hF'_card : F'.card = S'.tris.length := by
    dsimp only [F', L_all']
    rw [List.toFinset_card_of_nodup hNodup', List.length_map]

  have hF_card3 : ∀ c ∈ F, c.card = 3 := by
    intro c hc
    rcases List.mem_map.mp (List.mem_toFinset.mp hc) with ⟨f, hf, rfl⟩
    exact hCard3 f hf

  have hF'_card3 : ∀ c' ∈ F', c'.card = 3 := by
    intro c' hc'
    rcases List.mem_map.mp (List.mem_toFinset.mp hc') with ⟨f', hf', rfl⟩
    exact hCard3' f' hf'

  have hEdgeIff : ∀ e : Finset (Fin S.n), e ∈ S.edgeSet ↔ (e.card = 2 ∧ ∃ c ∈ F, e ⊆ c) := by
    intro e
    simp only [PBTCCombSurf2.edgeSet, Finset.mem_filter, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, List.length_pos_iff_exists_mem, List.mem_filter,
      decide_eq_true_eq, F, L_all, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨hc2, f, hf, hsub⟩
      exact ⟨hc2, pbtcTriFinset f, ⟨f, hf, rfl⟩, hsub⟩
    · rintro ⟨hc2, _, ⟨f, hf, rfl⟩, hsub⟩
      exact ⟨hc2, f, hf, hsub⟩

  have hEdgeIff' : ∀ e' : Finset (Fin S'.n), e' ∈ S'.edgeSet ↔ (e'.card = 2 ∧ ∃ c' ∈ F', e' ⊆ c') := by
    intro e'
    simp only [PBTCCombSurf2.edgeSet, Finset.mem_filter, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, List.length_pos_iff_exists_mem, List.mem_filter,
      decide_eq_true_eq, F', L_all', List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨hc2, f', hf', hsub⟩
      exact ⟨hc2, pbtcTriFinset f', ⟨f', hf', rfl⟩, hsub⟩
    · rintro ⟨hc2, _, ⟨f', hf', rfl⟩, hsub⟩
      exact ⟨hc2, f', hf', hsub⟩

  have hEdgeMult2 : ∀ e ∈ S.edgeSet, (F.filter (fun c => e ⊆ c)).card = 2 := by
    intro e he
    have hSetEq : F.filter (fun c => e ⊆ c) =
        (L_all.filter (fun c => decide (e ⊆ c))).toFinset := by
      ext c
      simp [F, List.mem_toFinset]
    rw [hSetEq, List.toFinset_card_of_nodup (hNodup.filter _), List.filter_map, List.length_map]
    exact hEdge2 e he

  have hDegEq : ∀ v₀ : Fin S.n,
      (S.edgeSet.filter (fun e => v₀ ∈ e)).card = (F.filter (fun c => v₀ ∈ c)).card := by
    intro v₀
    let E_v : Finset (Finset (Fin S.n)) := S.edgeSet.filter (fun e => v₀ ∈ e)
    let F_v : Finset (Finset (Fin S.n)) := F.filter (fun c => v₀ ∈ c)
    change E_v.card = F_v.card
    have hRow : (∑ e ∈ E_v, ∑ c ∈ F_v, if e ⊆ c then (1 : ℕ) else 0) = E_v.card * 2 := by
      trans ∑ _e ∈ E_v, 2
      · refine Finset.sum_congr rfl fun e he => ?_
        rcases Finset.mem_filter.mp he with ⟨he_S, hv₀_e⟩
        rw [← Finset.card_filter]
        have hFiltEq : F_v.filter (fun c => e ⊆ c) = F.filter (fun c => e ⊆ c) := by
          ext c
          simp only [F_v, Finset.mem_filter]
          exact ⟨fun ⟨⟨hcF, _⟩, hec⟩ => ⟨hcF, hec⟩,
            fun ⟨hcF, hec⟩ => ⟨⟨hcF, hec hv₀_e⟩, hec⟩⟩
        rw [hFiltEq]
        exact hEdgeMult2 e he_S
      · simp
    have hCol : (∑ c ∈ F_v, ∑ e ∈ E_v, if e ⊆ c then (1 : ℕ) else 0) = F_v.card * 2 := by
      trans ∑ _c ∈ F_v, 2
      · refine Finset.sum_congr rfl fun c hc => ?_
        rcases Finset.mem_filter.mp hc with ⟨hc_F, hv₀_c⟩
        rw [← Finset.card_filter]
        have hCardEr : (c.erase v₀).card = 2 := by
          rw [Finset.card_erase_of_mem hv₀_c, hF_card3 c hc_F]
        obtain ⟨x, y, hxy, hErase⟩ := Finset.card_eq_two.mp hCardEr
        have hx_er : x ∈ c.erase v₀ := by rw [hErase]; simp
        have hy_er : y ∈ c.erase v₀ := by rw [hErase]; simp
        rcases Finset.mem_erase.mp hx_er with ⟨hxv, hxc⟩
        rcases Finset.mem_erase.mp hy_er with ⟨hyv, hyc⟩
        let e₁ : Finset (Fin S.n) := {v₀, x}
        let e₂ : Finset (Fin S.n) := {v₀, y}
        have he₁_S : e₁ ∈ S.edgeSet := (hEdgeIff e₁).mpr ⟨Finset.card_pair hxv.symm, c, hc_F,
          Finset.insert_subset_iff.mpr ⟨hv₀_c, Finset.singleton_subset_iff.mpr hxc⟩⟩
        have he₂_S : e₂ ∈ S.edgeSet := (hEdgeIff e₂).mpr ⟨Finset.card_pair hyv.symm, c, hc_F,
          Finset.insert_subset_iff.mpr ⟨hv₀_c, Finset.singleton_subset_iff.mpr hyc⟩⟩
        have he₁_ne_e₂ : e₁ ≠ e₂ := by
          intro hEq
          have hx_in : x ∈ e₂ := hEq ▸ (by simp [e₁])
          rcases Finset.mem_insert.mp hx_in with rfl | hxy'
          · exact hxv rfl
          · exact hxy (Finset.mem_singleton.mp hxy')
        have hPairEq : E_v.filter (fun e => e ⊆ c) = {e₁, e₂} := by
          ext e
          simp only [E_v, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨he_S, hv₀_e⟩, hec⟩
            have he2 : e.card = 2 := ((hEdgeIff e).mp he_S).1
            have hEr1 : (e.erase v₀).card = 1 := by
              rw [Finset.card_erase_of_mem hv₀_e, he2]
            obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hEr1
            have hw_er : w ∈ e.erase v₀ := by rw [hw]; simp
            have hw_c : w ∈ c.erase v₀ := Finset.erase_subset_erase v₀ hec hw_er
            rw [hErase] at hw_c
            have he_pair : e = {v₀, w} := by
              rw [← Finset.insert_erase hv₀_e, hw]
            rcases Finset.mem_insert.mp hw_c with rfl | hwy
            · exact Or.inl he_pair
            · rw [Finset.mem_singleton.mp hwy] at he_pair
              exact Or.inr he_pair
          · rintro (rfl | rfl)
            · exact ⟨⟨he₁_S, by simp [e₁]⟩,
                Finset.insert_subset_iff.mpr ⟨hv₀_c, Finset.singleton_subset_iff.mpr hxc⟩⟩
            · exact ⟨⟨he₂_S, by simp [e₂]⟩,
                Finset.insert_subset_iff.mpr ⟨hv₀_c, Finset.singleton_subset_iff.mpr hyc⟩⟩
        rw [hPairEq, Finset.card_pair he₁_ne_e₂]
      · simp
    have hComm : (∑ e ∈ E_v, ∑ c ∈ F_v, if e ⊆ c then (1 : ℕ) else 0) =
        ∑ c ∈ F_v, ∑ e ∈ E_v, if e ⊆ c then (1 : ℕ) else 0 := Finset.sum_comm
    omega

  have hSingleSimp : ∀ {n : ℕ} (v : Fin n) (s : Finset (Fin n)),
      v ∈ s → Pi.single v (1 : ℝ) ∈ zhSimplexCarrier n s := by
    intro n v s hvs
    refine ⟨fun i => ?_, ?_, fun i his => ?_⟩
    · by_cases hi : i = v <;> simp [hi]
    · simp
    · have hne : i ≠ v := fun h => his (h ▸ hvs)
      simp [hne]

  have hSimpMono : ∀ {n : ℕ} {s₁ s₂ : Finset (Fin n)},
      s₁ ⊆ s₂ → zhSimplexCarrier n s₁ ⊆ zhSimplexCarrier n s₂ := by
    intro n s₁ s₂ hsub w ⟨hw0, hw1, hws⟩
    exact ⟨hw0, hw1, fun i hi => hws i (fun h1 => hi (hsub h1))⟩

  have hSingleInj : ∀ {n : ℕ} {u₁ u₂ : Fin n},
      (Pi.single u₁ (1 : ℝ) : Fin n → ℝ) = Pi.single u₂ (1 : ℝ) → u₁ = u₂ := by
    intro n u₁ u₂ hEq
    by_contra hne
    have hEval : (Pi.single u₁ (1 : ℝ) : Fin n → ℝ) u₁ =
        (Pi.single u₂ (1 : ℝ) : Fin n → ℝ) u₁ := congrFun hEq u₁
    simp [hne] at hEval

  have hVecExpand : ∀ {n : ℕ} (w : Fin n → ℝ),
      w = ∑ i : Fin n, w i • Pi.single i (1 : ℝ) := by
    intro n w
    ext j
    rw [Finset.sum_apply]
    simp [Pi.single_apply]

  have hSimpExpand : ∀ {n : ℕ} (s : Finset (Fin n)) (w : Fin n → ℝ),
      w ∈ zhSimplexCarrier n s → w = ∑ i ∈ s, w i • Pi.single i (1 : ℝ) := by
    intro n s w ⟨_, _, hws⟩
    conv_lhs => rw [hVecExpand w]
    exact (Finset.sum_subset (Finset.subset_univ s) (fun i _ his => by
      rw [hws i his, zero_smul])).symm

  have hPsiAll : ∀ w' : Fin S'.n → ℝ,
      Ψ w' = ∑ u' : Fin S'.n, w' u' • Ψ (Pi.single u' (1 : ℝ)) := by
    intro w'
    conv_lhs => rw [hVecExpand w']
    rw [map_sum]
    exact Finset.sum_congr rfl fun u' _ => map_smul Ψ (w' u') _

  have hPsiSimp : ∀ (s' : Finset (Fin S'.n)) (w' : Fin S'.n → ℝ),
      w' ∈ zhSimplexCarrier S'.n s' →
      Ψ w' = ∑ u' ∈ s', w' u' • Ψ (Pi.single u' (1 : ℝ)) := by
    intro s' w' hw'
    conv_lhs => rw [hSimpExpand s' w' hw']
    rw [map_sum]
    exact Finset.sum_congr rfl fun u' _ => map_smul Ψ (w' u') _

  have hContΨ : Continuous Ψ := by
    have hEq : (Ψ : (Fin S'.n → ℝ) → (Fin S.n → ℝ)) =
        fun w' => ∑ u' : Fin S'.n, w' u' • Ψ (Pi.single u' (1 : ℝ)) := by
      funext w'
      exact hPsiAll w'
    rw [hEq]
    exact continuous_finsetSum Finset.univ fun u' _ =>
      (continuous_apply u').smul continuous_const

  have hImgSubIff : ∀ (σ' : Finset (Fin S'.n)) (s : Finset (Fin S.n)),
      Ψ '' zhSimplexCarrier S'.n σ' ⊆ zhSimplexCarrier S.n s ↔
        ∀ u' ∈ σ', Ψ (Pi.single u' (1 : ℝ)) ∈ zhSimplexCarrier S.n s := by
    intro σ' s
    constructor
    · intro hSub u' hu'
      exact hSub (Set.mem_image_of_mem Ψ (hSingleSimp u' σ' hu'))
    · rintro hVerts _ ⟨w', hw', rfl⟩
      rcases hw' with ⟨hw'0, hw'1, hw's⟩
      have hw'_sum_σ : ∑ u' ∈ σ', w' u' = 1 := by
        rw [← hw'1]
        exact Finset.sum_subset (Finset.subset_univ σ') (fun u' _ hu' => hw's u' hu')
      rw [hPsiSimp σ' w' ⟨hw'0, hw'1, hw's⟩]
      refine ⟨fun i => ?_, ?_, fun i his => ?_⟩
      · rw [Finset.sum_apply]
        refine Finset.sum_nonneg fun u' hu' => ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        exact mul_nonneg (hw'0 u') ((hVerts u' hu').1 i)
      · trans ∑ i : Fin S.n, ∑ u' ∈ σ', w' u' * Ψ (Pi.single u' (1 : ℝ)) i
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_apply]
          exact Finset.sum_congr rfl fun u' _ => rfl
        · rw [Finset.sum_comm]
          trans ∑ u' ∈ σ', w' u' * 1
          · refine Finset.sum_congr rfl fun u' hu' => ?_
            rw [← Finset.mul_sum, (hVerts u' hu').2.1]
          · simp [hw'_sum_σ]
      · rw [Finset.sum_apply]
        refine Finset.sum_eq_zero fun u' hu' => ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [(hVerts u' hu').2.2 i his, mul_zero]

  have hSimpCompact : ∀ (n : ℕ) (s : Finset (Fin n)),
      IsCompact (zhSimplexCarrier n s) := by
    intro n s
    let Box : Set (Fin n → ℝ) := Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1)
    have hCompBox : IsCompact Box := isCompact_univ_pi (fun _ => isCompact_Icc)
    have hClosed : IsClosed (zhSimplexCarrier n s) := by
      have hEq : zhSimplexCarrier n s =
          ((⋂ i : Fin n, {w : Fin n → ℝ | 0 ≤ w i}) ∩
           {w : Fin n → ℝ | (∑ i : Fin n, w i) = 1}) ∩
          (⋂ i : Fin n, {w : Fin n → ℝ | i ∉ s → w i = 0}) := by
        ext w
        simp only [Set.mem_inter_iff, Set.mem_iInter]
        constructor
        · rintro ⟨h1, h2, h3⟩
          exact ⟨⟨h1, h2⟩, h3⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨h1, h2, h3⟩
      rw [hEq]
      refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i)
          continuous_const)).inter (isClosed_iInter fun i => ?_)
      by_cases his : i ∈ s
      · have hUniv : {w : Fin n → ℝ | i ∉ s → w i = 0} = Set.univ := by
          ext w; constructor
          · intro _; trivial
          · intro _ hns; exact absurd his hns
        rw [hUniv]
        exact isClosed_univ
      · have hZero : {w : Fin n → ℝ | i ∉ s → w i = 0} = {w : Fin n → ℝ | w i = 0} := by
          ext w; constructor
          · intro h; exact h his
          · intro h _; exact h
        rw [hZero]
        exact isClosed_eq (continuous_apply i) continuous_const
    refine IsCompact.of_isClosed_subset hCompBox hClosed ?_
    rintro w ⟨hw0, hw1, _⟩ i _
    refine ⟨hw0 i, ?_⟩
    rw [← hw1]
    exact Finset.single_le_sum (fun j _ => hw0 j) (Finset.mem_univ i)

  have hSimpSing : ∀ {n : ℕ} (v : Fin n) (w : Fin n → ℝ),
      w ∈ zhSimplexCarrier n {v} ↔ w = Pi.single v (1 : ℝ) := by
    intro n v w
    constructor
    · intro hw
      have hExp := hSimpExpand {v} w hw
      rw [Finset.sum_singleton] at hExp
      have hSum1 : w v = 1 := by
        have h1 := hw.2.1
        rw [← Finset.sum_subset (Finset.subset_univ {v}) (fun i _ hi => hw.2.2 i hi),
          Finset.sum_singleton] at h1
        exact h1
      rw [hExp, hSum1, one_smul]
    · rintro rfl
      exact hSingleSimp v {v} (Finset.mem_singleton_self v)

  have hSimpInCarr : ∀ {c : Finset (Fin S.n)}, c ∈ F → zhSimplexCarrier S.n c ⊆ S.carrier := by
    intro c hc w hw
    rcases List.mem_map.mp (List.mem_toFinset.mp hc) with ⟨f, hf, rfl⟩
    exact ⟨f, hf, hw⟩

  have hSimpInCarr' : ∀ {c' : Finset (Fin S'.n)}, c' ∈ F' →
      zhSimplexCarrier S'.n c' ⊆ S'.carrier := by
    intro c' hc' w' hw'
    rcases List.mem_map.mp (List.mem_toFinset.mp hc') with ⟨f', hf', rfl⟩
    exact ⟨f', hf', hw'⟩

  have hVertInCarr' : ∀ u' : Fin S'.n, Pi.single u' (1 : ℝ) ∈ S'.carrier := by
    intro u'
    obtain ⟨f', hf', hu'⟩ := hVertCov' u'
    exact ⟨f', hf', hSingleSimp u' (pbtcTriFinset f') hu'⟩

  have hVertInCarr : ∀ v : Fin S.n, Pi.single v (1 : ℝ) ∈ S.carrier := by
    intro v
    obtain ⟨f, hf, hv⟩ := hVertCov v
    exact ⟨f, hf, hSingleSimp v (pbtcTriFinset f) hv⟩

  have hTriFinset : ∀ c' ∈ F', ∃ c ∈ F,
      Ψ '' zhSimplexCarrier S'.n c' ⊆ zhSimplexCarrier S.n c := by
    intro c' hc'
    rcases List.mem_map.mp (List.mem_toFinset.mp hc') with ⟨f', hf', rfl⟩
    obtain ⟨f, hf, hSub⟩ := hTri f' hf'
    exact ⟨pbtcTriFinset f, List.mem_toFinset.mpr (List.mem_map_of_mem hf), hSub⟩

  have hPsiVertInCarr : ∀ u' : Fin S'.n, Ψ (Pi.single u' (1 : ℝ)) ∈ S.carrier := by
    intro u'
    obtain ⟨f', hf', hu'⟩ := hVertCov' u'
    obtain ⟨f, hf, hSub⟩ := hTri f' hf'
    exact ⟨f, hf, hSub (Set.mem_image_of_mem Ψ (hSingleSimp u' (pbtcTriFinset f') hu'))⟩

  
  let segPt : Fin S.n → Fin S.n → ℝ → (Fin S.n → ℝ) :=
    fun a b s => (1 - s) • Pi.single a (1 : ℝ) + s • Pi.single b (1 : ℝ)

  have hSegEvalB : ∀ {a b : Fin S.n}, a ≠ b → ∀ s : ℝ, segPt a b s b = s := by
    intro a b hab s
    dsimp only [segPt]
    simp [hab.symm]

  have hMemSimpPair : ∀ {a b : Fin S.n}, a ≠ b → ∀ w : Fin S.n → ℝ,
      w ∈ zhSimplexCarrier S.n {a, b} ↔ (w b ∈ Set.Icc (0 : ℝ) 1 ∧ w = segPt a b (w b)) := by
    intro a b hab w
    constructor
    · intro hw
      rcases hw with ⟨hw0, hw1, hws⟩
      have hSumPair : w a + w b = 1 := by
        rw [← hw1, ← Finset.sum_subset (Finset.subset_univ {a, b}) (fun i _ hi => hws i hi),
          Finset.sum_pair hab]
      have hwb_Icc : w b ∈ Set.Icc (0 : ℝ) 1 := ⟨hw0 b, by linarith [hw0 a]⟩
      have hExp := hSimpExpand {a, b} w ⟨hw0, hw1, hws⟩
      rw [Finset.sum_pair hab] at hExp
      have hwa : w a = 1 - w b := by linarith
      rw [hwa] at hExp
      exact ⟨hwb_Icc, hExp⟩
    · rintro ⟨⟨hs0, hs1⟩, hw_eq⟩
      let s : ℝ := w b
      change w = segPt a b s at hw_eq
      rw [hw_eq]
      refine ⟨fun i => ?_, ?_, fun i his => ?_⟩
      · dsimp only [segPt]
        simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
        by_cases hia : i = a
        · subst hia; simp [hab]; linarith
        · by_cases hib : i = b
          · subst hib; simp [hia]; linarith
          · simp [hia, hib]
      · dsimp only [segPt]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum]
        have h1 : ∑ i : Fin S.n, (Pi.single a (1 : ℝ) : Fin S.n → ℝ) i = 1 := by simp
        have h2 : ∑ i : Fin S.n, (Pi.single b (1 : ℝ) : Fin S.n → ℝ) i = 1 := by simp
        rw [h1, h2]
        ring
      · have hne_a : i ≠ a := fun h => his (by simp [h])
        have hne_b : i ≠ b := fun h => his (by simp [h])
        dsimp only [segPt]
        simp [hne_a, hne_b]

  have hNoBetweenOnPair : ∀ {a b : Fin S.n} {c'₀ : Finset (Fin S'.n)} {x' y' z' : Fin S'.n},
      a ≠ b →
      c'₀ ∈ F' →
      x' ∈ c'₀ →
      z' ∈ c'₀ →
      Ψ (Pi.single x' (1 : ℝ)) ∈ zhSimplexCarrier S.n {a, b} →
      Ψ (Pi.single y' (1 : ℝ)) ∈ zhSimplexCarrier S.n {a, b} →
      Ψ (Pi.single z' (1 : ℝ)) ∈ zhSimplexCarrier S.n {a, b} →
      Ψ (Pi.single x' (1 : ℝ)) b < Ψ (Pi.single y' (1 : ℝ)) b →
      Ψ (Pi.single y' (1 : ℝ)) b < Ψ (Pi.single z' (1 : ℝ)) b →
      False := by
    intro a b c'₀ x' y' z' hab hc'₀ hx'c hz'c hΨx hΨy hΨz hlt_xy hlt_yz
    let tx : ℝ := Ψ (Pi.single x' (1 : ℝ)) b
    let ty : ℝ := Ψ (Pi.single y' (1 : ℝ)) b
    let tz : ℝ := Ψ (Pi.single z' (1 : ℝ)) b
    change tx < ty at hlt_xy
    change ty < tz at hlt_yz
    have hyx : y' ≠ x' := fun h => by subst h; linarith
    have hyz : y' ≠ z' := fun h => by subst h; linarith
    have htzx_pos : 0 < tz - tx := by linarith
    have htzx_ne : tz - tx ≠ 0 := ne_of_gt htzx_pos
    let lam : ℝ := (ty - tx) / (tz - tx)
    have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (le_of_lt htzx_pos)
    have hlam1 : lam ≤ 1 := (div_le_one htzx_pos).mpr (by linarith)
    let w' : Fin S'.n → ℝ :=
      (1 - lam) • Pi.single x' (1 : ℝ) + lam • Pi.single z' (1 : ℝ)
    have hw'_simp : w' ∈ zhSimplexCarrier S'.n c'₀ := by
      refine ⟨fun j => ?_, ?_, fun j hjc => ?_⟩
      · dsimp only [w']
        simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
        split_ifs <;> linarith
      · dsimp only [w']
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum]
        have h1 : ∑ j : Fin S'.n, (Pi.single x' (1 : ℝ) : Fin S'.n → ℝ) j = 1 := by simp
        have h2 : ∑ j : Fin S'.n, (Pi.single z' (1 : ℝ) : Fin S'.n → ℝ) j = 1 := by simp
        rw [h1, h2]
        ring
      · have hne_x : j ≠ x' := fun h => hjc (h ▸ hx'c)
        have hne_z : j ≠ z' := fun h => hjc (h ▸ hz'c)
        dsimp only [w']
        simp [hne_x, hne_z]
    have hw'_carr : w' ∈ S'.carrier := hSimpInCarr' hc'₀ hw'_simp
    have hCombT : (1 - lam) * tx + lam * tz = ty := by
      dsimp only [lam]
      field_simp [htzx_ne]
      ring
    have hComb1T : (1 - lam) * (1 - tx) + lam * (1 - tz) = 1 - ty := by
      linarith [hCombT]
    have hPsiEq : Ψ w' = Ψ (Pi.single y' (1 : ℝ)) := by
      dsimp only [w']
      rw [map_add, map_smul, map_smul,
        ((hMemSimpPair hab _).mp hΨx).2,
        ((hMemSimpPair hab _).mp hΨz).2,
        ((hMemSimpPair hab _).mp hΨy).2]
      change (1 - lam) • segPt a b tx + lam • segPt a b tz = segPt a b ty
      ext i
      dsimp only [segPt]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc (1 - lam) * ((1 - tx) * (Pi.single a (1 : ℝ) : Fin S.n → ℝ) i +
              tx * (Pi.single b (1 : ℝ) : Fin S.n → ℝ) i) +
            lam * ((1 - tz) * (Pi.single a (1 : ℝ) : Fin S.n → ℝ) i +
              tz * (Pi.single b (1 : ℝ) : Fin S.n → ℝ) i)
          = ((1 - lam) * (1 - tx) + lam * (1 - tz)) * (Pi.single a (1 : ℝ) : Fin S.n → ℝ) i +
            ((1 - lam) * tx + lam * tz) * (Pi.single b (1 : ℝ) : Fin S.n → ℝ) i := by ring
        _ = (1 - ty) * (Pi.single a (1 : ℝ) : Fin S.n → ℝ) i +
            ty * (Pi.single b (1 : ℝ) : Fin S.n → ℝ) i := by rw [hComb1T, hCombT]
    have hEqW : w' = Pi.single y' (1 : ℝ) := hInj hw'_carr (hVertInCarr' y') hPsiEq
    have hEvalY : w' y' = (Pi.single y' (1 : ℝ) : Fin S'.n → ℝ) y' := congrFun hEqW y'
    dsimp only [w'] at hEvalY
    simp [hyx, hyz] at hEvalY

  have hNoCard3InPair : ∀ {a b : Fin S.n} {c'₀ σ' : Finset (Fin S'.n)},
      a ≠ b →
      c'₀ ∈ F' →
      σ' ⊆ c'₀ →
      σ'.card = 3 →
      (∀ u' ∈ σ', Ψ (Pi.single u' (1 : ℝ)) ∈ zhSimplexCarrier S.n {a, b}) →
      False := by
    intro a b c'₀ σ' hab hc'₀ hσ'_sub hCard3_σ' hVerts
    obtain ⟨u₀, u₁, u₂, hu01, hu02, hu12, hσ'_eq⟩ := Finset.card_eq_three.mp hCard3_σ'
    have hu₀ : u₀ ∈ σ' := by rw [hσ'_eq]; simp
    have hu₁ : u₁ ∈ σ' := by rw [hσ'_eq]; simp
    have hu₂ : u₂ ∈ σ' := by rw [hσ'_eq]; simp
    have hT_ne : ∀ p' ∈ σ', ∀ q' ∈ σ', p' ≠ q' →
        Ψ (Pi.single p' (1 : ℝ)) b ≠ Ψ (Pi.single q' (1 : ℝ)) b := by
      intro p' hp' q' hq' hpq hEqB
      have hPsiEq : Ψ (Pi.single p' (1 : ℝ)) = Ψ (Pi.single q' (1 : ℝ)) := by
        rw [((hMemSimpPair hab _).mp (hVerts p' hp')).2,
          ((hMemSimpPair hab _).mp (hVerts q' hq')).2, hEqB]
      exact hpq (hSingleInj (hInj (hVertInCarr' p') (hVertInCarr' q') hPsiEq))
    rcases lt_or_gt_of_ne (hT_ne u₀ hu₀ u₁ hu₁ hu01) with h01 | h10
    · rcases lt_or_gt_of_ne (hT_ne u₁ hu₁ u₂ hu₂ hu12) with h12 | h21
      · exact hNoBetweenOnPair hab hc'₀ (hσ'_sub hu₀) (hσ'_sub hu₂)
          (hVerts u₀ hu₀) (hVerts u₁ hu₁) (hVerts u₂ hu₂) h01 h12
      · rcases lt_or_gt_of_ne (hT_ne u₀ hu₀ u₂ hu₂ hu02) with h02 | h20
        · exact hNoBetweenOnPair hab hc'₀ (hσ'_sub hu₀) (hσ'_sub hu₁)
            (hVerts u₀ hu₀) (hVerts u₂ hu₂) (hVerts u₁ hu₁) h02 h21
        · exact hNoBetweenOnPair hab hc'₀ (hσ'_sub hu₂) (hσ'_sub hu₁)
            (hVerts u₂ hu₂) (hVerts u₀ hu₀) (hVerts u₁ hu₁) h20 h01
    · rcases lt_or_gt_of_ne (hT_ne u₀ hu₀ u₂ hu₂ hu02) with h02 | h20
      · exact hNoBetweenOnPair hab hc'₀ (hσ'_sub hu₁) (hσ'_sub hu₂)
          (hVerts u₁ hu₁) (hVerts u₀ hu₀) (hVerts u₂ hu₂) h10 h02
      · rcases lt_or_gt_of_ne (hT_ne u₁ hu₁ u₂ hu₂ hu12) with h12 | h21
        · exact hNoBetweenOnPair hab hc'₀ (hσ'_sub hu₁) (hσ'_sub hu₀)
            (hVerts u₁ hu₁) (hVerts u₂ hu₂) (hVerts u₀ hu₀) h12 h20
        · exact hNoBetweenOnPair hab hc'₀ (hσ'_sub hu₂) (hσ'_sub hu₀)
            (hVerts u₂ hu₂) (hVerts u₁ hu₁) (hVerts u₀ hu₀) h21 h10

  
  
  
  let posSupp : (Fin S.n → ℝ) → Finset (Fin S.n) :=
    fun w => Finset.univ.filter (fun i => 0 < w i)

  have hPosSuppSpec : ∀ {w : Fin S.n → ℝ}, w ∈ S.carrier →
      (posSupp w).Nonempty ∧ ∀ s : Finset (Fin S.n), w ∈ zhSimplexCarrier S.n s ↔ posSupp w ⊆ s := by
    rintro w ⟨f, _hf, hw0, hw1, _hws⟩
    refine ⟨?_, fun s => ?_⟩
    · by_contra hEmpty
      rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
      have hAll0 : ∀ i : Fin S.n, w i = 0 := by
        intro i
        have hni : i ∉ posSupp w := by rw [hEmpty]; simp
        have hnlt : ¬ (0 < w i) := by simpa [posSupp] using hni
        linarith [hw0 i]
      have hSum0 : ∑ i : Fin S.n, w i = 0 := Finset.sum_eq_zero fun i _ => hAll0 i
      linarith
    · constructor
      · rintro ⟨_, _, hws_s⟩ i hi_pos
        have hpos : 0 < w i := (Finset.mem_filter.mp hi_pos).2
        by_contra his
        linarith [hws_s i his]
      · intro hSub
        refine ⟨hw0, hw1, fun i his => ?_⟩
        have hni : i ∉ posSupp w := fun hi => his (hSub hi)
        have hnlt : ¬ (0 < w i) := by simpa [posSupp] using hni
        linarith [hw0 i]

  let fineSupp : Finset (Fin S'.n) → Finset (Fin S.n) :=
    fun σ' => σ'.biUnion (fun u' => posSupp (Ψ (Pi.single u' (1 : ℝ))))

  have hFineSuppSubIff : ∀ (σ' : Finset (Fin S'.n)) (s : Finset (Fin S.n)),
      Ψ '' zhSimplexCarrier S'.n σ' ⊆ zhSimplexCarrier S.n s ↔ fineSupp σ' ⊆ s := by
    intro σ' s
    rw [hImgSubIff, Finset.biUnion_subset]
    refine ⟨fun h u' hu' => ((hPosSuppSpec (hPsiVertInCarr u')).2 s).mp (h u' hu'),
      fun h u' hu' => ((hPosSuppSpec (hPsiVertInCarr u')).2 s).mpr (h u' hu')⟩

  have hTauValuation : ∀ (τ c₀ : Finset (Fin S.n)),
      c₀ ∈ F → τ.Nonempty → τ ⊆ c₀ →
      let nV : ℤ := (((Finset.univ : Finset (Fin S.n)).filter (fun v => τ ⊆ {v})).card : ℤ)
      let nE : ℤ := ((S.edgeSet.filter (fun e => τ ⊆ e)).card : ℤ)
      let nF : ℤ := ((F.filter (fun c => τ ⊆ c)).card : ℤ)
      nV - nE + nF = 1 ∧
      (2 ≤ τ.card → nE - nF = -1) ∧
      (τ.card = 3 → nF = 1) := by
    intro τ c₀ hc₀ hτ_ne hτ_sub
    have hτ_pos : 1 ≤ τ.card := Finset.card_pos.mpr hτ_ne
    have hτ_le3 : τ.card ≤ 3 := by
      calc τ.card ≤ c₀.card := Finset.card_le_card hτ_sub
        _ = 3 := hF_card3 c₀ hc₀
    have hc_cases : τ.card = 1 ∨ τ.card = 2 ∨ τ.card = 3 := by omega
    rcases hc_cases with hc1 | hc2 | hc3
    · obtain ⟨v₀, rfl⟩ := Finset.card_eq_one.mp hc1
      have hV1 : ((Finset.univ : Finset (Fin S.n)).filter (fun v => ({v₀} : Finset (Fin S.n)) ⊆ {v})) =
          {v₀} := by
        ext v
        simp [eq_comm]
      have hE_eq : S.edgeSet.filter (fun e => ({v₀} : Finset (Fin S.n)) ⊆ e) =
          S.edgeSet.filter (fun e => v₀ ∈ e) := by
        ext e; simp
      have hF_eq : F.filter (fun c => ({v₀} : Finset (Fin S.n)) ⊆ c) =
          F.filter (fun c => v₀ ∈ c) := by
        ext c; simp
      refine ⟨?_, fun h2 => by simp at h2, fun h3 => by simp at h3⟩
      rw [hV1, Finset.card_singleton, hE_eq, hF_eq, hDegEq v₀]
      omega
    · have hτ_edge : τ ∈ S.edgeSet := (hEdgeIff τ).mpr ⟨hc2, c₀, hc₀, hτ_sub⟩
      have hV0 : ((Finset.univ : Finset (Fin S.n)).filter (fun v => τ ⊆ {v})) = ∅ := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hsub
        have hle1 : τ.card ≤ ({v} : Finset (Fin S.n)).card := Finset.card_le_card hsub
        rw [hc2, Finset.card_singleton] at hle1
        omega
      have hE1 : S.edgeSet.filter (fun e => τ ⊆ e) = {τ} := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨he_S, hsub⟩
          exact (Finset.eq_of_subset_of_card_le hsub (by rw [((hEdgeIff e).mp he_S).1, hc2])).symm
        · rintro rfl
          exact ⟨hτ_edge, Finset.Subset.rfl⟩
      have hF2 : (F.filter (fun c => τ ⊆ c)).card = 2 := hEdgeMult2 τ hτ_edge
      refine ⟨?_, fun _ => ?_, fun h3 => by omega⟩
      · rw [hV0, Finset.card_empty, hE1, Finset.card_singleton, hF2]
        norm_num
      · rw [hE1, Finset.card_singleton, hF2]
        norm_num
    · have hτ_eq_c0 : τ = c₀ :=
        Finset.eq_of_subset_of_card_le hτ_sub (by rw [hF_card3 c₀ hc₀, hc3])
      have hτ_F : τ ∈ F := hτ_eq_c0.symm ▸ hc₀
      have hV0 : ((Finset.univ : Finset (Fin S.n)).filter (fun v => τ ⊆ {v})) = ∅ := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hsub
        have hle1 : τ.card ≤ ({v} : Finset (Fin S.n)).card := Finset.card_le_card hsub
        rw [hc3, Finset.card_singleton] at hle1
        omega
      have hE0 : S.edgeSet.filter (fun e => τ ⊆ e) = ∅ := by
        ext e
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨he_S, hsub⟩
        have hle2 : τ.card ≤ e.card := Finset.card_le_card hsub
        rw [hc3, ((hEdgeIff e).mp he_S).1] at hle2
        omega
      have hF1 : F.filter (fun c => τ ⊆ c) = {τ} := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hc_F, hsub⟩
          exact (Finset.eq_of_subset_of_card_le hsub (by rw [hF_card3 c hc_F, hc3])).symm
        · rintro rfl
          exact ⟨hτ_F, Finset.Subset.rfl⟩
      refine ⟨?_, fun _ => ?_, fun _ => ?_⟩
      · rw [hV0, Finset.card_empty, hE0, Finset.card_empty, hF1, Finset.card_singleton]
        norm_num
      · rw [hE0, Finset.card_empty, hF1, Finset.card_singleton]
        norm_num
      · rw [hF1, Finset.card_singleton]
        norm_num

  have hFineVertWeight : ∀ u' : Fin S'.n,
      (((Finset.univ : Finset (Fin S.n)).filter (fun v => u' ∈ refVerts {v})).card : ℤ) -
      ((S.edgeSet.filter (fun e => u' ∈ refVerts e)).card : ℤ) +
      ((F.filter (fun c => u' ∈ refVerts c)).card : ℤ) = 1 := by
    intro u'
    obtain ⟨f'₀, hf'₀, hu'_f'⟩ := hVertCov' u'
    have hc'₀_F : pbtcTriFinset f'₀ ∈ F' :=
      List.mem_toFinset.mpr (List.mem_map_of_mem hf'₀)
    obtain ⟨c₀, hc₀_F, hSub_c₀⟩ := hTriFinset (pbtcTriFinset f'₀) hc'₀_F
    let τ : Finset (Fin S.n) := posSupp (Ψ (Pi.single u' (1 : ℝ)))
    obtain ⟨hτ_ne, hτ_iff⟩ := hPosSuppSpec (hPsiVertInCarr u')
    have hτ_sub_c₀ : τ ⊆ c₀ :=
      (hτ_iff c₀).mp (hSub_c₀ (Set.mem_image_of_mem Ψ (hSingleSimp u' _ hu'_f')))
    have hMemRef : ∀ s : Finset (Fin S.n), u' ∈ refVerts s ↔ τ ⊆ s := by
      intro s
      simp only [refVerts, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hτ_iff s
    have hRewV : (Finset.univ : Finset (Fin S.n)).filter (fun v => u' ∈ refVerts {v}) =
        (Finset.univ : Finset (Fin S.n)).filter (fun v => τ ⊆ {v}) :=
      Finset.filter_congr fun v _ => hMemRef {v}
    have hRewE : S.edgeSet.filter (fun e => u' ∈ refVerts e) =
        S.edgeSet.filter (fun e => τ ⊆ e) :=
      Finset.filter_congr fun e _ => hMemRef e
    have hRewF : F.filter (fun c => u' ∈ refVerts c) = F.filter (fun c => τ ⊆ c) :=
      Finset.filter_congr fun c _ => hMemRef c
    rw [hRewV, hRewE, hRewF]
    exact (hTauValuation τ c₀ hc₀_F hτ_ne hτ_sub_c₀).1

  have hFineEdgeWeight : ∀ e' ∈ S'.edgeSet,
      ((S.edgeSet.filter (fun e => e' ∈ refSimps S'.edgeSet e)).card : ℤ) -
      ((F.filter (fun c => e' ∈ refSimps S'.edgeSet c)).card : ℤ) = -1 := by
    intro e' he'
    obtain ⟨he'_card2, c'₀, hc'₀_F, he'_sub⟩ := (hEdgeIff' e').mp he'
    obtain ⟨c₀, hc₀_F, hSub_c₀⟩ := hTriFinset c'₀ hc'₀_F
    obtain ⟨x', y', hxy', he'_eq⟩ := Finset.card_eq_two.mp he'_card2
    have hx' : x' ∈ e' := by rw [he'_eq]; simp
    have hy' : y' ∈ e' := by rw [he'_eq]; simp
    let τ : Finset (Fin S.n) := fineSupp e'
    have hτ_ne : τ.Nonempty := by
      obtain ⟨i₀, hi₀⟩ := (hPosSuppSpec (hPsiVertInCarr x')).1
      exact ⟨i₀, Finset.mem_biUnion.mpr ⟨x', hx', hi₀⟩⟩
    have hτ_sub_c₀ : τ ⊆ c₀ :=
      (hFineSuppSubIff e' c₀).mp ((Set.image_mono (hSimpMono he'_sub)).trans hSub_c₀)
    have hτ_card_ge2 : 2 ≤ τ.card := by
      by_contra hlt2
      have hpos : 1 ≤ τ.card := Finset.card_pos.mpr hτ_ne
      have hc1 : τ.card = 1 := by omega
      obtain ⟨v₀, hv₀⟩ := Finset.card_eq_one.mp hc1
      have hSubV : Ψ '' zhSimplexCarrier S'.n e' ⊆ zhSimplexCarrier S.n {v₀} :=
        (hFineSuppSubIff e' {v₀}).mpr (hv₀ ▸ Finset.Subset.rfl)
      have hx_eq : Ψ (Pi.single x' (1 : ℝ)) = Pi.single v₀ (1 : ℝ) :=
        (hSimpSing v₀ _).mp (hSubV (Set.mem_image_of_mem Ψ (hSingleSimp x' e' hx')))
      have hy_eq : Ψ (Pi.single y' (1 : ℝ)) = Pi.single v₀ (1 : ℝ) :=
        (hSimpSing v₀ _).mp (hSubV (Set.mem_image_of_mem Ψ (hSingleSimp y' e' hy')))
      exact hxy' (hSingleInj (hInj (hVertInCarr' x') (hVertInCarr' y') (hx_eq.trans hy_eq.symm)))
    have hMemRef : ∀ s : Finset (Fin S.n), e' ∈ refSimps S'.edgeSet s ↔ τ ⊆ s := by
      intro s
      simp only [refSimps, Finset.mem_filter]
      exact ⟨fun ⟨_, h⟩ => (hFineSuppSubIff e' s).mp h,
        fun h => ⟨he', (hFineSuppSubIff e' s).mpr h⟩⟩
    have hRewE : S.edgeSet.filter (fun e => e' ∈ refSimps S'.edgeSet e) =
        S.edgeSet.filter (fun e => τ ⊆ e) :=
      Finset.filter_congr fun e _ => hMemRef e
    have hRewF : F.filter (fun c => e' ∈ refSimps S'.edgeSet c) =
        F.filter (fun c => τ ⊆ c) :=
      Finset.filter_congr fun c _ => hMemRef c
    rw [hRewE, hRewF]
    exact (hTauValuation τ c₀ hc₀_F hτ_ne hτ_sub_c₀).2.1 hτ_card_ge2

  have hFineTriWeight : ∀ c' ∈ F',
      ((F.filter (fun c => c' ∈ refSimps F' c)).card : ℤ) = 1 := by
    intro c' hc'
    have hc'_card3 : c'.card = 3 := hF'_card3 c' hc'
    obtain ⟨c₀, hc₀_F, hSub_c₀⟩ := hTriFinset c' hc'
    obtain ⟨u₀, u₁, _u₂, hu01, _hu02, _hu12, hc'_eq⟩ := Finset.card_eq_three.mp hc'_card3
    have hu₀ : u₀ ∈ c' := by rw [hc'_eq]; simp
    have hu₁ : u₁ ∈ c' := by rw [hc'_eq]; simp
    let τ : Finset (Fin S.n) := fineSupp c'
    have hτ_ne : τ.Nonempty := by
      obtain ⟨i₀, hi₀⟩ := (hPosSuppSpec (hPsiVertInCarr u₀)).1
      exact ⟨i₀, Finset.mem_biUnion.mpr ⟨u₀, hu₀, hi₀⟩⟩
    have hτ_sub_c₀ : τ ⊆ c₀ := (hFineSuppSubIff c' c₀).mp hSub_c₀
    have hτ_le3 : τ.card ≤ 3 := by
      calc τ.card ≤ c₀.card := Finset.card_le_card hτ_sub_c₀
        _ = 3 := hF_card3 c₀ hc₀_F
    have hτ_card3 : τ.card = 3 := by
      have hpos : 1 ≤ τ.card := Finset.card_pos.mpr hτ_ne
      by_contra hne3
      have h12 : τ.card = 1 ∨ τ.card = 2 := by omega
      rcases h12 with hc1 | hc2
      · obtain ⟨v₀, hv₀⟩ := Finset.card_eq_one.mp hc1
        have hSubV : Ψ '' zhSimplexCarrier S'.n c' ⊆ zhSimplexCarrier S.n {v₀} :=
          (hFineSuppSubIff c' {v₀}).mpr (hv₀ ▸ Finset.Subset.rfl)
        have h0_eq : Ψ (Pi.single u₀ (1 : ℝ)) = Pi.single v₀ (1 : ℝ) :=
          (hSimpSing v₀ _).mp (hSubV (Set.mem_image_of_mem Ψ (hSingleSimp u₀ c' hu₀)))
        have h1_eq : Ψ (Pi.single u₁ (1 : ℝ)) = Pi.single v₀ (1 : ℝ) :=
          (hSimpSing v₀ _).mp (hSubV (Set.mem_image_of_mem Ψ (hSingleSimp u₁ c' hu₁)))
        exact hu01 (hSingleInj (hInj (hVertInCarr' u₀) (hVertInCarr' u₁) (h0_eq.trans h1_eq.symm)))
      · obtain ⟨a, b, hab, hτ_ab⟩ := Finset.card_eq_two.mp hc2
        have hSubAB : ∀ u' ∈ c', Ψ (Pi.single u' (1 : ℝ)) ∈ zhSimplexCarrier S.n {a, b} :=
          (hImgSubIff c' {a, b}).mp ((hFineSuppSubIff c' {a, b}).mpr (hτ_ab ▸ Finset.Subset.rfl))
        exact hNoCard3InPair hab hc' Finset.Subset.rfl hc'_card3 hSubAB
    have hMemRef : ∀ c : Finset (Fin S.n), c' ∈ refSimps F' c ↔ τ ⊆ c := by
      intro c
      simp only [refSimps, Finset.mem_filter]
      exact ⟨fun ⟨_, h⟩ => (hFineSuppSubIff c' c).mp h,
        fun h => ⟨hc', (hFineSuppSubIff c' c).mpr h⟩⟩
    have hRewF : F.filter (fun c => c' ∈ refSimps F' c) = F.filter (fun c => τ ⊆ c) :=
      Finset.filter_congr fun c _ => hMemRef c
    rw [hRewF]
    exact (hTauValuation τ c₀ hc₀_F hτ_ne hτ_sub_c₀).2.2 hτ_card3

  
  
  
  have hCarrCoordEqOne : ∀ {n : ℕ} {w : Fin n → ℝ} {v : Fin n},
      (∀ i : Fin n, 0 ≤ w i) → (∑ i : Fin n, w i = 1) → w v = 1 →
      w = Pi.single v (1 : ℝ) := by
    intro n w v hw0 hw1 hwv1
    refine (hSimpSing v w).mp ⟨hw0, hw1, fun i hiv => ?_⟩
    have hiv' : i ≠ v := by simpa using hiv
    have hEraseSum : ∑ j ∈ (Finset.univ : Finset (Fin n)).erase v, w j = 0 := by
      have hAdd := Finset.add_sum_erase (Finset.univ : Finset (Fin n)) w (Finset.mem_univ v)
      linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hw0 j)).mp hEraseSum i
      (Finset.mem_erase.mpr ⟨hiv', Finset.mem_univ i⟩)

  have hCoarseVertCard : ∀ v : Fin S.n, (refVerts {v}).card = 1 := by
    intro v
    have hv_img : Pi.single v (1 : ℝ) ∈ Ψ '' S'.carrier := by
      rw [hCarr]
      exact hVertInCarr v
    rcases hv_img with ⟨w', hw'_carr, hΨw'⟩
    rcases hw'_carr with ⟨f', hf', hw'0, hw'1, hw's⟩
    let c' : Finset (Fin S'.n) := pbtcTriFinset f'
    have hc'_F : c' ∈ F' := List.mem_toFinset.mpr (List.mem_map_of_mem hf')
    have hExPos : ∃ u'₀ : Fin S'.n, 0 < w' u'₀ := by
      by_contra hNone
      have hAll0 : ∀ j : Fin S'.n, w' j = 0 := by
        intro j
        have hnlt : ¬ (0 < w' j) := fun h => hNone ⟨j, h⟩
        linarith [hw'0 j]
      have hSum0 : ∑ j : Fin S'.n, w' j = 0 := Finset.sum_eq_zero fun j _ => hAll0 j
      linarith
    obtain ⟨u'₀, hu'₀_pos⟩ := hExPos
    have hu'₀_c' : u'₀ ∈ c' := by
      by_contra hnc
      have h0 : w' u'₀ = 0 := hw's u'₀ hnc
      linarith
    have hu'₀_le1 : w' u'₀ ≤ 1 := by
      rw [← hw'1]
      exact Finset.single_le_sum (fun j _ => hw'0 j) (Finset.mem_univ u'₀)
    have hu'₀_eq1 : w' u'₀ = 1 := by
      rcases lt_or_eq_of_le hu'₀_le1 with hlt1 | heq1
      · exfalso
        let α : ℝ := w' u'₀
        have h1α_pos : 0 < 1 - α := by dsimp [α]; linarith
        have h1α_ne : 1 - α ≠ 0 := ne_of_gt h1α_pos
        let z' : Fin S'.n → ℝ := fun j => if j = u'₀ then 0 else (1 - α)⁻¹ * w' j
        have hDecomp : ∀ j : Fin S'.n,
            α * (Pi.single u'₀ (1 : ℝ) : Fin S'.n → ℝ) j + (1 - α) * z' j = w' j := by
          intro j
          dsimp only [z']
          by_cases hj : j = u'₀
          · subst hj; simp [α]
          · simp only [Pi.single_apply, hj, ↓reduceIte, mul_zero, zero_add]
            field_simp [h1α_ne]
        have hz'_simp : z' ∈ zhSimplexCarrier S'.n c' := by
          refine ⟨fun j => ?_, ?_, fun j hjc => ?_⟩
          · dsimp only [z']
            split_ifs
            · norm_num
            · exact mul_nonneg (inv_nonneg.mpr (le_of_lt h1α_pos)) (hw'0 j)
          · have hSumW : ∑ j : Fin S'.n, (α * (Pi.single u'₀ (1 : ℝ) : Fin S'.n → ℝ) j + (1 - α) * z' j) =
                ∑ j : Fin S'.n, w' j := Finset.sum_congr rfl fun j _ => hDecomp j
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw'1] at hSumW
            have hSingleSum : ∑ j : Fin S'.n, (Pi.single u'₀ (1 : ℝ) : Fin S'.n → ℝ) j = 1 := by simp
            rw [hSingleSum, mul_one] at hSumW
            nlinarith
          · dsimp only [z']
            split_ifs
            · rfl
            · rw [hw's j hjc, mul_zero]
        have hLinW : w' = α • Pi.single u'₀ (1 : ℝ) + (1 - α) • z' := by
          ext j
          simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using (hDecomp j).symm
        obtain ⟨f_c, _hf_c, hSub_fc⟩ := hTri f' hf'
        have hΨu_simp : Ψ (Pi.single u'₀ (1 : ℝ)) ∈ zhSimplexCarrier S.n (pbtcTriFinset f_c) :=
          hSub_fc (Set.mem_image_of_mem Ψ (hSingleSimp u'₀ c' hu'₀_c'))
        have hΨz_simp : Ψ z' ∈ zhSimplexCarrier S.n (pbtcTriFinset f_c) :=
          hSub_fc (Set.mem_image_of_mem Ψ hz'_simp)
        have hp1_le1 : Ψ (Pi.single u'₀ (1 : ℝ)) v ≤ 1 := by
          calc Ψ (Pi.single u'₀ (1 : ℝ)) v
              ≤ ∑ i : Fin S.n, Ψ (Pi.single u'₀ (1 : ℝ)) i :=
                Finset.single_le_sum (fun i _ => hΨu_simp.1 i) (Finset.mem_univ v)
            _ = 1 := hΨu_simp.2.1
        have hp2_le1 : Ψ z' v ≤ 1 := by
          calc Ψ z' v
              ≤ ∑ i : Fin S.n, Ψ z' i :=
                Finset.single_le_sum (fun i _ => hΨz_simp.1 i) (Finset.mem_univ v)
            _ = 1 := hΨz_simp.2.1
        have hEvalV : α * Ψ (Pi.single u'₀ (1 : ℝ)) v + (1 - α) * Ψ z' v = 1 := by
          have h1 : Ψ w' v = (Pi.single v (1 : ℝ) : Fin S.n → ℝ) v := congrFun hΨw' v
          rw [hLinW, map_add, map_smul, map_smul] at h1
          simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h1
        have hp1_eq1 : Ψ (Pi.single u'₀ (1 : ℝ)) v = 1 := by nlinarith
        have hp2_eq1 : Ψ z' v = 1 := by nlinarith
        have hΨu_eq : Ψ (Pi.single u'₀ (1 : ℝ)) = Pi.single v (1 : ℝ) :=
          hCarrCoordEqOne hΨu_simp.1 hΨu_simp.2.1 hp1_eq1
        have hΨz_eq : Ψ z' = Pi.single v (1 : ℝ) :=
          hCarrCoordEqOne hΨz_simp.1 hΨz_simp.2.1 hp2_eq1
        have hu_eq_z : Pi.single u'₀ (1 : ℝ) = z' :=
          hInj (hVertInCarr' u'₀) (hSimpInCarr' hc'_F hz'_simp) (hΨu_eq.trans hΨz_eq.symm)
        have hAtU : (Pi.single u'₀ (1 : ℝ) : Fin S'.n → ℝ) u'₀ = z' u'₀ := congrFun hu_eq_z u'₀
        simp [z'] at hAtU
      · exact heq1
    have hw'_eq_u : w' = Pi.single u'₀ (1 : ℝ) :=
      hCarrCoordEqOne hw'0 hw'1 hu'₀_eq1
    have hΨu_eq_v : Ψ (Pi.single u'₀ (1 : ℝ)) = Pi.single v (1 : ℝ) := by
      rwa [← hw'_eq_u]
    have hRefEq : refVerts {v} = {u'₀} := by
      ext u'
      simp only [refVerts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        hSimpSing]
      constructor
      · intro hEq
        exact hSingleInj (hInj (hVertInCarr' u') (hVertInCarr' u'₀) (hEq.trans hΨu_eq_v.symm))
      · rintro rfl
        exact hΨu_eq_v
    rw [hRefEq, Finset.card_singleton]

  have hCoarseEdgeEuler : ∀ e ∈ S.edgeSet,
      ((refVerts e).card : ℤ) - ((refSimps S'.edgeSet e).card : ℤ) = 1 := by
    intro e he
    obtain ⟨he_card2, c₀_e, hc₀_e, he_sub_c₀⟩ := (hEdgeIff e).mp he
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp he_card2
    let V_e : Finset (Fin S'.n) := refVerts {a, b}
    let E_e : Finset (Finset (Fin S'.n)) := refSimps S'.edgeSet {a, b}
    change (V_e.card : ℤ) - (E_e.card : ℤ) = 1
    let γ_e : ℝ → (Fin S.n → ℝ) := segPt a b
    have hγ_eval : ∀ r : ℝ, γ_e r b = r := fun r => hSegEvalB hab r
    have hCont_γe : Continuous γ_e :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    let t_coord : Fin S'.n → ℝ := fun u' => Ψ (Pi.single u' (1 : ℝ)) b
    have hInj_t : Set.InjOn t_coord ↑V_e := by
      intro u'₁ hu'₁ u'₂ hu'₂ hEqT
      have h1 : Ψ (Pi.single u'₁ (1 : ℝ)) ∈ zhSimplexCarrier S.n {a, b} :=
        (Finset.mem_filter.mp hu'₁).2
      have h2 : Ψ (Pi.single u'₂ (1 : ℝ)) ∈ zhSimplexCarrier S.n {a, b} :=
        (Finset.mem_filter.mp hu'₂).2
      have hPsiEq : Ψ (Pi.single u'₁ (1 : ℝ)) = Ψ (Pi.single u'₂ (1 : ℝ)) := by
        rw [((hMemSimpPair hab _).mp h1).2, ((hMemSimpPair hab _).mp h2).2]
        exact congrArg (segPt a b) hEqT
      exact hSingleInj (hInj (hVertInCarr' u'₁) (hVertInCarr' u'₂) hPsiEq)
    have hVe_card_ge2 : 2 ≤ V_e.card := by
      obtain ⟨u'_a, hu'_a_eq⟩ := Finset.card_eq_one.mp (hCoarseVertCard a)
      obtain ⟨u'_b, hu'_b_eq⟩ := Finset.card_eq_one.mp (hCoarseVertCard b)
      have ha_mem : u'_a ∈ refVerts {a} := by rw [hu'_a_eq]; simp
      have hb_mem : u'_b ∈ refVerts {b} := by rw [hu'_b_eq]; simp
      have ha_psi : Ψ (Pi.single u'_a (1 : ℝ)) = Pi.single a (1 : ℝ) :=
        (hSimpSing a _).mp (Finset.mem_filter.mp ha_mem).2
      have hb_psi : Ψ (Pi.single u'_b (1 : ℝ)) = Pi.single b (1 : ℝ) :=
        (hSimpSing b _).mp (Finset.mem_filter.mp hb_mem).2
      have ha_Ve : u'_a ∈ V_e := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hSimpMono (by simp) (Finset.mem_filter.mp ha_mem).2⟩
      have hb_Ve : u'_b ∈ V_e := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hSimpMono (by simp) (Finset.mem_filter.mp hb_mem).2⟩
      have huab_ne : u'_a ≠ u'_b := by
        intro hEq
        have hEqPsi : (Pi.single a (1 : ℝ) : Fin S.n → ℝ) = Pi.single b (1 : ℝ) := by
          rw [← ha_psi, ← hb_psi, hEq]
        exact hab (hSingleInj hEqPsi)
      have hPairSub : ({u'_a, u'_b} : Finset (Fin S'.n)) ⊆ V_e :=
        Finset.insert_subset_iff.mpr ⟨ha_Ve, Finset.singleton_subset_iff.mpr hb_Ve⟩
      calc 2 = ({u'_a, u'_b} : Finset (Fin S'.n)).card := (Finset.card_pair huab_ne).symm
        _ ≤ V_e.card := Finset.card_le_card hPairSub
    let K_e : Set (Fin S.n → ℝ) := ⋃ e' ∈ E_e, Ψ '' zhSimplexCarrier S'.n e'
    have hGenHit : ∀ s ∈ Set.Ioo (0 : ℝ) 1, s ∉ V_e.image t_coord → γ_e s ∈ K_e := by
      rintro s ⟨hs0, hs1⟩ hs_not_img
      have hγ_simp : γ_e s ∈ zhSimplexCarrier S.n {a, b} :=
        (hMemSimpPair hab (γ_e s)).mpr
          ⟨by rw [hγ_eval s]; exact ⟨le_of_lt hs0, le_of_lt hs1⟩, by rw [hγ_eval s]⟩
      have hγ_carr : γ_e s ∈ Ψ '' S'.carrier := by
        rw [hCarr]
        exact hSimpInCarr hc₀_e (hSimpMono he_sub_c₀ hγ_simp)
      rcases hγ_carr with ⟨w', ⟨f', hf', hw'_c'⟩, hΨw'⟩
      let c' : Finset (Fin S'.n) := pbtcTriFinset f'
      have hc'_F : c' ∈ F' := List.mem_toFinset.mpr (List.mem_map_of_mem hf')
      rcases hw'_c' with ⟨hw'0, hw'1, hw's⟩
      let σ' : Finset (Fin S'.n) := c'.filter (fun j => 0 < w' j)
      have hw'_σ : w' ∈ zhSimplexCarrier S'.n σ' := by
        refine ⟨hw'0, hw'1, fun j hj => ?_⟩
        by_cases hjc : j ∈ c'
        · have hnlt : ¬ (0 < w' j) := fun hpos => hj (Finset.mem_filter.mpr ⟨hjc, hpos⟩)
          linarith [hw'0 j]
        · exact hw's j hjc
      have hσ_ne : σ'.Nonempty := by
        by_contra hEmpty
        rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
        have hSum0 : ∑ j : Fin S'.n, w' j = 0 := Finset.sum_eq_zero fun j _ => by
          refine hw'_σ.2.2 j ?_
          rw [hEmpty]; simp
        linarith
      have hσ_sub_c' : σ' ⊆ c' := Finset.filter_subset _ c'
      have hσ_verts_ab : ∀ u' ∈ σ', Ψ (Pi.single u' (1 : ℝ)) ∈ zhSimplexCarrier S.n {a, b} := by
        intro u' hu'
        rcases hPsiVertInCarr u' with ⟨f_u, _hf_u, hu_nn, hu_sum1, _⟩
        refine ⟨hu_nn, hu_sum1, fun i hi_ab => ?_⟩
        have hγ_i0 : γ_e s i = 0 := hγ_simp.2.2 i hi_ab
        have hSumI : ∑ v' ∈ σ', w' v' * Ψ (Pi.single v' (1 : ℝ)) i = 0 := by
          have hEval := congrFun (hPsiSimp σ' w' hw'_σ) i
          rw [hΨw', hγ_i0, Finset.sum_apply] at hEval
          simpa [Pi.smul_apply, smul_eq_mul] using hEval.symm
        have hTerm0 : w' u' * Ψ (Pi.single u' (1 : ℝ)) i = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun v' hv' => mul_nonneg
            (le_of_lt (Finset.mem_filter.mp hv').2)
            ((hPsiVertInCarr v').choose_spec.2.1 i))).mp hSumI u' hu'
        have hw'_pos : 0 < w' u' := (Finset.mem_filter.mp hu').2
        nlinarith
      have hσ_le3 : σ'.card ≤ 3 := by
        calc σ'.card ≤ c'.card := Finset.card_le_card hσ_sub_c'
          _ = 3 := hCard3' f' hf'
      have hσ_card2 : σ'.card = 2 := by
        have hpos : 1 ≤ σ'.card := Finset.card_pos.mpr hσ_ne
        by_contra hne2
        have h13 : σ'.card = 1 ∨ σ'.card = 3 := by omega
        rcases h13 with hc1 | hc3
        · obtain ⟨u'₀, hu'₀_eq⟩ := Finset.card_eq_one.mp hc1
          have hu'₀_σ : u'₀ ∈ σ' := by rw [hu'₀_eq]; simp
          have hw'_eq : w' = Pi.single u'₀ (1 : ℝ) :=
            (hSimpSing u'₀ w').mp (hu'₀_eq ▸ hw'_σ)
          have hu'₀_Ve : u'₀ ∈ V_e :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ_verts_ab u'₀ hu'₀_σ⟩
          have hs_eq : t_coord u'₀ = s := by
            dsimp only [t_coord]
            rw [← hw'_eq, hΨw', hγ_eval s]
          exact hs_not_img (Finset.mem_image.mpr ⟨u'₀, hu'₀_Ve, hs_eq⟩)
        · exact hNoCard3InPair hab hc'_F hσ_sub_c' hc3 hσ_verts_ab
      have hσ_edge : σ' ∈ S'.edgeSet := (hEdgeIff' σ').mpr ⟨hσ_card2, c', hc'_F, hσ_sub_c'⟩
      have hσ_Ee : σ' ∈ E_e := Finset.mem_filter.mpr ⟨hσ_edge, (hImgSubIff σ' {a, b}).mpr hσ_verts_ab⟩
      exact Set.mem_iUnion₂.mpr ⟨σ', hσ_Ee, w', hw'_σ, hΨw'⟩
    have hClosed_Ke : IsClosed K_e :=
      (E_e.finite_toSet.isCompact_biUnion fun e' _ => (hSimpCompact S'.n e').image hContΨ).isClosed
    have hIcc_in_Ke : ∀ s₀ ∈ Set.Icc (0 : ℝ) 1, γ_e s₀ ∈ K_e := by
      intro s₀ hs₀
      have hClosedPre : IsClosed (γ_e ⁻¹' K_e) := hClosed_Ke.preimage hCont_γe
      suffices hs₀_cl : s₀ ∈ closure (γ_e ⁻¹' K_e) from
        (IsClosed.closure_subset_iff hClosedPre).mpr Set.Subset.rfl hs₀_cl
      rw [Metric.mem_closure_iff]
      intro ε hε
      let M : ℕ := V_e.card + 1
      let δ : ℝ := min (ε / 2) (1 / 4)
      have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
      have hδ_eps : δ ≤ ε / 2 := min_le_left _ _
      have hδ_14 : δ ≤ 1 / 4 := min_le_right _ _
      have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by linarith
      have hM1_ne : (M : ℝ) + 1 ≠ 0 := ne_of_gt hM1_pos
      let q_pt : Fin M → ℝ := fun k =>
        if s₀ ≤ 1 / 2 then s₀ + (((k.val : ℝ) + 1) / ((M : ℝ) + 1)) * δ
        else s₀ - (((k.val : ℝ) + 1) / ((M : ℝ) + 1)) * δ
      have hInj_q : Function.Injective q_pt := by
        intro k₁ k₂ hEq
        dsimp only [q_pt] at hEq
        have hδ_ne : δ ≠ 0 := ne_of_gt hδ_pos
        split_ifs at hEq
        · have h1 : (((k₁.val : ℝ) + 1) / ((M : ℝ) + 1)) * δ =
              (((k₂.val : ℝ) + 1) / ((M : ℝ) + 1)) * δ := by linarith
          have h2 : ((k₁.val : ℝ) + 1) / ((M : ℝ) + 1) =
              ((k₂.val : ℝ) + 1) / ((M : ℝ) + 1) := mul_right_cancel₀ hδ_ne h1
          have h3 : (k₁.val : ℝ) + 1 = (k₂.val : ℝ) + 1 := by
            have := congrArg (· * ((M : ℝ) + 1)) h2
            simpa [div_mul_cancel₀ _ hM1_ne] using this
          have h4 : (k₁.val : ℝ) = (k₂.val : ℝ) := by linarith
          exact Fin.ext (Nat.cast_injective h4)
        · have h1 : (((k₁.val : ℝ) + 1) / ((M : ℝ) + 1)) * δ =
              (((k₂.val : ℝ) + 1) / ((M : ℝ) + 1)) * δ := by linarith
          have h2 : ((k₁.val : ℝ) + 1) / ((M : ℝ) + 1) =
              ((k₂.val : ℝ) + 1) / ((M : ℝ) + 1) := mul_right_cancel₀ hδ_ne h1
          have h3 : (k₁.val : ℝ) + 1 = (k₂.val : ℝ) + 1 := by
            have := congrArg (· * ((M : ℝ) + 1)) h2
            simpa [div_mul_cancel₀ _ hM1_ne] using this
          have h4 : (k₁.val : ℝ) = (k₂.val : ℝ) := by linarith
          exact Fin.ext (Nat.cast_injective h4)
      have hNotSub : ¬ ((Finset.univ : Finset (Fin M)).image q_pt ⊆ V_e.image t_coord) := by
        intro hSub
        have hCardQ : ((Finset.univ : Finset (Fin M)).image q_pt).card = M := by
          rw [Finset.card_image_of_injective _ hInj_q, Finset.card_univ, Fintype.card_fin]
        have hCardT : (V_e.image t_coord).card ≤ V_e.card := Finset.card_image_le
        have hLe := Finset.card_le_card hSub
        omega
      obtain ⟨x_hit, hx_in_Q, hx_not_T⟩ := Finset.not_subset.mp hNotSub
      rcases Finset.mem_image.mp hx_in_Q with ⟨k, _, rfl⟩
      let θ : ℝ := ((k.val : ℝ) + 1) / ((M : ℝ) + 1)
      have hk0 : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg k.val
      have hθ_pos : 0 < θ := div_pos (by linarith) hM1_pos
      have hθ_lt1 : θ < 1 := by
        rw [div_lt_one hM1_pos]
        have hkM : (k.val : ℝ) < (M : ℝ) := Nat.cast_lt.mpr k.isLt
        linarith
      have hθδ_pos : 0 < θ * δ := mul_pos hθ_pos hδ_pos
      have hθδ_lt : θ * δ < δ := by nlinarith
      have hq_Ioo_dist : q_pt k ∈ Set.Ioo (0 : ℝ) 1 ∧ dist s₀ (q_pt k) < ε := by
        rcases hs₀ with ⟨hs₀_0, hs₀_1⟩
        rw [Real.dist_eq]
        dsimp only [q_pt]
        change (if s₀ ≤ 1 / 2 then s₀ + θ * δ else s₀ - θ * δ) ∈ Set.Ioo (0 : ℝ) 1 ∧
          |s₀ - (if s₀ ≤ 1 / 2 then s₀ + θ * δ else s₀ - θ * δ)| < ε
        split_ifs with hs_half
        · refine ⟨⟨by linarith, by linarith⟩, ?_⟩
          rw [show s₀ - (s₀ + θ * δ) = -(θ * δ) by ring, abs_neg, abs_of_pos hθδ_pos]
          linarith
        · refine ⟨⟨by linarith, by linarith⟩, ?_⟩
          rw [show s₀ - (s₀ - θ * δ) = θ * δ by ring, abs_of_pos hθδ_pos]
          linarith
      exact ⟨q_pt k, hGenHit (q_pt k) hq_Ioo_dist.1 hx_not_T, hq_Ioo_dist.2⟩
    let m : ℕ := V_e.card
    let T_pts : Finset ℝ := V_e.image t_coord
    have hTpts_card : T_pts.card = m := Finset.card_image_of_injOn hInj_t
    let φ_ord : Fin m ≃o ↥T_pts := T_pts.orderIsoOfFin hTpts_card
    let t_ord : Fin m → ℝ := fun r => (φ_ord r).1
    have hStrict_t : StrictMono t_ord := fun r₁ r₂ hlt => φ_ord.strictMono hlt
    have hMono_t : Monotone t_ord := hStrict_t.monotone
    have hExVert : ∀ r : Fin m, ∃ u' ∈ V_e, t_coord u' = t_ord r :=
      fun r => Finset.mem_image.mp (φ_ord r).2
    let v_ord : Fin m → Fin S'.n := fun r => Classical.choose (hExVert r)
    have hv_ord_mem : ∀ r : Fin m, v_ord r ∈ V_e :=
      fun r => (Classical.choose_spec (hExVert r)).1
    have hv_ord_t : ∀ r : Fin m, t_coord (v_ord r) = t_ord r :=
      fun r => (Classical.choose_spec (hExVert r)).2
    have hInj_v : Function.Injective v_ord := by
      intro r₁ r₂ hEq
      have hEqT : t_ord r₁ = t_ord r₂ := by rw [← hv_ord_t r₁, hEq, hv_ord_t r₂]
      exact hStrict_t.injective hEqT
    have hSurj_v : ∀ u' ∈ V_e, ∃ r : Fin m, v_ord r = u' := by
      intro u' hu'
      let r : Fin m := φ_ord.symm ⟨t_coord u', Finset.mem_image_of_mem t_coord hu'⟩
      refine ⟨r, hInj_t (hv_ord_mem r) hu' ?_⟩
      rw [hv_ord_t r]
      change (φ_ord (φ_ord.symm ⟨t_coord u', _⟩)).1 = t_coord u'
      rw [φ_ord.apply_symm_apply]
    let segEdge : Fin (m - 1) → Finset (Fin S'.n) :=
      fun j => {v_ord ⟨j.val, by omega⟩, v_ord ⟨j.val + 1, by omega⟩}
    have hInj_seg : Function.Injective segEdge := by
      intro j₁ j₂ hEq
      let p₁ : Fin m := ⟨j₁.val, by omega⟩
      let q₁ : Fin m := ⟨j₁.val + 1, by omega⟩
      let p₂ : Fin m := ⟨j₂.val, by omega⟩
      let q₂ : Fin m := ⟨j₂.val + 1, by omega⟩
      have hp_in : v_ord p₁ ∈ ({v_ord p₂, v_ord q₂} : Finset (Fin S'.n)) := by
        change v_ord p₁ ∈ segEdge j₂
        rw [← hEq]
        simp [segEdge, p₁]
      have hq_in : v_ord q₁ ∈ ({v_ord p₂, v_ord q₂} : Finset (Fin S'.n)) := by
        change v_ord q₁ ∈ segEdge j₂
        rw [← hEq]
        simp [segEdge, q₁]
      have hp_cases : j₁.val = j₂.val ∨ j₁.val = j₂.val + 1 := by
        rcases Finset.mem_insert.mp hp_in with h1 | h2
        · have hv := congrArg Fin.val (hInj_v h1)
          exact Or.inl hv
        · have hv := congrArg Fin.val (hInj_v (Finset.mem_singleton.mp h2))
          exact Or.inr hv
      have hq_cases : j₁.val + 1 = j₂.val ∨ j₁.val + 1 = j₂.val + 1 := by
        rcases Finset.mem_insert.mp hq_in with h1 | h2
        · have hv := congrArg Fin.val (hInj_v h1)
          exact Or.inl hv
        · have hv := congrArg Fin.val (hInj_v (Finset.mem_singleton.mp h2))
          exact Or.inr hv
      exact Fin.ext (by omega)
    have hEe_sub_seg : E_e ⊆ Finset.univ.image segEdge := by
      intro e' he'
      rcases Finset.mem_filter.mp he' with ⟨he'_S, he'_img⟩
      obtain ⟨he'_card2, c'₀, hc'₀_F, he'_sub_c'⟩ := (hEdgeIff' e').mp he'_S
      have he'_verts : ∀ u' ∈ e', u' ∈ V_e := fun u' hu' =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hImgSubIff e' {a, b}).mp he'_img u' hu'⟩
      obtain ⟨x', y', hxy', rfl⟩ := Finset.card_eq_two.mp he'_card2
      obtain ⟨r₁, rfl⟩ := hSurj_v x' (he'_verts x' (by simp))
      obtain ⟨r₂, rfl⟩ := hSurj_v y' (he'_verts y' (by simp))
      have hr_ne : r₁ ≠ r₂ := fun h => hxy' (congrArg v_ord h)
      have hOrdered : ∃ p q : Fin m, p < q ∧
          ({v_ord r₁, v_ord r₂} : Finset (Fin S'.n)) = {v_ord p, v_ord q} := by
        rcases lt_or_gt_of_ne hr_ne with hlt | hgt
        · exact ⟨r₁, r₂, hlt, rfl⟩
        · exact ⟨r₂, r₁, hgt, Finset.pair_comm _ _⟩
      obtain ⟨p, q, hpq, hPairEq⟩ := hOrdered
      rw [hPairEq] at he'_sub_c' ⊢
      have hAdj : q.val = p.val + 1 := by
        by_contra hNotAdj
        have hp1_lt_q : p.val + 1 < q.val := by omega
        let r_mid : Fin m := ⟨p.val + 1, by omega⟩
        have hp_lt_mid : p < r_mid := Fin.mk_lt_mk.mpr (by omega)
        have hmid_lt_q : r_mid < q := Fin.mk_lt_mk.mpr hp1_lt_q
        have ht_pm : Ψ (Pi.single (v_ord p) (1 : ℝ)) b < Ψ (Pi.single (v_ord r_mid) (1 : ℝ)) b := by
          change t_coord (v_ord p) < t_coord (v_ord r_mid)
          rw [hv_ord_t, hv_ord_t]
          exact hStrict_t hp_lt_mid
        have ht_mq : Ψ (Pi.single (v_ord r_mid) (1 : ℝ)) b < Ψ (Pi.single (v_ord q) (1 : ℝ)) b := by
          change t_coord (v_ord r_mid) < t_coord (v_ord q)
          rw [hv_ord_t, hv_ord_t]
          exact hStrict_t hmid_lt_q
        exact hNoBetweenOnPair hab hc'₀_F
          (he'_sub_c' (by simp)) (he'_sub_c' (by simp))
          (Finset.mem_filter.mp (hv_ord_mem p)).2
          (Finset.mem_filter.mp (hv_ord_mem r_mid)).2
          (Finset.mem_filter.mp (hv_ord_mem q)).2
          ht_pm ht_mq
      have hj_lt : p.val < m - 1 := by have := q.isLt; omega
      refine Finset.mem_image.mpr ⟨⟨p.val, hj_lt⟩, Finset.mem_univ _, ?_⟩
      dsimp only [segEdge]
      have hq_ext : (⟨p.val + 1, by omega⟩ : Fin m) = q := Fin.ext hAdj.symm
      rw [hq_ext]
    have hEe_eq_seg : E_e = Finset.univ.image segEdge := by
      refine Finset.Subset.antisymm hEe_sub_seg ?_
      intro e' he'_seg
      rcases Finset.mem_image.mp he'_seg with ⟨j, _, rfl⟩
      let p : Fin m := ⟨j.val, by omega⟩
      let q : Fin m := ⟨j.val + 1, by omega⟩
      have hp_lt_q : p < q := Fin.mk_lt_mk.mpr (by omega)
      have htp_lt_tq : t_ord p < t_ord q := hStrict_t hp_lt_q
      have htp_Icc : t_ord p ∈ Set.Icc (0 : ℝ) 1 := by
        rw [← hv_ord_t p]
        exact ((hMemSimpPair hab _).mp (Finset.mem_filter.mp (hv_ord_mem p)).2).1
      have htq_Icc : t_ord q ∈ Set.Icc (0 : ℝ) 1 := by
        rw [← hv_ord_t q]
        exact ((hMemSimpPair hab _).mp (Finset.mem_filter.mp (hv_ord_mem q)).2).1
      let s_mid : ℝ := (t_ord p + t_ord q) / 2
      have hsmid_Icc : s_mid ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by dsimp [s_mid]; linarith [htp_Icc.1, htq_Icc.1],
         by dsimp [s_mid]; linarith [htp_Icc.2, htq_Icc.2]⟩
      have hMidHit : γ_e s_mid ∈ K_e := hIcc_in_Ke s_mid hsmid_Icc
      rcases Set.mem_iUnion₂.mp hMidHit with ⟨e', he'_Ee, z', hz'_e', hΨz'⟩
      rcases Finset.mem_image.mp (hEe_sub_seg he'_Ee) with ⟨j', _, rfl⟩
      let p' : Fin m := ⟨j'.val, by omega⟩
      let q' : Fin m := ⟨j'.val + 1, by omega⟩
      have hpq'_ne : v_ord p' ≠ v_ord q' := fun h => by
        have := congrArg Fin.val (hInj_v h)
        dsimp [p', q'] at this
        omega
      change z' ∈ zhSimplexCarrier S'.n {v_ord p', v_ord q'} at hz'_e'
      have hz'_sum1 : z' (v_ord p') + z' (v_ord q') = 1 := by
        rw [← hz'_e'.2.1,
          ← Finset.sum_subset (Finset.subset_univ {v_ord p', v_ord q'}) (fun u' _ hu' => hz'_e'.2.2 u' hu'),
          Finset.sum_pair hpq'_ne]
      have hMidConv : z' (v_ord p') * t_ord p' + z' (v_ord q') * t_ord q' = s_mid := by
        have h1 := congrFun (hPsiSimp {v_ord p', v_ord q'} z' hz'_e') b
        rw [hΨz', hγ_eval s_mid, Finset.sum_pair hpq'_ne] at h1
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, t_coord, hv_ord_t] using h1.symm
      have hz_p0 : 0 ≤ z' (v_ord p') := hz'_e'.1 (v_ord p')
      have hz_q0 : 0 ≤ z' (v_ord q') := hz'_e'.1 (v_ord q')
      have htp'_lt_tq' : t_ord p' < t_ord q' := hStrict_t (Fin.mk_lt_mk.mpr (by omega))
      have htp'_le_mid : t_ord p' ≤ s_mid := by
        calc t_ord p' = (z' (v_ord p') + z' (v_ord q')) * t_ord p' := by rw [hz'_sum1, one_mul]
          _ = z' (v_ord p') * t_ord p' + z' (v_ord q') * t_ord p' := by ring
          _ ≤ z' (v_ord p') * t_ord p' + z' (v_ord q') * t_ord q' :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_of_lt htp'_lt_tq') hz_q0)
          _ = s_mid := hMidConv
      have hmid_le_tq' : s_mid ≤ t_ord q' := by
        calc s_mid = z' (v_ord p') * t_ord p' + z' (v_ord q') * t_ord q' := hMidConv.symm
          _ ≤ z' (v_ord p') * t_ord q' + z' (v_ord q') * t_ord q' :=
              add_le_add (mul_le_mul_of_nonneg_left (le_of_lt htp'_lt_tq') hz_p0) le_rfl
          _ = (z' (v_ord p') + z' (v_ord q')) * t_ord q' := by ring
          _ = t_ord q' := by rw [hz'_sum1, one_mul]
      have hj_eq : j = j' := by
        apply Fin.ext
        by_contra hne_j
        rcases lt_or_gt_of_ne hne_j with hlt_j | hgt_j
        · have hq_le_p' : q ≤ p' := Fin.mk_le_mk.mpr (by omega)
          have htq_le_tp' : t_ord q ≤ t_ord p' := hMono_t hq_le_p'
          dsimp [s_mid] at htp'_le_mid
          linarith
        · have hq'_le_p : q' ≤ p := Fin.mk_le_mk.mpr (by omega)
          have htq'_le_tp : t_ord q' ≤ t_ord p := hMono_t hq'_le_p
          dsimp [s_mid] at hmid_le_tq'
          linarith
      rwa [hj_eq]
    have hEe_card : E_e.card = m - 1 := by
      rw [hEe_eq_seg, Finset.card_image_of_injective _ hInj_seg, Finset.card_univ, Fintype.card_fin]
    rw [hEe_card]
    dsimp only [m] at hVe_card_ge2 ⊢
    omega

  
  
  
  have hCoarseTriEuler : ∀ c ∈ F,
      ((refVerts c).card : ℤ) - ((refSimps S'.edgeSet c).card : ℤ) +
      ((refSimps F' c).card : ℤ) = 1 := by
    intro c hc
    have hc_card3 : c.card = 3 := hF_card3 c hc
    let V_c : Finset (Fin S'.n) := refVerts c
    let E_c : Finset (Finset (Fin S'.n)) := refSimps S'.edgeSet c
    let T_c : Finset (Finset (Fin S'.n)) := refSimps F' c
    change (V_c.card : ℤ) - (E_c.card : ℤ) + (T_c.card : ℤ) = 1
    let b_c : Fin S.n → ℝ := fun i => if i ∈ c then (1 / 3 : ℝ) else 0
    have hbc_simp : b_c ∈ zhSimplexCarrier S.n c := by
      refine ⟨fun i => ?_, ?_, fun i hic => ?_⟩
      · dsimp only [b_c]; split_ifs <;> norm_num
      · dsimp only [b_c]
        rw [← Finset.sum_subset (Finset.subset_univ c) (fun i _ hic => by simp [hic])]
        have hCon : (∑ i ∈ c, (if i ∈ c then (1 / 3 : ℝ) else 0)) = ∑ _i ∈ c, (1 / 3 : ℝ) :=
          Finset.sum_congr rfl fun i hi => by simp [hi]
        rw [hCon, Finset.sum_const, hc_card3]
        norm_num
      · dsimp only [b_c]; simp [hic]
    let K_carr : Set (Fin S'.n → ℝ) := ⋃ c' ∈ T_c, zhSimplexCarrier S'.n c'
    let K_c : Set (Fin S.n → ℝ) := ⋃ c' ∈ T_c, Ψ '' zhSimplexCarrier S'.n c'
    have hKcarr_sub : K_carr ⊆ S'.carrier := by
      rintro w' hw'
      rcases Set.mem_iUnion₂.mp hw' with ⟨c', hc'_Tc, hw'_c'⟩
      exact hSimpInCarr' (Finset.mem_filter.mp hc'_Tc).1 hw'_c'
    have hImg_Kcarr : Ψ '' K_carr = K_c := by
      ext y
      simp only [K_carr, K_c, Set.mem_image, Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨w', ⟨c', hc', hw'⟩, rfl⟩
        exact ⟨c', hc', w', hw', rfl⟩
      · rintro ⟨c', hc', w', hw', rfl⟩
        exact ⟨w', ⟨c', hc', hw'⟩, rfl⟩
    have hKc_sub : K_c ⊆ zhSimplexCarrier S.n c := by
      rintro y hy
      rcases Set.mem_iUnion₂.mp hy with ⟨c', hc'_Tc, hy_img⟩
      exact (Finset.mem_filter.mp hc'_Tc).2 hy_img
    have hPertHit : ∀ w ∈ zhSimplexCarrier S.n c, ∀ θ ∈ Set.Ioc (0 : ℝ) 1,
        (1 - θ) • w + θ • b_c ∈ K_c := by
      rintro w ⟨hw0, hw1, hws⟩ θ ⟨hθ_pos, hθ_le1⟩
      let w_θ : Fin S.n → ℝ := (1 - θ) • w + θ • b_c
      have hwθ_simp : w_θ ∈ zhSimplexCarrier S.n c := by
        refine ⟨fun i => ?_, ?_, fun i hic => ?_⟩
        · dsimp only [w_θ]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          exact add_nonneg (mul_nonneg (by linarith) (hw0 i))
            (mul_nonneg (le_of_lt hθ_pos) (hbc_simp.1 i))
        · dsimp only [w_θ]
          have hSum : (∑ i : Fin S.n, ((1 - θ) • w + θ • b_c) i) =
              (1 - θ) * (∑ i : Fin S.n, w i) + θ * (∑ i : Fin S.n, b_c i) := by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
              ← Finset.mul_sum]
          rw [hSum, hw1, hbc_simp.2.1]
          ring
        · dsimp only [w_θ]
          simp [hws i hic, hbc_simp.2.2 i hic]
      have hwθ_img : w_θ ∈ Ψ '' S'.carrier := by
        rw [hCarr]
        exact hSimpInCarr hc hwθ_simp
      rcases hwθ_img with ⟨z', ⟨f', hf', hz'_c'⟩, hΨz'⟩
      let c' : Finset (Fin S'.n) := pbtcTriFinset f'
      have hc'_F : c' ∈ F' := List.mem_toFinset.mpr (List.mem_map_of_mem hf')
      obtain ⟨f₁, hf₁, hSub_f₁⟩ := hTri f' hf'
      let c₁ : Finset (Fin S.n) := pbtcTriFinset f₁
      have hc₁_F : c₁ ∈ F := List.mem_toFinset.mpr (List.mem_map_of_mem hf₁)
      have hwθ_in_c₁ : w_θ ∈ zhSimplexCarrier S.n c₁ := by
        rw [← hΨz']
        exact hSub_f₁ (Set.mem_image_of_mem Ψ hz'_c')
      have hc_sub_c₁ : c ⊆ c₁ := by
        intro i hic
        have hwθ_pos : 0 < w_θ i := by
          dsimp only [w_θ, b_c]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hic, ↓reduceIte]
          have h1 : 0 ≤ (1 - θ) * w i := mul_nonneg (by linarith) (hw0 i)
          linarith
        by_contra hnc₁
        linarith [hwθ_in_c₁.2.2 i hnc₁]
      have hc_eq_c₁ : c = c₁ :=
        Finset.eq_of_subset_of_card_le hc_sub_c₁ (by rw [hCard3 f₁ hf₁, hc_card3])
      have hc'_Tc : c' ∈ T_c := Finset.mem_filter.mpr ⟨hc'_F, hc_eq_c₁ ▸ hSub_f₁⟩
      exact Set.mem_iUnion₂.mpr ⟨c', hc'_Tc, z', hz'_c', hΨz'⟩
    have hTc_ne : T_c.Nonempty := by
      have hHit1 := hPertHit b_c hbc_simp 1 ⟨by norm_num, le_rfl⟩
      rcases Set.mem_iUnion₂.mp hHit1 with ⟨c', hc'_Tc, _⟩
      exact ⟨c', hc'_Tc⟩
    have hClosed_Kc : IsClosed K_c :=
      (T_c.finite_toSet.isCompact_biUnion fun c' _ => (hSimpCompact S'.n c').image hContΨ).isClosed
    have hKc_eq : K_c = zhSimplexCarrier S.n c := by
      refine Set.Subset.antisymm hKc_sub fun w hw => ?_
      let g : ℝ → (Fin S.n → ℝ) := fun θ => (1 - θ) • w + θ • b_c
      have hCont_g : Continuous g :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      have hClosedPre : IsClosed (g ⁻¹' K_c) := hClosed_Kc.preimage hCont_g
      have hIoc_sub : Set.Ioc (0 : ℝ) 1 ⊆ g ⁻¹' K_c := fun θ hθ => hPertHit w hw θ hθ
      have hZeroCl : (0 : ℝ) ∈ closure (Set.Ioc (0 : ℝ) 1) := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        refine ⟨min (ε / 2) 1, ⟨lt_min (by linarith) (by norm_num), min_le_right _ _⟩, ?_⟩
        rw [Real.dist_eq, zero_sub, abs_neg,
          abs_of_pos (lt_min (by linarith) (by norm_num))]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have h0_mem : (0 : ℝ) ∈ g ⁻¹' K_c :=
        (IsClosed.closure_subset_iff hClosedPre).mpr hIoc_sub hZeroCl
      change g 0 ∈ K_c at h0_mem
      have hg0 : g 0 = w := by dsimp [g]; simp
      rwa [hg0] at h0_mem
    have hBiUnionV : T_c.biUnion id = V_c := by
      ext u'
      simp only [Finset.mem_biUnion, id_eq, V_c, refVerts, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨c', hc'_Tc, hu'_c'⟩
        exact (Finset.mem_filter.mp hc'_Tc).2
          (Set.mem_image_of_mem Ψ (hSingleSimp u' c' hu'_c'))
      · intro hΨu
        have hInImg : Ψ (Pi.single u' (1 : ℝ)) ∈ Ψ '' K_carr := by
          rwa [hImg_Kcarr, hKc_eq]
        rcases hInImg with ⟨z', hz'_Kcarr, hEqPsi⟩
        have hz'_eq : z' = Pi.single u' (1 : ℝ) :=
          hInj (hKcarr_sub hz'_Kcarr) (hVertInCarr' u') hEqPsi
        rcases Set.mem_iUnion₂.mp hz'_Kcarr with ⟨c', hc'_Tc, hz'_c'⟩
        refine ⟨c', hc'_Tc, ?_⟩
        by_contra hnc'
        have h0 : z' u' = 0 := hz'_c'.2.2 u' hnc'
        rw [hz'_eq] at h0
        simp at h0
    have hBiUnionE : T_c.biUnion (fun s => s.powersetCard 2) = E_c := by
      ext e'
      simp only [Finset.mem_biUnion, Finset.mem_powersetCard, E_c, refSimps, Finset.mem_filter]
      constructor
      · rintro ⟨c', hc'_Tc, he'_sub, he'_card2⟩
        rcases Finset.mem_filter.mp hc'_Tc with ⟨hc'_F, hc'_img⟩
        exact ⟨(hEdgeIff' e').mpr ⟨he'_card2, c', hc'_F, he'_sub⟩,
          (Set.image_mono (hSimpMono he'_sub)).trans hc'_img⟩
      · rintro ⟨he'_S, he'_img⟩
        obtain ⟨he'_card2, c'₀, hc'₀_F, he'_sub_c'₀⟩ := (hEdgeIff' e').mp he'_S
        obtain ⟨x', y', hxy', he'_eq⟩ := Finset.card_eq_two.mp he'_card2
        have hx' : x' ∈ e' := by rw [he'_eq]; simp
        have hy' : y' ∈ e' := by rw [he'_eq]; simp
        let m_e' : Fin S'.n → ℝ :=
          (1 / 2 : ℝ) • Pi.single x' (1 : ℝ) + (1 / 2 : ℝ) • Pi.single y' (1 : ℝ)
        have hme'_simp : m_e' ∈ zhSimplexCarrier S'.n e' := by
          refine ⟨fun j => ?_, ?_, fun j hje => ?_⟩
          · dsimp only [m_e']
            simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
            split_ifs <;> norm_num
          · dsimp only [m_e']
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
              ← Finset.mul_sum]
            have h1 : ∑ j : Fin S'.n, (Pi.single x' (1 : ℝ) : Fin S'.n → ℝ) j = 1 := by simp
            have h2 : ∑ j : Fin S'.n, (Pi.single y' (1 : ℝ) : Fin S'.n → ℝ) j = 1 := by simp
            rw [h1, h2]
            norm_num
          · have hnx : j ≠ x' := fun h => hje (h ▸ hx')
            have hny : j ≠ y' := fun h => hje (h ▸ hy')
            dsimp only [m_e']
            simp [hnx, hny]
        have hme'_carr : m_e' ∈ S'.carrier :=
          hSimpInCarr' hc'₀_F (hSimpMono he'_sub_c'₀ hme'_simp)
        have hΨm_in : Ψ m_e' ∈ Ψ '' K_carr := by
          rw [hImg_Kcarr, hKc_eq]
          exact he'_img (Set.mem_image_of_mem Ψ hme'_simp)
        rcases hΨm_in with ⟨z', hz'_Kcarr, hEqPsi⟩
        have hz'_eq : z' = m_e' := hInj (hKcarr_sub hz'_Kcarr) hme'_carr hEqPsi
        rcases Set.mem_iUnion₂.mp hz'_Kcarr with ⟨c', hc'_Tc, hz'_c'⟩
        have hx'_c' : x' ∈ c' := by
          by_contra hnc'
          have h0 : z' x' = 0 := hz'_c'.2.2 x' hnc'
          rw [hz'_eq] at h0
          dsimp [m_e'] at h0
          simp [hxy'] at h0
        have hy'_c' : y' ∈ c' := by
          by_contra hnc'
          have h0 : z' y' = 0 := hz'_c'.2.2 y' hnc'
          rw [hz'_eq] at h0
          dsimp [m_e'] at h0
          simp [hxy'.symm] at h0
        refine ⟨c', hc'_Tc, ?_, he'_card2⟩
        rw [he'_eq]
        exact Finset.insert_subset_iff.mpr ⟨hx'_c', Finset.singleton_subset_iff.mpr hy'_c'⟩
    obtain ⟨v₀, v₁, v₂, hv01, hv02, hv12, hc_eq⟩ := Finset.card_eq_three.mp hc_card3
    let π_c : (Fin S.n → ℝ) → ℝ × ℝ := fun y => (y v₁, y v₂)
    let lift_c : ℝ × ℝ → (Fin S.n → ℝ) := fun p =>
      (1 - p.1 - p.2) • Pi.single v₀ (1 : ℝ) +
      p.1 • Pi.single v₁ (1 : ℝ) +
      p.2 • Pi.single v₂ (1 : ℝ)
    let Q_std : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}
    have hni0 : v₀ ∉ ({v₁, v₂} : Finset (Fin S.n)) := by simp [hv01, hv02]
    have hSimpToQ : ∀ y ∈ zhSimplexCarrier S.n c, π_c y ∈ Q_std ∧ lift_c (π_c y) = y := by
      rintro y ⟨hy0, hy1, hys⟩
      have hSum3 : y v₀ + (y v₁ + y v₂) = 1 := by
        rw [← hy1, ← Finset.sum_subset (Finset.subset_univ c) (fun i _ hi => hys i hi),
          hc_eq, Finset.sum_insert hni0, Finset.sum_pair hv12]
      refine ⟨⟨hy0 v₁, hy0 v₂, by linarith [hy0 v₀]⟩, ?_⟩
      have hExp := hSimpExpand c y ⟨hy0, hy1, hys⟩
      rw [hc_eq, Finset.sum_insert hni0, Finset.sum_pair hv12] at hExp
      have hyv0 : y v₀ = 1 - y v₁ - y v₂ := by linarith
      dsimp only [lift_c, π_c]
      rw [← hyv0, add_assoc, ← hExp]
    have hQToSimp : ∀ p ∈ Q_std, lift_c p ∈ zhSimplexCarrier S.n c ∧ π_c (lift_c p) = p := by
      rintro ⟨p₁, p₂⟩ ⟨hp1, hp2, hp12⟩
      refine ⟨⟨fun i => ?_, ?_, fun i hic => ?_⟩, ?_⟩
      · dsimp only [lift_c]
        simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
        split_ifs <;> linarith
      · dsimp only [lift_c]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum]
        have h0 : ∑ i : Fin S.n, (Pi.single v₀ (1 : ℝ) : Fin S.n → ℝ) i = 1 := by simp
        have h1 : ∑ i : Fin S.n, (Pi.single v₁ (1 : ℝ) : Fin S.n → ℝ) i = 1 := by simp
        have h2 : ∑ i : Fin S.n, (Pi.single v₂ (1 : ℝ) : Fin S.n → ℝ) i = 1 := by simp
        rw [h0, h1, h2]
        ring
      · rw [hc_eq] at hic
        have hn0 : i ≠ v₀ := fun h => hic (by simp [h])
        have hn1 : i ≠ v₁ := fun h => hic (by simp [h])
        have hn2 : i ≠ v₂ := fun h => hic (by simp [h])
        dsimp only [lift_c]
        simp [hn0, hn1, hn2]
      · dsimp only [π_c, lift_c]
        ext <;> simp [hv01.symm, hv02.symm, hv12, hv12.symm]
    let pos : Fin S'.n → ℝ × ℝ := fun u' => π_c (Ψ (Pi.single u' (1 : ℝ)))
    let geom : (Fin S'.n → ℝ) → ℝ × ℝ := fun w' => ∑ u' : Fin S'.n, w' u' • pos u'
    have hProdSum : ∀ (s : Finset (Fin S'.n)) (g : Fin S'.n → ℝ × ℝ),
        (∑ u' ∈ s, g u').1 = ∑ u' ∈ s, (g u').1 ∧
        (∑ u' ∈ s, g u').2 = ∑ u' ∈ s, (g u').2 := by
      intro s g
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a t hat ih =>
        rw [Finset.sum_cons, Finset.sum_cons, Finset.sum_cons]
        exact ⟨by rw [Prod.fst_add, ih.1], by rw [Prod.snd_add, ih.2]⟩
    have hGeomEq : ∀ w' : Fin S'.n → ℝ, geom w' = π_c (Ψ w') := by
      intro w'
      dsimp only [geom, pos, π_c]
      rw [hPsiAll w']
      ext
      · rw [(hProdSum Finset.univ _).1, Finset.sum_apply]
        simp [Pi.smul_apply, smul_eq_mul]
      · rw [(hProdSum Finset.univ _).2, Finset.sum_apply]
        simp [Pi.smul_apply, smul_eq_mul]
    have hInj_geom : Set.InjOn geom K_carr := by
      intro w'₁ hw'₁ w'₂ hw'₂ hEqG
      have hΨ1_c : Ψ w'₁ ∈ zhSimplexCarrier S.n c := by
        rw [← hKc_eq, ← hImg_Kcarr]
        exact Set.mem_image_of_mem Ψ hw'₁
      have hΨ2_c : Ψ w'₂ ∈ zhSimplexCarrier S.n c := by
        rw [← hKc_eq, ← hImg_Kcarr]
        exact Set.mem_image_of_mem Ψ hw'₂
      have hEqPsi : Ψ w'₁ = Ψ w'₂ := by
        rw [← (hSimpToQ _ hΨ1_c).2, ← (hSimpToQ _ hΨ2_c).2, ← hGeomEq w'₁, ← hGeomEq w'₂, hEqG]
      exact hInj (hKcarr_sub hw'₁) (hKcarr_sub hw'₂) hEqPsi
    have hImg_geom : geom '' K_carr = Q_std := by
      ext p
      constructor
      · rintro ⟨w', hw', rfl⟩
        rw [hGeomEq w']
        have hΨ_c : Ψ w' ∈ zhSimplexCarrier S.n c := by
          rw [← hKc_eq, ← hImg_Kcarr]
          exact Set.mem_image_of_mem Ψ hw'
        exact (hSimpToQ _ hΨ_c).1
      · intro hp
        obtain ⟨hLift_c, hPiLift⟩ := hQToSimp p hp
        have hInImg : lift_c p ∈ Ψ '' K_carr := by
          rwa [hImg_Kcarr, hKc_eq]
        rcases hInImg with ⟨w', hw', hΨw'⟩
        refine ⟨w', hw', ?_⟩
        rw [hGeomEq w', hΨw', hPiLift]
    have hConv_Q : Convex ℝ Q_std := by
      intro x hx y hy α β hα hβ hαβ
      rcases hx with ⟨hx1, hx2, hx12⟩
      rcases hy with ⟨hy1, hy2, hy12⟩
      refine ⟨?_, ?_, ?_⟩
      · change 0 ≤ α * x.1 + β * y.1
        nlinarith
      · change 0 ≤ α * x.2 + β * y.2
        nlinarith
      · change (α * x.1 + β * y.1) + (α * x.2 + β * y.2) ≤ 1
        nlinarith
    have hEuler1 := hConvEuler S'.n T_c pos hTc_ne
      (fun s hs => hF'_card3 s (Finset.mem_filter.mp hs).1)
      hInj_geom
      (by rwa [hImg_geom])
    rwa [hBiUnionV, hBiUnionE] at hEuler1

  
  
  
  have hSwapSum : ∀ {α β : Type} [DecidableEq β] (A : Finset α) (B : Finset β)
      (R : α → Finset β),
      (∀ a ∈ A, R a ⊆ B) →
      (∑ a ∈ A, ((R a).card : ℤ)) = ∑ b ∈ B, (((A.filter (fun a => b ∈ R a)).card : ℤ)) := by
    intro α β _ A B R hSub
    have hCardAsSum : ∀ {γ : Type} (S : Finset γ) (p : γ → Prop) [DecidablePred p],
        ((S.filter p).card : ℤ) = ∑ x ∈ S, if p x then (1 : ℤ) else 0 := by
      intro γ S p _
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> rfl
    trans ∑ a ∈ A, ∑ b ∈ B, (if b ∈ R a then (1 : ℤ) else 0)
    · refine Finset.sum_congr rfl fun a ha => ?_
      have hFiltEq : B.filter (fun b => b ∈ R a) = R a := by
        ext b
        simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hSub a ha h, h⟩⟩
      rw [← hCardAsSum B (fun b => b ∈ R a), hFiltEq]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      exact (hCardAsSum A (fun a => b ∈ R a)).symm

  let S_V0 : ℤ := ∑ v : Fin S.n, ((refVerts {v}).card : ℤ)
  let S_V1 : ℤ := ∑ e ∈ S.edgeSet, ((refVerts e).card : ℤ)
  let S_E1 : ℤ := ∑ e ∈ S.edgeSet, ((refSimps S'.edgeSet e).card : ℤ)
  let S_V2 : ℤ := ∑ c ∈ F, ((refVerts c).card : ℤ)
  let S_E2 : ℤ := ∑ c ∈ F, ((refSimps S'.edgeSet c).card : ℤ)
  let S_T2 : ℤ := ∑ c ∈ F, ((refSimps F' c).card : ℤ)
  let Φ_sum : ℤ := S_V0 - (S_V1 - S_E1) + (S_V2 - S_E2 + S_T2)

  have hPhi_coarse : Φ_sum = pecsSurfEuler S := by
    have h1 : S_V0 = (S.n : ℤ) := by
      dsimp only [S_V0]
      have hCon : (∑ v : Fin S.n, ((refVerts {v}).card : ℤ)) = ∑ _v : Fin S.n, (1 : ℤ) :=
        Finset.sum_congr rfl fun v _ => by rw [hCoarseVertCard v]; rfl
      rw [hCon, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      simp
    have h2 : S_V1 - S_E1 = (S.edgeSet.card : ℤ) := by
      dsimp only [S_V1, S_E1]
      rw [← Finset.sum_sub_distrib]
      have hCon : (∑ e ∈ S.edgeSet, (((refVerts e).card : ℤ) - ((refSimps S'.edgeSet e).card : ℤ))) =
          ∑ _e ∈ S.edgeSet, (1 : ℤ) :=
        Finset.sum_congr rfl fun e he => hCoarseEdgeEuler e he
      rw [hCon, Finset.sum_const]
      simp
    have h3 : S_V2 - S_E2 + S_T2 = (S.tris.length : ℤ) := by
      dsimp only [S_V2, S_E2, S_T2]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      have hCon : (∑ c ∈ F, (((refVerts c).card : ℤ) - ((refSimps S'.edgeSet c).card : ℤ) +
            ((refSimps F' c).card : ℤ))) = ∑ _c ∈ F, (1 : ℤ) :=
        Finset.sum_congr rfl fun c hc => hCoarseTriEuler c hc
      rw [hCon, Finset.sum_const, hF_card]
      simp
    dsimp only [Φ_sum, pecsSurfEuler]
    rw [h1, h2, h3]

  have hPhi_fine : Φ_sum = pecsSurfEuler S' := by
    have hSub_V0 : S_V0 =
        ∑ u' : Fin S'.n, (((Finset.univ : Finset (Fin S.n)).filter (fun v => u' ∈ refVerts {v})).card : ℤ) :=
      hSwapSum (Finset.univ : Finset (Fin S.n)) (Finset.univ : Finset (Fin S'.n))
        (fun v : Fin S.n => refVerts {v}) (fun _ _ => Finset.subset_univ _)
    have hSub_V1 : S_V1 =
        ∑ u' : Fin S'.n, ((S.edgeSet.filter (fun e => u' ∈ refVerts e)).card : ℤ) :=
      hSwapSum S.edgeSet Finset.univ (fun e => refVerts e) (fun _ _ => Finset.subset_univ _)
    have hSub_V2 : S_V2 =
        ∑ u' : Fin S'.n, ((F.filter (fun c => u' ∈ refVerts c)).card : ℤ) :=
      hSwapSum F Finset.univ (fun c => refVerts c) (fun _ _ => Finset.subset_univ _)
    have hSub_E1 : S_E1 =
        ∑ e' ∈ S'.edgeSet, ((S.edgeSet.filter (fun e => e' ∈ refSimps S'.edgeSet e)).card : ℤ) :=
      hSwapSum S.edgeSet S'.edgeSet (fun e => refSimps S'.edgeSet e)
        (fun _ _ => Finset.filter_subset _ _)
    have hSub_E2 : S_E2 =
        ∑ e' ∈ S'.edgeSet, ((F.filter (fun c => e' ∈ refSimps S'.edgeSet c)).card : ℤ) :=
      hSwapSum F S'.edgeSet (fun c => refSimps S'.edgeSet c)
        (fun _ _ => Finset.filter_subset _ _)
    have hSub_T2 : S_T2 =
        ∑ c' ∈ F', ((F.filter (fun c => c' ∈ refSimps F' c)).card : ℤ) :=
      hSwapSum F F' (fun c => refSimps F' c) (fun _ _ => Finset.filter_subset _ _)
    have hFineV : S_V0 - S_V1 + S_V2 = (S'.n : ℤ) := by
      rw [hSub_V0, hSub_V1, hSub_V2, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      have hCon : (∑ u' : Fin S'.n,
          ((((Finset.univ : Finset (Fin S.n)).filter (fun v => u' ∈ refVerts {v})).card : ℤ) -
           ((S.edgeSet.filter (fun e => u' ∈ refVerts e)).card : ℤ) +
           ((F.filter (fun c => u' ∈ refVerts c)).card : ℤ))) = ∑ _u' : Fin S'.n, (1 : ℤ) :=
        Finset.sum_congr rfl fun u' _ => hFineVertWeight u'
      rw [hCon, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      simp
    have hFineE : S_E1 - S_E2 = - (S'.edgeSet.card : ℤ) := by
      rw [hSub_E1, hSub_E2, ← Finset.sum_sub_distrib]
      have hCon : (∑ e' ∈ S'.edgeSet,
          (((S.edgeSet.filter (fun e => e' ∈ refSimps S'.edgeSet e)).card : ℤ) -
           ((F.filter (fun c => e' ∈ refSimps S'.edgeSet c)).card : ℤ))) =
          ∑ _e' ∈ S'.edgeSet, (-1 : ℤ) :=
        Finset.sum_congr rfl fun e' he' => hFineEdgeWeight e' he'
      rw [hCon, Finset.sum_const]
      simp
    have hFineT : S_T2 = (S'.tris.length : ℤ) := by
      rw [hSub_T2]
      have hCon : (∑ c' ∈ F', ((F.filter (fun c => c' ∈ refSimps F' c)).card : ℤ)) =
          ∑ _c' ∈ F', (1 : ℤ) :=
        Finset.sum_congr rfl fun c' hc' => hFineTriWeight c' hc'
      rw [hCon, Finset.sum_const, hF'_card]
      simp
    have hRearr : Φ_sum = (S_V0 - S_V1 + S_V2) + (S_E1 - S_E2) + S_T2 := by
      dsimp only [Φ_sum]
      ring
    rw [hRearr, hFineV, hFineE, hFineT]
    dsimp only [pecsSurfEuler]
    ring

  exact hPhi_fine.symm.trans hPhi_coarse

