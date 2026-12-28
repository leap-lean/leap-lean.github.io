import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part04

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem fc1k_geom_square_and_collar_spec : ∀ (m : ℕ),
    2 ≤ m →
    (∀ E : Finset (Fin (fc1kND m)),
      E ∈ surf2BdryEdges (fc1kND m) (fc1kTrisOf m Finset.univ) ↔ IsFC1KPerimBdryEdge m E) →
    let S_sq := surf2Carrier (fc1kND m) (fc1kTrisOf m Finset.univ)
    Set.InjOn (fc1kGeomD m) S_sq ∧
    (fc1kGeomD m) '' S_sq = closedSquare2 1 ∧
    (fc1kGeomD m) '' surf2BdryCarrier (fc1kND m) (fc1kTrisOf m Finset.univ) =
      {p : ℝ × ℝ | p ∈ closedSquare2 1 ∧ max (|p.1|) (|p.2|) = 1} ∧
    (∀ A : Finset (GridVert m),
      IsCompact (surf2Carrier (fc1kND m) (fc1kTrisOf m A)) ∧
      surf2Carrier (fc1kND m) (fc1kTrisOf m A) ⊆ S_sq ∧
      ∀ w ∈ surf2Carrier (fc1kND m) (fc1kTrisOf m A),
        ∃ u ∈ A,
          |(fc1kGeomD m w).1 - (gridVertNom2D m u).1| ≤ 1 / (m : ℝ) ∧
          |(fc1kGeomD m w).2 - (gridVertNom2D m u).2| ≤ 1 / (m : ℝ)) ∧
    (∀ (Deep : Finset (GridVert m)), ∀ U ∈ fc1kCompsOf m Deep,
      IsCompact (surf2Carrier (fc1kND m) (fc1kTrisIntOf m U)) ∧
      IsCompact (surf2Carrier (fc1kND m) (fc1kTrisColOf m U)) ∧
      surf2Carrier (fc1kND m) (fc1kTrisOf m U) =
        surf2Carrier (fc1kND m) (fc1kTrisIntOf m U) ∪
          surf2Carrier (fc1kND m) (fc1kTrisColOf m U) ∧
      ContinuousOn (fc1kLamBdry m U) (surf2Carrier (fc1kND m) (fc1kTrisOf m U)) ∧
      (∀ w ∈ surf2Carrier (fc1kND m) (fc1kTrisOf m U),
        fc1kLamBdry m U w ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ w ∈ surf2Carrier (fc1kND m) (fc1kTrisColOf m U),
        ∃ u₀ : GridVert m, u₀ ∉ Deep ∧
          |(fc1kGeomD m w).1 - (gridVertNom2D m u₀).1| ≤ 1 / (m : ℝ) ∧
          |(fc1kGeomD m w).2 - (gridVertNom2D m u₀).2| ≤ 1 / (m : ℝ))) :=
by
  intro m hm hPerimIff S_sq
  have hm_pos : 0 < m := by omega
  have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_rpos

  
  
  
  have hSimp_apply : ∀ (σ : Finset (GridVert m)) (hσ : σ ∈ fc1kSimplices m),
      fc1kSimpOf m (fc1kEquiv m ⟨σ, hσ⟩) = σ := by
    intro σ hσ
    unfold fc1kSimpOf
    rw [Equiv.symm_apply_apply]

  have hSimp_inj : Function.Injective (fc1kSimpOf m) := by
    intro v₁ v₂ h
    exact (fc1kEquiv m).symm.injective (Subtype.ext h)

  have hSimp_spec : ∀ v : Fin (fc1kND m),
      (fc1kSimpOf m v).Nonempty ∧ ∃ t : FC1KKuhnTriIdx m, fc1kSimpOf m v ⊆ fc1kKuhnTri m t := by
    intro v
    have hv : fc1kSimpOf m v ∈ fc1kSimplices m := ((fc1kEquiv m).symm v).2
    rcases Finset.mem_biUnion.mp hv with ⟨t, _, ht⟩
    rcases Finset.mem_erase.mp ht with ⟨hne, hpow⟩
    exact ⟨Finset.nonempty_iff_ne_empty.mpr hne, t, Finset.mem_powerset.mp hpow⟩

  have hSimp_ne : ∀ v : Fin (fc1kND m), (fc1kSimpOf m v).Nonempty :=
    fun v => (hSimp_spec v).1

  have hSimp_card_pos : ∀ v : Fin (fc1kND m), (0 : ℝ) < ((fc1kSimpOf m v).card : ℝ) :=
    fun v => Nat.cast_pos.mpr (hSimp_ne v).card_pos

  have hSimp_card_ne : ∀ v : Fin (fc1kND m), ((fc1kSimpOf m v).card : ℝ) ≠ 0 :=
    fun v => ne_of_gt (hSimp_card_pos v)

  have hKuhn_card3 : ∀ t : FC1KKuhnTriIdx m, (fc1kKuhnTri m t).card = 3 := by
    intro t
    unfold fc1kKuhnTri
    dsimp only
    split_ifs <;> simp

  have hCompl_ne : ∀ v : Fin (fc1kND m), (Finset.univ \ fc1kSimpOf m v).Nonempty := by
    intro v
    rcases (hSimp_spec v).2 with ⟨t, hsub⟩
    have hle3 : (fc1kSimpOf m v).card ≤ 3 := by
      calc (fc1kSimpOf m v).card ≤ (fc1kKuhnTri m t).card := Finset.card_le_card hsub
        _ = 3 := hKuhn_card3 t
    have huniv_card : (Finset.univ : Finset (GridVert m)).card = (2 * m + 1) * (2 * m + 1) := by
      simp [GridVert]
    have h25 : 25 ≤ (2 * m + 1) * (2 * m + 1) := by nlinarith
    have hcard_pos : 0 < (Finset.univ \ fc1kSimpOf m v).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), huniv_card]
      omega
    exact Finset.card_pos.mp hcard_pos

  have hCent_fst : ∀ v : Fin (fc1kND m),
      (fc1kCentroid2D m v).1 =
        ((fc1kSimpOf m v).card : ℝ)⁻¹ * ∑ u ∈ fc1kSimpOf m v, (gridVertNom2D m u).1 := by
    intro v
    unfold fc1kCentroid2D
    simp [Prod.fst_sum]

  have hCent_snd : ∀ v : Fin (fc1kND m),
      (fc1kCentroid2D m v).2 =
        ((fc1kSimpOf m v).card : ℝ)⁻¹ * ∑ u ∈ fc1kSimpOf m v, (gridVertNom2D m u).2 := by
    intro v
    unfold fc1kCentroid2D
    simp [Prod.snd_sum]

  have hGeom_fst : ∀ w : Fin (fc1kND m) → ℝ,
      (fc1kGeomD m w).1 = ∑ v : Fin (fc1kND m), w v * (fc1kCentroid2D m v).1 := by
    intro w
    unfold fc1kGeomD
    rw [Fintype.linearCombination_apply, Prod.fst_sum]
    rfl

  have hGeom_snd : ∀ w : Fin (fc1kND m) → ℝ,
      (fc1kGeomD m w).2 = ∑ v : Fin (fc1kND m), w v * (fc1kCentroid2D m v).2 := by
    intro w
    unfold fc1kGeomD
    rw [Fintype.linearCombination_apply, Prod.snd_sum]
    rfl

  have hUnpackFlag : ∀ fl : {x // x ∈ fc1kAllFlags m},
      ∃ (t : FC1KKuhnTriIdx m) (u₀ u₁ u₂ : GridVert m) (v_a v_b v_c : Fin (fc1kND m)),
        u₀ ≠ u₁ ∧ u₀ ≠ u₂ ∧ u₁ ≠ u₂ ∧
        fl.1 = (u₀, {u₀, u₁}, fc1kKuhnTri m t) ∧
        fc1kKuhnTri m t = {u₀, u₁, u₂} ∧
        fc1kSimpOf m v_a = {u₀} ∧
        fc1kSimpOf m v_b = {u₀, u₁} ∧
        fc1kSimpOf m v_c = {u₀, u₁, u₂} ∧
        v_a ≠ v_b ∧ v_a ≠ v_c ∧ v_b ≠ v_c ∧
        fc1kFlagTri m fl = {v_a, v_b, v_c} := by
    intro fl
    rcases Finset.mem_biUnion.mp fl.2 with ⟨t, _, he_mem⟩
    rcases Finset.mem_biUnion.mp he_mem with ⟨e, he_pow, hu_mem⟩
    rcases Finset.mem_image.mp hu_mem with ⟨u₀, hu₀_e, hfl_eq⟩
    rcases Finset.mem_powersetCard.mp he_pow with ⟨he_sub, he_card⟩
    have herase_card : (e.erase u₀).card = 1 := by
      rw [Finset.card_erase_of_mem hu₀_e, he_card]
    obtain ⟨u₁, hu₁_eq⟩ := Finset.card_eq_one.mp herase_card
    have hu₁_mem_er : u₁ ∈ e.erase u₀ := by rw [hu₁_eq]; simp
    have hu01 : u₀ ≠ u₁ := (Finset.mem_erase.mp hu₁_mem_er).1.symm
    have he_eq : e = {u₀, u₁} := by
      rw [← Finset.insert_erase hu₀_e, hu₁_eq]
    have hsdiff_card : ((fc1kKuhnTri m t) \ e).card = 1 := by
      rw [Finset.card_sdiff_of_subset he_sub, hKuhn_card3 t, he_card]
    obtain ⟨u₂, hu₂_eq⟩ := Finset.card_eq_one.mp hsdiff_card
    have hu₂_sdiff : u₂ ∈ (fc1kKuhnTri m t) \ e := by rw [hu₂_eq]; simp
    have hu₂_in_tau : u₂ ∈ fc1kKuhnTri m t := (Finset.mem_sdiff.mp hu₂_sdiff).1
    have hu₂_not_e : u₂ ∉ e := (Finset.mem_sdiff.mp hu₂_sdiff).2
    have hu02 : u₀ ≠ u₂ := by intro h; exact hu₂_not_e (by rw [← h, he_eq]; simp)
    have hu12 : u₁ ≠ u₂ := by intro h; exact hu₂_not_e (by rw [← h, he_eq]; simp)
    have htau_eq : fc1kKuhnTri m t = {u₀, u₁, u₂} := by
      ext x
      constructor
      · intro hx
        by_cases hxe : x ∈ e
        · rw [he_eq] at hxe
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxe ⊢
          tauto
        · have hxs : x ∈ (fc1kKuhnTri m t) \ e := Finset.mem_sdiff.mpr ⟨hx, hxe⟩
          rw [hu₂_eq] at hxs
          simp only [Finset.mem_singleton] at hxs
          simp [hxs]
      · intro hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact he_sub (by rw [he_eq]; simp)
        · exact he_sub (by rw [he_eq]; simp)
        · exact hu₂_in_tau
    have h1 : fl.1.1 = u₀ := congrArg Prod.fst hfl_eq.symm
    have h2 : fl.1.2.1 = {u₀, u₁} := by
      calc fl.1.2.1 = e := congrArg (fun p => p.2.1) hfl_eq.symm
        _ = {u₀, u₁} := he_eq
    have h3 : fl.1.2.2 = {u₀, u₁, u₂} := by
      calc fl.1.2.2 = fc1kKuhnTri m t := congrArg (fun p => p.2.2) hfl_eq.symm
        _ = {u₀, u₁, u₂} := htau_eq
    have hs_a : ({fl.1.1} : Finset (GridVert m)) ∈ fc1kSimplices m := by
      rw [h1]
      exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, Finset.mem_erase.mpr
        ⟨Finset.singleton_ne_empty u₀, Finset.mem_powerset.mpr
          (by rw [htau_eq]; intro x hx; simp at hx ⊢; left; exact hx)⟩⟩
    have hs_b : fl.1.2.1 ∈ fc1kSimplices m := by
      rw [h2, ← he_eq]
      exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, Finset.mem_erase.mpr
        ⟨Finset.ne_empty_of_mem hu₀_e, Finset.mem_powerset.mpr he_sub⟩⟩
    have hs_c : fl.1.2.2 ∈ fc1kSimplices m := by
      rw [h3, ← htau_eq]
      exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, Finset.mem_erase.mpr
        ⟨Finset.ne_empty_of_mem hu₂_in_tau, Finset.mem_powerset.mpr Finset.Subset.rfl⟩⟩
    let v_a : Fin (fc1kND m) := fc1kEquiv m ⟨{fl.1.1}, hs_a⟩
    let v_b : Fin (fc1kND m) := fc1kEquiv m ⟨fl.1.2.1, hs_b⟩
    let v_c : Fin (fc1kND m) := fc1kEquiv m ⟨fl.1.2.2, hs_c⟩
    have hva_s : fc1kSimpOf m v_a = {u₀} := by rw [hSimp_apply, h1]
    have hvb_s : fc1kSimpOf m v_b = {u₀, u₁} := by rw [hSimp_apply, h2]
    have hvc_s : fc1kSimpOf m v_c = {u₀, u₁, u₂} := by rw [hSimp_apply, h3]
    have hva_vb : v_a ≠ v_b := by
      intro h
      have hc := congrArg (fun v => (fc1kSimpOf m v).card) h
      rw [hva_s, hvb_s] at hc
      simp [hu01] at hc
    have hva_vc : v_a ≠ v_c := by
      intro h
      have hc := congrArg (fun v => (fc1kSimpOf m v).card) h
      rw [hva_s, hvc_s] at hc
      simp [hu01, hu02, hu12] at hc
    have hvb_vc : v_b ≠ v_c := by
      intro h
      have hc := congrArg (fun v => (fc1kSimpOf m v).card) h
      rw [hvb_s, hvc_s] at hc
      simp [hu01, hu02, hu12] at hc
    refine ⟨t, u₀, u₁, u₂, v_a, v_b, v_c, hu01, hu02, hu12, ?_, htau_eq,
      hva_s, hvb_s, hvc_s, hva_vb, hva_vc, hvb_vc, ?_⟩
    · rw [← hfl_eq, he_eq]
    · unfold fc1kFlagTri
      rfl

  have hSum3 : ∀ {v_a v_b v_c : Fin (fc1kND m)} {w : Fin (fc1kND m) → ℝ},
      v_a ≠ v_b → v_a ≠ v_c → v_b ≠ v_c →
      (∀ v : Fin (fc1kND m), v ∉ ({v_a, v_b, v_c} : Finset (Fin (fc1kND m))) → w v = 0) →
      ∀ F : Fin (fc1kND m) → ℝ,
        (∑ v : Fin (fc1kND m), w v * F v) = w v_a * F v_a + w v_b * F v_b + w v_c * F v_c := by
    intro v_a v_b v_c w hab hac hbc hw_supp F
    have hsub : (∑ v ∈ ({v_a, v_b, v_c} : Finset (Fin (fc1kND m))), w v * F v) =
        ∑ v : Fin (fc1kND m), w v * F v := by
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro x _ hx
      rw [hw_supp x hx, zero_mul]
    rw [← hsub]
    have ha_not : v_a ∉ ({v_b, v_c} : Finset (Fin (fc1kND m))) := by simp [hab, hac]
    rw [Finset.sum_insert ha_not, Finset.sum_pair hbc, add_assoc]

  have hNom_in_sq : ∀ u : GridVert m,
      |(gridVertNom2D m u).1| ≤ 1 ∧ |(gridVertNom2D m u).2| ≤ 1 := by
    intro u
    have hux_le : (u.1.val : ℝ) ≤ 2 * (m : ℝ) := by
      have : u.1.val ≤ 2 * m := Nat.le_of_lt_succ u.1.isLt
      exact_mod_cast this
    have huy_le : (u.2.val : ℝ) ≤ 2 * (m : ℝ) := by
      have : u.2.val ≤ 2 * m := Nat.le_of_lt_succ u.2.isLt
      exact_mod_cast this
    have hux0 : (0 : ℝ) ≤ (u.1.val : ℝ) := Nat.cast_nonneg _
    have huy0 : (0 : ℝ) ≤ (u.2.val : ℝ) := Nat.cast_nonneg _
    have hdiv_x0 : (0 : ℝ) ≤ (u.1.val : ℝ) / (m : ℝ) := div_nonneg hux0 (le_of_lt hm_rpos)
    have hdiv_x2 : (u.1.val : ℝ) / (m : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hm_rpos]; linarith
    have hdiv_y0 : (0 : ℝ) ≤ (u.2.val : ℝ) / (m : ℝ) := div_nonneg huy0 (le_of_lt hm_rpos)
    have hdiv_y2 : (u.2.val : ℝ) / (m : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hm_rpos]; linarith
    exact ⟨abs_le.mpr ⟨by dsimp [gridVertNom2D]; linarith, by dsimp [gridVertNom2D]; linarith⟩,
           abs_le.mpr ⟨by dsimp [gridVertNom2D]; linarith, by dsimp [gridVertNom2D]; linarith⟩⟩

  have hCent_in_sq : ∀ v : Fin (fc1kND m),
      |(fc1kCentroid2D m v).1| ≤ 1 ∧ |(fc1kCentroid2D m v).2| ≤ 1 := by
    intro v
    have hc_pos := hSimp_card_pos v
    have hc_ne := hSimp_card_ne v
    constructor
    · rw [hCent_fst v, abs_mul, abs_of_pos (inv_pos.mpr hc_pos)]
      calc ((fc1kSimpOf m v).card : ℝ)⁻¹ * |∑ u ∈ fc1kSimpOf m v, (gridVertNom2D m u).1|
          ≤ ((fc1kSimpOf m v).card : ℝ)⁻¹ * ∑ u ∈ fc1kSimpOf m v, |(gridVertNom2D m u).1| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr (le_of_lt hc_pos))
        _ ≤ ((fc1kSimpOf m v).card : ℝ)⁻¹ * ∑ _u ∈ fc1kSimpOf m v, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun u _ => (hNom_in_sq u).1))
              (inv_nonneg.mpr (le_of_lt hc_pos))
        _ = 1 := by simp [hc_ne]
    · rw [hCent_snd v, abs_mul, abs_of_pos (inv_pos.mpr hc_pos)]
      calc ((fc1kSimpOf m v).card : ℝ)⁻¹ * |∑ u ∈ fc1kSimpOf m v, (gridVertNom2D m u).2|
          ≤ ((fc1kSimpOf m v).card : ℝ)⁻¹ * ∑ u ∈ fc1kSimpOf m v, |(gridVertNom2D m u).2| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr (le_of_lt hc_pos))
        _ ≤ ((fc1kSimpOf m v).card : ℝ)⁻¹ * ∑ _u ∈ fc1kSimpOf m v, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun u _ => (hNom_in_sq u).2))
              (inv_nonneg.mpr (le_of_lt hc_pos))
        _ = 1 := by simp [hc_ne]

  have hGeom_in_sq : ∀ w : Fin (fc1kND m) → ℝ,
      (∀ v : Fin (fc1kND m), 0 ≤ w v) → (∑ v : Fin (fc1kND m), w v = 1) →
      fc1kGeomD m w ∈ closedSquare2 1 := by
    intro w hw0 hw1
    refine ⟨?_, ?_⟩
    · rw [hGeom_fst w]
      calc |∑ v : Fin (fc1kND m), w v * (fc1kCentroid2D m v).1|
          ≤ ∑ v : Fin (fc1kND m), |w v * (fc1kCentroid2D m v).1| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ v : Fin (fc1kND m), w v * |(fc1kCentroid2D m v).1| := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [abs_mul, abs_of_nonneg (hw0 v)]
        _ ≤ ∑ v : Fin (fc1kND m), w v * 1 :=
            Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hCent_in_sq v).1 (hw0 v)
        _ = 1 := by simpa using hw1
    · rw [hGeom_snd w]
      calc |∑ v : Fin (fc1kND m), w v * (fc1kCentroid2D m v).2|
          ≤ ∑ v : Fin (fc1kND m), |w v * (fc1kCentroid2D m v).2| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ v : Fin (fc1kND m), w v * |(fc1kCentroid2D m v).2| := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [abs_mul, abs_of_nonneg (hw0 v)]
        _ ≤ ∑ v : Fin (fc1kND m), w v * 1 :=
            Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hCent_in_sq v).2 (hw0 v)
        _ = 1 := by simpa using hw1

  have hClamp1D : ∀ q : ℝ, |q| ≤ 1 →
      ∃ (k : Fin (2 * m)) (δ : ℝ),
        0 ≤ δ ∧ δ ≤ 1 ∧ -1 + ((k.val : ℝ) + δ) / (m : ℝ) = q := by
    intro q hq
    rcases abs_le.mp hq with ⟨hq_lo, hq_hi⟩
    let s : ℝ := (m : ℝ) * (q + 1)
    have hs0 : 0 ≤ s := by dsimp [s]; nlinarith
    have hs2m : s ≤ 2 * (m : ℝ) := by dsimp [s]; nlinarith
    let n₀ : ℕ := (Int.floor s).toNat
    have hfl0 : 0 ≤ Int.floor s := Int.floor_nonneg.mpr hs0
    have hn₀_int : (n₀ : ℤ) = Int.floor s := Int.toNat_of_nonneg hfl0
    have hn₀_real : (n₀ : ℝ) = (Int.floor s : ℝ) := by exact_mod_cast hn₀_int
    let k_nat : ℕ := min (2 * m - 1) n₀
    have hk_lt : k_nat < 2 * m := by dsimp [k_nat]; omega
    let k : Fin (2 * m) := ⟨k_nat, hk_lt⟩
    let δ : ℝ := s - (k_nat : ℝ)
    have hrec : -1 + ((k.val : ℝ) + δ) / (m : ℝ) = q := by
      dsimp [k, δ, s]
      field_simp [hm_ne]
      ring
    by_cases hle : n₀ ≤ 2 * m - 1
    · have hk_eq : k_nat = n₀ := Nat.min_eq_right hle
      have hk_r : (k_nat : ℝ) = (Int.floor s : ℝ) := by rw [hk_eq, hn₀_real]
      refine ⟨k, δ, ?_, ?_, hrec⟩
      · dsimp [δ]; rw [hk_r]; linarith [Int.floor_le s]
      · dsimp [δ]; rw [hk_r]; linarith [Int.lt_floor_add_one s]
    · have hn₀_ge : 2 * m ≤ n₀ := by omega
      have hk_eq : k_nat = 2 * m - 1 := Nat.min_eq_left (by omega)
      have hk_succ : k_nat + 1 = 2 * m := by omega
      have hk_r : (k_nat : ℝ) + 1 = 2 * (m : ℝ) := by exact_mod_cast hk_succ
      have hn₀_ge_r : 2 * (m : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast hn₀_ge
      have hs_ge : 2 * (m : ℝ) ≤ s := by linarith [Int.floor_le s, hn₀_real]
      have hs_eq : s = 2 * (m : ℝ) := le_antisymm hs2m hs_ge
      have hδ1 : δ = 1 := by dsimp [δ]; linarith
      exact ⟨k, δ, by linarith, by linarith, hrec⟩

  
  
  
  have hInjOn : Set.InjOn (fc1kGeomD m) S_sq := by
    let kuhnHat2D : GridVert m → (ℝ × ℝ) → ℝ := fun u XY =>
      let Δx := XY.1 - (u.1.val : ℝ)
      let Δy := XY.2 - (u.2.val : ℝ)
      max 0 (1 + min 0 (min Δx Δy) - max 0 (max Δx Δy))
    let ψ_sd : (GridVert m → ℝ) → (Fin (fc1kND m) → ℝ) := fun z v =>
      ((fc1kSimpOf m v).card : ℝ) *
        max 0 ((fc1kSimpOf m v).inf' (hSimp_ne v) z -
               (Finset.univ \ fc1kSimpOf m v).sup' (hCompl_ne v) z)
    let g_inv : (ℝ × ℝ) → (Fin (fc1kND m) → ℝ) := fun p =>
      ψ_sd (fun u => kuhnHat2D u ((m : ℝ) * (p.1 + 1), (m : ℝ) * (p.2 + 1)))
    have hLeftInv : ∀ w ∈ S_sq, g_inv (fc1kGeomD m w) = w := by
      intro w hw_sq
      rcases hw_sq with ⟨f, hf_mem, hw_simp⟩
      rcases List.mem_map.mp hf_mem with ⟨fl, hfl_mem, rfl⟩
      obtain ⟨t, u₀, u₁, u₂, v_a, v_b, v_c,
          hu01, hu02, hu12, hfl_eq, htau_eq,
          hva_s, hvb_s, hvc_s, hva_vb, hva_vc, hvb_vc, hftri_eq⟩ := hUnpackFlag fl
      rcases hw_simp with ⟨hw0, hw1, hw_supp⟩
      have hw_supp' : ∀ v : Fin (fc1kND m), v ∉ ({v_a, v_b, v_c} : Finset (Fin (fc1kND m))) → w v = 0 := by
        intro v hv
        exact hw_supp v (by rwa [hftri_eq])
      have hw_abc : w v_a + w v_b + w v_c = 1 := by
        have h := hSum3 hva_vb hva_vc hvb_vc hw_supp' (fun _ => (1 : ℝ))
        simp only [mul_one] at h
        exact h.symm.trans hw1
      have hwa0 : 0 ≤ w v_a := hw0 v_a
      have hwb0 : 0 ≤ w v_b := hw0 v_b
      have hwc0 : 0 ≤ w v_c := hw0 v_c

      let z : GridVert m → ℝ := fun u =>
        if u = u₀ then w v_a + (1 / 2 : ℝ) * w v_b + (1 / 3 : ℝ) * w v_c
        else if u = u₁ then (1 / 2 : ℝ) * w v_b + (1 / 3 : ℝ) * w v_c
        else if u = u₂ then (1 / 3 : ℝ) * w v_c
        else 0
      have hz_u0 : z u₀ = w v_a + (1 / 2 : ℝ) * w v_b + (1 / 3 : ℝ) * w v_c := by simp [z]
      have hz_u1 : z u₁ = (1 / 2 : ℝ) * w v_b + (1 / 3 : ℝ) * w v_c := by simp [z, hu01.symm]
      have hz_u2 : z u₂ = (1 / 3 : ℝ) * w v_c := by simp [z, hu02.symm, hu12.symm]
      have hz_out : ∀ q : GridVert m, q ∉ ({u₀, u₁, u₂} : Finset (GridVert m)) → z q = 0 := by
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
        simp [z, hq.1, hq.2.1, hq.2.2]
      have hz_nonneg : ∀ q : GridVert m, 0 ≤ z q := by
        intro q
        dsimp [z]
        split_ifs <;> linarith
      have hz_sum_tau : ∑ u ∈ ({u₀, u₁, u₂} : Finset (GridVert m)), z u = 1 := by
        have h_u0_not : u₀ ∉ ({u₁, u₂} : Finset (GridVert m)) := by simp [hu01, hu02]
        rw [Finset.sum_insert h_u0_not, Finset.sum_pair hu12, hz_u0, hz_u1, hz_u2]
        linarith

      have hgeom_z1 : (fc1kGeomD m w).1 =
          ∑ u ∈ ({u₀, u₁, u₂} : Finset (GridVert m)), z u * (gridVertNom2D m u).1 := by
        rw [hGeom_fst w, hSum3 hva_vb hva_vc hvb_vc hw_supp' (fun v => (fc1kCentroid2D m v).1)]
        have hca : (fc1kCentroid2D m v_a).1 = (gridVertNom2D m u₀).1 := by
          rw [hCent_fst v_a, hva_s]; simp
        have hcb : (fc1kCentroid2D m v_b).1 =
            (2 : ℝ)⁻¹ * ((gridVertNom2D m u₀).1 + (gridVertNom2D m u₁).1) := by
          rw [hCent_fst v_b, hvb_s, Finset.card_pair hu01, Finset.sum_pair hu01]; norm_num
        have hcc : (fc1kCentroid2D m v_c).1 =
            (3 : ℝ)⁻¹ * ((gridVertNom2D m u₀).1 + (gridVertNom2D m u₁).1 + (gridVertNom2D m u₂).1) := by
          have h_u0_not : u₀ ∉ ({u₁, u₂} : Finset (GridVert m)) := by simp [hu01, hu02]
          rw [hCent_fst v_c, hvc_s, show ({u₀, u₁, u₂} : Finset (GridVert m)).card = 3 by simp [hu01, hu02, hu12],
            Finset.sum_insert h_u0_not, Finset.sum_pair hu12]
          ring
        have h_u0_not : u₀ ∉ ({u₁, u₂} : Finset (GridVert m)) := by simp [hu01, hu02]
        rw [Finset.sum_insert h_u0_not, Finset.sum_pair hu12, hca, hcb, hcc, hz_u0, hz_u1, hz_u2]
        ring

      have hgeom_z2 : (fc1kGeomD m w).2 =
          ∑ u ∈ ({u₀, u₁, u₂} : Finset (GridVert m)), z u * (gridVertNom2D m u).2 := by
        rw [hGeom_snd w, hSum3 hva_vb hva_vc hvb_vc hw_supp' (fun v => (fc1kCentroid2D m v).2)]
        have hca : (fc1kCentroid2D m v_a).2 = (gridVertNom2D m u₀).2 := by
          rw [hCent_snd v_a, hva_s]; simp
        have hcb : (fc1kCentroid2D m v_b).2 =
            (2 : ℝ)⁻¹ * ((gridVertNom2D m u₀).2 + (gridVertNom2D m u₁).2) := by
          rw [hCent_snd v_b, hvb_s, Finset.card_pair hu01, Finset.sum_pair hu01]; norm_num
        have hcc : (fc1kCentroid2D m v_c).2 =
            (3 : ℝ)⁻¹ * ((gridVertNom2D m u₀).2 + (gridVertNom2D m u₁).2 + (gridVertNom2D m u₂).2) := by
          have h_u0_not : u₀ ∉ ({u₁, u₂} : Finset (GridVert m)) := by simp [hu01, hu02]
          rw [hCent_snd v_c, hvc_s, show ({u₀, u₁, u₂} : Finset (GridVert m)).card = 3 by simp [hu01, hu02, hu12],
            Finset.sum_insert h_u0_not, Finset.sum_pair hu12]
          ring
        have h_u0_not : u₀ ∉ ({u₁, u₂} : Finset (GridVert m)) := by simp [hu01, hu02]
        rw [Finset.sum_insert h_u0_not, Finset.sum_pair hu12, hca, hcb, hcc, hz_u0, hz_u1, hz_u2]
        ring

      
      let ix := t.1.1
      let iy := t.1.2
      let v00 : GridVert m := (⟨ix.val, Nat.lt_succ_of_lt ix.isLt⟩, ⟨iy.val, Nat.lt_succ_of_lt iy.isLt⟩)
      let v10 : GridVert m := (⟨ix.val + 1, Nat.succ_lt_succ ix.isLt⟩, ⟨iy.val, Nat.lt_succ_of_lt iy.isLt⟩)
      let v01 : GridVert m := (⟨ix.val, Nat.lt_succ_of_lt ix.isLt⟩, ⟨iy.val + 1, Nat.succ_lt_succ iy.isLt⟩)
      let v11 : GridVert m := (⟨ix.val + 1, Nat.succ_lt_succ ix.isLt⟩, ⟨iy.val + 1, Nat.succ_lt_succ iy.isLt⟩)
      have h00_10 : v00 ≠ v10 := by intro h; have := congrArg (fun p : GridVert m => p.1.val) h; dsimp [v00, v10] at this; omega
      have h00_01 : v00 ≠ v01 := by intro h; have := congrArg (fun p : GridVert m => p.2.val) h; dsimp [v00, v01] at this; omega
      have h00_11 : v00 ≠ v11 := by intro h; have := congrArg (fun p : GridVert m => p.1.val) h; dsimp [v00, v11] at this; omega
      have h10_01 : v10 ≠ v01 := by intro h; have := congrArg (fun p : GridVert m => p.1.val) h; dsimp [v10, v01] at this; omega
      have h10_11 : v10 ≠ v11 := by intro h; have := congrArg (fun p : GridVert m => p.2.val) h; dsimp [v10, v11] at this; omega
      have h01_11 : v01 ≠ v11 := by intro h; have := congrArg (fun p : GridVert m => p.1.val) h; dsimp [v01, v11] at this; omega

      let sq4 : Finset (GridVert m) := {v00, v10, v01, v11}
      have htau_sub_sq4 : ({u₀, u₁, u₂} : Finset (GridVert m)) ⊆ sq4 := by
        rw [← htau_eq]
        intro x hx
        unfold fc1kKuhnTri at hx
        dsimp only at hx
        split_ifs at hx
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          dsimp [sq4]; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          dsimp [sq4]; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

      have hz_ori : z v01 = 0 ∨ z v10 = 0 := by
        by_cases hb0 : t.2.val = 0
        · left
          apply hz_out
          have htau_b0 : fc1kKuhnTri m t = {v00, v10, v11} := by
            unfold fc1kKuhnTri; dsimp only; simp only [hb0, ↓reduceIte]; rfl
          rw [← htau_eq, htau_b0]
          simp [v00, v10, v01, v11]
        · right
          apply hz_out
          have htau_b1 : fc1kKuhnTri m t = {v00, v01, v11} := by
            unfold fc1kKuhnTri; dsimp only; simp only [hb0, ↓reduceIte]; rfl
          rw [← htau_eq, htau_b1]
          simp [v00, v10, v01, v11]

      have hSum_sq4 : ∀ G : GridVert m → ℝ,
          ∑ u ∈ sq4, z u * G u = z v00 * G v00 + z v10 * G v10 + z v01 * G v01 + z v11 * G v11 := by
        intro G
        dsimp [sq4]
        have hn00 : v00 ∉ ({v10, v01, v11} : Finset (GridVert m)) := by simp [h00_10, h00_01, h00_11]
        have hn10 : v10 ∉ ({v01, v11} : Finset (GridVert m)) := by simp [h10_01, h10_11]
        rw [Finset.sum_insert hn00, Finset.sum_insert hn10, Finset.sum_pair h01_11]
        ring

      have hz_sum4 : z v00 + z v10 + z v01 + z v11 = 1 := by
        have h1 := hSum_sq4 (fun _ => (1 : ℝ))
        have h2 : ∑ u ∈ ({u₀, u₁, u₂} : Finset (GridVert m)), z u * 1 = ∑ u ∈ sq4, z u * 1 := by
          refine Finset.sum_subset htau_sub_sq4 ?_
          intro x _ hx
          rw [hz_out x hx, zero_mul]
        simp only [mul_one] at h1 h2
        linarith

      let X : ℝ := (m : ℝ) * ((fc1kGeomD m w).1 + 1)
      let Y : ℝ := (m : ℝ) * ((fc1kGeomD m w).2 + 1)
      have hX_eq : X = (ix.val : ℝ) + (z v10 + z v11) := by
        have hsub : ∑ u ∈ ({u₀, u₁, u₂} : Finset (GridVert m)), z u * (gridVertNom2D m u).1 =
            ∑ u ∈ sq4, z u * (gridVertNom2D m u).1 := by
          refine Finset.sum_subset htau_sub_sq4 ?_
          intro x _ hx; rw [hz_out x hx, zero_mul]
        have hv00_1 : (gridVertNom2D m v00).1 = -1 + (ix.val : ℝ) / (m : ℝ) := rfl
        have hv10_1 : (gridVertNom2D m v10).1 = -1 + ((ix.val : ℝ) + 1) / (m : ℝ) := by
          dsimp [gridVertNom2D, v10]; push_cast; rfl
        have hv01_1 : (gridVertNom2D m v01).1 = -1 + (ix.val : ℝ) / (m : ℝ) := rfl
        have hv11_1 : (gridVertNom2D m v11).1 = -1 + ((ix.val : ℝ) + 1) / (m : ℝ) := by
          dsimp [gridVertNom2D, v11]; push_cast; rfl
        dsimp [X]
        rw [hgeom_z1, hsub, hSum_sq4, hv00_1, hv10_1, hv01_1, hv11_1]
        calc (m : ℝ) * ((z v00 * (-1 + (ix.val : ℝ) / (m : ℝ)) +
                z v10 * (-1 + ((ix.val : ℝ) + 1) / (m : ℝ)) +
                z v01 * (-1 + (ix.val : ℝ) / (m : ℝ)) +
                z v11 * (-1 + ((ix.val : ℝ) + 1) / (m : ℝ))) + 1)
            = (m : ℝ) * (-(z v00 + z v10 + z v01 + z v11) +
                ((z v00 + z v10 + z v01 + z v11) * (ix.val : ℝ) + (z v10 + z v11)) / (m : ℝ) + 1) := by ring
          _ = (m : ℝ) * (-1 + (1 * (ix.val : ℝ) + (z v10 + z v11)) / (m : ℝ) + 1) := by rw [hz_sum4]
          _ = (ix.val : ℝ) + (z v10 + z v11) := by field_simp [hm_ne]; ring

      have hY_eq : Y = (iy.val : ℝ) + (z v01 + z v11) := by
        have hsub : ∑ u ∈ ({u₀, u₁, u₂} : Finset (GridVert m)), z u * (gridVertNom2D m u).2 =
            ∑ u ∈ sq4, z u * (gridVertNom2D m u).2 := by
          refine Finset.sum_subset htau_sub_sq4 ?_
          intro x _ hx; rw [hz_out x hx, zero_mul]
        have hv00_2 : (gridVertNom2D m v00).2 = -1 + (iy.val : ℝ) / (m : ℝ) := rfl
        have hv10_2 : (gridVertNom2D m v10).2 = -1 + (iy.val : ℝ) / (m : ℝ) := rfl
        have hv01_2 : (gridVertNom2D m v01).2 = -1 + ((iy.val : ℝ) + 1) / (m : ℝ) := by
          dsimp [gridVertNom2D, v01]; push_cast; rfl
        have hv11_2 : (gridVertNom2D m v11).2 = -1 + ((iy.val : ℝ) + 1) / (m : ℝ) := by
          dsimp [gridVertNom2D, v11]; push_cast; rfl
        dsimp [Y]
        rw [hgeom_z2, hsub, hSum_sq4, hv00_2, hv10_2, hv01_2, hv11_2]
        calc (m : ℝ) * ((z v00 * (-1 + (iy.val : ℝ) / (m : ℝ)) +
                z v10 * (-1 + (iy.val : ℝ) / (m : ℝ)) +
                z v01 * (-1 + ((iy.val : ℝ) + 1) / (m : ℝ)) +
                z v11 * (-1 + ((iy.val : ℝ) + 1) / (m : ℝ))) + 1)
            = (m : ℝ) * (-(z v00 + z v10 + z v01 + z v11) +
                ((z v00 + z v10 + z v01 + z v11) * (iy.val : ℝ) + (z v01 + z v11)) / (m : ℝ) + 1) := by ring
          _ = (m : ℝ) * (-1 + (1 * (iy.val : ℝ) + (z v01 + z v11)) / (m : ℝ) + 1) := by rw [hz_sum4]
          _ = (iy.val : ℝ) + (z v01 + z v11) := by field_simp [hm_ne]; ring

      have hHat_eq : (fun u => kuhnHat2D u (X, Y)) = z := by
        funext u
        have hz00 := hz_nonneg v00
        have hz10 := hz_nonneg v10
        have hz01 := hz_nonneg v01
        have hz11 := hz_nonneg v11
        by_cases hu00 : u = v00
        · rw [hu00]
          dsimp [kuhnHat2D, v00]
          rw [hX_eq, hY_eq]
          have hdx : (ix.val : ℝ) + (z v10 + z v11) - (ix.val : ℝ) = z v10 + z v11 := by ring
          have hdy : (iy.val : ℝ) + (z v01 + z v11) - (iy.val : ℝ) = z v01 + z v11 := by ring
          rw [hdx, hdy]
          rcases hz_ori with h01 | h10
          · rw [h01, zero_add]
            have hmin1 : min (z v10 + z v11) (z v11) = z v11 := min_eq_right (by linarith)
            have hmin0 : min 0 (z v11) = 0 := min_eq_left hz11
            have hmax1 : max (z v10 + z v11) (z v11) = z v10 + z v11 := max_eq_left (by linarith)
            have hmax0 : max 0 (z v10 + z v11) = z v10 + z v11 := max_eq_right (by linarith)
            rw [hmin1, hmin0, hmax1, hmax0]
            have hval : 1 + (0 : ℝ) - (z v10 + z v11) = z v00 := by linarith
            rw [hval, max_eq_right hz00]
          · rw [h10, zero_add]
            have hmin1 : min (z v11) (z v01 + z v11) = z v11 := min_eq_left (by linarith)
            have hmin0 : min 0 (z v11) = 0 := min_eq_left hz11
            have hmax1 : max (z v11) (z v01 + z v11) = z v01 + z v11 := max_eq_right (by linarith)
            have hmax0 : max 0 (z v01 + z v11) = z v01 + z v11 := max_eq_right (by linarith)
            rw [hmin1, hmin0, hmax1, hmax0]
            have hval : 1 + (0 : ℝ) - (z v01 + z v11) = z v00 := by linarith
            rw [hval, max_eq_right hz00]
        by_cases hu10 : u = v10
        · rw [hu10]
          dsimp [kuhnHat2D, v10]
          rw [hX_eq, hY_eq]
          push_cast
          have hdx : (ix.val : ℝ) + (z v10 + z v11) - ((ix.val : ℝ) + 1) = z v10 + z v11 - 1 := by ring
          have hdy : (iy.val : ℝ) + (z v01 + z v11) - (iy.val : ℝ) = z v01 + z v11 := by ring
          rw [hdx, hdy]
          have hmin1 : min (z v10 + z v11 - 1) (z v01 + z v11) = z v10 + z v11 - 1 :=
            min_eq_left (by linarith)
          have hmin0 : min 0 (z v10 + z v11 - 1) = z v10 + z v11 - 1 :=
            min_eq_right (by linarith)
          have hmax1 : max (z v10 + z v11 - 1) (z v01 + z v11) = z v01 + z v11 :=
            max_eq_right (by linarith)
          have hmax0 : max 0 (z v01 + z v11) = z v01 + z v11 :=
            max_eq_right (by linarith)
          rw [hmin1, hmin0, hmax1, hmax0]
          have hval : 1 + (z v10 + z v11 - 1) - (z v01 + z v11) = z v10 - z v01 := by ring
          rw [hval]
          rcases hz_ori with h01 | h10
          · rw [h01, sub_zero, max_eq_right hz10]
          · rw [h10, zero_sub, max_eq_left (by linarith)]
        by_cases hu01 : u = v01
        · rw [hu01]
          dsimp [kuhnHat2D, v01]
          rw [hX_eq, hY_eq]
          push_cast
          have hdx : (ix.val : ℝ) + (z v10 + z v11) - (ix.val : ℝ) = z v10 + z v11 := by ring
          have hdy : (iy.val : ℝ) + (z v01 + z v11) - ((iy.val : ℝ) + 1) = z v01 + z v11 - 1 := by ring
          rw [hdx, hdy]
          have hmin1 : min (z v10 + z v11) (z v01 + z v11 - 1) = z v01 + z v11 - 1 :=
            min_eq_right (by linarith)
          have hmin0 : min 0 (z v01 + z v11 - 1) = z v01 + z v11 - 1 :=
            min_eq_right (by linarith)
          have hmax1 : max (z v10 + z v11) (z v01 + z v11 - 1) = z v10 + z v11 :=
            max_eq_left (by linarith)
          have hmax0 : max 0 (z v10 + z v11) = z v10 + z v11 :=
            max_eq_right (by linarith)
          rw [hmin1, hmin0, hmax1, hmax0]
          have hval : 1 + (z v01 + z v11 - 1) - (z v10 + z v11) = z v01 - z v10 := by ring
          rw [hval]
          rcases hz_ori with h01 | h10
          · rw [h01, zero_sub, max_eq_left (by linarith)]
          · rw [h10, sub_zero, max_eq_right hz01]
        by_cases hu11 : u = v11
        · rw [hu11]
          dsimp [kuhnHat2D, v11]
          rw [hX_eq, hY_eq]
          push_cast
          have hdx : (ix.val : ℝ) + (z v10 + z v11) - ((ix.val : ℝ) + 1) = z v10 + z v11 - 1 := by ring
          have hdy : (iy.val : ℝ) + (z v01 + z v11) - ((iy.val : ℝ) + 1) = z v01 + z v11 - 1 := by ring
          rw [hdx, hdy]
          have hmax_le : max (z v10 + z v11 - 1) (z v01 + z v11 - 1) ≤ 0 :=
            max_le (by linarith) (by linarith)
          have hmax0 : max 0 (max (z v10 + z v11 - 1) (z v01 + z v11 - 1)) = 0 :=
            max_eq_left hmax_le
          have hmin_le : min (z v10 + z v11 - 1) (z v01 + z v11 - 1) ≤ 0 :=
            le_trans (min_le_left _ _) (by linarith)
          have hmin0 : min 0 (min (z v10 + z v11 - 1) (z v01 + z v11 - 1)) =
              min (z v10 + z v11 - 1) (z v01 + z v11 - 1) := min_eq_right hmin_le
          rw [hmax0, hmin0, sub_zero]
          rcases hz_ori with h01 | h10
          · rw [h01, zero_add]
            have hmin1 : min (z v10 + z v11 - 1) (z v11 - 1) = z v11 - 1 :=
              min_eq_right (by linarith)
            rw [hmin1, show 1 + (z v11 - 1) = z v11 by ring, max_eq_right hz11]
          · rw [h10, zero_add]
            have hmin1 : min (z v11 - 1) (z v01 + z v11 - 1) = z v11 - 1 :=
              min_eq_left (by linarith)
            rw [hmin1, show 1 + (z v11 - 1) = z v11 by ring, max_eq_right hz11]
        · 
          have hu_not_sq4 : u ∉ sq4 := by
            dsimp [sq4]; simp [hu00, hu10, hu01, hu11]
          have hzu0 : z u = 0 := hz_out u (fun h => hu_not_sq4 (htau_sub_sq4 h))
          rw [hzu0]
          have h_nat_out : u.1.val + 1 ≤ ix.val ∨ ix.val + 2 ≤ u.1.val ∨
              u.2.val + 1 ≤ iy.val ∨ iy.val + 2 ≤ u.2.val := by
            by_contra h_in
            have hx_cases : u.1.val = ix.val ∨ u.1.val = ix.val + 1 := by omega
            have hy_cases : u.2.val = iy.val ∨ u.2.val = iy.val + 1 := by omega
            rcases hx_cases with hx0 | hx1 <;> rcases hy_cases with hy0 | hy1
            · exact hu00 (Prod.ext (Fin.ext hx0) (Fin.ext hy0))
            · exact hu01 (Prod.ext (Fin.ext hx0) (Fin.ext hy1))
            · exact hu10 (Prod.ext (Fin.ext hx1) (Fin.ext hy0))
            · exact hu11 (Prod.ext (Fin.ext hx1) (Fin.ext hy1))
          dsimp [kuhnHat2D]
          apply max_eq_left
          let Δx := X - (u.1.val : ℝ)
          let Δy := Y - (u.2.val : ℝ)
          have hmin0_le : min (0 : ℝ) (min Δx Δy) ≤ 0 := min_le_left _ _
          have hmax0_ge : (0 : ℝ) ≤ max 0 (max Δx Δy) := le_max_left _ _
          rcases h_nat_out with hx_lo | hx_hi | hy_lo | hy_hi
          · have hx_r : (u.1.val : ℝ) + 1 ≤ (ix.val : ℝ) := by exact_mod_cast hx_lo
            have h1_le_dx : 1 ≤ Δx := by dsimp [Δx]; rw [hX_eq]; linarith
            have h1_le_max : 1 ≤ max (0 : ℝ) (max Δx Δy) :=
              le_trans h1_le_dx (le_trans (le_max_left _ _) (le_max_right _ _))
            linarith
          · have hx_r : (ix.val : ℝ) + 2 ≤ (u.1.val : ℝ) := by exact_mod_cast hx_hi
            have hdx_le : Δx ≤ -1 := by dsimp [Δx]; rw [hX_eq]; linarith
            have hmin_le : min (0 : ℝ) (min Δx Δy) ≤ -1 :=
              le_trans (min_le_right _ _) (le_trans (min_le_left _ _) hdx_le)
            linarith
          · have hy_r : (u.2.val : ℝ) + 1 ≤ (iy.val : ℝ) := by exact_mod_cast hy_lo
            have h1_le_dy : 1 ≤ Δy := by dsimp [Δy]; rw [hY_eq]; linarith
            have h1_le_max : 1 ≤ max (0 : ℝ) (max Δx Δy) :=
              le_trans h1_le_dy (le_trans (le_max_right _ _) (le_max_right _ _))
            linarith
          · have hy_r : (iy.val : ℝ) + 2 ≤ (u.2.val : ℝ) := by exact_mod_cast hy_hi
            have hdy_le : Δy ≤ -1 := by dsimp [Δy]; rw [hY_eq]; linarith
            have hmin_le : min (0 : ℝ) (min Δx Δy) ≤ -1 :=
              le_trans (min_le_right _ _) (le_trans (min_le_right _ _) hdy_le)
            linarith

      
      have hPsi_eq : ψ_sd z = w := by
        funext v
        have hz_le_u0 : ∀ q : GridVert m, z q ≤ z u₀ := by
          intro q
          rw [hz_u0]; dsimp [z]; split_ifs <;> linarith
        have hz_le_u1 : ∀ q : GridVert m, q ≠ u₀ → z q ≤ z u₁ := by
          intro q hq0
          rw [hz_u1]; dsimp [z]; simp only [hq0, ↓reduceIte]; split_ifs <;> linarith
        have hz_le_u2 : ∀ q : GridVert m, q ≠ u₀ → q ≠ u₁ → z q ≤ z u₂ := by
          intro q hq0 hq1
          rw [hz_u2]; dsimp [z]; simp only [hq0, hq1, ↓reduceIte]; split_ifs <;> linarith

        by_cases hva : v = v_a
        · rw [hva]
          dsimp [ψ_sd]
          have hmin : (fc1kSimpOf m v_a).inf' (hSimp_ne v_a) z = z u₀ := by
            refine le_antisymm ?_ ?_
            · exact Finset.inf'_le z (by rw [hva_s]; simp)
            · refine Finset.le_inf' (hSimp_ne v_a) z fun b hb => ?_
              rw [hva_s, Finset.mem_singleton] at hb
              rw [hb]
          have hmax : (Finset.univ \ fc1kSimpOf m v_a).sup' (hCompl_ne v_a) z = z u₁ := by
            refine le_antisymm ?_ ?_
            · refine Finset.sup'_le (hCompl_ne v_a) z fun b hb => ?_
              have hb_ne : b ≠ u₀ := by
                have := (Finset.mem_sdiff.mp hb).2
                rwa [hva_s, Finset.mem_singleton] at this
              exact hz_le_u1 b hb_ne
            · refine Finset.le_sup' z ?_
              rw [Finset.mem_sdiff, hva_s, Finset.mem_singleton]
              exact ⟨Finset.mem_univ u₁, hu01.symm⟩
          rw [hmin, hmax, hva_s, Finset.card_singleton, Nat.cast_one, one_mul]
          have hdiff : z u₀ - z u₁ = w v_a := by rw [hz_u0, hz_u1]; ring
          rw [hdiff, max_eq_right hwa0]
        by_cases hvb : v = v_b
        · rw [hvb]
          dsimp [ψ_sd]
          have hmin : (fc1kSimpOf m v_b).inf' (hSimp_ne v_b) z = z u₁ := by
            refine le_antisymm ?_ ?_
            · exact Finset.inf'_le z (by rw [hvb_s]; simp)
            · refine Finset.le_inf' (hSimp_ne v_b) z fun b hb => ?_
              rw [hvb_s, Finset.mem_insert, Finset.mem_singleton] at hb
              rcases hb with rfl | rfl
              · rw [hz_u0, hz_u1]; linarith
              · exact le_rfl
          have hmax : (Finset.univ \ fc1kSimpOf m v_b).sup' (hCompl_ne v_b) z = z u₂ := by
            refine le_antisymm ?_ ?_
            · refine Finset.sup'_le (hCompl_ne v_b) z fun b hb => ?_
              have hb_not : b ∉ ({u₀, u₁} : Finset (GridVert m)) := by
                have := (Finset.mem_sdiff.mp hb).2; rwa [hvb_s] at this
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb_not
              exact hz_le_u2 b hb_not.1 hb_not.2
            · refine Finset.le_sup' z ?_
              rw [Finset.mem_sdiff, hvb_s]
              exact ⟨Finset.mem_univ u₂, by simp [hu02.symm, hu12.symm]⟩
          rw [hmin, hmax, hvb_s, Finset.card_pair hu01]
          have hdiff : z u₁ - z u₂ = (1 / 2 : ℝ) * w v_b := by rw [hz_u1, hz_u2]; ring
          rw [hdiff, max_eq_right (by linarith)]
          norm_num; ring
        by_cases hvc : v = v_c
        · rw [hvc]
          dsimp [ψ_sd]
          have hmin : (fc1kSimpOf m v_c).inf' (hSimp_ne v_c) z = z u₂ := by
            refine le_antisymm ?_ ?_
            · exact Finset.inf'_le z (by rw [hvc_s]; simp)
            · refine Finset.le_inf' (hSimp_ne v_c) z fun b hb => ?_
              rw [hvc_s, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hb
              rcases hb with rfl | rfl | rfl
              · rw [hz_u0, hz_u2]; linarith
              · rw [hz_u1, hz_u2]; linarith
              · exact le_rfl
          have hmax : (Finset.univ \ fc1kSimpOf m v_c).sup' (hCompl_ne v_c) z = 0 := by
            refine le_antisymm ?_ ?_
            · refine Finset.sup'_le (hCompl_ne v_c) z fun b hb => ?_
              have hb_not : b ∉ ({u₀, u₁, u₂} : Finset (GridVert m)) := by
                have := (Finset.mem_sdiff.mp hb).2; rwa [hvc_s] at this
              rw [hz_out b hb_not]
            · obtain ⟨r, hr⟩ := hCompl_ne v_c
              exact le_trans (hz_nonneg r) (Finset.le_sup' z hr)
          rw [hmin, hmax, hvc_s, show ({u₀, u₁, u₂} : Finset (GridVert m)).card = 3 by simp [hu01, hu02, hu12],
            sub_zero, hz_u2, max_eq_right (by linarith)]
          norm_num; ring
        · 
          have hwv0 : w v = 0 := hw_supp' v (by simp [hva, hvb, hvc])
          rw [hwv0]
          dsimp [ψ_sd]
          let σ := fc1kSimpOf m v
          have hσ_ne_a : σ ≠ {u₀} := fun h => hva (hSimp_inj (h.trans hva_s.symm))
          have hσ_ne_b : σ ≠ {u₀, u₁} := fun h => hvb (hSimp_inj (h.trans hvb_s.symm))
          have hσ_ne_c : σ ≠ {u₀, u₁, u₂} := fun h => hvc (hSimp_inj (h.trans hvc_s.symm))
          have hle_minmax : σ.inf' (hSimp_ne v) z ≤ (Finset.univ \ σ).sup' (hCompl_ne v) z := by
            by_cases hsub : σ ⊆ ({u₀, u₁, u₂} : Finset (GridVert m))
            · by_cases hu0_in : u₀ ∈ σ
              · by_cases hu1_in : u₁ ∈ σ
                · exfalso
                  by_cases hu2_in : u₂ ∈ σ
                  · apply hσ_ne_c
                    ext x; constructor
                    · exact fun hx => hsub hx
                    · intro hx
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                      rcases hx with rfl | rfl | rfl <;> assumption
                  · apply hσ_ne_b
                    ext x; constructor
                    · intro hx
                      have hx3 := hsub hx
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hx3 ⊢
                      rcases hx3 with rfl | rfl | rfl
                      · left; rfl
                      · right; rfl
                      · exact False.elim (hu2_in hx)
                    · intro hx
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                      rcases hx with rfl | rfl <;> assumption
                · have hu2_in : u₂ ∈ σ := by
                    by_contra hu2_not
                    apply hσ_ne_a
                    ext x; constructor
                    · intro hx
                      have hx3 := hsub hx
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hx3 ⊢
                      rcases hx3 with rfl | rfl | rfl
                      · rfl
                      · exact False.elim (hu1_in hx)
                      · exact False.elim (hu2_not hx)
                    · intro hx
                      rw [Finset.mem_singleton.mp hx]; exact hu0_in
                  have hu1_out : u₁ ∈ Finset.univ \ σ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u₁, hu1_in⟩
                  calc σ.inf' (hSimp_ne v) z ≤ z u₂ := Finset.inf'_le z hu2_in
                    _ ≤ z u₁ := by rw [hz_u1, hz_u2]; linarith
                    _ ≤ (Finset.univ \ σ).sup' (hCompl_ne v) z := Finset.le_sup' z hu1_out
              · obtain ⟨q, hq⟩ := hSimp_ne v
                have hu0_out : u₀ ∈ Finset.univ \ σ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u₀, hu0_in⟩
                calc σ.inf' (hSimp_ne v) z ≤ z q := Finset.inf'_le z hq
                  _ ≤ z u₀ := hz_le_u0 q
                  _ ≤ (Finset.univ \ σ).sup' (hCompl_ne v) z := Finset.le_sup' z hu0_out
            · obtain ⟨q, hq_in, hq_not⟩ := Finset.not_subset.mp hsub
              obtain ⟨r, hr_out⟩ := hCompl_ne v
              calc σ.inf' (hSimp_ne v) z ≤ z q := Finset.inf'_le z hq_in
                _ = 0 := hz_out q hq_not
                _ ≤ z r := hz_nonneg r
                _ ≤ (Finset.univ \ σ).sup' (hCompl_ne v) z := Finset.le_sup' z hr_out
          rw [max_eq_left (sub_nonpos.mpr hle_minmax), mul_zero]

      dsimp [g_inv, X, Y] at hHat_eq ⊢
      rw [hHat_eq, hPsi_eq]

    intro w₁ hw₁ w₂ hw₂ hEq
    calc w₁ = g_inv (fc1kGeomD m w₁) := (hLeftInv w₁ hw₁).symm
      _ = g_inv (fc1kGeomD m w₂) := by rw [hEq]
      _ = w₂ := hLeftInv w₂ hw₂

  
  
  
  have hImgSq : (fc1kGeomD m) '' S_sq = closedSquare2 1 := by
    ext p
    constructor
    · rintro ⟨w, ⟨f, _, hw⟩, rfl⟩
      exact hGeom_in_sq w hw.1 hw.2.1
    · intro hp
      obtain ⟨ix, tx, htx0, htx1, hpx⟩ := hClamp1D p.1 hp.1
      obtain ⟨iy, ty, hty0, hty1, hpy⟩ := hClamp1D p.2 hp.2
      let v00 : GridVert m := (⟨ix.val, Nat.lt_succ_of_lt ix.isLt⟩, ⟨iy.val, Nat.lt_succ_of_lt iy.isLt⟩)
      let v10 : GridVert m := (⟨ix.val + 1, Nat.succ_lt_succ ix.isLt⟩, ⟨iy.val, Nat.lt_succ_of_lt iy.isLt⟩)
      let v01 : GridVert m := (⟨ix.val, Nat.lt_succ_of_lt ix.isLt⟩, ⟨iy.val + 1, Nat.succ_lt_succ iy.isLt⟩)
      let v11 : GridVert m := (⟨ix.val + 1, Nat.succ_lt_succ ix.isLt⟩, ⟨iy.val + 1, Nat.succ_lt_succ iy.isLt⟩)
      have h00_10 : v00 ≠ v10 := by intro h; have := congrArg (fun q : GridVert m => q.1.val) h; dsimp [v00, v10] at this; omega
      have h00_01 : v00 ≠ v01 := by intro h; have := congrArg (fun q : GridVert m => q.2.val) h; dsimp [v00, v01] at this; omega
      have h00_11 : v00 ≠ v11 := by intro h; have := congrArg (fun q : GridVert m => q.1.val) h; dsimp [v00, v11] at this; omega
      have h10_11 : v10 ≠ v11 := by intro h; have := congrArg (fun q : GridVert m => q.2.val) h; dsimp [v10, v11] at this; omega
      have h01_11 : v01 ≠ v11 := by intro h; have := congrArg (fun q : GridVert m => q.1.val) h; dsimp [v01, v11] at this; omega

      have hRawTri : ∃ (t : FC1KKuhnTriIdx m) (r₀ r₁ r₂ : GridVert m) (α₀ α₁ α₂ : ℝ),
          r₀ ≠ r₁ ∧ r₀ ≠ r₂ ∧ r₁ ≠ r₂ ∧
          fc1kKuhnTri m t = {r₀, r₁, r₂} ∧
          0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧
          α₀ • gridVertNom2D m r₀ + α₁ • gridVertNom2D m r₁ + α₂ • gridVertNom2D m r₂ = p := by
        by_cases hdiag : ty ≤ tx
        · refine ⟨((ix, iy), ⟨0, by omega⟩), v00, v10, v11, 1 - tx, tx - ty, ty,
            h00_10, h00_11, h10_11, rfl, by linarith, by linarith, hty0, by ring, ?_⟩
          apply Prod.ext
          · dsimp [gridVertNom2D, v00, v10, v11]; push_cast
            calc (1 - tx) * (-1 + (ix.val : ℝ) / (m : ℝ)) +
                  (tx - ty) * (-1 + ((ix.val : ℝ) + 1) / (m : ℝ)) +
                  ty * (-1 + ((ix.val : ℝ) + 1) / (m : ℝ))
                = -1 + ((ix.val : ℝ) + tx) / (m : ℝ) := by field_simp [hm_ne]; ring
              _ = p.1 := hpx
          · dsimp [gridVertNom2D, v00, v10, v11]; push_cast
            calc (1 - tx) * (-1 + (iy.val : ℝ) / (m : ℝ)) +
                  (tx - ty) * (-1 + (iy.val : ℝ) / (m : ℝ)) +
                  ty * (-1 + ((iy.val : ℝ) + 1) / (m : ℝ))
                = -1 + ((iy.val : ℝ) + ty) / (m : ℝ) := by field_simp [hm_ne]; ring
              _ = p.2 := hpy
        · refine ⟨((ix, iy), ⟨1, by omega⟩), v00, v01, v11, 1 - ty, ty - tx, tx,
            h00_01, h00_11, h01_11, rfl, by linarith, by linarith, htx0, by ring, ?_⟩
          apply Prod.ext
          · dsimp [gridVertNom2D, v00, v01, v11]; push_cast
            calc (1 - ty) * (-1 + (ix.val : ℝ) / (m : ℝ)) +
                  (ty - tx) * (-1 + (ix.val : ℝ) / (m : ℝ)) +
                  tx * (-1 + ((ix.val : ℝ) + 1) / (m : ℝ))
                = -1 + ((ix.val : ℝ) + tx) / (m : ℝ) := by field_simp [hm_ne]; ring
              _ = p.1 := hpx
          · dsimp [gridVertNom2D, v00, v01, v11]; push_cast
            calc (1 - ty) * (-1 + (iy.val : ℝ) / (m : ℝ)) +
                  (ty - tx) * (-1 + ((iy.val : ℝ) + 1) / (m : ℝ)) +
                  tx * (-1 + ((iy.val : ℝ) + 1) / (m : ℝ))
                = -1 + ((iy.val : ℝ) + ty) / (m : ℝ) := by field_simp [hm_ne]; ring
              _ = p.2 := hpy

      obtain ⟨t, r₀, r₁, r₂, α₀, α₁, α₂,
          hr01, hr02, hr12, htau_r, hα0, hα1, hα2, hα_sum, hα_comb⟩ := hRawTri

      have hSorted : ∃ (q₀ q₁ q₂ : GridVert m) (β₀ β₁ β₂ : ℝ),
          q₀ ≠ q₁ ∧ q₀ ≠ q₂ ∧ q₁ ≠ q₂ ∧
          fc1kKuhnTri m t = {q₀, q₁, q₂} ∧
          0 ≤ β₂ ∧ β₂ ≤ β₁ ∧ β₁ ≤ β₀ ∧ β₀ + β₁ + β₂ = 1 ∧
          β₀ • gridVertNom2D m q₀ + β₁ • gridVertNom2D m q₁ + β₂ • gridVertNom2D m q₂ = p := by
        rcases le_total α₁ α₀ with h01 | h10
        · rcases le_total α₂ α₁ with h12 | h21
          · exact ⟨r₀, r₁, r₂, α₀, α₁, α₂, hr01, hr02, hr12, htau_r, hα2, h12, h01, hα_sum, hα_comb⟩
          · rcases le_total α₂ α₀ with h02 | h20
            · refine ⟨r₀, r₂, r₁, α₀, α₂, α₁, hr02, hr01, hr12.symm, ?_, hα1, h21, h02, by linarith, ?_⟩
              · rw [htau_r]; ext x; simp; tauto
              · rw [← hα_comb]; abel
            · refine ⟨r₂, r₀, r₁, α₂, α₀, α₁, hr02.symm, hr12.symm, hr01, ?_, hα1, h01, h20, by linarith, ?_⟩
              · rw [htau_r]; ext x; simp; tauto
              · rw [← hα_comb]; abel
        · rcases le_total α₂ α₀ with h02 | h20
          · refine ⟨r₁, r₀, r₂, α₁, α₀, α₂, hr01.symm, hr12, hr02, ?_, hα2, h02, h10, by linarith, ?_⟩
            · rw [htau_r]; ext x; simp; tauto
            · rw [← hα_comb]; abel
          · rcases le_total α₂ α₁ with h12 | h21
            · refine ⟨r₁, r₂, r₀, α₁, α₂, α₀, hr12, hr01.symm, hr02.symm, ?_, hα0, h20, h12, by linarith, ?_⟩
              · rw [htau_r]; ext x; simp; tauto
              · rw [← hα_comb]; abel
            · refine ⟨r₂, r₁, r₀, α₂, α₁, α₀, hr12.symm, hr02.symm, hr01.symm, ?_, hα0, h10, h21, by linarith, ?_⟩
              · rw [htau_r]; ext x; simp; tauto
              · rw [← hα_comb]; abel

      obtain ⟨q₀, q₁, q₂, β₀, β₁, β₂,
          hq01, hq02, hq12, htau_q, hβ2, hβ21, hβ10, hβ_sum, hβ_comb⟩ := hSorted

      let τ := fc1kKuhnTri m t
      have hfl₀ : (q₀, ({q₀, q₁} : Finset (GridVert m)), τ) ∈ fc1kAllFlags m := by
        refine Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, Finset.mem_biUnion.mpr
          ⟨{q₀, q₁}, Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hq01⟩,
            Finset.mem_image.mpr ⟨q₀, by simp, rfl⟩⟩⟩
        rw [htau_q]; intro x hx; simp at hx ⊢; tauto
      let fl : {x // x ∈ fc1kAllFlags m} := ⟨(q₀, {q₀, q₁}, τ), hfl₀⟩
      have hf_in_sq : fc1kFlagTri m fl ∈ fc1kTrisOf m Finset.univ := by
        unfold fc1kTrisOf
        refine List.mem_map.mpr ⟨fl, Finset.mem_toList.mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_attach _ fl, Finset.mem_univ _⟩), rfl⟩

      have hs_a : ({q₀} : Finset (GridVert m)) ∈ fc1kSimplices m :=
        Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, Finset.mem_erase.mpr
          ⟨Finset.singleton_ne_empty q₀, Finset.mem_powerset.mpr
            (by rw [htau_q]; intro x hx; simp at hx ⊢; left; exact hx)⟩⟩
      have hs_b : ({q₀, q₁} : Finset (GridVert m)) ∈ fc1kSimplices m :=
        Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, Finset.mem_erase.mpr
          ⟨by simp, Finset.mem_powerset.mpr (by rw [htau_q]; intro x hx; simp at hx ⊢; tauto)⟩⟩
      have hs_c : τ ∈ fc1kSimplices m :=
        Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, Finset.mem_erase.mpr
          ⟨by dsimp [τ]; rw [htau_q]; simp, Finset.mem_powerset.mpr Finset.Subset.rfl⟩⟩
      let v_a : Fin (fc1kND m) := fc1kEquiv m ⟨{q₀}, hs_a⟩
      let v_b : Fin (fc1kND m) := fc1kEquiv m ⟨{q₀, q₁}, hs_b⟩
      let v_c : Fin (fc1kND m) := fc1kEquiv m ⟨τ, hs_c⟩
      have hva_s : fc1kSimpOf m v_a = {q₀} := hSimp_apply _ _
      have hvb_s : fc1kSimpOf m v_b = {q₀, q₁} := hSimp_apply _ _
      have hvc_s : fc1kSimpOf m v_c = {q₀, q₁, q₂} := (hSimp_apply _ _).trans htau_q
      have hva_vb : v_a ≠ v_b := by
        intro h; have hc := congrArg (fun v => (fc1kSimpOf m v).card) h
        rw [hva_s, hvb_s] at hc; simp [hq01] at hc
      have hva_vc : v_a ≠ v_c := by
        intro h; have hc := congrArg (fun v => (fc1kSimpOf m v).card) h
        rw [hva_s, hvc_s] at hc; simp [hq01, hq02, hq12] at hc
      have hvb_vc : v_b ≠ v_c := by
        intro h; have hc := congrArg (fun v => (fc1kSimpOf m v).card) h
        rw [hvb_s, hvc_s] at hc; simp [hq01, hq02, hq12] at hc
      have hftri_eq : fc1kFlagTri m fl = {v_a, v_b, v_c} := by
        unfold fc1kFlagTri; rfl

      let w : Fin (fc1kND m) → ℝ := fun v =>
        if v = v_a then β₀ - β₁
        else if v = v_b then 2 * (β₁ - β₂)
        else if v = v_c then 3 * β₂
        else 0
      have hw_supp' : ∀ v : Fin (fc1kND m), v ∉ ({v_a, v_b, v_c} : Finset (Fin (fc1kND m))) → w v = 0 := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
        simp [w, hv.1, hv.2.1, hv.2.2]
      have hw_va : w v_a = β₀ - β₁ := by simp [w]
      have hw_vb : w v_b = 2 * (β₁ - β₂) := by simp [w, hva_vb.symm]
      have hw_vc : w v_c = 3 * β₂ := by simp [w, hva_vc.symm, hvb_vc.symm]

      have hw_simp : w ∈ simplexCarrier (fc1kND m) (fc1kFlagTri m fl) := by
        refine ⟨?_, ?_, ?_⟩
        · intro v; dsimp [w]; split_ifs <;> linarith
        · have := hSum3 hva_vb hva_vc hvb_vc hw_supp' (fun _ => (1 : ℝ))
          simp only [mul_one] at this
          rw [this, hw_va, hw_vb, hw_vc]; linarith
        · intro v hv; exact hw_supp' v (by rwa [← hftri_eq])

      refine ⟨w, ⟨fc1kFlagTri m fl, hf_in_sq, hw_simp⟩, ?_⟩
      have hq0_not : q₀ ∉ ({q₁, q₂} : Finset (GridVert m)) := by simp [hq01, hq02]
      apply Prod.ext
      · rw [hGeom_fst w, hSum3 hva_vb hva_vc hvb_vc hw_supp' (fun v => (fc1kCentroid2D m v).1),
          hw_va, hw_vb, hw_vc,
          hCent_fst v_a, hva_s, Finset.card_singleton, Finset.sum_singleton,
          hCent_fst v_b, hvb_s, Finset.card_pair hq01, Finset.sum_pair hq01,
          hCent_fst v_c, hvc_s, show ({q₀, q₁, q₂} : Finset (GridVert m)).card = 3 by simp [hq01, hq02, hq12],
          Finset.sum_insert hq0_not, Finset.sum_pair hq12]
        have hp1 := congrArg Prod.fst hβ_comb
        dsimp at hp1
        norm_num
        linarith
      · rw [hGeom_snd w, hSum3 hva_vb hva_vc hvb_vc hw_supp' (fun v => (fc1kCentroid2D m v).2),
          hw_va, hw_vb, hw_vc,
          hCent_snd v_a, hva_s, Finset.card_singleton, Finset.sum_singleton,
          hCent_snd v_b, hvb_s, Finset.card_pair hq01, Finset.sum_pair hq01,
          hCent_snd v_c, hvc_s, show ({q₀, q₁, q₂} : Finset (GridVert m)).card = 3 by simp [hq01, hq02, hq12],
          Finset.sum_insert hq0_not, Finset.sum_pair hq12]
        have hp2 := congrArg Prod.snd hβ_comb
        dsimp at hp2
        norm_num
        linarith

  
  
  
  have hImgBdry : (fc1kGeomD m) '' surf2BdryCarrier (fc1kND m) (fc1kTrisOf m Finset.univ) =
      {p : ℝ × ℝ | p ∈ closedSquare2 1 ∧ max (|p.1|) (|p.2|) = 1} := by
    have hSegBdry : ∀ (a b : GridVert m) (t_k : FC1KKuhnTriIdx m) (δ : ℝ),
        a ≠ b →
        IsFC1KPerimEdge0 m ({a, b} : Finset (GridVert m)) →
        ({a, b} : Finset (GridVert m)) ⊆ fc1kKuhnTri m t_k →
        0 ≤ δ → δ ≤ 1 →
        (1 - δ) • gridVertNom2D m a + δ • gridVertNom2D m b ∈
          (fc1kGeomD m) '' surf2BdryCarrier (fc1kND m) (fc1kTrisOf m Finset.univ) := by
      intro a b t_k δ hab hPerim0 hSub hδ0 hδ1
      have ha_s : ({a} : Finset (GridVert m)) ∈ fc1kSimplices m :=
        Finset.mem_biUnion.mpr ⟨t_k, Finset.mem_univ t_k, Finset.mem_erase.mpr
          ⟨Finset.singleton_ne_empty a, Finset.mem_powerset.mpr
            (Finset.Subset.trans (by intro x hx; simp at hx ⊢; left; exact hx) hSub)⟩⟩
      have hb_s : ({b} : Finset (GridVert m)) ∈ fc1kSimplices m :=
        Finset.mem_biUnion.mpr ⟨t_k, Finset.mem_univ t_k, Finset.mem_erase.mpr
          ⟨Finset.singleton_ne_empty b, Finset.mem_powerset.mpr
            (Finset.Subset.trans (by intro x hx; simp at hx ⊢; right; exact hx) hSub)⟩⟩
      have hab_s : ({a, b} : Finset (GridVert m)) ∈ fc1kSimplices m :=
        Finset.mem_biUnion.mpr ⟨t_k, Finset.mem_univ t_k, Finset.mem_erase.mpr
          ⟨by simp, Finset.mem_powerset.mpr hSub⟩⟩
      let v_a : Fin (fc1kND m) := fc1kEquiv m ⟨{a}, ha_s⟩
      let v_b : Fin (fc1kND m) := fc1kEquiv m ⟨{b}, hb_s⟩
      let v_e : Fin (fc1kND m) := fc1kEquiv m ⟨{a, b}, hab_s⟩
      have hva_s : fc1kSimpOf m v_a = {a} := hSimp_apply _ _
      have hvb_s : fc1kSimpOf m v_b = {b} := hSimp_apply _ _
      have hve_s : fc1kSimpOf m v_e = {a, b} := hSimp_apply _ _
      have hva_ve : v_a ≠ v_e := by
        intro h; have hc := congrArg (fun v => (fc1kSimpOf m v).card) h
        rw [hva_s, hve_s] at hc; simp [hab] at hc
      have hvb_ve : v_b ≠ v_e := by
        intro h; have hc := congrArg (fun v => (fc1kSimpOf m v).card) h
        rw [hvb_s, hve_s] at hc; simp [hab] at hc
      have hSum2 : ∀ {v₁ v₂ : Fin (fc1kND m)} {w : Fin (fc1kND m) → ℝ},
          v₁ ≠ v₂ →
          (∀ v : Fin (fc1kND m), v ∉ ({v₁, v₂} : Finset (Fin (fc1kND m))) → w v = 0) →
          ∀ F : Fin (fc1kND m) → ℝ,
            (∑ v : Fin (fc1kND m), w v * F v) = w v₁ * F v₁ + w v₂ * F v₂ := by
        intro v₁ v₂ w hv12 hsupp F
        rw [← Finset.sum_subset (Finset.subset_univ ({v₁, v₂} : Finset (Fin (fc1kND m))))
          (fun x _ hx => by rw [hsupp x hx, zero_mul]), Finset.sum_pair hv12]
      by_cases hhalf : δ ≤ 1 / 2
      · let E : Finset (Fin (fc1kND m)) := {v_a, v_e}
        have hE_bdry : E ∈ surf2BdryEdges (fc1kND m) (fc1kTrisOf m Finset.univ) :=
          (hPerimIff E).mpr ⟨v_a, v_e, a, {a, b}, hPerim0, by simp, hva_s, hve_s, rfl⟩
        let w : Fin (fc1kND m) → ℝ := fun v =>
          if v = v_a then 1 - 2 * δ else if v = v_e then 2 * δ else 0
        have hsupp : ∀ v : Fin (fc1kND m), v ∉ E → w v = 0 := by
          intro v hv; dsimp [E] at hv
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
          simp [w, hv.1, hv.2]
        have hw_simp : w ∈ simplexCarrier (fc1kND m) E := by
          refine ⟨fun v => by dsimp [w]; split_ifs <;> linarith, ?_, hsupp⟩
          have := hSum2 hva_ve hsupp (fun _ => (1 : ℝ))
          simp only [mul_one] at this
          rw [this]; simp [w, hva_ve.symm]
        refine ⟨w, ⟨E, hE_bdry, hw_simp⟩, ?_⟩
        apply Prod.ext
        · rw [hGeom_fst w, hSum2 hva_ve hsupp (fun v => (fc1kCentroid2D m v).1)]
          simp only [w, ↓reduceIte, hva_ve.symm]
          rw [hCent_fst v_a, hva_s, Finset.card_singleton, Finset.sum_singleton,
            hCent_fst v_e, hve_s, Finset.card_pair hab, Finset.sum_pair hab]
          dsimp; norm_num; ring
        · rw [hGeom_snd w, hSum2 hva_ve hsupp (fun v => (fc1kCentroid2D m v).2)]
          simp only [w, ↓reduceIte, hva_ve.symm]
          rw [hCent_snd v_a, hva_s, Finset.card_singleton, Finset.sum_singleton,
            hCent_snd v_e, hve_s, Finset.card_pair hab, Finset.sum_pair hab]
          dsimp; norm_num; ring
      · let E : Finset (Fin (fc1kND m)) := {v_b, v_e}
        have hE_bdry : E ∈ surf2BdryEdges (fc1kND m) (fc1kTrisOf m Finset.univ) :=
          (hPerimIff E).mpr ⟨v_b, v_e, b, {a, b}, hPerim0, by simp, hvb_s, hve_s, rfl⟩
        let w : Fin (fc1kND m) → ℝ := fun v =>
          if v = v_b then 2 * δ - 1 else if v = v_e then 2 * (1 - δ) else 0
        have hsupp : ∀ v : Fin (fc1kND m), v ∉ E → w v = 0 := by
          intro v hv; dsimp [E] at hv
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
          simp [w, hv.1, hv.2]
        have hw_simp : w ∈ simplexCarrier (fc1kND m) E := by
          refine ⟨fun v => by dsimp [w]; split_ifs <;> linarith, ?_, hsupp⟩
          have := hSum2 hvb_ve hsupp (fun _ => (1 : ℝ))
          simp only [mul_one] at this
          rw [this]; simp [w, hvb_ve.symm]; ring
        refine ⟨w, ⟨E, hE_bdry, hw_simp⟩, ?_⟩
        apply Prod.ext
        · rw [hGeom_fst w, hSum2 hvb_ve hsupp (fun v => (fc1kCentroid2D m v).1)]
          simp only [w, ↓reduceIte, hvb_ve.symm]
          rw [hCent_fst v_b, hvb_s, Finset.card_singleton, Finset.sum_singleton,
            hCent_fst v_e, hve_s, Finset.card_pair hab, Finset.sum_pair hab]
          dsimp; norm_num; ring
        · rw [hGeom_snd w, hSum2 hvb_ve hsupp (fun v => (fc1kCentroid2D m v).2)]
          simp only [w, ↓reduceIte, hvb_ve.symm]
          rw [hCent_snd v_b, hvb_s, Finset.card_singleton, Finset.sum_singleton,
            hCent_snd v_e, hve_s, Finset.card_pair hab, Finset.sum_pair hab]
          dsimp; norm_num; ring

    ext p
    constructor
    · 
      rintro ⟨w, ⟨E, hE_mem, hw⟩, rfl⟩
      have hp_sq : fc1kGeomD m w ∈ closedSquare2 1 := hGeom_in_sq w hw.1 hw.2.1
      have hmax_le : max (|(fc1kGeomD m w).1|) (|(fc1kGeomD m w).2|) ≤ 1 :=
        max_le hp_sq.1 hp_sq.2
      refine ⟨hp_sq, le_antisymm hmax_le ?_⟩
      obtain ⟨v_u, v_e, u, e, hPerim0, hu_e, hvu_s, hve_s, rfl⟩ := (hPerimIff E).mp hE_mem
      have hPin1 : ∀ c : ℝ, (∀ x ∈ e, (gridVertNom2D m x).1 = c) → (fc1kGeomD m w).1 = c := by
        intro c hc
        have hvc : ∀ v ∈ ({v_u, v_e} : Finset (Fin (fc1kND m))), (fc1kCentroid2D m v).1 = c := by
          intro v hv
          have hsub_e : fc1kSimpOf m v ⊆ e := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl
            · rw [hvu_s]; exact Finset.singleton_subset_iff.mpr hu_e
            · rw [hve_s]
          rw [hCent_fst v]
          have hsum_c : ∑ x ∈ fc1kSimpOf m v, (gridVertNom2D m x).1 = ∑ _x ∈ fc1kSimpOf m v, c :=
            Finset.sum_congr rfl fun x hx => hc x (hsub_e hx)
          rw [hsum_c, Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ (hSimp_card_ne v)]
        rw [hGeom_fst w]
        have hpt : ∀ v : Fin (fc1kND m), w v * (fc1kCentroid2D m v).1 = w v * c := by
          intro v
          by_cases hv : v ∈ ({v_u, v_e} : Finset (Fin (fc1kND m)))
          · rw [hvc v hv]
          · rw [hw.2.2 v hv, zero_mul, zero_mul]
        calc ∑ v : Fin (fc1kND m), w v * (fc1kCentroid2D m v).1
            = ∑ v : Fin (fc1kND m), w v * c := Finset.sum_congr rfl fun v _ => hpt v
          _ = (∑ v : Fin (fc1kND m), w v) * c := (Finset.sum_mul _ _ _).symm
          _ = c := by rw [hw.2.1, one_mul]
      have hPin2 : ∀ c : ℝ, (∀ x ∈ e, (gridVertNom2D m x).2 = c) → (fc1kGeomD m w).2 = c := by
        intro c hc
        have hvc : ∀ v ∈ ({v_u, v_e} : Finset (Fin (fc1kND m))), (fc1kCentroid2D m v).2 = c := by
          intro v hv
          have hsub_e : fc1kSimpOf m v ⊆ e := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl
            · rw [hvu_s]; exact Finset.singleton_subset_iff.mpr hu_e
            · rw [hve_s]
          rw [hCent_snd v]
          have hsum_c : ∑ x ∈ fc1kSimpOf m v, (gridVertNom2D m x).2 = ∑ _x ∈ fc1kSimpOf m v, c :=
            Finset.sum_congr rfl fun x hx => hc x (hsub_e hx)
          rw [hsum_c, Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ (hSimp_card_ne v)]
        rw [hGeom_snd w]
        have hpt : ∀ v : Fin (fc1kND m), w v * (fc1kCentroid2D m v).2 = w v * c := by
          intro v
          by_cases hv : v ∈ ({v_u, v_e} : Finset (Fin (fc1kND m)))
          · rw [hvc v hv]
          · rw [hw.2.2 v hv, zero_mul, zero_mul]
        calc ∑ v : Fin (fc1kND m), w v * (fc1kCentroid2D m v).2
            = ∑ v : Fin (fc1kND m), w v * c := Finset.sum_congr rfl fun v _ => hpt v
          _ = (∑ v : Fin (fc1kND m), w v) * c := (Finset.sum_mul _ _ _).symm
          _ = c := by rw [hw.2.1, one_mul]
      rcases hPerim0 with ⟨ix, hbot | htop⟩ | ⟨iy, hleft | hright⟩
      · have heq : (fc1kGeomD m w).2 = -1 := by
          apply hPin2 (-1)
          intro x hx; rw [hbot] at hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> simp [gridVertNom2D]
        exact le_trans (by rw [heq]; norm_num) (le_max_right _ _)
      · have heq : (fc1kGeomD m w).2 = 1 := by
          apply hPin2 1
          intro x hx; rw [htop] at hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> (dsimp [gridVertNom2D]; push_cast; field_simp [hm_ne]; ring)
        exact le_trans (by rw [heq]; norm_num) (le_max_right _ _)
      · have heq : (fc1kGeomD m w).1 = -1 := by
          apply hPin1 (-1)
          intro x hx; rw [hleft] at hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> simp [gridVertNom2D]
        exact le_trans (by rw [heq]; norm_num) (le_max_left _ _)
      · have heq : (fc1kGeomD m w).1 = 1 := by
          apply hPin1 1
          intro x hx; rw [hright] at hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> (dsimp [gridVertNom2D]; push_cast; field_simp [hm_ne]; ring)
        exact le_trans (by rw [heq]; norm_num) (le_max_left _ _)

    · 
      rintro ⟨hp_sq, hmax⟩
      have hwall : |p.1| = 1 ∨ |p.2| = 1 := by
        rcases le_total (|p.1|) (|p.2|) with hle | hge
        · right; rw [← hmax, max_eq_right hle]
        · left; rw [← hmax, max_eq_left hge]
      rcases hwall with hp1_abs | hp2_abs
      · rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hp1_abs with hp1 | hp1
        · 
          obtain ⟨k, δ, hδ0, hδ1, hp2⟩ := hClamp1D p.2 hp_sq.2
          let a : GridVert m := (⟨2 * m, Nat.lt_succ_self (2 * m)⟩, ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
          let b : GridVert m := (⟨2 * m, Nat.lt_succ_self (2 * m)⟩, ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)
          have hab : a ≠ b := by
            intro h; have := congrArg (fun q : GridVert m => q.2.val) h; dsimp [a, b] at this; omega
          have hPerim0 : IsFC1KPerimEdge0 m {a, b} := Or.inr ⟨k, Or.inr rfl⟩
          let t_k : FC1KKuhnTriIdx m := ((⟨2 * m - 1, by omega⟩, k), ⟨0, by omega⟩)
          have hSub : ({a, b} : Finset (GridVert m)) ⊆ fc1kKuhnTri m t_k := by
            intro x hx
            unfold fc1kKuhnTri
            dsimp [t_k]
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
            have h2m1 : 2 * m - 1 + 1 = 2 * m := by omega
            rcases hx with rfl | rfl
            · right; left; exact Prod.ext (Fin.ext h2m1.symm) rfl
            · right; right; exact Prod.ext (Fin.ext h2m1.symm) rfl
          have hcomb : (1 - δ) • gridVertNom2D m a + δ • gridVertNom2D m b = p := by
            apply Prod.ext
            · dsimp [gridVertNom2D, a, b]; push_cast; rw [hp1]; field_simp [hm_ne]; ring
            · dsimp [gridVertNom2D, a, b]; push_cast
              calc (1 - δ) * (-1 + (k.val : ℝ) / (m : ℝ)) + δ * (-1 + ((k.val : ℝ) + 1) / (m : ℝ))
                  = -1 + ((k.val : ℝ) + δ) / (m : ℝ) := by field_simp [hm_ne]; ring
                _ = p.2 := hp2
          rw [← hcomb]
          exact hSegBdry a b t_k δ hab hPerim0 hSub hδ0 hδ1
        · 
          obtain ⟨k, δ, hδ0, hδ1, hp2⟩ := hClamp1D p.2 hp_sq.2
          let a : GridVert m := (⟨0, Nat.zero_lt_succ (2 * m)⟩, ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
          let b : GridVert m := (⟨0, Nat.zero_lt_succ (2 * m)⟩, ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)
          have hab : a ≠ b := by
            intro h; have := congrArg (fun q : GridVert m => q.2.val) h; dsimp [a, b] at this; omega
          have hPerim0 : IsFC1KPerimEdge0 m {a, b} := Or.inr ⟨k, Or.inl rfl⟩
          let t_k : FC1KKuhnTriIdx m := ((⟨0, by omega⟩, k), ⟨1, by omega⟩)
          have hSub : ({a, b} : Finset (GridVert m)) ⊆ fc1kKuhnTri m t_k := by
            intro x hx
            unfold fc1kKuhnTri
            dsimp [t_k]
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
            rcases hx with rfl | rfl
            · left; rfl
            · right; left; rfl
          have hcomb : (1 - δ) • gridVertNom2D m a + δ • gridVertNom2D m b = p := by
            apply Prod.ext
            · dsimp [gridVertNom2D, a, b]; rw [hp1]; ring
            · dsimp [gridVertNom2D, a, b]; push_cast
              calc (1 - δ) * (-1 + (k.val : ℝ) / (m : ℝ)) + δ * (-1 + ((k.val : ℝ) + 1) / (m : ℝ))
                  = -1 + ((k.val : ℝ) + δ) / (m : ℝ) := by field_simp [hm_ne]; ring
                _ = p.2 := hp2
          rw [← hcomb]
          exact hSegBdry a b t_k δ hab hPerim0 hSub hδ0 hδ1
      · rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hp2_abs with hp2 | hp2
        · 
          obtain ⟨k, δ, hδ0, hδ1, hp1⟩ := hClamp1D p.1 hp_sq.1
          let a : GridVert m := (⟨k.val, Nat.lt_succ_of_lt k.isLt⟩, ⟨2 * m, Nat.lt_succ_self (2 * m)⟩)
          let b : GridVert m := (⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩, ⟨2 * m, Nat.lt_succ_self (2 * m)⟩)
          have hab : a ≠ b := by
            intro h; have := congrArg (fun q : GridVert m => q.1.val) h; dsimp [a, b] at this; omega
          have hPerim0 : IsFC1KPerimEdge0 m {a, b} := Or.inl ⟨k, Or.inr rfl⟩
          let t_k : FC1KKuhnTriIdx m := ((k, ⟨2 * m - 1, by omega⟩), ⟨1, by omega⟩)
          have hSub : ({a, b} : Finset (GridVert m)) ⊆ fc1kKuhnTri m t_k := by
            intro x hx
            unfold fc1kKuhnTri
            dsimp [t_k]
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
            have h2m1 : 2 * m - 1 + 1 = 2 * m := by omega
            rcases hx with rfl | rfl
            · right; left; exact Prod.ext rfl (Fin.ext h2m1.symm)
            · right; right; exact Prod.ext rfl (Fin.ext h2m1.symm)
          have hcomb : (1 - δ) • gridVertNom2D m a + δ • gridVertNom2D m b = p := by
            apply Prod.ext
            · dsimp [gridVertNom2D, a, b]; push_cast
              calc (1 - δ) * (-1 + (k.val : ℝ) / (m : ℝ)) + δ * (-1 + ((k.val : ℝ) + 1) / (m : ℝ))
                  = -1 + ((k.val : ℝ) + δ) / (m : ℝ) := by field_simp [hm_ne]; ring
                _ = p.1 := hp1
            · dsimp [gridVertNom2D, a, b]; push_cast; rw [hp2]; field_simp [hm_ne]; ring
          rw [← hcomb]
          exact hSegBdry a b t_k δ hab hPerim0 hSub hδ0 hδ1
        · 
          obtain ⟨k, δ, hδ0, hδ1, hp1⟩ := hClamp1D p.1 hp_sq.1
          let a : GridVert m := (⟨k.val, Nat.lt_succ_of_lt k.isLt⟩, ⟨0, Nat.zero_lt_succ (2 * m)⟩)
          let b : GridVert m := (⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩, ⟨0, Nat.zero_lt_succ (2 * m)⟩)
          have hab : a ≠ b := by
            intro h; have := congrArg (fun q : GridVert m => q.1.val) h; dsimp [a, b] at this; omega
          have hPerim0 : IsFC1KPerimEdge0 m {a, b} := Or.inl ⟨k, Or.inl rfl⟩
          let t_k : FC1KKuhnTriIdx m := ((k, ⟨0, by omega⟩), ⟨0, by omega⟩)
          have hSub : ({a, b} : Finset (GridVert m)) ⊆ fc1kKuhnTri m t_k := by
            intro x hx
            unfold fc1kKuhnTri
            dsimp [t_k]
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
            rcases hx with rfl | rfl
            · left; rfl
            · right; left; rfl
          have hcomb : (1 - δ) • gridVertNom2D m a + δ • gridVertNom2D m b = p := by
            apply Prod.ext
            · dsimp [gridVertNom2D, a, b]; push_cast
              calc (1 - δ) * (-1 + (k.val : ℝ) / (m : ℝ)) + δ * (-1 + ((k.val : ℝ) + 1) / (m : ℝ))
                  = -1 + ((k.val : ℝ) + δ) / (m : ℝ) := by field_simp [hm_ne]; ring
                _ = p.1 := hp1
            · dsimp [gridVertNom2D, a, b]; rw [hp2]; ring
          rw [← hcomb]
          exact hSegBdry a b t_k δ hab hPerim0 hSub hδ0 hδ1

  
  
  
  have hCompact_surf2 : ∀ (N : ℕ) (L : List (Finset (Fin N))), IsCompact (surf2Carrier N L) := by
    intro N L
    have hCompact_simp : ∀ f : Finset (Fin N), IsCompact (simplexCarrier N f) := by
      intro f
      let K_box : Set (Fin N → ℝ) := Set.pi Set.univ (fun _ : Fin N => Set.Icc (0 : ℝ) 1)
      have hK_box : IsCompact K_box := isCompact_univ_pi (fun _ => isCompact_Icc)
      have hSub : simplexCarrier N f ⊆ K_box := by
        intro w hw i _
        refine ⟨hw.1 i, ?_⟩
        calc w i ≤ ∑ j : Fin N, w j := Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
          _ = 1 := hw.2.1
      have hClosed : IsClosed (simplexCarrier N f) := by
        have hEq : simplexCarrier N f =
            (⋂ i : Fin N, {w : Fin N → ℝ | 0 ≤ w i}) ∩
            {w : Fin N → ℝ | (∑ i : Fin N, w i) = 1} ∩
            (⋂ i : Fin N, {w : Fin N → ℝ | i ∉ f → w i = 0}) := by
          ext w
          simp only [simplexCarrier, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
          tauto
        rw [hEq]
        refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
          (isClosed_eq (continuous_finsetSum Finset.univ (fun i _ => continuous_apply i))
            continuous_const)).inter (isClosed_iInter fun i => ?_)
        by_cases hi : i ∈ f
        · have hset : {w : Fin N → ℝ | i ∉ f → w i = 0} = Set.univ := by
            ext w; simp [hi]
          rw [hset]
          exact isClosed_univ
        · have hset : {w : Fin N → ℝ | i ∉ f → w i = 0} = {w : Fin N → ℝ | w i = 0} := by
            ext w; simp [hi]
          rw [hset]
          exact isClosed_eq (continuous_apply i) continuous_const
      exact IsCompact.of_isClosed_subset hK_box hClosed hSub
    have hEq : surf2Carrier N L = ⋃ f ∈ L.toFinset, simplexCarrier N f := by
      ext w
      simp [surf2Carrier, List.mem_toFinset]
    rw [hEq]
    exact L.toFinset.isCompact_biUnion (fun f _ => hCompact_simp f)

  have hFlag_prox : ∀ (fl : {x // x ∈ fc1kAllFlags m}) (d : GridVert m),
      d ∈ fl.1.2.2 →
      ∀ w ∈ simplexCarrier (fc1kND m) (fc1kFlagTri m fl),
        |(fc1kGeomD m w).1 - (gridVertNom2D m d).1| ≤ 1 / (m : ℝ) ∧
        |(fc1kGeomD m w).2 - (gridVertNom2D m d).2| ≤ 1 / (m : ℝ) := by
    intro fl d hd_mem w hw
    obtain ⟨t, u₀, u₁, u₂, v_a, v_b, v_c,
        _, _, _, hfl_eq, htau_eq,
        hva_s, hvb_s, hvc_s, _, _, _, hftri_eq⟩ := hUnpackFlag fl
    have htau_fl : fl.1.2.2 = fc1kKuhnTri m t := congrArg (fun p => p.2.2) hfl_eq
    have hd_kuhn : d ∈ fc1kKuhnTri m t := htau_fl ▸ hd_mem
    have hBoxKuhn : ∀ a ∈ fc1kKuhnTri m t,
        t.1.1.val ≤ a.1.val ∧ a.1.val ≤ t.1.1.val + 1 ∧
        t.1.2.val ≤ a.2.val ∧ a.2.val ≤ t.1.2.val + 1 := by
      intro a ha
      unfold fc1kKuhnTri at ha
      dsimp only at ha
      split_ifs at ha
      · simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl <;> dsimp <;> omega
      · simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl <;> dsimp <;> omega
    have hd_box := hBoxKuhn d hd_kuhn
    have hVert_prox : ∀ a ∈ fc1kKuhnTri m t,
        |(gridVertNom2D m a).1 - (gridVertNom2D m d).1| ≤ 1 / (m : ℝ) ∧
        |(gridVertNom2D m a).2 - (gridVertNom2D m d).2| ≤ 1 / (m : ℝ) := by
      intro a ha
      have ha_box := hBoxKuhn a ha
      have hdx_abs : |(a.1.val : ℝ) - (d.1.val : ℝ)| ≤ 1 := by
        have h1 : (t.1.1.val : ℝ) ≤ (a.1.val : ℝ) := by exact_mod_cast ha_box.1
        have h2 : (a.1.val : ℝ) ≤ (t.1.1.val : ℝ) + 1 := by exact_mod_cast ha_box.2.1
        have h3 : (t.1.1.val : ℝ) ≤ (d.1.val : ℝ) := by exact_mod_cast hd_box.1
        have h4 : (d.1.val : ℝ) ≤ (t.1.1.val : ℝ) + 1 := by exact_mod_cast hd_box.2.1
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hdy_abs : |(a.2.val : ℝ) - (d.2.val : ℝ)| ≤ 1 := by
        have h1 : (t.1.2.val : ℝ) ≤ (a.2.val : ℝ) := by exact_mod_cast ha_box.2.2.1
        have h2 : (a.2.val : ℝ) ≤ (t.1.2.val : ℝ) + 1 := by exact_mod_cast ha_box.2.2.2
        have h3 : (t.1.2.val : ℝ) ≤ (d.2.val : ℝ) := by exact_mod_cast hd_box.2.2.1
        have h4 : (d.2.val : ℝ) ≤ (t.1.2.val : ℝ) + 1 := by exact_mod_cast hd_box.2.2.2
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      constructor
      · have hsub1 : (gridVertNom2D m a).1 - (gridVertNom2D m d).1 =
            ((a.1.val : ℝ) - (d.1.val : ℝ)) / (m : ℝ) := by
          dsimp [gridVertNom2D]; ring
        rw [hsub1, abs_div, abs_of_pos hm_rpos]
        exact div_le_div_of_nonneg_right hdx_abs (le_of_lt hm_rpos)
      · have hsub2 : (gridVertNom2D m a).2 - (gridVertNom2D m d).2 =
            ((a.2.val : ℝ) - (d.2.val : ℝ)) / (m : ℝ) := by
          dsimp [gridVertNom2D]; ring
        rw [hsub2, abs_div, abs_of_pos hm_rpos]
        exact div_le_div_of_nonneg_right hdy_abs (le_of_lt hm_rpos)

    have hCent_prox : ∀ v ∈ fc1kFlagTri m fl,
        |(fc1kCentroid2D m v).1 - (gridVertNom2D m d).1| ≤ 1 / (m : ℝ) ∧
        |(fc1kCentroid2D m v).2 - (gridVertNom2D m d).2| ≤ 1 / (m : ℝ) := by
      intro v hv
      have hsub_tau : fc1kSimpOf m v ⊆ fc1kKuhnTri m t := by
        rw [hftri_eq] at hv
        rw [htau_eq]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · rw [hva_s]; intro x hx; simp at hx ⊢; left; exact hx
        · rw [hvb_s]; intro x hx; simp at hx ⊢; tauto
        · rw [hvc_s]
      have hc_pos := hSimp_card_pos v
      have hc_ne := hSimp_card_ne v
      constructor
      · have hdiff : (fc1kCentroid2D m v).1 - (gridVertNom2D m d).1 =
            ((fc1kSimpOf m v).card : ℝ)⁻¹ *
              ∑ a ∈ fc1kSimpOf m v, ((gridVertNom2D m a).1 - (gridVertNom2D m d).1) := by
          rw [hCent_fst v, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
            mul_sub, inv_mul_cancel_left₀ hc_ne]
        rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hc_pos)]
        calc ((fc1kSimpOf m v).card : ℝ)⁻¹ *
              |∑ a ∈ fc1kSimpOf m v, ((gridVertNom2D m a).1 - (gridVertNom2D m d).1)|
            ≤ ((fc1kSimpOf m v).card : ℝ)⁻¹ *
              ∑ a ∈ fc1kSimpOf m v, |(gridVertNom2D m a).1 - (gridVertNom2D m d).1| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr (le_of_lt hc_pos))
          _ ≤ ((fc1kSimpOf m v).card : ℝ)⁻¹ * ∑ _a ∈ fc1kSimpOf m v, (1 / (m : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun a ha => (hVert_prox a (hsub_tau ha)).1)
                (inv_nonneg.mpr (le_of_lt hc_pos))
          _ = 1 / (m : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hc_ne]
      · have hdiff : (fc1kCentroid2D m v).2 - (gridVertNom2D m d).2 =
            ((fc1kSimpOf m v).card : ℝ)⁻¹ *
              ∑ a ∈ fc1kSimpOf m v, ((gridVertNom2D m a).2 - (gridVertNom2D m d).2) := by
          rw [hCent_snd v, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
            mul_sub, inv_mul_cancel_left₀ hc_ne]
        rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hc_pos)]
        calc ((fc1kSimpOf m v).card : ℝ)⁻¹ *
              |∑ a ∈ fc1kSimpOf m v, ((gridVertNom2D m a).2 - (gridVertNom2D m d).2)|
            ≤ ((fc1kSimpOf m v).card : ℝ)⁻¹ *
              ∑ a ∈ fc1kSimpOf m v, |(gridVertNom2D m a).2 - (gridVertNom2D m d).2| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr (le_of_lt hc_pos))
          _ ≤ ((fc1kSimpOf m v).card : ℝ)⁻¹ * ∑ _a ∈ fc1kSimpOf m v, (1 / (m : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun a ha => (hVert_prox a (hsub_tau ha)).2)
                (inv_nonneg.mpr (le_of_lt hc_pos))
          _ = 1 / (m : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hc_ne]

    rcases hw with ⟨hw0, hw1, hw_supp⟩
    constructor
    · have hdiff : (fc1kGeomD m w).1 - (gridVertNom2D m d).1 =
          ∑ v : Fin (fc1kND m), w v * ((fc1kCentroid2D m v).1 - (gridVertNom2D m d).1) := by
        rw [hGeom_fst w]
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
      rw [hdiff]
      calc |∑ v : Fin (fc1kND m), w v * ((fc1kCentroid2D m v).1 - (gridVertNom2D m d).1)|
          ≤ ∑ v : Fin (fc1kND m), |w v * ((fc1kCentroid2D m v).1 - (gridVertNom2D m d).1)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ v : Fin (fc1kND m), w v * (1 / (m : ℝ)) := by
            refine Finset.sum_le_sum fun v _ => ?_
            rw [abs_mul, abs_of_nonneg (hw0 v)]
            by_cases hv : v ∈ fc1kFlagTri m fl
            · exact mul_le_mul_of_nonneg_left (hCent_prox v hv).1 (hw0 v)
            · rw [hw_supp v hv, zero_mul, zero_mul]
        _ = 1 / (m : ℝ) := by rw [← Finset.sum_mul, hw1, one_mul]
    · have hdiff : (fc1kGeomD m w).2 - (gridVertNom2D m d).2 =
          ∑ v : Fin (fc1kND m), w v * ((fc1kCentroid2D m v).2 - (gridVertNom2D m d).2) := by
        rw [hGeom_snd w]
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
      rw [hdiff]
      calc |∑ v : Fin (fc1kND m), w v * ((fc1kCentroid2D m v).2 - (gridVertNom2D m d).2)|
          ≤ ∑ v : Fin (fc1kND m), |w v * ((fc1kCentroid2D m v).2 - (gridVertNom2D m d).2)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ v : Fin (fc1kND m), w v * (1 / (m : ℝ)) := by
            refine Finset.sum_le_sum fun v _ => ?_
            rw [abs_mul, abs_of_nonneg (hw0 v)]
            by_cases hv : v ∈ fc1kFlagTri m fl
            · exact mul_le_mul_of_nonneg_left (hCent_prox v hv).2 (hw0 v)
            · rw [hw_supp v hv, zero_mul, zero_mul]
        _ = 1 / (m : ℝ) := by rw [← Finset.sum_mul, hw1, one_mul]

  have hSubA : ∀ A : Finset (GridVert m),
      IsCompact (surf2Carrier (fc1kND m) (fc1kTrisOf m A)) ∧
      surf2Carrier (fc1kND m) (fc1kTrisOf m A) ⊆ S_sq ∧
      ∀ w ∈ surf2Carrier (fc1kND m) (fc1kTrisOf m A),
        ∃ u ∈ A,
          |(fc1kGeomD m w).1 - (gridVertNom2D m u).1| ≤ 1 / (m : ℝ) ∧
          |(fc1kGeomD m w).2 - (gridVertNom2D m u).2| ≤ 1 / (m : ℝ) := by
    intro A
    refine ⟨hCompact_surf2 _ _, ?_, ?_⟩
    · rintro w ⟨f, hf, hw⟩
      rcases List.mem_map.mp hf with ⟨fl, hfl, rfl⟩
      refine ⟨fc1kFlagTri m fl, ?_, hw⟩
      unfold fc1kTrisOf
      exact List.mem_map.mpr ⟨fl, Finset.mem_toList.mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_attach _ fl, Finset.mem_univ _⟩), rfl⟩
    · rintro w ⟨f, hf, hw⟩
      unfold fc1kTrisOf at hf
      rcases List.mem_map.mp hf with ⟨fl, hfl_mem, rfl⟩
      have hu_in_A : fl.1.1 ∈ A := (Finset.mem_filter.mp (Finset.mem_toList.mp hfl_mem)).2
      have hu_in_tau : fl.1.1 ∈ fl.1.2.2 := by
        obtain ⟨t, u₀, u₁, u₂, _, _, _, _, _, _, hfl_eq, htau_eq, _, _, _, _, _, _, _⟩ :=
          hUnpackFlag fl
        have h1 : fl.1.1 = u₀ := congrArg Prod.fst hfl_eq
        have h3 : fl.1.2.2 = {u₀, u₁, u₂} :=
          (congrArg (fun p => p.2.2) hfl_eq).trans htau_eq
        rw [h1, h3]; simp
      exact ⟨fl.1.1, hu_in_A, hFlag_prox fl fl.1.1 hu_in_tau w hw⟩

  have hCollarU : ∀ (Deep : Finset (GridVert m)), ∀ U ∈ fc1kCompsOf m Deep,
      IsCompact (surf2Carrier (fc1kND m) (fc1kTrisIntOf m U)) ∧
      IsCompact (surf2Carrier (fc1kND m) (fc1kTrisColOf m U)) ∧
      surf2Carrier (fc1kND m) (fc1kTrisOf m U) =
        surf2Carrier (fc1kND m) (fc1kTrisIntOf m U) ∪
          surf2Carrier (fc1kND m) (fc1kTrisColOf m U) ∧
      ContinuousOn (fc1kLamBdry m U) (surf2Carrier (fc1kND m) (fc1kTrisOf m U)) ∧
      (∀ w ∈ surf2Carrier (fc1kND m) (fc1kTrisOf m U),
        fc1kLamBdry m U w ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ w ∈ surf2Carrier (fc1kND m) (fc1kTrisColOf m U),
        ∃ u₀ : GridVert m, u₀ ∉ Deep ∧
          |(fc1kGeomD m w).1 - (gridVertNom2D m u₀).1| ≤ 1 / (m : ℝ) ∧
          |(fc1kGeomD m w).2 - (gridVertNom2D m u₀).2| ≤ 1 / (m : ℝ)) := by
    intro Deep U hU_mem
    refine ⟨hCompact_surf2 _ _, hCompact_surf2 _ _, ?_, ?_, ?_, ?_⟩
    · 
      ext w
      constructor
      · rintro ⟨f, hf, hw⟩
        unfold fc1kTrisOf at hf
        rcases List.mem_map.mp hf with ⟨fl, hfl_mem, rfl⟩
        have hu_U : fl.1.1 ∈ U := (Finset.mem_filter.mp (Finset.mem_toList.mp hfl_mem)).2
        by_cases hsub : fl.1.2.2 ⊆ U
        · left
          refine ⟨fc1kFlagTri m fl, ?_, hw⟩
          unfold fc1kTrisIntOf
          exact List.mem_map.mpr ⟨fl, Finset.mem_toList.mpr
            (Finset.mem_filter.mpr ⟨Finset.mem_attach _ fl, hu_U, hsub⟩), rfl⟩
        · right
          refine ⟨fc1kFlagTri m fl, ?_, hw⟩
          unfold fc1kTrisColOf
          exact List.mem_map.mpr ⟨fl, Finset.mem_toList.mpr
            (Finset.mem_filter.mpr ⟨Finset.mem_attach _ fl, hu_U, hsub⟩), rfl⟩
      · rintro (⟨f, hf, hw⟩ | ⟨f, hf, hw⟩)
        · unfold fc1kTrisIntOf at hf
          rcases List.mem_map.mp hf with ⟨fl, hfl_mem, rfl⟩
          have hu_U : fl.1.1 ∈ U := (Finset.mem_filter.mp (Finset.mem_toList.mp hfl_mem)).2.1
          refine ⟨fc1kFlagTri m fl, ?_, hw⟩
          unfold fc1kTrisOf
          exact List.mem_map.mpr ⟨fl, Finset.mem_toList.mpr
            (Finset.mem_filter.mpr ⟨Finset.mem_attach _ fl, hu_U⟩), rfl⟩
        · unfold fc1kTrisColOf at hf
          rcases List.mem_map.mp hf with ⟨fl, hfl_mem, rfl⟩
          have hu_U : fl.1.1 ∈ U := (Finset.mem_filter.mp (Finset.mem_toList.mp hfl_mem)).2.1
          refine ⟨fc1kFlagTri m fl, ?_, hw⟩
          unfold fc1kTrisOf
          exact List.mem_map.mpr ⟨fl, Finset.mem_toList.mpr
            (Finset.mem_filter.mpr ⟨Finset.mem_attach _ fl, hu_U⟩), rfl⟩
    · 
      unfold fc1kLamBdry
      exact (continuous_finsetSum _ (fun v _ => continuous_apply v)).continuousOn
    · 
      rintro w ⟨f, _, hw⟩
      unfold fc1kLamBdry
      refine ⟨Finset.sum_nonneg (fun v _ => hw.1 v), ?_⟩
      calc ∑ v ∈ (Finset.univ : Finset (Fin (fc1kND m))).filter
            (fun v => ∃ e ∈ surf2BdryEdges (fc1kND m) (fc1kTrisOf m U), v ∈ e), w v
          ≤ ∑ v : Fin (fc1kND m), w v := Finset.sum_le_univ_sum_of_nonneg hw.1
        _ = 1 := hw.2.1
    · 
      rintro w ⟨f, hf, hw⟩
      unfold fc1kCompsOf at hU_mem
      rcases Finset.mem_image.mp (Finset.mem_toList.mp hU_mem) with ⟨r, _, hr_eq⟩
      unfold fc1kTrisColOf at hf
      rcases List.mem_map.mp hf with ⟨fl, hfl_mem, rfl⟩
      rcases (Finset.mem_filter.mp (Finset.mem_toList.mp hfl_mem)).2 with ⟨hu_U, hnot_sub⟩
      obtain ⟨u₀, hu₀_tau, hu₀_notU⟩ := Finset.not_subset.mp hnot_sub
      have hu₀_notDeep : u₀ ∉ Deep := by
        intro hu₀_Deep
        have hu_comp : fl.1.1 ∈ fc1kCompOf m Deep r := hr_eq ▸ hu_U
        unfold fc1kCompOf at hu_comp
        rcases (@Finset.mem_filter (GridVert m)
            (fun v => Relation.ReflTransGen (fc1kAdjIn m Deep) r v)
            (Classical.decPred _) Deep fl.1.1).mp hu_comp with ⟨hu_Deep, hreach⟩
        obtain ⟨t, a₀, a₁, a₂, _, _, _, _, _, _, hfl_eq, htau_eq, _, _, _, _, _, _, _⟩ :=
          hUnpackFlag fl
        have h1 : fl.1.1 = a₀ := congrArg Prod.fst hfl_eq
        have h3 : fl.1.2.2 = fc1kKuhnTri m t := congrArg (fun p => p.2.2) hfl_eq
        have hu_kuhn : fl.1.1 ∈ fc1kKuhnTri m t := by
          rw [h1, htau_eq]; simp
        have hu₀_kuhn : u₀ ∈ fc1kKuhnTri m t := h3 ▸ hu₀_tau
        have hne : fl.1.1 ≠ u₀ := fun h => hu₀_notU (h ▸ hu_U)
        have hadj : fc1kAdjIn m Deep fl.1.1 u₀ :=
          ⟨hu_Deep, hu₀_Deep, ⟨hne, t, hu_kuhn, hu₀_kuhn⟩⟩
        have hu₀_comp : u₀ ∈ fc1kCompOf m Deep r := by
          unfold fc1kCompOf
          exact (@Finset.mem_filter (GridVert m)
            (fun v => Relation.ReflTransGen (fc1kAdjIn m Deep) r v)
            (Classical.decPred _) Deep u₀).mpr
            ⟨hu₀_Deep, Relation.ReflTransGen.tail hreach hadj⟩
        exact hu₀_notU (hr_eq ▸ hu₀_comp)
      exact ⟨u₀, hu₀_notDeep, hFlag_prox fl u₀ hu₀_tau w hw⟩

  exact ⟨hInjOn, hImgSq, hImgBdry, hSubA, hCollarU⟩


theorem fc1k_full_sd1_comb_disk2 : ∀ (m : ℕ),
    2 ≤ m →
    IsCombDisk2 (fc1kND m) (fc1kTrisOf m Finset.univ) ∧
    (∀ E : Finset (Fin (fc1kND m)),
      E ∈ surf2BdryEdges (fc1kND m) (fc1kTrisOf m Finset.univ) ↔ IsFC1KPerimBdryEdge m E) :=
by
  intro m hm
  have h2m_pos : 0 < 2 * m := by omega

  
  
  
  have hSub2_of_3 : ∀ {α : Type} [DecidableEq α] {a b c : α} {e : Finset α},
      e.card = 2 → e ⊆ {a, b, c} → e = {a, b} ∨ e = {a, c} ∨ e = {b, c} := by
    intro α _ a b c e he2 he_sub
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp he2
    have hx : x = a ∨ x = b ∨ x = c := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using he_sub (Finset.mem_insert_self x {y})
    have hy : y = a ∨ y = b ∨ y = c := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using
        he_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (Finset.pair_comm _ _)
    · exact absurd rfl hxy
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl (Finset.pair_comm _ _))
    · exact Or.inr (Or.inr (Finset.pair_comm _ _))
    · exact absurd rfl hxy

  have hPairEq_iff : ∀ {α : Type} [DecidableEq α] {a b c d : α},
      a ≠ b → ({a, b} : Finset α) = {c, d} → (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
    intro α _ a b c d hab heq
    have ha : a = c ∨ a = d := by
      have hmem : a ∈ ({c, d} : Finset α) := heq ▸ Finset.mem_insert_self a {b}
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem
    have hb : b = c ∨ b = d := by
      have hmem : b ∈ ({c, d} : Finset α) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hab

  have hInsertPairInj : ∀ {α : Type} [DecidableEq α] (a : α) {x y : α},
      ({a, x} : Finset α) = {a, y} → x = y := by
    intro α _ a x y heq
    by_cases hxa : x = a
    · subst hxa
      have hy : y ∈ ({x, x} : Finset α) :=
        heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
      have hyx : y = x := by
        simpa only [Finset.mem_insert, Finset.mem_singleton, or_self] using hy
      exact hyx.symm
    · have hx : x ∈ ({a, y} : Finset α) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self x)
      rcases Finset.mem_insert.mp hx with rfl | hxy
      · exact absurd rfl hxa
      · exact Finset.mem_singleton.mp hxy

  have hRTG_symm : ∀ {α : Type} {R : α → α → Prop},
      (∀ x y, R x y → R y x) → ∀ {x y : α},
      Relation.ReflTransGen R x y → Relation.ReflTransGen R y x := by
    intro α R hSymm x y hxy
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact (Relation.ReflTransGen.single (hSymm _ _ hbc)).trans ih

  have hGV_ext : ∀ {u₁ u₂ : GridVert m},
      u₁.1.val = u₂.1.val → u₁.2.val = u₂.2.val → u₁ = u₂ :=
    fun h1 h2 => Prod.ext (Fin.ext h1) (Fin.ext h2)

  have hGV_iff : ∀ (u₁ u₂ : GridVert m),
      u₁ = u₂ ↔ u₁.1.val = u₂.1.val ∧ u₁.2.val = u₂.2.val :=
    fun u₁ u₂ => ⟨fun h => ⟨congrArg (fun p => p.1.val) h, congrArg (fun p => p.2.val) h⟩,
      fun ⟨h1, h2⟩ => hGV_ext h1 h2⟩

  have hTriIdx_ext : ∀ {t₁ t₂ : FC1KKuhnTriIdx m},
      t₁.1.1.val = t₂.1.1.val → t₁.1.2.val = t₂.1.2.val → t₁.2.val = t₂.2.val → t₁ = t₂ :=
    fun h1 h2 h3 => Prod.ext (Prod.ext (Fin.ext h1) (Fin.ext h2)) (Fin.ext h3)

  
  
  
  have hMemKuhn_zero : ∀ (t : FC1KKuhnTriIdx m) (u : GridVert m),
      t.2.val = 0 →
      (u ∈ fc1kKuhnTri m t ↔
        (u.1.val = t.1.1.val ∧ u.2.val = t.1.2.val) ∨
        (u.1.val = t.1.1.val + 1 ∧ u.2.val = t.1.2.val) ∨
        (u.1.val = t.1.1.val + 1 ∧ u.2.val = t.1.2.val + 1)) := by
    intro t u hb
    unfold fc1kKuhnTri
    simp only [hb, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton, hGV_iff]

  have hMemKuhn_ne : ∀ (t : FC1KKuhnTriIdx m) (u : GridVert m),
      t.2.val ≠ 0 →
      (u ∈ fc1kKuhnTri m t ↔
        (u.1.val = t.1.1.val ∧ u.2.val = t.1.2.val) ∨
        (u.1.val = t.1.1.val ∧ u.2.val = t.1.2.val + 1) ∨
        (u.1.val = t.1.1.val + 1 ∧ u.2.val = t.1.2.val + 1)) := by
    intro t u hb
    unfold fc1kKuhnTri
    simp only [hb, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton, hGV_iff]

  have hMemKuhn0 : ∀ (ix iy : Fin (2 * m)) (u : GridVert m),
      u ∈ fc1kKuhnTri m ((ix, iy), ⟨0, by decide⟩) ↔
        (u.1.val = ix.val ∧ u.2.val = iy.val) ∨
        (u.1.val = ix.val + 1 ∧ u.2.val = iy.val) ∨
        (u.1.val = ix.val + 1 ∧ u.2.val = iy.val + 1) :=
    fun ix iy u => hMemKuhn_zero ((ix, iy), ⟨0, by decide⟩) u rfl

  have hMemKuhn1 : ∀ (ix iy : Fin (2 * m)) (u : GridVert m),
      u ∈ fc1kKuhnTri m ((ix, iy), ⟨1, by decide⟩) ↔
        (u.1.val = ix.val ∧ u.2.val = iy.val) ∨
        (u.1.val = ix.val ∧ u.2.val = iy.val + 1) ∨
        (u.1.val = ix.val + 1 ∧ u.2.val = iy.val + 1) :=
    fun ix iy u => hMemKuhn_ne ((ix, iy), ⟨1, by decide⟩) u Nat.one_ne_zero

  let sumX (σ : Finset (GridVert m)) : ℕ := ∑ u ∈ σ, u.1.val
  let sumY (σ : Finset (GridVert m)) : ℕ := ∑ u ∈ σ, u.2.val

  have hKuhnCardAndSums : ∀ t : FC1KKuhnTriIdx m,
      (fc1kKuhnTri m t).card = 3 ∧
      (if t.2.val = 0 then
        sumX (fc1kKuhnTri m t) = 3 * t.1.1.val + 2 ∧ sumY (fc1kKuhnTri m t) = 3 * t.1.2.val + 1
      else
        sumX (fc1kKuhnTri m t) = 3 * t.1.1.val + 1 ∧ sumY (fc1kKuhnTri m t) = 3 * t.1.2.val + 2) := by
    intro t
    unfold fc1kKuhnTri
    dsimp only [sumX, sumY]
    set v00 : GridVert m := (⟨t.1.1.val, Nat.lt_succ_of_lt t.1.1.isLt⟩, ⟨t.1.2.val, Nat.lt_succ_of_lt t.1.2.isLt⟩)
    set v10 : GridVert m := (⟨t.1.1.val + 1, Nat.succ_lt_succ t.1.1.isLt⟩, ⟨t.1.2.val, Nat.lt_succ_of_lt t.1.2.isLt⟩)
    set v01 : GridVert m := (⟨t.1.1.val, Nat.lt_succ_of_lt t.1.1.isLt⟩, ⟨t.1.2.val + 1, Nat.succ_lt_succ t.1.2.isLt⟩)
    set v11 : GridVert m := (⟨t.1.1.val + 1, Nat.succ_lt_succ t.1.1.isLt⟩, ⟨t.1.2.val + 1, Nat.succ_lt_succ t.1.2.isLt⟩)
    by_cases hb : t.2.val = 0
    · simp only [hb, ↓reduceIte]
      have hn0 : v00 ∉ ({v10, v11} : Finset (GridVert m)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, hGV_iff, v00, v10, v11]; omega
      have hne1 : v10 ≠ v11 := by simp only [ne_eq, hGV_iff, v10, v11]; omega
      rw [Finset.card_insert_of_notMem hn0, Finset.card_pair hne1]
      rw [Finset.sum_insert hn0, Finset.sum_pair hne1, Finset.sum_insert hn0, Finset.sum_pair hne1]
      dsimp only [v00, v10, v11]
      exact ⟨rfl, by omega, by omega⟩
    · simp only [hb, ↓reduceIte]
      have hn0 : v00 ∉ ({v01, v11} : Finset (GridVert m)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, hGV_iff, v00, v01, v11]; omega
      have hne1 : v01 ≠ v11 := by simp only [ne_eq, hGV_iff, v01, v11]; omega
      rw [Finset.card_insert_of_notMem hn0, Finset.card_pair hne1]
      rw [Finset.sum_insert hn0, Finset.sum_pair hne1, Finset.sum_insert hn0, Finset.sum_pair hne1]
      dsimp only [v00, v01, v11]
      exact ⟨rfl, by omega, by omega⟩

  have hTriCard3 : ∀ t : FC1KKuhnTriIdx m, (fc1kKuhnTri m t).card = 3 :=
    fun t => (hKuhnCardAndSums t).1

  have hInjTri : Function.Injective (fc1kKuhnTri m) := by
    intro t₁ t₂ hEq
    have hx := congrArg sumX hEq
    have hy := congrArg sumY hEq
    have hs1 := (hKuhnCardAndSums t₁).2
    have hs2 := (hKuhnCardAndSums t₂).2
    have hb1_lt := t₁.2.isLt
    have hb2_lt := t₂.2.isLt
    by_cases hb1 : t₁.2.val = 0 <;> by_cases hb2 : t₂.2.val = 0 <;>
      simp only [hb1, hb2, ↓reduceIte] at hs1 hs2
    · exact hTriIdx_ext (by omega) (by omega) (by omega)
    · omega
    · omega
    · exact hTriIdx_ext (by omega) (by omega) (by omega)

  have hMemSimp : ∀ σ : Finset (GridVert m),
      σ ∈ fc1kSimplices m ↔ σ.Nonempty ∧ ∃ t : FC1KKuhnTriIdx m, σ ⊆ fc1kKuhnTri m t := by
    intro σ
    unfold fc1kSimplices
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_erase,
      Finset.mem_powerset, Finset.nonempty_iff_ne_empty]
    exact ⟨fun ⟨t, hne, hsub⟩ => ⟨hne, t, hsub⟩, fun ⟨hne, t, hsub⟩ => ⟨t, hne, hsub⟩⟩

  have hSimpCardBounds : ∀ σ ∈ fc1kSimplices m,
      σ.card = 1 ∨ σ.card = 2 ∨ σ.card = 3 := by
    intro σ hσ
    obtain ⟨hne, t, hsub⟩ := (hMemSimp σ).mp hσ
    have hlo : 1 ≤ σ.card := Finset.card_pos.mpr hne
    have hhi : σ.card ≤ 3 := (Finset.card_le_card hsub).trans_eq (hTriCard3 t)
    omega

  let S₁ : Finset (Finset (GridVert m)) := (fc1kSimplices m).filter (fun σ => σ.card = 1)
  let S₂ : Finset (Finset (GridVert m)) := (fc1kSimplices m).filter (fun σ => σ.card = 2)
  let S₃ : Finset (Finset (GridVert m)) := (fc1kSimplices m).filter (fun σ => σ.card = 3)

  have hSingMem : ∀ u : GridVert m, ({u} : Finset (GridVert m)) ∈ fc1kSimplices m := by
    intro u
    rw [hMemSimp]
    refine ⟨Finset.singleton_nonempty u, ?_⟩
    let ix : Fin (2 * m) := ⟨min u.1.val (2 * m - 1), by omega⟩
    let iy : Fin (2 * m) := ⟨min u.2.val (2 * m - 1), by omega⟩
    have hu1 := u.1.isLt
    have hu2 := u.2.isLt
    by_cases hcase : u.1.val = ix.val ∧ u.2.val = iy.val + 1
    · refine ⟨((ix, iy), ⟨1, by decide⟩), Finset.singleton_subset_iff.mpr ?_⟩
      rw [hMemKuhn1]
      dsimp only [ix, iy] at hcase ⊢
      omega
    · refine ⟨((ix, iy), ⟨0, by decide⟩), Finset.singleton_subset_iff.mpr ?_⟩
      rw [hMemKuhn0]
      dsimp only [ix, iy] at hcase ⊢
      omega

  have hS₃_eq : S₃ = (Finset.univ : Finset (FC1KKuhnTriIdx m)).image (fc1kKuhnTri m) := by
    ext σ
    simp only [S₃, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hσ, hc3⟩
      obtain ⟨_, t, hsub⟩ := (hMemSimp σ).mp hσ
      exact ⟨t, (Finset.eq_of_subset_of_card_le hsub (by rw [hTriCard3 t, hc3])).symm⟩
    · rintro ⟨t, rfl⟩
      refine ⟨(hMemSimp _).mpr ⟨Finset.card_pos.mp (by rw [hTriCard3 t]; decide), t, Finset.Subset.rfl⟩,
        hTriCard3 t⟩

  have hS₃_unpack : ∀ τ ∈ S₃, ∃ t : FC1KKuhnTriIdx m, fc1kKuhnTri m t = τ := by
    intro τ hτ
    rw [hS₃_eq] at hτ
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hτ
    exact ⟨t, ht⟩

  let edgeH (p : Fin (2 * m) × Fin (2 * m + 1)) : Finset (GridVert m) :=
    {(⟨p.1.val, Nat.lt_succ_of_lt p.1.isLt⟩, p.2),
     (⟨p.1.val + 1, Nat.succ_lt_succ p.1.isLt⟩, p.2)}
  let edgeV (p : Fin (2 * m + 1) × Fin (2 * m)) : Finset (GridVert m) :=
    {(p.1, ⟨p.2.val, Nat.lt_succ_of_lt p.2.isLt⟩),
     (p.1, ⟨p.2.val + 1, Nat.succ_lt_succ p.2.isLt⟩)}
  let edgeD (p : Fin (2 * m) × Fin (2 * m)) : Finset (GridVert m) :=
    {(⟨p.1.val, Nat.lt_succ_of_lt p.1.isLt⟩, ⟨p.2.val, Nat.lt_succ_of_lt p.2.isLt⟩),
     (⟨p.1.val + 1, Nat.succ_lt_succ p.1.isLt⟩, ⟨p.2.val + 1, Nat.succ_lt_succ p.2.isLt⟩)}

  have hEdgeH_props : ∀ p : Fin (2 * m) × Fin (2 * m + 1),
      (edgeH p).card = 2 ∧
      sumX (edgeH p) = 2 * p.1.val + 1 ∧
      sumY (edgeH p) = 2 * p.2.val ∧
      edgeH p ∈ S₂ := by
    intro p
    have hne : (⟨p.1.val, Nat.lt_succ_of_lt p.1.isLt⟩, p.2) ≠
        ((⟨p.1.val + 1, Nat.succ_lt_succ p.1.isLt⟩, p.2) : GridVert m) := by
      simp only [ne_eq, hGV_iff]; omega
    have hc2 : (edgeH p).card = 2 := Finset.card_pair hne
    have hsx : sumX (edgeH p) = 2 * p.1.val + 1 := by
      dsimp only [edgeH, sumX]; rw [Finset.sum_pair hne]; dsimp only; omega
    have hsy : sumY (edgeH p) = 2 * p.2.val := by
      dsimp only [edgeH, sumY]; rw [Finset.sum_pair hne]; dsimp only; omega
    refine ⟨hc2, hsx, hsy, Finset.mem_filter.mpr ⟨(hMemSimp _).mpr ⟨Finset.card_pos.mp (by omega), ?_⟩, hc2⟩⟩
    by_cases hj : p.2.val < 2 * m
    · refine ⟨((p.1, ⟨p.2.val, hj⟩), ⟨0, by decide⟩), ?_⟩
      dsimp only [edgeH]
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff, hMemKuhn0, hMemKuhn0]
      dsimp only; omega
    · have hj_eq : p.2.val = 2 * m := by have := p.2.isLt; omega
      refine ⟨((p.1, ⟨2 * m - 1, by omega⟩), ⟨1, by decide⟩), ?_⟩
      dsimp only [edgeH]
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff, hMemKuhn1, hMemKuhn1]
      dsimp only; omega

  have hEdgeV_props : ∀ p : Fin (2 * m + 1) × Fin (2 * m),
      (edgeV p).card = 2 ∧
      sumX (edgeV p) = 2 * p.1.val ∧
      sumY (edgeV p) = 2 * p.2.val + 1 ∧
      edgeV p ∈ S₂ := by
    intro p
    have hne : (p.1, ⟨p.2.val, Nat.lt_succ_of_lt p.2.isLt⟩) ≠
        ((p.1, ⟨p.2.val + 1, Nat.succ_lt_succ p.2.isLt⟩) : GridVert m) := by
      simp only [ne_eq, hGV_iff]; omega
    have hc2 : (edgeV p).card = 2 := Finset.card_pair hne
    have hsx : sumX (edgeV p) = 2 * p.1.val := by
      dsimp only [edgeV, sumX]; rw [Finset.sum_pair hne]; dsimp only; omega
    have hsy : sumY (edgeV p) = 2 * p.2.val + 1 := by
      dsimp only [edgeV, sumY]; rw [Finset.sum_pair hne]; dsimp only; omega
    refine ⟨hc2, hsx, hsy, Finset.mem_filter.mpr ⟨(hMemSimp _).mpr ⟨Finset.card_pos.mp (by omega), ?_⟩, hc2⟩⟩
    by_cases hi : p.1.val < 2 * m
    · refine ⟨((⟨p.1.val, hi⟩, p.2), ⟨1, by decide⟩), ?_⟩
      dsimp only [edgeV]
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff, hMemKuhn1, hMemKuhn1]
      dsimp only; omega
    · have hi_eq : p.1.val = 2 * m := by have := p.1.isLt; omega
      refine ⟨((⟨2 * m - 1, by omega⟩, p.2), ⟨0, by decide⟩), ?_⟩
      dsimp only [edgeV]
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff, hMemKuhn0, hMemKuhn0]
      dsimp only; omega

  have hEdgeD_props : ∀ p : Fin (2 * m) × Fin (2 * m),
      (edgeD p).card = 2 ∧
      sumX (edgeD p) = 2 * p.1.val + 1 ∧
      sumY (edgeD p) = 2 * p.2.val + 1 ∧
      edgeD p ∈ S₂ := by
    intro p
    have hne : (⟨p.1.val, Nat.lt_succ_of_lt p.1.isLt⟩, ⟨p.2.val, Nat.lt_succ_of_lt p.2.isLt⟩) ≠
        ((⟨p.1.val + 1, Nat.succ_lt_succ p.1.isLt⟩, ⟨p.2.val + 1, Nat.succ_lt_succ p.2.isLt⟩) : GridVert m) := by
      simp only [ne_eq, hGV_iff]; omega
    have hc2 : (edgeD p).card = 2 := Finset.card_pair hne
    have hsx : sumX (edgeD p) = 2 * p.1.val + 1 := by
      dsimp only [edgeD, sumX]; rw [Finset.sum_pair hne]; dsimp only; omega
    have hsy : sumY (edgeD p) = 2 * p.2.val + 1 := by
      dsimp only [edgeD, sumY]; rw [Finset.sum_pair hne]; dsimp only; omega
    refine ⟨hc2, hsx, hsy, Finset.mem_filter.mpr ⟨(hMemSimp _).mpr ⟨Finset.card_pos.mp (by omega), ?_⟩, hc2⟩⟩
    refine ⟨((p.1, p.2), ⟨0, by decide⟩), ?_⟩
    dsimp only [edgeD]
    rw [Finset.insert_subset_iff, Finset.singleton_subset_iff, hMemKuhn0, hMemKuhn0]
    dsimp only; omega

  have hInjEdgeH : Function.Injective edgeH := by
    intro p₁ p₂ h
    have hx := congrArg sumX h; have hy := congrArg sumY h
    rw [(hEdgeH_props p₁).2.1, (hEdgeH_props p₂).2.1] at hx
    rw [(hEdgeH_props p₁).2.2.1, (hEdgeH_props p₂).2.2.1] at hy
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

  have hInjEdgeV : Function.Injective edgeV := by
    intro p₁ p₂ h
    have hx := congrArg sumX h; have hy := congrArg sumY h
    rw [(hEdgeV_props p₁).2.1, (hEdgeV_props p₂).2.1] at hx
    rw [(hEdgeV_props p₁).2.2.1, (hEdgeV_props p₂).2.2.1] at hy
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

  have hInjEdgeD : Function.Injective edgeD := by
    intro p₁ p₂ h
    have hx := congrArg sumX h; have hy := congrArg sumY h
    rw [(hEdgeD_props p₁).2.1, (hEdgeD_props p₂).2.1] at hx
    rw [(hEdgeD_props p₁).2.2.1, (hEdgeD_props p₂).2.2.1] at hy
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

  let E_H : Finset (Finset (GridVert m)) := Finset.univ.image edgeH
  let E_V : Finset (Finset (GridVert m)) := Finset.univ.image edgeV
  let E_D : Finset (Finset (GridVert m)) := Finset.univ.image edgeD

  have hS₂_eq : S₂ = (E_H ∪ E_V) ∪ E_D := by
    ext e
    simp only [Finset.mem_union, E_H, E_V, E_D, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro he
      obtain ⟨he_simp, hc2⟩ := Finset.mem_filter.mp he
      obtain ⟨_, t, hsub⟩ := (hMemSimp e).mp he_simp
      unfold fc1kKuhnTri at hsub
      dsimp only at hsub
      by_cases hb : t.2.val = 0
      · simp only [hb, ↓reduceIte] at hsub
        rcases hSub2_of_3 hc2 hsub with rfl | rfl | rfl
        · exact Or.inl (Or.inl ⟨(t.1.1, ⟨t.1.2.val, Nat.lt_succ_of_lt t.1.2.isLt⟩), rfl⟩)
        · exact Or.inr ⟨(t.1.1, t.1.2), rfl⟩
        · exact Or.inl (Or.inr ⟨(⟨t.1.1.val + 1, Nat.succ_lt_succ t.1.1.isLt⟩, t.1.2), rfl⟩)
      · simp only [hb, ↓reduceIte] at hsub
        rcases hSub2_of_3 hc2 hsub with rfl | rfl | rfl
        · exact Or.inl (Or.inr ⟨(⟨t.1.1.val, Nat.lt_succ_of_lt t.1.1.isLt⟩, t.1.2), rfl⟩)
        · exact Or.inr ⟨(t.1.1, t.1.2), rfl⟩
        · exact Or.inl (Or.inl ⟨(t.1.1, ⟨t.1.2.val + 1, Nat.succ_lt_succ t.1.2.isLt⟩), rfl⟩)
    · rintro ((⟨p, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩)
      · exact (hEdgeH_props p).2.2.2
      · exact (hEdgeV_props p).2.2.2
      · exact (hEdgeD_props p).2.2.2

  have hDisj_HV : Disjoint E_H E_V := by
    rw [Finset.disjoint_left]
    rintro e heH heV
    rcases Finset.mem_image.mp heH with ⟨p₁, _, rfl⟩
    rcases Finset.mem_image.mp heV with ⟨p₂, _, hEq⟩
    have hx := congrArg sumX hEq
    rw [(hEdgeV_props p₂).2.1, (hEdgeH_props p₁).2.1] at hx
    omega

  have hDisj_HVD : Disjoint (E_H ∪ E_V) E_D := by
    rw [Finset.disjoint_left]
    rintro e heHV heD
    rcases Finset.mem_image.mp heD with ⟨p₂, _, rfl⟩
    rcases Finset.mem_union.mp heHV with heH | heV
    · rcases Finset.mem_image.mp heH with ⟨p₁, _, hEq⟩
      have hy := congrArg sumY hEq
      rw [(hEdgeH_props p₁).2.2.1, (hEdgeD_props p₂).2.2.1] at hy
      omega
    · rcases Finset.mem_image.mp heV with ⟨p₁, _, hEq⟩
      have hx := congrArg sumX hEq
      rw [(hEdgeV_props p₁).2.1, (hEdgeD_props p₂).2.1] at hx
      omega

  have hS₂_card : S₂.card = 12 * m ^ 2 + 4 * m := by
    rw [hS₂_eq, Finset.card_union_of_disjoint hDisj_HVD, Finset.card_union_of_disjoint hDisj_HV]
    dsimp only [E_H, E_V, E_D]
    rw [Finset.card_image_of_injective _ hInjEdgeH,
        Finset.card_image_of_injective _ hInjEdgeV,
        Finset.card_image_of_injective _ hInjEdgeD]
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    ring

  have hS₃_card : S₃.card = ((2 * m) * (2 * m)) * 2 := by
    rw [hS₃_eq, Finset.card_image_of_injective _ hInjTri,
      Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

  have hND_eq : fc1kND m = 24 * m ^ 2 + 8 * m + 1 := by
    have hS₁_card : S₁.card = (2 * m + 1) * (2 * m + 1) := by
      have hEq : S₁ = (Finset.univ : Finset (GridVert m)).image (fun u => ({u} : Finset (GridVert m))) := by
        ext σ
        simp only [S₁, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, hc1⟩
          obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hc1
          exact ⟨u, rfl⟩
        · rintro ⟨u, rfl⟩
          exact ⟨hSingMem u, Finset.card_singleton u⟩
      rw [hEq, Finset.card_image_of_injective _ Finset.singleton_injective,
        Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    have hPart : fc1kSimplices m = (S₁ ∪ S₂) ∪ S₃ := by
      ext σ
      simp only [S₁, S₂, S₃, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hσ
        rcases hSimpCardBounds σ hσ with hc | hc | hc
        · exact Or.inl (Or.inl ⟨hσ, hc⟩)
        · exact Or.inl (Or.inr ⟨hσ, hc⟩)
        · exact Or.inr ⟨hσ, hc⟩
      · rintro ((⟨hσ, _⟩ | ⟨hσ, _⟩) | ⟨hσ, _⟩) <;> exact hσ
    have hD12 : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro σ h1 h2; have c1 := (Finset.mem_filter.mp h1).2; have c2 := (Finset.mem_filter.mp h2).2; omega
    have hD123 : Disjoint (S₁ ∪ S₂) S₃ := by
      rw [Finset.disjoint_left]
      intro σ h12 h3
      have c3 := (Finset.mem_filter.mp h3).2
      rcases Finset.mem_union.mp h12 with h1 | h2
      · have c1 := (Finset.mem_filter.mp h1).2; omega
      · have c2 := (Finset.mem_filter.mp h2).2; omega
    unfold fc1kND
    rw [hPart, Finset.card_union_of_disjoint hD123, Finset.card_union_of_disjoint hD12,
        hS₁_card, hS₂_card, hS₃_card]
    ring

  have hPerimEdge_iff : ∀ e : Finset (GridVert m),
      IsFC1KPerimEdge0 m e ↔
        (∃ ix : Fin (2 * m), e = edgeH (ix, ⟨0, Nat.zero_lt_succ (2 * m)⟩) ∨
                             e = edgeH (ix, ⟨2 * m, Nat.lt_succ_self (2 * m)⟩)) ∨
        (∃ iy : Fin (2 * m), e = edgeV (⟨0, Nat.zero_lt_succ (2 * m)⟩, iy) ∨
                             e = edgeV (⟨2 * m, Nat.lt_succ_self (2 * m)⟩, iy)) := by
    intro e; rfl

  have hPerimEdge_in_S₂ : ∀ e : Finset (GridVert m), IsFC1KPerimEdge0 m e → e ∈ S₂ := by
    intro e hp
    rw [hPerimEdge_iff] at hp
    rcases hp with ⟨ix, rfl | rfl⟩ | ⟨iy, rfl | rfl⟩
    · exact (hEdgeH_props _).2.2.2
    · exact (hEdgeH_props _).2.2.2
    · exact (hEdgeV_props _).2.2.2
    · exact (hEdgeV_props _).2.2.2

  have hKuhnMult : ∀ e ∈ S₂,
      (IsFC1KPerimEdge0 m e →
        (Finset.univ.filter (fun t : FC1KKuhnTriIdx m => e ⊆ fc1kKuhnTri m t)).card = 1) ∧
      (¬ IsFC1KPerimEdge0 m e →
        (Finset.univ.filter (fun t : FC1KKuhnTriIdx m => e ⊆ fc1kKuhnTri m t)).card = 2) := by
    intro e heS₂
    rw [hS₂_eq] at heS₂
    rcases Finset.mem_union.mp heS₂ with heHV | heD
    · rcases Finset.mem_union.mp heHV with heH | heV
      · rcases Finset.mem_image.mp heH with ⟨⟨ix, j⟩, _, rfl⟩
        have hPerimH : IsFC1KPerimEdge0 m (edgeH (ix, j)) ↔ j.val = 0 ∨ j.val = 2 * m := by
          rw [hPerimEdge_iff]
          constructor
          · rintro (⟨ix', hEq | hEq⟩ | ⟨iy', hEq | hEq⟩)
            · exact Or.inl (congrArg (fun p => p.2.val) (hInjEdgeH hEq))
            · exact Or.inr (congrArg (fun p => p.2.val) (hInjEdgeH hEq))
            · have hx := congrArg sumX hEq
              rw [(hEdgeH_props _).2.1, (hEdgeV_props _).2.1] at hx; omega
            · have hx := congrArg sumX hEq
              rw [(hEdgeH_props _).2.1, (hEdgeV_props _).2.1] at hx; omega
          · rintro (hj0 | hj2m)
            · left; refine ⟨ix, Or.inl (congrArg edgeH (Prod.ext rfl (Fin.ext hj0)))⟩
            · left; refine ⟨ix, Or.inr (congrArg edgeH (Prod.ext rfl (Fin.ext hj2m)))⟩
        have hSubH : ∀ t : FC1KKuhnTriIdx m,
            edgeH (ix, j) ⊆ fc1kKuhnTri m t ↔
              (t.2.val = 0 ∧ t.1.1.val = ix.val ∧ t.1.2.val = j.val) ∨
              (t.2.val = 1 ∧ t.1.1.val = ix.val ∧ t.1.2.val + 1 = j.val) := by
          intro t
          dsimp only [edgeH]
          rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
          have hb_lt := t.2.isLt
          by_cases hb : t.2.val = 0
          · rw [hMemKuhn_zero t _ hb, hMemKuhn_zero t _ hb]; dsimp only; omega
          · rw [hMemKuhn_ne t _ hb, hMemKuhn_ne t _ hb]; dsimp only; omega
        by_cases hj0 : j.val = 0
        · refine ⟨fun _ => ?_, fun hnp => absurd (hPerimH.mpr (Or.inl hj0)) hnp⟩
          have hFEq : Finset.univ.filter (fun t : FC1KKuhnTriIdx m => edgeH (ix, j) ⊆ fc1kKuhnTri m t) =
              {((ix, ⟨0, h2m_pos⟩), ⟨0, by decide⟩)} := by
            ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hSubH, Finset.mem_singleton]
            refine ⟨fun h => ?_, fun h => by subst h; exact Or.inl ⟨rfl, rfl, hj0.symm⟩⟩
            rcases h with ⟨hb, hx, hy⟩ | ⟨_, _, hy⟩
            · exact hTriIdx_ext hx (by dsimp only; omega) hb
            · omega
          rw [hFEq, Finset.card_singleton]
        · by_cases hj2m : j.val = 2 * m
          · refine ⟨fun _ => ?_, fun hnp => absurd (hPerimH.mpr (Or.inr hj2m)) hnp⟩
            have hFEq : Finset.univ.filter (fun t : FC1KKuhnTriIdx m => edgeH (ix, j) ⊆ fc1kKuhnTri m t) =
                {((ix, ⟨2 * m - 1, by omega⟩), ⟨1, by decide⟩)} := by
              ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hSubH, Finset.mem_singleton]
              have hty := t.1.2.isLt
              refine ⟨fun h => ?_, fun h => by subst h; exact Or.inr ⟨rfl, rfl, by dsimp only; omega⟩⟩
              rcases h with ⟨_, _, hy⟩ | ⟨hb, hx, hy⟩
              · omega
              · exact hTriIdx_ext hx (by dsimp only; omega) hb
            rw [hFEq, Finset.card_singleton]
          · have hj_lt : j.val < 2 * m := by have := j.isLt; omega
            refine ⟨fun hp => by rcases hPerimH.mp hp with h | h <;> contradiction, fun _ => ?_⟩
            let t₀ : FC1KKuhnTriIdx m := ((ix, ⟨j.val, hj_lt⟩), ⟨0, by decide⟩)
            let t₁ : FC1KKuhnTriIdx m := ((ix, ⟨j.val - 1, by omega⟩), ⟨1, by decide⟩)
            have hne_t : t₀ ≠ t₁ := fun h => by have := congrArg (fun x : FC1KKuhnTriIdx m => x.2.val) h; dsimp only [t₀, t₁] at this; omega
            have hFEq : Finset.univ.filter (fun t : FC1KKuhnTriIdx m => edgeH (ix, j) ⊆ fc1kKuhnTri m t) = {t₀, t₁} := by
              ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hSubH, Finset.mem_insert, Finset.mem_singleton]
              exact ⟨fun h => by
                rcases h with ⟨hb, hx, hy⟩ | ⟨hb, hx, hy⟩
                · exact Or.inl (hTriIdx_ext hx hy hb)
                · exact Or.inr (hTriIdx_ext hx (by dsimp only [t₁]; omega) hb),
              fun h => by
                rcases h with rfl | rfl
                · exact Or.inl ⟨rfl, rfl, rfl⟩
                · exact Or.inr ⟨rfl, rfl, by dsimp only [t₁]; omega⟩⟩
            rw [hFEq, Finset.card_pair hne_t]
      · rcases Finset.mem_image.mp heV with ⟨⟨i, iy⟩, _, rfl⟩
        have hPerimV : IsFC1KPerimEdge0 m (edgeV (i, iy)) ↔ i.val = 0 ∨ i.val = 2 * m := by
          rw [hPerimEdge_iff]
          constructor
          · rintro (⟨ix', hEq | hEq⟩ | ⟨iy', hEq | hEq⟩)
            · have hx := congrArg sumX hEq
              rw [(hEdgeV_props _).2.1, (hEdgeH_props _).2.1] at hx; omega
            · have hx := congrArg sumX hEq
              rw [(hEdgeV_props _).2.1, (hEdgeH_props _).2.1] at hx; omega
            · exact Or.inl (congrArg (fun p => p.1.val) (hInjEdgeV hEq))
            · exact Or.inr (congrArg (fun p => p.1.val) (hInjEdgeV hEq))
          · rintro (hi0 | hi2m)
            · right; refine ⟨iy, Or.inl (congrArg edgeV (Prod.ext (Fin.ext hi0) rfl))⟩
            · right; refine ⟨iy, Or.inr (congrArg edgeV (Prod.ext (Fin.ext hi2m) rfl))⟩
        have hSubV : ∀ t : FC1KKuhnTriIdx m,
            edgeV (i, iy) ⊆ fc1kKuhnTri m t ↔
              (t.2.val = 0 ∧ t.1.1.val + 1 = i.val ∧ t.1.2.val = iy.val) ∨
              (t.2.val = 1 ∧ t.1.1.val = i.val ∧ t.1.2.val = iy.val) := by
          intro t
          dsimp only [edgeV]
          rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
          have hb_lt := t.2.isLt
          by_cases hb : t.2.val = 0
          · rw [hMemKuhn_zero t _ hb, hMemKuhn_zero t _ hb]; dsimp only; omega
          · rw [hMemKuhn_ne t _ hb, hMemKuhn_ne t _ hb]; dsimp only; omega
        by_cases hi0 : i.val = 0
        · refine ⟨fun _ => ?_, fun hnp => absurd (hPerimV.mpr (Or.inl hi0)) hnp⟩
          have hFEq : Finset.univ.filter (fun t : FC1KKuhnTriIdx m => edgeV (i, iy) ⊆ fc1kKuhnTri m t) =
              {((⟨0, h2m_pos⟩, iy), ⟨1, by decide⟩)} := by
            ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hSubV, Finset.mem_singleton]
            refine ⟨fun h => ?_, fun h => by subst h; exact Or.inr ⟨rfl, hi0.symm, rfl⟩⟩
            rcases h with ⟨_, hx, _⟩ | ⟨hb, hx, hy⟩
            · omega
            · exact hTriIdx_ext (by dsimp only; omega) hy hb
          rw [hFEq, Finset.card_singleton]
        · by_cases hi2m : i.val = 2 * m
          · refine ⟨fun _ => ?_, fun hnp => absurd (hPerimV.mpr (Or.inr hi2m)) hnp⟩
            have hFEq : Finset.univ.filter (fun t : FC1KKuhnTriIdx m => edgeV (i, iy) ⊆ fc1kKuhnTri m t) =
                {((⟨2 * m - 1, by omega⟩, iy), ⟨0, by decide⟩)} := by
              ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hSubV, Finset.mem_singleton]
              have htx := t.1.1.isLt
              refine ⟨fun h => ?_, fun h => by subst h; exact Or.inl ⟨rfl, by dsimp only; omega, rfl⟩⟩
              rcases h with ⟨hb, hx, hy⟩ | ⟨_, hx, _⟩
              · exact hTriIdx_ext (by dsimp only; omega) hy hb
              · omega
            rw [hFEq, Finset.card_singleton]
          · have hi_lt : i.val < 2 * m := by have := i.isLt; omega
            refine ⟨fun hp => by rcases hPerimV.mp hp with h | h <;> contradiction, fun _ => ?_⟩
            let t₀ : FC1KKuhnTriIdx m := ((⟨i.val - 1, by omega⟩, iy), ⟨0, by decide⟩)
            let t₁ : FC1KKuhnTriIdx m := ((⟨i.val, hi_lt⟩, iy), ⟨1, by decide⟩)
            have hne_t : t₀ ≠ t₁ := fun h => by have := congrArg (fun x : FC1KKuhnTriIdx m => x.2.val) h; dsimp only [t₀, t₁] at this; omega
            have hFEq : Finset.univ.filter (fun t : FC1KKuhnTriIdx m => edgeV (i, iy) ⊆ fc1kKuhnTri m t) = {t₀, t₁} := by
              ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hSubV, Finset.mem_insert, Finset.mem_singleton]
              exact ⟨fun h => by
                rcases h with ⟨hb, hx, hy⟩ | ⟨hb, hx, hy⟩
                · exact Or.inl (hTriIdx_ext (by dsimp only [t₀]; omega) hy hb)
                · exact Or.inr (hTriIdx_ext hx hy hb),
              fun h => by
                rcases h with rfl | rfl
                · exact Or.inl ⟨rfl, by dsimp only [t₀]; omega, rfl⟩
                · exact Or.inr ⟨rfl, rfl, rfl⟩⟩
            rw [hFEq, Finset.card_pair hne_t]
    · rcases Finset.mem_image.mp heD with ⟨⟨ix, iy⟩, _, rfl⟩
      have hNotPerimD : ¬ IsFC1KPerimEdge0 m (edgeD (ix, iy)) := by
        intro hp
        rw [hPerimEdge_iff] at hp
        rcases hp with ⟨ix', hEq | hEq⟩ | ⟨iy', hEq | hEq⟩
        · exact Finset.disjoint_left.mp hDisj_HVD (Finset.mem_union_left _ (hEq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))) heD
        · exact Finset.disjoint_left.mp hDisj_HVD (Finset.mem_union_left _ (hEq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))) heD
        · exact Finset.disjoint_left.mp hDisj_HVD (Finset.mem_union_right _ (hEq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))) heD
        · exact Finset.disjoint_left.mp hDisj_HVD (Finset.mem_union_right _ (hEq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))) heD
      refine ⟨fun hp => absurd hp hNotPerimD, fun _ => ?_⟩
      have hSubD : ∀ t : FC1KKuhnTriIdx m,
          edgeD (ix, iy) ⊆ fc1kKuhnTri m t ↔ t.1.1.val = ix.val ∧ t.1.2.val = iy.val := by
        intro t
        dsimp only [edgeD]
        rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        by_cases hb : t.2.val = 0
        · rw [hMemKuhn_zero t _ hb, hMemKuhn_zero t _ hb]; dsimp only; omega
        · rw [hMemKuhn_ne t _ hb, hMemKuhn_ne t _ hb]; dsimp only; omega
      let t₀ : FC1KKuhnTriIdx m := ((ix, iy), ⟨0, by decide⟩)
      let t₁ : FC1KKuhnTriIdx m := ((ix, iy), ⟨1, by decide⟩)
      have hne_t : t₀ ≠ t₁ := fun h => by have := congrArg (fun x : FC1KKuhnTriIdx m => x.2.val) h; dsimp only [t₀, t₁] at this; omega
      have hFEq : Finset.univ.filter (fun t : FC1KKuhnTriIdx m => edgeD (ix, iy) ⊆ fc1kKuhnTri m t) = {t₀, t₁} := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hSubD, Finset.mem_insert, Finset.mem_singleton]
        have hb_lt := t.2.isLt
        exact ⟨fun ⟨hx, hy⟩ => by
          by_cases hb : t.2.val = 0
          · exact Or.inl (hTriIdx_ext hx hy hb)
          · exact Or.inr (hTriIdx_ext hx hy (by dsimp only [t₁]; omega)),
        fun h => by rcases h with rfl | rfl <;> exact ⟨rfl, rfl⟩⟩
      rw [hFEq, Finset.card_pair hne_t]

  
  
  
  let mkV (σ : Finset (GridVert m)) (hσ : σ ∈ fc1kSimplices m) : Fin (fc1kND m) :=
    fc1kEquiv m ⟨σ, hσ⟩
  let gVert (u : GridVert m) : Fin (fc1kND m) := mkV {u} (hSingMem u)

  have hSimp_mkV : ∀ (σ : Finset (GridVert m)) (hσ : σ ∈ fc1kSimplices m),
      fc1kSimpOf m (mkV σ hσ) = σ := by
    intro σ hσ
    unfold fc1kSimpOf
    dsimp only [mkV]
    rw [Equiv.symm_apply_apply]

  have hSimp_mem : ∀ v : Fin (fc1kND m), fc1kSimpOf m v ∈ fc1kSimplices m :=
    fun v => ((fc1kEquiv m).symm v).2

  have hmkV_simp : ∀ (v : Fin (fc1kND m)) (hv : fc1kSimpOf m v ∈ fc1kSimplices m),
      mkV (fc1kSimpOf m v) hv = v := by
    intro v hv
    dsimp only [mkV]
    have hsub : (⟨fc1kSimpOf m v, hv⟩ : ↥(fc1kSimplices m)) = (fc1kEquiv m).symm v :=
      Subtype.ext rfl
    rw [hsub, Equiv.apply_symm_apply]

  have hmkV_inj : ∀ {σ₁ σ₂ : Finset (GridVert m)} {h₁ : σ₁ ∈ fc1kSimplices m} {h₂ : σ₂ ∈ fc1kSimplices m},
      mkV σ₁ h₁ = mkV σ₂ h₂ ↔ σ₁ = σ₂ := by
    intro σ₁ σ₂ h₁ h₂
    refine ⟨fun h => ?_, fun h => by subst h; rfl⟩
    have := congrArg (fc1kSimpOf m) h
    rwa [hSimp_mkV, hSimp_mkV] at this

  have hFlagTri_eq : ∀ (fl : {x // x ∈ fc1kAllFlags m})
      (h1 : ({fl.1.1} : Finset (GridVert m)) ∈ fc1kSimplices m)
      (h2 : fl.1.2.1 ∈ fc1kSimplices m)
      (h3 : fl.1.2.2 ∈ fc1kSimplices m),
      fc1kFlagTri m fl = {mkV {fl.1.1} h1, mkV fl.1.2.1 h2, mkV fl.1.2.2 h3} :=
    fun _ _ _ _ => rfl

  have hMemFlags : ∀ fl : GridVert m × Finset (GridVert m) × Finset (GridVert m),
      fl ∈ fc1kAllFlags m ↔
        fl.1 ∈ fl.2.1 ∧ fl.2.1.card = 2 ∧
        ∃ t : FC1KKuhnTriIdx m, fl.2.1 ⊆ fc1kKuhnTri m t ∧ fl.2.2 = fc1kKuhnTri m t := by
    intro fl
    unfold fc1kAllFlags
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.mem_image]
    constructor
    · rintro ⟨t, e, ⟨he_sub, he_card⟩, u, hu_e, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, hEq2⟩
      rcases Prod.mk.inj hEq2 with ⟨rfl, hτ⟩
      exact ⟨hu_e, he_card, t, he_sub, hτ.symm⟩
    · rintro ⟨hu, he2, t, he_sub, hτ⟩
      refine ⟨t, fl.2.1, ⟨he_sub, he2⟩, fl.1, hu, ?_⟩
      exact Prod.ext rfl (Prod.ext rfl hτ.symm)

  have hFlagSimps : ∀ fl : {x // x ∈ fc1kAllFlags m},
      ({fl.1.1} : Finset (GridVert m)) ∈ fc1kSimplices m ∧
      fl.1.2.1 ∈ fc1kSimplices m ∧
      fl.1.2.2 ∈ fc1kSimplices m ∧
      fl.1.2.1.card = 2 ∧
      fl.1.2.2.card = 3 := by
    intro fl
    obtain ⟨hu, he2, t, he_sub, hτ⟩ := (hMemFlags fl.1).mp fl.2
    refine ⟨hSingMem fl.1.1,
      (hMemSimp _).mpr ⟨⟨fl.1.1, hu⟩, t, he_sub⟩,
      (hMemSimp _).mpr ⟨⟨fl.1.1, by rw [hτ]; exact he_sub hu⟩, t, by rw [hτ]⟩,
      he2, by rw [hτ]; exact hTriCard3 t⟩

  have hFlagTriCard3 : ∀ fl : {x // x ∈ fc1kAllFlags m}, (fc1kFlagTri m fl).card = 3 := by
    intro fl
    obtain ⟨h1, h2, h3, hc2, hc3⟩ := hFlagSimps fl
    rw [hFlagTri_eq fl h1 h2 h3]
    have hne12 : mkV {fl.1.1} h1 ≠ mkV fl.1.2.1 h2 := fun h => by
      have := congrArg (fun v => (fc1kSimpOf m v).card) h
      rw [hSimp_mkV, hSimp_mkV, Finset.card_singleton, hc2] at this; omega
    have hne13 : mkV {fl.1.1} h1 ≠ mkV fl.1.2.2 h3 := fun h => by
      have := congrArg (fun v => (fc1kSimpOf m v).card) h
      rw [hSimp_mkV, hSimp_mkV, Finset.card_singleton, hc3] at this; omega
    have hne23 : mkV fl.1.2.1 h2 ≠ mkV fl.1.2.2 h3 := fun h => by
      have := congrArg (fun v => (fc1kSimpOf m v).card) h
      rw [hSimp_mkV, hSimp_mkV, hc2, hc3] at this; omega
    have hn1 : mkV {fl.1.1} h1 ∉ ({mkV fl.1.2.1 h2, mkV fl.1.2.2 h3} : Finset (Fin (fc1kND m))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne12, hne13⟩
    rw [Finset.card_insert_of_notMem hn1, Finset.card_pair hne23]

  have hMemFlagTri_by_card : ∀ (fl : {x // x ∈ fc1kAllFlags m}) (v : Fin (fc1kND m)),
      v ∈ fc1kFlagTri m fl ↔
        (fc1kSimpOf m v = {fl.1.1} ∨ fc1kSimpOf m v = fl.1.2.1 ∨ fc1kSimpOf m v = fl.1.2.2) := by
    intro fl v
    obtain ⟨h1, h2, h3, _, _⟩ := hFlagSimps fl
    rw [hFlagTri_eq fl h1 h2 h3, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact Or.inl (hSimp_mkV _ _)
      · exact Or.inr (Or.inl (hSimp_mkV _ _))
      · exact Or.inr (Or.inr (hSimp_mkV _ _))
    · rintro (hs | hs | hs)
      · left; rw [← hmkV_simp v (hSimp_mem v)]; exact hmkV_inj.mpr hs
      · right; left; rw [← hmkV_simp v (hSimp_mem v)]; exact hmkV_inj.mpr hs
      · right; right; rw [← hmkV_simp v (hSimp_mem v)]; exact hmkV_inj.mpr hs

  have hInjFlag : Function.Injective (fc1kFlagTri m) := by
    intro fl₁ fl₂ hEq
    obtain ⟨h1a, h2a, h3a, hc2a, hc3a⟩ := hFlagSimps fl₁
    obtain ⟨_, _, _, hc2b, hc3b⟩ := hFlagSimps fl₂
    have hm1 : mkV {fl₁.1.1} h1a ∈ fc1kFlagTri m fl₂ := by
      rw [← hEq, hFlagTri_eq fl₁ h1a h2a h3a]; simp
    have hm2 : mkV fl₁.1.2.1 h2a ∈ fc1kFlagTri m fl₂ := by
      rw [← hEq, hFlagTri_eq fl₁ h1a h2a h3a]; simp
    have hm3 : mkV fl₁.1.2.2 h3a ∈ fc1kFlagTri m fl₂ := by
      rw [← hEq, hFlagTri_eq fl₁ h1a h2a h3a]; simp
    rw [hMemFlagTri_by_card, hSimp_mkV] at hm1 hm2 hm3
    have eq1 : fl₁.1.1 = fl₂.1.1 := by
      rcases hm1 with h | h | h
      · exact Finset.singleton_injective h
      · have hc := congrArg Finset.card h; rw [Finset.card_singleton, hc2b] at hc; omega
      · have hc := congrArg Finset.card h; rw [Finset.card_singleton, hc3b] at hc; omega
    have eq2 : fl₁.1.2.1 = fl₂.1.2.1 := by
      rcases hm2 with h | h | h
      · have hc := congrArg Finset.card h; rw [hc2a, Finset.card_singleton] at hc; omega
      · exact h
      · have hc := congrArg Finset.card h; rw [hc2a, hc3b] at hc; omega
    have eq3 : fl₁.1.2.2 = fl₂.1.2.2 := by
      rcases hm3 with h | h | h
      · have hc := congrArg Finset.card h; rw [hc3a, Finset.card_singleton] at hc; omega
      · have hc := congrArg Finset.card h; rw [hc3a, hc2b] at hc; omega
      · exact h
    exact Subtype.ext (Prod.ext eq1 (Prod.ext eq2 eq3))

  let K_all : List (Finset (Fin (fc1kND m))) := fc1kTrisOf m Finset.univ

  have hK_all_eq : K_all = (fc1kAllFlags m).attach.toList.map (fc1kFlagTri m) := by
    dsimp only [K_all]
    unfold fc1kTrisOf
    rw [Finset.filter_true_of_mem (fun fl _ => Finset.mem_univ _)]

  have hK_nodup : K_all.Nodup := by
    rw [hK_all_eq]
    exact (Finset.nodup_toList _).map hInjFlag

  have hMemK_all : ∀ f : Finset (Fin (fc1kND m)),
      f ∈ K_all ↔ ∃ fl : {x // x ∈ fc1kAllFlags m}, fc1kFlagTri m fl = f := by
    intro f
    rw [hK_all_eq, List.mem_map]
    simp only [Finset.mem_toList, Finset.mem_attach, true_and]

  have hK_card3 : ∀ f ∈ K_all, f.card = 3 := by
    intro f hf
    obtain ⟨fl, rfl⟩ := (hMemK_all f).mp hf
    exact hFlagTriCard3 fl

  have hK_len : K_all.length = 48 * m ^ 2 := by
    have hFlags_card : (fc1kAllFlags m).card = 48 * m ^ 2 := by
      unfold fc1kAllFlags
      rw [Finset.card_biUnion]
      · have hEachT : ∀ t ∈ (Finset.univ : Finset (FC1KKuhnTriIdx m)),
            (((fc1kKuhnTri m t).powersetCard 2).biUnion
              (fun e => e.image (fun u => (u, e, fc1kKuhnTri m t)))).card = 6 := by
          intro t _
          rw [Finset.card_biUnion]
          · have hEachE : ∀ e ∈ (fc1kKuhnTri m t).powersetCard 2,
                (e.image (fun u => (u, e, fc1kKuhnTri m t))).card = 2 := by
              intro e he
              rw [Finset.card_image_of_injective _ (fun u₁ u₂ h => congrArg Prod.fst h)]
              exact (Finset.mem_powersetCard.mp he).2
            rw [Finset.sum_congr rfl hEachE, Finset.sum_const, Finset.card_powersetCard,
                hTriCard3 t, smul_eq_mul]
            decide
          · intro e₁ _ e₂ _ hne
            simp only [Function.onFun, Finset.disjoint_left]
            intro fl h1 h2
            rcases Finset.mem_image.mp h1 with ⟨u₁, _, rfl⟩
            rcases Finset.mem_image.mp h2 with ⟨u₂, _, hEq⟩
            exact hne (congrArg (fun p => p.2.1) hEq).symm
        rw [Finset.sum_congr rfl hEachT, Finset.sum_const, smul_eq_mul,
            Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
        ring
      · intro t₁ _ t₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left]
        intro fl h1 h2
        rcases Finset.mem_biUnion.mp h1 with ⟨e₁, _, hu1⟩
        rcases Finset.mem_image.mp hu1 with ⟨u₁, _, rfl⟩
        rcases Finset.mem_biUnion.mp h2 with ⟨e₂, _, hu2⟩
        rcases Finset.mem_image.mp hu2 with ⟨u₂, _, hEq⟩
        exact hne (hInjTri (congrArg (fun p => p.2.2) hEq).symm)
    rw [hK_all_eq, List.length_map, Finset.length_toList, Finset.card_attach, hFlags_card]

  have hK_ne : K_all ≠ [] := by
    intro hnil
    have h0 : K_all.length = 0 := by rw [hnil]; rfl
    rw [hK_len] at h0
    nlinarith

  have hSurfVerts_eq : surf2Verts (fc1kND m) K_all = Finset.univ := by
    ext v
    simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and, hMemK_all]
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    let σ := fc1kSimpOf m v
    have hσ : σ ∈ fc1kSimplices m := hSimp_mem v
    obtain ⟨hne, t, hsub⟩ := (hMemSimp σ).mp hσ
    rcases hSimpCardBounds σ hσ with hc1 | hc2 | hc3
    · obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hc1
      have hu_in : u ∈ fc1kKuhnTri m t := hsub (hu_eq ▸ Finset.mem_singleton_self u)
      have herase_pos : 0 < ((fc1kKuhnTri m t).erase u).card := by
        rw [Finset.card_erase_of_mem hu_in, hTriCard3 t]; decide
      obtain ⟨w, hw⟩ := Finset.card_pos.mp herase_pos
      obtain ⟨hw_ne, hw_in⟩ := Finset.mem_erase.mp hw
      have he2 : ({u, w} : Finset (GridVert m)).card = 2 := Finset.card_pair hw_ne.symm
      have he_sub : ({u, w} : Finset (GridVert m)) ⊆ fc1kKuhnTri m t :=
        Finset.insert_subset_iff.mpr ⟨hu_in, Finset.singleton_subset_iff.mpr hw_in⟩
      have hfl : (u, {u, w}, fc1kKuhnTri m t) ∈ fc1kAllFlags m :=
        (hMemFlags _).mpr ⟨Finset.mem_insert_self u {w}, he2, t, he_sub, rfl⟩
      refine ⟨_, ⟨⟨(u, {u, w}, fc1kKuhnTri m t), hfl⟩, rfl⟩, ?_⟩
      rw [hMemFlagTri_by_card]
      exact Or.inl hu_eq
    · obtain ⟨u, hu⟩ := hne
      have hfl : (u, σ, fc1kKuhnTri m t) ∈ fc1kAllFlags m :=
        (hMemFlags _).mpr ⟨hu, hc2, t, hsub, rfl⟩
      refine ⟨_, ⟨⟨(u, σ, fc1kKuhnTri m t), hfl⟩, rfl⟩, ?_⟩
      rw [hMemFlagTri_by_card]
      exact Or.inr (Or.inl rfl)
    · have hσ_eq : σ = fc1kKuhnTri m t :=
        Finset.eq_of_subset_of_card_le hsub (by rw [hTriCard3 t, hc3])
      obtain ⟨a, b, _, hab, _, _, hτ⟩ := Finset.card_eq_three.mp (hTriCard3 t)
      have he2 : ({a, b} : Finset (GridVert m)).card = 2 := Finset.card_pair hab
      have he_sub : ({a, b} : Finset (GridVert m)) ⊆ fc1kKuhnTri m t := by
        rw [hτ]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl <;> simp
      have hfl : (a, {a, b}, fc1kKuhnTri m t) ∈ fc1kAllFlags m :=
        (hMemFlags _).mpr ⟨Finset.mem_insert_self a {b}, he2, t, he_sub, rfl⟩
      refine ⟨_, ⟨⟨(a, {a, b}, fc1kKuhnTri m t), hfl⟩, rfl⟩, ?_⟩
      rw [hMemFlagTri_by_card]
      exact Or.inr (Or.inr hσ_eq)

  let mkE₂₃ (τ : {x // x ∈ S₃}) (e : {x // x ∈ τ.1.powersetCard 2}) : Finset (Fin (fc1kND m)) :=
    have hτ_simp : τ.1 ∈ fc1kSimplices m := (Finset.mem_filter.mp τ.2).1
    have he_simp : e.1 ∈ fc1kSimplices m := by
      obtain ⟨_, t, hsub⟩ := (hMemSimp τ.1).mp hτ_simp
      obtain ⟨he_sub, he_card⟩ := Finset.mem_powersetCard.mp e.2
      exact (hMemSimp e.1).mpr ⟨Finset.card_pos.mp (by omega), t, he_sub.trans hsub⟩
    {mkV e.1 he_simp, mkV τ.1 hτ_simp}

  let E₁₂ : Finset (Finset (Fin (fc1kND m))) :=
    S₂.attach.biUnion (fun e =>
      e.1.image (fun u => {gVert u, mkV e.1 (Finset.mem_filter.mp e.2).1}))
  let E₁₃ : Finset (Finset (Fin (fc1kND m))) :=
    S₃.attach.biUnion (fun τ =>
      τ.1.image (fun u => {gVert u, mkV τ.1 (Finset.mem_filter.mp τ.2).1}))
  let E₂₃ : Finset (Finset (Fin (fc1kND m))) :=
    S₃.attach.biUnion (fun τ => (τ.1.powersetCard 2).attach.image (mkE₂₃ τ))

  have hSurfEdges_eq : surf2Edges (fc1kND m) K_all = (E₁₂ ∪ E₁₃) ∪ E₂₃ := by
    ext E
    simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and, hMemK_all, Finset.mem_union]
    constructor
    · rintro ⟨hc2, f, ⟨fl, rfl⟩, hsub⟩
      obtain ⟨h1, h2, h3, hfl2, hfl3⟩ := hFlagSimps fl
      obtain ⟨hu_e, _, t, he_sub, hτ⟩ := (hMemFlags fl.1).mp fl.2
      have he_sub_22 : fl.1.2.1 ⊆ fl.1.2.2 := by rw [hτ]; exact he_sub
      rw [hFlagTri_eq fl h1 h2 h3] at hsub
      rcases hSub2_of_3 hc2 hsub with rfl | rfl | rfl
      · left; left
        exact Finset.mem_biUnion.mpr ⟨⟨fl.1.2.1, Finset.mem_filter.mpr ⟨h2, hfl2⟩⟩,
          Finset.mem_attach _ _, Finset.mem_image.mpr ⟨fl.1.1, hu_e, rfl⟩⟩
      · left; right
        exact Finset.mem_biUnion.mpr ⟨⟨fl.1.2.2, Finset.mem_filter.mpr ⟨h3, hfl3⟩⟩,
          Finset.mem_attach _ _, Finset.mem_image.mpr ⟨fl.1.1, he_sub_22 hu_e, rfl⟩⟩
      · right
        exact Finset.mem_biUnion.mpr ⟨⟨fl.1.2.2, Finset.mem_filter.mpr ⟨h3, hfl3⟩⟩,
          Finset.mem_attach _ _, Finset.mem_image.mpr
            ⟨⟨fl.1.2.1, Finset.mem_powersetCard.mpr ⟨he_sub_22, hfl2⟩⟩,
              Finset.mem_attach _ _, rfl⟩⟩
    · rintro ((h12 | h13) | h23)
      · rcases Finset.mem_biUnion.mp h12 with ⟨e, _, hu⟩
        rcases Finset.mem_image.mp hu with ⟨u, hu_e, rfl⟩
        obtain ⟨he_simp, he2⟩ := Finset.mem_filter.mp e.2
        obtain ⟨_, t, he_sub⟩ := (hMemSimp e.1).mp he_simp
        have hne : gVert u ≠ mkV e.1 he_simp := fun h => by
          have := congrArg (fun v => (fc1kSimpOf m v).card) h
          rw [hSimp_mkV, hSimp_mkV, Finset.card_singleton, he2] at this; omega
        have hfl : (u, e.1, fc1kKuhnTri m t) ∈ fc1kAllFlags m :=
          (hMemFlags _).mpr ⟨hu_e, he2, t, he_sub, rfl⟩
        obtain ⟨hf1, hf2, hf3, _, _⟩ := hFlagSimps ⟨(u, e.1, fc1kKuhnTri m t), hfl⟩
        refine ⟨Finset.card_pair hne, _, ⟨⟨(u, e.1, fc1kKuhnTri m t), hfl⟩, rfl⟩, ?_⟩
        rw [hFlagTri_eq _ hf1 hf2 hf3]
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · rcases Finset.mem_biUnion.mp h13 with ⟨τ, _, hu⟩
        rcases Finset.mem_image.mp hu with ⟨u, hu_τ, rfl⟩
        obtain ⟨hτ_simp, hτ3⟩ := Finset.mem_filter.mp τ.2
        obtain ⟨t, ht_eq⟩ := hS₃_unpack τ.1 τ.2
        have herase : 0 < (τ.1.erase u).card := by rw [Finset.card_erase_of_mem hu_τ, hτ3]; decide
        obtain ⟨w, hw⟩ := Finset.card_pos.mp herase
        obtain ⟨hw_ne, hw_τ⟩ := Finset.mem_erase.mp hw
        have he2 : ({u, w} : Finset (GridVert m)).card = 2 := Finset.card_pair hw_ne.symm
        have he_sub : ({u, w} : Finset (GridVert m)) ⊆ fc1kKuhnTri m t := by
          rw [ht_eq]; exact Finset.insert_subset_iff.mpr ⟨hu_τ, Finset.singleton_subset_iff.mpr hw_τ⟩
        have hne : gVert u ≠ mkV τ.1 hτ_simp := fun h => by
          have := congrArg (fun v => (fc1kSimpOf m v).card) h
          rw [hSimp_mkV, hSimp_mkV, Finset.card_singleton, hτ3] at this; omega
        have hfl : (u, {u, w}, τ.1) ∈ fc1kAllFlags m :=
          (hMemFlags _).mpr ⟨Finset.mem_insert_self u {w}, he2, t, he_sub, ht_eq.symm⟩
        obtain ⟨hf1, hf2, hf3, _, _⟩ := hFlagSimps ⟨(u, {u, w}, τ.1), hfl⟩
        refine ⟨Finset.card_pair hne, _, ⟨⟨(u, {u, w}, τ.1), hfl⟩, rfl⟩, ?_⟩
        rw [hFlagTri_eq _ hf1 hf2 hf3]
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr rfl)
      · rcases Finset.mem_biUnion.mp h23 with ⟨τ, _, he⟩
        rcases Finset.mem_image.mp he with ⟨e, _, rfl⟩
        obtain ⟨hτ_simp, hτ3⟩ := Finset.mem_filter.mp τ.2
        obtain ⟨t, ht_eq⟩ := hS₃_unpack τ.1 τ.2
        obtain ⟨he_sub_τ, he2⟩ := Finset.mem_powersetCard.mp e.2
        obtain ⟨u, hu_e⟩ := Finset.card_pos.mp (by omega : 0 < e.1.card)
        have hfl : (u, e.1, τ.1) ∈ fc1kAllFlags m :=
          (hMemFlags _).mpr ⟨hu_e, he2, t, by rw [ht_eq]; exact he_sub_τ, ht_eq.symm⟩
        obtain ⟨hf1, hf2, hf3, _, _⟩ := hFlagSimps ⟨(u, e.1, τ.1), hfl⟩
        dsimp only [mkE₂₃]
        refine ⟨Finset.card_pair ?_, _, ⟨⟨(u, e.1, τ.1), hfl⟩, rfl⟩, ?_⟩
        · intro h
          have := congrArg (fun v => (fc1kSimpOf m v).card) h
          rw [hSimp_mkV, hSimp_mkV, he2, hτ3] at this; omega
        · rw [hFlagTri_eq _ hf1 hf2 hf3]
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)

  have hEuler : ((surf2Verts (fc1kND m) K_all).card : ℤ) -
      ((surf2Edges (fc1kND m) K_all).card : ℤ) + (K_all.length : ℤ) = 1 := by
    have hPairRankEq : ∀ {v₁ w₁ v₂ w₂ : Fin (fc1kND m)} {k₁ k₂ : ℕ},
        k₁ ≠ k₂ →
        (fc1kSimpOf m v₁).card = k₁ → (fc1kSimpOf m w₁).card = k₂ →
        (fc1kSimpOf m v₂).card = k₁ → (fc1kSimpOf m w₂).card = k₂ →
        ({v₁, w₁} : Finset (Fin (fc1kND m))) = {v₂, w₂} →
        v₁ = v₂ ∧ w₁ = w₂ := by
      intro v₁ w₁ v₂ w₂ k₁ k₂ hkne hc1 hc2 hd1 hd2 heq
      have hvne : v₁ ≠ w₁ := fun h => hkne (hc1 ▸ h ▸ hc2)
      rcases hPairEq_iff hvne heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact absurd (hc1.symm.trans hd2) hkne
    let rankSum (E : Finset (Fin (fc1kND m))) : ℕ := ∑ v ∈ E, (fc1kSimpOf m v).card
    have hRankSum_E₁₂ : ∀ E ∈ E₁₂, rankSum E = 3 := by
      intro E hE
      rcases Finset.mem_biUnion.mp hE with ⟨e, _, hu⟩
      rcases Finset.mem_image.mp hu with ⟨u, _, rfl⟩
      have hc2 : e.1.card = 2 := (Finset.mem_filter.mp e.2).2
      have hne : gVert u ≠ mkV e.1 (Finset.mem_filter.mp e.2).1 := fun h => by
        have := congrArg (fun v => (fc1kSimpOf m v).card) h
        rw [hSimp_mkV, hSimp_mkV, Finset.card_singleton, hc2] at this; omega
      dsimp only [rankSum]
      rw [Finset.sum_pair hne, hSimp_mkV, hSimp_mkV, Finset.card_singleton, hc2]
    have hRankSum_E₁₃ : ∀ E ∈ E₁₃, rankSum E = 4 := by
      intro E hE
      rcases Finset.mem_biUnion.mp hE with ⟨τ, _, hu⟩
      rcases Finset.mem_image.mp hu with ⟨u, _, rfl⟩
      have hc3 : τ.1.card = 3 := (Finset.mem_filter.mp τ.2).2
      have hne : gVert u ≠ mkV τ.1 (Finset.mem_filter.mp τ.2).1 := fun h => by
        have := congrArg (fun v => (fc1kSimpOf m v).card) h
        rw [hSimp_mkV, hSimp_mkV, Finset.card_singleton, hc3] at this; omega
      dsimp only [rankSum]
      rw [Finset.sum_pair hne, hSimp_mkV, hSimp_mkV, Finset.card_singleton, hc3]
    have hRankSum_E₂₃ : ∀ E ∈ E₂₃, rankSum E = 5 := by
      intro E hE
      rcases Finset.mem_biUnion.mp hE with ⟨τ, _, he⟩
      rcases Finset.mem_image.mp he with ⟨e, _, rfl⟩
      have hc3 : τ.1.card = 3 := (Finset.mem_filter.mp τ.2).2
      have hc2 : e.1.card = 2 := (Finset.mem_powersetCard.mp e.2).2
      dsimp only [rankSum, mkE₂₃]
      rw [Finset.sum_pair]
      · rw [hSimp_mkV, hSimp_mkV, hc2, hc3]
      · intro h
        have := congrArg (fun v => (fc1kSimpOf m v).card) h
        rw [hSimp_mkV, hSimp_mkV, hc2, hc3] at this; omega
    have hSurfEdges_card : (surf2Edges (fc1kND m) K_all).card = 72 * m ^ 2 + 8 * m := by
      have hD12_13 : Disjoint E₁₂ E₁₃ := by
        rw [Finset.disjoint_left]; intro E h1 h2
        have r1 := hRankSum_E₁₂ E h1; have r2 := hRankSum_E₁₃ E h2; omega
      have hD123 : Disjoint (E₁₂ ∪ E₁₃) E₂₃ := by
        rw [Finset.disjoint_left]; intro E h12 h3
        have r3 := hRankSum_E₂₃ E h3
        rcases Finset.mem_union.mp h12 with h1 | h2
        · have r1 := hRankSum_E₁₂ E h1; omega
        · have r2 := hRankSum_E₁₃ E h2; omega
      have hC12 : E₁₂.card = 2 * S₂.card := by
        dsimp only [E₁₂]
        rw [Finset.card_biUnion]
        · have hEach : ∀ e ∈ S₂.attach,
              (e.1.image (fun u => ({gVert u, mkV e.1 (Finset.mem_filter.mp e.2).1} : Finset (Fin (fc1kND m))))).card = 2 := by
            intro e _
            have hc2 : e.1.card = 2 := (Finset.mem_filter.mp e.2).2
            rw [Finset.card_image_of_injective]
            · exact hc2
            · intro u₁ u₂ hEq
              have hpair := hPairRankEq (by decide : 1 ≠ 2)
                (by rw [hSimp_mkV, Finset.card_singleton]) (by rw [hSimp_mkV, hc2])
                (by rw [hSimp_mkV, Finset.card_singleton]) (by rw [hSimp_mkV, hc2]) hEq
              exact Finset.singleton_injective (hmkV_inj.mp hpair.1)
          rw [Finset.sum_congr rfl hEach, Finset.sum_const, Finset.card_attach, smul_eq_mul, mul_comm]
        · intro e₁ _ e₂ _ hne
          simp only [Function.onFun, Finset.disjoint_left]
          intro E h1 h2
          rcases Finset.mem_image.mp h1 with ⟨u₁, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨u₂, _, hEq⟩
          have hpair := hPairRankEq (by decide : 1 ≠ 2)
            (by rw [hSimp_mkV, Finset.card_singleton]) (by rw [hSimp_mkV, (Finset.mem_filter.mp e₁.2).2])
            (by rw [hSimp_mkV, Finset.card_singleton]) (by rw [hSimp_mkV, (Finset.mem_filter.mp e₂.2).2]) hEq.symm
          exact hne (Subtype.ext (hmkV_inj.mp hpair.2))
      have hC13 : E₁₃.card = 3 * S₃.card := by
        dsimp only [E₁₃]
        rw [Finset.card_biUnion]
        · have hEach : ∀ τ ∈ S₃.attach,
              (τ.1.image (fun u => ({gVert u, mkV τ.1 (Finset.mem_filter.mp τ.2).1} : Finset (Fin (fc1kND m))))).card = 3 := by
            intro τ _
            have hc3 : τ.1.card = 3 := (Finset.mem_filter.mp τ.2).2
            rw [Finset.card_image_of_injective]
            · exact hc3
            · intro u₁ u₂ hEq
              have hpair := hPairRankEq (by decide : 1 ≠ 3)
                (by rw [hSimp_mkV, Finset.card_singleton]) (by rw [hSimp_mkV, hc3])
                (by rw [hSimp_mkV, Finset.card_singleton]) (by rw [hSimp_mkV, hc3]) hEq
              exact Finset.singleton_injective (hmkV_inj.mp hpair.1)
          rw [Finset.sum_congr rfl hEach, Finset.sum_const, Finset.card_attach, smul_eq_mul, mul_comm]
        · intro τ₁ _ τ₂ _ hne
          simp only [Function.onFun, Finset.disjoint_left]
          intro E h1 h2
          rcases Finset.mem_image.mp h1 with ⟨u₁, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨u₂, _, hEq⟩
          have hpair := hPairRankEq (by decide : 1 ≠ 3)
            (by rw [hSimp_mkV, Finset.card_singleton]) (by rw [hSimp_mkV, (Finset.mem_filter.mp τ₁.2).2])
            (by rw [hSimp_mkV, Finset.card_singleton]) (by rw [hSimp_mkV, (Finset.mem_filter.mp τ₂.2).2]) hEq.symm
          exact hne (Subtype.ext (hmkV_inj.mp hpair.2))
      have hC23 : E₂₃.card = 3 * S₃.card := by
        dsimp only [E₂₃]
        rw [Finset.card_biUnion]
        · have hEach : ∀ τ ∈ S₃.attach,
              ((τ.1.powersetCard 2).attach.image (mkE₂₃ τ)).card = 3 := by
            intro τ _
            have hc3 : τ.1.card = 3 := (Finset.mem_filter.mp τ.2).2
            rw [Finset.card_image_of_injective]
            · rw [Finset.card_attach, Finset.card_powersetCard, hc3]; decide
            · intro e₁ e₂ hEq
              dsimp only [mkE₂₃] at hEq
              have hpair := hPairRankEq (by decide : 2 ≠ 3)
                (by rw [hSimp_mkV, (Finset.mem_powersetCard.mp e₁.2).2]) (by rw [hSimp_mkV, hc3])
                (by rw [hSimp_mkV, (Finset.mem_powersetCard.mp e₂.2).2]) (by rw [hSimp_mkV, hc3]) hEq
              exact Subtype.ext (hmkV_inj.mp hpair.1)
          rw [Finset.sum_congr rfl hEach, Finset.sum_const, Finset.card_attach, smul_eq_mul, mul_comm]
        · intro τ₁ _ τ₂ _ hne
          simp only [Function.onFun, Finset.disjoint_left]
          intro E h1 h2
          rcases Finset.mem_image.mp h1 with ⟨e₁, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨e₂, _, hEq⟩
          dsimp only [mkE₂₃] at hEq
          have hpair := hPairRankEq (by decide : 2 ≠ 3)
            (by rw [hSimp_mkV, (Finset.mem_powersetCard.mp e₁.2).2]) (by rw [hSimp_mkV, (Finset.mem_filter.mp τ₁.2).2])
            (by rw [hSimp_mkV, (Finset.mem_powersetCard.mp e₂.2).2]) (by rw [hSimp_mkV, (Finset.mem_filter.mp τ₂.2).2]) hEq.symm
          exact hne (Subtype.ext (hmkV_inj.mp hpair.2))
      rw [hSurfEdges_eq, Finset.card_union_of_disjoint hD123, Finset.card_union_of_disjoint hD12_13,
          hC12, hC13, hC23, hS₂_card, hS₃_card]
      ring
    rw [hSurfVerts_eq, Finset.card_univ, Fintype.card_fin, hSurfEdges_card, hK_len, hND_eq]
    push_cast
    ring

  let flagFilterSet (E : Finset (Fin (fc1kND m))) :
      Finset (GridVert m × Finset (GridVert m) × Finset (GridVert m)) :=
    (((fc1kAllFlags m).attach.toList.filter
      (fun fl => decide (E ⊆ fc1kFlagTri m fl))).toFinset).image Subtype.val

  have hMult_eq_card : ∀ E : Finset (Fin (fc1kND m)),
      (K_all.filter (fun f => decide (E ⊆ f))).length = (flagFilterSet E).card := by
    intro E
    dsimp only [flagFilterSet]
    rw [Finset.card_image_of_injective _ Subtype.val_injective]
    have hnd : (((fc1kAllFlags m).attach.toList).filter
        (fun fl => decide (E ⊆ fc1kFlagTri m fl))).Nodup :=
      (Finset.nodup_toList _).filter _
    rw [List.toFinset_card_of_nodup hnd, hK_all_eq, List.filter_map, List.length_map]
    rfl

  have hMemFlagFilterSet : ∀ (E : Finset (Fin (fc1kND m)))
      (x : GridVert m × Finset (GridVert m) × Finset (GridVert m)),
      x ∈ flagFilterSet E ↔ ∃ hx : x ∈ fc1kAllFlags m, E ⊆ fc1kFlagTri m ⟨x, hx⟩ := by
    intro E x
    dsimp only [flagFilterSet]
    constructor
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨fl, hfl_mem, rfl⟩
      have hfl_filt := List.mem_toFinset.mp hfl_mem
      obtain ⟨_, hdec⟩ := List.mem_filter.mp hfl_filt
      exact ⟨fl.2, of_decide_eq_true hdec⟩
    · rintro ⟨hx, hsub⟩
      refine Finset.mem_image.mpr ⟨⟨x, hx⟩, List.mem_toFinset.mpr ?_, rfl⟩
      exact List.mem_filter.mpr ⟨Finset.mem_toList.mpr (Finset.mem_attach _ _), decide_eq_true hsub⟩

  have hMemFlagTri_rank1 : ∀ (u₀ : GridVert m) (fl : {x // x ∈ fc1kAllFlags m}),
      gVert u₀ ∈ fc1kFlagTri m fl ↔ fl.1.1 = u₀ := by
    intro u₀ fl
    obtain ⟨_, _, _, hc2, hc3⟩ := hFlagSimps fl
    rw [hMemFlagTri_by_card, hSimp_mkV]
    refine ⟨fun h => ?_, fun h => Or.inl (congrArg (fun u => ({u} : Finset (GridVert m))) h.symm)⟩
    rcases h with h | h | h
    · exact (Finset.singleton_injective h).symm
    · have hc := congrArg Finset.card h; rw [Finset.card_singleton, hc2] at hc; omega
    · have hc := congrArg Finset.card h; rw [Finset.card_singleton, hc3] at hc; omega

  have hMemFlagTri_rank2 : ∀ (e₀ : Finset (GridVert m)) (he₀ : e₀ ∈ fc1kSimplices m)
      (hc2 : e₀.card = 2) (fl : {x // x ∈ fc1kAllFlags m}),
      mkV e₀ he₀ ∈ fc1kFlagTri m fl ↔ fl.1.2.1 = e₀ := by
    intro e₀ he₀ hc2 fl
    obtain ⟨_, _, _, _, hc3⟩ := hFlagSimps fl
    rw [hMemFlagTri_by_card, hSimp_mkV]
    refine ⟨fun h => ?_, fun h => Or.inr (Or.inl h.symm)⟩
    rcases h with h | h | h
    · have hc := congrArg Finset.card h; rw [hc2, Finset.card_singleton] at hc; omega
    · exact h.symm
    · have hc := congrArg Finset.card h; rw [hc2, hc3] at hc; omega

  have hMemFlagTri_rank3 : ∀ (τ₀ : Finset (GridVert m)) (hτ₀ : τ₀ ∈ fc1kSimplices m)
      (hc3 : τ₀.card = 3) (fl : {x // x ∈ fc1kAllFlags m}),
      mkV τ₀ hτ₀ ∈ fc1kFlagTri m fl ↔ fl.1.2.2 = τ₀ := by
    intro τ₀ hτ₀ hc3 fl
    obtain ⟨_, _, _, hc2, _⟩ := hFlagSimps fl
    rw [hMemFlagTri_by_card, hSimp_mkV]
    refine ⟨fun h => ?_, fun h => Or.inr (Or.inr h.symm)⟩
    rcases h with h | h | h
    · have hc := congrArg Finset.card h; rw [hc3, Finset.card_singleton] at hc; omega
    · have hc := congrArg Finset.card h; rw [hc3, hc2] at hc; omega
    · exact h.symm

  have hE₁₂_mult : ∀ (e₀ : Finset (GridVert m)) (heS₂ : e₀ ∈ S₂) (u₀ : GridVert m),
      u₀ ∈ e₀ →
      let E : Finset (Fin (fc1kND m)) := {gVert u₀, mkV e₀ (Finset.mem_filter.mp heS₂).1}
      (IsFC1KPerimEdge0 m e₀ → (K_all.filter (fun f => decide (E ⊆ f))).length = 1) ∧
      (¬ IsFC1KPerimEdge0 m e₀ → (K_all.filter (fun f => decide (E ⊆ f))).length = 2) := by
    intro e₀ heS₂ u₀ hu₀ E
    obtain ⟨he_simp, hc2⟩ := Finset.mem_filter.mp heS₂
    have hSetEq : flagFilterSet E =
        (Finset.univ.filter (fun t : FC1KKuhnTriIdx m => e₀ ⊆ fc1kKuhnTri m t)).image
          (fun t => (u₀, e₀, fc1kKuhnTri m t)) := by
      ext x
      rw [hMemFlagFilterSet, Finset.mem_image]
      constructor
      · rintro ⟨hx, hsub⟩
        dsimp only [E] at hsub
        rw [Finset.insert_subset_iff, Finset.singleton_subset_iff,
            hMemFlagTri_rank1, hMemFlagTri_rank2 e₀ he_simp hc2] at hsub
        obtain ⟨_, _, t, he_sub, hτ⟩ := (hMemFlags x).mp hx
        refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, hsub.2 ▸ he_sub⟩, ?_⟩
        exact Prod.ext hsub.1.symm (Prod.ext hsub.2.symm hτ.symm)
      · rintro ⟨t, ht, rfl⟩
        have he_sub : e₀ ⊆ fc1kKuhnTri m t := (Finset.mem_filter.mp ht).2
        have hx : (u₀, e₀, fc1kKuhnTri m t) ∈ fc1kAllFlags m :=
          (hMemFlags _).mpr ⟨hu₀, hc2, t, he_sub, rfl⟩
        refine ⟨hx, ?_⟩
        dsimp only [E]
        rw [Finset.insert_subset_iff, Finset.singleton_subset_iff,
            hMemFlagTri_rank1, hMemFlagTri_rank2 e₀ he_simp hc2]
        exact ⟨rfl, rfl⟩
    have hCardEq : (K_all.filter (fun f => decide (E ⊆ f))).length =
        (Finset.univ.filter (fun t : FC1KKuhnTriIdx m => e₀ ⊆ fc1kKuhnTri m t)).card := by
      rw [hMult_eq_card, hSetEq, Finset.card_image_of_injective]
      intro t₁ t₂ hEq
      exact hInjTri (congrArg (fun p => p.2.2) hEq)
    rw [hCardEq]
    exact hKuhnMult e₀ heS₂

  have hE₁₃_mult : ∀ E ∈ E₁₃, (K_all.filter (fun f => decide (E ⊆ f))).length = 2 := by
    intro E hE
    rcases Finset.mem_biUnion.mp hE with ⟨τ, _, hu⟩
    rcases Finset.mem_image.mp hu with ⟨u₀, hu₀, rfl⟩
    obtain ⟨hτ_simp, hc3⟩ := Finset.mem_filter.mp τ.2
    obtain ⟨t₀, ht₀⟩ := hS₃_unpack τ.1 τ.2
    have hSetEq : flagFilterSet {gVert u₀, mkV τ.1 hτ_simp} =
        (τ.1.erase u₀).image (fun w => (u₀, {u₀, w}, τ.1)) := by
      ext x
      rw [hMemFlagFilterSet, Finset.mem_image]
      constructor
      · rintro ⟨hx, hsub⟩
        rw [Finset.insert_subset_iff, Finset.singleton_subset_iff,
            hMemFlagTri_rank1, hMemFlagTri_rank3 τ.1 hτ_simp hc3] at hsub
        obtain ⟨hu_x, he2_x, t, he_sub, hτ_x⟩ := (hMemFlags x).mp hx
        have hu₀_in_x : u₀ ∈ x.2.1 := by rw [← hsub.1]; exact hu_x
        have h_er1 : (x.2.1.erase u₀).card = 1 := by
          rw [Finset.card_erase_of_mem hu₀_in_x, he2_x]
        obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp h_er1
        have hw_mem : w ∈ x.2.1.erase u₀ := hw_eq ▸ Finset.mem_singleton_self w
        obtain ⟨hw_ne, hw_in_e⟩ := Finset.mem_erase.mp hw_mem
        have ht_eq_τ : fc1kKuhnTri m t = τ.1 := hτ_x.symm.trans hsub.2
        have hx21 : x.2.1 = {u₀, w} :=
          (Finset.insert_erase hu₀_in_x).symm.trans (congrArg (insert u₀) hw_eq)
        exact ⟨w, Finset.mem_erase.mpr ⟨hw_ne, ht_eq_τ ▸ he_sub hw_in_e⟩,
          Prod.ext hsub.1.symm (Prod.ext hx21.symm hsub.2.symm)⟩
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨hw_ne, hw_in⟩ := Finset.mem_erase.mp hw
        have he2 : ({u₀, w} : Finset (GridVert m)).card = 2 := Finset.card_pair hw_ne.symm
        have he_sub : ({u₀, w} : Finset (GridVert m)) ⊆ fc1kKuhnTri m t₀ := by
          rw [ht₀]; exact Finset.insert_subset_iff.mpr ⟨hu₀, Finset.singleton_subset_iff.mpr hw_in⟩
        have hx : (u₀, {u₀, w}, τ.1) ∈ fc1kAllFlags m :=
          (hMemFlags _).mpr ⟨Finset.mem_insert_self u₀ {w}, he2, t₀, he_sub, ht₀.symm⟩
        refine ⟨hx, ?_⟩
        rw [Finset.insert_subset_iff, Finset.singleton_subset_iff,
            hMemFlagTri_rank1, hMemFlagTri_rank3 τ.1 hτ_simp hc3]
        exact ⟨rfl, rfl⟩
    rw [hMult_eq_card, hSetEq, Finset.card_image_of_injective]
    · rw [Finset.card_erase_of_mem hu₀, hc3]
    · intro w₁ w₂ hEq
      exact hInsertPairInj u₀ (congrArg (fun p => p.2.1) hEq)

  have hE₂₃_mult : ∀ E ∈ E₂₃, (K_all.filter (fun f => decide (E ⊆ f))).length = 2 := by
    intro E hE
    rcases Finset.mem_biUnion.mp hE with ⟨τ, _, he⟩
    rcases Finset.mem_image.mp he with ⟨e₀, _, rfl⟩
    obtain ⟨hτ_simp, hc3⟩ := Finset.mem_filter.mp τ.2
    obtain ⟨t₀, ht₀⟩ := hS₃_unpack τ.1 τ.2
    obtain ⟨he_sub_τ, hc2⟩ := Finset.mem_powersetCard.mp e₀.2
    have he_simp : e₀.1 ∈ fc1kSimplices m :=
      (hMemSimp e₀.1).mpr ⟨Finset.card_pos.mp (by omega), t₀, by rw [ht₀]; exact he_sub_τ⟩
    have hSetEq : flagFilterSet (mkE₂₃ τ e₀) = e₀.1.image (fun u => (u, e₀.1, τ.1)) := by
      ext x
      rw [hMemFlagFilterSet, Finset.mem_image]
      dsimp only [mkE₂₃]
      constructor
      · rintro ⟨hx, hsub⟩
        rw [Finset.insert_subset_iff, Finset.singleton_subset_iff,
            hMemFlagTri_rank2 e₀.1 he_simp hc2, hMemFlagTri_rank3 τ.1 hτ_simp hc3] at hsub
        obtain ⟨hu_x, _, _, _, _⟩ := (hMemFlags x).mp hx
        exact ⟨x.1, hsub.1 ▸ hu_x, Prod.ext rfl (Prod.ext hsub.1.symm hsub.2.symm)⟩
      · rintro ⟨u, hu_e, rfl⟩
        have hx : (u, e₀.1, τ.1) ∈ fc1kAllFlags m :=
          (hMemFlags _).mpr ⟨hu_e, hc2, t₀, by rw [ht₀]; exact he_sub_τ, ht₀.symm⟩
        refine ⟨hx, ?_⟩
        rw [Finset.insert_subset_iff, Finset.singleton_subset_iff,
            hMemFlagTri_rank2 e₀.1 he_simp hc2, hMemFlagTri_rank3 τ.1 hτ_simp hc3]
        exact ⟨rfl, rfl⟩
    rw [hMult_eq_card, hSetEq,
        Finset.card_image_of_injective _ (fun u₁ u₂ h => congrArg Prod.fst h), hc2]

  have hMult : ∀ E ∈ surf2Edges (fc1kND m) K_all,
      (K_all.filter (fun f => decide (E ⊆ f))).length = 1 ∨
      (K_all.filter (fun f => decide (E ⊆ f))).length = 2 := by
    intro E hE
    rw [hSurfEdges_eq] at hE
    rcases Finset.mem_union.mp hE with h12_13 | h23
    · rcases Finset.mem_union.mp h12_13 with h12 | h13
      · rcases Finset.mem_biUnion.mp h12 with ⟨e₀, _, hu⟩
        rcases Finset.mem_image.mp hu with ⟨u₀, hu₀, rfl⟩
        by_cases hp : IsFC1KPerimEdge0 m e₀.1
        · exact Or.inl ((hE₁₂_mult e₀.1 e₀.2 u₀ hu₀).1 hp)
        · exact Or.inr ((hE₁₂_mult e₀.1 e₀.2 u₀ hu₀).2 hp)
      · exact Or.inr (hE₁₃_mult E h13)
    · exact Or.inr (hE₂₃_mult E h23)

  have hPerimIff : ∀ E : Finset (Fin (fc1kND m)),
      E ∈ surf2BdryEdges (fc1kND m) K_all ↔ IsFC1KPerimBdryEdge m E := by
    intro E
    simp only [surf2BdryEdges, Finset.mem_filter]
    constructor
    · rintro ⟨hE, hlen1⟩
      rw [hSurfEdges_eq] at hE
      rcases Finset.mem_union.mp hE with h12_13 | h23
      · rcases Finset.mem_union.mp h12_13 with h12 | h13
        · rcases Finset.mem_biUnion.mp h12 with ⟨e₀, _, hu⟩
          rcases Finset.mem_image.mp hu with ⟨u₀, hu₀, rfl⟩
          by_cases hp : IsFC1KPerimEdge0 m e₀.1
          · exact ⟨gVert u₀, mkV e₀.1 (Finset.mem_filter.mp e₀.2).1, u₀, e₀.1,
              hp, hu₀, hSimp_mkV _ _, hSimp_mkV _ _, rfl⟩
          · have h2 := (hE₁₂_mult e₀.1 e₀.2 u₀ hu₀).2 hp
            omega
        · have h2 := hE₁₃_mult E h13; omega
      · have h2 := hE₂₃_mult E h23; omega
    · rintro ⟨v_u, v_e, u, e, hp, hu_e, hSimp_u, hSimp_e, rfl⟩
      have heS₂ : e ∈ S₂ := hPerimEdge_in_S₂ e hp
      have he_simp : e ∈ fc1kSimplices m := (Finset.mem_filter.mp heS₂).1
      have hvu_eq : v_u = gVert u := by
        rw [← hmkV_simp v_u (hSimp_mem v_u)]; exact hmkV_inj.mpr hSimp_u
      have hve_eq : v_e = mkV e he_simp := by
        rw [← hmkV_simp v_e (hSimp_mem v_e)]; exact hmkV_inj.mpr hSimp_e
      rw [hvu_eq, hve_eq]
      have hInE12 : ({gVert u, mkV e he_simp} : Finset (Fin (fc1kND m))) ∈ E₁₂ :=
        Finset.mem_biUnion.mpr ⟨⟨e, heS₂⟩, Finset.mem_attach _ _,
          Finset.mem_image.mpr ⟨u, hu_e, rfl⟩⟩
      refine ⟨hSurfEdges_eq ▸ Finset.mem_union_left _ (Finset.mem_union_left _ hInE12),
        (hE₁₂_mult e heS₂ u hu_e).1 hp⟩

  
  let R_K (a b : Fin (fc1kND m)) : Prop := ∃ c ∈ K_all, a ∈ c ∧ b ∈ c

  have hSkelConn : IsSimpleGraphConn (surf2Verts (fc1kND m) K_all) K_all := by
    have hEdgeStep_K : ∀ (e : Finset (GridVert m)) (heS₂ : e ∈ S₂) (u : GridVert m),
        u ∈ e → R_K (gVert u) (mkV e (Finset.mem_filter.mp heS₂).1) := by
      intro e heS₂ u hu_e
      obtain ⟨he_simp, hc2⟩ := Finset.mem_filter.mp heS₂
      obtain ⟨_, t, he_sub⟩ := (hMemSimp e).mp he_simp
      have hfl : (u, e, fc1kKuhnTri m t) ∈ fc1kAllFlags m :=
        (hMemFlags _).mpr ⟨hu_e, hc2, t, he_sub, rfl⟩
      obtain ⟨h1, h2, h3, _, _⟩ := hFlagSimps ⟨(u, e, fc1kKuhnTri m t), hfl⟩
      refine ⟨fc1kFlagTri m ⟨(u, e, fc1kKuhnTri m t), hfl⟩, (hMemK_all _).mpr ⟨_, rfl⟩, ?_, ?_⟩
      · rw [hFlagTri_eq _ h1 h2 h3]; exact Finset.mem_insert_self _ _
      · rw [hFlagTri_eq _ h1 h2 h3]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    let u00 : GridVert m := (⟨0, Nat.zero_lt_succ (2 * m)⟩, ⟨0, Nat.zero_lt_succ (2 * m)⟩)
    refine ⟨⟨gVert u00, hSurfVerts_eq ▸ Finset.mem_univ _⟩, ?_⟩
    have hHoriz : ∀ (j : Fin (2 * m + 1)) (n : ℕ) (hn : n < 2 * m + 1),
        Relation.ReflTransGen R_K (gVert (⟨0, Nat.zero_lt_succ (2 * m)⟩, j)) (gVert (⟨n, hn⟩, j)) := by
      intro j n
      induction n with
      | zero => intro _; exact Relation.ReflTransGen.refl
      | succ k ih =>
        intro hk1
        have hk_lt : k < 2 * m := by omega
        let p : Fin (2 * m) × Fin (2 * m + 1) := (⟨k, hk_lt⟩, j)
        have heS₂ : edgeH p ∈ S₂ := (hEdgeH_props p).2.2.2
        have hs1 : R_K (gVert (⟨k, Nat.lt_succ_of_lt hk_lt⟩, j))
            (mkV (edgeH p) (Finset.mem_filter.mp heS₂).1) :=
          hEdgeStep_K (edgeH p) heS₂ _ (Finset.mem_insert_self _ _)
        rcases hEdgeStep_K (edgeH p) heS₂ (⟨k + 1, hk1⟩, j)
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) with ⟨c, hc, ha, hb⟩
        exact ((ih (Nat.lt_succ_of_lt hk_lt)).tail hs1).tail ⟨c, hc, hb, ha⟩
    have hVert0 : ∀ (n : ℕ) (hn : n < 2 * m + 1),
        Relation.ReflTransGen R_K (gVert u00) (gVert (⟨0, Nat.zero_lt_succ (2 * m)⟩, ⟨n, hn⟩)) := by
      intro n
      induction n with
      | zero => intro _; exact Relation.ReflTransGen.refl
      | succ k ih =>
        intro hk1
        have hk_lt : k < 2 * m := by omega
        let p : Fin (2 * m + 1) × Fin (2 * m) := (⟨0, Nat.zero_lt_succ (2 * m)⟩, ⟨k, hk_lt⟩)
        have heS₂ : edgeV p ∈ S₂ := (hEdgeV_props p).2.2.2
        have hs1 : R_K (gVert (⟨0, Nat.zero_lt_succ (2 * m)⟩, ⟨k, Nat.lt_succ_of_lt hk_lt⟩))
            (mkV (edgeV p) (Finset.mem_filter.mp heS₂).1) :=
          hEdgeStep_K (edgeV p) heS₂ _ (Finset.mem_insert_self _ _)
        rcases hEdgeStep_K (edgeV p) heS₂ (⟨0, Nat.zero_lt_succ (2 * m)⟩, ⟨k + 1, hk1⟩)
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) with ⟨c, hc, ha, hb⟩
        exact ((ih (Nat.lt_succ_of_lt hk_lt)).tail hs1).tail ⟨c, hc, hb, ha⟩
    have hTo00 : ∀ w ∈ surf2Verts (fc1kND m) K_all, Relation.ReflTransGen R_K (gVert u00) w := by
      intro w hw
      obtain ⟨f, hf, hwf⟩ := (Finset.mem_filter.mp hw).2
      obtain ⟨fl, rfl⟩ := (hMemK_all f).mp hf
      obtain ⟨h1, h2, h3, _, _⟩ := hFlagSimps fl
      have hg_in : gVert fl.1.1 ∈ fc1kFlagTri m fl := by
        rw [hFlagTri_eq fl h1 h2 h3]; exact Finset.mem_insert_self _ _
      have hstep : R_K (gVert fl.1.1) w := ⟨fc1kFlagTri m fl, hf, hg_in, hwf⟩
      have hpath_g : Relation.ReflTransGen R_K (gVert u00) (gVert fl.1.1) :=
        (hVert0 fl.1.1.2.val fl.1.1.2.isLt).trans (hHoriz fl.1.1.2 fl.1.1.1.val fl.1.1.1.isLt)
      exact hpath_g.tail hstep
    intro u hu v hv
    exact (hRTG_symm (fun a b ⟨c, hc, ha, hb⟩ => ⟨c, hc, hb, ha⟩) (hTo00 u hu)).trans (hTo00 v hv)

  
  
  
  let perimGrid (k : Fin (8 * m)) : GridVert m :=
    if hk1 : k.val < 2 * m then
      (⟨2 * m, Nat.lt_succ_self (2 * m)⟩, ⟨k.val, by omega⟩)
    else if hk2 : k.val < 4 * m then
      (⟨4 * m - k.val, by omega⟩, ⟨2 * m, Nat.lt_succ_self (2 * m)⟩)
    else if hk3 : k.val < 6 * m then
      (⟨0, Nat.zero_lt_succ (2 * m)⟩, ⟨6 * m - k.val, by omega⟩)
    else
      (⟨k.val - 6 * m, by have := k.isLt; omega⟩, ⟨0, Nat.zero_lt_succ (2 * m)⟩)

  have hInjPerimGrid : Function.Injective perimGrid := by
    intro k₁ k₂ hEq
    have hx : (perimGrid k₁).1.val = (perimGrid k₂).1.val := congrArg (fun p => p.1.val) hEq
    have hy : (perimGrid k₁).2.val = (perimGrid k₂).2.val := congrArg (fun p => p.2.val) hEq
    have hk1_lt := k₁.isLt; have hk2_lt := k₂.isLt
    dsimp only [perimGrid] at hx hy
    split_ifs at hx hy <;> (try dsimp only at hx hy) <;> exact Fin.ext (by omega)

  let kNext (k : Fin (8 * m)) : Fin (8 * m) :=
    ⟨(k.val + 1) % (8 * m), Nat.mod_lt _ (by omega)⟩
  let ePerim (k : Fin (8 * m)) : Finset (GridVert m) :=
    {perimGrid k, perimGrid (kNext k)}

  have hkNext_ne : ∀ k : Fin (8 * m), k ≠ kNext k := by
    intro k hEq
    have hv : k.val = (k.val + 1) % (8 * m) := congrArg Fin.val hEq
    have hk_lt := k.isLt
    by_cases hk_end : k.val + 1 = 8 * m
    · rw [hk_end, Nat.mod_self] at hv; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega

  have hEPerim_card2 : ∀ k : Fin (8 * m), (ePerim k).card = 2 :=
    fun k => Finset.card_pair (fun h => hkNext_ne k (hInjPerimGrid h))

  have hEPerim_iff : ∀ e : Finset (GridVert m),
      IsFC1KPerimEdge0 m e ↔ ∃ k : Fin (8 * m), e = ePerim k := by
    intro e
    rw [hPerimEdge_iff]
    constructor
    · rintro (⟨ix, rfl | rfl⟩ | ⟨iy, rfl | rfl⟩)
      · let k : Fin (8 * m) := ⟨6 * m + ix.val, by omega⟩
        refine ⟨k, ?_⟩
        have hp0 : perimGrid k = (⟨ix.val, Nat.lt_succ_of_lt ix.isLt⟩, ⟨0, Nat.zero_lt_succ (2 * m)⟩) := by
          apply hGV_ext <;> (dsimp only [perimGrid, k]; split_ifs <;> (try dsimp only) <;> omega)
        have hp1 : perimGrid (kNext k) =
            (⟨ix.val + 1, Nat.succ_lt_succ ix.isLt⟩, ⟨0, Nat.zero_lt_succ (2 * m)⟩) := by
          by_cases hend : ix.val + 1 = 2 * m
          · have hkn0 : (kNext k).val = 0 := by
              dsimp only [kNext, k]
              have h8 : 6 * m + ix.val + 1 = 8 * m := by omega
              rw [h8, Nat.mod_self]
            apply hGV_ext <;> (dsimp only [perimGrid]; split_ifs <;> (try dsimp only) <;> omega)
          · have hkn : (kNext k).val = 6 * m + ix.val + 1 := by
              dsimp only [kNext, k]; exact Nat.mod_eq_of_lt (by omega)
            apply hGV_ext <;> (dsimp only [perimGrid]; split_ifs <;> (try dsimp only) <;> omega)
        dsimp only [ePerim, edgeH]; rw [hp0, hp1]
      · let k : Fin (8 * m) := ⟨4 * m - 1 - ix.val, by omega⟩
        refine ⟨k, ?_⟩
        have hkn : (kNext k).val = 4 * m - ix.val := by
          dsimp only [kNext, k]
          have : 4 * m - 1 - ix.val + 1 = 4 * m - ix.val := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
        have hp0 : perimGrid k =
            (⟨ix.val + 1, Nat.succ_lt_succ ix.isLt⟩, ⟨2 * m, Nat.lt_succ_self (2 * m)⟩) := by
          apply hGV_ext <;> (dsimp only [perimGrid, k]; split_ifs <;> (try dsimp only) <;> omega)
        have hp1 : perimGrid (kNext k) =
            (⟨ix.val, Nat.lt_succ_of_lt ix.isLt⟩, ⟨2 * m, Nat.lt_succ_self (2 * m)⟩) := by
          apply hGV_ext <;> (dsimp only [perimGrid]; split_ifs <;> (try dsimp only) <;> omega)
        dsimp only [ePerim, edgeH]; rw [hp0, hp1, Finset.pair_comm]
      · let k : Fin (8 * m) := ⟨6 * m - 1 - iy.val, by omega⟩
        refine ⟨k, ?_⟩
        have hkn : (kNext k).val = 6 * m - iy.val := by
          dsimp only [kNext, k]
          have : 6 * m - 1 - iy.val + 1 = 6 * m - iy.val := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
        have hp0 : perimGrid k =
            (⟨0, Nat.zero_lt_succ (2 * m)⟩, ⟨iy.val + 1, Nat.succ_lt_succ iy.isLt⟩) := by
          apply hGV_ext <;> (dsimp only [perimGrid, k]; split_ifs <;> (try dsimp only) <;> omega)
        have hp1 : perimGrid (kNext k) =
            (⟨0, Nat.zero_lt_succ (2 * m)⟩, ⟨iy.val, Nat.lt_succ_of_lt iy.isLt⟩) := by
          apply hGV_ext <;> (dsimp only [perimGrid]; split_ifs <;> (try dsimp only) <;> omega)
        dsimp only [ePerim, edgeV]; rw [hp0, hp1, Finset.pair_comm]
      · let k : Fin (8 * m) := ⟨iy.val, by omega⟩
        refine ⟨k, ?_⟩
        have hkn : (kNext k).val = iy.val + 1 := by
          dsimp only [kNext, k]; exact Nat.mod_eq_of_lt (by omega)
        have hp0 : perimGrid k =
            (⟨2 * m, Nat.lt_succ_self (2 * m)⟩, ⟨iy.val, Nat.lt_succ_of_lt iy.isLt⟩) := by
          apply hGV_ext <;> (dsimp only [perimGrid, k]; split_ifs <;> (try dsimp only) <;> omega)
        have hp1 : perimGrid (kNext k) =
            (⟨2 * m, Nat.lt_succ_self (2 * m)⟩, ⟨iy.val + 1, Nat.succ_lt_succ iy.isLt⟩) := by
          apply hGV_ext <;> (dsimp only [perimGrid]; split_ifs <;> (try dsimp only) <;> omega)
        dsimp only [ePerim, edgeV]; rw [hp0, hp1]
    · rintro ⟨k, rfl⟩
      have hk_lt := k.isLt
      by_cases hk1 : k.val < 2 * m
      · right; refine ⟨⟨k.val, hk1⟩, Or.inr ?_⟩
        have hkn : (kNext k).val = k.val + 1 := Nat.mod_eq_of_lt (by omega)
        have hp0 : perimGrid k = (⟨2 * m, Nat.lt_succ_self (2 * m)⟩, ⟨k.val, by omega⟩) := by
          dsimp only [perimGrid]; rw [dif_pos hk1]
        have hp1 : perimGrid (kNext k) = (⟨2 * m, Nat.lt_succ_self (2 * m)⟩, ⟨k.val + 1, by omega⟩) := by
          apply hGV_ext <;> (dsimp only [perimGrid]; split_ifs <;> (try dsimp only) <;> omega)
        dsimp only [ePerim, edgeV]; rw [hp0, hp1]
      · by_cases hk2 : k.val < 4 * m
        · left; refine ⟨⟨4 * m - 1 - k.val, by omega⟩, Or.inr ?_⟩
          have hkn : (kNext k).val = k.val + 1 := Nat.mod_eq_of_lt (by omega)
          have hp0 : perimGrid k = (⟨4 * m - 1 - k.val + 1, by omega⟩, ⟨2 * m, Nat.lt_succ_self (2 * m)⟩) := by
            dsimp only [perimGrid]; rw [dif_neg hk1, dif_pos hk2]
            exact hGV_ext (by dsimp only; omega) rfl
          have hp1 : perimGrid (kNext k) = (⟨4 * m - 1 - k.val, by omega⟩, ⟨2 * m, Nat.lt_succ_self (2 * m)⟩) := by
            apply hGV_ext <;> (dsimp only [perimGrid]; split_ifs <;> (try dsimp only) <;> omega)
          dsimp only [ePerim, edgeH]; rw [hp0, hp1, Finset.pair_comm]
        · by_cases hk3 : k.val < 6 * m
          · right; refine ⟨⟨6 * m - 1 - k.val, by omega⟩, Or.inl ?_⟩
            have hkn : (kNext k).val = k.val + 1 := Nat.mod_eq_of_lt (by omega)
            have hp0 : perimGrid k = (⟨0, Nat.zero_lt_succ (2 * m)⟩, ⟨6 * m - 1 - k.val + 1, by omega⟩) := by
              dsimp only [perimGrid]; rw [dif_neg hk1, dif_neg hk2, dif_pos hk3]
              exact hGV_ext rfl (by dsimp only; omega)
            have hp1 : perimGrid (kNext k) = (⟨0, Nat.zero_lt_succ (2 * m)⟩, ⟨6 * m - 1 - k.val, by omega⟩) := by
              apply hGV_ext <;> (dsimp only [perimGrid]; split_ifs <;> (try dsimp only) <;> omega)
            dsimp only [ePerim, edgeV]; rw [hp0, hp1, Finset.pair_comm]
          · left; refine ⟨⟨k.val - 6 * m, by omega⟩, Or.inl ?_⟩
            have hp0 : perimGrid k = (⟨k.val - 6 * m, by omega⟩, ⟨0, Nat.zero_lt_succ (2 * m)⟩) := by
              dsimp only [perimGrid]; rw [dif_neg hk1, dif_neg hk2, dif_neg hk3]
            have hp1 : perimGrid (kNext k) = (⟨k.val - 6 * m + 1, by omega⟩, ⟨0, Nat.zero_lt_succ (2 * m)⟩) := by
              by_cases hend : k.val + 1 = 8 * m
              · have hkn0 : (kNext k).val = 0 := by dsimp only [kNext]; rw [hend, Nat.mod_self]
                apply hGV_ext <;> (dsimp only [perimGrid]; split_ifs <;> (try dsimp only) <;> omega)
              · have hkn : (kNext k).val = k.val + 1 := Nat.mod_eq_of_lt (by omega)
                apply hGV_ext <;> (dsimp only [perimGrid]; split_ifs <;> (try dsimp only) <;> omega)
            dsimp only [ePerim, edgeH]; rw [hp0, hp1]

  have hInjEPerim : Function.Injective ePerim := by
    intro k₁ k₂ hEq
    have hne1 : perimGrid k₁ ≠ perimGrid (kNext k₁) := fun h => hkNext_ne k₁ (hInjPerimGrid h)
    rcases hPairEq_iff hne1 hEq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact hInjPerimGrid h1
    · exfalso
      have hk1 := hInjPerimGrid h1
      have hk2 := hInjPerimGrid h2
      have hv1 : k₁.val = (k₂.val + 1) % (8 * m) := congrArg Fin.val hk1
      have hv2 : (k₁.val + 1) % (8 * m) = k₂.val := congrArg Fin.val hk2
      have hlt2 := k₂.isLt
      by_cases hc1 : k₂.val + 1 = 8 * m
      · rw [hc1, Nat.mod_self] at hv1
        rw [hv1, Nat.mod_eq_of_lt (by omega)] at hv2
        omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hv1
        by_cases hc2 : k₂.val + 2 = 8 * m
        · have : k₁.val + 1 = 8 * m := by omega
          rw [this, Nat.mod_self] at hv2; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hv2; omega

  have hEPerim_simp : ∀ k : Fin (8 * m), ePerim k ∈ fc1kSimplices m :=
    fun k => (Finset.mem_filter.mp (hPerimEdge_in_S₂ _ ((hEPerim_iff _).mpr ⟨k, rfl⟩))).1

  let perimSD (r : Fin (16 * m)) : Fin (fc1kND m) :=
    let k : Fin (8 * m) := ⟨r.val / 2, by have := r.isLt; omega⟩
    if r.val % 2 = 0 then gVert (perimGrid k)
    else mkV (ePerim k) (hEPerim_simp k)

  let rNext (r : Fin (16 * m)) : Fin (16 * m) :=
    ⟨(r.val + 1) % (16 * m), Nat.mod_lt _ (by omega)⟩
  let cycEdgeSD (r : Fin (16 * m)) : Finset (Fin (fc1kND m)) :=
    {perimSD r, perimSD (rNext r)}

  have hPerimSD_even : ∀ k : Fin (8 * m),
      perimSD ⟨2 * k.val, by omega⟩ = gVert (perimGrid k) := by
    intro k
    dsimp only [perimSD]
    have hmod : (2 * k.val) % 2 = 0 := by omega
    simp only [hmod, ↓reduceIte]
    have hk_eq : (⟨2 * k.val / 2, by omega⟩ : Fin (8 * m)) = k := Fin.ext (by dsimp only; omega)
    rw [hk_eq]

  have hPerimSD_odd : ∀ k : Fin (8 * m),
      perimSD ⟨2 * k.val + 1, by omega⟩ = mkV (ePerim k) (hEPerim_simp k) := by
    intro k
    dsimp only [perimSD]
    have hmod : ¬ ((2 * k.val + 1) % 2 = 0) := by omega
    simp only [hmod, ↓reduceIte]
    have hk_eq : (⟨(2 * k.val + 1) / 2, by omega⟩ : Fin (8 * m)) = k := Fin.ext (by dsimp only; omega)
    exact hmkV_inj.mpr (congrArg ePerim hk_eq)

  have hInjPerimSD : Function.Injective perimSD := by
    intro r₁ r₂ hEq
    let k₁ : Fin (8 * m) := ⟨r₁.val / 2, by have := r₁.isLt; omega⟩
    let k₂ : Fin (8 * m) := ⟨r₂.val / 2, by have := r₂.isLt; omega⟩
    by_cases he1 : r₁.val % 2 = 0 <;> by_cases he2 : r₂.val % 2 = 0
    · have hr1 : r₁ = ⟨2 * k₁.val, by omega⟩ := Fin.ext (by dsimp only [k₁]; omega)
      have hr2 : r₂ = ⟨2 * k₂.val, by omega⟩ := Fin.ext (by dsimp only [k₂]; omega)
      rw [hr1, hr2, hPerimSD_even, hPerimSD_even] at hEq
      have hk : k₁.val = k₂.val :=
        congrArg Fin.val (hInjPerimGrid (Finset.singleton_injective (hmkV_inj.mp hEq)))
      dsimp only [k₁, k₂] at hk
      exact Fin.ext (by omega)
    · exfalso
      have hr1 : r₁ = ⟨2 * k₁.val, by omega⟩ := Fin.ext (by dsimp only [k₁]; omega)
      have hr2 : r₂ = ⟨2 * k₂.val + 1, by omega⟩ := Fin.ext (by dsimp only [k₂]; omega)
      rw [hr1, hr2, hPerimSD_even, hPerimSD_odd] at hEq
      have hc := congrArg (fun v => (fc1kSimpOf m v).card) hEq
      rw [hSimp_mkV, hSimp_mkV, Finset.card_singleton, hEPerim_card2] at hc; omega
    · exfalso
      have hr1 : r₁ = ⟨2 * k₁.val + 1, by omega⟩ := Fin.ext (by dsimp only [k₁]; omega)
      have hr2 : r₂ = ⟨2 * k₂.val, by omega⟩ := Fin.ext (by dsimp only [k₂]; omega)
      rw [hr1, hr2, hPerimSD_odd, hPerimSD_even] at hEq
      have hc := congrArg (fun v => (fc1kSimpOf m v).card) hEq
      rw [hSimp_mkV, hSimp_mkV, hEPerim_card2, Finset.card_singleton] at hc; omega
    · have hr1 : r₁ = ⟨2 * k₁.val + 1, by omega⟩ := Fin.ext (by dsimp only [k₁]; omega)
      have hr2 : r₂ = ⟨2 * k₂.val + 1, by omega⟩ := Fin.ext (by dsimp only [k₂]; omega)
      rw [hr1, hr2, hPerimSD_odd, hPerimSD_odd] at hEq
      have hk : k₁.val = k₂.val := congrArg Fin.val (hInjEPerim (hmkV_inj.mp hEq))
      dsimp only [k₁, k₂] at hk
      exact Fin.ext (by omega)

  have hrNext_even : ∀ k : Fin (8 * m),
      rNext ⟨2 * k.val, by omega⟩ = ⟨2 * k.val + 1, by omega⟩ :=
    fun k => Fin.ext (by dsimp only [rNext]; exact Nat.mod_eq_of_lt (by omega))

  have hrNext_odd : ∀ k : Fin (8 * m),
      rNext ⟨2 * k.val + 1, by omega⟩ = ⟨2 * (kNext k).val, by omega⟩ := by
    intro k
    apply Fin.ext
    dsimp only [rNext, kNext]
    have hk_lt := k.isLt
    by_cases hend : k.val + 1 = 8 * m
    · have h16 : 2 * k.val + 1 + 1 = 16 * m := by omega
      rw [h16, hend, Nat.mod_self, Nat.mod_self]
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

  have hBdryEdges_cyc_iff : ∀ E : Finset (Fin (fc1kND m)),
      E ∈ surf2BdryEdges (fc1kND m) K_all ↔ ∃ r : Fin (16 * m), E = cycEdgeSD r := by
    intro E
    rw [hPerimIff]
    constructor
    · rintro ⟨v_u, v_e, u, e, hp, hu_e, hSimp_u, hSimp_e, rfl⟩
      obtain ⟨k, rfl⟩ := (hEPerim_iff e).mp hp
      have hvu_eq : v_u = gVert u := by
        rw [← hmkV_simp v_u (hSimp_mem v_u)]; exact hmkV_inj.mpr hSimp_u
      have hve_eq : v_e = mkV (ePerim k) (hEPerim_simp k) := by
        rw [← hmkV_simp v_e (hSimp_mem v_e)]; exact hmkV_inj.mpr hSimp_e
      rw [hvu_eq, hve_eq]
      rcases Finset.mem_insert.mp hu_e with rfl | hu_next
      · refine ⟨⟨2 * k.val, by omega⟩, ?_⟩
        dsimp only [cycEdgeSD]
        rw [hrNext_even, hPerimSD_even, hPerimSD_odd]
      · have hu_eq : u = perimGrid (kNext k) := Finset.mem_singleton.mp hu_next
        rw [hu_eq]
        refine ⟨⟨2 * k.val + 1, by omega⟩, ?_⟩
        dsimp only [cycEdgeSD]
        rw [hrNext_odd, hPerimSD_odd, hPerimSD_even, Finset.pair_comm]
    · rintro ⟨r, rfl⟩
      let k : Fin (8 * m) := ⟨r.val / 2, by have := r.isLt; omega⟩
      by_cases hev : r.val % 2 = 0
      · have hr : r = ⟨2 * k.val, by omega⟩ := Fin.ext (by dsimp only [k]; omega)
        rw [hr]; dsimp only [cycEdgeSD]
        rw [hrNext_even, hPerimSD_even, hPerimSD_odd]
        exact ⟨_, _, perimGrid k, ePerim k, (hEPerim_iff _).mpr ⟨k, rfl⟩,
          Finset.mem_insert_self _ _, hSimp_mkV _ _, hSimp_mkV _ _, rfl⟩
      · have hr : r = ⟨2 * k.val + 1, by omega⟩ := Fin.ext (by dsimp only [k]; omega)
        rw [hr]; dsimp only [cycEdgeSD]
        rw [hrNext_odd, hPerimSD_odd, hPerimSD_even]
        exact ⟨_, _, perimGrid (kNext k), ePerim k, (hEPerim_iff _).mpr ⟨k, rfl⟩,
          Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
          hSimp_mkV _ _, hSimp_mkV _ _, Finset.pair_comm _ _⟩

  have hBdryNe : (surf2BdryEdges (fc1kND m) K_all).Nonempty :=
    ⟨cycEdgeSD ⟨0, by omega⟩, (hBdryEdges_cyc_iff _).mpr ⟨⟨0, by omega⟩, rfl⟩⟩

  have hMemBdryVert_iff : ∀ v : Fin (fc1kND m),
      (∃ e ∈ surf2BdryEdges (fc1kND m) K_all, v ∈ e) ↔ ∃ r : Fin (16 * m), v = perimSD r := by
    intro v
    constructor
    · rintro ⟨e, he, hv_e⟩
      obtain ⟨r, rfl⟩ := (hBdryEdges_cyc_iff e).mp he
      rcases Finset.mem_insert.mp hv_e with rfl | hv2
      · exact ⟨r, rfl⟩
      · exact ⟨rNext r, Finset.mem_singleton.mp hv2⟩
    · rintro ⟨r, rfl⟩
      exact ⟨cycEdgeSD r, (hBdryEdges_cyc_iff _).mpr ⟨r, rfl⟩, Finset.mem_insert_self _ _⟩

  have hBdryConn : ∀ u : Fin (fc1kND m), (∃ e ∈ surf2BdryEdges (fc1kND m) K_all, u ∈ e) →
      ∀ v : Fin (fc1kND m), (∃ e ∈ surf2BdryEdges (fc1kND m) K_all, v ∈ e) →
        Relation.ReflTransGen
          (fun a b => ∃ e ∈ surf2BdryEdges (fc1kND m) K_all, a ∈ e ∧ b ∈ e) u v := by
    let R_B (a b : Fin (fc1kND m)) : Prop :=
      ∃ e ∈ surf2BdryEdges (fc1kND m) K_all, a ∈ e ∧ b ∈ e
    have hWalk0 : ∀ (n : ℕ) (hn : n < 16 * m),
        Relation.ReflTransGen R_B (perimSD ⟨0, by omega⟩) (perimSD ⟨n, hn⟩) := by
      intro n
      induction n with
      | zero => intro _; exact Relation.ReflTransGen.refl
      | succ q ih =>
        intro hq1
        have hq : q < 16 * m := by omega
        have hrn : rNext ⟨q, hq⟩ = ⟨q + 1, hq1⟩ :=
          Fin.ext (by dsimp only [rNext]; exact Nat.mod_eq_of_lt hq1)
        have hstep : R_B (perimSD ⟨q, hq⟩) (perimSD ⟨q + 1, hq1⟩) := by
          refine ⟨cycEdgeSD ⟨q, hq⟩, (hBdryEdges_cyc_iff _).mpr ⟨⟨q, hq⟩, rfl⟩,
            Finset.mem_insert_self _ _, ?_⟩
          dsimp only [cycEdgeSD]
          rw [hrn]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        exact (ih hq).tail hstep
    intro u hu v hv
    obtain ⟨r₁, rfl⟩ := (hMemBdryVert_iff u).mp hu
    obtain ⟨r₂, rfl⟩ := (hMemBdryVert_iff v).mp hv
    exact (hRTG_symm (fun a b ⟨e, he, ha, hb⟩ => ⟨e, he, hb, ha⟩) (hWalk0 r₁.val r₁.isLt)).trans
      (hWalk0 r₂.val r₂.isLt)

  have hrNext_ne : ∀ r : Fin (16 * m), r ≠ rNext r := by
    intro r hEq
    have hv : r.val = (r.val + 1) % (16 * m) := congrArg Fin.val hEq
    have hr_lt := r.isLt
    by_cases hend : r.val + 1 = 16 * m
    · rw [hend, Nat.mod_self] at hv; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega

  have hLkDegs : ∀ v ∈ surf2Verts (fc1kND m) K_all,
      let lkEdges := (K_all.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      ((∃ e ∈ surf2BdryEdges (fc1kND m) K_all, v ∈ e) →
        (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
        ∀ u ∈ lkVerts,
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
      ((¬ ∃ e ∈ surf2BdryEdges (fc1kND m) K_all, v ∈ e) →
        ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) := by
    intro v _ lkEdges lkVerts
    have hLkVerts_iff : ∀ u : Fin (fc1kND m),
        u ∈ lkVerts ↔ ({v, u} : Finset (Fin (fc1kND m))) ∈ surf2Edges (fc1kND m) K_all := by
      intro u
      simp only [lkVerts, lkEdges, surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_map, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨_, ⟨f, ⟨hf, hvf⟩, rfl⟩, hus⟩
        obtain ⟨huf, hunv⟩ := Finset.mem_sdiff.mp hus
        have hv_ne_u : v ≠ u := fun h => hunv (Finset.mem_singleton.mpr h.symm)
        exact ⟨Finset.card_pair hv_ne_u, f, hf,
          Finset.insert_subset_iff.mpr ⟨hvf, Finset.singleton_subset_iff.mpr huf⟩⟩
      · rintro ⟨hc2, f, hf, hsub⟩
        have hv_ne_u : v ≠ u := fun h => by subst h; simp at hc2
        obtain ⟨hvf, huf⟩ := Finset.insert_subset_iff.mp hsub
        exact ⟨f \ {v}, ⟨f, ⟨hf, hvf⟩, rfl⟩, Finset.mem_sdiff.mpr
          ⟨Finset.singleton_subset_iff.mp huf, fun h => hv_ne_u (Finset.mem_singleton.mp h).symm⟩⟩
    have hLkDeg_eq : ∀ u ∈ lkVerts,
        (lkEdges.filter (fun s => decide (u ∈ s))).length =
          (K_all.filter (fun f => decide (({v, u} : Finset (Fin (fc1kND m))) ⊆ f))).length := by
      intro u hu
      have hc2 : ({v, u} : Finset (Fin (fc1kND m))).card = 2 :=
        (Finset.mem_filter.mp ((hLkVerts_iff u).mp hu)).2.1
      have hv_ne_u : v ≠ u := fun h => by subst h; simp at hc2
      dsimp only [lkEdges]
      rw [List.filter_map, List.length_map, List.filter_filter]
      refine congrArg List.length (List.filter_congr fun f _ => ?_)
      apply Bool.eq_iff_iff.mpr
      simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq,
        Finset.mem_sdiff, Finset.mem_singleton, Finset.insert_subset_iff,
        Finset.singleton_subset_iff]
      exact ⟨fun ⟨⟨huf, _⟩, hvf⟩ => ⟨hvf, huf⟩,
        fun ⟨hvf, huf⟩ => ⟨⟨huf, hv_ne_u.symm⟩, hvf⟩⟩
    refine ⟨?_, ?_⟩
    · intro hvB
      refine ⟨?_, fun u hu => by rw [hLkDeg_eq u hu]; exact hMult _ ((hLkVerts_iff u).mp hu)⟩
      obtain ⟨r, rfl⟩ := (hMemBdryVert_iff v).mp hvB
      let rPrev : Fin (16 * m) :=
        if r.val = 0 then ⟨16 * m - 1, by omega⟩ else ⟨r.val - 1, by omega⟩
      have hrNext_prev : rNext rPrev = r := by
        apply Fin.ext; dsimp only [rNext, rPrev]
        have hr_lt := r.isLt
        by_cases hr0 : r.val = 0
        · simp only [hr0, ↓reduceIte]
          have h16 : 16 * m - 1 + 1 = 16 * m := by omega
          rw [h16, Nat.mod_self]
        · simp only [hr0, ↓reduceIte]
          have hsub : r.val - 1 + 1 = r.val := by omega
          rw [hsub, Nat.mod_eq_of_lt hr_lt]
      have hPrev_ne_Next : rPrev ≠ rNext r := by
        intro hEq
        have hv_eq : rPrev.val = (r.val + 1) % (16 * m) := congrArg Fin.val hEq
        have hr_lt := r.isLt
        dsimp only [rPrev] at hv_eq
        by_cases hr0 : r.val = 0
        · simp only [hr0, ↓reduceIte, zero_add, Nat.mod_eq_of_lt (by omega : 1 < 16 * m)] at hv_eq
          omega
        · simp only [hr0, ↓reduceIte] at hv_eq
          by_cases hend : r.val + 1 = 16 * m
          · rw [hend, Nat.mod_self] at hv_eq; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hv_eq; omega
      have huPrev_ne_Next : perimSD rPrev ≠ perimSD (rNext r) :=
        fun h => hPrev_ne_Next (hInjPerimSD h)
      have hFilterEq : lkVerts.filter
          (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1) =
          {perimSD rPrev, perimSD (rNext r)} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        have hIffBdry : (u ∈ lkVerts ∧ (lkEdges.filter (fun s => decide (u ∈ s))).length = 1) ↔
            ({perimSD r, u} : Finset (Fin (fc1kND m))) ∈ surf2BdryEdges (fc1kND m) K_all := by
          simp only [surf2BdryEdges, Finset.mem_filter]
          exact ⟨fun ⟨hu, h1⟩ => ⟨(hLkVerts_iff u).mp hu, (hLkDeg_eq u hu).symm.trans h1⟩,
            fun ⟨he, h1⟩ => by
              have hu := (hLkVerts_iff u).mpr he
              exact ⟨hu, (hLkDeg_eq u hu).trans h1⟩⟩
        rw [hIffBdry, hBdryEdges_cyc_iff]
        constructor
        · rintro ⟨q, hEq⟩
          have hne_q : perimSD q ≠ perimSD (rNext q) := fun h => hrNext_ne q (hInjPerimSD h)
          rcases hPairEq_iff hne_q hEq.symm with ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩
          · rw [hInjPerimSD hq1] at hq2; exact Or.inr hq2.symm
          · have hr_eq : rNext q = r := hInjPerimSD hq2
            have hq_prev : q = rPrev := by
              apply Fin.ext
              have hv_q : (q.val + 1) % (16 * m) = r.val := congrArg Fin.val hr_eq
              have hq_lt := q.isLt
              dsimp only [rPrev]
              by_cases hend : q.val + 1 = 16 * m
              · rw [hend, Nat.mod_self] at hv_q
                simp only [hv_q.symm, ↓reduceIte]; omega
              · rw [Nat.mod_eq_of_lt (by omega)] at hv_q
                have hr_ne0 : r.val ≠ 0 := by omega
                simp only [hr_ne0, ↓reduceIte]; omega
            rw [hq_prev] at hq1; exact Or.inl hq1.symm
        · rintro (rfl | rfl)
          · refine ⟨rPrev, ?_⟩
            dsimp only [cycEdgeSD]; rw [hrNext_prev, Finset.pair_comm]
          · exact ⟨r, rfl⟩
      rw [hFilterEq, Finset.card_pair huPrev_ne_Next]
    · intro hnvB u hu
      rw [hLkDeg_eq u hu]
      have he : ({v, u} : Finset (Fin (fc1kND m))) ∈ surf2Edges (fc1kND m) K_all :=
        (hLkVerts_iff u).mp hu
      rcases hMult _ he with h1 | h2
      · exfalso
        exact hnvB ⟨{v, u}, Finset.mem_filter.mpr ⟨he, h1⟩, Finset.mem_insert_self _ _⟩
      · exact h2

  
  
  
  have hLkConn : ∀ v ∈ surf2Verts (fc1kND m) K_all,
      let lkEdges := (K_all.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      IsSimpleGraphConn lkVerts lkEdges := by
    intro v _ lkEdges lkVerts
    let R_lk (a b : Fin (fc1kND m)) : Prop := ∃ s ∈ lkEdges, a ∈ s ∧ b ∈ s
    have hR_lk_symm : ∀ a b, R_lk a b → R_lk b a := fun a b ⟨s, hs, ha, hb⟩ => ⟨s, hs, hb, ha⟩
    have hFlagLk : ∀ (fl : {x // x ∈ fc1kAllFlags m}) {a b : Fin (fc1kND m)},
        v ∈ fc1kFlagTri m fl →
        a ∈ fc1kFlagTri m fl → b ∈ fc1kFlagTri m fl →
        a ≠ v → b ≠ v →
        a ∈ lkVerts ∧ b ∈ lkVerts ∧ R_lk a b := by
      intro fl a b hv_f ha_f hb_f hav hbv
      have hf : fc1kFlagTri m fl ∈ K_all := (hMemK_all _).mpr ⟨fl, rfl⟩
      have hs : fc1kFlagTri m fl \ {v} ∈ lkEdges :=
        List.mem_map.mpr ⟨fc1kFlagTri m fl, List.mem_filter.mpr ⟨hf, decide_eq_true hv_f⟩, rfl⟩
      have ha_s : a ∈ fc1kFlagTri m fl \ {v} :=
        Finset.mem_sdiff.mpr ⟨ha_f, fun h => hav (Finset.mem_singleton.mp h)⟩
      have hb_s : b ∈ fc1kFlagTri m fl \ {v} :=
        Finset.mem_sdiff.mpr ⟨hb_f, fun h => hbv (Finset.mem_singleton.mp h)⟩
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ a, _, hs, ha_s⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ b, _, hs, hb_s⟩,
        ⟨_, hs, ha_s, hb_s⟩⟩
    have hUnpackLk : ∀ w ∈ lkVerts,
        ∃ fl : {x // x ∈ fc1kAllFlags m},
          v ∈ fc1kFlagTri m fl ∧ w ∈ fc1kFlagTri m fl ∧ w ≠ v := by
      intro w hw
      obtain ⟨s, hs, hws⟩ := (Finset.mem_filter.mp hw).2
      obtain ⟨f, hf_filt, rfl⟩ := List.mem_map.mp hs
      obtain ⟨hf, hvf_dec⟩ := List.mem_filter.mp hf_filt
      obtain ⟨fl, rfl⟩ := (hMemK_all f).mp hf
      obtain ⟨hwf, hwnv⟩ := Finset.mem_sdiff.mp hws
      exact ⟨fl, of_decide_eq_true hvf_dec, hwf, fun h => hwnv (Finset.mem_singleton.mpr h)⟩

    let σ := fc1kSimpOf m v
    have hσ_mem : σ ∈ fc1kSimplices m := hSimp_mem v
    obtain ⟨hσ_ne, t₀, hσ_sub⟩ := (hMemSimp σ).mp hσ_mem
    rcases hSimpCardBounds σ hσ_mem with hc1 | hc2 | hc3
    · 
      obtain ⟨u₀, hu₀_eq⟩ := Finset.card_eq_one.mp hc1
      have hv_eq : v = gVert u₀ := by
        rw [← hmkV_simp v hσ_mem]; exact hmkV_inj.mpr hu₀_eq
      have hStep1 : ∀ (t : FC1KKuhnTriIdx m) (q : GridVert m)
          (hu₀_t : u₀ ∈ fc1kKuhnTri m t) (hq_t : q ∈ fc1kKuhnTri m t) (hq_ne : q ≠ u₀)
          (he_s : ({u₀, q} : Finset (GridVert m)) ∈ fc1kSimplices m)
          (hτ_s : fc1kKuhnTri m t ∈ fc1kSimplices m),
          mkV {u₀, q} he_s ∈ lkVerts ∧
          mkV (fc1kKuhnTri m t) hτ_s ∈ lkVerts ∧
          R_lk (mkV {u₀, q} he_s) (mkV (fc1kKuhnTri m t) hτ_s) := by
        intro t q hu₀_t hq_t hq_ne he_s hτ_s
        have he2 : ({u₀, q} : Finset (GridVert m)).card = 2 := Finset.card_pair hq_ne.symm
        have he_sub : ({u₀, q} : Finset (GridVert m)) ⊆ fc1kKuhnTri m t :=
          Finset.insert_subset_iff.mpr ⟨hu₀_t, Finset.singleton_subset_iff.mpr hq_t⟩
        have hfl : (u₀, {u₀, q}, fc1kKuhnTri m t) ∈ fc1kAllFlags m :=
          (hMemFlags _).mpr ⟨Finset.mem_insert_self _ _, he2, t, he_sub, rfl⟩
        refine hFlagLk ⟨(u₀, {u₀, q}, fc1kKuhnTri m t), hfl⟩ ?_ ?_ ?_ ?_ ?_
        · rw [hv_eq, hFlagTri_eq _ (hSingMem u₀) he_s hτ_s]; exact Finset.mem_insert_self _ _
        · rw [hFlagTri_eq _ (hSingMem u₀) he_s hτ_s]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · rw [hFlagTri_eq _ (hSingMem u₀) he_s hτ_s]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        · intro h; rw [hv_eq] at h
          have hc := congrArg (fun x => (fc1kSimpOf m x).card) h
          rw [hSimp_mkV, hSimp_mkV, he2, Finset.card_singleton] at hc; omega
        · intro h; rw [hv_eq] at h
          have hc := congrArg (fun x => (fc1kSimpOf m x).card) h
          rw [hSimp_mkV, hSimp_mkV, hTriCard3 t, Finset.card_singleton] at hc; omega
      have hBridge : ∀ (t : FC1KKuhnTriIdx m) (q₁ q₂ : GridVert m)
          (hu₀_t : u₀ ∈ fc1kKuhnTri m t) (hq₁_t : q₁ ∈ fc1kKuhnTri m t) (hq₂_t : q₂ ∈ fc1kKuhnTri m t)
          (hne₁ : q₁ ≠ u₀) (hne₂ : q₂ ≠ u₀)
          (he₁ : ({u₀, q₁} : Finset (GridVert m)) ∈ fc1kSimplices m)
          (he₂ : ({u₀, q₂} : Finset (GridVert m)) ∈ fc1kSimplices m),
          Relation.ReflTransGen R_lk (mkV {u₀, q₁} he₁) (mkV {u₀, q₂} he₂) := by
        intro t q₁ q₂ hu₀_t hq₁_t hq₂_t hne₁ hne₂ he₁ he₂
        have hτ_s : fc1kKuhnTri m t ∈ fc1kSimplices m :=
          (hMemSimp _).mpr ⟨⟨u₀, hu₀_t⟩, t, Finset.Subset.rfl⟩
        have hs1 := (hStep1 t q₁ hu₀_t hq₁_t hne₁ he₁ hτ_s).2.2
        have hs2 := (hStep1 t q₂ hu₀_t hq₂_t hne₂ he₂ hτ_s).2.2
        exact (Relation.ReflTransGen.single hs1).tail (hR_lk_symm _ _ hs2)
      have hPairSimp : ∀ (t : FC1KKuhnTriIdx m) (q : GridVert m),
          u₀ ∈ fc1kKuhnTri m t → q ∈ fc1kKuhnTri m t →
          ({u₀, q} : Finset (GridVert m)) ∈ fc1kSimplices m :=
        fun t q hu hq => (hMemSimp _).mpr ⟨⟨u₀, Finset.mem_insert_self _ _⟩, t,
          Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr hq⟩⟩

      suffices hExHub : ∃ hub ∈ lkVerts,
          ∀ (t : FC1KKuhnTriIdx m) (q : GridVert m)
            (hu₀_t : u₀ ∈ fc1kKuhnTri m t) (hq_t : q ∈ fc1kKuhnTri m t) (hq_ne : q ≠ u₀),
            Relation.ReflTransGen R_lk hub (mkV {u₀, q} (hPairSimp t q hu₀_t hq_t)) by
        obtain ⟨hub, hhub_mem, hToQ⟩ := hExHub
        have hToW : ∀ w ∈ lkVerts, Relation.ReflTransGen R_lk hub w := by
          intro w hw
          obtain ⟨fl, hv_fl, hw_fl, hwnv⟩ := hUnpackLk w hw
          obtain ⟨h1, h2, h3, _, _⟩ := hFlagSimps fl
          obtain ⟨hu_fl, he2_fl, t, he_sub_fl, hτ_fl⟩ := (hMemFlags fl.1).mp fl.2
          have hfl1 : fl.1.1 = u₀ := (hMemFlagTri_rank1 u₀ fl).mp (hv_eq ▸ hv_fl)
          rw [hFlagTri_eq fl h1 h2 h3, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hw_fl
          rcases hw_fl with rfl | rfl | rfl
          · exact absurd (hv_eq ▸ hmkV_inj.mpr (congrArg (fun x => ({x} : Finset (GridVert m))) hfl1)) hwnv
          · have hu₀_in_e : u₀ ∈ fl.1.2.1 := hfl1 ▸ hu_fl
            have her1 : (fl.1.2.1.erase u₀).card = 1 := by
              rw [Finset.card_erase_of_mem hu₀_in_e, he2_fl]
            obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp her1
            obtain ⟨hq_ne, hq_in_e⟩ := Finset.mem_erase.mp (hq_eq ▸ Finset.mem_singleton_self q)
            have he_pair : fl.1.2.1 = {u₀, q} := by
              rw [← Finset.insert_erase hu₀_in_e, hq_eq]
            have hmk_eq : mkV fl.1.2.1 h2 =
                mkV {u₀, q} (hPairSimp t q (he_sub_fl hu₀_in_e) (he_sub_fl hq_in_e)) :=
              hmkV_inj.mpr he_pair
            rw [hmk_eq]
            exact hToQ t q (he_sub_fl hu₀_in_e) (he_sub_fl hq_in_e) hq_ne
          · have hu₀_t : u₀ ∈ fc1kKuhnTri m t := he_sub_fl (hfl1 ▸ hu_fl)
            have her2 : 0 < ((fc1kKuhnTri m t).erase u₀).card := by
              rw [Finset.card_erase_of_mem hu₀_t, hTriCard3 t]; decide
            obtain ⟨q, hq_er⟩ := Finset.card_pos.mp her2
            obtain ⟨hq_ne, hq_t⟩ := Finset.mem_erase.mp hq_er
            have hτ_s : fc1kKuhnTri m t ∈ fc1kSimplices m := hτ_fl ▸ h3
            have hs_last := (hStep1 t q hu₀_t hq_t hq_ne (hPairSimp t q hu₀_t hq_t) hτ_s).2.2
            have hmk_τ : mkV fl.1.2.2 h3 = mkV (fc1kKuhnTri m t) hτ_s := hmkV_inj.mpr hτ_fl
            rw [hmk_τ]
            exact (hToQ t q hu₀_t hq_t hq_ne).tail hs_last
        exact ⟨⟨hub, hhub_mem⟩, fun a ha b hb =>
          (hRTG_symm hR_lk_symm (hToW a ha)).trans (hToW b hb)⟩

      
      let i := u₀.1
      let j := u₀.2
      have h6Cases : ∀ (t : FC1KKuhnTriIdx m) (q : GridVert m),
          u₀ ∈ fc1kKuhnTri m t → q ∈ fc1kKuhnTri m t → q ≠ u₀ →
          (i.val < 2 * m ∧ q.1.val = i.val + 1 ∧ q.2.val = j.val) ∨
          (i.val < 2 * m ∧ j.val < 2 * m ∧ q.1.val = i.val + 1 ∧ q.2.val = j.val + 1) ∨
          (j.val < 2 * m ∧ q.1.val = i.val ∧ q.2.val = j.val + 1) ∨
          (0 < j.val ∧ q.1.val = i.val ∧ q.2.val + 1 = j.val) ∨
          (0 < i.val ∧ 0 < j.val ∧ q.1.val + 1 = i.val ∧ q.2.val + 1 = j.val) ∨
          (0 < i.val ∧ q.1.val + 1 = i.val ∧ q.2.val = j.val) := by
        intro t q hu₀_t hq_t hq_ne
        have htx := t.1.1.isLt; have hty := t.1.2.isLt
        have hneq : ¬ (q.1.val = i.val ∧ q.2.val = j.val) := fun ⟨h1, h2⟩ => hq_ne (hGV_ext h1 h2)
        dsimp only [i, j] at hneq ⊢
        by_cases hb : t.2.val = 0
        · rw [hMemKuhn_zero t u₀ hb] at hu₀_t; rw [hMemKuhn_zero t q hb] at hq_t; omega
        · rw [hMemKuhn_ne t u₀ hb] at hu₀_t; rw [hMemKuhn_ne t q hb] at hq_t; omega

      by_cases hi : i.val < 2 * m
      · 
        let qE : GridVert m := (⟨i.val + 1, Nat.succ_lt_succ hi⟩, j)
        have hqE_ne : qE ≠ u₀ := by simp only [ne_eq, hGV_iff, qE, i, j]; omega
        have hqE_hub : ∃ heE : ({u₀, qE} : Finset (GridVert m)) ∈ fc1kSimplices m,
            mkV {u₀, qE} heE ∈ lkVerts := by
          by_cases hj : j.val < 2 * m
          · let tE : FC1KKuhnTriIdx m := ((⟨i.val, hi⟩, ⟨j.val, hj⟩), ⟨0, by decide⟩)
            have hu_in : u₀ ∈ fc1kKuhnTri m tE := by
              rw [hMemKuhn0]; dsimp only [i, j]; omega
            have hq_in : qE ∈ fc1kKuhnTri m tE := by
              rw [hMemKuhn0]; dsimp only [qE, i, j]; omega
            exact ⟨hPairSimp tE qE hu_in hq_in,
              (hStep1 tE qE hu_in hq_in hqE_ne (hPairSimp tE qE hu_in hq_in)
                ((hMemSimp _).mpr ⟨⟨u₀, hu_in⟩, tE, Finset.Subset.rfl⟩)).1⟩
          · have hj_eq : j.val = 2 * m := by have := j.isLt; omega
            let tE : FC1KKuhnTriIdx m := ((⟨i.val, hi⟩, ⟨2 * m - 1, by omega⟩), ⟨1, by decide⟩)
            have hu_in : u₀ ∈ fc1kKuhnTri m tE := by
              rw [hMemKuhn1]; dsimp only [i, j] at hj_eq ⊢; omega
            have hq_in : qE ∈ fc1kKuhnTri m tE := by
              rw [hMemKuhn1]; dsimp only [qE, i, j] at hj_eq ⊢; omega
            exact ⟨hPairSimp tE qE hu_in hq_in,
              (hStep1 tE qE hu_in hq_in hqE_ne (hPairSimp tE qE hu_in hq_in)
                ((hMemSimp _).mpr ⟨⟨u₀, hu_in⟩, tE, Finset.Subset.rfl⟩)).1⟩
        obtain ⟨heE, hhub_mem⟩ := hqE_hub
        refine ⟨mkV {u₀, qE} heE, hhub_mem, ?_⟩
        have hReachNE : ∀ (hj : j.val < 2 * m),
            let qNE : GridVert m := (⟨i.val + 1, Nat.succ_lt_succ hi⟩, ⟨j.val + 1, Nat.succ_lt_succ hj⟩)
            ∀ (heNE : ({u₀, qNE} : Finset (GridVert m)) ∈ fc1kSimplices m),
            Relation.ReflTransGen R_lk (mkV {u₀, qE} heE) (mkV {u₀, qNE} heNE) := by
          intro hj qNE heNE
          let t0 : FC1KKuhnTriIdx m := ((⟨i.val, hi⟩, ⟨j.val, hj⟩), ⟨0, by decide⟩)
          refine hBridge t0 qE qNE ?_ ?_ ?_ hqE_ne ?_ heE heNE
          · rw [hMemKuhn0]; dsimp only [i, j]; omega
          · rw [hMemKuhn0]; dsimp only [qE, i, j]; omega
          · rw [hMemKuhn0]; dsimp only [qNE, i, j]; omega
          · simp only [ne_eq, hGV_iff, qNE, i, j]; omega
        have hReachN : ∀ (hj : j.val < 2 * m),
            let qN : GridVert m := (i, ⟨j.val + 1, Nat.succ_lt_succ hj⟩)
            ∀ (heN : ({u₀, qN} : Finset (GridVert m)) ∈ fc1kSimplices m),
            Relation.ReflTransGen R_lk (mkV {u₀, qE} heE) (mkV {u₀, qN} heN) := by
          intro hj qN heN
          let qNE : GridVert m := (⟨i.val + 1, Nat.succ_lt_succ hi⟩, ⟨j.val + 1, Nat.succ_lt_succ hj⟩)
          let t1 : FC1KKuhnTriIdx m := ((⟨i.val, hi⟩, ⟨j.val, hj⟩), ⟨1, by decide⟩)
          have hu1 : u₀ ∈ fc1kKuhnTri m t1 := by
            rw [hMemKuhn1]; dsimp only [i, j]; omega
          have hqNE1 : qNE ∈ fc1kKuhnTri m t1 := by
            rw [hMemKuhn1]; dsimp only [qNE, i, j]; omega
          have hqN1 : qN ∈ fc1kKuhnTri m t1 := by
            rw [hMemKuhn1]; dsimp only [qN, i, j]; omega
          have heNE := hPairSimp t1 qNE hu1 hqNE1
          exact (hReachNE hj heNE).trans (hBridge t1 qNE qN hu1 hqNE1 hqN1
            (by simp only [ne_eq, hGV_iff, qNE, i, j]; omega)
            (by simp only [ne_eq, hGV_iff, qN, i, j]; omega) heNE heN)
        have hReachS : ∀ (hj0 : 0 < j.val),
            let qS : GridVert m := (i, ⟨j.val - 1, by have := j.isLt; omega⟩)
            ∀ (heS : ({u₀, qS} : Finset (GridVert m)) ∈ fc1kSimplices m),
            Relation.ReflTransGen R_lk (mkV {u₀, qE} heE) (mkV {u₀, qS} heS) := by
          intro hj0 qS heS
          let t1 : FC1KKuhnTriIdx m := ((⟨i.val, hi⟩, ⟨j.val - 1, by have := j.isLt; omega⟩), ⟨1, by decide⟩)
          refine hBridge t1 qE qS ?_ ?_ ?_ hqE_ne ?_ heE heS
          · rw [hMemKuhn1]; dsimp only [i, j] at hj0 ⊢; omega
          · rw [hMemKuhn1]; dsimp only [qE, i, j] at hj0 ⊢; omega
          · rw [hMemKuhn1]; dsimp only [qS, i, j] at hj0 ⊢; omega
          · simp only [ne_eq, hGV_iff, qS, i, j]; omega
        have hReachSW : ∀ (hi0 : 0 < i.val) (hj0 : 0 < j.val),
            let qSW : GridVert m := (⟨i.val - 1, by omega⟩, ⟨j.val - 1, by have := j.isLt; omega⟩)
            ∀ (heSW : ({u₀, qSW} : Finset (GridVert m)) ∈ fc1kSimplices m),
            Relation.ReflTransGen R_lk (mkV {u₀, qE} heE) (mkV {u₀, qSW} heSW) := by
          intro hi0 hj0 qSW heSW
          let qS : GridVert m := (i, ⟨j.val - 1, by have := j.isLt; omega⟩)
          let t0 : FC1KKuhnTriIdx m :=
            ((⟨i.val - 1, by omega⟩, ⟨j.val - 1, by have := j.isLt; omega⟩), ⟨0, by decide⟩)
          have hu0 : u₀ ∈ fc1kKuhnTri m t0 := by
            rw [hMemKuhn0]; dsimp only [i, j] at hi0 hj0 ⊢; omega
          have hqS0 : qS ∈ fc1kKuhnTri m t0 := by
            rw [hMemKuhn0]; dsimp only [qS, i, j] at hi0 hj0 ⊢; omega
          have hqSW0 : qSW ∈ fc1kKuhnTri m t0 := by
            rw [hMemKuhn0]; dsimp only [qSW, i, j] at hi0 hj0 ⊢; omega
          have heS := hPairSimp t0 qS hu0 hqS0
          exact (hReachS hj0 heS).trans (hBridge t0 qS qSW hu0 hqS0 hqSW0
            (by simp only [ne_eq, hGV_iff, qS, i, j]; omega)
            (by simp only [ne_eq, hGV_iff, qSW, i, j]; omega) heS heSW)

        intro t q hu₀_t hq_t hq_ne
        rcases h6Cases t q hu₀_t hq_t hq_ne with
          ⟨_, hqx, hqy⟩ | ⟨_, hj, hqx, hqy⟩ | ⟨hj, hqx, hqy⟩ |
          ⟨hj0, hqx, hqy⟩ | ⟨hi0, hj0, hqx, hqy⟩ | ⟨hi0, hqx, hqy⟩
        · have hq_eq : q = qE := hGV_ext hqx hqy
          have hmk : mkV {u₀, q} (hPairSimp t q hu₀_t hq_t) = mkV {u₀, qE} heE :=
            hmkV_inj.mpr (by rw [hq_eq])
          rw [hmk]
        · let qNE : GridVert m := (⟨i.val + 1, Nat.succ_lt_succ hi⟩, ⟨j.val + 1, Nat.succ_lt_succ hj⟩)
          have hq_eq : q = qNE := hGV_ext hqx hqy
          have heNE : ({u₀, qNE} : Finset (GridVert m)) ∈ fc1kSimplices m :=
            hq_eq ▸ hPairSimp t q hu₀_t hq_t
          have hmk : mkV {u₀, q} (hPairSimp t q hu₀_t hq_t) = mkV {u₀, qNE} heNE :=
            hmkV_inj.mpr (by rw [hq_eq])
          rw [hmk]; exact hReachNE hj heNE
        · let qN : GridVert m := (i, ⟨j.val + 1, Nat.succ_lt_succ hj⟩)
          have hq_eq : q = qN := hGV_ext hqx hqy
          have heN : ({u₀, qN} : Finset (GridVert m)) ∈ fc1kSimplices m :=
            hq_eq ▸ hPairSimp t q hu₀_t hq_t
          have hmk : mkV {u₀, q} (hPairSimp t q hu₀_t hq_t) = mkV {u₀, qN} heN :=
            hmkV_inj.mpr (by rw [hq_eq])
          rw [hmk]; exact hReachN hj heN
        · let qS : GridVert m := (i, ⟨j.val - 1, by have := j.isLt; omega⟩)
          have hq_eq : q = qS := hGV_ext hqx (by dsimp only [qS]; omega)
          have heS : ({u₀, qS} : Finset (GridVert m)) ∈ fc1kSimplices m :=
            hq_eq ▸ hPairSimp t q hu₀_t hq_t
          have hmk : mkV {u₀, q} (hPairSimp t q hu₀_t hq_t) = mkV {u₀, qS} heS :=
            hmkV_inj.mpr (by rw [hq_eq])
          rw [hmk]; exact hReachS hj0 heS
        · let qSW : GridVert m := (⟨i.val - 1, by omega⟩, ⟨j.val - 1, by have := j.isLt; omega⟩)
          have hq_eq : q = qSW := hGV_ext (by dsimp only [qSW]; omega) (by dsimp only [qSW]; omega)
          have heSW : ({u₀, qSW} : Finset (GridVert m)) ∈ fc1kSimplices m :=
            hq_eq ▸ hPairSimp t q hu₀_t hq_t
          have hmk : mkV {u₀, q} (hPairSimp t q hu₀_t hq_t) = mkV {u₀, qSW} heSW :=
            hmkV_inj.mpr (by rw [hq_eq])
          rw [hmk]; exact hReachSW hi0 hj0 heSW
        · let qW : GridVert m := (⟨i.val - 1, by omega⟩, j)
          have hq_eq : q = qW := hGV_ext (by dsimp only [qW]; omega) hqy
          have heW : ({u₀, qW} : Finset (GridVert m)) ∈ fc1kSimplices m :=
            hq_eq ▸ hPairSimp t q hu₀_t hq_t
          have hmk : mkV {u₀, q} (hPairSimp t q hu₀_t hq_t) = mkV {u₀, qW} heW :=
            hmkV_inj.mpr (by rw [hq_eq])
          rw [hmk]
          by_cases hj : j.val < 2 * m
          · let qN : GridVert m := (i, ⟨j.val + 1, Nat.succ_lt_succ hj⟩)
            let t0 : FC1KKuhnTriIdx m := ((⟨i.val - 1, by omega⟩, ⟨j.val, hj⟩), ⟨0, by decide⟩)
            have hu0 : u₀ ∈ fc1kKuhnTri m t0 := by
              rw [hMemKuhn0]; dsimp only [i, j] at hi0 ⊢; omega
            have hqN0 : qN ∈ fc1kKuhnTri m t0 := by
              rw [hMemKuhn0]; dsimp only [qN, i, j] at hi0 ⊢; omega
            have hqW0 : qW ∈ fc1kKuhnTri m t0 := by
              rw [hMemKuhn0]; dsimp only [qW, i, j] at hi0 ⊢; omega
            have heN := hPairSimp t0 qN hu0 hqN0
            exact (hReachN hj heN).trans (hBridge t0 qN qW hu0 hqN0 hqW0
              (by simp only [ne_eq, hGV_iff, qN, i, j]; omega)
              (by simp only [ne_eq, hGV_iff, qW, i, j]; omega) heN heW)
          · have hj_eq : j.val = 2 * m := by have := j.isLt; omega
            have hj0 : 0 < j.val := by omega
            let qSW : GridVert m := (⟨i.val - 1, by omega⟩, ⟨j.val - 1, by have := j.isLt; omega⟩)
            let t1 : FC1KKuhnTriIdx m :=
              ((⟨i.val - 1, by omega⟩, ⟨j.val - 1, by have := j.isLt; omega⟩), ⟨1, by decide⟩)
            have hu1 : u₀ ∈ fc1kKuhnTri m t1 := by
              rw [hMemKuhn1]; dsimp only [i, j] at hi0 hj0 ⊢; omega
            have hqSW1 : qSW ∈ fc1kKuhnTri m t1 := by
              rw [hMemKuhn1]; dsimp only [qSW, i, j] at hi0 hj0 ⊢; omega
            have hqW1 : qW ∈ fc1kKuhnTri m t1 := by
              rw [hMemKuhn1]; dsimp only [qW, i, j] at hi0 hj0 ⊢; omega
            have heSW := hPairSimp t1 qSW hu1 hqSW1
            exact (hReachSW hi0 hj0 heSW).trans (hBridge t1 qSW qW hu1 hqSW1 hqW1
              (by simp only [ne_eq, hGV_iff, qSW, i, j]; omega)
              (by simp only [ne_eq, hGV_iff, qW, i, j]; omega) heSW heW)

      · 
        have hi_eq : i.val = 2 * m := by have := i.isLt; omega
        let qW : GridVert m := (⟨2 * m - 1, by omega⟩, j)
        have hqW_ne : qW ≠ u₀ := by simp only [ne_eq, hGV_iff, qW, j]; omega
        have hqW_hub : ∃ heW : ({u₀, qW} : Finset (GridVert m)) ∈ fc1kSimplices m,
            mkV {u₀, qW} heW ∈ lkVerts := by
          by_cases hj : j.val < 2 * m
          · let tW : FC1KKuhnTriIdx m := ((⟨2 * m - 1, by omega⟩, ⟨j.val, hj⟩), ⟨0, by decide⟩)
            have hu_in : u₀ ∈ fc1kKuhnTri m tW := by
              rw [hMemKuhn0]; dsimp only [i, j] at hi_eq ⊢; omega
            have hq_in : qW ∈ fc1kKuhnTri m tW := by
              rw [hMemKuhn0]; dsimp only [qW, i, j] at hi_eq ⊢; omega
            exact ⟨hPairSimp tW qW hu_in hq_in,
              (hStep1 tW qW hu_in hq_in hqW_ne (hPairSimp tW qW hu_in hq_in)
                ((hMemSimp _).mpr ⟨⟨u₀, hu_in⟩, tW, Finset.Subset.rfl⟩)).1⟩
          · have hj_eq : j.val = 2 * m := by have := j.isLt; omega
            let tW : FC1KKuhnTriIdx m := ((⟨2 * m - 1, by omega⟩, ⟨2 * m - 1, by omega⟩), ⟨1, by decide⟩)
            have hu_in : u₀ ∈ fc1kKuhnTri m tW := by
              rw [hMemKuhn1]; dsimp only [i, j] at hi_eq hj_eq ⊢; omega
            have hq_in : qW ∈ fc1kKuhnTri m tW := by
              rw [hMemKuhn1]; dsimp only [qW, i, j] at hi_eq hj_eq ⊢; omega
            exact ⟨hPairSimp tW qW hu_in hq_in,
              (hStep1 tW qW hu_in hq_in hqW_ne (hPairSimp tW qW hu_in hq_in)
                ((hMemSimp _).mpr ⟨⟨u₀, hu_in⟩, tW, Finset.Subset.rfl⟩)).1⟩
        obtain ⟨heW, hhub_mem⟩ := hqW_hub
        refine ⟨mkV {u₀, qW} heW, hhub_mem, ?_⟩
        have hReachSW2 : ∀ (hj0 : 0 < j.val),
            let qSW : GridVert m := (⟨2 * m - 1, by omega⟩, ⟨j.val - 1, by have := j.isLt; omega⟩)
            ∀ (heSW : ({u₀, qSW} : Finset (GridVert m)) ∈ fc1kSimplices m),
            Relation.ReflTransGen R_lk (mkV {u₀, qW} heW) (mkV {u₀, qSW} heSW) := by
          intro hj0 qSW heSW
          let t1 : FC1KKuhnTriIdx m :=
            ((⟨2 * m - 1, by omega⟩, ⟨j.val - 1, by have := j.isLt; omega⟩), ⟨1, by decide⟩)
          refine hBridge t1 qW qSW ?_ ?_ ?_ hqW_ne ?_ heW heSW
          · rw [hMemKuhn1]; dsimp only [i, j] at hi_eq hj0 ⊢; omega
          · rw [hMemKuhn1]; dsimp only [qW, i, j] at hi_eq hj0 ⊢; omega
          · rw [hMemKuhn1]; dsimp only [qSW, i, j] at hi_eq hj0 ⊢; omega
          · simp only [ne_eq, hGV_iff, qSW, j]; omega

        intro t q hu₀_t hq_t hq_ne
        rcases h6Cases t q hu₀_t hq_t hq_ne with
          ⟨hi_lt, _, _⟩ | ⟨hi_lt, _, _, _⟩ | ⟨hj, hqx, hqy⟩ |
          ⟨hj0, hqx, hqy⟩ | ⟨_, hj0, hqx, hqy⟩ | ⟨_, hqx, hqy⟩
        · exact absurd hi_lt hi
        · exact absurd hi_lt hi
        · let qN : GridVert m := (i, ⟨j.val + 1, Nat.succ_lt_succ hj⟩)
          have hq_eq : q = qN := hGV_ext hqx hqy
          have heN : ({u₀, qN} : Finset (GridVert m)) ∈ fc1kSimplices m :=
            hq_eq ▸ hPairSimp t q hu₀_t hq_t
          have hmk : mkV {u₀, q} (hPairSimp t q hu₀_t hq_t) = mkV {u₀, qN} heN :=
            hmkV_inj.mpr (by rw [hq_eq])
          rw [hmk]
          let t0 : FC1KKuhnTriIdx m := ((⟨2 * m - 1, by omega⟩, ⟨j.val, hj⟩), ⟨0, by decide⟩)
          refine hBridge t0 qW qN ?_ ?_ ?_ hqW_ne ?_ heW heN
          · rw [hMemKuhn0]; dsimp only [i, j] at hi_eq ⊢; omega
          · rw [hMemKuhn0]; dsimp only [qW, i, j] at hi_eq ⊢; omega
          · rw [hMemKuhn0]; dsimp only [qN, i, j] at hi_eq ⊢; omega
          · simp only [ne_eq, hGV_iff, qN, i, j]; omega
        · let qS : GridVert m := (i, ⟨j.val - 1, by have := j.isLt; omega⟩)
          have hq_eq : q = qS := hGV_ext hqx (by dsimp only [qS]; omega)
          have heS : ({u₀, qS} : Finset (GridVert m)) ∈ fc1kSimplices m :=
            hq_eq ▸ hPairSimp t q hu₀_t hq_t
          have hmk : mkV {u₀, q} (hPairSimp t q hu₀_t hq_t) = mkV {u₀, qS} heS :=
            hmkV_inj.mpr (by rw [hq_eq])
          rw [hmk]
          let qSW : GridVert m := (⟨2 * m - 1, by omega⟩, ⟨j.val - 1, by have := j.isLt; omega⟩)
          let t0 : FC1KKuhnTriIdx m :=
            ((⟨2 * m - 1, by omega⟩, ⟨j.val - 1, by have := j.isLt; omega⟩), ⟨0, by decide⟩)
          have hu0 : u₀ ∈ fc1kKuhnTri m t0 := by
            rw [hMemKuhn0]; dsimp only [i, j] at hi_eq hj0 ⊢; omega
          have hqSW0 : qSW ∈ fc1kKuhnTri m t0 := by
            rw [hMemKuhn0]; dsimp only [qSW, i, j] at hi_eq hj0 ⊢; omega
          have hqS0 : qS ∈ fc1kKuhnTri m t0 := by
            rw [hMemKuhn0]; dsimp only [qS, i, j] at hi_eq hj0 ⊢; omega
          have heSW := hPairSimp t0 qSW hu0 hqSW0
          exact (hReachSW2 hj0 heSW).trans (hBridge t0 qSW qS hu0 hqSW0 hqS0
            (by simp only [ne_eq, hGV_iff, qSW, j]; omega)
            (by simp only [ne_eq, hGV_iff, qS, i, j]; omega) heSW heS)
        · let qSW : GridVert m := (⟨2 * m - 1, by omega⟩, ⟨j.val - 1, by have := j.isLt; omega⟩)
          have hq_eq : q = qSW := hGV_ext (by dsimp only [qSW]; omega) (by dsimp only [qSW]; omega)
          have heSW : ({u₀, qSW} : Finset (GridVert m)) ∈ fc1kSimplices m :=
            hq_eq ▸ hPairSimp t q hu₀_t hq_t
          have hmk : mkV {u₀, q} (hPairSimp t q hu₀_t hq_t) = mkV {u₀, qSW} heSW :=
            hmkV_inj.mpr (by rw [hq_eq])
          rw [hmk]; exact hReachSW2 hj0 heSW
        · have hq_eq : q = qW := hGV_ext (by dsimp only [qW]; omega) hqy
          have hmk : mkV {u₀, q} (hPairSimp t q hu₀_t hq_t) = mkV {u₀, qW} heW :=
            hmkV_inj.mpr (by rw [hq_eq])
          rw [hmk]

    · 
      obtain ⟨u₀, u₁, hu_ne, hσ_pair⟩ := Finset.card_eq_two.mp hc2
      have hv_eq : v = mkV σ hσ_mem := (hmkV_simp v hσ_mem).symm
      have hStep2 : ∀ (u : GridVert m) (t : FC1KKuhnTriIdx m)
          (hu_in : u ∈ σ) (ht_sub : σ ⊆ fc1kKuhnTri m t)
          (hτ_s : fc1kKuhnTri m t ∈ fc1kSimplices m),
          gVert u ∈ lkVerts ∧
          mkV (fc1kKuhnTri m t) hτ_s ∈ lkVerts ∧
          R_lk (gVert u) (mkV (fc1kKuhnTri m t) hτ_s) := by
        intro u t hu_in ht_sub hτ_s
        have hfl : (u, σ, fc1kKuhnTri m t) ∈ fc1kAllFlags m :=
          (hMemFlags _).mpr ⟨hu_in, hc2, t, ht_sub, rfl⟩
        refine hFlagLk ⟨(u, σ, fc1kKuhnTri m t), hfl⟩ ?_ ?_ ?_ ?_ ?_
        · rw [hv_eq, hFlagTri_eq _ (hSingMem u) hσ_mem hτ_s]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · rw [hFlagTri_eq _ (hSingMem u) hσ_mem hτ_s]; exact Finset.mem_insert_self _ _
        · rw [hFlagTri_eq _ (hSingMem u) hσ_mem hτ_s]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        · intro h; rw [hv_eq] at h
          have hc := congrArg (fun x => (fc1kSimpOf m x).card) h
          rw [hSimp_mkV, hSimp_mkV, Finset.card_singleton, hc2] at hc; omega
        · intro h; rw [hv_eq] at h
          have hc := congrArg (fun x => (fc1kSimpOf m x).card) h
          rw [hSimp_mkV, hSimp_mkV, hTriCard3 t, hc2] at hc; omega
      have hu₀_in : u₀ ∈ σ := hσ_pair ▸ Finset.mem_insert_self u₀ {u₁}
      have hu₁_in : u₁ ∈ σ := hσ_pair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₁)
      have hτ₀_s : fc1kKuhnTri m t₀ ∈ fc1kSimplices m :=
        (hMemSimp _).mpr ⟨⟨u₀, hσ_sub hu₀_in⟩, t₀, Finset.Subset.rfl⟩
      obtain ⟨hhub_mem, _, hs_u0_t0⟩ := hStep2 u₀ t₀ hu₀_in hσ_sub hτ₀_s
      have hs_u1_t0 := (hStep2 u₁ t₀ hu₁_in hσ_sub hτ₀_s).2.2
      have hPath_u1 : Relation.ReflTransGen R_lk (gVert u₀) (gVert u₁) :=
        (Relation.ReflTransGen.single hs_u0_t0).tail (hR_lk_symm _ _ hs_u1_t0)
      have hToW : ∀ w ∈ lkVerts, Relation.ReflTransGen R_lk (gVert u₀) w := by
        intro w hw
        obtain ⟨fl, hv_fl, hw_fl, hwnv⟩ := hUnpackLk w hw
        obtain ⟨h1, h2, h3, _, _⟩ := hFlagSimps fl
        obtain ⟨hu_fl, _, t, he_sub_fl, hτ_fl⟩ := (hMemFlags fl.1).mp fl.2
        have hfl21 : fl.1.2.1 = σ := (hMemFlagTri_rank2 σ hσ_mem hc2 fl).mp (hv_eq ▸ hv_fl)
        rw [hFlagTri_eq fl h1 h2 h3, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hw_fl
        rcases hw_fl with rfl | rfl | rfl
        · have hu_mem : fl.1.1 ∈ ({u₀, u₁} : Finset (GridVert m)) := hσ_pair ▸ hfl21 ▸ hu_fl
          rcases Finset.mem_insert.mp hu_mem with rfl | hu_eq1
          · exact Relation.ReflTransGen.refl
          · rw [show mkV {fl.1.1} h1 = gVert u₁ from
              hmkV_inj.mpr (congrArg singleton (Finset.mem_singleton.mp hu_eq1))]
            exact hPath_u1
        · exact absurd (hv_eq ▸ hmkV_inj.mpr hfl21) hwnv
        · have hτ_s : fc1kKuhnTri m t ∈ fc1kSimplices m := hτ_fl ▸ h3
          have hmk_τ : mkV fl.1.2.2 h3 = mkV (fc1kKuhnTri m t) hτ_s := hmkV_inj.mpr hτ_fl
          rw [hmk_τ]
          exact Relation.ReflTransGen.single (hStep2 u₀ t hu₀_in (hfl21 ▸ he_sub_fl) hτ_s).2.2
      exact ⟨⟨gVert u₀, hhub_mem⟩, fun a ha b hb =>
        (hRTG_symm hR_lk_symm (hToW a ha)).trans (hToW b hb)⟩

    · 
      have hσ_eq_t0 : σ = fc1kKuhnTri m t₀ :=
        Finset.eq_of_subset_of_card_le hσ_sub (by rw [hTriCard3 t₀, hc3])
      obtain ⟨u₀, u₁, u₂, h01, h02, h12, hσ_3⟩ := Finset.card_eq_three.mp hc3
      have hv_eq : v = mkV σ hσ_mem := (hmkV_simp v hσ_mem).symm
      have hStep3 : ∀ (u : GridVert m) (e : Finset (GridVert m))
          (hu_e : u ∈ e) (he2 : e.card = 2) (he_sub : e ⊆ σ)
          (he_s : e ∈ fc1kSimplices m),
          gVert u ∈ lkVerts ∧ mkV e he_s ∈ lkVerts ∧ R_lk (gVert u) (mkV e he_s) := by
        intro u e hu_e he2 he_sub he_s
        have hfl : (u, e, σ) ∈ fc1kAllFlags m :=
          (hMemFlags _).mpr ⟨hu_e, he2, t₀, hσ_eq_t0 ▸ he_sub, hσ_eq_t0⟩
        refine hFlagLk ⟨(u, e, σ), hfl⟩ ?_ ?_ ?_ ?_ ?_
        · rw [hv_eq, hFlagTri_eq _ (hSingMem u) he_s hσ_mem]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        · rw [hFlagTri_eq _ (hSingMem u) he_s hσ_mem]; exact Finset.mem_insert_self _ _
        · rw [hFlagTri_eq _ (hSingMem u) he_s hσ_mem]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · intro h; rw [hv_eq] at h
          have hc := congrArg (fun x => (fc1kSimpOf m x).card) h
          rw [hSimp_mkV, hSimp_mkV, Finset.card_singleton, hc3] at hc; omega
        · intro h; rw [hv_eq] at h
          have hc := congrArg (fun x => (fc1kSimpOf m x).card) h
          rw [hSimp_mkV, hSimp_mkV, he2, hc3] at hc; omega
      have hSub01 : ({u₀, u₁} : Finset (GridVert m)) ⊆ σ := by
        rw [hσ_3]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl <;> simp
      have hSub02 : ({u₀, u₂} : Finset (GridVert m)) ⊆ σ := by
        rw [hσ_3]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl <;> simp
      have hSub12 : ({u₁, u₂} : Finset (GridVert m)) ⊆ σ := by
        rw [hσ_3]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl <;> simp
      have he01 : ({u₀, u₁} : Finset (GridVert m)) ∈ fc1kSimplices m :=
        (hMemSimp _).mpr ⟨⟨u₀, Finset.mem_insert_self _ _⟩, t₀, hSub01.trans hσ_sub⟩
      have he02 : ({u₀, u₂} : Finset (GridVert m)) ∈ fc1kSimplices m :=
        (hMemSimp _).mpr ⟨⟨u₀, Finset.mem_insert_self _ _⟩, t₀, hSub02.trans hσ_sub⟩
      have he12 : ({u₁, u₂} : Finset (GridVert m)) ∈ fc1kSimplices m :=
        (hMemSimp _).mpr ⟨⟨u₁, Finset.mem_insert_self _ _⟩, t₀, hSub12.trans hσ_sub⟩
      obtain ⟨hhub_mem, _, hs_0_01⟩ := hStep3 u₀ {u₀, u₁} (Finset.mem_insert_self _ _) (Finset.card_pair h01) hSub01 he01
      have hs_1_01 := (hStep3 u₁ {u₀, u₁} (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (Finset.card_pair h01) hSub01 he01).2.2
      have hs_1_12 := (hStep3 u₁ {u₁, u₂} (Finset.mem_insert_self _ _) (Finset.card_pair h12) hSub12 he12).2.2
      have hs_0_02 := (hStep3 u₀ {u₀, u₂} (Finset.mem_insert_self _ _) (Finset.card_pair h02) hSub02 he02).2.2
      have hs_2_02 := (hStep3 u₂ {u₀, u₂} (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (Finset.card_pair h02) hSub02 he02).2.2
      have hP_e01 : Relation.ReflTransGen R_lk (gVert u₀) (mkV {u₀, u₁} he01) :=
        Relation.ReflTransGen.single hs_0_01
      have hP_u1 : Relation.ReflTransGen R_lk (gVert u₀) (gVert u₁) :=
        hP_e01.tail (hR_lk_symm _ _ hs_1_01)
      have hP_e12 : Relation.ReflTransGen R_lk (gVert u₀) (mkV {u₁, u₂} he12) :=
        hP_u1.tail hs_1_12
      have hP_e02 : Relation.ReflTransGen R_lk (gVert u₀) (mkV {u₀, u₂} he02) :=
        Relation.ReflTransGen.single hs_0_02
      have hP_u2 : Relation.ReflTransGen R_lk (gVert u₀) (gVert u₂) :=
        hP_e02.tail (hR_lk_symm _ _ hs_2_02)
      have hToW : ∀ w ∈ lkVerts, Relation.ReflTransGen R_lk (gVert u₀) w := by
        intro w hw
        obtain ⟨fl, hv_fl, hw_fl, hwnv⟩ := hUnpackLk w hw
        obtain ⟨h1, h2, h3, he2_fl, _⟩ := hFlagSimps fl
        obtain ⟨hu_fl, _, t, he_sub_fl, hτ_fl⟩ := (hMemFlags fl.1).mp fl.2
        have hfl22 : fl.1.2.2 = σ := (hMemFlagTri_rank3 σ hσ_mem hc3 fl).mp (hv_eq ▸ hv_fl)
        have he_sub_σ : fl.1.2.1 ⊆ {u₀, u₁, u₂} := by
          rw [← hσ_3, ← hfl22, hτ_fl]; exact he_sub_fl
        rw [hFlagTri_eq fl h1 h2 h3, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hw_fl
        rcases hw_fl with rfl | rfl | rfl
        · have hu_in3 : fl.1.1 ∈ ({u₀, u₁, u₂} : Finset (GridVert m)) := he_sub_σ hu_fl
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in3
          rcases hu_in3 with rfl | rfl | rfl
          · exact Relation.ReflTransGen.refl
          · exact hP_u1
          · exact hP_u2
        · rcases hSub2_of_3 he2_fl he_sub_σ with heq | heq | heq
          · rw [show mkV fl.1.2.1 h2 = mkV {u₀, u₁} he01 from hmkV_inj.mpr heq]; exact hP_e01
          · rw [show mkV fl.1.2.1 h2 = mkV {u₀, u₂} he02 from hmkV_inj.mpr heq]; exact hP_e02
          · rw [show mkV fl.1.2.1 h2 = mkV {u₁, u₂} he12 from hmkV_inj.mpr heq]; exact hP_e12
        · exact absurd (hv_eq ▸ hmkV_inj.mpr hfl22) hwnv
      exact ⟨⟨gVert u₀, hhub_mem⟩, fun a ha b hb =>
        (hRTG_symm hR_lk_symm (hToW a ha)).trans (hToW b hb)⟩

  exact ⟨⟨hK_ne, hK_nodup, hK_card3, hMult,
    fun v hv => ⟨hLkConn v hv, (hLkDegs v hv).1, (hLkDegs v hv).2⟩,
    hSkelConn, hBdryNe, hBdryConn, hEuler⟩, hPerimIff⟩

