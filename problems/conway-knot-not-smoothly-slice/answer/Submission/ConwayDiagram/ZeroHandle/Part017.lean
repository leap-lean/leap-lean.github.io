import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part016

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem zh_outermost_double_arc_bicollar_surgery : ∀ (N_base : ℕ) (M_carr M_bdry O_B : Set (Fin N_base → ℝ))
      (V : ZHLoopMan3 N_base)
      (F : R3 → (Fin V.n → ℝ))
      (arcPairs : List (List (ℝ × ℝ) × List (ℝ × ℝ))),
      IsOpen O_B →
      IsValidZHLoopMan3 M_carr M_bdry V →
      ZHImmersedDiskBicollar O_B M_bdry V F [] arcPairs →
      arcPairs ≠ [] →
      ∃ (F' : R3 → (Fin V.n → ℝ))
        (arcPairs' : List (List (ℝ × ℝ) × List (ℝ × ℝ))),
        arcPairs'.length < arcPairs.length ∧
        ZHImmersedDiskBicollar O_B M_bdry V F' [] arcPairs' :=
by
  intro N_base M_carr M_bdry O_B V F arcPairs hOpen hValid hImm hNe
  let Y : Set (Fin N_base → ℝ) := O_B ∩ M_bdry
  have hImmIff : ∀ (G : R3 → (Fin V.n → ℝ))
      (cirP arcP : List (List (ℝ × ℝ) × List (ℝ × ℝ))),
      ZHImmersedDiskBicollar O_B M_bdry V G cirP arcP ↔
        ZHImmersedDiskBicollarGeom O_B V G cirP arcP ∧
        ¬ IsZHNullhomotopicLoopIn Y (zhBicollarRimLoop V G) := by
    intro G cirP arcP
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      exact ⟨⟨h1, h2, h3, h4, h5, h7, h8, h9⟩, h6⟩
    · rintro ⟨⟨h1, h2, h3, h4, h5, h7, h8, h9⟩, h6⟩
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have hCurves0 := hImm.2.2.2.2.2.2.2.2
  have hArcProper : ∀ P ∈ arcPairs, IsProperSimpleArc2D P.1 ∧ IsProperSimpleArc2D P.2 := by
    intro P hP
    exact ⟨(hCurves0.2.1 P hP).1, (hCurves0.2.1 P hP).2.1⟩
  have hArcDisj :
      List.Pairwise Disjoint (arcPairs.flatMap (fun P => [polyArcSet2D P.1, polyArcSet2D P.2])) :=
    hCurves0.2.2.1
  obtain ⟨Φ, Φ_inv, A₁, A₂, pairsLeft, pairsMid, pairsStraddle,
      hPL, hMemA, hImgA₁, hImgA₂, hLenSum, hLeftP, hMidP, hStradP,
      hPullPairs, hNormDisjUnion⟩ :=
    outermost_arc_three_slab_pl_homeo arcPairs hNe hArcProper hArcDisj
  obtain ⟨F_norm, σ_ori, pairsLeft', pairsMid', pairsStraddle',
      hσ_ori, hLenL, hLenM, _, hSubL', hSubM', hSubS', hPairY, hImmNorm⟩ :=
    zh_pullback_and_y_align_arc_bicollar N_base M_carr M_bdry O_B V F arcPairs Φ Φ_inv A₁ A₂
      pairsLeft pairsMid pairsStraddle hValid hImm hPL hMemA hImgA₁ hImgA₂
      hLeftP hMidP hStradP hPullPairs hNormDisjUnion
  obtain ⟨F_L, arcPairs_L, hCandLenL, hGeomL, hImpL⟩ :=
    zh_normalized_one_sided_bicollar_surgery N_base M_carr M_bdry O_B V F_norm σ_ori
      pairsLeft' pairsMid' pairsStraddle' false
      hOpen hValid hσ_ori hSubL' hSubM' hSubS' hPairY hImmNorm
  obtain ⟨F_R, arcPairs_R, hCandLenR, hGeomR, hImpR⟩ :=
    zh_normalized_one_sided_bicollar_surgery N_base M_carr M_bdry O_B V F_norm σ_ori
      pairsLeft' pairsMid' pairsStraddle' true
      hOpen hValid hσ_ori hSubL' hSubM' hSubS' hPairY hImmNorm
  simp only [Bool.false_eq_true, ↓reduceIte] at hCandLenL hImpL
  simp only [↓reduceIte] at hCandLenR hImpR
  have hLtL : arcPairs_L.length < arcPairs.length := by omega
  have hLtR : arcPairs_R.length < arcPairs.length := by omega
  by_cases hNullL : IsZHNullhomotopicLoopIn Y (zhBicollarRimLoop V F_L)
  · 
    have hNotNullR : ¬ IsZHNullhomotopicLoopIn Y (zhBicollarRimLoop V F_R) := by
      intro hNullR
      let S_bdry : Set (ℝ × ℝ) := {p : ℝ × ℝ | max (|p.1|) (|p.2|) = 1}
      let γ_bdry : ℝ × ℝ → (Fin N_base → ℝ) := fun p => V.baseMap (F_norm (mkCubePt p 0))
      have hCont_mk : Continuous (fun p : ℝ × ℝ => mkCubePt p 0) := by
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
        fin_cases i <;> dsimp [mkCubePt, BraidClosure.mkR3]
        · exact continuous_fst
        · exact continuous_snd
        · exact continuous_const
      have hMaps_mk : Set.MapsTo (fun p : ℝ × ℝ => mkCubePt p 0) S_bdry (closedCube3 1) := by
        intro p hp i
        have hp_eq : max (|p.1|) (|p.2|) = 1 := hp
        have hp1 : |p.1| ≤ 1 := le_trans (le_max_left _ _) (le_of_eq hp_eq)
        have hp2 : |p.2| ≤ 1 := le_trans (le_max_right _ _) (le_of_eq hp_eq)
        fin_cases i
        · change |p.1| ≤ 1; exact hp1
        · change |p.2| ≤ 1; exact hp2
        · change |(0 : ℝ)| ≤ 1; norm_num
      let baseMapLin : (Fin V.n → ℝ) →ₗ[ℝ] (Fin N_base → ℝ) :=
        { toFun := V.baseMap
          map_add' := fun x y => by
            ext j
            simp only [ZHLoopMan3.baseMap, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
              smul_eq_mul, add_mul, Finset.sum_add_distrib]
          map_smul' := fun r x => by
            ext j
            simp only [ZHLoopMan3.baseMap, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
              RingHom.id_apply, mul_assoc, ← Finset.mul_sum] }
      have hCont_base : Continuous V.baseMap := baseMapLin.continuous_of_finiteDimensional
      have hCont_γ : ContinuousOn γ_bdry S_bdry :=
        hCont_base.comp_continuousOn (hImmNorm.1.comp hCont_mk.continuousOn hMaps_mk)
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hOldBdry_V⟩ := hValid
      have hMaps_γ : Set.MapsTo γ_bdry S_bdry Y := by
        intro p hp
        let x : R3 := mkCubePt p 0
        have hx : x ∈ closedCube3 1 := hMaps_mk hp
        have hmax_x : max (|x 0|) (|x 1|) = 1 := hp
        have hRim_x := hImmNorm.2.2.2.2.1 x hx hmax_x
        have hBdry_x : F_norm x ∈ V.bdryCarrier := (hImmNorm.2.2.2.1 x hx).mpr hmax_x
        rcases hBdry_x with ⟨f, hf_bdry, hFx_f⟩
        have hf_old : f ∈ V.oldBdry := by
          by_contra hf_not
          exact hRim_x.1 ⟨f, hf_bdry, hf_not, hFx_f⟩
        exact ⟨hRim_x.2, (hOldBdry_V f hf_old).2 (Set.mem_image_of_mem _ hFx_f)⟩
      have hBot : γ_bdry (-1 / 2, -1) = γ_bdry (1 / 2, -σ_ori) := by
        have h := hPairY (-1) ⟨by norm_num, by norm_num⟩
        rw [show σ_ori * (-1 : ℝ) = -σ_ori by ring] at h
        exact congrArg V.baseMap h
      have hTop : γ_bdry (-1 / 2, 1) = γ_bdry (1 / 2, σ_ori) := by
        have h := hPairY 1 ⟨by norm_num, by norm_num⟩
        rw [show σ_ori * (1 : ℝ) = σ_ori by ring] at h
        exact congrArg V.baseMap h
      have hNullCandL : IsZHNullhomotopicLoopIn Y (zhCandModelLoopLeft γ_bdry σ_ori) :=
        hImpL hNullL
      have hNullCandR : IsZHNullhomotopicLoopIn Y (zhCandModelLoopRight γ_bdry σ_ori) :=
        hImpR hNullR
      
      let I : Set ℝ := Set.Icc (0 : ℝ) 1
      let Sq : Set (ℝ × ℝ) := I ×ˢ I
      have h0I : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
      let sqWave : ℝ → ℝ × ℝ := fun u =>
        (max (-1) (min 1 (max (3 - u) (-7 + u))),
         max (-1) (min 1 (min (-1 + u) (5 - u))))
      have hWave_cont : Continuous sqWave := by
        refine Continuous.prodMk ?_ ?_
        · exact continuous_const.max (continuous_const.min
            ((continuous_const.sub continuous_id).max (continuous_const.add continuous_id)))
        · exact continuous_const.max (continuous_const.min
            ((continuous_const.add continuous_id).min (continuous_const.sub continuous_id)))
      have hWave0 : sqWave 0 = (1, -1) := by dsimp only [sqWave]; norm_num
      have hWave8 : sqWave 8 = (1, -1) := by dsimp only [sqWave]; norm_num
      have hSq_rem : ∀ x : ℝ,
          sqPerimParam 1 x = sqWave (x - 8 * (Int.floor (x / 8) : ℝ)) ∧
          max (|(sqPerimParam 1 x).1|) (|(sqPerimParam 1 x).2|) = 1 := by
        intro x
        have hfl_lo : (Int.floor (x / 8) : ℝ) ≤ x / 8 := Int.floor_le (x / 8)
        have hfl_hi : x / 8 < (Int.floor (x / 8) : ℝ) + 1 := Int.lt_floor_add_one (x / 8)
        set u : ℝ := x - 8 * (Int.floor (x / 8) : ℝ)
        have hu0 : 0 ≤ u := by linarith
        have hu8 : u < 8 := by linarith
        have hr1 : ¬ ((1 : ℝ) ≤ 0) := by norm_num
        have hexp : sqPerimParam 1 x =
            if u < 2 then (1, -1 + u)
            else if u < 4 then (3 - u, 1)
            else if u < 6 then (-1, 5 - u)
            else (-7 + u, -1) := by
          unfold sqPerimParam
          simp only [hr1, ↓reduceIte, mul_one]
          rfl
        rw [hexp]
        split_ifs with h2 h4 h6
        · refine ⟨?_, ?_⟩
          · dsimp only [sqWave]
            rw [max_eq_left (by linarith : -7 + u ≤ 3 - u),
                min_eq_left (by linarith : (1 : ℝ) ≤ 3 - u),
                max_eq_right (by norm_num : (-1 : ℝ) ≤ 1),
                min_eq_left (by linarith : -1 + u ≤ 5 - u),
                min_eq_right (by linarith : -1 + u ≤ 1),
                max_eq_right (by linarith : -1 ≤ -1 + u)]
          · dsimp only
            rw [abs_of_pos (by norm_num : (0 : ℝ) < 1),
                max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)]
        · refine ⟨?_, ?_⟩
          · dsimp only [sqWave]
            have hm2 : (1 : ℝ) ≤ min (-1 + u) (5 - u) := le_min (by linarith) (by linarith)
            rw [max_eq_left (by linarith : -7 + u ≤ 3 - u),
                min_eq_right (by linarith : 3 - u ≤ 1),
                max_eq_right (by linarith : -1 ≤ 3 - u),
                min_eq_left hm2,
                max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
          · dsimp only
            rw [abs_of_pos (by norm_num : (0 : ℝ) < 1),
                max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)]
        · refine ⟨?_, ?_⟩
          · dsimp only [sqWave]
            have hm1 : max (3 - u) (-7 + u) ≤ -1 := max_le (by linarith) (by linarith)
            have hm1' : min 1 (max (3 - u) (-7 + u)) ≤ -1 := le_trans (min_le_right _ _) hm1
            rw [max_eq_left hm1',
                min_eq_right (by linarith : 5 - u ≤ -1 + u),
                min_eq_right (by linarith : 5 - u ≤ 1),
                max_eq_right (by linarith : -1 ≤ 5 - u)]
          · dsimp only
            have habs1 : |(-1 : ℝ)| = 1 := by norm_num
            rw [habs1, max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)]
        · refine ⟨?_, ?_⟩
          · dsimp only [sqWave]
            rw [max_eq_right (by linarith : 3 - u ≤ -7 + u),
                min_eq_right (by linarith : -7 + u ≤ 1),
                max_eq_right (by linarith : -1 ≤ -7 + u),
                min_eq_right (by linarith : 5 - u ≤ -1 + u),
                min_eq_right (by linarith : 5 - u ≤ 1),
                max_eq_left (by linarith : 5 - u ≤ -1)]
          · dsimp only
            have habs1 : |(-1 : ℝ)| = 1 := by norm_num
            rw [habs1, max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)]
      have hSq_Icc : ∀ (k : ℤ) (x : ℝ),
          x ∈ Set.Icc (8 * (k : ℝ)) (8 * ((k : ℝ) + 1)) →
          sqPerimParam 1 x = sqWave (x - 8 * (k : ℝ)) := by
        intro k x hx
        rcases lt_or_eq_of_le hx.2 with hlt | rfl
        · have hfl : Int.floor (x / 8) = k :=
            Int.floor_eq_iff.mpr ⟨by linarith [hx.1], by linarith⟩
          rw [(hSq_rem x).1, hfl]
        · have hdiv : (8 * ((k : ℝ) + 1)) / 8 = ((k + 1 : ℤ) : ℝ) := by push_cast; ring
          have hfl : Int.floor ((8 * ((k : ℝ) + 1)) / 8) = k + 1 := by
            rw [hdiv, Int.floor_intCast]
          rw [(hSq_rem _).1, hfl]
          have hsub0 : 8 * ((k : ℝ) + 1) - 8 * ((k + 1 : ℤ) : ℝ) = 0 := by push_cast; ring
          have hsub8 : 8 * ((k : ℝ) + 1) - 8 * (k : ℝ) = 8 := by ring
          rw [hsub0, hsub8, hWave0, hWave8]
      have hSqCont : Continuous (fun x : ℝ => sqPerimParam 1 x) := by
        rw [continuous_iff_continuousAt]
        intro x₀
        let k : ℤ := Int.floor (x₀ / 8)
        have hCont1 : ContinuousOn (fun x : ℝ => sqPerimParam 1 x)
            (Set.Icc (8 * ((k - 1 : ℤ) : ℝ)) (8 * (k : ℝ))) := by
          have hf1 : Continuous (fun x : ℝ => sqWave (x - 8 * ((k - 1 : ℤ) : ℝ))) :=
            hWave_cont.comp (continuous_id.sub continuous_const)
          refine hf1.continuousOn.congr (fun x hx => hSq_Icc (k - 1) x ⟨hx.1, ?_⟩)
          have h1 : 8 * (k : ℝ) = 8 * (((k - 1 : ℤ) : ℝ) + 1) := by push_cast; ring
          linarith [hx.2]
        have hCont2 : ContinuousOn (fun x : ℝ => sqPerimParam 1 x)
            (Set.Icc (8 * (k : ℝ)) (8 * ((k + 1 : ℤ) : ℝ))) := by
          have hf2 : Continuous (fun x : ℝ => sqWave (x - 8 * (k : ℝ))) :=
            hWave_cont.comp (continuous_id.sub continuous_const)
          refine hf2.continuousOn.congr (fun x hx => hSq_Icc k x ⟨hx.1, ?_⟩)
          have h1 : 8 * ((k + 1 : ℤ) : ℝ) = 8 * ((k : ℝ) + 1) := by push_cast; ring
          linarith [hx.2]
        have hUnion : Set.Icc (8 * ((k - 1 : ℤ) : ℝ)) (8 * (k : ℝ)) ∪
            Set.Icc (8 * (k : ℝ)) (8 * ((k + 1 : ℤ) : ℝ)) =
            Set.Icc (8 * ((k - 1 : ℤ) : ℝ)) (8 * ((k + 1 : ℤ) : ℝ)) := by
          ext x
          simp only [Set.mem_union, Set.mem_Icc]
          constructor
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · refine ⟨h1, ?_⟩; push_cast at h2 ⊢; linarith
            · refine ⟨?_, h2⟩; push_cast at h1 ⊢; linarith
          · rintro ⟨h1, h2⟩
            rcases le_total x (8 * (k : ℝ)) with hle | hge
            · exact Or.inl ⟨h1, hle⟩
            · exact Or.inr ⟨hge, h2⟩
        have hContU : ContinuousOn (fun x : ℝ => sqPerimParam 1 x)
            (Set.Icc (8 * ((k - 1 : ℤ) : ℝ)) (8 * ((k + 1 : ℤ) : ℝ))) := by
          rw [← hUnion]
          exact hCont1.union_of_isClosed hCont2 isClosed_Icc isClosed_Icc
        refine hContU.continuousAt (Icc_mem_nhds ?_ ?_)
        · have hlo : (k : ℝ) ≤ x₀ / 8 := Int.floor_le (x₀ / 8)
          push_cast; linarith
        · have hhi : x₀ / 8 < (k : ℝ) + 1 := Int.lt_floor_add_one (x₀ / 8)
          push_cast; linarith
      have hSqMem : ∀ x : ℝ, sqPerimParam 1 x ∈ S_bdry := fun x => (hSq_rem x).2
      have hSqPer : ∀ x : ℝ, sqPerimParam 1 (x + 8) = sqPerimParam 1 x := by
        intro x
        have hdiv : (x + 8) / 8 = x / 8 + 1 := by ring
        have hfl : Int.floor ((x + 8) / 8) = Int.floor (x / 8) + 1 := by
          rw [hdiv, Int.floor_add_one]
        rw [(hSq_rem (x + 8)).1, (hSq_rem x).1, hfl]
        congr 1; push_cast; ring
      have hSq72 : sqPerimParam 1 (7 / 2) = (-1 / 2, 1) := by
        rw [hSq_Icc 0 (7 / 2) ⟨by norm_num, by norm_num⟩]; dsimp only [sqWave]; norm_num
      have hSq132 : sqPerimParam 1 (13 / 2) = (-1 / 2, -1) := by
        rw [hSq_Icc 0 (13 / 2) ⟨by norm_num, by norm_num⟩]; dsimp only [sqWave]; norm_num
      have hSq152 : sqPerimParam 1 (15 / 2) = (1 / 2, -1) := by
        rw [hSq_Icc 0 (15 / 2) ⟨by norm_num, by norm_num⟩]; dsimp only [sqWave]; norm_num
      have hSq212 : sqPerimParam 1 (21 / 2) = (1 / 2, 1) := by
        rw [hSq_Icc 1 (21 / 2) ⟨by norm_num, by norm_num⟩]; dsimp only [sqWave]; norm_num

      let concatH : (ℝ × ℝ → (Fin N_base → ℝ)) → (ℝ × ℝ → (Fin N_base → ℝ)) →
          ℝ × ℝ → (Fin N_base → ℝ) :=
        fun A B p => if p.1 ≤ 1 / 2 then A (2 * p.1, p.2) else B (2 * p.1 - 1, p.2)
      have hConcatCont : ∀ {A B : ℝ × ℝ → (Fin N_base → ℝ)},
          ContinuousOn A Sq →
          ContinuousOn B Sq →
          (∀ t ∈ I, A (1, t) = B (0, t)) →
          ContinuousOn (concatH A B) Sq ∧
          (∀ s ∈ I, ∀ t ∈ I, (∀ u ∈ I, A (u, t) ∈ Y) → (∀ u ∈ I, B (u, t) ∈ Y) →
            concatH A B (s, t) ∈ Y) ∧
          (∀ t : ℝ, concatH A B (0, t) = A (0, t) ∧ concatH A B (1, t) = B (1, t)) := by
        intro A B hCA hCB hMatch
        refine ⟨?_, ?_, ?_⟩
        · let Sq₁ : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (1 / 2) ×ˢ I
          let Sq₂ : Set (ℝ × ℝ) := Set.Icc (1 / 2 : ℝ) 1 ×ˢ I
          have hSqUnion : Sq = Sq₁ ∪ Sq₂ := by
            ext ⟨s, t⟩
            simp only [Sq, Sq₁, Sq₂, I, Set.mem_prod, Set.mem_Icc, Set.mem_union]
            constructor
            · rintro ⟨⟨hs0, hs1⟩, ht⟩
              rcases le_total s (1 / 2) with hle | hge
              · exact Or.inl ⟨⟨hs0, hle⟩, ht⟩
              · exact Or.inr ⟨⟨hge, hs1⟩, ht⟩
            · rintro (⟨⟨hs0, hs1⟩, ht⟩ | ⟨⟨hs0, hs1⟩, ht⟩)
              · exact ⟨⟨hs0, by linarith⟩, ht⟩
              · exact ⟨⟨by linarith, hs1⟩, ht⟩
          have hC1 : ContinuousOn (concatH A B) Sq₁ := by
            have hComp : ContinuousOn (fun p : ℝ × ℝ => A (2 * p.1, p.2)) Sq₁ :=
              hCA.comp (((continuous_const.mul continuous_fst).prodMk continuous_snd).continuousOn)
                (fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩)
            exact hComp.congr (fun p hp => if_pos hp.1.2)
          have hC2 : ContinuousOn (concatH A B) Sq₂ := by
            have hComp : ContinuousOn (fun p : ℝ × ℝ => B (2 * p.1 - 1, p.2)) Sq₂ :=
              hCB.comp
                ((((continuous_const.mul continuous_fst).sub continuous_const).prodMk
                  continuous_snd).continuousOn)
                (fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩)
            refine hComp.congr (fun p hp => ?_)
            dsimp only [concatH]
            split_ifs with hle
            · have hs : p.1 = 1 / 2 := le_antisymm hle hp.1.1
              rw [hs]; norm_num
              exact hMatch p.2 hp.2
            · rfl
          rw [hSqUnion]
          exact hC1.union_of_isClosed hC2
            (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc)
        · intro s hs t _ hYA hYB
          dsimp only [concatH]
          split_ifs with hle
          · exact hYA (2 * s) ⟨by linarith [hs.1], by linarith [hle]⟩
          · exact hYB (2 * s - 1) ⟨by linarith [hle], by linarith [hs.2]⟩
        · intro t
          dsimp only [concatH]; constructor <;> norm_num

      have hFreeTrans : ∀ {γ₀ γ₁ : ℝ → (Fin N_base → ℝ)} (H₀ : ℝ × ℝ → (Fin N_base → ℝ)),
          ContinuousOn H₀ Sq →
          (∀ s ∈ I, ∀ t ∈ I, H₀ (s, t) ∈ Y) →
          (∀ t ∈ I, H₀ (0, t) = γ₀ t ∧ H₀ (1, t) = γ₁ t) →
          (∀ s ∈ I, H₀ (s, 0) = H₀ (s, 1)) →
          IsZHNullhomotopicLoopIn Y γ₁ →
          IsZHNullhomotopicLoopIn Y γ₀ := by
        intro γ₀ γ₁ H₀ hCont₀ hMaps₀ hEnd₀ hPer₀ ⟨H₁, p₁, hp₁, hCont₁, hMaps₁, hPer₁, hEnd₁⟩
        have hMatch : ∀ t ∈ I, H₀ (1, t) = H₁ (0, t) :=
          fun t ht => (hEnd₀ t ht).2.trans (hEnd₁ t ht).1.symm
        obtain ⟨hContTot, hMapsTot_aux, hEndTot⟩ := hConcatCont hCont₀ hCont₁ hMatch
        refine ⟨concatH H₀ H₁, p₁, hp₁, hContTot,
          fun s hs t ht => hMapsTot_aux s hs t ht (fun u hu => hMaps₀ u hu t ht)
            (fun u hu => hMaps₁ u hu t ht),
          ?_, ?_⟩
        · intro s hs
          dsimp only [concatH]
          split_ifs with hle
          · exact hPer₀ (2 * s) ⟨by linarith [hs.1], by linarith [hle]⟩
          · exact hPer₁ (2 * s - 1) ⟨by linarith [hle], by linarith [hs.2]⟩
        · intro t ht
          exact ⟨(hEndTot t).1.trans (hEnd₀ t ht).1, (hEndTot t).2.trans (hEnd₁ t ht).2⟩

      let γ_L : ℝ → (Fin N_base → ℝ) := zhCandModelLoopLeft γ_bdry σ_ori
      obtain ⟨H_L, p₀_L, _, hContHL, hMapsHL, hPerHL, hEndHL⟩ := hNullCandL
      have hHL00 : H_L (0, 0) = γ_L 0 := (hEndHL 0 h0I).1
      have hHL01 : H_L (0, 1) = γ_L 0 := (hPerHL 0 h0I).symm.trans hHL00

      let τ_col : ℝ → ℝ := fun t => min 1 (min (3 * t) (3 - 3 * t))
      let σ_col : ℝ × ℝ → ℝ := fun p => min p.1 (min (3 * p.2) (3 - 3 * p.2))
      let θ_col : ℝ × ℝ → ℝ := fun p =>
        max 0 (min 1 ((3 * p.2 - p.1) / max 1 (3 - 2 * p.1)))
      let G₁ : ℝ × ℝ → (Fin N_base → ℝ) := fun p => H_L (σ_col p, θ_col p)
      let G₂ : ℝ × ℝ → (Fin N_base → ℝ) := fun p => H_L ((1 - p.1) * τ_col p.2, 0)

      have hCont_στ : Continuous (fun p : ℝ × ℝ => (σ_col p, θ_col p)) := by
        refine Continuous.prodMk ?_ ?_
        · exact continuous_fst.min
            ((continuous_const.mul continuous_snd).min
              (continuous_const.sub (continuous_const.mul continuous_snd)))
        · refine continuous_const.max (continuous_const.min ?_)
          refine Continuous.div₀ ((continuous_const.mul continuous_snd).sub continuous_fst)
            (continuous_const.max (continuous_const.sub (continuous_const.mul continuous_fst))) ?_
          intro p
          exact ne_of_gt (lt_of_lt_of_le one_pos (le_max_left 1 (3 - 2 * p.1)))
      have hMaps_στ : Set.MapsTo (fun p : ℝ × ℝ => (σ_col p, θ_col p)) Sq Sq := by
        intro p hp
        refine ⟨⟨le_min hp.1.1 (le_min (by linarith [hp.2.1]) (by linarith [hp.2.2])),
          le_trans (min_le_left _ _) hp.1.2⟩,
          ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
      have hContG₁ : ContinuousOn G₁ Sq := hContHL.comp hCont_στ.continuousOn hMaps_στ
      have hCont_τ : Continuous τ_col :=
        continuous_const.min ((continuous_const.mul continuous_id).min
          (continuous_const.sub (continuous_const.mul continuous_id)))
      have hτ_mem : ∀ t ∈ I, τ_col t ∈ I := fun t ht =>
        ⟨le_min zero_le_one (le_min (by linarith [ht.1]) (by linarith [ht.2])),
         min_le_left _ _⟩
      have hMaps_G₂_arg :
          Set.MapsTo (fun p : ℝ × ℝ => ((1 - p.1) * τ_col p.2, (0 : ℝ))) Sq Sq := by
        intro p hp
        have hτ := hτ_mem p.2 hp.2
        refine ⟨⟨mul_nonneg (by linarith [hp.1.2]) hτ.1, ?_⟩, h0I⟩
        nlinarith [hp.1.1, hp.1.2, hτ.1, hτ.2]
      have hContG₂ : ContinuousOn G₂ Sq :=
        hContHL.comp
          ((((continuous_const.sub continuous_fst).mul (hCont_τ.comp continuous_snd)).prodMk
            continuous_const).continuousOn)
          hMaps_G₂_arg
      have hSeamG : ∀ t ∈ I, G₁ (1, t) = G₂ (0, t) := by
        intro t ht
        have hσ1 : σ_col (1, t) = τ_col t := rfl
        have hden1 : max (1 : ℝ) (3 - 2 * (1 : ℝ)) = 1 := by norm_num
        have hθ1 : θ_col (1, t) = max 0 (min 1 (3 * t - 1)) := by
          dsimp only [θ_col]; rw [hden1, div_one]
        have hG2_0 : G₂ (0, t) = H_L (τ_col t, 0) := by
          dsimp only [G₂]; rw [sub_zero, one_mul]
        dsimp only [G₁]
        rw [hσ1, hθ1, hG2_0]
        by_cases ht1 : t ≤ 1 / 3
        · have h0 : max (0 : ℝ) (min 1 (3 * t - 1)) = 0 := by
            rw [min_eq_right (by linarith), max_eq_left (by linarith)]
          rw [h0]
        · by_cases ht2 : t ≤ 2 / 3
          · have hτ1 : τ_col t = 1 := by
              dsimp only [τ_col]
              rw [min_eq_left (le_min (by linarith) (by linarith))]
            have hθ_mem : max (0 : ℝ) (min 1 (3 * t - 1)) ∈ I :=
              ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
            rw [hτ1, (hEndHL _ hθ_mem).2, (hEndHL 0 h0I).2]
          · have h1 : max (0 : ℝ) (min 1 (3 * t - 1)) = 1 := by
              rw [min_eq_left (by linarith), max_eq_right zero_le_one]
            rw [h1, (hPerHL (τ_col t) (hτ_mem t ht)).symm]

      let H_based : ℝ × ℝ → (Fin N_base → ℝ) := concatH G₁ G₂
      obtain ⟨hCont_Hb, hMaps_Hb_aux, hEnd_Hb⟩ := hConcatCont hContG₁ hContG₂ hSeamG
      have hMaps_Hb : ∀ s ∈ I, ∀ t ∈ I, H_based (s, t) ∈ Y := by
        intro s hs t ht
        refine hMaps_Hb_aux s hs t ht (fun u hu => ?_) (fun u hu => ?_)
        · have hp := hMaps_στ (show (u, t) ∈ Sq from ⟨hu, ht⟩)
          exact hMapsHL _ hp.1 _ hp.2
        · have hp := hMaps_G₂_arg (show (u, t) ∈ Sq from ⟨hu, ht⟩)
          exact hMapsHL _ hp.1 _ hp.2
      have hHb_top : ∀ t ∈ I, H_based (0, t) = γ_L t := by
        intro t ht
        dsimp only [H_based]; rw [(hEnd_Hb t).1]
        dsimp only [G₁, σ_col, θ_col]
        have hσ0 : min (0 : ℝ) (min (3 * t) (3 - 3 * t)) = 0 :=
          min_eq_left (le_min (by linarith [ht.1]) (by linarith [ht.2]))
        have hθ0 : max (0 : ℝ) (min 1 ((3 * t - 0) / max 1 (3 - 2 * 0))) = t := by
          have hdiv : (3 * t - 0) / max (1 : ℝ) (3 - 2 * 0) = t := by
            rw [max_eq_right (by norm_num : (1 : ℝ) ≤ 3 - 2 * 0)]; ring
          rw [hdiv, min_eq_right ht.2, max_eq_right ht.1]
        rw [hσ0, hθ0, (hEndHL t ht).1]
      have hHb_bot : ∀ t ∈ I, H_based (1, t) = γ_L 0 := by
        intro t _
        dsimp only [H_based]; rw [(hEnd_Hb t).2]
        dsimp only [G₂]; rw [sub_self, zero_mul, hHL00]
      have hHb_sides : ∀ s ∈ I, H_based (s, 0) = γ_L 0 ∧ H_based (s, 1) = γ_L 0 := by
        intro s hs
        dsimp only [H_based, concatH]
        split_ifs with hle
        · have hu : 2 * s ∈ I := ⟨by linarith [hs.1], by linarith [hle]⟩
          constructor
          · dsimp only [G₁, σ_col, θ_col]
            have h1 : min (2 * s) (min (3 * (0 : ℝ)) (3 - 3 * 0)) = 0 := by
              rw [show min (3 * (0 : ℝ)) (3 - 3 * 0) = 0 by norm_num, min_eq_right hu.1]
            have h2 : max (0 : ℝ) (min 1 ((3 * 0 - 2 * s) / max 1 (3 - 2 * (2 * s)))) = 0 := by
              have hden : (0 : ℝ) < max 1 (3 - 2 * (2 * s)) :=
                lt_of_lt_of_le one_pos (le_max_left _ _)
              have hq : (3 * 0 - 2 * s) / max 1 (3 - 2 * (2 * s)) ≤ 0 :=
                div_nonpos_of_nonpos_of_nonneg (by linarith [hu.1]) (le_of_lt hden)
              rw [min_eq_right (le_trans hq zero_le_one), max_eq_left hq]
            rw [h1, h2, hHL00]
          · dsimp only [G₁, σ_col, θ_col]
            have h1 : min (2 * s) (min (3 * (1 : ℝ)) (3 - 3 * 1)) = 0 := by
              rw [show min (3 * (1 : ℝ)) (3 - 3 * 1) = 0 by norm_num, min_eq_right hu.1]
            have h2 : max (0 : ℝ) (min 1 ((3 * 1 - 2 * s) / max 1 (3 - 2 * (2 * s)))) = 1 := by
              have hmax_eq : max (1 : ℝ) (3 - 2 * (2 * s)) = 3 - 4 * s := by
                rw [max_eq_right (by linarith [hu.2])]; ring
              rw [hmax_eq]
              have hq : (1 : ℝ) ≤ (3 * 1 - 2 * s) / (3 - 4 * s) := by
                rw [le_div_iff₀ (by linarith [hu.2])]; linarith [hu.1]
              rw [min_eq_left hq, max_eq_right zero_le_one]
            rw [h1, h2, hHL01]
        · constructor
          · dsimp only [G₂, τ_col]
            rw [show min (1 : ℝ) (min (3 * 0) (3 - 3 * 0)) = 0 by norm_num, mul_zero, hHL00]
          · dsimp only [G₂, τ_col]
            rw [show min (1 : ℝ) (min (3 * 1) (3 - 3 * 1)) = 0 by norm_num, mul_zero, hHL00]

      let β₁ : ℝ → ℝ := fun v => min 1 (min (3 * v) (3 - 3 * v))
      let β₂ : ℝ → ℝ := fun v => max 0 (min 1 (2 - 3 * v))
      let Q_fan : ℝ × ℝ → ℝ × ℝ := fun p =>
        (p.2 * β₁ p.1, (1 / 4) * (1 - p.2) + p.2 * β₂ p.1)
      let K : ℝ × ℝ → (Fin N_base → ℝ) := fun p => H_based (Q_fan p)
      have hCont_Q : Continuous Q_fan := by
        refine Continuous.prodMk ?_ ?_
        · exact continuous_snd.mul (hCont_τ.comp continuous_fst)
        · exact (continuous_const.mul (continuous_const.sub continuous_snd)).add
            (continuous_snd.mul (continuous_const.max
              (continuous_const.min (continuous_const.sub (continuous_const.mul continuous_fst)))))
      have hβ1_mem : ∀ v ∈ I, β₁ v ∈ I := hτ_mem
      have hβ2_mem : ∀ v ∈ I, β₂ v ∈ I := fun v _ =>
        ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      have hMaps_Q : Set.MapsTo Q_fan Sq Sq := by
        intro p hp
        have hb1 := hβ1_mem p.1 hp.1
        have hb2 := hβ2_mem p.1 hp.1
        dsimp only [Q_fan]
        refine ⟨⟨mul_nonneg hp.2.1 hb1.1, by nlinarith [hp.2.1, hp.2.2, hb1.1, hb1.2]⟩,
          ⟨by nlinarith [hp.2.1, hp.2.2, hb2.1], by nlinarith [hp.2.1, hp.2.2, hb2.2]⟩⟩
      have hContK : ContinuousOn K Sq := hCont_Hb.comp hCont_Q.continuousOn hMaps_Q
      have hMapsK : ∀ v ∈ I, ∀ u ∈ I, K (v, u) ∈ Y := by
        intro v hv u hu
        have hq := hMaps_Q (show (v, u) ∈ Sq from ⟨hv, hu⟩)
        exact hMaps_Hb _ hq.1 _ hq.2
      have hEndK : ∀ u ∈ I,
          K (0, u) = γ_L (1 / 4 + (3 / 4) * u) ∧ K (1, u) = γ_L ((1 / 4) * (1 - u)) := by
        intro u hu
        have hb1_0 : β₁ 0 = 0 := by dsimp only [β₁]; norm_num
        have hb2_0 : β₂ 0 = 1 := by dsimp only [β₂]; norm_num
        have hb1_1 : β₁ 1 = 0 := by dsimp only [β₁]; norm_num
        have hb2_1 : β₂ 1 = 0 := by dsimp only [β₂]; norm_num
        constructor
        · dsimp only [K, Q_fan]
          rw [hb1_0, hb2_0, mul_zero, mul_one,
              show (1 / 4 : ℝ) * (1 - u) + u = 1 / 4 + (3 / 4) * u by ring]
          exact hHb_top _ ⟨by linarith [hu.1], by linarith [hu.2]⟩
        · dsimp only [K, Q_fan]
          rw [hb1_1, hb2_1, mul_zero, add_zero]
          exact hHb_top _ ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have hSideK : ∀ v ∈ I, K (v, 0) = γ_L (1 / 4) ∧ K (v, 1) = γ_L 0 := by
        intro v hv
        constructor
        · dsimp only [K, Q_fan]
          rw [zero_mul, sub_zero, mul_one, zero_mul, add_zero]
          exact hHb_top (1 / 4) ⟨by norm_num, by norm_num⟩
        · dsimp only [K, Q_fan]
          rw [one_mul, sub_self, mul_zero, zero_add, one_mul]
          by_cases hv1 : v ≤ 1 / 3
          · have hb2 : β₂ v = 1 := by
              dsimp only [β₂]; rw [min_eq_left (by linarith), max_eq_right zero_le_one]
            rw [hb2, (hHb_sides (β₁ v) (hβ1_mem v hv)).2]
          · by_cases hv2 : v ≤ 2 / 3
            · have hb1 : β₁ v = 1 := by
                dsimp only [β₁]; rw [min_eq_left (le_min (by linarith) (by linarith))]
              rw [hb1, hHb_bot (β₂ v) (hβ2_mem v hv)]
            · have hb2 : β₂ v = 0 := by
                dsimp only [β₂]; rw [min_eq_right (by linarith), max_eq_left (by linarith)]
              rw [hb2, (hHb_sides (β₁ v) (hβ1_mem v hv)).1]

      let γ_R : ℝ → (Fin N_base → ℝ) := zhCandModelLoopRight γ_bdry σ_ori
      let γ_R_sh : ℝ → (Fin N_base → ℝ) :=
        fun t => if t ≤ 1 / 4 then γ_R (t + 3 / 4) else γ_R (t - 1 / 4)
      have hNullR_sh : IsZHNullhomotopicLoopIn Y γ_R_sh := by
        obtain ⟨H_R, p₀_R, hp₀_R, hContHR, hMapsHR, hPerHR, hEndHR⟩ := hNullCandR
        let H_sh : ℝ × ℝ → (Fin N_base → ℝ) := fun p =>
          if p.2 ≤ 1 / 4 then H_R (p.1, p.2 + 3 / 4) else H_R (p.1, p.2 - 1 / 4)
        have hCont_sh : ContinuousOn H_sh Sq := by
          let R₁ : Set (ℝ × ℝ) := I ×ˢ Set.Icc (0 : ℝ) (1 / 4)
          let R₂ : Set (ℝ × ℝ) := I ×ˢ Set.Icc (1 / 4 : ℝ) 1
          have hRUnion : Sq = R₁ ∪ R₂ := by
            ext ⟨s, t⟩
            simp only [Sq, R₁, R₂, I, Set.mem_prod, Set.mem_Icc, Set.mem_union]
            constructor
            · rintro ⟨hs, ⟨ht0, ht1⟩⟩
              rcases le_total t (1 / 4) with hle | hge
              · exact Or.inl ⟨hs, ⟨ht0, hle⟩⟩
              · exact Or.inr ⟨hs, ⟨hge, ht1⟩⟩
            · rintro (⟨hs, ⟨ht0, ht1⟩⟩ | ⟨hs, ⟨ht0, ht1⟩⟩)
              · exact ⟨hs, ⟨ht0, by linarith⟩⟩
              · exact ⟨hs, ⟨by linarith, ht1⟩⟩
          have hCR1 : ContinuousOn H_sh R₁ := by
            have hf1 : Continuous (fun p : ℝ × ℝ => (p.1, p.2 + (3 / 4 : ℝ))) :=
              continuous_fst.prodMk (continuous_snd.add continuous_const)
            exact (hContHR.comp hf1.continuousOn
              (fun p hp => ⟨hp.1, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩)).congr
              (fun p hp => if_pos hp.2.2)
          have hCR2 : ContinuousOn H_sh R₂ := by
            have hf2 : Continuous (fun p : ℝ × ℝ => (p.1, p.2 - (1 / 4 : ℝ))) :=
              continuous_fst.prodMk (continuous_snd.sub continuous_const)
            refine (hContHR.comp hf2.continuousOn
              (fun p hp => ⟨hp.1, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩)).congr ?_
            intro p hp
            dsimp only [H_sh, Function.comp_apply]
            split_ifs with hle
            · have ht : p.2 = 1 / 4 := le_antisymm hle hp.2.1
              rw [ht]; norm_num
              exact (hPerHR p.1 hp.1).symm
            · rfl
          rw [hRUnion]
          exact hCR1.union_of_isClosed hCR2
            (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc)
        refine ⟨H_sh, p₀_R, hp₀_R, hCont_sh, ?_, ?_, ?_⟩
        · intro s hs t ht
          dsimp only [H_sh]
          split_ifs with hle
          · exact hMapsHR s hs (t + 3 / 4) ⟨by linarith [ht.1], by linarith [hle]⟩
          · exact hMapsHR s hs (t - 1 / 4) ⟨by linarith [hle], by linarith [ht.2]⟩
        · intro s _
          dsimp only [H_sh]; norm_num
        · intro t ht
          dsimp only [H_sh, γ_R_sh]
          split_ifs with hle
          · exact hEndHR (t + 3 / 4) ⟨by linarith [ht.1], by linarith [hle]⟩
          · exact hEndHR (t - 1 / 4) ⟨by linarith [hle], by linarith [ht.2]⟩

      let φ : ℝ → (Fin N_base → ℝ) := fun x => γ_bdry (sqPerimParam 1 x)
      have hφ_cont : Continuous φ := hCont_γ.comp_continuous hSqCont hSqMem
      have hφ_mem : ∀ x : ℝ, φ x ∈ Y := fun x => hMaps_γ (hSqMem x)
      have hφ_per : ∀ x : ℝ, φ (x + 8) = φ x := fun x => congrArg γ_bdry (hSqPer x)
      have hSeam_bot : φ (15 / 2 + (3 / 2) * (-σ_ori + 1)) = φ (13 / 2) := by
        dsimp only [φ]; rw [hSq132]
        rcases hσ_ori with rfl | rfl
        · rw [show (15 / 2 : ℝ) + (3 / 2) * (-1 + 1) = 15 / 2 by norm_num, hSq152]
          exact hBot.symm
        · rw [show (15 / 2 : ℝ) + (3 / 2) * (- -1 + 1) = 21 / 2 by norm_num, hSq212]
          simpa only [neg_neg] using hBot.symm
      have hSeam_top : φ (15 / 2 + (3 / 2) * (σ_ori + 1)) = φ (23 / 2) := by
        have h23 : φ (23 / 2) = γ_bdry (-1 / 2, 1) := by
          rw [show (23 / 2 : ℝ) = 7 / 2 + 8 by norm_num, hφ_per]; dsimp only [φ]; rw [hSq72]
        rw [h23]; dsimp only [φ]
        rcases hσ_ori with rfl | rfl
        · rw [show (15 / 2 : ℝ) + (3 / 2) * (1 + 1) = 21 / 2 by norm_num, hSq212]
          exact hTop.symm
        · rw [show (15 / 2 : ℝ) + (3 / 2) * (-1 + 1) = 15 / 2 by norm_num, hSq152]
          exact hTop.symm
      have hK_v0 : ∀ v ∈ I, K (v, 0) = φ (23 / 2) := by
        intro v hv
        rw [(hSideK v hv).1]; dsimp only [γ_L, zhCandModelLoopLeft]
        rw [if_pos (le_refl (1 / 4 : ℝ))]
        change φ (15 / 2 + (3 / 2) * (σ_ori * (-1 + 8 * (1 / 4)) + 1)) = φ (23 / 2)
        rw [show (-1 : ℝ) + 8 * (1 / 4) = 1 by norm_num, mul_one]
        exact hSeam_top
      have hK_v1 : ∀ v ∈ I, K (v, 1) = φ (13 / 2) := by
        intro v hv
        rw [(hSideK v hv).2]; dsimp only [γ_L, zhCandModelLoopLeft]
        rw [if_pos (by norm_num : (0 : ℝ) ≤ 1 / 4)]
        change φ (15 / 2 + (3 / 2) * (σ_ori * (-1 + 8 * 0) + 1)) = φ (13 / 2)
        rw [show σ_ori * (-1 + 8 * (0 : ℝ)) = -σ_ori by ring]
        exact hSeam_bot

      let γ_mid : ℝ → (Fin N_base → ℝ) :=
        fun t => φ (max (13 / 2 + (20 / 3) * t) (5 / 2 + 12 * t))
      let M_rep : ℝ × ℝ → (Fin N_base → ℝ) := fun p =>
        if p.2 ≤ 3 / 4 then φ (13 / 2 + (20 / 3) * p.2) else K (p.1, 4 * p.2 - 3)
      have hCont_Mrep : ContinuousOn M_rep Sq := by
        let S₁ : Set (ℝ × ℝ) := I ×ˢ Set.Icc (0 : ℝ) (3 / 4)
        let S₂ : Set (ℝ × ℝ) := I ×ˢ Set.Icc (3 / 4 : ℝ) 1
        have hSUnion : Sq = S₁ ∪ S₂ := by
          ext ⟨v, t⟩
          simp only [Sq, S₁, S₂, I, Set.mem_prod, Set.mem_Icc, Set.mem_union]
          constructor
          · rintro ⟨hv, ⟨ht0, ht1⟩⟩
            rcases le_total t (3 / 4) with hle | hge
            · exact Or.inl ⟨hv, ⟨ht0, hle⟩⟩
            · exact Or.inr ⟨hv, ⟨hge, ht1⟩⟩
          · rintro (⟨hv, ⟨ht0, ht1⟩⟩ | ⟨hv, ⟨ht0, ht1⟩⟩)
            · exact ⟨hv, ⟨ht0, by linarith⟩⟩
            · exact ⟨hv, ⟨by linarith, ht1⟩⟩
        have hCS1 : ContinuousOn M_rep S₁ := by
          have hfS1 : Continuous (fun p : ℝ × ℝ => φ (13 / 2 + (20 / 3) * p.2)) :=
            hφ_cont.comp (continuous_const.add (continuous_const.mul continuous_snd))
          exact hfS1.continuousOn.congr (fun p hp => if_pos hp.2.2)
        have hCS2 : ContinuousOn M_rep S₂ := by
          have hfS2 : Continuous (fun p : ℝ × ℝ => (p.1, (4 : ℝ) * p.2 - 3)) :=
            continuous_fst.prodMk ((continuous_const.mul continuous_snd).sub continuous_const)
          refine (hContK.comp hfS2.continuousOn
            (fun p hp => ⟨hp.1, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩)).congr ?_
          intro p hp
          dsimp only [M_rep, Function.comp_apply]
          split_ifs with hle
          · have ht : p.2 = 3 / 4 := le_antisymm hle hp.2.1
            rw [ht, show (13 / 2 : ℝ) + (20 / 3) * (3 / 4) = 23 / 2 by norm_num,
                show (4 : ℝ) * (3 / 4) - 3 = 0 by norm_num, (hK_v0 p.1 hp.1).symm]
          · rfl
        rw [hSUnion]
        exact hCS1.union_of_isClosed hCS2
          (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc)
      have hNull_mid : IsZHNullhomotopicLoopIn Y γ_mid := by
        refine hFreeTrans M_rep hCont_Mrep ?_ ?_ ?_ hNullR_sh
        · intro v hv t ht
          dsimp only [M_rep]
          split_ifs with hle
          · exact hφ_mem _
          · exact hMapsK v hv (4 * t - 3) ⟨by linarith [hle], by linarith [ht.2]⟩
        · intro t ht
          refine ⟨?_, ?_⟩
          · dsimp only [M_rep, γ_mid]
            split_ifs with hle
            · rw [max_eq_left (by linarith : (5 / 2 : ℝ) + 12 * t ≤ 13 / 2 + (20 / 3) * t)]
            · rw [(hEndK (4 * t - 3) ⟨by linarith [hle], by linarith [ht.2]⟩).1]
              have harg : (1 / 4 : ℝ) + (3 / 4) * (4 * t - 3) = 3 * t - 2 := by ring
              rw [harg]; dsimp only [γ_L, zhCandModelLoopLeft]
              rw [if_neg (by linarith : ¬ (3 * t - 2 ≤ 1 / 4))]
              change φ (7 / 2 + 4 * (3 * t - 2 - 1 / 4)) =
                φ (max (13 / 2 + (20 / 3) * t) (5 / 2 + 12 * t))
              rw [max_eq_right (by linarith : (13 / 2 : ℝ) + (20 / 3) * t ≤ 5 / 2 + 12 * t),
                  show (5 / 2 : ℝ) + 12 * t = (7 / 2 + 4 * (3 * t - 2 - 1 / 4)) + 8 by ring,
                  hφ_per]
          · dsimp only [M_rep, γ_R_sh, γ_R, zhCandModelLoopRight]
            by_cases ht0 : t = 0
            · rw [ht0,
                  if_pos (by norm_num : (0 : ℝ) ≤ 3 / 4),
                  if_pos (by norm_num : (0 : ℝ) ≤ 1 / 4),
                  zero_add,
                  if_neg (by norm_num : ¬ ((3 / 4 : ℝ) ≤ 1 / 2)),
                  if_pos (le_refl (3 / 4 : ℝ))]
              change φ (13 / 2 + (20 / 3) * 0) =
                φ (15 / 2 + (3 / 2) * (σ_ori * (5 - 8 * (3 / 4)) + 1))
              rw [show (13 / 2 : ℝ) + (20 / 3) * 0 = 13 / 2 by ring,
                  show σ_ori * (5 - 8 * (3 / 4 : ℝ)) = -σ_ori by ring]
              exact hSeam_bot.symm
            · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
              by_cases ht14 : t ≤ 1 / 4
              · rw [if_pos (by linarith : t ≤ 3 / 4), if_pos ht14,
                    if_neg (by linarith : ¬ (t + 3 / 4 ≤ 1 / 2)),
                    if_neg (by linarith : ¬ (t + 3 / 4 ≤ 3 / 4))]
                change φ (13 / 2 + (20 / 3) * t) = φ (13 / 2 + (20 / 3) * (t + 3 / 4 - 3 / 4))
                congr 1; ring
              · by_cases ht34 : t ≤ 3 / 4
                · rw [if_pos ht34, if_neg ht14, if_pos (by linarith : t - 1 / 4 ≤ 1 / 2)]
                  change φ (13 / 2 + (20 / 3) * t) = φ (13 / 2 + (20 / 3) * (t - 1 / 4 + 1 / 4))
                  congr 1; ring
                · rw [if_neg ht34, if_neg ht14,
                      if_neg (by linarith : ¬ (t - 1 / 4 ≤ 1 / 2)),
                      if_pos (by linarith [ht.2] : t - 1 / 4 ≤ 3 / 4),
                      (hEndK (4 * t - 3) ⟨by linarith [ht34], by linarith [ht.2]⟩).2]
                  have harg : (1 / 4 : ℝ) * (1 - (4 * t - 3)) = 1 - t := by ring
                  rw [harg]; dsimp only [γ_L, zhCandModelLoopLeft]
                  rw [if_pos (by linarith : 1 - t ≤ 1 / 4)]
                  change φ (15 / 2 + (3 / 2) * (σ_ori * (-1 + 8 * (1 - t)) + 1)) =
                    φ (15 / 2 + (3 / 2) * (σ_ori * (5 - 8 * (t - 1 / 4)) + 1))
                  congr 1; ring
        · intro v hv
          dsimp only [M_rep]
          rw [if_pos (by norm_num : (0 : ℝ) ≤ 3 / 4),
              if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 3 / 4)),
              mul_zero, add_zero, show (4 : ℝ) * 1 - 3 = 1 by norm_num, hK_v1 v hv]

      let M_perim : ℝ × ℝ → (Fin N_base → ℝ) := fun p =>
        φ ((1 - p.1) * (8 * p.2) + p.1 * max (13 / 2 + (20 / 3) * p.2) (5 / 2 + 12 * p.2))
      have hCont_Mperim : Continuous M_perim :=
        hφ_cont.comp (((continuous_const.sub continuous_fst).mul
          (continuous_const.mul continuous_snd)).add
          (continuous_fst.mul
            ((continuous_const.add (continuous_const.mul continuous_snd)).max
              (continuous_const.add (continuous_const.mul continuous_snd)))))
      have hNullOrig : IsZHNullhomotopicLoopIn Y (zhBicollarRimLoop V F_norm) := by
        refine hFreeTrans M_perim hCont_Mperim.continuousOn
          (fun _ _ _ _ => hφ_mem _) ?_ ?_ hNull_mid
        · intro t _
          dsimp only [M_perim, γ_mid, φ, zhBicollarRimLoop, γ_bdry]
          refine ⟨?_, ?_⟩
          · congr 3; ring
          · congr 3; ring
        · intro s _
          dsimp only [M_perim]
          have h0 : max ((13 / 2 : ℝ) + (20 / 3) * 0) (5 / 2 + 12 * 0) = 13 / 2 := by norm_num
          have h1 : max ((13 / 2 : ℝ) + (20 / 3) * 1) (5 / 2 + 12 * 1) = 29 / 2 := by norm_num
          rw [h0, h1,
              show (1 - s) * (8 * (0 : ℝ)) + s * (13 / 2) = (13 / 2) * s by ring,
              show (1 - s) * (8 * (1 : ℝ)) + s * (29 / 2) = (13 / 2) * s + 8 by ring,
              hφ_per]
      exact ((hImmIff F_norm [] _).mp hImmNorm).2 hNullOrig
    exact ⟨F_R, arcPairs_R, hLtR, (hImmIff F_R [] arcPairs_R).mpr ⟨hGeomR, hNotNullR⟩⟩
  · exact ⟨F_L, arcPairs_L, hLtL, (hImmIff F_L [] arcPairs_L).mpr ⟨hGeomL, hNullL⟩⟩


theorem zh_embedded_bicollar_slice_to_proper_disk : ∀ (N_base : ℕ) (M_carr M_bdry O_B : Set (Fin N_base → ℝ))
      (V : ZHLoopMan3 N_base)
      (F : R3 → (Fin V.n → ℝ)),
      IsValidZHLoopMan3 M_carr M_bdry V →
      ZHImmersedDiskBicollar O_B M_bdry V F [] [] →
      ZHProperEmbeddedDisk O_B M_bdry V :=
by
  classical
  intro N_base M_carr M_bdry O_B V F _hValid hImm
  obtain ⟨hCont_F, hMaps_F, ⟨cells, hPart, hAff_cells⟩, hProp_F, hRim_F, hEss_F,
    _hLoc, _hNoTriple, ⟨_, _, _, hSing_eq⟩⟩ := hImm
  have hSing_empty : diskSingSet F = ∅ := by
    simpa using hSing_eq
  have hMk0 : ∀ (p : ℝ × ℝ) (z : ℝ), (mkCubePt p z) 0 = p.1 := fun _ _ => rfl
  have hMk1 : ∀ (p : ℝ × ℝ) (z : ℝ), (mkCubePt p z) 1 = p.2 := fun _ _ => rfl
  have hMk2 : ∀ (p : ℝ × ℝ) (z : ℝ), (mkCubePt p z) 2 = z := fun _ _ => rfl
  have hMkInCube : ∀ p ∈ closedSquare2 1, mkCubePt p 0 ∈ closedCube3 1 := by
    intro p hp i
    fin_cases i
    · change |(mkCubePt p 0) 0| ≤ 1
      rw [hMk0]
      exact hp.1
    · change |(mkCubePt p 0) 1| ≤ 1
      rw [hMk1]
      exact hp.2
    · change |(mkCubePt p 0) 2| ≤ 1
      rw [hMk2]
      norm_num
  have hInnerSlice : ∀ (a : R3) (p : ℝ × ℝ),
      inner ℝ a (mkCubePt p 0) = a 0 * p.1 + a 1 * p.2 := by
    intro a p
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    change (mkCubePt p 0) 0 * a 0 + (mkCubePt p 0) 1 * a 1 + (mkCubePt p 0) 2 * a 2 =
      a 0 * p.1 + a 1 * p.2
    rw [hMk0, hMk1, hMk2]
    ring
  let L_slice : (ℝ × ℝ) →ₗ[ℝ] R3 :=
    { toFun := fun p => mkCubePt p 0
      map_add' := fun p q => by
        ext i
        fin_cases i <;> simp [mkCubePt, BraidClosure.mkR3]
      map_smul' := fun r p => by
        ext i
        fin_cases i <;> simp [mkCubePt, BraidClosure.mkR3] }
  have hCont_slice : Continuous (fun p : ℝ × ℝ => mkCubePt p 0) :=
    L_slice.continuous_of_finiteDimensional

  let g : ℝ × ℝ → (Fin V.n → ℝ) := fun p => F (mkCubePt p 0)
  have hCont_g : ContinuousOn g (closedSquare2 1) :=
    hCont_F.comp hCont_slice.continuousOn hMkInCube
  have hInj_g : Set.InjOn g (closedSquare2 1) := by
    intro p₁ hp₁ p₂ hp₂ hEq
    by_contra hp_ne
    have hmem : p₁ ∈ diskSingSet F := ⟨hp₁, p₂, hp₂, Ne.symm hp_ne, hEq⟩
    rw [hSing_empty] at hmem
    exact hmem
  have hMaps_g : Set.MapsTo g (closedSquare2 1) V.carrier :=
    fun p hp => hMaps_F (hMkInCube p hp)
  have hProp_g : ∀ p ∈ closedSquare2 1, g p ∈ V.bdryCarrier ↔ max (|p.1|) (|p.2|) = 1 := by
    intro p hp
    have h := hProp_F (mkCubePt p 0) (hMkInCube p hp)
    rwa [hMk0, hMk1] at h
  have hRim_g : ∀ p ∈ closedSquare2 1, max (|p.1|) (|p.2|) = 1 →
      g p ∉ V.newBdryCarrier ∧ V.baseMap (g p) ∈ O_B := by
    intro p hp hmax
    apply hRim_F (mkCubePt p 0) (hMkInCube p hp)
    rwa [hMk0, hMk1]

  have hTriBary : ∀ (A B C x : ℝ × ℝ),
      x ∈ triHull2D (A, B, C) ↔
        ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
          α • A + β • B + γ • C = x := by
    intro A B C x
    constructor
    · intro hx
      let S : Set (ℝ × ℝ) :=
        {y | ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
          α • A + β • B + γ • C = y}
      have hSub : ({A, B, C} : Set (ℝ × ℝ)) ⊆ S := by
        intro y hy
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        rcases hy with rfl | rfl | rfl
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      have hConv : Convex ℝ S := by
        rintro y₁ ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hsum₁, rfl⟩
               y₂ ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hsum₂, rfl⟩ u v hu hv huv
        refine ⟨u * α₁ + v * α₂, u * β₁ + v * β₂, u * γ₁ + v * γ₂,
          by positivity, by positivity, by positivity, ?_, ?_⟩
        · calc (u * α₁ + v * α₂) + (u * β₁ + v * β₂) + (u * γ₁ + v * γ₂)
              = u * (α₁ + β₁ + γ₁) + v * (α₂ + β₂ + γ₂) := by ring
            _ = u * 1 + v * 1 := by rw [hsum₁, hsum₂]
            _ = 1 := by linarith
        · ext <;> simp <;> ring
      exact convexHull_min hSub hConv hx
    · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
      have hA : A ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (by simp)
      have hB : B ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (by simp)
      have hC : C ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (by simp)
      have hConvH : Convex ℝ (triHull2D (A, B, C)) := convex_convexHull ℝ _
      by_cases hbg : β + γ = 0
      · have hb0 : β = 0 := by linarith
        have hc0 : γ = 0 := by linarith
        have ha1 : α = 1 := by linarith
        subst hb0 hc0 ha1
        simpa using hA
      · have hbg_pos : 0 < β + γ := lt_of_le_of_ne (by linarith) (Ne.symm hbg)
        have hbg_ne : β + γ ≠ 0 := ne_of_gt hbg_pos
        let Q : ℝ × ℝ := (β / (β + γ)) • B + (γ / (β + γ)) • C
        have hQ : Q ∈ triHull2D (A, B, C) := by
          refine hConvH hB hC (div_nonneg hβ (le_of_lt hbg_pos))
            (div_nonneg hγ (le_of_lt hbg_pos)) ?_
          rw [← add_div, div_self hbg_ne]
        have hAQ : α • A + (β + γ) • Q ∈ triHull2D (A, B, C) :=
          hConvH hA hQ hα (le_of_lt hbg_pos) (by linarith)
        have hEqQ : α • A + (β + γ) • Q = α • A + β • B + γ • C := by
          dsimp [Q]
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hbg_ne,
            mul_div_cancel₀ _ hbg_ne, add_assoc]
        rwa [hEqQ] at hAQ

  have hHalfConvLe : ∀ a₁ a₂ c : ℝ,
      Convex ℝ {p : ℝ × ℝ | a₁ * p.1 + a₂ * p.2 ≤ c} := by
    intro a₁ a₂ c p hp q hq u v hu hv huv
    change a₁ * (u * p.1 + v * q.1) + a₂ * (u * p.2 + v * q.2) ≤ c
    have hp' : a₁ * p.1 + a₂ * p.2 ≤ c := hp
    have hq' : a₁ * q.1 + a₂ * q.2 ≤ c := hq
    calc a₁ * (u * p.1 + v * q.1) + a₂ * (u * p.2 + v * q.2)
        = u * (a₁ * p.1 + a₂ * p.2) + v * (a₁ * q.1 + a₂ * q.2) := by ring
      _ ≤ u * c + v * c :=
          add_le_add (mul_le_mul_of_nonneg_left hp' hu) (mul_le_mul_of_nonneg_left hq' hv)
      _ = (u + v) * c := by ring
      _ = c := by rw [huv, one_mul]
  have hHalfConvGe : ∀ a₁ a₂ c : ℝ,
      Convex ℝ {p : ℝ × ℝ | c ≤ a₁ * p.1 + a₂ * p.2} := by
    intro a₁ a₂ c p hp q hq u v hu hv huv
    change c ≤ a₁ * (u * p.1 + v * q.1) + a₂ * (u * p.2 + v * q.2)
    have hp' : c ≤ a₁ * p.1 + a₂ * p.2 := hp
    have hq' : c ≤ a₁ * q.1 + a₂ * q.2 := hq
    calc c = (u + v) * c := by rw [huv, one_mul]
      _ = u * c + v * c := by ring
      _ ≤ u * (a₁ * p.1 + a₂ * p.2) + v * (a₁ * q.1 + a₂ * q.2) :=
          add_le_add (mul_le_mul_of_nonneg_left hp' hu) (mul_le_mul_of_nonneg_left hq' hv)
      _ = a₁ * (u * p.1 + v * q.1) + a₂ * (u * p.2 + v * q.2) := by ring
  have hHalfDisj : ∀ (X₁ X₂ : Set (ℝ × ℝ)) (a₁ a₂ c : ℝ),
      (∃ x₀ y₀ : ℝ × ℝ, a₁ * x₀.1 + a₂ * x₀.2 < a₁ * y₀.1 + a₂ * y₀.2) →
      (∀ p ∈ X₁, a₁ * p.1 + a₂ * p.2 ≤ c) →
      (∀ p ∈ X₂, c ≤ a₁ * p.1 + a₂ * p.2) →
      Disjoint (interior X₁) (interior X₂) := by
    rintro X₁ X₂ a₁ a₂ c ⟨x₀, y₀, hxy⟩ hX₁ hX₂
    rw [Set.disjoint_left]
    intro p hp₁ hp₂
    have ha_pos : 0 < a₁ ^ 2 + a₂ ^ 2 := by
      by_contra hle
      have ha1 : a₁ = 0 := by nlinarith [sq_nonneg a₁, sq_nonneg a₂]
      have ha2 : a₂ = 0 := by nlinarith [sq_nonneg a₁, sq_nonneg a₂]
      rw [ha1, ha2] at hxy
      linarith
    have hp_le : a₁ * p.1 + a₂ * p.2 ≤ c := hX₁ p (interior_subset hp₁)
    have hp_ge : c ≤ a₁ * p.1 + a₂ * p.2 := hX₂ p (interior_subset hp₂)
    have hp_eq : a₁ * p.1 + a₂ * p.2 = c := le_antisymm hp_le hp_ge
    obtain ⟨ε, hε_pos, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior p hp₁
    let M_n : ℝ := |a₁| + |a₂| + 1
    have hM_pos : 0 < M_n := by
      dsimp [M_n]
      linarith [abs_nonneg a₁, abs_nonneg a₂]
    let δ : ℝ := ε / (2 * M_n)
    have hδ_pos : 0 < δ := div_pos hε_pos (by linarith)
    let q : ℝ × ℝ := (p.1 + δ * a₁, p.2 + δ * a₂)
    have hδM : δ * M_n = ε / 2 := by
      dsimp [δ]
      calc ε / (2 * M_n) * M_n = (ε / 2) * (M_n / M_n) := by ring
        _ = ε / 2 := by rw [div_self (ne_of_gt hM_pos), mul_one]
    have hq_ball : q ∈ Metric.ball p ε := by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      dsimp [q]
      have h1 : |p.1 + δ * a₁ - p.1| < ε := by
        rw [add_sub_cancel_left, abs_mul, abs_of_pos hδ_pos]
        have hle1 : |a₁| ≤ M_n := by dsimp [M_n]; linarith [abs_nonneg a₂]
        have hmul1 : δ * |a₁| ≤ δ * M_n := mul_le_mul_of_nonneg_left hle1 (le_of_lt hδ_pos)
        linarith
      have h2 : |p.2 + δ * a₂ - p.2| < ε := by
        rw [add_sub_cancel_left, abs_mul, abs_of_pos hδ_pos]
        have hle2 : |a₂| ≤ M_n := by dsimp [M_n]; linarith [abs_nonneg a₁]
        have hmul2 : δ * |a₂| ≤ δ * M_n := mul_le_mul_of_nonneg_left hle2 (le_of_lt hδ_pos)
        linarith
      exact max_lt h1 h2
    have hq_le : a₁ * q.1 + a₂ * q.2 ≤ c := hX₁ q (interior_subset (hBall hq_ball))
    have hq_gt : c < a₁ * q.1 + a₂ * q.2 := by
      dsimp [q]
      have hprod : 0 < δ * (a₁ ^ 2 + a₂ ^ 2) := mul_pos hδ_pos ha_pos
      linarith [show a₁ * (p.1 + δ * a₁) + a₂ * (p.2 + δ * a₂) =
        (a₁ * p.1 + a₂ * p.2) + δ * (a₁ ^ 2 + a₂ ^ 2) by ring]
    linarith

  let rot2D : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
    fun T => (T.2.1, T.2.2, T.1)
  have hRotDet : ∀ T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      det2D ((rot2D T).2.1 - (rot2D T).1) ((rot2D T).2.2 - (rot2D T).1) =
        det2D (T.2.1 - T.1) (T.2.2 - T.1) := by
    intro T
    dsimp [rot2D, det2D]
    ring
  have hRotHull : ∀ T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      triHull2D (rot2D T) = triHull2D T := by
    intro T
    dsimp [rot2D, triHull2D]
    congr 1
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto

  let DisjIntRel : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → Prop :=
    fun S₁ S₂ => Disjoint (interior (triHull2D S₁)) (interior (triHull2D S₂))
  have hSplitEdge : ∀ (U V W : ℝ × ℝ) (θ : ℝ),
      0 < det2D (V - U) (W - U) →
      0 < θ → θ < 1 →
      let P : ℝ × ℝ := (1 - θ) • V + θ • W
      0 < det2D (V - U) (P - U) ∧
      0 < det2D (P - U) (W - U) ∧
      DisjIntRel (U, V, P) (U, P, W) ∧
      triHull2D (U, V, W) = triHull2D (U, V, P) ∪ triHull2D (U, P, W) := by
    intro U V W θ hDet hθ0 hθ1 P
    have h1θ : 0 < 1 - θ := by linarith
    have hDet1_eq : det2D (V - U) (P - U) = θ * det2D (V - U) (W - U) := by
      simp [P, det2D]
      ring
    have hDet2_eq : det2D (P - U) (W - U) = (1 - θ) * det2D (V - U) (W - U) := by
      simp [P, det2D]
      ring
    have hDet1 : 0 < det2D (V - U) (P - U) := by
      rw [hDet1_eq]
      exact mul_pos hθ0 hDet
    have hDet2 : 0 < det2D (P - U) (W - U) := by
      rw [hDet2_eq]
      exact mul_pos h1θ hDet
    have hDisj : DisjIntRel (U, V, P) (U, P, W) := by
      let a₁ : ℝ := -(P.2 - U.2)
      let a₂ : ℝ := P.1 - U.1
      let c : ℝ := a₁ * U.1 + a₂ * U.2
      have hChord : ∀ q : ℝ × ℝ, a₁ * q.1 + a₂ * q.2 - c = det2D (P - U) (q - U) := by
        intro q
        dsimp [a₁, a₂, c, det2D]
        ring
      have hValU : a₁ * U.1 + a₂ * U.2 = c := rfl
      have hValP : a₁ * P.1 + a₂ * P.2 = c := by
        have h := hChord P
        have h0 : det2D (P - U) (P - U) = 0 := by dsimp [det2D]; ring
        linarith
      have hValV : a₁ * V.1 + a₂ * V.2 < c := by
        have h := hChord V
        have hanti : det2D (P - U) (V - U) = -det2D (V - U) (P - U) := by dsimp [det2D]; ring
        linarith
      have hValW : c < a₁ * W.1 + a₂ * W.2 := by
        have h := hChord W
        linarith
      have hSub1 : triHull2D (U, V, P) ⊆ {q : ℝ × ℝ | a₁ * q.1 + a₂ * q.2 ≤ c} := by
        refine convexHull_min ?_ (hHalfConvLe a₁ a₂ c)
        intro q hq
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with rfl | rfl | rfl <;> change a₁ * _ + a₂ * _ ≤ c <;> linarith
      have hSub2 : triHull2D (U, P, W) ⊆ {q : ℝ × ℝ | c ≤ a₁ * q.1 + a₂ * q.2} := by
        refine convexHull_min ?_ (hHalfConvGe a₁ a₂ c)
        intro q hq
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with rfl | rfl | rfl <;> change c ≤ a₁ * _ + a₂ * _ <;> linarith
      exact hHalfDisj _ _ a₁ a₂ c ⟨V, W, by linarith⟩ hSub1 hSub2
    have hUnion : triHull2D (U, V, W) = triHull2D (U, V, P) ∪ triHull2D (U, P, W) := by
      apply Set.Subset.antisymm
      · intro x hx
        obtain ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩ := (hTriBary U V W x).mp hx
        rcases le_total (γ * (1 - θ)) (β * θ) with hle | hge
        · left
          rw [hTriBary]
          have hθ_ne : θ ≠ 0 := ne_of_gt hθ0
          refine ⟨α, β - (γ / θ) * (1 - θ), γ / θ, hα, ?_, div_nonneg hγ (le_of_lt hθ0), ?_, ?_⟩
          · have hrewrite : β - (γ / θ) * (1 - θ) = (β * θ - γ * (1 - θ)) / θ := by
              calc β - (γ / θ) * (1 - θ)
                  = β * (θ / θ) - (γ / θ) * (1 - θ) := by rw [div_self hθ_ne, mul_one]
                _ = (β * θ - γ * (1 - θ)) / θ := by ring
            rw [hrewrite]
            exact div_nonneg (by linarith) (le_of_lt hθ0)
          · calc α + (β - γ / θ * (1 - θ)) + γ / θ
                = α + β + (γ / θ) * θ := by ring
              _ = α + β + γ := by rw [div_mul_cancel₀ _ hθ_ne]
              _ = 1 := hsum
          · ext
            · dsimp [P]
              calc α * U.1 + (β - γ / θ * (1 - θ)) * V.1 +
                    γ / θ * ((1 - θ) * V.1 + θ * W.1)
                  = α * U.1 + β * V.1 + (γ / θ * θ) * W.1 := by ring
                _ = α * U.1 + β * V.1 + γ * W.1 := by rw [div_mul_cancel₀ _ hθ_ne]
            · dsimp [P]
              calc α * U.2 + (β - γ / θ * (1 - θ)) * V.2 +
                    γ / θ * ((1 - θ) * V.2 + θ * W.2)
                  = α * U.2 + β * V.2 + (γ / θ * θ) * W.2 := by ring
                _ = α * U.2 + β * V.2 + γ * W.2 := by rw [div_mul_cancel₀ _ hθ_ne]
        · right
          rw [hTriBary]
          have h1θ_ne : 1 - θ ≠ 0 := ne_of_gt h1θ
          refine ⟨α, β / (1 - θ), γ - (β / (1 - θ)) * θ, hα,
            div_nonneg hβ (le_of_lt h1θ), ?_, ?_, ?_⟩
          · have hrewrite : γ - (β / (1 - θ)) * θ = (γ * (1 - θ) - β * θ) / (1 - θ) := by
              calc γ - (β / (1 - θ)) * θ
                  = γ * ((1 - θ) / (1 - θ)) - (β / (1 - θ)) * θ := by rw [div_self h1θ_ne, mul_one]
                _ = (γ * (1 - θ) - β * θ) / (1 - θ) := by ring
            rw [hrewrite]
            exact div_nonneg (by linarith) (le_of_lt h1θ)
          · calc α + β / (1 - θ) + (γ - β / (1 - θ) * θ)
                = α + (β / (1 - θ)) * (1 - θ) + γ := by ring
              _ = α + β + γ := by rw [div_mul_cancel₀ _ h1θ_ne]
              _ = 1 := hsum
          · ext
            · dsimp [P]
              calc α * U.1 + β / (1 - θ) * ((1 - θ) * V.1 + θ * W.1) +
                    (γ - β / (1 - θ) * θ) * W.1
                  = α * U.1 + (β / (1 - θ) * (1 - θ)) * V.1 + γ * W.1 := by ring
                _ = α * U.1 + β * V.1 + γ * W.1 := by rw [div_mul_cancel₀ _ h1θ_ne]
            · dsimp [P]
              calc α * U.2 + β / (1 - θ) * ((1 - θ) * V.2 + θ * W.2) +
                    (γ - β / (1 - θ) * θ) * W.2
                  = α * U.2 + (β / (1 - θ) * (1 - θ)) * V.2 + γ * W.2 := by ring
                _ = α * U.2 + β * V.2 + γ * W.2 := by rw [div_mul_cancel₀ _ h1θ_ne]
      · have hU : U ∈ triHull2D (U, V, W) := subset_convexHull ℝ _ (by simp)
        have hV : V ∈ triHull2D (U, V, W) := subset_convexHull ℝ _ (by simp)
        have hW : W ∈ triHull2D (U, V, W) := subset_convexHull ℝ _ (by simp)
        have hP : P ∈ triHull2D (U, V, W) :=
          (convex_convexHull ℝ _) hV hW (le_of_lt h1θ) (le_of_lt hθ0) (by ring)
        have hSubL : triHull2D (U, V, P) ⊆ triHull2D (U, V, W) := by
          refine convexHull_min ?_ (convex_convexHull ℝ _)
          intro q hq
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
          rcases hq with rfl | rfl | rfl
          · exact hU
          · exact hV
          · exact hP
        have hSubR : triHull2D (U, P, W) ⊆ triHull2D (U, V, W) := by
          refine convexHull_min ?_ (convex_convexHull ℝ _)
          intro q hq
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
          rcases hq with rfl | rfl | rfl
          · exact hU
          · exact hP
          · exact hW
        exact Set.union_subset hSubL hSubR
    exact ⟨hDet1, hDet2, hDisj, hUnion⟩

  have hSignTriLe : ∀ (a₁ a₂ c : ℝ) (S : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      a₁ * S.1.1 + a₂ * S.1.2 ≤ c →
      a₁ * S.2.1.1 + a₂ * S.2.1.2 ≤ c →
      a₁ * S.2.2.1 + a₂ * S.2.2.2 ≤ c →
      ∀ p ∈ triHull2D S, a₁ * p.1 + a₂ * p.2 ≤ c := by
    intro a₁ a₂ c S h1 h2 h3
    refine convexHull_min ?_ (hHalfConvLe a₁ a₂ c)
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  have hSignTriGe : ∀ (a₁ a₂ c : ℝ) (S : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      c ≤ a₁ * S.1.1 + a₂ * S.1.2 →
      c ≤ a₁ * S.2.1.1 + a₂ * S.2.1.2 →
      c ≤ a₁ * S.2.2.1 + a₂ * S.2.2.2 →
      ∀ p ∈ triHull2D S, c ≤ a₁ * p.1 + a₂ * p.2 := by
    intro a₁ a₂ c S h1 h2 h3
    refine convexHull_min ?_ (hHalfConvGe a₁ a₂ c)
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  have hEdgeZero : ∀ (a₁ a₂ c : ℝ) (x y : ℝ × ℝ),
      let l : ℝ × ℝ → ℝ := fun p => a₁ * p.1 + a₂ * p.2 - c
      ((l x < 0 ∧ 0 < l y) ∨ (0 < l x ∧ l y < 0)) →
      ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ l ((1 - θ) • x + θ • y) = 0 := by
    intro a₁ a₂ c x y l hOpp
    have hl_aff : ∀ θ : ℝ, l ((1 - θ) • x + θ • y) = (1 - θ) * l x + θ * l y := by
      intro θ
      simp [l]
      ring
    rcases hOpp with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · have hdiff_pos : 0 < l y - l x := by linarith
      have hdiff_ne : l y - l x ≠ 0 := ne_of_gt hdiff_pos
      let θ : ℝ := (-l x) / (l y - l x)
      have hθ0 : 0 < θ := div_pos (by linarith) hdiff_pos
      have h1θ_eq : 1 - θ = l y / (l y - l x) := by
        dsimp [θ]
        calc 1 - (-l x) / (l y - l x)
            = (l y - l x) / (l y - l x) - (-l x) / (l y - l x) := by rw [div_self hdiff_ne]
          _ = l y / (l y - l x) := by ring
      have hθ1 : θ < 1 := by
        have : 0 < 1 - θ := by rw [h1θ_eq]; exact div_pos hy hdiff_pos
        linarith
      refine ⟨θ, hθ0, hθ1, ?_⟩
      rw [hl_aff, h1θ_eq]
      dsimp [θ]
      ring
    · have hdiff_pos : 0 < l x - l y := by linarith
      have hdiff_ne : l x - l y ≠ 0 := ne_of_gt hdiff_pos
      let θ : ℝ := l x / (l x - l y)
      have hθ0 : 0 < θ := div_pos hx hdiff_pos
      have h1θ_eq : 1 - θ = (-l y) / (l x - l y) := by
        dsimp [θ]
        calc 1 - l x / (l x - l y)
            = (l x - l y) / (l x - l y) - l x / (l x - l y) := by rw [div_self hdiff_ne]
          _ = (-l y) / (l x - l y) := by ring
      have hθ1 : θ < 1 := by
        have : 0 < 1 - θ := by rw [h1θ_eq]; exact div_pos (by linarith) hdiff_pos
        linarith
      refine ⟨θ, hθ0, hθ1, ?_⟩
      rw [hl_aff, h1θ_eq]
      dsimp [θ]
      ring

  let CutValid : ℝ → ℝ → ℝ → ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) →
      List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → Prop :=
    fun a₁ a₂ c T sub =>
      (∀ S ∈ sub, 0 < det2D (S.2.1 - S.1) (S.2.2 - S.1)) ∧
      List.Pairwise DisjIntRel sub ∧
      triHull2D T = {p : ℝ × ℝ | ∃ S ∈ sub, p ∈ triHull2D S} ∧
      (∀ S ∈ sub,
        (∀ p ∈ triHull2D S, a₁ * p.1 + a₂ * p.2 ≤ c) ∨
        (∀ p ∈ triHull2D S, c ≤ a₁ * p.1 + a₂ * p.2))
  have hCutRot : ∀ (a₁ a₂ c : ℝ) (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))
      (sub : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
      CutValid a₁ a₂ c (rot2D T) sub → CutValid a₁ a₂ c T sub := by
    rintro a₁ a₂ c T sub ⟨h1, h2, h3, h4⟩
    rw [hRotHull T] at h3
    exact ⟨h1, h2, h3, h4⟩
  have hCutZero : ∀ (a₁ a₂ c : ℝ) (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      let l : ℝ × ℝ → ℝ := fun p => a₁ * p.1 + a₂ * p.2 - c
      0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
      l T.1 = 0 →
      ((l T.2.1 < 0 ∧ 0 < l T.2.2) ∨ (0 < l T.2.1 ∧ l T.2.2 < 0)) →
      ∃ sub, CutValid a₁ a₂ c T sub := by
    intro a₁ a₂ c T l hDet hl1 hOpp
    obtain ⟨θ, hθ0, hθ1, hlP⟩ := hEdgeZero a₁ a₂ c T.2.1 T.2.2 hOpp
    let P : ℝ × ℝ := (1 - θ) • T.2.1 + θ • T.2.2
    have hP_zero : l P = 0 := hlP
    obtain ⟨hDet1, hDet2, hDisj12, hUnion⟩ := hSplitEdge T.1 T.2.1 T.2.2 θ hDet hθ0 hθ1
    let S₁ := (T.1, T.2.1, P)
    let S₂ := (T.1, P, T.2.2)
    refine ⟨[S₁, S₂], ?_, ?_, ?_, ?_⟩
    · intro S hS
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl | rfl
      · exact hDet1
      · exact hDet2
    · refine List.Pairwise.cons ?_ (List.pairwise_singleton _ _)
      intro X hX
      rw [List.mem_singleton.mp hX]
      exact hDisj12
    · rw [hUnion]
      ext p
      simp [S₁, S₂, P]
    · intro S hS
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hOpp with ⟨h21, h22⟩ | ⟨h21, h22⟩
      · rcases hS with rfl | rfl
        · left
          exact hSignTriLe a₁ a₂ c S₁ (by dsimp [l] at hl1; linarith)
            (by dsimp [l] at h21; linarith) (by dsimp [l] at hP_zero; linarith)
        · right
          exact hSignTriGe a₁ a₂ c S₂ (by dsimp [l] at hl1; linarith)
            (by dsimp [l] at hP_zero; linarith) (by dsimp [l] at h22; linarith)
      · rcases hS with rfl | rfl
        · right
          exact hSignTriGe a₁ a₂ c S₁ (by dsimp [l] at hl1; linarith)
            (by dsimp [l] at h21; linarith) (by dsimp [l] at hP_zero; linarith)
        · left
          exact hSignTriLe a₁ a₂ c S₂ (by dsimp [l] at hl1; linarith)
            (by dsimp [l] at hP_zero; linarith) (by dsimp [l] at h22; linarith)
  have hCutStrict : ∀ (a₁ a₂ c : ℝ) (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      let l : ℝ × ℝ → ℝ := fun p => a₁ * p.1 + a₂ * p.2 - c
      0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
      ((l T.1 < 0 ∧ 0 < l T.2.1 ∧ 0 < l T.2.2) ∨
       (0 < l T.1 ∧ l T.2.1 < 0 ∧ l T.2.2 < 0)) →
      ∃ sub, CutValid a₁ a₂ c T sub := by
    intro a₁ a₂ c T l hDet hStr
    have hOpp1 : (l T.1 < 0 ∧ 0 < l T.2.1) ∨ (0 < l T.1 ∧ l T.2.1 < 0) := by
      rcases hStr with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
    have hOpp2 : (l T.2.2 < 0 ∧ 0 < l T.1) ∨ (0 < l T.2.2 ∧ l T.1 < 0) := by
      rcases hStr with ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩
      · exact Or.inr ⟨h3, h1⟩
      · exact Or.inl ⟨h3, h1⟩
    obtain ⟨θ₁, hθ₁0, hθ₁1, hlP₁⟩ := hEdgeZero a₁ a₂ c T.1 T.2.1 hOpp1
    let P₁ : ℝ × ℝ := (1 - θ₁) • T.1 + θ₁ • T.2.1
    have hP₁_zero : l P₁ = 0 := hlP₁
    have hDet_rot2 : 0 < det2D (T.1 - T.2.2) (T.2.1 - T.2.2) := by
      have hr : det2D (T.1 - T.2.2) (T.2.1 - T.2.2) = det2D (T.2.1 - T.1) (T.2.2 - T.1) := by
        calc det2D (T.1 - T.2.2) (T.2.1 - T.2.2)
            = det2D ((rot2D (rot2D T)).2.1 - (rot2D (rot2D T)).1)
                ((rot2D (rot2D T)).2.2 - (rot2D (rot2D T)).1) := rfl
          _ = det2D ((rot2D T).2.1 - (rot2D T).1) ((rot2D T).2.2 - (rot2D T).1) :=
              hRotDet (rot2D T)
          _ = det2D (T.2.1 - T.1) (T.2.2 - T.1) := hRotDet T
      rwa [hr]
    obtain ⟨hDetM₁, hDetS₀, hDisjM₁S₀, hUnion1⟩ :=
      hSplitEdge T.2.2 T.1 T.2.1 θ₁ hDet_rot2 hθ₁0 hθ₁1
    let M₁ := (T.2.2, T.1, P₁)
    let S₀ := (T.2.2, P₁, T.2.1)
    obtain ⟨θ₂, hθ₂0, hθ₂1, hlP₂⟩ := hEdgeZero a₁ a₂ c T.2.2 T.1 hOpp2
    let P₂ : ℝ × ℝ := (1 - θ₂) • T.2.2 + θ₂ • T.1
    have hP₂_zero : l P₂ = 0 := hlP₂
    have hDet_M₁rot2 : 0 < det2D (T.2.2 - P₁) (T.1 - P₁) := by
      have hr : det2D (T.2.2 - P₁) (T.1 - P₁) = det2D (T.1 - T.2.2) (P₁ - T.2.2) := by
        calc det2D (T.2.2 - P₁) (T.1 - P₁)
            = det2D ((rot2D (rot2D M₁)).2.1 - (rot2D (rot2D M₁)).1)
                ((rot2D (rot2D M₁)).2.2 - (rot2D (rot2D M₁)).1) := rfl
          _ = det2D ((rot2D M₁).2.1 - (rot2D M₁).1) ((rot2D M₁).2.2 - (rot2D M₁).1) :=
              hRotDet (rot2D M₁)
          _ = det2D (T.1 - T.2.2) (P₁ - T.2.2) := hRotDet M₁
      rwa [hr]
    obtain ⟨hDetS₁, hDetS₂, hDisjS₁S₂, hUnion2⟩ :=
      hSplitEdge P₁ T.2.2 T.1 θ₂ hDet_M₁rot2 hθ₂0 hθ₂1
    let S₁ := (P₁, T.2.2, P₂)
    let S₂ := (P₁, P₂, T.1)
    have hHullT : triHull2D T = triHull2D (T.2.2, T.1, T.2.1) := by
      rw [← hRotHull T, ← hRotHull (rot2D T)]
    have hHullM₁ : triHull2D M₁ = triHull2D (P₁, T.2.2, T.1) := by
      rw [← hRotHull M₁, ← hRotHull (rot2D M₁)]
    have hSubS₁ : triHull2D S₁ ⊆ triHull2D M₁ := by
      rw [hHullM₁, hUnion2]
      exact Set.subset_union_left
    have hSubS₂ : triHull2D S₂ ⊆ triHull2D M₁ := by
      rw [hHullM₁, hUnion2]
      exact Set.subset_union_right
    have hDisjS₀S₁ : DisjIntRel S₀ S₁ :=
      Disjoint.mono le_rfl (interior_mono hSubS₁) hDisjM₁S₀.symm
    have hDisjS₀S₂ : DisjIntRel S₀ S₂ :=
      Disjoint.mono le_rfl (interior_mono hSubS₂) hDisjM₁S₀.symm
    refine ⟨[S₀, S₁, S₂], ?_, ?_, ?_, ?_⟩
    · intro S hS
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl | rfl | rfl
      · exact hDetS₀
      · exact hDetS₁
      · exact hDetS₂
    · refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.pairwise_singleton _ _))
      · intro X hX
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
        rcases hX with rfl | rfl
        · exact hDisjS₀S₁
        · exact hDisjS₀S₂
      · intro X hX
        rw [List.mem_singleton.mp hX]
        exact hDisjS₁S₂
    · rw [hHullT, hUnion1]
      change triHull2D M₁ ∪ triHull2D S₀ = _
      rw [hHullM₁, hUnion2]
      ext p
      simp only [Set.mem_union, Set.mem_setOf_eq, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_or_imp, exists_eq_left, S₀, S₁, S₂, P₁, P₂]
      tauto
    · intro S hS
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hStr with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · rcases hS with rfl | rfl | rfl
        · right
          exact hSignTriGe a₁ a₂ c S₀ (by dsimp [l] at h3; linarith)
            (by dsimp [l] at hP₁_zero; linarith) (by dsimp [l] at h2; linarith)
        · right
          exact hSignTriGe a₁ a₂ c S₁ (by dsimp [l] at hP₁_zero; linarith)
            (by dsimp [l] at h3; linarith) (by dsimp [l] at hP₂_zero; linarith)
        · left
          exact hSignTriLe a₁ a₂ c S₂ (by dsimp [l] at hP₁_zero; linarith)
            (by dsimp [l] at hP₂_zero; linarith) (by dsimp [l] at h1; linarith)
      · rcases hS with rfl | rfl | rfl
        · left
          exact hSignTriLe a₁ a₂ c S₀ (by dsimp [l] at h3; linarith)
            (by dsimp [l] at hP₁_zero; linarith) (by dsimp [l] at h2; linarith)
        · left
          exact hSignTriLe a₁ a₂ c S₁ (by dsimp [l] at hP₁_zero; linarith)
            (by dsimp [l] at h3; linarith) (by dsimp [l] at hP₂_zero; linarith)
        · right
          exact hSignTriGe a₁ a₂ c S₂ (by dsimp [l] at hP₁_zero; linarith)
            (by dsimp [l] at hP₂_zero; linarith) (by dsimp [l] at h1; linarith)
  have hCutOne : ∀ (a₁ a₂ c : ℝ) (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
      ∃ sub, CutValid a₁ a₂ c T sub := by
    intro a₁ a₂ c T hDet
    let l : ℝ × ℝ → ℝ := fun p => a₁ * p.1 + a₂ * p.2 - c
    by_cases hUn : (l T.1 ≤ 0 ∧ l T.2.1 ≤ 0 ∧ l T.2.2 ≤ 0) ∨
                   (0 ≤ l T.1 ∧ 0 ≤ l T.2.1 ∧ 0 ≤ l T.2.2)
    · refine ⟨[T], ?_, List.pairwise_singleton _ _, ?_, ?_⟩
      · intro S hS
        rw [List.mem_singleton.mp hS]
        exact hDet
      · ext p
        simp
      · intro S hS
        rw [List.mem_singleton.mp hS]
        rcases hUn with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · exact Or.inl (hSignTriLe a₁ a₂ c T (by dsimp [l] at h1; linarith)
            (by dsimp [l] at h2; linarith) (by dsimp [l] at h3; linarith))
        · exact Or.inr (hSignTriGe a₁ a₂ c T (by dsimp [l] at h1; linarith)
            (by dsimp [l] at h2; linarith) (by dsimp [l] at h3; linarith))
    · by_cases hz1 : l T.1 = 0
      · have hOpp : (l T.2.1 < 0 ∧ 0 < l T.2.2) ∨ (0 < l T.2.1 ∧ l T.2.2 < 0) := by
          rcases lt_trichotomy (l T.2.1) 0 with h2n | h2z | h2p <;>
            rcases lt_trichotomy (l T.2.2) 0 with h3n | h3z | h3p
          · exfalso; exact hUn (Or.inl ⟨by linarith, by linarith, by linarith⟩)
          · exfalso; exact hUn (Or.inl ⟨by linarith, by linarith, by linarith⟩)
          · exact Or.inl ⟨h2n, h3p⟩
          · exfalso; exact hUn (Or.inl ⟨by linarith, by linarith, by linarith⟩)
          · exfalso; exact hUn (Or.inl ⟨by linarith, by linarith, by linarith⟩)
          · exfalso; exact hUn (Or.inr ⟨by linarith, by linarith, by linarith⟩)
          · exact Or.inr ⟨h2p, h3n⟩
          · exfalso; exact hUn (Or.inr ⟨by linarith, by linarith, by linarith⟩)
          · exfalso; exact hUn (Or.inr ⟨by linarith, by linarith, by linarith⟩)
        exact hCutZero a₁ a₂ c T hDet hz1 hOpp
      · by_cases hz2 : l T.2.1 = 0
        · have hOpp : (l T.2.2 < 0 ∧ 0 < l T.1) ∨ (0 < l T.2.2 ∧ l T.1 < 0) := by
            rcases lt_or_gt_of_ne hz1 with h1n | h1p <;>
              rcases lt_trichotomy (l T.2.2) 0 with h3n | h3z | h3p
            · exfalso; exact hUn (Or.inl ⟨by linarith, by linarith, by linarith⟩)
            · exfalso; exact hUn (Or.inl ⟨by linarith, by linarith, by linarith⟩)
            · exact Or.inr ⟨h3p, h1n⟩
            · exact Or.inl ⟨h3n, h1p⟩
            · exfalso; exact hUn (Or.inr ⟨by linarith, by linarith, by linarith⟩)
            · exfalso; exact hUn (Or.inr ⟨by linarith, by linarith, by linarith⟩)
          have hDetR : 0 < det2D ((rot2D T).2.1 - (rot2D T).1) ((rot2D T).2.2 - (rot2D T).1) := by
            rwa [hRotDet T]
          obtain ⟨sub, hSub⟩ := hCutZero a₁ a₂ c (rot2D T) hDetR hz2 hOpp
          exact ⟨sub, hCutRot a₁ a₂ c T sub hSub⟩
        · by_cases hz3 : l T.2.2 = 0
          · have hOpp : (l T.1 < 0 ∧ 0 < l T.2.1) ∨ (0 < l T.1 ∧ l T.2.1 < 0) := by
              rcases lt_or_gt_of_ne hz1 with h1n | h1p <;>
                rcases lt_or_gt_of_ne hz2 with h2n | h2p
              · exfalso; exact hUn (Or.inl ⟨by linarith, by linarith, by linarith⟩)
              · exact Or.inl ⟨h1n, h2p⟩
              · exact Or.inr ⟨h1p, h2n⟩
              · exfalso; exact hUn (Or.inr ⟨by linarith, by linarith, by linarith⟩)
            have hDetRR : 0 < det2D ((rot2D (rot2D T)).2.1 - (rot2D (rot2D T)).1)
                ((rot2D (rot2D T)).2.2 - (rot2D (rot2D T)).1) := by
              rwa [hRotDet (rot2D T), hRotDet T]
            obtain ⟨sub, hSub⟩ := hCutZero a₁ a₂ c (rot2D (rot2D T)) hDetRR hz3 hOpp
            exact ⟨sub, hCutRot a₁ a₂ c T sub (hCutRot a₁ a₂ c (rot2D T) sub hSub)⟩
          · have hDetR : 0 < det2D ((rot2D T).2.1 - (rot2D T).1) ((rot2D T).2.2 - (rot2D T).1) := by
              rwa [hRotDet T]
            have hDetRR : 0 < det2D ((rot2D (rot2D T)).2.1 - (rot2D (rot2D T)).1)
                ((rot2D (rot2D T)).2.2 - (rot2D (rot2D T)).1) := by
              rwa [hRotDet (rot2D T)]
            rcases lt_or_gt_of_ne hz1 with h1n | h1p <;>
              rcases lt_or_gt_of_ne hz2 with h2n | h2p <;>
              rcases lt_or_gt_of_ne hz3 with h3n | h3p
            · exfalso; exact hUn (Or.inl ⟨by linarith, by linarith, by linarith⟩)
            · obtain ⟨sub, hSub⟩ := hCutStrict a₁ a₂ c (rot2D (rot2D T)) hDetRR
                (Or.inr ⟨h3p, h1n, h2n⟩)
              exact ⟨sub, hCutRot a₁ a₂ c T sub (hCutRot a₁ a₂ c (rot2D T) sub hSub)⟩
            · obtain ⟨sub, hSub⟩ := hCutStrict a₁ a₂ c (rot2D T) hDetR
                (Or.inr ⟨h2p, h3n, h1n⟩)
              exact ⟨sub, hCutRot a₁ a₂ c T sub hSub⟩
            · exact hCutStrict a₁ a₂ c T hDet (Or.inl ⟨h1n, h2p, h3p⟩)
            · exact hCutStrict a₁ a₂ c T hDet (Or.inr ⟨h1p, h2n, h3n⟩)
            · obtain ⟨sub, hSub⟩ := hCutStrict a₁ a₂ c (rot2D T) hDetR
                (Or.inl ⟨h2n, h3p, h1p⟩)
              exact ⟨sub, hCutRot a₁ a₂ c T sub hSub⟩
            · obtain ⟨sub, hSub⟩ := hCutStrict a₁ a₂ c (rot2D (rot2D T)) hDetRR
                (Or.inl ⟨h3n, h1p, h2p⟩)
              exact ⟨sub, hCutRot a₁ a₂ c T sub (hCutRot a₁ a₂ c (rot2D T) sub hSub)⟩
            · exfalso; exact hUn (Or.inr ⟨by linarith, by linarith, by linarith⟩)

  let v00 : ℝ × ℝ := (-1, -1)
  let v10 : ℝ × ℝ := (1, -1)
  let v11 : ℝ × ℝ := (1, 1)
  let v01 : ℝ × ℝ := (-1, 1)
  let B₁ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := (v00, v10, v11)
  let B₂ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := (v00, v11, v01)
  let baseTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) := [B₁, B₂]
  have hBaseDet : ∀ T ∈ baseTris, 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) := by
    intro T hT
    simp only [baseTris, List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl <;> dsimp [B₁, B₂, v00, v10, v11, v01, det2D] <;> norm_num
  have hBasePW : List.Pairwise DisjIntRel baseTris := by
    refine List.Pairwise.cons ?_ (List.pairwise_singleton _ _)
    intro X hX
    rw [List.mem_singleton.mp hX]
    refine hHalfDisj (triHull2D B₁) (triHull2D B₂) (-1) 1 0
      ⟨v10, v01, by norm_num [v10, v01]⟩ ?_ ?_
    · exact hSignTriLe (-1) 1 0 B₁ (by norm_num [B₁, v00])
        (by norm_num [B₁, v10]) (by norm_num [B₁, v11])
    · exact hSignTriGe (-1) 1 0 B₂ (by norm_num [B₂, v00])
        (by norm_num [B₂, v11]) (by norm_num [B₂, v01])
  have hConvSq : Convex ℝ (closedSquare2 1) := by
    intro p hp q hq u v hu hv huv
    constructor
    · calc |(u • p + v • q).1|
          = |u * p.1 + v * q.1| := rfl
        _ ≤ |u * p.1| + |v * q.1| := abs_add_le _ _
        _ = u * |p.1| + v * |q.1| := by rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
        _ ≤ u * 1 + v * 1 := add_le_add (mul_le_mul_of_nonneg_left hp.1 hu)
            (mul_le_mul_of_nonneg_left hq.1 hv)
        _ = 1 := by linarith
    · calc |(u • p + v • q).2|
          = |u * p.2 + v * q.2| := rfl
        _ ≤ |u * p.2| + |v * q.2| := abs_add_le _ _
        _ = u * |p.2| + v * |q.2| := by rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
        _ ≤ u * 1 + v * 1 := add_le_add (mul_le_mul_of_nonneg_left hp.2 hu)
            (mul_le_mul_of_nonneg_left hq.2 hv)
        _ = 1 := by linarith
  have hBaseCov : closedSquare2 1 = {p : ℝ × ℝ | ∃ T ∈ baseTris, p ∈ triHull2D T} := by
    apply Set.Subset.antisymm
    · intro p hp
      rcases abs_le.mp hp.1 with ⟨hp1_lo, hp1_hi⟩
      rcases abs_le.mp hp.2 with ⟨hp2_lo, hp2_hi⟩
      simp only [Set.mem_setOf_eq, baseTris, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_or_imp, exists_eq_left]
      rcases le_total p.2 p.1 with hle | hge
      · left
        rw [hTriBary]
        refine ⟨(1 - p.1) / 2, (p.1 - p.2) / 2, (1 + p.2) / 2,
          by linarith, by linarith, by linarith, by ring, ?_⟩
        ext <;> simp [v00, v10, v11] <;> ring
      · right
        rw [hTriBary]
        refine ⟨(1 - p.2) / 2, (1 + p.1) / 2, (p.2 - p.1) / 2,
          by linarith, by linarith, by linarith, by ring, ?_⟩
        ext <;> simp [v00, v11, v01] <;> ring
    · rintro p ⟨T, hT, hpT⟩
      simp only [baseTris, List.mem_cons, List.not_mem_nil, or_false] at hT
      rcases hT with rfl | rfl
      · refine convexHull_min ?_ hConvSq hpT
        intro q hq
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with rfl | rfl | rfl <;> norm_num [closedSquare2, B₁, v00, v10, v11]
      · refine convexHull_min ?_ hConvSq hpT
        intro q hq
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with rfl | rfl | rfl <;> norm_num [closedSquare2, B₂, v00, v11, v01]

  have hIndLines : ∀ L : List ((ℝ × ℝ) × ℝ),
      ∃ K : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        (∀ T ∈ K, 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1)) ∧
        List.Pairwise DisjIntRel K ∧
        closedSquare2 1 = {p : ℝ × ℝ | ∃ T ∈ K, p ∈ triHull2D T} ∧
        (∀ T ∈ K, ∀ q ∈ L,
          (∀ p ∈ triHull2D T, q.1.1 * p.1 + q.1.2 * p.2 ≤ q.2) ∨
          (∀ p ∈ triHull2D T, q.2 ≤ q.1.1 * p.1 + q.1.2 * p.2)) := by
    intro L
    induction L with
    | nil =>
      refine ⟨baseTris, hBaseDet, hBasePW, hBaseCov, ?_⟩
      intro _ _ _ hq
      cases hq
    | cons q₀ rest ih =>
      obtain ⟨K, hDetK, hPWK, hCovK, hSignK⟩ := ih
      let subFn : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
        fun T =>
          if h : 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) then
            Classical.choose (hCutOne q₀.1.1 q₀.1.2 q₀.2 T h)
          else
            [T]
      have hSubSpec : ∀ T ∈ K, CutValid q₀.1.1 q₀.1.2 q₀.2 T (subFn T) := by
        intro T hT
        have hpos : 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) := hDetK T hT
        dsimp [subFn]
        rw [dif_pos hpos]
        exact Classical.choose_spec (hCutOne q₀.1.1 q₀.1.2 q₀.2 T hpos)
      have hSubHullAll : ∀ (T S : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
          S ∈ subFn T → triHull2D S ⊆ triHull2D T := by
        intro T S hS
        dsimp [subFn] at hS
        split_ifs at hS with hpos
        · have hSpec := Classical.choose_spec (hCutOne q₀.1.1 q₀.1.2 q₀.2 T hpos)
          rw [hSpec.2.2.1]
          exact fun p hp => ⟨S, hS, hp⟩
        · rw [List.mem_singleton.mp hS]
      refine ⟨K.flatMap subFn, ?_, ?_, ?_, ?_⟩
      · intro S hS
        obtain ⟨T, hT, hST⟩ := List.mem_flatMap.mp hS
        exact (hSubSpec T hT).1 S hST
      · rw [List.pairwise_flatMap]
        refine ⟨fun T hT => (hSubSpec T hT).2.1, ?_⟩
        refine hPWK.imp ?_
        intro T₁ T₂ hDisj S₁ hS₁ S₂ hS₂
        exact Disjoint.mono (interior_mono (hSubHullAll T₁ S₁ hS₁))
          (interior_mono (hSubHullAll T₂ S₂ hS₂)) hDisj
      · rw [hCovK]
        ext p
        simp only [Set.mem_setOf_eq, List.mem_flatMap]
        constructor
        · rintro ⟨T, hT, hpT⟩
          rw [(hSubSpec T hT).2.2.1] at hpT
          obtain ⟨S, hST, hpS⟩ := hpT
          exact ⟨S, ⟨T, hT, hST⟩, hpS⟩
        · rintro ⟨S, ⟨T, hT, hST⟩, hpS⟩
          exact ⟨T, hT, hSubHullAll T S hST hpS⟩
      · intro S hS q hq
        obtain ⟨T, hT, hST⟩ := List.mem_flatMap.mp hS
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hq_rest
        · exact (hSubSpec T hT).2.2.2 S hST
        · rcases hSignK T hT q hq_rest with hle | hge
          · exact Or.inl (fun p hp => hle p (hSubHullAll T S hST hp))
          · exact Or.inr (fun p hp => hge p (hSubHullAll T S hST hp))

  let lines : List ((ℝ × ℝ) × ℝ) := (cells.flatten).map (fun q => ((q.1 0, q.1 1), q.2))
  obtain ⟨tris, hDetTris, hPWTris, hCovTris, hSignTris⟩ := hIndLines lines
  have hSqTri : IsSquareTri2 tris := by
    refine ⟨hDetTris, ?_, hCovTris⟩
    intro i j hij
    have hval_ne : i.val ≠ j.val := Fin.val_ne_of_ne hij
    have hPW_get := List.pairwise_iff_getElem.mp hPWTris
    rcases Nat.lt_or_gt_of_ne hval_ne with hlt | hgt
    · simpa using hPW_get i.val j.val i.isLt j.isLt hlt
    · simpa using (hPW_get j.val i.val j.isLt i.isLt hgt).symm

  refine ⟨tris, g, hSqTri, hCont_g, hInj_g, hMaps_g, ?_, hProp_g, hRim_g, hEss_F⟩
  intro T hT
  let c_T : ℝ × ℝ := (1 / 3 : ℝ) • T.1 + (1 / 3 : ℝ) • T.2.1 + (1 / 3 : ℝ) • T.2.2
  have hc_in_T : c_T ∈ triHull2D T := by
    rw [show T = (T.1, T.2.1, T.2.2) from rfl, hTriBary]
    exact ⟨1 / 3, 1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩
  have hc_in_sq : c_T ∈ closedSquare2 1 := by
    rw [hCovTris]
    exact ⟨T, hT, hc_in_T⟩
  have hc_in_cube : mkCubePt c_T 0 ∈ closedCube3 1 := hMkInCube c_T hc_in_sq
  rw [hPart.2.2] at hc_in_cube
  obtain ⟨H_star, hH_star, hc_in_H⟩ := hc_in_cube
  have hHullInCell : ∀ p ∈ triHull2D T, mkCubePt p 0 ∈ polyCellSet H_star := by
    intro p hp ac hac
    rw [hInnerSlice ac.1 p]
    have hac_flat : ac ∈ cells.flatten := List.mem_flatten.mpr ⟨H_star, hH_star, hac⟩
    have hac_line : ((ac.1 0, ac.1 1), ac.2) ∈ lines :=
      List.mem_map.mpr ⟨ac, hac_flat, rfl⟩
    rcases hSignTris T hT ((ac.1 0, ac.1 1), ac.2) hac_line with hle | hge
    · exact hle p hp
    · have hv1 : T.1 ∈ triHull2D T := subset_convexHull ℝ _ (by simp)
      have hv2 : T.2.1 ∈ triHull2D T := subset_convexHull ℝ _ (by simp)
      have hv3 : T.2.2 ∈ triHull2D T := subset_convexHull ℝ _ (by simp)
      have hge1 : ac.2 ≤ ac.1 0 * T.1.1 + ac.1 1 * T.1.2 := hge T.1 hv1
      have hge2 : ac.2 ≤ ac.1 0 * T.2.1.1 + ac.1 1 * T.2.1.2 := hge T.2.1 hv2
      have hge3 : ac.2 ≤ ac.1 0 * T.2.2.1 + ac.1 1 * T.2.2.2 := hge T.2.2 hv3
      have hc_le : ac.1 0 * c_T.1 + ac.1 1 * c_T.2 ≤ ac.2 := by
        have h := hc_in_H ac hac
        rwa [hInnerSlice ac.1 c_T] at h
      have hc_expand : ac.1 0 * c_T.1 + ac.1 1 * c_T.2 =
          ((ac.1 0 * T.1.1 + ac.1 1 * T.1.2) +
           (ac.1 0 * T.2.1.1 + ac.1 1 * T.2.1.2) +
           (ac.1 0 * T.2.2.1 + ac.1 1 * T.2.2.2)) / 3 := by
        simp [c_T]
        ring
      rw [hc_expand] at hc_le
      exact hSignTriLe (ac.1 0) (ac.1 1) ac.2 T
        (by linarith) (by linarith) (by linarith) p hp
  obtain ⟨⟨A_H, hEq_H⟩, ⟨t_V, ht_V, hSub_t⟩⟩ := hAff_cells H_star hH_star
  refine ⟨⟨A_H.comp L_slice.toAffineMap, ?_⟩, ⟨t_V, ht_V, ?_⟩⟩
  · intro p hp
    exact hEq_H (hHullInCell p hp)
  · rintro w ⟨p, hp, rfl⟩
    exact hSub_t ⟨mkCubePt p 0, hHullInCell p hp, rfl⟩


theorem zh_double_cover_disk_surgery_descent : ZHProperDiskBicollarProp →
    ∀ (N_base : ℕ) (M_carr M_bdry O_B : Set (Fin N_base → ℝ))
      (V V_tilde : ZHLoopMan3 N_base)
      (p_cov : Fin V_tilde.n → Fin V.n)
      (τ_cov : Fin V_tilde.n → Fin V_tilde.n),
      IsOpen O_B →
      IsValidZHLoopMan3 M_carr M_bdry V →
      IsValidZHLoopMan3 M_carr M_bdry V_tilde →
      IsZHZMod2DoubleCover V V_tilde p_cov τ_cov →
      ZHProperEmbeddedDisk O_B M_bdry V_tilde →
      ZHProperEmbeddedDisk O_B M_bdry V :=
by
  intro hBic N_base M_carr M_bdry O_B V V_tilde p_cov τ_cov hOpen hVal_V hVal_til hCov hEmb_til
  obtain ⟨F₀, cirPairs₀, arcPairs₀, hImm₀⟩ :=
    zh_double_cover_general_position_bicollar hBic N_base M_carr M_bdry O_B
      V V_tilde p_cov τ_cov hOpen hVal_V hVal_til hCov hEmb_til
  have hInd : ∀ c : ℕ,
      ∀ (F : R3 → (Fin V.n → ℝ))
        (cirPairs arcPairs : List (List (ℝ × ℝ) × List (ℝ × ℝ))),
        cirPairs.length + arcPairs.length = c →
        ZHImmersedDiskBicollar O_B M_bdry V F cirPairs arcPairs →
        ZHProperEmbeddedDisk O_B M_bdry V := by
    intro c
    refine @Nat.strongRecOn
      (fun c => ∀ (F : R3 → (Fin V.n → ℝ))
        (cirPairs arcPairs : List (List (ℝ × ℝ) × List (ℝ × ℝ))),
        cirPairs.length + arcPairs.length = c →
        ZHImmersedDiskBicollar O_B M_bdry V F cirPairs arcPairs →
        ZHProperEmbeddedDisk O_B M_bdry V)
      c (fun c ih F cirPairs arcPairs hc hImm => ?_)
    cases cirPairs with
    | cons cHead cTail =>
      obtain ⟨F', cirPairs', arcPairs', hLt, hImm'⟩ :=
        zh_innermost_double_circle_bicollar_surgery N_base M_carr M_bdry O_B V F
          (cHead :: cTail) arcPairs hOpen hVal_V hImm (List.cons_ne_nil _ _)
      have hLt_c : cirPairs'.length + arcPairs'.length < c := by omega
      exact ih (cirPairs'.length + arcPairs'.length) hLt_c F' cirPairs' arcPairs' rfl hImm'
    | nil =>
      cases arcPairs with
      | nil =>
        exact zh_embedded_bicollar_slice_to_proper_disk N_base M_carr M_bdry O_B V F hVal_V hImm
      | cons aHead aTail =>
        obtain ⟨F', arcPairs', hLt, hImm'⟩ :=
          zh_outermost_double_arc_bicollar_surgery N_base M_carr M_bdry O_B V F
            (aHead :: aTail) hOpen hVal_V hImm (List.cons_ne_nil _ _)
        have hLt_c : ([] : List (List (ℝ × ℝ) × List (ℝ × ℝ))).length + arcPairs'.length < c := by
          simp only [List.length_nil] at hc ⊢
          omega
        exact ih _ hLt_c F' [] arcPairs' rfl hImm'
  exact hInd (cirPairs₀.length + arcPairs₀.length) F₀ cirPairs₀ arcPairs₀ rfl hImm₀

