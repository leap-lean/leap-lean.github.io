import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part047
import Submission.ConwayDiagram.ZeroHandle.Part071
import Submission.ConwayDiagram.ZeroHandle.Part074
import Submission.ConwayDiagram.ZeroHandle.Part076

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem fc1spperm_presurgery_patch_carriers : FC1SPSquarePatchToolkit →
    ∀ (K₁ : ZHCombMan3)
      (X₀₁ C_star : Finset (Fin K₁.n))
      (E_safe : R3 → (Fin K₁.n → ℝ))
      (K' : ZHCombMan3)
      (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ))
      (C_star_ref : Finset (Fin K'.n)),
      (let S_all := surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁)
       let S_Cstar := surf2Carrier K₁.n ((fc1SurfTris K₁ X₀₁).filter (fun f => decide (f ⊆ C_star)))
       let A_open := E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 1 ∧ |q 2| < 1 / 2}
       let X₀_ref := fc1saX0Ref K₁ X₀₁ K' ι_ref
       let tris_pre := (fc1SurfTris K' X₀_ref).filter (fun f => decide (f ⊆ C_star_ref))
       let tris_rem := fc1sppermTrisRem K₁ X₀₁ C_star E_safe K' ι_ref C_star_ref
       let tris_A_left := fc1sppermTrisALeft K₁ X₀₁ E_safe K' ι_ref C_star_ref
       let tris_A_right := fc1sppermTrisARight K₁ X₀₁ E_safe K' ι_ref C_star_ref
       ContinuousOn E_safe (closedCube3 1) →
       Set.InjOn E_safe (closedCube3 1) →
       (∀ q ∈ closedCube3 1, max (|q 0|) (|q 1|) = 1 → E_safe q ∈ S_Cstar) →
       (∀ f' ∈ fc1SurfTris K' X₀_ref,
         ι_ref '' zhSimplexCarrier K'.n f' ⊆ S_all \ A_open ∨
         ι_ref '' zhSimplexCarrier K'.n f' ⊆ E_safe '' fc1spALeftDomSet ∨
         ι_ref '' zhSimplexCarrier K'.n f' ⊆ E_safe '' fc1spARightDomSet) →
       ι_ref '' surf2Carrier K'.n tris_pre = S_Cstar →
       (∀ f' : Finset (Fin K'.n),
         f' ∈ tris_pre ↔ f' ∈ fc1SurfTris K' X₀_ref ∧ ι_ref '' zhSimplexCarrier K'.n f' ⊆ S_Cstar) →
       tris_rem ≠ [] ∧
       ι_ref '' surf2Carrier K'.n tris_rem = S_Cstar \ A_open ∧
       ι_ref '' surf2Carrier K'.n tris_A_left = E_safe '' fc1spALeftDomSet ∧
       ι_ref '' surf2Carrier K'.n tris_A_right = E_safe '' fc1spARightDomSet) :=
by
  intro hTk K₁ X₀₁ C_star E_safe K' ι_ref C_star_ref
    S_all S_Cstar A_open X₀_ref tris_pre tris_rem tris_A_left tris_A_right
    hCont_Esafe hInj_Esafe hEsafe_SCstar hTri_3way hCarr_pre hPre_iff
  have hLim0 : ∀ {C : Set (Fin K₁.n → ℝ)} {g : ℝ → (Fin K₁.n → ℝ)},
      IsClosed C →
      ContinuousOn g (Set.Icc (0 : ℝ) (1 / 2)) →
      (∀ r ∈ Set.Ioo (0 : ℝ) (1 / 2), g r ∈ C) →
      g 0 ∈ C := by
    intro C g hClosed hCont hMaps
    have h0_cl : (0 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) (1 / 2)) := by
      rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1 / 2)]
      exact ⟨le_rfl, by norm_num⟩
    have hCwa : ContinuousWithinAt g (Set.Ioo (0 : ℝ) (1 / 2)) 0 :=
      (hCont 0 ⟨le_rfl, by norm_num⟩).mono Set.Ioo_subset_Icc_self
    have hMemCl : g 0 ∈ closure C := hCwa.mem_closure h0_cl hMaps
    rwa [hClosed.closure_eq] at hMemCl
  have hCompSimp : ∀ f : Finset (Fin K'.n), IsCompact (simplexCarrier K'.n f) := by
    intro f
    have hClosedSimp : IsClosed (simplexCarrier K'.n f) := by
      have hEq : simplexCarrier K'.n f =
          (⋂ i : Fin K'.n, {w : Fin K'.n → ℝ | 0 ≤ w i}) ∩
          {w : Fin K'.n → ℝ | ∑ i : Fin K'.n, w i = 1} ∩
          (⋂ i : Fin K'.n, ⋂ (_ : i ∉ f), {w : Fin K'.n → ℝ | w i = 0}) := by
        ext w
        simp [simplexCarrier, and_assoc]
      rw [hEq]
      refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i)
          continuous_const)).inter ?_
      exact isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply i) continuous_const
    let Q_unit : Set (Fin K'.n → ℝ) := Set.univ.pi (fun _ : Fin K'.n => Set.Icc (0 : ℝ) 1)
    have hCompQ : IsCompact Q_unit := isCompact_univ_pi (fun _ => isCompact_Icc)
    refine hCompQ.of_isClosed_subset hClosedSimp ?_
    intro w hw i _
    exact ⟨hw.1 i, hw.2.1 ▸ Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)⟩
  have hCompSurf : ∀ L : List (Finset (Fin K'.n)), IsCompact (surf2Carrier K'.n L) := by
    intro L
    induction L with
    | nil =>
      have hEmpty : surf2Carrier K'.n [] = ∅ := by
        ext w
        simp [surf2Carrier]
      rw [hEmpty]
      exact isCompact_empty
    | cons f tl ih =>
      have hCons : surf2Carrier K'.n (f :: tl) = simplexCarrier K'.n f ∪ surf2Carrier K'.n tl := by
        ext w
        simp [surf2Carrier, List.mem_cons, or_and_right, exists_or]
      rw [hCons]
      exact (hCompSimp f).union ih
  have hCont_ι : Continuous ι_ref := LinearMap.continuous_of_finiteDimensional ι_ref
  have hClosedCarr : ∀ L : List (Finset (Fin K'.n)), IsClosed (ι_ref '' surf2Carrier K'.n L) :=
    fun L => ((hCompSurf L).image hCont_ι).isClosed
  let C_rem : Set (Fin K₁.n → ℝ) := ι_ref '' surf2Carrier K'.n tris_rem
  let C_L : Set (Fin K₁.n → ℝ) := ι_ref '' surf2Carrier K'.n tris_A_left
  let C_R : Set (Fin K₁.n → ℝ) := ι_ref '' surf2Carrier K'.n tris_A_right
  have hClosed_rem : IsClosed C_rem := hClosedCarr tris_rem
  have hClosed_L : IsClosed C_L := hClosedCarr tris_A_left
  have hClosed_R : IsClosed C_R := hClosedCarr tris_A_right
  have hMem_rem : ∀ f' : Finset (Fin K'.n),
      f' ∈ tris_rem ↔ f' ∈ tris_pre ∧ ι_ref '' zhSimplexCarrier K'.n f' ⊆ S_Cstar \ A_open := by
    intro f'
    simp only [tris_rem, fc1sppermTrisRem, tris_pre, X₀_ref, S_Cstar, A_open,
      List.mem_filter, decide_eq_true_eq]
  have hMem_AL : ∀ f' : Finset (Fin K'.n),
      f' ∈ tris_A_left ↔
        f' ∈ tris_pre ∧ ι_ref '' zhSimplexCarrier K'.n f' ⊆ E_safe '' fc1spALeftDomSet := by
    intro f'
    simp only [tris_A_left, fc1sppermTrisALeft, tris_pre, X₀_ref,
      List.mem_filter, decide_eq_true_eq]
  have hMem_AR : ∀ f' : Finset (Fin K'.n),
      f' ∈ tris_A_right ↔
        f' ∈ tris_pre ∧ ι_ref '' zhSimplexCarrier K'.n f' ⊆ E_safe '' fc1spARightDomSet := by
    intro f'
    simp only [tris_A_right, fc1sppermTrisARight, tris_pre, X₀_ref,
      List.mem_filter, decide_eq_true_eq]
  have hSub_rem : C_rem ⊆ S_Cstar \ A_open := by
    rintro y ⟨w, ⟨f', hf', hw⟩, rfl⟩
    exact (hMem_rem f').mp hf' |>.2 ⟨w, hw, rfl⟩
  have hSub_L : C_L ⊆ E_safe '' fc1spALeftDomSet := by
    rintro y ⟨w, ⟨f', hf', hw⟩, rfl⟩
    exact (hMem_AL f').mp hf' |>.2 ⟨w, hw, rfl⟩
  have hSub_R : C_R ⊆ E_safe '' fc1spARightDomSet := by
    rintro y ⟨w, ⟨f', hf', hw⟩, rfl⟩
    exact (hMem_AR f').mp hf' |>.2 ⟨w, hw, rfl⟩
  have hCover : S_Cstar ⊆ C_rem ∪ C_L ∪ C_R := by
    intro y hy
    rw [← hCarr_pre] at hy
    rcases hy with ⟨w, ⟨f', hf'_pre, hw⟩, rfl⟩
    obtain ⟨hf'_surf, hf'_SC⟩ := (hPre_iff f').mp hf'_pre
    rcases hTri_3way f' hf'_surf with h1 | h2 | h3
    · left; left
      have hf'_rem : f' ∈ tris_rem := by
        refine (hMem_rem f').mpr ⟨hf'_pre, ?_⟩
        intro z hz
        exact ⟨hf'_SC hz, (h1 hz).2⟩
      exact ⟨w, ⟨f', hf'_rem, hw⟩, rfl⟩
    · left; right
      have hf'_AL : f' ∈ tris_A_left := (hMem_AL f').mpr ⟨hf'_pre, h2⟩
      exact ⟨w, ⟨f', hf'_AL, hw⟩, rfl⟩
    · right
      have hf'_AR : f' ∈ tris_A_right := (hMem_AR f').mpr ⟨hf'_pre, h3⟩
      exact ⟨w, ⟨f', hf'_AR, hw⟩, rfl⟩
  let A_closed_dom : Set R3 :=
    {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 1 ∧ |q 2| ≤ 1 / 2}
  have hOutInRem : ∀ z ∈ S_Cstar, z ∉ E_safe '' A_closed_dom → z ∈ C_rem := by
    intro z hz_SC hz_out
    rcases hCover hz_SC with (hz_rem | hz_L) | hz_R
    · exact hz_rem
    · exfalso
      rcases hSub_L hz_L with ⟨q, hq, hEq⟩
      exact hz_out ⟨q, ⟨hq.1, hq.2.1, hq.2.2.1⟩, hEq⟩
    · exfalso
      rcases hSub_R hz_R with ⟨q, hq, hEq⟩
      exact hz_out ⟨q, ⟨hq.1, hq.2.1, hq.2.2.1⟩, hEq⟩
  have hRev_rem : S_Cstar \ A_open ⊆ C_rem := by
    rintro y ⟨hy_SC, hy_notA⟩
    by_cases hy_dom : y ∈ E_safe '' A_closed_dom
    · rcases hy_dom with ⟨q₀, ⟨hq₀_cube, hq₀_max, hq₀_z_le⟩, rfl⟩
      have hq₀_z_eq : |q₀ 2| = 1 / 2 := by
        rcases lt_or_eq_of_le hq₀_z_le with hlt | heq
        · exfalso
          exact hy_notA ⟨q₀, ⟨hq₀_cube, hq₀_max, hlt⟩, rfl⟩
        · exact heq
      let γ_ray : ℝ → R3 := fun r => BraidClosure.mkR3 (q₀ 0) (q₀ 1) ((1 + r) * q₀ 2)
      have hγ_ray0 : γ_ray 0 = q₀ := by
        ext i
        fin_cases i <;> simp [γ_ray, BraidClosure.mkR3]
      have hCont_γray : Continuous γ_ray := by
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
        fin_cases i
        · exact continuous_const
        · exact continuous_const
        · exact (continuous_const.add continuous_id).mul continuous_const
      have hMaps_γray : Set.MapsTo γ_ray (Set.Icc (0 : ℝ) (1 / 2)) (closedCube3 1) := by
        rintro r ⟨hr0, hr1⟩ i
        fin_cases i
        · simpa [γ_ray, BraidClosure.mkR3] using hq₀_cube 0
        · simpa [γ_ray, BraidClosure.mkR3] using hq₀_cube 1
        · change |(1 + r) * q₀ 2| ≤ 1
          rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 1 + r), hq₀_z_eq]
          linarith
      let g_ray : ℝ → (Fin K₁.n → ℝ) := E_safe ∘ γ_ray
      have hCont_gray : ContinuousOn g_ray (Set.Icc (0 : ℝ) (1 / 2)) :=
        hCont_Esafe.comp hCont_γray.continuousOn hMaps_γray
      have hIoo_rem : ∀ r ∈ Set.Ioo (0 : ℝ) (1 / 2), g_ray r ∈ C_rem := by
        rintro r ⟨hr0, hr1⟩
        have hqr_cube : γ_ray r ∈ closedCube3 1 := hMaps_γray ⟨le_of_lt hr0, le_of_lt hr1⟩
        have hqr_max : max (|(γ_ray r) 0|) (|(γ_ray r) 1|) = 1 := by
          simpa [γ_ray, BraidClosure.mkR3] using hq₀_max
        have hqr_SC : g_ray r ∈ S_Cstar := hEsafe_SCstar (γ_ray r) hqr_cube hqr_max
        have hqr_z : 1 / 2 < |(γ_ray r) 2| := by
          change (1 / 2 : ℝ) < |(1 + r) * q₀ 2|
          rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 1 + r), hq₀_z_eq]
          linarith
        refine hOutInRem (g_ray r) hqr_SC ?_
        rintro ⟨q', ⟨hq'_cube, _, hq'_z⟩, hEq⟩
        have hq_eq : q' = γ_ray r := hInj_Esafe hq'_cube hqr_cube hEq
        rw [hq_eq] at hq'_z
        linarith
      have h0_mem : g_ray 0 ∈ C_rem := hLim0 hClosed_rem hCont_gray hIoo_rem
      simpa [g_ray, hγ_ray0] using h0_mem
    · exact hOutInRem y hy_SC hy_dom
  have hCarr_rem : ι_ref '' surf2Carrier K'.n tris_rem = S_Cstar \ A_open :=
    Set.Subset.antisymm hSub_rem hRev_rem
  have hNe_rem : tris_rem ≠ [] := by
    let q_anc : R3 := BraidClosure.mkR3 1 0 (3 / 4)
    have hq_anc_cube : q_anc ∈ closedCube3 1 := by
      intro i
      fin_cases i
      · simp [q_anc, BraidClosure.mkR3]
      · simp [q_anc, BraidClosure.mkR3]
      · simp [q_anc, BraidClosure.mkR3]
        norm_num
    have hq_anc_max : max (|q_anc 0|) (|q_anc 1|) = 1 := by
      change max |(1 : ℝ)| |(0 : ℝ)| = 1
      norm_num
    have hanc_SC : E_safe q_anc ∈ S_Cstar := hEsafe_SCstar q_anc hq_anc_cube hq_anc_max
    have hanc_notA : E_safe q_anc ∉ A_open := by
      rintro ⟨q', ⟨hq'_cube, _, hq'_z⟩, hEq⟩
      have hq_eq : q' = q_anc := hInj_Esafe hq'_cube hq_anc_cube hEq
      rw [hq_eq] at hq'_z
      change |(3 / 4 : ℝ)| < 1 / 2 at hq'_z
      norm_num at hq'_z
    have hanc_rem : E_safe q_anc ∈ ι_ref '' surf2Carrier K'.n tris_rem := by
      rw [hCarr_rem]
      exact ⟨hanc_SC, hanc_notA⟩
    intro hNil
    rw [hNil] at hanc_rem
    rcases hanc_rem with ⟨w, ⟨f, hf, _⟩, _⟩
    exact List.not_mem_nil hf
  have hCLeft_neg : ∀ u : ℝ, |u| < 1 → (fc1spCLeft u).1 < 0 := by
    intro u hu
    obtain ⟨hu_lo, hu_hi⟩ := abs_lt.mp hu
    by_cases h1 : u ≤ -(2 / 3 : ℝ)
    · simp only [fc1spCLeft, h1, ↓reduceIte]
      linarith
    · by_cases h2 : u ≤ (2 / 3 : ℝ)
      · simp only [fc1spCLeft, h1, h2, ↓reduceIte]
        norm_num
      · simp only [fc1spCLeft, h1, h2, ↓reduceIte]
        linarith
  rcases hTk.2.2.2.2 with ⟨_, hCont_LPsi, hMaps_LPhi, hMaps_LPsi, hLeft_L, _,
    _, hCont_RPsi, hMaps_RPhi, hMaps_RPsi, hLeft_R, _⟩
  have hRev_L : E_safe '' fc1spALeftDomSet ⊆ C_L := by
    rintro y ⟨q₀, hq₀, rfl⟩
    let p₀ : ℝ × ℝ := fc1spALeftPhi q₀
    have hp₀ : p₀ ∈ closedSquare2 1 := hMaps_LPhi hq₀
    let γ_p : ℝ → ℝ × ℝ := fun r => ((1 - r) * p₀.1, (1 - r) * p₀.2)
    have hγ_p0 : γ_p 0 = p₀ := by ext <;> simp [γ_p]
    have hCont_γp : Continuous γ_p :=
      (((continuous_const.sub continuous_id).mul continuous_const).prodMk
        ((continuous_const.sub continuous_id).mul continuous_const))
    have hMaps_γp : Set.MapsTo γ_p (Set.Icc (0 : ℝ) (1 / 2)) (closedSquare2 1) := by
      rintro r ⟨hr0, hr1⟩
      have h1r0 : 0 ≤ 1 - r := by linarith
      refine ⟨?_, ?_⟩
      · change |(1 - r) * p₀.1| ≤ 1
        rw [abs_mul, abs_of_nonneg h1r0]
        nlinarith [hp₀.1, abs_nonneg p₀.1]
      · change |(1 - r) * p₀.2| ≤ 1
        rw [abs_mul, abs_of_nonneg h1r0]
        nlinarith [hp₀.2, abs_nonneg p₀.2]
    have hMaps_LPsi_cube :
        Set.MapsTo (fc1spALeftPsi ∘ γ_p) (Set.Icc (0 : ℝ) (1 / 2)) (closedCube3 1) :=
      fun r hr => (hMaps_LPsi (hMaps_γp hr)).1
    let g_L : ℝ → (Fin K₁.n → ℝ) := E_safe ∘ (fc1spALeftPsi ∘ γ_p)
    have hCont_gL : ContinuousOn g_L (Set.Icc (0 : ℝ) (1 / 2)) :=
      hCont_Esafe.comp (hCont_LPsi.comp hCont_γp.continuousOn hMaps_γp) hMaps_LPsi_cube
    have hIoo_L : ∀ r ∈ Set.Ioo (0 : ℝ) (1 / 2), g_L r ∈ C_L := by
      rintro r ⟨hr0, hr1⟩
      have h1r0 : 0 ≤ 1 - r := by linarith
      have hp1_lt : |(γ_p r).1| < 1 := by
        change |(1 - r) * p₀.1| < 1
        rw [abs_mul, abs_of_nonneg h1r0]
        nlinarith [hp₀.1, abs_nonneg p₀.1]
      have hp2_lt : |(γ_p r).2| < 1 := by
        change |(1 - r) * p₀.2| < 1
        rw [abs_mul, abs_of_nonneg h1r0]
        nlinarith [hp₀.2, abs_nonneg p₀.2]
      let q_r : R3 := fc1spALeftPsi (γ_p r)
      have hq_r_dom : q_r ∈ fc1spALeftDomSet :=
        hMaps_LPsi (hMaps_γp ⟨le_of_lt hr0, le_of_lt hr1⟩)
      have hq_r_SC : g_L r ∈ S_Cstar :=
        hEsafe_SCstar q_r hq_r_dom.1 hq_r_dom.2.1
      have hq_r_z : |q_r 2| < 1 / 2 := by
        change |(1 / 2 : ℝ) * (γ_p r).2| < 1 / 2
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith
      have hq_r_x : q_r 0 < 0 := by
        change (fc1spCLeft (γ_p r).1).1 < 0
        exact hCLeft_neg (γ_p r).1 hp1_lt
      rcases hCover hq_r_SC with (h_rem | h_L) | h_R
      · exfalso
        exact (hSub_rem h_rem).2 ⟨q_r, ⟨hq_r_dom.1, hq_r_dom.2.1, hq_r_z⟩, rfl⟩
      · exact h_L
      · exfalso
        rcases hSub_R h_R with ⟨q', hq', hEq⟩
        have hq_eq : q' = q_r := hInj_Esafe hq'.1 hq_r_dom.1 hEq
        have hq'_x : 0 ≤ q' 0 := hq'.2.2.2
        rw [hq_eq] at hq'_x
        linarith
    have h0_mem : g_L 0 ∈ C_L := hLim0 hClosed_L hCont_gL hIoo_L
    have hgL0 : g_L 0 = E_safe q₀ := by
      change E_safe (fc1spALeftPsi (γ_p 0)) = E_safe q₀
      rw [hγ_p0, hLeft_L q₀ hq₀]
    rwa [hgL0] at h0_mem
  have hCarr_AL : ι_ref '' surf2Carrier K'.n tris_A_left = E_safe '' fc1spALeftDomSet :=
    Set.Subset.antisymm hSub_L hRev_L
  have hRev_R : E_safe '' fc1spARightDomSet ⊆ C_R := by
    rintro y ⟨q₀, hq₀, rfl⟩
    let p₀ : ℝ × ℝ := fc1spARightPhi q₀
    have hp₀ : p₀ ∈ closedSquare2 1 := hMaps_RPhi hq₀
    let γ_p : ℝ → ℝ × ℝ := fun r => ((1 - r) * p₀.1, (1 - r) * p₀.2)
    have hγ_p0 : γ_p 0 = p₀ := by ext <;> simp [γ_p]
    have hCont_γp : Continuous γ_p :=
      (((continuous_const.sub continuous_id).mul continuous_const).prodMk
        ((continuous_const.sub continuous_id).mul continuous_const))
    have hMaps_γp : Set.MapsTo γ_p (Set.Icc (0 : ℝ) (1 / 2)) (closedSquare2 1) := by
      rintro r ⟨hr0, hr1⟩
      have h1r0 : 0 ≤ 1 - r := by linarith
      refine ⟨?_, ?_⟩
      · change |(1 - r) * p₀.1| ≤ 1
        rw [abs_mul, abs_of_nonneg h1r0]
        nlinarith [hp₀.1, abs_nonneg p₀.1]
      · change |(1 - r) * p₀.2| ≤ 1
        rw [abs_mul, abs_of_nonneg h1r0]
        nlinarith [hp₀.2, abs_nonneg p₀.2]
    have hMaps_RPsi_cube :
        Set.MapsTo (fc1spARightPsi ∘ γ_p) (Set.Icc (0 : ℝ) (1 / 2)) (closedCube3 1) :=
      fun r hr => (hMaps_RPsi (hMaps_γp hr)).1
    let g_R : ℝ → (Fin K₁.n → ℝ) := E_safe ∘ (fc1spARightPsi ∘ γ_p)
    have hCont_gR : ContinuousOn g_R (Set.Icc (0 : ℝ) (1 / 2)) :=
      hCont_Esafe.comp (hCont_RPsi.comp hCont_γp.continuousOn hMaps_γp) hMaps_RPsi_cube
    have hIoo_R : ∀ r ∈ Set.Ioo (0 : ℝ) (1 / 2), g_R r ∈ C_R := by
      rintro r ⟨hr0, hr1⟩
      have h1r0 : 0 ≤ 1 - r := by linarith
      have hp1_lt : |(γ_p r).1| < 1 := by
        change |(1 - r) * p₀.1| < 1
        rw [abs_mul, abs_of_nonneg h1r0]
        nlinarith [hp₀.1, abs_nonneg p₀.1]
      have hp2_lt : |(γ_p r).2| < 1 := by
        change |(1 - r) * p₀.2| < 1
        rw [abs_mul, abs_of_nonneg h1r0]
        nlinarith [hp₀.2, abs_nonneg p₀.2]
      let q_r : R3 := fc1spARightPsi (γ_p r)
      have hq_r_dom : q_r ∈ fc1spARightDomSet :=
        hMaps_RPsi (hMaps_γp ⟨le_of_lt hr0, le_of_lt hr1⟩)
      have hq_r_SC : g_R r ∈ S_Cstar :=
        hEsafe_SCstar q_r hq_r_dom.1 hq_r_dom.2.1
      have hq_r_z : |q_r 2| < 1 / 2 := by
        change |(1 / 2 : ℝ) * (γ_p r).2| < 1 / 2
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith
      have hq_r_x : 0 < q_r 0 := by
        change 0 < -(fc1spCLeft (γ_p r).1).1
        linarith [hCLeft_neg (γ_p r).1 hp1_lt]
      rcases hCover hq_r_SC with (h_rem | h_L) | h_R
      · exfalso
        exact (hSub_rem h_rem).2 ⟨q_r, ⟨hq_r_dom.1, hq_r_dom.2.1, hq_r_z⟩, rfl⟩
      · exfalso
        rcases hSub_L h_L with ⟨q', hq', hEq⟩
        have hq_eq : q' = q_r := hInj_Esafe hq'.1 hq_r_dom.1 hEq
        have hq'_x : q' 0 ≤ 0 := hq'.2.2.2
        rw [hq_eq] at hq'_x
        linarith
      · exact h_R
    have h0_mem : g_R 0 ∈ C_R := hLim0 hClosed_R hCont_gR hIoo_R
    have hgR0 : g_R 0 = E_safe q₀ := by
      change E_safe (fc1spARightPsi (γ_p 0)) = E_safe q₀
      rw [hγ_p0, hLeft_R q₀ hq₀]
    rwa [hgR0] at h0_mem
  have hCarr_AR : ι_ref '' surf2Carrier K'.n tris_A_right = E_safe '' fc1spARightDomSet :=
    Set.Subset.antisymm hSub_R hRev_R
  exact ⟨hNe_rem, hCarr_rem, hCarr_AL, hCarr_AR⟩


theorem fc1spperm_sliver_safe_carriers_and_splits : FC1SPSquarePatchToolkit →
    (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
    ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (K₁ : ZHCombMan3)
      (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus₁ X₀₁ : Finset (Fin K₁.n))
      (σ₁ : Fin K₁.n → ℤ)
      (W₁ : List (Fin K₁.n))
      (C_star : Finset (Fin K₁.n))
      (ε_star : ℤ)
      (α₁ η_col δ_sep : ℝ)
      (E_safe : R3 → (Fin K₁.n → ℝ))
      (cells_E : List PolyCell3)
      (t_of_cell : PolyCell3 → (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n))
      (δ_fine : ℝ)
      (M_grid : ℕ)
      (ℒ : List (Fin K₁.n → ℝ))
      (K' : ZHCombMan3)
      (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus_K' : Finset (Fin K'.n))
      (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ))
      (C_star_ref : Finset (Fin K'.n)),
      IsFC1SliceState W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁ →
      FC1SSafe2HandleSpec W₁₁ t₀ K₁ ι₁ X₀₁ σ₁ C_star ε_star
        α₁ η_col δ_sep E_safe cells_E t_of_cell →
      FC1SABdryPreservingArrSpec W₁₁ t₀ K₁ ι₁ f_minus₁ δ_fine
        (fc1saHandleFuncs E_safe cells_E t_of_cell)
        M_grid ℒ K' ι_K' f_minus_K' ι_ref →
      FC1SASurgeryCoreSpec W₁₁ t₀ K₁ X₀₁ σ₁ ε_star η_col E_safe K' ι_K' ι_ref →
      (let X₀_ref := fc1saX0Ref K₁ X₀₁ K' ι_ref
       let X₀' := fc1saX0Prime K₁ X₀₁ E_safe K' ι_ref
       let S_Cstar := surf2Carrier K₁.n ((fc1SurfTris K₁ X₀₁).filter (fun f => decide (f ⊆ C_star)))
       let A_open := E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 1 ∧ |q 2| < 1 / 2}
       let D_neg := E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ q 2 = -(1 / 2 : ℝ)}
       let D_pos := E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ q 2 = (1 / 2 : ℝ)}
       let postComps := (fc1SurfComps K' X₀').filter
         (fun C' => C' ∉ (fc1SurfComps K' X₀_ref).erase C_star_ref)
       let tris_pre := (fc1SurfTris K' X₀_ref).filter (fun f => decide (f ⊆ C_star_ref))
       let tris_post := (fc1SurfTris K' X₀').filter
         (fun f => decide (∃ C' ∈ postComps, f ⊆ C'))
       let tris_rem := fc1sppermTrisRem K₁ X₀₁ C_star E_safe K' ι_ref C_star_ref
       let tris_A_left := fc1sppermTrisALeft K₁ X₀₁ E_safe K' ι_ref C_star_ref
       let tris_A_right := fc1sppermTrisARight K₁ X₀₁ E_safe K' ι_ref C_star_ref
       let tris_D_neg := fc1sppermTrisDNeg K₁ X₀₁ E_safe K' ι_ref
       let tris_D_pos := fc1sppermTrisDPos K₁ X₀₁ E_safe K' ι_ref
       C_star_ref ∈ fc1SurfComps K' X₀_ref →
       ι_ref '' surf2Carrier K'.n tris_pre = S_Cstar →
       (∀ f' : Finset (Fin K'.n),
         f' ∈ tris_pre ↔ f' ∈ fc1SurfTris K' X₀_ref ∧ ι_ref '' zhSimplexCarrier K'.n f' ⊆ S_Cstar) →
       (∀ f' : Finset (Fin K'.n),
         f' ∈ tris_post ↔
           f' ∈ fc1SurfTris K' X₀' ∧
           ι_ref '' zhSimplexCarrier K'.n f' ⊆ (S_Cstar \ A_open) ∪ D_neg ∪ D_pos) →
       IsClosedCombSurf2 K'.n tris_pre ∧
       IsClosedCombSurf2 K'.n tris_post ∧
       surf2Carrier K'.n tris_pre ⊆ K'.carrier ∧
       surf2Carrier K'.n tris_post ⊆ K'.carrier ∧
       surf2Carrier K'.n tris_rem ⊆ K'.carrier ∧
       surf2Carrier K'.n tris_D_neg ⊆ K'.carrier ∧
       surf2Carrier K'.n tris_D_pos ⊆ K'.carrier ∧
       (∀ f ∈ tris_D_neg, ∃ t' ∈ K'.tets, f ⊆ zhTetFinset t') ∧
       (∀ f ∈ tris_A_left, ∃ t' ∈ K'.tets, f ⊆ zhTetFinset t') ∧
       List.Perm tris_pre (tris_rem ++ (tris_A_left ++ tris_A_right)) ∧
       List.Perm tris_post (tris_rem ++ (tris_D_neg ++ tris_D_pos)) ∧
       Disjoint (surf2Verts K'.n tris_D_neg) (surf2Verts K'.n tris_D_pos) ∧
       Disjoint tris_A_left.toFinset tris_A_right.toFinset ∧
       tris_rem ≠ [] ∧
       ι_ref '' surf2Carrier K'.n tris_rem = S_Cstar \ A_open ∧
       ι_ref '' surf2Carrier K'.n tris_A_left = E_safe '' fc1spALeftDomSet ∧
       ι_ref '' surf2Carrier K'.n tris_A_right = E_safe '' fc1spARightDomSet ∧
       ι_ref '' surf2Carrier K'.n tris_D_neg = D_neg ∧
       ι_ref '' surf2Carrier K'.n tris_D_pos = D_pos) :=
by
  intro hTk hArr W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁ C_star ε_star α₁ η_col δ_sep
    E_safe cells_E t_of_cell δ_fine M_grid ℒ K' ι_K' f_minus_K' ι_ref C_star_ref
    hState₁ hSafe hArrFine hCore
  dsimp only
  intro hCstar_ref hCarr_pre hPre_iff hPost_iff
  obtain ⟨δ_surg_cell, _, hCellInvSpec⟩ :=
    fc1sa_cell_inv_and_surg_scale W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁
      C_star ε_star α₁ η_col δ_sep E_safe cells_E t_of_cell hState₁ hSafe
  rcases id hState₁.1 with ⟨hK1_tets_ne, hK1_nodup, hK1_card4, hK1_vert, _⟩
  rcases id hSafe with ⟨_, _, _, _, _, _, hCont_Esafe, hInj_Esafe, _, _, _, _,
      hEsafe_Sall, hEsafe_SCstar, _, _, _⟩
  rcases id hArrFine with ⟨_, hM_grid, hCoord_in_L, _, _, hInj_ref, _⟩
  rcases id hCore with ⟨hSurf_X0p, _, _, _, _, _, _, _, _, hSurf_X0ref, _, _,
      hTris_X0ref_iff, _, hTris_X0p_iff, _, hTri_X0ref_3way, _⟩
  have hM_cast : (1 : ℝ) ≤ (M_grid : ℝ) := Nat.one_le_cast.mpr hM_grid
  have h67 : (6 : ℝ) < (7 : ℝ) * (M_grid : ℝ) := by linarith
  have hGlueSpec : FC1SBLocalArrGlueSpec K₁ 7 M_grid ℒ :=
    fc1sb_local_arr_faces_and_bary_glue K₁ 7 M_grid ℒ hArr
      hK1_tets_ne hK1_nodup hK1_card4 hK1_vert (by norm_num) hM_grid h67 hCoord_in_L
  obtain ⟨hSubK_Dneg, hSubK_Dpos, hTet_Dneg, hDisj_VD, hCarr_Dneg, hCarr_Dpos⟩ :=
    fc1spperm_cap_arr_sliver_safe_carriers hArr W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ C_star
      σ₁ ε_star α₁ η_col δ_sep E_safe cells_E t_of_cell δ_surg_cell δ_fine
      M_grid ℒ K' ι_K' f_minus_K' ι_ref
      hK1_card4 hSafe hCellInvSpec hGlueSpec hArrFine hCore
  obtain ⟨hClosed_pre, hClosed_post, hSubK_pre, hSubK_post, hSubK_rem,
      hTet_AL, hPerm_pre, hPerm_post, hDisj_LR⟩ :=
    fc1spperm_clopen_surf_and_three_way_splits hTk K₁ X₀₁ C_star E_safe K' ι_ref C_star_ref
      hInj_ref hCont_Esafe hInj_Esafe hEsafe_Sall hEsafe_SCstar
      hSurf_X0ref hSurf_X0p hTris_X0ref_iff hTris_X0p_iff hTri_X0ref_3way
      hCstar_ref hCarr_pre hPre_iff hPost_iff
  obtain ⟨hNe_rem, hCarr_rem, hCarr_AL, hCarr_AR⟩ :=
    fc1spperm_presurgery_patch_carriers hTk K₁ X₀₁ C_star E_safe K' ι_ref C_star_ref
      hCont_Esafe hInj_Esafe hEsafe_SCstar hTri_X0ref_3way hCarr_pre hPre_iff
  exact ⟨hClosed_pre, hClosed_post, hSubK_pre, hSubK_post, hSubK_rem,
    hSubK_Dneg, hSubK_Dpos, hTet_Dneg, hTet_AL, hPerm_pre, hPerm_post,
    hDisj_VD, hDisj_LR, hNe_rem, hCarr_rem, hCarr_AL, hCarr_AR,
    hCarr_Dneg, hCarr_Dpos⟩


theorem fc1spperm_patches_rims_and_seams : FC1SPSquarePatchToolkit →
    ∀ (K₁ : ZHCombMan3)
      (X₀₁ C_star : Finset (Fin K₁.n))
      (E_safe : R3 → (Fin K₁.n → ℝ))
      (K' : ZHCombMan3)
      (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ))
      (tris_pre tris_post tris_rem tris_A_left tris_A_right tris_D_neg tris_D_pos :
        List (Finset (Fin K'.n))),
      (let S_Cstar := surf2Carrier K₁.n ((fc1SurfTris K₁ X₀₁).filter (fun f => decide (f ⊆ C_star)))
       let A_open := E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 1 ∧ |q 2| < 1 / 2}
       let D_neg := E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ q 2 = -(1 / 2 : ℝ)}
       let D_pos := E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ q 2 = (1 / 2 : ℝ)}
       Set.InjOn ι_ref K'.carrier →
       ContinuousOn E_safe (closedCube3 1) →
       Set.InjOn E_safe (closedCube3 1) →
       (∀ q ∈ closedCube3 1, max (|q 0|) (|q 1|) = 1 → E_safe q ∈ S_Cstar) →
       IsClosedCombSurf2 K'.n tris_pre →
       IsClosedCombSurf2 K'.n tris_post →
       surf2Carrier K'.n tris_pre ⊆ K'.carrier →
       surf2Carrier K'.n tris_post ⊆ K'.carrier →
       List.Perm tris_pre (tris_rem ++ (tris_A_left ++ tris_A_right)) →
       List.Perm tris_post (tris_rem ++ (tris_D_neg ++ tris_D_pos)) →
       Disjoint (surf2Verts K'.n tris_D_neg) (surf2Verts K'.n tris_D_pos) →
       ι_ref '' surf2Carrier K'.n tris_rem = S_Cstar \ A_open →
       ι_ref '' surf2Carrier K'.n tris_A_left = E_safe '' fc1spALeftDomSet →
       ι_ref '' surf2Carrier K'.n tris_A_right = E_safe '' fc1spARightDomSet →
       ι_ref '' surf2Carrier K'.n tris_D_neg = D_neg →
       ι_ref '' surf2Carrier K'.n tris_D_pos = D_pos →
       ∃ (R_neg R_pos I₁ I₂ : Finset (Finset (Fin K'.n))),
         IsFC1SContractiblePatch K'.n tris_D_neg ∧
         IsFC1SContractiblePatch K'.n tris_D_pos ∧
         IsFC1SContractiblePatch K'.n tris_A_left ∧
         IsFC1SContractiblePatch K'.n tris_A_right ∧
         R_neg.Nonempty ∧
         R_pos.Nonempty ∧
         Disjoint R_neg R_pos ∧
         (Finset.biUnion R_neg id).card = R_neg.card ∧
         (Finset.biUnion R_pos id).card = R_pos.card ∧
         Disjoint (Finset.biUnion R_neg id) (Finset.biUnion R_pos id) ∧
         surf2Verts K'.n tris_rem ∩ surf2Verts K'.n (tris_A_left ++ tris_A_right) =
           Finset.biUnion (R_neg ∪ R_pos) id ∧
         surf2Verts K'.n tris_rem ∩ surf2Verts K'.n (tris_D_neg ++ tris_D_pos) =
           Finset.biUnion (R_neg ∪ R_pos) id ∧
         surf2Edges K'.n tris_rem ∩ surf2Edges K'.n (tris_A_left ++ tris_A_right) =
           R_neg ∪ R_pos ∧
         surf2Edges K'.n tris_rem ∩ surf2Edges K'.n (tris_D_neg ++ tris_D_pos) =
           R_neg ∪ R_pos ∧
         (∀ e ∈ R_neg, e ∈ surf2Edges K'.n tris_D_neg) ∧
         (∀ e ∈ R_pos, e ∈ surf2Edges K'.n tris_D_pos) ∧
         I₁.Nonempty ∧
         I₂.Nonempty ∧
         Disjoint I₁ I₂ ∧
         Disjoint (Finset.biUnion I₁ id) (Finset.biUnion I₂ id) ∧
         (Finset.biUnion I₁ id).card = I₁.card + 1 ∧
         (Finset.biUnion I₂ id).card = I₂.card + 1 ∧
         surf2Verts K'.n tris_A_left ∩ surf2Verts K'.n tris_A_right =
           Finset.biUnion (I₁ ∪ I₂) id ∧
         surf2Edges K'.n tris_A_left ∩ surf2Edges K'.n tris_A_right = I₁ ∪ I₂) :=
by
  classical
  intro hTk K₁ X₀₁ C_star E_safe K' ι_ref
    tris_pre tris_post tris_rem tris_A_left tris_A_right tris_D_neg tris_D_pos
    S_Cstar A_open D_neg D_pos
    hInj_ref hCont_Esafe hInj_Esafe hEsafe_SCstar
    hClosed_pre hClosed_post hSubK_pre hSubK_post
    hPerm_pre hPerm_post hDisj_VD
    hCarr_rem hCarr_AL hCarr_AR hCarr_Dneg hCarr_Dpos
  let N := K'.n
  let M := K₁.n

  
  
  
  have hMkR3 : ∀ (x y z : ℝ),
      BraidClosure.mkR3 x y z 0 = x ∧
      BraidClosure.mkR3 x y z 1 = y ∧
      BraidClosure.mkR3 x y z 2 = z := by
    intro x y z
    exact ⟨by simp [BraidClosure.mkR3], by simp [BraidClosure.mkR3], by simp [BraidClosure.mkR3]⟩

  have hMkR3_cube : ∀ {x y z : ℝ}, |x| ≤ 1 → |y| ≤ 1 → |z| ≤ 1 →
      BraidClosure.mkR3 x y z ∈ closedCube3 1 := by
    intro x y z hx hy hz i
    fin_cases i
    · simpa [(hMkR3 x y z).1] using hx
    · simpa [(hMkR3 x y z).2.1] using hy
    · simpa [(hMkR3 x y z).2.2] using hz

  have hR3_ext : ∀ {p q : R3}, p 0 = q 0 → p 1 = q 1 → p 2 = q 2 → p = q := by
    intro p q h0 h1 h2
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

  have hCont_mkR3 : ∀ {f0 f1 f2 : ℝ × ℝ → ℝ},
      Continuous f0 → Continuous f1 → Continuous f2 →
      Continuous (fun p : ℝ × ℝ => BraidClosure.mkR3 (f0 p) (f1 p) (f2 p)) := by
    intro f0 f1 f2 hf0 hf1 hf2
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact hf0
    · exact hf1
    · exact hf2

  have hPathCross : ∀ {R : Fin N → Fin N → Prop} (P : Fin N → Prop) {u w : Fin N},
      Relation.ReflTransGen R u w → P u → ¬ P w →
      ∃ a b : Fin N, P a ∧ ¬ P b ∧ R a b := by
    intro R P u w hPath
    refine Relation.ReflTransGen.head_induction_on hPath ?_ ?_
    · intro hPw hnotPw
      exact absurd hPw hnotPw
    · intro a c hac _ ih hPa hnotPw
      by_cases hPc : P c
      · exact ih hPc hnotPw
      · exact ⟨a, c, hPa, hPc, hac⟩

  have hDoubleCount : ∀ (V : Finset (Fin N)) (E : Finset (Finset (Fin N))),
      (∀ e ∈ E, e.card = 2 ∧ e ⊆ V) →
      ∑ v ∈ V, (E.filter (fun e => v ∈ e)).card = 2 * E.card := by
    intro V E hE
    have h1 : ∀ v ∈ V, (E.filter (fun e => v ∈ e)).card =
        ∑ e ∈ E, if v ∈ e then (1 : ℕ) else 0 := by
      intro v _
      rw [Finset.card_filter]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2 : ∀ e ∈ E, (∑ v ∈ V, if v ∈ e then (1 : ℕ) else 0) = 2 := by
      intro e he
      rw [← Finset.card_filter]
      have hsub : V.filter (fun v => v ∈ e) = e := by
        ext v
        simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun hve => ⟨(hE e he).2 hve, hve⟩⟩
      rw [hsub]
      exact (hE e he).1
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]

  have hSingle_mem_simp : ∀ {v : Fin N} {s : Finset (Fin N)},
      v ∈ s → (Pi.single v 1 : Fin N → ℝ) ∈ simplexCarrier N s := by
    intro v s hv
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · by_cases h : i = v
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    · simp
    · have hne : i ≠ v := fun heq => hi (heq ▸ hv)
      simp [Pi.single_eq_of_ne hne]

  have hVert_iff_single : ∀ (L : List (Finset (Fin N))) (v : Fin N),
      v ∈ surf2Verts N L ↔ (Pi.single v 1 : Fin N → ℝ) ∈ surf2Carrier N L := by
    intro L v
    simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and, surf2Carrier,
      Set.mem_ofPred]
    constructor
    · rintro ⟨f, hf, hvf⟩
      exact ⟨f, hf, hSingle_mem_simp hvf⟩
    · rintro ⟨f, hf, hwf⟩
      refine ⟨f, hf, ?_⟩
      by_contra hnv
      have h0 : (Pi.single v 1 : Fin N → ℝ) v = 0 := hwf.2.2 v hnv
      simp at h0

  have hSingle_inj : ∀ {u v : Fin N},
      (Pi.single u 1 : Fin N → ℝ) = (Pi.single v 1 : Fin N → ℝ) → u = v := by
    intro u v heq
    by_contra hne
    have h1 : (Pi.single u 1 : Fin N → ℝ) u = (Pi.single v 1 : Fin N → ℝ) u := congrFun heq u
    simp [Pi.single_eq_of_ne hne] at h1

  
  
  
  have hFiltPosIff : ∀ (L : List (Finset (Fin N))) (e : Finset (Fin N)),
      0 < (L.filter (fun f => decide (e ⊆ f))).length ↔ ∃ f ∈ L, e ⊆ f := by
    intro L e
    rw [List.length_pos_iff_exists_mem]
    constructor
    · rintro ⟨f, hf⟩
      obtain ⟨hfL, hsub⟩ := List.mem_filter.mp hf
      exact ⟨f, hfL, of_decide_eq_true hsub⟩
    · rintro ⟨f, hfL, hsub⟩
      exact ⟨f, List.mem_filter.mpr ⟨hfL, decide_eq_true hsub⟩⟩

  have hSplit2 : ∀ (tris_amb tris₁ tris₂ : List (Finset (Fin N))),
      IsClosedCombSurf2 N tris_amb →
      List.Perm tris_amb (tris₁ ++ tris₂) →
      tris₁.Nodup ∧
      tris₂.Nodup ∧
      (∀ f ∈ tris₁, f ∈ tris_amb) ∧
      (∀ f ∈ tris₂, f ∈ tris_amb) ∧
      surf2BdryEdges N tris₁ = surf2Edges N tris₁ ∩ surf2Edges N tris₂ ∧
      surf2BdryEdges N tris₂ = surf2Edges N tris₁ ∩ surf2Edges N tris₂ ∧
      surf2Verts N tris₁ ∩ surf2Verts N tris₂ = Finset.biUnion (surf2BdryEdges N tris₁) id ∧
      ((surf2Carrier N tris₁ ∩ surf2Carrier N tris₂).Nonempty →
        (surf2BdryEdges N tris₁).Nonempty) := by
    intro tris_amb tris₁ tris₂ hClosed hPerm
    have hNodupApp : (tris₁ ++ tris₂).Nodup := hPerm.nodup_iff.mp hClosed.2.1
    obtain ⟨hNodup₁, hNodup₂, _⟩ := List.nodup_append'.mp hNodupApp
    have hSub₁ : ∀ f ∈ tris₁, f ∈ tris_amb :=
      fun f hf => hPerm.mem_iff.mpr (List.mem_append_left _ hf)
    have hSub₂ : ∀ f ∈ tris₂, f ∈ tris_amb :=
      fun f hf => hPerm.mem_iff.mpr (List.mem_append_right _ hf)
    have hSumMult : ∀ e : Finset (Fin N), e.card = 2 →
        let m₁ := (tris₁.filter (fun f => decide (e ⊆ f))).length
        let m₂ := (tris₂.filter (fun f => decide (e ⊆ f))).length
        0 < m₁ + m₂ → m₁ + m₂ = 2 := by
      intro e he2 m₁ m₂ hpos
      have hLenEq : (tris_amb.filter (fun f => decide (e ⊆ f))).length = m₁ + m₂ := by
        rw [(hPerm.filter _).length_eq, List.filter_append, List.length_append]
      have he_amb : e ∈ surf2Edges N tris_amb := by
        simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨he2, (hFiltPosIff tris_amb e).mp (by omega)⟩
      have h2 := hClosed.2.2.2.1 e he_amb
      omega
    have hBdry₁ : surf2BdryEdges N tris₁ = surf2Edges N tris₁ ∩ surf2Edges N tris₂ := by
      ext e
      simp only [surf2BdryEdges, Finset.mem_inter, Finset.mem_filter, surf2Edges,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨he2, h1⟩, hm1⟩
        have hm2_pos : 0 < (tris₂.filter (fun f => decide (e ⊆ f))).length := by
          have hsum := hSumMult e he2 (by omega)
          omega
        exact ⟨⟨he2, h1⟩, ⟨he2, (hFiltPosIff tris₂ e).mp hm2_pos⟩⟩
      · rintro ⟨⟨he2, h1⟩, ⟨_, h2⟩⟩
        have hm1_pos : 0 < (tris₁.filter (fun f => decide (e ⊆ f))).length :=
          (hFiltPosIff tris₁ e).mpr h1
        have hm2_pos : 0 < (tris₂.filter (fun f => decide (e ⊆ f))).length :=
          (hFiltPosIff tris₂ e).mpr h2
        have hsum := hSumMult e he2 (by omega)
        exact ⟨⟨he2, h1⟩, by omega⟩
    have hBdry₂ : surf2BdryEdges N tris₂ = surf2Edges N tris₁ ∩ surf2Edges N tris₂ := by
      ext e
      simp only [surf2BdryEdges, Finset.mem_inter, Finset.mem_filter, surf2Edges,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨he2, h2⟩, hm2⟩
        have hm1_pos : 0 < (tris₁.filter (fun f => decide (e ⊆ f))).length := by
          have hsum := hSumMult e he2 (by omega)
          omega
        exact ⟨⟨he2, (hFiltPosIff tris₁ e).mp hm1_pos⟩, ⟨he2, h2⟩⟩
      · rintro ⟨⟨he2, h1⟩, ⟨_, h2⟩⟩
        have hm1_pos : 0 < (tris₁.filter (fun f => decide (e ⊆ f))).length :=
          (hFiltPosIff tris₁ e).mpr h1
        have hm2_pos : 0 < (tris₂.filter (fun f => decide (e ⊆ f))).length :=
          (hFiltPosIff tris₂ e).mpr h2
        have hsum := hSumMult e he2 (by omega)
        exact ⟨⟨he2, h2⟩, by omega⟩
    have hVertsEq : surf2Verts N tris₁ ∩ surf2Verts N tris₂ =
        Finset.biUnion (surf2BdryEdges N tris₁) id := by
      ext v
      simp only [Finset.mem_inter, Finset.mem_biUnion, id_eq]
      constructor
      · rintro ⟨hv₁, hv₂⟩
        obtain ⟨f₁, hf₁, hvf₁⟩ := (Finset.mem_filter.mp hv₁).2
        obtain ⟨f₂, hf₂, hvf₂⟩ := (Finset.mem_filter.mp hv₂).2
        have hv_amb : v ∈ surf2Verts N tris_amb :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, f₁, hSub₁ f₁ hf₁, hvf₁⟩
        let lkAmb := (tris_amb.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkAmbV := Finset.univ.filter (fun u => ∃ s ∈ lkAmb, u ∈ s)
        let lk₁ := (tris₁.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkV₁ := Finset.univ.filter (fun u => ∃ s ∈ lk₁, u ∈ s)
        let lk₂ := (tris₂.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkV₂ := Finset.univ.filter (fun u => ∃ s ∈ lk₂, u ∈ s)
        have hPermLk : List.Perm lkAmb (lk₁ ++ lk₂) := by
          have hp := (hPerm.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
          simpa only [lkAmb, lk₁, lk₂, List.filter_append, List.map_append] using hp
        have hCard_f₁ : (f₁ \ {v}).card = 2 := by
          rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hvf₁,
            hClosed.2.2.1 f₁ (hSub₁ f₁ hf₁)]
        have hCard_f₂ : (f₂ \ {v}).card = 2 := by
          rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hvf₂,
            hClosed.2.2.1 f₂ (hSub₂ f₂ hf₂)]
        obtain ⟨u₁, hu₁_s⟩ := Finset.card_pos.mp (by omega : 0 < (f₁ \ {v}).card)
        obtain ⟨u₂, hu₂_s⟩ := Finset.card_pos.mp (by omega : 0 < (f₂ \ {v}).card)
        have hu₁_V₁ : u₁ ∈ lkV₁ := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ u₁, f₁ \ {v}, ?_, hu₁_s⟩
          exact List.mem_map.mpr ⟨f₁, List.mem_filter.mpr ⟨hf₁, decide_eq_true hvf₁⟩, rfl⟩
        have hu₂_V₂ : u₂ ∈ lkV₂ := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ u₂, f₂ \ {v}, ?_, hu₂_s⟩
          exact List.mem_map.mpr ⟨f₂, List.mem_filter.mpr ⟨hf₂, decide_eq_true hvf₂⟩, rfl⟩
        have hu₁_Amb : u₁ ∈ lkAmbV := by
          obtain ⟨s, hs, hus⟩ := (Finset.mem_filter.mp hu₁_V₁).2
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ u₁, s, hPermLk.mem_iff.mpr (List.mem_append_left _ hs), hus⟩
        have hu₂_Amb : u₂ ∈ lkAmbV := by
          obtain ⟨s, hs, hus⟩ := (Finset.mem_filter.mp hu₂_V₂).2
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ u₂, s, hPermLk.mem_iff.mpr (List.mem_append_right _ hs), hus⟩
        have hPath := (hClosed.2.2.2.2 v hv_amb).1.2 u₁ hu₁_Amb u₂ hu₂_Amb
        have hInter_ne : ∃ w : Fin N, w ∈ lkV₁ ∧ w ∈ lkV₂ := by
          by_cases hu₂_in₁ : u₂ ∈ lkV₁
          · exact ⟨u₂, hu₂_in₁, hu₂_V₂⟩
          · obtain ⟨a, b, ha₁, hb_not₁, s, hs_amb, has, hbs⟩ :=
              hPathCross (fun x => x ∈ lkV₁) hPath hu₁_V₁ hu₂_in₁
            have hs_split : s ∈ lk₁ ∨ s ∈ lk₂ := List.mem_append.mp (hPermLk.mem_iff.mp hs_amb)
            rcases hs_split with hs₁ | hs₂
            · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ b, s, hs₁, hbs⟩) hb_not₁
            · exact ⟨a, ha₁, Finset.mem_filter.mpr ⟨Finset.mem_univ a, s, hs₂, has⟩⟩
        obtain ⟨w, hw₁, hw₂⟩ := hInter_ne
        obtain ⟨s₁, hs₁, hws₁⟩ := (Finset.mem_filter.mp hw₁).2
        obtain ⟨g₁, hg₁_filt, rfl⟩ := List.mem_map.mp hs₁
        obtain ⟨hg₁, hvg₁_dec⟩ := List.mem_filter.mp hg₁_filt
        have hvg₁ : v ∈ g₁ := of_decide_eq_true hvg₁_dec
        obtain ⟨hwg₁, hw_ne_v⟩ := Finset.mem_sdiff.mp hws₁
        have hv_ne_w : v ≠ w := fun heq => hw_ne_v (Finset.mem_singleton.mpr heq.symm)
        obtain ⟨s₂, hs₂, hws₂⟩ := (Finset.mem_filter.mp hw₂).2
        obtain ⟨g₂, hg₂_filt, rfl⟩ := List.mem_map.mp hs₂
        obtain ⟨hg₂, hvg₂_dec⟩ := List.mem_filter.mp hg₂_filt
        have hvg₂ : v ∈ g₂ := of_decide_eq_true hvg₂_dec
        have hwg₂ : w ∈ g₂ := (Finset.mem_sdiff.mp hws₂).1
        have he_card : ({v, w} : Finset (Fin N)).card = 2 := Finset.card_pair hv_ne_w
        have he_sub₁ : ({v, w} : Finset (Fin N)) ⊆ g₁ := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxw
          · exact hvg₁
          · rw [Finset.mem_singleton.mp hxw]; exact hwg₁
        have he_sub₂ : ({v, w} : Finset (Fin N)) ⊆ g₂ := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxw
          · exact hvg₂
          · rw [Finset.mem_singleton.mp hxw]; exact hwg₂
        refine ⟨{v, w}, ?_, Finset.mem_insert_self v {w}⟩
        rw [hBdry₁]
        exact Finset.mem_inter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_card, g₁, hg₁, he_sub₁⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_card, g₂, hg₂, he_sub₂⟩⟩
      · rintro ⟨e, he_bdry, hve⟩
        rw [hBdry₁] at he_bdry
        obtain ⟨he₁, he₂⟩ := Finset.mem_inter.mp he_bdry
        obtain ⟨_, f₁, hf₁, hef₁⟩ := (Finset.mem_filter.mp he₁).2
        obtain ⟨_, f₂, hf₂, hef₂⟩ := (Finset.mem_filter.mp he₂).2
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, f₁, hf₁, hef₁ hve⟩,
               Finset.mem_filter.mpr ⟨Finset.mem_univ v, f₂, hf₂, hef₂ hve⟩⟩
    have hCarrNe : (surf2Carrier N tris₁ ∩ surf2Carrier N tris₂).Nonempty →
        (surf2BdryEdges N tris₁).Nonempty := by
      rintro ⟨w, ⟨f₁, hf₁, hwf₁⟩, ⟨f₂, hf₂, hwf₂⟩⟩
      have hex_v : ∃ v : Fin N, w v ≠ 0 := by
        by_contra hall
        push Not at hall
        have hsum := hwf₁.2.1
        simp [hall] at hsum
      obtain ⟨v, hwv⟩ := hex_v
      have hvf₁ : v ∈ f₁ := by
        by_contra hnv
        exact hwv (hwf₁.2.2 v hnv)
      have hvf₂ : v ∈ f₂ := by
        by_contra hnv
        exact hwv (hwf₂.2.2 v hnv)
      have hv_inter : v ∈ surf2Verts N tris₁ ∩ surf2Verts N tris₂ :=
        Finset.mem_inter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, f₁, hf₁, hvf₁⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ v, f₂, hf₂, hvf₂⟩⟩
      rw [hVertsEq] at hv_inter
      obtain ⟨e, he, _⟩ := Finset.mem_biUnion.mp hv_inter
      exact ⟨e, he⟩
    exact ⟨hNodup₁, hNodup₂, hSub₁, hSub₂, hBdry₁, hBdry₂, hVertsEq, hCarrNe⟩

  have hDisjCapAlg : ∀ (L₁ L₂ : List (Finset (Fin N))),
      Disjoint (surf2Verts N L₁) (surf2Verts N L₂) →
      surf2BdryEdges N (L₁ ++ L₂) = surf2BdryEdges N L₁ ∪ surf2BdryEdges N L₂ ∧
      Disjoint (surf2BdryEdges N L₁) (surf2BdryEdges N L₂) ∧
      Disjoint (Finset.biUnion (surf2BdryEdges N L₁) id)
               (Finset.biUnion (surf2BdryEdges N L₂) id) := by
    intro L₁ L₂ hDisjV
    have hNoCross₁ : ∀ e ∈ surf2Edges N L₁,
        (L₂.filter (fun f => decide (e ⊆ f))).length = 0 := by
      intro e he₁
      obtain ⟨he2, f₁, hf₁, hef₁⟩ := (Finset.mem_filter.mp he₁).2
      obtain ⟨u, hue⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
      have hu₁ : u ∈ surf2Verts N L₁ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ u, f₁, hf₁, hef₁ hue⟩
      have hu_not₂ : u ∉ surf2Verts N L₂ := Finset.disjoint_left.mp hDisjV hu₁
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro f₂ hf₂
      simp only [decide_eq_true_eq]
      intro hef₂
      exact hu_not₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, f₂, hf₂, hef₂ hue⟩)
    have hNoCross₂ : ∀ e ∈ surf2Edges N L₂,
        (L₁.filter (fun f => decide (e ⊆ f))).length = 0 := by
      intro e he₂
      obtain ⟨he2, f₂, hf₂, hef₂⟩ := (Finset.mem_filter.mp he₂).2
      obtain ⟨u, hue⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
      have hu₂ : u ∈ surf2Verts N L₂ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ u, f₂, hf₂, hef₂ hue⟩
      have hu_not₁ : u ∉ surf2Verts N L₁ := Finset.disjoint_right.mp hDisjV hu₂
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro f₁ hf₁
      simp only [decide_eq_true_eq]
      intro hef₁
      exact hu_not₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, f₁, hf₁, hef₁ hue⟩)
    have hEdgesApp : surf2Edges N (L₁ ++ L₂) = surf2Edges N L₁ ∪ surf2Edges N L₂ := by
      ext e
      simp only [surf2Edges, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_append, or_and_right, exists_or, and_or_left]
    have hBdryEq : surf2BdryEdges N (L₁ ++ L₂) = surf2BdryEdges N L₁ ∪ surf2BdryEdges N L₂ := by
      ext e
      simp only [surf2BdryEdges, Finset.mem_union, Finset.mem_filter, hEdgesApp,
        List.filter_append, List.length_append]
      constructor
      · rintro ⟨he₁ | he₂, hlen⟩
        · left; rw [hNoCross₁ e he₁] at hlen; exact ⟨he₁, by omega⟩
        · right; rw [hNoCross₂ e he₂] at hlen; exact ⟨he₂, by omega⟩
      · rintro (⟨he₁, hlen₁⟩ | ⟨he₂, hlen₂⟩)
        · refine ⟨Or.inl he₁, ?_⟩; rw [hNoCross₁ e he₁]; omega
        · refine ⟨Or.inr he₂, ?_⟩; rw [hNoCross₂ e he₂]; omega
    have hSubV : ∀ L : List (Finset (Fin N)),
        Finset.biUnion (surf2BdryEdges N L) id ⊆ surf2Verts N L := by
      intro L u hu
      obtain ⟨e, he_bdry, hue⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨_, f, hf, hef⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp he_bdry).1).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, f, hf, hef hue⟩
    have hDisjBdry : Disjoint (surf2BdryEdges N L₁) (surf2BdryEdges N L₂) := by
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      have h0 := hNoCross₁ e (Finset.mem_filter.mp he₁).1
      have h1 := (Finset.mem_filter.mp he₂).2
      omega
    exact ⟨hBdryEq, hDisjBdry, hDisjV.mono (hSubV L₁) (hSubV L₂)⟩

  
  
  
  have hTriple : ∀ z : Fin N → ℝ,
      z ∈ surf2Carrier N tris_rem →
      z ∈ surf2Carrier N tris_A_left →
      z ∈ surf2Carrier N tris_A_right →
      ∃ v : Fin N, z = Pi.single v (1 : ℝ) := by
    rintro z ⟨f_rem, hf_rem, hzf_rem⟩ ⟨f_L, hf_L, hzf_L⟩ ⟨f_R, hf_R, hzf_R⟩
    have hNodupAll : (tris_rem ++ (tris_A_left ++ tris_A_right)).Nodup :=
      hPerm_pre.nodup_iff.mp hClosed_pre.2.1
    obtain ⟨_, hNodupLR, hDisj_rem_LR⟩ := List.nodup_append'.mp hNodupAll
    obtain ⟨_, _, hDisj_L_R⟩ := List.nodup_append'.mp hNodupLR
    have hne_rem_L : f_rem ≠ f_L := fun heq =>
      hDisj_rem_LR hf_rem (List.mem_append_left _ (heq ▸ hf_L))
    have hne_rem_R : f_rem ≠ f_R := fun heq =>
      hDisj_rem_LR hf_rem (List.mem_append_right _ (heq ▸ hf_R))
    have hne_L_R : f_L ≠ f_R := fun heq => hDisj_L_R hf_L (heq ▸ hf_R)
    have hf_rem_pre : f_rem ∈ tris_pre :=
      hPerm_pre.mem_iff.mpr (List.mem_append_left _ hf_rem)
    have hf_L_pre : f_L ∈ tris_pre :=
      hPerm_pre.mem_iff.mpr (List.mem_append_right _ (List.mem_append_left _ hf_L))
    have hf_R_pre : f_R ∈ tris_pre :=
      hPerm_pre.mem_iff.mpr (List.mem_append_right _ (List.mem_append_right _ hf_R))
    let supp_z : Finset (Fin N) := Finset.univ.filter (fun i => z i ≠ 0)
    have hsupp_ne : supp_z.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hall : ∀ i : Fin N, z i = 0 := by
        intro i
        by_contra hnz
        have hi : i ∈ supp_z := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnz⟩
        rw [hempty] at hi
        exact Finset.notMem_empty i hi
      have hsum := hzf_rem.2.1
      simp [hall] at hsum
    have hsupp_lt2 : supp_z.card < 2 := by
      by_contra hge2
      obtain ⟨e, he_sub, he_card⟩ := Finset.exists_subset_card_eq (by omega : 2 ≤ supp_z.card)
      have he_frem : e ⊆ f_rem := by
        intro i hie
        have hnz : z i ≠ 0 := (Finset.mem_filter.mp (he_sub hie)).2
        by_contra hni
        exact hnz (hzf_rem.2.2 i hni)
      have he_fL : e ⊆ f_L := by
        intro i hie
        have hnz : z i ≠ 0 := (Finset.mem_filter.mp (he_sub hie)).2
        by_contra hni
        exact hnz (hzf_L.2.2 i hni)
      have he_fR : e ⊆ f_R := by
        intro i hie
        have hnz : z i ≠ 0 := (Finset.mem_filter.mp (he_sub hie)).2
        by_contra hni
        exact hnz (hzf_R.2.2 i hni)
      have he_edge : e ∈ surf2Edges N tris_pre :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ e, he_card, f_rem, hf_rem_pre, he_frem⟩
      let fl := tris_pre.filter (fun f => decide (e ⊆ f))
      have hfl_len : fl.length = 2 := hClosed_pre.2.2.2.1 e he_edge
      have hfl_nodup : fl.Nodup := hClosed_pre.2.1.filter _
      have hfl_card : fl.toFinset.card = 2 := by
        rw [List.toFinset_card_of_nodup hfl_nodup, hfl_len]
      have h3_sub : ({f_rem, f_L, f_R} : Finset (Finset (Fin N))) ⊆ fl.toFinset := by
        intro g hg
        rw [List.mem_toFinset, List.mem_filter]
        rcases Finset.mem_insert.mp hg with rfl | hg'
        · exact ⟨hf_rem_pre, decide_eq_true he_frem⟩
        · rcases Finset.mem_insert.mp hg' with rfl | hg''
          · exact ⟨hf_L_pre, decide_eq_true he_fL⟩
          · rw [Finset.mem_singleton.mp hg'']
            exact ⟨hf_R_pre, decide_eq_true he_fR⟩
      have h3_card : ({f_rem, f_L, f_R} : Finset (Finset (Fin N))).card = 3 := by
        have hnot1 : f_rem ∉ ({f_L, f_R} : Finset (Finset (Fin N))) := by
          simp [hne_rem_L, hne_rem_R]
        rw [Finset.card_insert_of_notMem hnot1, Finset.card_pair hne_L_R]
      have hle := Finset.card_le_card h3_sub
      omega
    have hsupp_pos : 0 < supp_z.card := Finset.Nonempty.card_pos hsupp_ne
    obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp (by omega : supp_z.card = 1)
    have hzero_other : ∀ i : Fin N, i ≠ v → z i = 0 := by
      intro i hiv
      by_contra hnz
      have hi : i ∈ supp_z := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnz⟩
      rw [hv_eq] at hi
      exact hiv (Finset.mem_singleton.mp hi)
    have hzv : z v = 1 := by
      have hsum := hzf_rem.2.1
      rw [Finset.sum_eq_single v (fun i _ hiv => hzero_other i hiv)
        (fun hv_univ => absurd (Finset.mem_univ v) hv_univ)] at hsum
      exact hsum
    refine ⟨v, ?_⟩
    ext i
    by_cases hiv : i = v
    · subst hiv; simp [hzv]
    · simp [Pi.single_eq_of_ne hiv, hzero_other i hiv]

  have hLinkDich : ∀ v ∈ surf2Verts N tris_A_left ∩ surf2Verts N tris_A_right,
      let lkL := (tris_A_left.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let lkLV := Finset.univ.filter (fun u => ∃ s ∈ lkL, u ∈ s)
      let lkR := (tris_A_right.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let lkRV := Finset.univ.filter (fun u => ∃ s ∈ lkR, u ∈ s)
      IsSimpleGraphConn lkLV lkL →
      IsSimpleGraphConn lkRV lkR →
      ((surf2Edges N tris_A_left ∩ surf2Edges N tris_A_right).filter (fun e => v ∈ e)).card =
        (lkLV ∩ lkRV).card ∧
      (v ∉ surf2Verts N tris_rem → (lkLV ∩ lkRV).card = 2) ∧
      (v ∈ surf2Verts N tris_rem → (lkLV ∩ lkRV).Nonempty → (lkLV ∩ lkRV).card = 1) := by
    intro v hv_seam lkL lkLV lkR lkRV hConnL hConnR
    obtain ⟨hv_AL, hv_AR⟩ := Finset.mem_inter.mp hv_seam
    obtain ⟨f_AL₀, hf_AL₀, hvf_AL₀⟩ := (Finset.mem_filter.mp hv_AL).2
    obtain ⟨f_AR₀, hf_AR₀, hvf_AR₀⟩ := (Finset.mem_filter.mp hv_AR).2
    have hv_pre : v ∈ surf2Verts N tris_pre :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, f_AL₀,
        hPerm_pre.mem_iff.mpr (List.mem_append_right _ (List.mem_append_left _ hf_AL₀)),
        hvf_AL₀⟩
    let lkAmb := (tris_pre.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
    let lkAmbV := Finset.univ.filter (fun u => ∃ s ∈ lkAmb, u ∈ s)
    let lkRem := (tris_rem.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
    obtain ⟨hConnAmb, hDegAmb⟩ := hClosed_pre.2.2.2.2 v hv_pre
    have hNodupLkAmb : lkAmb.Nodup := by
      refine List.Nodup.map_on ?_ (hClosed_pre.2.1.filter _)
      intro f₁ hf₁ f₂ hf₂ heq
      have hv₁ : v ∈ f₁ := of_decide_eq_true (List.mem_filter.mp hf₁).2
      have hv₂ : v ∈ f₂ := of_decide_eq_true (List.mem_filter.mp hf₂).2
      calc f₁ = insert v (f₁.erase v) := (Finset.insert_erase hv₁).symm
        _ = insert v (f₁ \ {v}) := by rw [← Finset.sdiff_singleton_eq_erase]
        _ = insert v (f₂ \ {v}) := by rw [heq]
        _ = insert v (f₂.erase v) := by rw [Finset.sdiff_singleton_eq_erase]
        _ = f₂ := Finset.insert_erase hv₂
    have hsCard2 : ∀ s ∈ lkAmb, s.card = 2 ∧ v ∉ s := by
      intro s hs
      obtain ⟨f, hf_filt, rfl⟩ := List.mem_map.mp hs
      obtain ⟨hf, hvf_dec⟩ := List.mem_filter.mp hf_filt
      have hvf : v ∈ f := of_decide_eq_true hvf_dec
      refine ⟨?_, fun hvs => (Finset.mem_sdiff.mp hvs).2 (Finset.mem_singleton_self v)⟩
      rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hvf, hClosed_pre.2.2.1 f hf]
    let F_amb := lkAmb.toFinset
    have hFamb_card : F_amb.card = lkAmb.length := List.toFinset_card_of_nodup hNodupLkAmb
    have hDegFamb : ∀ u ∈ lkAmbV, (F_amb.filter (fun s => u ∈ s)).card = 2 := by
      intro u hu
      have hEqFin : F_amb.filter (fun s => u ∈ s) =
          (lkAmb.filter (fun s => decide (u ∈ s))).toFinset := by
        ext s
        simp only [F_amb, Finset.mem_filter, List.mem_toFinset, List.mem_filter,
          decide_eq_true_eq]
      rw [hEqFin, List.toFinset_card_of_nodup (hNodupLkAmb.filter _)]
      exact hDegAmb u hu
    have hCardAmbV : lkAmbV.card = lkAmb.length := by
      have hE_amb : ∀ s ∈ F_amb, s.card = 2 ∧ s ⊆ lkAmbV := by
        intro s hs
        have hs_lk : s ∈ lkAmb := List.mem_toFinset.mp hs
        exact ⟨(hsCard2 s hs_lk).1,
          fun u hus => Finset.mem_filter.mpr ⟨Finset.mem_univ u, s, hs_lk, hus⟩⟩
      have hdc := hDoubleCount lkAmbV F_amb hE_amb
      rw [Finset.sum_congr rfl (fun u hu => hDegFamb u hu), Finset.sum_const, smul_eq_mul,
        mul_comm] at hdc
      omega
    have hProperSub : ∀ (E_sub : List (Finset (Fin N))),
        E_sub.Nodup →
        (∀ s ∈ E_sub, s ∈ lkAmb) →
        E_sub.length < lkAmb.length →
        let V_sub := Finset.univ.filter (fun u => ∃ s ∈ E_sub, u ∈ s)
        IsSimpleGraphConn V_sub E_sub →
        V_sub.card = E_sub.length + 1 := by
      intro E_sub hNodupSub hSubAmb hLtLen V_sub hConnSub
      let S := E_sub.toFinset
      have hS_card : S.card = E_sub.length := List.toFinset_card_of_nodup hNodupSub
      have hS_sub_F : S ⊆ F_amb := by
        intro s hs
        exact List.mem_toFinset.mpr (hSubAmb s (List.mem_toFinset.mp hs))
      have hS_edges : ∀ s ∈ S, s.card = 2 ∧ s ⊆ V_sub := by
        intro s hs
        have hs_E : s ∈ E_sub := List.mem_toFinset.mp hs
        exact ⟨(hsCard2 s (hSubAmb s hs_E)).1,
          fun u hus => Finset.mem_filter.mpr ⟨Finset.mem_univ u, s, hs_E, hus⟩⟩
      
      have hGreedy : ∀ (k : ℕ) (A : Finset (Fin N)),
          A.Nonempty → A ⊆ V_sub → (V_sub \ A).card = k →
          V_sub.card ≤ A.card + (S.filter (fun s => ¬ (s ⊆ A))).card := by
        intro k
        induction k with
        | zero =>
          intro A _ hA_sub hk0
          have hDiffEmpty : V_sub \ A = ∅ := Finset.card_eq_zero.mp hk0
          have hV_le_A : V_sub ⊆ A := Finset.sdiff_eq_empty_iff_subset.mp hDiffEmpty
          have hEq : V_sub = A := Finset.Subset.antisymm hV_le_A hA_sub
          rw [hEq]
          omega
        | succ k ih =>
          intro A hA_ne hA_sub hk
          obtain ⟨u₀, hu₀_A⟩ := hA_ne
          obtain ⟨w₀, hw₀_diff⟩ := Finset.card_pos.mp (by omega : 0 < (V_sub \ A).card)
          obtain ⟨hw₀_V, hw₀_notA⟩ := Finset.mem_sdiff.mp hw₀_diff
          have hPathSub := hConnSub.2 u₀ (hA_sub hu₀_A) w₀ hw₀_V
          obtain ⟨a', b', ha'_A, hb'_notA, s₀, hs₀_E, ha's₀, hb's₀⟩ :=
            hPathCross (fun x => x ∈ A) hPathSub hu₀_A hw₀_notA
          have hs₀_S : s₀ ∈ S := List.mem_toFinset.mpr hs₀_E
          have hb'_V : b' ∈ V_sub :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ b', s₀, hs₀_E, hb's₀⟩
          have hab_ne : a' ≠ b' := fun heq => hb'_notA (heq ▸ ha'_A)
          have hs₀_eq : s₀ = {a', b'} := by
            refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
            · intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hxb
              · exact ha's₀
              · rw [Finset.mem_singleton.mp hxb]; exact hb's₀
            · rw [(hS_edges s₀ hs₀_S).1, Finset.card_pair hab_ne]
          let A' := insert b' A
          have hA'_ne : A'.Nonempty := Finset.insert_nonempty b' A
          have hA'_sub : A' ⊆ V_sub := Finset.insert_subset_iff.mpr ⟨hb'_V, hA_sub⟩
          have hA'_card : A'.card = A.card + 1 := Finset.card_insert_of_notMem hb'_notA
          have hDiffEq : V_sub \ A' = (V_sub \ A).erase b' := by
            ext x
            simp only [A', Finset.mem_sdiff, Finset.mem_insert, not_or, Finset.mem_erase]
            tauto
          have hb'_diff : b' ∈ V_sub \ A := Finset.mem_sdiff.mpr ⟨hb'_V, hb'_notA⟩
          have hk' : (V_sub \ A').card = k := by
            rw [hDiffEq, Finset.card_erase_of_mem hb'_diff]
            omega
          have hIH := ih A' hA'_ne hA'_sub hk'
          have hs₀_rem : s₀ ∈ S.filter (fun s => ¬ (s ⊆ A)) := by
            refine Finset.mem_filter.mpr ⟨hs₀_S, fun hsub => hb'_notA (hsub hb's₀)⟩
          have hRemSub : S.filter (fun s => ¬ (s ⊆ A')) ⊆
              (S.filter (fun s => ¬ (s ⊆ A))).erase s₀ := by
            intro s hs
            obtain ⟨hs_S, hnsub'⟩ := Finset.mem_filter.mp hs
            have hne_s₀ : s ≠ s₀ := by
              intro heq
              apply hnsub'
              rw [heq, hs₀_eq]
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hxa
              · exact Finset.mem_insert_of_mem ha'_A
              · rw [Finset.mem_singleton.mp hxa]
                exact Finset.mem_insert_self b' A
            exact Finset.mem_erase.mpr ⟨hne_s₀,
              Finset.mem_filter.mpr ⟨hs_S, fun hsub => hnsub' (fun x hx => Finset.mem_insert_of_mem (hsub hx))⟩⟩
          have hRemCard : (S.filter (fun s => ¬ (s ⊆ A'))).card ≤
              ((S.filter (fun s => ¬ (s ⊆ A))).erase s₀).card := Finset.card_le_card hRemSub
          rw [Finset.card_erase_of_mem hs₀_rem] at hRemCard
          have hPosRem : 1 ≤ (S.filter (fun s => ¬ (s ⊆ A))).card :=
            Finset.Nonempty.card_pos ⟨s₀, hs₀_rem⟩
          omega
      obtain ⟨u_init, hu_init⟩ := hConnSub.1
      have hUpper : V_sub.card ≤ S.card + 1 := by
        have h1 := hGreedy (V_sub \ {u_init}).card {u_init}
          (Finset.singleton_nonempty u_init)
          (Finset.singleton_subset_iff.mpr hu_init) rfl
        have hFiltAll : S.filter (fun s => ¬ (s ⊆ {u_init})) = S := by
          ext s
          simp only [Finset.mem_filter, and_iff_left_iff_imp]
          intro hs_S hsub
          have hle1 : s.card ≤ ({u_init} : Finset (Fin N)).card := Finset.card_le_card hsub
          have hc2 := (hS_edges s hs_S).1
          simp at hle1
          omega
        rw [Finset.card_singleton, hFiltAll] at h1
        omega
      
      have hExistsOut : ∃ s_out ∈ F_amb, s_out ∉ S := by
        by_contra hall
        push Not at hall
        have hle := Finset.card_le_card hall
        omega
      obtain ⟨s_out, hs_out_F, hs_out_notS⟩ := hExistsOut
      have hs_out_lk : s_out ∈ lkAmb := List.mem_toFinset.mp hs_out_F
      obtain ⟨u_out, hu_out_s⟩ := Finset.card_pos.mp
        (by rw [(hsCard2 s_out hs_out_lk).1]; omega : 0 < s_out.card)
      have hu_out_Amb : u_out ∈ lkAmbV :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ u_out, s_out, hs_out_lk, hu_out_s⟩
      have hSubV_Amb : V_sub ⊆ lkAmbV := by
        intro u hu
        obtain ⟨s, hs_E, hus⟩ := (Finset.mem_filter.mp hu).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, s, hSubAmb s hs_E, hus⟩
      have hDefic : ∃ w ∈ V_sub, ∃ s_bad ∈ F_amb, s_bad ∉ S ∧ w ∈ s_bad := by
        by_cases hu_out_V : u_out ∈ V_sub
        · exact ⟨u_out, hu_out_V, s_out, hs_out_F, hs_out_notS, hu_out_s⟩
        · have hPathAmb := hConnAmb.2 u_init (hSubV_Amb hu_init) u_out hu_out_Amb
          obtain ⟨a, b, ha_V, hb_notV, s_bad, hs_bad_lk, has_bad, hbs_bad⟩ :=
            hPathCross (fun x => x ∈ V_sub) hPathAmb hu_init hu_out_V
          have hs_bad_notS : s_bad ∉ S := by
            intro hs_S
            exact hb_notV (Finset.mem_filter.mpr
              ⟨Finset.mem_univ b, s_bad, List.mem_toFinset.mp hs_S, hbs_bad⟩)
          exact ⟨a, ha_V, s_bad, List.mem_toFinset.mpr hs_bad_lk, hs_bad_notS, has_bad⟩
      obtain ⟨w_def, hw_def_V, s_bad, hs_bad_F, hs_bad_notS, hw_s_bad⟩ := hDefic
      have hDegSub_le : ∀ u ∈ V_sub, (S.filter (fun s => u ∈ s)).card ≤ 2 := by
        intro u hu
        calc (S.filter (fun s => u ∈ s)).card
            ≤ (F_amb.filter (fun s => u ∈ s)).card :=
              Finset.card_le_card (fun s hs =>
                Finset.mem_filter.mpr ⟨hS_sub_F (Finset.mem_filter.mp hs).1,
                  (Finset.mem_filter.mp hs).2⟩)
          _ = 2 := hDegFamb u (hSubV_Amb hu)
      have hDegSub_lt : (S.filter (fun s => w_def ∈ s)).card < 2 := by
        have hs_bad_filt : s_bad ∈ F_amb.filter (fun s => w_def ∈ s) :=
          Finset.mem_filter.mpr ⟨hs_bad_F, hw_s_bad⟩
        have hSubErase : S.filter (fun s => w_def ∈ s) ⊆
            (F_amb.filter (fun s => w_def ∈ s)).erase s_bad := by
          intro s hs
          obtain ⟨hs_S, hws⟩ := Finset.mem_filter.mp hs
          exact Finset.mem_erase.mpr
            ⟨fun heq => hs_bad_notS (heq ▸ hs_S), Finset.mem_filter.mpr ⟨hS_sub_F hs_S, hws⟩⟩
        have hle := Finset.card_le_card hSubErase
        rw [Finset.card_erase_of_mem hs_bad_filt, hDegFamb w_def (hSubV_Amb hw_def_V)] at hle
        omega
      have hdc_sub := hDoubleCount V_sub S hS_edges
      have hSumLt : ∑ u ∈ V_sub, (S.filter (fun s => u ∈ s)).card < ∑ _u ∈ V_sub, 2 :=
        Finset.sum_lt_sum hDegSub_le ⟨w_def, hw_def_V, hDegSub_lt⟩
      rw [Finset.sum_const, smul_eq_mul, mul_comm] at hSumLt
      omega
    
    have hBijCard : ((surf2Edges N tris_A_left ∩ surf2Edges N tris_A_right).filter
        (fun e => v ∈ e)).card = (lkLV ∩ lkRV).card := by
      have hu_ne_v : ∀ u ∈ lkLV, u ≠ v := by
        intro u hu
        obtain ⟨s, hs, hus⟩ := (Finset.mem_filter.mp hu).2
        obtain ⟨f, _, rfl⟩ := List.mem_map.mp hs
        exact fun heq => (Finset.mem_sdiff.mp hus).2 (Finset.mem_singleton.mpr heq)
      have hInjPair : Set.InjOn (fun u : Fin N => ({v, u} : Finset (Fin N))) ↑(lkLV ∩ lkRV) := by
        intro u₁ hu₁ u₂ _ heq
        dsimp only at heq
        have hne₁ : u₁ ≠ v := hu_ne_v u₁ (Finset.mem_inter.mp hu₁).1
        have hmem : u₁ ∈ ({v, u₂} : Finset (Fin N)) := by
          rw [← heq]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self u₁)
        rcases Finset.mem_insert.mp hmem with rfl | hu₁₂
        · exact absurd rfl hne₁
        · exact Finset.mem_singleton.mp hu₁₂
      have hImgEq : (lkLV ∩ lkRV).image (fun u : Fin N => ({v, u} : Finset (Fin N))) =
          (surf2Edges N tris_A_left ∩ surf2Edges N tris_A_right).filter (fun e => v ∈ e) := by
        ext e
        simp only [Finset.mem_image, Finset.mem_inter, Finset.mem_filter]
        constructor
        · rintro ⟨u, ⟨huL, huR⟩, rfl⟩
          have hne : v ≠ u := (hu_ne_v u huL).symm
          have hcard : ({v, u} : Finset (Fin N)).card = 2 := Finset.card_pair hne
          obtain ⟨sL, hsL, husL⟩ := (Finset.mem_filter.mp huL).2
          obtain ⟨fL, hfL_filt, rfl⟩ := List.mem_map.mp hsL
          obtain ⟨hfL, hvfL_dec⟩ := List.mem_filter.mp hfL_filt
          have hvfL : v ∈ fL := of_decide_eq_true hvfL_dec
          have hufL : u ∈ fL := (Finset.mem_sdiff.mp husL).1
          obtain ⟨sR, hsR, husR⟩ := (Finset.mem_filter.mp huR).2
          obtain ⟨fR, hfR_filt, rfl⟩ := List.mem_map.mp hsR
          obtain ⟨hfR, hvfR_dec⟩ := List.mem_filter.mp hfR_filt
          have hvfR : v ∈ fR := of_decide_eq_true hvfR_dec
          have hufR : u ∈ fR := (Finset.mem_sdiff.mp husR).1
          have hsubL : ({v, u} : Finset (Fin N)) ⊆ fL := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxu
            · exact hvfL
            · rw [Finset.mem_singleton.mp hxu]; exact hufL
          have hsubR : ({v, u} : Finset (Fin N)) ⊆ fR := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxu
            · exact hvfR
            · rw [Finset.mem_singleton.mp hxu]; exact hufR
          exact ⟨⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard, fL, hfL, hsubL⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard, fR, hfR, hsubR⟩⟩,
                 Finset.mem_insert_self v {u}⟩
        · rintro ⟨⟨heL, heR⟩, hve⟩
          obtain ⟨he2, fL, hfL, hefL⟩ := (Finset.mem_filter.mp heL).2
          obtain ⟨_, fR, hfR, hefR⟩ := (Finset.mem_filter.mp heR).2
          obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp he2
          have hex_u : ∃ u : Fin N, u ≠ v ∧ ({a, b} : Finset (Fin N)) = {v, u} := by
            rcases Finset.mem_insert.mp hve with rfl | hvb
            · exact ⟨b, hab.symm, rfl⟩
            · rw [Finset.mem_singleton.mp hvb]
              exact ⟨a, hab, Finset.pair_comm a b⟩
          obtain ⟨u, hu_ne, he_pair⟩ := hex_u
          rw [he_pair] at hefL hefR ⊢
          have hvfL : v ∈ fL := hefL (Finset.mem_insert_self v {u})
          have hufL : u ∈ fL := hefL (Finset.mem_insert_of_mem (Finset.mem_singleton_self u))
          have hvfR : v ∈ fR := hefR (Finset.mem_insert_self v {u})
          have hufR : u ∈ fR := hefR (Finset.mem_insert_of_mem (Finset.mem_singleton_self u))
          have huL : u ∈ lkLV := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, fL \ {v}, ?_,
              Finset.mem_sdiff.mpr ⟨hufL, Finset.notMem_singleton.mpr hu_ne⟩⟩
            exact List.mem_map.mpr ⟨fL, List.mem_filter.mpr ⟨hfL, decide_eq_true hvfL⟩, rfl⟩
          have huR : u ∈ lkRV := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, fR \ {v}, ?_,
              Finset.mem_sdiff.mpr ⟨hufR, Finset.notMem_singleton.mpr hu_ne⟩⟩
            exact List.mem_map.mpr ⟨fR, List.mem_filter.mpr ⟨hfR, decide_eq_true hvfR⟩, rfl⟩
          exact ⟨u, ⟨huL, huR⟩, rfl⟩
      rw [← hImgEq, Finset.card_image_of_injOn hInjPair]
    
    have hPermLk3 : List.Perm lkAmb (lkRem ++ (lkL ++ lkR)) := by
      have hp := (hPerm_pre.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      simpa only [lkAmb, lkRem, lkL, lkR, List.filter_append, List.map_append] using hp
    have hNodup3 : (lkRem ++ (lkL ++ lkR)).Nodup := hPermLk3.nodup_iff.mp hNodupLkAmb
    obtain ⟨_, hNodupLR, _⟩ := List.nodup_append'.mp hNodup3
    obtain ⟨hNodupL, hNodupR, _⟩ := List.nodup_append'.mp hNodupLR
    have hLen3 : lkAmb.length = lkRem.length + (lkL.length + lkR.length) := by
      rw [hPermLk3.length_eq, List.length_append, List.length_append]
    have hPosL : 1 ≤ lkL.length := by
      have hmem : f_AL₀ \ {v} ∈ lkL :=
        List.mem_map.mpr ⟨f_AL₀, List.mem_filter.mpr ⟨hf_AL₀, decide_eq_true hvf_AL₀⟩, rfl⟩
      exact List.length_pos_of_mem hmem
    have hPosR : 1 ≤ lkR.length := by
      have hmem : f_AR₀ \ {v} ∈ lkR :=
        List.mem_map.mpr ⟨f_AR₀, List.mem_filter.mpr ⟨hf_AR₀, decide_eq_true hvf_AR₀⟩, rfl⟩
      exact List.length_pos_of_mem hmem
    have hSubL : ∀ s ∈ lkL, s ∈ lkAmb := fun s hs =>
      hPermLk3.mem_iff.mpr (List.mem_append_right _ (List.mem_append_left _ hs))
    have hSubR : ∀ s ∈ lkR, s ∈ lkAmb := fun s hs =>
      hPermLk3.mem_iff.mpr (List.mem_append_right _ (List.mem_append_right _ hs))
    have hCardLV : lkLV.card = lkL.length + 1 :=
      hProperSub lkL hNodupL hSubL (by omega) hConnL
    have hCardRV : lkRV.card = lkR.length + 1 :=
      hProperSub lkR hNodupR hSubR (by omega) hConnR
    have hUnionInter := Finset.card_union_add_card_inter lkLV lkRV
    refine ⟨hBijCard, ?_, ?_⟩
    · intro hv_not_rem
      have hRemNil : lkRem = [] := by
        dsimp only [lkRem]
        rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
        intro f hf
        simp only [decide_eq_true_eq]
        intro hvf
        exact hv_not_rem (Finset.mem_filter.mpr ⟨Finset.mem_univ v, f, hf, hvf⟩)
      have hUnionEq : lkLV ∪ lkRV = lkAmbV := by
        ext u
        simp only [lkLV, lkRV, lkAmbV, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and]
        constructor
        · rintro (⟨s, hs, hus⟩ | ⟨s, hs, hus⟩)
          · exact ⟨s, hSubL s hs, hus⟩
          · exact ⟨s, hSubR s hs, hus⟩
        · rintro ⟨s, hs, hus⟩
          have hs' := hPermLk3.mem_iff.mp hs
          rw [hRemNil, List.nil_append, List.mem_append] at hs'
          rcases hs' with hsL | hsR
          · exact Or.inl ⟨s, hsL, hus⟩
          · exact Or.inr ⟨s, hsR, hus⟩
      have hRemLen0 : lkRem.length = 0 := by rw [hRemNil]; rfl
      rw [hUnionEq, hCardAmbV, hCardLV, hCardRV] at hUnionInter
      omega
    · intro hv_rem hInterNe
      obtain ⟨f_rem₀, hf_rem₀, hvf_rem₀⟩ := (Finset.mem_filter.mp hv_rem).2
      have hPosRem : 1 ≤ lkRem.length := by
        have hmem : f_rem₀ \ {v} ∈ lkRem :=
          List.mem_map.mpr ⟨f_rem₀, List.mem_filter.mpr ⟨hf_rem₀, decide_eq_true hvf_rem₀⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hV_LR_eq : Finset.univ.filter (fun u => ∃ s ∈ lkL ++ lkR, u ∈ s) = lkLV ∪ lkRV := by
        ext u
        simp only [lkLV, lkRV, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          List.mem_append, or_and_right, exists_or]
      obtain ⟨w₀, hw₀⟩ := hInterNe
      obtain ⟨hw₀_L, hw₀_R⟩ := Finset.mem_inter.mp hw₀
      have hConnLR : IsSimpleGraphConn (lkLV ∪ lkRV) (lkL ++ lkR) := by
        refine ⟨⟨w₀, Finset.mem_union_left _ hw₀_L⟩, ?_⟩
        have hMonoL : ∀ {a b : Fin N},
            Relation.ReflTransGen (fun x y => ∃ s ∈ lkL, x ∈ s ∧ y ∈ s) a b →
            Relation.ReflTransGen (fun x y => ∃ s ∈ lkL ++ lkR, x ∈ s ∧ y ∈ s) a b := by
          intro a b h
          exact Relation.ReflTransGen.mono
            (fun _ _ ⟨s, hs, hxy⟩ => ⟨s, List.mem_append_left _ hs, hxy⟩) a b h
        have hMonoR : ∀ {a b : Fin N},
            Relation.ReflTransGen (fun x y => ∃ s ∈ lkR, x ∈ s ∧ y ∈ s) a b →
            Relation.ReflTransGen (fun x y => ∃ s ∈ lkL ++ lkR, x ∈ s ∧ y ∈ s) a b := by
          intro a b h
          exact Relation.ReflTransGen.mono
            (fun _ _ ⟨s, hs, hxy⟩ => ⟨s, List.mem_append_right _ hs, hxy⟩) a b h
        have hToW : ∀ u ∈ lkLV ∪ lkRV,
            Relation.ReflTransGen (fun x y => ∃ s ∈ lkL ++ lkR, x ∈ s ∧ y ∈ s) u w₀ := by
          intro u hu
          rcases Finset.mem_union.mp hu with huL | huR
          · exact hMonoL (hConnL.2 u huL w₀ hw₀_L)
          · exact hMonoR (hConnR.2 u huR w₀ hw₀_R)
        have hFromW : ∀ u ∈ lkLV ∪ lkRV,
            Relation.ReflTransGen (fun x y => ∃ s ∈ lkL ++ lkR, x ∈ s ∧ y ∈ s) w₀ u := by
          intro u hu
          rcases Finset.mem_union.mp hu with huL | huR
          · exact hMonoL (hConnL.2 w₀ hw₀_L u huL)
          · exact hMonoR (hConnR.2 w₀ hw₀_R u huR)
        intro u₁ hu₁ u₂ hu₂
        exact Relation.ReflTransGen.trans (hToW u₁ hu₁) (hFromW u₂ hu₂)
      have hSubLR : ∀ s ∈ lkL ++ lkR, s ∈ lkAmb := by
        intro s hs
        rcases List.mem_append.mp hs with hsL | hsR
        · exact hSubL s hsL
        · exact hSubR s hsR
      have hCardUnion : (lkLV ∪ lkRV).card = (lkL ++ lkR).length + 1 := by
        have hConn' : IsSimpleGraphConn
            (Finset.univ.filter (fun u => ∃ s ∈ lkL ++ lkR, u ∈ s)) (lkL ++ lkR) := by
          rwa [hV_LR_eq]
        have hc := hProperSub (lkL ++ lkR) hNodupLR hSubLR
          (by rw [List.length_append]; omega) hConn'
        rwa [hV_LR_eq] at hc
      rw [List.length_append] at hCardUnion
      rw [hCardUnion, hCardLV, hCardRV] at hUnionInter
      omega

  have hSeamHandshaking : ∀ (V_s : Finset (Fin N)) (I_s : Finset (Finset (Fin N)))
      (v_lo v_hi : Fin N),
      v_lo ∈ V_s →
      v_hi ∈ V_s →
      v_lo ≠ v_hi →
      (∀ e ∈ I_s, e.card = 2 ∧ e ⊆ V_s) →
      (I_s.filter (fun e => v_lo ∈ e)).card = 1 →
      (I_s.filter (fun e => v_hi ∈ e)).card = 1 →
      (∀ v ∈ V_s, v ≠ v_lo → v ≠ v_hi → (I_s.filter (fun e => v ∈ e)).card = 2) →
      I_s.Nonempty ∧
      Finset.biUnion I_s id = V_s ∧
      (Finset.biUnion I_s id).card = I_s.card + 1 := by
    intro V_s I_s v_lo v_hi hv_lo hv_hi hlo_ne_hi hEdges deg_lo deg_hi deg_int
    have hIne : I_s.Nonempty := by
      obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (I_s.filter (fun e => v_lo ∈ e)).card)
      exact ⟨e, (Finset.mem_filter.mp he).1⟩
    have hBiUnion : Finset.biUnion I_s id = V_s := by
      ext v
      simp only [Finset.mem_biUnion, id_eq]
      constructor
      · rintro ⟨e, he, hve⟩
        exact (hEdges e he).2 hve
      · intro hv
        have hdeg_pos : 0 < (I_s.filter (fun e => v ∈ e)).card := by
          by_cases h1 : v = v_lo
          · subst h1; omega
          · by_cases h2 : v = v_hi
            · subst h2; omega
            · have hd := deg_int v hv h1 h2; omega
        obtain ⟨e, he_filt⟩ := Finset.card_pos.mp hdeg_pos
        exact ⟨e, (Finset.mem_filter.mp he_filt).1, (Finset.mem_filter.mp he_filt).2⟩
    let V_1 := V_s.erase v_lo
    have hv_hi_V1 : v_hi ∈ V_1 := Finset.mem_erase.mpr ⟨hlo_ne_hi.symm, hv_hi⟩
    let V_int := V_1.erase v_hi
    have hCardV1 : V_1.card + 1 = V_s.card := Finset.card_erase_add_one hv_lo
    have hCardVint : V_int.card + 1 = V_1.card := Finset.card_erase_add_one hv_hi_V1
    let degFn : Fin N → ℕ := fun v => (I_s.filter (fun e => v ∈ e)).card
    have hSum1 : degFn v_lo + ∑ v ∈ V_1, degFn v = ∑ v ∈ V_s, degFn v :=
      Finset.add_sum_erase V_s degFn hv_lo
    have hSum2 : degFn v_hi + ∑ v ∈ V_int, degFn v = ∑ v ∈ V_1, degFn v :=
      Finset.add_sum_erase V_1 degFn hv_hi_V1
    have hSumInt : ∑ v ∈ V_int, degFn v = 2 * V_int.card := by
      have hcongr : ∀ v ∈ V_int, degFn v = 2 := by
        intro v hv
        obtain ⟨hne_hi, hv1⟩ := Finset.mem_erase.mp hv
        obtain ⟨hne_lo, hvs⟩ := Finset.mem_erase.mp hv1
        exact deg_int v hvs hne_lo hne_hi
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
    have hdc := hDoubleCount V_s I_s hEdges
    change ∑ v ∈ V_s, degFn v = 2 * I_s.card at hdc
    have hdeg_lo' : degFn v_lo = 1 := deg_lo
    have hdeg_hi' : degFn v_hi = 1 := deg_hi
    refine ⟨hIne, hBiUnion, ?_⟩
    rw [hBiUnion]
    omega

  
  
  
  have hCompSimp : ∀ f : Finset (Fin N), IsCompact (simplexCarrier N f) := by
    intro f
    let C_cube : Set (Fin N → ℝ) := Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1)
    have hCompCubeN : IsCompact C_cube := isCompact_univ_pi (fun _ => isCompact_Icc)
    have hClosedSimp : IsClosed (simplexCarrier N f) := by
      have hEq : simplexCarrier N f =
          ((⋂ i : Fin N, {w : Fin N → ℝ | 0 ≤ w i}) ∩
            {w : Fin N → ℝ | ∑ i : Fin N, w i = 1}) ∩
          (⋂ i : Fin N, ⋂ (_ : i ∉ f), {w : Fin N → ℝ | w i = 0}) := by
        ext w
        simp only [simplexCarrier, Set.mem_ofPred, Set.mem_inter_iff, Set.mem_iInter]
        tauto
      rw [hEq]
      exact ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)).inter
        (isClosed_iInter fun i => isClosed_iInter fun _ =>
          isClosed_eq (continuous_apply i) continuous_const)
    refine hCompCubeN.of_isClosed_subset hClosedSimp ?_
    intro w hw i _
    exact ⟨hw.1 i, le_trans (Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i))
      (le_of_eq hw.2.1)⟩

  have hCompSurf : ∀ L : List (Finset (Fin N)), IsCompact (surf2Carrier N L) := by
    intro L
    have hEq : surf2Carrier N L = ⋃ f ∈ L.toFinset, simplexCarrier N f := by
      ext w
      simp only [surf2Carrier, Set.mem_ofPred, Set.mem_iUnion, List.mem_toFinset, exists_prop]
    rw [hEq]
    exact L.toFinset.finite_toSet.isCompact_biUnion (fun f _ => hCompSimp f)

  have hCompSq : IsCompact (closedSquare2 1) := by
    have hEq : closedSquare2 1 = Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
      ext ⟨x, y⟩
      simp only [closedSquare2, Set.mem_ofPred, Set.mem_prod, Set.mem_Icc, abs_le]
    rw [hEq]
    exact isCompact_Icc.prod isCompact_Icc

  have hCompCube3 : IsCompact (closedCube3 1) := by
    have hEq : closedCube3 1 =
        (WithLp.toLp 2) '' (Set.univ.pi (fun _ : Fin 3 => Set.Icc (-1 : ℝ) 1)) := by
      ext q
      simp only [closedCube3, Set.mem_ofPred, Set.mem_image, Set.mem_univ_pi, Set.mem_Icc, abs_le]
      constructor
      · intro hq
        exact ⟨q.ofLp, hq, rfl⟩
      · rintro ⟨f, hf, rfl⟩
        exact hf
    rw [hEq]
    exact (isCompact_univ_pi (fun _ => isCompact_Icc)).image
      (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ))

  have hCont_ref : Continuous ι_ref := ι_ref.continuous_of_finiteDimensional

  have hPatchPullback : ∀ (tris_amb tris : List (Finset (Fin N))) (ψ_Q : ℝ × ℝ → R3),
      IsClosedCombSurf2 N tris_amb →
      tris.Nodup →
      (∀ f ∈ tris, f ∈ tris_amb) →
      (surf2BdryEdges N tris).Nonempty →
      Set.InjOn ι_ref (surf2Carrier N tris) →
      ContinuousOn ψ_Q (closedSquare2 1) →
      Set.InjOn ψ_Q (closedSquare2 1) →
      Set.MapsTo ψ_Q (closedSquare2 1) (closedCube3 1) →
      ι_ref '' surf2Carrier N tris = E_safe '' (ψ_Q '' closedSquare2 1) →
      IsFC1SContractiblePatch N tris ∧
      (∀ v ∈ surf2Verts N tris,
        let lkSub := (tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkSubV := Finset.univ.filter (fun u => ∃ s ∈ lkSub, u ∈ s)
        IsSimpleGraphConn lkSubV lkSub) ∧
      (Finset.biUnion (surf2BdryEdges N tris) id).card = (surf2BdryEdges N tris).card := by
    intro tris_amb tris ψ_Q hClosed hNodup hSub hBdryNe hInj_S hCont_ψ hInj_ψ hMaps_ψ hImgEq
    let S := surf2Carrier N tris
    let Y := ι_ref '' S
    let f_sq : ℝ × ℝ → (Fin M → ℝ) := fun p => E_safe (ψ_Q p)
    have hCont_fsq : ContinuousOn f_sq (closedSquare2 1) :=
      hCont_Esafe.comp hCont_ψ hMaps_ψ
    have hBij_sq : Set.BijOn f_sq (closedSquare2 1) Y := by
      refine ⟨?_, ?_, ?_⟩
      · intro p hp
        change E_safe (ψ_Q p) ∈ Y
        rw [show Y = ι_ref '' S from rfl, hImgEq]
        exact Set.mem_image_of_mem E_safe (Set.mem_image_of_mem ψ_Q hp)
      · intro p₁ hp₁ p₂ hp₂ heq
        exact hInj_ψ hp₁ hp₂ (hInj_Esafe (hMaps_ψ hp₁) (hMaps_ψ hp₂) heq)
      · intro y hy
        rw [show Y = ι_ref '' S from rfl, hImgEq] at hy
        rcases hy with ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        exact ⟨p, hp, rfl⟩
    have hBij_S : Set.BijOn ι_ref S Y :=
      ⟨Set.mapsTo_image ι_ref S, hInj_S, fun _ hy => hy⟩
    have : CompactSpace ↥(closedSquare2 1) := isCompact_iff_compactSpace.mp hCompSq
    have : CompactSpace ↥S := isCompact_iff_compactSpace.mp (hCompSurf tris)
    let e_sq_eqv : ↥(closedSquare2 1) ≃ ↥Y :=
      Equiv.ofBijective (Set.MapsTo.restrict f_sq (closedSquare2 1) Y hBij_sq.mapsTo)
        hBij_sq.bijective
    have hCont_esq : Continuous ⇑e_sq_eqv := hCont_fsq.mapsToRestrict hBij_sq.mapsTo
    let e_sq : ↥(closedSquare2 1) ≃ₜ ↥Y := hCont_esq.homeoOfEquivCompactToT2
    let e_S_eqv : ↥S ≃ ↥Y :=
      Equiv.ofBijective (Set.MapsTo.restrict ι_ref S Y hBij_S.mapsTo) hBij_S.bijective
    have hCont_eS : Continuous ⇑e_S_eqv :=
      (hCont_ref.continuousOn).mapsToRestrict hBij_S.mapsTo
    let e_S : ↥S ≃ₜ ↥Y := hCont_eS.homeoOfEquivCompactToT2
    let H : ↥S ≃ₜ ↥(closedSquare2 1) := e_S.trans e_sq.symm
    let φ : (Fin N → ℝ) → ℝ × ℝ := fun w => if hw : w ∈ S then (H ⟨w, hw⟩).1 else (0, 0)
    let ψ : ℝ × ℝ → (Fin N → ℝ) :=
      fun p => if hp : p ∈ closedSquare2 1 then (H.symm ⟨p, hp⟩).1 else 0
    have hCont_φ : ContinuousOn φ S := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hdom : S.domRestrict φ = fun x : ↥S => (H x).1 := by
        funext x
        dsimp only [Set.domRestrict, φ]
        rw [dif_pos x.2]
      rw [hdom]
      exact continuous_subtype_val.comp H.continuous
    have hCont_ψ_out : ContinuousOn ψ (closedSquare2 1) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hdom : (closedSquare2 1).domRestrict ψ = fun x : ↥(closedSquare2 1) => (H.symm x).1 := by
        funext x
        dsimp only [Set.domRestrict, ψ]
        rw [dif_pos x.2]
      rw [hdom]
      exact continuous_subtype_val.comp H.symm.continuous
    have hMaps_φ : Set.MapsTo φ S (closedSquare2 1) := by
      intro w hw
      dsimp only [φ]
      rw [dif_pos hw]
      exact (H ⟨w, hw⟩).2
    have hMaps_ψ_out : Set.MapsTo ψ (closedSquare2 1) S := by
      intro p hp
      dsimp only [ψ]
      rw [dif_pos hp]
      exact (H.symm ⟨p, hp⟩).2
    have hLeft_φψ : ∀ w ∈ S, ψ (φ w) = w := by
      intro w hw
      have hφ_mem : φ w ∈ closedSquare2 1 := hMaps_φ hw
      dsimp only [ψ]
      rw [dif_pos hφ_mem]
      have hsub : (⟨φ w, hφ_mem⟩ : ↥(closedSquare2 1)) = H ⟨w, hw⟩ := by
        ext1
        dsimp only [φ]
        rw [dif_pos hw]
      rw [hsub, H.symm_apply_apply]
    have hRight_φψ : ∀ p ∈ closedSquare2 1, φ (ψ p) = p := by
      intro p hp
      have hψ_mem : ψ p ∈ S := hMaps_ψ_out hp
      dsimp only [φ]
      rw [dif_pos hψ_mem]
      have hsub : (⟨ψ p, hψ_mem⟩ : ↥S) = H.symm ⟨p, hp⟩ := by
        ext1
        dsimp only [ψ]
        rw [dif_pos hp]
      rw [hsub, H.apply_symm_apply]
    obtain ⟨hPatch, hLkConn, _, hCardRim⟩ :=
      hTk.2.2.1 N tris_amb tris φ ψ hClosed hNodup hSub hBdryNe
        hCont_φ hCont_ψ_out hMaps_φ hMaps_ψ_out hLeft_φψ hRight_φψ
    exact ⟨hPatch, hLkConn, hCardRim⟩

  
  have hSubPre_rem : surf2Carrier N tris_rem ⊆ surf2Carrier N tris_pre :=
    fun _ ⟨f, hf, hwf⟩ => ⟨f, hPerm_pre.mem_iff.mpr (List.mem_append_left _ hf), hwf⟩
  have hSubPre_AL : surf2Carrier N tris_A_left ⊆ surf2Carrier N tris_pre :=
    fun _ ⟨f, hf, hwf⟩ =>
      ⟨f, hPerm_pre.mem_iff.mpr (List.mem_append_right _ (List.mem_append_left _ hf)), hwf⟩
  have hSubPre_AR : surf2Carrier N tris_A_right ⊆ surf2Carrier N tris_pre :=
    fun _ ⟨f, hf, hwf⟩ =>
      ⟨f, hPerm_pre.mem_iff.mpr (List.mem_append_right _ (List.mem_append_right _ hf)), hwf⟩
  have hSubPost_Dneg : surf2Carrier N tris_D_neg ⊆ surf2Carrier N tris_post :=
    fun _ ⟨f, hf, hwf⟩ =>
      ⟨f, hPerm_post.mem_iff.mpr (List.mem_append_right _ (List.mem_append_left _ hf)), hwf⟩
  have hSubPost_Dpos : surf2Carrier N tris_D_pos ⊆ surf2Carrier N tris_post :=
    fun _ ⟨f, hf, hwf⟩ =>
      ⟨f, hPerm_post.mem_iff.mpr (List.mem_append_right _ (List.mem_append_right _ hf)), hwf⟩

  
  have hRimPtInRem : ∀ q : R3,
      q ∈ closedCube3 1 → max (|q 0|) (|q 1|) = 1 → |q 2| = 1 / 2 →
      E_safe q ∈ ι_ref '' surf2Carrier N tris_rem := by
    intro q hq_cube hq_max hq_z
    rw [hCarr_rem]
    refine ⟨hEsafe_SCstar q hq_cube hq_max, ?_⟩
    rintro ⟨q', ⟨hq'_cube, _, hq'_lt⟩, heq⟩
    have hqq' : q' = q := hInj_Esafe hq'_cube hq_cube heq
    rw [hqq', hq_z] at hq'_lt
    linarith

  have hPullbackInterNe : ∀ {U₁ U₂ : Set (Fin N → ℝ)},
      U₁ ⊆ K'.carrier → U₂ ⊆ K'.carrier →
      ((ι_ref '' U₁) ∩ (ι_ref '' U₂)).Nonempty →
      (U₁ ∩ U₂).Nonempty := by
    rintro U₁ U₂ hU₁ hU₂ ⟨y, ⟨w₁, hw₁, rfl⟩, ⟨w₂, hw₂, hw₂_eq⟩⟩
    have heq : w₂ = w₁ := hInj_ref (hU₂ hw₂) (hU₁ hw₁) hw₂_eq
    exact ⟨w₁, hw₁, heq ▸ hw₂⟩

  
  have hInterNe_Dneg_rem : (surf2Carrier N tris_D_neg ∩ surf2Carrier N tris_rem).Nonempty := by
    refine hPullbackInterNe (hSubPost_Dneg.trans hSubK_post) (hSubPre_rem.trans hSubK_pre) ?_
    let q := BraidClosure.mkR3 1 0 (-(1 / 2 : ℝ))
    have hq_cube : q ∈ closedCube3 1 := hMkR3_cube (by norm_num) (by norm_num) (by norm_num)
    have hq_max : max (|q 0|) (|q 1|) = 1 := by
      rw [(hMkR3 1 0 (-(1 / 2 : ℝ))).1, (hMkR3 1 0 (-(1 / 2 : ℝ))).2.1]; norm_num
    have hq_z : |q 2| = 1 / 2 := by
      rw [(hMkR3 1 0 (-(1 / 2 : ℝ))).2.2]; norm_num
    refine ⟨E_safe q, ?_, hRimPtInRem q hq_cube hq_max hq_z⟩
    rw [hCarr_Dneg]
    exact ⟨q, ⟨hq_cube, (hMkR3 1 0 (-(1 / 2 : ℝ))).2.2⟩, rfl⟩

  have hInterNe_Dpos_rem : (surf2Carrier N tris_D_pos ∩ surf2Carrier N tris_rem).Nonempty := by
    refine hPullbackInterNe (hSubPost_Dpos.trans hSubK_post) (hSubPre_rem.trans hSubK_pre) ?_
    let q := BraidClosure.mkR3 1 0 (1 / 2 : ℝ)
    have hq_cube : q ∈ closedCube3 1 := hMkR3_cube (by norm_num) (by norm_num) (by norm_num)
    have hq_max : max (|q 0|) (|q 1|) = 1 := by
      rw [(hMkR3 1 0 (1 / 2 : ℝ)).1, (hMkR3 1 0 (1 / 2 : ℝ)).2.1]; norm_num
    have hq_z : |q 2| = 1 / 2 := by
      rw [(hMkR3 1 0 (1 / 2 : ℝ)).2.2]; norm_num
    refine ⟨E_safe q, ?_, hRimPtInRem q hq_cube hq_max hq_z⟩
    rw [hCarr_Dpos]
    exact ⟨q, ⟨hq_cube, (hMkR3 1 0 (1 / 2 : ℝ)).2.2⟩, rfl⟩

  have hInterNe_AL_rem : (surf2Carrier N tris_A_left ∩ surf2Carrier N tris_rem).Nonempty := by
    refine hPullbackInterNe (hSubPre_AL.trans hSubK_pre) (hSubPre_rem.trans hSubK_pre) ?_
    let q := BraidClosure.mkR3 (-1) 0 (-(1 / 2 : ℝ))
    have hq_cube : q ∈ closedCube3 1 := hMkR3_cube (by norm_num) (by norm_num) (by norm_num)
    have hq_max : max (|q 0|) (|q 1|) = 1 := by
      rw [(hMkR3 (-1) 0 (-(1 / 2 : ℝ))).1, (hMkR3 (-1) 0 (-(1 / 2 : ℝ))).2.1]; norm_num
    have hq_z : |q 2| = 1 / 2 := by
      rw [(hMkR3 (-1) 0 (-(1 / 2 : ℝ))).2.2]; norm_num
    refine ⟨E_safe q, ?_, hRimPtInRem q hq_cube hq_max hq_z⟩
    rw [hCarr_AL]
    refine ⟨q, ⟨hq_cube, hq_max, le_of_eq hq_z, ?_⟩, rfl⟩
    rw [(hMkR3 (-1) 0 (-(1 / 2 : ℝ))).1]; norm_num

  have hInterNe_AR_rem : (surf2Carrier N tris_A_right ∩ surf2Carrier N tris_rem).Nonempty := by
    refine hPullbackInterNe (hSubPre_AR.trans hSubK_pre) (hSubPre_rem.trans hSubK_pre) ?_
    let q := BraidClosure.mkR3 1 0 (-(1 / 2 : ℝ))
    have hq_cube : q ∈ closedCube3 1 := hMkR3_cube (by norm_num) (by norm_num) (by norm_num)
    have hq_max : max (|q 0|) (|q 1|) = 1 := by
      rw [(hMkR3 1 0 (-(1 / 2 : ℝ))).1, (hMkR3 1 0 (-(1 / 2 : ℝ))).2.1]; norm_num
    have hq_z : |q 2| = 1 / 2 := by
      rw [(hMkR3 1 0 (-(1 / 2 : ℝ))).2.2]; norm_num
    refine ⟨E_safe q, ?_, hRimPtInRem q hq_cube hq_max hq_z⟩
    rw [hCarr_AR]
    refine ⟨q, ⟨hq_cube, hq_max, le_of_eq hq_z, ?_⟩, rfl⟩
    rw [(hMkR3 1 0 (-(1 / 2 : ℝ))).1]; norm_num

  
  have hSwap3Left : ∀ (A B C : List (Finset (Fin N))),
      List.Perm (A ++ (B ++ C)) (B ++ (A ++ C)) := by
    intro A B C
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right C List.perm_append_comm

  have hSwap3Right : ∀ (A B C : List (Finset (Fin N))),
      List.Perm (A ++ (B ++ C)) (C ++ (A ++ B)) := by
    intro A B C
    exact (List.Perm.append_left A List.perm_append_comm).trans (hSwap3Left A C B)

  have hPerm_Dneg : List.Perm tris_post (tris_D_neg ++ (tris_rem ++ tris_D_pos)) :=
    hPerm_post.trans (hSwap3Left tris_rem tris_D_neg tris_D_pos)

  have hPerm_Dpos : List.Perm tris_post (tris_D_pos ++ (tris_rem ++ tris_D_neg)) :=
    hPerm_post.trans (hSwap3Right tris_rem tris_D_neg tris_D_pos)

  have hPerm_AL : List.Perm tris_pre (tris_A_left ++ (tris_rem ++ tris_A_right)) :=
    hPerm_pre.trans (hSwap3Left tris_rem tris_A_left tris_A_right)

  have hPerm_AR : List.Perm tris_pre (tris_A_right ++ (tris_rem ++ tris_A_left)) :=
    hPerm_pre.trans (hSwap3Right tris_rem tris_A_left tris_A_right)

  let R_neg := surf2BdryEdges N tris_D_neg
  let R_pos := surf2BdryEdges N tris_D_pos

  obtain ⟨hNodup_Dneg, _, hSubAmb_Dneg, _, _, _, _, hNeFn_Dneg⟩ :=
    hSplit2 tris_post tris_D_neg (tris_rem ++ tris_D_pos) hClosed_post hPerm_Dneg
  obtain ⟨hNodup_Dpos, _, hSubAmb_Dpos, _, _, _, _, hNeFn_Dpos⟩ :=
    hSplit2 tris_post tris_D_pos (tris_rem ++ tris_D_neg) hClosed_post hPerm_Dpos
  obtain ⟨hNodup_AL, _, hSubAmb_AL, _, _, _, _, hNeFn_AL⟩ :=
    hSplit2 tris_pre tris_A_left (tris_rem ++ tris_A_right) hClosed_pre hPerm_AL
  obtain ⟨hNodup_AR, _, hSubAmb_AR, _, _, _, _, hNeFn_AR⟩ :=
    hSplit2 tris_pre tris_A_right (tris_rem ++ tris_A_left) hClosed_pre hPerm_AR

  have hSubAppLeft : ∀ {L₁ L₂ : List (Finset (Fin N))},
      surf2Carrier N L₁ ⊆ surf2Carrier N (L₁ ++ L₂) := by
    rintro L₁ L₂ _ ⟨f, hf, hwf⟩
    exact ⟨f, List.mem_append_left _ hf, hwf⟩

  have hRneg_ne : R_neg.Nonempty :=
    hNeFn_Dneg (hInterNe_Dneg_rem.mono (Set.inter_subset_inter_right _ hSubAppLeft))
  have hRpos_ne : R_pos.Nonempty :=
    hNeFn_Dpos (hInterNe_Dpos_rem.mono (Set.inter_subset_inter_right _ hSubAppLeft))
  have hBdryAL_ne : (surf2BdryEdges N tris_A_left).Nonempty :=
    hNeFn_AL (hInterNe_AL_rem.mono (Set.inter_subset_inter_right _ hSubAppLeft))
  have hBdryAR_ne : (surf2BdryEdges N tris_A_right).Nonempty :=
    hNeFn_AR (hInterNe_AR_rem.mono (Set.inter_subset_inter_right _ hSubAppLeft))

  
  have hSliceDom : ∀ z₀ : ℝ, |z₀| ≤ 1 →
      let ψ_z : ℝ × ℝ → R3 := fun p => BraidClosure.mkR3 p.1 p.2 z₀
      ContinuousOn ψ_z (closedSquare2 1) ∧
      Set.InjOn ψ_z (closedSquare2 1) ∧
      Set.MapsTo ψ_z (closedSquare2 1) (closedCube3 1) ∧
      ψ_z '' closedSquare2 1 = {q : R3 | q ∈ closedCube3 1 ∧ q 2 = z₀} := by
    intro z₀ hz₀ ψ_z
    refine ⟨(hCont_mkR3 continuous_fst continuous_snd continuous_const).continuousOn, ?_, ?_, ?_⟩
    · intro p₁ _ p₂ _ heq
      have h0 : p₁.1 = p₂.1 := by
        simpa only [ψ_z, (hMkR3 p₁.1 p₁.2 z₀).1, (hMkR3 p₂.1 p₂.2 z₀).1] using
          congrArg (fun q : R3 => q 0) heq
      have h1 : p₁.2 = p₂.2 := by
        simpa only [ψ_z, (hMkR3 p₁.1 p₁.2 z₀).2.1, (hMkR3 p₂.1 p₂.2 z₀).2.1] using
          congrArg (fun q : R3 => q 1) heq
      exact Prod.ext h0 h1
    · intro p hp
      exact hMkR3_cube hp.1 hp.2 hz₀
    · ext q
      simp only [Set.mem_image, Set.mem_ofPred]
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨hMkR3_cube hp.1 hp.2 hz₀, (hMkR3 p.1 p.2 z₀).2.2⟩
      · rintro ⟨hq_cube, hq2⟩
        refine ⟨(q 0, q 1), ⟨hq_cube 0, hq_cube 1⟩, ?_⟩
        exact hR3_ext (hMkR3 (q 0) (q 1) z₀).1 (hMkR3 (q 0) (q 1) z₀).2.1
          ((hMkR3 (q 0) (q 1) z₀).2.2.trans hq2.symm)

  obtain ⟨hCont_ψDn, hInj_ψDn, hMaps_ψDn, hImg_ψDn⟩ :=
    hSliceDom (-(1 / 2 : ℝ)) (by norm_num)
  obtain ⟨hCont_ψDp, hInj_ψDp, hMaps_ψDp, hImg_ψDp⟩ :=
    hSliceDom (1 / 2 : ℝ) (by norm_num)

  obtain ⟨_, hCont_ALPsi, hMaps_ALPhi, hMaps_ALPsi, hRight_AL, hLeft_AL,
          _, hCont_ARPsi, hMaps_ARPhi, hMaps_ARPsi, hRight_AR, hLeft_AR⟩ := hTk.2.2.2.2

  have hInj_ALPsi : Set.InjOn fc1spALeftPsi (closedSquare2 1) :=
    fun p₁ hp₁ p₂ hp₂ heq => by rw [← hLeft_AL p₁ hp₁, ← hLeft_AL p₂ hp₂, heq]
  have hImg_ALPsi : fc1spALeftPsi '' closedSquare2 1 = fc1spALeftDomSet := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩; exact hMaps_ALPsi hp
    · intro hq; exact ⟨fc1spALeftPhi q, hMaps_ALPhi hq, hRight_AL q hq⟩

  have hInj_ARPsi : Set.InjOn fc1spARightPsi (closedSquare2 1) :=
    fun p₁ hp₁ p₂ hp₂ heq => by rw [← hLeft_AR p₁ hp₁, ← hLeft_AR p₂ hp₂, heq]
  have hImg_ARPsi : fc1spARightPsi '' closedSquare2 1 = fc1spARightDomSet := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩; exact hMaps_ARPsi hp
    · intro hq; exact ⟨fc1spARightPhi q, hMaps_ARPhi hq, hRight_AR q hq⟩

  obtain ⟨hPatch_Dneg, _, hCard_Rneg⟩ :=
    hPatchPullback tris_post tris_D_neg (fun p => BraidClosure.mkR3 p.1 p.2 (-(1 / 2 : ℝ)))
      hClosed_post hNodup_Dneg hSubAmb_Dneg hRneg_ne
      (hInj_ref.mono (hSubPost_Dneg.trans hSubK_post))
      hCont_ψDn hInj_ψDn hMaps_ψDn (by rw [hImg_ψDn, hCarr_Dneg])

  obtain ⟨hPatch_Dpos, _, hCard_Rpos⟩ :=
    hPatchPullback tris_post tris_D_pos (fun p => BraidClosure.mkR3 p.1 p.2 (1 / 2 : ℝ))
      hClosed_post hNodup_Dpos hSubAmb_Dpos hRpos_ne
      (hInj_ref.mono (hSubPost_Dpos.trans hSubK_post))
      hCont_ψDp hInj_ψDp hMaps_ψDp (by rw [hImg_ψDp, hCarr_Dpos])

  obtain ⟨hPatch_AL, hConnLk_AL, _⟩ :=
    hPatchPullback tris_pre tris_A_left fc1spALeftPsi
      hClosed_pre hNodup_AL hSubAmb_AL hBdryAL_ne
      (hInj_ref.mono (hSubPre_AL.trans hSubK_pre))
      hCont_ALPsi hInj_ALPsi (fun p hp => (hMaps_ALPsi hp).1) (by rw [hImg_ALPsi, hCarr_AL])

  obtain ⟨hPatch_AR, hConnLk_AR, _⟩ :=
    hPatchPullback tris_pre tris_A_right fc1spARightPsi
      hClosed_pre hNodup_AR hSubAmb_AR hBdryAR_ne
      (hInj_ref.mono (hSubPre_AR.trans hSubK_pre))
      hCont_ARPsi hInj_ARPsi (fun p hp => (hMaps_ARPsi hp).1) (by rw [hImg_ARPsi, hCarr_AR])

  
  obtain ⟨hBdryCapUnion, hDisj_R, hDisj_VR⟩ := hDisjCapAlg tris_D_neg tris_D_pos hDisj_VD
  obtain ⟨_, _, _, _, hBdryRem_pre, _, hVertsRem_pre, _⟩ :=
    hSplit2 tris_pre tris_rem (tris_A_left ++ tris_A_right) hClosed_pre hPerm_pre
  obtain ⟨_, _, _, _, hBdryRem_post, hBdryCaps_post, hVertsRem_post, _⟩ :=
    hSplit2 tris_post tris_rem (tris_D_neg ++ tris_D_pos) hClosed_post hPerm_post

  have hBdryRemEqRims : surf2BdryEdges N tris_rem = R_neg ∪ R_pos := by
    rw [hBdryRem_post, ← hBdryCaps_post, hBdryCapUnion]

  
  
  
  let Γ : ℝ → Set R3 := fun s => {q : R3 | q 0 = 0 ∧ q 1 = s ∧ |q 2| ≤ 1 / 2}

  have hDomInterEq : fc1spALeftDomSet ∩ fc1spARightDomSet = Γ (-1) ∪ Γ 1 := by
    ext q
    simp only [fc1spALeftDomSet, fc1spARightDomSet, Γ, Set.mem_inter_iff, Set.mem_union,
      Set.mem_ofPred]
    constructor
    · rintro ⟨⟨_, hmax, hq2, hq0_le⟩, ⟨_, _, _, hq0_ge⟩⟩
      have hq0 : q 0 = 0 := le_antisymm hq0_le hq0_ge
      rw [hq0, abs_zero, max_eq_right (abs_nonneg (q 1))] at hmax
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hmax with hq1_pos | hq1_neg
      · exact Or.inr ⟨hq0, hq1_pos, hq2⟩
      · exact Or.inl ⟨hq0, hq1_neg, hq2⟩
    · rintro (⟨hq0, hq1, hq2⟩ | ⟨hq0, hq1, hq2⟩)
      · have hcube : q ∈ closedCube3 1 := by
          intro i; fin_cases i
          · change |q 0| ≤ 1; rw [hq0]; norm_num
          · change |q 1| ≤ 1; rw [hq1]; norm_num
          · change |q 2| ≤ 1; linarith
        have hmax : max (|q 0|) (|q 1|) = 1 := by rw [hq0, hq1]; norm_num
        exact ⟨⟨hcube, hmax, hq2, by linarith⟩, ⟨hcube, hmax, hq2, by linarith⟩⟩
      · have hcube : q ∈ closedCube3 1 := by
          intro i; fin_cases i
          · change |q 0| ≤ 1; rw [hq0]; norm_num
          · change |q 1| ≤ 1; rw [hq1]; norm_num
          · change |q 2| ≤ 1; linarith
        have hmax : max (|q 0|) (|q 1|) = 1 := by rw [hq0, hq1]; norm_num
        exact ⟨⟨hcube, hmax, hq2, by linarith⟩, ⟨hcube, hmax, hq2, by linarith⟩⟩

  have hΓ_sub_cube : ∀ s : ℝ, (s = -1 ∨ s = 1) → Γ s ⊆ closedCube3 1 := by
    intro s hs q ⟨hq0, hq1, hq2⟩ i
    have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    fin_cases i
    · change |q 0| ≤ 1; rw [hq0]; norm_num
    · change |q 1| ≤ 1; rw [hq1, hs_abs]
    · change |q 2| ≤ 1; linarith

  have hClosed_Esafe_Γ : ∀ s : ℝ, (s = -1 ∨ s = 1) → IsClosed (E_safe '' Γ s) := by
    intro s hs
    have hCont_coord : ∀ i : Fin 3, Continuous (fun q : R3 => q i) :=
      fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
    have hClosed_Γ : IsClosed (Γ s) := by
      have hEq : Γ s = ({q : R3 | q 0 = 0} ∩ {q : R3 | q 1 = s}) ∩
          {q : R3 | |q 2| ≤ 1 / 2} := by
        ext q; simp only [Γ, Set.mem_ofPred, Set.mem_inter_iff]; tauto
      rw [hEq]
      exact ((isClosed_eq (hCont_coord 0) continuous_const).inter
        (isClosed_eq (hCont_coord 1) continuous_const)).inter
        (isClosed_le (hCont_coord 2).abs continuous_const)
    have hComp_Γ : IsCompact (Γ s) :=
      hCompCube3.of_isClosed_subset hClosed_Γ (hΓ_sub_cube s hs)
    exact (hComp_Γ.image_of_continuousOn (hCont_Esafe.mono (hΓ_sub_cube s hs))).isClosed

  have hDisj_Esafe_Γ : Disjoint (E_safe '' Γ (-1)) (E_safe '' Γ 1) := by
    rw [Set.disjoint_left]
    rintro _ ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, heq⟩
    have hq_eq : q₂ = q₁ :=
      hInj_Esafe (hΓ_sub_cube 1 (Or.inr rfl) hq₂) (hΓ_sub_cube (-1) (Or.inl rfl) hq₁) heq
    have h1 := hq₁.2.1
    have h2 := hq₂.2.1
    rw [hq_eq] at h2
    linarith

  have hEsafeSeamEq : (E_safe '' fc1spALeftDomSet) ∩ (E_safe '' fc1spARightDomSet) =
      (E_safe '' Γ (-1)) ∪ (E_safe '' Γ 1) := by
    have hInter : (E_safe '' fc1spALeftDomSet) ∩ (E_safe '' fc1spARightDomSet) =
        E_safe '' (fc1spALeftDomSet ∩ fc1spARightDomSet) := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_image]
      constructor
      · rintro ⟨⟨q₁, hq₁, rfl⟩, ⟨q₂, hq₂, heq⟩⟩
        have hq : q₂ = q₁ := hInj_Esafe hq₂.1 hq₁.1 heq
        exact ⟨q₁, ⟨hq₁, hq ▸ hq₂⟩, rfl⟩
      · rintro ⟨q, ⟨hq₁, hq₂⟩, rfl⟩
        exact ⟨⟨q, hq₁, rfl⟩, ⟨q, hq₂, rfl⟩⟩
    rw [hInter, hDomInterEq, Set.image_union]

  let V_seam := surf2Verts N tris_A_left ∩ surf2Verts N tris_A_right
  let I_seam := surf2Edges N tris_A_left ∩ surf2Edges N tris_A_right
  let V_of : ℝ → Finset (Fin N) :=
    fun s => V_seam.filter (fun v => ι_ref (Pi.single v 1) ∈ E_safe '' Γ s)
  let I_of : ℝ → Finset (Finset (Fin N)) :=
    fun s => I_seam.filter (fun e => e ⊆ V_of s)
  let V₁ := V_of (-1)
  let V₂ := V_of 1
  let I₁ := I_of (-1)
  let I₂ := I_of 1

  have hVseam_in_Γ : ∀ v ∈ V_seam,
      ι_ref (Pi.single v (1 : ℝ)) ∈ (E_safe '' Γ (-1)) ∪ (E_safe '' Γ 1) := by
    intro v hv
    obtain ⟨hvL, hvR⟩ := Finset.mem_inter.mp hv
    have hmL : ι_ref (Pi.single v (1 : ℝ)) ∈ ι_ref '' surf2Carrier N tris_A_left :=
      Set.mem_image_of_mem ι_ref ((hVert_iff_single tris_A_left v).mp hvL)
    have hmR : ι_ref (Pi.single v (1 : ℝ)) ∈ ι_ref '' surf2Carrier N tris_A_right :=
      Set.mem_image_of_mem ι_ref ((hVert_iff_single tris_A_right v).mp hvR)
    rw [hCarr_AL] at hmL
    rw [hCarr_AR] at hmR
    rw [← hEsafeSeamEq]
    exact ⟨hmL, hmR⟩

  have hVseam_union : V_seam = V₁ ∪ V₂ := by
    ext v
    simp only [V₁, V₂, V_of, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hv
      rcases hVseam_in_Γ v hv with h1 | h2
      · exact Or.inl ⟨hv, h1⟩
      · exact Or.inr ⟨hv, h2⟩
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv

  have hDisj_V12 : Disjoint V₁ V₂ := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact Set.disjoint_left.mp hDisj_Esafe_Γ
      (Finset.mem_filter.mp hv1).2 (Finset.mem_filter.mp hv2).2

  have hConvSimp : ∀ e : Finset (Fin N), Convex ℝ (simplexCarrier N e) := by
    intro e x hx y hy a b ha hb hab
    refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hx.2.1, hy.2.1, mul_one, hab]
    · intro i hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx.2.2 i hi, hy.2.2 i hi,
        mul_zero, add_zero]

  have hIseam_split : ∀ e ∈ I_seam, e ⊆ V₁ ∨ e ⊆ V₂ := by
    intro e he
    obtain ⟨heL, heR⟩ := Finset.mem_inter.mp he
    obtain ⟨_, fL, hfL, hefL⟩ := (Finset.mem_filter.mp heL).2
    obtain ⟨_, fR, hfR, hefR⟩ := (Finset.mem_filter.mp heR).2
    have he_Vseam : e ⊆ V_seam := by
      intro v hve
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, fL, hfL, hefL hve⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ v, fR, hfR, hefR hve⟩⟩
    have hSubImg : ι_ref '' simplexCarrier N e ⊆ (E_safe '' Γ (-1)) ∪ (E_safe '' Γ 1) := by
      rintro _ ⟨w, hwe, rfl⟩
      have hwL : w ∈ surf2Carrier N tris_A_left :=
        ⟨fL, hfL, ⟨hwe.1, hwe.2.1, fun i hi => hwe.2.2 i (fun hie => hi (hefL hie))⟩⟩
      have hwR : w ∈ surf2Carrier N tris_A_right :=
        ⟨fR, hfR, ⟨hwe.1, hwe.2.1, fun i hi => hwe.2.2 i (fun hie => hi (hefR hie))⟩⟩
      rw [← hEsafeSeamEq, ← hCarr_AL, ← hCarr_AR]
      exact ⟨Set.mem_image_of_mem ι_ref hwL, Set.mem_image_of_mem ι_ref hwR⟩
    have hPreImg : IsPreconnected (ι_ref '' simplexCarrier N e) :=
      (hConvSimp e).isPreconnected.image ι_ref hCont_ref.continuousOn
    have hEmptyInter : (ι_ref '' simplexCarrier N e) ∩
        ((E_safe '' Γ (-1)) ∩ (E_safe '' Γ 1)) = ∅ := by
      rw [hDisj_Esafe_Γ.inter_eq, Set.inter_empty]
    rcases (isPreconnected_iff_subset_of_disjoint_closed.mp hPreImg
      (E_safe '' Γ (-1)) (E_safe '' Γ 1)
      (hClosed_Esafe_Γ (-1) (Or.inl rfl)) (hClosed_Esafe_Γ 1 (Or.inr rfl))
      hSubImg hEmptyInter) with hSub1 | hSub2
    · left
      intro v hve
      exact Finset.mem_filter.mpr
        ⟨he_Vseam hve, hSub1 (Set.mem_image_of_mem ι_ref (hSingle_mem_simp hve))⟩
    · right
      intro v hve
      exact Finset.mem_filter.mpr
        ⟨he_Vseam hve, hSub2 (Set.mem_image_of_mem ι_ref (hSingle_mem_simp hve))⟩

  have hIseam_union : I_seam = I₁ ∪ I₂ := by
    ext e
    simp only [I₁, I₂, I_of, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro he
      rcases hIseam_split e he with h1 | h2
      · exact Or.inl ⟨he, h1⟩
      · exact Or.inr ⟨he, h2⟩
    · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he

  have hDisj_I12 : Disjoint I₁ I₂ := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨he_seam, hsub1⟩ := Finset.mem_filter.mp he1
    obtain ⟨_, hsub2⟩ := Finset.mem_filter.mp he2
    have he2_card : e.card = 2 := (Finset.mem_filter.mp (Finset.mem_inter.mp he_seam).1).2.1
    obtain ⟨u, hue⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
    exact Finset.disjoint_left.mp hDisj_V12 (hsub1 hue) (hsub2 hue)

  
  let S_pre := surf2Carrier N tris_pre
  let Y_pre := ι_ref '' S_pre
  have hInj_Spre : Set.InjOn ι_ref S_pre := hInj_ref.mono hSubK_pre
  have hBij_Spre : Set.BijOn ι_ref S_pre Y_pre :=
    ⟨Set.mapsTo_image ι_ref S_pre, hInj_Spre, fun _ hy => hy⟩
  have : CompactSpace ↥S_pre := isCompact_iff_compactSpace.mp (hCompSurf tris_pre)
  let e_pre_eqv : ↥S_pre ≃ ↥Y_pre :=
    Equiv.ofBijective (Set.MapsTo.restrict ι_ref S_pre Y_pre hBij_Spre.mapsTo) hBij_Spre.bijective
  have hCont_epre : Continuous ⇑e_pre_eqv :=
    (hCont_ref.continuousOn).mapsToRestrict hBij_Spre.mapsTo
  let e_pre : ↥S_pre ≃ₜ ↥Y_pre := hCont_epre.homeoOfEquivCompactToT2
  have he_pre_val : ∀ x : ↥S_pre, (e_pre x).1 = ι_ref x.1 := by
    intro x
    change (e_pre.toEquiv x).1 = ι_ref x.1
    rw [Continuous.toEquiv_homeoOfEquivCompactToT2]
    rfl
  have he_pre_symm_val : ∀ y : ↥Y_pre, ι_ref (e_pre.symm y).1 = y.1 := by
    intro y
    rw [← he_pre_val (e_pre.symm y), e_pre.apply_symm_apply]

  
  have hSideSeam : ∀ s : ℝ, (s = -1 ∨ s = 1) →
      (I_of s).Nonempty ∧
      Finset.biUnion (I_of s) id = V_of s ∧
      (Finset.biUnion (I_of s) id).card = (I_of s).card + 1 := by
    intro s hs
    have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    
    have hCorner : ∀ σ : ℝ, (σ = -1 ∨ σ = 1) →
        ∃ v_c : Fin N,
          v_c ∈ V_of s ∧
          v_c ∈ surf2Verts N tris_rem ∧
          ι_ref (Pi.single v_c (1 : ℝ)) = E_safe (BraidClosure.mkR3 0 s (σ / 2)) ∧
          ∃ u : Fin N,
            (∃ g ∈ (tris_A_left.filter (fun f => decide (v_c ∈ f))).map (fun f => f \ {v_c}), u ∈ g) ∧
            (∃ g ∈ (tris_A_right.filter (fun f => decide (v_c ∈ f))).map (fun f => f \ {v_c}), u ∈ g) := by
      intro σ hσ
      have hσ_abs : |σ / 2| = 1 / 2 := by rcases hσ with rfl | rfl <;> norm_num
      let q_c := BraidClosure.mkR3 0 s (σ / 2)
      have hqc_cube : q_c ∈ closedCube3 1 :=
        hMkR3_cube (by norm_num) (le_of_eq hs_abs) (by linarith)
      have hqc_max : max (|q_c 0|) (|q_c 1|) = 1 := by
        rw [(hMkR3 0 s (σ / 2)).1, (hMkR3 0 s (σ / 2)).2.1, hs_abs]; norm_num
      have hqc_z : |q_c 2| = 1 / 2 := by
        rw [(hMkR3 0 s (σ / 2)).2.2, hσ_abs]
      have hqc_Γ : q_c ∈ Γ s :=
        ⟨(hMkR3 0 s (σ / 2)).1, (hMkR3 0 s (σ / 2)).2.1, le_of_eq hqc_z⟩
      have hqc_AL : q_c ∈ fc1spALeftDomSet :=
        ⟨hqc_cube, hqc_max, le_of_eq hqc_z, by rw [(hMkR3 0 s (σ / 2)).1]⟩
      have hqc_AR : q_c ∈ fc1spARightDomSet :=
        ⟨hqc_cube, hqc_max, le_of_eq hqc_z, by rw [(hMkR3 0 s (σ / 2)).1]⟩
      obtain ⟨z_rem, hz_rem, hz_rem_eq⟩ := hRimPtInRem q_c hqc_cube hqc_max hqc_z
      have hy_AL : E_safe q_c ∈ ι_ref '' surf2Carrier N tris_A_left := by
        rw [hCarr_AL]; exact Set.mem_image_of_mem E_safe hqc_AL
      have hy_AR : E_safe q_c ∈ ι_ref '' surf2Carrier N tris_A_right := by
        rw [hCarr_AR]; exact Set.mem_image_of_mem E_safe hqc_AR
      obtain ⟨z_L, hz_L, hz_L_eq⟩ := hy_AL
      obtain ⟨z_R, hz_R, hz_R_eq⟩ := hy_AR
      have hzL_same : z_L = z_rem :=
        hInj_Spre (hSubPre_AL hz_L) (hSubPre_rem hz_rem) (hz_L_eq.trans hz_rem_eq.symm)
      have hzR_same : z_R = z_rem :=
        hInj_Spre (hSubPre_AR hz_R) (hSubPre_rem hz_rem) (hz_R_eq.trans hz_rem_eq.symm)
      obtain ⟨v_c, hv_c_eq⟩ := hTriple z_rem hz_rem (hzL_same ▸ hz_L) (hzR_same ▸ hz_R)
      have hvc_rem : v_c ∈ surf2Verts N tris_rem :=
        (hVert_iff_single tris_rem v_c).mpr (hv_c_eq ▸ hz_rem)
      have hvc_AL : v_c ∈ surf2Verts N tris_A_left :=
        (hVert_iff_single tris_A_left v_c).mpr (hv_c_eq ▸ hzL_same ▸ hz_L)
      have hvc_AR : v_c ∈ surf2Verts N tris_A_right :=
        (hVert_iff_single tris_A_right v_c).mpr (hv_c_eq ▸ hzR_same ▸ hz_R)
      have hvc_img : ι_ref (Pi.single v_c (1 : ℝ)) = E_safe q_c := hv_c_eq ▸ hz_rem_eq
      have hvc_Vs : v_c ∈ V_of s :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_inter.mpr ⟨hvc_AL, hvc_AR⟩, hvc_img ▸ Set.mem_image_of_mem E_safe hqc_Γ⟩
      
      let B : Set (ℝ × ℝ) := Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)
      let α : ℝ × ℝ → R3 := fun p => BraidClosure.mkR3 p.1 s p.2
      have hCont_α : Continuous α :=
        hCont_mkR3 continuous_fst continuous_const continuous_snd
      have hInj_α : Function.Injective α := by
        intro p₁ p₂ heq
        have h0 : p₁.1 = p₂.1 := by
          simpa only [α, (hMkR3 p₁.1 s p₁.2).1, (hMkR3 p₂.1 s p₂.2).1] using
            congrArg (fun q : R3 => q 0) heq
        have h2 : p₁.2 = p₂.2 := by
          simpa only [α, (hMkR3 p₁.1 s p₁.2).2.2, (hMkR3 p₂.1 s p₂.2).2.2] using
            congrArg (fun q : R3 => q 2) heq
        exact Prod.ext h0 h2
      have hα_props : ∀ p ∈ B,
          α p ∈ closedCube3 1 ∧
          (p.1 ≤ 0 → α p ∈ fc1spALeftDomSet) ∧
          (0 ≤ p.1 → α p ∈ fc1spARightDomSet) := by
        rintro p ⟨hp1, hp2⟩
        have hp1_abs : |p.1| ≤ 1 := abs_le.mpr hp1
        have hp2_abs : |p.2| ≤ 1 / 2 := abs_le.mpr hp2
        have hcube : α p ∈ closedCube3 1 :=
          hMkR3_cube hp1_abs (le_of_eq hs_abs) (by linarith)
        have hmax : max (|(α p) 0|) (|(α p) 1|) = 1 := by
          rw [(hMkR3 p.1 s p.2).1, (hMkR3 p.1 s p.2).2.1, hs_abs]
          exact max_eq_right hp1_abs
        have hz : |(α p) 2| ≤ 1 / 2 := by rw [(hMkR3 p.1 s p.2).2.2]; exact hp2_abs
        exact ⟨hcube,
          fun hle => ⟨hcube, hmax, hz, by rw [(hMkR3 p.1 s p.2).1]; exact hle⟩,
          fun hge => ⟨hcube, hmax, hz, by rw [(hMkR3 p.1 s p.2).1]; exact hge⟩⟩
      have hy_B : ∀ p ∈ B, E_safe (α p) ∈ Y_pre := by
        intro p hp
        rcases le_total p.1 0 with hle | hge
        · have hm : E_safe (α p) ∈ ι_ref '' surf2Carrier N tris_A_left := by
            rw [hCarr_AL]; exact Set.mem_image_of_mem E_safe ((hα_props p hp).2.1 hle)
          rcases hm with ⟨w, hw, hw_eq⟩
          exact ⟨w, hSubPre_AL hw, hw_eq⟩
        · have hm : E_safe (α p) ∈ ι_ref '' surf2Carrier N tris_A_right := by
            rw [hCarr_AR]; exact Set.mem_image_of_mem E_safe ((hα_props p hp).2.2 hge)
          rcases hm with ⟨w, hw, hw_eq⟩
          exact ⟨w, hSubPre_AR hw, hw_eq⟩
      let g_B : ↥B → ↥Y_pre := fun x => ⟨E_safe (α x.1), hy_B x.1 x.2⟩
      have hCont_gB : Continuous g_B := by
        refine Continuous.subtype_mk ?_ _
        exact hCont_Esafe.comp_continuous (hCont_α.comp continuous_subtype_val)
          (fun x => (hα_props x.1 x.2).1)
      let β : ℝ × ℝ → (Fin N → ℝ) :=
        fun p => if hp : p ∈ B then (e_pre.symm (g_B ⟨p, hp⟩)).1 else 0
      have hCont_β : ContinuousOn β B := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hdom : B.domRestrict β = fun x : ↥B => (e_pre.symm (g_B x)).1 := by
          funext x
          dsimp only [Set.domRestrict, β]
          rw [dif_pos x.2]
        rw [hdom]
        exact continuous_subtype_val.comp (e_pre.symm.continuous.comp hCont_gB)
      have hβ_mem_eq : ∀ p ∈ B, β p ∈ S_pre ∧ ι_ref (β p) = E_safe (α p) := by
        intro p hp
        dsimp only [β]
        rw [dif_pos hp]
        exact ⟨(e_pre.symm (g_B ⟨p, hp⟩)).2, he_pre_symm_val (g_B ⟨p, hp⟩)⟩
      have hInj_β : Set.InjOn β B := by
        intro p₁ hp₁ p₂ hp₂ heq
        have hE : E_safe (α p₁) = E_safe (α p₂) := by
          rw [← (hβ_mem_eq p₁ hp₁).2, ← (hβ_mem_eq p₂ hp₂).2, heq]
        exact hInj_α (hInj_Esafe (hα_props p₁ hp₁).1 (hα_props p₂ hp₂).1 hE)
      have hβ_AL : ∀ p ∈ B, p.1 ≤ 0 → β p ∈ surf2Carrier N tris_A_left := by
        intro p hp hle
        have hm : E_safe (α p) ∈ ι_ref '' surf2Carrier N tris_A_left := by
          rw [hCarr_AL]; exact Set.mem_image_of_mem E_safe ((hα_props p hp).2.1 hle)
        obtain ⟨w, hw, hw_eq⟩ := hm
        have hw_same : β p = w :=
          hInj_Spre (hβ_mem_eq p hp).1 (hSubPre_AL hw) ((hβ_mem_eq p hp).2.trans hw_eq.symm)
        exact hw_same ▸ hw
      have hβ_AR : ∀ p ∈ B, 0 ≤ p.1 → β p ∈ surf2Carrier N tris_A_right := by
        intro p hp hge
        have hm : E_safe (α p) ∈ ι_ref '' surf2Carrier N tris_A_right := by
          rw [hCarr_AR]; exact Set.mem_image_of_mem E_safe ((hα_props p hp).2.2 hge)
        obtain ⟨w, hw, hw_eq⟩ := hm
        have hw_same : β p = w :=
          hInj_Spre (hβ_mem_eq p hp).1 (hSubPre_AR hw) ((hβ_mem_eq p hp).2.trans hw_eq.symm)
        exact hw_same ▸ hw
      let p_c : ℝ × ℝ := (0, σ / 2)
      have hpc_B : p_c ∈ B := by
        rcases hσ with rfl | rfl <;>
          simp only [B, p_c, Set.mem_prod, Set.mem_Icc] <;> norm_num
      have hβ_pc : β p_c = Pi.single v_c (1 : ℝ) := by
        refine hInj_Spre (hβ_mem_eq p_c hpc_B).1 (hSubPre_AL ((hVert_iff_single _ _).mp hvc_AL)) ?_
        rw [(hβ_mem_eq p_c hpc_B).2, hvc_img]
      have hCont_coord_vc : ContinuousOn (fun p => (β p) v_c) B :=
        (continuous_apply v_c).comp_continuousOn hCont_β
      obtain ⟨δ₀, hδ₀_pos, hδ₀_ball⟩ :=
        Metric.continuousOn_iff.mp hCont_coord_vc p_c hpc_B (1 / 2 : ℝ) (by norm_num)
      let δ : ℝ := min (1 / 4 : ℝ) (δ₀ / 2)
      have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
      have hδ_le_14 : δ ≤ 1 / 4 := min_le_left _ _
      have hδ_lt_δ₀ : δ < δ₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      let a₁ : ℝ := -δ
      let b₁ : ℝ := δ
      let a₂ : ℝ := max (-(1 / 2 : ℝ)) (σ / 2 - δ)
      let b₂ : ℝ := min (1 / 2 : ℝ) (σ / 2 + δ)
      have ha₁b₁ : a₁ < b₁ := by dsimp [a₁, b₁]; linarith
      have ha₂b₂ : a₂ < b₂ ∧ a₂ ≤ σ / 2 ∧ σ / 2 ≤ b₂ := by
        dsimp only [a₂, b₂]
        rcases hσ with rfl | rfl
        · refine ⟨?_, max_le (by norm_num) (by linarith), le_min (by norm_num) (by linarith)⟩
          have hmax_eq : max (-(1 / 2 : ℝ)) ((-1 : ℝ) / 2 - δ) = -(1 / 2 : ℝ) :=
            max_eq_left (by linarith)
          have hmin_eq : min (1 / 2 : ℝ) ((-1 : ℝ) / 2 + δ) = (-1 : ℝ) / 2 + δ :=
            min_eq_right (by linarith)
          rw [hmax_eq, hmin_eq]
          linarith
        · refine ⟨?_, max_le (by norm_num) (by linarith), le_min (by norm_num) (by linarith)⟩
          have hmax_eq : max (-(1 / 2 : ℝ)) ((1 : ℝ) / 2 - δ) = (1 : ℝ) / 2 - δ :=
            max_eq_right (by linarith)
          have hmin_eq : min (1 / 2 : ℝ) ((1 : ℝ) / 2 + δ) = (1 : ℝ) / 2 :=
            min_eq_left (by linarith)
          rw [hmax_eq, hmin_eq]
          linarith
      let R_δ : Set (ℝ × ℝ) := Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂
      let P_δ : Set (ℝ × ℝ) := R_δ \ (({p_c} : Finset (ℝ × ℝ)) : Set (ℝ × ℝ))
      have hPre_Pδ : IsPreconnected P_δ :=
        (hTk.1 a₁ b₁ a₂ b₂ {p_c} ha₁b₁ ha₂b₂.1).2
      have hRδ_B_dist : ∀ p ∈ R_δ, p ∈ B ∧ dist p p_c < δ₀ := by
        rintro p ⟨⟨hp1a, hp1b⟩, ⟨hp2a, hp2b⟩⟩
        have ha₂_lo : -(1 / 2 : ℝ) ≤ a₂ := le_max_left _ _
        have hb₂_hi : b₂ ≤ 1 / 2 := min_le_left _ _
        have ha₂_δ : σ / 2 - δ ≤ a₂ := le_max_right _ _
        have hb₂_δ : b₂ ≤ σ / 2 + δ := min_le_right _ _
        refine ⟨⟨⟨by dsimp [a₁] at hp1a; linarith, by dsimp [b₁] at hp1b; linarith⟩,
                 ⟨by linarith, by linarith⟩⟩, ?_⟩
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        have hd1 : |p.1 - p_c.1| ≤ δ := by
          dsimp [p_c]; rw [sub_zero]; exact abs_le.mpr ⟨hp1a, hp1b⟩
        have hd2 : |p.2 - p_c.2| ≤ δ := by
          dsimp [p_c]; exact abs_le.mpr ⟨by linarith, by linarith⟩
        exact lt_of_le_of_lt (max_le hd1 hd2) hδ_lt_δ₀
      have hβ_Pδ_bounds : ∀ p ∈ P_δ, 0 < (β p) v_c ∧ (β p) v_c < 1 := by
        rintro p ⟨hp_R, hp_not_pc⟩
        have hp_ne : p ≠ p_c := fun heq => hp_not_pc (by simp [heq])
        obtain ⟨hp_B, hp_dist⟩ := hRδ_B_dist p hp_R
        have hclose := hδ₀_ball p hp_B hp_dist
        rw [hβ_pc, Pi.single_eq_same, Real.dist_eq] at hclose
        have hpos : 0 < (β p) v_c := by linarith [(abs_lt.mp hclose).1]
        obtain ⟨_, _, hβp_simp⟩ := (hβ_mem_eq p hp_B).1
        have hsum_split : (β p) v_c + ∑ i ∈ Finset.univ.erase v_c, (β p) i = 1 := by
          rw [Finset.add_sum_erase _ _ (Finset.mem_univ v_c), hβp_simp.2.1]
        have hrest_nn : 0 ≤ ∑ i ∈ Finset.univ.erase v_c, (β p) i :=
          Finset.sum_nonneg (fun i _ => hβp_simp.1 i)
        have hle1 : (β p) v_c ≤ 1 := by linarith
        refine ⟨hpos, lt_of_le_of_ne hle1 ?_⟩
        intro heq1
        have hrest_zero : ∑ i ∈ Finset.univ.erase v_c, (β p) i = 0 := by linarith
        have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hβp_simp.1 i)).mp hrest_zero
        have hβp_single : β p = Pi.single v_c (1 : ℝ) := by
          ext i
          by_cases hiv : i = v_c
          · subst hiv; simp [heq1]
          · simp [Pi.single_eq_of_ne hiv,
              hall_zero i (Finset.mem_erase.mpr ⟨hiv, Finset.mem_univ i⟩)]
        exact hp_ne (hInj_β hp_B hpc_B (hβp_single.trans hβ_pc.symm))
      let F_L := tris_A_left.filter (fun f => decide (v_c ∈ f))
      let F_R := tris_A_right.filter (fun f => decide (v_c ∈ f))
      let C_L := surf2Carrier N F_L
      let C_R := surf2Carrier N F_R
      have hClosed_CL : IsClosed C_L := (hCompSurf F_L).isClosed
      have hClosed_CR : IsClosed C_R := (hCompSurf F_R).isClosed
      have hSubCover : β '' P_δ ⊆ C_L ∪ C_R := by
        rintro _ ⟨p, hp_P, rfl⟩
        have hpos : 0 < (β p) v_c := (hβ_Pδ_bounds p hp_P).1
        have hp_B : p ∈ B := (hRδ_B_dist p hp_P.1).1
        rcases le_total p.1 0 with hle | hge
        · left
          obtain ⟨f, hf, hwf⟩ := hβ_AL p hp_B hle
          have hvcf : v_c ∈ f := by
            by_contra hnv; linarith [hwf.2.2 v_c hnv]
          exact ⟨f, List.mem_filter.mpr ⟨hf, decide_eq_true hvcf⟩, hwf⟩
        · right
          obtain ⟨f, hf, hwf⟩ := hβ_AR p hp_B hge
          have hvcf : v_c ∈ f := by
            by_contra hnv; linarith [hwf.2.2 v_c hnv]
          exact ⟨f, List.mem_filter.mpr ⟨hf, decide_eq_true hvcf⟩, hwf⟩
      let p_left : ℝ × ℝ := (-δ, σ / 2)
      let p_right : ℝ × ℝ := (δ, σ / 2)
      have hp_left_P : p_left ∈ P_δ := by
        refine ⟨⟨⟨le_rfl, by dsimp [b₁]; linarith⟩, ⟨ha₂b₂.2.1, ha₂b₂.2.2⟩⟩, ?_⟩
        simp only [Finset.coe_singleton, Set.mem_singleton_iff, p_left, p_c, Prod.mk.injEq]
        intro h; linarith [h.1]
      have hp_right_P : p_right ∈ P_δ := by
        refine ⟨⟨⟨by dsimp [a₁]; linarith, le_rfl⟩, ⟨ha₂b₂.2.1, ha₂b₂.2.2⟩⟩, ?_⟩
        simp only [Finset.coe_singleton, Set.mem_singleton_iff, p_right, p_c, Prod.mk.injEq]
        intro h; linarith [h.1]
      have hHitL : ((β '' P_δ) ∩ C_L).Nonempty := by
        refine ⟨β p_left, Set.mem_image_of_mem β hp_left_P, ?_⟩
        obtain ⟨f, hf, hwf⟩ := hβ_AL p_left (hRδ_B_dist p_left hp_left_P.1).1 (by dsimp [p_left]; linarith)
        have hvcf : v_c ∈ f := by
          by_contra hnv; linarith [(hβ_Pδ_bounds p_left hp_left_P).1, hwf.2.2 v_c hnv]
        exact ⟨f, List.mem_filter.mpr ⟨hf, decide_eq_true hvcf⟩, hwf⟩
      have hHitR : ((β '' P_δ) ∩ C_R).Nonempty := by
        refine ⟨β p_right, Set.mem_image_of_mem β hp_right_P, ?_⟩
        obtain ⟨f, hf, hwf⟩ := hβ_AR p_right (hRδ_B_dist p_right hp_right_P.1).1 (by dsimp [p_right]; linarith)
        have hvcf : v_c ∈ f := by
          by_contra hnv; linarith [(hβ_Pδ_bounds p_right hp_right_P).1, hwf.2.2 v_c hnv]
        exact ⟨f, List.mem_filter.mpr ⟨hf, decide_eq_true hvcf⟩, hwf⟩
      have hPre_Img : IsPreconnected (β '' P_δ) :=
        hPre_Pδ.image β (hCont_β.mono (fun p hp => (hRδ_B_dist p hp.1).1))
      obtain ⟨w, ⟨⟨p_star, hp_star, rfl⟩, ⟨fL, hfL_F, hwfL⟩, ⟨fR, hfR_F, hwfR⟩⟩⟩ :=
        isPreconnected_closed_iff.mp hPre_Img C_L C_R hClosed_CL hClosed_CR hSubCover hHitL hHitR
      have hw_lt1 : (β p_star) v_c < 1 := (hβ_Pδ_bounds p_star hp_star).2
      have hex_u : ∃ u ∈ Finset.univ.erase v_c, (β p_star) u ≠ 0 := by
        by_contra hall
        push Not at hall
        have hsum0 : ∑ i ∈ Finset.univ.erase v_c, (β p_star) i = 0 :=
          Finset.sum_eq_zero hall
        have hsum_all := Finset.add_sum_erase Finset.univ (β p_star) (Finset.mem_univ v_c)
        rw [hsum0, add_zero, hwfL.2.1] at hsum_all
        linarith
      obtain ⟨u, hu_erase, hwu_nz⟩ := hex_u
      have hu_ne_vc : u ≠ v_c := (Finset.mem_erase.mp hu_erase).1
      have hufL : u ∈ fL := by
        by_contra hnu; exact hwu_nz (hwfL.2.2 u hnu)
      have hufR : u ∈ fR := by
        by_contra hnu; exact hwu_nz (hwfR.2.2 u hnu)
      refine ⟨v_c, hvc_Vs, hvc_rem, hvc_img, u,
        ⟨fL \ {v_c}, List.mem_map.mpr ⟨fL, hfL_F, rfl⟩,
          Finset.mem_sdiff.mpr ⟨hufL, Finset.notMem_singleton.mpr hu_ne_vc⟩⟩,
        ⟨fR \ {v_c}, List.mem_map.mpr ⟨fR, hfR_F, rfl⟩,
          Finset.mem_sdiff.mpr ⟨hufR, Finset.notMem_singleton.mpr hu_ne_vc⟩⟩⟩
    obtain ⟨v_lo, hv_lo_Vs, hv_lo_rem, hv_lo_img, u_lo, hu_lo_L, hu_lo_R⟩ :=
      hCorner (-1) (Or.inl rfl)
    obtain ⟨v_hi, hv_hi_Vs, hv_hi_rem, hv_hi_img, u_hi, hu_hi_L, hu_hi_R⟩ :=
      hCorner 1 (Or.inr rfl)
    have hlo_ne_hi : v_lo ≠ v_hi := by
      intro heq
      have hE : E_safe (BraidClosure.mkR3 0 s ((-1 : ℝ) / 2)) =
          E_safe (BraidClosure.mkR3 0 s ((1 : ℝ) / 2)) := by
        rw [← hv_lo_img, ← hv_hi_img, heq]
      have hq_eq : BraidClosure.mkR3 0 s ((-1 : ℝ) / 2) =
          BraidClosure.mkR3 0 s ((1 : ℝ) / 2) :=
        hInj_Esafe
          (hMkR3_cube (by norm_num) (le_of_eq hs_abs) (by norm_num))
          (hMkR3_cube (by norm_num) (le_of_eq hs_abs) (by norm_num)) hE
      have hz := congrArg (fun q : R3 => q 2) hq_eq
      rw [(hMkR3 0 s ((-1 : ℝ) / 2)).2.2, (hMkR3 0 s ((1 : ℝ) / 2)).2.2] at hz
      norm_num at hz
    have hRemChar : ∀ v ∈ V_of s, v ∈ surf2Verts N tris_rem → v = v_lo ∨ v = v_hi := by
      intro v hv_Vs hv_rem
      obtain ⟨_, q, hq_Γ, hq_eq⟩ := Finset.mem_filter.mp hv_Vs
      have hmem_rem : E_safe q ∈ ι_ref '' surf2Carrier N tris_rem := by
        rw [hq_eq]
        exact Set.mem_image_of_mem ι_ref ((hVert_iff_single tris_rem v).mp hv_rem)
      rw [hCarr_rem] at hmem_rem
      have hq_cube : q ∈ closedCube3 1 := hΓ_sub_cube s hs hq_Γ
      have hq_max : max (|q 0|) (|q 1|) = 1 := by
        rw [hq_Γ.1, hq_Γ.2.1, hs_abs]; norm_num
      have hnot_lt : ¬ (|q 2| < 1 / 2) :=
        fun hlt => hmem_rem.2 ⟨q, ⟨hq_cube, hq_max, hlt⟩, rfl⟩
      have hq2_abs : |q 2| = 1 / 2 := le_antisymm hq_Γ.2.2 (not_lt.mp hnot_lt)
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.mp hq2_abs with hq2_pos | hq2_neg
      · right
        have hq_hi : q = BraidClosure.mkR3 0 s ((1 : ℝ) / 2) :=
          hR3_ext (hq_Γ.1.trans (hMkR3 0 s ((1 : ℝ) / 2)).1.symm)
            (hq_Γ.2.1.trans (hMkR3 0 s ((1 : ℝ) / 2)).2.1.symm)
            (hq2_pos.trans (hMkR3 0 s ((1 : ℝ) / 2)).2.2.symm)
        have hι_eq : ι_ref (Pi.single v (1 : ℝ)) = ι_ref (Pi.single v_hi (1 : ℝ)) := by
          rw [← hq_eq, hq_hi, hv_hi_img]
        have hv_seam := (Finset.mem_filter.mp hv_Vs).1
        have hvhi_seam := (Finset.mem_filter.mp hv_hi_Vs).1
        exact hSingle_inj (hInj_Spre
          (hSubPre_AL ((hVert_iff_single _ _).mp (Finset.mem_inter.mp hv_seam).1))
          (hSubPre_AL ((hVert_iff_single _ _).mp (Finset.mem_inter.mp hvhi_seam).1))
          hι_eq)
      · left
        have hq_lo : q = BraidClosure.mkR3 0 s ((-1 : ℝ) / 2) :=
          hR3_ext (hq_Γ.1.trans (hMkR3 0 s ((-1 : ℝ) / 2)).1.symm)
            (hq_Γ.2.1.trans (hMkR3 0 s ((-1 : ℝ) / 2)).2.1.symm)
            ((by linarith : q 2 = (-1 : ℝ) / 2).trans (hMkR3 0 s ((-1 : ℝ) / 2)).2.2.symm)
        have hι_eq : ι_ref (Pi.single v (1 : ℝ)) = ι_ref (Pi.single v_lo (1 : ℝ)) := by
          rw [← hq_eq, hq_lo, hv_lo_img]
        have hv_seam := (Finset.mem_filter.mp hv_Vs).1
        have hvlo_seam := (Finset.mem_filter.mp hv_lo_Vs).1
        exact hSingle_inj (hInj_Spre
          (hSubPre_AL ((hVert_iff_single _ _).mp (Finset.mem_inter.mp hv_seam).1))
          (hSubPre_AL ((hVert_iff_single _ _).mp (Finset.mem_inter.mp hvlo_seam).1))
          hι_eq)
    have hIof_filt : ∀ v ∈ V_of s,
        (I_of s).filter (fun e => v ∈ e) = I_seam.filter (fun e => v ∈ e) := by
      intro v hv_Vs
      ext e
      simp only [I_of, Finset.mem_filter]
      constructor
      · rintro ⟨⟨he, _⟩, hve⟩; exact ⟨he, hve⟩
      · rintro ⟨he, hve⟩
        refine ⟨⟨he, ?_⟩, hve⟩
        rcases hs with rfl | rfl
        · rcases hIseam_split e he with h1 | h2
          · exact h1
          · exfalso; exact Finset.disjoint_left.mp hDisj_V12 hv_Vs (h2 hve)
        · rcases hIseam_split e he with h1 | h2
          · exfalso; exact Finset.disjoint_right.mp hDisj_V12 hv_Vs (h1 hve)
          · exact h2
    have hEdges_s : ∀ e ∈ I_of s, e.card = 2 ∧ e ⊆ V_of s := by
      intro e he
      obtain ⟨he_seam, hsub⟩ := Finset.mem_filter.mp he
      exact ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp he_seam).1).2.1, hsub⟩
    have hDeg_lo : ((I_of s).filter (fun e => v_lo ∈ e)).card = 1 := by
      rw [hIof_filt v_lo hv_lo_Vs]
      have hv_seam := (Finset.mem_filter.mp hv_lo_Vs).1
      obtain ⟨hvL, hvR⟩ := Finset.mem_inter.mp hv_seam
      obtain ⟨hBij, _, hCorner1⟩ :=
        hLinkDich v_lo hv_seam (hConnLk_AL v_lo hvL) (hConnLk_AR v_lo hvR)
      rw [hBij]
      refine hCorner1 hv_lo_rem ⟨u_lo, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ u_lo, hu_lo_L⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ u_lo, hu_lo_R⟩
    have hDeg_hi : ((I_of s).filter (fun e => v_hi ∈ e)).card = 1 := by
      rw [hIof_filt v_hi hv_hi_Vs]
      have hv_seam := (Finset.mem_filter.mp hv_hi_Vs).1
      obtain ⟨hvL, hvR⟩ := Finset.mem_inter.mp hv_seam
      obtain ⟨hBij, _, hCorner1⟩ :=
        hLinkDich v_hi hv_seam (hConnLk_AL v_hi hvL) (hConnLk_AR v_hi hvR)
      rw [hBij]
      refine hCorner1 hv_hi_rem ⟨u_hi, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ u_hi, hu_hi_L⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ u_hi, hu_hi_R⟩
    have hDeg_int : ∀ v ∈ V_of s, v ≠ v_lo → v ≠ v_hi →
        ((I_of s).filter (fun e => v ∈ e)).card = 2 := by
      intro v hv_Vs hne_lo hne_hi
      rw [hIof_filt v hv_Vs]
      have hv_seam := (Finset.mem_filter.mp hv_Vs).1
      obtain ⟨hvL, hvR⟩ := Finset.mem_inter.mp hv_seam
      obtain ⟨hBij, hInt2, _⟩ :=
        hLinkDich v hv_seam (hConnLk_AL v hvL) (hConnLk_AR v hvR)
      rw [hBij]
      refine hInt2 (fun hv_rem => ?_)
      rcases hRemChar v hv_Vs hv_rem with rfl | rfl
      · exact hne_lo rfl
      · exact hne_hi rfl
    exact hSeamHandshaking (V_of s) (I_of s) v_lo v_hi hv_lo_Vs hv_hi_Vs hlo_ne_hi
      hEdges_s hDeg_lo hDeg_hi hDeg_int

  obtain ⟨hI1_ne, hBiUnion_I1, hCard_I1⟩ := hSideSeam (-1) (Or.inl rfl)
  obtain ⟨hI2_ne, hBiUnion_I2, hCard_I2⟩ := hSideSeam 1 (Or.inr rfl)

  
  
  
  refine ⟨R_neg, R_pos, I₁, I₂,
    hPatch_Dneg, hPatch_Dpos, hPatch_AL, hPatch_AR,
    hRneg_ne, hRpos_ne, hDisj_R, hCard_Rneg, hCard_Rpos, hDisj_VR,
    ?_, ?_, ?_, ?_, ?_, ?_,
    hI1_ne, hI2_ne, hDisj_I12, ?_, hCard_I1, hCard_I2, ?_, hIseam_union⟩
  · rw [hVertsRem_pre, hBdryRemEqRims]
  · rw [hVertsRem_post, hBdryRemEqRims]
  · rw [← hBdryRem_pre, hBdryRemEqRims]
  · rw [← hBdryRem_post, hBdryRemEqRims]
  · intro e he; exact (Finset.mem_filter.mp he).1
  · intro e he; exact (Finset.mem_filter.mp he).1
  · change Disjoint (Finset.biUnion (I_of (-1)) id) (Finset.biUnion (I_of 1) id)
    rw [hBiUnion_I1, hBiUnion_I2]
    exact hDisj_V12
  · have hBiUnionCup : Finset.biUnion (I₁ ∪ I₂) id =
        Finset.biUnion I₁ id ∪ Finset.biUnion I₂ id := by
      ext u
      simp only [Finset.mem_biUnion, Finset.mem_union, id_eq, or_and_right, exists_or]
    rw [hBiUnionCup]
    change V_seam = Finset.biUnion (I_of (-1)) id ∪ Finset.biUnion (I_of 1) id
    rw [hBiUnion_I1, hBiUnion_I2]
    exact hVseam_union


theorem fc1sp_rim_essential_loops_and_punctured_retractions : ∀ (K₁ : ZHCombMan3)
      (X₀₁ C_star : Finset (Fin K₁.n))
      (E_safe : R3 → (Fin K₁.n → ℝ))
      (K' : ZHCombMan3)
      (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ))
      (tris_rem tris_D_neg tris_D_pos : List (Finset (Fin K'.n))),
      let S_all := surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁)
      let S_Cstar := surf2Carrier K₁.n ((fc1SurfTris K₁ X₀₁).filter (fun f => decide (f ⊆ C_star)))
      let A_open := E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 1 ∧ |q 2| < 1 / 2}
      let D_neg := E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ q 2 = -(1 / 2 : ℝ)}
      let D_pos := E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ q 2 = (1 / 2 : ℝ)}
      Set.InjOn ι_ref K'.carrier →
      ι_ref '' K'.carrier = K₁.carrier →
      ContinuousOn E_safe (closedCube3 1) →
      Set.InjOn E_safe (closedCube3 1) →
      E_safe '' closedCube3 1 ⊆ K₁.carrier →
      (∀ q ∈ closedCube3 1, E_safe q ∈ S_all ↔ max (|q 0|) (|q 1|) = 1) →
      (∀ q ∈ closedCube3 1, max (|q 0|) (|q 1|) = 1 → E_safe q ∈ S_Cstar) →
      ¬ IsZHNullhomotopicLoopIn S_Cstar (fun s => E_safe (zhSqRim s)) →
      surf2Carrier K'.n tris_rem ⊆ K'.carrier →
      surf2Carrier K'.n tris_D_neg ⊆ K'.carrier →
      surf2Carrier K'.n tris_D_pos ⊆ K'.carrier →
      ι_ref '' surf2Carrier K'.n tris_rem = S_Cstar \ A_open →
      ι_ref '' surf2Carrier K'.n tris_D_neg = D_neg →
      ι_ref '' surf2Carrier K'.n tris_D_pos = D_pos →
      ∃ (γ_neg γ_pos : ℝ → (Fin K'.n → ℝ)),
        ContinuousOn γ_neg (Set.Icc (0 : ℝ) 1) ∧ γ_neg 0 = γ_neg 1 ∧
        Set.MapsTo γ_neg (Set.Icc (0 : ℝ) 1)
          (surf2Carrier K'.n tris_rem ∩ surf2Carrier K'.n tris_D_neg) ∧
        ¬ IsZHNullhomotopicLoopIn (surf2Carrier K'.n tris_rem) γ_neg ∧
        ContinuousOn γ_pos (Set.Icc (0 : ℝ) 1) ∧ γ_pos 0 = γ_pos 1 ∧
        Set.MapsTo γ_pos (Set.Icc (0 : ℝ) 1)
          (surf2Carrier K'.n tris_rem ∩ surf2Carrier K'.n tris_D_pos) ∧
        ¬ IsZHNullhomotopicLoopIn (surf2Carrier K'.n tris_rem) γ_pos ∧
        (∃ p_neg ∈ surf2Carrier K'.n tris_D_neg \ surf2Carrier K'.n tris_rem,
          ∃ r_neg : (Fin K'.n → ℝ) → (Fin K'.n → ℝ),
            ContinuousOn r_neg (surf2Carrier K'.n tris_D_neg \ {p_neg}) ∧
            Set.MapsTo r_neg (surf2Carrier K'.n tris_D_neg \ {p_neg})
              (surf2Carrier K'.n tris_rem ∩ surf2Carrier K'.n tris_D_neg) ∧
            (∀ w ∈ surf2Carrier K'.n tris_rem ∩ surf2Carrier K'.n tris_D_neg, r_neg w = w)) ∧
        (∃ p_pos ∈ surf2Carrier K'.n tris_D_pos \ surf2Carrier K'.n tris_rem,
          ∃ r_pos : (Fin K'.n → ℝ) → (Fin K'.n → ℝ),
            ContinuousOn r_pos (surf2Carrier K'.n tris_D_pos \ {p_pos}) ∧
            Set.MapsTo r_pos (surf2Carrier K'.n tris_D_pos \ {p_pos})
              (surf2Carrier K'.n tris_rem ∩ surf2Carrier K'.n tris_D_pos) ∧
            (∀ w ∈ surf2Carrier K'.n tris_rem ∩ surf2Carrier K'.n tris_D_pos, r_pos w = w)) :=
by
  classical
  intro K₁ X₀₁ C_star E_safe K' ι_ref tris_rem tris_D_neg tris_D_pos
    S_all S_Cstar A_open D_neg D_pos
    hInj_ref hImg_ref hCont_E hInj_E hSub_E hE_Sall hE_SCstar hNotNull_E
    hSub_rem hSub_neg hSub_pos hCarr_rem hCarr_neg hCarr_pos

  have hSCstar_sub_Sall : S_Cstar ⊆ S_all := by
    rintro w ⟨f, hf, hw⟩
    exact ⟨f, (List.mem_filter.mp hf).1, hw⟩

  have hCont_coord3 : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  have hCont_mkR3 : Continuous (fun p : ℝ × (ℝ × ℝ) => BraidClosure.mkR3 p.1 p.2.1 p.2.2) := by
    change Continuous (WithLp.toLp 2 ∘ fun p : ℝ × (ℝ × ℝ) => fun i : Fin 3 =>
      if i.val = 0 then p.1 else if i.val = 1 then p.2.1 else p.2.2)
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · dsimp; exact continuous_fst
    · dsimp; exact continuous_fst.comp continuous_snd
    · dsimp; exact continuous_snd.comp continuous_snd

  have hCompact_simp : ∀ (n : ℕ) (s : Finset (Fin n)), IsCompact (zhSimplexCarrier n s) := by
    intro n s
    let U_box : Set (Fin n → ℝ) := Set.univ.pi (fun _ : Fin n => Set.Icc (0 : ℝ) 1)
    have hCompBox : IsCompact U_box := isCompact_univ_pi (fun _ => isCompact_Icc)
    have hClosedSimp : IsClosed (zhSimplexCarrier n s) := by
      have hEq : zhSimplexCarrier n s =
          (⋂ i : Fin n, {w : Fin n → ℝ | 0 ≤ w i}) ∩
          ({w : Fin n → ℝ | ∑ i : Fin n, w i = 1} ∩
           (⋂ i : Fin n, {w : Fin n → ℝ | i ∉ s → w i = 0})) := by
        ext w
        simp [zhSimplexCarrier]
      rw [hEq]
      refine (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter ?_
      refine (isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i)
        continuous_const).inter ?_
      refine isClosed_iInter fun i => ?_
      by_cases hi : i ∈ s
      · have hUniv : {w : Fin n → ℝ | i ∉ s → w i = 0} = Set.univ := by
          ext w; simp [hi]
        rw [hUniv]
        exact isClosed_univ
      · have hZero : {w : Fin n → ℝ | i ∉ s → w i = 0} = {w : Fin n → ℝ | w i = 0} := by
          ext w; simp [hi]
        rw [hZero]
        exact isClosed_eq (continuous_apply i) continuous_const
    refine IsCompact.of_isClosed_subset hCompBox hClosedSimp ?_
    intro w hw i _
    refine ⟨hw.1 i, ?_⟩
    calc w i ≤ ∑ j : Fin n, w j :=
          Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
      _ = 1 := hw.2.1

  have hCompact_K' : IsCompact K'.carrier := by
    have hEq : K'.carrier = ⋃ t ∈ K'.tets.toFinset, zhSimplexCarrier K'.n (zhTetFinset t) := by
      ext w
      simp [ZHCombMan3.carrier]
    rw [hEq]
    exact K'.tets.toFinset.isCompact_biUnion (fun t _ => hCompact_simp K'.n (zhTetFinset t))

  haveI : CompactSpace ↥K'.carrier := isCompact_iff_compactSpace.mp hCompact_K'
  have hSurj_ref : ∀ y : ↥K₁.carrier,
      ∃ x : ↥K'.carrier, (⟨ι_ref x.1, hImg_ref ▸ ⟨x.1, x.2, rfl⟩⟩ : ↥K₁.carrier) = y := by
    rintro ⟨y, hy⟩
    have hy' : y ∈ ι_ref '' K'.carrier := hImg_ref.symm ▸ hy
    rcases hy' with ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  let e_ref : ↥K'.carrier ≃ ↥K₁.carrier :=
    Equiv.ofBijective
      (fun x => ⟨ι_ref x.1, hImg_ref ▸ ⟨x.1, x.2, rfl⟩⟩)
      ⟨fun x₁ x₂ h => Subtype.ext (hInj_ref x₁.2 x₂.2 (Subtype.ext_iff.mp h)), hSurj_ref⟩
  have hCont_ιref : Continuous ι_ref := ι_ref.continuous_of_finiteDimensional
  have hCont_eref : Continuous ⇑e_ref :=
    (hCont_ιref.comp continuous_subtype_val).subtype_mk _
  have hCont_eref_symm : Continuous ⇑e_ref.symm :=
    hCont_eref.continuous_symm_of_equiv_compact_to_t2
  let invRef : (Fin K₁.n → ℝ) → (Fin K'.n → ℝ) := fun y =>
    if hy : y ∈ K₁.carrier then (e_ref.symm ⟨y, hy⟩).1 else 0
  have hCont_invRef : ContinuousOn invRef K₁.carrier := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEqDom : K₁.carrier.domRestrict invRef = fun y : ↥K₁.carrier => (e_ref.symm y).1 := by
      funext ⟨y, hy⟩
      change (if hy' : y ∈ K₁.carrier then (e_ref.symm ⟨y, hy'⟩).1 else 0) = (e_ref.symm ⟨y, hy⟩).1
      exact dif_pos hy
    rw [hEqDom]
    exact continuous_subtype_val.comp hCont_eref_symm
  have hRight_invRef : ∀ y ∈ K₁.carrier, ι_ref (invRef y) = y := by
    intro y hy
    dsimp [invRef]
    rw [dif_pos hy]
    exact Subtype.ext_iff.mp (e_ref.apply_symm_apply ⟨y, hy⟩)
  have hLeft_invRef : ∀ x ∈ K'.carrier, invRef (ι_ref x) = x := by
    intro x hx
    have hy : ι_ref x ∈ K₁.carrier := hImg_ref ▸ ⟨x, hx, rfl⟩
    dsimp [invRef]
    rw [dif_pos hy]
    exact congrArg Subtype.val (e_ref.symm_apply_apply ⟨x, hx⟩)
  have hPull_mem : ∀ {T : Set (Fin K'.n → ℝ)}, T ⊆ K'.carrier →
      ∀ {y : Fin K₁.n → ℝ}, y ∈ ι_ref '' T → invRef y ∈ T := by
    intro T hSub y hy
    rcases hy with ⟨x, hxT, rfl⟩
    rw [hLeft_invRef x (hSub hxT)]
    exact hxT

  have hClosed_cube1 : IsClosed (closedCube3 1) := by
    have hEq : closedCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 1} := by
      ext x; simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le (hCont_coord3 i).abs continuous_const
  have hCompact_cube1 : IsCompact (closedCube3 1) := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) hClosed_cube1 ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ 1 := by
      intro i; have hi := hx i; have h0 := abs_nonneg (x i); nlinarith
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
    have hnn := norm_nonneg x
    nlinarith

  let ImgE : Set (Fin K₁.n → ℝ) := E_safe '' closedCube3 1
  haveI : CompactSpace ↥(closedCube3 1) := isCompact_iff_compactSpace.mp hCompact_cube1
  let e_E : ↥(closedCube3 1) ≃ ↥ImgE :=
    Equiv.ofBijective
      (fun q => ⟨E_safe q.1, ⟨q.1, q.2, rfl⟩⟩)
      ⟨fun q₁ q₂ h => Subtype.ext (hInj_E q₁.2 q₂.2 (Subtype.ext_iff.mp h)),
       fun ⟨_, q, hq, hEq⟩ => ⟨⟨q, hq⟩, Subtype.ext hEq⟩⟩
  have hCont_eE : Continuous ⇑e_E :=
    (hCont_E.comp_continuous continuous_subtype_val (fun q => q.2)).subtype_mk _
  have hCont_eE_symm : Continuous ⇑e_E.symm :=
    hCont_eE.continuous_symm_of_equiv_compact_to_t2
  let invE : (Fin K₁.n → ℝ) → R3 := fun y =>
    if hy : y ∈ ImgE then (e_E.symm ⟨y, hy⟩).1 else 0
  have hCont_invE : ContinuousOn invE ImgE := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEqDom : ImgE.domRestrict invE = fun y : ↥ImgE => (e_E.symm y).1 := by
      funext ⟨y, hy⟩
      change (if hy' : y ∈ ImgE then (e_E.symm ⟨y, hy'⟩).1 else 0) = (e_E.symm ⟨y, hy⟩).1
      exact dif_pos hy
    rw [hEqDom]
    exact continuous_subtype_val.comp hCont_eE_symm
  have hLeft_invE : ∀ q ∈ closedCube3 1, invE (E_safe q) = q := by
    intro q hq
    have hy : E_safe q ∈ ImgE := ⟨q, hq, rfl⟩
    dsimp [invE]
    rw [dif_pos hy]
    exact congrArg Subtype.val (e_E.symm_apply_apply ⟨q, hq⟩)

  let b1 : ℝ → R3 := fun t => BraidClosure.mkR3 1 (-1 + 8 * t) 0
  let b2 : ℝ → R3 := fun t => BraidClosure.mkR3 (3 - 8 * t) 1 0
  let b3 : ℝ → R3 := fun t => BraidClosure.mkR3 (-1) (5 - 8 * t) 0
  let b4 : ℝ → R3 := fun t => BraidClosure.mkR3 (-7 + 8 * t) (-1) 0
  have hCont_b1 : Continuous b1 :=
    hCont_mkR3.comp (continuous_const.prodMk
      ((continuous_const.add (continuous_const.mul continuous_id)).prodMk continuous_const))
  have hCont_b2 : Continuous b2 :=
    hCont_mkR3.comp ((continuous_const.sub (continuous_const.mul continuous_id)).prodMk
      (continuous_const.prodMk continuous_const))
  have hCont_b3 : Continuous b3 :=
    hCont_mkR3.comp (continuous_const.prodMk
      ((continuous_const.sub (continuous_const.mul continuous_id)).prodMk continuous_const))
  have hCont_b4 : Continuous b4 :=
    hCont_mkR3.comp ((continuous_const.add (continuous_const.mul continuous_id)).prodMk
      (continuous_const.prodMk continuous_const))
  have hb12 : b1 (1 / 4) = b2 (1 / 4) := by
    ext i; fin_cases i <;> simp [b1, b2, BraidClosure.mkR3] <;> norm_num
  have hb23 : b2 (1 / 2) = b3 (1 / 2) := by
    ext i; fin_cases i <;> simp [b2, b3, BraidClosure.mkR3] <;> norm_num
  have hb34 : b3 (3 / 4) = b4 (3 / 4) := by
    ext i; fin_cases i <;> simp [b3, b4, BraidClosure.mkR3] <;> norm_num
  have hCont_rim12 : ContinuousOn zhSqRim {t : ℝ | t ≤ 1 / 2} := by
    have hU : {t : ℝ | t ≤ (1 / 2 : ℝ)} = {t : ℝ | t ≤ 1 / 4} ∪ Set.Icc (1 / 4) (1 / 2) := by
      ext t
      simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_Icc]
      constructor
      · intro ht
        by_cases h14 : t ≤ 1 / 4
        · exact Or.inl h14
        · exact Or.inr ⟨le_of_not_ge h14, ht⟩
      · rintro (h14 | ⟨_, ht⟩)
        · linarith
        · exact ht
    rw [hU]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_le continuous_id continuous_const) isClosed_Icc
    · refine hCont_b1.continuousOn.congr (fun t ht => ?_)
      change zhSqRim t = b1 t
      change t ≤ 1 / 4 at ht
      unfold zhSqRim
      rw [if_pos ht]
    · refine hCont_b2.continuousOn.congr (fun t ht => ?_)
      change zhSqRim t = b2 t
      unfold zhSqRim
      rcases eq_or_lt_of_le ht.1 with rfl | hlt
      · simp only [le_rfl, ↓reduceIte]; exact hb12
      · rw [if_neg (not_le.mpr hlt), if_pos ht.2]
  have hCont_rim34 : ContinuousOn zhSqRim {t : ℝ | t ≤ 3 / 4} := by
    have hU : {t : ℝ | t ≤ (3 / 4 : ℝ)} = {t : ℝ | t ≤ 1 / 2} ∪ Set.Icc (1 / 2) (3 / 4) := by
      ext t
      simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_Icc]
      constructor
      · intro ht
        by_cases h12 : t ≤ 1 / 2
        · exact Or.inl h12
        · exact Or.inr ⟨le_of_not_ge h12, ht⟩
      · rintro (h12 | ⟨_, ht⟩)
        · linarith
        · exact ht
    rw [hU]
    refine ContinuousOn.union_of_isClosed hCont_rim12 ?_
      (isClosed_le continuous_id continuous_const) isClosed_Icc
    refine hCont_b3.continuousOn.congr (fun t ht => ?_)
    change zhSqRim t = b3 t
    unfold zhSqRim
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · have hn14 : ¬ ((1 / 2 : ℝ) ≤ 1 / 4) := by norm_num
      rw [if_neg hn14, if_pos le_rfl]
      exact hb23
    · have hn14 : ¬ (t ≤ 1 / 4) := by linarith
      rw [if_neg hn14, if_neg (not_le.mpr hlt), if_pos ht.2]
  have hCont_rim : Continuous zhSqRim := by
    rw [← continuousOn_univ]
    have hU : (Set.univ : Set ℝ) = {t : ℝ | t ≤ 3 / 4} ∪ {t : ℝ | 3 / 4 ≤ t} := by
      ext t; simp [le_total t (3 / 4)]
    rw [hU]
    refine ContinuousOn.union_of_isClosed hCont_rim34 ?_
      (isClosed_le continuous_id continuous_const)
      (isClosed_le continuous_const continuous_id)
    refine hCont_b4.continuousOn.congr (fun t ht => ?_)
    change zhSqRim t = b4 t
    unfold zhSqRim
    change 3 / 4 ≤ t at ht
    rcases eq_or_lt_of_le ht with rfl | hlt
    · have hn14 : ¬ ((3 / 4 : ℝ) ≤ 1 / 4) := by norm_num
      have hn12 : ¬ ((3 / 4 : ℝ) ≤ 1 / 2) := by norm_num
      rw [if_neg hn14, if_neg hn12, if_pos le_rfl]
      exact hb34
    · have hn14 : ¬ (t ≤ 1 / 4) := by linarith
      have hn12 : ¬ (t ≤ 1 / 2) := by linarith
      rw [if_neg hn14, if_neg hn12, if_neg (not_le.mpr hlt)]

  have hRim_ends : zhSqRim 0 = zhSqRim 1 := by
    ext i; fin_cases i <;> simp [zhSqRim, BraidClosure.mkR3] <;> norm_num
  have hRim_z0 : ∀ t : ℝ, BraidClosure.mkR3 ((zhSqRim t) 0) ((zhSqRim t) 1) 0 = zhSqRim t := by
    intro t
    unfold zhSqRim
    split_ifs <;> (ext i; fin_cases i <;> simp [BraidClosure.mkR3])
  have hRim_props : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |(zhSqRim t) 0| ≤ 1 ∧ |(zhSqRim t) 1| ≤ 1 ∧
      max (|(zhSqRim t) 0|) (|(zhSqRim t) 1|) = 1 := by
    intro t ⟨ht0, ht1⟩
    unfold zhSqRim
    by_cases h14 : t ≤ 1 / 4
    · rw [if_pos h14]
      have h0 : (BraidClosure.mkR3 1 (-1 + 8 * t) 0) 0 = 1 := by simp [BraidClosure.mkR3]
      have h1 : (BraidClosure.mkR3 1 (-1 + 8 * t) 0) 1 = -1 + 8 * t := by simp [BraidClosure.mkR3]
      rw [h0, h1, abs_one]
      have habs : |-1 + 8 * t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      exact ⟨le_rfl, habs, max_eq_left habs⟩
    · rw [if_neg h14]
      by_cases h12 : t ≤ 1 / 2
      · rw [if_pos h12]
        have h0 : (BraidClosure.mkR3 (3 - 8 * t) 1 0) 0 = 3 - 8 * t := by simp [BraidClosure.mkR3]
        have h1 : (BraidClosure.mkR3 (3 - 8 * t) 1 0) 1 = 1 := by simp [BraidClosure.mkR3]
        rw [h0, h1, abs_one]
        have habs : |3 - 8 * t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        exact ⟨habs, le_rfl, max_eq_right habs⟩
      · rw [if_neg h12]
        by_cases h34 : t ≤ 3 / 4
        · rw [if_pos h34]
          have h0 : (BraidClosure.mkR3 (-1) (5 - 8 * t) 0) 0 = -1 := by simp [BraidClosure.mkR3]
          have h1 : (BraidClosure.mkR3 (-1) (5 - 8 * t) 0) 1 = 5 - 8 * t := by simp [BraidClosure.mkR3]
          rw [h0, h1, abs_neg, abs_one]
          have habs : |5 - 8 * t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
          exact ⟨le_rfl, habs, max_eq_left habs⟩
        · rw [if_neg h34]
          have h0 : (BraidClosure.mkR3 (-7 + 8 * t) (-1) 0) 0 = -7 + 8 * t := by simp [BraidClosure.mkR3]
          have h1 : (BraidClosure.mkR3 (-7 + 8 * t) (-1) 0) 1 = -1 := by simp [BraidClosure.mkR3]
          rw [h0, h1, abs_neg, abs_one]
          have habs : |-7 + 8 * t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
          exact ⟨habs, le_rfl, max_eq_right habs⟩

  have hCapSlice : ∀ (z_cap : ℝ) (tris_D : List (Finset (Fin K'.n))),
      |z_cap| = 1 / 2 →
      surf2Carrier K'.n tris_D ⊆ K'.carrier →
      ι_ref '' surf2Carrier K'.n tris_D =
        E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ q 2 = z_cap} →
      ∃ γ : ℝ → (Fin K'.n → ℝ),
        ContinuousOn γ (Set.Icc (0 : ℝ) 1) ∧ γ 0 = γ 1 ∧
        Set.MapsTo γ (Set.Icc (0 : ℝ) 1)
          (surf2Carrier K'.n tris_rem ∩ surf2Carrier K'.n tris_D) ∧
        ¬ IsZHNullhomotopicLoopIn (surf2Carrier K'.n tris_rem) γ ∧
        (∃ p_star ∈ surf2Carrier K'.n tris_D \ surf2Carrier K'.n tris_rem,
          ∃ r_star : (Fin K'.n → ℝ) → (Fin K'.n → ℝ),
            ContinuousOn r_star (surf2Carrier K'.n tris_D \ {p_star}) ∧
            Set.MapsTo r_star (surf2Carrier K'.n tris_D \ {p_star})
              (surf2Carrier K'.n tris_rem ∩ surf2Carrier K'.n tris_D) ∧
            (∀ w ∈ surf2Carrier K'.n tris_rem ∩ surf2Carrier K'.n tris_D, r_star w = w)) := by
    intro z_cap tris_D hz_abs hSub_D hCarr_D
    let D_z : Set (Fin K₁.n → ℝ) := E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ q 2 = z_cap}
    have hRimPt_mem : ∀ x₀ x₁ : ℝ, |x₀| ≤ 1 → |x₁| ≤ 1 → max (|x₀|) (|x₁|) = 1 →
        let q := BraidClosure.mkR3 x₀ x₁ z_cap
        q ∈ closedCube3 1 ∧
        invRef (E_safe q) ∈ surf2Carrier K'.n tris_rem ∩ surf2Carrier K'.n tris_D := by
      intro x₀ x₁ hx₀ hx₁ hmax
      dsimp only
      let q := BraidClosure.mkR3 x₀ x₁ z_cap
      have hq0 : q 0 = x₀ := by simp [q, BraidClosure.mkR3]
      have hq1 : q 1 = x₁ := by simp [q, BraidClosure.mkR3]
      have hq2 : q 2 = z_cap := by simp [q, BraidClosure.mkR3]
      have hq_cube : q ∈ closedCube3 1 := by
        intro i
        fin_cases i
        · simpa [hq0] using hx₀
        · simpa [hq1] using hx₁
        · simpa [hq2, hz_abs] using (by norm_num : (1 / 2 : ℝ) ≤ 1)
      have hq_max : max (|q 0|) (|q 1|) = 1 := by rw [hq0, hq1]; exact hmax
      have hEq_SC : E_safe q ∈ S_Cstar := hE_SCstar q hq_cube hq_max
      have hEq_notA : E_safe q ∉ A_open := by
        rintro ⟨q', ⟨hq'_cube, _, hq'_lt⟩, hEq⟩
        have hqq' : q' = q := hInj_E hq'_cube hq_cube hEq
        rw [hqq', hq2, hz_abs] at hq'_lt
        linarith
      have hEq_rem : E_safe q ∈ ι_ref '' surf2Carrier K'.n tris_rem := by
        rw [hCarr_rem]
        exact ⟨hEq_SC, hEq_notA⟩
      have hEq_D : E_safe q ∈ ι_ref '' surf2Carrier K'.n tris_D := by
        rw [hCarr_D]
        exact ⟨q, ⟨hq_cube, hq2⟩, rfl⟩
      exact ⟨hq_cube, hPull_mem hSub_rem hEq_rem, hPull_mem hSub_D hEq_D⟩

    let q_rim : ℝ → R3 := fun t =>
      BraidClosure.mkR3 ((zhSqRim t) 0) ((zhSqRim t) 1) z_cap
    let γ : ℝ → (Fin K'.n → ℝ) := fun t => invRef (E_safe (q_rim t))
    have hCont_qrim : Continuous q_rim :=
      hCont_mkR3.comp (((hCont_coord3 0).comp hCont_rim).prodMk
        (((hCont_coord3 1).comp hCont_rim).prodMk continuous_const))
    have hqrim_cube : ∀ t ∈ Set.Icc (0 : ℝ) 1, q_rim t ∈ closedCube3 1 := by
      intro t ht
      obtain ⟨hx₀, hx₁, hmax⟩ := hRim_props t ht
      exact (hRimPt_mem _ _ hx₀ hx₁ hmax).1
    have hMaps_γ : Set.MapsTo γ (Set.Icc (0 : ℝ) 1)
        (surf2Carrier K'.n tris_rem ∩ surf2Carrier K'.n tris_D) := by
      intro t ht
      obtain ⟨hx₀, hx₁, hmax⟩ := hRim_props t ht
      exact (hRimPt_mem _ _ hx₀ hx₁ hmax).2
    have hCont_γ : ContinuousOn γ (Set.Icc (0 : ℝ) 1) := by
      refine hCont_invRef.comp (hCont_E.comp hCont_qrim.continuousOn hqrim_cube) ?_
      intro t ht
      exact hSub_E ⟨q_rim t, hqrim_cube t ht, rfl⟩
    have hLoop_γ : γ 0 = γ 1 := by
      have hq01 : q_rim 0 = q_rim 1 := by simp only [q_rim, hRim_ends]
      simp only [γ, hq01]

    have hEss_γ : ¬ IsZHNullhomotopicLoopIn (surf2Carrier K'.n tris_rem) γ := by
      rintro ⟨H', p₀', hp₀'_mem, hContH', hMapsH', hPerH', hEndsH'⟩
      let q_cyl : ℝ × ℝ → R3 := fun p =>
        BraidClosure.mkR3 ((zhSqRim p.2) 0) ((zhSqRim p.2) 1) (2 * p.1 * z_cap)
      have hCont_qcyl : Continuous q_cyl :=
        hCont_mkR3.comp (((hCont_coord3 0).comp (hCont_rim.comp continuous_snd)).prodMk
          (((hCont_coord3 1).comp (hCont_rim.comp continuous_snd)).prodMk
            (((continuous_const.mul continuous_fst).mul continuous_const))))
      let H_full : ℝ × ℝ → (Fin K₁.n → ℝ) := fun p =>
        if p.1 ≤ 1 / 2 then E_safe (q_cyl p)
        else ι_ref (H' (2 * p.1 - 1, p.2))
      let Q : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
      let Q₁ : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) 1
      let Q₂ : Set (ℝ × ℝ) := Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
      have hQ_union : Q = Q₁ ∪ Q₂ := by
        ext ⟨s, t⟩
        simp only [Q, Q₁, Q₂, Set.mem_prod, Set.mem_union, Set.mem_Icc]
        constructor
        · rintro ⟨⟨hs0, hs1⟩, ht0, ht1⟩
          rcases le_total s (1 / 2) with hs12 | hs12
          · exact Or.inl ⟨⟨hs0, hs12⟩, ht0, ht1⟩
          · exact Or.inr ⟨⟨hs12, hs1⟩, ht0, ht1⟩
        · rintro (⟨⟨hs0, hs12⟩, ht0, ht1⟩ | ⟨⟨hs12, hs1⟩, ht0, ht1⟩)
          · exact ⟨⟨hs0, by linarith⟩, ht0, ht1⟩
          · exact ⟨⟨by linarith, hs1⟩, ht0, ht1⟩
      have hqcyl_Q1 : ∀ p ∈ Q₁,
          q_cyl p ∈ closedCube3 1 ∧ max (|(q_cyl p) 0|) (|(q_cyl p) 1|) = 1 := by
        rintro ⟨s, t⟩ ⟨⟨hs0, hs12⟩, ht⟩
        obtain ⟨hx₀, hx₁, hmax⟩ := hRim_props t ht
        have hc0 : (q_cyl (s, t)) 0 = (zhSqRim t) 0 := by simp [q_cyl, BraidClosure.mkR3]
        have hc1 : (q_cyl (s, t)) 1 = (zhSqRim t) 1 := by simp [q_cyl, BraidClosure.mkR3]
        have hc2 : (q_cyl (s, t)) 2 = 2 * s * z_cap := by simp [q_cyl, BraidClosure.mkR3]
        refine ⟨?_, by rw [hc0, hc1]; exact hmax⟩
        intro i
        fin_cases i
        · simpa [hc0] using hx₀
        · simpa [hc1] using hx₁
        · change |(q_cyl (s, t)) 2| ≤ 1
          change 0 ≤ s at hs0
          change s ≤ 1 / 2 at hs12
          rw [hc2, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
            abs_of_nonneg hs0, hz_abs]
          linarith
      have hCont_HQ1 : ContinuousOn H_full Q₁ := by
        refine (hCont_E.comp hCont_qcyl.continuousOn (fun p hp => (hqcyl_Q1 p hp).1)).congr ?_
        intro p hp
        dsimp [H_full]
        exact if_pos hp.1.2
      let shiftQ2 : ℝ × ℝ → ℝ × ℝ := fun p => (2 * p.1 - 1, p.2)
      have hCont_shift : Continuous shiftQ2 :=
        ((continuous_const.mul continuous_fst).sub continuous_const).prodMk continuous_snd
      have hMaps_shift : Set.MapsTo shiftQ2 Q₂ Q := by
        rintro ⟨s, t⟩ ⟨⟨hs12, hs1⟩, ht⟩
        exact ⟨⟨by linarith, by linarith⟩, ht⟩
      have hEqOn_Q2 : Set.EqOn H_full (fun p => ι_ref (H' (shiftQ2 p))) Q₂ := by
        rintro ⟨s, t⟩ ⟨⟨hs12, hs1⟩, ht⟩
        dsimp [H_full, shiftQ2]
        rcases eq_or_lt_of_le hs12 with rfl | hlt
        · simp only [le_rfl, ↓reduceIte]
          have hz12 : 2 * (1 / 2 : ℝ) * z_cap = z_cap := by ring
          have hq_eq : q_cyl (1 / 2, t) = q_rim t := by
            dsimp [q_cyl, q_rim]
            rw [hz12]
          have h212 : 2 * (1 / 2 : ℝ) - 1 = 0 := by norm_num
          rw [hq_eq, h212, (hEndsH' t ht).1]
          dsimp [γ]
          exact (hRight_invRef (E_safe (q_rim t))
            (hSub_E ⟨q_rim t, hqrim_cube t ht, rfl⟩)).symm
        · exact if_neg (not_le.mpr hlt)
      have hCont_HQ2 : ContinuousOn H_full Q₂ :=
        (hCont_ιref.comp_continuousOn (hContH'.comp hCont_shift.continuousOn hMaps_shift)).congr
          hEqOn_Q2
      have hCont_Hfull : ContinuousOn H_full Q := by
        rw [hQ_union]
        exact ContinuousOn.union_of_isClosed hCont_HQ1 hCont_HQ2
          (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc)
      have hp₀_SC : ι_ref p₀' ∈ S_Cstar := by
        have hmem : ι_ref p₀' ∈ ι_ref '' surf2Carrier K'.n tris_rem := ⟨p₀', hp₀'_mem, rfl⟩
        rw [hCarr_rem] at hmem
        exact hmem.1
      apply hNotNull_E
      refine ⟨H_full, ι_ref p₀', hp₀_SC, hCont_Hfull, ?_, ?_, ?_⟩
      · intro s hs t ht
        by_cases hs12 : s ≤ 1 / 2
        · dsimp [H_full]
          rw [if_pos hs12]
          have hq := hqcyl_Q1 (s, t) ⟨⟨hs.1, hs12⟩, ht⟩
          exact hE_SCstar (q_cyl (s, t)) hq.1 hq.2
        · dsimp [H_full]
          rw [if_neg hs12]
          have hs' : 2 * s - 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
          have hH'mem : H' (2 * s - 1, t) ∈ surf2Carrier K'.n tris_rem := hMapsH' (2 * s - 1) hs' t ht
          have hImgMem : ι_ref (H' (2 * s - 1, t)) ∈ ι_ref '' surf2Carrier K'.n tris_rem :=
            ⟨_, hH'mem, rfl⟩
          rw [hCarr_rem] at hImgMem
          exact hImgMem.1
      · intro s hs
        by_cases hs12 : s ≤ 1 / 2
        · dsimp [H_full, q_cyl]
          simp only [if_pos hs12, hRim_ends]
        · dsimp [H_full]
          rw [if_neg hs12, if_neg hs12]
          have hs' : 2 * s - 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
          rw [hPerH' (2 * s - 1) hs']
      · intro t ht
        constructor
        · have h0_le : (0 : ℝ) ≤ 1 / 2 := by norm_num
          dsimp [H_full, q_cyl]
          rw [if_pos h0_le]
          have hz0 : 2 * (0 : ℝ) * z_cap = 0 := by ring
          rw [hz0, hRim_z0 t]
        · have h1_nle : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
          dsimp [H_full]
          rw [if_neg h1_nle]
          have h21 : 2 * (1 : ℝ) - 1 = 1 := by ring
          rw [h21, (hEndsH' t ht).2]

    let q_center : R3 := BraidClosure.mkR3 0 0 z_cap
    have hqc_cube : q_center ∈ closedCube3 1 := by
      intro i
      fin_cases i
      · simp [q_center, BraidClosure.mkR3]
      · simp [q_center, BraidClosure.mkR3]
      · have hc2 : q_center 2 = z_cap := by simp [q_center, BraidClosure.mkR3]
        simpa [hc2, hz_abs] using (by norm_num : (1 / 2 : ℝ) ≤ 1)
    have hqc2 : q_center 2 = z_cap := by simp [q_center, BraidClosure.mkR3]
    let p_star : Fin K'.n → ℝ := invRef (E_safe q_center)
    have hp_D : p_star ∈ surf2Carrier K'.n tris_D := by
      have hmem : E_safe q_center ∈ ι_ref '' surf2Carrier K'.n tris_D := by
        rw [hCarr_D]
        exact ⟨q_center, ⟨hqc_cube, hqc2⟩, rfl⟩
      exact hPull_mem hSub_D hmem
    have hp_not_rem : p_star ∉ surf2Carrier K'.n tris_rem := by
      intro hp_rem
      have hmem_rem : ι_ref p_star ∈ ι_ref '' surf2Carrier K'.n tris_rem := ⟨p_star, hp_rem, rfl⟩
      have hιp : ι_ref p_star = E_safe q_center :=
        hRight_invRef (E_safe q_center) (hSub_E ⟨q_center, hqc_cube, rfl⟩)
      rw [hιp, hCarr_rem] at hmem_rem
      have hSall : E_safe q_center ∈ S_all := hSCstar_sub_Sall hmem_rem.1
      have hmax1 : max (|q_center 0|) (|q_center 1|) = 1 := (hE_Sall q_center hqc_cube).mp hSall
      have hqc0 : q_center 0 = 0 := by simp [q_center, BraidClosure.mkR3]
      have hqc1 : q_center 1 = 0 := by simp [q_center, BraidClosure.mkR3]
      rw [hqc0, hqc1] at hmax1
      norm_num at hmax1

    let g_D : (Fin K'.n → ℝ) → R3 := fun w => invE (ι_ref w)
    let m_D : (Fin K'.n → ℝ) → ℝ := fun w => max (|(g_D w) 0|) (|(g_D w) 1|)
    let q_sc : (Fin K'.n → ℝ) → R3 := fun w =>
      BraidClosure.mkR3 ((m_D w)⁻¹ * (g_D w) 0) ((m_D w)⁻¹ * (g_D w) 1) z_cap
    let r_star : (Fin K'.n → ℝ) → (Fin K'.n → ℝ) := fun w => invRef (E_safe (q_sc w))
    have hgD_props : ∀ w ∈ surf2Carrier K'.n tris_D,
        ι_ref w ∈ ImgE ∧ g_D w ∈ closedCube3 1 ∧ (g_D w) 2 = z_cap ∧ E_safe (g_D w) = ι_ref w := by
      intro w hw
      have hmem : ι_ref w ∈ D_z := by
        change ι_ref w ∈ E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ q 2 = z_cap}
        rw [← hCarr_D]
        exact ⟨w, hw, rfl⟩
      rcases hmem with ⟨q, ⟨hq_cube, hq2⟩, hEq⟩
      have hImg : ι_ref w ∈ ImgE := ⟨q, hq_cube, hEq⟩
      have hg_eq : g_D w = q := by
        dsimp [g_D]
        rw [← hEq]
        exact hLeft_invE q hq_cube
      exact ⟨hImg, hg_eq ▸ hq_cube, hg_eq ▸ hq2, hg_eq ▸ hEq⟩

    let P_D : Set (Fin K'.n → ℝ) := surf2Carrier K'.n tris_D \ {p_star}
    have hmD_pos : ∀ w ∈ P_D, 0 < m_D w := by
      intro w ⟨hwD, hw_ne⟩
      obtain ⟨_, _, hg2, hEg⟩ := hgD_props w hwD
      have hnn : 0 ≤ m_D w := le_trans (abs_nonneg _) (le_max_left _ _)
      rcases lt_or_eq_of_le hnn with hpos | hzero
      · exact hpos
      · exfalso
        have hm0 : m_D w = 0 := hzero.symm
        have ha0 : |(g_D w) 0| ≤ 0 := by rw [← hm0]; exact le_max_left _ _
        have ha1 : |(g_D w) 1| ≤ 0 := by rw [← hm0]; exact le_max_right _ _
        have hx0 : (g_D w) 0 = 0 := abs_eq_zero.mp (le_antisymm ha0 (abs_nonneg _))
        have hx1 : (g_D w) 1 = 0 := abs_eq_zero.mp (le_antisymm ha1 (abs_nonneg _))
        have hg_qc : g_D w = q_center := by
          ext i
          fin_cases i
          · simpa [q_center, BraidClosure.mkR3] using hx0
          · simpa [q_center, BraidClosure.mkR3] using hx1
          · simpa [q_center, BraidClosure.mkR3] using hg2
        have hιw : ι_ref w = E_safe q_center := by rw [← hEg, hg_qc]
        have hw_eq : w = p_star := by
          calc w = invRef (ι_ref w) := (hLeft_invRef w (hSub_D hwD)).symm
            _ = invRef (E_safe q_center) := by rw [hιw]
            _ = p_star := rfl
        exact hw_ne (Set.mem_singleton_iff.mpr hw_eq)
    have hqsc_PD : ∀ w ∈ P_D,
        q_sc w ∈ closedCube3 1 ∧
        r_star w ∈ surf2Carrier K'.n tris_rem ∩ surf2Carrier K'.n tris_D := by
      intro w hw
      have hm_pos : 0 < m_D w := hmD_pos w hw
      have hc_pos : 0 < (m_D w)⁻¹ := inv_pos.mpr hm_pos
      have hc_nn : 0 ≤ (m_D w)⁻¹ := le_of_lt hc_pos
      have hmax_sc : max (|(m_D w)⁻¹ * (g_D w) 0|) (|(m_D w)⁻¹ * (g_D w) 1|) = 1 := by
        rw [abs_mul, abs_mul, abs_of_pos hc_pos, ← mul_max_of_nonneg _ _ hc_nn]
        exact inv_mul_cancel₀ (ne_of_gt hm_pos)
      have hx0_le : |(m_D w)⁻¹ * (g_D w) 0| ≤ 1 := by rw [← hmax_sc]; exact le_max_left _ _
      have hx1_le : |(m_D w)⁻¹ * (g_D w) 1| ≤ 1 := by rw [← hmax_sc]; exact le_max_right _ _
      exact hRimPt_mem _ _ hx0_le hx1_le hmax_sc
    have hCont_gD : ContinuousOn g_D P_D :=
      hCont_invE.comp hCont_ιref.continuousOn (fun w hw => (hgD_props w hw.1).1)
    have hCont_mD : ContinuousOn m_D P_D :=
      continuous_max.comp_continuousOn
        ((((hCont_coord3 0).comp_continuousOn hCont_gD).abs).prodMk
          (((hCont_coord3 1).comp_continuousOn hCont_gD).abs))
    have hCont_inv_mD : ContinuousOn (fun w => (m_D w)⁻¹) P_D :=
      hCont_mD.inv₀ (fun w hw => ne_of_gt (hmD_pos w hw))
    have hCont_qsc : ContinuousOn q_sc P_D :=
      hCont_mkR3.comp_continuousOn
        ((hCont_inv_mD.mul ((hCont_coord3 0).comp_continuousOn hCont_gD)).prodMk
          ((hCont_inv_mD.mul ((hCont_coord3 1).comp_continuousOn hCont_gD)).prodMk
            continuousOn_const))
    have hCont_r : ContinuousOn r_star P_D := by
      refine hCont_invRef.comp (hCont_E.comp hCont_qsc (fun w hw => (hqsc_PD w hw).1)) ?_
      intro w hw
      exact hSub_E ⟨q_sc w, (hqsc_PD w hw).1, rfl⟩
    have hFix_r : ∀ w ∈ surf2Carrier K'.n tris_rem ∩ surf2Carrier K'.n tris_D, r_star w = w := by
      rintro w ⟨hw_rem, hw_D⟩
      obtain ⟨_, hg_cube, hg2, hEg⟩ := hgD_props w hw_D
      have hmem_rem : E_safe (g_D w) ∈ ι_ref '' surf2Carrier K'.n tris_rem := by
        rw [hEg]
        exact ⟨w, hw_rem, rfl⟩
      rw [hCarr_rem] at hmem_rem
      have hSall : E_safe (g_D w) ∈ S_all := hSCstar_sub_Sall hmem_rem.1
      have hm1 : m_D w = 1 := (hE_Sall (g_D w) hg_cube).mp hSall
      have hqsc_eq : q_sc w = g_D w := by
        dsimp [q_sc]
        rw [hm1, inv_one, one_mul, one_mul]
        ext i
        fin_cases i
        · simp [BraidClosure.mkR3]
        · simp [BraidClosure.mkR3]
        · simpa [BraidClosure.mkR3] using hg2.symm
      dsimp [r_star]
      rw [hqsc_eq, hEg]
      exact hLeft_invRef w (hSub_D hw_D)
    exact ⟨γ, hCont_γ, hLoop_γ, hMaps_γ, hEss_γ,
      p_star, ⟨hp_D, hp_not_rem⟩, r_star, hCont_r, fun w hw => (hqsc_PD w hw).2, hFix_r⟩

  obtain ⟨γ_neg, hCont_γneg, hLoop_γneg, hMaps_γneg, hEss_γneg, hRetr_neg⟩ :=
    hCapSlice (-(1 / 2 : ℝ)) tris_D_neg (by norm_num) hSub_neg hCarr_neg
  obtain ⟨γ_pos, hCont_γpos, hLoop_γpos, hMaps_γpos, hEss_γpos, hRetr_pos⟩ :=
    hCapSlice (1 / 2 : ℝ) tris_D_pos (by norm_num) hSub_pos hCarr_pos
  exact ⟨γ_neg, γ_pos,
    hCont_γneg, hLoop_γneg, hMaps_γneg, hEss_γneg,
    hCont_γpos, hLoop_γpos, hMaps_γpos, hEss_γpos,
    hRetr_neg, hRetr_pos⟩


theorem fc1sa_surgered_surface_patch_decomposition_perm : (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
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
      (t_of_cell : PolyCell3 → (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n))
      (δ_surg : ℝ),
      IsFC1SliceState W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁ →
      FC1SSafe2HandleSpec W₁₁ t₀ K₁ ι₁ X₀₁ σ₁ C_star ε_star
        α₁ η_col δ_sep E_safe cells_E t_of_cell →
      0 < δ_surg →
      ∃ δ_fine : ℝ,
        0 < δ_fine ∧
        δ_fine ≤ δ_surg ∧
        ∀ (M_grid : ℕ)
          (ℒ : List (Fin K₁.n → ℝ))
          (K' : ZHCombMan3)
          (ι_K' : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
          (f_minus_K' : Finset (Fin K'.n))
          (ι_ref : (Fin K'.n → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ)),
          FC1SABdryPreservingArrSpec W₁₁ t₀ K₁ ι₁ f_minus₁ δ_fine
            (fc1saHandleFuncs E_safe cells_E t_of_cell)
            M_grid ℒ K' ι_K' f_minus_K' ι_ref →
          FC1SASurgeryCoreSpec W₁₁ t₀ K₁ X₀₁ σ₁ ε_star η_col E_safe K' ι_K' ι_ref →
          FC1SASurgeredDecompPermSpec K₁ X₀₁ C_star K'
            (fc1saX0Prime K₁ X₀₁ E_safe K' ι_ref) ι_ref :=
by
  intro hArr W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁ C_star ε_star α₁ η_col δ_sep
    E_safe cells_E t_of_cell δ_surg hState₁ hSafe hδ_surg
  have hTk : FC1SPSquarePatchToolkit := fc1sp_square_homeo_patch_and_bdry_links
  obtain ⟨δ_fine, hδ_pos, hδ_le, hIsoAll⟩ :=
    fc1spperm_fine_scale_and_isolated_tris W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁
      C_star ε_star α₁ η_col δ_sep E_safe cells_E t_of_cell δ_surg
      hState₁ hSafe hδ_surg
  refine ⟨δ_fine, hδ_pos, hδ_le, ?_⟩
  intro M_grid ℒ K' ι_K' f_minus_K' ι_ref hArrFine hCore
  rcases id hSafe with ⟨hCstar_mem, _, _, _, _, _, hCont_Esafe, hInj_Esafe, hSub_Esafe,
      _, _, _, hEsafe_Sall, hEsafe_SCstar, hNotNull_rim, _, _⟩
  rcases id hArrFine with ⟨_, _, _, _, _, hInj_ref, hCarr_ref, _⟩
  obtain ⟨hs3_closed, hs3_verts, hs3_noTet, hs3_vLift, hs3_eSub, hs3_fSub,
      hs3_fUniq, hs3_eDich, hs3_vDich, C_star_ref, hCstar_ref,
      hCarr_pre, hBystPerm, hSep_other, hPre_iff, hPost_iff⟩ :=
    fc1spperm_presurgery_and_bystander_perm hTk W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁
      C_star ε_star α₁ η_col δ_sep E_safe cells_E t_of_cell δ_fine
      M_grid ℒ K' ι_K' f_minus_K' ι_ref hState₁ hSafe hArrFine hCore
  obtain ⟨hClosed_pre, hClosed_post, hSubK_pre, hSubK_post,
      hSubK_rem, hSubK_Dneg, hSubK_Dpos, hTet_Dneg, hTet_AL,
      hPerm_pre, hPerm_post, hDisj_VD, hDisj_LR, hNe_rem,
      hCarr_rem, hCarr_AL, hCarr_AR, hCarr_Dneg, hCarr_Dpos⟩ :=
    fc1spperm_sliver_safe_carriers_and_splits hTk hArr W₁₁ t₀ K₁ ι₁ f_minus₁ X₀₁ σ₁ W₁
      C_star ε_star α₁ η_col δ_sep E_safe cells_E t_of_cell δ_fine
      M_grid ℒ K' ι_K' f_minus_K' ι_ref C_star_ref
      hState₁ hSafe hArrFine hCore hCstar_ref hCarr_pre hPre_iff hPost_iff
  let X₀_ref := fc1saX0Ref K₁ X₀₁ K' ι_ref
  let tris_rem := fc1sppermTrisRem K₁ X₀₁ C_star E_safe K' ι_ref C_star_ref
  let tris_A_left := fc1sppermTrisALeft K₁ X₀₁ E_safe K' ι_ref C_star_ref
  let tris_A_right := fc1sppermTrisARight K₁ X₀₁ E_safe K' ι_ref C_star_ref
  let tris_D_neg := fc1sppermTrisDNeg K₁ X₀₁ E_safe K' ι_ref
  let tris_D_pos := fc1sppermTrisDPos K₁ X₀₁ E_safe K' ι_ref
  have hPcap_mem :
      E_safe (BraidClosure.mkR3 0 0 (-(1 / 2 : ℝ))) ∈
        ι_ref '' surf2Carrier K'.n tris_D_neg := by
    rw [hCarr_Dneg]
    refine ⟨BraidClosure.mkR3 0 0 (-(1 / 2 : ℝ)), ⟨?_, ?_⟩, rfl⟩
    · intro i
      fin_cases i
      · simp [BraidClosure.mkR3]
      · simp [BraidClosure.mkR3]
      · simp [BraidClosure.mkR3]; norm_num
    · simp [BraidClosure.mkR3]
  have hRem_sub :
      ι_ref '' surf2Carrier K'.n tris_rem ⊆
        surf2Carrier K₁.n (fc1SurfTris K₁ X₀₁) \
          E_safe '' {q : R3 | q ∈ closedCube3 1 ∧ max (|q 0|) (|q 1|) = 1 ∧ |q 2| < 1 / 2} := by
    rw [hCarr_rem]
    rintro w ⟨⟨f, hf, hwf⟩, hw_not⟩
    exact ⟨⟨f, (List.mem_filter.mp hf).1, hwf⟩, hw_not⟩
  have hPbelt_mem :
      E_safe (BraidClosure.mkR3 (-1) 0 0) ∈
        ι_ref '' surf2Carrier K'.n tris_A_left := by
    rw [hCarr_AL]
    refine ⟨BraidClosure.mkR3 (-1) 0 0, ⟨?_, ?_, ?_, ?_⟩, rfl⟩
    · intro i
      fin_cases i <;> simp [BraidClosure.mkR3]
    · simp [BraidClosure.mkR3]
    · simp [BraidClosure.mkR3]
    · simp [BraidClosure.mkR3]
  obtain ⟨hIso_post, hIso_pre⟩ :=
    hIsoAll M_grid ℒ K' ι_K' f_minus_K' ι_ref C_star_ref
      tris_rem tris_A_left tris_A_right tris_D_neg tris_D_pos
      hArrFine hTet_Dneg hPcap_mem hRem_sub (le_of_eq hCarr_Dpos)
      hTet_AL hPbelt_mem hSep_other (le_of_eq hCarr_AR)
  obtain ⟨R_neg, R_pos, I₁, I₂,
      hPatch_Dneg, hPatch_Dpos, hPatch_AL, hPatch_AR,
      hRneg_ne, hRpos_ne, hDisj_R, hCard_Rneg, hCard_Rpos, hDisj_VR,
      hV_rem_A, hV_rem_D, hE_rem_A, hE_rem_D, hSub_Rneg, hSub_Rpos,
      hI1_ne, hI2_ne, hDisj_I, hDisj_VI, hCard_I1, hCard_I2, hV_LR, hE_LR⟩ :=
    fc1spperm_patches_rims_and_seams hTk K₁ X₀₁ C_star E_safe K' ι_ref
      ((fc1SurfTris K' X₀_ref).filter (fun f => decide (f ⊆ C_star_ref)))
      ((fc1SurfTris K' (fc1saX0Prime K₁ X₀₁ E_safe K' ι_ref)).filter
        (fun f => decide (∃ C' ∈ (fc1SurfComps K' (fc1saX0Prime K₁ X₀₁ E_safe K' ι_ref)).filter
          (fun C' => C' ∉ (fc1SurfComps K' X₀_ref).erase C_star_ref), f ⊆ C')))
      tris_rem tris_A_left tris_A_right tris_D_neg tris_D_pos
      hInj_ref hCont_Esafe hInj_Esafe hEsafe_SCstar
      hClosed_pre hClosed_post hSubK_pre hSubK_post
      hPerm_pre hPerm_post hDisj_VD
      hCarr_rem hCarr_AL hCarr_AR hCarr_Dneg hCarr_Dpos
  have hEsafe_in_K1 : E_safe '' closedCube3 1 ⊆ K₁.carrier :=
    fun _ hw => (hSub_Esafe hw).1
  obtain ⟨γ_neg, γ_pos,
      hCont_gn, hPer_gn, hMap_gn, hEss_gn,
      hCont_gp, hPer_gp, hMap_gp, hEss_gp,
      hRet_neg, hRet_pos⟩ :=
    fc1sp_rim_essential_loops_and_punctured_retractions K₁ X₀₁ C_star E_safe K' ι_ref
      tris_rem tris_D_neg tris_D_pos
      hInj_ref hCarr_ref hCont_Esafe hInj_Esafe hEsafe_in_K1
      hEsafe_Sall hEsafe_SCstar hNotNull_rim
      hSubK_rem hSubK_Dneg hSubK_Dpos
      hCarr_rem hCarr_Dneg hCarr_Dpos
  exact ⟨hCstar_mem, hInj_ref, hCarr_ref,
    X₀_ref, tris_rem, tris_A_left, tris_A_right, tris_D_neg, tris_D_pos,
    R_neg, R_pos, I₁, I₂, γ_neg, γ_pos,
    hs3_closed, hs3_verts, hs3_noTet, hs3_vLift, hs3_eSub, hs3_fSub,
    hs3_fUniq, hs3_eDich, hs3_vDich,
    C_star_ref, hCstar_ref, hCarr_pre, hBystPerm, hIso_post, hIso_pre,
    hNe_rem, hPatch_Dneg, hPatch_Dpos, hPatch_AL, hPatch_AR,
    hPerm_pre, hPerm_post, hDisj_VD,
    hRneg_ne, hRpos_ne, hDisj_R, hCard_Rneg, hCard_Rpos, hDisj_VR,
    hV_rem_A, hV_rem_D, hE_rem_A, hE_rem_D, hSub_Rneg, hSub_Rpos,
    hI1_ne, hI2_ne, hDisj_I, hDisj_VI, hCard_I1, hCard_I2,
    hV_LR, hE_LR, hDisj_LR,
    hCont_gn, hPer_gn, hMap_gn, hEss_gn,
    hCont_gp, hPer_gp, hMap_gp, hEss_gp,
    hRet_neg, hRet_pos⟩


theorem fc1spg_pi_sigma_carrier_and_shell_geom : ∀ (W₁₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (K : ZHCombMan3)
      (ι_K : (Fin K.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (f_minus_K : Finset (Fin K.n))
      (a b c : Fin K.n),
      IsFC1iManifoldShell W₁₁ t₀ K ι_K f_minus_K →
      a ≠ b → b ≠ c → c ≠ a →
      (∃ t ∈ K.tets, ({a, b, c} : Finset (Fin K.n)) ⊆ zhTetFinset t) →
      (∀ t ∈ K.tets, ({a, b, c} : Finset (Fin K.n)) ⊆ zhTetFinset t →
        ∀ v ∈ zhTetFinset t, ∀ f_b : Finset (Fin K.n), K.isBdryFace f_b → v ∉ f_b) →
      (∀ f_plus : Finset (Fin (K.n + 1)),
        (fc1spgStellarTri K a b c).isBdryFace f_plus ↔
          ∃ f : Finset (Fin K.n), K.isBdryFace f ∧ f_plus = f.image Fin.castSucc) →
      let K_plus := fc1spgStellarTri K a b c
      let π_step := fc1spgPiStep a b c
      let σ_step := fc1spgSigmaStep a b c
      let v_last := Fin.last K.n
      let f₁ : Finset (Fin (K.n + 1)) := {v_last, Fin.castSucc a, Fin.castSucc b}
      let f₂ : Finset (Fin (K.n + 1)) := {v_last, Fin.castSucc b, Fin.castSucc c}
      let f₃ : Finset (Fin (K.n + 1)) := {v_last, Fin.castSucc c, Fin.castSucc a}
      IsPreconnected K_plus.carrier ∧
      Set.InjOn (ι_K.comp π_step) K_plus.carrier ∧
      (ι_K.comp π_step) '' K_plus.carrier =
        W₁₁.carrier \ (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet (1 / 4)) ∧
      (ι_K.comp π_step) '' K_plus.bdryCarrier =
        zhStdTetEmbed W₁₁.n t₀ '' wtBdryHomTet (1 / 4) ∧
      K_plus.isBdryFace (f_minus_K.image Fin.castSucc) ∧
      zhSimplexCarrier (K.n + 1) (f_minus_K.image Fin.castSucc) ⊆ K_plus.bdryCarrier ∧
      (ι_K.comp π_step) '' zhSimplexCarrier (K.n + 1) (f_minus_K.image Fin.castSucc) =
        zhStdTetEmbed W₁₁.n t₀ '' convexHull ℝ
          {wtInnerTetVert 0, wtInnerTetVert 1, wtInnerTetVert 2} ∧
      (∃ A_mK_plus : R3 →ᵃ[ℝ] (Fin (K.n + 1) → ℝ),
        ∀ u ∈ convexHull ℝ {wtInnerTetVert 0, wtInnerTetVert 1, wtInnerTetVert 2},
          A_mK_plus u ∈ zhSimplexCarrier (K.n + 1) (f_minus_K.image Fin.castSucc) ∧
          (ι_K.comp π_step) (A_mK_plus u) = zhStdTetEmbed W₁₁.n t₀ u) ∧
      Continuous π_step ∧ Continuous σ_step ∧
      (∀ v : Fin K.n, π_step (Pi.single (Fin.castSucc v) 1) = Pi.single v 1) ∧
      π_step (Pi.single v_last 1) =
        (1 / 3 : ℝ) • (Pi.single a 1 + Pi.single b 1 + Pi.single c 1) ∧
      (∀ z : Fin K.n → ℝ, π_step (σ_step z) = z) ∧
      Set.MapsTo π_step K_plus.carrier K.carrier ∧
      Set.MapsTo σ_step K.carrier K_plus.carrier ∧
      (∀ w ∈ K_plus.carrier, σ_step (π_step w) = w) ∧
      (∀ t_plus ∈ K_plus.tets, ∃ t ∈ K.tets,
        ((({a, b, c} : Finset (Fin K.n)) ⊆ zhTetFinset t ∧ v_last ∈ zhTetFinset t_plus) ∨
         (¬ (({a, b, c} : Finset (Fin K.n)) ⊆ zhTetFinset t) ∧
          zhTetFinset t_plus = (zhTetFinset t).image Fin.castSucc)) ∧
        π_step '' zhSimplexCarrier (K.n + 1) (zhTetFinset t_plus) ⊆
          zhSimplexCarrier K.n (zhTetFinset t)) ∧
      (∀ f : Finset (Fin K.n), f.card = 3 → f ≠ {a, b, c} →
        σ_step '' zhSimplexCarrier K.n f = zhSimplexCarrier (K.n + 1) (f.image Fin.castSucc) ∧
        ∀ w ∈ zhSimplexCarrier (K.n + 1) (f.image Fin.castSucc), σ_step (π_step w) = w) ∧
      σ_step '' zhSimplexCarrier K.n {a, b, c} =
        zhSimplexCarrier (K.n + 1) f₁ ∪ zhSimplexCarrier (K.n + 1) f₂ ∪
          zhSimplexCarrier (K.n + 1) f₃ ∧
      (∀ w ∈ zhSimplexCarrier (K.n + 1) f₁ ∪ zhSimplexCarrier (K.n + 1) f₂ ∪
          zhSimplexCarrier (K.n + 1) f₃,
        σ_step (π_step w) = w) :=
by
  intro W₁₁ t₀ K ι_K f_minus_K a b c hShell hab hbc hca _hEx _hNoBdry hBdryIff
    K_plus π_step σ_step v_last f₁ f₂ f₃
  rcases hShell with
    ⟨_hFC1, hPre_K, hInj_K, hCarr_K, hBdryCarr_K, hf_minus_bdry, _hf_minus_sub,
     hf_minus_img, ⟨A_mK, hAmK⟩⟩
  let extZero : (Fin K.n → ℝ) →ₗ[ℝ] (Fin (K.n + 1) → ℝ) :=
    { toFun := fun z => Fin.snoc z (0 : ℝ)
      map_add' := fun x y => by
        ext j
        refine Fin.lastCases ?_ (fun v => ?_) j <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
      map_smul' := fun r x => by
        ext j
        refine Fin.lastCases ?_ (fun v => ?_) j <;> simp [Fin.snoc_last, Fin.snoc_castSucc] }
  have hext_last : ∀ z : Fin K.n → ℝ, extZero z v_last = 0 := by
    intro z
    simp [extZero, v_last, Fin.snoc_last]
  have hext_cast : ∀ (z : Fin K.n → ℝ) (v : Fin K.n), extZero z (Fin.castSucc v) = z v := by
    intro z v
    simp [extZero, Fin.snoc_castSucc]
  have hSigma_last : ∀ z : Fin K.n → ℝ,
      σ_step z v_last = 3 * min (z a) (min (z b) (z c)) := by
    intro z
    simp [σ_step, v_last, fc1spgSigmaStep, Fin.snoc_last]
  have hSigma_cast : ∀ (z : Fin K.n → ℝ) (v : Fin K.n),
      σ_step z (Fin.castSucc v) =
        if v = a ∨ v = b ∨ v = c then z v - min (z a) (min (z b) (z c)) else z v := by
    intro z v
    simp [σ_step, fc1spgSigmaStep, Fin.snoc_castSucc]
  have hSumSingle : ∀ (w : Fin (K.n + 1) → ℝ) (u : Fin K.n),
      (∑ v : Fin K.n, w (Fin.castSucc v) • (Pi.single v (1 : ℝ) : Fin K.n → ℝ)) u =
        w (Fin.castSucc u) := by
    intro w u
    rw [Finset.sum_apply, Finset.sum_eq_single u]
    · simp [Pi.single_eq_same]
    · intro v _ hvu
      simp [Pi.single_eq_of_ne hvu.symm]
    · intro hu_not
      exact absurd (Finset.mem_univ u) hu_not
  have hTriSingle : ∀ u : Fin K.n,
      (Pi.single a (1 : ℝ) : Fin K.n → ℝ) u +
        (Pi.single b (1 : ℝ) : Fin K.n → ℝ) u +
        (Pi.single c (1 : ℝ) : Fin K.n → ℝ) u =
        if u = a ∨ u = b ∨ u = c then 1 else 0 := by
    intro u
    by_cases hua : u = a
    · rw [hua]
      simp [Pi.single_eq_same, Pi.single_eq_of_ne hab, Pi.single_eq_of_ne hca.symm]
    · by_cases hub : u = b
      · rw [hub]
        simp [Pi.single_eq_of_ne hab.symm, Pi.single_eq_same, Pi.single_eq_of_ne hbc]
      · by_cases huc : u = c
        · rw [huc]
          simp [Pi.single_eq_of_ne hca, Pi.single_eq_of_ne hbc.symm, Pi.single_eq_same]
        · simp [hua, hub, huc, Pi.single_eq_of_ne]
  have hPi_apply : ∀ (w : Fin (K.n + 1) → ℝ) (u : Fin K.n),
      π_step w u = w (Fin.castSucc u) +
        (if u = a ∨ u = b ∨ u = c then (1 / 3 : ℝ) * w v_last else 0) := by
    intro w u
    change (((∑ v : Fin K.n, w (Fin.castSucc v) • (Pi.single v (1 : ℝ) : Fin K.n → ℝ)) +
      w v_last • ((1 / 3 : ℝ) •
        (Pi.single a (1 : ℝ) + Pi.single b (1 : ℝ) + Pi.single c (1 : ℝ) :
          Fin K.n → ℝ))) : Fin K.n → ℝ) u = _
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hSumSingle w u, hTriSingle u]
    split_ifs <;> ring
  have hPi_ext : ∀ z : Fin K.n → ℝ, π_step (extZero z) = z := by
    intro z
    ext u
    rw [hPi_apply, hext_cast, hext_last]
    split_ifs <;> ring
  have hComp_ext : ∀ z : Fin K.n → ℝ, (ι_K.comp π_step) (extZero z) = ι_K z := by
    intro z
    rw [LinearMap.comp_apply, hPi_ext]
  have hPi_vert : ∀ v : Fin K.n,
      π_step (Pi.single (Fin.castSucc v) 1) = Pi.single v 1 := by
    intro v
    have hSingleEq : (Pi.single (Fin.castSucc v) (1 : ℝ) : Fin (K.n + 1) → ℝ) =
        extZero (Pi.single v (1 : ℝ)) := by
      ext j
      refine Fin.lastCases ?_ (fun u => ?_) j
      · change (Pi.single (Fin.castSucc v) (1 : ℝ) : Fin (K.n + 1) → ℝ) v_last =
            extZero (Pi.single v (1 : ℝ)) v_last
        rw [hext_last, Pi.single_eq_of_ne (Fin.castSucc_ne_last v).symm]
      · rw [hext_cast]
        by_cases huv : u = v
        · rw [huv, Pi.single_eq_same, Pi.single_eq_same]
        · have hcs : Fin.castSucc u ≠ Fin.castSucc v := fun h => huv (Fin.castSucc_inj.mp h)
          rw [Pi.single_eq_of_ne hcs, Pi.single_eq_of_ne huv]
    rw [hSingleEq, hPi_ext]
  have hPi_last : π_step (Pi.single v_last 1) =
      (1 / 3 : ℝ) • (Pi.single a 1 + Pi.single b 1 + Pi.single c 1) := by
    change (∑ v : Fin K.n,
        ((Pi.single v_last (1 : ℝ) : Fin (K.n + 1) → ℝ) (Fin.castSucc v)) •
          (Pi.single v (1 : ℝ) : Fin K.n → ℝ)) +
      ((Pi.single v_last (1 : ℝ) : Fin (K.n + 1) → ℝ) v_last) •
        ((1 / 3 : ℝ) •
          (Pi.single a (1 : ℝ) + Pi.single b (1 : ℝ) + Pi.single c (1 : ℝ) : Fin K.n → ℝ)) = _
    have hSumZero : (∑ v : Fin K.n,
        ((Pi.single v_last (1 : ℝ) : Fin (K.n + 1) → ℝ) (Fin.castSucc v)) •
          (Pi.single v (1 : ℝ) : Fin K.n → ℝ)) = 0 := by
      refine Finset.sum_eq_zero (fun v _ => ?_)
      rw [Pi.single_eq_of_ne (Fin.castSucc_ne_last v), zero_smul]
    rw [hSumZero, zero_add, Pi.single_eq_same, one_smul]
  have hPiSig : ∀ z : Fin K.n → ℝ, π_step (σ_step z) = z := by
    intro z
    ext u
    rw [hPi_apply, hSigma_cast, hSigma_last]
    split_ifs <;> ring
  have hIteSplit : ∀ (r : ℝ) (u : Fin K.n),
      (if u = a ∨ u = b ∨ u = c then r else 0) =
        (if u = a then r else 0) + (if u = b then r else 0) + (if u = c then r else 0) := by
    intro r u
    by_cases hua : u = a
    · rw [hua]; simp [hab, hca.symm]
    · by_cases hub : u = b
      · rw [hub]; simp [hab.symm, hbc]
      · by_cases huc : u = c
        · rw [huc]; simp [hca, hbc.symm]
        · simp [hua, hub, huc]
  have hSum_pi : ∀ w : Fin (K.n + 1) → ℝ,
      (∑ u : Fin K.n, π_step w u) = ∑ j : Fin (K.n + 1), w j := by
    intro w
    have h1 : (∑ u : Fin K.n, π_step w u) =
        (∑ u : Fin K.n, w (Fin.castSucc u)) +
        (((∑ u : Fin K.n, if u = a then (1 / 3 : ℝ) * w v_last else 0) +
          (∑ u : Fin K.n, if u = b then (1 / 3 : ℝ) * w v_last else 0)) +
          (∑ u : Fin K.n, if u = c then (1 / 3 : ℝ) * w v_last else 0)) := by
      simp_rw [hPi_apply w, hIteSplit ((1 / 3 : ℝ) * w v_last)]
      simp only [Finset.sum_add_distrib]
    rw [h1]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Fin.sum_univ_castSucc]
    dsimp only [v_last]
    ring
  have hSum_sigma : ∀ z : Fin K.n → ℝ,
      (∑ j : Fin (K.n + 1), σ_step z j) = ∑ u : Fin K.n, z u := by
    intro z
    rw [← hSum_pi (σ_step z), hPiSig z]
  have hPi_nn : ∀ w : Fin (K.n + 1) → ℝ,
      (∀ j : Fin (K.n + 1), 0 ≤ w j) → ∀ u : Fin K.n, 0 ≤ π_step w u := by
    intro w hw u
    rw [hPi_apply]
    have h1 := hw (Fin.castSucc u)
    have h2 := hw v_last
    split_ifs <;> linarith
  have hSigma_nn : ∀ z : Fin K.n → ℝ,
      (∀ u : Fin K.n, 0 ≤ z u) → ∀ j : Fin (K.n + 1), 0 ≤ σ_step z j := by
    intro z hz j
    have hm_nn : 0 ≤ min (z a) (min (z b) (z c)) :=
      le_min (hz a) (le_min (hz b) (hz c))
    have hma : min (z a) (min (z b) (z c)) ≤ z a := min_le_left _ _
    have hmb : min (z a) (min (z b) (z c)) ≤ z b :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    have hmc : min (z a) (min (z b) (z c)) ≤ z c :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    refine Fin.lastCases ?_ (fun v => ?_) j
    · change 0 ≤ σ_step z v_last
      rw [hSigma_last]
      linarith
    · rw [hSigma_cast]
      by_cases hv : v = a ∨ v = b ∨ v = c
      · simp only [hv, ↓reduceIte]
        rcases hv with hva | hvb | hvc
        · rw [hva]; linarith
        · rw [hvb]; linarith
        · rw [hvc]; linarith
      · simp only [hv, ↓reduceIte]
        exact hz v
  have hCont_pi : Continuous π_step := by
    refine continuous_pi (fun u => ?_)
    have hEq_u : (fun w : Fin (K.n + 1) → ℝ => π_step w u) =
        (fun w => w (Fin.castSucc u) +
          (if u = a ∨ u = b ∨ u = c then (1 / 3 : ℝ) * w v_last else 0)) := by
      funext w
      exact hPi_apply w u
    rw [hEq_u]
    by_cases hu : u = a ∨ u = b ∨ u = c
    · simp only [hu, ↓reduceIte]
      exact (continuous_apply (Fin.castSucc u)).add (continuous_const.mul (continuous_apply v_last))
    · simp only [hu, ↓reduceIte, add_zero]
      exact continuous_apply (Fin.castSucc u)
  have hCont_sig : Continuous σ_step := by
    have hCont_m : Continuous (fun z : Fin K.n → ℝ => min (z a) (min (z b) (z c))) :=
      (continuous_apply a).min ((continuous_apply b).min (continuous_apply c))
    refine continuous_pi (fun j => ?_)
    refine Fin.lastCases ?_ (fun v => ?_) j
    · have hEq_l : (fun z : Fin K.n → ℝ => σ_step z (Fin.last K.n)) =
          (fun z => 3 * min (z a) (min (z b) (z c))) := by
        funext z
        exact hSigma_last z
      rw [hEq_l]
      exact continuous_const.mul hCont_m
    · have hEq_c : (fun z : Fin K.n → ℝ => σ_step z (Fin.castSucc v)) =
          (fun z => if v = a ∨ v = b ∨ v = c then z v - min (z a) (min (z b) (z c)) else z v) := by
        funext z
        exact hSigma_cast z v
      rw [hEq_c]
      by_cases hv : v = a ∨ v = b ∨ v = c
      · simp only [hv, ↓reduceIte]
        exact (continuous_apply v).sub hCont_m
      · simp only [hv, ↓reduceIte]
        exact continuous_apply v
  have hExtMaps : ∀ (s : Finset (Fin K.n)) (z : Fin K.n → ℝ),
      z ∈ zhSimplexCarrier K.n s →
      extZero z ∈ zhSimplexCarrier (K.n + 1) (s.image Fin.castSucc) := by
    intro s z ⟨hz_nn, hz_sum, hz_supp⟩
    refine ⟨?_, ?_, ?_⟩
    · intro j
      refine Fin.lastCases ?_ (fun v => ?_) j
      · change 0 ≤ extZero z v_last
        rw [hext_last]
      · rw [hext_cast]
        exact hz_nn v
    · rw [Fin.sum_univ_castSucc]
      change (∑ v : Fin K.n, extZero z (Fin.castSucc v)) + extZero z v_last = 1
      simp only [hext_cast, hext_last, hz_sum, add_zero]
    · intro j
      refine Fin.lastCases ?_ (fun v => ?_) j <;> intro hj_not
      · exact hext_last z
      · rw [hext_cast]
        exact hz_supp v (fun hv => hj_not (Finset.mem_image_of_mem Fin.castSucc hv))
  have hPiCastMaps : ∀ (s : Finset (Fin K.n)) (w : Fin (K.n + 1) → ℝ),
      w ∈ zhSimplexCarrier (K.n + 1) (s.image Fin.castSucc) →
      π_step w ∈ zhSimplexCarrier K.n s ∧ extZero (π_step w) = w := by
    intro s w ⟨hw_nn, hw_sum, hw_supp⟩
    have hw_last : w v_last = 0 := by
      refine hw_supp v_last ?_
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨u, _, hu_eq⟩
      exact Fin.castSucc_ne_last u hu_eq
    have hPi_w : ∀ u : Fin K.n, π_step w u = w (Fin.castSucc u) := by
      intro u
      rw [hPi_apply, hw_last]
      split_ifs <;> ring
    refine ⟨⟨hPi_nn w hw_nn, ?_, ?_⟩, ?_⟩
    · rw [hSum_pi, hw_sum]
    · intro u hu_not
      rw [hPi_w u]
      refine hw_supp (Fin.castSucc u) ?_
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨v, hv_s, hv_eq⟩
      exact hu_not (Fin.castSucc_inj.mp hv_eq ▸ hv_s)
    · ext j
      refine Fin.lastCases ?_ (fun u => ?_) j
      · change extZero (π_step w) v_last = w v_last
        rw [hext_last, hw_last]
      · rw [hext_cast, hPi_w u]
  have hExtSimp : ∀ s : Finset (Fin K.n),
      extZero '' zhSimplexCarrier K.n s = zhSimplexCarrier (K.n + 1) (s.image Fin.castSucc) := by
    intro s
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hExtMaps s z hz
    · intro hw
      obtain ⟨hpi_mem, hext_eq⟩ := hPiCastMaps s w hw
      exact ⟨π_step w, hpi_mem, hext_eq⟩
  have hPiSimpSub : ∀ s : Finset (Fin K.n),
      π_step '' zhSimplexCarrier (K.n + 1) (s.image Fin.castSucc) ⊆ zhSimplexCarrier K.n s := by
    rintro s _ ⟨w, hw, rfl⟩
    exact (hPiCastMaps s w hw).1
  have hMasterA : ∀ s : Finset (Fin K.n),
      ¬ (({a, b, c} : Finset (Fin K.n)) ⊆ s) →
      (∀ z ∈ zhSimplexCarrier K.n s, σ_step z = extZero z) ∧
      σ_step '' zhSimplexCarrier K.n s = zhSimplexCarrier (K.n + 1) (s.image Fin.castSucc) ∧
      (∀ w ∈ zhSimplexCarrier (K.n + 1) (s.image Fin.castSucc), σ_step (π_step w) = w) := by
    intro s hnot_sub
    obtain ⟨x₀, hx₀_abc, hx₀_not_s⟩ := Finset.not_subset.mp hnot_sub
    have hx₀_or : x₀ = a ∨ x₀ = b ∨ x₀ = c := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hx₀_abc
    have hEqExt : ∀ z ∈ zhSimplexCarrier K.n s, σ_step z = extZero z := by
      intro z ⟨hz_nn, _, hz_supp⟩
      have hzx₀ : z x₀ = 0 := hz_supp x₀ hx₀_not_s
      have hm_nn : 0 ≤ min (z a) (min (z b) (z c)) :=
        le_min (hz_nn a) (le_min (hz_nn b) (hz_nn c))
      have hm_le : min (z a) (min (z b) (z c)) ≤ 0 := by
        rcases hx₀_or with hx | hx | hx
        · rw [hx] at hzx₀
          linarith [min_le_left (z a) (min (z b) (z c))]
        · rw [hx] at hzx₀
          linarith [le_trans (min_le_right (z a) (min (z b) (z c))) (min_le_left (z b) (z c))]
        · rw [hx] at hzx₀
          linarith [le_trans (min_le_right (z a) (min (z b) (z c))) (min_le_right (z b) (z c))]
      have hm_zero : min (z a) (min (z b) (z c)) = 0 := le_antisymm hm_le hm_nn
      ext j
      refine Fin.lastCases ?_ (fun v => ?_) j
      · change σ_step z v_last = extZero z v_last
        rw [hSigma_last, hext_last, hm_zero, mul_zero]
      · rw [hSigma_cast, hext_cast, hm_zero]
        split_ifs <;> ring
    refine ⟨hEqExt, ?_, ?_⟩
    · rw [← hExtSimp s]
      ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, hz, (hEqExt z hz).symm⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, hz, hEqExt z hz⟩
    · intro w hw
      obtain ⟨hpi_mem, hext_eq⟩ := hPiCastMaps s w hw
      rw [hEqExt (π_step w) hpi_mem, hext_eq]
  have habc_card : ({a, b, c} : Finset (Fin K.n)).card = 3 := by
    have ha_not : a ∉ ({b, c} : Finset (Fin K.n)) := by
      simp [hab, hca.symm]
    have hb_not : b ∉ ({c} : Finset (Fin K.n)) := by
      simp [hbc]
    rw [Finset.card_insert_of_notMem ha_not, Finset.card_insert_of_notMem hb_not,
      Finset.card_singleton]
  have hUntouchedTri : ∀ f : Finset (Fin K.n), f.card = 3 → f ≠ {a, b, c} →
      σ_step '' zhSimplexCarrier K.n f = zhSimplexCarrier (K.n + 1) (f.image Fin.castSucc) ∧
      ∀ w ∈ zhSimplexCarrier (K.n + 1) (f.image Fin.castSucc), σ_step (π_step w) = w := by
    intro f hf_card hf_ne
    have hnot_sub : ¬ (({a, b, c} : Finset (Fin K.n)) ⊆ f) := by
      intro hsub
      have hEq : ({a, b, c} : Finset (Fin K.n)) = f :=
        Finset.eq_of_subset_of_card_le hsub (by rw [hf_card, habc_card])
      exact hf_ne hEq.symm
    exact (hMasterA f hnot_sub).2
  have hSubstEqCast : ∀ (target y u : Fin K.n),
      fc1spgSubstVert target y = Fin.castSucc u ↔ (y ≠ target ∧ y = u) := by
    intro target y u
    unfold fc1spgSubstVert
    by_cases hyt : y = target
    · simp [hyt, (Fin.castSucc_ne_last u).symm]
    · simp [hyt, Fin.castSucc_inj]
  have hSubPiMaps : ∀ (s : Finset (Fin K.n)) (x : Fin K.n),
      ({a, b, c} : Finset (Fin K.n)) ⊆ s →
      π_step '' zhSimplexCarrier (K.n + 1) (s.image (fc1spgSubstVert x)) ⊆
        zhSimplexCarrier K.n s := by
    rintro s x habc_s _ ⟨w, ⟨hw_nn, hw_sum, hw_supp⟩, rfl⟩
    refine ⟨hPi_nn w hw_nn, by rw [hSum_pi, hw_sum], ?_⟩
    intro u hu_not_s
    have hu_not_abc : ¬ (u = a ∨ u = b ∨ u = c) := by
      intro hor
      rcases hor with hu | hu | hu
      · rw [hu] at hu_not_s; exact hu_not_s (habc_s (by simp))
      · rw [hu] at hu_not_s; exact hu_not_s (habc_s (by simp))
      · rw [hu] at hu_not_s; exact hu_not_s (habc_s (by simp))
    have hcs_not : Fin.castSucc u ∉ s.image (fc1spgSubstVert x) := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨y, hy_s, hy_eq⟩
      have hyu : y = u := ((hSubstEqCast x y u).mp hy_eq).2
      exact hu_not_s (hyu ▸ hy_s)
    rw [hPi_apply, hw_supp (Fin.castSucc u) hcs_not]
    simp only [hu_not_abc, ↓reduceIte, add_zero]
  have hSubLeftInv : ∀ (s : Finset (Fin K.n)) (x : Fin K.n),
      (x = a ∨ x = b ∨ x = c) →
      ∀ w ∈ zhSimplexCarrier (K.n + 1) (s.image (fc1spgSubstVert x)),
        σ_step (π_step w) = w := by
    intro s x hx_abc w ⟨hw_nn, _, hw_supp⟩
    have hx_not : Fin.castSucc x ∉ s.image (fc1spgSubstVert x) := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨y, _, hy_eq⟩
      obtain ⟨h1, h2⟩ := (hSubstEqCast x y x).mp hy_eq
      exact h1 h2
    have hwx : w (Fin.castSucc x) = 0 := hw_supp (Fin.castSucc x) hx_not
    have hpi_a : (1 / 3 : ℝ) * w v_last ≤ π_step w a := by
      rw [hPi_apply]
      simp only [true_or, ↓reduceIte]
      linarith [hw_nn (Fin.castSucc a)]
    have hpi_b : (1 / 3 : ℝ) * w v_last ≤ π_step w b := by
      rw [hPi_apply]
      simp only [true_or, or_true, ↓reduceIte]
      linarith [hw_nn (Fin.castSucc b)]
    have hpi_c : (1 / 3 : ℝ) * w v_last ≤ π_step w c := by
      rw [hPi_apply]
      simp only [or_true, ↓reduceIte]
      linarith [hw_nn (Fin.castSucc c)]
    have hm_lo : (1 / 3 : ℝ) * w v_last ≤
        min (π_step w a) (min (π_step w b) (π_step w c)) :=
      le_min hpi_a (le_min hpi_b hpi_c)
    have hpi_x : π_step w x = (1 / 3 : ℝ) * w v_last := by
      rw [hPi_apply, hwx]
      simp only [hx_abc, ↓reduceIte, zero_add]
    have hm_hi : min (π_step w a) (min (π_step w b) (π_step w c)) ≤
        (1 / 3 : ℝ) * w v_last := by
      rw [← hpi_x]
      rcases hx_abc with hx | hx | hx
      · rw [hx]; exact min_le_left _ _
      · rw [hx]; exact le_trans (min_le_right _ _) (min_le_left _ _)
      · rw [hx]; exact le_trans (min_le_right _ _) (min_le_right _ _)
    have hm_eq : min (π_step w a) (min (π_step w b) (π_step w c)) =
        (1 / 3 : ℝ) * w v_last :=
      le_antisymm hm_hi hm_lo
    ext j
    refine Fin.lastCases ?_ (fun v => ?_) j
    · change σ_step (π_step w) v_last = w v_last
      rw [hSigma_last, hm_eq]
      ring
    · rw [hSigma_cast, hm_eq, hPi_apply]
      split_ifs <;> ring
  have hSubSigmaMem : ∀ (s : Finset (Fin K.n)) (x : Fin K.n) (z : Fin K.n → ℝ),
      ({a, b, c} : Finset (Fin K.n)) ⊆ s →
      (x = a ∨ x = b ∨ x = c) →
      z ∈ zhSimplexCarrier K.n s →
      min (z a) (min (z b) (z c)) = z x →
      σ_step z ∈ zhSimplexCarrier (K.n + 1) (s.image (fc1spgSubstVert x)) := by
    intro s x z habc_s hx_abc ⟨hz_nn, hz_sum, hz_supp⟩ hm_eq
    refine ⟨hSigma_nn z hz_nn, by rw [hSum_sigma, hz_sum], ?_⟩
    intro j
    refine Fin.lastCases ?_ (fun v => ?_) j <;> intro hj_not
    · exfalso
      have hx_s : x ∈ s := by
        rcases hx_abc with hx | hx | hx
        · rw [hx]; exact habc_s (by simp)
        · rw [hx]; exact habc_s (by simp)
        · rw [hx]; exact habc_s (by simp)
      have hv_in : Fin.last K.n ∈ s.image (fc1spgSubstVert x) := by
        refine Finset.mem_image.mpr ⟨x, hx_s, ?_⟩
        simp [fc1spgSubstVert]
      exact hj_not hv_in
    · rw [hSigma_cast, hm_eq]
      by_cases hvx : v = x
      · rw [hvx]
        simp only [hx_abc, ↓reduceIte, sub_self]
      · have hv_not_s : v ∉ s := by
          intro hv_s
          refine hj_not (Finset.mem_image.mpr ⟨v, hv_s, ?_⟩)
          simp [fc1spgSubstVert, hvx]
        have hv_not_abc : ¬ (v = a ∨ v = b ∨ v = c) := by
          intro hor
          rcases hor with hv | hv | hv
          · rw [hv] at hv_not_s; exact hv_not_s (habc_s (by simp))
          · rw [hv] at hv_not_s; exact hv_not_s (habc_s (by simp))
          · rw [hv] at hv_not_s; exact hv_not_s (habc_s (by simp))
        simp only [hv_not_abc, ↓reduceIte]
        exact hz_supp v hv_not_s
  have hSubSigmaImg : ∀ s : Finset (Fin K.n),
      ({a, b, c} : Finset (Fin K.n)) ⊆ s →
      σ_step '' zhSimplexCarrier K.n s =
        zhSimplexCarrier (K.n + 1) (s.image (fc1spgSubstVert a)) ∪
        zhSimplexCarrier (K.n + 1) (s.image (fc1spgSubstVert b)) ∪
        zhSimplexCarrier (K.n + 1) (s.image (fc1spgSubstVert c)) := by
    intro s habc_s
    ext w
    simp only [Set.mem_union]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rcases min_choice (z a) (min (z b) (z c)) with hma | hmbc
      · exact Or.inl (Or.inl (hSubSigmaMem s a z habc_s (Or.inl rfl) hz hma))
      · rcases min_choice (z b) (z c) with hmb | hmc
        · exact Or.inl (Or.inr (hSubSigmaMem s b z habc_s (Or.inr (Or.inl rfl)) hz (hmbc.trans hmb)))
        · exact Or.inr (hSubSigmaMem s c z habc_s (Or.inr (Or.inr rfl)) hz (hmbc.trans hmc))
    · rintro ((hw_a | hw_b) | hw_c)
      · exact ⟨π_step w, hSubPiMaps s a habc_s (Set.mem_image_of_mem π_step hw_a),
          hSubLeftInv s a (Or.inl rfl) w hw_a⟩
      · exact ⟨π_step w, hSubPiMaps s b habc_s (Set.mem_image_of_mem π_step hw_b),
          hSubLeftInv s b (Or.inr (Or.inl rfl)) w hw_b⟩
      · exact ⟨π_step w, hSubPiMaps s c habc_s (Set.mem_image_of_mem π_step hw_c),
          hSubLeftInv s c (Or.inr (Or.inr rfl)) w hw_c⟩
  have hf1_eq : ({a, b, c} : Finset (Fin K.n)).image (fc1spgSubstVert c) = f₁ := by
    ext j
    simp only [f₁, v_last, fc1spgSubstVert, Finset.image_insert, Finset.image_singleton,
      hca.symm, hbc, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hf2_eq : ({a, b, c} : Finset (Fin K.n)).image (fc1spgSubstVert a) = f₂ := by
    ext j
    simp only [f₂, v_last, fc1spgSubstVert, Finset.image_insert, Finset.image_singleton,
      hab.symm, hca, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
  have hf3_eq : ({a, b, c} : Finset (Fin K.n)).image (fc1spgSubstVert b) = f₃ := by
    ext j
    simp only [f₃, v_last, fc1spgSubstVert, Finset.image_insert, Finset.image_singleton,
      hab, hbc.symm, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hSubTri_img : σ_step '' zhSimplexCarrier K.n {a, b, c} =
      zhSimplexCarrier (K.n + 1) f₁ ∪ zhSimplexCarrier (K.n + 1) f₂ ∪
        zhSimplexCarrier (K.n + 1) f₃ := by
    rw [hSubSigmaImg {a, b, c} Finset.Subset.rfl, hf2_eq, hf3_eq, hf1_eq]
    ext w
    simp only [Set.mem_union]
    tauto
  have hSubTri_inv : ∀ w ∈ zhSimplexCarrier (K.n + 1) f₁ ∪ zhSimplexCarrier (K.n + 1) f₂ ∪
      zhSimplexCarrier (K.n + 1) f₃, σ_step (π_step w) = w := by
    intro w hw
    simp only [Set.mem_union] at hw
    rcases hw with (hw1 | hw2) | hw3
    · rw [← hf1_eq] at hw1
      exact hSubLeftInv {a, b, c} c (Or.inr (Or.inr rfl)) w hw1
    · rw [← hf2_eq] at hw2
      exact hSubLeftInv {a, b, c} a (Or.inl rfl) w hw2
    · rw [← hf3_eq] at hw3
      exact hSubLeftInv {a, b, c} b (Or.inr (Or.inl rfl)) w hw3
  have hMapTetFinset : ∀ {m k : ℕ} (g : Fin m → Fin k)
      (t : Fin m × Fin m × Fin m × Fin m),
      zhTetFinset (zhRefMapTet4 g t) = (zhTetFinset t).image g := by
    intro m k g t
    simp only [zhTetFinset, zhRefMapTet4, Finset.image_insert, Finset.image_singleton]
  let tets_plus : List (Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1)) :=
    K.tets.flatMap (fun t =>
      if ({a, b, c} : Finset (Fin K.n)) ⊆ zhTetFinset t then
        [zhRefMapTet4 (fc1spgSubstVert a) t,
         zhRefMapTet4 (fc1spgSubstVert b) t,
         zhRefMapTet4 (fc1spgSubstVert c) t]
      else
        [zhRefMapTet4 Fin.castSucc t])
  let carr_plus : Set (Fin (K.n + 1) → ℝ) :=
    {w : Fin (K.n + 1) → ℝ | ∃ t_plus ∈ tets_plus,
      w ∈ zhSimplexCarrier (K.n + 1) (zhTetFinset t_plus)}
  let bdry_plus : Set (Fin (K.n + 1) → ℝ) :=
    {w : Fin (K.n + 1) → ℝ | ∃ f_plus : Finset (Fin (K.n + 1)),
      (fc1spgStellarTri K a b c).isBdryFace f_plus ∧ w ∈ zhSimplexCarrier (K.n + 1) f_plus}
  have hParentTet : ∀ t_plus ∈ tets_plus, ∃ t ∈ K.tets,
      ((({a, b, c} : Finset (Fin K.n)) ⊆ zhTetFinset t ∧ v_last ∈ zhTetFinset t_plus) ∨
       (¬ (({a, b, c} : Finset (Fin K.n)) ⊆ zhTetFinset t) ∧
        zhTetFinset t_plus = (zhTetFinset t).image Fin.castSucc)) ∧
      π_step '' zhSimplexCarrier (K.n + 1) (zhTetFinset t_plus) ⊆
        zhSimplexCarrier K.n (zhTetFinset t) := by
    intro t_plus ht_plus
    obtain ⟨t, ht, ht_em⟩ := List.mem_flatMap.mp ht_plus
    by_cases habc : ({a, b, c} : Finset (Fin K.n)) ⊆ zhTetFinset t
    · simp only [habc, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at ht_em
      rcases ht_em with rfl | rfl | rfl
      · refine ⟨t, ht, Or.inl ⟨habc, ?_⟩, ?_⟩
        · rw [hMapTetFinset]
          refine Finset.mem_image.mpr ⟨a, habc (by simp), ?_⟩
          simp [fc1spgSubstVert, v_last]
        · rw [hMapTetFinset]
          exact hSubPiMaps (zhTetFinset t) a habc
      · refine ⟨t, ht, Or.inl ⟨habc, ?_⟩, ?_⟩
        · rw [hMapTetFinset]
          refine Finset.mem_image.mpr ⟨b, habc (by simp), ?_⟩
          simp [fc1spgSubstVert, v_last]
        · rw [hMapTetFinset]
          exact hSubPiMaps (zhTetFinset t) b habc
      · refine ⟨t, ht, Or.inl ⟨habc, ?_⟩, ?_⟩
        · rw [hMapTetFinset]
          refine Finset.mem_image.mpr ⟨c, habc (by simp), ?_⟩
          simp [fc1spgSubstVert, v_last]
        · rw [hMapTetFinset]
          exact hSubPiMaps (zhTetFinset t) c habc
    · simp only [habc, ↓reduceIte, List.mem_singleton] at ht_em
      rw [ht_em]
      refine ⟨t, ht, Or.inr ⟨habc, hMapTetFinset Fin.castSucc t⟩, ?_⟩
      rw [hMapTetFinset]
      exact hPiSimpSub (zhTetFinset t)
  have hMaps_pi : Set.MapsTo π_step carr_plus K.carrier := by
    rintro w ⟨t_plus, ht_plus, hw_tet⟩
    obtain ⟨t, ht, _, hsub⟩ := hParentTet t_plus ht_plus
    exact ⟨t, ht, hsub (Set.mem_image_of_mem π_step hw_tet)⟩
  have hMaps_sig : Set.MapsTo σ_step K.carrier carr_plus := by
    intro z ⟨t, ht, hz_tet⟩
    by_cases habc : ({a, b, c} : Finset (Fin K.n)) ⊆ zhTetFinset t
    · have hmem : σ_step z ∈ σ_step '' zhSimplexCarrier K.n (zhTetFinset t) :=
        Set.mem_image_of_mem σ_step hz_tet
      rw [hSubSigmaImg (zhTetFinset t) habc] at hmem
      simp only [Set.mem_union] at hmem
      rcases hmem with (hmem_a | hmem_b) | hmem_c
      · refine ⟨zhRefMapTet4 (fc1spgSubstVert a) t, ?_, ?_⟩
        · refine List.mem_flatMap.mpr ⟨t, ht, ?_⟩
          simp [habc]
        · rwa [hMapTetFinset]
      · refine ⟨zhRefMapTet4 (fc1spgSubstVert b) t, ?_, ?_⟩
        · refine List.mem_flatMap.mpr ⟨t, ht, ?_⟩
          simp [habc]
        · rwa [hMapTetFinset]
      · refine ⟨zhRefMapTet4 (fc1spgSubstVert c) t, ?_, ?_⟩
        · refine List.mem_flatMap.mpr ⟨t, ht, ?_⟩
          simp [habc]
        · rwa [hMapTetFinset]
    · have hmem : σ_step z ∈ σ_step '' zhSimplexCarrier K.n (zhTetFinset t) :=
        Set.mem_image_of_mem σ_step hz_tet
      rw [(hMasterA (zhTetFinset t) habc).2.1] at hmem
      refine ⟨zhRefMapTet4 Fin.castSucc t, ?_, ?_⟩
      · refine List.mem_flatMap.mpr ⟨t, ht, ?_⟩
        simp [habc]
      · rwa [hMapTetFinset]
  have hSigPi_carr : ∀ w ∈ carr_plus, σ_step (π_step w) = w := by
    rintro w ⟨t_plus, ht_plus, hw_tet⟩
    obtain ⟨t, _, ht_em⟩ := List.mem_flatMap.mp ht_plus
    by_cases habc : ({a, b, c} : Finset (Fin K.n)) ⊆ zhTetFinset t
    · simp only [habc, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at ht_em
      rcases ht_em with rfl | rfl | rfl
      · rw [hMapTetFinset] at hw_tet
        exact hSubLeftInv (zhTetFinset t) a (Or.inl rfl) w hw_tet
      · rw [hMapTetFinset] at hw_tet
        exact hSubLeftInv (zhTetFinset t) b (Or.inr (Or.inl rfl)) w hw_tet
      · rw [hMapTetFinset] at hw_tet
        exact hSubLeftInv (zhTetFinset t) c (Or.inr (Or.inr rfl)) w hw_tet
    · simp only [habc, ↓reduceIte, List.mem_singleton] at ht_em
      rw [ht_em, hMapTetFinset] at hw_tet
      exact (hMasterA (zhTetFinset t) habc).2.2 w hw_tet
  have hCarr_eq_sig : carr_plus = σ_step '' K.carrier := by
    ext w
    constructor
    · intro hw
      exact ⟨π_step w, hMaps_pi hw, hSigPi_carr w hw⟩
    · rintro ⟨z, hz, rfl⟩
      exact hMaps_sig hz
  have hImg_pi : π_step '' carr_plus = K.carrier := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hMaps_pi hw
    · intro hz
      exact ⟨σ_step z, hMaps_sig hz, hPiSig z⟩
  have hPre_p : IsPreconnected carr_plus := by
    rw [hCarr_eq_sig]
    exact hPre_K.image σ_step hCont_sig.continuousOn
  have hInj_p : Set.InjOn (ι_K.comp π_step) carr_plus := by
    intro w₁ hw₁ w₂ hw₂ hEq
    have hEq_ι : ι_K (π_step w₁) = ι_K (π_step w₂) := hEq
    have hEq_pi : π_step w₁ = π_step w₂ :=
      hInj_K (hMaps_pi hw₁) (hMaps_pi hw₂) hEq_ι
    calc w₁ = σ_step (π_step w₁) := (hSigPi_carr w₁ hw₁).symm
      _ = σ_step (π_step w₂) := by rw [hEq_pi]
      _ = w₂ := hSigPi_carr w₂ hw₂
  have hCarr_p : (ι_K.comp π_step) '' carr_plus =
      W₁₁.carrier \ (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet (1 / 4)) := by
    rw [LinearMap.coe_comp, Set.image_comp, hImg_pi, hCarr_K]
  have hExtComp : (⇑(ι_K.comp π_step) ∘ ⇑extZero) = ⇑ι_K := by
    funext z
    exact hComp_ext z
  have hBdryExt : bdry_plus = extZero '' K.bdryCarrier := by
    ext w
    constructor
    · rintro ⟨f_plus, hf_plus, hw_f⟩
      obtain ⟨f, hf_bdry, rfl⟩ := (hBdryIff f_plus).mp hf_plus
      rw [← hExtSimp f] at hw_f
      rcases hw_f with ⟨z, hz_f, rfl⟩
      exact ⟨z, ⟨f, hf_bdry, hz_f⟩, rfl⟩
    · rintro ⟨z, ⟨f, hf_bdry, hz_f⟩, rfl⟩
      exact ⟨f.image Fin.castSucc, (hBdryIff _).mpr ⟨f, hf_bdry, rfl⟩, hExtMaps f z hz_f⟩
  have hBdryCarr_p : (ι_K.comp π_step) '' bdry_plus =
      zhStdTetEmbed W₁₁.n t₀ '' wtBdryHomTet (1 / 4) := by
    rw [hBdryExt, ← Set.image_comp, hExtComp, hBdryCarr_K]
  have hf_minus_bdry_p : (fc1spgStellarTri K a b c).isBdryFace (f_minus_K.image Fin.castSucc) :=
    (hBdryIff _).mpr ⟨f_minus_K, hf_minus_bdry, rfl⟩
  have hf_minus_sub_p :
      zhSimplexCarrier (K.n + 1) (f_minus_K.image Fin.castSucc) ⊆ bdry_plus := by
    intro w hw
    exact ⟨f_minus_K.image Fin.castSucc, hf_minus_bdry_p, hw⟩
  have hf_minus_img_p :
      (ι_K.comp π_step) '' zhSimplexCarrier (K.n + 1) (f_minus_K.image Fin.castSucc) =
        zhStdTetEmbed W₁₁.n t₀ '' convexHull ℝ
          {wtInnerTetVert 0, wtInnerTetVert 1, wtInnerTetVert 2} := by
    rw [← hExtSimp f_minus_K, ← Set.image_comp, hExtComp, hf_minus_img]
  have hAff_p : ∃ A_mK_plus : R3 →ᵃ[ℝ] (Fin (K.n + 1) → ℝ),
      ∀ u ∈ convexHull ℝ {wtInnerTetVert 0, wtInnerTetVert 1, wtInnerTetVert 2},
        A_mK_plus u ∈ zhSimplexCarrier (K.n + 1) (f_minus_K.image Fin.castSucc) ∧
        (ι_K.comp π_step) (A_mK_plus u) = zhStdTetEmbed W₁₁.n t₀ u := by
    refine ⟨extZero.toAffineMap.comp A_mK, ?_⟩
    intro u hu
    obtain ⟨hu_mem, hu_eq⟩ := hAmK u hu
    simp only [AffineMap.comp_apply, LinearMap.coe_toAffineMap]
    exact ⟨hExtMaps f_minus_K (A_mK u) hu_mem, (hComp_ext (A_mK u)).trans hu_eq⟩
  exact ⟨hPre_p, hInj_p, hCarr_p, hBdryCarr_p, hf_minus_bdry_p, hf_minus_sub_p,
    hf_minus_img_p, hAff_p, hCont_pi, hCont_sig, hPi_vert, hPi_last, hPiSig,
    hMaps_pi, hMaps_sig, hSigPi_carr, hParentTet, hUntouchedTri, hSubTri_img, hSubTri_inv⟩


theorem fc1spg_interior_face_stellar_shell : FC1SPGStellarShellSpec :=
by
  unfold FC1SPGStellarShellSpec
  intro W₁₁ t₀ K ι_K f_minus_K a b c hShell hab hbc hca hEx hNoBdry
    K_plus π_step σ_step v_last f₁ f₂ f₃
  have hFC1 : IsFC1CombMan3 K := hShell.1
  have hLinks_K := hFC1.2.2.2.2.2.2
  obtain ⟨hStarEx, hSubTetIff, hNeEmpty, hNodup_plus, hCard4, hVertCover,
      hFaceMult, hOrient, hBdryIff, hEdgePres⟩ :=
    fc1spg_star_facets_bdry_and_orient K a b c hFC1 hab hbc hca hEx hNoBdry
  obtain ⟨t₁, ht₁, t₂, ht₂, u₁, u₂, ht_ne, hu_ne, hu₁, hu₂, hSet₁, hSet₂, hStarIff⟩ := hStarEx
  obtain ⟨⟨hNodup5, hPerm_last⟩, hLk_untouched, hLk_apex, hLk_face, hBdryStar⟩ :=
    fc1spg_link_strata_and_bdry_star K a b c t₁ t₂ u₁ u₂ hFC1 hab hbc hca hNoBdry
      ht₁ ht₂ ht_ne hu_ne hu₁ hu₂ hSet₁ hSet₂ hStarIff hNodup_plus hBdryIff
  obtain ⟨hSurfRelabel, hBipSphere⟩ := fc1spg_surf2_perm_relabel_and_bipyramid
  have hInjCS : Function.Injective (Fin.castSucc : Fin K.n → Fin (K.n + 1)) :=
    Fin.castSucc_injective K.n
  have hLinks_plus : ∀ v_p : Fin (K.n + 1),
      let lkTris := (K_plus.tets.filter (fun t => decide (v_p ∈ zhTetFinset t))).map
        (fun t => zhTetFinset t \ {v_p})
      ((∀ f : Finset (Fin (K.n + 1)), K_plus.isBdryFace f → v_p ∉ f) →
        IsClosedCombSurf2 (K.n + 1) lkTris ∧
        IsSimpleGraphConn (surf2Verts (K.n + 1) lkTris) lkTris ∧
        ((surf2Verts (K.n + 1) lkTris).card : ℤ) - ((surf2Edges (K.n + 1) lkTris).card : ℤ) +
          (lkTris.length : ℤ) = 2) ∧
      ((∃ f : Finset (Fin (K.n + 1)), K_plus.isBdryFace f ∧ v_p ∈ f) →
        IsCombDisk2 (K.n + 1) lkTris ∧
        (∀ e : Finset (Fin (K.n + 1)),
          e ∈ surf2BdryEdges (K.n + 1) lkTris ↔
            (e.card = 2 ∧ v_p ∉ e ∧ K_plus.isBdryFace (insert v_p e))) ∧
        K_plus.closedStar v_p ∩ K_plus.bdryCarrier =
          {w : Fin (K.n + 1) → ℝ | ∃ f : Finset (Fin (K.n + 1)),
            K_plus.isBdryFace f ∧ v_p ∈ f ∧ w ∈ zhSimplexCarrier (K.n + 1) f}) := by
    intro v_p
    refine Fin.lastCases ?_ ?_ v_p
    · constructor
      · intro _
        exact hBipSphere (K.n + 1) (Fin.castSucc a) (Fin.castSucc b) (Fin.castSucc c)
          (Fin.castSucc u₁) (Fin.castSucc u₂) _ hNodup5 hPerm_last
      · rintro ⟨f_p, hf_p, hv_in⟩
        exfalso
        obtain ⟨f, _, rfl⟩ := (hBdryIff f_p).mp hf_p
        obtain ⟨w, _, hw_eq⟩ := Finset.mem_image.mp hv_in
        exact Fin.castSucc_ne_last w hw_eq
    · intro v
      let lkK_v := (K.tets.filter (fun t => decide (v ∈ zhTetFinset t))).map
        (fun t => zhTetFinset t \ {v})
      let lkKp_v := (K_plus.tets.filter (fun t => decide (Fin.castSucc v ∈ zhTetFinset t))).map
        (fun t => zhTetFinset t \ {Fin.castSucc v})
      let tris_v' := lkK_v.map (fun f => f.image Fin.castSucc)
      constructor
      · intro hNoBdry_vp
        have hNoBdry_v : ∀ f_b : Finset (Fin K.n), K.isBdryFace f_b → v ∉ f_b := by
          intro f_b hf_b hv_in
          have hf_p : K_plus.isBdryFace (f_b.image Fin.castSucc) :=
            (hBdryIff _).mpr ⟨f_b, hf_b, rfl⟩
          exact hNoBdry_vp _ hf_p (Finset.mem_image_of_mem Fin.castSucc hv_in)
        have hSph_K := (hLinks_K v).1 hNoBdry_v
        have hSph_v' :=
          (hSurfRelabel K.n (K.n + 1) Fin.castSucc lkK_v tris_v' hInjCS
            (List.Perm.refl _)).1 hSph_K
        have hv_last_not : v_last ∉ surf2Verts (K.n + 1) tris_v' := by
          intro hmem
          obtain ⟨_, ⟨g, hg_mem, hv_g⟩⟩ := Finset.mem_filter.mp hmem
          obtain ⟨f, _, rfl⟩ := List.mem_map.mp hg_mem
          obtain ⟨w, _, hw_eq⟩ := Finset.mem_image.mp hv_g
          exact Fin.castSucc_ne_last w hw_eq
        obtain ⟨hTriStel, hEdgeStel⟩ :=
          fc1spg_surf2_tri_and_edge_stellar (K.n + 1) tris_v' v_last
            hSph_v'.1 hSph_v'.2.1 hSph_v'.2.2 hv_last_not
        by_cases hva : v = a
        · obtain ⟨_, hEdgeMem, hPermLk⟩ :=
            hLk_face v b c (by rw [hva]) (hva ▸ hab) hbc (hva ▸ hca)
          exact hEdgeStel (Fin.castSucc b) (Fin.castSucc c) lkKp_v
            (fun h => hbc (hInjCS h)) hEdgeMem hPermLk
        · by_cases hvb : v = b
          · have hSet_bca : ({v, c, a} : Finset (Fin K.n)) = {a, b, c} := by
              rw [hvb]; ext w; simp; tauto
            obtain ⟨_, hEdgeMem, hPermLk⟩ :=
              hLk_face v c a hSet_bca (hvb ▸ hbc) hca (hvb ▸ hab)
            exact hEdgeStel (Fin.castSucc c) (Fin.castSucc a) lkKp_v
              (fun h => hca (hInjCS h)) hEdgeMem hPermLk
          · by_cases hvc : v = c
            · have hSet_cab : ({v, a, b} : Finset (Fin K.n)) = {a, b, c} := by
                rw [hvc]; ext w; simp; tauto
              obtain ⟨_, hEdgeMem, hPermLk⟩ :=
                hLk_face v a b hSet_cab (hvc ▸ hca) hab (hvc ▸ hbc)
              exact hEdgeStel (Fin.castSucc a) (Fin.castSucc b) lkKp_v
                (fun h => hab (hInjCS h)) hEdgeMem hPermLk
            · by_cases hvu : v = u₁ ∨ v = u₂
              · obtain ⟨_, hTriMem, hPermLk⟩ := hLk_apex v hvu
                exact hTriStel (Fin.castSucc a) (Fin.castSucc b) (Fin.castSucc c) lkKp_v
                  (fun h => hab (hInjCS h)) (fun h => hbc (hInjCS h)) (fun h => hca (hInjCS h))
                  hTriMem hPermLk
              · have hv_not5 : v ∉ ({a, b, c, u₁, u₂} : Finset (Fin K.n)) := by
                  simp [hva, hvb, hvc, not_or.mp hvu]
                have hEqLk : lkKp_v = tris_v' := hLk_untouched v hv_not5
                change IsClosedCombSurf2 (K.n + 1) lkKp_v ∧
                  IsSimpleGraphConn (surf2Verts (K.n + 1) lkKp_v) lkKp_v ∧
                  ((surf2Verts (K.n + 1) lkKp_v).card : ℤ) -
                    ((surf2Edges (K.n + 1) lkKp_v).card : ℤ) + (lkKp_v.length : ℤ) = 2
                rw [hEqLk]
                exact hSph_v'
      · rintro ⟨f_p, hf_p, hv_in_fp⟩
        obtain ⟨f_b, hf_b, rfl⟩ := (hBdryIff f_p).mp hf_p
        obtain ⟨v₀, hv₀_mem, hv₀_eq⟩ := Finset.mem_image.mp hv_in_fp
        have hv_in_fb : v ∈ f_b := hInjCS hv₀_eq ▸ hv₀_mem
        have hExBdry_v : ∃ f : Finset (Fin K.n), K.isBdryFace f ∧ v ∈ f :=
          ⟨f_b, hf_b, hv_in_fb⟩
        obtain ⟨hDisk_v, hBdryEdges_v, _⟩ := (hLinks_K v).2 hExBdry_v
        obtain ⟨hv_not5, hStarEq_vp⟩ := hBdryStar v hExBdry_v
        have hEqLk : lkKp_v = tris_v' := hLk_untouched v hv_not5
        obtain ⟨hDisk_vp, hBdryEdges_img⟩ :=
          (hSurfRelabel K.n (K.n + 1) Fin.castSucc lkK_v lkKp_v hInjCS
            (hEqLk ▸ List.Perm.refl _)).2 hDisk_v
        refine ⟨hDisk_vp, ?_, hStarEq_vp⟩
        intro e_p
        constructor
        · intro hep_mem
          change e_p ∈ surf2BdryEdges (K.n + 1) lkKp_v at hep_mem
          rw [hBdryEdges_img] at hep_mem
          obtain ⟨e, he_mem, rfl⟩ := Finset.mem_image.mp hep_mem
          obtain ⟨he_card, hv_not_e, hIns_K⟩ := (hBdryEdges_v e).mp he_mem
          refine ⟨(Finset.card_image_of_injective e hInjCS).trans he_card, ?_, ?_⟩
          · intro hv_img
            obtain ⟨w, hw_e, hw_eq⟩ := Finset.mem_image.mp hv_img
            exact hv_not_e (hInjCS hw_eq ▸ hw_e)
          · exact (hBdryIff _).mpr ⟨insert v e, hIns_K, by simp only [Finset.image_insert]; rfl⟩
        · rintro ⟨hep_card, hv_not_ep, hIns_Kp⟩
          obtain ⟨f, hf_bdry, hEq_f⟩ := (hBdryIff _).mp hIns_Kp
          have hv_in_img : Fin.castSucc v ∈ f.image Fin.castSucc := by
            rw [← hEq_f]
            exact Finset.mem_insert_self _ _
          obtain ⟨w, hw_f, hw_eq⟩ := Finset.mem_image.mp hv_in_img
          have hv_f : v ∈ f := hInjCS hw_eq ▸ hw_f
          let e : Finset (Fin K.n) := f.erase v
          have hIns_ve : insert v e = f := Finset.insert_erase hv_f
          have hv_not_e : v ∉ e := Finset.notMem_erase v f
          have hv_not_e_img : Fin.castSucc v ∉ e.image Fin.castSucc := by
            intro hmem
            obtain ⟨u, hu_e, hu_eq⟩ := Finset.mem_image.mp hmem
            exact hv_not_e (hInjCS hu_eq ▸ hu_e)
          have hIns_eq : insert (Fin.castSucc v) e_p =
              insert (Fin.castSucc v) (e.image Fin.castSucc) :=
            hEq_f.trans (by rw [← hIns_ve]; simp)
          have hep_eq : e_p = e.image Fin.castSucc := by
            calc e_p = (insert (Fin.castSucc v) e_p).erase (Fin.castSucc v) :=
                  (Finset.erase_insert hv_not_ep).symm
              _ = (insert (Fin.castSucc v) (e.image Fin.castSucc)).erase (Fin.castSucc v) := by
                  rw [hIns_eq]
              _ = e.image Fin.castSucc :=
                  Finset.erase_insert hv_not_e_img
          have he_card : e.card = 2 := by
            rw [← Finset.card_image_of_injective e hInjCS, ← hep_eq]
            exact hep_card
          have he_mem : e ∈ surf2BdryEdges K.n lkK_v :=
            (hBdryEdges_v e).mpr ⟨he_card, hv_not_e, hIns_ve.symm ▸ hf_bdry⟩
          change e_p ∈ surf2BdryEdges (K.n + 1) lkKp_v
          rw [hBdryEdges_img, hep_eq]
          exact Finset.mem_image_of_mem _ he_mem
  have hFC1_plus : IsFC1CombMan3 K_plus :=
    ⟨hNeEmpty, hNodup_plus, hCard4, hVertCover, hFaceMult, hOrient, hLinks_plus⟩
  obtain ⟨hPre_p, hInj_p, hCarr_p, hBdryCarr_p, hf_minus_bdry_p, hf_minus_sub_p,
      hf_minus_img_p, hAff_p, hCont_pi, hCont_sig, hPi_vert, hPi_last,
      hPiSig, hMaps_pi, hMaps_sig, hSigPi_carr, hParentTet,
      hUntouchedTri, hSubTri_img, hSubTri_inv⟩ :=
    fc1spg_pi_sigma_carrier_and_shell_geom W₁₁ t₀ K ι_K f_minus_K a b c
      hShell hab hbc hca hEx hNoBdry hBdryIff
  have hShell_plus :
      IsFC1iManifoldShell W₁₁ t₀ K_plus (ι_K.comp π_step) (f_minus_K.image Fin.castSucc) :=
    ⟨hFC1_plus, hPre_p, hInj_p, hCarr_p, hBdryCarr_p,
     hf_minus_bdry_p, hf_minus_sub_p, hf_minus_img_p, hAff_p⟩
  exact ⟨⟨t₁, ht₁, t₂, ht₂, u₁, u₂, ht_ne, hu_ne, hu₁, hu₂, hSet₁, hSet₂, hStarIff⟩,
    hSubTetIff, hShell_plus, hBdryIff, hEdgePres,
    hCont_pi, hCont_sig, hPi_vert, hPi_last, hPiSig,
    hMaps_pi, hMaps_sig, hSigPi_carr, hParentTet,
    hUntouchedTri, hSubTri_img, hSubTri_inv⟩


theorem fc1spg_eq_surf2_stellar_and_castsucc_spec : FC1SPGEqSurf2PatchSpec :=
by
  have hEraseNotMem : ∀ {α : Type} [DecidableEq α] (L : List α) (x : α),
      x ∉ L → L.erase x = L := by
    intro α _ L x hx
    induction L with
    | nil => rfl
    | cons hd tl ih =>
      have hne : hd ≠ x := fun h => hx (h ▸ List.mem_cons_self)
      have hx_tl : x ∉ tl := fun h => hx (List.mem_cons_of_mem hd h)
      simp [hne, ih hx_tl]
  have hEraseFilter : ∀ {α : Type} [DecidableEq α] (L : List α) (x : α) (p : α → Bool),
      (L.erase x).filter p = (L.filter p).erase x := by
    intro α _ L x p
    induction L with
    | nil => rfl
    | cons hd tl ih =>
      by_cases hdx : hd = x
      · subst hdx
        rw [List.erase_cons_head]
        cases hp : p hd
        · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte]
          symm
          refine hEraseNotMem _ _ ?_
          intro hmem
          have := (List.mem_filter.mp hmem).2
          rw [hp] at this
          contradiction
        · simp only [List.filter_cons, hp, ↓reduceIte, List.erase_cons_head]
      · have hbeq : (hd == x) = false := beq_false_of_ne hdx
        rw [List.erase_cons, hbeq]
        cases hp : p hd
        · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, ih]
        · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte,
            List.erase_cons, hbeq, ih]
  have hPiCore : ∀ (N : ℕ) (a b c : Fin N),
      a ≠ b → b ≠ c → c ≠ a →
      let π_step := fc1spgPiStep a b c
      let σ_step := fc1spgSigmaStep a b c
      Continuous π_step ∧ Continuous σ_step ∧
      (∀ (w : Fin (N + 1) → ℝ) (u : Fin N),
        π_step w u = w (Fin.castSucc u) +
          if u = a ∨ u = b ∨ u = c then (1 / 3 : ℝ) * w (Fin.last N) else 0) ∧
      (∀ w : Fin (N + 1) → ℝ, ∑ u : Fin N, π_step w u = ∑ i : Fin (N + 1), w i) ∧
      (∀ z : Fin N → ℝ, π_step (σ_step z) = z) := by
    intro N a b c hab hbc hca π_step σ_step
    have hContPi : Continuous π_step := π_step.continuous_of_finiteDimensional
    have hContSigma : Continuous σ_step := by
      have hContM : Continuous (fun z : Fin N → ℝ => min (z a) (min (z b) (z c))) :=
        (continuous_apply a).min ((continuous_apply b).min (continuous_apply c))
      refine continuous_pi (fun i => ?_)
      refine Fin.lastCases ?_ (fun v => ?_) i
      · have hEq : (fun z : Fin N → ℝ => σ_step z (Fin.last N)) =
            fun z => 3 * min (z a) (min (z b) (z c)) := by
          funext z; simp [σ_step, fc1spgSigmaStep]
        rw [hEq]
        exact continuous_const.mul hContM
      · by_cases hv : v = a ∨ v = b ∨ v = c
        · have hEq : (fun z : Fin N → ℝ => σ_step z (Fin.castSucc v)) =
              fun z => z v - min (z a) (min (z b) (z c)) := by
            funext z; simp [σ_step, fc1spgSigmaStep, hv]
          rw [hEq]
          exact (continuous_apply v).sub hContM
        · have hEq : (fun z : Fin N → ℝ => σ_step z (Fin.castSucc v)) = fun z => z v := by
            funext z; simp [σ_step, fc1spgSigmaStep, hv]
          rw [hEq]
          exact continuous_apply v
    have hEval : ∀ (w : Fin (N + 1) → ℝ) (u : Fin N),
        π_step w u = w (Fin.castSucc u) +
          if u = a ∨ u = b ∨ u = c then (1 / 3 : ℝ) * w (Fin.last N) else 0 := by
      intro w u
      dsimp only [π_step, fc1spgPiStep, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hFirst : (∑ v : Fin N, w (Fin.castSucc v) * (Pi.single v (1 : ℝ) : Fin N → ℝ) u) =
          w (Fin.castSucc u) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
        rw [Pi.single_eq_same, mul_one]
        have hZero : ∑ v ∈ Finset.univ.erase u,
            w (Fin.castSucc v) * (Pi.single v (1 : ℝ) : Fin N → ℝ) u = 0 := by
          refine Finset.sum_eq_zero (fun v hv => ?_)
          have hne : v ≠ u := Finset.ne_of_mem_erase hv
          rw [Pi.single_eq_of_ne hne.symm, mul_zero]
        rw [hZero, add_zero]
      rw [hFirst]
      congr 1
      by_cases hu : u = a ∨ u = b ∨ u = c
      · simp only [hu, ↓reduceIte]
        rcases hu with rfl | rfl | rfl
        · rw [Pi.single_eq_same, Pi.single_eq_of_ne hab, Pi.single_eq_of_ne hca.symm]; ring
        · rw [Pi.single_eq_of_ne hab.symm, Pi.single_eq_same, Pi.single_eq_of_ne hbc]; ring
        · rw [Pi.single_eq_of_ne hca, Pi.single_eq_of_ne hbc.symm, Pi.single_eq_same]; ring
      · simp only [hu, ↓reduceIte]
        simp only [not_or] at hu
        rw [Pi.single_eq_of_ne hu.1, Pi.single_eq_of_ne hu.2.1, Pi.single_eq_of_ne hu.2.2]
        ring
    have hSum : ∀ w : Fin (N + 1) → ℝ, ∑ u : Fin N, π_step w u = ∑ i : Fin (N + 1), w i := by
      intro w
      have hFilterABC : (Finset.univ.filter (fun u : Fin N => u = a ∨ u = b ∨ u = c)) = {a, b, c} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
      have hCardABC : ({a, b, c} : Finset (Fin N)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hab, hca.symm]),
            Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
      calc ∑ u : Fin N, π_step w u
          = ∑ u : Fin N, (w (Fin.castSucc u) +
              if u = a ∨ u = b ∨ u = c then (1 / 3 : ℝ) * w (Fin.last N) else 0) := by
            refine Finset.sum_congr rfl (fun u _ => hEval w u)
        _ = (∑ u : Fin N, w (Fin.castSucc u)) +
            ∑ u : Fin N, (if u = a ∨ u = b ∨ u = c then (1 / 3 : ℝ) * w (Fin.last N) else 0) :=
            Finset.sum_add_distrib
        _ = (∑ u : Fin N, w (Fin.castSucc u)) + w (Fin.last N) := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
                hFilterABC, hCardABC, nsmul_eq_mul]
            ring
        _ = ∑ i : Fin (N + 1), w i := (Fin.sum_univ_castSucc w).symm
    have hLeft : ∀ z : Fin N → ℝ, π_step (σ_step z) = z := by
      intro z
      funext u
      rw [hEval (σ_step z) u]
      dsimp only [σ_step, fc1spgSigmaStep]
      rw [Fin.snoc_castSucc, Fin.snoc_last]
      by_cases hu : u = a ∨ u = b ∨ u = c
      · simp only [hu, ↓reduceIte]; ring
      · simp only [hu, ↓reduceIte, add_zero]
    exact ⟨hContPi, hContSigma, hEval, hSum, hLeft⟩
  have hCarrier : ∀ (N : ℕ) (a b c : Fin N),
      a ≠ b → b ≠ c → c ≠ a →
      let π_step := fc1spgPiStep a b c
      let σ_step := fc1spgSigmaStep a b c
      let f₀ : Finset (Fin N) := {a, b, c}
      let v_last : Fin (N + 1) := Fin.last N
      let f₁ : Finset (Fin (N + 1)) := {v_last, Fin.castSucc a, Fin.castSucc b}
      let f₂ : Finset (Fin (N + 1)) := {v_last, Fin.castSucc b, Fin.castSucc c}
      let f₃ : Finset (Fin (N + 1)) := {v_last, Fin.castSucc c, Fin.castSucc a}
      Continuous π_step ∧ Continuous σ_step ∧
      (∀ z : Fin N → ℝ, π_step (σ_step z) = z) ∧
      (∀ (tris : List (Finset (Fin N))) (tris_plus : List (Finset (Fin (N + 1)))),
        f₀ ∉ tris →
        List.Perm tris_plus (tris.map (fun f => f.image Fin.castSucc)) →
        (∀ f ∈ tris, f.card = 3) →
        σ_step '' surf2Carrier N tris = surf2Carrier (N + 1) tris_plus ∧
        ∀ w ∈ surf2Carrier (N + 1) tris_plus,
          π_step w ∈ surf2Carrier N tris ∧ σ_step (π_step w) = w) ∧
      (∀ (tris : List (Finset (Fin N))) (tris_plus : List (Finset (Fin (N + 1)))),
        f₀ ∈ tris →
        tris.Nodup →
        List.Perm tris_plus
          (((tris.erase f₀).map (fun f => f.image Fin.castSucc)) ++ [f₁, f₂, f₃]) →
        (∀ f ∈ tris, f.card = 3) →
        σ_step '' surf2Carrier N tris = surf2Carrier (N + 1) tris_plus ∧
        ∀ w ∈ surf2Carrier (N + 1) tris_plus,
          π_step w ∈ surf2Carrier N tris ∧ σ_step (π_step w) = w) := by
    intro N a b c hab hbc hca
    dsimp only
    set π_step := fc1spgPiStep a b c
    set σ_step := fc1spgSigmaStep a b c
    set f₀ : Finset (Fin N) := {a, b, c}
    set v_last : Fin (N + 1) := Fin.last N
    set f₁ : Finset (Fin (N + 1)) := {v_last, Fin.castSucc a, Fin.castSucc b}
    set f₂ : Finset (Fin (N + 1)) := {v_last, Fin.castSucc b, Fin.castSucc c}
    set f₃ : Finset (Fin (N + 1)) := {v_last, Fin.castSucc c, Fin.castSucc a}
    obtain ⟨hContPi, hContSigma, hEval, hSum, hLeft⟩ := hPiCore N a b c hab hbc hca
    have hf₀_card : f₀.card = 3 := by
      dsimp only [f₀]
      rw [Finset.card_insert_of_notMem (by simp [hab, hca.symm]),
          Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
    have hUntouchedSimp : ∀ s : Finset (Fin N), ¬ (f₀ ⊆ s) →
        (∀ z ∈ simplexCarrier N s,
          σ_step z ∈ simplexCarrier (N + 1) (s.image Fin.castSucc)) ∧
        (∀ w ∈ simplexCarrier (N + 1) (s.image Fin.castSucc),
          π_step w ∈ simplexCarrier N s ∧ σ_step (π_step w) = w) := by
      intro s hns
      obtain ⟨x₀, hx₀_f, hx₀_ns⟩ := Finset.not_subset.mp hns
      have hx₀_or : x₀ = a ∨ x₀ = b ∨ x₀ = c := by
        simpa [f₀] using hx₀_f
      have hMinZero : ∀ z : Fin N → ℝ, (∀ u : Fin N, 0 ≤ z u) → z x₀ = 0 →
          min (z a) (min (z b) (z c)) = 0 := by
        intro z hnn hz0
        have hle0 : min (z a) (min (z b) (z c)) ≤ 0 := by
          rcases hx₀_or with rfl | rfl | rfl
          · exact le_trans (min_le_left _ _) (le_of_eq hz0)
          · exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (le_of_eq hz0))
          · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_of_eq hz0))
        exact le_antisymm hle0 (le_min (hnn a) (le_min (hnn b) (hnn c)))
      have hSnocZero : ∀ z : Fin N → ℝ, min (z a) (min (z b) (z c)) = 0 →
          σ_step z = Fin.snoc z 0 := by
        intro z hm0
        funext i
        refine Fin.lastCases ?_ (fun u => ?_) i
        · simp [σ_step, fc1spgSigmaStep, hm0]
        · simp [σ_step, fc1spgSigmaStep, hm0]
      refine ⟨?_, ?_⟩
      · intro z hz
        rcases hz with ⟨hnn, hsum1, hsupp⟩
        have hm0 : min (z a) (min (z b) (z c)) = 0 := hMinZero z hnn (hsupp x₀ hx₀_ns)
        rw [hSnocZero z hm0]
        refine ⟨?_, ?_, ?_⟩
        · intro i
          refine Fin.lastCases ?_ (fun u => ?_) i
          · simp
          · simpa using hnn u
        · rw [Fin.sum_univ_castSucc]
          simp [hsum1]
        · intro i
          refine Fin.lastCases ?_ (fun u => ?_) i
          · intro _; exact Fin.snoc_last _ _
          · intro hi
            rw [Fin.snoc_castSucc]
            exact hsupp u (fun hu => hi (Finset.mem_image_of_mem Fin.castSucc hu))
      · intro w hw
        rcases hw with ⟨hnn, hsum1, hsupp⟩
        have hw_last : w v_last = 0 := by
          refine hsupp v_last ?_
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨u, _, hu_eq⟩
          exact Fin.castSucc_ne_last u hu_eq
        have hπ_eq : ∀ u : Fin N, π_step w u = w (Fin.castSucc u) := by
          intro u
          rw [hEval w u]
          change w (Fin.castSucc u) +
            (if u = a ∨ u = b ∨ u = c then (1 / 3 : ℝ) * w v_last else 0) = _
          rw [hw_last]
          simp
        have hπ_mem : π_step w ∈ simplexCarrier N s := by
          refine ⟨fun u => by rw [hπ_eq u]; exact hnn (Fin.castSucc u),
                  by rw [hSum w, hsum1], ?_⟩
          intro u hu
          rw [hπ_eq u]
          refine hsupp (Fin.castSucc u) ?_
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨v, hv, hv_eq⟩
          exact hu (Fin.castSucc_injective N hv_eq ▸ hv)
        refine ⟨hπ_mem, ?_⟩
        have hm0 : min (π_step w a) (min (π_step w b) (π_step w c)) = 0 :=
          hMinZero (π_step w) hπ_mem.1 (hπ_mem.2.2 x₀ hx₀_ns)
        rw [hSnocZero (π_step w) hm0]
        funext i
        refine Fin.lastCases ?_ (fun u => ?_) i
        · rw [Fin.snoc_last]
          exact hw_last.symm
        · rw [Fin.snoc_castSucc, hπ_eq u]
    have hSubFwd : ∀ z ∈ simplexCarrier N f₀,
        σ_step z ∈ simplexCarrier (N + 1) f₁ ∨
        σ_step z ∈ simplexCarrier (N + 1) f₂ ∨
        σ_step z ∈ simplexCarrier (N + 1) f₃ := by
      intro z ⟨hnn, hsum1, hsupp⟩
      let m := min (z a) (min (z b) (z c))
      have hm_nn : 0 ≤ m := le_min (hnn a) (le_min (hnn b) (hnn c))
      have hm_a : m ≤ z a := min_le_left _ _
      have hm_b : m ≤ z b := le_trans (min_le_right _ _) (min_le_left _ _)
      have hm_c : m ≤ z c := le_trans (min_le_right _ _) (min_le_right _ _)
      have hσ_nn : ∀ i : Fin (N + 1), 0 ≤ σ_step z i := by
        intro i
        refine Fin.lastCases ?_ (fun u => ?_) i
        · dsimp only [σ_step, fc1spgSigmaStep]
          rw [Fin.snoc_last]; linarith
        · dsimp only [σ_step, fc1spgSigmaStep]
          rw [Fin.snoc_castSucc]
          by_cases hu : u = a ∨ u = b ∨ u = c
          · simp only [hu, ↓reduceIte]
            rcases hu with rfl | rfl | rfl <;> linarith
          · simp only [hu, ↓reduceIte]; exact hnn u
      have hσ_sum : ∑ i : Fin (N + 1), σ_step z i = 1 := by
        rw [← hSum (σ_step z), hLeft z, hsum1]
      rcases min_choice (z a) (min (z b) (z c)) with hma | hmbc
      · right; left
        refine ⟨hσ_nn, hσ_sum, ?_⟩
        intro i
        refine Fin.lastCases ?_ (fun u => ?_) i
        · intro hi; exfalso; exact hi (by simp [f₂, v_last])
        · intro hi
          dsimp only [σ_step, fc1spgSigmaStep]
          rw [Fin.snoc_castSucc]
          by_cases hu : u = a ∨ u = b ∨ u = c
          · simp only [hu, ↓reduceIte]
            rcases hu with rfl | rfl | rfl
            · dsimp only [m] at *; linarith
            · exfalso; exact hi (by simp [f₂])
            · exfalso; exact hi (by simp [f₂])
          · simp only [hu, ↓reduceIte]
            exact hsupp u (by simp [f₀]; tauto)
      · rcases min_choice (z b) (z c) with hmb | hmc
        · right; right
          refine ⟨hσ_nn, hσ_sum, ?_⟩
          intro i
          refine Fin.lastCases ?_ (fun u => ?_) i
          · intro hi; exfalso; exact hi (by simp [f₃, v_last])
          · intro hi
            dsimp only [σ_step, fc1spgSigmaStep]
            rw [Fin.snoc_castSucc]
            by_cases hu : u = a ∨ u = b ∨ u = c
            · simp only [hu, ↓reduceIte]
              rcases hu with rfl | rfl | rfl
              · exfalso; exact hi (by simp [f₃])
              · dsimp only [m] at *; linarith
              · exfalso; exact hi (by simp [f₃])
            · simp only [hu, ↓reduceIte]
              exact hsupp u (by simp [f₀]; tauto)
        · left
          refine ⟨hσ_nn, hσ_sum, ?_⟩
          intro i
          refine Fin.lastCases ?_ (fun u => ?_) i
          · intro hi; exfalso; exact hi (by simp [f₁, v_last])
          · intro hi
            dsimp only [σ_step, fc1spgSigmaStep]
            rw [Fin.snoc_castSucc]
            by_cases hu : u = a ∨ u = b ∨ u = c
            · simp only [hu, ↓reduceIte]
              rcases hu with rfl | rfl | rfl
              · exfalso; exact hi (by simp [f₁])
              · exfalso; exact hi (by simp [f₁])
              · dsimp only [m] at *; linarith
            · simp only [hu, ↓reduceIte]
              exact hsupp u (by simp [f₀]; tauto)
    have hSubBwd : ∀ (x y z₀ : Fin N),
        f₀ = {x, y, z₀} → x ≠ z₀ → y ≠ z₀ →
        ∀ w ∈ simplexCarrier (N + 1) {v_last, Fin.castSucc x, Fin.castSucc y},
          π_step w ∈ simplexCarrier N f₀ ∧ σ_step (π_step w) = w := by
      intro x y z₀ hf₀_xyz hxz hyz w ⟨hnn, hsum1, hsupp⟩
      have hw_z0 : w (Fin.castSucc z₀) = 0 := by
        refine hsupp (Fin.castSucc z₀) ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.castSucc_inj]
        rintro (h1 | h2 | h3)
        · exact Fin.castSucc_ne_last z₀ h1
        · exact hxz h2.symm
        · exact hyz h3.symm
      have hπ_mem : π_step w ∈ simplexCarrier N f₀ := by
        refine ⟨?_, by rw [hSum w, hsum1], ?_⟩
        · intro u
          rw [hEval w u]
          have h1 : 0 ≤ w (Fin.castSucc u) := hnn (Fin.castSucc u)
          have h2 : 0 ≤ w (Fin.last N) := hnn (Fin.last N)
          by_cases hu : u = a ∨ u = b ∨ u = c
          · simp only [hu, ↓reduceIte]; linarith
          · simp only [hu, ↓reduceIte]; linarith
        · intro u hu
          have hu_not_or : ¬ (u = a ∨ u = b ∨ u = c) := by
            simpa [f₀] using hu
          have hu_not_xyz : u ≠ x ∧ u ≠ y := by
            rw [hf₀_xyz] at hu
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
            exact ⟨hu.1, hu.2.1⟩
          rw [hEval w u]
          simp only [hu_not_or, ↓reduceIte, add_zero]
          refine hsupp (Fin.castSucc u) ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.castSucc_inj]
          rintro (h1 | h2 | h3)
          · exact Fin.castSucc_ne_last u h1
          · exact hu_not_xyz.1 h2
          · exact hu_not_xyz.2 h3
      have hz0_in : z₀ = a ∨ z₀ = b ∨ z₀ = c := by
        have hz0_mem : z₀ ∈ f₀ := by rw [hf₀_xyz]; simp
        simpa [f₀] using hz0_mem
      have hMinEq : min (π_step w a) (min (π_step w b) (π_step w c)) =
          (1 / 3 : ℝ) * w (Fin.last N) := by
        have hge : ∀ u : Fin N, (u = a ∨ u = b ∨ u = c) →
            (1 / 3 : ℝ) * w (Fin.last N) ≤ π_step w u := by
          intro u hu
          rw [hEval w u]
          simp only [hu, ↓reduceIte]
          linarith [hnn (Fin.castSucc u)]
        have hlo : (1 / 3 : ℝ) * w (Fin.last N) ≤
            min (π_step w a) (min (π_step w b) (π_step w c)) :=
          le_min (hge a (Or.inl rfl))
            (le_min (hge b (Or.inr (Or.inl rfl))) (hge c (Or.inr (Or.inr rfl))))
        have hz0_val : π_step w z₀ = (1 / 3 : ℝ) * w (Fin.last N) := by
          rw [hEval w z₀]
          simp only [hz0_in, ↓reduceIte, hw_z0, zero_add]
        have hhi : min (π_step w a) (min (π_step w b) (π_step w c)) ≤
            (1 / 3 : ℝ) * w (Fin.last N) := by
          rw [← hz0_val]
          rcases hz0_in with rfl | rfl | rfl
          · exact min_le_left _ _
          · exact le_trans (min_le_right _ _) (min_le_left _ _)
          · exact le_trans (min_le_right _ _) (min_le_right _ _)
        exact le_antisymm hhi hlo
      refine ⟨hπ_mem, ?_⟩
      funext i
      refine Fin.lastCases ?_ (fun u => ?_) i
      · dsimp only [σ_step, fc1spgSigmaStep]
        rw [Fin.snoc_last, hMinEq]
        ring
      · dsimp only [σ_step, fc1spgSigmaStep]
        rw [Fin.snoc_castSucc, hMinEq, hEval w u]
        by_cases hu : u = a ∨ u = b ∨ u = c
        · simp only [hu, ↓reduceIte]; ring
        · simp only [hu, ↓reduceIte, add_zero]
    refine ⟨hContPi, hContSigma, hLeft, ?_, ?_⟩
    · intro tris tris_plus hf₀_not hPerm hCard3
      have hNotSub : ∀ f ∈ tris, ¬ (f₀ ⊆ f) := by
        intro f hf hsub
        have hEq : f₀ = f :=
          Finset.eq_of_subset_of_card_le hsub (by rw [hCard3 f hf, hf₀_card])
        exact hf₀_not (hEq ▸ hf)
      refine ⟨?_, ?_⟩
      · ext w
        constructor
        · rintro ⟨z, ⟨f, hf, hz⟩, rfl⟩
          refine ⟨f.image Fin.castSucc,
            hPerm.mem_iff.mpr (List.mem_map_of_mem hf),
            (hUntouchedSimp f (hNotSub f hf)).1 z hz⟩
        · rintro ⟨g, hg, hw⟩
          rcases List.mem_map.mp (hPerm.mem_iff.mp hg) with ⟨f, hf, rfl⟩
          obtain ⟨hπ, hσπ⟩ := (hUntouchedSimp f (hNotSub f hf)).2 w hw
          exact ⟨π_step w, ⟨f, hf, hπ⟩, hσπ⟩
      · rintro w ⟨g, hg, hw⟩
        rcases List.mem_map.mp (hPerm.mem_iff.mp hg) with ⟨f, hf, rfl⟩
        obtain ⟨hπ, hσπ⟩ := (hUntouchedSimp f (hNotSub f hf)).2 w hw
        exact ⟨⟨f, hf, hπ⟩, hσπ⟩
    · intro tris tris_plus hf₀_in hNodup hPerm hCard3
      have hNotSub : ∀ f ∈ tris, f ≠ f₀ → ¬ (f₀ ⊆ f) := by
        intro f hf hne hsub
        exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [hCard3 f hf, hf₀_card])).symm
      refine ⟨?_, ?_⟩
      · ext w
        constructor
        · rintro ⟨z, ⟨f, hf, hz⟩, rfl⟩
          by_cases hfeq : f = f₀
          · subst hfeq
            rcases hSubFwd z hz with h1 | h2 | h3
            · exact ⟨f₁, hPerm.mem_iff.mpr (List.mem_append_right _ (by simp)), h1⟩
            · exact ⟨f₂, hPerm.mem_iff.mpr (List.mem_append_right _ (by simp)), h2⟩
            · exact ⟨f₃, hPerm.mem_iff.mpr (List.mem_append_right _ (by simp)), h3⟩
          · refine ⟨f.image Fin.castSucc,
              hPerm.mem_iff.mpr (List.mem_append_left _
                (List.mem_map_of_mem (List.mem_erase_of_ne hfeq |>.mpr hf))),
              (hUntouchedSimp f (hNotSub f hf hfeq)).1 z hz⟩
        · rintro ⟨g, hg, hw⟩
          rcases List.mem_append.mp (hPerm.mem_iff.mp hg) with hg_old | hg_new
          · rcases List.mem_map.mp hg_old with ⟨f, hf_er, rfl⟩
            obtain ⟨hfeq, hf⟩ := (hNodup.mem_erase_iff).mp hf_er
            obtain ⟨hπ, hσπ⟩ := (hUntouchedSimp f (hNotSub f hf hfeq)).2 w hw
            exact ⟨π_step w, ⟨f, hf, hπ⟩, hσπ⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg_new
            rcases hg_new with rfl | rfl | rfl
            · obtain ⟨hπ, hσπ⟩ := hSubBwd a b c rfl hca.symm hbc w hw
              exact ⟨π_step w, ⟨f₀, hf₀_in, hπ⟩, hσπ⟩
            · have hf₀_bca : f₀ = {b, c, a} := by ext u; simp [f₀]; tauto
              obtain ⟨hπ, hσπ⟩ := hSubBwd b c a hf₀_bca hab.symm hca w hw
              exact ⟨π_step w, ⟨f₀, hf₀_in, hπ⟩, hσπ⟩
            · have hf₀_cab : f₀ = {c, a, b} := by ext u; simp [f₀]; tauto
              obtain ⟨hπ, hσπ⟩ := hSubBwd c a b hf₀_cab hbc.symm hab w hw
              exact ⟨π_step w, ⟨f₀, hf₀_in, hπ⟩, hσπ⟩
      · rintro w ⟨g, hg, hw⟩
        rcases List.mem_append.mp (hPerm.mem_iff.mp hg) with hg_old | hg_new
        · rcases List.mem_map.mp hg_old with ⟨f, hf_er, rfl⟩
          obtain ⟨hfeq, hf⟩ := (hNodup.mem_erase_iff).mp hf_er
          obtain ⟨hπ, hσπ⟩ := (hUntouchedSimp f (hNotSub f hf hfeq)).2 w hw
          exact ⟨⟨f, hf, hπ⟩, hσπ⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg_new
          rcases hg_new with rfl | rfl | rfl
          · obtain ⟨hπ, hσπ⟩ := hSubBwd a b c rfl hca.symm hbc w hw
            exact ⟨⟨f₀, hf₀_in, hπ⟩, hσπ⟩
          · have hf₀_bca : f₀ = {b, c, a} := by ext u; simp [f₀]; tauto
            obtain ⟨hπ, hσπ⟩ := hSubBwd b c a hf₀_bca hab.symm hca w hw
            exact ⟨⟨f₀, hf₀_in, hπ⟩, hσπ⟩
          · have hf₀_cab : f₀ = {c, a, b} := by ext u; simp [f₀]; tauto
            obtain ⟨hπ, hσπ⟩ := hSubBwd c a b hf₀_cab hbc.symm hab w hw
            exact ⟨⟨f₀, hf₀_in, hπ⟩, hσπ⟩
  have hComb : ∀ (N : ℕ) (a b c : Fin N),
      a ≠ b → b ≠ c → c ≠ a →
      let π_step := fc1spgPiStep a b c
      let σ_step := fc1spgSigmaStep a b c
      let f₀ : Finset (Fin N) := {a, b, c}
      let v_last : Fin (N + 1) := Fin.last N
      let f₁ : Finset (Fin (N + 1)) := {v_last, Fin.castSucc a, Fin.castSucc b}
      let f₂ : Finset (Fin (N + 1)) := {v_last, Fin.castSucc b, Fin.castSucc c}
      let f₃ : Finset (Fin (N + 1)) := {v_last, Fin.castSucc c, Fin.castSucc a}
      Continuous π_step →
      Continuous σ_step →
      (∀ z : Fin N → ℝ, π_step (σ_step z) = z) →
      (∀ (tris : List (Finset (Fin N))) (tris_plus : List (Finset (Fin (N + 1)))),
        f₀ ∉ tris →
        List.Perm tris_plus (tris.map (fun f => f.image Fin.castSucc)) →
        surf2Verts (N + 1) tris_plus = (surf2Verts N tris).image Fin.castSucc ∧
        surf2Edges (N + 1) tris_plus =
          (surf2Edges N tris).image (fun e => e.image Fin.castSucc) ∧
        (IsClosedCombSurf2 N tris → IsClosedCombSurf2 (N + 1) tris_plus) ∧
        (((∀ f ∈ tris, f.card = 3) →
          σ_step '' surf2Carrier N tris = surf2Carrier (N + 1) tris_plus ∧
          ∀ w ∈ surf2Carrier (N + 1) tris_plus,
            π_step w ∈ surf2Carrier N tris ∧ σ_step (π_step w) = w) →
         IsFC1SContractiblePatch N tris → IsFC1SContractiblePatch (N + 1) tris_plus)) ∧
      (∀ (tris : List (Finset (Fin N))) (tris_plus : List (Finset (Fin (N + 1)))),
        f₀ ∈ tris →
        tris.Nodup →
        List.Perm tris_plus
          (((tris.erase f₀).map (fun f => f.image Fin.castSucc)) ++ [f₁, f₂, f₃]) →
        surf2Verts (N + 1) tris_plus = insert v_last ((surf2Verts N tris).image Fin.castSucc) ∧
        surf2Edges (N + 1) tris_plus =
          (surf2Edges N tris).image (fun e => e.image Fin.castSucc) ∪
            {{v_last, Fin.castSucc a}, {v_last, Fin.castSucc b}, {v_last, Fin.castSucc c}} ∧
        (IsClosedCombSurf2 N tris → IsClosedCombSurf2 (N + 1) tris_plus) ∧
        (((∀ f ∈ tris, f.card = 3) →
          σ_step '' surf2Carrier N tris = surf2Carrier (N + 1) tris_plus ∧
          ∀ w ∈ surf2Carrier (N + 1) tris_plus,
            π_step w ∈ surf2Carrier N tris ∧ σ_step (π_step w) = w) →
         IsFC1SContractiblePatch N tris → IsFC1SContractiblePatch (N + 1) tris_plus)) := by
    have hMapSdiffErase : ∀ {M : ℕ} (L : List (Finset (Fin M))) (x : Fin M) (f₀ : Finset (Fin M)),
        (∀ f ∈ L, x ∈ f) → x ∈ f₀ →
        (L.erase f₀).map (fun f => f \ {x}) = (L.map (fun f => f \ {x})).erase (f₀ \ {x}) := by
      intro M L x f₀ hAll hx₀
      induction L with
      | nil => rfl
      | cons hd tl ih =>
        have hxhd : x ∈ hd := hAll hd List.mem_cons_self
        have htl : ∀ f ∈ tl, x ∈ f := fun f hf => hAll f (List.mem_cons_of_mem hd hf)
        by_cases hfeq : hd = f₀
        · subst hfeq
          simp only [List.erase_cons_head, List.map_cons]
        · have hsne : hd \ {x} ≠ f₀ \ {x} := by
            intro hseq
            apply hfeq
            have hIns : ∀ (s : Finset (Fin M)), x ∈ s → insert x (s \ {x}) = s := by
              intro s hxs
              ext z
              simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
              constructor
              · rintro (rfl | ⟨hz, _⟩); exact hxs; exact hz
              · intro hz
                by_cases hzx : z = x
                · exact Or.inl hzx
                · exact Or.inr ⟨hz, hzx⟩
            rw [← hIns hd hxhd, hseq, hIns f₀ hx₀]
          simp only [List.erase_cons, beq_false_of_ne hfeq, Bool.false_eq_true, ↓reduceIte,
            List.map_cons, beq_false_of_ne hsne, ih htl]
    have hSymmRTG : ∀ {α : Type} {R : α → α → Prop},
        (∀ x y, R x y → R y x) → ∀ u v, Relation.ReflTransGen R u v → Relation.ReflTransGen R v u := by
      intro α R hSym u v huv
      induction huv with
      | refl => exact .refl
      | tail _ hadj ih => exact (Relation.ReflTransGen.single (hSym _ _ hadj)).trans ih
    have hLkPerm : ∀ {M : ℕ} (E₁ E₂ : List (Finset (Fin M))),
        List.Perm E₁ E₂ →
        (let V₁ := Finset.univ.filter (fun u => ∃ s ∈ E₁, u ∈ s)
         IsSimpleGraphConn V₁ E₁ ∧ ∀ u ∈ V₁, (E₁.filter (fun s => decide (u ∈ s))).length = 2) →
        (let V₂ := Finset.univ.filter (fun u => ∃ s ∈ E₂, u ∈ s)
         IsSimpleGraphConn V₂ E₂ ∧ ∀ u ∈ V₂, (E₂.filter (fun s => decide (u ∈ s))).length = 2) := by
      intro M E₁ E₂ hP ⟨hConn₁, hDeg₁⟩
      dsimp only
      have hVEq : Finset.univ.filter (fun u : Fin M => ∃ s ∈ E₂, u ∈ s) =
          Finset.univ.filter (fun u : Fin M => ∃ s ∈ E₁, u ∈ s) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨s, hs, hu⟩ => ⟨s, hP.mem_iff.mpr hs, hu⟩,
               fun ⟨s, hs, hu⟩ => ⟨s, hP.mem_iff.mp hs, hu⟩⟩
      have hLiftPerm : ∀ p q : Fin M,
          Relation.ReflTransGen (fun a b => ∃ c ∈ E₁, a ∈ c ∧ b ∈ c) p q →
          Relation.ReflTransGen (fun a b => ∃ c ∈ E₂, a ∈ c ∧ b ∈ c) p q := by
        intro p q hpq
        induction hpq with
        | refl => exact .refl
        | tail _ hadj ih =>
          rcases hadj with ⟨s, hs, hp, hq⟩
          exact ih.tail ⟨s, hP.mem_iff.mp hs, hp, hq⟩
      rw [hVEq]
      refine ⟨⟨hConn₁.1, fun u hu v hv => hLiftPerm u v (hConn₁.2 u hu v hv)⟩, ?_⟩
      intro u hu
      rw [(hP.symm.filter (fun s => decide (u ∈ s))).length_eq]
      exact hDeg₁ u hu
    intro N a b c hab hbc hca π_step σ_step f₀ v_last f₁ f₂ f₃ hContPi hContSigma hLeft
    have hInj : Function.Injective (Fin.castSucc : Fin N → Fin (N + 1)) := Fin.castSucc_injective N
    have hImgInj : Function.Injective (fun s : Finset (Fin N) => s.image Fin.castSucc) :=
      Finset.image_injective hInj
    have hImageSdiff : ∀ (f : Finset (Fin N)) (v : Fin N),
        (f.image Fin.castSucc) \ {Fin.castSucc v} = (f \ {v}).image Fin.castSucc := by
      intro f v
      ext w
      simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨u, hu, rfl⟩, hne⟩
        exact ⟨u, ⟨hu, fun h => hne (h ▸ rfl)⟩, rfl⟩
      · rintro ⟨u, ⟨hu, hne⟩, rfl⟩
        exact ⟨⟨u, hu, rfl⟩, Fin.castSucc_inj.not.mpr hne⟩
    have hPullEdge : ∀ (h : Finset (Fin N)) (e_p : Finset (Fin (N + 1))),
        e_p.card = 2 → e_p ⊆ h.image Fin.castSucc →
        ∃ e : Finset (Fin N), e.card = 2 ∧ e ⊆ h ∧ e.image Fin.castSucc = e_p := by
      intro h e_p hep_card hep_sub
      let e : Finset (Fin N) := h.filter (fun v => Fin.castSucc v ∈ e_p)
      have he_img : e.image Fin.castSucc = e_p := by
        ext w
        simp only [e, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨v, ⟨_, hv⟩, rfl⟩; exact hv
        · intro hw
          rcases Finset.mem_image.mp (hep_sub hw) with ⟨v, hv, rfl⟩
          exact ⟨v, ⟨hv, hw⟩, rfl⟩
      have he_card : e.card = 2 := by
        have hc := Finset.card_image_of_injective e hInj
        rw [he_img, hep_card] at hc
        exact hc.symm
      exact ⟨e, he_card, Finset.filter_subset _ h, he_img⟩
    have hTwoSubF₀ : ∀ e : Finset (Fin N), e.card = 2 → e ⊆ f₀ →
        e = {a, b} ∨ e = {b, c} ∨ e = {c, a} := by
      intro e he_card he_sub
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp he_card
      have hu : u = a ∨ u = b ∨ u = c := by
        simpa [f₀] using he_sub (Finset.mem_insert_self u {v})
      have hv : v = a ∨ v = b ∨ v = c := by
        simpa [f₀] using he_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      · exact absurd rfl huv
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Finset.pair_comm _ _))
      · exact Or.inl (Finset.pair_comm _ _)
      · exact absurd rfl huv
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl (Finset.pair_comm _ _))
      · exact absurd rfl huv
    have hConjSq : ∀ (S : Set (Fin N → ℝ)) (S_p : Set (Fin (N + 1) → ℝ)),
        (σ_step '' S = S_p ∧ ∀ w ∈ S_p, π_step w ∈ S ∧ σ_step (π_step w) = w) →
        (∃ (φ : (Fin N → ℝ) → ℝ × ℝ) (ψ : ℝ × ℝ → (Fin N → ℝ)),
          ContinuousOn φ S ∧ ContinuousOn ψ (closedSquare2 1) ∧
          Set.MapsTo φ S (closedSquare2 1) ∧ Set.MapsTo ψ (closedSquare2 1) S ∧
          (∀ z ∈ S, ψ (φ z) = z) ∧ (∀ p ∈ closedSquare2 1, φ (ψ p) = p)) →
        ∃ (φ_p : (Fin (N + 1) → ℝ) → ℝ × ℝ) (ψ_p : ℝ × ℝ → (Fin (N + 1) → ℝ)),
          ContinuousOn φ_p S_p ∧ ContinuousOn ψ_p (closedSquare2 1) ∧
          Set.MapsTo φ_p S_p (closedSquare2 1) ∧ Set.MapsTo ψ_p (closedSquare2 1) S_p ∧
          (∀ w ∈ S_p, ψ_p (φ_p w) = w) ∧ (∀ p ∈ closedSquare2 1, φ_p (ψ_p p) = p) := by
      rintro S S_p ⟨hImg, hBwd⟩ ⟨φ, ψ, hCφ, hCψ, hMφ, hMψ, hLφ, hRφ⟩
      have hMapsPi : Set.MapsTo π_step S_p S := fun w hw => (hBwd w hw).1
      refine ⟨φ ∘ π_step, σ_step ∘ ψ,
        hCφ.comp hContPi.continuousOn hMapsPi,
        hContSigma.comp_continuousOn hCψ,
        hMφ.comp hMapsPi,
        fun p hp => hImg ▸ Set.mem_image_of_mem σ_step (hMψ hp),
        fun w hw => by
          change σ_step (ψ (φ (π_step w))) = w
          rw [hLφ (π_step w) (hBwd w hw).1, (hBwd w hw).2],
        fun p hp => by
          change φ (π_step (σ_step (ψ p))) = p
          rw [hLeft (ψ p), hRφ p hp]⟩
    have hLkCast : ∀ (E : List (Finset (Fin N))),
        (let V := Finset.univ.filter (fun u => ∃ s ∈ E, u ∈ s)
         IsSimpleGraphConn V E ∧ ∀ u ∈ V, (E.filter (fun s => decide (u ∈ s))).length = 2) →
        let E_p := E.map (fun s => s.image Fin.castSucc)
        let V_p := Finset.univ.filter (fun u => ∃ s ∈ E_p, u ∈ s)
        IsSimpleGraphConn V_p E_p ∧ ∀ u ∈ V_p, (E_p.filter (fun s => decide (u ∈ s))).length = 2 := by
      intro E ⟨hConn, hDeg⟩
      dsimp only
      set E_p := E.map (fun s => s.image Fin.castSucc)
      have hVEq : Finset.univ.filter (fun w : Fin (N + 1) => ∃ s ∈ E_p, w ∈ s) =
          (Finset.univ.filter (fun u : Fin N => ∃ s ∈ E, u ∈ s)).image Fin.castSucc := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, E_p, List.mem_map, Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨s, hs, rfl⟩, hw⟩
          rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
          exact ⟨u, ⟨s, hs, hu⟩, rfl⟩
        · rintro ⟨u, ⟨s, hs, hu⟩, rfl⟩
          exact ⟨s.image Fin.castSucc, ⟨s, hs, rfl⟩, Finset.mem_image_of_mem _ hu⟩
      have hLiftCast : ∀ p q : Fin N,
          Relation.ReflTransGen (fun a b => ∃ c ∈ E, a ∈ c ∧ b ∈ c) p q →
          Relation.ReflTransGen (fun a b => ∃ c ∈ E_p, a ∈ c ∧ b ∈ c)
            (Fin.castSucc p) (Fin.castSucc q) := by
        intro p q hpq
        induction hpq with
        | refl => exact .refl
        | tail _ hadj ih =>
          rcases hadj with ⟨s, hs, hp, hq⟩
          exact ih.tail ⟨s.image Fin.castSucc, List.mem_map_of_mem hs,
            Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hq⟩
      rw [hVEq]
      refine ⟨⟨hConn.1.image Fin.castSucc, ?_⟩, ?_⟩
      · intro w₁ hw₁ w₂ hw₂
        rcases Finset.mem_image.mp hw₁ with ⟨u₁, hu₁, rfl⟩
        rcases Finset.mem_image.mp hw₂ with ⟨u₂, hu₂, rfl⟩
        exact hLiftCast u₁ u₂ (hConn.2 u₁ hu₁ u₂ hu₂)
      · intro w hw
        rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
        dsimp only [E_p]
        rw [List.filter_map]
        have hPred : ((fun s : Finset (Fin (N + 1)) => decide (Fin.castSucc u ∈ s)) ∘
            (fun s : Finset (Fin N) => s.image Fin.castSucc)) =
            (fun s : Finset (Fin N) => decide (u ∈ s)) := by
          funext s
          rw [Function.comp_apply, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
          simp only [Finset.mem_image, Fin.castSucc_inj, exists_eq_right]
        rw [hPred, List.length_map]
        exact hDeg u hu
    refine ⟨?_, ?_⟩
    · intro tris tris_plus hf₀_not hPerm
      have hV : surf2Verts (N + 1) tris_plus = (surf2Verts N tris).image Fin.castSucc := by
        ext w
        simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨g, hg, hw⟩
          rcases List.mem_map.mp (hPerm.mem_iff.mp hg) with ⟨f, hf, rfl⟩
          rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
          exact ⟨u, ⟨f, hf, hu⟩, rfl⟩
        · rintro ⟨u, ⟨f, hf, hu⟩, rfl⟩
          exact ⟨f.image Fin.castSucc, hPerm.mem_iff.mpr (List.mem_map_of_mem hf),
            Finset.mem_image_of_mem _ hu⟩
      have hE : surf2Edges (N + 1) tris_plus =
          (surf2Edges N tris).image (fun e => e.image Fin.castSucc) := by
        ext e_p
        simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨hc, g, hg, hsub⟩
          rcases List.mem_map.mp (hPerm.mem_iff.mp hg) with ⟨f, hf, rfl⟩
          obtain ⟨e, he_c, he_f, he_img⟩ := hPullEdge f e_p hc hsub
          exact ⟨e, ⟨he_c, f, hf, he_f⟩, he_img⟩
        · rintro ⟨e, ⟨he_c, f, hf, he_f⟩, rfl⟩
          exact ⟨Finset.card_image_of_injective e hInj ▸ he_c,
                 f.image Fin.castSucc,
                 hPerm.mem_iff.mpr (List.mem_map_of_mem hf),
                 Finset.image_subset_image he_f⟩
      have hMult : ∀ e : Finset (Fin N),
          (tris_plus.filter (fun g => decide (e.image Fin.castSucc ⊆ g))).length =
            (tris.filter (fun f => decide (e ⊆ f))).length := by
        intro e
        rw [(hPerm.filter _).length_eq, List.filter_map]
        have hPred : ((fun g : Finset (Fin (N + 1)) => decide (e.image Fin.castSucc ⊆ g)) ∘
            (fun f : Finset (Fin N) => f.image Fin.castSucc)) =
            (fun f : Finset (Fin N) => decide (e ⊆ f)) := by
          funext f
          rw [Function.comp_apply, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
          exact Finset.image_subset_image_iff hInj
        rw [hPred, List.length_map]
      refine ⟨hV, hE, ?_, ?_⟩
      · rintro ⟨hNe, hNodup, hCard3, hEdge2, hLinks⟩
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro hNil
          rw [hNil] at hPerm
          have := hPerm.symm.eq_nil
          simp at this
          exact hNe this
        · exact hPerm.nodup_iff.mpr (hNodup.map hImgInj)
        · intro g hg
          rcases List.mem_map.mp (hPerm.mem_iff.mp hg) with ⟨f, hf, rfl⟩
          rw [Finset.card_image_of_injective f hInj]
          exact hCard3 f hf
        · intro e_p hep
          rw [hE] at hep
          rcases Finset.mem_image.mp hep with ⟨e, he, rfl⟩
          rw [hMult e]
          exact hEdge2 e he
        · intro w hw
          rw [hV] at hw
          rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
          dsimp only
          have hPermLk : List.Perm
              (((tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})).map
                (fun s => s.image Fin.castSucc))
              ((tris_plus.filter (fun g => decide (Fin.castSucc v ∈ g))).map
                (fun g => g \ {Fin.castSucc v})) := by
            have h1 := (hPerm.symm.filter (fun g => decide (Fin.castSucc v ∈ g))).map
              (fun g => g \ {Fin.castSucc v})
            rw [List.filter_map, List.map_map] at h1
            have hPred : ((fun g : Finset (Fin (N + 1)) => decide (Fin.castSucc v ∈ g)) ∘
                (fun f : Finset (Fin N) => f.image Fin.castSucc)) =
                (fun f : Finset (Fin N) => decide (v ∈ f)) := by
              funext f
              rw [Function.comp_apply, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
              simp only [Finset.mem_image, Fin.castSucc_inj, exists_eq_right]
            have hMapFn : ((fun g : Finset (Fin (N + 1)) => g \ {Fin.castSucc v}) ∘
                (fun f : Finset (Fin N) => f.image Fin.castSucc)) =
                (fun f : Finset (Fin N) => (f \ {v}).image Fin.castSucc) := by
              funext f
              exact hImageSdiff f v
            rw [hPred] at h1
            rw [List.map_map]
            change List.Perm
              ((tris.filter (fun f => decide (v ∈ f))).map
                (fun f => (f \ {v}).image Fin.castSucc)) _
            rw [← hMapFn]
            exact h1
          exact hLkPerm _ _ hPermLk (hLkCast _ (hLinks v hv))
      · rintro hCarFn ⟨hNe, hNodup, hCard3, hEdge12, hBdryNe, hVConn, hDual, hHomeo⟩
        have hCar := hCarFn hCard3
        refine ⟨?_, hPerm.nodup_iff.mpr (hNodup.map hImgInj), ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro hNil
          rw [hNil] at hPerm
          have := hPerm.symm.eq_nil
          simp at this
          exact hNe this
        · intro g hg
          rcases List.mem_map.mp (hPerm.mem_iff.mp hg) with ⟨f, hf, rfl⟩
          rw [Finset.card_image_of_injective f hInj]
          exact hCard3 f hf
        · intro e_p hep
          rw [hE] at hep
          rcases Finset.mem_image.mp hep with ⟨e, he, rfl⟩
          rw [hMult e]
          exact hEdge12 e he
        · rcases hBdryNe with ⟨e₀, he₀⟩
          obtain ⟨he₀_edge, he₀_len⟩ := Finset.mem_filter.mp he₀
          refine ⟨e₀.image Fin.castSucc, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
          · rw [hE]; exact Finset.mem_image_of_mem _ he₀_edge
          · rw [hMult e₀]; exact he₀_len
        · rw [hV]
          have hLiftV1 : ∀ p q : Fin N,
              Relation.ReflTransGen (fun a b => ∃ c ∈ tris, a ∈ c ∧ b ∈ c) p q →
              Relation.ReflTransGen (fun a b => ∃ c ∈ tris_plus, a ∈ c ∧ b ∈ c)
                (Fin.castSucc p) (Fin.castSucc q) := by
            intro p q hpq
            induction hpq with
            | refl => exact .refl
            | tail _ hadj ih =>
              rcases hadj with ⟨f, hf, hp, hq⟩
              exact ih.tail ⟨f.image Fin.castSucc, hPerm.mem_iff.mpr (List.mem_map_of_mem hf),
                Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hq⟩
          refine ⟨hVConn.1.image Fin.castSucc, ?_⟩
          intro w₁ hw₁ w₂ hw₂
          rcases Finset.mem_image.mp hw₁ with ⟨u₁, hu₁, rfl⟩
          rcases Finset.mem_image.mp hw₂ with ⟨u₂, hu₂, rfl⟩
          exact hLiftV1 u₁ u₂ (hVConn.2 u₁ hu₁ u₂ hu₂)
        · have hLiftD1 : ∀ p q : Finset (Fin N),
              Relation.ReflTransGen (fun a b => a ∈ tris ∧ b ∈ tris ∧ (a ∩ b).card = 2) p q →
              Relation.ReflTransGen
                (fun a b => a ∈ tris_plus ∧ b ∈ tris_plus ∧ (a ∩ b).card = 2)
                (p.image Fin.castSucc) (q.image Fin.castSucc) := by
            intro p q hpq
            induction hpq with
            | refl => exact .refl
            | tail _ hadj ih =>
              rcases hadj with ⟨hp, hq, hcard⟩
              refine ih.tail ⟨hPerm.mem_iff.mpr (List.mem_map_of_mem hp),
                hPerm.mem_iff.mpr (List.mem_map_of_mem hq), ?_⟩
              rw [← Finset.image_inter _ _ hInj, Finset.card_image_of_injective _ hInj]
              exact hcard
          intro g₁ hg₁ g₂ hg₂
          rcases List.mem_map.mp (hPerm.mem_iff.mp hg₁) with ⟨h₁, hh₁, rfl⟩
          rcases List.mem_map.mp (hPerm.mem_iff.mp hg₂) with ⟨h₂, hh₂, rfl⟩
          exact hLiftD1 h₁ h₂ (hDual h₁ hh₁ h₂ hh₂)
        · exact hConjSq _ _ hCar hHomeo
    · intro tris tris_plus hf₀_in hNodup hPerm
      have hf₁_in : f₁ ∈ tris_plus := hPerm.mem_iff.mpr (List.mem_append_right _ (by simp))
      have hf₂_in : f₂ ∈ tris_plus := hPerm.mem_iff.mpr (List.mem_append_right _ (by simp))
      have hf₃_in : f₃ ∈ tris_plus := hPerm.mem_iff.mpr (List.mem_append_right _ (by simp))
      have hNewCard3 : ∀ x y : Fin N, x ≠ y →
          ({v_last, Fin.castSucc x, Fin.castSucc y} : Finset (Fin (N + 1))).card = 3 := by
        intro x y hxy
        rw [Finset.card_insert_of_notMem (by
              simp [v_last, (Fin.castSucc_ne_last x).symm, (Fin.castSucc_ne_last y).symm]),
            Finset.card_pair (Fin.castSucc_inj.not.mpr hxy)]
      have hV : surf2Verts (N + 1) tris_plus =
          insert v_last ((surf2Verts N tris).image Fin.castSucc) := by
        ext w
        simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_image]
        constructor
        · rintro ⟨g, hg, hw⟩
          rcases List.mem_append.mp (hPerm.mem_iff.mp hg) with hg_old | hg_new
          · rcases List.mem_map.mp hg_old with ⟨f, hf_er, rfl⟩
            rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
            exact Or.inr ⟨u, ⟨f, List.mem_of_mem_erase hf_er, hu⟩, rfl⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg_new
            rcases hg_new with rfl | rfl | rfl
            · simp only [f₁, Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr ⟨a, ⟨f₀, hf₀_in, by simp [f₀]⟩, rfl⟩
              · exact Or.inr ⟨b, ⟨f₀, hf₀_in, by simp [f₀]⟩, rfl⟩
            · simp only [f₂, Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr ⟨b, ⟨f₀, hf₀_in, by simp [f₀]⟩, rfl⟩
              · exact Or.inr ⟨c, ⟨f₀, hf₀_in, by simp [f₀]⟩, rfl⟩
            · simp only [f₃, Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr ⟨c, ⟨f₀, hf₀_in, by simp [f₀]⟩, rfl⟩
              · exact Or.inr ⟨a, ⟨f₀, hf₀_in, by simp [f₀]⟩, rfl⟩
        · rintro (rfl | ⟨u, ⟨f, hf, hu⟩, rfl⟩)
          · exact ⟨f₁, hf₁_in, by simp [f₁]⟩
          · by_cases hfeq : f = f₀
            · subst hfeq
              simp only [f₀, Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl | rfl
              · exact ⟨f₁, hf₁_in, by simp [f₁]⟩
              · exact ⟨f₁, hf₁_in, by simp [f₁]⟩
              · exact ⟨f₂, hf₂_in, by simp [f₂]⟩
            · exact ⟨f.image Fin.castSucc,
                hPerm.mem_iff.mpr (List.mem_append_left _
                  (List.mem_map_of_mem ((List.mem_erase_of_ne hfeq).mpr hf))),
                Finset.mem_image_of_mem _ hu⟩
      have hE : surf2Edges (N + 1) tris_plus =
          (surf2Edges N tris).image (fun e => e.image Fin.castSucc) ∪
            {{v_last, Fin.castSucc a}, {v_last, Fin.castSucc b}, {v_last, Fin.castSucc c}} := by
        ext e_p
        simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hc, g, hg, hsub⟩
          by_cases hv_in : v_last ∈ e_p
          · right
            obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hc
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in
            have hExtract : ∀ w : Fin (N + 1), w ≠ v_last → w ∈ g →
                w = Fin.castSucc a ∨ w = Fin.castSucc b ∨ w = Fin.castSucc c := by
              intro w hne hwg
              rcases List.mem_append.mp (hPerm.mem_iff.mp hg) with hg_old | hg_new
              · exfalso
                rcases List.mem_map.mp hg_old with ⟨f, _, rfl⟩
                have hv_g : v_last ∈ f.image Fin.castSucc :=
                  hsub (by rcases hv_in with rfl | rfl <;> simp)
                rcases Finset.mem_image.mp hv_g with ⟨u, _, hu_eq⟩
                exact Fin.castSucc_ne_last u hu_eq
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg_new
                rcases hg_new with rfl | rfl | rfl <;>
                  simp only [f₁, f₂, f₃, Finset.mem_insert, Finset.mem_singleton] at hwg <;>
                  tauto
            rcases hv_in with rfl | rfl
            · rcases hExtract q hpq.symm (hsub (by simp)) with rfl | rfl | rfl <;> simp
            · rw [Finset.pair_comm p v_last]
              rcases hExtract p hpq (hsub (by simp)) with rfl | rfl | rfl <;> simp
          · left
            rcases List.mem_append.mp (hPerm.mem_iff.mp hg) with hg_old | hg_new
            · rcases List.mem_map.mp hg_old with ⟨f, hf_er, rfl⟩
              obtain ⟨e, he_c, he_f, he_img⟩ := hPullEdge f e_p hc hsub
              exact ⟨e, ⟨he_c, f, List.mem_of_mem_erase hf_er, he_f⟩, he_img⟩
            · have hsub_f₀ : e_p ⊆ f₀.image Fin.castSucc := by
                intro w hw
                have hne : w ≠ v_last := fun h => hv_in (h ▸ hw)
                have hwg := hsub hw
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hg_new
                rcases hg_new with rfl | rfl | rfl <;>
                  simp only [f₁, f₂, f₃, Finset.mem_insert, Finset.mem_singleton] at hwg
                · rcases hwg with rfl | rfl | rfl
                  · exact absurd rfl hne
                  · exact Finset.mem_image_of_mem _ (by simp [f₀])
                  · exact Finset.mem_image_of_mem _ (by simp [f₀])
                · rcases hwg with rfl | rfl | rfl
                  · exact absurd rfl hne
                  · exact Finset.mem_image_of_mem _ (by simp [f₀])
                  · exact Finset.mem_image_of_mem _ (by simp [f₀])
                · rcases hwg with rfl | rfl | rfl
                  · exact absurd rfl hne
                  · exact Finset.mem_image_of_mem _ (by simp [f₀])
                  · exact Finset.mem_image_of_mem _ (by simp [f₀])
              obtain ⟨e, he_c, he_f, he_img⟩ := hPullEdge f₀ e_p hc hsub_f₀
              exact ⟨e, ⟨he_c, f₀, hf₀_in, he_f⟩, he_img⟩
        · rintro (⟨e, ⟨he_c, f, hf, he_f⟩, rfl⟩ | rfl | rfl | rfl)
          · refine ⟨Finset.card_image_of_injective e hInj ▸ he_c, ?_⟩
            by_cases hfeq : f = f₀
            · subst hfeq
              rcases hTwoSubF₀ e he_c he_f with rfl | rfl | rfl
              · refine ⟨f₁, hf₁_in, ?_⟩
                intro w hw; simp at hw; rcases hw with rfl | rfl <;> simp [f₁]
              · refine ⟨f₂, hf₂_in, ?_⟩
                intro w hw; simp at hw; rcases hw with rfl | rfl <;> simp [f₂]
              · refine ⟨f₃, hf₃_in, ?_⟩
                intro w hw; simp at hw; rcases hw with rfl | rfl <;> simp [f₃]
            · exact ⟨f.image Fin.castSucc,
                hPerm.mem_iff.mpr (List.mem_append_left _
                  (List.mem_map_of_mem ((List.mem_erase_of_ne hfeq).mpr hf))),
                Finset.image_subset_image he_f⟩
          · exact ⟨Finset.card_pair (Fin.castSucc_ne_last a).symm,
                   f₁, hf₁_in, by intro w hw; simp at hw; rcases hw with rfl | rfl <;> simp [f₁]⟩
          · exact ⟨Finset.card_pair (Fin.castSucc_ne_last b).symm,
                   f₁, hf₁_in, by intro w hw; simp at hw; rcases hw with rfl | rfl <;> simp [f₁]⟩
          · exact ⟨Finset.card_pair (Fin.castSucc_ne_last c).symm,
                   f₂, hf₂_in, by intro w hw; simp at hw; rcases hw with rfl | rfl <;> simp [f₂]⟩
      have hSpokeMult : ∀ x : Fin N, (x = a ∨ x = b ∨ x = c) →
          (tris_plus.filter
            (fun g => decide (({v_last, Fin.castSucc x} : Finset (Fin (N + 1))) ⊆ g))).length = 2 := by
        intro x hx
        let sp : Finset (Fin (N + 1)) := {v_last, Fin.castSucc x}
        rw [(hPerm.filter (fun g => decide (sp ⊆ g))).length_eq,
            List.filter_append, List.length_append]
        have hOld0 : (((tris.erase f₀).map (fun f => f.image Fin.castSucc)).filter
            (fun g => decide (sp ⊆ g))) = [] := by
          rw [List.filter_eq_nil_iff]
          intro g hg
          simp only [decide_eq_true_eq]
          intro hsub
          rcases List.mem_map.mp hg with ⟨f, _, rfl⟩
          have hv : v_last ∈ f.image Fin.castSucc := hsub (by simp [sp])
          rcases Finset.mem_image.mp hv with ⟨u, _, hu_eq⟩
          exact Fin.castSucc_ne_last u hu_eq
        rw [hOld0, List.length_nil, zero_add]
        have hSubSp : ∀ u v : Fin N,
            decide (sp ⊆ ({v_last, Fin.castSucc u, Fin.castSucc v} : Finset (Fin (N + 1)))) =
              decide (x = u ∨ x = v) := by
          intro u v
          rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
          constructor
          · intro hsub
            have hmem := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self (Fin.castSucc x)))
            simp only [Finset.mem_insert, Finset.mem_singleton, Fin.castSucc_inj] at hmem
            rcases hmem with h1 | h2 | h3
            · exact absurd h1 (Fin.castSucc_ne_last x)
            · exact Or.inl h2
            · exact Or.inr h3
          · rintro (rfl | rfl) <;>
              (intro w hw; simp only [sp, Finset.mem_insert, Finset.mem_singleton] at hw;
               rcases hw with rfl | rfl <;> simp)
        rcases hx with rfl | rfl | rfl
        · simp [f₁, f₂, f₃, hSubSp, hab, hca.symm]
        · simp [f₁, f₂, f₃, hSubSp, hab.symm, hbc]
        · simp [f₁, f₂, f₃, hSubSp, hca, hbc.symm]
      have hOldMult : ∀ e : Finset (Fin N), e.card = 2 →
          (tris_plus.filter (fun g => decide (e.image Fin.castSucc ⊆ g))).length =
            (tris.filter (fun f => decide (e ⊆ f))).length := by
        intro e he_card
        rw [(hPerm.filter _).length_eq, List.filter_append, List.length_append, List.filter_map]
        have hPred : ((fun g : Finset (Fin (N + 1)) => decide (e.image Fin.castSucc ⊆ g)) ∘
            (fun f : Finset (Fin N) => f.image Fin.castSucc)) =
            (fun f : Finset (Fin N) => decide (e ⊆ f)) := by
          funext f
          rw [Function.comp_apply, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
          exact Finset.image_subset_image_iff hInj
        rw [hPred, List.length_map, hEraseFilter]
        have hSubNew : ∀ x y : Fin N,
            decide (e.image Fin.castSucc ⊆
              ({v_last, Fin.castSucc x, Fin.castSucc y} : Finset (Fin (N + 1)))) =
              decide (e ⊆ ({x, y} : Finset (Fin N))) := by
          intro x y
          rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
          constructor
          · intro hsub u hu
            have hmem := hsub (Finset.mem_image_of_mem Fin.castSucc hu)
            simp only [Finset.mem_insert, Finset.mem_singleton, Fin.castSucc_inj] at hmem
            rcases hmem with h1 | h2 | h3
            · exact absurd h1 (Fin.castSucc_ne_last u)
            · simp [h2]
            · simp [h3]
          · intro hsub w hw
            rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
            have hu_xy := hsub hu
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu_xy
            rcases hu_xy with rfl | rfl <;> simp
        by_cases he_f₀ : e ⊆ f₀
        · have hf₀_filt : f₀ ∈ tris.filter (fun f => decide (e ⊆ f)) :=
            List.mem_filter.mpr ⟨hf₀_in, decide_eq_true he_f₀⟩
          have hEraseLen := List.length_erase_add_one hf₀_filt
          have hNew1 : ([f₁, f₂, f₃].filter
              (fun g => decide (e.image Fin.castSucc ⊆ g))).length = 1 := by
            have hSubPairEq : ∀ u v x y : Fin N, u ≠ v →
                ((({u, v} : Finset (Fin N)) ⊆ ({x, y} : Finset (Fin N))) ↔
                  (({u, v} : Finset (Fin N)) = {x, y})) := by
              intro u v x y huv
              constructor
              · intro hsub
                have hc1 : ({u, v} : Finset (Fin N)).card = 2 := Finset.card_pair huv
                have hc2 : ({x, y} : Finset (Fin N)).card ≤ 2 := Finset.card_le_two
                exact Finset.eq_of_subset_of_card_le hsub (by omega)
              · intro hEq; rw [hEq]
            rcases hTwoSubF₀ e he_card he_f₀ with rfl | rfl | rfl
            · have h12 : ({a, b} : Finset (Fin N)) ≠ {b, c} := by
                intro h; have ha_in : a ∈ ({b, c} : Finset (Fin N)) := h ▸ by simp
                simp [hab, hca.symm] at ha_in
              have h13 : ({a, b} : Finset (Fin N)) ≠ {c, a} := by
                intro h; have hb_in : b ∈ ({c, a} : Finset (Fin N)) := h ▸ by simp
                simp [hbc, hab.symm] at hb_in
              simp only [f₁, f₂, f₃, List.filter_cons, List.filter_nil, hSubNew,
                decide_eq_true_eq, hSubPairEq a b _ _ hab, h12, h13, ↓reduceIte, List.length_singleton]
            · have h21 : ({b, c} : Finset (Fin N)) ≠ {a, b} := by
                intro h; have hc_in : c ∈ ({a, b} : Finset (Fin N)) := h ▸ by simp
                simp [hca, hbc.symm] at hc_in
              have h23 : ({b, c} : Finset (Fin N)) ≠ {c, a} := by
                intro h; have hb_in : b ∈ ({c, a} : Finset (Fin N)) := h ▸ by simp
                simp [hbc, hab.symm] at hb_in
              simp only [f₁, f₂, f₃, List.filter_cons, List.filter_nil, hSubNew,
                decide_eq_true_eq, hSubPairEq b c _ _ hbc, h21, h23, ↓reduceIte, List.length_singleton]
            · have h31 : ({c, a} : Finset (Fin N)) ≠ {a, b} := by
                intro h; have hc_in : c ∈ ({a, b} : Finset (Fin N)) := h ▸ by simp
                simp [hca, hbc.symm] at hc_in
              have h32 : ({c, a} : Finset (Fin N)) ≠ {b, c} := by
                intro h; have ha_in : a ∈ ({b, c} : Finset (Fin N)) := h ▸ by simp
                simp [hab, hca.symm] at ha_in
              simp only [f₁, f₂, f₃, List.filter_cons, List.filter_nil, hSubNew,
                decide_eq_true_eq, hSubPairEq c a _ _ hca, h31, h32, ↓reduceIte, List.length_singleton]
          rw [hNew1, hEraseLen]
        · have hf₀_not_filt : f₀ ∉ tris.filter (fun f => decide (e ⊆ f)) := by
            intro hmem
            exact he_f₀ (of_decide_eq_true (List.mem_filter.mp hmem).2)
          rw [hEraseNotMem _ _ hf₀_not_filt]
          have hNew0 : ([f₁, f₂, f₃].filter
              (fun g => decide (e.image Fin.castSucc ⊆ g))) = [] := by
            rw [List.filter_eq_nil_iff]
            intro g hg
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            simp only [decide_eq_true_eq]
            intro hsub
            apply he_f₀
            rcases hg with rfl | rfl | rfl
            · have hxy : e ⊆ {a, b} := of_decide_eq_true ((hSubNew a b).symm ▸ decide_eq_true hsub)
              exact Finset.Subset.trans hxy (by intro u hu; simp at hu; rcases hu with rfl | rfl <;> simp [f₀])
            · have hxy : e ⊆ {b, c} := of_decide_eq_true ((hSubNew b c).symm ▸ decide_eq_true hsub)
              exact Finset.Subset.trans hxy (by intro u hu; simp at hu; rcases hu with rfl | rfl <;> simp [f₀])
            · have hxy : e ⊆ {c, a} := of_decide_eq_true ((hSubNew c a).symm ▸ decide_eq_true hsub)
              exact Finset.Subset.trans hxy (by intro u hu; simp at hu; rcases hu with rfl | rfl <;> simp [f₀])
          rw [hNew0, List.length_nil, add_zero]
      have hTrisPlusNodup : tris_plus.Nodup := by
        refine hPerm.nodup_iff.mpr (List.Nodup.append ?_ ?_ ?_)
        · exact (hNodup.erase f₀).map hImgInj
        · have h12 : f₁ ≠ f₂ := by
            intro h
            have ha_in : Fin.castSucc a ∈ f₂ := h ▸ by simp [f₁]
            simp [f₂, v_last, Fin.castSucc_ne_last, hab, hca.symm] at ha_in
          have h13 : f₁ ≠ f₃ := by
            intro h
            have hb_in : Fin.castSucc b ∈ f₃ := h ▸ by simp [f₁]
            simp [f₃, v_last, Fin.castSucc_ne_last, hbc, hab.symm] at hb_in
          have h23 : f₂ ≠ f₃ := by
            intro h
            have hb_in : Fin.castSucc b ∈ f₃ := h ▸ by simp [f₂]
            simp [f₃, v_last, Fin.castSucc_ne_last, hbc, hab.symm] at hb_in
          simp [h12, h13, h23]
        · intro g₁ hg₁ hg₂
          rcases List.mem_map.mp hg₁ with ⟨f, _, hfeq⟩
          have hv_in : v_last ∈ g₁ := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg₂
            rcases hg₂ with rfl | rfl | rfl <;> simp [f₁, f₂, f₃]
          rw [← hfeq] at hv_in
          rcases Finset.mem_image.mp hv_in with ⟨u, _, hu_eq⟩
          exact Fin.castSucc_ne_last u hu_eq
      refine ⟨hV, hE, ?_, ?_⟩
      · rintro ⟨_, _, hCard3, hEdge2, hLinks⟩
        have hLkCycle3 :
            let E₃ : List (Finset (Fin (N + 1))) :=
              [{Fin.castSucc a, Fin.castSucc b},
               {Fin.castSucc b, Fin.castSucc c},
               {Fin.castSucc c, Fin.castSucc a}]
            let V₃ := Finset.univ.filter (fun u => ∃ s ∈ E₃, u ∈ s)
            IsSimpleGraphConn V₃ E₃ ∧
            ∀ u ∈ V₃, (E₃.filter (fun s => decide (u ∈ s))).length = 2 := by
          dsimp only
          set E₃ : List (Finset (Fin (N + 1))) :=
            [{Fin.castSucc a, Fin.castSucc b},
             {Fin.castSucc b, Fin.castSucc c},
             {Fin.castSucc c, Fin.castSucc a}]
          have hV₃ : Finset.univ.filter (fun u : Fin (N + 1) => ∃ s ∈ E₃, u ∈ s) =
              {Fin.castSucc a, Fin.castSucc b, Fin.castSucc c} := by
            ext w
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, E₃,
              List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨s, rfl | rfl | rfl, hw⟩ <;>
                simp only [Finset.mem_insert, Finset.mem_singleton] at hw <;> tauto
            · rintro (rfl | rfl | rfl)
              · exact ⟨{Fin.castSucc a, Fin.castSucc b}, Or.inl rfl, by simp⟩
              · exact ⟨{Fin.castSucc b, Fin.castSucc c}, Or.inr (Or.inl rfl), by simp⟩
              · exact ⟨{Fin.castSucc c, Fin.castSucc a}, Or.inr (Or.inr rfl), by simp⟩
          rw [hV₃]
          refine ⟨⟨⟨Fin.castSucc a, by simp⟩, ?_⟩, ?_⟩
          · intro u hu v hv
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
            rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
            · exact .refl
            · exact Relation.ReflTransGen.single
                ⟨{Fin.castSucc a, Fin.castSucc b}, by simp [E₃], by simp, by simp⟩
            · exact Relation.ReflTransGen.single
                ⟨{Fin.castSucc c, Fin.castSucc a}, by simp [E₃], by simp, by simp⟩
            · exact Relation.ReflTransGen.single
                ⟨{Fin.castSucc a, Fin.castSucc b}, by simp [E₃], by simp, by simp⟩
            · exact .refl
            · exact Relation.ReflTransGen.single
                ⟨{Fin.castSucc b, Fin.castSucc c}, by simp [E₃], by simp, by simp⟩
            · exact Relation.ReflTransGen.single
                ⟨{Fin.castSucc c, Fin.castSucc a}, by simp [E₃], by simp, by simp⟩
            · exact Relation.ReflTransGen.single
                ⟨{Fin.castSucc b, Fin.castSucc c}, by simp [E₃], by simp, by simp⟩
            · exact .refl
          · intro u hu
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl
            · simp [E₃, hab, hca.symm]
            · simp [E₃, hab.symm, hbc]
            · simp [E₃, hca, hbc.symm]
        have hLkBisect : ∀ (E : List (Finset (Fin N))) (y z : Fin N),
            y ≠ z → ({y, z} : Finset (Fin N)) ∈ E →
            (let V := Finset.univ.filter (fun u => ∃ s ∈ E, u ∈ s)
             IsSimpleGraphConn V E ∧ ∀ u ∈ V, (E.filter (fun s => decide (u ∈ s))).length = 2) →
            let E_mod := ((E.erase {y, z}).map (fun s => s.image Fin.castSucc)) ++
              [{v_last, Fin.castSucc y}, {v_last, Fin.castSucc z}]
            let V_mod := Finset.univ.filter (fun u => ∃ s ∈ E_mod, u ∈ s)
            IsSimpleGraphConn V_mod E_mod ∧
            ∀ u ∈ V_mod, (E_mod.filter (fun s => decide (u ∈ s))).length = 2 := by
          intro E y z hyz hyz_mem ⟨hConn, hDeg⟩
          dsimp only
          set V := Finset.univ.filter (fun u : Fin N => ∃ s ∈ E, u ∈ s)
          set E_mod := ((E.erase {y, z}).map (fun s => s.image Fin.castSucc)) ++
            [{v_last, Fin.castSucc y}, {v_last, Fin.castSucc z}]
          have hy_V : y ∈ V := by
            simp only [V, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨{y, z}, hyz_mem, by simp⟩
          have hz_V : z ∈ V := by
            simp only [V, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨{y, z}, hyz_mem, by simp⟩
          have hVMod : Finset.univ.filter (fun w : Fin (N + 1) => ∃ s ∈ E_mod, w ∈ s) =
              insert v_last (V.image Fin.castSucc) := by
            ext w
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, E_mod, List.mem_append,
              List.mem_map, List.mem_cons, List.not_mem_nil, or_false,
              Finset.mem_insert, Finset.mem_image]
            constructor
            · rintro ⟨s, ⟨t, ht_er, rfl⟩ | rfl | rfl, hw⟩
              · rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
                exact Or.inr ⟨u, by simp [V]; exact ⟨t, List.mem_of_mem_erase ht_er, hu⟩, rfl⟩
              · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr ⟨y, hy_V, rfl⟩
              · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr ⟨z, hz_V, rfl⟩
            · rintro (rfl | ⟨u, hu_V, rfl⟩)
              · exact ⟨{v_last, Fin.castSucc y}, Or.inr (Or.inl rfl), by simp⟩
              · by_cases huy : u = y
                · subst huy
                  exact ⟨{v_last, Fin.castSucc u}, Or.inr (Or.inl rfl), by simp⟩
                · by_cases huz : u = z
                  · subst huz
                    exact ⟨{v_last, Fin.castSucc u}, Or.inr (Or.inr rfl), by simp⟩
                  · have hu_ex : ∃ t ∈ E, u ∈ t := by simpa [V] using hu_V
                    rcases hu_ex with ⟨t, ht_E, hut⟩
                    have ht_ne : t ≠ {y, z} := by
                      intro hEq; rw [hEq] at hut; simp [huy, huz] at hut
                    exact ⟨t.image Fin.castSucc,
                      Or.inl ⟨t, (List.mem_erase_of_ne ht_ne).mpr ht_E, rfl⟩,
                      Finset.mem_image_of_mem _ hut⟩
          rw [hVMod]
          have hy_last_adj : Relation.ReflTransGen (fun p q => ∃ s ∈ E_mod, p ∈ s ∧ q ∈ s)
              (Fin.castSucc y) v_last ∧
              Relation.ReflTransGen (fun p q => ∃ s ∈ E_mod, p ∈ s ∧ q ∈ s)
              v_last (Fin.castSucc y) :=
            ⟨Relation.ReflTransGen.single ⟨{v_last, Fin.castSucc y},
              List.mem_append_right _ (by simp), by simp, by simp⟩,
             Relation.ReflTransGen.single ⟨{v_last, Fin.castSucc y},
              List.mem_append_right _ (by simp), by simp, by simp⟩⟩
          have hz_last_adj : Relation.ReflTransGen (fun p q => ∃ s ∈ E_mod, p ∈ s ∧ q ∈ s)
              (Fin.castSucc z) v_last ∧
              Relation.ReflTransGen (fun p q => ∃ s ∈ E_mod, p ∈ s ∧ q ∈ s)
              v_last (Fin.castSucc z) :=
            ⟨Relation.ReflTransGen.single ⟨{v_last, Fin.castSucc z},
              List.mem_append_right _ (by simp), by simp, by simp⟩,
             Relation.ReflTransGen.single ⟨{v_last, Fin.castSucc z},
              List.mem_append_right _ (by simp), by simp, by simp⟩⟩
          have hLiftOld : ∀ u v : Fin N,
              Relation.ReflTransGen (fun p q => ∃ s ∈ E, p ∈ s ∧ q ∈ s) u v →
              Relation.ReflTransGen (fun p q => ∃ s ∈ E_mod, p ∈ s ∧ q ∈ s)
                (Fin.castSucc u) (Fin.castSucc v) := by
            intro u v huv
            induction huv with
            | refl => exact .refl
            | tail _ hadj ih =>
              rcases hadj with ⟨s, hs, hp, hq⟩
              by_cases hseq : s = {y, z}
              · subst hseq
                simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
                rcases hp with hp | hp <;> rcases hq with hq | hq
                · rw [hp] at ih; rw [hq]; exact ih
                · rw [hp] at ih; rw [hq]; exact ih.trans (hy_last_adj.1.trans hz_last_adj.2)
                · rw [hp] at ih; rw [hq]; exact ih.trans (hz_last_adj.1.trans hy_last_adj.2)
                · rw [hp] at ih; rw [hq]; exact ih
              · refine ih.tail ⟨s.image Fin.castSucc,
                  List.mem_append_left _ (List.mem_map_of_mem ((List.mem_erase_of_ne hseq).mpr hs)),
                  Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hq⟩
          refine ⟨⟨Finset.insert_nonempty _ _, ?_⟩, ?_⟩
          · intro w₁ hw₁ w₂ hw₂
            have hToLast : ∀ w ∈ insert v_last (V.image Fin.castSucc),
                Relation.ReflTransGen (fun p q => ∃ s ∈ E_mod, p ∈ s ∧ q ∈ s) w v_last := by
              intro w hw
              rcases Finset.mem_insert.mp hw with rfl | hw_img
              · exact .refl
              · rcases Finset.mem_image.mp hw_img with ⟨u, hu, rfl⟩
                exact (hLiftOld u y (hConn.2 u hu y hy_V)).trans hy_last_adj.1
            exact (hToLast w₁ hw₁).trans
              (hSymmRTG (fun _ _ ⟨s, hs, h1, h2⟩ => ⟨s, hs, h2, h1⟩) _ _ (hToLast w₂ hw₂))
          · intro w hw
            dsimp only [E_mod]
            rw [List.filter_append, List.length_append]
            rcases Finset.mem_insert.mp hw with rfl | hw_img
            · have hOld0 : (((E.erase {y, z}).map (fun s => s.image Fin.castSucc)).filter
                  (fun s => decide (v_last ∈ s))) = [] := by
                rw [List.filter_eq_nil_iff]
                intro s hs
                simp only [decide_eq_true_eq]
                intro hv
                rcases List.mem_map.mp hs with ⟨t, _, rfl⟩
                rcases Finset.mem_image.mp hv with ⟨u, _, hu_eq⟩
                exact Fin.castSucc_ne_last u hu_eq
              rw [hOld0, List.length_nil, zero_add]
              simp
            · rcases Finset.mem_image.mp hw_img with ⟨u, hu_V, rfl⟩
              rw [List.filter_map]
              have hPred : ((fun s : Finset (Fin (N + 1)) => decide (Fin.castSucc u ∈ s)) ∘
                  (fun s : Finset (Fin N) => s.image Fin.castSucc)) =
                  (fun s : Finset (Fin N) => decide (u ∈ s)) := by
                funext s
                rw [Function.comp_apply, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
                simp only [Finset.mem_image, Fin.castSucc_inj, exists_eq_right]
              rw [hPred, List.length_map, hEraseFilter]
              by_cases huy : u = y
              · subst huy
                have hInFilt : ({u, z} : Finset (Fin N)) ∈ E.filter (fun s => decide (u ∈ s)) :=
                  List.mem_filter.mpr ⟨hyz_mem, decide_eq_true (by simp)⟩
                have hLenEr := List.length_erase_add_one hInFilt
                rw [hDeg u hu_V] at hLenEr
                have hSuf1 : ([({v_last, Fin.castSucc u} : Finset (Fin (N + 1))),
                    {v_last, Fin.castSucc z}].filter
                    (fun s => decide (Fin.castSucc u ∈ s))).length = 1 := by
                  simp [v_last, Fin.castSucc_ne_last, hyz]
                omega
              · by_cases huz : u = z
                · subst huz
                  have hInFilt : ({y, u} : Finset (Fin N)) ∈ E.filter (fun s => decide (u ∈ s)) :=
                    List.mem_filter.mpr ⟨hyz_mem, decide_eq_true (by simp)⟩
                  have hLenEr := List.length_erase_add_one hInFilt
                  rw [hDeg u hu_V] at hLenEr
                  have hSuf1 : ([({v_last, Fin.castSucc y} : Finset (Fin (N + 1))),
                      {v_last, Fin.castSucc u}].filter
                      (fun s => decide (Fin.castSucc u ∈ s))).length = 1 := by
                    simp [v_last, Fin.castSucc_ne_last, hyz.symm]
                  omega
                · have hNotInFilt : ({y, z} : Finset (Fin N)) ∉ E.filter (fun s => decide (u ∈ s)) := by
                    intro hm
                    have hu_yz := of_decide_eq_true (List.mem_filter.mp hm).2
                    simp [huy, huz] at hu_yz
                  rw [hEraseNotMem _ _ hNotInFilt, hDeg u hu_V]
                  have hSuf0 : ([({v_last, Fin.castSucc y} : Finset (Fin (N + 1))),
                      {v_last, Fin.castSucc z}].filter
                      (fun s => decide (Fin.castSucc u ∈ s))).length = 0 := by
                    simp [v_last, Fin.castSucc_ne_last, huy, huz]
                  omega
        refine ⟨fun hNil => List.ne_nil_of_mem hf₁_in hNil, hTrisPlusNodup, ?_, ?_, ?_⟩
        · intro g hg
          rcases List.mem_append.mp (hPerm.mem_iff.mp hg) with hg_old | hg_new
          · rcases List.mem_map.mp hg_old with ⟨f, hf_er, rfl⟩
            rw [Finset.card_image_of_injective f hInj]
            exact hCard3 f (List.mem_of_mem_erase hf_er)
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg_new
            rcases hg_new with rfl | rfl | rfl
            · exact hNewCard3 a b hab
            · exact hNewCard3 b c hbc
            · exact hNewCard3 c a hca
        · intro e_p hep
          rw [hE] at hep
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_insert,
            Finset.mem_singleton] at hep
          rcases hep with ⟨e, he, rfl⟩ | rfl | rfl | rfl
          · have he_card : e.card = 2 := by
              simp only [surf2Edges, Finset.mem_filter] at he; exact he.2.1
            rw [hOldMult e he_card]
            exact hEdge2 e he
          · exact hSpokeMult a (Or.inl rfl)
          · exact hSpokeMult b (Or.inr (Or.inl rfl))
          · exact hSpokeMult c (Or.inr (Or.inr rfl))
        · intro w hw
          rw [hV] at hw
          dsimp only
          let M_rhs := ((tris.erase f₀).map (fun f => f.image Fin.castSucc)) ++ [f₁, f₂, f₃]
          have hPermToPlus : ∀ E_cand : List (Finset (Fin (N + 1))),
              List.Perm E_cand ((M_rhs.filter (fun g => decide (w ∈ g))).map (fun g => g \ {w})) →
              List.Perm E_cand ((tris_plus.filter (fun g => decide (w ∈ g))).map (fun g => g \ {w})) := by
            intro E_cand hP
            exact hP.trans (((hPerm.symm.filter _).map _))
          rcases Finset.mem_insert.mp hw with rfl | hw_img
          · have hRhsLast : ((M_rhs.filter (fun g => decide (v_last ∈ g))).map
                (fun g => g \ {v_last})) =
                [{Fin.castSucc a, Fin.castSucc b},
                 {Fin.castSucc b, Fin.castSucc c},
                 {Fin.castSucc c, Fin.castSucc a}] := by
              dsimp only [M_rhs]
              rw [List.filter_append, List.map_append]
              have hOld0 : (((tris.erase f₀).map (fun f => f.image Fin.castSucc)).filter
                  (fun g => decide (v_last ∈ g))) = [] := by
                rw [List.filter_eq_nil_iff]
                intro g hg
                simp only [decide_eq_true_eq]
                intro hv
                rcases List.mem_map.mp hg with ⟨f, _, rfl⟩
                rcases Finset.mem_image.mp hv with ⟨u, _, hu_eq⟩
                exact Fin.castSucc_ne_last u hu_eq
              rw [hOld0, List.map_nil, List.nil_append]
              have hSdiff : ∀ x y : Fin N,
                  ({v_last, Fin.castSucc x, Fin.castSucc y} : Finset (Fin (N + 1))) \ {v_last} =
                    {Fin.castSucc x, Fin.castSucc y} := by
                intro x y
                ext u
                simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨rfl | rfl | rfl, hne⟩
                  · exact absurd rfl hne
                  · exact Or.inl rfl
                  · exact Or.inr rfl
                · rintro (rfl | rfl)
                  · exact ⟨Or.inr (Or.inl rfl), Fin.castSucc_ne_last x⟩
                  · exact ⟨Or.inr (Or.inr rfl), Fin.castSucc_ne_last y⟩
              simp [f₁, f₂, f₃, hSdiff]
            refine hLkPerm _ _ (hPermToPlus _ ?_) hLkCycle3
            rw [hRhsLast]
          · rcases Finset.mem_image.mp hw_img with ⟨v, hv, rfl⟩
            have hPreEq : (((tris.erase f₀).map (fun f => f.image Fin.castSucc)).filter
                (fun g => decide (Fin.castSucc v ∈ g))).map (fun g => g \ {Fin.castSucc v}) =
                (((tris.filter (fun f => decide (v ∈ f))).erase f₀).map
                  (fun f => f \ {v})).map (fun s => s.image Fin.castSucc) := by
              rw [List.filter_map]
              have hPred : ((fun g : Finset (Fin (N + 1)) => decide (Fin.castSucc v ∈ g)) ∘
                  (fun f : Finset (Fin N) => f.image Fin.castSucc)) =
                  (fun f : Finset (Fin N) => decide (v ∈ f)) := by
                funext f
                rw [Function.comp_apply, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
                simp only [Finset.mem_image, Fin.castSucc_inj, exists_eq_right]
              rw [hPred, hEraseFilter, List.map_map, List.map_map]
              congr 1
              funext f
              exact hImageSdiff f v
            by_cases hvf₀ : v ∈ f₀
            · have hCaseVert : ∀ (y z : Fin N),
                  f₀ = {v, y, z} → v ≠ y → y ≠ z → z ≠ v →
                  List.Perm
                    (([f₁, f₂, f₃].filter (fun g => decide (Fin.castSucc v ∈ g))).map
                      (fun g => g \ {Fin.castSucc v}))
                    [{v_last, Fin.castSucc y}, {v_last, Fin.castSucc z}] →
                  (let lkEdges := (tris_plus.filter (fun g => decide (Fin.castSucc v ∈ g))).map
                    (fun g => g \ {Fin.castSucc v})
                   let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
                   IsSimpleGraphConn lkVerts lkEdges ∧
                   ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) := by
                intro y z hf₀_xyz hvy hyz hzv hSufPerm
                let lk_v := (tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
                have hv_f₀ : v ∈ f₀ := by rw [hf₀_xyz]; simp
                have hf₀_sdiff : f₀ \ {v} = {y, z} := by
                  rw [hf₀_xyz]
                  ext u
                  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro ⟨rfl | rfl | rfl, hne⟩
                    · exact absurd rfl hne
                    · exact Or.inl rfl
                    · exact Or.inr rfl
                  · rintro (rfl | rfl)
                    · exact ⟨Or.inr (Or.inl rfl), hvy.symm⟩
                    · exact ⟨Or.inr (Or.inr rfl), hzv⟩
                have hyz_in_lk : ({y, z} : Finset (Fin N)) ∈ lk_v := by
                  rw [← hf₀_sdiff]
                  exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hf₀_in, decide_eq_true hv_f₀⟩)
                have hAllV : ∀ f ∈ tris.filter (fun f => decide (v ∈ f)), v ∈ f :=
                  fun f hf => of_decide_eq_true (List.mem_filter.mp hf).2
                have hPreLk : (((tris.filter (fun f => decide (v ∈ f))).erase f₀).map
                    (fun f => f \ {v})) = lk_v.erase {y, z} := by
                  rw [hMapSdiffErase _ v f₀ hAllV hv_f₀, hf₀_sdiff]
                have hM_perm : List.Perm
                    (((lk_v.erase {y, z}).map (fun s => s.image Fin.castSucc)) ++
                      [{v_last, Fin.castSucc y}, {v_last, Fin.castSucc z}])
                    ((M_rhs.filter (fun g => decide (Fin.castSucc v ∈ g))).map
                      (fun g => g \ {Fin.castSucc v})) := by
                  dsimp only [M_rhs]
                  rw [List.filter_append, List.map_append, hPreEq, hPreLk]
                  exact List.Perm.append List.Perm.rfl hSufPerm.symm
                exact hLkPerm _ _ (hPermToPlus _ hM_perm) (hLkBisect lk_v y z hyz hyz_in_lk (hLinks v hv))
              have hTriSdiff1 : ∀ x y : Fin N, x ≠ y →
                  ({v_last, Fin.castSucc x, Fin.castSucc y} : Finset (Fin (N + 1))) \ {Fin.castSucc x} =
                    {v_last, Fin.castSucc y} := by
                intro x y hxy
                ext u
                simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨rfl | h1 | rfl, hne⟩
                  · exact Or.inl rfl
                  · exact absurd h1 hne
                  · exact Or.inr rfl
                · rintro (rfl | rfl)
                  · exact ⟨Or.inl rfl, (Fin.castSucc_ne_last x).symm⟩
                  · exact ⟨Or.inr (Or.inr rfl), Fin.castSucc_inj.not.mpr hxy.symm⟩
              have hTriSdiff2 : ∀ x y : Fin N, x ≠ y →
                  ({v_last, Fin.castSucc y, Fin.castSucc x} : Finset (Fin (N + 1))) \ {Fin.castSucc x} =
                    {v_last, Fin.castSucc y} := by
                intro x y hxy
                have hEqSet : ({v_last, Fin.castSucc y, Fin.castSucc x} : Finset (Fin (N + 1))) =
                    {v_last, Fin.castSucc x, Fin.castSucc y} := by
                  ext u; simp; tauto
                rw [hEqSet]
                exact hTriSdiff1 x y hxy
              simp only [f₀, Finset.mem_insert, Finset.mem_singleton] at hvf₀
              rcases hvf₀ with rfl | rfl | rfl
              · refine hCaseVert b c rfl hab hbc hca ?_
                have hEqSuf : (([f₁, f₂, f₃].filter (fun g => decide (Fin.castSucc v ∈ g))).map
                    (fun g => g \ {Fin.castSucc v})) =
                    [{v_last, Fin.castSucc b}, {v_last, Fin.castSucc c}] := by
                  simp [f₁, f₂, f₃, v_last, Fin.castSucc_ne_last, hab, hca.symm,
                    hTriSdiff1 v b hab, hTriSdiff2 v c hca.symm]
                rw [hEqSuf]
              · have hf₀_bca : f₀ = {v, c, a} := by ext u; simp [f₀]; tauto
                refine hCaseVert c a hf₀_bca hbc hca hab ?_
                have hEqSuf : (([f₁, f₂, f₃].filter (fun g => decide (Fin.castSucc v ∈ g))).map
                    (fun g => g \ {Fin.castSucc v})) =
                    [{v_last, Fin.castSucc a}, {v_last, Fin.castSucc c}] := by
                  simp [f₁, f₂, f₃, v_last, Fin.castSucc_ne_last, hab.symm, hbc,
                    hTriSdiff2 v a hab.symm, hTriSdiff1 v c hbc]
                rw [hEqSuf]
                exact List.Perm.swap _ _ []
              · have hf₀_cab : f₀ = {v, a, b} := by ext u; simp [f₀]; tauto
                refine hCaseVert a b hf₀_cab hca hab hbc ?_
                have hEqSuf : (([f₁, f₂, f₃].filter (fun g => decide (Fin.castSucc v ∈ g))).map
                    (fun g => g \ {Fin.castSucc v})) =
                    [{v_last, Fin.castSucc b}, {v_last, Fin.castSucc a}] := by
                  simp [f₁, f₂, f₃, v_last, Fin.castSucc_ne_last, hca, hbc.symm,
                    hTriSdiff2 v b hbc.symm, hTriSdiff1 v a hca]
                rw [hEqSuf]
                exact List.Perm.swap _ _ []
            · have hf₀_not_v : f₀ ∉ tris.filter (fun f => decide (v ∈ f)) := by
                intro hm
                exact hvf₀ (of_decide_eq_true (List.mem_filter.mp hm).2)
              have hSuf0 : ([f₁, f₂, f₃].filter (fun g => decide (Fin.castSucc v ∈ g))) = [] := by
                have hv_ne : v ≠ a ∧ v ≠ b ∧ v ≠ c := by
                  simpa [f₀] using hvf₀
                simp [f₁, f₂, f₃, v_last, Fin.castSucc_ne_last, hv_ne.1, hv_ne.2.1, hv_ne.2.2]
              have hEqRhs : ((M_rhs.filter (fun g => decide (Fin.castSucc v ∈ g))).map
                  (fun g => g \ {Fin.castSucc v})) =
                  (((tris.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})).map
                    (fun s => s.image Fin.castSucc)) := by
                dsimp only [M_rhs]
                rw [List.filter_append, List.map_append, hPreEq, hEraseNotMem _ _ hf₀_not_v,
                    hSuf0, List.map_nil, List.append_nil]
              refine hLkPerm _ _ (hPermToPlus _ ?_) (hLkCast _ (hLinks v hv))
              rw [hEqRhs]
      · rintro hCarFn ⟨_, _, hCard3, hEdge12, hBdryNe, hVConn, hDual, hHomeo⟩
        have hCar := hCarFn hCard3
        refine ⟨fun hNil => List.ne_nil_of_mem hf₁_in hNil, hTrisPlusNodup, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro g hg
          rcases List.mem_append.mp (hPerm.mem_iff.mp hg) with hg_old | hg_new
          · rcases List.mem_map.mp hg_old with ⟨f, hf_er, rfl⟩
            rw [Finset.card_image_of_injective f hInj]
            exact hCard3 f (List.mem_of_mem_erase hf_er)
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg_new
            rcases hg_new with rfl | rfl | rfl
            · exact hNewCard3 a b hab
            · exact hNewCard3 b c hbc
            · exact hNewCard3 c a hca
        · intro e_p hep
          rw [hE] at hep
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_insert,
            Finset.mem_singleton] at hep
          rcases hep with ⟨e, he, rfl⟩ | rfl | rfl | rfl
          · have he_card : e.card = 2 := by
              simp only [surf2Edges, Finset.mem_filter] at he; exact he.2.1
            rw [hOldMult e he_card]
            exact hEdge12 e he
          · exact Or.inr (hSpokeMult a (Or.inl rfl))
          · exact Or.inr (hSpokeMult b (Or.inr (Or.inl rfl)))
          · exact Or.inr (hSpokeMult c (Or.inr (Or.inr rfl)))
        · rcases hBdryNe with ⟨e₀, he₀⟩
          obtain ⟨he₀_edge, he₀_len⟩ := Finset.mem_filter.mp he₀
          have he₀_card : e₀.card = 2 := by
            simp only [surf2Edges, Finset.mem_filter] at he₀_edge; exact he₀_edge.2.1
          refine ⟨e₀.image Fin.castSucc, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
          · rw [hE]
            exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ he₀_edge)
          · rw [hOldMult e₀ he₀_card]
            exact he₀_len
        · rw [hV]
          have ha_V : a ∈ surf2Verts N tris := by
            simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨f₀, hf₀_in, by simp [f₀]⟩
          have hLastF₀ : ∀ x ∈ f₀,
              Relation.ReflTransGen (fun p q => ∃ g ∈ tris_plus, p ∈ g ∧ q ∈ g)
                v_last (Fin.castSucc x) ∧
              Relation.ReflTransGen (fun p q => ∃ g ∈ tris_plus, p ∈ g ∧ q ∈ g)
                (Fin.castSucc x) v_last := by
            intro x hx
            simp only [f₀, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl
            · exact ⟨Relation.ReflTransGen.single ⟨f₁, hf₁_in, by simp [f₁], by simp [f₁]⟩,
                     Relation.ReflTransGen.single ⟨f₁, hf₁_in, by simp [f₁], by simp [f₁]⟩⟩
            · exact ⟨Relation.ReflTransGen.single ⟨f₁, hf₁_in, by simp [f₁], by simp [f₁]⟩,
                     Relation.ReflTransGen.single ⟨f₁, hf₁_in, by simp [f₁], by simp [f₁]⟩⟩
            · exact ⟨Relation.ReflTransGen.single ⟨f₂, hf₂_in, by simp [f₂], by simp [f₂]⟩,
                     Relation.ReflTransGen.single ⟨f₂, hf₂_in, by simp [f₂], by simp [f₂]⟩⟩
          have hLiftV : ∀ u v : Fin N,
              Relation.ReflTransGen (fun p q => ∃ f ∈ tris, p ∈ f ∧ q ∈ f) u v →
              Relation.ReflTransGen (fun p q => ∃ g ∈ tris_plus, p ∈ g ∧ q ∈ g)
                (Fin.castSucc u) (Fin.castSucc v) := by
            intro u v huv
            induction huv with
            | refl => exact .refl
            | tail _ hadj ih =>
              rcases hadj with ⟨f, hf, hp, hq⟩
              by_cases hfeq : f = f₀
              · subst hfeq
                exact ih.trans ((hLastF₀ _ hp).2.trans (hLastF₀ _ hq).1)
              · refine ih.tail ⟨f.image Fin.castSucc,
                  hPerm.mem_iff.mpr (List.mem_append_left _
                    (List.mem_map_of_mem ((List.mem_erase_of_ne hfeq).mpr hf))),
                  Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hq⟩
          refine ⟨Finset.insert_nonempty _ _, ?_⟩
          intro w₁ hw₁ w₂ hw₂
          have hToLast : ∀ w ∈ insert v_last ((surf2Verts N tris).image Fin.castSucc),
              Relation.ReflTransGen (fun p q => ∃ g ∈ tris_plus, p ∈ g ∧ q ∈ g) w v_last := by
            intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hw_img
            · exact .refl
            · rcases Finset.mem_image.mp hw_img with ⟨u, hu, rfl⟩
              exact (hLiftV u a (hVConn.2 u hu a ha_V)).trans (hLastF₀ a (by simp [f₀])).2
          exact (hToLast w₁ hw₁).trans
            (hSymmRTG (fun _ _ ⟨g, hg, h1, h2⟩ => ⟨g, hg, h2, h1⟩) _ _ (hToLast w₂ hw₂))
        · let Dual_p := fun x y : Finset (Fin (N + 1)) =>
            x ∈ tris_plus ∧ y ∈ tris_plus ∧ (x ∩ y).card = 2
          have hDualSymm : ∀ x y, Relation.ReflTransGen Dual_p x y →
              Relation.ReflTransGen Dual_p y x :=
            hSymmRTG (fun x y ⟨hx, hy, hc⟩ => ⟨hy, hx, by rwa [Finset.inter_comm]⟩)
          have hf₂_f₁ : Relation.ReflTransGen Dual_p f₂ f₁ := by
            refine Relation.ReflTransGen.single ⟨hf₂_in, hf₁_in, ?_⟩
            have hInter : f₂ ∩ f₁ = {v_last, Fin.castSucc b} := by
              ext w
              simp only [f₁, f₂, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl | rfl, h2⟩
                · exact Or.inl rfl
                · exact Or.inr rfl
                · exfalso
                  rcases h2 with hlast | ha' | hb'
                  · exact Fin.castSucc_ne_last c hlast
                  · exact hca (Fin.castSucc_injective N ha')
                  · exact hbc.symm (Fin.castSucc_injective N hb')
              · rintro (rfl | rfl) <;> simp
            rw [hInter]
            exact Finset.card_pair (Fin.castSucc_ne_last b).symm
          have hf₃_f₁ : Relation.ReflTransGen Dual_p f₃ f₁ := by
            refine Relation.ReflTransGen.single ⟨hf₃_in, hf₁_in, ?_⟩
            have hInter : f₃ ∩ f₁ = {v_last, Fin.castSucc a} := by
              ext w
              simp only [f₁, f₃, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl | rfl, h2⟩
                · exact Or.inl rfl
                · exfalso
                  rcases h2 with hlast | ha' | hb'
                  · exact Fin.castSucc_ne_last c hlast
                  · exact hca (Fin.castSucc_injective N ha')
                  · exact hbc.symm (Fin.castSucc_injective N hb')
                · exact Or.inr rfl
              · rintro (rfl | rfl) <;> simp
            rw [hInter]
            exact Finset.card_pair (Fin.castSucc_ne_last a).symm
          let rep : Finset (Fin N) → Finset (Fin (N + 1)) :=
            fun h => if h = f₀ then f₁ else h.image Fin.castSucc
          have hInterSubTri : ∀ (p : Finset (Fin N)) (x y : Fin N),
              x ≠ y → ({x, y} : Finset (Fin N)) ⊆ p →
              ((p.image Fin.castSucc) ∩ ({v_last, Fin.castSucc x, Fin.castSucc y} :
                Finset (Fin (N + 1)))).card = 2 := by
            intro p x y hxy hsub
            have hEq : (p.image Fin.castSucc) ∩ {v_last, Fin.castSucc x, Fin.castSucc y} =
                {Fin.castSucc x, Fin.castSucc y} := by
              ext w
              simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_insert,
                Finset.mem_singleton]
              constructor
              · rintro ⟨⟨u, _, rfl⟩, hlast | hx | hy⟩
                · exact absurd hlast (Fin.castSucc_ne_last u)
                · exact Or.inl hx
                · exact Or.inr hy
              · rintro (rfl | rfl)
                · exact ⟨⟨x, hsub (by simp), rfl⟩, Or.inr (Or.inl rfl)⟩
                · exact ⟨⟨y, hsub (by simp), rfl⟩, Or.inr (Or.inr rfl)⟩
            rw [hEq]
            exact Finset.card_pair (Fin.castSucc_inj.not.mpr hxy)
          have hStepToF₀ : ∀ p ∈ tris, p ≠ f₀ → (p ∩ f₀).card = 2 →
              Relation.ReflTransGen Dual_p (p.image Fin.castSucc) f₁ := by
            intro p hp hp_ne hc
            have hp_in : p.image Fin.castSucc ∈ tris_plus :=
              hPerm.mem_iff.mpr (List.mem_append_left _
                (List.mem_map_of_mem ((List.mem_erase_of_ne hp_ne).mpr hp)))
            have he_sub_f₀ : p ∩ f₀ ⊆ f₀ := Finset.inter_subset_right
            have he_sub_p : p ∩ f₀ ⊆ p := Finset.inter_subset_left
            rcases hTwoSubF₀ (p ∩ f₀) hc he_sub_f₀ with hab_eq | hbc_eq | hca_eq
            · rw [hab_eq] at he_sub_p
              exact Relation.ReflTransGen.single
                ⟨hp_in, hf₁_in, hInterSubTri p a b hab he_sub_p⟩
            · rw [hbc_eq] at he_sub_p
              exact (Relation.ReflTransGen.single
                ⟨hp_in, hf₂_in, hInterSubTri p b c hbc he_sub_p⟩).trans hf₂_f₁
            · rw [hca_eq] at he_sub_p
              exact (Relation.ReflTransGen.single
                ⟨hp_in, hf₃_in, hInterSubTri p c a hca he_sub_p⟩).trans hf₃_f₁
          have hStepRep : ∀ p q : Finset (Fin N),
              (p ∈ tris ∧ q ∈ tris ∧ (p ∩ q).card = 2) →
              Relation.ReflTransGen Dual_p (rep p) (rep q) := by
            rintro p q ⟨hp, hq, hc⟩
            by_cases hp0 : p = f₀ <;> by_cases hq0 : q = f₀
            · simp [rep, hp0, hq0]; exact .refl
            · subst hp0
              simp only [rep, ↓reduceIte, hq0]
              rw [Finset.inter_comm] at hc
              exact hDualSymm _ _ (hStepToF₀ q hq hq0 hc)
            · subst hq0
              simp only [rep, hp0, ↓reduceIte]
              exact hStepToF₀ p hp hp0 hc
            · simp only [rep, hp0, hq0, ↓reduceIte]
              refine Relation.ReflTransGen.single
                ⟨hPerm.mem_iff.mpr (List.mem_append_left _
                  (List.mem_map_of_mem ((List.mem_erase_of_ne hp0).mpr hp))),
                 hPerm.mem_iff.mpr (List.mem_append_left _
                  (List.mem_map_of_mem ((List.mem_erase_of_ne hq0).mpr hq))), ?_⟩
              rw [← Finset.image_inter p q hInj, Finset.card_image_of_injective _ hInj]
              exact hc
          have hAllToF₁ : ∀ g ∈ tris_plus, Relation.ReflTransGen Dual_p g f₁ := by
            intro g hg
            rcases List.mem_append.mp (hPerm.mem_iff.mp hg) with hg_old | hg_new
            · rcases List.mem_map.mp hg_old with ⟨h, hh_er, rfl⟩
              obtain ⟨hh_ne, hh⟩ := hNodup.mem_erase_iff.mp hh_er
              have hOldRel := hDual h hh f₀ hf₀_in
              have hLift : ∀ u v : Finset (Fin N),
                  Relation.ReflTransGen (fun x y => x ∈ tris ∧ y ∈ tris ∧ (x ∩ y).card = 2) u v →
                  Relation.ReflTransGen Dual_p (rep u) (rep v) := by
                intro u v huv
                induction huv with
                | refl => exact .refl
                | tail _ hadj ih => exact ih.trans (hStepRep _ _ hadj)
              have hRes := hLift h f₀ hOldRel
              simpa [rep, hh_ne] using hRes
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg_new
              rcases hg_new with rfl | rfl | rfl
              · exact .refl
              · exact hf₂_f₁
              · exact hf₃_f₁
          intro g₁ hg₁ g₂ hg₂
          exact (hAllToF₁ g₁ hg₁).trans (hDualSymm _ _ (hAllToF₁ g₂ hg₂))
        · exact hConjSq _ _ hCar hHomeo
  unfold FC1SPGEqSurf2PatchSpec
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N a b c tris tris_plus hab hbc hca hf₀_not hPerm π_step σ_step
    obtain ⟨hContPi, hContSigma, hLeft, hCar1, _⟩ := hCarrier N a b c hab hbc hca
    obtain ⟨hV, hE, hClosed, hPatch⟩ :=
      (hComb N a b c hab hbc hca hContPi hContSigma hLeft).1 tris tris_plus hf₀_not hPerm
    exact ⟨hV, hE, hCar1 tris tris_plus hf₀_not hPerm, hClosed,
      hPatch (hCar1 tris tris_plus hf₀_not hPerm)⟩
  · intro N a b c tris tris_plus hab hbc hca f₀ v_last f₁ f₂ f₃ π_step σ_step hf₀_in hNodup hPerm
    obtain ⟨hContPi, hContSigma, hLeft, _, hCar2⟩ := hCarrier N a b c hab hbc hca
    obtain ⟨hV, hE, hClosed, hPatch⟩ :=
      (hComb N a b c hab hbc hca hContPi hContSigma hLeft).2 tris tris_plus hf₀_in hNodup hPerm
    exact ⟨hV, hE, hCar2 tris tris_plus hf₀_in hNodup hPerm, hClosed,
      hPatch (hCar2 tris tris_plus hf₀_in hNodup hPerm)⟩
  · classical
    suffices hS4Gen : ∀ (K : ZHCombMan3)
        (tets_plus : List (Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1) × Fin (K.n + 1)))
        (a b c : Fin K.n) (X₀ : Finset (Fin K.n)),
        let K_plus : ZHCombMan3 := { n := K.n + 1, tets := tets_plus }
        let v_last : Fin (K.n + 1) := Fin.last K.n
        let f₀ : Finset (Fin K.n) := {a, b, c}
        let f₁ : Finset (Fin (K.n + 1)) := {v_last, Fin.castSucc a, Fin.castSucc b}
        let f₂ : Finset (Fin (K.n + 1)) := {v_last, Fin.castSucc b, Fin.castSucc c}
        let f₃ : Finset (Fin (K.n + 1)) := {v_last, Fin.castSucc c, Fin.castSucc a}
        (let X₀_plus := X₀.image Fin.castSucc
         List.Perm (fc1SurfTris K_plus X₀_plus)
           ((fc1SurfTris K X₀).map (fun f => f.image Fin.castSucc)) →
         fc1SurfComps K_plus X₀_plus =
           (fc1SurfComps K X₀).image (fun C => C.image Fin.castSucc) ∧
         ∀ C : Finset (Fin K.n),
           List.Perm
             ((fc1SurfTris K_plus X₀_plus).filter (fun f => decide (f ⊆ C.image Fin.castSucc)))
             (((fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C))).map
               (fun f => f.image Fin.castSucc))) ∧
        (let X₀_plus := insert v_last (X₀.image Fin.castSucc)
         let C₀ := fc1CompVerts K X₀ a
         let C₀_plus := insert v_last (C₀.image Fin.castSucc)
         a ≠ b → b ≠ c → c ≠ a →
         f₀ ∈ fc1SurfTris K X₀ →
         List.Perm (fc1SurfTris K_plus X₀_plus)
           ((((fc1SurfTris K X₀).erase f₀).map (fun f => f.image Fin.castSucc)) ++ [f₁, f₂, f₃]) →
         C₀ ∈ fc1SurfComps K X₀ ∧
         f₀ ⊆ C₀ ∧
         (∀ C ∈ fc1SurfComps K X₀, (f₀ ∩ C).Nonempty → C = C₀) ∧
         fc1SurfComps K_plus X₀_plus =
           insert C₀_plus (((fc1SurfComps K X₀).erase C₀).image (fun C => C.image Fin.castSucc)) ∧
         C₀_plus ∉ ((fc1SurfComps K X₀).erase C₀).image (fun C => C.image Fin.castSucc) ∧
         List.Perm
           ((fc1SurfTris K_plus X₀_plus).filter (fun f => decide (f ⊆ C₀_plus)))
           (((((fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C₀))).erase f₀).map
             (fun f => f.image Fin.castSucc)) ++ [f₁, f₂, f₃]) ∧
         ∀ C ∈ (fc1SurfComps K X₀).erase C₀,
           List.Perm
             ((fc1SurfTris K_plus X₀_plus).filter (fun f => decide (f ⊆ C.image Fin.castSucc)))
             (((fc1SurfTris K X₀).filter (fun f => decide (f ⊆ C))).map
               (fun f => f.image Fin.castSucc))) by
      intro K a b c X₀
      exact hS4Gen K (fc1spgStellarTri K a b c).tets a b c X₀
    intro K tets_plus a b c X₀ K_plus v_last f₀ f₁ f₂ f₃
    have hReflSymm : ∀ {M : ℕ} (L : List (Finset (Fin M))) (u v : Fin M),
        Relation.ReflTransGen (fc1SurfAdj L) u v →
        Relation.ReflTransGen (fc1SurfAdj L) v u := by
      intro M L u v huv
      induction huv with
      | refl => exact .refl
      | tail _ hadj ih =>
        rcases hadj with ⟨g, hg, h1, h2⟩
        exact (Relation.ReflTransGen.single ⟨g, hg, h2, h1⟩).trans ih
    have hCompEqIff : ∀ (M : ZHCombMan3) (Y : Finset (Fin M.n)) (u v : Fin M.n),
        Relation.ReflTransGen (fc1SurfAdj (fc1SurfTris M Y)) u v →
        fc1CompVerts M Y u = fc1CompVerts M Y v := by
      intro M Y u v huv
      have hvu := hReflSymm (fc1SurfTris M Y) u v huv
      ext x
      simp only [fc1CompVerts, Finset.mem_filter]
      exact ⟨fun ⟨hx, hux⟩ => ⟨hx, hvu.trans hux⟩,
             fun ⟨hx, hvx⟩ => ⟨hx, huv.trans hvx⟩⟩
    have hSurfTrisSub : ∀ (M : ZHCombMan3) (Y : Finset (Fin M.n)) (f : Finset (Fin M.n)),
        f ∈ fc1SurfTris M Y → f ⊆ Y := by
      intro M Y f hf
      have hmem := (List.mem_filter.mp hf).1
      rw [Finset.mem_toList, Finset.mem_powersetCard] at hmem
      exact hmem.1
    refine ⟨?_, ?_⟩
    · intro X₀_plus hPerm
      let tris := fc1SurfTris K X₀
      let tris_plus := fc1SurfTris K_plus X₀_plus
      have hAdjFwd : ∀ u v : Fin K.n,
          Relation.ReflTransGen (fc1SurfAdj tris) u v →
          Relation.ReflTransGen (fc1SurfAdj tris_plus) (Fin.castSucc u) (Fin.castSucc v) := by
        intro u v huv
        induction huv with
        | refl => exact .refl
        | tail _ hadj ih =>
          rcases hadj with ⟨f, hf, h1, h2⟩
          refine ih.tail ⟨f.image Fin.castSucc,
            hPerm.mem_iff.mpr (List.mem_map_of_mem hf),
            Finset.mem_image_of_mem _ h1, Finset.mem_image_of_mem _ h2⟩
      have hAdjBwdAux : ∀ w₁ w₂ : Fin (K.n + 1),
          Relation.ReflTransGen (fc1SurfAdj tris_plus) w₁ w₂ →
          ∀ u v : Fin K.n, w₁ = Fin.castSucc u → w₂ = Fin.castSucc v →
            Relation.ReflTransGen (fc1SurfAdj tris) u v := by
        intro w₁ w₂ hw
        refine Relation.ReflTransGen.head_induction_on hw ?_ ?_
        · intro u v hu hv
          have huv : u = v := Fin.castSucc_injective K.n (hu.symm.trans hv)
          exact huv ▸ .refl
        · intro a_p b_p hadj _ ih u v ha hv
          rcases hadj with ⟨g, hg, h1, h2⟩
          rcases List.mem_map.mp (hPerm.mem_iff.mp hg) with ⟨f, hf, rfl⟩
          rcases Finset.mem_image.mp h1 with ⟨x, hx, hx_eq⟩
          rcases Finset.mem_image.mp h2 with ⟨y, hy, hy_eq⟩
          have hxu : x = u := Fin.castSucc_injective K.n (hx_eq.trans ha)
          subst hxu
          exact (Relation.ReflTransGen.single ⟨f, hf, hx, hy⟩).trans (ih y v hy_eq.symm hv)
      have hCompMap : ∀ v : Fin K.n,
          fc1CompVerts K_plus X₀_plus (Fin.castSucc v) =
            (fc1CompVerts K X₀ v).image Fin.castSucc := by
        intro v
        ext w
        simp only [fc1CompVerts, X₀_plus, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨u, hu, rfl⟩, hrel⟩
          exact ⟨u, ⟨hu, hAdjBwdAux _ _ hrel v u rfl rfl⟩, rfl⟩
        · rintro ⟨u, ⟨hu, hrel⟩, rfl⟩
          exact ⟨⟨u, hu, rfl⟩, hAdjFwd v u hrel⟩
      refine ⟨?_, ?_⟩
      · ext D
        simp only [fc1SurfComps, X₀_plus, Finset.mem_image]
        constructor
        · rintro ⟨w, ⟨v, hv, rfl⟩, rfl⟩
          exact ⟨fc1CompVerts K X₀ v, ⟨v, hv, rfl⟩, (hCompMap v).symm⟩
        · rintro ⟨C, ⟨v, hv, rfl⟩, rfl⟩
          exact ⟨Fin.castSucc v, ⟨v, hv, rfl⟩, hCompMap v⟩
      · intro C
        have h1 : List.Perm
            (tris_plus.filter (fun f => decide (f ⊆ C.image Fin.castSucc)))
            ((tris.map (fun f => f.image Fin.castSucc)).filter
              (fun f => decide (f ⊆ C.image Fin.castSucc))) :=
          hPerm.filter _
        rw [List.filter_map] at h1
        have hPredEq :
            ((fun f : Finset (Fin (K.n + 1)) => decide (f ⊆ C.image Fin.castSucc)) ∘
              (fun f : Finset (Fin K.n) => f.image Fin.castSucc)) =
            (fun f : Finset (Fin K.n) => decide (f ⊆ C)) := by
          funext f
          rw [Function.comp_apply, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
          exact Finset.image_subset_image_iff (Fin.castSucc_injective K.n)
        rw [hPredEq] at h1
        exact h1
    · intro X₀_plus C₀ C₀_plus hab hbc hca hf₀_in hPerm
      let tris := fc1SurfTris K X₀
      let tris_plus := fc1SurfTris K_plus X₀_plus
      have hf₀_sub : f₀ ⊆ X₀ := hSurfTrisSub K X₀ f₀ hf₀_in
      have ha_X₀ : a ∈ X₀ := hf₀_sub (by simp [f₀])
      have hC₀_mem : C₀ ∈ fc1SurfComps K X₀ := Finset.mem_image_of_mem _ ha_X₀
      have hf₀_sub_C₀ : f₀ ⊆ C₀ := by
        intro u hu
        simp only [C₀, fc1CompVerts, Finset.mem_filter]
        exact ⟨hf₀_sub hu, Relation.ReflTransGen.single ⟨f₀, hf₀_in, by simp [f₀], hu⟩⟩
      have hUniqC₀ : ∀ C ∈ fc1SurfComps K X₀, (f₀ ∩ C).Nonempty → C = C₀ := by
        rintro C hC ⟨x, hx⟩
        obtain ⟨hx_f, hx_C⟩ := Finset.mem_inter.mp hx
        rcases Finset.mem_image.mp hC with ⟨v, hv, rfl⟩
        simp only [fc1CompVerts, Finset.mem_filter] at hx_C
        have hadj_xa : fc1SurfAdj tris x a := ⟨f₀, hf₀_in, hx_f, by simp [f₀]⟩
        exact hCompEqIff K X₀ v a (hx_C.2.tail hadj_xa)
      let proj : Fin (K.n + 1) → Fin K.n := Fin.lastCases a id
      have hProjLast : proj v_last = a := Fin.lastCases_last
      have hProjCast : ∀ u : Fin K.n, proj (Fin.castSucc u) = u := fun u => Fin.lastCases_castSucc u
      have hProjAdj : ∀ w₁ w₂ : Fin (K.n + 1),
          fc1SurfAdj tris_plus w₁ w₂ → fc1SurfAdj tris (proj w₁) (proj w₂) := by
        rintro w₁ w₂ ⟨g, hg, h1, h2⟩
        rcases List.mem_append.mp (hPerm.mem_iff.mp hg) with hg_old | hg_new
        · rcases List.mem_map.mp hg_old with ⟨f, hf_er, rfl⟩
          have hf : f ∈ tris := List.mem_of_mem_erase hf_er
          rcases Finset.mem_image.mp h1 with ⟨u₁, hu₁, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨u₂, hu₂, rfl⟩
          rw [hProjCast u₁, hProjCast u₂]
          exact ⟨f, hf, hu₁, hu₂⟩
        · have hInF₀ : ∀ w ∈ g, proj w ∈ f₀ := by
            intro w hw
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg_new
            rcases hg_new with rfl | rfl | rfl
            · simp only [f₁, Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl | rfl <;>
                simp [hProjLast, hProjCast, f₀]
            · simp only [f₂, Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl | rfl <;>
                simp [hProjLast, hProjCast, f₀]
            · simp only [f₃, Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl | rfl <;>
                simp [hProjLast, hProjCast, f₀]
          exact ⟨f₀, hf₀_in, hInF₀ w₁ h1, hInF₀ w₂ h2⟩
      have hProjRel : ∀ w₁ w₂ : Fin (K.n + 1),
          Relation.ReflTransGen (fc1SurfAdj tris_plus) w₁ w₂ →
          Relation.ReflTransGen (fc1SurfAdj tris) (proj w₁) (proj w₂) := by
        intro w₁ w₂ hw
        induction hw with
        | refl => exact .refl
        | tail _ hadj ih => exact ih.tail (hProjAdj _ _ hadj)
      have hf₁_in : f₁ ∈ tris_plus := hPerm.mem_iff.mpr (List.mem_append_right _ (by simp))
      have hf₂_in : f₂ ∈ tris_plus := hPerm.mem_iff.mpr (List.mem_append_right _ (by simp))
      have hLastToF₀ : ∀ x ∈ f₀,
          Relation.ReflTransGen (fc1SurfAdj tris_plus) v_last (Fin.castSucc x) ∧
          Relation.ReflTransGen (fc1SurfAdj tris_plus) (Fin.castSucc x) v_last := by
        intro x hx
        simp only [f₀, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨Relation.ReflTransGen.single ⟨f₁, hf₁_in, by simp [f₁], by simp [f₁]⟩,
                 Relation.ReflTransGen.single ⟨f₁, hf₁_in, by simp [f₁], by simp [f₁]⟩⟩
        · exact ⟨Relation.ReflTransGen.single ⟨f₁, hf₁_in, by simp [f₁], by simp [f₁]⟩,
                 Relation.ReflTransGen.single ⟨f₁, hf₁_in, by simp [f₁], by simp [f₁]⟩⟩
        · exact ⟨Relation.ReflTransGen.single ⟨f₂, hf₂_in, by simp [f₂], by simp [f₂]⟩,
                 Relation.ReflTransGen.single ⟨f₂, hf₂_in, by simp [f₂], by simp [f₂]⟩⟩
      have hFwdRel : ∀ u v : Fin K.n,
          Relation.ReflTransGen (fc1SurfAdj tris) u v →
          Relation.ReflTransGen (fc1SurfAdj tris_plus) (Fin.castSucc u) (Fin.castSucc v) := by
        intro u v huv
        induction huv with
        | refl => exact .refl
        | tail _ hadj ih =>
          rcases hadj with ⟨f, hf, h1, h2⟩
          by_cases hfeq : f = f₀
          · subst hfeq
            exact ih.trans ((hLastToF₀ _ h1).2.trans (hLastToF₀ _ h2).1)
          · refine ih.tail ⟨f.image Fin.castSucc,
              hPerm.mem_iff.mpr (List.mem_append_left _
                (List.mem_map_of_mem ((List.mem_erase_of_ne hfeq).mpr hf))),
              Finset.mem_image_of_mem _ h1, Finset.mem_image_of_mem _ h2⟩
      have hRelCastIff : ∀ u v : Fin K.n,
          Relation.ReflTransGen (fc1SurfAdj tris_plus) (Fin.castSucc u) (Fin.castSucc v) ↔
            Relation.ReflTransGen (fc1SurfAdj tris) u v := by
        intro u v
        exact ⟨fun h => by simpa [hProjCast] using hProjRel _ _ h, hFwdRel u v⟩
      have hRelLastIff : ∀ u : Fin K.n,
          Relation.ReflTransGen (fc1SurfAdj tris_plus) v_last (Fin.castSucc u) ↔
            Relation.ReflTransGen (fc1SurfAdj tris) a u := by
        intro u
        refine ⟨fun h => by simpa [hProjLast, hProjCast] using hProjRel _ _ h, ?_⟩
        intro hau
        exact (hLastToF₀ a (by simp [f₀])).1.trans (hFwdRel a u hau)
      have hCompLast : fc1CompVerts K_plus X₀_plus v_last = C₀_plus := by
        ext w
        refine Fin.lastCases ?_ (fun u => ?_) w
        · simp [fc1CompVerts, X₀_plus, C₀_plus, v_last, Relation.ReflTransGen.refl]
        · simp only [fc1CompVerts, Finset.mem_filter, X₀_plus, C₀_plus, C₀, v_last,
            Finset.mem_insert, Finset.mem_image, Fin.castSucc_ne_last, false_or,
            Fin.castSucc_inj, exists_eq_right]
          exact and_congr_right' (hRelLastIff u)
      have hCompCastIn : ∀ v ∈ C₀,
          fc1CompVerts K_plus X₀_plus (Fin.castSucc v) = C₀_plus := by
        intro v hv
        simp only [C₀, fc1CompVerts, Finset.mem_filter] at hv
        have hEqLast : Relation.ReflTransGen (fc1SurfAdj tris_plus) (Fin.castSucc v) v_last :=
          (hReflSymm tris_plus v_last (Fin.castSucc v) ((hRelLastIff v).mpr hv.2))
        rw [hCompEqIff K_plus X₀_plus (Fin.castSucc v) v_last hEqLast, hCompLast]
      have hCompCastOut : ∀ v ∈ X₀, v ∉ C₀ →
          fc1CompVerts K_plus X₀_plus (Fin.castSucc v) =
            (fc1CompVerts K X₀ v).image Fin.castSucc := by
        intro v hv hv_not
        have hNotRelA : ¬ Relation.ReflTransGen (fc1SurfAdj tris) a v := by
          intro hav
          exact hv_not (Finset.mem_filter.mpr ⟨hv, hav⟩)
        ext w
        refine Fin.lastCases ?_ (fun u => ?_) w
        · simp only [fc1CompVerts, Finset.mem_filter, Finset.mem_image,
            Fin.castSucc_ne_last, and_false, exists_false, iff_false, not_and]
          intro _ hrel
          have hrel' := hReflSymm tris_plus (Fin.castSucc v) v_last hrel
          exact hNotRelA ((hRelLastIff v).mp hrel')
        · simp only [fc1CompVerts, Finset.mem_filter, X₀_plus, v_last, Finset.mem_insert,
            Finset.mem_image, Fin.castSucc_ne_last, false_or, Fin.castSucc_inj,
            exists_eq_right]
          exact and_congr_right' (hRelCastIff v u)
      have hCompsEq : fc1SurfComps K_plus X₀_plus =
          insert C₀_plus (((fc1SurfComps K X₀).erase C₀).image (fun C => C.image Fin.castSucc)) := by
        ext D
        simp only [fc1SurfComps, X₀_plus, Finset.mem_image, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨w, rfl | ⟨v, hv, rfl⟩, rfl⟩
          · exact Or.inl hCompLast
          · by_cases hvC₀ : v ∈ C₀
            · exact Or.inl (hCompCastIn v hvC₀)
            · right
              refine ⟨fc1CompVerts K X₀ v, ⟨?_, ⟨v, hv, rfl⟩⟩, (hCompCastOut v hv hvC₀).symm⟩
              intro hEq
              have hv_self : v ∈ fc1CompVerts K X₀ v := by
                simp [fc1CompVerts, hv, Relation.ReflTransGen.refl]
              rw [hEq] at hv_self
              exact hvC₀ hv_self
        · rintro (rfl | ⟨C, ⟨hC_ne, ⟨v, hv, rfl⟩⟩, rfl⟩)
          · exact ⟨v_last, Or.inl rfl, hCompLast⟩
          · have hv_not : v ∉ C₀ := by
              intro hvC₀
              simp only [C₀, fc1CompVerts, Finset.mem_filter] at hvC₀
              exact hC_ne (hCompEqIff K X₀ v a (hReflSymm tris a v hvC₀.2))
            exact ⟨Fin.castSucc v, Or.inr ⟨v, hv, rfl⟩, hCompCastOut v hv hv_not⟩
      have hC₀PlusNotMem :
          C₀_plus ∉ ((fc1SurfComps K X₀).erase C₀).image (fun C => C.image Fin.castSucc) := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨C, _, hEq⟩
        have hv_in : v_last ∈ C₀_plus := Finset.mem_insert_self _ _
        rw [← hEq] at hv_in
        rcases Finset.mem_image.mp hv_in with ⟨u, _, hu_eq⟩
        exact Fin.castSucc_ne_last u hu_eq
      refine ⟨hC₀_mem, hf₀_sub_C₀, hUniqC₀, hCompsEq, hC₀PlusNotMem, ?_, ?_⟩
      · have h1 := hPerm.filter (fun f => decide (f ⊆ C₀_plus))
        rw [List.filter_append, List.filter_map] at h1
        have hPredEq :
            ((fun f : Finset (Fin (K.n + 1)) => decide (f ⊆ C₀_plus)) ∘
              (fun f : Finset (Fin K.n) => f.image Fin.castSucc)) =
            (fun f : Finset (Fin K.n) => decide (f ⊆ C₀)) := by
          funext f
          rw [Function.comp_apply, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
          constructor
          · intro hsub u hu
            have hmem := hsub (Finset.mem_image_of_mem Fin.castSucc hu)
            simp only [C₀_plus, Finset.mem_insert, Finset.mem_image] at hmem
            rcases hmem with hlast | ⟨x, hx, hxeq⟩
            · exfalso; exact Fin.castSucc_ne_last u hlast
            · exact Fin.castSucc_injective K.n hxeq ▸ hx
          · intro hsub w hw
            rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
            exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hsub hu))
        rw [hPredEq, hEraseFilter] at h1
        have ha_C₀ : a ∈ C₀ := hf₀_sub_C₀ (by simp [f₀])
        have hb_C₀ : b ∈ C₀ := hf₀_sub_C₀ (by simp [f₀])
        have hc_C₀ : c ∈ C₀ := hf₀_sub_C₀ (by simp [f₀])
        have hf₁_sub : f₁ ⊆ C₀_plus := by
          intro w hw
          simp only [f₁, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha_C₀)
          · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hb_C₀)
        have hf₂_sub : f₂ ⊆ C₀_plus := by
          intro w hw
          simp only [f₂, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hb_C₀)
          · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hc_C₀)
        have hf₃_sub : f₃ ⊆ C₀_plus := by
          intro w hw
          simp only [f₃, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hc_C₀)
          · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha_C₀)
        have hNewFilter :
            [f₁, f₂, f₃].filter (fun f => decide (f ⊆ C₀_plus)) = [f₁, f₂, f₃] := by
          simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq,
            hf₁_sub, hf₂_sub, hf₃_sub, ↓reduceIte]
        rw [hNewFilter] at h1
        exact h1
      · intro C hC_er
        obtain ⟨hC_ne, hC_mem⟩ := Finset.mem_erase.mp hC_er
        have hf₀_not_C : ¬ (f₀ ⊆ C) := by
          intro hsub
          exact hC_ne (hUniqC₀ C hC_mem ⟨a, Finset.mem_inter.mpr ⟨by simp [f₀], hsub (by simp [f₀])⟩⟩)
        have h1 := hPerm.filter (fun f => decide (f ⊆ C.image Fin.castSucc))
        rw [List.filter_append, List.filter_map] at h1
        have hPredEq :
            ((fun f : Finset (Fin (K.n + 1)) => decide (f ⊆ C.image Fin.castSucc)) ∘
              (fun f : Finset (Fin K.n) => f.image Fin.castSucc)) =
            (fun f : Finset (Fin K.n) => decide (f ⊆ C)) := by
          funext f
          rw [Function.comp_apply, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
          exact Finset.image_subset_image_iff (Fin.castSucc_injective K.n)
        rw [hPredEq, hEraseFilter] at h1
        have hf₀_not_filt : f₀ ∉ tris.filter (fun f => decide (f ⊆ C)) := by
          intro hmem
          exact hf₀_not_C (of_decide_eq_true (List.mem_filter.mp hmem).2)
        rw [hEraseNotMem _ _ hf₀_not_filt] at h1
        have hNotImg : ∀ g : Finset (Fin (K.n + 1)), v_last ∈ g →
            ¬ (g ⊆ C.image Fin.castSucc) := by
          intro g hv hsub
          rcases Finset.mem_image.mp (hsub hv) with ⟨u, _, hu_eq⟩
          exact Fin.castSucc_ne_last u hu_eq
        have hNewNil :
            [f₁, f₂, f₃].filter (fun f => decide (f ⊆ C.image Fin.castSucc)) = [] := by
          simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq,
            hNotImg f₁ (by simp [f₁]), hNotImg f₂ (by simp [f₂]), hNotImg f₃ (by simp [f₃]),
            ↓reduceIte]
        rw [hNewNil, List.append_nil] at h1
        exact h1
  · intro N a b c S_rem S_D S_rem_p S_D_p hab hbc hca π_step σ_step
    obtain ⟨hContPi, hContSigma, _, _, hLeft⟩ := hPiCore N a b c hab hbc hca
    have hInjSigma : Function.Injective σ_step := Function.LeftInverse.injective hLeft
    rintro ⟨hImgRem, hBwdRem⟩ ⟨hImgD, hBwdD⟩
    refine ⟨?_, ?_⟩
    · intro γ hContγ hPerγ hMapsγ hNotNull γ_p
      refine ⟨hContSigma.comp_continuousOn hContγ,
              by simp [γ_p, Function.comp_apply, hPerγ],
              ?_, ?_⟩
      · intro t ht
        obtain ⟨hRem, hD⟩ := hMapsγ ht
        exact ⟨hImgRem ▸ Set.mem_image_of_mem σ_step hRem,
               hImgD ▸ Set.mem_image_of_mem σ_step hD⟩
      · rintro ⟨H_p, q₀, hq₀, hContH, hMemH, hPerH, hEndH⟩
        apply hNotNull
        refine ⟨π_step ∘ H_p, π_step q₀, (hBwdRem q₀ hq₀).1,
                hContPi.comp_continuousOn hContH, ?_, ?_, ?_⟩
        · intro s hs t ht
          exact (hBwdRem (H_p (s, t)) (hMemH s hs t ht)).1
        · intro s hs
          simp only [Function.comp_apply, hPerH s hs]
        · intro t ht
          obtain ⟨h0, h1⟩ := hEndH t ht
          refine ⟨?_, by simp only [Function.comp_apply, h1]⟩
          simp only [Function.comp_apply] at h0 ⊢
          rw [h0]
          exact hLeft (γ t)
    · rintro ⟨p, ⟨hpD, hpNotRem⟩, r, hContr, hMapsr, hIdr⟩
      let p_p := σ_step p
      let r_p : (Fin (N + 1) → ℝ) → (Fin (N + 1) → ℝ) := σ_step ∘ r ∘ π_step
      have hp_p_mem : p_p ∈ S_D_p \ S_rem_p := by
        refine ⟨hImgD ▸ Set.mem_image_of_mem σ_step hpD, ?_⟩
        rw [← hImgRem]
        rintro ⟨z, hz, hzeq⟩
        exact hpNotRem (hInjSigma hzeq ▸ hz)
      have hMapsPiDiff : Set.MapsTo π_step (S_D_p \ {p_p}) (S_D \ {p}) := by
        rintro w ⟨hwD, hwNe⟩
        obtain ⟨hπD, hσπ⟩ := hBwdD w hwD
        refine ⟨hπD, ?_⟩
        intro hEq
        apply hwNe
        rw [Set.mem_singleton_iff] at hEq ⊢
        dsimp only [p_p]
        rw [← hEq, hσπ]
      refine ⟨p_p, hp_p_mem, r_p, ?_, ?_, ?_⟩
      · exact hContSigma.comp_continuousOn (hContr.comp hContPi.continuousOn hMapsPiDiff)
      · intro w hw
        obtain ⟨hrRem, hrD⟩ := hMapsr (hMapsPiDiff hw)
        exact ⟨hImgRem ▸ Set.mem_image_of_mem σ_step hrRem,
               hImgD ▸ Set.mem_image_of_mem σ_step hrD⟩
      · rintro w ⟨hwRem, hwD⟩
        obtain ⟨hπRem, hσπ⟩ := hBwdRem w hwRem
        obtain ⟨hπD, _⟩ := hBwdD w hwD
        change σ_step (r (π_step w)) = w
        rw [hIdr (π_step w) ⟨hπRem, hπD⟩, hσπ]

