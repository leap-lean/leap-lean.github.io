import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part001

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem brown_bicollared_schoenflies_3d : BrownSchoenflies3DProp :=
by
  intro e U_in U_out hCont_e hInj_e hOpen_in hOpen_out hNe_in hNe_out hBd_in hDisj_U
    hComp_eq hFront_in hFront_out
  classical

  
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hOpenCube : ∀ B : ℝ, IsOpen (openCube3 B) := by
    intro B
    have hEq : openCube3 B = ⋂ i : Fin 3, {x : R3 | |x i| < B} := by
      ext x; simp [openCube3]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (hCont_coord i).abs continuous_const
  have hClosedCube : ∀ B : ℝ, IsClosed (closedCube3 B) := by
    intro B
    have hEq : closedCube3 B = ⋂ i : Fin 3, {x : R3 | |x i| ≤ B} := by
      ext x; simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
  have hCompactCube : ∀ B : ℝ, IsCompact (closedCube3 B) := by
    intro B
    let M : ℝ := max B 0
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (2 * M))
      (hClosedCube B) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hM0 : 0 ≤ M := le_max_right B 0
    have hBM : B ≤ M := le_max_left B 0
    have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ M ^ 2 := by
      intro i
      have hi : |x i| ≤ M := le_trans (hx i) hBM
      have h0 : 0 ≤ |x i| := abs_nonneg _
      nlinarith
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
    have hsq0 := hsq 0; have hsq1 := hsq 1; have hsq2 := hsq 2
    have hnorm_nonneg : 0 ≤ ‖x‖ := norm_nonneg x
    nlinarith

  have hClosedMono : ∀ {a b : ℝ}, a ≤ b → closedCube3 a ⊆ closedCube3 b :=
    fun hle _ hx i => le_trans (hx i) hle
  have hOpenMono : ∀ {a b : ℝ}, a ≤ b → openCube3 a ⊆ openCube3 b :=
    fun hle _ hx i => lt_of_lt_of_le (hx i) hle
  have hOpenSubClosed : ∀ B : ℝ, openCube3 B ⊆ closedCube3 B :=
    fun _ _ hx i => le_of_lt (hx i)
  have hClosedSubOpen : ∀ {a b : ℝ}, a < b → closedCube3 a ⊆ openCube3 b :=
    fun hlt _ hx i => lt_of_le_of_lt (hx i) hlt

  have hCompactInv : ∀ {K : Set R3} {f : R3 → R3},
      IsCompact K → ContinuousOn f K → Set.InjOn f K →
      ∃ f_inv : R3 → R3,
        ContinuousOn f_inv (f '' K) ∧
        Set.MapsTo f_inv (f '' K) K ∧
        (∀ x ∈ K, f_inv (f x) = x) ∧
        (∀ y ∈ f '' K, f (f_inv y) = y) := by
    intro K f hCompK hContf hInjf
    let f_inv : R3 → R3 := fun y => if hy : y ∈ f '' K then Classical.choose hy else 0
    have hSpec : ∀ y (hy : y ∈ f '' K), f_inv y ∈ K ∧ f (f_inv y) = y := by
      intro y hy
      simp only [f_inv, hy, ↓reduceDIte]
      exact Classical.choose_spec hy
    have hLeft : ∀ x ∈ K, f_inv (f x) = x := by
      intro x hx
      have hmem : f x ∈ f '' K := Set.mem_image_of_mem f hx
      obtain ⟨h_in, h_eq⟩ := hSpec (f x) hmem
      exact hInjf h_in hx h_eq
    refine ⟨f_inv, ?_, fun y hy => (hSpec y hy).1, hLeft, fun y hy => (hSpec y hy).2⟩
    rw [continuousOn_iff_isClosed]
    intro F hClosedF
    refine ⟨f '' (F ∩ K), ?_, ?_⟩
    · exact ((hCompK.inter_left hClosedF).image_of_continuousOn
        (hContf.mono Set.inter_subset_right)).isClosed
    · ext y
      constructor
      · rintro ⟨hyF, hyImg⟩
        obtain ⟨h_in, h_eq⟩ := hSpec y hyImg
        exact ⟨⟨f_inv y, ⟨hyF, h_in⟩, h_eq⟩, hyImg⟩
      · rintro ⟨⟨x, ⟨hxF, hxK⟩, rfl⟩, hyImg⟩
        refine ⟨?_, hyImg⟩
        change f_inv (f x) ∈ F
        rw [hLeft x hxK]
        exact hxF

  let C_bic : Set R3 := closedCube3 (5 / 4) \ openCube3 (3 / 4)
  let K_in : Set R3 := closedCube3 (3 / 4) \ openCube3 (3 / 4)
  let K_out : Set R3 := closedCube3 (5 / 4) \ openCube3 (5 / 4)
  let C_in : Set R3 := closedCube3 1 \ openCube3 (3 / 4)
  let S_open : Set R3 := openCube3 (5 / 4) \ closedCube3 (3 / 4)
  let A : Set R3 := U_in ∪ e '' K_in
  let B_fin : Set R3 := U_out ∪ e '' K_out
  let E_in : Set R3 := U_in ∪ e '' C_in
  let D_A : Set R3 := U_in ∪ e '' (openCube3 1 \ openCube3 (3 / 4))

  have hKin_sub_Cin : K_in ⊆ C_in :=
    fun _ hu => ⟨hClosedMono (by norm_num) hu.1, hu.2⟩
  have hCin_sub_Cbic : C_in ⊆ C_bic :=
    fun _ hu => ⟨hClosedMono (by norm_num) hu.1, hu.2⟩
  have hKin_sub_Cbic : K_in ⊆ C_bic := hKin_sub_Cin.trans hCin_sub_Cbic
  have hKout_sub_Cbic : K_out ⊆ C_bic :=
    fun _ hu => ⟨hu.1, fun h => hu.2 (hOpenMono (by norm_num) h)⟩
  have hSopen_sub_Cbic : S_open ⊆ C_bic :=
    fun _ hu => ⟨hOpenSubClosed (5 / 4) hu.1, fun h => hu.2 (hOpenSubClosed (3 / 4) h)⟩
  have hShellSub : ∀ {a b : ℝ}, 3 / 4 ≤ a → b ≤ 5 / 4 →
      closedCube3 b \ openCube3 a ⊆ C_bic :=
    fun ha hb _ hu => ⟨hClosedMono hb hu.1, fun h => hu.2 (hOpenMono ha h)⟩
  have hCompShellImg : ∀ {a b : ℝ}, 3 / 4 ≤ a → b ≤ 5 / 4 →
      IsCompact (e '' (closedCube3 b \ openCube3 a)) := by
    intro a b ha hb
    exact ((hCompactCube b).diff (hOpenCube a)).image_of_continuousOn
      (hCont_e.mono (hShellSub ha hb))

  have hComp_eCbic : IsCompact (e '' C_bic) := hCompShellImg (by norm_num) (by norm_num)
  have hComp_eKin : IsCompact (e '' K_in) := hCompShellImg (by norm_num) (by norm_num)
  have hComp_eKout : IsCompact (e '' K_out) := hCompShellImg (by norm_num) (by norm_num)
  have hComp_eCin : IsCompact (e '' C_in) := hCompShellImg (by norm_num) (by norm_num)

  have hClosed_A : IsClosed A := by
    refine isClosed_of_closure_subset ?_
    rw [closure_union, hComp_eKin.isClosed.closure_eq]
    intro y hy
    rcases hy with hy_cl | hy_kin
    · by_cases hy_in : y ∈ U_in
      · exact Or.inl hy_in
      · exact Or.inr (hFront_in ⟨hy_cl, hy_in⟩)
    · exact Or.inr hy_kin
  have hComp_A : IsCompact A :=
    Metric.isCompact_of_isClosed_isBounded hClosed_A (hBd_in.union hComp_eKin.isBounded)
  have hNe_A : A.Nonempty := hNe_in.mono Set.subset_union_left

  have hEin_eq : E_in = A ∪ e '' C_in := by
    ext y
    simp only [E_in, A, Set.mem_union]
    constructor
    · rintro (hy | hy)
      · exact Or.inl (Or.inl hy)
      · exact Or.inr hy
    · rintro ((hy | hy) | hy)
      · exact Or.inl hy
      · exact Or.inr (Set.image_mono hKin_sub_Cin hy)
      · exact Or.inr hy
  have hComp_Ein : IsCompact E_in := by
    rw [hEin_eq]
    exact hComp_A.union hComp_eCin

  have hClosed_Bfin : IsClosed B_fin := by
    refine isClosed_of_closure_subset ?_
    rw [closure_union, hComp_eKout.isClosed.closure_eq]
    intro y hy
    rcases hy with hy_cl | hy_kout
    · by_cases hy_out : y ∈ U_out
      · exact Or.inl hy_out
      · exact Or.inr (hFront_out ⟨hy_cl, hy_out⟩)
    · exact Or.inr hy_kout
  have hNe_Bfin : B_fin.Nonempty := hNe_out.mono Set.subset_union_left
  have hBd_Bfin_compl : Bornology.IsBounded B_finᶜ := by
    refine (hBd_in.union hComp_eCbic.isBounded).subset ?_
    intro y hy
    by_cases hy_e : y ∈ e '' C_bic
    · exact Or.inr hy_e
    · have hy_u : y ∈ U_in ∪ U_out := by rw [← hComp_eq]; exact hy_e
      rcases hy_u with hy_in | hy_out
      · exact Or.inl hy_in
      · exfalso; exact hy (Or.inl hy_out)

  have hNot_Uin_e : ∀ y ∈ U_in, y ∉ e '' C_bic := by
    intro y hy hye
    have h1 : y ∈ (e '' C_bic)ᶜ := by rw [hComp_eq]; exact Or.inl hy
    exact h1 hye
  have hNot_Uout_e : ∀ y ∈ U_out, y ∉ e '' C_bic := by
    intro y hy hye
    have h1 : y ∈ (e '' C_bic)ᶜ := by rw [hComp_eq]; exact Or.inr hy
    exact h1 hye
  have hNot_Uin_Uout : ∀ y ∈ U_in, y ∉ U_out := Set.disjoint_left.mp hDisj_U

  have hDisj_AB : Disjoint A B_fin := by
    rw [Set.disjoint_left]
    rintro y (hy_in | ⟨u, hu, rfl⟩) (hy_out | ⟨v, hv, hEq⟩)
    · exact hNot_Uin_Uout y hy_in hy_out
    · exact hNot_Uin_e y hy_in (Set.image_mono hKout_sub_Cbic ⟨v, hv, hEq⟩)
    · exact hNot_Uout_e (e u) hy_out (Set.mem_image_of_mem e (hKin_sub_Cbic hu))
    · have huv : u = v := hInj_e (hKin_sub_Cbic hu) (hKout_sub_Cbic hv) hEq.symm
      rw [huv] at hu
      exact hv.2 (hClosedSubOpen (by norm_num) hu.1)

  have hAB_compl : (A ∪ B_fin)ᶜ = e '' S_open := by
    ext y
    constructor
    · intro hy
      have hyA : y ∉ A := fun h => hy (Or.inl h)
      have hyB : y ∉ B_fin := fun h => hy (Or.inr h)
      have hy_e : y ∈ e '' C_bic := by
        by_contra hne
        have hy_u : y ∈ U_in ∪ U_out := by rw [← hComp_eq]; exact hne
        rcases hy_u with h1 | h2
        · exact hyA (Or.inl h1)
        · exact hyB (Or.inl h2)
      rcases hy_e with ⟨u, hu, rfl⟩
      refine ⟨u, ⟨?_, ?_⟩, rfl⟩
      · by_contra hno54
        exact hyB (Or.inr ⟨u, ⟨hu.1, hno54⟩, rfl⟩)
      · intro hc34
        exact hyA (Or.inr ⟨u, ⟨hc34, hu.2⟩, rfl⟩)
    · rintro ⟨u, hu, rfl⟩ (hyA | hyB)
      · rcases hyA with hy_in | ⟨v, hv, hEq⟩
        · exact hNot_Uin_e (e u) hy_in (Set.mem_image_of_mem e (hSopen_sub_Cbic hu))
        · have huv : u = v := hInj_e (hSopen_sub_Cbic hu) (hKin_sub_Cbic hv) hEq.symm
          exact hu.2 (huv ▸ hv.1)
      · rcases hyB with hy_out | ⟨v, hv, hEq⟩
        · exact hNot_Uout_e (e u) hy_out (Set.mem_image_of_mem e (hSopen_sub_Cbic hu))
        · have huv : u = v := hInj_e (hSopen_sub_Cbic hu) (hKout_sub_Cbic hv) hEq.symm
          exact hv.2 (huv ▸ hu.1)

  have hGin_eq : ∀ r : ℝ, 3 / 4 < r →
      A ∪ e '' (openCube3 r \ openCube3 (3 / 4)) =
      U_in ∪ e '' (openCube3 r \ openCube3 (3 / 4)) := by
    intro r hr
    ext y
    simp only [A, Set.mem_union]
    constructor
    · rintro ((hy | ⟨u, hu, rfl⟩) | hy)
      · exact Or.inl hy
      · exact Or.inr ⟨u, ⟨hClosedSubOpen hr hu.1, hu.2⟩, rfl⟩
      · exact Or.inr hy
    · rintro (hy | hy)
      · exact Or.inl (Or.inl hy)
      · exact Or.inr hy

  have hOpen_Gin : ∀ r ∈ Set.Ioo (3 / 4 : ℝ) (5 / 4),
      IsOpen (U_in ∪ e '' (openCube3 r \ openCube3 (3 / 4))) := by
    intro r ⟨hr_lo, hr_hi⟩
    rw [← isClosed_compl_iff]
    have hCompl : (U_in ∪ e '' (openCube3 r \ openCube3 (3 / 4)))ᶜ =
        B_fin ∪ e '' (closedCube3 (5 / 4) \ openCube3 r) := by
      ext y
      constructor
      · intro hy
        by_cases hy_e : y ∈ e '' C_bic
        · rcases hy_e with ⟨u, hu, rfl⟩
          by_cases hur : u ∈ openCube3 r
          · exfalso; exact hy (Or.inr ⟨u, ⟨hur, hu.2⟩, rfl⟩)
          · exact Or.inr ⟨u, ⟨hu.1, hur⟩, rfl⟩
        · have hy_u : y ∈ U_in ∪ U_out := by rw [← hComp_eq]; exact hy_e
          rcases hy_u with h1 | h2
          · exfalso; exact hy (Or.inl h1)
          · exact Or.inl (Or.inl h2)
      · rintro ((hy_out | ⟨v, hv, rfl⟩) | ⟨v, hv, rfl⟩) (hy_in | ⟨u, hu, hEq⟩)
        · exact hNot_Uin_Uout y hy_in hy_out
        · exact hNot_Uout_e y hy_out
            (hEq ▸ Set.mem_image_of_mem e
              ⟨hOpenSubClosed _ (hOpenMono (le_of_lt hr_hi) hu.1), hu.2⟩)
        · exact hNot_Uin_e (e v) hy_in (Set.mem_image_of_mem e (hKout_sub_Cbic hv))
        · have huv : u = v := hInj_e
            ⟨hOpenSubClosed _ (hOpenMono (le_of_lt hr_hi) hu.1), hu.2⟩
            (hKout_sub_Cbic hv) hEq
          exact hv.2 (huv ▸ hOpenMono (le_of_lt hr_hi) hu.1)
        · exact hNot_Uin_e (e v) hy_in
            (Set.mem_image_of_mem e (hShellSub (le_of_lt hr_lo) le_rfl hv))
        · have huv : u = v := hInj_e
            ⟨hOpenSubClosed _ (hOpenMono (le_of_lt hr_hi) hu.1), hu.2⟩
            (hShellSub (le_of_lt hr_lo) le_rfl hv) hEq
          exact hv.2 (huv ▸ hu.1)
    rw [hCompl]
    exact hClosed_Bfin.union (hCompShellImg (le_of_lt hr_lo) le_rfl).isClosed

  have hOpen_Gout : ∀ r ∈ Set.Ioo (3 / 4 : ℝ) (5 / 4),
      IsOpen (B_fin ∪ e '' (openCube3 (5 / 4) \ closedCube3 r)) := by
    intro r ⟨hr_lo, hr_hi⟩
    rw [← isClosed_compl_iff]
    have hCompl : (B_fin ∪ e '' (openCube3 (5 / 4) \ closedCube3 r))ᶜ =
        A ∪ e '' (closedCube3 r \ openCube3 (3 / 4)) := by
      ext y
      constructor
      · intro hy
        by_cases hy_e : y ∈ e '' C_bic
        · rcases hy_e with ⟨u, hu, rfl⟩
          by_cases hur : u ∈ closedCube3 r
          · exact Or.inr ⟨u, ⟨hur, hu.2⟩, rfl⟩
          · by_cases hu54 : u ∈ openCube3 (5 / 4)
            · exfalso; exact hy (Or.inr ⟨u, ⟨hu54, hur⟩, rfl⟩)
            · exfalso; exact hy (Or.inl (Or.inr ⟨u, ⟨hu.1, hu54⟩, rfl⟩))
        · have hy_u : y ∈ U_in ∪ U_out := by rw [← hComp_eq]; exact hy_e
          rcases hy_u with h1 | h2
          · exact Or.inl (Or.inl h1)
          · exfalso; exact hy (Or.inl (Or.inl h2))
      · rintro ((hy_in | ⟨v, hv, rfl⟩) | ⟨v, hv, rfl⟩) ((hy_out | ⟨u, hu, hEq⟩) | ⟨u, hu, hEq⟩)
        · exact hNot_Uin_Uout y hy_in hy_out
        · exact hNot_Uin_e y hy_in (hEq ▸ Set.mem_image_of_mem e (hKout_sub_Cbic hu))
        · exact hNot_Uin_e y hy_in (hEq ▸ Set.mem_image_of_mem e
            ⟨hOpenSubClosed _ hu.1, fun h => hu.2 (hOpenSubClosed _ (hOpenMono (le_of_lt hr_lo) h))⟩)
        · exact hNot_Uout_e (e v) hy_out (Set.mem_image_of_mem e (hKin_sub_Cbic hv))
        · have huv : u = v := hInj_e (hKout_sub_Cbic hu) (hKin_sub_Cbic hv) hEq
          exact hu.2 (huv.symm ▸ hClosedSubOpen (by norm_num) hv.1)
        · have huv : u = v := hInj_e
            ⟨hOpenSubClosed _ hu.1, fun h => hu.2 (hOpenSubClosed _ (hOpenMono (le_of_lt hr_lo) h))⟩
            (hKin_sub_Cbic hv) hEq
          exact hu.2 (huv.symm ▸ hClosedMono (le_of_lt hr_lo) hv.1)
        · exact hNot_Uout_e (e v) hy_out
            (Set.mem_image_of_mem e (hShellSub le_rfl (le_of_lt hr_hi) hv))
        · have huv : u = v := hInj_e (hKout_sub_Cbic hu)
            (hShellSub le_rfl (le_of_lt hr_hi) hv) hEq
          exact hu.2 (huv.symm ▸ hClosedSubOpen hr_hi hv.1)
        · have huv : u = v := hInj_e
            ⟨hOpenSubClosed _ hu.1, fun h => hu.2 (hOpenSubClosed _ (hOpenMono (le_of_lt hr_lo) h))⟩
            (hShellSub le_rfl (le_of_lt hr_hi) hv) hEq
          exact hu.2 (huv.symm ▸ hv.1)
    rw [hCompl]
    exact hClosed_A.union (hCompShellImg le_rfl (le_of_lt hr_hi)).isClosed

  have hOpen_DA : IsOpen D_A := hOpen_Gin 1 ⟨by norm_num, by norm_num⟩
  have hA_sub_DA : A ⊆ D_A := by
    dsimp only [D_A]
    rw [← hGin_eq 1 (by norm_num)]
    exact Set.subset_union_left
  have hDA_sub_Ein : D_A ⊆ E_in :=
    Set.union_subset_union_right U_in
      (Set.image_mono fun _ hu => ⟨hOpenSubClosed 1 hu.1, hu.2⟩)

  have hOpen_in_collar : ∀ δ ∈ Set.Ioo (0 : ℝ) (1 / 4),
      IsOpen (A ∪ e '' (openCube3 (3 / 4 + δ) \ openCube3 (3 / 4))) := by
    intro δ hδ
    rw [hGin_eq (3 / 4 + δ) (by linarith [hδ.1])]
    exact hOpen_Gin (3 / 4 + δ) ⟨by linarith [hδ.1], by linarith [hδ.2]⟩

  have hOpen_out_collar : ∀ δ ∈ Set.Ioo (0 : ℝ) (1 / 4),
      IsOpen (B_fin ∪ e '' (openCube3 (5 / 4) \ closedCube3 (5 / 4 - δ))) := by
    intro δ hδ
    exact hOpen_Gout (5 / 4 - δ) ⟨by linarith [hδ.2], by linarith [hδ.1]⟩

  
  obtain ⟨hC2B, ⟨μ, μ_inv, hCont_μ, hCont_μinv, hMaps_μ, hMaps_μinv, hLeft_μ, hRight_μ,
      hLim_in, hLim_out, hBlowup_μ⟩,
    ⟨lam_in, lam_in_inv, hCont_lam, hMaps_lam, hLam_Kin, hLam_bdry, hLam_bij_in, hLam_bij_out⟩⟩ :=
    punctured_collar_and_cube_ball_homeos

  obtain ⟨x₀, ρ₀, I₀, B_til, f_til, Ψ_mid, hρ₀, hDisj_ball, hCont_I₀, hInv_I₀,
      hI₀_out, hI₀_in, hComp_Atil, hComp_Btil, hNe_Atil, hNe_Btil, hAtil_sub, hBtil_sub,
      hDisj_Atil_Btil, hCont_ftil, hCont_Ψmid, hftil_A, hftil_B, hftil_mid,
      hOpen_ftil_ball, hΨmid_ball⟩ :=
    kelvin_inversion_two_fiber_bridge e μ μ_inv A B_fin hComp_A hNe_A hClosed_Bfin hNe_Bfin
      hBd_Bfin_compl hDisj_AB hCont_e hInj_e hAB_compl hOpen_in_collar hOpen_out_collar
      hCont_μ hCont_μinv hMaps_μ hMaps_μinv hLeft_μ hRight_μ hLim_in hLim_out hBlowup_μ

  obtain ⟨c2b, b2c, hCont_c2b, hCont_b2c, hMaps_c2b, hMaps_b2c, hLeft_c2b, hRight_c2b,
      hc2b_open⟩ := hC2B x₀ ρ₀ hρ₀

  let p_N : R3 := 0
  let p_S : R3 := BraidClosure.mkR3 1 0 0
  have hpNS_ne : p_N ≠ p_S := by
    intro hEq
    have h0 : p_N 0 = p_S 0 := congrArg (fun v : R3 => v 0) hEq
    simp [p_N, p_S, BraidClosure.mkR3] at h0

  
  have hI₀_open_img : ∀ {S : Set R3}, IsOpen S → S ⊆ ({x₀} : Set R3)ᶜ → IsOpen (I₀ '' S) := by
    intro S hOpenS hSubS
    have hEq : I₀ '' S = ({x₀} : Set R3)ᶜ ∩ I₀ ⁻¹' S := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        have hz_ne : z ≠ x₀ := hSubS hz
        refine ⟨(hInv_I₀ z hz_ne).1, ?_⟩
        change I₀ (I₀ z) ∈ S
        rw [(hInv_I₀ z hz_ne).2]
        exact hz
      · rintro ⟨hy_ne, hy_pre⟩
        exact ⟨I₀ y, hy_pre, (hInv_I₀ y hy_ne).2⟩
    rw [hEq]
    exact hCont_I₀.isOpen_inter_preimage isOpen_compl_singleton hOpenS

  have hEin_out_ball : ∀ y ∈ E_in, ρ₀ < ‖y - x₀‖ ∧ y ≠ x₀ := by
    intro y hy
    have hy_AC : y ∈ A ∪ e '' C_in := by rwa [← hEin_eq]
    have hy_nball : y ∉ Metric.closedBall x₀ (2 * ρ₀) :=
      fun hb => Set.disjoint_left.mp hDisj_ball hb hy_AC
    rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hy_nball
    refine ⟨by linarith, ?_⟩
    intro hEq
    rw [hEq, sub_self, norm_zero] at hy_nball
    linarith

  
  have hCell_A_DA : ∀ W : Set R3, IsOpen W → W ⊆ D_A → A ⊆ W →
      ∃ ψ_W : R3 → R3,
        ContinuousOn ψ_W (closedCube3 1) ∧
        Set.InjOn ψ_W (closedCube3 1) ∧
        ψ_W '' closedCube3 1 ⊆ W ∧
        IsOpen (ψ_W '' openCube3 1) ∧
        A ⊆ ψ_W '' openCube3 1 := by
    intro W hOpenW hW_sub_DA hA_sub_W
    have hW_sub_Ein : W ⊆ E_in := hW_sub_DA.trans hDA_sub_Ein
    have hW_punc : W ⊆ ({x₀} : Set R3)ᶜ := fun y hy => (hEin_out_ball y (hW_sub_Ein hy)).2
    let W_til : Set R3 := I₀ '' W
    have hOpen_Wtil : IsOpen W_til := hI₀_open_img hOpenW hW_punc
    have hWtil_sub_Oball : W_til ⊆ Metric.ball x₀ ρ₀ := by
      rintro z ⟨y, hy, rfl⟩
      exact (hI₀_out y (hEin_out_ball y (hW_sub_Ein hy)).1).1
    have hWtil_punc : W_til ⊆ ({x₀} : Set R3)ᶜ := by
      rintro z ⟨y, hy, rfl⟩
      exact (hI₀_out y (hEin_out_ball y (hW_sub_Ein hy)).1).2
    have hAtil_sub_Wtil : I₀ '' A ⊆ W_til := Set.image_mono hA_sub_W
    obtain ⟨θ_til, hCont_θ, hInj_θ, hSub_θ, hOpen_θ, hFix_θ⟩ :=
      two_fiber_ball_map_cellularity x₀ p_N p_S ρ₀ (I₀ '' A) B_til f_til Ψ_mid
        hρ₀ hpNS_ne hComp_Atil hComp_Btil hNe_Atil hNe_Btil hAtil_sub hBtil_sub
        hDisj_Atil_Btil hCont_ftil hCont_Ψmid hftil_A hftil_B hftil_mid
        hOpen_ftil_ball hΨmid_ball W_til hOpen_Wtil hWtil_sub_Oball hAtil_sub_Wtil
    have hMaps_θ_punc : Set.MapsTo θ_til (Metric.closedBall x₀ ρ₀) ({x₀} : Set R3)ᶜ := by
      intro z hz
      exact hWtil_punc (hSub_θ (Set.mem_image_of_mem θ_til hz))
    let ψ_W : R3 → R3 := fun x => I₀ (θ_til (c2b x))
    refine ⟨ψ_W, ?_, ?_, ?_, ?_, ?_⟩
    · exact hCont_I₀.comp (hCont_θ.comp hCont_c2b hMaps_c2b)
        (fun x hx => hMaps_θ_punc (hMaps_c2b hx))
    · intro x₁ hx₁ x₂ hx₂ hEq
      dsimp only [ψ_W] at hEq
      have hz₁ : θ_til (c2b x₁) ≠ x₀ := hMaps_θ_punc (hMaps_c2b hx₁)
      have hz₂ : θ_til (c2b x₂) ≠ x₀ := hMaps_θ_punc (hMaps_c2b hx₂)
      have hθ_eq : θ_til (c2b x₁) = θ_til (c2b x₂) := by
        calc θ_til (c2b x₁) = I₀ (I₀ (θ_til (c2b x₁))) := (hInv_I₀ _ hz₁).2.symm
          _ = I₀ (I₀ (θ_til (c2b x₂))) := by rw [hEq]
          _ = θ_til (c2b x₂) := (hInv_I₀ _ hz₂).2
      have hc_eq : c2b x₁ = c2b x₂ := hInj_θ (hMaps_c2b hx₁) (hMaps_c2b hx₂) hθ_eq
      calc x₁ = b2c (c2b x₁) := (hLeft_c2b x₁ hx₁).symm
        _ = b2c (c2b x₂) := by rw [hc_eq]
        _ = x₂ := hLeft_c2b x₂ hx₂
    · rintro y ⟨x, hx, rfl⟩
      have hθ_in : θ_til (c2b x) ∈ W_til := hSub_θ (Set.mem_image_of_mem θ_til (hMaps_c2b hx))
      rcases hθ_in with ⟨w, hw, hEq⟩
      dsimp only [ψ_W]
      rw [← hEq, (hInv_I₀ w (hW_punc hw)).2]
      exact hw
    · have hImg_eq : ψ_W '' openCube3 1 = I₀ '' (θ_til '' Metric.ball x₀ ρ₀) := by
        rw [← hc2b_open]
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨θ_til (c2b x), ⟨c2b x, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
          exact ⟨x, hx, rfl⟩
      rw [hImg_eq]
      exact hI₀_open_img hOpen_θ
        ((Set.image_mono Metric.ball_subset_closedBall).trans (hSub_θ.trans hWtil_punc))
    · intro a ha
      have ha_Atil : I₀ a ∈ I₀ '' A := Set.mem_image_of_mem I₀ ha
      have ha_ball : I₀ a ∈ c2b '' openCube3 1 := by
        rw [hc2b_open]
        exact hAtil_sub ha_Atil
      rcases ha_ball with ⟨x, hx, hx_eq⟩
      refine ⟨x, hx, ?_⟩
      dsimp only [ψ_W]
      rw [hx_eq, hFix_θ (I₀ a) ha_Atil, (hInv_I₀ a (hW_punc (hA_sub_W ha))).2]

  
  obtain ⟨ψ₀, hCont_ψ₀, hInj_ψ₀, hψ₀_sub_DA, hOpen_U₀, hA_sub_U₀⟩ :=
    hCell_A_DA D_A hOpen_DA Set.Subset.rfl hA_sub_DA
  let Q₀ : Set R3 := ψ₀ '' closedCube3 1
  let U₀ : Set R3 := ψ₀ '' openCube3 1
  have hComp_Q₀ : IsCompact Q₀ := (hCompactCube 1).image_of_continuousOn hCont_ψ₀
  have hU₀_sub_Q₀ : U₀ ⊆ Q₀ := Set.image_mono (hOpenSubClosed 1)
  have hQ₀_sub_Ein : Q₀ ⊆ E_in := hψ₀_sub_DA.trans hDA_sub_Ein
  obtain ⟨ψ₀_inv, hCont_ψ₀inv, hMaps_ψ₀inv, hLeft_ψ₀, hRight_ψ₀⟩ :=
    hCompactInv (hCompactCube 1) hCont_ψ₀ hInj_ψ₀
  have hMaps_ψ₀ : Set.MapsTo ψ₀ (closedCube3 1) Q₀ := fun x hx => Set.mem_image_of_mem ψ₀ hx

  
  let M₀ : Set R3 := ψ₀_inv '' A
  have hA_sub_Q₀ : A ⊆ Q₀ := hA_sub_U₀.trans hU₀_sub_Q₀
  have hComp_M₀ : IsCompact M₀ :=
    hComp_A.image_of_continuousOn (hCont_ψ₀inv.mono hA_sub_Q₀)
  have hNe_M₀ : M₀.Nonempty := hNe_A.image ψ₀_inv
  have hM₀_sub_open1 : M₀ ⊆ openCube3 1 := by
    rintro x ⟨a, ha, rfl⟩
    rcases hA_sub_U₀ ha with ⟨u, hu, rfl⟩
    rw [hLeft_ψ₀ u (hOpenSubClosed 1 hu)]
    exact hu

  obtain ⟨h_inf, hCont_hinf, hImg_hinf, hFix_hinf, hFib_hinf⟩ :=
    cellular_cube_shrinking_surjection M₀ hComp_M₀ hNe_M₀ hM₀_sub_open1 (by
      intro W hOpenW hW_sub_open1 hM₀_sub_W
      let W_amb : Set R3 := ψ₀ '' W
      have hOpen_Wamb : IsOpen W_amb := by
        have hEq : W_amb = U₀ ∩ ψ₀_inv ⁻¹' W := by
          ext y
          constructor
          · rintro ⟨x, hx, rfl⟩
            have hx_open : x ∈ openCube3 1 := hW_sub_open1 hx
            refine ⟨Set.mem_image_of_mem ψ₀ hx_open, ?_⟩
            change ψ₀_inv (ψ₀ x) ∈ W
            rw [hLeft_ψ₀ x (hOpenSubClosed 1 hx_open)]
            exact hx
          · rintro ⟨hy_U₀, hy_pre⟩
            exact ⟨ψ₀_inv y, hy_pre, hRight_ψ₀ y (hU₀_sub_Q₀ hy_U₀)⟩
        rw [hEq]
        exact (hCont_ψ₀inv.mono hU₀_sub_Q₀).isOpen_inter_preimage hOpen_U₀ hOpenW
      have hWamb_sub_DA : W_amb ⊆ D_A :=
        (Set.image_mono hW_sub_open1).trans (hU₀_sub_Q₀.trans hψ₀_sub_DA)
      have hA_sub_Wamb : A ⊆ W_amb := by
        intro a ha
        exact ⟨ψ₀_inv a, hM₀_sub_W (Set.mem_image_of_mem ψ₀_inv ha),
          hRight_ψ₀ a (hA_sub_Q₀ ha)⟩
      obtain ⟨ψ_W, hCont_ψW, hInj_ψW, hSub_ψW, hOpen_ψW, hA_sub_ψW⟩ :=
        hCell_A_DA W_amb hOpen_Wamb hWamb_sub_DA hA_sub_Wamb
      have hMaps_ψW_Q₀ : Set.MapsTo ψ_W (closedCube3 1) Q₀ := by
        intro x hx
        exact (Set.image_mono (hW_sub_open1.trans (hOpenSubClosed 1)))
          (hSub_ψW (Set.mem_image_of_mem ψ_W hx))
      let α : R3 → R3 := fun x => ψ₀_inv (ψ_W x)
      refine ⟨α, hCont_ψ₀inv.comp hCont_ψW hMaps_ψW_Q₀, ?_, ?_, ?_, ?_⟩
      · intro x₁ hx₁ x₂ hx₂ hEq
        dsimp only [α] at hEq
        have hψ_eq : ψ_W x₁ = ψ_W x₂ := by
          calc ψ_W x₁ = ψ₀ (ψ₀_inv (ψ_W x₁)) := (hRight_ψ₀ _ (hMaps_ψW_Q₀ hx₁)).symm
            _ = ψ₀ (ψ₀_inv (ψ_W x₂)) := by rw [hEq]
            _ = ψ_W x₂ := hRight_ψ₀ _ (hMaps_ψW_Q₀ hx₂)
        exact hInj_ψW hx₁ hx₂ hψ_eq
      · rintro u ⟨x, hx, rfl⟩
        rcases hSub_ψW (Set.mem_image_of_mem ψ_W hx) with ⟨w, hw, hEq⟩
        dsimp only [α]
        rw [← hEq, hLeft_ψ₀ w (hOpenSubClosed 1 (hW_sub_open1 hw))]
        exact hw
      · have hEq : α '' openCube3 1 = openCube3 1 ∩ ψ₀ ⁻¹' (ψ_W '' openCube3 1) := by
          ext u
          constructor
          · rintro ⟨x, hx, rfl⟩
            have hx_cl : x ∈ closedCube3 1 := hOpenSubClosed 1 hx
            rcases hSub_ψW (Set.mem_image_of_mem ψ_W hx_cl) with ⟨w, hw, hEq⟩
            refine ⟨?_, ?_⟩
            · dsimp only [α]
              rw [← hEq, hLeft_ψ₀ w (hOpenSubClosed 1 (hW_sub_open1 hw))]
              exact hW_sub_open1 hw
            · change ψ₀ (ψ₀_inv (ψ_W x)) ∈ ψ_W '' openCube3 1
              rw [hRight_ψ₀ (ψ_W x) (hMaps_ψW_Q₀ hx_cl)]
              exact Set.mem_image_of_mem ψ_W hx
          · rintro ⟨hu_open, x, hx, hEq⟩
            refine ⟨x, hx, ?_⟩
            dsimp only [α]
            rw [hEq, hLeft_ψ₀ u (hOpenSubClosed 1 hu_open)]
        rw [hEq]
        exact (hCont_ψ₀.mono (hOpenSubClosed 1)).isOpen_inter_preimage (hOpenCube 1) hOpen_ψW
      · rintro u ⟨a, ha, rfl⟩
        rcases hA_sub_ψW ha with ⟨x, hx, hEq⟩
        refine ⟨x, hx, ?_⟩
        dsimp only [α]
        rw [hEq])

  
  have hComp_Cin : IsCompact C_in := (hCompactCube 1).diff (hOpenCube (3 / 4))
  obtain ⟨e_in_inv, hCont_einv, hMaps_einv, hLeft_einv, hRight_einv⟩ :=
    hCompactInv hComp_Cin (hCont_e.mono hCin_sub_Cbic) (hInj_e.mono hCin_sub_Cbic)

  let π_cube : R3 → R3 := fun y => if y ∈ A then 0 else lam_in (e_in_inv y)
  have hπ_on_eCin : Set.EqOn π_cube (fun y => lam_in (e_in_inv y)) (e '' C_in) := by
    rintro y ⟨u, hu, rfl⟩
    dsimp only [π_cube]
    by_cases hyA : e u ∈ A
    · simp only [hyA, ↓reduceIte]
      rcases hyA with hy_in | ⟨v, hv, hEq⟩
      · exfalso
        exact hNot_Uin_e (e u) hy_in (Set.mem_image_of_mem e (hCin_sub_Cbic hu))
      · have huv : u = v := hInj_e (hCin_sub_Cbic hu) (hKin_sub_Cbic hv) hEq.symm
        rw [hLeft_einv u hu, huv, hLam_Kin v hv]
    · simp only [hyA, ↓reduceIte]

  have hCont_π : ContinuousOn π_cube E_in := by
    rw [hEin_eq]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hClosed_A hComp_eCin.isClosed
    · refine (continuousOn_const : ContinuousOn (fun _ : R3 => (0 : R3)) A).congr ?_
      intro y hy
      simp [π_cube, hy]
    · exact (hCont_lam.comp hCont_einv hMaps_einv).congr hπ_on_eCin

  have hImg_π : π_cube '' E_in = closedCube3 1 := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      by_cases hyA : y ∈ A
      · simp only [π_cube, hyA, ↓reduceIte]
        intro i; simp
      · have hy_eCin : y ∈ e '' C_in := by
          rw [hEin_eq] at hy
          rcases hy with h1 | h2
          · exfalso; exact hyA h1
          · exact h2
        rw [hπ_on_eCin hy_eCin]
        exact hMaps_lam (hMaps_einv hy_eCin)
    · intro hx
      by_cases hx0 : x = 0
      · subst hx0
        rcases hNe_A with ⟨a, ha⟩
        refine ⟨a, ?_, ?_⟩
        · rw [hEin_eq]; exact Or.inl ha
        · simp [π_cube, ha]
      · obtain ⟨hu_mem, hlam_eq⟩ := hLam_bij_out x ⟨hx, hx0⟩
        refine ⟨e (lam_in_inv x), ?_, ?_⟩
        · exact Or.inr (Set.mem_image_of_mem e hu_mem.1)
        · rw [hπ_on_eCin (Set.mem_image_of_mem e hu_mem.1)]
          dsimp only
          rw [hLeft_einv (lam_in_inv x) hu_mem.1, hlam_eq]

  have hEin_diff_A : ∀ {y : R3}, y ∈ E_in → y ∉ A →
      ∃ u ∈ C_in \ K_in, e u = y := by
    intro y hy hyA
    rw [hEin_eq] at hy
    rcases hy with h1 | ⟨u, hu, rfl⟩
    · exfalso; exact hyA h1
    · refine ⟨u, ⟨hu, ?_⟩, rfl⟩
      intro huK
      exact hyA (Or.inr (Set.mem_image_of_mem e huK))

  have hFib_π : ∀ y₁ ∈ E_in, ∀ y₂ ∈ E_in,
      π_cube y₁ = π_cube y₂ ↔ (y₁ = y₂ ∨ (y₁ ∈ A ∧ y₂ ∈ A)) := by
    intro y₁ hy₁ y₂ hy₂
    constructor
    · intro hEq
      by_cases h1 : y₁ ∈ A
      · by_cases h2 : y₂ ∈ A
        · exact Or.inr ⟨h1, h2⟩
        · exfalso
          obtain ⟨u₂, hu₂, rfl⟩ := hEin_diff_A hy₂ h2
          simp only [π_cube, h1, h2, ↓reduceIte, hLeft_einv u₂ hu₂.1] at hEq
          exact (hLam_bij_in u₂ hu₂).1 hEq.symm
      · by_cases h2 : y₂ ∈ A
        · exfalso
          obtain ⟨u₁, hu₁, rfl⟩ := hEin_diff_A hy₁ h1
          simp only [π_cube, h1, h2, ↓reduceIte, hLeft_einv u₁ hu₁.1] at hEq
          exact (hLam_bij_in u₁ hu₁).1 hEq
        · obtain ⟨u₁, hu₁, rfl⟩ := hEin_diff_A hy₁ h1
          obtain ⟨u₂, hu₂, rfl⟩ := hEin_diff_A hy₂ h2
          simp only [π_cube, h1, h2, ↓reduceIte,
            hLeft_einv u₁ hu₁.1, hLeft_einv u₂ hu₂.1] at hEq
          have hu_eq : u₁ = u₂ := by
            calc u₁ = lam_in_inv (lam_in u₁) := (hLam_bij_in u₁ hu₁).2.symm
              _ = lam_in_inv (lam_in u₂) := by rw [hEq]
              _ = u₂ := (hLam_bij_in u₂ hu₂).2
          exact Or.inl (congrArg e hu_eq)
    · rintro (rfl | ⟨h1, h2⟩)
      · rfl
      · simp [π_cube, h1, h2]

  
  obtain ⟨B_homeo, B_homeo_inv, hCont_B, hCont_Binv, hMaps_B, hMaps_Binv,
      hLeft_B, hRight_B, hB_out_Q₀⟩ :=
    compact_single_fiber_quotient_homeo A Q₀ U₀ E_in ψ₀ ψ₀_inv h_inf π_cube
      hComp_Q₀ hComp_Ein hOpen_U₀ hA_sub_U₀ hU₀_sub_Q₀ hQ₀_sub_Ein
      hCont_ψ₀ hCont_ψ₀inv hMaps_ψ₀ hMaps_ψ₀inv hLeft_ψ₀ hRight_ψ₀ rfl
      hCont_hinf hImg_hinf hFix_hinf hFib_hinf hCont_π hImg_π hFib_π

  refine ⟨B_homeo, B_homeo_inv, hCont_B, hCont_Binv, hMaps_B, hMaps_Binv,
    hLeft_B, hRight_B, ?_⟩
  intro x hx
  have hx_Cin : x ∈ C_in :=
    ⟨hx.1, fun h => hx.2 (hOpenMono (by norm_num) h)⟩
  have hex_Ein : e x ∈ E_in := Or.inr (Set.mem_image_of_mem e hx_Cin)
  have hex_not_DA : e x ∉ D_A := by
    rintro (hy_in | ⟨u, hu, hEq⟩)
    · exact hNot_Uin_e (e x) hy_in (Set.mem_image_of_mem e (hCin_sub_Cbic hx_Cin))
    · have hux : u = x := hInj_e
        ⟨hOpenSubClosed _ (hOpenMono (by norm_num) hu.1), hu.2⟩
        (hCin_sub_Cbic hx_Cin) hEq
      exact hx.2 (hux ▸ hu.1)
  have hex_not_Q₀ : e x ∉ Q₀ := fun hQ => hex_not_DA (hψ₀_sub_DA hQ)
  have hπ_ex : π_cube (e x) = x := by
    rw [hπ_on_eCin (Set.mem_image_of_mem e hx_Cin)]
    dsimp only
    rw [hLeft_einv x hx_Cin, hLam_bdry x hx]
  calc B_homeo x = B_homeo (π_cube (e x)) := by rw [hπ_ex]
    _ = e x := hB_out_Q₀ (e x) ⟨hex_Ein, hex_not_Q₀⟩


theorem zh_clopen_component_and_star_chart_balls : ∀ (M : ZHCombMan3) (γ₀ : ℝ → (Fin M.n → ℝ)),
      IsZHOrientablePLMan3 M →
      ContinuousOn γ₀ (Set.Icc (0 : ℝ) 1) →
      Set.MapsTo γ₀ (Set.Icc (0 : ℝ) 1) M.bdryCarrier →
      IsZHNullhomotopicLoopIn M.carrier γ₀ →
      ∃ (T₀ : List (Fin M.n × Fin M.n × Fin M.n × Fin M.n))
        (C₀ : Set (Fin M.n → ℝ))
        (φ_star : Fin M.n → (Fin M.n → ℝ) → R3)
        (cells_vt : Fin M.n → (Fin M.n × Fin M.n × Fin M.n × Fin M.n) → List PolyCell3),
        ZHClopenStarChartSpec M T₀ C₀ φ_star cells_vt ∧
        Set.MapsTo γ₀ (Set.Icc (0 : ℝ) 1) (C₀ ∩ M.bdryCarrier) ∧
        IsZHNullhomotopicLoopIn C₀ γ₀ :=
by
  intro M γ₀ hMan _hContγ hMapsγ hNull
  obtain ⟨_hTets_ne, hNodup_M, hCard4_M, _hCover_M, _hFaceCnt_M, hOrient_M, hCharts_M⟩ := hMan
  have hSimpMono : ∀ {s₁ s₂ : Finset (Fin M.n)}, s₁ ⊆ s₂ →
      zhSimplexCarrier M.n s₁ ⊆ zhSimplexCarrier M.n s₂ := by
    intro s₁ s₂ hSub w ⟨hw_nn, hw_sum, hw_supp⟩
    exact ⟨hw_nn, hw_sum, fun i hi => hw_supp i (fun hs₁ => hi (hSub hs₁))⟩
  have hBdrySubCarr : M.bdryCarrier ⊆ M.carrier := by
    rintro w ⟨f, ⟨_hf_card, hLen1⟩, hw_f⟩
    cases hL : M.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) with
    | nil => simp [hL] at hLen1
    | cons t ts =>
      have ht_filt : t ∈ M.tets.filter (fun t => decide (f ⊆ zhTetFinset t)) := by simp [hL]
      obtain ⟨ht_M, hSub_dec⟩ := List.mem_filter.mp ht_filt
      exact ⟨t, ht_M, hSimpMono (decide_eq_true_eq.mp hSub_dec) hw_f⟩
  have hClosedSimp : ∀ s : Finset (Fin M.n), IsClosed (zhSimplexCarrier M.n s) := by
    intro s
    have hEq : zhSimplexCarrier M.n s =
        (⋂ i : Fin M.n, {w : Fin M.n → ℝ | 0 ≤ w i}) ∩
        ({w : Fin M.n → ℝ | ∑ i : Fin M.n, w i = 1} ∩
         ⋂ i : Fin M.n, {w : Fin M.n → ℝ | i ∉ s → w i = 0}) := by
      ext w
      simp [zhSimplexCarrier]
    rw [hEq]
    refine (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      ((isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i)
        continuous_const).inter (isClosed_iInter fun i => ?_))
    by_cases hi : i ∈ s
    · have hUniv : {w : Fin M.n → ℝ | i ∉ s → w i = 0} = Set.univ := by
        ext w; simp [hi]
      rw [hUniv]
      exact isClosed_univ
    · have hZero : {w : Fin M.n → ℝ | i ∉ s → w i = 0} = {w : Fin M.n → ℝ | w i = 0} := by
        ext w; simp [hi]
      rw [hZero]
      exact isClosed_eq (continuous_apply i) continuous_const
  have hCompSimp : ∀ s : Finset (Fin M.n), IsCompact (zhSimplexCarrier M.n s) := by
    intro s
    refine IsCompact.of_isClosed_subset
      (isCompact_univ_pi fun _ : Fin M.n => isCompact_Icc (a := (0 : ℝ)) (b := 1))
      (hClosedSimp s) ?_
    intro w hw i _
    refine ⟨hw.1 i, ?_⟩
    calc w i ≤ ∑ j : Fin M.n, w j := Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
      _ = 1 := hw.2.1
  have hConvSimp : ∀ s : Finset (Fin M.n), Convex ℝ (zhSimplexCarrier M.n s) := by
    intro s w₁ hw₁ w₂ hw₂ a b ha hb hab
    refine ⟨fun i => add_nonneg (mul_nonneg ha (hw₁.1 i)) (mul_nonneg hb (hw₂.1 i)), ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hw₁.2.1, hw₂.2.1, mul_one, hab]
    · intro i hi
      simp [hw₁.2.2 i hi, hw₂.2.2 i hi]
  have hSingleMem : ∀ {s : Finset (Fin M.n)} {v : Fin M.n},
      v ∈ s → Pi.single v (1 : ℝ) ∈ zhSimplexCarrier M.n s := by
    intro s v hv
    refine ⟨fun i => ?_, Fintype.sum_pi_single' v (1 : ℝ), fun i hi => ?_⟩
    · by_cases hiv : i = v
      · subst hiv; simp
      · simp [Pi.single_eq_of_ne hiv]
    · have hiv : i ≠ v := fun hEq => hi (hEq ▸ hv)
      exact Pi.single_eq_of_ne hiv _
  have hPosMem : ∀ {s : Finset (Fin M.n)} {w : Fin M.n → ℝ} {v : Fin M.n},
      w ∈ zhSimplexCarrier M.n s → 0 < w v → v ∈ s := by
    intro s w v hw hpos
    by_contra hv_not
    have h0 : w v = 0 := hw.2.2 v hv_not
    linarith
  have hExistsPos : ∀ {s : Finset (Fin M.n)} {w : Fin M.n → ℝ},
      w ∈ zhSimplexCarrier M.n s → ∃ v : Fin M.n, 0 < w v := by
    intro s w hw
    by_contra hno
    have hzero : ∀ i : Fin M.n, w i = 0 := fun i =>
      le_antisymm (not_lt.mp fun hi => hno ⟨i, hi⟩) (hw.1 i)
    have hsum0 : ∑ i : Fin M.n, w i = 0 := Finset.sum_eq_zero fun i _ => hzero i
    linarith [hw.2.1]
  have h0_Icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨t_start, ht_start_M, hγ0_start⟩ := hBdrySubCarr (hMapsγ h0_Icc)
  let tetAdj : (Fin M.n × Fin M.n × Fin M.n × Fin M.n) →
      (Fin M.n × Fin M.n × Fin M.n × Fin M.n) → Prop :=
    fun t₁ t₂ => t₁ ∈ M.tets ∧ t₂ ∈ M.tets ∧ (zhTetFinset t₁ ∩ zhTetFinset t₂).Nonempty
  let T₀ : List (Fin M.n × Fin M.n × Fin M.n × Fin M.n) :=
    M.tets.filter (fun t => @decide (Relation.ReflTransGen tetAdj t_start t)
      (Classical.propDecidable _))
  let T₁ : List (Fin M.n × Fin M.n × Fin M.n × Fin M.n) :=
    M.tets.filter (fun t => !@decide (Relation.ReflTransGen tetAdj t_start t)
      (Classical.propDecidable _))
  have hMem_T₀ : ∀ t, t ∈ T₀ ↔ t ∈ M.tets ∧ Relation.ReflTransGen tetAdj t_start t := by
    intro t
    simp [T₀]
  have hMem_T₁ : ∀ t, t ∈ T₁ ↔ t ∈ M.tets ∧ ¬ Relation.ReflTransGen tetAdj t_start t := by
    intro t
    simp [T₁]
  have ht_start_T₀ : t_start ∈ T₀ :=
    (hMem_T₀ t_start).mpr ⟨ht_start_M, Relation.ReflTransGen.refl⟩
  have hT₀_ne : T₀ ≠ [] := List.ne_nil_of_mem ht_start_T₀
  have hT₀_nodup : (T₀.map zhTetFinset).Nodup :=
    List.Nodup.sublist ((List.filter_sublist).map zhTetFinset) hNodup_M
  have hVertSat : ∀ t ∈ M.tets, ∀ v ∈ zhTetFinset t,
      (∃ t₀ ∈ T₀, v ∈ zhTetFinset t₀) → t ∈ T₀ := by
    rintro t ht_M v hv_t ⟨t₀, ht₀_T₀, hv_t₀⟩
    obtain ⟨ht₀_M, hReach₀⟩ := (hMem_T₀ t₀).mp ht₀_T₀
    have hAdj : tetAdj t₀ t := ⟨ht₀_M, ht_M, ⟨v, Finset.mem_inter.mpr ⟨hv_t₀, hv_t⟩⟩⟩
    exact (hMem_T₀ t).mpr ⟨ht_M, Relation.ReflTransGen.tail hReach₀ hAdj⟩
  let C₀ : Set (Fin M.n → ℝ) :=
    {w : Fin M.n → ℝ | ∃ t ∈ T₀, w ∈ zhSimplexCarrier M.n (zhTetFinset t)}
  let C₁ : Set (Fin M.n → ℝ) :=
    {w : Fin M.n → ℝ | ∃ t ∈ T₁, w ∈ zhSimplexCarrier M.n (zhTetFinset t)}
  have hC₀_sub_M : C₀ ⊆ M.carrier := by
    rintro w ⟨t, ht_T₀, hw_t⟩
    exact ⟨t, ((hMem_T₀ t).mp ht_T₀).1, hw_t⟩
  have hListClosedComp : ∀ L : List (Fin M.n × Fin M.n × Fin M.n × Fin M.n),
      IsClosed {w : Fin M.n → ℝ | ∃ t ∈ L, w ∈ zhSimplexCarrier M.n (zhTetFinset t)} ∧
      IsCompact {w : Fin M.n → ℝ | ∃ t ∈ L, w ∈ zhSimplexCarrier M.n (zhTetFinset t)} := by
    intro L
    induction L with
    | nil =>
      have hEmpty : {w : Fin M.n → ℝ | ∃ t ∈ ([] : List _),
          w ∈ zhSimplexCarrier M.n (zhTetFinset t)} = ∅ := by
        ext w; simp
      rw [hEmpty]
      exact ⟨isClosed_empty, isCompact_empty⟩
    | cons a as ih =>
      have hCons : {w : Fin M.n → ℝ | ∃ t ∈ a :: as,
          w ∈ zhSimplexCarrier M.n (zhTetFinset t)} =
          zhSimplexCarrier M.n (zhTetFinset a) ∪
          {w : Fin M.n → ℝ | ∃ t ∈ as, w ∈ zhSimplexCarrier M.n (zhTetFinset t)} := by
        ext w; simp
      rw [hCons]
      exact ⟨(hClosedSimp _).union ih.1, (hCompSimp _).union ih.2⟩
  have hClosed_C₀ : IsClosed C₀ := (hListClosedComp T₀).1
  have hComp_C₀ : IsCompact C₀ := (hListClosedComp T₀).2
  have hClosed_C₁ : IsClosed C₁ := (hListClosedComp T₁).1
  have hCarrSub : M.carrier ⊆ C₀ ∪ C₁ := by
    rintro w ⟨t, ht_M, hw_t⟩
    rcases Classical.em (Relation.ReflTransGen tetAdj t_start t) with hR | hnR
    · exact Or.inl ⟨t, (hMem_T₀ t).mpr ⟨ht_M, hR⟩, hw_t⟩
    · exact Or.inr ⟨t, (hMem_T₁ t).mpr ⟨ht_M, hnR⟩, hw_t⟩
  have hDisj_C₀_C₁ : C₀ ∩ C₁ = ∅ := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨t₀, ht₀_T₀, hw_t₀⟩ ⟨t₁, ht₁_T₁, hw_t₁⟩
    obtain ⟨v, hv_pos⟩ := hExistsPos hw_t₀
    have hv_t₀ : v ∈ zhTetFinset t₀ := hPosMem hw_t₀ hv_pos
    have hv_t₁ : v ∈ zhTetFinset t₁ := hPosMem hw_t₁ hv_pos
    obtain ⟨ht₁_M, hnR₁⟩ := (hMem_T₁ t₁).mp ht₁_T₁
    have ht₁_T₀ : t₁ ∈ T₀ := hVertSat t₁ ht₁_M v hv_t₁ ⟨t₀, ht₀_T₀, hv_t₀⟩
    exact hnR₁ ((hMem_T₀ t₁).mp ht₁_T₀).2
  have hPropOpen : ∀ (A B : Set (Fin M.n → ℝ)),
      IsOpen A → IsOpen B → C₀ ⊆ A ∪ B → C₀ ∩ (A ∩ B) = ∅ →
      zhSimplexCarrier M.n (zhTetFinset t_start) ⊆ A →
      ∀ t, Relation.ReflTransGen tetAdj t_start t → t ∈ M.tets →
        zhSimplexCarrier M.n (zhTetFinset t) ⊆ A := by
    intro A B hA hB hCov hDisj hStart t hReach
    induction hReach with
    | refl =>
      intro _
      exact hStart
    | @tail t₁ t₂ hReach₁ hAdj ih =>
      intro _ht₂_M
      obtain ⟨ht₁_M, ht₂_M, ⟨v₀, hv₀⟩⟩ := hAdj
      have hSub₁ : zhSimplexCarrier M.n (zhTetFinset t₁) ⊆ A := ih ht₁_M
      have ht₁_T₀ : t₁ ∈ T₀ := (hMem_T₀ t₁).mpr ⟨ht₁_M, hReach₁⟩
      have ht₂_T₀ : t₂ ∈ T₀ :=
        (hMem_T₀ t₂).mpr ⟨ht₂_M, Relation.ReflTransGen.tail hReach₁ ⟨ht₁_M, ht₂_M, ⟨v₀, hv₀⟩⟩⟩
      have hΔ₂_C₀ : zhSimplexCarrier M.n (zhTetFinset t₂) ⊆ C₀ := fun w hw => ⟨t₂, ht₂_T₀, hw⟩
      have hΔ₂_disj : zhSimplexCarrier M.n (zhTetFinset t₂) ∩ (A ∩ B) = ∅ :=
        Set.eq_empty_of_subset_empty
          (by rw [← hDisj]; exact Set.inter_subset_inter_left _ hΔ₂_C₀)
      rcases isPreconnected_iff_subset_of_disjoint.mp
          (hConvSimp (zhTetFinset t₂)).isPreconnected A B hA hB
          (Set.Subset.trans hΔ₂_C₀ hCov) hΔ₂_disj with hSub₂A | hSub₂B
      · exact hSub₂A
      · exfalso
        obtain ⟨hv₀_1, hv₀_2⟩ := Finset.mem_inter.mp hv₀
        have hp₁ : Pi.single v₀ (1 : ℝ) ∈ zhSimplexCarrier M.n (zhTetFinset t₁) := hSingleMem hv₀_1
        have hp₂ : Pi.single v₀ (1 : ℝ) ∈ zhSimplexCarrier M.n (zhTetFinset t₂) := hSingleMem hv₀_2
        have hp_mem : Pi.single v₀ (1 : ℝ) ∈ C₀ ∩ (A ∩ B) :=
          ⟨⟨t₁, ht₁_T₀, hp₁⟩, hSub₁ hp₁, hSub₂B hp₂⟩
        rw [hDisj] at hp_mem
        exact hp_mem
  have hPre_C₀ : IsPreconnected C₀ := by
    rw [isPreconnected_iff_subset_of_disjoint]
    intro u v hu hv hCov hDisj
    have hΔ₀_C₀ : zhSimplexCarrier M.n (zhTetFinset t_start) ⊆ C₀ :=
      fun w hw => ⟨t_start, ht_start_T₀, hw⟩
    have hΔ₀_disj : zhSimplexCarrier M.n (zhTetFinset t_start) ∩ (u ∩ v) = ∅ :=
      Set.eq_empty_of_subset_empty
        (by rw [← hDisj]; exact Set.inter_subset_inter_left _ hΔ₀_C₀)
    rcases isPreconnected_iff_subset_of_disjoint.mp
        (hConvSimp (zhTetFinset t_start)).isPreconnected u v hu hv
        (Set.Subset.trans hΔ₀_C₀ hCov) hΔ₀_disj with hStart_u | hStart_v
    · left
      rintro w ⟨t, ht_T₀, hw_t⟩
      obtain ⟨ht_M, hReach⟩ := (hMem_T₀ t).mp ht_T₀
      exact hPropOpen u v hu hv hCov hDisj hStart_u t hReach ht_M hw_t
    · right
      have hCov' : C₀ ⊆ v ∪ u := by rwa [Set.union_comm]
      have hDisj' : C₀ ∩ (v ∩ u) = ∅ := by rwa [Set.inter_comm v u]
      rintro w ⟨t, ht_T₀, hw_t⟩
      obtain ⟨ht_M, hReach⟩ := (hMem_T₀ t).mp ht_T₀
      exact hPropOpen v u hv hu hCov' hDisj' hStart_v t hReach ht_M hw_t
  obtain ⟨H, p_base, _hp_base_M, hCont_H, hMaps_H, hPer_H, hEnd_H⟩ := hNull
  let Q_sq : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  let S_H : Set (Fin M.n → ℝ) := H '' Q_sq
  have hPre_SH : IsPreconnected S_H :=
    (isPreconnected_Icc.prod isPreconnected_Icc).image H hCont_H
  have hSH_cov : S_H ⊆ C₀ ∪ C₁ := by
    rintro _ ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
    exact hCarrSub (hMaps_H s hs t ht)
  have hSH_disj : S_H ∩ (C₀ ∩ C₁) = ∅ := by
    rw [hDisj_C₀_C₁, Set.inter_empty]
  have hSH_sub_C₀ : S_H ⊆ C₀ := by
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp
        hPre_SH C₀ C₁ hClosed_C₀ hClosed_C₁ hSH_cov hSH_disj with hSub₀ | hSub₁
    · exact hSub₀
    · exfalso
      have hγ0_SH : γ₀ 0 ∈ S_H := by
        rw [← (hEnd_H 0 h0_Icc).1]
        exact ⟨(0, 0), ⟨h0_Icc, h0_Icc⟩, rfl⟩
      have hγ0_C₀ : γ₀ 0 ∈ C₀ := ⟨t_start, ht_start_T₀, hγ0_start⟩
      have hγ0_both : γ₀ 0 ∈ C₀ ∩ C₁ := ⟨hγ0_C₀, hSub₁ hγ0_SH⟩
      rw [hDisj_C₀_C₁] at hγ0_both
      exact hγ0_both
  have hMaps_C₀_bdry : Set.MapsTo γ₀ (Set.Icc (0 : ℝ) 1) (C₀ ∩ M.bdryCarrier) := by
    intro t ht
    refine ⟨?_, hMapsγ ht⟩
    rw [← (hEnd_H t ht).1]
    exact hSH_sub_C₀ ⟨(0, t), ⟨h0_Icc, ht⟩, rfl⟩
  have hNull_C₀ : IsZHNullhomotopicLoopIn C₀ γ₀ := by
    have h1_Icc : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hp_C₀ : p_base ∈ C₀ := by
      rw [← (hEnd_H 0 h0_Icc).2]
      exact hSH_sub_C₀ ⟨(1, 0), ⟨h1_Icc, h0_Icc⟩, rfl⟩
    exact ⟨H, p_base, hp_C₀, hCont_H,
      fun s hs t ht => hSH_sub_C₀ ⟨(s, t), ⟨hs, ht⟩, rfl⟩, hPer_H, hEnd_H⟩
  let IsBdryVert : Fin M.n → Prop := fun v => ∃ f : Finset (Fin M.n), M.isBdryFace f ∧ v ∈ f
  let H_plus : Set R3 := {x : R3 | x ∈ closedCube3 1 ∧ 0 ≤ x 2}
  let ChartPairSpec : Fin M.n → (((Fin M.n → ℝ) → R3) × (R3 → (Fin M.n → ℝ))) → Prop :=
    fun v pq =>
      (∀ t ∈ M.tets, v ∈ zhTetFinset t →
        IsPiecewiseAffineMapOn stdTetSet3 (pq.1 ∘ zhStdTetEmbed M.n t)) ∧
      (∀ w ∈ M.closedStar v, pq.2 (pq.1 w) = w) ∧
      (¬ IsBdryVert v →
        ContinuousOn pq.2 (closedCube3 1) ∧
        Set.MapsTo pq.1 (M.closedStar v) (closedCube3 1) ∧
        Set.MapsTo pq.2 (closedCube3 1) (M.closedStar v) ∧
        (∀ x ∈ closedCube3 1, pq.1 (pq.2 x) = x) ∧
        pq.1 '' {w ∈ M.closedStar v | w v = 0} = closedCube3 1 \ openCube3 1) ∧
      (IsBdryVert v →
        ContinuousOn pq.2 H_plus ∧
        Set.MapsTo pq.1 (M.closedStar v) H_plus ∧
        Set.MapsTo pq.2 H_plus (M.closedStar v) ∧
        (∀ x ∈ H_plus, pq.1 (pq.2 x) = x) ∧
        pq.1 '' (M.closedStar v ∩ M.bdryCarrier) = {x : R3 | x ∈ closedCube3 1 ∧ x 2 = 0} ∧
        pq.1 '' {w ∈ M.closedStar v | w v = 0} =
          {x : R3 | x ∈ closedCube3 1 \ openCube3 1 ∧ 0 ≤ x 2})
  have hExistsChart : ∀ v : Fin M.n, ∃ pq, ChartPairSpec v pq := by
    intro v
    by_cases hb : IsBdryVert v
    · obtain ⟨φ_v, ψ_v, _hCont_φ, hPA_ψ, hPA_tet, hMaps_φ, hMaps_ψ, hLeft, hRight, _h0,
          hBdryImg, hRimImg⟩ := (hCharts_M v).2 hb
      exact ⟨(φ_v, ψ_v), hPA_tet, hLeft, fun hnb => absurd hb hnb,
        fun _ => ⟨hPA_ψ.1, hMaps_φ, hMaps_ψ, hRight, hBdryImg, hRimImg⟩⟩
    · obtain ⟨φ_v, ψ_v, _hCont_φ, hPA_ψ, hPA_tet, hMaps_φ, hMaps_ψ, hLeft, hRight, _h0,
          hRimImg⟩ := (hCharts_M v).1 (fun f hf hv => hb ⟨f, hf, hv⟩)
      exact ⟨(φ_v, ψ_v), hPA_tet, hLeft,
        fun _ => ⟨hPA_ψ.1, hMaps_φ, hMaps_ψ, hRight, hRimImg⟩,
        fun hb' => absurd hb' hb⟩
  rcases Classical.axiomOfChoice hExistsChart with ⟨chartPair, hChartSpec⟩
  let φ_star : Fin M.n → (Fin M.n → ℝ) → R3 := fun v => (chartPair v).1
  let ψ_star : Fin M.n → R3 → (Fin M.n → ℝ) := fun v => (chartPair v).2
  have hExistsCells : ∀ vt : Fin M.n × (Fin M.n × Fin M.n × Fin M.n × Fin M.n),
      ∃ cells : List PolyCell3,
        (vt.2 ∈ M.tets ∧ vt.1 ∈ zhTetFinset vt.2) →
          IsPolyCellPartition stdTetSet3 cells ∧
          ∀ H ∈ cells, ∃ A : R3 →ᵃ[ℝ] R3,
            Set.EqOn (φ_star vt.1 ∘ zhStdTetEmbed M.n vt.2) A (polyCellSet H) := by
    intro vt
    by_cases hvt : vt.2 ∈ M.tets ∧ vt.1 ∈ zhTetFinset vt.2
    · obtain ⟨_hCont, cells, hPart, hAff⟩ := (hChartSpec vt.1).1 vt.2 hvt.1 hvt.2
      exact ⟨cells, fun _ => ⟨hPart, hAff⟩⟩
    · exact ⟨[], fun h => absurd h hvt⟩
  rcases Classical.axiomOfChoice hExistsCells with ⟨cellsPair, hCellsSpec⟩
  let cells_vt : Fin M.n → (Fin M.n × Fin M.n × Fin M.n × Fin M.n) → List PolyCell3 :=
    fun v t => cellsPair (v, t)
  have hInj_φ : ∀ v : Fin M.n, Set.InjOn (φ_star v) (M.closedStar v) := by
    intro v w₁ hw₁ w₂ hw₂ hEq
    calc w₁ = ψ_star v (φ_star v w₁) := ((hChartSpec v).2.1 w₁ hw₁).symm
      _ = ψ_star v (φ_star v w₂) := by rw [hEq]
      _ = w₂ := (hChartSpec v).2.1 w₂ hw₂
  have hPosBdryImpBdryVert : ∀ (v₀ : Fin M.n) (w : Fin M.n → ℝ),
      0 < w v₀ → w ∈ M.bdryCarrier → IsBdryVert v₀ := by
    rintro v₀ w hw_pos ⟨f, hf_bdry, hw_f⟩
    exact ⟨f, hf_bdry, hPosMem hw_f hw_pos⟩
  have hBdryStarChar : ∀ (v₀ : Fin M.n), IsBdryVert v₀ →
      ∀ z ∈ M.closedStar v₀,
        0 ≤ (φ_star v₀ z) 2 ∧ ((φ_star v₀ z) 2 = 0 ↔ z ∈ M.bdryCarrier) := by
    intro v₀ hb z hz_star
    obtain ⟨_hCont_ψ, hMaps_φ, _hMaps_ψ, _hRight, hBdryImg, _hRimImg⟩ :=
      (hChartSpec v₀).2.2.2 hb
    have hφ_H : φ_star v₀ z ∈ H_plus := hMaps_φ hz_star
    refine ⟨hφ_H.2, ?_⟩
    constructor
    · intro hφ2
      have hmem : φ_star v₀ z ∈ {x : R3 | x ∈ closedCube3 1 ∧ x 2 = 0} := ⟨hφ_H.1, hφ2⟩
      rw [← hBdryImg] at hmem
      rcases hmem with ⟨w, ⟨hw_star, hw_bdry⟩, hw_eq⟩
      have hwz : w = z := hInj_φ v₀ hw_star hz_star hw_eq
      rwa [← hwz]
    · intro hz_bdry
      have hmem : φ_star v₀ z ∈ φ_star v₀ '' (M.closedStar v₀ ∩ M.bdryCarrier) :=
        Set.mem_image_of_mem _ ⟨hz_star, hz_bdry⟩
      rw [hBdryImg] at hmem
      exact hmem.2
  refine ⟨T₀, C₀, φ_star, cells_vt,
    ⟨hT₀_ne, hT₀_nodup,
     fun t ht => ⟨((hMem_T₀ t).mp ht).1, hCard4_M t ((hMem_T₀ t).mp ht).1⟩,
     hVertSat,
     fun t₁ ht₁ t₂ ht₂ hne => hOrient_M t₁ ((hMem_T₀ t₁).mp ht₁).1 t₂ ((hMem_T₀ t₂).mp ht₂).1 hne,
     rfl, hC₀_sub_M, hComp_C₀, hPre_C₀,
     fun t ht v hv => hCellsSpec (v, t) ⟨((hMem_T₀ t).mp ht).1, hv⟩,
     fun v _ => hInj_φ v, ?_⟩,
    hMaps_C₀_bdry, hNull_C₀⟩
  intro z₀ hz₀_C₀ v₀ hz₀_pos
  obtain ⟨t₀, ht₀_T₀, hz₀_t₀⟩ := hz₀_C₀
  have ht₀_M : t₀ ∈ M.tets := ((hMem_T₀ t₀).mp ht₀_T₀).1
  have hv₀_t₀ : v₀ ∈ zhTetFinset t₀ := hPosMem hz₀_t₀ hz₀_pos
  have hz₀_star : z₀ ∈ M.closedStar v₀ := ⟨t₀, ht₀_M, hv₀_t₀, hz₀_t₀⟩
  have hStarSubC₀ : M.closedStar v₀ ⊆ C₀ := by
    rintro z ⟨t, ht_M, hv₀_t, hz_t⟩
    exact ⟨t, hVertSat t ht_M v₀ hv₀_t ⟨t₀, ht₀_T₀, hv₀_t₀⟩, hz_t⟩
  let p₀ : R3 := φ_star v₀ z₀
  have hp₀_inv : ψ_star v₀ p₀ = z₀ := (hChartSpec v₀).2.1 z₀ hz₀_star
  have hp₀_open : p₀ ∈ openCube3 1 := by
    by_contra hnot_open
    by_cases hb : IsBdryVert v₀
    · obtain ⟨_hCont_ψ, hMaps_φ, _hMaps_ψ, _hRight, _hBdryImg, hRimImg⟩ :=
        (hChartSpec v₀).2.2.2 hb
      have hp₀_H : p₀ ∈ H_plus := hMaps_φ hz₀_star
      have hmem : p₀ ∈ {x : R3 | x ∈ closedCube3 1 \ openCube3 1 ∧ 0 ≤ x 2} :=
        ⟨⟨hp₀_H.1, hnot_open⟩, hp₀_H.2⟩
      rw [← hRimImg] at hmem
      rcases hmem with ⟨w, ⟨hw_star, hw0⟩, hw_eq⟩
      have hwz : w = z₀ := hInj_φ v₀ hw_star hz₀_star hw_eq
      rw [hwz] at hw0
      linarith
    · obtain ⟨_hCont_ψ, hMaps_φ, _hMaps_ψ, _hRight, hRimImg⟩ :=
        (hChartSpec v₀).2.2.1 hb
      have hp₀_c1 : p₀ ∈ closedCube3 1 := hMaps_φ hz₀_star
      have hmem : p₀ ∈ closedCube3 1 \ openCube3 1 := ⟨hp₀_c1, hnot_open⟩
      rw [← hRimImg] at hmem
      rcases hmem with ⟨w, ⟨hw_star, hw0⟩, hw_eq⟩
      have hwz : w = z₀ := hInj_φ v₀ hw_star hz₀_star hw_eq
      rw [hwz] at hw0
      linarith
  let r_cube : ℝ := 1 - max (|p₀ 0|) (max (|p₀ 1|) (|p₀ 2|))
  have hr_cube_pos : 0 < r_cube := by
    have hmax_lt : max (|p₀ 0|) (max (|p₀ 1|) (|p₀ 2|)) < 1 :=
      max_lt (hp₀_open 0) (max_lt (hp₀_open 1) (hp₀_open 2))
    dsimp [r_cube]
    linarith
  have hBallInCube : ∀ x : R3, dist x p₀ < r_cube → x ∈ closedCube3 1 := by
    intro x hdist i
    have hcoord : |x i - p₀ i| ≤ dist x p₀ := by
      rw [dist_eq_norm]
      have h := PiLp.norm_apply_le (x - p₀) i
      simpa only [Real.norm_eq_abs, PiLp.sub_apply] using h
    have hp₀_le : |p₀ i| ≤ max (|p₀ 0|) (max (|p₀ 1|) (|p₀ 2|)) := by
      fin_cases i
      · exact le_max_left _ _
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
      · exact le_trans (le_max_right _ _) (le_max_right _ _)
    have htri : |x i| ≤ |p₀ i| + |x i - p₀ i| := by
      have hEq : x i = p₀ i + (x i - p₀ i) := by ring
      calc |x i| = |p₀ i + (x i - p₀ i)| := congrArg abs hEq
        _ ≤ |p₀ i| + |x i - p₀ i| := abs_add_le _ _
    dsimp [r_cube] at hdist
    linarith
  have hDistImpPos : ∀ z : Fin M.n → ℝ, dist z z₀ < z₀ v₀ / 2 → 0 < z v₀ := by
    intro z hdist
    have hcoord : |z v₀ - z₀ v₀| ≤ dist z z₀ := by
      rw [dist_eq_norm]
      have h := norm_le_pi_norm (z - z₀) v₀
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using h
    have hlo : -dist z z₀ ≤ z v₀ - z₀ v₀ := (abs_le.mp hcoord).1
    linarith
  constructor
  · intro hz₀_nbdry δ_U hδ_U
    let η_U : ℝ := min δ_U (z₀ v₀ / 2)
    have hη_U : 0 < η_U := lt_min hδ_U (half_pos hz₀_pos)
    by_cases hb : IsBdryVert v₀
    · obtain ⟨hCont_ψ, hMaps_φ, hMaps_ψ, hRight, _hBdryImg, _hRimImg⟩ :=
        (hChartSpec v₀).2.2.2 hb
      have hp₀_H : p₀ ∈ H_plus := hMaps_φ hz₀_star
      have hp₀2_ne : p₀ 2 ≠ 0 :=
        fun h0 => hz₀_nbdry ((hBdryStarChar v₀ hb z₀ hz₀_star).2.mp h0)
      have hp₀2_pos : 0 < p₀ 2 := lt_of_le_of_ne hp₀_H.2 (Ne.symm hp₀2_ne)
      obtain ⟨δ_ψ, hδ_ψ, hContAt_p₀⟩ :=
        Metric.continuousOn_iff.mp hCont_ψ p₀ hp₀_H η_U hη_U
      let r : ℝ := min δ_ψ (min r_cube (p₀ 2))
      refine ⟨r, lt_min hδ_ψ (lt_min hr_cube_pos hp₀2_pos), ?_⟩
      intro x hx_ball
      rw [Metric.mem_ball] at hx_ball
      have hx_c1 : x ∈ closedCube3 1 :=
        hBallInCube x (lt_of_lt_of_le hx_ball (le_trans (min_le_right _ _) (min_le_left _ _)))
      have hx2_coord : |x 2 - p₀ 2| ≤ dist x p₀ := by
        rw [dist_eq_norm]
        have h := PiLp.norm_apply_le (x - p₀) 2
        simpa only [Real.norm_eq_abs, PiLp.sub_apply] using h
      have hx_lt_p₀2 : dist x p₀ < p₀ 2 :=
        lt_of_lt_of_le hx_ball (le_trans (min_le_right _ _) (min_le_right _ _))
      have hx2_pos : 0 < x 2 := by
        have hlo : -dist x p₀ ≤ x 2 - p₀ 2 := (abs_le.mp hx2_coord).1
        linarith
      have hx_H : x ∈ H_plus := ⟨hx_c1, le_of_lt hx2_pos⟩
      let z : Fin M.n → ℝ := ψ_star v₀ x
      have hz_star : z ∈ M.closedStar v₀ := hMaps_ψ hx_H
      have hφz : φ_star v₀ z = x := hRight x hx_H
      have hdist_η : dist z z₀ < η_U := by
        dsimp [z]
        rw [← hp₀_inv]
        exact hContAt_p₀ x hx_H (lt_of_lt_of_le hx_ball (min_le_left _ _))
      have hz_nbdry : z ∉ M.bdryCarrier := by
        intro hz_b
        have h0 : (φ_star v₀ z) 2 = 0 := (hBdryStarChar v₀ hb z hz_star).2.mpr hz_b
        rw [hφz] at h0
        linarith
      exact ⟨z, hStarSubC₀ hz_star,
        lt_of_lt_of_le hdist_η (min_le_left _ _),
        hDistImpPos z (lt_of_lt_of_le hdist_η (min_le_right _ _)),
        hz_nbdry, hφz⟩
    · obtain ⟨hCont_ψ, hMaps_φ, hMaps_ψ, hRight, _hRimImg⟩ :=
        (hChartSpec v₀).2.2.1 hb
      have hp₀_c1 : p₀ ∈ closedCube3 1 := hMaps_φ hz₀_star
      obtain ⟨δ_ψ, hδ_ψ, hContAt_p₀⟩ :=
        Metric.continuousOn_iff.mp hCont_ψ p₀ hp₀_c1 η_U hη_U
      let r : ℝ := min δ_ψ r_cube
      refine ⟨r, lt_min hδ_ψ hr_cube_pos, ?_⟩
      intro x hx_ball
      rw [Metric.mem_ball] at hx_ball
      have hx_c1 : x ∈ closedCube3 1 :=
        hBallInCube x (lt_of_lt_of_le hx_ball (min_le_right _ _))
      let z : Fin M.n → ℝ := ψ_star v₀ x
      have hz_star : z ∈ M.closedStar v₀ := hMaps_ψ hx_c1
      have hφz : φ_star v₀ z = x := hRight x hx_c1
      have hdist_η : dist z z₀ < η_U := by
        dsimp [z]
        rw [← hp₀_inv]
        exact hContAt_p₀ x hx_c1 (lt_of_lt_of_le hx_ball (min_le_left _ _))
      have hz_pos : 0 < z v₀ := hDistImpPos z (lt_of_lt_of_le hdist_η (min_le_right _ _))
      have hz_nbdry : z ∉ M.bdryCarrier :=
        fun hz_b => hb (hPosBdryImpBdryVert v₀ z hz_pos hz_b)
      exact ⟨z, hStarSubC₀ hz_star,
        lt_of_lt_of_le hdist_η (min_le_left _ _),
        hz_pos, hz_nbdry, hφz⟩
  · intro hz₀_bdry
    have hb : IsBdryVert v₀ := hPosBdryImpBdryVert v₀ z₀ hz₀_pos hz₀_bdry
    refine ⟨(hBdryStarChar v₀ hb z₀ hz₀_star).2.mpr hz₀_bdry, hBdryStarChar v₀ hb, ?_⟩
    intro δ_U hδ_U
    let η_U : ℝ := min δ_U (z₀ v₀ / 2)
    have hη_U : 0 < η_U := lt_min hδ_U (half_pos hz₀_pos)
    obtain ⟨hCont_ψ, hMaps_φ, hMaps_ψ, hRight, _hBdryImg, _hRimImg⟩ :=
      (hChartSpec v₀).2.2.2 hb
    have hp₀_H : p₀ ∈ H_plus := hMaps_φ hz₀_star
    obtain ⟨δ_ψ, hδ_ψ, hContAt_p₀⟩ :=
      Metric.continuousOn_iff.mp hCont_ψ p₀ hp₀_H η_U hη_U
    let r : ℝ := min δ_ψ r_cube
    refine ⟨r, lt_min hδ_ψ hr_cube_pos, ?_⟩
    intro x hx_ball hx2
    rw [Metric.mem_ball] at hx_ball
    have hx_c1 : x ∈ closedCube3 1 :=
      hBallInCube x (lt_of_lt_of_le hx_ball (min_le_right _ _))
    have hx_H : x ∈ H_plus := ⟨hx_c1, hx2⟩
    let z : Fin M.n → ℝ := ψ_star v₀ x
    have hz_star : z ∈ M.closedStar v₀ := hMaps_ψ hx_H
    have hφz : φ_star v₀ z = x := hRight x hx_H
    have hdist_η : dist z z₀ < η_U := by
      dsimp [z]
      rw [← hp₀_inv]
      exact hContAt_p₀ x hx_H (lt_of_lt_of_le hx_ball (min_le_left _ _))
    exact ⟨z, hStarSubC₀ hz_star,
      lt_of_lt_of_le hdist_η (min_le_left _ _),
      hDistImpPos z (lt_of_lt_of_le hdist_η (min_le_right _ _)),
      hφz⟩


theorem zh_ref_local_chambers_and_bary_glue : (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
    ∀ (M : ZHCombMan3)
      (T₀ : List (Fin M.n × Fin M.n × Fin M.n × Fin M.n))
      (C₀ : Set (Fin M.n → ℝ))
      (φ_star : Fin M.n → (Fin M.n → ℝ) → R3)
      (cells_vt : Fin M.n → (Fin M.n × Fin M.n × Fin M.n × Fin M.n) → List PolyCell3)
      (δ_mesh : ℝ),
      ZHClopenStarChartSpec M T₀ C₀ φ_star cells_vt →
      0 < δ_mesh →
      ZHRefLocalGlueSpec M T₀ φ_star cells_vt δ_mesh :=
by
  intro hArrPoset M T₀ C₀ φ_star cells_vt δ_mesh hClopen _hδ
  let M_grid : ℕ := zhRefGridM δ_mesh
  let ℒ : List (Fin M.n → ℝ) := zhRefFuncList M.n M_grid T₀ cells_vt
  let K_raw : ZHLoopMan3 M.n := zhRefBuildRaw M T₀ φ_star cells_vt δ_mesh
  have hM_ge1 : 1 ≤ M_grid := by
    dsimp [M_grid, zhRefGridM]
    omega
  have hM_pos_nat : 0 < M_grid := by omega
  have h2M_ge1 : 1 ≤ 2 * M_grid := by omega
  have hM_pos : (0 : ℝ) < (M_grid : ℝ) := Nat.cast_pos.mpr hM_pos_nat
  have hM_ne : (M_grid : ℝ) ≠ 0 := ne_of_gt hM_pos
  have hT₀_card4 : ∀ t ∈ T₀, (zhTetFinset t).card = 4 :=
    fun t ht => (hClopen.2.2.1 t ht).2
  have hC₀_eq : C₀ = {w : Fin M.n → ℝ | ∃ t ∈ T₀, w ∈ zhSimplexCarrier M.n (zhTetFinset t)} :=
    hClopen.2.2.2.2.2.1

  
  have hInner_mkR3 : ∀ (c₀ c₁ c₂ : ℝ) (v : R3),
      inner ℝ (BraidClosure.mkR3 c₀ c₁ c₂) v = c₀ * v 0 + c₁ * v 1 + c₂ * v 2 := by
    intro c₀ c₁ c₂ v
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    change v 0 * c₀ + v 1 * c₁ + v 2 * c₂ = c₀ * v 0 + c₁ * v 1 + c₂ * v 2
    ring
  have hMkR3_eta : ∀ v : R3, BraidClosure.mkR3 (v 0) (v 1) (v 2) = v := by
    intro v
    exact PiLp.ext (fun i => by fin_cases i <;> rfl)
  have hStdTet_sub_closed2 : stdTetSet3 ⊆ closedCube3 2 := by
    intro u hu i
    rcases hu with ⟨h0, h1, h2, hsum⟩
    fin_cases i <;> dsimp <;> rw [abs_le] <;> exact ⟨by linarith, by linarith⟩
  have hWtOpen_sub_stdTet : wtOpenTet3 ⊆ stdTetSet3 := by
    intro u hu
    exact ⟨le_of_lt hu.1, le_of_lt hu.2.1, le_of_lt hu.2.2.1, le_of_lt hu.2.2.2⟩

  have hCard3_le : ∀ a b c : Fin M.n, ({a, b, c} : Finset (Fin M.n)).card ≤ 3 := by
    intro a b c
    calc ({a, b, c} : Finset (Fin M.n)).card
        ≤ ({b, c} : Finset (Fin M.n)).card + 1 := Finset.card_insert_le a {b, c}
      _ ≤ ({c} : Finset (Fin M.n)).card + 1 + 1 :=
          Nat.add_le_add_right (Finset.card_insert_le b {c}) 1
      _ = 3 := by rw [Finset.card_singleton]
  have hCard4_distinct : ∀ t : Fin M.n × Fin M.n × Fin M.n × Fin M.n,
      (zhTetFinset t).card = 4 →
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
      t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 := by
    intro t h4
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h
      have hsub : zhTetFinset t ⊆ {t.2.1, t.2.2.1, t.2.2.2} := by
        intro x hx; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl <;> simp [h]
      have hle := le_trans (Finset.card_le_card hsub) (hCard3_le _ _ _)
      omega
    · intro h
      have hsub : zhTetFinset t ⊆ {t.2.1, t.2.2.1, t.2.2.2} := by
        intro x hx; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl <;> simp [h]
      have hle := le_trans (Finset.card_le_card hsub) (hCard3_le _ _ _)
      omega
    · intro h
      have hsub : zhTetFinset t ⊆ {t.2.1, t.2.2.1, t.2.2.2} := by
        intro x hx; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl <;> simp [h]
      have hle := le_trans (Finset.card_le_card hsub) (hCard3_le _ _ _)
      omega
    · intro h
      have hsub : zhTetFinset t ⊆ {t.1, t.2.2.1, t.2.2.2} := by
        intro x hx; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl <;> simp [h]
      have hle := le_trans (Finset.card_le_card hsub) (hCard3_le _ _ _)
      omega
    · intro h
      have hsub : zhTetFinset t ⊆ {t.1, t.2.2.1, t.2.2.2} := by
        intro x hx; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl <;> simp [h]
      have hle := le_trans (Finset.card_le_card hsub) (hCard3_le _ _ _)
      omega
    · intro h
      have hsub : zhTetFinset t ⊆ {t.1, t.2.1, t.2.2.2} := by
        intro x hx; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl <;> simp [h]
      have hle := le_trans (Finset.card_le_card hsub) (hCard3_le _ _ _)
      omega

  have hEmbed_apply : ∀ (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n) (u : R3) (j : Fin M.n),
      zhStdTetEmbed M.n t u j =
        (1 - u 0 - u 1 - u 2) * (if j = t.1 then 1 else 0) +
        u 0 * (if j = t.2.1 then 1 else 0) +
        u 1 * (if j = t.2.2.1 then 1 else 0) +
        u 2 * (if j = t.2.2.2 then 1 else 0) := by
    intro t u j
    dsimp only [zhStdTetEmbed, zhTetBaryComb]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    rfl

  have hEvalLin_pullPlane : ∀ (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n)
      (α : Fin M.n → ℝ) (u : R3),
      zhRefEvalLin α (zhStdTetEmbed M.n t u) =
        inner ℝ (zhRefPullPlane t α).1 u - (zhRefPullPlane t α).2 := by
    intro t α u
    have hSingleSum : ∀ (c : ℝ) (v : Fin M.n),
        (∑ j : Fin M.n, α j * (c * (if j = v then (1 : ℝ) else 0))) = c * α v := by
      intro c v
      have hEq : (fun j : Fin M.n => α j * (c * (if j = v then (1 : ℝ) else 0))) =
          (fun j : Fin M.n => if j = v then c * α j else 0) := by
        funext j
        by_cases hj : j = v
        · simp [hj]; ring
        · simp [hj]
      rw [hEq, Finset.sum_ite_eq' Finset.univ v]
      simp
    unfold zhRefEvalLin
    simp only [hEmbed_apply, mul_add]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      hSingleSum, hSingleSum, hSingleSum, hSingleSum]
    dsimp [zhRefPullPlane]
    rw [hInner_mkR3]
    ring

  have hEmbed_sum : ∀ (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n) (u : R3),
      ∑ j : Fin M.n, zhStdTetEmbed M.n t u j = 1 := by
    intro t u
    have h := hEvalLin_pullPlane t (fun _ => (1 : ℝ)) u
    unfold zhRefEvalLin at h
    simp only [one_mul] at h
    rw [h]
    dsimp [zhRefPullPlane]
    rw [sub_self, hInner_mkR3]
    ring

  have hEmbed_out : ∀ (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n) (u : R3) (j : Fin M.n),
      j ∉ zhTetFinset t → zhStdTetEmbed M.n t u j = 0 := by
    intro t u j hj
    simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    rw [hEmbed_apply]
    simp [hj.1, hj.2.1, hj.2.2.1, hj.2.2.2]

  have hEmbed_carrier : ∀ (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n) (u : R3),
      u ∈ stdTetSet3 → zhStdTetEmbed M.n t u ∈ zhSimplexCarrier M.n (zhTetFinset t) := by
    intro t u hu
    rcases hu with ⟨hu0, hu1, hu2, husum⟩
    refine ⟨?_, hEmbed_sum t u, fun j hj => hEmbed_out t u j hj⟩
    intro j
    rw [hEmbed_apply]
    have h0' : 0 ≤ 1 - u 0 - u 1 - u 2 := by linarith
    have hi0 : (0 : ℝ) ≤ if j = t.1 then 1 else 0 := by split_ifs <;> norm_num
    have hi1 : (0 : ℝ) ≤ if j = t.2.1 then 1 else 0 := by split_ifs <;> norm_num
    have hi2 : (0 : ℝ) ≤ if j = t.2.2.1 then 1 else 0 := by split_ifs <;> norm_num
    have hi3 : (0 : ℝ) ≤ if j = t.2.2.2 then 1 else 0 := by split_ifs <;> norm_num
    exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg h0' hi0) (mul_nonneg hu0 hi1))
      (mul_nonneg hu1 hi2)) (mul_nonneg hu2 hi3)

  have hEmbed_verts : ∀ (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n),
      (zhTetFinset t).card = 4 → ∀ u : R3,
      zhStdTetEmbed M.n t u t.1 = 1 - u 0 - u 1 - u 2 ∧
      zhStdTetEmbed M.n t u t.2.1 = u 0 ∧
      zhStdTetEmbed M.n t u t.2.2.1 = u 1 ∧
      zhStdTetEmbed M.n t u t.2.2.2 = u 2 := by
    intro t h4 u
    obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hCard4_distinct t h4
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hEmbed_apply]; simp [h01, h02, h03]
    · rw [hEmbed_apply]; simp [Ne.symm h01, h12, h13]
    · rw [hEmbed_apply]; simp [Ne.symm h02, Ne.symm h12, h23]
    · rw [hEmbed_apply]; simp [Ne.symm h03, Ne.symm h13, Ne.symm h23]

  let invE : (Fin M.n × Fin M.n × Fin M.n × Fin M.n) → (Fin M.n → ℝ) → R3 :=
    fun t w => BraidClosure.mkR3 (w t.2.1) (w t.2.2.1) (w t.2.2.2)

  have hInvE_left : ∀ (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n),
      (zhTetFinset t).card = 4 → ∀ u : R3, invE t (zhStdTetEmbed M.n t u) = u := by
    intro t h4 u
    obtain ⟨_, hv1, hv2, hv3⟩ := hEmbed_verts t h4 u
    dsimp [invE]
    rw [hv1, hv2, hv3]
    exact hMkR3_eta u

  have hInvE_right : ∀ (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n),
      (zhTetFinset t).card = 4 → ∀ w ∈ zhSimplexCarrier M.n (zhTetFinset t),
      invE t w ∈ stdTetSet3 ∧ zhStdTetEmbed M.n t (invE t w) = w := by
    intro t h4 w hw
    rcases hw with ⟨hw_nonneg, hw_sum, hw_out⟩
    obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hCard4_distinct t h4
    have hsum_tet : ∑ j ∈ zhTetFinset t, w j = 1 := by
      rw [Finset.sum_subset (Finset.subset_univ (zhTetFinset t))
        (fun j _ hj => hw_out j hj)]
      exact hw_sum
    have hsum4 : w t.1 + w t.2.1 + w t.2.2.1 + w t.2.2.2 = 1 := by
      have hm0 : t.1 ∉ ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin M.n)) := by
        simp [h01, h02, h03]
      have hm1 : t.2.1 ∉ ({t.2.2.1, t.2.2.2} : Finset (Fin M.n)) := by
        simp [h12, h13]
      have hm2 : t.2.2.1 ∉ ({t.2.2.2} : Finset (Fin M.n)) := by
        simp [h23]
      dsimp [zhTetFinset] at hsum_tet
      rw [Finset.sum_insert hm0, Finset.sum_insert hm1, Finset.sum_insert hm2,
        Finset.sum_singleton] at hsum_tet
      linarith
    have hu_in : invE t w ∈ stdTetSet3 := by
      refine ⟨hw_nonneg t.2.1, hw_nonneg t.2.2.1, hw_nonneg t.2.2.2, ?_⟩
      change w t.2.1 + w t.2.2.1 + w t.2.2.2 ≤ 1
      linarith [hw_nonneg t.1]
    refine ⟨hu_in, ?_⟩
    funext j
    obtain ⟨hv0, hv1, hv2, hv3⟩ := hEmbed_verts t h4 (invE t w)
    by_cases hj0 : j = t.1
    · subst hj0
      rw [hv0]
      change 1 - w t.2.1 - w t.2.2.1 - w t.2.2.2 = w t.1
      linarith
    · by_cases hj1 : j = t.2.1
      · subst hj1; exact hv1
      · by_cases hj2 : j = t.2.2.1
        · subst hj2; exact hv2
        · by_cases hj3 : j = t.2.2.2
          · subst hj3; exact hv3
          · have hj_not : j ∉ zhTetFinset t := by
              simp [zhTetFinset, hj0, hj1, hj2, hj3]
            rw [hEmbed_out t (invE t w) j hj_not, hw_out j hj_not]

  have hEmbed_bary_avg : ∀ (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n)
      {ι : Type} (V₀ : Finset ι), V₀.Nonempty → ∀ (g : ι → R3),
      zhStdTetEmbed M.n t (((V₀.card : ℝ)⁻¹) • ∑ a ∈ V₀, g a) =
        ((V₀.card : ℝ)⁻¹) • ∑ a ∈ V₀, zhStdTetEmbed M.n t (g a) := by
    intro t ι V₀ hV g
    let c : ℝ := (V₀.card : ℝ)⁻¹
    have hcard_pos : 0 < V₀.card := Finset.card_pos.mpr hV
    have hcard_ne : (V₀.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hcard_pos)
    have hc_mul : c * (V₀.card : ℝ) = 1 := inv_mul_cancel₀ hcard_ne
    funext j
    have hr0 : (((V₀.card : ℝ)⁻¹) • ∑ a ∈ V₀, g a) 0 = c * ∑ a ∈ V₀, g a 0 := by
      simp [c, PiLp.smul_apply]
    have hr1 : (((V₀.card : ℝ)⁻¹) • ∑ a ∈ V₀, g a) 1 = c * ∑ a ∈ V₀, g a 1 := by
      simp [c, PiLp.smul_apply]
    have hr2 : (((V₀.card : ℝ)⁻¹) • ∑ a ∈ V₀, g a) 2 = c * ∑ a ∈ V₀, g a 2 := by
      simp [c, PiLp.smul_apply]
    rw [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, hEmbed_apply, hr0, hr1, hr2]
    simp only [hEmbed_apply]
    let e0 : ℝ := if j = t.1 then 1 else 0
    let e1 : ℝ := if j = t.2.1 then 1 else 0
    let e2 : ℝ := if j = t.2.2.1 then 1 else 0
    let e3 : ℝ := if j = t.2.2.2 then 1 else 0
    change (1 - c * (∑ a ∈ V₀, g a 0) - c * (∑ a ∈ V₀, g a 1) - c * (∑ a ∈ V₀, g a 2)) * e0 +
        (c * ∑ a ∈ V₀, g a 0) * e1 + (c * ∑ a ∈ V₀, g a 1) * e2 + (c * ∑ a ∈ V₀, g a 2) * e3 =
      c * ∑ a ∈ V₀, ((1 - g a 0 - g a 1 - g a 2) * e0 +
        g a 0 * e1 + g a 1 * e2 + g a 2 * e3)
    have hSumRhs : (∑ a ∈ V₀, ((1 - g a 0 - g a 1 - g a 2) * e0 +
        g a 0 * e1 + g a 1 * e2 + g a 2 * e3)) =
        ((V₀.card : ℝ) - (∑ a ∈ V₀, g a 0) - (∑ a ∈ V₀, g a 1) - (∑ a ∈ V₀, g a 2)) * e0 +
        (∑ a ∈ V₀, g a 0) * e1 + (∑ a ∈ V₀, g a 1) * e2 + (∑ a ∈ V₀, g a 2) * e3 := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul,
        Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hSumRhs]
    calc (1 - c * (∑ a ∈ V₀, g a 0) - c * (∑ a ∈ V₀, g a 1) - c * (∑ a ∈ V₀, g a 2)) * e0 +
          (c * ∑ a ∈ V₀, g a 0) * e1 + (c * ∑ a ∈ V₀, g a 1) * e2 + (c * ∑ a ∈ V₀, g a 2) * e3
        = (c * (V₀.card : ℝ) - c * (∑ a ∈ V₀, g a 0) - c * (∑ a ∈ V₀, g a 1) -
            c * (∑ a ∈ V₀, g a 2)) * e0 +
          (c * ∑ a ∈ V₀, g a 0) * e1 + (c * ∑ a ∈ V₀, g a 1) * e2 + (c * ∑ a ∈ V₀, g a 2) * e3 := by
          rw [hc_mul]
      _ = c * (((V₀.card : ℝ) - (∑ a ∈ V₀, g a 0) - (∑ a ∈ V₀, g a 1) - (∑ a ∈ V₀, g a 2)) * e0 +
          (∑ a ∈ V₀, g a 0) * e1 + (∑ a ∈ V₀, g a 1) * e2 + (∑ a ∈ V₀, g a 2) * e3) := by
          ring

  
  let realSign3 : ℝ → Fin 3 := fun d => if d < 0 then 0 else if d = 0 then 1 else 2
  have hSign3_eq_zero_iff : ∀ d : ℝ, realSign3 d = 0 ↔ d < 0 := by
    intro d
    dsimp [realSign3]
    split_ifs with hlt heq
    · exact ⟨fun _ => hlt, fun _ => rfl⟩
    · exact ⟨fun h => absurd h (by decide), fun h => absurd h hlt⟩
    · exact ⟨fun h => absurd h (by decide), fun h => absurd h hlt⟩
  have hSign3_eq_one_iff : ∀ d : ℝ, realSign3 d = 1 ↔ d = 0 := by
    intro d
    dsimp [realSign3]
    split_ifs with hlt heq
    · exact ⟨fun h => absurd h (by decide), fun h => absurd (h ▸ hlt) (lt_irrefl 0)⟩
    · exact ⟨fun _ => heq, fun _ => rfl⟩
    · exact ⟨fun h => absurd h (by decide), fun h => absurd h heq⟩
  have hSign3_eq_two_iff : ∀ d : ℝ, realSign3 d = 2 ↔ 0 < d := by
    intro d
    dsimp [realSign3]
    split_ifs with hlt heq
    · exact ⟨fun h => absurd h (by decide), fun h => absurd h (not_lt.mpr (le_of_lt hlt))⟩
    · exact ⟨fun h => absurd h (by decide), fun h => absurd (heq ▸ h) (lt_irrefl 0)⟩
    · exact ⟨fun _ => lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq), fun _ => rfl⟩
  have hSign3_ne_zero_iff : ∀ d : ℝ, realSign3 d ≠ 0 ↔ 0 ≤ d := by
    intro d
    rw [ne_eq, hSign3_eq_zero_iff, not_lt]
  have hSign3_scale : ∀ {c : ℝ}, 0 < c → ∀ d : ℝ, realSign3 (c * d) = realSign3 d := by
    intro c hc d
    have hlt : c * d < 0 ↔ d < 0 := ⟨fun h => by nlinarith, fun h => by nlinarith⟩
    have heq : c * d = 0 ↔ d = 0 := mul_eq_zero_iff_left (ne_of_gt hc)
    dsimp [realSign3]
    simp only [hlt, heq]
  have hPtSign_eq : ∀ (planes : List (R3 × ℝ)) (x : R3) (i : Fin planes.length),
      arrPtSign planes x i = realSign3 (inner ℝ (planes[i.val]'i.isLt).1 x - (planes[i.val]'i.isLt).2) := by
    intro planes x i
    dsimp [arrPtSign, realSign3]
    simp only [sub_lt_zero, sub_eq_zero]

  
  let coordFunc : Fin M.n → ℕ → (Fin M.n → ℝ) :=
    fun i k j => (if j = i then (M_grid : ℝ) else 0) - (k : ℝ)
  have hCoordFunc_mem : ∀ (i : Fin M.n) (k : ℕ), k ≤ M_grid → coordFunc i k ∈ ℒ := by
    intro i k hk
    apply List.mem_append_left
    unfold zhRefCoordFuncs
    rw [List.mem_flatMap]
    refine ⟨i, List.mem_finRange i, ?_⟩
    rw [List.mem_map]
    exact ⟨k, List.mem_range.mpr (by omega), rfl⟩
  have hEval_coordFunc : ∀ (i : Fin M.n) (k : ℕ) (w : Fin M.n → ℝ),
      zhRefEvalLin (coordFunc i k) w = (M_grid : ℝ) * w i - (k : ℝ) * (∑ j : Fin M.n, w j) := by
    intro i k w
    unfold zhRefEvalLin
    have hSplit : ∀ j : Fin M.n,
        coordFunc i k j * w j =
          (if j = i then (M_grid : ℝ) * w j else 0) - (k : ℝ) * w j := by
      intro j
      dsimp [coordFunc]
      by_cases hj : j = i
      · simp [hj]; ring
      · simp [hj]
    simp only [hSplit]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ i, ← Finset.mul_sum]
    simp

  
  have hG1 : ∀ t ∈ T₀, HasCubeGridPlanes (zhRefTetPlanes M_grid ℒ t) 2 (2 * M_grid) := by
    intro t _ht
    refine ⟨by norm_num, h2M_ge1, ?_, fun p hp => List.mem_append_left _ hp⟩
    intro p hp
    rcases List.mem_append.mp hp with hp_grid | hp_pull
    · simp only [arrGridPlanes, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hp_grid
      rcases hp_grid with ⟨j, _, _, rfl⟩
      intro hzero
      have hj : (arrAxisVec j) j = (0 : R3) j := congrArg (fun x : R3 => x j) hzero
      fin_cases j <;> simp [arrAxisVec, BraidClosure.mkR3] at hj
    · have hdec := (List.mem_filter.mp hp_pull).2
      simpa only [decide_eq_true_eq] using hdec

  have hG6 : ∀ t ∈ T₀, ∀ v ∈ zhTetFinset t, ∀ H ∈ cells_vt v t, ∀ p ∈ H,
      p.1 ≠ 0 → p ∈ zhRefTetPlanes M_grid ℒ t := by
    intro t ht v hv H hH p hp hp_ne
    let α_p : Fin M.n → ℝ := fun j =>
      (if j = t.2.1 then p.1 0 else 0) +
      (if j = t.2.2.1 then p.1 1 else 0) +
      (if j = t.2.2.2 then p.1 2 else 0) - p.2
    have hα_mem : α_p ∈ ℒ := by
      apply List.mem_append_right
      unfold zhRefCellFuncs
      rw [List.mem_flatMap]
      refine ⟨t, ht, ?_⟩
      rw [List.mem_flatMap]
      refine ⟨v, List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true hv⟩, ?_⟩
      rw [List.mem_flatMap]
      refine ⟨H, hH, ?_⟩
      exact List.mem_map.mpr ⟨p, hp, rfl⟩
    obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hCard4_distinct t (hT₀_card4 t ht)
    have hα0 : α_p t.1 = -p.2 := by
      dsimp [α_p]; simp [h01, h02, h03]
    have hα1 : α_p t.2.1 = p.1 0 - p.2 := by
      dsimp [α_p]; simp [h12, h13]
    have hα2 : α_p t.2.2.1 = p.1 1 - p.2 := by
      dsimp [α_p]; simp [Ne.symm h12, h23]
    have hα3 : α_p t.2.2.2 = p.1 2 - p.2 := by
      dsimp [α_p]; simp [Ne.symm h13, Ne.symm h23]
    have hPull : zhRefPullPlane t α_p = p := by
      rcases p with ⟨n_p, c_p⟩
      dsimp [zhRefPullPlane]
      rw [hα0, hα1, hα2, hα3]
      apply Prod.ext
      · dsimp
        have hEq : BraidClosure.mkR3 (n_p 0 - c_p - -c_p) (n_p 1 - c_p - -c_p)
            (n_p 2 - c_p - -c_p) = BraidClosure.mkR3 (n_p 0) (n_p 1) (n_p 2) := by
          congr 1 <;> ring
        rw [hEq, hMkR3_eta]
      · dsimp; ring
    apply List.mem_append_right
    refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨α_p, hα_mem, hPull⟩, ?_⟩
    simpa only [decide_eq_true_eq] using hp_ne

  
  have hAvoidPlanes : ∀ (L : List (R3 × ℝ)), (∀ q ∈ L, q.1 ≠ 0) →
      ∀ (c : R3) (ρ : ℝ), 0 < ρ →
      ∃ z ∈ Metric.ball c ρ, ∀ q ∈ L, inner ℝ q.1 z ≠ q.2 := by
    intro L
    induction L with
    | nil =>
        intro _ c ρ hρ
        exact ⟨c, Metric.mem_ball_self hρ, by simp⟩
    | cons p ps ih =>
        intro hne c ρ hρ
        have hp_ne : p.1 ≠ 0 := hne p List.mem_cons_self
        have hps_ne : ∀ q ∈ ps, q.1 ≠ 0 := fun q hq => hne q (List.mem_cons_of_mem p hq)
        obtain ⟨z₀, hz₀_ball, hz₀_avoid⟩ := ih hps_ne c (ρ / 2) (by linarith)
        by_cases hp_z0 : inner ℝ p.1 z₀ = p.2
        · have hClear : ∀ (qs : List (R3 × ℝ)), (∀ q ∈ qs, inner ℝ q.1 z₀ ≠ q.2) →
              ∃ δ : ℝ, 0 < δ ∧ δ ≤ ρ / 2 ∧
                ∀ q ∈ qs, δ * (‖q.1‖ + 1) ≤ |inner ℝ q.1 z₀ - q.2| := by
            intro qs
            induction qs with
            | nil =>
                intro _
                exact ⟨ρ / 2, by linarith, le_rfl, by simp⟩
            | cons q₀ qs' ih_q =>
                intro hq_av
                obtain ⟨δ₁, hδ₁_pos, hδ₁_le, hδ₁_bd⟩ :=
                  ih_q (fun q hq => hq_av q (List.mem_cons_of_mem q₀ hq))
                have hq0_ne : inner ℝ q₀.1 z₀ - q₀.2 ≠ 0 :=
                  sub_ne_zero.mpr (hq_av q₀ List.mem_cons_self)
                have hq0_pos : 0 < |inner ℝ q₀.1 z₀ - q₀.2| := abs_pos.mpr hq0_ne
                have hden_pos : 0 < ‖q₀.1‖ + 1 := by linarith [norm_nonneg q₀.1]
                let δ₂ : ℝ := |inner ℝ q₀.1 z₀ - q₀.2| / (‖q₀.1‖ + 1)
                refine ⟨min δ₁ δ₂, lt_min hδ₁_pos (div_pos hq0_pos hden_pos),
                  le_trans (min_le_left _ _) hδ₁_le, ?_⟩
                intro q hq
                rcases List.mem_cons.mp hq with rfl | hq_rest
                · calc min δ₁ δ₂ * (‖q.1‖ + 1)
                      ≤ δ₂ * (‖q.1‖ + 1) :=
                        mul_le_mul_of_nonneg_right (min_le_right _ _) (le_of_lt hden_pos)
                    _ = |inner ℝ q.1 z₀ - q.2| := div_mul_cancel₀ _ (ne_of_gt hden_pos)
                · calc min δ₁ δ₂ * (‖q.1‖ + 1)
                      ≤ δ₁ * (‖q.1‖ + 1) :=
                        mul_le_mul_of_nonneg_right (min_le_left _ _)
                          (by linarith [norm_nonneg q.1])
                    _ ≤ |inner ℝ q.1 z₀ - q.2| := hδ₁_bd q hq_rest
          obtain ⟨δ_ps, hδ_pos, hδ_le, hδ_bd⟩ := hClear ps hz₀_avoid
          have hp_norm_pos : 0 < ‖p.1‖ := norm_pos_iff.mpr hp_ne
          let s : ℝ := δ_ps / (2 * ‖p.1‖)
          have hs_pos : 0 < s := div_pos hδ_pos (by linarith)
          let z : R3 := z₀ + s • p.1
          have hsnorm : s * ‖p.1‖ = δ_ps / 2 := by
            dsimp [s]
            field_simp [ne_of_gt hp_norm_pos]
          have hdist_zz0 : dist z z₀ = δ_ps / 2 := by
            rw [dist_eq_norm]
            have hsub : z - z₀ = s • p.1 := by dsimp [z]; abel
            rw [hsub, norm_smul, Real.norm_of_nonneg (le_of_lt hs_pos), hsnorm]
          have hz_ball : z ∈ Metric.ball c ρ := by
            rw [Metric.mem_ball] at hz₀_ball ⊢
            calc dist z c ≤ dist z z₀ + dist z₀ c := dist_triangle z z₀ c
              _ < δ_ps / 2 + ρ / 2 := by linarith
              _ ≤ ρ / 4 + ρ / 2 := by linarith
              _ < ρ := by linarith
          refine ⟨z, hz_ball, ?_⟩
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq_ps
          · dsimp [z]
            rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hp_z0]
            have hpos_sq : 0 < s * ‖q.1‖ ^ 2 := mul_pos hs_pos (pow_pos hp_norm_pos 2)
            linarith
          · intro hEq_q
            have hdiff : inner ℝ q.1 z₀ - q.2 = -(s * inner ℝ q.1 p.1) := by
              dsimp [z] at hEq_q
              rw [inner_add_right, real_inner_smul_right] at hEq_q
              linarith
            have habs_eq : |inner ℝ q.1 z₀ - q.2| = s * |inner ℝ q.1 p.1| := by
              rw [hdiff, abs_neg, abs_mul, abs_of_pos hs_pos]
            have hcs : s * |inner ℝ q.1 p.1| ≤ (δ_ps / 2) * ‖q.1‖ := by
              calc s * |inner ℝ q.1 p.1|
                  ≤ s * (‖q.1‖ * ‖p.1‖) :=
                    mul_le_mul_of_nonneg_left (abs_real_inner_le_norm q.1 p.1) (le_of_lt hs_pos)
                _ = (s * ‖p.1‖) * ‖q.1‖ := by ring
                _ = (δ_ps / 2) * ‖q.1‖ := by rw [hsnorm]
            have hlo := hδ_bd q hq_ps
            have hqn : 0 ≤ ‖q.1‖ := norm_nonneg q.1
            nlinarith
        · exact ⟨z₀, Metric.ball_subset_ball (by linarith) hz₀_ball, fun q hq => by
            rcases List.mem_cons.mp hq with rfl | hq_ps
            · exact hp_z0
            · exact hz₀_avoid q hq_ps⟩

  have hG2 : ∀ t ∈ T₀,
      let planes_t := zhRefTetPlanes M_grid ℒ t
      let ch_t := zhRefTetChambers M_grid ℒ t
      ch_t.Nonempty ∧
      (∀ τ ∈ ch_t,
        τ ∈ arrRealizable planes_t 2 ∧
        arrRank planes_t τ = 3 ∧
        arrBary planes_t 2 τ ∈ wtOpenTet3 ∧
        arrClosedFace planes_t 2 τ ⊆ stdTetSet3) ∧
      (⋃ τ ∈ ch_t, arrClosedFace planes_t 2 τ) = stdTetSet3 := by
    intro t ht
    let planes_t := zhRefTetPlanes M_grid ℒ t
    let ch_t := zhRefTetChambers M_grid ℒ t
    change ch_t.Nonempty ∧
      (∀ τ ∈ ch_t,
        τ ∈ arrRealizable planes_t 2 ∧
        arrRank planes_t τ = 3 ∧
        arrBary planes_t 2 τ ∈ wtOpenTet3 ∧
        arrClosedFace planes_t 2 τ ⊆ stdTetSet3) ∧
      (⋃ τ ∈ ch_t, arrClosedFace planes_t 2 τ) = stdTetSet3
    obtain ⟨hC1, _hC2, _hC3, hC4, hC5, _hC6, hC7, _hC8, _hC9, hC10, _hC11, hC12,
        _hC13, _hC14, _hC15, _hC16, _hC17, _hC18, _hC19, _hC20, _hC21⟩ :=
      hArrPoset planes_t 2 (2 * M_grid) (hG1 t ht)
    obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hCard4_distinct t (hT₀_card4 t ht)

    
    let p₁ : R3 × ℝ := (BraidClosure.mkR3 (M_grid : ℝ) 0 0, 0)
    let p₂ : R3 × ℝ := (BraidClosure.mkR3 0 (M_grid : ℝ) 0, 0)
    let p₃ : R3 × ℝ := (BraidClosure.mkR3 0 0 (M_grid : ℝ), 0)
    let p₀ : R3 × ℝ := (BraidClosure.mkR3 (-(M_grid : ℝ)) (-(M_grid : ℝ)) (-(M_grid : ℝ)), -(M_grid : ℝ))
    have hp₁_mem : p₁ ∈ planes_t := by
      apply List.mem_append_right
      refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨coordFunc t.2.1 0, hCoordFunc_mem t.2.1 0 (Nat.zero_le _), ?_⟩, ?_⟩
      · dsimp [zhRefPullPlane, coordFunc, p₁]
        apply Prod.ext
        · simp [h01, Ne.symm h12, Ne.symm h13]
        · simp [h01]
      · simp only [decide_eq_true_eq]
        intro hzero
        have := congrArg (fun x : R3 => x 0) hzero
        dsimp [p₁, BraidClosure.mkR3] at this
        exact hM_ne this
    have hp₂_mem : p₂ ∈ planes_t := by
      apply List.mem_append_right
      refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨coordFunc t.2.2.1 0, hCoordFunc_mem t.2.2.1 0 (Nat.zero_le _), ?_⟩, ?_⟩
      · dsimp [zhRefPullPlane, coordFunc, p₂]
        apply Prod.ext
        · simp [h02, h12, Ne.symm h23]
        · simp [h02]
      · simp only [decide_eq_true_eq]
        intro hzero
        have := congrArg (fun x : R3 => x 1) hzero
        dsimp [p₂, BraidClosure.mkR3] at this
        exact hM_ne this
    have hp₃_mem : p₃ ∈ planes_t := by
      apply List.mem_append_right
      refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨coordFunc t.2.2.2 0, hCoordFunc_mem t.2.2.2 0 (Nat.zero_le _), ?_⟩, ?_⟩
      · dsimp [zhRefPullPlane, coordFunc, p₃]
        apply Prod.ext
        · simp [h03, h13, h23]
        · simp [h03]
      · simp only [decide_eq_true_eq]
        intro hzero
        have := congrArg (fun x : R3 => x 2) hzero
        dsimp [p₃, BraidClosure.mkR3] at this
        exact hM_ne this
    have hp₀_mem : p₀ ∈ planes_t := by
      apply List.mem_append_right
      refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨coordFunc t.1 0, hCoordFunc_mem t.1 0 (Nat.zero_le _), ?_⟩, ?_⟩
      · dsimp [zhRefPullPlane, coordFunc, p₀]
        apply Prod.ext
        · simp [Ne.symm h01, Ne.symm h02, Ne.symm h03]
        · simp
      · simp only [decide_eq_true_eq]
        intro hzero
        have := congrArg (fun x : R3 => x 0) hzero
        dsimp [p₀, BraidClosure.mkR3] at this
        exact hM_ne (neg_eq_zero.mp this)

    obtain ⟨idx₁, hidx₁_lt, hidx₁_eq⟩ := List.mem_iff_getElem.mp hp₁_mem
    obtain ⟨idx₂, hidx₂_lt, hidx₂_eq⟩ := List.mem_iff_getElem.mp hp₂_mem
    obtain ⟨idx₃, hidx₃_lt, hidx₃_eq⟩ := List.mem_iff_getElem.mp hp₃_mem
    obtain ⟨idx₀, hidx₀_lt, hidx₀_eq⟩ := List.mem_iff_getElem.mp hp₀_mem
    let i₁ : Fin planes_t.length := ⟨idx₁, hidx₁_lt⟩
    let i₂ : Fin planes_t.length := ⟨idx₂, hidx₂_lt⟩
    let i₃ : Fin planes_t.length := ⟨idx₃, hidx₃_lt⟩
    let i₀ : Fin planes_t.length := ⟨idx₀, hidx₀_lt⟩
    have hi₁ : planes_t[i₁.val]'i₁.isLt = p₁ := hidx₁_eq
    have hi₂ : planes_t[i₂.val]'i₂.isLt = p₂ := hidx₂_eq
    have hi₃ : planes_t[i₃.val]'i₃.isLt = p₃ := hidx₃_eq
    have hi₀ : planes_t[i₀.val]'i₀.isLt = p₀ := hidx₀_eq

    have hEval_p1 : ∀ x : R3, inner ℝ p₁.1 x - p₁.2 = (M_grid : ℝ) * x 0 := by
      intro x; dsimp [p₁]; rw [hInner_mkR3]; ring
    have hEval_p2 : ∀ x : R3, inner ℝ p₂.1 x - p₂.2 = (M_grid : ℝ) * x 1 := by
      intro x; dsimp [p₂]; rw [hInner_mkR3]; ring
    have hEval_p3 : ∀ x : R3, inner ℝ p₃.1 x - p₃.2 = (M_grid : ℝ) * x 2 := by
      intro x; dsimp [p₃]; rw [hInner_mkR3]; ring
    have hEval_p0 : ∀ x : R3, inner ℝ p₀.1 x - p₀.2 = (M_grid : ℝ) * (1 - x 0 - x 1 - x 2) := by
      intro x; dsimp [p₀]; rw [hInner_mkR3]; ring

    have hFin3_two : ∀ s : Fin 3, s ≠ 0 → s ≠ 1 → s = 2 := by
      intro s hs0 hs1
      fin_cases s
      · exact absurd rfl hs0
      · exact absurd rfl hs1
      · rfl

    
    have hChProps : ∀ τ ∈ ch_t,
        τ ∈ arrRealizable planes_t 2 ∧
        arrRank planes_t τ = 3 ∧
        arrBary planes_t 2 τ ∈ wtOpenTet3 ∧
        arrClosedFace planes_t 2 τ ⊆ stdTetSet3 := by
      intro τ hτ
      rcases (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hτ with
        ⟨hτ_real, hτ_rk, hb_tet⟩
      let b := arrBary planes_t 2 τ
      have hb_rel : b ∈ arrRelInt planes_t 2 τ := (hC10 τ hτ_real).2.2.1
      have hb_sign : arrPtSign planes_t b = τ := hb_rel.2
      have hτ_no1 : ∀ i : Fin planes_t.length, τ i ≠ 1 := (hC12 τ hτ_real hτ_rk).1
      rcases hb_tet with ⟨hb0, hb1, hb2, hbsum⟩
      have hτ_i1 : τ i₁ = 2 := by
        apply hFin3_two _ _ (hτ_no1 i₁)
        rw [← hb_sign, hPtSign_eq, hi₁, hSign3_ne_zero_iff, hEval_p1]
        exact mul_nonneg (le_of_lt hM_pos) hb0
      have hτ_i2 : τ i₂ = 2 := by
        apply hFin3_two _ _ (hτ_no1 i₂)
        rw [← hb_sign, hPtSign_eq, hi₂, hSign3_ne_zero_iff, hEval_p2]
        exact mul_nonneg (le_of_lt hM_pos) hb1
      have hτ_i3 : τ i₃ = 2 := by
        apply hFin3_two _ _ (hτ_no1 i₃)
        rw [← hb_sign, hPtSign_eq, hi₃, hSign3_ne_zero_iff, hEval_p3]
        exact mul_nonneg (le_of_lt hM_pos) hb2
      have hτ_i0 : τ i₀ = 2 := by
        apply hFin3_two _ _ (hτ_no1 i₀)
        rw [← hb_sign, hPtSign_eq, hi₀, hSign3_ne_zero_iff, hEval_p0]
        exact mul_nonneg (le_of_lt hM_pos) (by linarith)
      have hb_open : b ∈ wtOpenTet3 := by
        have hpos1 : 0 < (M_grid : ℝ) * b 0 := by
          rw [← hEval_p1, ← hSign3_eq_two_iff]
          simpa only [← hi₁, ← hPtSign_eq, hb_sign] using hτ_i1
        have hpos2 : 0 < (M_grid : ℝ) * b 1 := by
          rw [← hEval_p2, ← hSign3_eq_two_iff]
          simpa only [← hi₂, ← hPtSign_eq, hb_sign] using hτ_i2
        have hpos3 : 0 < (M_grid : ℝ) * b 2 := by
          rw [← hEval_p3, ← hSign3_eq_two_iff]
          simpa only [← hi₃, ← hPtSign_eq, hb_sign] using hτ_i3
        have hpos0 : 0 < (M_grid : ℝ) * (1 - b 0 - b 1 - b 2) := by
          rw [← hEval_p0, ← hSign3_eq_two_iff]
          simpa only [← hi₀, ← hPtSign_eq, hb_sign] using hτ_i0
        exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
      have hFace_sub : arrClosedFace planes_t 2 τ ⊆ stdTetSet3 := by
        intro x hx
        have hx1 := (hx.2 i₁).2 (by rw [hτ_i1]; decide)
        have hx2 := (hx.2 i₂).2 (by rw [hτ_i2]; decide)
        have hx3 := (hx.2 i₃).2 (by rw [hτ_i3]; decide)
        have hx0 := (hx.2 i₀).2 (by rw [hτ_i0]; decide)
        rw [hi₁] at hx1; rw [hi₂] at hx2; rw [hi₃] at hx3; rw [hi₀] at hx0
        have hdx1 : 0 ≤ (M_grid : ℝ) * x 0 := by linarith [hEval_p1 x]
        have hdx2 : 0 ≤ (M_grid : ℝ) * x 1 := by linarith [hEval_p2 x]
        have hdx3 : 0 ≤ (M_grid : ℝ) * x 2 := by linarith [hEval_p3 x]
        have hdx0 : 0 ≤ (M_grid : ℝ) * (1 - x 0 - x 1 - x 2) := by linarith [hEval_p0 x]
        exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
      exact ⟨hτ_real, hτ_rk, hb_open, hFace_sub⟩

    
    have hDenseChamber : ∀ u ∈ stdTetSet3, ∀ r : ℝ, 0 < r →
        ∃ τ ∈ ch_t, ∃ z ∈ arrClosedFace planes_t 2 τ, dist z u < r := by
      intro u hu r hr
      rcases hu with ⟨hu0, hu1, hu2, husum⟩
      let u_c : R3 := wtBary3
      have huc0 : u_c 0 = 1 / 4 := rfl
      have huc1 : u_c 1 = 1 / 4 := rfl
      have huc2 : u_c 2 = 1 / 4 := rfl
      have hdiff_norm : ‖u_c - u‖ ≤ 2 := by
        have hnsq : ‖u_c - u‖ ^ 2 = ∑ j : Fin 3, ‖(u_c - u).ofLp j‖ ^ 2 :=
          PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (u_c - u)
        rw [Fin.sum_univ_three] at hnsq
        have hc0 : ‖(u_c - u).ofLp 0‖ ^ 2 = (1 / 4 - u 0) ^ 2 := by
          change |(u_c - u) 0| ^ 2 = _; rw [sq_abs]; rfl
        have hc1 : ‖(u_c - u).ofLp 1‖ ^ 2 = (1 / 4 - u 1) ^ 2 := by
          change |(u_c - u) 1| ^ 2 = _; rw [sq_abs]; rfl
        have hc2 : ‖(u_c - u).ofLp 2‖ ^ 2 = (1 / 4 - u 2) ^ 2 := by
          change |(u_c - u) 2| ^ 2 = _; rw [sq_abs]; rfl
        rw [hc0, hc1, hc2] at hnsq
        have h1 : (1 / 4 - u 0) ^ 2 ≤ 1 := by nlinarith
        have h2 : (1 / 4 - u 1) ^ 2 ≤ 1 := by nlinarith
        have h3 : (1 / 4 - u 2) ^ 2 ≤ 1 := by nlinarith
        have hnn : 0 ≤ ‖u_c - u‖ := norm_nonneg _
        nlinarith
      let θ : ℝ := min (1 / 2) (r / 8)
      have hθ_pos : 0 < θ := lt_min (by norm_num) (by linarith)
      have hθ_half : θ ≤ 1 / 2 := min_le_left _ _
      have hθ_r8 : θ ≤ r / 8 := min_le_right _ _
      let y₀ : R3 := (1 - θ) • u + θ • u_c
      have hy0_0 : y₀ 0 = (1 - θ) * u 0 + θ * (1 / 4) := rfl
      have hy0_1 : y₀ 1 = (1 - θ) * u 1 + θ * (1 / 4) := rfl
      have hy0_2 : y₀ 2 = (1 - θ) * u 2 + θ * (1 / 4) := rfl
      have hy0_dist : dist y₀ u ≤ r / 4 := by
        rw [dist_eq_norm]
        have hsub : y₀ - u = θ • (u_c - u) :=
          PiLp.ext (fun i => by
            change (1 - θ) * u i + θ * u_c i - u i = θ * (u_c i - u i)
            ring)
        rw [hsub, norm_smul, Real.norm_of_nonneg (le_of_lt hθ_pos)]
        nlinarith [norm_nonneg (u_c - u)]
      let ρ₀ : ℝ := min (θ / 16) (r / 4)
      have hρ₀_pos : 0 < ρ₀ := lt_min (by linarith) (by linarith)
      have hρ₀_θ : ρ₀ ≤ θ / 16 := min_le_left _ _
      have hρ₀_r4 : ρ₀ ≤ r / 4 := min_le_right _ _
      obtain ⟨z, hz_ball, hz_avoid⟩ :=
        hAvoidPlanes planes_t (hG1 t ht).2.2.1 y₀ ρ₀ hρ₀_pos
      rw [Metric.mem_ball, dist_eq_norm] at hz_ball
      have hz_coord : ∀ j : Fin 3, |z j - y₀ j| < θ / 16 := by
        intro j
        have hle : |(z - y₀) j| ≤ ‖z - y₀‖ := by
          simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (z - y₀) j
        change |z j - y₀ j| ≤ ‖z - y₀‖ at hle
        exact lt_of_le_of_lt hle (lt_of_lt_of_le hz_ball hρ₀_θ)
      rcases abs_lt.mp (hz_coord 0) with ⟨hz0_lo, hz0_hi⟩
      rcases abs_lt.mp (hz_coord 1) with ⟨hz1_lo, hz1_hi⟩
      rcases abs_lt.mp (hz_coord 2) with ⟨hz2_lo, hz2_hi⟩
      have hz_open : z ∈ wtOpenTet3 := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · nlinarith [hy0_0]
        · nlinarith [hy0_1]
        · nlinarith [hy0_2]
        · have hy_sum : y₀ 0 + y₀ 1 + y₀ 2 ≤ 1 - θ / 4 := by
            rw [hy0_0, hy0_1, hy0_2]
            nlinarith
          linarith
      have hz_closed2 : z ∈ closedCube3 2 := hStdTet_sub_closed2 (hWtOpen_sub_stdTet hz_open)
      have hz_dist_u : dist z u < r := by
        calc dist z u ≤ dist z y₀ + dist y₀ u := dist_triangle z y₀ u
          _ = ‖z - y₀‖ + dist y₀ u := by rw [dist_eq_norm]
          _ < ρ₀ + r / 4 := by linarith
          _ ≤ r / 4 + r / 4 := by linarith
          _ < r := by linarith
      let τ := arrPtSign planes_t z
      have hτ_real : τ ∈ arrRealizable planes_t 2 := (hC4 z hz_closed2).1
      have hz_face : z ∈ arrClosedFace planes_t 2 τ :=
        (hC5 τ hτ_real z hz_closed2).mpr (hC1 τ)
      have hτ_no1 : ∀ i : Fin planes_t.length, τ i ≠ 1 := by
        intro i h1
        have h1' : realSign3 (inner ℝ (planes_t[i.val]'i.isLt).1 z - (planes_t[i.val]'i.isLt).2) = 1 := by
          rw [← hPtSign_eq]; exact h1
        rw [hSign3_eq_one_iff, sub_eq_zero] at h1'
        exact hz_avoid (planes_t[i.val]'i.isLt) (List.getElem_mem i.isLt) h1'
      have hDirTop : arrDirSubmod planes_t τ = ⊤ := by
        rw [Submodule.eq_top_iff']
        intro v i hi
        exact absurd hi (hτ_no1 i)
      have hτ_rk : arrRank planes_t τ = 3 := by
        unfold arrRank
        rw [hDirTop, finrank_top, finrank_euclideanSpace_fin]
      rcases hz_open with ⟨hz0_pos, hz1_pos, hz2_pos, hzsum_lt⟩
      have hτ_i1 : τ i₁ = 2 := by
        dsimp [τ]; rw [hPtSign_eq, hi₁, hSign3_eq_two_iff, hEval_p1]
        exact mul_pos hM_pos hz0_pos
      have hτ_i2 : τ i₂ = 2 := by
        dsimp [τ]; rw [hPtSign_eq, hi₂, hSign3_eq_two_iff, hEval_p2]
        exact mul_pos hM_pos hz1_pos
      have hτ_i3 : τ i₃ = 2 := by
        dsimp [τ]; rw [hPtSign_eq, hi₃, hSign3_eq_two_iff, hEval_p3]
        exact mul_pos hM_pos hz2_pos
      have hτ_i0 : τ i₀ = 2 := by
        dsimp [τ]; rw [hPtSign_eq, hi₀, hSign3_eq_two_iff, hEval_p0]
        exact mul_pos hM_pos (by linarith)
      have hb_tet : arrBary planes_t 2 τ ∈ stdTetSet3 := by
        let b := arrBary planes_t 2 τ
        have hb_sign : arrPtSign planes_t b = τ := (hC10 τ hτ_real).2.2.1.2
        have hpos1 : 0 < (M_grid : ℝ) * b 0 := by
          rw [← hEval_p1, ← hSign3_eq_two_iff]
          simpa only [← hi₁, ← hPtSign_eq, hb_sign] using hτ_i1
        have hpos2 : 0 < (M_grid : ℝ) * b 1 := by
          rw [← hEval_p2, ← hSign3_eq_two_iff]
          simpa only [← hi₂, ← hPtSign_eq, hb_sign] using hτ_i2
        have hpos3 : 0 < (M_grid : ℝ) * b 2 := by
          rw [← hEval_p3, ← hSign3_eq_two_iff]
          simpa only [← hi₃, ← hPtSign_eq, hb_sign] using hτ_i3
        have hpos0 : 0 < (M_grid : ℝ) * (1 - b 0 - b 1 - b 2) := by
          rw [← hEval_p0, ← hSign3_eq_two_iff]
          simpa only [← hi₀, ← hPtSign_eq, hb_sign] using hτ_i0
        exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
      have hτ_ch : τ ∈ ch_t :=
        (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hτ_real, hτ_rk, hb_tet⟩
      exact ⟨τ, hτ_ch, z, hz_face, hz_dist_u⟩

    have hBary_mem : wtBary3 ∈ stdTetSet3 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp [wtBary3, BraidClosure.mkR3]; norm_num
      · dsimp [wtBary3, BraidClosure.mkR3]; norm_num
      · dsimp [wtBary3, BraidClosure.mkR3]; norm_num
      · dsimp [wtBary3, BraidClosure.mkR3]; norm_num
    have hChNonempty : ch_t.Nonempty := by
      obtain ⟨τ, hτ_ch, _⟩ := hDenseChamber wtBary3 hBary_mem 1 (by norm_num)
      exact ⟨τ, hτ_ch⟩

    have hCoverEq : (⋃ τ ∈ ch_t, arrClosedFace planes_t 2 τ) = stdTetSet3 := by
      let U_t : Set R3 := ⋃ τ ∈ ch_t, arrClosedFace planes_t 2 τ
      have hSub1 : U_t ⊆ stdTetSet3 := by
        intro x hx
        rcases Set.mem_iUnion₂.mp hx with ⟨τ, hτ_ch, hx_face⟩
        exact (hChProps τ hτ_ch).2.2.2 hx_face
      have hClosedU : IsClosed U_t := by
        refine Set.Finite.isClosed_biUnion ch_t.finite_toSet ?_
        intro τ hτ_ch
        exact (hC7 τ (hChProps τ hτ_ch).1).2.1.isClosed
      have hSub2 : stdTetSet3 ⊆ U_t := by
        intro u hu
        rw [← hClosedU.closure_eq, Metric.mem_closure_iff]
        intro r hr
        obtain ⟨τ, hτ_ch, z, hz_face, hdist⟩ := hDenseChamber u hu r hr
        exact ⟨z, Set.mem_iUnion₂.mpr ⟨τ, hτ_ch, hz_face⟩, by rwa [dist_comm]⟩
      exact Set.Subset.antisymm hSub1 hSub2

    exact ⟨hChNonempty, hChProps, hCoverEq⟩

  
  have hG3 : ∀ t ∈ T₀, ∀ u ∈ stdTetSet3, ∀ u' ∈ stdTetSet3,
      arrSignLe (arrPtSign (zhRefTetPlanes M_grid ℒ t) u)
                (arrPtSign (zhRefTetPlanes M_grid ℒ t) u') ↔
      arrSignLe (zhRefGlobSign ℒ (zhStdTetEmbed M.n t u))
                (zhRefGlobSign ℒ (zhStdTetEmbed M.n t u')) := by
    intro t ht u hu u' hu'
    let planes_t := zhRefTetPlanes M_grid ℒ t
    let E_t := zhStdTetEmbed M.n t
    constructor
    · intro hLoc idx
      let α := ℒ[idx.val]'idx.isLt
      let p := zhRefPullPlane t α
      have hSu : zhRefGlobSign ℒ (E_t u) idx = realSign3 (inner ℝ p.1 u - p.2) := by
        change realSign3 (zhRefEvalLin α (E_t u)) = _
        rw [hEvalLin_pullPlane]
      have hSu' : zhRefGlobSign ℒ (E_t u') idx = realSign3 (inner ℝ p.1 u' - p.2) := by
        change realSign3 (zhRefEvalLin α (E_t u')) = _
        rw [hEvalLin_pullPlane]
      rw [hSu, hSu']
      by_cases hp0 : p.1 = 0
      · left
        simp only [hp0, inner_zero_left]
      · have hp_mem : p ∈ planes_t := by
          apply List.mem_append_right
          refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨α, List.getElem_mem idx.isLt, rfl⟩, ?_⟩
          simpa only [decide_eq_true_eq] using hp0
        obtain ⟨i_val, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp hp_mem
        let i_p : Fin planes_t.length := ⟨i_val, hi_lt⟩
        have h1 : arrPtSign planes_t u i_p = realSign3 (inner ℝ p.1 u - p.2) := by
          rw [hPtSign_eq]; simp only [i_p, hi_eq]
        have h2 : arrPtSign planes_t u' i_p = realSign3 (inner ℝ p.1 u' - p.2) := by
          rw [hPtSign_eq]; simp only [i_p, hi_eq]
        rw [← h1, ← h2]
        exact hLoc i_p
    · intro hGlob i_p
      let p := planes_t[i_p.val]'i_p.isLt
      have hp_mem : p ∈ planes_t := List.getElem_mem i_p.isLt
      have h1 : arrPtSign planes_t u i_p = realSign3 (inner ℝ p.1 u - p.2) := hPtSign_eq planes_t u i_p
      have h2 : arrPtSign planes_t u' i_p = realSign3 (inner ℝ p.1 u' - p.2) := hPtSign_eq planes_t u' i_p
      rw [h1, h2]
      rcases List.mem_append.mp hp_mem with hp_grid | hp_pull
      · simp only [arrGridPlanes, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hp_grid
        rcases hp_grid with ⟨j, x_k, hx_k, hp_eq⟩
        simp at hx_k
        rcases hx_k with ⟨k, _hk_le, rfl⟩
        have hp1 : p.1 = arrAxisVec j := (congrArg Prod.fst hp_eq).symm
        have hp2 : p.2 = ((k : ℝ) - 2 * (M_grid : ℝ)) / (M_grid : ℝ) := by
          have hsnd : p.2 = -2 + (k : ℝ) * (2 / ((2 * M_grid : ℕ) : ℝ)) :=
            (congrArg Prod.snd hp_eq).symm
          rw [hsnd]
          push_cast
          field_simp [hM_ne]
          ring
        have hAxisInner : ∀ x : R3, inner ℝ (arrAxisVec j) x = x j := by
          intro x
          fin_cases j <;> (dsimp [arrAxisVec]; rw [hInner_mkR3]; simp)
        have hTetCoord : ∀ x ∈ stdTetSet3, 0 ≤ x j ∧ x j ≤ 1 := by
          intro x hx
          rcases hx with ⟨hx0, hx1, hx2, hxsum⟩
          fin_cases j
          · change 0 ≤ x 0 ∧ x 0 ≤ 1; exact ⟨hx0, by linarith⟩
          · change 0 ≤ x 1 ∧ x 1 ≤ 1; exact ⟨hx1, by linarith⟩
          · change 0 ≤ x 2 ∧ x 2 ≤ 1; exact ⟨hx2, by linarith⟩
        obtain ⟨hu_lo, hu_hi⟩ := hTetCoord u hu
        obtain ⟨hu'_lo, hu'_hi⟩ := hTetCoord u' hu'
        rw [hp1, hp2, hAxisInner u, hAxisInner u']
        by_cases hk_lt : k < 2 * M_grid
        · have hk_real : (k : ℝ) < 2 * (M_grid : ℝ) := by exact_mod_cast hk_lt
          have hp2_neg : ((k : ℝ) - 2 * (M_grid : ℝ)) / (M_grid : ℝ) < 0 :=
            div_neg_of_neg_of_pos (by linarith) hM_pos
          have hdu : realSign3 (u j - ((k : ℝ) - 2 * (M_grid : ℝ)) / (M_grid : ℝ)) = 2 :=
            (hSign3_eq_two_iff _).mpr (by linarith)
          have hdu' : realSign3 (u' j - ((k : ℝ) - 2 * (M_grid : ℝ)) / (M_grid : ℝ)) = 2 :=
            (hSign3_eq_two_iff _).mpr (by linarith)
          rw [hdu, hdu']
          exact Or.inl rfl
        · by_cases hk_gt : 3 * M_grid < k
          · have hk_real : 3 * (M_grid : ℝ) < (k : ℝ) := by exact_mod_cast hk_gt
            have hp2_gt1 : 1 < ((k : ℝ) - 2 * (M_grid : ℝ)) / (M_grid : ℝ) := by
              rw [one_lt_div hM_pos]
              linarith
            have hdu : realSign3 (u j - ((k : ℝ) - 2 * (M_grid : ℝ)) / (M_grid : ℝ)) = 0 :=
              (hSign3_eq_zero_iff _).mpr (by linarith)
            have hdu' : realSign3 (u' j - ((k : ℝ) - 2 * (M_grid : ℝ)) / (M_grid : ℝ)) = 0 :=
              (hSign3_eq_zero_iff _).mpr (by linarith)
            rw [hdu, hdu']
            exact Or.inl rfl
          · let k' : ℕ := k - 2 * M_grid
            have hk'_le : k' ≤ M_grid := by omega
            have hk_eq : k = k' + 2 * M_grid := by omega
            have hk'_real : (k' : ℝ) = (k : ℝ) - 2 * (M_grid : ℝ) := by
              have hcast : (k : ℝ) = (k' : ℝ) + 2 * (M_grid : ℝ) := by exact_mod_cast hk_eq
              linarith
            let v_j : Fin M.n :=
              if j.val = 0 then t.2.1 else if j.val = 1 then t.2.2.1 else t.2.2.2
            have hvj_eval : ∀ x : R3, E_t x v_j = x j := by
              intro x
              obtain ⟨_, hv1, hv2, hv3⟩ := hEmbed_verts t (hT₀_card4 t ht) x
              fin_cases j
              · exact hv1
              · exact hv2
              · exact hv3
            have hα_mem : coordFunc v_j k' ∈ ℒ := hCoordFunc_mem v_j k' hk'_le
            obtain ⟨idx_val, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hα_mem
            let idx : Fin ℒ.length := ⟨idx_val, hidx_lt⟩
            have hMatch : ∀ x : R3,
                realSign3 (x j - ((k : ℝ) - 2 * (M_grid : ℝ)) / (M_grid : ℝ)) =
                  zhRefGlobSign ℒ (E_t x) idx := by
              intro x
              change _ = realSign3 (zhRefEvalLin (ℒ[idx.val]'idx.isLt) (E_t x))
              simp only [idx, hidx_eq]
              rw [hEval_coordFunc v_j k' (E_t x), hvj_eval x, hEmbed_sum t x, mul_one, ← hk'_real]
              have hAlg : (M_grid : ℝ) * x j - (k' : ℝ) =
                  (M_grid : ℝ) * (x j - (k' : ℝ) / (M_grid : ℝ)) := by
                field_simp [hM_ne]
              rw [hAlg, hSign3_scale hM_pos]
            rw [hMatch u, hMatch u']
            exact hGlob idx
      · obtain ⟨α, hα_mem, hα_pull⟩ := List.mem_map.mp (List.mem_filter.mp hp_pull).1
        obtain ⟨idx_val, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hα_mem
        let idx : Fin ℒ.length := ⟨idx_val, hidx_lt⟩
        have hMatch : ∀ x : R3,
            realSign3 (inner ℝ p.1 x - p.2) = zhRefGlobSign ℒ (E_t x) idx := by
          intro x
          change _ = realSign3 (zhRefEvalLin (ℒ[idx.val]'idx.isLt) (E_t x))
          simp only [idx, hidx_eq]
          rw [hEvalLin_pullPlane, hα_pull]
        rw [hMatch u, hMatch u']
        exact hGlob idx

  
  have hG5 : ∀ u : Fin K_raw.n,
      ((zhRefActiveGlobVerts M_grid ℒ T₀).equivFin.symm u).1 =
        zhRefGlobSign ℒ (K_raw.baseVert u) := by
    intro u
    let ω_sub := (zhRefActiveGlobVerts M_grid ℒ T₀).equivFin.symm u
    let hex := Finset.mem_biUnion.mp ω_sub.2
    let hv_ex := Finset.mem_image.mp (Classical.choose_spec hex).2
    exact (Classical.choose_spec hv_ex).2.symm

  
  have hActive_sub_stdTet : ∀ t ∈ T₀,
      ∀ μ ∈ arrActiveVerts (zhRefTetPlanes M_grid ℒ t) 2 (zhRefTetChambers M_grid ℒ t),
        μ ∈ arrRealizable (zhRefTetPlanes M_grid ℒ t) 2 ∧
        arrClosedFace (zhRefTetPlanes M_grid ℒ t) 2 μ ⊆ stdTetSet3 ∧
        arrBary (zhRefTetPlanes M_grid ℒ t) 2 μ ∈ stdTetSet3 := by
    intro t ht μ hμ
    let planes_t := zhRefTetPlanes M_grid ℒ t
    let ch_t := zhRefTetChambers M_grid ℒ t
    obtain ⟨hC1, _hC2, _hC3, _hC4, hC5, hC6, _hC7, _hC8, _hC9, hC10, _hC11, _hC12,
        _hC13, _hC14, _hC15, _hC16, _hC17, _hC18, _hC19, _hC20, hC21⟩ :=
      hArrPoset planes_t 2 (2 * M_grid) (hG1 t ht)
    obtain ⟨hChNe, hChP, _⟩ := hG2 t ht
    have hChR : ∀ τ ∈ ch_t, τ ∈ arrRealizable planes_t 2 ∧ arrRank planes_t τ = 3 :=
      fun τ hτ => ⟨(hChP τ hτ).1, (hChP τ hτ).2.1⟩
    obtain ⟨hμ_real, τ₃, hτ₃_ch, hμ_le⟩ := ((hC21 ch_t hChNe hChR).1 μ).mp hμ
    have hSub3 : arrClosedFace planes_t 2 μ ⊆ arrClosedFace planes_t 2 τ₃ :=
      (hC6 μ hμ_real τ₃ (hChP τ₃ hτ₃_ch).1).mpr hμ_le
    have hFace_tet : arrClosedFace planes_t 2 μ ⊆ stdTetSet3 :=
      Set.Subset.trans hSub3 (hChP τ₃ hτ₃_ch).2.2.2
    have hb_rel : arrBary planes_t 2 μ ∈ arrRelInt planes_t 2 μ := (hC10 μ hμ_real).2.2.1
    have hb_face : arrBary planes_t 2 μ ∈ arrClosedFace planes_t 2 μ := by
      rw [hC5 μ hμ_real _ hb_rel.1, hb_rel.2]
      exact hC1 μ
    exact ⟨hμ_real, hFace_tet, hFace_tet hb_face⟩

  
  have hClosedFace_img_eq : ∀ t ∈ T₀,
      ∀ μ ∈ arrActiveVerts (zhRefTetPlanes M_grid ℒ t) 2 (zhRefTetChambers M_grid ℒ t),
      zhStdTetEmbed M.n t '' (arrClosedFace (zhRefTetPlanes M_grid ℒ t) 2 μ) =
        {w : Fin M.n → ℝ | w ∈ C₀ ∧
          arrSignLe (zhRefGlobSign ℒ w)
            (zhRefGlobSign ℒ (zhStdTetEmbed M.n t (arrBary (zhRefTetPlanes M_grid ℒ t) 2 μ)))} := by
    intro t ht μ hμ
    let planes_t := zhRefTetPlanes M_grid ℒ t
    let E_t := zhStdTetEmbed M.n t
    let b_μ := arrBary planes_t 2 μ
    obtain ⟨hμ_real, hFace_tet, hb_tet⟩ := hActive_sub_stdTet t ht μ hμ
    obtain ⟨_hC1, _hC2, _hC3, _hC4, hC5, _hC6, _hC7, _hC8, _hC9, hC10, _⟩ :=
      hArrPoset planes_t 2 (2 * M_grid) (hG1 t ht)
    have hb_sign : arrPtSign planes_t b_μ = μ := (hC10 μ hμ_real).2.2.1.2
    ext w
    constructor
    · rintro ⟨x, hx_face, rfl⟩
      have hx_tet : x ∈ stdTetSet3 := hFace_tet hx_face
      have hEw_C₀ : E_t x ∈ C₀ := by
        rw [hC₀_eq]
        exact ⟨t, ht, hEmbed_carrier t x hx_tet⟩
      have hx_le : arrSignLe (arrPtSign planes_t x) (arrPtSign planes_t b_μ) := by
        rw [hb_sign]
        exact (hC5 μ hμ_real x (hStdTet_sub_closed2 hx_tet)).mp hx_face
      exact ⟨hEw_C₀, (hG3 t ht x hx_tet b_μ hb_tet).mp hx_le⟩
    · rintro ⟨hw_C₀, hw_le⟩
      have hw_C₀' := hw_C₀
      rw [hC₀_eq] at hw_C₀'
      rcases hw_C₀' with ⟨t', _ht', hw_nonneg, hw_sum, _⟩
      have hw_out_t : ∀ j : Fin M.n, j ∉ zhTetFinset t → w j = 0 := by
        intro j hj_not
        have hα_mem : coordFunc j 0 ∈ ℒ := hCoordFunc_mem j 0 (Nat.zero_le _)
        obtain ⟨idx_val, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hα_mem
        let idx : Fin ℒ.length := ⟨idx_val, hidx_lt⟩
        have hEb_zero : E_t b_μ j = 0 := hEmbed_out t b_μ j hj_not
        have hSign_b : zhRefGlobSign ℒ (E_t b_μ) idx = 1 := by
          change realSign3 (zhRefEvalLin (ℒ[idx.val]'idx.isLt) (E_t b_μ)) = 1
          simp only [idx, hidx_eq]
          rw [hSign3_eq_one_iff, hEval_coordFunc j 0 (E_t b_μ), hEb_zero]
          simp
        have hSign_w : zhRefGlobSign ℒ w idx = 1 := by
          rcases hw_le idx with hEq | hOne
          · exact hEq.trans hSign_b
          · exact hOne
        have hEval_w : zhRefEvalLin (coordFunc j 0) w = 0 := by
          have hSign_w' : realSign3 (zhRefEvalLin (ℒ[idx.val]'idx.isLt) w) = 1 := hSign_w
          simp only [idx, hidx_eq] at hSign_w'
          exact (hSign3_eq_one_iff _).mp hSign_w'
        rw [hEval_coordFunc j 0 w] at hEval_w
        simp only [Nat.cast_zero, zero_mul, sub_zero] at hEval_w
        exact (mul_eq_zero.mp hEval_w).resolve_left hM_ne
      have hw_carr : w ∈ zhSimplexCarrier M.n (zhTetFinset t) :=
        ⟨hw_nonneg, hw_sum, hw_out_t⟩
      obtain ⟨hx_tet, hEx_eq⟩ := hInvE_right t (hT₀_card4 t ht) w hw_carr
      let x := invE t w
      have hx_le : arrSignLe (arrPtSign planes_t x) μ := by
        rw [← hb_sign]
        apply (hG3 t ht x hx_tet b_μ hb_tet).mpr
        simpa only [x, hEx_eq] using hw_le
      have hx_face : x ∈ arrClosedFace planes_t 2 μ :=
        (hC5 μ hμ_real x (hStdTet_sub_closed2 hx_tet)).mpr hx_le
      exact ⟨x, hx_face, hEx_eq⟩

  
  have hRepPt_eq_bary_of_rk0 : ∀ t ∈ T₀,
      ∀ ν ∈ arrRealizable (zhRefTetPlanes M_grid ℒ t) 2,
      arrRank (zhRefTetPlanes M_grid ℒ t) ν = 0 →
      arrRepPt (zhRefTetPlanes M_grid ℒ t) 2 ν = arrBary (zhRefTetPlanes M_grid ℒ t) 2 ν := by
    intro t ht ν hν_real hν_rk0
    let planes_t := zhRefTetPlanes M_grid ℒ t
    obtain ⟨_hC1, _hC2, _hC3, _hC4, _hC5, _hC6, _hC7, _hC8, _hC9, _hC10, hC11, _⟩ :=
      hArrPoset planes_t 2 (2 * M_grid) (hG1 t ht)
    have hne : (arrRelInt planes_t 2 ν).Nonempty :=
      (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hν_real |>.2
    have hmem : arrRepPt planes_t 2 ν ∈ arrRelInt planes_t 2 ν := by
      simp only [arrRepPt, hne, ↓reduceDIte]
      exact Classical.choose_spec hne
    rw [(hC11 ν hν_real hν_rk0).1, Set.mem_singleton_iff] at hmem
    exact hmem

  
  let transfer0 : ∀ (t_a t_b : Fin M.n × Fin M.n × Fin M.n × Fin M.n),
      ArrSign (zhRefTetPlanes M_grid ℒ t_a).length →
      ArrSign (zhRefTetPlanes M_grid ℒ t_b).length :=
    fun t_a t_b ν_a =>
      arrPtSign (zhRefTetPlanes M_grid ℒ t_b)
        (invE t_b (zhStdTetEmbed M.n t_a (arrRepPt (zhRefTetPlanes M_grid ℒ t_a) 2 ν_a)))

  have hTransfer0_spec : ∀ t_a ∈ T₀, ∀ t_b ∈ T₀,
      ∀ τ_a ∈ arrActiveVerts (zhRefTetPlanes M_grid ℒ t_a) 2 (zhRefTetChambers M_grid ℒ t_a),
      ∀ τ_b ∈ arrActiveVerts (zhRefTetPlanes M_grid ℒ t_b) 2 (zhRefTetChambers M_grid ℒ t_b),
      zhStdTetEmbed M.n t_a '' (arrClosedFace (zhRefTetPlanes M_grid ℒ t_a) 2 τ_a) =
        zhStdTetEmbed M.n t_b '' (arrClosedFace (zhRefTetPlanes M_grid ℒ t_b) 2 τ_b) →
      ∀ ν_a ∈ arrVerts0 (zhRefTetPlanes M_grid ℒ t_a) 2 τ_a,
        transfer0 t_a t_b ν_a ∈ arrVerts0 (zhRefTetPlanes M_grid ℒ t_b) 2 τ_b ∧
        zhStdTetEmbed M.n t_b (arrRepPt (zhRefTetPlanes M_grid ℒ t_b) 2 (transfer0 t_a t_b ν_a)) =
          zhStdTetEmbed M.n t_a (arrRepPt (zhRefTetPlanes M_grid ℒ t_a) 2 ν_a) ∧
        transfer0 t_b t_a (transfer0 t_a t_b ν_a) = ν_a := by
    intro t_a ht_a t_b ht_b τ_a hτ_a τ_b hτ_b hImgEq ν_a hν_a
    let planes_a := zhRefTetPlanes M_grid ℒ t_a
    let ch_a := zhRefTetChambers M_grid ℒ t_a
    let planes_b := zhRefTetPlanes M_grid ℒ t_b
    let ch_b := zhRefTetChambers M_grid ℒ t_b
    let E_a := zhStdTetEmbed M.n t_a
    let E_b := zhStdTetEmbed M.n t_b
    obtain ⟨hC1_a, hC2_a, _hC3_a, _hC4_a, _hC5_a, hC6_a, _hC7_a, _hC8_a, _hC9_a,
        hC10_a, hC11_a, _hC12_a, _hC13_a, _hC14_a, _hC15_a, _hC16_a, _hC17_a,
        _hC18_a, _hC19_a, _hC20_a, hC21_a⟩ :=
      hArrPoset planes_a 2 (2 * M_grid) (hG1 t_a ht_a)
    obtain ⟨hC1_b, _hC2_b, _hC3_b, hC4_b, hC5_b, hC6_b, _hC7_b, _hC8_b, _hC9_b,
        hC10_b, hC11_b, _hC12_b, _hC13_b, _hC14_b, hC15_b, _⟩ :=
      hArrPoset planes_b 2 (2 * M_grid) (hG1 t_b ht_b)
    rcases (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hν_a with
      ⟨hνa_real, hνa_rk0, hνa_le⟩
    obtain ⟨hChNe_a, hChP_a, _⟩ := hG2 t_a ht_a
    have hChR_a : ∀ τ ∈ ch_a, τ ∈ arrRealizable planes_a 2 ∧ arrRank planes_a τ = 3 :=
      fun τ hτ => ⟨(hChP_a τ hτ).1, (hChP_a τ hτ).2.1⟩
    obtain ⟨hτa_real, τ₃_a, hτ₃_a, hτa_le3⟩ := ((hC21_a ch_a hChNe_a hChR_a).1 τ_a).mp hτ_a
    have hνa_act : ν_a ∈ arrActiveVerts planes_a 2 ch_a :=
      ((hC21_a ch_a hChNe_a hChR_a).1 ν_a).mpr ⟨hνa_real, τ₃_a, hτ₃_a, hC2_a _ _ _ hνa_le hτa_le3⟩
    let u_a := arrRepPt planes_a 2 ν_a
    have hua_bary : u_a = arrBary planes_a 2 ν_a := hRepPt_eq_bary_of_rk0 t_a ht_a ν_a hνa_real hνa_rk0
    have hua_sign : arrPtSign planes_a u_a = ν_a := by
      rw [hua_bary]
      exact (hC10_a ν_a hνa_real).2.2.1.2
    have hSingSet_a : {w : Fin M.n → ℝ | w ∈ C₀ ∧
        arrSignLe (zhRefGlobSign ℒ w) (zhRefGlobSign ℒ (E_a u_a))} = {E_a u_a} := by
      have hImg_νa := hClosedFace_img_eq t_a ht_a ν_a hνa_act
      rw [(hC11_a ν_a hνa_real hνa_rk0).2, ← hua_bary, Set.image_singleton] at hImg_νa
      exact hImg_νa.symm
    have hua_in_τa : u_a ∈ arrClosedFace planes_a 2 τ_a := by
      apply (hC6_a ν_a hνa_real τ_a hτa_real).mpr hνa_le
      rw [(hC11_a ν_a hνa_real hνa_rk0).2, ← hua_bary]
      exact Set.mem_singleton u_a
    have hEua_in_b : E_a u_a ∈ E_b '' (arrClosedFace planes_b 2 τ_b) := by
      rw [← hImgEq]
      exact Set.mem_image_of_mem E_a hua_in_τa
    rcases hEua_in_b with ⟨u_b', hub'_face, hub'_eq⟩
    let u_b := invE t_b (E_a u_a)
    have hub_eq' : u_b = u_b' := by
      dsimp [u_b]
      rw [← hub'_eq]
      exact hInvE_left t_b (hT₀_card4 t_b ht_b) u_b'
    have hub_face : u_b ∈ arrClosedFace planes_b 2 τ_b := by rwa [hub_eq']
    have hEb_ub : E_b u_b = E_a u_a := by rwa [hub_eq']
    obtain ⟨hτb_real, hFace_τb_tet, _⟩ := hActive_sub_stdTet t_b ht_b τ_b hτ_b
    have hub_tet : u_b ∈ stdTetSet3 := hFace_τb_tet hub_face
    have hub_closed2 : u_b ∈ closedCube3 2 := hStdTet_sub_closed2 hub_tet
    let ν_b := transfer0 t_a t_b ν_a
    have hνb_def : ν_b = arrPtSign planes_b u_b := rfl
    have hνb_real : ν_b ∈ arrRealizable planes_b 2 := (hC4_b u_b hub_closed2).1
    have hub_rel : u_b ∈ arrRelInt planes_b 2 ν_b := (hC4_b u_b hub_closed2).2
    have hνb_le_τb : arrSignLe ν_b τ_b := (hC5_b τ_b hτb_real u_b hub_closed2).mp hub_face
    have hνb_rk0 : arrRank planes_b ν_b = 0 := by
      by_contra hne0
      have hpos_rk : 0 < arrRank planes_b ν_b := Nat.pos_of_ne_zero hne0
      obtain ⟨μ_b, hμb_real, ⟨hμb_le_νb, hμb_ne_νb⟩, _⟩ := hC15_b ν_b hνb_real hpos_rk
      let v_b := arrBary planes_b 2 μ_b
      have hvb_rel : v_b ∈ arrRelInt planes_b 2 μ_b := (hC10_b μ_b hμb_real).2.2.1
      have hvb_ne_ub : v_b ≠ u_b := by
        intro hEq
        apply hμb_ne_νb
        rw [← hvb_rel.2, hEq, hνb_def]
      have hvb_in_νb : v_b ∈ arrClosedFace planes_b 2 ν_b := by
        apply (hC6_b μ_b hμb_real ν_b hνb_real).mpr hμb_le_νb
        rw [hC5_b μ_b hμb_real v_b hvb_rel.1, hvb_rel.2]
        exact hC1_b μ_b
      have hvb_in_τb : v_b ∈ arrClosedFace planes_b 2 τ_b :=
        ((hC6_b ν_b hνb_real τ_b hτb_real).mpr hνb_le_τb) hvb_in_νb
      have hvb_tet : v_b ∈ stdTetSet3 := hFace_τb_tet hvb_in_τb
      have hEvb_C₀ : E_b v_b ∈ C₀ := by
        rw [hC₀_eq]
        exact ⟨t_b, ht_b, hEmbed_carrier t_b v_b hvb_tet⟩
      have hvb_le_ub : arrSignLe (arrPtSign planes_b v_b) (arrPtSign planes_b u_b) := by
        rw [← hνb_def]
        exact (hC5_b ν_b hνb_real v_b hvb_rel.1).mp hvb_in_νb
      have hGlob_le : arrSignLe (zhRefGlobSign ℒ (E_b v_b)) (zhRefGlobSign ℒ (E_a u_a)) := by
        rw [← hEb_ub]
        exact (hG3 t_b ht_b v_b hvb_tet u_b hub_tet).mp hvb_le_ub
      have hEvb_mem : E_b v_b ∈ ({E_a u_a} : Set (Fin M.n → ℝ)) := by
        rw [← hSingSet_a]
        exact ⟨hEvb_C₀, hGlob_le⟩
      rw [Set.mem_singleton_iff, ← hEb_ub] at hEvb_mem
      have hvb_eq_ub : v_b = u_b := by
        calc v_b = invE t_b (E_b v_b) := (hInvE_left t_b (hT₀_card4 t_b ht_b) v_b).symm
          _ = invE t_b (E_b u_b) := by rw [hEvb_mem]
          _ = u_b := hInvE_left t_b (hT₀_card4 t_b ht_b) u_b
      exact hvb_ne_ub hvb_eq_ub
    have hνb_v0 : ν_b ∈ arrVerts0 planes_b 2 τ_b :=
      (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hνb_real, hνb_rk0, hνb_le_τb⟩
    have hRep_νb : arrRepPt planes_b 2 ν_b = u_b := by
      rw [hRepPt_eq_bary_of_rk0 t_b ht_b ν_b hνb_real hνb_rk0]
      have hub_bary := hub_rel
      rw [(hC11_b ν_b hνb_real hνb_rk0).1, Set.mem_singleton_iff] at hub_bary
      exact hub_bary.symm
    have hEmb_eq : E_b (arrRepPt planes_b 2 ν_b) = E_a u_a := by
      rw [hRep_νb, hEb_ub]
    have hRoundTrip : transfer0 t_b t_a ν_b = ν_a := by
      change arrPtSign planes_a (invE t_a (E_b (arrRepPt planes_b 2 ν_b))) = ν_a
      rw [hEmb_eq, hInvE_left t_a (hT₀_card4 t_a ht_a) u_a, hua_sign]
    exact ⟨hνb_v0, hEmb_eq, hRoundTrip⟩

  have hBaryEq_of_sameGlobSign : ∀ t₁ ∈ T₀, ∀ t₂ ∈ T₀,
      ∀ τ₁ ∈ arrActiveVerts (zhRefTetPlanes M_grid ℒ t₁) 2 (zhRefTetChambers M_grid ℒ t₁),
      ∀ τ₂ ∈ arrActiveVerts (zhRefTetPlanes M_grid ℒ t₂) 2 (zhRefTetChambers M_grid ℒ t₂),
      zhRefGlobSign ℒ (zhStdTetEmbed M.n t₁ (arrBary (zhRefTetPlanes M_grid ℒ t₁) 2 τ₁)) =
        zhRefGlobSign ℒ (zhStdTetEmbed M.n t₂ (arrBary (zhRefTetPlanes M_grid ℒ t₂) 2 τ₂)) →
      zhStdTetEmbed M.n t₁ (arrBary (zhRefTetPlanes M_grid ℒ t₁) 2 τ₁) =
        zhStdTetEmbed M.n t₂ (arrBary (zhRefTetPlanes M_grid ℒ t₂) 2 τ₂) := by
    intro t₁ ht₁ t₂ ht₂ τ₁ hτ₁ τ₂ hτ₂ hSameSign
    let planes₁ := zhRefTetPlanes M_grid ℒ t₁
    let planes₂ := zhRefTetPlanes M_grid ℒ t₂
    have hImgEq : zhStdTetEmbed M.n t₁ '' (arrClosedFace planes₁ 2 τ₁) =
        zhStdTetEmbed M.n t₂ '' (arrClosedFace planes₂ 2 τ₂) := by
      rw [hClosedFace_img_eq t₁ ht₁ τ₁ hτ₁, hClosedFace_img_eq t₂ ht₂ τ₂ hτ₂, hSameSign]
    let V₀₁ := arrVerts0 planes₁ 2 τ₁
    let V₀₂ := arrVerts0 planes₂ 2 τ₂
    have hFwd := hTransfer0_spec t₁ ht₁ t₂ ht₂ τ₁ hτ₁ τ₂ hτ₂ hImgEq
    have hBwd := hTransfer0_spec t₂ ht₂ t₁ ht₁ τ₂ hτ₂ τ₁ hτ₁ hImgEq.symm
    have hCardEq : V₀₁.card = V₀₂.card :=
      Finset.card_nbij' (transfer0 t₁ t₂) (transfer0 t₂ t₁)
        (fun ν₁ hν₁ => (hFwd ν₁ hν₁).1)
        (fun ν₂ hν₂ => (hBwd ν₂ hν₂).1)
        (fun ν₁ hν₁ => (hFwd ν₁ hν₁).2.2)
        (fun ν₂ hν₂ => (hBwd ν₂ hν₂).2.2)
    have hSumEq : (∑ ν₁ ∈ V₀₁, zhStdTetEmbed M.n t₁ (arrRepPt planes₁ 2 ν₁)) =
        (∑ ν₂ ∈ V₀₂, zhStdTetEmbed M.n t₂ (arrRepPt planes₂ 2 ν₂)) :=
      Finset.sum_nbij' (transfer0 t₁ t₂) (transfer0 t₂ t₁)
        (fun ν₁ hν₁ => (hFwd ν₁ hν₁).1)
        (fun ν₂ hν₂ => (hBwd ν₂ hν₂).1)
        (fun ν₁ hν₁ => (hFwd ν₁ hν₁).2.2)
        (fun ν₂ hν₂ => (hBwd ν₂ hν₂).2.2)
        (fun ν₁ hν₁ => (hFwd ν₁ hν₁).2.1.symm)
    obtain ⟨hτ₁_real, _, _⟩ := hActive_sub_stdTet t₁ ht₁ τ₁ hτ₁
    obtain ⟨hτ₂_real, _, _⟩ := hActive_sub_stdTet t₂ ht₂ τ₂ hτ₂
    have hV₀₁_ne : V₀₁.Nonempty :=
      ((hArrPoset planes₁ 2 (2 * M_grid) (hG1 t₁ ht₁)).2.2.2.2.2.2.2.2.2.1 τ₁ hτ₁_real).1
    have hV₀₂_ne : V₀₂.Nonempty :=
      ((hArrPoset planes₂ 2 (2 * M_grid) (hG1 t₂ ht₂)).2.2.2.2.2.2.2.2.2.1 τ₂ hτ₂_real).1
    unfold arrBary
    rw [hEmbed_bary_avg t₁ V₀₁ hV₀₁_ne, hEmbed_bary_avg t₂ V₀₂ hV₀₂_ne, hCardEq, hSumEq]

  have hG4 : ∀ (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n) (ht : t ∈ T₀),
      Function.Injective (zhRefVertIdx M_grid ℒ T₀ t ht) ∧
      ∀ v : Fin (zhRefTetComb M_grid ℒ t).n,
        K_raw.baseVert (zhRefVertIdx M_grid ℒ T₀ t ht v) =
          zhStdTetEmbed M.n t ((zhRefTetComb M_grid ℒ t).pos v) := by
    intro t ht
    let planes_t := zhRefTetPlanes M_grid ℒ t
    let ch_t := zhRefTetChambers M_grid ℒ t
    let K_t := zhRefTetComb M_grid ℒ t
    obtain ⟨_hC1, _hC2, hC3, _hC4, _hC5, _hC6, _hC7, _hC8, _hC9, hC10, _hC11, _hC12,
        _hC13, _hC14, _hC15, _hC16, _hC17, _hC18, _hC19, _hC20, hC21⟩ :=
      hArrPoset planes_t 2 (2 * M_grid) (hG1 t ht)
    obtain ⟨hChNe, hChP, _⟩ := hG2 t ht
    have hChR : ∀ τ ∈ ch_t, τ ∈ arrRealizable planes_t 2 ∧ arrRank planes_t τ = 3 :=
      fun τ hτ => ⟨(hChP τ hτ).1, (hChP τ hτ).2.1⟩
    have hComb := hC21 ch_t hChNe hChR
    have hInj_vertOf : Function.Injective (arrVertOf planes_t 2 ch_t) := hComb.2.1
    have hPos_spec : ∀ v : Fin K_t.n,
        arrVertOf planes_t 2 ch_t v ∈ arrActiveVerts planes_t 2 ch_t ∧
        K_t.pos v = arrBary planes_t 2 (arrVertOf planes_t 2 ch_t v) := hComb.2.2.2.1
    constructor
    · intro v₁ v₂ hIdxEq
      have hSubEq := (zhRefActiveGlobVerts M_grid ℒ T₀).equivFin.injective hIdxEq
      have hGlobEq : zhRefGlobSign ℒ (zhStdTetEmbed M.n t (K_t.pos v₁)) =
          zhRefGlobSign ℒ (zhStdTetEmbed M.n t (K_t.pos v₂)) :=
        Subtype.mk.inj hSubEq
      obtain ⟨hAct₁, hPos₁⟩ := hPos_spec v₁
      obtain ⟨hAct₂, hPos₂⟩ := hPos_spec v₂
      obtain ⟨hReal₁, _, hTet₁⟩ := hActive_sub_stdTet t ht _ hAct₁
      obtain ⟨hReal₂, _, hTet₂⟩ := hActive_sub_stdTet t ht _ hAct₂
      have hKt_tet₁ : K_t.pos v₁ ∈ stdTetSet3 := by rwa [hPos₁]
      have hKt_tet₂ : K_t.pos v₂ ∈ stdTetSet3 := by rwa [hPos₂]
      have hLe12 : arrSignLe (arrPtSign planes_t (K_t.pos v₁)) (arrPtSign planes_t (K_t.pos v₂)) :=
        (hG3 t ht _ hKt_tet₁ _ hKt_tet₂).mpr (fun i => Or.inl (congrFun hGlobEq i))
      have hLe21 : arrSignLe (arrPtSign planes_t (K_t.pos v₂)) (arrPtSign planes_t (K_t.pos v₁)) :=
        (hG3 t ht _ hKt_tet₂ _ hKt_tet₁).mpr (fun i => Or.inl (congrFun hGlobEq.symm i))
      have hPtEq : arrPtSign planes_t (K_t.pos v₁) = arrPtSign planes_t (K_t.pos v₂) :=
        hC3 _ _ hLe12 hLe21
      rw [hPos₁, (hC10 _ hReal₁).2.2.1.2, hPos₂, (hC10 _ hReal₂).2.2.1.2] at hPtEq
      exact hInj_vertOf hPtEq
    · intro v
      let u := zhRefVertIdx M_grid ℒ T₀ t ht v
      let ω_sub := (zhRefActiveGlobVerts M_grid ℒ T₀).equivFin.symm u
      let hex := Finset.mem_biUnion.mp ω_sub.2
      let t_u := Classical.choose hex
      let hv_ex := Finset.mem_image.mp (Classical.choose_spec hex).2
      let v_u := Classical.choose hv_ex
      have ht_u : t_u ∈ T₀ := List.mem_toFinset.mp (Classical.choose_spec hex).1
      have hBaseDef : K_raw.baseVert u =
          zhStdTetEmbed M.n t_u ((zhRefTetComb M_grid ℒ t_u).pos v_u) := rfl
      have hSymm_u : ω_sub.1 = zhRefGlobSign ℒ (zhStdTetEmbed M.n t (K_t.pos v)) := by
        dsimp [ω_sub, u, zhRefVertIdx]
        rw [Equiv.symm_apply_apply]
      have hGlob_eq :
          zhRefGlobSign ℒ (zhStdTetEmbed M.n t_u ((zhRefTetComb M_grid ℒ t_u).pos v_u)) =
          zhRefGlobSign ℒ (zhStdTetEmbed M.n t (K_t.pos v)) := by
        rw [← hBaseDef, ← hG5 u, hSymm_u]
      let planes_u := zhRefTetPlanes M_grid ℒ t_u
      let ch_u := zhRefTetChambers M_grid ℒ t_u
      obtain ⟨hChNe_u, hChP_u, _⟩ := hG2 t_u ht_u
      have hChR_u : ∀ τ ∈ ch_u, τ ∈ arrRealizable planes_u 2 ∧ arrRank planes_u τ = 3 :=
        fun τ hτ => ⟨(hChP_u τ hτ).1, (hChP_u τ hτ).2.1⟩
      have hComb_u := (hArrPoset planes_u 2 (2 * M_grid) (hG1 t_u ht_u)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        ch_u hChNe_u hChR_u
      obtain ⟨hAct_vu, hPos_vu⟩ := hComb_u.2.2.2.1 v_u
      obtain ⟨hAct_v, hPos_v⟩ := hPos_spec v
      have hPos_vu' : (zhRefTetComb M_grid ℒ t_u).pos v_u =
          arrBary planes_u 2 (arrVertOf planes_u 2 ch_u v_u) := hPos_vu
      have hPos_v' : (zhRefTetComb M_grid ℒ t).pos v =
          arrBary planes_t 2 (arrVertOf planes_t 2 ch_t v) := hPos_v
      rw [hBaseDef, hPos_vu', hPos_v']
      rw [hPos_vu', hPos_v'] at hGlob_eq
      exact hBaryEq_of_sameGlobSign t_u ht_u t ht _ hAct_vu _ hAct_v hGlob_eq

  exact ⟨hG1, hG2, hG3, hG4, hG5, hG6⟩


theorem zh_ref_tets_carrier_bij_and_mesh : (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
    ∀ (M : ZHCombMan3)
      (T₀ : List (Fin M.n × Fin M.n × Fin M.n × Fin M.n))
      (C₀ : Set (Fin M.n → ℝ))
      (φ_star : Fin M.n → (Fin M.n → ℝ) → R3)
      (cells_vt : Fin M.n → (Fin M.n × Fin M.n × Fin M.n × Fin M.n) → List PolyCell3)
      (δ_mesh : ℝ),
      ZHClopenStarChartSpec M T₀ C₀ φ_star cells_vt →
      0 < δ_mesh →
      ZHRefLocalGlueSpec M T₀ φ_star cells_vt δ_mesh →
      let K_raw := zhRefBuildRaw M T₀ φ_star cells_vt δ_mesh
      K_raw.tets ≠ [] ∧
      (K_raw.tets.map tetFinset).Nodup ∧
      (∀ t ∈ K_raw.tets, (tetFinset t).card = 4) ∧
      (∀ v : Fin K_raw.n, ∃ t ∈ K_raw.tets, v ∈ tetFinset t) ∧
      Set.InjOn K_raw.baseMap K_raw.carrier ∧
      K_raw.baseMap '' K_raw.carrier = C₀ ∧
      (∀ t ∈ K_raw.tets, ∀ u ∈ tetFinset t, ∀ v ∈ tetFinset t,
        ‖K_raw.baseVert u - K_raw.baseVert v‖ < δ_mesh) :=
by
  classical
  intro hArrPoset M T₀ C₀ φ_star cells_vt δ_mesh hClopen hδ hGlue
  obtain ⟨hT₀_ne, hT₀_nodup_map, hT₀_mem_card, _, _, hC₀_eq, _⟩ := hClopen
  obtain ⟨hG1₀, hG2₀, hG3₀, hG4₀, hG5₀, _⟩ := hGlue

  
  let M_grid₀ : ℕ := zhRefGridM δ_mesh
  let ℒ₀ : List (Fin M.n → ℝ) := zhRefFuncList M.n M_grid₀ T₀ cells_vt
  let K_raw₀ : ZHLoopMan3 M.n := zhRefBuildRaw M T₀ φ_star cells_vt δ_mesh
  let planes_of₀ : (Fin M.n × Fin M.n × Fin M.n × Fin M.n) → List (R3 × ℝ) :=
    zhRefTetPlanes M_grid₀ ℒ₀
  let ch_of₀ : ∀ t, Finset (ArrSign (planes_of₀ t).length) :=
    zhRefTetChambers M_grid₀ ℒ₀
  let K_t₀ : (Fin M.n × Fin M.n × Fin M.n × Fin M.n) → CombMan3 :=
    zhRefTetComb M_grid₀ ℒ₀
  let Φ_of₀ : ∀ t, Fin (K_t₀ t).n → ArrSign (planes_of₀ t).length :=
    fun t => arrVertOf (planes_of₀ t) 2 (ch_of₀ t)
  let idxOf₀ : ∀ (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n), t ∈ T₀ →
      Fin (K_t₀ t).n → Fin K_raw₀.n :=
    fun t ht => zhRefVertIdx M_grid₀ ℒ₀ T₀ t ht

  have hM_pos₀ : 0 < M_grid₀ := by
    dsimp only [M_grid₀, zhRefGridM]; omega
  have h6_lt_M₀ : 6 / δ_mesh < (M_grid₀ : ℝ) := by
    have hceil : 6 / δ_mesh ≤ (Nat.ceil (6 / δ_mesh) : ℝ) := Nat.le_ceil (6 / δ_mesh)
    have hM_eq : (M_grid₀ : ℝ) = (Nat.ceil (6 / δ_mesh) : ℝ) + 1 := by
      dsimp only [M_grid₀, zhRefGridM]; push_cast; ring
    linarith
  have hGlobVertInj₀ : ∀ u₁ u₂ : Fin K_raw₀.n,
      zhRefGlobSign ℒ₀ (K_raw₀.baseVert u₁) = zhRefGlobSign ℒ₀ (K_raw₀.baseVert u₂) →
      u₁ = u₂ := by
    intro u₁ u₂ hEq
    apply (zhRefActiveGlobVerts M_grid₀ ℒ₀ T₀).equivFin.symm.injective
    apply Subtype.ext
    rw [hG5₀ u₁, hG5₀ u₂, hEq]
  have hIdx_surj₀ : ∀ u : Fin K_raw₀.n,
      ∃ (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n) (ht : t ∈ T₀) (v : Fin (K_t₀ t).n),
        idxOf₀ t ht v = u := by
    intro u
    let V_glob := zhRefActiveGlobVerts M_grid₀ ℒ₀ T₀
    let ω_sub := V_glob.equivFin.symm u
    rcases Finset.mem_biUnion.mp ω_sub.2 with ⟨t, ht_fin, h_img⟩
    have ht : t ∈ T₀ := List.mem_toFinset.mp ht_fin
    rcases Finset.mem_image.mp h_img with ⟨v, _, hv_eq⟩
    refine ⟨t, ht, v, ?_⟩
    dsimp only [idxOf₀, zhRefVertIdx]
    have hSub : (⟨zhRefGlobSign ℒ₀ (zhStdTetEmbed M.n t ((K_t₀ t).pos v)),
        Finset.mem_biUnion.mpr ⟨t, List.mem_toFinset.mpr ht,
          Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩⟩ : ↥V_glob) = ω_sub :=
      Subtype.ext hv_eq
    rw [hSub]
    exact V_glob.equivFin.apply_symm_apply u
  have hLocalComb₀ : ∀ t ∈ T₀,
      (∀ v : Fin (K_t₀ t).n, (K_t₀ t).pos v = arrBary (planes_of₀ t) 2 (Φ_of₀ t v)) ∧
      (K_t₀ t).tets ≠ [] ∧
      ((K_t₀ t).tets.map tetFinset).Nodup ∧
      (∀ v : Fin (K_t₀ t).n, ∃ q ∈ (K_t₀ t).tets, v ∈ tetFinset q) ∧
      (K_t₀ t).geomMap '' (K_t₀ t).carrier = stdTetSet3 ∧
      (∀ s : Finset (Fin (K_t₀ t).n),
        s ∈ (K_t₀ t).tets.map tetFinset ↔
          (s.card = 4 ∧ ∃ F ∈ arrFlags (planes_of₀ t) 2 (ch_of₀ t),
            s.image (Φ_of₀ t) = {F.1, F.2.1, F.2.2.1, F.2.2.2})) := by
    intro t ht
    obtain ⟨hChNe, hChProps, hChUnion⟩ := hG2₀ t ht
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hA21⟩ :=
      hArrPoset (planes_of₀ t) 2 (2 * M_grid₀) (hG1₀ t ht)
    obtain ⟨_, _, _, hC4, hC5, hC6, hC7, _, _, hC10, _, _, hC13, _⟩ :=
      hA21 (ch_of₀ t) hChNe (fun τ hτ => ⟨(hChProps τ hτ).1, (hChProps τ hτ).2.1⟩)
    exact ⟨fun v => (hC4 v).2, hC5, hC6, hC7, hC10.trans hChUnion, hC13⟩

  
  suffices hGen : ∀ (M_grid L_len : ℕ)
      (globSign : (Fin M.n → ℝ) → ArrSign L_len)
      (planes_of : (Fin M.n × Fin M.n × Fin M.n × Fin M.n) → List (R3 × ℝ))
      (ch_of : ∀ t, Finset (ArrSign (planes_of t).length))
      (K_t : (Fin M.n × Fin M.n × Fin M.n × Fin M.n) → CombMan3)
      (Φ_of : ∀ t, Fin (K_t t).n → ArrSign (planes_of t).length)
      (K_raw : ZHLoopMan3 M.n)
      (idxOf : ∀ (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n), t ∈ T₀ →
        Fin (K_t t).n → Fin K_raw.n),
      0 < M_grid →
      6 / δ_mesh < (M_grid : ℝ) →
      (∀ t ∈ T₀, HasCubeGridPlanes (planes_of t) 2 (2 * M_grid)) →
      (∀ t ∈ T₀,
        (ch_of t).Nonempty ∧
        (∀ τ ∈ ch_of t,
          τ ∈ arrRealizable (planes_of t) 2 ∧
          arrRank (planes_of t) τ = 3 ∧
          arrBary (planes_of t) 2 τ ∈ wtOpenTet3 ∧
          arrClosedFace (planes_of t) 2 τ ⊆ stdTetSet3) ∧
        (⋃ τ ∈ ch_of t, arrClosedFace (planes_of t) 2 τ) = stdTetSet3) →
      (∀ t ∈ T₀, ∀ u ∈ stdTetSet3, ∀ u' ∈ stdTetSet3,
        arrSignLe (arrPtSign (planes_of t) u) (arrPtSign (planes_of t) u') ↔
        arrSignLe (globSign (zhStdTetEmbed M.n t u)) (globSign (zhStdTetEmbed M.n t u'))) →
      (∀ (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n) (ht : t ∈ T₀),
        Function.Injective (idxOf t ht) ∧
        ∀ v : Fin (K_t t).n,
          K_raw.baseVert (idxOf t ht v) = zhStdTetEmbed M.n t ((K_t t).pos v)) →
      (∀ u₁ u₂ : Fin K_raw.n,
        globSign (K_raw.baseVert u₁) = globSign (K_raw.baseVert u₂) → u₁ = u₂) →
      K_raw.tets = T₀.attach.flatMap (fun ⟨t, ht⟩ =>
        (K_t t).tets.map (zhRefMapTet4 (idxOf t ht))) →
      (∀ u : Fin K_raw.n,
        ∃ (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n) (ht : t ∈ T₀) (v : Fin (K_t t).n),
          idxOf t ht v = u) →
      (∀ t ∈ T₀,
        (∀ v : Fin (K_t t).n, (K_t t).pos v = arrBary (planes_of t) 2 (Φ_of t v)) ∧
        (K_t t).tets ≠ [] ∧
        ((K_t t).tets.map tetFinset).Nodup ∧
        (∀ v : Fin (K_t t).n, ∃ q ∈ (K_t t).tets, v ∈ tetFinset q) ∧
        (K_t t).geomMap '' (K_t t).carrier = stdTetSet3 ∧
        (∀ s : Finset (Fin (K_t t).n),
          s ∈ (K_t t).tets.map tetFinset ↔
            (s.card = 4 ∧ ∃ F ∈ arrFlags (planes_of t) 2 (ch_of t),
              s.image (Φ_of t) = {F.1, F.2.1, F.2.2.1, F.2.2.2}))) →
      K_raw.tets ≠ [] ∧
      (K_raw.tets.map tetFinset).Nodup ∧
      (∀ t ∈ K_raw.tets, (tetFinset t).card = 4) ∧
      (∀ v : Fin K_raw.n, ∃ t ∈ K_raw.tets, v ∈ tetFinset t) ∧
      Set.InjOn K_raw.baseMap K_raw.carrier ∧
      K_raw.baseMap '' K_raw.carrier = C₀ ∧
      (∀ t ∈ K_raw.tets, ∀ u ∈ tetFinset t, ∀ v ∈ tetFinset t,
        ‖K_raw.baseVert u - K_raw.baseVert v‖ < δ_mesh) from
    hGen M_grid₀ ℒ₀.length (zhRefGlobSign ℒ₀) planes_of₀ ch_of₀ K_t₀ Φ_of₀ K_raw₀ idxOf₀
      hM_pos₀ h6_lt_M₀ hG1₀ hG2₀ hG3₀ hG4₀ hGlobVertInj₀ rfl hIdx_surj₀ hLocalComb₀

  intro M_grid L_len globSign planes_of ch_of K_t Φ_of K_raw idxOf
    hM_pos_nat h6_lt_M hG1 hG2 hG3 hG4 hGlobVertInj hK_tets hIdx_surj hLocalComb

  
  have hTetMap : ∀ {m k : ℕ} (f : Fin m → Fin k) (q : Fin m × Fin m × Fin m × Fin m),
      tetFinset (zhRefMapTet4 f q) = (tetFinset q).image f := by
    intro m k f q
    simp only [tetFinset, zhRefMapTet4, Finset.image_insert, Finset.image_singleton]

  have hMemTets : ∀ (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n) (ht : t ∈ T₀)
      (q : Fin (K_t t).n × Fin (K_t t).n × Fin (K_t t).n × Fin (K_t t).n),
      q ∈ (K_t t).tets →
      zhRefMapTet4 (idxOf t ht) q ∈ K_raw.tets := by
    intro t ht q hq
    rw [hK_tets]
    exact List.mem_flatMap.mpr ⟨⟨t, ht⟩, List.mem_attach _ _, List.mem_map.mpr ⟨q, hq, rfl⟩⟩

  have hUnpackTet : ∀ q' ∈ K_raw.tets,
      ∃ (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n) (ht : t ∈ T₀)
        (q : Fin (K_t t).n × Fin (K_t t).n × Fin (K_t t).n × Fin (K_t t).n),
        q ∈ (K_t t).tets ∧
        q' = zhRefMapTet4 (idxOf t ht) q := by
    intro q' hq'
    rw [hK_tets] at hq'
    rcases List.mem_flatMap.mp hq' with ⟨⟨t, ht⟩, _, hmem⟩
    rcases List.mem_map.mp hmem with ⟨q, hq, hEq⟩
    exact ⟨t, ht, q, hq, hEq.symm⟩

  have hSignRefl : ∀ {L : ℕ} (σ : ArrSign L), arrSignLe σ σ :=
    fun _ _ => Or.inl rfl
  have hSignTrans : ∀ {L : ℕ} {σ₁ σ₂ σ₃ : ArrSign L},
      arrSignLe σ₁ σ₂ → arrSignLe σ₂ σ₃ → arrSignLe σ₁ σ₃ := by
    intro L σ₁ σ₂ σ₃ h12 h23 i
    rcases h12 i with h | h1
    · rcases h23 i with h' | h2
      · exact Or.inl (h.trans h')
      · exact Or.inr (h.trans h2)
    · exact Or.inr h1
  have hSignAnti : ∀ {L : ℕ} {σ₁ σ₂ : ArrSign L},
      arrSignLe σ₁ σ₂ → arrSignLe σ₂ σ₁ → σ₁ = σ₂ := by
    intro L σ₁ σ₂ h12 h21
    funext i
    rcases h12 i with h | h1
    · exact h
    · rcases h21 i with h' | h2
      · exact h'.symm
      · exact h1.trans h2.symm

  have hR3_sum_apply : ∀ {α : Type} (s : Finset α) (f : α → R3) (r : Fin 3),
      (∑ v ∈ s, f v) r = ∑ v ∈ s, f v r := by
    intro α s f r
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]

  have hEmbed_apply : ∀ (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n) (u : R3) (j : Fin M.n),
      zhStdTetEmbed M.n t u j =
        (if j = t.1 then 1 - u 0 - u 1 - u 2 else 0) +
        (if j = t.2.1 then u 0 else 0) +
        (if j = t.2.2.1 then u 1 else 0) +
        (if j = t.2.2.2 then u 2 else 0) := by
    intro t u j
    simp [zhStdTetEmbed, zhTetBaryComb, Pi.single_apply]

  have hEmbed_aff : ∀ (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n) {m : ℕ}
      (w_loc : Fin m → ℝ) (g : Fin m → R3),
      (∑ v : Fin m, w_loc v = 1) →
      zhStdTetEmbed M.n t (∑ v : Fin m, w_loc v • g v) =
        ∑ v : Fin m, w_loc v • zhStdTetEmbed M.n t (g v) := by
    intro t m w_loc g hw_sum
    funext j
    rw [hEmbed_apply, Finset.sum_apply]
    have hr : ∀ r : Fin 3, (∑ v : Fin m, w_loc v • g v) r = ∑ v : Fin m, w_loc v * g v r := by
      intro r
      calc (∑ v : Fin m, w_loc v • g v) r
          = ∑ v ∈ (Finset.univ : Finset (Fin m)), (w_loc v • g v) r :=
            hR3_sum_apply Finset.univ (fun v => w_loc v • g v) r
        _ = ∑ v : Fin m, w_loc v * g v r :=
            Finset.sum_congr rfl fun v _ => by simp [PiLp.smul_apply]
    rw [hr 0, hr 1, hr 2, ← hw_sum]
    have hIte0 : (if j = t.1 then
        (∑ v : Fin m, w_loc v) - (∑ v : Fin m, w_loc v * g v 0) -
          (∑ v : Fin m, w_loc v * g v 1) - (∑ v : Fin m, w_loc v * g v 2) else 0) =
        ∑ v : Fin m, w_loc v * (if j = t.1 then 1 - g v 0 - g v 1 - g v 2 else 0) := by
      split_ifs
      · simp only [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun v _ => by ring
      · simp
    have hIte1 : ∀ (a : Fin M.n) (r : Fin 3),
        (if j = a then ∑ v : Fin m, w_loc v * g v r else 0) =
          ∑ v : Fin m, w_loc v * (if j = a then g v r else 0) := by
      intro a r; split_ifs <;> simp
    rw [hIte0, hIte1 t.2.1 0, hIte1 t.2.2.1 1, hIte1 t.2.2.2 2,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, hEmbed_apply]
    ring

  have hPullback : ∀ (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n) (ht : t ∈ T₀)
      (q : Fin (K_t t).n × Fin (K_t t).n × Fin (K_t t).n × Fin (K_t t).n)
      (w : Fin K_raw.n → ℝ),
      w ∈ simplexCarrier K_raw.n (tetFinset (zhRefMapTet4 (idxOf t ht) q)) →
      let w_loc : Fin (K_t t).n → ℝ := fun v => w (idxOf t ht v)
      w_loc ∈ simplexCarrier (K_t t).n (tetFinset q) ∧
      K_raw.baseMap w = zhStdTetEmbed M.n t ((K_t t).geomMap w_loc) := by
    intro t ht q w hw
    let idx := idxOf t ht
    let w_loc : Fin (K_t t).n → ℝ := fun v => w (idx v)
    obtain ⟨hInj, hBaseV⟩ := hG4 t ht
    have hw_loc_out : ∀ v : Fin (K_t t).n, v ∉ tetFinset q → w_loc v = 0 := by
      intro v hv
      apply hw.2.2 (idx v)
      rw [hTetMap]
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨v', hv', hEq⟩
      exact hv (hInj hEq ▸ hv')
    have hImgScalar : ∑ u ∈ (tetFinset q).image idx, w u = ∑ v ∈ tetFinset q, w (idx v) :=
      Finset.sum_image (fun x _ y _ hxy => hInj hxy)
    have hw_loc_sum : ∑ v : Fin (K_t t).n, w_loc v = 1 := by
      calc ∑ v : Fin (K_t t).n, w_loc v
          = ∑ v ∈ tetFinset q, w (idx v) :=
            (Finset.sum_subset (Finset.subset_univ _) (fun v _ hv => hw_loc_out v hv)).symm
        _ = ∑ u ∈ (tetFinset q).image idx, w u := hImgScalar.symm
        _ = ∑ u ∈ tetFinset (zhRefMapTet4 idx q), w u := by rw [hTetMap]
        _ = ∑ u : Fin K_raw.n, w u :=
            Finset.sum_subset (Finset.subset_univ _) (fun u _ hu => hw.2.2 u hu)
        _ = 1 := hw.2.1
    have hImgVec : ∑ u ∈ (tetFinset q).image idx, w u • K_raw.baseVert u =
        ∑ v ∈ tetFinset q, w_loc v • K_raw.baseVert (idx v) :=
      Finset.sum_image (fun x _ y _ hxy => hInj hxy)
    refine ⟨⟨fun v => hw.1 (idx v), hw_loc_sum, hw_loc_out⟩, ?_⟩
    calc K_raw.baseMap w
        = ∑ u : Fin K_raw.n, w u • K_raw.baseVert u := rfl
      _ = ∑ u ∈ tetFinset (zhRefMapTet4 idx q), w u • K_raw.baseVert u :=
          (Finset.sum_subset (Finset.subset_univ _)
            (fun u _ hu => by rw [hw.2.2 u hu, zero_smul])).symm
      _ = ∑ u ∈ (tetFinset q).image idx, w u • K_raw.baseVert u := by rw [hTetMap]
      _ = ∑ v ∈ tetFinset q, w_loc v • K_raw.baseVert (idx v) := hImgVec
      _ = ∑ v : Fin (K_t t).n, w_loc v • K_raw.baseVert (idx v) :=
          Finset.sum_subset (Finset.subset_univ _)
            (fun v _ hv => by rw [hw_loc_out v hv, zero_smul])
      _ = ∑ v : Fin (K_t t).n, w_loc v • zhStdTetEmbed M.n t ((K_t t).pos v) :=
          Finset.sum_congr rfl (fun v _ => by rw [hBaseV v])
      _ = zhStdTetEmbed M.n t ((K_t t).geomMap w_loc) :=
          (hEmbed_aff t w_loc (K_t t).pos hw_loc_sum).symm

  
  have hFlagChain : ∀ (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n) (ht : t ∈ T₀)
      (q : Fin (K_t t).n × Fin (K_t t).n × Fin (K_t t).n × Fin (K_t t).n),
      q ∈ (K_t t).tets →
      (tetFinset q).card = 4 ∧
      ∃ τ₃ ∈ ch_of t,
        (∃ v₃ ∈ tetFinset q, Φ_of t v₃ = τ₃) ∧
        (∀ v ∈ tetFinset q,
          Φ_of t v ∈ arrRealizable (planes_of t) 2 ∧
          arrSignLe (Φ_of t v) τ₃ ∧
          (K_t t).pos v ∈ arrRelInt (planes_of t) 2 (Φ_of t v) ∧
          (K_t t).pos v ∈ arrClosedFace (planes_of t) 2 τ₃) ∧
        (∀ v₁ ∈ tetFinset q, ∀ v₂ ∈ tetFinset q,
          arrSignLe (Φ_of t v₁) (Φ_of t v₂) ∨ arrSignLe (Φ_of t v₂) (Φ_of t v₁)) := by
    intro t ht q hq
    obtain ⟨_, hChProps, _⟩ := hG2 t ht
    obtain ⟨_, _, _, _, hA_cl_iff, _, _, _, _, hA_bary, _, _⟩ :=
      hArrPoset (planes_of t) 2 (2 * M_grid) (hG1 t ht)
    obtain ⟨hPosBary, _, _, _, _, hC13⟩ := hLocalComb t ht
    obtain ⟨hCard4, F, hF_mem, hImgF⟩ :=
      (hC13 (tetFinset q)).mp (List.mem_map.mpr ⟨q, hq, rfl⟩)
    dsimp only [arrFlags] at hF_mem
    obtain ⟨hF0_r, hF1_r, hF2_r, hF3_ch, _, _, _, _, h01, h12, h23⟩ :=
      (Finset.mem_filter.mp hF_mem).2
    have hF3_r : F.2.2.2 ∈ arrRealizable (planes_of t) 2 := (hChProps F.2.2.2 hF3_ch).1
    have h02 : arrSignLe F.1 F.2.2.1 := hSignTrans h01 h12
    have h03 : arrSignLe F.1 F.2.2.2 := hSignTrans h02 h23
    have h13 : arrSignLe F.2.1 F.2.2.2 := hSignTrans h12 h23
    have hv3_ex : ∃ v₃ ∈ tetFinset q, Φ_of t v₃ = F.2.2.2 := by
      have hmem : F.2.2.2 ∈ (tetFinset q).image (Φ_of t) := by rw [hImgF]; simp
      exact Finset.mem_image.mp hmem
    have hMem4 : ∀ v ∈ tetFinset q,
        Φ_of t v = F.1 ∨ Φ_of t v = F.2.1 ∨ Φ_of t v = F.2.2.1 ∨ Φ_of t v = F.2.2.2 := by
      intro v hv
      have hmem : Φ_of t v ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} :
          Finset (ArrSign (planes_of t).length)) := by
        rw [← hImgF]; exact Finset.mem_image_of_mem (Φ_of t) hv
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem
    refine ⟨hCard4, F.2.2.2, hF3_ch, hv3_ex, ?_, ?_⟩
    · intro v hv
      have hReal_Le : Φ_of t v ∈ arrRealizable (planes_of t) 2 ∧ arrSignLe (Φ_of t v) F.2.2.2 := by
        rcases hMem4 v hv with h | h | h | h <;> rw [h]
        · exact ⟨hF0_r, h03⟩
        · exact ⟨hF1_r, h13⟩
        · exact ⟨hF2_r, h23⟩
        · exact ⟨hF3_r, hSignRefl _⟩
      have hRelInt : (K_t t).pos v ∈ arrRelInt (planes_of t) 2 (Φ_of t v) := by
        rw [hPosBary v]; exact (hA_bary (Φ_of t v) hReal_Le.1).2.2.1
      have hClosed : (K_t t).pos v ∈ arrClosedFace (planes_of t) 2 F.2.2.2 := by
        rw [hA_cl_iff F.2.2.2 hF3_r ((K_t t).pos v) hRelInt.1, hRelInt.2]
        exact hReal_Le.2
      exact ⟨hReal_Le.1, hReal_Le.2, hRelInt, hClosed⟩
    · intro v₁ hv₁ v₂ hv₂
      rcases hMem4 v₁ hv₁ with h1 | h1 | h1 | h1 <;>
        rcases hMem4 v₂ hv₂ with h2 | h2 | h2 | h2 <;> rw [h1, h2]
      · exact Or.inl (hSignRefl _)
      · exact Or.inl h01
      · exact Or.inl h02
      · exact Or.inl h03
      · exact Or.inr h01
      · exact Or.inl (hSignRefl _)
      · exact Or.inl h12
      · exact Or.inl h13
      · exact Or.inr h02
      · exact Or.inr h12
      · exact Or.inl (hSignRefl _)
      · exact Or.inl h23
      · exact Or.inr h03
      · exact Or.inr h13
      · exact Or.inr h23
      · exact Or.inl (hSignRefl _)

  
  have hConj1 : K_raw.tets ≠ [] := by
    obtain ⟨t₀, ht₀⟩ := List.exists_mem_of_ne_nil T₀ hT₀_ne
    obtain ⟨q₀, hq₀⟩ := List.exists_mem_of_ne_nil _ (hLocalComb t₀ ht₀).2.1
    exact List.ne_nil_of_mem (hMemTets t₀ ht₀ q₀ hq₀)

  
  have hConj3 : ∀ q' ∈ K_raw.tets, (tetFinset q').card = 4 := by
    intro q' hq'
    obtain ⟨t, ht, q, hq, rfl⟩ := hUnpackTet q' hq'
    rw [hTetMap, Finset.card_image_of_injective _ (hG4 t ht).1]
    exact (hFlagChain t ht q hq).1

  
  have hConj4 : ∀ u : Fin K_raw.n, ∃ q' ∈ K_raw.tets, u ∈ tetFinset q' := by
    intro u
    obtain ⟨t, ht, v, hv_eq⟩ := hIdx_surj u
    obtain ⟨q, hq, hv_mem⟩ := (hLocalComb t ht).2.2.2.1 v
    refine ⟨zhRefMapTet4 (idxOf t ht) q, hMemTets t ht q hq, ?_⟩
    rw [hTetMap, ← hv_eq]
    exact Finset.mem_image_of_mem _ hv_mem

  
  have hConj2 : (K_raw.tets.map tetFinset).Nodup := by
    let suppTet : Finset (Fin K_raw.n) → Finset (Fin M.n) := fun s =>
      Finset.univ.filter (fun j : Fin M.n => ∃ u ∈ s, 0 < K_raw.baseVert u j)
    have hSuppEq : ∀ (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n) (ht : t ∈ T₀)
        (q : Fin (K_t t).n × Fin (K_t t).n × Fin (K_t t).n × Fin (K_t t).n),
        q ∈ (K_t t).tets →
        suppTet ((tetFinset q).image (idxOf t ht)) = zhTetFinset t := by
      intro t ht q hq
      ext j
      simp only [suppTet, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨u, hu, hpos⟩
        rcases Finset.mem_image.mp hu with ⟨v, _, rfl⟩
        rw [(hG4 t ht).2 v, hEmbed_apply] at hpos
        by_contra hj
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        rcases hj with ⟨hne0, hne1, hne2, hne3⟩
        simp only [hne0, hne1, hne2, hne3, ↓reduceIte, add_zero] at hpos
        exact lt_irrefl 0 hpos
      · intro hj
        obtain ⟨_, τ₃, hτ₃_ch, ⟨v₃, hv₃_mem, hv₃_eq⟩, _, _⟩ := hFlagChain t ht q hq
        let b₃ : R3 := (K_t t).pos v₃
        have hb₃_open : b₃ ∈ wtOpenTet3 := by
          dsimp only [b₃]
          rw [(hLocalComb t ht).1 v₃, hv₃_eq]
          exact ((hG2 t ht).2.1 τ₃ hτ₃_ch).2.2.1
        rcases hb₃_open with ⟨hb0, hb1, hb2, hbsum⟩
        refine ⟨idxOf t ht v₃, Finset.mem_image_of_mem (idxOf t ht) hv₃_mem, ?_⟩
        rw [(hG4 t ht).2 v₃, hEmbed_apply]
        change 0 < (if j = t.1 then 1 - b₃ 0 - b₃ 1 - b₃ 2 else 0) +
          (if j = t.2.1 then b₃ 0 else 0) +
          (if j = t.2.2.1 then b₃ 1 else 0) +
          (if j = t.2.2.2 then b₃ 2 else 0)
        have hterm0 : 0 ≤ (if j = t.1 then 1 - b₃ 0 - b₃ 1 - b₃ 2 else 0) := by
          split_ifs <;> linarith
        have hterm1 : 0 ≤ (if j = t.2.1 then b₃ 0 else 0) := by split_ifs <;> linarith
        have hterm2 : 0 ≤ (if j = t.2.2.1 then b₃ 1 else 0) := by split_ifs <;> linarith
        have hterm3 : 0 ≤ (if j = t.2.2.2 then b₃ 2 else 0) := by split_ifs <;> linarith
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl | rfl
        · have : (if t.1 = t.1 then 1 - b₃ 0 - b₃ 1 - b₃ 2 else 0) = 1 - b₃ 0 - b₃ 1 - b₃ 2 := by
            simp
          linarith
        · have : (if t.2.1 = t.2.1 then b₃ 0 else 0) = b₃ 0 := by simp
          linarith
        · have : (if t.2.2.1 = t.2.2.1 then b₃ 1 else 0) = b₃ 1 := by simp
          linarith
        · have : (if t.2.2.2 = t.2.2.2 then b₃ 2 else 0) = b₃ 2 := by simp
          linarith
    let f_sets : {t // t ∈ T₀} → List (Finset (Fin K_raw.n)) := fun x =>
      ((K_t x.1).tets.map tetFinset).map (Finset.image (idxOf x.1 x.2))
    have hMapEq : K_raw.tets.map tetFinset = T₀.attach.flatMap f_sets := by
      rw [hK_tets, List.map_flatMap]
      refine congrArg (List.flatMap · T₀.attach) (funext fun x => ?_)
      dsimp only [f_sets]
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun q _ => hTetMap (idxOf x.1 x.2) q
    rw [hMapEq]
    refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
    · rintro ⟨t, ht⟩ _
      exact ((hLocalComb t ht).2.2.1).map (Finset.image_injective (hG4 t ht).1)
    · have hT₀_nodup : T₀.Nodup := List.Nodup.of_map zhTetFinset hT₀_nodup_map
      have hAtt_nodup : List.Pairwise (· ≠ ·) T₀.attach := List.nodup_attach.mpr hT₀_nodup
      refine List.Pairwise.imp (fun {a b} hab => ?_) hAtt_nodup
      rcases a with ⟨t₁, ht₁⟩
      rcases b with ⟨t₂, ht₂⟩
      have ht_ne : t₁ ≠ t₂ := fun h => hab (Subtype.ext h)
      have hFin_ne : zhTetFinset t₁ ≠ zhTetFinset t₂ := fun hEq =>
        ht_ne (((List.nodup_map_iff_inj_on hT₀_nodup).mp hT₀_nodup_map) t₁ ht₁ t₂ ht₂ hEq)
      refine List.disjoint_left.mpr fun s hs₁ hs₂ => hFin_ne ?_
      rcases List.mem_map.mp hs₁ with ⟨_, hmem₁, rfl⟩
      rcases List.mem_map.mp hmem₁ with ⟨q₁, hq₁, rfl⟩
      rcases List.mem_map.mp hs₂ with ⟨_, hmem₂, hEq_s⟩
      rcases List.mem_map.mp hmem₂ with ⟨q₂, hq₂, rfl⟩
      rw [← hSuppEq t₁ ht₁ q₁ hq₁, ← hSuppEq t₂ ht₂ q₂ hq₂, hEq_s]

  
  have hTopSign : ∀ q' ∈ K_raw.tets, ∀ w ∈ simplexCarrier K_raw.n (tetFinset q'),
      ∃ u_max : Fin K_raw.n, 0 < w u_max ∧
        globSign (K_raw.baseMap w) = globSign (K_raw.baseVert u_max) := by
    intro q' hq' w hw
    obtain ⟨t, ht, q, hq, rfl⟩ := hUnpackTet q' hq'
    let idx := idxOf t ht
    obtain ⟨hw_loc, hBaseEq⟩ := hPullback t ht q w hw
    let w_loc : Fin (K_t t).n → ℝ := fun v => w (idx v)
    let S_loc : Finset (Fin (K_t t).n) := Finset.univ.filter (fun v => 0 < w_loc v)
    have hS_loc_sub : S_loc ⊆ tetFinset q := by
      intro v hv
      have hpos : 0 < w_loc v := (Finset.mem_filter.mp hv).2
      by_contra hnot
      linarith [hw_loc.2.2 v hnot]
    have hS_loc_ne : S_loc.Nonempty := by
      by_contra hEmpty
      rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
      have hall0 : ∀ v : Fin (K_t t).n, w_loc v = 0 := by
        intro v
        have hv_not : v ∉ S_loc := by rw [hEmpty]; simp
        have hle : w_loc v ≤ 0 := not_lt.mp fun hp => hv_not (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hp⟩)
        exact le_antisymm hle (hw_loc.1 v)
      have hsum0 : ∑ v : Fin (K_t t).n, w_loc v = 0 := Finset.sum_eq_zero fun v _ => hall0 v
      linarith [hw_loc.2.1]
    obtain ⟨_, _, _, _, hA_cl_iff, hA_sub_iff, hA_conv, hA_rk_lt, _⟩ :=
      hArrPoset (planes_of t) 2 (2 * M_grid) (hG1 t ht)
    obtain ⟨_, τ₃, hτ₃_ch, _, hVertProps, hChainCmp⟩ := hFlagChain t ht q hq
    obtain ⟨v_max, hv_max_mem, hv_max_rk⟩ :=
      Finset.exists_max_image S_loc (fun v => arrRank (planes_of t) (Φ_of t v)) hS_loc_ne
    have hv_max_tet : v_max ∈ tetFinset q := hS_loc_sub hv_max_mem
    have hv_max_pos : 0 < w_loc v_max := (Finset.mem_filter.mp hv_max_mem).2
    let τ_top := Φ_of t v_max
    obtain ⟨hτ_top_r, hτ_top_le3, hvmax_rel, _⟩ := hVertProps v_max hv_max_tet
    have hLe_top : ∀ v ∈ S_loc, arrSignLe (Φ_of t v) τ_top := by
      intro v hv
      rcases hChainCmp v (hS_loc_sub hv) v_max hv_max_tet with hle | hge
      · exact hle
      · by_cases hEq : τ_top = Φ_of t v
        · rw [← hEq]; exact hSignRefl _
        · exfalso
          have hlt_rk : arrRank (planes_of t) τ_top < arrRank (planes_of t) (Φ_of t v) :=
            hA_rk_lt τ_top hτ_top_r (Φ_of t v) (hVertProps v (hS_loc_sub hv)).1 ⟨hge, hEq⟩
          have hle_rk := hv_max_rk v hv
          dsimp only [τ_top] at hlt_rk
          omega
    have hPos_in_top : ∀ v ∈ S_loc, (K_t t).pos v ∈ arrClosedFace (planes_of t) 2 τ_top := by
      intro v hv
      have hrel := (hVertProps v (hS_loc_sub hv)).2.2.1
      rw [hA_cl_iff τ_top hτ_top_r ((K_t t).pos v) hrel.1, hrel.2]
      exact hLe_top v hv
    have hw_loc_zero_out : ∀ v : Fin (K_t t).n, v ∉ S_loc → w_loc v = 0 := by
      intro v hv
      have hle : w_loc v ≤ 0 := not_lt.mp fun hp => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hp⟩)
      exact le_antisymm hle (hw_loc.1 v)
    have hS_loc_sum1 : ∑ v ∈ S_loc, w_loc v = 1 := by
      calc ∑ v ∈ S_loc, w_loc v
          = ∑ v : Fin (K_t t).n, w_loc v :=
            Finset.sum_subset (Finset.subset_univ S_loc) (fun v _ hv => hw_loc_zero_out v hv)
        _ = 1 := hw_loc.2.1
    let y : R3 := (K_t t).geomMap w_loc
    have hy_sum : y = ∑ v ∈ S_loc, w_loc v • (K_t t).pos v := by
      dsimp only [y, CombMan3.geomMap]
      exact (Finset.sum_subset (Finset.subset_univ S_loc)
        (fun v _ hv => by rw [hw_loc_zero_out v hv, zero_smul])).symm
    have hy_cl : y ∈ arrClosedFace (planes_of t) 2 τ_top := by
      rw [hy_sum]
      exact (hA_conv τ_top hτ_top_r).2.2.1.sum_mem
        (fun v _ => hw_loc.1 v) hS_loc_sum1 hPos_in_top
    have hτ₃_r : τ₃ ∈ arrRealizable (planes_of t) 2 := ((hG2 t ht).2.1 τ₃ hτ₃_ch).1
    have hTopSubStd : arrClosedFace (planes_of t) 2 τ_top ⊆ stdTetSet3 :=
      Set.Subset.trans ((hA_sub_iff τ_top hτ_top_r τ₃ hτ₃_r).mpr hτ_top_le3)
        ((hG2 t ht).2.1 τ₃ hτ₃_ch).2.2.2
    have hy_std : y ∈ stdTetSet3 := hTopSubStd hy_cl
    have hvmax_std : (K_t t).pos v_max ∈ stdTetSet3 := hTopSubStd (hPos_in_top v_max hv_max_mem)
    have hy_sign : arrPtSign (planes_of t) y = τ_top := by
      funext i
      let pl := (planes_of t)[i.val]'i.isLt
      have hInner_y : inner ℝ pl.1 y =
          w_loc v_max * inner ℝ pl.1 ((K_t t).pos v_max) +
          ∑ v ∈ S_loc.erase v_max, w_loc v * inner ℝ pl.1 ((K_t t).pos v) := by
        rw [hy_sum, inner_sum]
        have hcongr : ∑ v ∈ S_loc, inner ℝ pl.1 (w_loc v • (K_t t).pos v) =
            ∑ v ∈ S_loc, w_loc v * inner ℝ pl.1 ((K_t t).pos v) :=
          Finset.sum_congr rfl fun v _ => inner_smul_right pl.1 ((K_t t).pos v) (w_loc v)
        rw [hcongr, ← Finset.add_sum_erase S_loc (fun v => w_loc v * inner ℝ pl.1 ((K_t t).pos v)) hv_max_mem]
      have hRhs_pl : pl.2 = w_loc v_max * pl.2 + ∑ v ∈ S_loc.erase v_max, w_loc v * pl.2 := by
        calc pl.2 = 1 * pl.2 := (one_mul pl.2).symm
          _ = (w_loc v_max + ∑ v ∈ S_loc.erase v_max, w_loc v) * pl.2 := by
              rw [Finset.add_sum_erase S_loc w_loc hv_max_mem, hS_loc_sum1]
          _ = w_loc v_max * pl.2 + ∑ v ∈ S_loc.erase v_max, w_loc v * pl.2 := by
              rw [add_mul, Finset.sum_mul]
      have hvmax_sign_i : arrPtSign (planes_of t) ((K_t t).pos v_max) i = τ_top i :=
        congrFun hvmax_rel.2 i
      have hFin3 : τ_top i = 0 ∨ τ_top i = 1 ∨ τ_top i = 2 := by
        generalize τ_top i = c; fin_cases c <;> simp
      rcases hFin3 with hti | hti | hti
      · have hvmax_lt : inner ℝ pl.1 ((K_t t).pos v_max) < pl.2 := by
          rw [hti] at hvmax_sign_i
          dsimp only [arrPtSign] at hvmax_sign_i
          split_ifs at hvmax_sign_i with hlt heq
          · exact hlt
          · exact absurd hvmax_sign_i (by decide)
          · exact absurd hvmax_sign_i (by decide)
        have hErase_le : ∑ v ∈ S_loc.erase v_max, w_loc v * inner ℝ pl.1 ((K_t t).pos v) ≤
            ∑ v ∈ S_loc.erase v_max, w_loc v * pl.2 := by
          refine Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left ?_ (hw_loc.1 v)
          exact ((hPos_in_top v (Finset.mem_of_mem_erase hv)).2 i).1 (by rw [hti]; decide)
        have hy_lt : inner ℝ pl.1 y < pl.2 := by
          have hstrict : w_loc v_max * inner ℝ pl.1 ((K_t t).pos v_max) < w_loc v_max * pl.2 :=
            mul_lt_mul_of_pos_left hvmax_lt hv_max_pos
          linarith [hInner_y, hRhs_pl]
        rw [hti]
        dsimp only [arrPtSign]
        change (if inner ℝ pl.1 y < pl.2 then 0 else if inner ℝ pl.1 y = pl.2 then 1 else 2) = 0
        simp [hy_lt]
      · have hy_le1 : inner ℝ pl.1 y ≤ pl.2 :=
          (hy_cl.2 i).1 (by rw [hti]; decide)
        have hy_le2 : pl.2 ≤ inner ℝ pl.1 y :=
          (hy_cl.2 i).2 (by rw [hti]; decide)
        have hy_eq : inner ℝ pl.1 y = pl.2 := le_antisymm hy_le1 hy_le2
        rw [hti]
        dsimp only [arrPtSign]
        change (if inner ℝ pl.1 y < pl.2 then 0 else if inner ℝ pl.1 y = pl.2 then 1 else 2) = 1
        simp [hy_eq]
      · have hvmax_gt : pl.2 < inner ℝ pl.1 ((K_t t).pos v_max) := by
          rw [hti] at hvmax_sign_i
          dsimp only [arrPtSign] at hvmax_sign_i
          split_ifs at hvmax_sign_i with hlt heq
          · exact absurd hvmax_sign_i (by decide)
          · exact absurd hvmax_sign_i (by decide)
          · exact lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
        have hErase_ge : ∑ v ∈ S_loc.erase v_max, w_loc v * pl.2 ≤
            ∑ v ∈ S_loc.erase v_max, w_loc v * inner ℝ pl.1 ((K_t t).pos v) := by
          refine Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left ?_ (hw_loc.1 v)
          exact ((hPos_in_top v (Finset.mem_of_mem_erase hv)).2 i).2 (by rw [hti]; decide)
        have hy_gt : pl.2 < inner ℝ pl.1 y := by
          have hstrict : w_loc v_max * pl.2 < w_loc v_max * inner ℝ pl.1 ((K_t t).pos v_max) :=
            mul_lt_mul_of_pos_left hvmax_gt hv_max_pos
          linarith [hInner_y, hRhs_pl]
        have hy_not_lt : ¬ inner ℝ pl.1 y < pl.2 := not_lt.mpr (le_of_lt hy_gt)
        have hy_ne : inner ℝ pl.1 y ≠ pl.2 := ne_of_gt hy_gt
        rw [hti]
        dsimp only [arrPtSign]
        change (if inner ℝ pl.1 y < pl.2 then 0 else if inner ℝ pl.1 y = pl.2 then 1 else 2) = 2
        simp [hy_not_lt, hy_ne]
    have hPtSignEq : arrPtSign (planes_of t) y = arrPtSign (planes_of t) ((K_t t).pos v_max) :=
      hy_sign.trans hvmax_rel.2.symm
    have hGlobLe1 : arrSignLe (globSign (zhStdTetEmbed M.n t y))
        (globSign (zhStdTetEmbed M.n t ((K_t t).pos v_max))) :=
      (hG3 t ht y hy_std ((K_t t).pos v_max) hvmax_std).mp (hPtSignEq ▸ hSignRefl _)
    have hGlobLe2 : arrSignLe (globSign (zhStdTetEmbed M.n t ((K_t t).pos v_max)))
        (globSign (zhStdTetEmbed M.n t y)) :=
      (hG3 t ht ((K_t t).pos v_max) hvmax_std y hy_std).mp (hPtSignEq.symm ▸ hSignRefl _)
    refine ⟨idx v_max, hv_max_pos, ?_⟩
    rw [hBaseEq, (hG4 t ht).2 v_max]
    exact hSignAnti hGlobLe1 hGlobLe2

  have hConj5 : Set.InjOn K_raw.baseMap K_raw.carrier := by
    let supp : (Fin K_raw.n → ℝ) → Finset (Fin K_raw.n) := fun w =>
      Finset.univ.filter (fun u => 0 < w u)
    have hPeel : ∀ (q'₁ q'₂ : Fin K_raw.n × Fin K_raw.n × Fin K_raw.n × Fin K_raw.n),
        q'₁ ∈ K_raw.tets → q'₂ ∈ K_raw.tets →
        ∀ k : ℕ, ∀ w₁ w₂ : Fin K_raw.n → ℝ,
          (supp w₁).card + (supp w₂).card = k →
          (∀ u, 0 ≤ w₁ u) → (∀ u, 0 ≤ w₂ u) →
          (∀ u, u ∉ tetFinset q'₁ → w₁ u = 0) →
          (∀ u, u ∉ tetFinset q'₂ → w₂ u = 0) →
          ∑ u, w₁ u = ∑ u, w₂ u →
          K_raw.baseMap w₁ = K_raw.baseMap w₂ →
          w₁ = w₂ := by
      intro q'₁ q'₂ hq'₁ hq'₂ k
      refine @Nat.strongRecOn
        (fun k => ∀ w₁ w₂ : Fin K_raw.n → ℝ,
          (supp w₁).card + (supp w₂).card = k →
          (∀ u, 0 ≤ w₁ u) → (∀ u, 0 ≤ w₂ u) →
          (∀ u, u ∉ tetFinset q'₁ → w₁ u = 0) →
          (∀ u, u ∉ tetFinset q'₂ → w₂ u = 0) →
          ∑ u, w₁ u = ∑ u, w₂ u →
          K_raw.baseMap w₁ = K_raw.baseMap w₂ →
          w₁ = w₂)
        k (fun k ih w₁ w₂ hk hw₁_nn hw₂_nn hw₁_out hw₂_out hSumEq hMapEq => ?_)
      by_cases hNe₁ : (supp w₁).Nonempty
      · obtain ⟨a₁, ha₁⟩ := hNe₁
        have ha₁_pos : 0 < w₁ a₁ := (Finset.mem_filter.mp ha₁).2
        let S : ℝ := ∑ u : Fin K_raw.n, w₁ u
        have hS_pos : 0 < S :=
          lt_of_lt_of_le ha₁_pos (Finset.single_le_sum (fun u _ => hw₁_nn u) (Finset.mem_univ a₁))
        have hS_ne : S ≠ 0 := ne_of_gt hS_pos
        have hSinv_pos : 0 < S⁻¹ := inv_pos.mpr hS_pos
        let w1_hat : Fin K_raw.n → ℝ := fun u => S⁻¹ * w₁ u
        let w2_hat : Fin K_raw.n → ℝ := fun u => S⁻¹ * w₂ u
        have hw1_hat : w1_hat ∈ simplexCarrier K_raw.n (tetFinset q'₁) :=
          ⟨fun u => mul_nonneg (le_of_lt hSinv_pos) (hw₁_nn u),
           by dsimp only [w1_hat]; rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hS_ne,
           fun u hu => by dsimp only [w1_hat]; rw [hw₁_out u hu, mul_zero]⟩
        have hw2_hat : w2_hat ∈ simplexCarrier K_raw.n (tetFinset q'₂) :=
          ⟨fun u => mul_nonneg (le_of_lt hSinv_pos) (hw₂_nn u),
           by dsimp only [w2_hat]; rw [← Finset.mul_sum, ← hSumEq]; exact inv_mul_cancel₀ hS_ne,
           fun u hu => by dsimp only [w2_hat]; rw [hw₂_out u hu, mul_zero]⟩
        have hBaseScale : ∀ (w : Fin K_raw.n → ℝ),
            K_raw.baseMap (fun u => S⁻¹ * w u) = S⁻¹ • K_raw.baseMap w := by
          intro w
          dsimp only [ZHLoopMan3.baseMap]
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun u _ => mul_smul S⁻¹ (w u) (K_raw.baseVert u)
        have hMapHatEq : K_raw.baseMap w1_hat = K_raw.baseMap w2_hat := by
          dsimp only [w1_hat, w2_hat]
          rw [hBaseScale w₁, hBaseScale w₂, hMapEq]
        obtain ⟨u₁, hu₁_hat, hSign₁⟩ := hTopSign q'₁ hq'₁ w1_hat hw1_hat
        obtain ⟨u₂, hu₂_hat, hSign₂⟩ := hTopSign q'₂ hq'₂ w2_hat hw2_hat
        have hGlobEq : globSign (K_raw.baseVert u₁) = globSign (K_raw.baseVert u₂) := by
          rw [← hSign₁, ← hSign₂, hMapHatEq]
        have hu₁₂ : u₁ = u₂ := hGlobVertInj u₁ u₂ hGlobEq
        subst hu₁₂
        have hw₁_pos : 0 < w₁ u₁ := by
          by_contra hnp
          have hz : w₁ u₁ = 0 := le_antisymm (not_lt.mp hnp) (hw₁_nn u₁)
          dsimp only [w1_hat] at hu₁_hat
          rw [hz, mul_zero] at hu₁_hat
          exact lt_irrefl 0 hu₁_hat
        have hw₂_pos : 0 < w₂ u₁ := by
          by_contra hnp
          have hz : w₂ u₁ = 0 := le_antisymm (not_lt.mp hnp) (hw₂_nn u₁)
          dsimp only [w2_hat] at hu₂_hat
          rw [hz, mul_zero] at hu₂_hat
          exact lt_irrefl 0 hu₂_hat
        have hu₁_tet₁ : u₁ ∈ tetFinset q'₁ := by
          by_contra hnot; linarith [hw₁_out u₁ hnot]
        have hu₁_tet₂ : u₁ ∈ tetFinset q'₂ := by
          by_contra hnot; linarith [hw₂_out u₁ hnot]
        let c : ℝ := min (w₁ u₁) (w₂ u₁)
        have hc_pos : 0 < c := lt_min hw₁_pos hw₂_pos
        let δ_c : Fin K_raw.n → ℝ := fun u => if u = u₁ then c else 0
        let w'₁ : Fin K_raw.n → ℝ := fun u => w₁ u - δ_c u
        let w'₂ : Fin K_raw.n → ℝ := fun u => w₂ u - δ_c u
        have hδ_nn : ∀ u, 0 ≤ δ_c u := by
          intro u; dsimp only [δ_c]; split_ifs
          · exact le_of_lt hc_pos
          · norm_num
        have hw'₁_nn : ∀ u, 0 ≤ w'₁ u := by
          intro u; dsimp only [w'₁, δ_c]; split_ifs with h
          · subst h; exact sub_nonneg.mpr (min_le_left _ _)
          · linarith [hw₁_nn u]
        have hw'₂_nn : ∀ u, 0 ≤ w'₂ u := by
          intro u; dsimp only [w'₂, δ_c]; split_ifs with h
          · subst h; exact sub_nonneg.mpr (min_le_right _ _)
          · linarith [hw₂_nn u]
        have hw'₁_out : ∀ u, u ∉ tetFinset q'₁ → w'₁ u = 0 := by
          intro u hu
          have hne : u ≠ u₁ := fun h => hu (h ▸ hu₁_tet₁)
          dsimp only [w'₁, δ_c]
          simp [hw₁_out u hu, hne]
        have hw'₂_out : ∀ u, u ∉ tetFinset q'₂ → w'₂ u = 0 := by
          intro u hu
          have hne : u ≠ u₁ := fun h => hu (h ▸ hu₁_tet₂)
          dsimp only [w'₂, δ_c]
          simp [hw₂_out u hu, hne]
        have hSumEq' : ∑ u, w'₁ u = ∑ u, w'₂ u := by
          dsimp only [w'₁, w'₂]
          rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hSumEq]
        have hMapEq' : K_raw.baseMap w'₁ = K_raw.baseMap w'₂ := by
          have hSubMap : ∀ w : Fin K_raw.n → ℝ,
              K_raw.baseMap (fun u => w u - δ_c u) =
                K_raw.baseMap w - ∑ u, δ_c u • K_raw.baseVert u := by
            intro w
            dsimp only [ZHLoopMan3.baseMap]
            simp only [sub_smul, Finset.sum_sub_distrib]
          dsimp only [w'₁, w'₂]
          rw [hSubMap w₁, hSubMap w₂, hMapEq]
        have hSub₁ : supp w'₁ ⊆ supp w₁ := by
          intro u hu
          have hp : 0 < w₁ u - δ_c u := (Finset.mem_filter.mp hu).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, lt_of_lt_of_le hp (sub_le_self _ (hδ_nn u))⟩
        have hSub₂ : supp w'₂ ⊆ supp w₂ := by
          intro u hu
          have hp : 0 < w₂ u - δ_c u := (Finset.mem_filter.mp hu).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, lt_of_lt_of_le hp (sub_le_self _ (hδ_nn u))⟩
        have hCardLt : (supp w'₁).card + (supp w'₂).card < k := by
          rcases le_total (w₁ u₁) (w₂ u₁) with hle | hge
          · have hu₁_not : u₁ ∉ supp w'₁ := by
              intro hmem
              have hp : 0 < w'₁ u₁ := (Finset.mem_filter.mp hmem).2
              dsimp only [w'₁, δ_c, c] at hp
              simp [min_eq_left hle] at hp
            have hu₁_in : u₁ ∈ supp w₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ u₁, hw₁_pos⟩
            have hlt₁ : (supp w'₁).card < (supp w₁).card :=
              Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                ⟨hSub₁, fun hEq => hu₁_not (hEq ▸ hu₁_in)⟩)
            have hle₂ : (supp w'₂).card ≤ (supp w₂).card := Finset.card_le_card hSub₂
            omega
          · have hu₁_not : u₁ ∉ supp w'₂ := by
              intro hmem
              have hp : 0 < w'₂ u₁ := (Finset.mem_filter.mp hmem).2
              dsimp only [w'₂, δ_c, c] at hp
              simp [min_eq_right hge] at hp
            have hu₁_in : u₁ ∈ supp w₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ u₁, hw₂_pos⟩
            have hlt₂ : (supp w'₂).card < (supp w₂).card :=
              Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                ⟨hSub₂, fun hEq => hu₁_not (hEq ▸ hu₁_in)⟩)
            have hle₁ : (supp w'₁).card ≤ (supp w₁).card := Finset.card_le_card hSub₁
            omega
        have hw'_eq : w'₁ = w'₂ :=
          ih _ hCardLt w'₁ w'₂ rfl hw'₁_nn hw'₂_nn hw'₁_out hw'₂_out hSumEq' hMapEq'
        funext u
        have hu_eq := congrFun hw'_eq u
        dsimp only [w'₁, w'₂] at hu_eq
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hNe₁
        have hw₁_zero : ∀ u, w₁ u = 0 := by
          intro u
          have hnot : u ∉ supp w₁ := by rw [hNe₁]; simp
          have hle : w₁ u ≤ 0 := not_lt.mp fun hp => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hp⟩)
          exact le_antisymm hle (hw₁_nn u)
        have hSum₂_zero : ∑ u, w₂ u = 0 := by
          rw [← hSumEq]
          exact Finset.sum_eq_zero fun u _ => hw₁_zero u
        have hw₂_zero : ∀ u, w₂ u = 0 := fun u =>
          (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hw₂_nn i)).mp hSum₂_zero u (Finset.mem_univ u)
        funext u
        rw [hw₁_zero u, hw₂_zero u]
    rintro w₁ ⟨q'₁, hq'₁, hw₁⟩ w₂ ⟨q'₂, hq'₂, hw₂⟩ hMapEq
    exact hPeel q'₁ q'₂ hq'₁ hq'₂ _ w₁ w₂ rfl
      hw₁.1 hw₂.1 hw₁.2.2 hw₂.2.2 (hw₁.2.1.trans hw₂.2.1.symm) hMapEq

  
  have hEmbedFwd : ∀ (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n) (u : R3),
      u ∈ stdTetSet3 → zhStdTetEmbed M.n t u ∈ zhSimplexCarrier M.n (zhTetFinset t) := by
    intro t u ⟨hu0, hu1, hu2, husum⟩
    refine ⟨?_, ?_, ?_⟩
    · intro j
      rw [hEmbed_apply]
      have h0 : 0 ≤ (if j = t.1 then 1 - u 0 - u 1 - u 2 else 0) := by split_ifs <;> linarith
      have h1 : 0 ≤ (if j = t.2.1 then u 0 else 0) := by split_ifs <;> linarith
      have h2 : 0 ≤ (if j = t.2.2.1 then u 1 else 0) := by split_ifs <;> linarith
      have h3 : 0 ≤ (if j = t.2.2.2 then u 2 else 0) := by split_ifs <;> linarith
      linarith
    · have hSumIte : ∀ (a : Fin M.n) (c : ℝ), ∑ j : Fin M.n, (if j = a then c else 0) = c := by
        intro a c; simp
      have hcongr : ∑ j : Fin M.n, zhStdTetEmbed M.n t u j =
          ∑ j : Fin M.n,
            ((if j = t.1 then 1 - u 0 - u 1 - u 2 else 0) +
             (if j = t.2.1 then u 0 else 0) +
             (if j = t.2.2.1 then u 1 else 0) +
             (if j = t.2.2.2 then u 2 else 0)) :=
        Finset.sum_congr rfl fun j _ => hEmbed_apply t u j
      rw [hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          hSumIte, hSumIte, hSumIte, hSumIte]
      ring
    · intro j hj
      rw [hEmbed_apply]
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      rcases hj with ⟨h0, h1, h2, h3⟩
      simp [h0, h1, h2, h3]

  have hEmbedBwd : ∀ (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n),
      (zhTetFinset t).card = 4 →
      ∀ z ∈ zhSimplexCarrier M.n (zhTetFinset t),
        ∃ u ∈ stdTetSet3, zhStdTetEmbed M.n t u = z := by
    intro t h4 z hz
    let s₃ : Finset (Fin M.n) := {t.2.2.2}
    let s₂ : Finset (Fin M.n) := insert t.2.2.1 s₃
    let s₁ : Finset (Fin M.n) := insert t.2.1 s₂
    let s₀ : Finset (Fin M.n) := insert t.1 s₁
    have hs₀_card : s₀.card = 4 := h4
    have hs₃_card : s₃.card = 1 := Finset.card_singleton _
    have hs₂_le : s₂.card ≤ 2 := by
      have hle : s₂.card ≤ s₃.card + 1 := Finset.card_insert_le t.2.2.1 s₃; omega
    have hs₁_le : s₁.card ≤ 3 := by
      have hle : s₁.card ≤ s₂.card + 1 := Finset.card_insert_le t.2.1 s₂; omega
    have ht0_not : t.1 ∉ s₁ := by
      intro hm
      have heq : s₀.card = s₁.card := congrArg Finset.card (Finset.insert_eq_of_mem hm)
      omega
    have hs₁_card : s₁.card = 3 := by
      have heq : s₀.card = s₁.card + 1 := Finset.card_insert_of_notMem ht0_not; omega
    have ht1_not : t.2.1 ∉ s₂ := by
      intro hm
      have heq : s₁.card = s₂.card := congrArg Finset.card (Finset.insert_eq_of_mem hm)
      omega
    have hs₂_card : s₂.card = 2 := by
      have heq : s₁.card = s₂.card + 1 := Finset.card_insert_of_notMem ht1_not; omega
    have ht2_not : t.2.2.1 ∉ s₃ := by
      intro hm
      have heq : s₂.card = s₃.card := congrArg Finset.card (Finset.insert_eq_of_mem hm)
      omega
    have h01 : t.1 ≠ t.2.1 := fun h => ht0_not (by simp [s₁, h])
    have h02 : t.1 ≠ t.2.2.1 := fun h => ht0_not (by simp [s₁, s₂, h])
    have h03 : t.1 ≠ t.2.2.2 := fun h => ht0_not (by simp [s₁, s₂, s₃, h])
    have h12 : t.2.1 ≠ t.2.2.1 := fun h => ht1_not (by simp [s₂, h])
    have h13 : t.2.1 ≠ t.2.2.2 := fun h => ht1_not (by simp [s₂, s₃, h])
    have h23 : t.2.2.1 ≠ t.2.2.2 := fun h => ht2_not (by simp [s₃, h])
    have hSum4 : z t.1 + z t.2.1 + z t.2.2.1 + z t.2.2.2 = 1 := by
      have hSubSum : ∑ j ∈ s₀, z j = 1 := by
        calc ∑ j ∈ s₀, z j
            = ∑ j : Fin M.n, z j :=
              Finset.sum_subset (Finset.subset_univ s₀) (fun j _ hj => hz.2.2 j hj)
          _ = 1 := hz.2.1
      dsimp only [s₀, s₁, s₂, s₃] at hSubSum ht0_not ht1_not ht2_not
      rw [Finset.sum_insert ht0_not, Finset.sum_insert ht1_not,
          Finset.sum_insert ht2_not, Finset.sum_singleton] at hSubSum
      linarith
    let u : R3 := BraidClosure.mkR3 (z t.2.1) (z t.2.2.1) (z t.2.2.2)
    have hu0 : u 0 = z t.2.1 := rfl
    have hu1 : u 1 = z t.2.2.1 := rfl
    have hu2 : u 2 = z t.2.2.2 := rfl
    have hu_std : u ∈ stdTetSet3 :=
      ⟨by rw [hu0]; exact hz.1 t.2.1,
       by rw [hu1]; exact hz.1 t.2.2.1,
       by rw [hu2]; exact hz.1 t.2.2.2,
       by rw [hu0, hu1, hu2]; linarith [hz.1 t.1]⟩
    refine ⟨u, hu_std, ?_⟩
    funext j
    rw [hEmbed_apply, hu0, hu1, hu2]
    have hrem : 1 - z t.2.1 - z t.2.2.1 - z t.2.2.2 = z t.1 := by linarith
    rw [hrem]
    by_cases hj0 : j = t.1
    · subst hj0; simp [h01, h02, h03]
    · by_cases hj1 : j = t.2.1
      · subst hj1; simp [h01.symm, h12, h13]
      · by_cases hj2 : j = t.2.2.1
        · subst hj2; simp [h02.symm, h12.symm, h23]
        · by_cases hj3 : j = t.2.2.2
          · subst hj3; simp [h03.symm, h13.symm, h23.symm]
          · have hj_not : j ∉ zhTetFinset t := by simp [zhTetFinset, hj0, hj1, hj2, hj3]
            simp [hj0, hj1, hj2, hj3, hz.2.2 j hj_not]

  have hConj6 : K_raw.baseMap '' K_raw.carrier = C₀ := by
    apply Set.Subset.antisymm
    · rintro _ ⟨w, ⟨q', hq', hw⟩, rfl⟩
      obtain ⟨t, ht, q, hq, rfl⟩ := hUnpackTet q' hq'
      obtain ⟨hw_loc, hBaseEq⟩ := hPullback t ht q w hw
      have hy_std : (K_t t).geomMap (fun v => w (idxOf t ht v)) ∈ stdTetSet3 := by
        rw [← (hLocalComb t ht).2.2.2.2.1]
        exact ⟨_, ⟨q, hq, hw_loc⟩, rfl⟩
      rw [hC₀_eq, hBaseEq]
      exact ⟨t, ht, hEmbedFwd t _ hy_std⟩
    · intro z hz
      rw [hC₀_eq] at hz
      rcases hz with ⟨t, ht, hz_tet⟩
      obtain ⟨u, hu_std, hu_eq⟩ := hEmbedBwd t (hT₀_mem_card t ht).2 z hz_tet
      rw [← (hLocalComb t ht).2.2.2.2.1] at hu_std
      rcases hu_std with ⟨w_loc, ⟨q, hq, hw_loc⟩, hw_loc_eq⟩
      let idx := idxOf t ht
      obtain ⟨hInj, _⟩ := hG4 t ht
      let w : Fin K_raw.n → ℝ := pushBary idx w_loc
      have hw_idx : ∀ v : Fin (K_t t).n, w (idx v) = w_loc v := by
        intro v
        dsimp only [w, pushBary]
        have hFilt : Finset.univ.filter (fun i => idx i = idx v) = {v} := by
          ext i
          dsimp only [idx]
          simp [hInj.eq_iff]
        rw [hFilt, Finset.sum_singleton]
      have hw_out : ∀ j : Fin K_raw.n, j ∉ tetFinset (zhRefMapTet4 idx q) → w j = 0 := by
        intro j hj
        rw [hTetMap] at hj
        dsimp only [w, pushBary]
        refine Finset.sum_eq_zero fun i hi => hw_loc.2.2 i fun hi_mem => ?_
        have hEq : idx i = j := (Finset.mem_filter.mp hi).2
        exact hj (hEq ▸ Finset.mem_image_of_mem idx hi_mem)
      have hImgScalar : ∑ j ∈ (tetFinset q).image idx, w j = ∑ v ∈ tetFinset q, w (idx v) :=
        Finset.sum_image (fun x _ y _ hxy => hInj hxy)
      have hw_sum : ∑ j : Fin K_raw.n, w j = 1 := by
        calc ∑ j : Fin K_raw.n, w j
            = ∑ j ∈ tetFinset (zhRefMapTet4 idx q), w j :=
              (Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => hw_out j hj)).symm
          _ = ∑ j ∈ (tetFinset q).image idx, w j := by rw [hTetMap]
          _ = ∑ v ∈ tetFinset q, w (idx v) := hImgScalar
          _ = ∑ v ∈ tetFinset q, w_loc v :=
              Finset.sum_congr rfl fun v _ => hw_idx v
          _ = ∑ v : Fin (K_t t).n, w_loc v :=
              Finset.sum_subset (Finset.subset_univ _) (fun v _ hv => hw_loc.2.2 v hv)
          _ = 1 := hw_loc.2.1
      have hw_mem : w ∈ simplexCarrier K_raw.n (tetFinset (zhRefMapTet4 idx q)) :=
        ⟨fun j => Finset.sum_nonneg fun i _ => hw_loc.1 i, hw_sum, hw_out⟩
      refine ⟨w, ⟨zhRefMapTet4 idx q, hMemTets t ht q hq, hw_mem⟩, ?_⟩
      obtain ⟨_, hBaseEq⟩ := hPullback t ht q w hw_mem
      have hFunEq : (fun v => w (idx v)) = w_loc := funext hw_idx
      rw [hBaseEq, hFunEq, hw_loc_eq, hu_eq]

  
  have hEmbedLip : ∀ (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n) (x y : R3),
      ‖zhStdTetEmbed M.n t x - zhStdTetEmbed M.n t y‖ ≤ 3 * ‖x - y‖ := by
    intro t x y
    let d : R3 := x - y
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) (norm_nonneg d))).mpr fun j => ?_
    rw [Real.norm_eq_abs]
    change |zhStdTetEmbed M.n t x j - zhStdTetEmbed M.n t y j| ≤ 3 * ‖d‖
    rw [hEmbed_apply, hEmbed_apply]
    let p₀ : ℝ := if j = t.1 then 1 else 0
    let p₁ : ℝ := if j = t.2.1 then 1 else 0
    let p₂ : ℝ := if j = t.2.2.1 then 1 else 0
    let p₃ : ℝ := if j = t.2.2.2 then 1 else 0
    have hIteMul : ∀ (a : Fin M.n) (val : ℝ),
        (if j = a then val else 0) = val * (if j = a then (1 : ℝ) else 0) := by
      intro a val; split_ifs <;> ring
    rw [hIteMul t.1 (1 - x 0 - x 1 - x 2), hIteMul t.2.1 (x 0),
        hIteMul t.2.2.1 (x 1), hIteMul t.2.2.2 (x 2),
        hIteMul t.1 (1 - y 0 - y 1 - y 2), hIteMul t.2.1 (y 0),
        hIteMul t.2.2.1 (y 1), hIteMul t.2.2.2 (y 2)]
    change |((1 - x 0 - x 1 - x 2) * p₀ + x 0 * p₁ + x 1 * p₂ + x 2 * p₃) -
        ((1 - y 0 - y 1 - y 2) * p₀ + y 0 * p₁ + y 1 * p₂ + y 2 * p₃)| ≤ 3 * ‖d‖
    have hDiffEq : ((1 - x 0 - x 1 - x 2) * p₀ + x 0 * p₁ + x 1 * p₂ + x 2 * p₃) -
        ((1 - y 0 - y 1 - y 2) * p₀ + y 0 * p₁ + y 1 * p₂ + y 2 * p₃) =
        (p₁ - p₀) * d 0 + (p₂ - p₀) * d 1 + (p₃ - p₀) * d 2 := by
      have hd0 : d 0 = x 0 - y 0 := rfl
      have hd1 : d 1 = x 1 - y 1 := rfl
      have hd2 : d 2 = x 2 - y 2 := rfl
      rw [hd0, hd1, hd2]; ring
    rw [hDiffEq]
    have hc1 : |p₁ - p₀| ≤ 1 := by dsimp [p₁, p₀]; split_ifs <;> norm_num
    have hc2 : |p₂ - p₀| ≤ 1 := by dsimp [p₂, p₀]; split_ifs <;> norm_num
    have hc3 : |p₃ - p₀| ≤ 1 := by dsimp [p₃, p₀]; split_ifs <;> norm_num
    have hd0_le : |d 0| ≤ ‖d‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le d 0
    have hd1_le : |d 1| ≤ ‖d‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le d 1
    have hd2_le : |d 2| ≤ ‖d‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le d 2
    have hm1 : |(p₁ - p₀) * d 0| ≤ ‖d‖ := by rw [abs_mul]; nlinarith [abs_nonneg (d 0)]
    have hm2 : |(p₂ - p₀) * d 1| ≤ ‖d‖ := by rw [abs_mul]; nlinarith [abs_nonneg (d 1)]
    have hm3 : |(p₃ - p₀) * d 2| ≤ ‖d‖ := by rw [abs_mul]; nlinarith [abs_nonneg (d 2)]
    have htri1 : |(p₁ - p₀) * d 0 + (p₂ - p₀) * d 1 + (p₃ - p₀) * d 2| ≤
        |(p₁ - p₀) * d 0 + (p₂ - p₀) * d 1| + |(p₃ - p₀) * d 2| := abs_add_le _ _
    have htri2 : |(p₁ - p₀) * d 0 + (p₂ - p₀) * d 1| ≤
        |(p₁ - p₀) * d 0| + |(p₂ - p₀) * d 1| := abs_add_le _ _
    linarith

  have hConj7 : ∀ q' ∈ K_raw.tets, ∀ u ∈ tetFinset q', ∀ v ∈ tetFinset q',
      ‖K_raw.baseVert u - K_raw.baseVert v‖ < δ_mesh := by
    intro q' hq' u hu v hv
    obtain ⟨t, ht, q, hq, rfl⟩ := hUnpackTet q' hq'
    rw [hTetMap] at hu hv
    rcases Finset.mem_image.mp hu with ⟨v₁, hv₁, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨v₂, hv₂, rfl⟩
    obtain ⟨_, τ₃, hτ₃_ch, _, hVertProps, _⟩ := hFlagChain t ht q hq
    have hτ₃_r : τ₃ ∈ arrRealizable (planes_of t) 2 := ((hG2 t ht).2.1 τ₃ hτ₃_ch).1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hA_mesh, _⟩ :=
      hArrPoset (planes_of t) 2 (2 * M_grid) (hG1 t ht)
    have hPosDist : ‖(K_t t).pos v₁ - (K_t t).pos v₂‖ <
        2 * ((2 : ℝ) / ((2 * M_grid : ℕ) : ℝ)) :=
      hA_mesh τ₃ hτ₃_r _ (hVertProps v₁ hv₁).2.2.2 _ (hVertProps v₂ hv₂).2.2.2
    have hM_pos : 0 < (M_grid : ℝ) := Nat.cast_pos.mpr hM_pos_nat
    have hM_ne : (M_grid : ℝ) ≠ 0 := ne_of_gt hM_pos
    have hRhsSimp : 2 * ((2 : ℝ) / ((2 * M_grid : ℕ) : ℝ)) = 2 / (M_grid : ℝ) := by
      push_cast
      field_simp [hM_ne]
    rw [hRhsSimp] at hPosDist
    have hBaseLe : ‖K_raw.baseVert (idxOf t ht v₁) - K_raw.baseVert (idxOf t ht v₂)‖ ≤
        3 * ‖(K_t t).pos v₁ - (K_t t).pos v₂‖ := by
      rw [(hG4 t ht).2 v₁, (hG4 t ht).2 v₂]
      exact hEmbedLip t _ _
    have hLt6 : ‖K_raw.baseVert (idxOf t ht v₁) - K_raw.baseVert (idxOf t ht v₂)‖ <
        6 / (M_grid : ℝ) := by
      have : 3 * ‖(K_t t).pos v₁ - (K_t t).pos v₂‖ < 6 / (M_grid : ℝ) := by
        calc 3 * ‖(K_t t).pos v₁ - (K_t t).pos v₂‖
            < 3 * (2 / (M_grid : ℝ)) := mul_lt_mul_of_pos_left hPosDist (by norm_num)
          _ = 6 / (M_grid : ℝ) := by ring
      exact lt_of_le_of_lt hBaseLe this
    have h6_lt_prod : 6 < δ_mesh * (M_grid : ℝ) := by
      have := (div_lt_iff₀ hδ).mp h6_lt_M
      linarith
    have hMeshLt : 6 / (M_grid : ℝ) < δ_mesh := (div_lt_iff₀ hM_pos).mpr h6_lt_prod
    exact lt_trans hLt6 hMeshLt

  exact ⟨hConj1, hConj2, hConj3, hConj4, hConj5, hConj6, hConj7⟩


theorem zh_ref_coherent_face_orientation : (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
    ∀ (M : ZHCombMan3)
      (T₀ : List (Fin M.n × Fin M.n × Fin M.n × Fin M.n))
      (C₀ : Set (Fin M.n → ℝ))
      (φ_star : Fin M.n → (Fin M.n → ℝ) → R3)
      (cells_vt : Fin M.n → (Fin M.n × Fin M.n × Fin M.n × Fin M.n) → List PolyCell3)
      (δ_mesh : ℝ),
      ZHClopenStarChartSpec M T₀ C₀ φ_star cells_vt →
      0 < δ_mesh →
      ZHRefLocalGlueSpec M T₀ φ_star cells_vt δ_mesh →
      let K_raw := zhRefBuildRaw M T₀ φ_star cells_vt δ_mesh
      (K_raw.tets.map tetFinset).Nodup →
      ∀ t₁ ∈ K_raw.tets, ∀ t₂ ∈ K_raw.tets, t₁ ≠ t₂ → ∀ a b c : Fin K_raw.n,
        ¬ (zhTetHasOrientedFace t₁ a b c = true ∧ zhTetHasOrientedFace t₂ a b c = true) :=
by
  
  have card4_distinct : ∀ {α : Type} [DecidableEq α] (x₀ x₁ x₂ x₃ : α),
      ({x₀, x₁, x₂, x₃} : Finset α).card = 4 →
      x₀ ≠ x₁ ∧ x₀ ≠ x₂ ∧ x₀ ≠ x₃ ∧ x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ := by
    intro α _ x₀ x₁ x₂ x₃ h4
    have hle : ∀ u v w : α, ({u, v, w} : Finset α).card ≤ 3 := fun _ _ _ => Finset.card_le_three
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro rfl; have hEq : ({x₀, x₀, x₂, x₃} : Finset α) = {x₀, x₂, x₃} := by ext; simp
      rw [hEq] at h4; have := hle x₀ x₂ x₃; omega
    · rintro rfl; have hEq : ({x₀, x₁, x₀, x₃} : Finset α) = {x₀, x₁, x₃} := by ext; simp; tauto
      rw [hEq] at h4; have := hle x₀ x₁ x₃; omega
    · rintro rfl; have hEq : ({x₀, x₁, x₂, x₀} : Finset α) = {x₀, x₁, x₂} := by ext; simp; tauto
      rw [hEq] at h4; have := hle x₀ x₁ x₂; omega
    · rintro rfl; have hEq : ({x₀, x₁, x₁, x₃} : Finset α) = {x₀, x₁, x₃} := by ext; simp
      rw [hEq] at h4; have := hle x₀ x₁ x₃; omega
    · rintro rfl; have hEq : ({x₀, x₁, x₂, x₁} : Finset α) = {x₀, x₁, x₂} := by ext; simp; tauto
      rw [hEq] at h4; have := hle x₀ x₁ x₂; omega
    · rintro rfl; have hEq : ({x₀, x₁, x₂, x₂} : Finset α) = {x₀, x₁, x₂} := by ext; simp
      rw [hEq] at h4; have := hle x₀ x₁ x₂; omega

  
  have hEmbed_ite : ∀ {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n) (u : R3) (j : Fin n),
      zhStdTetEmbed n t u j =
        (if j = t.1 then 1 - u 0 - u 1 - u 2 else 0) +
        (if j = t.2.1 then u 0 else 0) +
        (if j = t.2.2.1 then u 1 else 0) +
        (if j = t.2.2.2 then u 2 else 0) := by
    intro n t u j
    dsimp only [zhStdTetEmbed, zhTetBaryComb, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero]

  have hEmbed_slots : ∀ {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n),
      (zhTetFinset t).card = 4 → ∀ u : R3,
        zhStdTetEmbed n t u t.1 = 1 - u 0 - u 1 - u 2 ∧
        zhStdTetEmbed n t u t.2.1 = u 0 ∧
        zhStdTetEmbed n t u t.2.2.1 = u 1 ∧
        zhStdTetEmbed n t u t.2.2.2 = u 2 := by
    intro n t h4 u
    dsimp only [zhTetFinset] at h4
    obtain ⟨h01, h02, h03, h12, h13, h23⟩ := card4_distinct t.1 t.2.1 t.2.2.1 t.2.2.2 h4
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hEmbed_ite]; simp [h01, h02, h03]
    · rw [hEmbed_ite]; simp [Ne.symm h01, h12, h13]
    · rw [hEmbed_ite]; simp [Ne.symm h02, Ne.symm h12, h23]
    · rw [hEmbed_ite]; simp [Ne.symm h03, Ne.symm h13, Ne.symm h23]

  have hEmbed_out : ∀ {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n) (u : R3) (j : Fin n),
      j ∉ zhTetFinset t → zhStdTetEmbed n t u j = 0 := by
    intro n t u j hj
    simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    rw [hEmbed_ite]
    simp [hj.1, hj.2.1, hj.2.2.1, hj.2.2.2]

  have hEmbed_nonneg : ∀ {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n) (u : R3),
      u ∈ stdTetSet3 → ∀ j : Fin n, 0 ≤ zhStdTetEmbed n t u j := by
    intro n t u ⟨hu0, hu1, hu2, husum⟩ j
    rw [hEmbed_ite]
    have h0 : 0 ≤ (if j = t.1 then 1 - u 0 - u 1 - u 2 else 0) := by split_ifs <;> linarith
    have h1 : 0 ≤ (if j = t.2.1 then u 0 else 0) := by split_ifs <;> linarith
    have h2 : 0 ≤ (if j = t.2.2.1 then u 1 else 0) := by split_ifs <;> linarith
    have h3 : 0 ≤ (if j = t.2.2.2 then u 2 else 0) := by split_ifs <;> linarith
    linarith

  have hEmbed_sum : ∀ {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n) (u : R3),
      ∑ j : Fin n, zhStdTetEmbed n t u j = 1 := by
    intro n t u
    simp_rw [hEmbed_ite]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring

  have nodup_map_ne : ∀ {α β : Type} {f : α → β} {l : List α},
      (l.map f).Nodup → ∀ x ∈ l, ∀ y ∈ l, x ≠ y → f x ≠ f y := by
    intro α β f l hN x hx y hy hne hEq
    exact hne ((List.nodup_map_iff_inj_on (hN.of_map f)).mp hN x hx y hy hEq)

  
  have orientedFace_mapTet4_pullback :
      ∀ {m k : ℕ} (f : Fin m → Fin k) (q : Fin m × Fin m × Fin m × Fin m) (x y z : Fin k),
        zhTetHasOrientedFace (zhRefMapTet4 f q) x y z = true →
        ∃ va vb vc vd : Fin m,
          (f va = x ∧ f vb = y ∧ f vc = z) ∧
          ({va, vb, vc, vd} : Finset (Fin m)) = tetFinset q ∧
          ({x, y, z, f vd} : Finset (Fin k)) = tetFinset (zhRefMapTet4 f q) ∧
          ∀ P : Fin m → R3,
            det3Vec (P vb - P va) (P vc - P va) (P vd - P va) =
              -det3Vec (P q.2.1 - P q.1) (P q.2.2.1 - P q.1) (P q.2.2.2 - P q.1) := by
    rintro m k f ⟨u₀, u₁, u₂, u₃⟩ x y z hFace
    dsimp only [zhRefMapTet4, zhTetHasOrientedFace] at hFace
    simp only [Bool.or_eq_true, or_assoc] at hFace
    rcases hFace with hF | hF | hF | hF
    · simp only [zhEvenCycle3, decide_eq_true_eq] at hF
      rcases hF with ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ <;> subst x <;> subst y <;> subst z
      · refine ⟨u₁, u₂, u₃, u₀, ⟨rfl, rfl, rfl⟩, by ext; simp [tetFinset]; tauto,
          by ext; simp [tetFinset, zhRefMapTet4]; tauto,
          fun P => by unfold det3Vec; simp only [PiLp.sub_apply]; ring⟩
      · refine ⟨u₂, u₃, u₁, u₀, ⟨rfl, rfl, rfl⟩, by ext; simp [tetFinset]; tauto,
          by ext; simp [tetFinset, zhRefMapTet4]; tauto,
          fun P => by unfold det3Vec; simp only [PiLp.sub_apply]; ring⟩
      · refine ⟨u₃, u₁, u₂, u₀, ⟨rfl, rfl, rfl⟩, by ext; simp [tetFinset]; tauto,
          by ext; simp [tetFinset, zhRefMapTet4]; tauto,
          fun P => by unfold det3Vec; simp only [PiLp.sub_apply]; ring⟩
    · simp only [zhEvenCycle3, decide_eq_true_eq] at hF
      rcases hF with ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ <;> subst x <;> subst y <;> subst z
      · refine ⟨u₀, u₃, u₂, u₁, ⟨rfl, rfl, rfl⟩, by ext; simp [tetFinset]; tauto,
          by ext; simp [tetFinset, zhRefMapTet4]; tauto,
          fun P => by unfold det3Vec; simp only [PiLp.sub_apply]; ring⟩
      · refine ⟨u₃, u₂, u₀, u₁, ⟨rfl, rfl, rfl⟩, by ext; simp [tetFinset]; tauto,
          by ext; simp [tetFinset, zhRefMapTet4]; tauto,
          fun P => by unfold det3Vec; simp only [PiLp.sub_apply]; ring⟩
      · refine ⟨u₂, u₀, u₃, u₁, ⟨rfl, rfl, rfl⟩, by ext; simp [tetFinset]; tauto,
          by ext; simp [tetFinset, zhRefMapTet4]; tauto,
          fun P => by unfold det3Vec; simp only [PiLp.sub_apply]; ring⟩
    · simp only [zhEvenCycle3, decide_eq_true_eq] at hF
      rcases hF with ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ <;> subst x <;> subst y <;> subst z
      · refine ⟨u₀, u₁, u₃, u₂, ⟨rfl, rfl, rfl⟩, by ext; simp [tetFinset]; tauto,
          by ext; simp [tetFinset, zhRefMapTet4]; tauto,
          fun P => by unfold det3Vec; simp only [PiLp.sub_apply]; ring⟩
      · refine ⟨u₁, u₃, u₀, u₂, ⟨rfl, rfl, rfl⟩, by ext; simp [tetFinset]; tauto,
          by ext; simp [tetFinset, zhRefMapTet4]; tauto,
          fun P => by unfold det3Vec; simp only [PiLp.sub_apply]; ring⟩
      · refine ⟨u₃, u₀, u₁, u₂, ⟨rfl, rfl, rfl⟩, by ext; simp [tetFinset]; tauto,
          by ext; simp [tetFinset, zhRefMapTet4]; tauto,
          fun P => by unfold det3Vec; simp only [PiLp.sub_apply]; ring⟩
    · simp only [zhEvenCycle3, decide_eq_true_eq] at hF
      rcases hF with ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ <;> subst x <;> subst y <;> subst z
      · refine ⟨u₀, u₂, u₁, u₃, ⟨rfl, rfl, rfl⟩, by ext; simp [tetFinset]; tauto,
          by ext; simp [tetFinset, zhRefMapTet4]; tauto,
          fun P => by unfold det3Vec; simp only [PiLp.sub_apply]; ring⟩
      · refine ⟨u₂, u₁, u₀, u₃, ⟨rfl, rfl, rfl⟩, by ext; simp [tetFinset]; tauto,
          by ext; simp [tetFinset, zhRefMapTet4]; tauto,
          fun P => by unfold det3Vec; simp only [PiLp.sub_apply]; ring⟩
      · refine ⟨u₁, u₀, u₂, u₃, ⟨rfl, rfl, rfl⟩, by ext; simp [tetFinset]; tauto,
          by ext; simp [tetFinset, zhRefMapTet4]; tauto,
          fun P => by unfold det3Vec; simp only [PiLp.sub_apply]; ring⟩

  
  have intra_tet_contra :
      ∀ (K : CombMan3),
        Set.InjOn K.geomMap K.carrier →
        ∀ (q₁ q₂ : Fin K.n × Fin K.n × Fin K.n × Fin K.n)
          (va vb vc vd₁ vd₂ : Fin K.n),
          q₁ ∈ K.tets → q₂ ∈ K.tets →
          ({va, vb, vc, vd₁} : Finset (Fin K.n)) = tetFinset q₁ →
          ({va, vb, vc, vd₂} : Finset (Fin K.n)) = tetFinset q₂ →
          vd₂ ≠ vd₁ →
          det3Vec (K.pos vb - K.pos va) (K.pos vc - K.pos va) (K.pos vd₁ - K.pos va) < 0 →
          det3Vec (K.pos vb - K.pos va) (K.pos vc - K.pos va) (K.pos vd₂ - K.pos va) < 0 →
          False := by
    intro K hInj q₁ q₂ va vb vc vd₁ vd₂ hq₁ hq₂ htet₁ htet₂ hvd_ne hΔ₁ hΔ₂
    have hvd₂_va : vd₂ ≠ va := by
      rintro rfl
      have h0 : det3Vec (K.pos vb - K.pos vd₂) (K.pos vc - K.pos vd₂) (K.pos vd₂ - K.pos vd₂) = 0 := by
        unfold det3Vec; simp only [PiLp.sub_apply]; ring
      linarith
    have hvd₂_vb : vd₂ ≠ vb := by
      rintro rfl
      have h0 : det3Vec (K.pos vd₂ - K.pos va) (K.pos vc - K.pos va) (K.pos vd₂ - K.pos va) = 0 := by
        unfold det3Vec; simp only [PiLp.sub_apply]; ring
      linarith
    have hvd₂_vc : vd₂ ≠ vc := by
      rintro rfl
      have h0 : det3Vec (K.pos vb - K.pos va) (K.pos vd₂ - K.pos va) (K.pos vd₂ - K.pos va) = 0 := by
        unfold det3Vec; simp only [PiLp.sub_apply]; ring
      linarith
    let Pa : R3 := K.pos va
    let Pb : R3 := K.pos vb
    let Pc : R3 := K.pos vc
    let Pd₁ : R3 := K.pos vd₁
    let Pd₂ : R3 := K.pos vd₂
    let U : R3 := Pb - Pa
    let V : R3 := Pc - Pa
    let W₁ : R3 := Pd₁ - Pa
    let W₂ : R3 := Pd₂ - Pa
    let Δ₁ : ℝ := det3Vec U V W₁
    let Δ₂ : ℝ := det3Vec U V W₂
    have hCr0 : Δ₁ * W₂ 0 = det3Vec W₂ V W₁ * U 0 + det3Vec U W₂ W₁ * V 0 + Δ₂ * W₁ 0 := by
      dsimp only [Δ₁, Δ₂, det3Vec]; ring
    have hCr1 : Δ₁ * W₂ 1 = det3Vec W₂ V W₁ * U 1 + det3Vec U W₂ W₁ * V 1 + Δ₂ * W₁ 1 := by
      dsimp only [Δ₁, Δ₂, det3Vec]; ring
    have hCr2 : Δ₁ * W₂ 2 = det3Vec W₂ V W₁ * U 2 + det3Vec U W₂ W₁ * V 2 + Δ₂ * W₁ 2 := by
      dsimp only [Δ₁, Δ₂, det3Vec]; ring
    have hCramer : ∀ r : Fin 3,
        Δ₁ * W₂ r = det3Vec W₂ V W₁ * U r + det3Vec U W₂ W₁ * V r + Δ₂ * W₁ r := by
      intro r; fin_cases r; exact hCr0; exact hCr1; exact hCr2
    have hΔ₁_ne : Δ₁ ≠ 0 := ne_of_lt hΔ₁
    let β : ℝ := det3Vec W₂ V W₁ / Δ₁
    let γ : ℝ := det3Vec U W₂ W₁ / Δ₁
    let lam : ℝ := Δ₂ / Δ₁
    have hlam_pos : 0 < lam := div_pos_of_neg_of_neg hΔ₂ hΔ₁
    have hW₂_comb : ∀ r : Fin 3, W₂ r = β * U r + γ * V r + lam * W₁ r := by
      intro r
      calc W₂ r = (Δ₁ * W₂ r) / Δ₁ := (mul_div_cancel_left₀ (W₂ r) hΔ₁_ne).symm
        _ = (det3Vec W₂ V W₁ * U r + det3Vec U W₂ W₁ * V r + Δ₂ * W₁ r) / Δ₁ := by
            rw [hCramer r]
        _ = β * U r + γ * V r + lam * W₁ r := by dsimp only [β, γ, lam]; ring
    let bary4 (c₀ c₁ c₂ c₃ : ℝ) (u₀ u₁ u₂ u₃ : Fin K.n) : Fin K.n → ℝ :=
      fun i =>
        (if i = u₀ then c₀ else 0) +
        (if i = u₁ then c₁ else 0) +
        (if i = u₂ then c₂ else 0) +
        (if i = u₃ then c₃ else 0)
    have hbary4_mem : ∀ (c₀ c₁ c₂ c₃ : ℝ) (u₀ u₁ u₂ u₃ : Fin K.n)
        (q : Fin K.n × Fin K.n × Fin K.n × Fin K.n),
        0 ≤ c₀ → 0 ≤ c₁ → 0 ≤ c₂ → 0 ≤ c₃ →
        c₀ + c₁ + c₂ + c₃ = 1 →
        q ∈ K.tets →
        ({u₀, u₁, u₂, u₃} : Finset (Fin K.n)) = tetFinset q →
        bary4 c₀ c₁ c₂ c₃ u₀ u₁ u₂ u₃ ∈ K.carrier := by
      intro c₀ c₁ c₂ c₃ u₀ u₁ u₂ u₃ q hc₀ hc₁ hc₂ hc₃ hsum hq htet
      refine ⟨q, hq, ?_, ?_, ?_⟩
      · intro i
        dsimp only [bary4]
        have i0 : 0 ≤ (if i = u₀ then c₀ else 0) := by split_ifs <;> linarith
        have i1 : 0 ≤ (if i = u₁ then c₁ else 0) := by split_ifs <;> linarith
        have i2 : 0 ≤ (if i = u₂ then c₂ else 0) := by split_ifs <;> linarith
        have i3 : 0 ≤ (if i = u₃ then c₃ else 0) := by split_ifs <;> linarith
        linarith
      · simp only [bary4, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact hsum
      · intro i hi
        rw [← htet] at hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        dsimp only [bary4]
        simp [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2]
    have hbary4_geom : ∀ (c₀ c₁ c₂ c₃ : ℝ) (u₀ u₁ u₂ u₃ : Fin K.n),
        K.geomMap (bary4 c₀ c₁ c₂ c₃ u₀ u₁ u₂ u₃) =
          c₀ • K.pos u₀ + c₁ • K.pos u₁ + c₂ • K.pos u₂ + c₃ • K.pos u₃ := by
      intro c₀ c₁ c₂ c₃ u₀ u₁ u₂ u₃
      unfold CombMan3.geomMap
      simp only [bary4, add_smul, ite_smul, zero_smul, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    let M_bd : ℝ := 1 + |β| + |γ| + lam
    have hM_gt1 : 1 < M_bd := by
      dsimp only [M_bd]; linarith [abs_nonneg β, abs_nonneg γ, hlam_pos]
    have h6M_pos : 0 < 6 * M_bd := by linarith
    let ε : ℝ := 1 / (6 * M_bd)
    have hε_pos : 0 < ε := div_pos one_pos h6M_pos
    have h6εM : 6 * M_bd * ε = 1 := mul_one_div_cancel (ne_of_gt h6M_pos)
    have hεM : ε * M_bd = 1 / 6 := by linarith
    have hε_lt : ε < 1 / 6 := by
      have hlt : ε * 1 < ε * M_bd := mul_lt_mul_of_pos_left hM_gt1 hε_pos
      linarith
    let c₁₀ : ℝ := (1 - ε) / 3 + ε * (1 - β - γ - lam)
    let c₁₁ : ℝ := (1 - ε) / 3 + ε * β
    let c₁₂ : ℝ := (1 - ε) / 3 + ε * γ
    let c₁₃ : ℝ := ε * lam
    have hc₁₀ : 0 ≤ c₁₀ := by
      have hnn : 0 ≤ ε * (M_bd + (1 - β - γ - lam)) :=
        mul_nonneg (le_of_lt hε_pos)
          (by dsimp only [M_bd]; linarith [le_abs_self β, le_abs_self γ])
      dsimp only [c₁₀]; linarith
    have hc₁₁ : 0 ≤ c₁₁ := by
      have hnn : 0 ≤ ε * (M_bd + β) :=
        mul_nonneg (le_of_lt hε_pos)
          (by dsimp only [M_bd]; linarith [neg_abs_le β, abs_nonneg γ, hlam_pos])
      dsimp only [c₁₁]; linarith
    have hc₁₂ : 0 ≤ c₁₂ := by
      have hnn : 0 ≤ ε * (M_bd + γ) :=
        mul_nonneg (le_of_lt hε_pos)
          (by dsimp only [M_bd]; linarith [abs_nonneg β, neg_abs_le γ, hlam_pos])
      dsimp only [c₁₂]; linarith
    have hc₁₃ : 0 ≤ c₁₃ := mul_nonneg (le_of_lt hε_pos) (le_of_lt hlam_pos)
    let w₁ := bary4 c₁₀ c₁₁ c₁₂ c₁₃ va vb vc vd₁
    let w₂ := bary4 ((1 - ε) / 3) ((1 - ε) / 3) ((1 - ε) / 3) ε va vb vc vd₂
    have hw₁_mem : w₁ ∈ K.carrier :=
      hbary4_mem c₁₀ c₁₁ c₁₂ c₁₃ va vb vc vd₁ q₁ hc₁₀ hc₁₁ hc₁₂ hc₁₃
        (by dsimp only [c₁₀, c₁₁, c₁₂, c₁₃]; ring) hq₁ htet₁
    have hc₂ : 0 ≤ (1 - ε) / 3 := by linarith
    have hw₂_mem : w₂ ∈ K.carrier :=
      hbary4_mem ((1 - ε) / 3) ((1 - ε) / 3) ((1 - ε) / 3) ε va vb vc vd₂ q₂
        hc₂ hc₂ hc₂ (le_of_lt hε_pos) (by ring) hq₂ htet₂
    have hGeomEq : K.geomMap w₁ = K.geomMap w₂ := by
      dsimp only [w₁, w₂]
      rw [hbary4_geom, hbary4_geom]
      ext r
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hW := hW₂_comb r
      dsimp only [Pa, Pb, Pc, Pd₁, Pd₂, U, V, W₁, W₂] at hW
      simp only [PiLp.sub_apply] at hW
      dsimp only [c₁₀, c₁₁, c₁₂, c₁₃]
      linear_combination -ε * hW
    have hw_eq : w₁ = w₂ := hInj hw₁_mem hw₂_mem hGeomEq
    have hval := congrFun hw_eq vd₂
    dsimp only [w₁, w₂, bary4] at hval
    simp only [hvd₂_va, hvd₂_vb, hvd₂_vc, hvd_ne, ↓reduceIte] at hval
    linarith

  
  have three_subset_evenCycle_dichotomy :
      ∀ {n : ℕ} (u v w x₀ x₁ x₂ : Fin n),
        x₀ ≠ x₁ → x₀ ≠ x₂ → x₁ ≠ x₂ →
        x₀ ∈ ({u, v, w} : Finset (Fin n)) →
        x₁ ∈ ({u, v, w} : Finset (Fin n)) →
        x₂ ∈ ({u, v, w} : Finset (Fin n)) →
        zhEvenCycle3 u v w x₀ x₁ x₂ = true ∨ zhEvenCycle3 u v w x₀ x₂ x₁ = true := by
    intro n u v w x₀ x₁ x₂ h01 h02 h12 hx₀ hx₁ hx₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx₀ hx₁ hx₂
    simp only [zhEvenCycle3, decide_eq_true_eq]
    rcases hx₀ with rfl | rfl | rfl <;>
      rcases hx₁ with rfl | rfl | rfl <;>
      rcases hx₂ with rfl | rfl | rfl <;>
      tauto

  have tet_three_subset_orient_dichotomy :
      ∀ {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n),
        (zhTetFinset t).card = 4 →
        ∀ (m₀ m₁ m₂ : Fin n),
          m₀ ≠ m₁ → m₀ ≠ m₂ → m₁ ≠ m₂ →
          ({m₀, m₁, m₂} : Finset (Fin n)) ⊆ zhTetFinset t →
          zhTetHasOrientedFace t m₀ m₁ m₂ = true ∨ zhTetHasOrientedFace t m₀ m₂ m₁ = true := by
    intro n t h4 m₀ m₁ m₂ h01 h02 h12 hSub
    have hNotSub : ¬ (zhTetFinset t ⊆ ({m₀, m₁, m₂} : Finset (Fin n))) := by
      intro hS
      have hc1 := Finset.card_le_card hS
      have hc2 : ({m₀, m₁, m₂} : Finset (Fin n)).card ≤ 3 := Finset.card_le_three
      omega
    obtain ⟨d, hd_sdiff⟩ := Finset.sdiff_nonempty.mpr hNotSub
    rw [Finset.mem_sdiff] at hd_sdiff
    obtain ⟨hd_in, hd_not⟩ := hd_sdiff
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd_not
    have hm₀_in : m₀ ∈ zhTetFinset t := hSub (by simp)
    have hm₁_in : m₁ ∈ zhTetFinset t := hSub (by simp)
    have hm₂_in : m₂ ∈ zhTetFinset t := hSub (by simp)
    simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton]
      at hd_in hm₀_in hm₁_in hm₂_in
    unfold zhTetHasOrientedFace
    simp only [Bool.or_eq_true]
    rcases hd_in with rfl | rfl | rfl | rfl
    · have hm₀' : m₀ ∈ ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin n)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hm₀_in with h | h | h | h
        · exact absurd h.symm hd_not.1
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      have hm₁' : m₁ ∈ ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin n)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hm₁_in with h | h | h | h
        · exact absurd h.symm hd_not.2.1
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      have hm₂' : m₂ ∈ ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin n)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hm₂_in with h | h | h | h
        · exact absurd h.symm hd_not.2.2
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      rcases three_subset_evenCycle_dichotomy t.2.1 t.2.2.1 t.2.2.2 m₀ m₁ m₂
          h01 h02 h12 hm₀' hm₁' hm₂' with h | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
      · exact Or.inr (Or.inl (Or.inl (Or.inl h)))
    · have hm₀' : m₀ ∈ ({t.1, t.2.2.2, t.2.2.1} : Finset (Fin n)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hm₀_in with h | h | h | h
        · exact Or.inl h
        · exact absurd h.symm hd_not.1
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)
      have hm₁' : m₁ ∈ ({t.1, t.2.2.2, t.2.2.1} : Finset (Fin n)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hm₁_in with h | h | h | h
        · exact Or.inl h
        · exact absurd h.symm hd_not.2.1
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)
      have hm₂' : m₂ ∈ ({t.1, t.2.2.2, t.2.2.1} : Finset (Fin n)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hm₂_in with h | h | h | h
        · exact Or.inl h
        · exact absurd h.symm hd_not.2.2
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)
      rcases three_subset_evenCycle_dichotomy t.1 t.2.2.2 t.2.2.1 m₀ m₁ m₂
          h01 h02 h12 hm₀' hm₁' hm₂' with h | h
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inr (Or.inl (Or.inl (Or.inr h)))
    · have hm₀' : m₀ ∈ ({t.1, t.2.1, t.2.2.2} : Finset (Fin n)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hm₀_in with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact absurd h.symm hd_not.1
        · exact Or.inr (Or.inr h)
      have hm₁' : m₁ ∈ ({t.1, t.2.1, t.2.2.2} : Finset (Fin n)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hm₁_in with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact absurd h.symm hd_not.2.1
        · exact Or.inr (Or.inr h)
      have hm₂' : m₂ ∈ ({t.1, t.2.1, t.2.2.2} : Finset (Fin n)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hm₂_in with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact absurd h.symm hd_not.2.2
        · exact Or.inr (Or.inr h)
      rcases three_subset_evenCycle_dichotomy t.1 t.2.1 t.2.2.2 m₀ m₁ m₂
          h01 h02 h12 hm₀' hm₁' hm₂' with h | h
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inr (Or.inl (Or.inr h))
    · have hm₀' : m₀ ∈ ({t.1, t.2.2.1, t.2.1} : Finset (Fin n)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hm₀_in with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)
        · exact absurd h.symm hd_not.1
      have hm₁' : m₁ ∈ ({t.1, t.2.2.1, t.2.1} : Finset (Fin n)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hm₁_in with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)
        · exact absurd h.symm hd_not.2.1
      have hm₂' : m₂ ∈ ({t.1, t.2.2.1, t.2.1} : Finset (Fin n)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hm₂_in with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)
        · exact absurd h.symm hd_not.2.2
      rcases three_subset_evenCycle_dichotomy t.1 t.2.2.1 t.2.1 m₀ m₁ m₂
          h01 h02 h12 hm₀' hm₁' hm₂' with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)

  have det3_pullback_of_orientedFace :
      ∀ {n : ℕ} (t : Fin n × Fin n × Fin n × Fin n),
        (zhTetFinset t).card = 4 →
        ∀ (x₀ x₁ x₂ : Fin n),
          zhTetHasOrientedFace t x₀ x₁ x₂ = true →
          ∀ (p_a p_b p_c p_d : R3),
            p_d ∈ stdTetSet3 →
            let z_a := zhStdTetEmbed n t p_a
            let z_b := zhStdTetEmbed n t p_b
            let z_c := zhStdTetEmbed n t p_c
            let z_d := zhStdTetEmbed n t p_d
            (∀ j : Fin n, j ∉ ({x₀, x₁, x₂} : Finset (Fin n)) →
              z_a j = 0 ∧ z_b j = 0 ∧ z_c j = 0) →
            ∃ x₃ : Fin n,
              0 ≤ z_d x₃ ∧
              det3Vec (p_b - p_a) (p_c - p_a) (p_d - p_a) =
                -z_d x₃ * ((z_b x₁ - z_a x₁) * (z_c x₂ - z_a x₂) -
                           (z_b x₂ - z_a x₂) * (z_c x₁ - z_a x₁)) := by
    rintro n ⟨u₀, u₁, u₂, u₃⟩ h4 x₀ x₁ x₂ hFace p_a p_b p_c p_d hp_d z_a z_b z_c z_d hZero
    have h4' : ({u₀, u₁, u₂, u₃} : Finset (Fin n)).card = 4 := h4
    obtain ⟨h01, h02, h03, h12, h13, h23⟩ := card4_distinct u₀ u₁ u₂ u₃ h4'
    obtain ⟨ha0, ha1, ha2, ha3⟩ := hEmbed_slots (u₀, u₁, u₂, u₃) h4 p_a
    obtain ⟨hb0, hb1, hb2, hb3⟩ := hEmbed_slots (u₀, u₁, u₂, u₃) h4 p_b
    obtain ⟨hc0, hc1, hc2, hc3⟩ := hEmbed_slots (u₀, u₁, u₂, u₃) h4 p_c
    obtain ⟨hd0, hd1, hd2, hd3⟩ := hEmbed_slots (u₀, u₁, u₂, u₃) h4 p_d
    have hd_nn : ∀ j : Fin n, 0 ≤ z_d j := hEmbed_nonneg (u₀, u₁, u₂, u₃) p_d hp_d
    dsimp only at ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3 hc0 hc1 hc2 hc3 hd0 hd1 hd2 hd3
    dsimp only [zhTetHasOrientedFace] at hFace
    simp only [Bool.or_eq_true, or_assoc] at hFace
    rcases hFace with hF | hF | hF | hF
    · simp only [zhEvenCycle3, decide_eq_true_eq] at hF
      rcases hF with ⟨hx₀, hx₁, hx₂⟩ | ⟨hx₀, hx₁, hx₂⟩ | ⟨hx₀, hx₁, hx₂⟩ <;>
        subst x₀ <;> subst x₁ <;> subst x₂
      · refine ⟨u₀, hd_nn u₀, ?_⟩
        obtain ⟨hz_a, hz_b, hz_c⟩ := hZero u₀ (by simp [h01, h02, h03])
        dsimp only [z_a, z_b, z_c, z_d] at hz_a hz_b hz_c ⊢
        rw [ha0] at hz_a; rw [hb0] at hz_b; rw [hc0] at hz_c
        have hpa : p_a 0 = 1 - p_a 1 - p_a 2 := by linarith
        have hpb : p_b 0 = 1 - p_b 1 - p_b 2 := by linarith
        have hpc : p_c 0 = 1 - p_c 1 - p_c 2 := by linarith
        rw [hd0, hb2, ha2, hc3, ha3, hb3, hc2]
        unfold det3Vec; simp only [PiLp.sub_apply, hpa, hpb, hpc]; ring
      · refine ⟨u₀, hd_nn u₀, ?_⟩
        obtain ⟨hz_a, hz_b, hz_c⟩ := hZero u₀ (by simp [h01, h02, h03])
        dsimp only [z_a, z_b, z_c, z_d] at hz_a hz_b hz_c ⊢
        rw [ha0] at hz_a; rw [hb0] at hz_b; rw [hc0] at hz_c
        have hpa : p_a 0 = 1 - p_a 1 - p_a 2 := by linarith
        have hpb : p_b 0 = 1 - p_b 1 - p_b 2 := by linarith
        have hpc : p_c 0 = 1 - p_c 1 - p_c 2 := by linarith
        rw [hd0, hb3, ha3, hc1, ha1, hb1, hc3]
        unfold det3Vec; simp only [PiLp.sub_apply, hpa, hpb, hpc]; ring
      · refine ⟨u₀, hd_nn u₀, ?_⟩
        obtain ⟨hz_a, hz_b, hz_c⟩ := hZero u₀ (by simp [h01, h02, h03])
        dsimp only [z_a, z_b, z_c, z_d] at hz_a hz_b hz_c ⊢
        rw [ha0] at hz_a; rw [hb0] at hz_b; rw [hc0] at hz_c
        have hpa : p_a 0 = 1 - p_a 1 - p_a 2 := by linarith
        have hpb : p_b 0 = 1 - p_b 1 - p_b 2 := by linarith
        have hpc : p_c 0 = 1 - p_c 1 - p_c 2 := by linarith
        rw [hd0, hb1, ha1, hc2, ha2, hb2, hc1]
        unfold det3Vec; simp only [PiLp.sub_apply, hpa, hpb, hpc]; ring
    · simp only [zhEvenCycle3, decide_eq_true_eq] at hF
      rcases hF with ⟨hx₀, hx₁, hx₂⟩ | ⟨hx₀, hx₁, hx₂⟩ | ⟨hx₀, hx₁, hx₂⟩ <;>
        subst x₀ <;> subst x₁ <;> subst x₂
      · refine ⟨u₁, hd_nn u₁, ?_⟩
        obtain ⟨hz_a, hz_b, hz_c⟩ := hZero u₁ (by simp [Ne.symm h01, h12, h13])
        dsimp only [z_a, z_b, z_c, z_d] at hz_a hz_b hz_c ⊢
        rw [ha1] at hz_a; rw [hb1] at hz_b; rw [hc1] at hz_c
        rw [hd1, hb3, ha3, hc2, ha2, hb2, hc3]
        unfold det3Vec; simp only [PiLp.sub_apply, hz_a, hz_b, hz_c]; ring
      · refine ⟨u₁, hd_nn u₁, ?_⟩
        obtain ⟨hz_a, hz_b, hz_c⟩ := hZero u₁ (by simp [Ne.symm h01, h12, h13])
        dsimp only [z_a, z_b, z_c, z_d] at hz_a hz_b hz_c ⊢
        rw [ha1] at hz_a; rw [hb1] at hz_b; rw [hc1] at hz_c
        rw [hd1, hb2, ha2, hc0, ha0, hb0, hc2]
        unfold det3Vec; simp only [PiLp.sub_apply, hz_a, hz_b, hz_c]; ring
      · refine ⟨u₁, hd_nn u₁, ?_⟩
        obtain ⟨hz_a, hz_b, hz_c⟩ := hZero u₁ (by simp [Ne.symm h01, h12, h13])
        dsimp only [z_a, z_b, z_c, z_d] at hz_a hz_b hz_c ⊢
        rw [ha1] at hz_a; rw [hb1] at hz_b; rw [hc1] at hz_c
        rw [hd1, hb0, ha0, hc3, ha3, hb3, hc0]
        unfold det3Vec; simp only [PiLp.sub_apply, hz_a, hz_b, hz_c]; ring
    · simp only [zhEvenCycle3, decide_eq_true_eq] at hF
      rcases hF with ⟨hx₀, hx₁, hx₂⟩ | ⟨hx₀, hx₁, hx₂⟩ | ⟨hx₀, hx₁, hx₂⟩ <;>
        subst x₀ <;> subst x₁ <;> subst x₂
      · refine ⟨u₂, hd_nn u₂, ?_⟩
        obtain ⟨hz_a, hz_b, hz_c⟩ := hZero u₂ (by simp [Ne.symm h02, Ne.symm h12, h23])
        dsimp only [z_a, z_b, z_c, z_d] at hz_a hz_b hz_c ⊢
        rw [ha2] at hz_a; rw [hb2] at hz_b; rw [hc2] at hz_c
        rw [hd2, hb1, ha1, hc3, ha3, hb3, hc1]
        unfold det3Vec; simp only [PiLp.sub_apply, hz_a, hz_b, hz_c]; ring
      · refine ⟨u₂, hd_nn u₂, ?_⟩
        obtain ⟨hz_a, hz_b, hz_c⟩ := hZero u₂ (by simp [Ne.symm h02, Ne.symm h12, h23])
        dsimp only [z_a, z_b, z_c, z_d] at hz_a hz_b hz_c ⊢
        rw [ha2] at hz_a; rw [hb2] at hz_b; rw [hc2] at hz_c
        rw [hd2, hb3, ha3, hc0, ha0, hb0, hc3]
        unfold det3Vec; simp only [PiLp.sub_apply, hz_a, hz_b, hz_c]; ring
      · refine ⟨u₂, hd_nn u₂, ?_⟩
        obtain ⟨hz_a, hz_b, hz_c⟩ := hZero u₂ (by simp [Ne.symm h02, Ne.symm h12, h23])
        dsimp only [z_a, z_b, z_c, z_d] at hz_a hz_b hz_c ⊢
        rw [ha2] at hz_a; rw [hb2] at hz_b; rw [hc2] at hz_c
        rw [hd2, hb0, ha0, hc1, ha1, hb1, hc0]
        unfold det3Vec; simp only [PiLp.sub_apply, hz_a, hz_b, hz_c]; ring
    · simp only [zhEvenCycle3, decide_eq_true_eq] at hF
      rcases hF with ⟨hx₀, hx₁, hx₂⟩ | ⟨hx₀, hx₁, hx₂⟩ | ⟨hx₀, hx₁, hx₂⟩ <;>
        subst x₀ <;> subst x₁ <;> subst x₂
      · refine ⟨u₃, hd_nn u₃, ?_⟩
        obtain ⟨hz_a, hz_b, hz_c⟩ := hZero u₃ (by simp [Ne.symm h03, Ne.symm h13, Ne.symm h23])
        dsimp only [z_a, z_b, z_c, z_d] at hz_a hz_b hz_c ⊢
        rw [ha3] at hz_a; rw [hb3] at hz_b; rw [hc3] at hz_c
        rw [hd3, hb2, ha2, hc1, ha1, hb1, hc2]
        unfold det3Vec; simp only [PiLp.sub_apply, hz_a, hz_b, hz_c]; ring
      · refine ⟨u₃, hd_nn u₃, ?_⟩
        obtain ⟨hz_a, hz_b, hz_c⟩ := hZero u₃ (by simp [Ne.symm h03, Ne.symm h13, Ne.symm h23])
        dsimp only [z_a, z_b, z_c, z_d] at hz_a hz_b hz_c ⊢
        rw [ha3] at hz_a; rw [hb3] at hz_b; rw [hc3] at hz_c
        rw [hd3, hb1, ha1, hc0, ha0, hb0, hc1]
        unfold det3Vec; simp only [PiLp.sub_apply, hz_a, hz_b, hz_c]; ring
      · refine ⟨u₃, hd_nn u₃, ?_⟩
        obtain ⟨hz_a, hz_b, hz_c⟩ := hZero u₃ (by simp [Ne.symm h03, Ne.symm h13, Ne.symm h23])
        dsimp only [z_a, z_b, z_c, z_d] at hz_a hz_b hz_c ⊢
        rw [ha3] at hz_a; rw [hb3] at hz_b; rw [hc3] at hz_c
        rw [hd3, hb0, ha0, hc2, ha2, hb2, hc0]
        unfold det3Vec; simp only [PiLp.sub_apply, hz_a, hz_b, hz_c]; ring

  
  have inter_tet_contra :
      ∀ {n : ℕ} (t₁ t₂ : Fin n × Fin n × Fin n × Fin n),
        zhTetFinset t₁ ≠ zhTetFinset t₂ →
        (zhTetFinset t₁).card = 4 →
        (zhTetFinset t₂).card = 4 →
        (∀ x₀ x₁ x₂ : Fin n,
          ¬ (zhTetHasOrientedFace t₁ x₀ x₁ x₂ = true ∧
             zhTetHasOrientedFace t₂ x₀ x₁ x₂ = true)) →
        ∀ (p_a1 p_b1 p_c1 p_d1 p_a2 p_b2 p_c2 p_d2 : R3)
          (z_a z_b z_c : Fin n → ℝ),
          p_d1 ∈ stdTetSet3 →
          p_d2 ∈ stdTetSet3 →
          z_a = zhStdTetEmbed n t₁ p_a1 →
          z_a = zhStdTetEmbed n t₂ p_a2 →
          z_b = zhStdTetEmbed n t₁ p_b1 →
          z_b = zhStdTetEmbed n t₂ p_b2 →
          z_c = zhStdTetEmbed n t₁ p_c1 →
          z_c = zhStdTetEmbed n t₂ p_c2 →
          det3Vec (p_b1 - p_a1) (p_c1 - p_a1) (p_d1 - p_a1) < 0 →
          det3Vec (p_b2 - p_a2) (p_c2 - p_a2) (p_d2 - p_a2) < 0 →
          False := by
    intro n t₁ t₂ hSetNe hCard4_1 hCard4_2 hNoSame
      p_a1 p_b1 p_c1 p_d1 p_a2 p_b2 p_c2 p_d2 z_a z_b z_c
      hp_d1 hp_d2 hz_a1 hz_a2 hz_b1 hz_b2 hz_c1 hz_c2 hΔ₁ hΔ₂
    let Δ₁ : ℝ := det3Vec (p_b1 - p_a1) (p_c1 - p_a1) (p_d1 - p_a1)
    let Δ₂ : ℝ := det3Vec (p_b2 - p_a2) (p_c2 - p_a2) (p_d2 - p_a2)
    let f_M : Finset (Fin n) := zhTetFinset t₁ ∩ zhTetFinset t₂
    have hz_out : ∀ j : Fin n, j ∉ f_M → z_a j = 0 ∧ z_b j = 0 ∧ z_c j = 0 := by
      intro j hj
      rw [Finset.mem_inter, not_and_or] at hj
      rcases hj with hj1 | hj2
      · exact ⟨by rw [hz_a1]; exact hEmbed_out t₁ p_a1 j hj1,
               by rw [hz_b1]; exact hEmbed_out t₁ p_b1 j hj1,
               by rw [hz_c1]; exact hEmbed_out t₁ p_c1 j hj1⟩
      · exact ⟨by rw [hz_a2]; exact hEmbed_out t₂ p_a2 j hj2,
               by rw [hz_b2]; exact hEmbed_out t₂ p_b2 j hj2,
               by rw [hz_c2]; exact hEmbed_out t₂ p_c2 j hj2⟩
    have hz_a_sum : ∑ j ∈ f_M, z_a j = 1 := by
      rw [Finset.sum_subset (Finset.subset_univ f_M) (fun j _ hj => (hz_out j hj).1),
        hz_a1, hEmbed_sum]
    have hz_b_sum : ∑ j ∈ f_M, z_b j = 1 := by
      rw [Finset.sum_subset (Finset.subset_univ f_M) (fun j _ hj => (hz_out j hj).2.1),
        hz_b1, hEmbed_sum]
    have hz_c_sum : ∑ j ∈ f_M, z_c j = 1 := by
      rw [Finset.sum_subset (Finset.subset_univ f_M) (fun j _ hj => (hz_out j hj).2.2),
        hz_c1, hEmbed_sum]
    have hf_le3 : f_M.card ≤ 3 := by
      have hle4 : f_M.card ≤ 4 := by
        calc f_M.card ≤ (zhTetFinset t₁).card := Finset.card_le_card Finset.inter_subset_left
          _ = 4 := hCard4_1
      by_contra hgt
      have h4 : f_M.card = 4 := by omega
      have hEq1 : f_M = zhTetFinset t₁ :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have hEq2 : f_M = zhTetFinset t₂ :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact hSetNe (hEq1.symm.trans hEq2)
    have hPosEq_of_zEq : z_b = z_a → False := by
      intro hba
      obtain ⟨_, ha1, ha2, ha3⟩ := hEmbed_slots t₁ hCard4_1 p_a1
      obtain ⟨_, hb1, hb2, hb3⟩ := hEmbed_slots t₁ hCard4_1 p_b1
      rw [← hz_a1] at ha1 ha2 ha3
      rw [← hz_b1] at hb1 hb2 hb3
      have hp_eq : p_b1 = p_a1 := by
        ext r
        fin_cases r
        · change p_b1 0 = p_a1 0; rw [← hb1, ← ha1, hba]
        · change p_b1 1 = p_a1 1; rw [← hb2, ← ha2, hba]
        · change p_b1 2 = p_a1 2; rw [← hb3, ← ha3, hba]
      have hΔ0 : Δ₁ = 0 := by
        dsimp only [Δ₁]; rw [hp_eq]; unfold det3Vec; simp only [PiLp.sub_apply]; ring
      linarith
    have hf_card3 : f_M.card = 3 := by
      by_contra hne3
      have h012 : f_M.card = 0 ∨ f_M.card = 1 ∨ f_M.card = 2 := by omega
      rcases h012 with hc0 | hc1 | hc2
      · rw [Finset.card_eq_zero.mp hc0, Finset.sum_empty] at hz_a_sum
        linarith
      · obtain ⟨m₀, hm₀⟩ := Finset.card_eq_one.mp hc1
        rw [hm₀, Finset.sum_singleton] at hz_a_sum hz_b_sum
        apply hPosEq_of_zEq
        funext j
        by_cases hj : j = m₀
        · subst hj; linarith
        · have hj_not : j ∉ f_M := by rw [hm₀]; simp [hj]
          rw [(hz_out j hj_not).2.1, (hz_out j hj_not).1]
      · obtain ⟨m₀, m₁, hm₀₁, hm⟩ := Finset.card_eq_two.mp hc2
        rw [hm, Finset.sum_pair hm₀₁] at hz_a_sum hz_b_sum hz_c_sum
        by_cases hβ : z_b m₀ - z_a m₀ = 0
        · apply hPosEq_of_zEq
          funext j
          by_cases hj0 : j = m₀
          · rw [hj0]; linarith
          · by_cases hj1 : j = m₁
            · rw [hj1]; linarith
            · have hj_not : j ∉ f_M := by rw [hm]; simp [hj0, hj1]
              rw [(hz_out j hj_not).2.1, (hz_out j hj_not).1]
        · have hProp : ∀ j : Fin n,
              (z_b m₀ - z_a m₀) * (z_c j - z_a j) = (z_c m₀ - z_a m₀) * (z_b j - z_a j) := by
            intro j
            by_cases hj0 : j = m₀
            · rw [hj0]; ring
            · by_cases hj1 : j = m₁
              · rw [hj1]
                have hca : z_c m₁ - z_a m₁ = -(z_c m₀ - z_a m₀) := by linarith
                have hba : z_b m₁ - z_a m₁ = -(z_b m₀ - z_a m₀) := by linarith
                rw [hca, hba]; ring
              · have hj_not : j ∉ f_M := by rw [hm]; simp [hj0, hj1]
                obtain ⟨ha0, hb0, hc0⟩ := hz_out j hj_not
                rw [ha0, hb0, hc0]; ring
          obtain ⟨_, ha1, ha2, ha3⟩ := hEmbed_slots t₁ hCard4_1 p_a1
          obtain ⟨_, hb1, hb2, hb3⟩ := hEmbed_slots t₁ hCard4_1 p_b1
          obtain ⟨_, hc1', hc2', hc3'⟩ := hEmbed_slots t₁ hCard4_1 p_c1
          rw [← hz_a1] at ha1 ha2 ha3
          rw [← hz_b1] at hb1 hb2 hb3
          rw [← hz_c1] at hc1' hc2' hc3'
          have hp0 := hProp t₁.2.1
          have hp1 := hProp t₁.2.2.1
          have hp2 := hProp t₁.2.2.2
          rw [ha1, hb1, hc1'] at hp0
          rw [ha2, hb2, hc2'] at hp1
          rw [ha3, hb3, hc3'] at hp2
          let β₀ : ℝ := z_b m₀ - z_a m₀
          have hβΔ : β₀ * Δ₁ = 0 := by
            dsimp only [β₀, Δ₁]
            unfold det3Vec
            simp only [PiLp.sub_apply]
            let u₀ := p_b1 0 - p_a1 0
            let u₁ := p_b1 1 - p_a1 1
            let u₂ := p_b1 2 - p_a1 2
            let w₀ := p_d1 0 - p_a1 0
            let w₁ := p_d1 1 - p_a1 1
            let w₂ := p_d1 2 - p_a1 2
            linear_combination
              (u₀ * w₂) * hp1 - (u₀ * w₁) * hp2 - (u₁ * w₂) * hp0 +
              (u₁ * w₀) * hp2 + (u₂ * w₁) * hp0 - (u₂ * w₀) * hp1
          exact mul_ne_zero hβ (ne_of_lt hΔ₁) hβΔ
    obtain ⟨m₀, m₁, m₂, hm01, hm02, hm12, hf_eq⟩ := Finset.card_eq_three.mp hf_card3
    have hSub₁ : ({m₀, m₁, m₂} : Finset (Fin n)) ⊆ zhTetFinset t₁ :=
      hf_eq ▸ Finset.inter_subset_left
    have hSub₂ : ({m₀, m₁, m₂} : Finset (Fin n)) ⊆ zhTetFinset t₂ :=
      hf_eq ▸ Finset.inter_subset_right
    have hOri₁ := tet_three_subset_orient_dichotomy t₁ hCard4_1 m₀ m₁ m₂ hm01 hm02 hm12 hSub₁
    have hOri₂ := tet_three_subset_orient_dichotomy t₂ hCard4_2 m₀ m₁ m₂ hm01 hm02 hm12 hSub₂
    have hz_out_12 : ∀ j : Fin n, j ∉ ({m₀, m₁, m₂} : Finset (Fin n)) →
        z_a j = 0 ∧ z_b j = 0 ∧ z_c j = 0 := by
      intro j hj; exact hz_out j (hf_eq ▸ hj)
    have hSetSwap : ({m₀, m₂, m₁} : Finset (Fin n)) = {m₀, m₁, m₂} := by
      ext x; simp; tauto
    have hz_out_21 : ∀ j : Fin n, j ∉ ({m₀, m₂, m₁} : Finset (Fin n)) →
        z_a j = 0 ∧ z_b j = 0 ∧ z_c j = 0 := by
      intro j hj; rw [hSetSwap] at hj; exact hz_out_12 j hj
    have hz_out_t₁_12 : ∀ j : Fin n, j ∉ ({m₀, m₁, m₂} : Finset (Fin n)) →
        zhStdTetEmbed n t₁ p_a1 j = 0 ∧
        zhStdTetEmbed n t₁ p_b1 j = 0 ∧
        zhStdTetEmbed n t₁ p_c1 j = 0 := by
      intro j hj; rw [← hz_a1, ← hz_b1, ← hz_c1]; exact hz_out_12 j hj
    have hz_out_t₁_21 : ∀ j : Fin n, j ∉ ({m₀, m₂, m₁} : Finset (Fin n)) →
        zhStdTetEmbed n t₁ p_a1 j = 0 ∧
        zhStdTetEmbed n t₁ p_b1 j = 0 ∧
        zhStdTetEmbed n t₁ p_c1 j = 0 := by
      intro j hj; rw [← hz_a1, ← hz_b1, ← hz_c1]; exact hz_out_21 j hj
    have hz_out_t₂_12 : ∀ j : Fin n, j ∉ ({m₀, m₁, m₂} : Finset (Fin n)) →
        zhStdTetEmbed n t₂ p_a2 j = 0 ∧
        zhStdTetEmbed n t₂ p_b2 j = 0 ∧
        zhStdTetEmbed n t₂ p_c2 j = 0 := by
      intro j hj; rw [← hz_a2, ← hz_b2, ← hz_c2]; exact hz_out_12 j hj
    have hz_out_t₂_21 : ∀ j : Fin n, j ∉ ({m₀, m₂, m₁} : Finset (Fin n)) →
        zhStdTetEmbed n t₂ p_a2 j = 0 ∧
        zhStdTetEmbed n t₂ p_b2 j = 0 ∧
        zhStdTetEmbed n t₂ p_c2 j = 0 := by
      intro j hj; rw [← hz_a2, ← hz_b2, ← hz_c2]; exact hz_out_21 j hj
    let Δ₂D : ℝ := (z_b m₁ - z_a m₁) * (z_c m₂ - z_a m₂) -
                   (z_b m₂ - z_a m₂) * (z_c m₁ - z_a m₁)
    have hProdPos : 0 < Δ₁ * Δ₂ := mul_pos_of_neg_of_neg hΔ₁ hΔ₂
    rcases hOri₁ with hO₁ | hO₁ <;> rcases hOri₂ with hO₂ | hO₂
    · exact hNoSame m₀ m₁ m₂ ⟨hO₁, hO₂⟩
    · obtain ⟨x₃_1, hx₃_1_nn, hEq₁⟩ :=
        det3_pullback_of_orientedFace t₁ hCard4_1 m₀ m₁ m₂ hO₁
          p_a1 p_b1 p_c1 p_d1 hp_d1 hz_out_t₁_12
      obtain ⟨x₃_2, hx₃_2_nn, hEq₂⟩ :=
        det3_pullback_of_orientedFace t₂ hCard4_2 m₀ m₂ m₁ hO₂
          p_a2 p_b2 p_c2 p_d2 hp_d2 hz_out_t₂_21
      rw [← hz_a1, ← hz_b1, ← hz_c1] at hEq₁
      rw [← hz_a2, ← hz_b2, ← hz_c2] at hEq₂
      have hProdEq : Δ₁ * Δ₂ =
          -(zhStdTetEmbed n t₁ p_d1 x₃_1 * zhStdTetEmbed n t₂ p_d2 x₃_2 * Δ₂D ^ 2) := by
        dsimp only [Δ₁, Δ₂, Δ₂D]; rw [hEq₁, hEq₂]; ring
      have hNonpos : Δ₁ * Δ₂ ≤ 0 := by
        rw [hProdEq]
        exact neg_nonpos.mpr (mul_nonneg (mul_nonneg hx₃_1_nn hx₃_2_nn) (sq_nonneg Δ₂D))
      linarith
    · obtain ⟨x₃_1, hx₃_1_nn, hEq₁⟩ :=
        det3_pullback_of_orientedFace t₁ hCard4_1 m₀ m₂ m₁ hO₁
          p_a1 p_b1 p_c1 p_d1 hp_d1 hz_out_t₁_21
      obtain ⟨x₃_2, hx₃_2_nn, hEq₂⟩ :=
        det3_pullback_of_orientedFace t₂ hCard4_2 m₀ m₁ m₂ hO₂
          p_a2 p_b2 p_c2 p_d2 hp_d2 hz_out_t₂_12
      rw [← hz_a1, ← hz_b1, ← hz_c1] at hEq₁
      rw [← hz_a2, ← hz_b2, ← hz_c2] at hEq₂
      have hProdEq : Δ₁ * Δ₂ =
          -(zhStdTetEmbed n t₁ p_d1 x₃_1 * zhStdTetEmbed n t₂ p_d2 x₃_2 * Δ₂D ^ 2) := by
        dsimp only [Δ₁, Δ₂, Δ₂D]; rw [hEq₁, hEq₂]; ring
      have hNonpos : Δ₁ * Δ₂ ≤ 0 := by
        rw [hProdEq]
        exact neg_nonpos.mpr (mul_nonneg (mul_nonneg hx₃_1_nn hx₃_2_nn) (sq_nonneg Δ₂D))
      linarith
    · exact hNoSame m₀ m₂ m₁ ⟨hO₁, hO₂⟩

  
  intro hArrPoset M T₀ C₀ φ_star cells_vt δ_mesh hClopen _hδ hGlue K_raw hNodup
    q'₁ hq'₁ q'₂ hq'₂ hq'_ne a b c ⟨hFace₁, hFace₂⟩
  let M_grid := zhRefGridM δ_mesh
  let ℒ := zhRefFuncList M.n M_grid T₀ cells_vt

  have hTetProps : ∀ (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n), t ∈ T₀ →
      let K_t := zhRefTetComb M_grid ℒ t
      (∀ q ∈ K_t.tets,
        0 < det3Vec (K_t.pos q.2.1 - K_t.pos q.1)
                    (K_t.pos q.2.2.1 - K_t.pos q.1)
                    (K_t.pos q.2.2.2 - K_t.pos q.1)) ∧
      Set.InjOn K_t.geomMap K_t.carrier ∧
      (∀ v : Fin K_t.n, K_t.pos v ∈ stdTetSet3) := by
    intro t ht
    let planes_t := zhRefTetPlanes M_grid ℒ t
    let ch_t := zhRefTetChambers M_grid ℒ t
    have hGrid_t : HasCubeGridPlanes planes_t 2 (2 * M_grid) := hGlue.1 t ht
    have hCh_t := hGlue.2.1 t ht
    have hSpec := hArrPoset planes_t 2 (2 * M_grid) hGrid_t
    obtain ⟨_, _, _, _, hC5, _, _, _, _, hC10, _, _, _, _, _, _, _, _, _, _, hC21⟩ := hSpec
    have hChSpec := hC21 ch_t hCh_t.1 (fun τ hτ => ⟨(hCh_t.2.1 τ hτ).1, (hCh_t.2.1 τ hτ).2.1⟩)
    obtain ⟨hActIff, _, _, hVertPos, _, _, _, hDetPos, hInjGeom, _, _, _, _, _⟩ := hChSpec
    refine ⟨hDetPos, hInjGeom, ?_⟩
    intro v
    obtain ⟨hv_act, hv_pos⟩ := hVertPos v
    obtain ⟨hσ_real, τ₃, hτ₃_ch, hσ_le⟩ := (hActIff _).mp hv_act
    have hBaryRel : arrBary planes_t 2 (arrVertOf planes_t 2 ch_t v) ∈
        arrRelInt planes_t 2 (arrVertOf planes_t 2 ch_t v) := (hC10 _ hσ_real).2.2.1
    have hInCube : arrBary planes_t 2 (arrVertOf planes_t 2 ch_t v) ∈ closedCube3 2 := hBaryRel.1
    have hPtSign : arrPtSign planes_t (arrBary planes_t 2 (arrVertOf planes_t 2 ch_t v)) =
        arrVertOf planes_t 2 ch_t v := hBaryRel.2
    have hτ₃_real : τ₃ ∈ arrRealizable planes_t 2 := (hCh_t.2.1 τ₃ hτ₃_ch).1
    have hInClosed : arrBary planes_t 2 (arrVertOf planes_t 2 ch_t v) ∈
        arrClosedFace planes_t 2 τ₃ := by
      rw [hC5 τ₃ hτ₃_real _ hInCube, hPtSign]
      exact hσ_le
    change (arrBuildCombMan3 planes_t 2 ch_t).pos v ∈ stdTetSet3
    rw [hv_pos]
    exact (hCh_t.2.1 τ₃ hτ₃_ch).2.2.2 hInClosed

  have hMemRaw : ∀ q' ∈ K_raw.tets,
      ∃ (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n) (ht : t ∈ T₀)
        (q : Fin (zhRefTetComb M_grid ℒ t).n × Fin (zhRefTetComb M_grid ℒ t).n ×
             Fin (zhRefTetComb M_grid ℒ t).n × Fin (zhRefTetComb M_grid ℒ t).n),
        q ∈ (zhRefTetComb M_grid ℒ t).tets ∧
        q' = zhRefMapTet4 (zhRefVertIdx M_grid ℒ T₀ t ht) q := by
    intro q' hq'
    change q' ∈ T₀.attach.flatMap (fun ⟨t, ht⟩ =>
      (zhRefTetComb M_grid ℒ t).tets.map (zhRefMapTet4 (zhRefVertIdx M_grid ℒ T₀ t ht))) at hq'
    rcases List.mem_flatMap.mp hq' with ⟨⟨t, ht⟩, _, hq'_map⟩
    rcases List.mem_map.mp hq'_map with ⟨q, hq, hq'_eq⟩
    exact ⟨t, ht, q, hq, hq'_eq.symm⟩

  obtain ⟨t₁, ht₁, q₁, hq₁, hq'₁_eq⟩ := hMemRaw q'₁ hq'₁
  obtain ⟨t₂, ht₂, q₂, hq₂, hq'₂_eq⟩ := hMemRaw q'₂ hq'₂
  have hFace₁' :
      zhTetHasOrientedFace (zhRefMapTet4 (zhRefVertIdx M_grid ℒ T₀ t₁ ht₁) q₁) a b c = true :=
    hq'₁_eq ▸ hFace₁
  have hFace₂' :
      zhTetHasOrientedFace (zhRefMapTet4 (zhRefVertIdx M_grid ℒ T₀ t₂ ht₂) q₂) a b c = true :=
    hq'₂_eq ▸ hFace₂
  obtain ⟨va₁, vb₁, vc₁, vd₁, ⟨hva₁, hvb₁, hvc₁⟩, htet_q₁, htet_q'₁, hDetPull₁⟩ :=
    orientedFace_mapTet4_pullback (zhRefVertIdx M_grid ℒ T₀ t₁ ht₁) q₁ a b c hFace₁'
  obtain ⟨va₂, vb₂, vc₂, vd₂, ⟨hva₂, hvb₂, hvc₂⟩, htet_q₂, htet_q'₂, hDetPull₂⟩ :=
    orientedFace_mapTet4_pullback (zhRefVertIdx M_grid ℒ T₀ t₂ ht₂) q₂ a b c hFace₂'

  let d₁ : Fin K_raw.n := zhRefVertIdx M_grid ℒ T₀ t₁ ht₁ vd₁
  let d₂ : Fin K_raw.n := zhRefVertIdx M_grid ℒ T₀ t₂ ht₂ vd₂
  have hd_ne : d₁ ≠ d₂ := by
    intro hd_eq
    have hEq_mid : ({a, b, c, d₁} : Finset (Fin K_raw.n)) = {a, b, c, d₂} := by rw [hd_eq]
    have hSetEq : tetFinset q'₁ = tetFinset q'₂ :=
      (congrArg tetFinset hq'₁_eq).trans
        (htet_q'₁.symm.trans (hEq_mid.trans (htet_q'₂.trans (congrArg tetFinset hq'₂_eq).symm)))
    exact nodup_map_ne hNodup q'₁ hq'₁ q'₂ hq'₂ hq'_ne hSetEq

  obtain ⟨hDetPos₁, hInjGeom₁, hPosTet₁⟩ := hTetProps t₁ ht₁
  obtain ⟨hDetPos₂, hInjGeom₂, hPosTet₂⟩ := hTetProps t₂ ht₂
  have hΔ₁ :
      det3Vec ((zhRefTetComb M_grid ℒ t₁).pos vb₁ - (zhRefTetComb M_grid ℒ t₁).pos va₁)
              ((zhRefTetComb M_grid ℒ t₁).pos vc₁ - (zhRefTetComb M_grid ℒ t₁).pos va₁)
              ((zhRefTetComb M_grid ℒ t₁).pos vd₁ - (zhRefTetComb M_grid ℒ t₁).pos va₁) < 0 := by
    rw [hDetPull₁ (zhRefTetComb M_grid ℒ t₁).pos]
    linarith [hDetPos₁ q₁ hq₁]
  have hΔ₂ :
      det3Vec ((zhRefTetComb M_grid ℒ t₂).pos vb₂ - (zhRefTetComb M_grid ℒ t₂).pos va₂)
              ((zhRefTetComb M_grid ℒ t₂).pos vc₂ - (zhRefTetComb M_grid ℒ t₂).pos va₂)
              ((zhRefTetComb M_grid ℒ t₂).pos vd₂ - (zhRefTetComb M_grid ℒ t₂).pos va₂) < 0 := by
    rw [hDetPull₂ (zhRefTetComb M_grid ℒ t₂).pos]
    linarith [hDetPos₂ q₂ hq₂]

  by_cases ht_eq : t₁ = t₂
  · subst ht_eq
    have hIdxInj : Function.Injective (zhRefVertIdx M_grid ℒ T₀ t₁ ht₁) :=
      (hGlue.2.2.2.1 t₁ ht₁).1
    have hva_eq : va₂ = va₁ := hIdxInj (hva₂.trans hva₁.symm)
    have hvb_eq : vb₂ = vb₁ := hIdxInj (hvb₂.trans hvb₁.symm)
    have hvc_eq : vc₂ = vc₁ := hIdxInj (hvc₂.trans hvc₁.symm)
    have hvd_ne : vd₂ ≠ vd₁ :=
      fun h => hd_ne (congrArg (zhRefVertIdx M_grid ℒ T₀ t₁ ht₁) h.symm)
    have htet_q₂' :
        ({va₁, vb₁, vc₁, vd₂} : Finset (Fin (zhRefTetComb M_grid ℒ t₁).n)) = tetFinset q₂ := by
      rw [← hva_eq, ← hvb_eq, ← hvc_eq]
      exact htet_q₂
    have hΔ₂' :
        det3Vec ((zhRefTetComb M_grid ℒ t₁).pos vb₁ - (zhRefTetComb M_grid ℒ t₁).pos va₁)
                ((zhRefTetComb M_grid ℒ t₁).pos vc₁ - (zhRefTetComb M_grid ℒ t₁).pos va₁)
                ((zhRefTetComb M_grid ℒ t₁).pos vd₂ - (zhRefTetComb M_grid ℒ t₁).pos va₁) < 0 := by
      rwa [← hva_eq, ← hvb_eq, ← hvc_eq]
    exact intra_tet_contra (zhRefTetComb M_grid ℒ t₁) hInjGeom₁ q₁ q₂
      va₁ vb₁ vc₁ vd₁ vd₂ hq₁ hq₂ htet_q₁ htet_q₂' hvd_ne hΔ₁ hΔ₂'
  · have hBaseEq₁ := (hGlue.2.2.2.1 t₁ ht₁).2
    have hBaseEq₂ := (hGlue.2.2.2.1 t₂ ht₂).2
    exact inter_tet_contra t₁ t₂
      (nodup_map_ne hClopen.2.1 t₁ ht₁ t₂ ht₂ ht_eq)
      (hClopen.2.2.1 t₁ ht₁).2
      (hClopen.2.2.1 t₂ ht₂).2
      (hClopen.2.2.2.2.1 t₁ ht₁ t₂ ht₂ ht_eq)
      ((zhRefTetComb M_grid ℒ t₁).pos va₁)
      ((zhRefTetComb M_grid ℒ t₁).pos vb₁)
      ((zhRefTetComb M_grid ℒ t₁).pos vc₁)
      ((zhRefTetComb M_grid ℒ t₁).pos vd₁)
      ((zhRefTetComb M_grid ℒ t₂).pos va₂)
      ((zhRefTetComb M_grid ℒ t₂).pos vb₂)
      ((zhRefTetComb M_grid ℒ t₂).pos vc₂)
      ((zhRefTetComb M_grid ℒ t₂).pos vd₂)
      (K_raw.baseVert a) (K_raw.baseVert b) (K_raw.baseVert c)
      (hPosTet₁ vd₁) (hPosTet₂ vd₂)
      (by rw [← hva₁]; exact hBaseEq₁ va₁)
      (by rw [← hva₂]; exact hBaseEq₂ va₂)
      (by rw [← hvb₁]; exact hBaseEq₁ vb₁)
      (by rw [← hvb₂]; exact hBaseEq₂ vb₂)
      (by rw [← hvc₁]; exact hBaseEq₁ vc₁)
      (by rw [← hvc₂]; exact hBaseEq₂ vc₂)
      hΔ₁ hΔ₂


theorem zh_ref_star_chart_affinity_and_balls : (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
    ∀ (M : ZHCombMan3)
      (T₀ : List (Fin M.n × Fin M.n × Fin M.n × Fin M.n))
      (C₀ : Set (Fin M.n → ℝ))
      (φ_star : Fin M.n → (Fin M.n → ℝ) → R3)
      (cells_vt : Fin M.n → (Fin M.n × Fin M.n × Fin M.n × Fin M.n) → List PolyCell3)
      (δ_mesh : ℝ),
      ZHClopenStarChartSpec M T₀ C₀ φ_star cells_vt →
      0 < δ_mesh →
      ZHRefLocalGlueSpec M T₀ φ_star cells_vt δ_mesh →
      let K_raw := zhRefBuildRaw M T₀ φ_star cells_vt δ_mesh
      (∀ v : Fin K_raw.n, ∃ t ∈ K_raw.tets, v ∈ tetFinset t) →
      Set.InjOn K_raw.baseMap K_raw.carrier →
      K_raw.baseMap '' K_raw.carrier = C₀ →
      ∀ u : Fin K_raw.n,
        let z_u := K_raw.baseVert u
        let p_u := K_raw.starPos u u
        Set.InjOn (K_raw.starGeom u) (K_raw.closedStar u) ∧
        (z_u ∉ M.bdryCarrier →
          ∃ r : ℝ, 0 < r ∧ Metric.ball p_u r ⊆ K_raw.starGeom u '' (K_raw.closedStar u)) ∧
        (z_u ∈ M.bdryCarrier →
          p_u 2 = 0 ∧
          (∀ w ∈ K_raw.closedStar u,
            0 ≤ (K_raw.starGeom u w) 2 ∧ ((K_raw.starGeom u w) 2 = 0 ↔ K_raw.baseMap w ∈ M.bdryCarrier)) ∧
          ∃ r : ℝ, 0 < r ∧
            {x ∈ Metric.ball p_u r | 0 ≤ x 2} ⊆ K_raw.starGeom u '' (K_raw.closedStar u)) :=
by
  classical
  intro hArrPoset M T₀ C₀ φ_star cells_vt δ_mesh hClopen _hδ hGlue
  dsimp only
  set K_raw := zhRefBuildRaw M T₀ φ_star cells_vt δ_mesh
  intro hCover hInjBase hSurjBase u
  set z_u := K_raw.baseVert u
  set p_u := K_raw.starPos u u
  let M_grid := zhRefGridM δ_mesh
  let ℒ := zhRefFuncList M.n M_grid T₀ cells_vt
  let v₀ : Fin M.n := zhRefChoosePivot M_grid ℒ T₀ u
  have hStarPos_eq : ∀ y : Fin K_raw.n, K_raw.starPos u y = φ_star v₀ (K_raw.baseVert y) :=
    fun _ => rfl
  have hp_u_eq : p_u = φ_star v₀ z_u := rfl
  obtain ⟨_hT₀_ne, _hT₀_nodup, hT₀_in_M, _hT₀_sat, _hT₀_ori, hC₀_eq, _hC₀_sub,
    _hC₀_comp, _hC₀_pre, hCells_vt, hInj_star_all, hLoc_star⟩ := hClopen
  obtain ⟨hGlueGrid, hGlueCh, _hGlueSign, hGlueIdx, _hGlueEquiv, hGluePlanes⟩ := hGlue
  
  obtain ⟨q₀, hq₀_mem, hu_q₀⟩ := hCover u
  let e_u : Fin K_raw.n → ℝ := Pi.single u (1 : ℝ)
  have he_u_simp : e_u ∈ simplexCarrier K_raw.n (tetFinset q₀) := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      dsimp only [e_u]
      by_cases hiu : i = u
      · rw [hiu, Pi.single_eq_same]; norm_num
      · rw [Pi.single_eq_of_ne hiu]
    · dsimp only [e_u]
      rw [Finset.sum_eq_single u
        (fun i _ hiu => Pi.single_eq_of_ne hiu _)
        (fun h => absurd (Finset.mem_univ u) h),
        Pi.single_eq_same]
    · intro i hi
      dsimp only [e_u]
      have hiu : i ≠ u := fun hEq => hi (hEq ▸ hu_q₀)
      exact Pi.single_eq_of_ne hiu _
  have he_u_carr : e_u ∈ K_raw.carrier := ⟨q₀, hq₀_mem, he_u_simp⟩
  have hBase_eu : K_raw.baseMap e_u = z_u := by
    change ∑ i : Fin K_raw.n, (e_u i) • K_raw.baseVert i = z_u
    rw [Finset.sum_eq_single u
      (fun i _ hiu => by dsimp only [e_u]; rw [Pi.single_eq_of_ne hiu, zero_smul])
      (fun h => absurd (Finset.mem_univ u) h)]
    dsimp only [e_u]
    rw [Pi.single_eq_same, one_smul]
  have hz_u_C₀ : z_u ∈ C₀ := by
    rw [← hSurjBase]
    exact ⟨e_u, he_u_carr, hBase_eu⟩
  have hz_u_ex : ∃ t₀ ∈ T₀, z_u ∈ zhSimplexCarrier M.n (zhTetFinset t₀) := by
    rwa [hC₀_eq] at hz_u_C₀
  obtain ⟨t₀, ht₀_T₀, hz_u_t₀⟩ := hz_u_ex
  have hex_pos : ∃ j : Fin M.n, 0 < z_u j := by
    by_contra hno
    push_neg at hno
    have hall0 : ∀ j : Fin M.n, z_u j = 0 := fun j => le_antisymm (hno j) (hz_u_t₀.1 j)
    have hsum0 : ∑ j : Fin M.n, z_u j = 0 :=
      Finset.sum_eq_zero fun j _ => hall0 j
    linarith [hz_u_t₀.2.1]
  have hv₀_pos : 0 < z_u v₀ := by
    have hv₀_def : v₀ = @dite (Fin M.n) (∃ j : Fin M.n, 0 < z_u j) (Classical.propDecidable _)
        (fun h => Classical.choose h)
        (fun _ => (Classical.choose (Finset.mem_biUnion.mp
          ((zhRefActiveGlobVerts M_grid ℒ T₀).equivFin.symm u).2)).1) := rfl
    rw [hv₀_def, dif_pos hex_pos]
    exact Classical.choose_spec hex_pos
  have hv₀_t₀ : v₀ ∈ zhTetFinset t₀ := by
    by_contra hnv
    have := hz_u_t₀.2.2 v₀ hnv
    linarith
  have hInj_φ : Set.InjOn (φ_star v₀) (M.closedStar v₀) :=
    hInj_star_all v₀ ⟨t₀, ht₀_T₀, hv₀_t₀⟩
  
  let δ_M : Fin M.n → (Fin M.n → ℝ) := fun a => Pi.single a (1 : ℝ)
  have hPiSingleSum : ∀ a : Fin M.n, ∑ j : Fin M.n, δ_M a j = 1 := by
    intro a
    dsimp only [δ_M]
    rw [Finset.sum_eq_single a
      (fun j _ hja => Pi.single_eq_of_ne hja _)
      (fun h => absurd (Finset.mem_univ a) h),
      Pi.single_eq_same]
  have hPiSingleNonneg : ∀ a j : Fin M.n, 0 ≤ δ_M a j := by
    intro a j
    dsimp only [δ_M]
    by_cases hja : j = a
    · rw [hja, Pi.single_eq_same]; norm_num
    · rw [Pi.single_eq_of_ne hja]
  let embedLin : (Fin M.n × Fin M.n × Fin M.n × Fin M.n) → R3 →ₗ[ℝ] (Fin M.n → ℝ) :=
    fun t =>
      { toFun := fun x =>
          (x 0) • (δ_M t.2.1 - δ_M t.1) +
          (x 1) • (δ_M t.2.2.1 - δ_M t.1) +
          (x 2) • (δ_M t.2.2.2 - δ_M t.1)
        map_add' := fun x y => by
          ext j
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, PiLp.add_apply, smul_eq_mul]
          ring
        map_smul' := fun r x => by
          ext j
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, PiLp.smul_apply,
            smul_eq_mul, RingHom.id_apply]
          ring }
  have hEmbedApply : ∀ (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n) (x : R3) (j : Fin M.n),
      zhStdTetEmbed M.n t x j =
        (1 - x 0 - x 1 - x 2) * δ_M t.1 j +
        x 0 * δ_M t.2.1 j +
        x 1 * δ_M t.2.2.1 j +
        x 2 * δ_M t.2.2.2 j := by
    intro t x j
    simp [zhStdTetEmbed, zhTetBaryComb, δ_M]
  have hEmbedDecomp : ∀ (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n) (x : R3),
      zhStdTetEmbed M.n t x = δ_M t.1 + embedLin t x := by
    intro t x
    ext j
    rw [hEmbedApply]
    simp only [embedLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  have hEmbedMem : ∀ (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n) (x : R3),
      x ∈ stdTetSet3 → zhStdTetEmbed M.n t x ∈ zhSimplexCarrier M.n (zhTetFinset t) := by
    rintro t x ⟨hx0, hx1, hx2, hxsum⟩
    have hx0' : 0 ≤ 1 - x 0 - x 1 - x 2 := by linarith
    refine ⟨?_, ?_, ?_⟩
    · intro j
      rw [hEmbedApply]
      exact add_nonneg
        (add_nonneg
          (add_nonneg (mul_nonneg hx0' (hPiSingleNonneg t.1 j))
            (mul_nonneg hx0 (hPiSingleNonneg t.2.1 j)))
          (mul_nonneg hx1 (hPiSingleNonneg t.2.2.1 j)))
        (mul_nonneg hx2 (hPiSingleNonneg t.2.2.2 j))
    · simp_rw [hEmbedApply]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hPiSingleSum]
      ring
    · intro j hj
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      rcases hj with ⟨hj0, hj1, hj2, hj3⟩
      rw [hEmbedApply]
      dsimp only [δ_M]
      rw [Pi.single_eq_of_ne hj0, Pi.single_eq_of_ne hj1,
        Pi.single_eq_of_ne hj2, Pi.single_eq_of_ne hj3]
      ring
  have hEmbedSum : ∀ {α : Type} (t : Fin M.n × Fin M.n × Fin M.n × Fin M.n)
      (S : Finset α) (c : α → ℝ) (g : α → R3),
      ∑ a ∈ S, c a = 1 →
      ∑ a ∈ S, c a • zhStdTetEmbed M.n t (g a) =
        zhStdTetEmbed M.n t (∑ a ∈ S, c a • g a) := by
    intro α t S c g hcsum
    simp only [hEmbedDecomp t, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul,
      hcsum, one_smul, ← map_smul, ← map_sum]
  
  have hStarBridge : ∀ w ∈ K_raw.closedStar u,
      K_raw.baseMap w ∈ M.closedStar v₀ ∧
      K_raw.starGeom u w = φ_star v₀ (K_raw.baseMap w) := by
    rintro w ⟨q', hq'_mem, hu_in_q', hw_simp⟩
    have hq'_mem' : q' ∈ T₀.attach.flatMap (fun ⟨t, ht⟩ =>
        (zhRefTetComb M_grid ℒ t).tets.map (zhRefMapTet4 (zhRefVertIdx M_grid ℒ T₀ t ht))) :=
      hq'_mem
    rcases List.mem_flatMap.mp hq'_mem' with ⟨⟨t, ht⟩, _, hq'_map⟩
    rcases List.mem_map.mp hq'_map with ⟨q, hq_mem, rfl⟩
    let planes_t := zhRefTetPlanes M_grid ℒ t
    let ch_t := zhRefTetChambers M_grid ℒ t
    let K_t := zhRefTetComb M_grid ℒ t
    let idx_t : Fin K_t.n → Fin K_raw.n := zhRefVertIdx M_grid ℒ T₀ t ht
    have hTetEq : tetFinset (zhRefMapTet4 idx_t q) = (tetFinset q).image idx_t := by
      simp only [tetFinset, zhRefMapTet4, Finset.image_insert, Finset.image_singleton]
    obtain ⟨hInj_idx, hBase_idx⟩ := hGlueIdx t ht
    have hBase_idx' : ∀ v : Fin K_t.n, K_raw.baseVert (idx_t v) = zhStdTetEmbed M.n t (K_t.pos v) :=
      hBase_idx
    have hSpec_t := hArrPoset planes_t 2 (2 * M_grid) (hGlueGrid t ht)
    obtain ⟨hReflLe, hTransLe, _, _, hClosedFaceIff, _, hRankCompConv, _, _, hBarySpec,
      _, _, _, _, _, _, _, _, _, _, hBuildSpec⟩ := hSpec_t
    obtain ⟨hChNe, hChProps, _⟩ := hGlueCh t ht
    have hKtSpec := hBuildSpec ch_t hChNe (fun τ hτ => ⟨(hChProps τ hτ).1, (hChProps τ hτ).2.1⟩)
    obtain ⟨_, _, _, hPosBary, _, _, _, _, _, _, _, _, hKtFlags, _⟩ := hKtSpec
    have hq_finset_mem : tetFinset q ∈ K_t.tets.map tetFinset :=
      List.mem_map.mpr ⟨q, hq_mem, rfl⟩
    obtain ⟨_, F, hF_mem, hF_img⟩ := (hKtFlags (tetFinset q)).mp hq_finset_mem
    have hFlag : IsArrFlag4 planes_t 2 ch_t F := by
      unfold arrFlags at hF_mem
      exact (Finset.mem_filter.mp hF_mem).2
    obtain ⟨hF0_real, hF1_real, hF2_real, hF3_ch, _, _, _, _, hLe01, hLe12, hLe23⟩ := hFlag
    let τ₃ := F.2.2.2
    obtain ⟨hτ₃_real, _, _, hSubTet_τ₃⟩ := hChProps τ₃ hF3_ch
    have hVertsInFace : ∀ v ∈ tetFinset q, K_t.pos v ∈ arrClosedFace planes_t 2 τ₃ := by
      intro v hv
      let σ := arrVertOf planes_t 2 ch_t v
      have hσ_mem : σ ∈ ({F.1, F.2.1, F.2.2.1, F.2.2.2} : Finset (ArrSign planes_t.length)) := by
        rw [← hF_img]
        exact Finset.mem_image_of_mem _ hv
      have hσ_props : σ ∈ arrRealizable planes_t 2 ∧ arrSignLe σ τ₃ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hσ_mem
        rcases hσ_mem with hEq | hEq | hEq | hEq <;> rw [hEq]
        · exact ⟨hF0_real, hTransLe _ _ _ hLe01 (hTransLe _ _ _ hLe12 hLe23)⟩
        · exact ⟨hF1_real, hTransLe _ _ _ hLe12 hLe23⟩
        · exact ⟨hF2_real, hLe23⟩
        · exact ⟨hτ₃_real, hReflLe τ₃⟩
      have hbary_rel : arrBary planes_t 2 σ ∈ arrRelInt planes_t 2 σ :=
        (hBarySpec σ hσ_props.1).2.2.1
      have hpos_eq : K_t.pos v = arrBary planes_t 2 σ := (hPosBary v).2
      have hpos_rel : K_t.pos v ∈ arrRelInt planes_t 2 σ := hpos_eq ▸ hbary_rel
      exact (hClosedFaceIff τ₃ hτ₃_real (K_t.pos v) hpos_rel.1).mpr
        (hpos_rel.2.symm ▸ hσ_props.2)
    have hu_img : u ∈ (tetFinset q).image idx_t := hTetEq ▸ hu_in_q'
    obtain ⟨v_u, hv_u_q, hv_u_eq⟩ := Finset.mem_image.mp hu_img
    have hpos_vu_tet : K_t.pos v_u ∈ stdTetSet3 := hSubTet_τ₃ (hVertsInFace v_u hv_u_q)
    have hzu_eq_emb : z_u = zhStdTetEmbed M.n t (K_t.pos v_u) := by
      change K_raw.baseVert u = _
      rw [← hv_u_eq]
      exact hBase_idx' v_u
    have hzu_in_t : z_u ∈ zhSimplexCarrier M.n (zhTetFinset t) := by
      rw [hzu_eq_emb]
      exact hEmbedMem t (K_t.pos v_u) hpos_vu_tet
    have hv₀_in_t : v₀ ∈ zhTetFinset t := by
      by_contra hnv
      have := hzu_in_t.2.2 v₀ hnv
      linarith
    have hSumRed : ∀ {E : Type} [AddCommMonoid E] [Module ℝ E] (g : Fin K_raw.n → E),
        ∑ i : Fin K_raw.n, (w i) • g i = ∑ v ∈ tetFinset q, (w (idx_t v)) • g (idx_t v) := by
      intro E _ _ g
      have h1 : ∑ i : Fin K_raw.n, (w i) • g i =
          ∑ i ∈ tetFinset (zhRefMapTet4 idx_t q), (w i) • g i :=
        (Finset.sum_subset (Finset.subset_univ _)
          (fun i _ hi => by rw [hw_simp.2.2 i hi, zero_smul])).symm
      rw [h1, hTetEq]
      exact Finset.sum_image (fun a _ b _ h => hInj_idx h)
    have hw_q_sum : ∑ v ∈ tetFinset q, w (idx_t v) = 1 := by
      have h1 := hSumRed (fun _ : Fin K_raw.n => (1 : ℝ))
      simp only [smul_eq_mul, mul_one] at h1
      rw [← h1]
      exact hw_simp.2.1
    have hw_q_nn : ∀ v ∈ tetFinset q, 0 ≤ w (idx_t v) :=
      fun v _ => hw_simp.1 (idx_t v)
    let y_w : R3 := ∑ v ∈ tetFinset q, (w (idx_t v)) • K_t.pos v
    have hy_w_face : y_w ∈ arrClosedFace planes_t 2 τ₃ :=
      (hRankCompConv τ₃ hτ₃_real).2.2.1.sum_mem hw_q_nn hw_q_sum hVertsInFace
    have hy_w_tet : y_w ∈ stdTetSet3 := hSubTet_τ₃ hy_w_face
    have hBaseMap_w : K_raw.baseMap w = zhStdTetEmbed M.n t y_w := by
      change ∑ i : Fin K_raw.n, (w i) • K_raw.baseVert i = _
      rw [hSumRed K_raw.baseVert]
      have hcongr_b : ∑ v ∈ tetFinset q, (w (idx_t v)) • K_raw.baseVert (idx_t v) =
          ∑ v ∈ tetFinset q, (w (idx_t v)) • zhStdTetEmbed M.n t (K_t.pos v) :=
        Finset.sum_congr rfl fun v _ => by rw [hBase_idx' v]
      rw [hcongr_b]
      exact hEmbedSum t (tetFinset q) (fun v => w (idx_t v)) K_t.pos hw_q_sum
    have hBaseInStar : K_raw.baseMap w ∈ M.closedStar v₀ :=
      ⟨t, (hT₀_in_M t ht).1, hv₀_in_t, hBaseMap_w ▸ hEmbedMem t y_w hy_w_tet⟩
    let b₃ : R3 := arrBary planes_t 2 τ₃
    have hb₃_rel : b₃ ∈ arrRelInt planes_t 2 τ₃ := (hBarySpec τ₃ hτ₃_real).2.2.1
    have hb₃_face : b₃ ∈ arrClosedFace planes_t 2 τ₃ :=
      (hClosedFaceIff τ₃ hτ₃_real b₃ hb₃_rel.1).mpr (hb₃_rel.2.symm ▸ hReflLe τ₃)
    have hb₃_tet : b₃ ∈ stdTetSet3 := hSubTet_τ₃ hb₃_face
    obtain ⟨hPart_vt, hAff_vt⟩ := hCells_vt t ht v₀ hv₀_in_t
    have hb₃_in_union : b₃ ∈ {x : R3 | ∃ H ∈ cells_vt v₀ t, x ∈ polyCellSet H} :=
      hPart_vt.2.2 ▸ hb₃_tet
    obtain ⟨H_star, hH_star, hb₃_H⟩ := hb₃_in_union
    obtain ⟨A_star, hEq_A⟩ := hAff_vt H_star hH_star
    have hFaceSubCell : arrClosedFace planes_t 2 τ₃ ⊆ polyCellSet H_star := by
      intro x hx p hp
      by_cases hp0 : p.1 = 0
      · have hb_le : inner ℝ p.1 b₃ ≤ p.2 := hb₃_H p hp
        rw [hp0, inner_zero_left] at hb_le ⊢
        exact hb_le
      · have hp_mem : p ∈ planes_t :=
          hGluePlanes t ht v₀ hv₀_in_t H_star hH_star p hp hp0
        obtain ⟨i_p, hi_p, hp_eq⟩ := List.mem_iff_getElem.mp hp_mem
        let idx_p : Fin planes_t.length := ⟨i_p, hi_p⟩
        have hidx_eq : planes_t[idx_p.val]'idx_p.isLt = p := hp_eq
        have hτ₃_ne2 : τ₃ idx_p ≠ 2 := by
          intro hEq2
          have hsign_eq : arrPtSign planes_t b₃ idx_p = 2 := by
            rw [hb₃_rel.2]
            exact hEq2
          dsimp only [arrPtSign] at hsign_eq
          rw [hidx_eq] at hsign_eq
          have hb_le : inner ℝ p.1 b₃ ≤ p.2 := hb₃_H p hp
          rcases lt_or_eq_of_le hb_le with hlt | heq
          · rw [if_pos hlt] at hsign_eq
            exact absurd hsign_eq (by decide)
          · have hnlt : ¬ (inner ℝ p.1 b₃ < p.2) := not_lt_of_ge (le_of_eq heq.symm)
            rw [if_neg hnlt, if_pos heq] at hsign_eq
            exact absurd hsign_eq (by decide)
        have hx_le := (hx.2 idx_p).1 hτ₃_ne2
        rwa [hidx_eq] at hx_le
    have hAffDecomp : ∀ y : R3, A_star y = A_star.linear y + A_star 0 := fun y => by
      simpa only [vadd_eq_add, add_zero] using A_star.map_vadd (0 : R3) y
    have hVertStar : ∀ v ∈ tetFinset q,
        K_raw.starPos u (idx_t v) = A_star.linear (K_t.pos v) + A_star 0 := by
      intro v hv
      rw [hStarPos_eq (idx_t v), hBase_idx' v]
      have hpos_cell : K_t.pos v ∈ polyCellSet H_star :=
        hFaceSubCell (hVertsInFace v hv)
      have hA_v : (φ_star v₀ ∘ zhStdTetEmbed M.n t) (K_t.pos v) = A_star (K_t.pos v) :=
        hEq_A hpos_cell
      exact hA_v.trans (hAffDecomp (K_t.pos v))
    have hStarGeom_w : K_raw.starGeom u w = φ_star v₀ (K_raw.baseMap w) := by
      change ∑ i : Fin K_raw.n, (w i) • K_raw.starPos u i = _
      rw [hSumRed (K_raw.starPos u)]
      have hcongr : ∑ v ∈ tetFinset q, (w (idx_t v)) • K_raw.starPos u (idx_t v) =
          ∑ v ∈ tetFinset q, (w (idx_t v)) • (A_star.linear (K_t.pos v) + A_star 0) :=
        Finset.sum_congr rfl fun v hv => by rw [hVertStar v hv]
      rw [hcongr]
      simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hw_q_sum, one_smul,
        ← map_smul, ← map_sum]
      change A_star.linear y_w + A_star 0 = _
      rw [← hAffDecomp y_w, hBaseMap_w]
      exact (hEq_A (hFaceSubCell hy_w_face)).symm
    exact ⟨hBaseInStar, hStarGeom_w⟩
  
  have hStarSubCarr : K_raw.closedStar u ⊆ K_raw.carrier := by
    rintro w ⟨q', hq', _, hw⟩
    exact ⟨q', hq', hw⟩
  have hInjStar : Set.InjOn (K_raw.starGeom u) (K_raw.closedStar u) := by
    intro w₁ hw₁ w₂ hw₂ hEq
    obtain ⟨hb₁, hs₁⟩ := hStarBridge w₁ hw₁
    obtain ⟨hb₂, hs₂⟩ := hStarBridge w₂ hw₂
    have hφ_eq : φ_star v₀ (K_raw.baseMap w₁) = φ_star v₀ (K_raw.baseMap w₂) := by
      rw [← hs₁, ← hs₂, hEq]
    exact hInjBase (hStarSubCarr hw₁) (hStarSubCarr hw₂) (hInj_φ hb₁ hb₂ hφ_eq)
  have hCompSimp : ∀ s : Finset (Fin K_raw.n), IsCompact (simplexCarrier K_raw.n s) := by
    intro s
    have hCompBox : IsCompact (Set.univ.pi (fun _ : Fin K_raw.n => Set.Icc (0 : ℝ) 1)) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hEq : simplexCarrier K_raw.n s =
        ((⋂ i : Fin K_raw.n, {w : Fin K_raw.n → ℝ | 0 ≤ w i}) ∩
         {w : Fin K_raw.n → ℝ | ∑ i : Fin K_raw.n, w i = 1}) ∩
        (⋂ i : Fin K_raw.n, if i ∈ s then Set.univ else {w : Fin K_raw.n → ℝ | w i = 0}) := by
      ext w
      simp only [simplexCarrier, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, and_assoc]
      refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun i => ?_
      by_cases hi : i ∈ s <;> simp [hi]
    have hClosed : IsClosed (simplexCarrier K_raw.n s) := by
      rw [hEq]
      refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i)
          continuous_const)).inter
        (isClosed_iInter fun i => ?_)
      split_ifs
      · exact isClosed_univ
      · exact isClosed_eq (continuous_apply i) continuous_const
    refine IsCompact.of_isClosed_subset hCompBox hClosed ?_
    intro w hw i _
    refine ⟨hw.1 i, ?_⟩
    rw [← hw.2.1]
    exact Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
  have hCompCarr : IsCompact K_raw.carrier := by
    have hCarrEq : K_raw.carrier =
        ⋃ q' ∈ K_raw.tets.toFinset, simplexCarrier K_raw.n (tetFinset q') := by
      ext w
      simp [ZHLoopMan3.carrier, List.mem_toFinset]
    rw [hCarrEq]
    exact K_raw.tets.toFinset.isCompact_biUnion fun q' _ => hCompSimp (tetFinset q')
  let Z_u : Set (Fin K_raw.n → ℝ) := K_raw.carrier ∩ {w | w u = 0}
  have hCompZu : IsCompact Z_u :=
    hCompCarr.inter_right (isClosed_eq (continuous_apply u) continuous_const)
  have hContBase : Continuous K_raw.baseMap := by
    unfold ZHLoopMan3.baseMap
    exact continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).smul continuous_const
  let F_u : Set (Fin M.n → ℝ) := K_raw.baseMap '' Z_u
  have hClosedFu : IsClosed F_u := (hCompZu.image hContBase).isClosed
  have hz_not_Fu : z_u ∈ F_uᶜ := by
    rintro ⟨w, ⟨hw_carr, hwu0⟩, hw_eq⟩
    have hw_eu : w = e_u := hInjBase hw_carr he_u_carr (hw_eq.trans hBase_eu.symm)
    have hwu1 : w u = 1 := by
      rw [hw_eu]
      dsimp only [e_u]
      rw [Pi.single_eq_same]
    change w u = 0 at hwu0
    linarith
  obtain ⟨δ_U, hδ_U_pos, hBall_Fu⟩ :=
    Metric.isOpen_iff.mp hClosedFu.isOpen_compl z_u hz_not_Fu
  have hNear : ∀ z ∈ C₀, dist z z_u < δ_U →
      φ_star v₀ z ∈ K_raw.starGeom u '' (K_raw.closedStar u) := by
    intro z hz_C₀ hdist
    have hz_img : z ∈ K_raw.baseMap '' K_raw.carrier := hSurjBase ▸ hz_C₀
    obtain ⟨w, hw_carr, rfl⟩ := hz_img
    have hw_not_Fu : K_raw.baseMap w ∉ F_u :=
      hBall_Fu (Metric.mem_ball.mpr hdist)
    have hwu_ne : w u ≠ 0 := fun hwu0 =>
      hw_not_Fu ⟨w, ⟨hw_carr, hwu0⟩, rfl⟩
    obtain ⟨q', hq'_mem, hw_q'⟩ := hw_carr
    have hu_q' : u ∈ tetFinset q' := by
      by_contra hnu
      exact hwu_ne (hw_q'.2.2 u hnu)
    have hw_star : w ∈ K_raw.closedStar u := ⟨q', hq'_mem, hu_q', hw_q'⟩
    exact ⟨w, hw_star, (hStarBridge w hw_star).2⟩
  have hLoc := hLoc_star z_u hz_u_C₀ v₀ hv₀_pos
  refine ⟨hInjStar, ?_, ?_⟩
  · intro hz_int
    obtain ⟨r, hr_pos, hr_ball⟩ := hLoc.1 hz_int δ_U hδ_U_pos
    refine ⟨r, hr_pos, ?_⟩
    intro x hx
    rw [hp_u_eq] at hx
    obtain ⟨z, hz_C₀, hdist, _, _, hφz⟩ := hr_ball x hx
    rw [← hφz]
    exact hNear z hz_C₀ hdist
  · intro hz_bdry
    obtain ⟨hp_u2, hBdry_star, hHalfBall⟩ := hLoc.2 hz_bdry
    refine ⟨hp_u2, ?_, ?_⟩
    · intro w hw
      obtain ⟨hb_w, hs_w⟩ := hStarBridge w hw
      rw [hs_w]
      exact hBdry_star (K_raw.baseMap w) hb_w
    · obtain ⟨r, hr_pos, hr_half⟩ := hHalfBall δ_U hδ_U_pos
      refine ⟨r, hr_pos, ?_⟩
      rintro x ⟨hx_ball, hx2_nn⟩
      rw [hp_u_eq] at hx_ball
      obtain ⟨z, hz_C₀, hdist, _, hφz⟩ := hr_half x hx_ball hx2_nn
      rw [← hφz]
      exact hNear z hz_C₀ hdist


theorem zh_global_arrangement_flag_refinement : (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
    ∀ (M : ZHCombMan3)
      (T₀ : List (Fin M.n × Fin M.n × Fin M.n × Fin M.n))
      (C₀ : Set (Fin M.n → ℝ))
      (φ_star : Fin M.n → (Fin M.n → ℝ) → R3)
      (cells_vt : Fin M.n → (Fin M.n × Fin M.n × Fin M.n × Fin M.n) → List PolyCell3)
      (δ_mesh : ℝ),
      ZHClopenStarChartSpec M T₀ C₀ φ_star cells_vt →
      0 < δ_mesh →
      ∃ K_raw : ZHLoopMan3 M.n,
        ZHRawStarRefinementSpec M C₀ δ_mesh K_raw :=
by
  intro hArrPoset M T₀ C₀ φ_star cells_vt δ_mesh hClopen hδ
  have hGlue : ZHRefLocalGlueSpec M T₀ φ_star cells_vt δ_mesh :=
    zh_ref_local_chambers_and_bary_glue hArrPoset M T₀ C₀ φ_star cells_vt δ_mesh hClopen hδ
  obtain ⟨hNe, hNodup, hCard4, hCover, hInjBase, hSurjBase, hMesh⟩ :=
    zh_ref_tets_carrier_bij_and_mesh hArrPoset M T₀ C₀ φ_star cells_vt δ_mesh hClopen hδ hGlue
  have hOri :=
    zh_ref_coherent_face_orientation hArrPoset M T₀ C₀ φ_star cells_vt δ_mesh hClopen hδ hGlue hNodup
  have hStar :=
    zh_ref_star_chart_affinity_and_balls hArrPoset M T₀ C₀ φ_star cells_vt δ_mesh hClopen hδ hGlue
      hCover hInjBase hSurjBase
  exact ⟨zhRefBuildRaw M T₀ φ_star cells_vt δ_mesh,
    hNe, hNodup, hCard4, hCover, hOri, hInjBase, hSurjBase, hMesh, hStar⟩

