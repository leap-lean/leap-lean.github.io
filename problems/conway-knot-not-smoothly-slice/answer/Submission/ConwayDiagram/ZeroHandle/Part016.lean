import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part27
import Submission.ConwayDiagram.ZeroHandle.Part015

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem zh_vertical_seam_pa_pairing_extract : ∀ (N_base : ℕ) (M_carr M_bdry O_B : Set (Fin N_base → ℝ))
      (V : ZHLoopMan3 N_base)
      (F₁ : R3 → (Fin V.n → ℝ))
      (remPairs : List (List (ℝ × ℝ) × List (ℝ × ℝ))),
      ZHImmersedDiskBicollar O_B M_bdry V F₁ []
        ((vertArc2D (1 / 2), vertArc2D (-1 / 2)) :: remPairs) →
      ∃ (σ_ori : ℝ) (ys zs : List ℝ) (ψ : ℝ → ℝ),
        (σ_ori = 1 ∨ σ_ori = -1) ∧
        2 ≤ ys.length ∧
        zs.length = ys.length ∧
        (∀ h0 : 0 < ys.length, ∀ hL : ys.length - 1 < ys.length,
          ys[0]'h0 = -1 ∧ ys[ys.length - 1]'hL = 1) ∧
        (∀ h0 : 0 < zs.length, ∀ hL : zs.length - 1 < zs.length,
          zs[0]'h0 = -1 ∧ zs[zs.length - 1]'hL = 1) ∧
        (∀ (k : ℕ) (hk : k + 1 < ys.length),
          ys[k]'(Nat.lt_of_succ_lt hk) < ys[k + 1]'hk) ∧
        (∀ (k : ℕ) (hk : k + 1 < zs.length),
          zs[k]'(Nat.lt_of_succ_lt hk) < zs[k + 1]'hk) ∧
        (∀ (k : ℕ) (hkY : k + 1 < ys.length) (hkZ : k + 1 < zs.length) (α : ℝ),
          α ∈ Set.Icc (0 : ℝ) 1 →
          ψ ((1 - α) * (ys[k]'(Nat.lt_of_succ_lt hkY)) + α * (ys[k + 1]'hkY)) =
            (1 - α) * (zs[k]'(Nat.lt_of_succ_lt hkZ)) + α * (zs[k + 1]'hkZ)) ∧
        (∀ y ∈ Set.Icc (-1 : ℝ) 1,
          F₁ (mkCubePt (-1 / 2, ψ y) 0) = F₁ (mkCubePt (1 / 2, σ_ori * y) 0)) :=
by
  classical
  intro N_base M_carr M_bdry O_B V F₁ remPairs hImm
  rcases hImm with ⟨hContF, _hMapsF, ⟨cells, hPart, hAffF⟩, hBdryF, _hRimF, _hEssF, _hLocF,
    hNoTriple, hCurves⟩
  obtain ⟨_hPropR, _hPropL, hPairRL, hPairLR⟩ :=
    hCurves.2.1 (vertArc2D (1 / 2), vertArc2D (-1 / 2)) List.mem_cons_self
  have hVertSet : ∀ x₀ : ℝ,
      polyArcSet2D (vertArc2D x₀) = {p : ℝ × ℝ | p.1 = x₀ ∧ p.2 ∈ Set.Icc (-1 : ℝ) 1} := by
    intro x₀
    ext ⟨px, py⟩
    simp only [polyArcSet2D, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨i, hp⟩
      have hi0 : i.val = 0 := by
        have hi_lt : i.val < (vertArc2D x₀).length - 1 := i.isLt
        dsimp [vertArc2D] at hi_lt
        omega
      have hp_seg : (px, py) ∈ segment ℝ (x₀, (-1 : ℝ)) (x₀, (1 : ℝ)) := by
        simpa [vertArc2D, hi0] using hp
      rw [segment] at hp_seg
      rcases hp_seg with ⟨a, b, ha, hb, hab, hcomb⟩
      have hx : a * x₀ + b * x₀ = px := congrArg Prod.fst hcomb
      have hy : a * (-1 : ℝ) + b * 1 = py := congrArg Prod.snd hcomb
      refine ⟨?_, by linarith, by linarith⟩
      calc px = (a + b) * x₀ := by linarith
        _ = x₀ := by rw [hab, one_mul]
    · rintro ⟨rfl, hy_lo, hy_hi⟩
      refine ⟨⟨0, by dsimp [vertArc2D]; omega⟩, ?_⟩
      change (px, py) ∈ segment ℝ (px, (-1 : ℝ)) (px, (1 : ℝ))
      rw [segment]
      refine ⟨(1 - py) / 2, (1 + py) / 2, by linarith, by linarith, by ring, ?_⟩
      ext <;> dsimp <;> ring

  let I₁ : Set ℝ := Set.Icc (-1 : ℝ) 1
  let mkL : ℝ → R3 := fun z => mkCubePt (-1 / 2, z) 0
  let mkR : ℝ → R3 := fun w => mkCubePt (1 / 2, w) 0
  let g_L : ℝ → (Fin V.n → ℝ) := fun z => F₁ (mkL z)
  let g_R : ℝ → (Fin V.n → ℝ) := fun w => F₁ (mkR w)
  have hCont_mkL : Continuous mkL := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> dsimp [mkL, mkCubePt, BraidClosure.mkR3]
    · exact continuous_const
    · exact continuous_id
    · exact continuous_const
  have hCont_mkR : Continuous mkR := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> dsimp [mkR, mkCubePt, BraidClosure.mkR3]
    · exact continuous_const
    · exact continuous_id
    · exact continuous_const
  have hSqL : ∀ z ∈ I₁, ((-1 / 2 : ℝ), z) ∈ closedSquare2 1 :=
    fun _ hz => ⟨by norm_num, abs_le.mpr ⟨hz.1, hz.2⟩⟩
  have hSqR : ∀ w ∈ I₁, ((1 / 2 : ℝ), w) ∈ closedSquare2 1 :=
    fun _ hw => ⟨by norm_num, abs_le.mpr ⟨hw.1, hw.2⟩⟩
  have hMaps_mkL : Set.MapsTo mkL I₁ (closedCube3 1) := by
    intro z hz i
    fin_cases i
    · change |(-1 / 2 : ℝ)| ≤ 1; norm_num
    · change |z| ≤ 1; exact abs_le.mpr ⟨hz.1, hz.2⟩
    · change |(0 : ℝ)| ≤ 1; norm_num
  have hMaps_mkR : Set.MapsTo mkR I₁ (closedCube3 1) := by
    intro w hw i
    fin_cases i
    · change |(1 / 2 : ℝ)| ≤ 1; norm_num
    · change |w| ≤ 1; exact abs_le.mpr ⟨hw.1, hw.2⟩
    · change |(0 : ℝ)| ≤ 1; norm_num
  have hContL : ContinuousOn g_L I₁ := hContF.comp hCont_mkL.continuousOn hMaps_mkL
  have hContR : ContinuousOn g_R I₁ := hContF.comp hCont_mkR.continuousOn hMaps_mkR

  have hR_to_L : ∀ w ∈ I₁, ∃ z ∈ I₁, g_R w = g_L z := by
    intro w hw
    have hp : ((1 / 2 : ℝ), w) ∈ polyArcSet2D (vertArc2D (1 / 2)) := by
      rw [hVertSet (1 / 2)]
      exact ⟨rfl, hw⟩
    obtain ⟨⟨qx, qz⟩, hq, hEq⟩ := hPairRL (1 / 2, w) hp
    rw [hVertSet (-1 / 2)] at hq
    rcases hq with ⟨rfl, hqz⟩
    exact ⟨qz, hqz, hEq⟩
  have hL_to_R : ∀ z ∈ I₁, ∃ w ∈ I₁, g_R w = g_L z := by
    intro z hz
    have hq : ((-1 / 2 : ℝ), z) ∈ polyArcSet2D (vertArc2D (-1 / 2)) := by
      rw [hVertSet (-1 / 2)]
      exact ⟨rfl, hz⟩
    obtain ⟨⟨px, pw⟩, hp, hEq⟩ := hPairLR (-1 / 2, z) hq
    rw [hVertSet (1 / 2)] at hp
    rcases hp with ⟨rfl, hpw⟩
    exact ⟨pw, hpw, hEq⟩
  have hR_in_L : ∀ w ∈ I₁, g_R w ∈ g_L '' I₁ := by
    intro w hw
    obtain ⟨z, hz, hEq⟩ := hR_to_L w hw
    exact ⟨z, hz, hEq.symm⟩
  have hInjL : Set.InjOn g_L I₁ := by
    intro z₁ hz₁ z₂ hz₂ hEq12
    obtain ⟨w, hw, hEqRw⟩ := hL_to_R z₁ hz₁
    rcases hNoTriple (-1 / 2, z₁) (hSqL z₁ hz₁) (-1 / 2, z₂) (hSqL z₂ hz₂)
      (1 / 2, w) (hSqR w hw) hEq12 hEqRw.symm with h12 | h13 | h23
    · exact congrArg Prod.snd h12
    · exfalso; have := congrArg Prod.fst h13; norm_num at this
    · exfalso; have := congrArg Prod.fst h23; norm_num at this
  have hInjR : Set.InjOn g_R I₁ := by
    intro w₁ hw₁ w₂ hw₂ hEq12
    obtain ⟨z, hz, hEqRz⟩ := hR_to_L w₁ hw₁
    rcases hNoTriple (1 / 2, w₁) (hSqR w₁ hw₁) (1 / 2, w₂) (hSqR w₂ hw₂)
      (-1 / 2, z) (hSqL z hz) hEq12 hEqRz with h12 | h13 | h23
    · exact congrArg Prod.snd h12
    · exfalso; have := congrArg Prod.fst h13; norm_num at this
    · exfalso; have := congrArg Prod.fst h23; norm_num at this

  let f_L : ↥I₁ → ↥(g_L '' I₁) := fun z => ⟨g_L z.1, ⟨z.1, z.2, rfl⟩⟩
  have hCont_fL : Continuous f_L :=
    Continuous.subtype_mk (hContL.comp_continuous continuous_subtype_val (fun z => z.2)) _
  have hBij_fL : Function.Bijective f_L := by
    refine ⟨?_, ?_⟩
    · intro z₁ z₂ hEq
      exact Subtype.ext (hInjL z₁.2 z₂.2 (congrArg Subtype.val hEq))
    · rintro ⟨_, z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩
  let e_L : ↥I₁ ≃ ↥(g_L '' I₁) := Equiv.ofBijective f_L hBij_fL
  have hCont_eL : Continuous e_L := by
    have hEq_fn : (e_L : ↥I₁ → ↥(g_L '' I₁)) = f_L := by
      funext z
      exact Equiv.ofBijective_apply f_L hBij_fL z
    rwa [hEq_fn]
  have : CompactSpace ↥I₁ := isCompact_iff_compactSpace.mp isCompact_Icc
  have hCont_eL_symm : Continuous e_L.symm :=
    Continuous.continuous_symm_of_equiv_compact_to_t2 hCont_eL
  let φ_raw : ↥I₁ → ↥I₁ := fun w => e_L.symm ⟨g_R w.1, hR_in_L w.1 w.2⟩
  have hCont_φraw : Continuous φ_raw :=
    hCont_eL_symm.comp
      (Continuous.subtype_mk (hContR.comp_continuous continuous_subtype_val (fun w => w.2)) _)
  have hφ_eq : ∀ w : ↥I₁, g_L (φ_raw w).1 = g_R w.1 := by
    intro w
    have hApp : e_L (φ_raw w) = ⟨g_R w.1, hR_in_L w.1 w.2⟩ :=
      e_L.apply_symm_apply ⟨g_R w.1, hR_in_L w.1 w.2⟩
    have hVal : (f_L (φ_raw w)).1 = g_R w.1 := by
      rw [← Equiv.ofBijective_apply f_L hBij_fL (φ_raw w)]
      exact congrArg Subtype.val hApp
    exact hVal
  have hInj_φraw : Function.Injective φ_raw := by
    intro w₁ w₂ hEq
    apply Subtype.ext
    apply hInjR w₁.2 w₂.2
    rw [← hφ_eq w₁, ← hφ_eq w₂, hEq]

  have hMaxHalf : ∀ (s u : ℝ), |s| = 1 / 2 → (max (|s|) (|u|) = 1 ↔ |u| = 1) := by
    intro s u hs
    rw [hs]
    constructor
    · intro hmax
      rcases max_choice (1 / 2 : ℝ) (|u|) with h1 | h2
      · rw [h1] at hmax; norm_num at hmax
      · rwa [← h2]
    · intro hu
      rw [hu]
      norm_num
  have hAbsEq1 : ∀ u : ℝ, |u| = 1 ↔ (u = 1 ∨ u = -1) := by
    intro u
    constructor
    · intro hu
      rcases le_or_gt 0 u with h0 | h0
      · rw [abs_of_nonneg h0] at hu; exact Or.inl hu
      · rw [abs_of_neg h0] at hu; exact Or.inr (by linarith)
    · rintro (rfl | rfl) <;> norm_num
  have hφ_bdry : ∀ w : ↥I₁, |(φ_raw w).1| = 1 ↔ |w.1| = 1 := by
    intro w
    have hL0 : (mkL (φ_raw w).1) 0 = -1 / 2 := rfl
    have hL1 : (mkL (φ_raw w).1) 1 = (φ_raw w).1 := rfl
    have hR0 : (mkR w.1) 0 = 1 / 2 := rfl
    have hR1 : (mkR w.1) 1 = w.1 := rfl
    have hbL := hBdryF (mkL (φ_raw w).1) (hMaps_mkL (φ_raw w).2)
    have hbR := hBdryF (mkR w.1) (hMaps_mkR w.2)
    rw [hL0, hL1, hMaxHalf (-1 / 2) _ (by norm_num)] at hbL
    rw [hR0, hR1, hMaxHalf (1 / 2) _ (by norm_num)] at hbR
    change g_L (φ_raw w).1 ∈ V.bdryCarrier ↔ _ at hbL
    change g_R w.1 ∈ V.bdryCarrier ↔ _ at hbR
    rw [← hbL, hφ_eq w, hbR]

  let p_pos : ↥I₁ := ⟨1, ⟨by norm_num, by norm_num⟩⟩
  let p_neg : ↥I₁ := ⟨-1, ⟨by norm_num, by norm_num⟩⟩
  have h_pos_abs : |(φ_raw p_pos).1| = 1 := (hφ_bdry p_pos).mpr (by norm_num)
  have h_neg_abs : |(φ_raw p_neg).1| = 1 := (hφ_bdry p_neg).mpr (by norm_num)
  have h_pos_neg_ne : (φ_raw p_pos).1 ≠ (φ_raw p_neg).1 := by
    intro hEq
    have hp_eq : p_pos = p_neg := hInj_φraw (Subtype.ext hEq)
    have h1 : (1 : ℝ) = -1 := congrArg Subtype.val hp_eq
    norm_num at h1
  let σ_ori : ℝ := if (φ_raw p_pos).1 = 1 then 1 else -1
  have hσ_ori : σ_ori = 1 ∨ σ_ori = -1 := by
    dsimp only [σ_ori]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  let clamp1 : ℝ → ℝ := fun t => max (-1) (min 1 t)
  have hClamp_mem : ∀ t : ℝ, clamp1 t ∈ I₁ := fun _ =>
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hClamp_id : ∀ t ∈ I₁, clamp1 t = t := by
    intro t ht
    dsimp only [clamp1]
    rw [min_eq_right ht.2, max_eq_right ht.1]
  have hCont_clamp : Continuous clamp1 :=
    continuous_const.max (continuous_const.min continuous_id)
  let ψ : ℝ → ℝ := fun y => (φ_raw ⟨clamp1 (σ_ori * y), hClamp_mem (σ_ori * y)⟩).1
  have hCont_ψ : Continuous ψ :=
    continuous_subtype_val.comp
      (hCont_φraw.comp
        (Continuous.subtype_mk (hCont_clamp.comp (continuous_const.mul continuous_id)) _))
  have hψ_mem_all : ∀ y : ℝ, ψ y ∈ I₁ := fun _ => (φ_raw _).2
  have hσ_maps : ∀ y ∈ I₁, σ_ori * y ∈ I₁ := by
    intro y hy
    rcases hσ_ori with hσ1 | hσm1
    · rw [hσ1, one_mul]; exact hy
    · rw [hσm1]; exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hψ_I₁_eq : ∀ (y : ℝ) (hy : y ∈ I₁), ψ y = (φ_raw ⟨σ_ori * y, hσ_maps y hy⟩).1 := by
    intro y hy
    exact congrArg (fun u : ↥I₁ => (φ_raw u).1)
      (Subtype.ext (show clamp1 (σ_ori * y) = σ_ori * y from hClamp_id (σ_ori * y) (hσ_maps y hy)))
  have hPair_ψ : ∀ y ∈ I₁, g_L (ψ y) = g_R (σ_ori * y) := by
    intro y hy
    rw [hψ_I₁_eq y hy]
    exact hφ_eq ⟨σ_ori * y, hσ_maps y hy⟩
  have hψ_ends : ψ (-1) = -1 ∧ ψ 1 = 1 := by
    have hm1_in : (-1 : ℝ) ∈ I₁ := ⟨by norm_num, by norm_num⟩
    have h1_in : (1 : ℝ) ∈ I₁ := ⟨by norm_num, by norm_num⟩
    rw [hψ_I₁_eq (-1) hm1_in, hψ_I₁_eq 1 h1_in]
    by_cases hpos1 : (φ_raw p_pos).1 = 1
    · have hσ1 : σ_ori = 1 := by dsimp only [σ_ori]; simp only [hpos1, ↓reduceIte]
      have hneg_m1 : (φ_raw p_neg).1 = -1 := by
        rcases (hAbsEq1 _).mp h_neg_abs with h1 | hm1
        · exact absurd (hpos1.trans h1.symm) h_pos_neg_ne
        · exact hm1
      have h_eq_neg : (⟨σ_ori * (-1 : ℝ), hσ_maps (-1) hm1_in⟩ : ↥I₁) = p_neg :=
        Subtype.ext (show σ_ori * (-1 : ℝ) = -1 by rw [hσ1]; ring)
      have h_eq_pos : (⟨σ_ori * (1 : ℝ), hσ_maps 1 h1_in⟩ : ↥I₁) = p_pos :=
        Subtype.ext (show σ_ori * (1 : ℝ) = 1 by rw [hσ1]; ring)
      rw [h_eq_neg, h_eq_pos]
      exact ⟨hneg_m1, hpos1⟩
    · have hσm1 : σ_ori = -1 := by dsimp only [σ_ori]; simp only [hpos1, ↓reduceIte]
      have hpos_m1 : (φ_raw p_pos).1 = -1 := by
        rcases (hAbsEq1 _).mp h_pos_abs with h1 | hm1
        · exact absurd h1 hpos1
        · exact hm1
      have hneg_1 : (φ_raw p_neg).1 = 1 := by
        rcases (hAbsEq1 _).mp h_neg_abs with h1 | hm1
        · exact h1
        · exact absurd (hpos_m1.trans hm1.symm) h_pos_neg_ne
      have h_eq_pos : (⟨σ_ori * (-1 : ℝ), hσ_maps (-1) hm1_in⟩ : ↥I₁) = p_pos :=
        Subtype.ext (show σ_ori * (-1 : ℝ) = 1 by rw [hσm1]; ring)
      have h_eq_neg : (⟨σ_ori * (1 : ℝ), hσ_maps 1 h1_in⟩ : ↥I₁) = p_neg :=
        Subtype.ext (show σ_ori * (1 : ℝ) = -1 by rw [hσm1]; ring)
      rw [h_eq_pos, h_eq_neg]
      exact ⟨hpos_m1, hneg_1⟩
  have hInj_ψ : Set.InjOn ψ I₁ := by
    intro y₁ hy₁ y₂ hy₂ hEq
    have hR_eq : g_R (σ_ori * y₁) = g_R (σ_ori * y₂) := by
      rw [← hPair_ψ y₁ hy₁, ← hPair_ψ y₂ hy₂, hEq]
    have hσy_eq : σ_ori * y₁ = σ_ori * y₂ :=
      hInjR (hσ_maps y₁ hy₁) (hσ_maps y₂ hy₂) hR_eq
    rcases hσ_ori with hσ1 | hσm1
    · rw [hσ1] at hσy_eq; linarith
    · rw [hσm1] at hσy_eq; linarith
  have hStrictMono_ψ : StrictMonoOn ψ I₁ := by
    intro y₁ hy₁ y₂ hy₂ hlt
    by_contra hnot
    have hle : ψ y₂ ≤ ψ y₁ := not_lt.mp hnot
    have h_in_Icc : ψ y₂ ∈ Set.Icc (ψ (-1)) (ψ y₁) :=
      ⟨by rw [hψ_ends.1]; exact (hψ_mem_all y₂).1, hle⟩
    obtain ⟨w, hw_Icc, hw_eq⟩ :=
      intermediate_value_Icc hy₁.1 hCont_ψ.continuousOn h_in_Icc
    have hw_I₁ : w ∈ I₁ := ⟨hw_Icc.1, le_trans hw_Icc.2 hy₁.2⟩
    have hwy₂ : w = y₂ := hInj_ψ hw_I₁ hy₂ hw_eq
    linarith [hw_Icc.2]

  have hClosedCell : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    induction H with
    | nil =>
      have hUniv : polyCellSet [] = Set.univ := by ext x; simp [polyCellSet]
      rw [hUniv]
      exact isClosed_univ
    | cons p ps ih =>
      have hInter : polyCellSet (p :: ps) = {x : R3 | inner ℝ p.1 x ≤ p.2} ∩ polyCellSet ps := by
        ext x
        simp [polyCellSet]
      rw [hInter]
      exact (isClosed_le (continuous_const.inner continuous_id) continuous_const).inter ih
  have hConvCell : ∀ H : PolyCell3, Convex ℝ (polyCellSet H) := by
    intro H x hx y hy a b ha hb hab p hp
    have hx_p : inner ℝ p.1 x ≤ p.2 := hx p hp
    have hy_p : inner ℝ p.1 y ≤ p.2 := hy p hp
    calc inner ℝ p.1 (a • x + b • y)
        = a * inner ℝ p.1 x + b * inner ℝ p.1 y := by
          rw [inner_add_right, inner_smul_right, inner_smul_right]
      _ ≤ a * p.2 + b * p.2 :=
          add_le_add (mul_le_mul_of_nonneg_left hx_p ha) (mul_le_mul_of_nonneg_left hy_p hb)
      _ = (a + b) * p.2 := by ring
      _ = p.2 := by rw [hab, one_mul]
  have hMkAffine : ∀ (x₀ u₀ u₁ a b : ℝ), a + b = 1 →
      mkCubePt (x₀, a * u₀ + b * u₁) 0 = a • mkCubePt (x₀, u₀) 0 + b • mkCubePt (x₀, u₁) 0 := by
    intro x₀ u₀ u₁ a b hab
    ext i
    fin_cases i <;> simp [mkCubePt, BraidClosure.mkR3]
    calc x₀ = (a + b) * x₀ := by rw [hab, one_mul]
      _ = a * x₀ + b * x₀ := by ring

  let I_L : PolyCell3 → Set ℝ := fun H => {z : ℝ | mkL z ∈ polyCellSet H}
  let I_R : PolyCell3 → Set ℝ := fun H' => {y : ℝ | mkR (σ_ori * y) ∈ polyCellSet H'}
  have hClosedIL : ∀ H : PolyCell3, IsClosed (I_L H) :=
    fun H => (hClosedCell H).preimage hCont_mkL
  have hClosedIR : ∀ H' : PolyCell3, IsClosed (I_R H') :=
    fun H' => (hClosedCell H').preimage (hCont_mkR.comp (continuous_const.mul continuous_id))
  have hConvIL : ∀ H : PolyCell3, Convex ℝ (I_L H) := by
    intro H z₁ hz₁ z₂ hz₂ a b ha hb hab
    change mkCubePt (-1 / 2, a * z₁ + b * z₂) 0 ∈ polyCellSet H
    rw [hMkAffine (-1 / 2) z₁ z₂ a b hab]
    exact hConvCell H hz₁ hz₂ ha hb hab
  have hConvIR : ∀ H' : PolyCell3, Convex ℝ (I_R H') := by
    intro H' y₁ hy₁ y₂ hy₂ a b ha hb hab
    change mkCubePt (1 / 2, σ_ori * (a * y₁ + b * y₂)) 0 ∈ polyCellSet H'
    rw [show σ_ori * (a * y₁ + b * y₂) = a * (σ_ori * y₁) + b * (σ_ori * y₂) by ring,
        hMkAffine (1 / 2) (σ_ori * y₁) (σ_ori * y₂) a b hab]
    exact hConvCell H' hy₁ hy₂ ha hb hab

  let J : PolyCell3 → PolyCell3 → Set ℝ :=
    fun H H' => {y : ℝ | y ∈ I₁ ∧ ψ y ∈ I_L H ∧ y ∈ I_R H'}
  have hClosedJ : ∀ H H' : PolyCell3, IsClosed (J H H') :=
    fun H H' => isClosed_Icc.inter (((hClosedIL H).preimage hCont_ψ).inter (hClosedIR H'))
  have hCompJ : ∀ H H' : PolyCell3, IsCompact (J H H') :=
    fun H H' => IsCompact.of_isClosed_subset isCompact_Icc (hClosedJ H H') (fun _ hy => hy.1)
  have hOrdJ : ∀ H H' : PolyCell3, (J H H').OrdConnected := by
    intro H H'
    refine ⟨fun a ha b hb y hy => ?_⟩
    have hy_I₁ : y ∈ I₁ := ⟨le_trans ha.1.1 hy.1, le_trans hy.2 hb.1.2⟩
    have hy_IR : y ∈ I_R H' := (hConvIR H').ordConnected.out ha.2.2 hb.2.2 hy
    have hψ_mono := hStrictMono_ψ.monotoneOn
    have hψ_Icc : ψ y ∈ Set.Icc (ψ a) (ψ b) :=
      ⟨hψ_mono ha.1 hy_I₁ hy.1, hψ_mono hy_I₁ hb.1 hy.2⟩
    have hy_IL : ψ y ∈ I_L H := (hConvIL H).ordConnected.out ha.2.1 hb.2.1 hψ_Icc
    exact ⟨hy_I₁, hy_IL, hy_IR⟩
  have hJ_Icc : ∀ (H H' : PolyCell3), (J H H').Nonempty →
      sInf (J H H') ∈ J H H' ∧
      sSup (J H H') ∈ J H H' ∧
      J H H' = Set.Icc (sInf (J H H')) (sSup (J H H')) := by
    intro H H' hNe
    obtain ⟨hInf_mem, hInf_lb⟩ := (hCompJ H H').isLeast_sInf hNe
    obtain ⟨hSup_mem, hSup_ub⟩ := (hCompJ H H').isGreatest_sSup hNe
    refine ⟨hInf_mem, hSup_mem, Set.Subset.antisymm ?_ ?_⟩
    · intro y hy
      exact ⟨hInf_lb hy, hSup_ub hy⟩
    · exact (hOrdJ H H').out hInf_mem hSup_mem
  have hCoverJ : ∀ y ∈ I₁, ∃ H ∈ cells, ∃ H' ∈ cells, y ∈ J H H' := by
    intro y hy
    have hL_cube : mkL (ψ y) ∈ closedCube3 1 := hMaps_mkL (hψ_mem_all y)
    have hR_cube : mkR (σ_ori * y) ∈ closedCube3 1 := hMaps_mkR (hσ_maps y hy)
    rw [hPart.2.2] at hL_cube hR_cube
    obtain ⟨H, hH, hyL⟩ := hL_cube
    obtain ⟨H', hH', hyR⟩ := hR_cube
    exact ⟨H, hH, H', hH', hy, hyL, hyR⟩

  let cellKnots : PolyCell3 → PolyCell3 → List ℝ :=
    fun H H' => if (J H H').Nonempty then [sInf (J H H'), sSup (J H H')] else []
  let rawKnots : List ℝ :=
    [(-1 : ℝ), 1] ++ cells.flatMap (fun H => cells.flatMap (fun H' => cellKnots H H'))
  let S_knots : Finset ℝ := rawKnots.toFinset
  let ys : List ℝ := S_knots.sort (· ≤ ·)
  let zs : List ℝ := ys.map ψ

  have hS_sub : ∀ u ∈ S_knots, u ∈ I₁ := by
    intro u hu
    rw [List.mem_toFinset] at hu
    simp only [rawKnots, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap] at hu
    rcases hu with (rfl | rfl) | ⟨H, _, H', _, hck⟩
    · exact ⟨by norm_num, by norm_num⟩
    · exact ⟨by norm_num, by norm_num⟩
    · dsimp only [cellKnots] at hck
      split_ifs at hck with hNe
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hck
        rcases hck with rfl | rfl
        · exact ((hJ_Icc H H' hNe).1).1
        · exact ((hJ_Icc H H' hNe).2.1).1
      · simp at hck
  have hm1_S : (-1 : ℝ) ∈ S_knots := by
    rw [List.mem_toFinset]
    exact List.mem_append_left _ List.mem_cons_self
  have h1_S : (1 : ℝ) ∈ S_knots := by
    rw [List.mem_toFinset]
    exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hLenY2 : 2 ≤ ys.length := by
    have hCard : 1 < S_knots.card :=
      Finset.one_lt_card_iff.mpr ⟨-1, 1, hm1_S, h1_S, by norm_num⟩
    have hLenEqCard : ys.length = S_knots.card := S_knots.length_sort (· ≤ ·)
    omega
  have hLenZY : zs.length = ys.length := List.length_map ψ
  have hPairwiseY : ys.Pairwise (· ≤ ·) := S_knots.pairwise_sort (· ≤ ·)
  have hNodupY : ys.Nodup := S_knots.sort_nodup (· ≤ ·)
  have hStrictY : ∀ (i j : ℕ) (hi : i < ys.length) (hj : j < ys.length),
      i < j → ys[i]'hi < ys[j]'hj := by
    intro i j hi hj hij
    have hle : ys[i]'hi ≤ ys[j]'hj := by
      simpa using hPairwiseY.rel_get_of_lt (a := ⟨i, hi⟩) (b := ⟨j, hj⟩) hij
    have hne : ys[i]'hi ≠ ys[j]'hj := by
      intro hEq
      have hij_eq : i = j := (hNodupY.getElem_inj_iff (hi := hi) (hj := hj)).mp hEq
      omega
    exact lt_of_le_of_ne hle hne
  have hLeY : ∀ (i j : ℕ) (hi : i < ys.length) (hj : j < ys.length),
      i ≤ j → ys[i]'hi ≤ ys[j]'hj := by
    intro i j hi hj hij
    rcases lt_or_eq_of_le hij with hlt | rfl
    · exact le_of_lt (hStrictY i j hi hj hlt)
    · exact le_rfl
  have hElemY_I₁ : ∀ (i : ℕ) (hi : i < ys.length), ys[i]'hi ∈ I₁ := by
    intro i hi
    have hmem_ys : ys[i]'hi ∈ ys := List.getElem_mem hi
    have hmem_S : ys[i]'hi ∈ S_knots := (S_knots.mem_sort (· ≤ ·)).mp hmem_ys
    exact hS_sub _ hmem_S

  have hEndsY : ∀ (h0 : 0 < ys.length) (hL : ys.length - 1 < ys.length),
      ys[0]'h0 = -1 ∧ ys[ys.length - 1]'hL = 1 := by
    intro h0 hL
    have hm1_ys : (-1 : ℝ) ∈ ys := (S_knots.mem_sort (· ≤ ·)).mpr hm1_S
    have h1_ys : (1 : ℝ) ∈ ys := (S_knots.mem_sort (· ≤ ·)).mpr h1_S
    obtain ⟨i₀, hi₀, hi₀_eq⟩ := List.mem_iff_getElem.mp hm1_ys
    obtain ⟨i₁, hi₁, hi₁_eq⟩ := List.mem_iff_getElem.mp h1_ys
    refine ⟨?_, ?_⟩
    · by_cases hpos : 0 < i₀
      · exfalso
        have hlt := hStrictY 0 i₀ h0 hi₀ hpos
        have hlo := (hElemY_I₁ 0 h0).1
        linarith [hi₀_eq]
      · have hi₀_0 : i₀ = 0 := by omega
        subst hi₀_0
        exact hi₀_eq
    · by_cases hlt_last : i₁ < ys.length - 1
      · exfalso
        have hlt := hStrictY i₁ (ys.length - 1) hi₁ hL hlt_last
        have hhi := (hElemY_I₁ (ys.length - 1) hL).2
        linarith [hi₁_eq]
      · have hi₁_last : i₁ = ys.length - 1 := by omega
        subst hi₁_last
        exact hi₁_eq
  have hEndsZ : ∀ (h0 : 0 < zs.length) (hL : zs.length - 1 < zs.length),
      zs[0]'h0 = -1 ∧ zs[zs.length - 1]'hL = 1 := by
    intro h0 hL
    have h0Y : 0 < ys.length := by omega
    have hLY : ys.length - 1 < ys.length := by omega
    obtain ⟨hy0, hyL⟩ := hEndsY h0Y hLY
    refine ⟨?_, ?_⟩
    · dsimp only [zs]
      rw [List.getElem_map, hy0, hψ_ends.1]
    · dsimp only [zs]
      simp only [List.getElem_map, List.length_map, hyL, hψ_ends.2]
  have hMonoY : ∀ (k : ℕ) (hk : k + 1 < ys.length),
      ys[k]'(Nat.lt_of_succ_lt hk) < ys[k + 1]'hk :=
    fun k hk => hStrictY k (k + 1) (Nat.lt_of_succ_lt hk) hk (Nat.lt_succ_self k)
  have hMonoZ : ∀ (k : ℕ) (hk : k + 1 < zs.length),
      zs[k]'(Nat.lt_of_succ_lt hk) < zs[k + 1]'hk := by
    intro k hk
    have hkY : k + 1 < ys.length := by omega
    have hkY0 : k < ys.length := Nat.lt_of_succ_lt hkY
    have hz0 : zs[k]'(Nat.lt_of_succ_lt hk) = ψ (ys[k]'hkY0) := by
      dsimp only [zs]; rw [List.getElem_map]
    have hz1 : zs[k + 1]'hk = ψ (ys[k + 1]'hkY) := by
      dsimp only [zs]; rw [List.getElem_map]
    rw [hz0, hz1]
    exact hStrictMono_ψ (hElemY_I₁ k hkY0) (hElemY_I₁ (k + 1) hkY) (hMonoY k hkY)

  have hAff_ψ : ∀ (k : ℕ) (hkY : k + 1 < ys.length) (hkZ : k + 1 < zs.length) (α : ℝ),
      α ∈ Set.Icc (0 : ℝ) 1 →
      ψ ((1 - α) * (ys[k]'(Nat.lt_of_succ_lt hkY)) + α * (ys[k + 1]'hkY)) =
        (1 - α) * (zs[k]'(Nat.lt_of_succ_lt hkZ)) + α * (zs[k + 1]'hkZ) := by
    intro k hkY hkZ α hα
    have hkY0 : k < ys.length := Nat.lt_of_succ_lt hkY
    set u₀ : ℝ := ys[k]'hkY0
    set u₁ : ℝ := ys[k + 1]'hkY
    have hu₀_I₁ : u₀ ∈ I₁ := hElemY_I₁ k hkY0
    have hu₁_I₁ : u₁ ∈ I₁ := hElemY_I₁ (k + 1) hkY
    have hu_lt : u₀ < u₁ := hMonoY k hkY
    let m : ℝ := (u₀ + u₁) / 2
    have hm_gt : u₀ < m := by dsimp [m]; linarith
    have hm_lt : m < u₁ := by dsimp [m]; linarith
    have hm_I₁ : m ∈ I₁ := ⟨by linarith [hu₀_I₁.1], by linarith [hu₁_I₁.2]⟩
    obtain ⟨H, hH, H', hH', hm_J⟩ := hCoverJ m hm_I₁
    have hNe_J : (J H H').Nonempty := ⟨m, hm_J⟩
    obtain ⟨_hInf_J, _hSup_J, hJ_eq⟩ := hJ_Icc H H' hNe_J
    set a : ℝ := sInf (J H H')
    set b : ℝ := sSup (J H H')
    have hm_ab : m ∈ Set.Icc a b := by rwa [← hJ_eq]
    have ha_S : a ∈ S_knots := by
      rw [List.mem_toFinset]
      refine List.mem_append_right _ ?_
      rw [List.mem_flatMap]
      refine ⟨H, hH, ?_⟩
      rw [List.mem_flatMap]
      refine ⟨H', hH', ?_⟩
      dsimp only [cellKnots]
      simp only [hNe_J, ↓reduceIte]
      exact List.mem_cons_self
    have hb_S : b ∈ S_knots := by
      rw [List.mem_toFinset]
      refine List.mem_append_right _ ?_
      rw [List.mem_flatMap]
      refine ⟨H, hH, ?_⟩
      rw [List.mem_flatMap]
      refine ⟨H', hH', ?_⟩
      dsimp only [cellKnots]
      simp only [hNe_J, ↓reduceIte]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    have ha_ys : a ∈ ys := (S_knots.mem_sort (· ≤ ·)).mpr ha_S
    have hb_ys : b ∈ ys := (S_knots.mem_sort (· ≤ ·)).mpr hb_S
    obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp ha_ys
    obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hb_ys
    have ha_le_u₀ : a ≤ u₀ := by
      by_cases hik : k + 1 ≤ i
      · exfalso
        have hu₁_le_a : u₁ ≤ a := by
          rw [← hi_eq]
          exact hLeY (k + 1) i hkY hi hik
        linarith [hm_ab.1]
      · have hi_le_k : i ≤ k := by omega
        rw [← hi_eq]
        exact hLeY i k hi hkY0 hi_le_k
    have hu₁_le_b : u₁ ≤ b := by
      by_cases hjk : j ≤ k
      · exfalso
        have hb_le_u₀ : b ≤ u₀ := by
          rw [← hj_eq]
          exact hLeY j k hj hkY0 hjk
        linarith [hm_ab.2]
      · have hk1_le_j : k + 1 ≤ j := by omega
        rw [← hj_eq]
        exact hLeY (k + 1) j hkY hj hk1_le_j
    have hSub_J : Set.Icc u₀ u₁ ⊆ J H H' := by
      rw [hJ_eq]
      intro x hx
      exact ⟨le_trans ha_le_u₀ hx.1, le_trans hx.2 hu₁_le_b⟩
    have hu₀_J : u₀ ∈ J H H' := hSub_J ⟨le_rfl, le_of_lt hu_lt⟩
    have hu₁_J : u₁ ∈ J H H' := hSub_J ⟨le_of_lt hu_lt, le_rfl⟩
    have h1α0 : 0 ≤ 1 - α := by linarith [hα.2]
    have hα0 : 0 ≤ α := hα.1
    have hsum1 : (1 - α) + α = 1 := by ring
    let y : ℝ := (1 - α) * u₀ + α * u₁
    have hy_Icc : y ∈ Set.Icc u₀ u₁ := by
      refine ⟨?_, ?_⟩
      · calc u₀ = (1 - α) * u₀ + α * u₀ := by ring
          _ ≤ (1 - α) * u₀ + α * u₁ :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_of_lt hu_lt) hα0)
      · calc (1 - α) * u₀ + α * u₁
          ≤ (1 - α) * u₁ + α * u₁ :=
            add_le_add (mul_le_mul_of_nonneg_left (le_of_lt hu_lt) h1α0) le_rfl
          _ = u₁ := by ring
    have hy_J : y ∈ J H H' := hSub_J hy_Icc
    let z_lin : ℝ := (1 - α) * ψ u₀ + α * ψ u₁
    have hψu₀_I₁ : ψ u₀ ∈ I₁ := hψ_mem_all u₀
    have hψu₁_I₁ : ψ u₁ ∈ I₁ := hψ_mem_all u₁
    have hz_lin_I₁ : z_lin ∈ I₁ := by
      refine ⟨?_, ?_⟩
      · calc (-1 : ℝ) = (1 - α) * (-1) + α * (-1) := by ring
          _ ≤ (1 - α) * ψ u₀ + α * ψ u₁ :=
            add_le_add (mul_le_mul_of_nonneg_left hψu₀_I₁.1 h1α0)
              (mul_le_mul_of_nonneg_left hψu₁_I₁.1 hα0)
      · calc (1 - α) * ψ u₀ + α * ψ u₁
          ≤ (1 - α) * 1 + α * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left hψu₀_I₁.2 h1α0)
              (mul_le_mul_of_nonneg_left hψu₁_I₁.2 hα0)
          _ = 1 := by ring
    have hz_lin_IL : z_lin ∈ I_L H := hConvIL H hu₀_J.2.1 hu₁_J.2.1 h1α0 hα0 hsum1
    obtain ⟨A_H, hEq_H⟩ := (hAffF H hH).1
    obtain ⟨A_H', hEq_H'⟩ := (hAffF H' hH').1
    have hL_aff : g_L z_lin = (1 - α) • g_L (ψ u₀) + α • g_L (ψ u₁) := by
      have hmk_eq : mkL z_lin = AffineMap.lineMap (mkL (ψ u₀)) (mkL (ψ u₁)) α := by
        rw [AffineMap.lineMap_apply_module]
        exact hMkAffine (-1 / 2) (ψ u₀) (ψ u₁) (1 - α) α hsum1
      calc g_L z_lin
          = A_H (mkL z_lin) := hEq_H hz_lin_IL
        _ = A_H (AffineMap.lineMap (mkL (ψ u₀)) (mkL (ψ u₁)) α) := by rw [hmk_eq]
        _ = AffineMap.lineMap (A_H (mkL (ψ u₀))) (A_H (mkL (ψ u₁))) α :=
            AffineMap.apply_lineMap A_H (mkL (ψ u₀)) (mkL (ψ u₁)) α
        _ = (1 - α) • A_H (mkL (ψ u₀)) + α • A_H (mkL (ψ u₁)) :=
            AffineMap.lineMap_apply_module _ _ α
        _ = (1 - α) • g_L (ψ u₀) + α • g_L (ψ u₁) := by
            rw [← hEq_H hu₀_J.2.1, ← hEq_H hu₁_J.2.1]
    have hR_aff : g_R (σ_ori * y) = (1 - α) • g_R (σ_ori * u₀) + α • g_R (σ_ori * u₁) := by
      have hmk_eq : mkR (σ_ori * y) =
          AffineMap.lineMap (mkR (σ_ori * u₀)) (mkR (σ_ori * u₁)) α := by
        rw [AffineMap.lineMap_apply_module]
        change mkCubePt (1 / 2, σ_ori * ((1 - α) * u₀ + α * u₁)) 0 = _
        rw [show σ_ori * ((1 - α) * u₀ + α * u₁) =
              (1 - α) * (σ_ori * u₀) + α * (σ_ori * u₁) by ring]
        exact hMkAffine (1 / 2) (σ_ori * u₀) (σ_ori * u₁) (1 - α) α hsum1
      calc g_R (σ_ori * y)
          = A_H' (mkR (σ_ori * y)) := hEq_H' hy_J.2.2
        _ = A_H' (AffineMap.lineMap (mkR (σ_ori * u₀)) (mkR (σ_ori * u₁)) α) := by rw [hmk_eq]
        _ = AffineMap.lineMap (A_H' (mkR (σ_ori * u₀))) (A_H' (mkR (σ_ori * u₁))) α :=
            AffineMap.apply_lineMap A_H' (mkR (σ_ori * u₀)) (mkR (σ_ori * u₁)) α
        _ = (1 - α) • A_H' (mkR (σ_ori * u₀)) + α • A_H' (mkR (σ_ori * u₁)) :=
            AffineMap.lineMap_apply_module _ _ α
        _ = (1 - α) • g_R (σ_ori * u₀) + α • g_R (σ_ori * u₁) := by
            rw [← hEq_H' hu₀_J.2.2, ← hEq_H' hu₁_J.2.2]
    have hgL_eq : g_L (ψ y) = g_L z_lin := by
      rw [hPair_ψ y hy_J.1, hR_aff, hL_aff, hPair_ψ u₀ hu₀_I₁, hPair_ψ u₁ hu₁_I₁]
    have hψy_eq : ψ y = z_lin := hInjL (hψ_mem_all y) hz_lin_I₁ hgL_eq
    have hzk0 : zs[k]'(Nat.lt_of_succ_lt hkZ) = ψ u₀ := by
      dsimp only [zs, u₀]; rw [List.getElem_map]
    have hzk1 : zs[k + 1]'hkZ = ψ u₁ := by
      dsimp only [zs, u₁]; rw [List.getElem_map]
    rw [hzk0, hzk1]
    exact hψy_eq
  exact ⟨σ_ori, ys, zs, ψ, hσ_ori, hLenY2, hLenZY, hEndsY, hEndsZ, hMonoY, hMonoZ, hAff_ψ, hPair_ψ⟩


theorem zh_pullback_and_y_align_arc_bicollar : ∀ (N_base : ℕ) (M_carr M_bdry O_B : Set (Fin N_base → ℝ))
      (V : ZHLoopMan3 N_base)
      (F : R3 → (Fin V.n → ℝ))
      (arcPairs : List (List (ℝ × ℝ) × List (ℝ × ℝ)))
      (Φ Φ_inv : ℝ × ℝ → ℝ × ℝ)
      (A₁ A₂ : List (ℝ × ℝ))
      (pairsLeft pairsMid pairsStraddle : List (List (ℝ × ℝ) × List (ℝ × ℝ))),
      IsValidZHLoopMan3 M_carr M_bdry V →
      ZHImmersedDiskBicollar O_B M_bdry V F [] arcPairs →
      IsOrientPreservingSq2PLHomeo Φ Φ_inv →
      ((A₁, A₂) ∈ arcPairs ∨ (A₂, A₁) ∈ arcPairs) →
      Φ '' polyArcSet2D (vertArc2D (1 / 2)) = polyArcSet2D A₁ →
      Φ '' polyArcSet2D (vertArc2D (-1 / 2)) = polyArcSet2D A₂ →
      (∀ P ∈ pairsLeft,
        IsProperSimpleArc2D P.1 ∧ IsProperSimpleArc2D P.2 ∧
        polyArcSet2D P.1 ⊆ {p ∈ closedSquare2 1 | p.1 < -1 / 2} ∧
        polyArcSet2D P.2 ⊆ {p ∈ closedSquare2 1 | p.1 < -1 / 2}) →
      (∀ P ∈ pairsMid,
        IsProperSimpleArc2D P.1 ∧ IsProperSimpleArc2D P.2 ∧
        polyArcSet2D P.1 ⊆ {p ∈ closedSquare2 1 | -1 / 2 < p.1 ∧ p.1 < 1 / 2} ∧
        polyArcSet2D P.2 ⊆ {p ∈ closedSquare2 1 | -1 / 2 < p.1 ∧ p.1 < 1 / 2}) →
      (∀ P ∈ pairsStraddle,
        IsProperSimpleArc2D P.1 ∧ IsProperSimpleArc2D P.2 ∧
        polyArcSet2D P.1 ⊆ {p ∈ closedSquare2 1 | p.1 < -1 / 2} ∧
        polyArcSet2D P.2 ⊆ {p ∈ closedSquare2 1 | -1 / 2 < p.1 ∧ p.1 < 1 / 2}) →
      (∀ P' ∈ pairsLeft ++ pairsMid ++ pairsStraddle,
        ∃ P₀ ∈ arcPairs,
          (Φ '' polyArcSet2D P'.1 = polyArcSet2D P₀.1 ∧
           Φ '' polyArcSet2D P'.2 = polyArcSet2D P₀.2) ∨
          (Φ '' polyArcSet2D P'.1 = polyArcSet2D P₀.2 ∧
           Φ '' polyArcSet2D P'.2 = polyArcSet2D P₀.1)) →
      (let normCurves :=
        ([(vertArc2D (1 / 2), vertArc2D (-1 / 2))] ++
          pairsLeft ++ pairsMid ++ pairsStraddle).flatMap
          (fun P => [polyArcSet2D P.1, polyArcSet2D P.2])
       List.Pairwise Disjoint normCurves ∧
       (⋃ S ∈ normCurves, Φ '' S) =
         ⋃ S ∈ arcPairs.flatMap (fun P => [polyArcSet2D P.1, polyArcSet2D P.2]), S) →
      ∃ (F_norm : R3 → (Fin V.n → ℝ))
        (σ_ori : ℝ)
        (pairsLeft' pairsMid' pairsStraddle' : List (List (ℝ × ℝ) × List (ℝ × ℝ))),
        (σ_ori = 1 ∨ σ_ori = -1) ∧
        pairsLeft'.length = pairsLeft.length ∧
        pairsMid'.length = pairsMid.length ∧
        pairsStraddle'.length = pairsStraddle.length ∧
        (∀ P ∈ pairsLeft',
          polyArcSet2D P.1 ⊆ {p ∈ closedSquare2 1 | p.1 < -1 / 2} ∧
          polyArcSet2D P.2 ⊆ {p ∈ closedSquare2 1 | p.1 < -1 / 2}) ∧
        (∀ P ∈ pairsMid',
          polyArcSet2D P.1 ⊆ {p ∈ closedSquare2 1 | -1 / 2 < p.1 ∧ p.1 < 1 / 2} ∧
          polyArcSet2D P.2 ⊆ {p ∈ closedSquare2 1 | -1 / 2 < p.1 ∧ p.1 < 1 / 2}) ∧
        (∀ P ∈ pairsStraddle',
          polyArcSet2D P.1 ⊆ {p ∈ closedSquare2 1 | p.1 < -1 / 2} ∧
          polyArcSet2D P.2 ⊆ {p ∈ closedSquare2 1 | -1 / 2 < p.1 ∧ p.1 < 1 / 2}) ∧
        (∀ y ∈ Set.Icc (-1 : ℝ) 1,
          F_norm (mkCubePt (-1 / 2, y) 0) = F_norm (mkCubePt (1 / 2, σ_ori * y) 0)) ∧
        ZHImmersedDiskBicollar O_B M_bdry V F_norm []
          ((vertArc2D (1 / 2), vertArc2D (-1 / 2)) ::
            (pairsLeft' ++ pairsMid' ++ pairsStraddle')) :=
by
  classical
  intro N_base M_carr M_bdry O_B V F arcPairs Φ Φ_inv A₁ A₂
    pairsLeft pairsMid pairsStraddle hValid hImm hPL hMemA hImgA₁ hImgA₂
    hLeft hMid hStrad hPull hNormDisjUnion

  have hVertSet : ∀ x₀ : ℝ,
      polyArcSet2D (vertArc2D x₀) = {p : ℝ × ℝ | p.1 = x₀ ∧ p.2 ∈ Set.Icc (-1 : ℝ) 1} := by
    intro x₀
    ext ⟨px, py⟩
    simp only [polyArcSet2D, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨i, hp⟩
      have hi_eq : i = ⟨0, Nat.zero_lt_one⟩ := by
        apply Fin.ext
        change i.val = 0
        have hlt : i.val < (vertArc2D x₀).length - 1 := i.isLt
        simp only [vertArc2D, List.length_cons, List.length_nil] at hlt
        omega
      rw [hi_eq] at hp
      change (px, py) ∈ segment ℝ (x₀, (-1 : ℝ)) (x₀, (1 : ℝ)) at hp
      rcases hp with ⟨a, b, ha, hb, hab, heq⟩
      have h1 : a * x₀ + b * x₀ = px := congrArg Prod.fst heq
      have h2 : a * (-1 : ℝ) + b * (1 : ℝ) = py := congrArg Prod.snd heq
      have hpx : px = x₀ := by
        calc px = a * x₀ + b * x₀ := h1.symm
          _ = (a + b) * x₀ := by ring
          _ = x₀ := by rw [hab, one_mul]
      exact ⟨hpx, by linarith, by linarith⟩
    · rintro ⟨rfl, hlo, hhi⟩
      refine ⟨⟨0, Nat.zero_lt_one⟩, ?_⟩
      change (px, py) ∈ segment ℝ (px, (-1 : ℝ)) (px, (1 : ℝ))
      refine ⟨(1 - py) / 2, (1 + py) / 2, by linarith, by linarith, by ring, ?_⟩
      ext <;> dsimp <;> ring

  have hVertSetSq : ∀ x₀ : ℝ, |x₀| ≤ 1 →
      polyArcSet2D (vertArc2D x₀) = {p ∈ closedSquare2 1 | p.1 = x₀} := by
    intro x₀ hx₀
    rw [hVertSet x₀]
    ext ⟨px, py⟩
    simp only [closedSquare2, Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨rfl, hlo, hhi⟩
      exact ⟨⟨hx₀, abs_le.mpr ⟨hlo, hhi⟩⟩, rfl⟩
    · rintro ⟨⟨_, hpy⟩, rfl⟩
      exact ⟨rfl, abs_le.mp hpy⟩

  have hVertProper : ∀ x₀ : ℝ, |x₀| < 1 → IsProperSimpleArc2D (vertArc2D x₀) := by
    intro x₀ hx₀
    refine ⟨show 2 ≤ 2 from le_rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [vertArc2D, List.nodup_cons, List.mem_singleton, Prod.mk.injEq,
        List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
      intro h
      linarith [h.2]
    · intro i
      have hi : i.val < (vertArc2D x₀).length - 2 := i.isLt
      simp only [vertArc2D, List.length_cons, List.length_nil] at hi
      omega
    · intro i j hij
      have hi : i.val < (vertArc2D x₀).length - 1 := i.isLt
      have hj : j.val < (vertArc2D x₀).length - 1 := j.isLt
      simp only [vertArc2D, List.length_cons, List.length_nil] at hi hj
      omega
    · rw [hVertSetSq x₀ (le_of_lt hx₀)]
      exact fun _ hp => hp.1
    · intro p hp
      rw [hVertSet x₀] at hp
      rcases p with ⟨px, py⟩
      rcases hp with ⟨rfl, hlo, hhi⟩
      dsimp only at hlo hhi ⊢
      constructor
      · intro hmax
        have hpy_abs : |py| = 1 := by
          rcases max_choice (|px|) (|py|) with hm | hm
          · linarith [hm]
          · linarith [hm]
        refine ⟨Nat.zero_lt_succ 1, ?_⟩
        change (px, py) = (px, -1) ∨ (px, py) = (px, 1)
        rcases le_or_gt 0 py with hnonneg | hneg
        · right
          rw [abs_of_nonneg hnonneg] at hpy_abs
          exact Prod.ext rfl hpy_abs
        · left
          rw [abs_of_neg hneg] at hpy_abs
          exact Prod.ext rfl (by linarith)
      · rintro ⟨_, h0 | h1⟩
        · change (px, py) = (px, -1) at h0
          have hpy : py = -1 := (Prod.mk.inj h0).2
          rw [hpy, abs_neg, abs_one]
          exact max_eq_right (le_of_lt hx₀)
        · change (px, py) = (px, 1) at h1
          have hpy : py = 1 := (Prod.mk.inj h1).2
          rw [hpy, abs_one]
          exact max_eq_right (le_of_lt hx₀)

  have hPropPosHalf : IsProperSimpleArc2D (vertArc2D (1 / 2)) :=
    hVertProper (1 / 2) (by norm_num)
  have hPropNegHalf : IsProperSimpleArc2D (vertArc2D (-1 / 2)) :=
    hVertProper (-1 / 2) (by norm_num)

  let remPairs : List (List (ℝ × ℝ) × List (ℝ × ℝ)) :=
    pairsLeft ++ pairsMid ++ pairsStraddle
  let arcPairs₁ : List (List (ℝ × ℝ) × List (ℝ × ℝ)) :=
    (vertArc2D (1 / 2), vertArc2D (-1 / 2)) :: remPairs
  let curvePair : List (ℝ × ℝ) × List (ℝ × ℝ) → List (Set (ℝ × ℝ)) :=
    fun P => [polyArcSet2D P.1, polyArcSet2D P.2]

  have hRemProper : ∀ P ∈ remPairs, IsProperSimpleArc2D P.1 ∧ IsProperSimpleArc2D P.2 := by
    intro P hP
    rcases List.mem_append.mp hP with hLM | hS
    · rcases List.mem_append.mp hLM with hL | hM
      · exact ⟨(hLeft P hL).1, (hLeft P hL).2.1⟩
      · exact ⟨(hMid P hM).1, (hMid P hM).2.1⟩
    · exact ⟨(hStrad P hS).1, (hStrad P hS).2.1⟩

  have hProper₁ : ∀ P' ∈ arcPairs₁, IsProperSimpleArc2D P'.1 ∧ IsProperSimpleArc2D P'.2 := by
    intro P' hP'
    rcases List.mem_cons.mp hP' with rfl | hRem
    · exact ⟨hPropPosHalf, hPropNegHalf⟩
    · exact hRemProper P' hRem

  have hMapPairs₁ : ∀ P' ∈ arcPairs₁, ∃ P₀ ∈ arcPairs,
      (Φ '' polyArcSet2D P'.1 = polyArcSet2D P₀.1 ∧
       Φ '' polyArcSet2D P'.2 = polyArcSet2D P₀.2) ∨
      (Φ '' polyArcSet2D P'.1 = polyArcSet2D P₀.2 ∧
       Φ '' polyArcSet2D P'.2 = polyArcSet2D P₀.1) := by
    intro P' hP'
    rcases List.mem_cons.mp hP' with rfl | hRem
    · rcases hMemA with h12 | h21
      · exact ⟨(A₁, A₂), h12, Or.inl ⟨hImgA₁, hImgA₂⟩⟩
      · exact ⟨(A₂, A₁), h21, Or.inr ⟨hImgA₁, hImgA₂⟩⟩
    · exact hPull P' hRem

  have hListEq₁ :
      ([(vertArc2D (1 / 2), vertArc2D (-1 / 2))] ++
        pairsLeft ++ pairsMid ++ pairsStraddle) = arcPairs₁ := by
    simp only [arcPairs₁, remPairs, List.cons_append, List.nil_append, List.append_assoc]

  have hDisj₁ : List.Pairwise Disjoint (arcPairs₁.flatMap curvePair) := by
    have h0 := hNormDisjUnion.1
    rwa [hListEq₁] at h0

  have hUnion₁ :
      (⋃ S ∈ arcPairs₁.flatMap curvePair, Φ '' S) =
        (⋃ S ∈ arcPairs.flatMap curvePair, S) := by
    have h0 := hNormDisjUnion.2
    rwa [hListEq₁] at h0

  let F₁ : R3 → (Fin V.n → ℝ) := fun x => F (mkCubePt (Φ (x 0, x 1)) (x 2))
  have hImm₁ : ZHImmersedDiskBicollar O_B M_bdry V F₁ [] arcPairs₁ :=
    zh_bicollar_pl_homeo_pullback N_base M_carr M_bdry O_B V F arcPairs arcPairs₁
      Φ Φ_inv hValid hImm hPL hProper₁ hMapPairs₁ hDisj₁ hUnion₁

  obtain ⟨σ_ori, ys, zs, ψ, hσ_ori, hLen2, hLenEq, hEndsY, hEndsZ,
      hMonoY, hMonoZ, hAffψ, hPairF₁⟩ :=
    zh_vertical_seam_pa_pairing_extract N_base M_carr M_bdry O_B V F₁ remPairs hImm₁

  obtain ⟨Ψ_y, Ψ_y_inv, hPL_Ψy, hFst_Ψy, hSeam_Ψy⟩ :=
    sq2_bdry_fixing_y_shear_pl_homeo ys zs ψ hLen2 hLenEq hEndsY hEndsZ hMonoY hMonoZ hAffψ

  have hΨy_vert : ∀ x₀ : ℝ, |x₀| ≤ 1 →
      Ψ_y '' polyArcSet2D (vertArc2D x₀) = polyArcSet2D (vertArc2D x₀) := by
    intro x₀ hx₀
    rw [hVertSetSq x₀ hx₀]
    ext q
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨p, ⟨hp_sq, rfl⟩, rfl⟩
      exact ⟨hPL_Ψy.2.2.1 hp_sq, (hFst_Ψy p hp_sq).1⟩
    · rintro ⟨hq_sq, rfl⟩
      refine ⟨Ψ_y_inv q, ⟨hPL_Ψy.2.2.2.1 hq_sq, (hFst_Ψy q hq_sq).2⟩,
        hPL_Ψy.2.2.2.2.2.1 q hq_sq⟩

  let pullArc : List (ℝ × ℝ) → List (ℝ × ℝ) := fun B =>
    if hB : IsProperSimpleArc2D B then
      Classical.choose (pl_homeo_proper_arc_pullback Ψ_y Ψ_y_inv B hPL_Ψy hB)
    else B

  have hPullArc : ∀ B : List (ℝ × ℝ), IsProperSimpleArc2D B →
      IsProperSimpleArc2D (pullArc B) ∧
      Ψ_y '' polyArcSet2D (pullArc B) = polyArcSet2D B ∧
      polyArcSet2D (pullArc B) = Ψ_y_inv '' polyArcSet2D B := by
    intro B hB
    dsimp only [pullArc]
    simp only [hB, ↓reduceDIte]
    exact Classical.choose_spec (pl_homeo_proper_arc_pullback Ψ_y Ψ_y_inv B hPL_Ψy hB)

  have hSlabSub : ∀ (B : List (ℝ × ℝ)) (Qx : ℝ → Prop),
      IsProperSimpleArc2D B →
      polyArcSet2D B ⊆ {p ∈ closedSquare2 1 | Qx p.1} →
      polyArcSet2D (pullArc B) ⊆ {p ∈ closedSquare2 1 | Qx p.1} := by
    intro B Qx hB hSub
    rw [(hPullArc B hB).2.2]
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨hq_sq, hq_x⟩ := hSub hq
    refine ⟨hPL_Ψy.2.2.2.1 hq_sq, ?_⟩
    rw [(hFst_Ψy q hq_sq).2]
    exact hq_x

  let pullPair : List (ℝ × ℝ) × List (ℝ × ℝ) → List (ℝ × ℝ) × List (ℝ × ℝ) :=
    fun P => (pullArc P.1, pullArc P.2)
  let pairsLeft' := pairsLeft.map pullPair
  let pairsMid' := pairsMid.map pullPair
  let pairsStraddle' := pairsStraddle.map pullPair
  let remPairs' := pairsLeft' ++ pairsMid' ++ pairsStraddle'
  let arcPairs₂ := (vertArc2D (1 / 2), vertArc2D (-1 / 2)) :: remPairs'

  have hRemPairsEq : remPairs' = remPairs.map pullPair := by
    simp only [remPairs', remPairs, pairsLeft', pairsMid', pairsStraddle', List.map_append]

  have hMapTail : ∀ L : List (List (ℝ × ℝ) × List (ℝ × ℝ)),
      (∀ P ∈ L, IsProperSimpleArc2D P.1 ∧ IsProperSimpleArc2D P.2) →
      ((L.map pullPair).flatMap curvePair).map (fun S => Ψ_y '' S) = L.flatMap curvePair := by
    intro L hL
    induction L with
    | nil => rfl
    | cons P Ps ih =>
      obtain ⟨hP1, hP2⟩ := hL P List.mem_cons_self
      have ih' := ih (fun Q hQ => hL Q (List.mem_cons_of_mem P hQ))
      simp only [List.map_cons, List.flatMap_cons, List.map_append, List.map_nil, ih',
        curvePair, pullPair, (hPullArc P.1 hP1).2.1, (hPullArc P.2 hP2).2.1]

  have hMapCurves :
      (arcPairs₂.flatMap curvePair).map (fun S => Ψ_y '' S) = arcPairs₁.flatMap curvePair := by
    simp only [arcPairs₂, arcPairs₁, List.flatMap_cons, List.map_append, hRemPairsEq,
      hMapTail remPairs hRemProper, curvePair, List.map_cons, List.map_nil,
      hΨy_vert (1 / 2) (by norm_num), hΨy_vert (-1 / 2) (by norm_num)]

  have hProper₂ : ∀ P' ∈ arcPairs₂, IsProperSimpleArc2D P'.1 ∧ IsProperSimpleArc2D P'.2 := by
    intro P' hP'
    rcases List.mem_cons.mp hP' with rfl | hRem'
    · exact ⟨hPropPosHalf, hPropNegHalf⟩
    · rw [hRemPairsEq, List.mem_map] at hRem'
      rcases hRem' with ⟨P, hP, rfl⟩
      obtain ⟨hP1, hP2⟩ := hRemProper P hP
      exact ⟨(hPullArc P.1 hP1).1, (hPullArc P.2 hP2).1⟩

  have hMapPairs₂ : ∀ P' ∈ arcPairs₂, ∃ P₀ ∈ arcPairs₁,
      (Ψ_y '' polyArcSet2D P'.1 = polyArcSet2D P₀.1 ∧
       Ψ_y '' polyArcSet2D P'.2 = polyArcSet2D P₀.2) ∨
      (Ψ_y '' polyArcSet2D P'.1 = polyArcSet2D P₀.2 ∧
       Ψ_y '' polyArcSet2D P'.2 = polyArcSet2D P₀.1) := by
    intro P' hP'
    rcases List.mem_cons.mp hP' with rfl | hRem'
    · exact ⟨(vertArc2D (1 / 2), vertArc2D (-1 / 2)), List.mem_cons_self,
        Or.inl ⟨hΨy_vert (1 / 2) (by norm_num), hΨy_vert (-1 / 2) (by norm_num)⟩⟩
    · rw [hRemPairsEq, List.mem_map] at hRem'
      rcases hRem' with ⟨P, hP, rfl⟩
      obtain ⟨hP1, hP2⟩ := hRemProper P hP
      exact ⟨P, List.mem_cons_of_mem _ hP,
        Or.inl ⟨(hPullArc P.1 hP1).2.1, (hPullArc P.2 hP2).2.1⟩⟩

  have hDisj₂ : List.Pairwise Disjoint (arcPairs₂.flatMap curvePair) := by
    have hpm : List.Pairwise Disjoint ((arcPairs₂.flatMap curvePair).map (fun S => Ψ_y '' S)) := by
      rwa [hMapCurves]
    refine (List.pairwise_map.mp hpm).imp ?_
    intro S₁ S₂ hDisjImg
    rw [Set.disjoint_left] at hDisjImg ⊢
    intro p hp₁ hp₂
    exact hDisjImg (Set.mem_image_of_mem Ψ_y hp₁) (Set.mem_image_of_mem Ψ_y hp₂)

  have hUnion₂ :
      (⋃ S ∈ arcPairs₂.flatMap curvePair, Ψ_y '' S) =
        (⋃ S₀ ∈ arcPairs₁.flatMap curvePair, S₀) := by
    rw [← hMapCurves]
    ext q
    simp only [Set.mem_iUnion, List.mem_map, exists_prop]
    constructor
    · rintro ⟨S, hS, hq⟩
      exact ⟨Ψ_y '' S, ⟨S, hS, rfl⟩, hq⟩
    · rintro ⟨_, ⟨S, hS, rfl⟩, hq⟩
      exact ⟨S, hS, hq⟩

  let F_norm : R3 → (Fin V.n → ℝ) := fun x => F₁ (mkCubePt (Ψ_y (x 0, x 1)) (x 2))
  have hImmNorm : ZHImmersedDiskBicollar O_B M_bdry V F_norm [] arcPairs₂ :=
    zh_bicollar_pl_homeo_pullback N_base M_carr M_bdry O_B V F₁ arcPairs₁ arcPairs₂
      Ψ_y Ψ_y_inv hValid hImm₁ hPL_Ψy hProper₂ hMapPairs₂ hDisj₂ hUnion₂

  refine ⟨F_norm, σ_ori, pairsLeft', pairsMid', pairsStraddle',
    hσ_ori, List.length_map _, List.length_map _, List.length_map _,
    ?_, ?_, ?_, ?_, hImmNorm⟩
  · intro P' hP'
    rcases List.mem_map.mp hP' with ⟨P, hP, rfl⟩
    dsimp only [pullPair]
    obtain ⟨hP1, hP2, hSub1, hSub2⟩ := hLeft P hP
    exact ⟨hSlabSub P.1 (fun x => x < -1 / 2) hP1 hSub1,
      hSlabSub P.2 (fun x => x < -1 / 2) hP2 hSub2⟩
  · intro P' hP'
    rcases List.mem_map.mp hP' with ⟨P, hP, rfl⟩
    dsimp only [pullPair]
    obtain ⟨hP1, hP2, hSub1, hSub2⟩ := hMid P hP
    exact ⟨hSlabSub P.1 (fun x => -1 / 2 < x ∧ x < 1 / 2) hP1 hSub1,
      hSlabSub P.2 (fun x => -1 / 2 < x ∧ x < 1 / 2) hP2 hSub2⟩
  · intro P' hP'
    rcases List.mem_map.mp hP' with ⟨P, hP, rfl⟩
    dsimp only [pullPair]
    obtain ⟨hP1, hP2, hSub1, hSub2⟩ := hStrad P hP
    exact ⟨hSlabSub P.1 (fun x => x < -1 / 2) hP1 hSub1,
      hSlabSub P.2 (fun x => -1 / 2 < x ∧ x < 1 / 2) hP2 hSub2⟩
  · intro y hy
    have hσy : σ_ori * y ∈ Set.Icc (-1 : ℝ) 1 := by
      rcases hσ_ori with rfl | rfl <;> exact ⟨by linarith [hy.1, hy.2], by linarith [hy.1, hy.2]⟩
    have hMkXY : ∀ p : ℝ × ℝ, ((mkCubePt p 0) 0, (mkCubePt p 0) 1) = p :=
      fun _ => Prod.ext rfl rfl
    have hMkZ : ∀ p : ℝ × ℝ, (mkCubePt p 0) 2 = 0 := fun _ => rfl
    dsimp only [F_norm]
    rw [hMkXY (-1 / 2, y), hMkZ (-1 / 2, y), (hSeam_Ψy y hy).1, hPairF₁ y hy,
      hMkXY (1 / 2, σ_ori * y), hMkZ (1 / 2, σ_ori * y), (hSeam_Ψy (σ_ori * y) hσy).2]


theorem zh_nobs_arc_separation_and_collar_pa_pullback : ∀ (N_base : ℕ) (O_B M_bdry : Set (Fin N_base → ℝ))
      (V : ZHLoopMan3 N_base) (F_norm : R3 → (Fin V.n → ℝ))
      (σ_ori : ℝ)
      (pairsLeft' pairsMid' pairsStraddle' : List (List (ℝ × ℝ) × List (ℝ × ℝ)))
      (σ_side_sel : Bool),
      (σ_ori = 1 ∨ σ_ori = -1) →
      (∀ P ∈ pairsLeft',
        polyArcSet2D P.1 ⊆ {p ∈ closedSquare2 1 | p.1 < -1 / 2} ∧
        polyArcSet2D P.2 ⊆ {p ∈ closedSquare2 1 | p.1 < -1 / 2}) →
      (∀ P ∈ pairsMid',
        polyArcSet2D P.1 ⊆ {p ∈ closedSquare2 1 | -1 / 2 < p.1 ∧ p.1 < 1 / 2} ∧
        polyArcSet2D P.2 ⊆ {p ∈ closedSquare2 1 | -1 / 2 < p.1 ∧ p.1 < 1 / 2}) →
      (∀ P ∈ pairsStraddle',
        polyArcSet2D P.1 ⊆ {p ∈ closedSquare2 1 | p.1 < -1 / 2} ∧
        polyArcSet2D P.2 ⊆ {p ∈ closedSquare2 1 | -1 / 2 < p.1 ∧ p.1 < 1 / 2}) →
      (∀ y ∈ Set.Icc (-1 : ℝ) 1,
        F_norm (mkCubePt (-1 / 2, y) 0) = F_norm (mkCubePt (1 / 2, σ_ori * y) 0)) →
      ZHImmersedDiskBicollar O_B M_bdry V F_norm []
        ((vertArc2D (1 / 2), vertArc2D (-1 / 2)) ::
          (pairsLeft' ++ pairsMid' ++ pairsStraddle')) →
      ∃ (ρ₁ ρ₀ η_out η_in ε₀ σ_side : ℝ)
        (cells_X₂ : List PolyCell3)
        (Φ₂₁ : R3 → R3),
        ρ₁ ∈ Set.Ioc (0 : ℝ) (1 / 8) ∧
        ρ₀ ∈ Set.Ioc (0 : ℝ) (1 / 8) ∧
        0 < η_in ∧ η_in ≤ η_out ∧ η_out ≤ 1 / 2 ∧
        0 < ε₀ ∧ ε₀ ≤ η_in / 4 ∧
        (σ_side = 1 ∨ σ_side = -1) ∧
        (let σ := nobsSideSign σ_side_sel
         let arcPairs_cand := if σ_side_sel then pairsMid' else pairsLeft'
         let X₁ := {x : R3 | x ∈ closedCube3 1 ∧ 1 / 2 - ρ₁ ≤ x 0 ∧ |x 2| ≤ η_out}
         let X₁_in := {x : R3 | x ∈ closedCube3 1 ∧ 1 / 2 - ρ₁ / 2 ≤ x 0 ∧ |x 2| ≤ η_in}
         let X₂ := {x : R3 | x ∈ closedCube3 1 ∧ (x 0, x 1) ∈ nobsCollar2D σ ρ₀ ∧ |x 2| ≤ ε₀}
         (∀ P ∈ arcPairs_cand, ∀ p ∈ polyArcSet2D P.1 ∪ polyArcSet2D P.2,
           2 * ρ₀ ≤ σ * (p.1 + 1 / 2)) ∧
         (∀ p ∈ closedSquare2 1, ∀ q ∈ closedSquare2 1, p ≠ q →
           ρ₀ < σ * (p.1 + 1 / 2) → ρ₀ < σ * (q.1 + 1 / 2) →
           F_norm (mkCubePt p 0) = F_norm (mkCubePt q 0) →
           p ∈ ⋃ S ∈ arcPairs_cand.flatMap (fun P => [polyArcSet2D P.1, polyArcSet2D P.2]), S) ∧
         Set.InjOn F_norm X₁ ∧
         Set.InjOn F_norm X₂ ∧
         (∀ q ∈ closedSquare2 1, ρ₀ ≤ σ * (q.1 + 1 / 2) → q.1 ≤ 1 / 2 - ρ₁ →
           F_norm (mkCubePt q 0) ∉ F_norm '' X₁_in) ∧
         (∀ p ∈ nobsCollar2D σ ρ₀, ∀ q ∈ closedSquare2 1,
           ρ₀ < σ * (q.1 + 1 / 2) → q.1 ≤ 1 / 2 - ρ₁ →
           ∀ s ∈ Set.Icc (-ε₀) ε₀, F_norm (mkCubePt p s) ≠ F_norm (mkCubePt q 0)) ∧
         IsPolyCellPartition X₂ cells_X₂ ∧
         IsPiecewiseAffineMapOn X₂ Φ₂₁ ∧
         Set.InjOn Φ₂₁ X₂ ∧
         (∀ x ∈ X₂, Φ₂₁ x ∈ X₁ ∧ (Φ₂₁ x) 0 ∈ Set.Icc (1 / 2 - ρ₁ / 2) (3 / 4)) ∧
         (∀ x ∈ X₂, F_norm (Φ₂₁ x) = F_norm x) ∧
         (∀ y ∈ Set.Icc (-1 : ℝ) 1,
           Φ₂₁ (mkCubePt (-1 / 2, y) 0) = mkCubePt (1 / 2, σ_ori * y) 0) ∧
         (∀ x ∈ X₂,
           ((Φ₂₁ x) 1 = -σ_ori ↔ x 1 = -1) ∧
           ((Φ₂₁ x) 1 = σ_ori ↔ x 1 = 1) ∧
           (|(Φ₂₁ x) 1| < 1 ↔ |x 1| < 1)) ∧
         (∀ q ∈ nobsCollar2D σ ρ₀, q.1 ≠ -1 / 2 →
           0 < σ_side * (Φ₂₁ (mkCubePt q 0)) 2)) :=
by
  classical
  intro N_base O_B M_bdry V F_norm σ_ori pairsLeft' pairsMid' pairsStraddle' σ_side_sel
    hσ_ori hSubL' hSubM' hSubS' hPairY hImm

  
  rcases hImm with ⟨hCont_F, _hMaps_F, ⟨cells_F, hPart_F, hAff_F⟩, hProp_F, _hRim_F, _hEss_F,
    ⟨r_loc, hr_loc, hLocInj_F, hSingCov_F⟩, hNoTriple_F, _hCir_F, hArc_F, _hPW_F, hSingEq_F⟩
  have hAff_only : ∀ H ∈ cells_F, ∃ A : R3 →ᵃ[ℝ] (Fin V.n → ℝ), Set.EqOn F_norm A (polyCellSet H) :=
    fun H hH => (hAff_F H hH).1
  have hArc_rem : ∀ P ∈ pairsLeft' ++ pairsMid' ++ pairsStraddle',
      IsProperSimpleArc2D P.1 ∧ IsProperSimpleArc2D P.2 ∧
      (∀ p ∈ polyArcSet2D P.1, ∃ q ∈ polyArcSet2D P.2, F_norm (mkCubePt p 0) = F_norm (mkCubePt q 0)) ∧
      (∀ q ∈ polyArcSet2D P.2, ∃ p ∈ polyArcSet2D P.1, F_norm (mkCubePt p 0) = F_norm (mkCubePt q 0)) :=
    fun P hP => hArc_F P (List.mem_cons_of_mem _ hP)
  have hSingEq_norm : diskSingSet F_norm =
      ⋃ S ∈ (((vertArc2D (1 / 2), vertArc2D (-1 / 2)) ::
        (pairsLeft' ++ pairsMid' ++ pairsStraddle')).flatMap
        (fun P => [polyArcSet2D P.1, polyArcSet2D P.2])), S := by
    simpa only [List.flatMap_nil, List.nil_append] using hSingEq_F

  have hSeamCov : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ r₁ : ℝ, 0 < r₁ →
      ∃ δ : ℝ, 0 < δ ∧ ∀ q' ∈ closedSquare2 1, ∀ s : ℝ,
        |s| ≤ 1 → ‖mkCubePt q' s - mkCubePt (-1 / 2, y) 0‖ < δ →
        ∃ x₁ ∈ closedCube3 1,
          ‖x₁ - mkCubePt (1 / 2, σ_ori * y) 0‖ < r₁ ∧ F_norm (mkCubePt q' s) = F_norm x₁ := by
    intro y hy r₁ hr₁
    have hy_abs : |y| ≤ 1 := abs_le.mpr hy
    have hσy_abs : |σ_ori * y| ≤ 1 := by
      rcases hσ_ori with h | h <;> rw [h] <;> simpa using hy_abs
    have hp : ((1 / 2 : ℝ), σ_ori * y) ∈ closedSquare2 1 := ⟨by norm_num, hσy_abs⟩
    have hq : ((-1 / 2 : ℝ), y) ∈ closedSquare2 1 := ⟨by norm_num, hy_abs⟩
    have hqp : ((-1 / 2 : ℝ), y) ≠ ((1 / 2 : ℝ), σ_ori * y) := by
      intro h; have h1 := congrArg Prod.fst h; norm_num at h1
    have hEq : F_norm (mkCubePt (1 / 2, σ_ori * y) 0) = F_norm (mkCubePt (-1 / 2, y) 0) :=
      (hPairY y hy).symm
    have hp_sing : ((1 / 2 : ℝ), σ_ori * y) ∈ diskSingSet F_norm :=
      ⟨hp, (-1 / 2, y), hq, hqp, hEq⟩
    exact (hSingCov_F _ hp_sing _ hq hqp hEq).2 r₁ hr₁

  
  have h_s3 : ∃ ρ₁ : ℝ, ρ₁ ∈ Set.Ioc (0 : ℝ) (1 / 8) ∧
      (let σ := nobsSideSign σ_side_sel
       let arcPairs_cand := if σ_side_sel then pairsMid' else pairsLeft'
       Set.InjOn (fun p => F_norm (mkCubePt p 0)) {p ∈ closedSquare2 1 | 1 / 2 - ρ₁ ≤ p.1} ∧
       Set.InjOn (fun y => F_norm (mkCubePt (-1 / 2, y) 0)) (Set.Icc (-1 : ℝ) 1) ∧
       (∀ ρ₀ ∈ Set.Ioc (0 : ℝ) ρ₁,
         (∀ P ∈ arcPairs_cand, ∀ p ∈ polyArcSet2D P.1 ∪ polyArcSet2D P.2,
           2 * ρ₀ ≤ σ * (p.1 + 1 / 2)) ∧
         (∀ p ∈ closedSquare2 1, ∀ q ∈ closedSquare2 1, p ≠ q →
           ρ₀ < σ * (p.1 + 1 / 2) → ρ₀ < σ * (q.1 + 1 / 2) →
           F_norm (mkCubePt p 0) = F_norm (mkCubePt q 0) →
           p ∈ ⋃ S ∈ arcPairs_cand.flatMap (fun P => [polyArcSet2D P.1, polyArcSet2D P.2]), S) ∧
         (∀ p ∈ nobsCollar2D σ ρ₀, p ∈ diskSingSet F_norm → p.1 = -1 / 2) ∧
         (∀ q ∈ closedSquare2 1, ρ₀ ≤ σ * (q.1 + 1 / 2) → q.1 ≤ 1 / 2 - ρ₁ →
           ∀ p ∈ closedSquare2 1, 1 / 2 - ρ₁ / 2 ≤ p.1 →
           F_norm (mkCubePt q 0) ≠ F_norm (mkCubePt p 0)) ∧
         (∀ p ∈ nobsCollar2D σ ρ₀, ∀ q ∈ closedSquare2 1,
           p ≠ q → q.1 ≤ 1 / 2 - ρ₁ →
           F_norm (mkCubePt p 0) ≠ F_norm (mkCubePt q 0)))) := by
    let remPairs := pairsLeft' ++ pairsMid' ++ pairsStraddle'
    let remCurves : List (Set (ℝ × ℝ)) :=
      remPairs.flatMap (fun P => [polyArcSet2D P.1, polyArcSet2D P.2])
    let S_rem : Set (ℝ × ℝ) := ⋃ S ∈ remCurves, S

    have hComp_arc : ∀ A : List (ℝ × ℝ), IsCompact (polyArcSet2D A) := by
      intro A
      unfold polyArcSet2D
      refine isCompact_iUnion fun i => ?_
      rw [← convexHull_pair]
      exact Set.Finite.isCompact_convexHull ℝ ((Set.finite_singleton _).insert _)

    have hComp_list : ∀ L : List (Set (ℝ × ℝ)), (∀ S ∈ L, IsCompact S) → IsCompact (⋃ S ∈ L, S) := by
      intro L hL
      induction L with
      | nil => simp
      | cons hd tl ih =>
        have hEq : (⋃ S ∈ hd :: tl, S) = hd ∪ (⋃ S ∈ tl, S) := by
          ext x; simp
        rw [hEq]
        exact (hL hd List.mem_cons_self).union (ih fun S hS => hL S (List.mem_cons_of_mem _ hS))

    have hComp_Srem : IsCompact S_rem := by
      refine hComp_list remCurves ?_
      intro S hS
      rcases List.mem_flatMap.mp hS with ⟨P, _, hSP⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hSP
      rcases hSP with rfl | rfl <;> exact hComp_arc _

    let f_sep : ℝ × ℝ → ℝ := fun p => min (|p.1 + 1 / 2|) (1 / 2 - p.1)
    have hCont_fsep : Continuous f_sep :=
      ((continuous_fst.add continuous_const).abs).min (continuous_const.sub continuous_fst)

    have hf_pos : ∀ p ∈ S_rem, 0 < f_sep p := by
      intro p hp
      rcases Set.mem_iUnion₂.mp hp with ⟨S, hS, hpS⟩
      rcases List.mem_flatMap.mp hS with ⟨P, hP, hSP⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hSP
      have hBounds : p.1 ≠ -1 / 2 ∧ p.1 < 1 / 2 := by
        rcases List.mem_append.mp hP with hLM | hStr
        · rcases List.mem_append.mp hLM with hL | hM
          · obtain ⟨h1, h2⟩ := hSubL' P hL
            rcases hSP with rfl | rfl
            · have hp' := (h1 hpS).2; exact ⟨by linarith, by linarith⟩
            · have hp' := (h2 hpS).2; exact ⟨by linarith, by linarith⟩
          · obtain ⟨h1, h2⟩ := hSubM' P hM
            rcases hSP with rfl | rfl
            · obtain ⟨ha, hb⟩ := (h1 hpS).2; exact ⟨by linarith, hb⟩
            · obtain ⟨ha, hb⟩ := (h2 hpS).2; exact ⟨by linarith, hb⟩
        · obtain ⟨h1, h2⟩ := hSubS' P hStr
          rcases hSP with rfl | rfl
          · have hp' := (h1 hpS).2; exact ⟨by linarith, by linarith⟩
          · obtain ⟨ha, hb⟩ := (h2 hpS).2; exact ⟨by linarith, hb⟩
      refine lt_min ?_ (by linarith [hBounds.2])
      exact abs_pos.mpr (by intro h0; exact hBounds.1 (by linarith))

    have hExists_ρ₁ : ∃ ρ₁ : ℝ, ρ₁ ∈ Set.Ioc (0 : ℝ) (1 / 8) ∧
        ∀ p ∈ S_rem, 3 * ρ₁ ≤ |p.1 + 1 / 2| ∧ p.1 ≤ 1 / 2 - 3 * ρ₁ := by
      by_cases hNe : S_rem.Nonempty
      · obtain ⟨p_min, hp_min, hMin⟩ :=
          hComp_Srem.exists_isMinOn hNe hCont_fsep.continuousOn
        have hm_pos : 0 < f_sep p_min := hf_pos p_min hp_min
        have hMin' : ∀ p ∈ S_rem, f_sep p_min ≤ f_sep p := isMinOn_iff.mp hMin
        let ρ₁ : ℝ := min (1 / 8) (f_sep p_min / 3)
        refine ⟨ρ₁, ⟨lt_min (by norm_num) (by linarith), min_le_left _ _⟩, ?_⟩
        intro p hp
        have hle : 3 * ρ₁ ≤ f_sep p := by
          have h1 : 3 * ρ₁ ≤ f_sep p_min := by
            have : ρ₁ ≤ f_sep p_min / 3 := min_le_right _ _
            linarith
          exact le_trans h1 (hMin' p hp)
        exact ⟨le_trans hle (min_le_left _ _), by linarith [le_trans hle (min_le_right _ _)]⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hNe
        refine ⟨1 / 8, ⟨by norm_num, le_rfl⟩, ?_⟩
        intro p hp; rw [hNe] at hp; exact False.elim hp

    obtain ⟨ρ₁, hρ₁, hSep_rem⟩ := hExists_ρ₁

    have hVertArc : ∀ (x₀ : ℝ) {p : ℝ × ℝ},
        p ∈ polyArcSet2D (vertArc2D x₀) → p.1 = x₀ ∧ p.2 ∈ Set.Icc (-1 : ℝ) 1 := by
      intro x₀ p hp
      rcases Set.mem_iUnion.mp hp with ⟨i, hi⟩
      have hi0 : i.val = 0 := by
        have hlt := i.isLt
        dsimp [vertArc2D] at hlt
        omega
      have hseg : p ∈ segment ℝ (x₀, (-1 : ℝ)) (x₀, (1 : ℝ)) := by
        simpa [vertArc2D, hi0] using hi
      rcases hseg with ⟨a, b, ha, hb, hab, rfl⟩
      dsimp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
      refine ⟨?_, ⟨by linarith, by linarith⟩⟩
      calc a * x₀ + b * x₀ = (a + b) * x₀ := by ring
        _ = 1 * x₀ := by rw [hab]
        _ = x₀ := one_mul x₀

    have hSingSplit : ∀ {p : ℝ × ℝ}, p ∈ diskSingSet F_norm →
        p.1 = 1 / 2 ∨ p.1 = -1 / 2 ∨ p ∈ S_rem := by
      intro p hp
      rw [hSingEq_norm] at hp
      rcases Set.mem_iUnion₂.mp hp with ⟨S, hS, hpS⟩
      rw [List.flatMap_cons, List.cons_append, List.cons_append, List.nil_append] at hS
      simp only [List.mem_cons] at hS
      rcases hS with rfl | rfl | hRem
      · exact Or.inl (hVertArc (1 / 2) hpS).1
      · exact Or.inr (Or.inl (hVertArc (-1 / 2) hpS).1)
      · exact Or.inr (Or.inr (Set.mem_iUnion₂.mpr ⟨S, hRem, hpS⟩))

    have hσ_ori_sq : σ_ori * σ_ori = 1 := by
      rcases hσ_ori with h | h <;> rw [h] <;> norm_num

    have hPartner_pos : ∀ {p q : ℝ × ℝ},
        p ∈ closedSquare2 1 → q ∈ closedSquare2 1 → p.1 = 1 / 2 → p ≠ q →
        F_norm (mkCubePt p 0) = F_norm (mkCubePt q 0) → q.1 = -1 / 2 := by
      intro p q hp hq hp1 hpq hFeq
      let y' : ℝ := σ_ori * p.2
      have hy'_Icc : y' ∈ Set.Icc (-1 : ℝ) 1 := by
        have hp2 := abs_le.mp hp.2
        rcases hσ_ori with h | h <;> dsimp [y'] <;> rw [h] <;> constructor <;> linarith
      let r : ℝ × ℝ := (-1 / 2, y')
      have hr_sq : r ∈ closedSquare2 1 := ⟨by norm_num, abs_le.mpr hy'_Icc⟩
      have h_p_eq : mkCubePt (1 / 2, σ_ori * y') 0 = mkCubePt p 0 := by
        have hsy : σ_ori * y' = p.2 := by
          dsimp [y']; rw [← mul_assoc, hσ_ori_sq, one_mul]
        have hp_eta : ((1 / 2 : ℝ), p.2) = p := Prod.ext hp1.symm rfl
        rw [hsy, hp_eta]
      have hFr : F_norm (mkCubePt p 0) = F_norm (mkCubePt r 0) := by
        have h1 := hPairY y' hy'_Icc
        rw [h_p_eq] at h1
        exact h1.symm
      have hpr : p ≠ r := by intro h; rw [h] at hp1; norm_num [r] at hp1
      rcases hNoTriple_F p hp q hq r hr_sq hFeq hFr with h1 | h2 | h3
      · exact False.elim (hpq h1)
      · exact False.elim (hpr h2)
      · rw [h3]

    have hPartner_neg : ∀ {p q : ℝ × ℝ},
        p ∈ closedSquare2 1 → q ∈ closedSquare2 1 → p.1 = -1 / 2 → p ≠ q →
        F_norm (mkCubePt p 0) = F_norm (mkCubePt q 0) → q.1 = 1 / 2 := by
      intro p q hp hq hp1 hpq hFeq
      have hy_Icc : p.2 ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hp.2
      let r : ℝ × ℝ := (1 / 2, σ_ori * p.2)
      have hr_sq : r ∈ closedSquare2 1 := by
        refine ⟨by norm_num, ?_⟩
        rcases hσ_ori with h | h <;> dsimp [r] <;> rw [h] <;> simpa using hp.2
      have hp_eta : ((-1 / 2 : ℝ), p.2) = p := Prod.ext hp1.symm rfl
      have hFr : F_norm (mkCubePt p 0) = F_norm (mkCubePt r 0) := by
        have h1 := hPairY p.2 hy_Icc
        rwa [hp_eta] at h1
      have hpr : p ≠ r := by intro h; rw [h] at hp1; norm_num [r] at hp1
      rcases hNoTriple_F p hp q hq r hr_sq hFeq hFr with h1 | h2 | h3
      · exact False.elim (hpq h1)
      · exact False.elim (hpr h2)
      · rw [h3]

    have hU1_sing : ∀ {p : ℝ × ℝ},
        p ∈ closedSquare2 1 → 1 / 2 - ρ₁ ≤ p.1 → p ∈ diskSingSet F_norm → p.1 = 1 / 2 := by
      intro p _ hp_lo hp_sing
      rcases hSingSplit hp_sing with h1 | h2 | h3
      · exact h1
      · linarith [hρ₁.2]
      · linarith [(hSep_rem p h3).2, hρ₁.1]

    have hInj_U1 : Set.InjOn (fun p => F_norm (mkCubePt p 0))
        {p ∈ closedSquare2 1 | 1 / 2 - ρ₁ ≤ p.1} := by
      intro p₁ ⟨hp₁_sq, hp₁_lo⟩ p₂ ⟨hp₂_sq, hp₂_lo⟩ hFeq
      by_contra hne
      have hp₁_sing : p₁ ∈ diskSingSet F_norm := ⟨hp₁_sq, p₂, hp₂_sq, Ne.symm hne, hFeq⟩
      have hp₁_x : p₁.1 = 1 / 2 := hU1_sing hp₁_sq hp₁_lo hp₁_sing
      have hp₂_x : p₂.1 = -1 / 2 := hPartner_pos hp₁_sq hp₂_sq hp₁_x hne hFeq
      linarith [hρ₁.2]

    have hInj_seam : Set.InjOn (fun y => F_norm (mkCubePt (-1 / 2, y) 0)) (Set.Icc (-1 : ℝ) 1) := by
      intro y₁ hy₁ y₂ hy₂ hFeq
      dsimp only at hFeq
      have hFeq' : F_norm (mkCubePt (1 / 2, σ_ori * y₁) 0) =
          F_norm (mkCubePt (1 / 2, σ_ori * y₂) 0) := by
        rwa [hPairY y₁ hy₁, hPairY y₂ hy₂] at hFeq
      have hmem : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
          ((1 / 2 : ℝ), σ_ori * y) ∈ {p ∈ closedSquare2 1 | 1 / 2 - ρ₁ ≤ p.1} := by
        intro y hy
        refine ⟨⟨by norm_num, ?_⟩, by linarith [hρ₁.1]⟩
        rcases hσ_ori with h | h <;> rw [h] <;> simpa using (abs_le.mpr hy)
      have hEq_pair := hInj_U1 (hmem y₁ hy₁) (hmem y₂ hy₂) hFeq'
      have hmul : σ_ori * y₁ = σ_ori * y₂ := congrArg Prod.snd hEq_pair
      calc y₁ = (σ_ori * σ_ori) * y₁ := by rw [hσ_ori_sq, one_mul]
        _ = σ_ori * (σ_ori * y₁) := by ring
        _ = σ_ori * (σ_ori * y₂) := by rw [hmul]
        _ = (σ_ori * σ_ori) * y₂ := by ring
        _ = y₂ := by rw [hσ_ori_sq, one_mul]

    refine ⟨ρ₁, hρ₁, hInj_U1, hInj_seam, ?_⟩
    intro ρ₀ hρ₀
    let σ := nobsSideSign σ_side_sel
    let arcPairs_cand := if σ_side_sel then pairsMid' else pairsLeft'
    have hσ_cases : σ = 1 ∨ σ = -1 := by cases σ_side_sel <;> simp [σ, nobsSideSign]

    have hCollarSing : ∀ p ∈ nobsCollar2D σ ρ₀, p ∈ diskSingSet F_norm → p.1 = -1 / 2 := by
      intro p ⟨_hp_sq, hp_lo, hp_hi⟩ hp_sing
      have habs : |p.1 + 1 / 2| ≤ ρ₀ := by
        rcases hσ_cases with h | h <;> rw [h] at hp_lo hp_hi
        · exact abs_le.mpr ⟨by linarith, by linarith⟩
        · exact abs_le.mpr ⟨by linarith, by linarith⟩
      rcases hSingSplit hp_sing with h1 | h2 | h3
      · exfalso
        have hp1_le : p.1 ≤ -3 / 8 := by linarith [(abs_le.mp habs).2, hρ₀.2, hρ₁.2]
        linarith
      · exact h2
      · exfalso
        linarith [(hSep_rem p h3).1, hρ₀.1, hρ₀.2]

    refine ⟨?_, ?_, hCollarSing, ?_, ?_⟩
    · 
      intro P hP p hpU
      cases σ_side_sel
      · dsimp [arcPairs_cand] at hP
        have hp_rem : p ∈ S_rem := by
          rcases hpU with h | h
          · exact Set.mem_iUnion₂.mpr ⟨polyArcSet2D P.1,
              List.mem_flatMap.mpr ⟨P, List.mem_append_left _ (List.mem_append_left _ hP),
                List.mem_cons_self⟩, h⟩
          · exact Set.mem_iUnion₂.mpr ⟨polyArcSet2D P.2,
              List.mem_flatMap.mpr ⟨P, List.mem_append_left _ (List.mem_append_left _ hP),
                List.mem_cons_of_mem _ List.mem_cons_self⟩, h⟩
        have hlt : p.1 < -1 / 2 := by
          rcases hpU with h | h
          · exact ((hSubL' P hP).1 h).2
          · exact ((hSubL' P hP).2 h).2
        have hsep := (hSep_rem p hp_rem).1
        rw [abs_of_neg (by linarith)] at hsep
        change 2 * ρ₀ ≤ (-1 : ℝ) * (p.1 + 1 / 2)
        linarith [hρ₀.1, hρ₀.2]
      · dsimp [arcPairs_cand] at hP
        have hp_rem : p ∈ S_rem := by
          rcases hpU with h | h
          · exact Set.mem_iUnion₂.mpr ⟨polyArcSet2D P.1,
              List.mem_flatMap.mpr ⟨P, List.mem_append_left _ (List.mem_append_right _ hP),
                List.mem_cons_self⟩, h⟩
          · exact Set.mem_iUnion₂.mpr ⟨polyArcSet2D P.2,
              List.mem_flatMap.mpr ⟨P, List.mem_append_left _ (List.mem_append_right _ hP),
                List.mem_cons_of_mem _ List.mem_cons_self⟩, h⟩
        have hgt : -1 / 2 < p.1 := by
          rcases hpU with h | h
          · exact ((hSubM' P hP).1 h).2.1
          · exact ((hSubM' P hP).2 h).2.1
        have hsep := (hSep_rem p hp_rem).1
        rw [abs_of_pos (by linarith)] at hsep
        change 2 * ρ₀ ≤ (1 : ℝ) * (p.1 + 1 / 2)
        linarith [hρ₀.1, hρ₀.2]
    · 
      intro p hp q hq hpq hp_far hq_far hFeq
      have hp_sing : p ∈ diskSingSet F_norm := ⟨hp, q, hq, Ne.symm hpq, hFeq⟩
      rcases hSingSplit hp_sing with hp_pos | hp_neg | hp_rem
      · exfalso
        have hq_neg : q.1 = -1 / 2 := hPartner_pos hp hq hp_pos hpq hFeq
        rw [hq_neg] at hq_far
        linarith [hρ₀.1, show σ * (-1 / 2 + 1 / 2) = 0 by ring]
      · exfalso
        rw [hp_neg] at hp_far
        linarith [hρ₀.1, show σ * (-1 / 2 + 1 / 2) = 0 by ring]
      · rcases Set.mem_iUnion₂.mp hp_rem with ⟨S, hS, hpS⟩
        rcases List.mem_flatMap.mp hS with ⟨P, hP_rem, hSP⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hSP
        rcases List.mem_append.mp hP_rem with hLM | hStr
        · rcases List.mem_append.mp hLM with hL | hM
          · cases σ_side_sel
            · exact Set.mem_iUnion₂.mpr ⟨S, List.mem_flatMap.mpr ⟨P, hL, by simp [hSP]⟩, hpS⟩
            · exfalso
              have hlt : p.1 < -1 / 2 := by
                rcases hSP with rfl | rfl
                · exact ((hSubL' P hL).1 hpS).2
                · exact ((hSubL' P hL).2 hpS).2
              change ρ₀ < (1 : ℝ) * (p.1 + 1 / 2) at hp_far
              linarith [hρ₀.1]
          · cases σ_side_sel
            · exfalso
              have hgt : -1 / 2 < p.1 := by
                rcases hSP with rfl | rfl
                · exact ((hSubM' P hM).1 hpS).2.1
                · exact ((hSubM' P hM).2 hpS).2.1
              change ρ₀ < (-1 : ℝ) * (p.1 + 1 / 2) at hp_far
              linarith [hρ₀.1]
            · exact Set.mem_iUnion₂.mpr ⟨S, List.mem_flatMap.mpr ⟨P, hM, by simp [hSP]⟩, hpS⟩
        · exfalso
          obtain ⟨_, _, hM12, hM21⟩ := hArc_rem P hP_rem
          obtain ⟨hStr1, hStr2⟩ := hSubS' P hStr
          rcases hSP with rfl | rfl
          · have hp_lt : p.1 < -1 / 2 := (hStr1 hpS).2
            obtain ⟨r, hr, hFr⟩ := hM12 p hpS
            have hr_mem := hStr2 hr
            have hpr : p ≠ r := by intro h; rw [h] at hp_lt; linarith [hr_mem.2.1]
            have hqr : q = r := by
              rcases hNoTriple_F p hp q hq r hr_mem.1 hFeq hFr with h1 | h2 | h3
              · exact False.elim (hpq h1)
              · exact False.elim (hpr h2)
              · exact h3
            cases σ_side_sel
            · change ρ₀ < (-1 : ℝ) * (q.1 + 1 / 2) at hq_far
              rw [hqr] at hq_far; linarith [hρ₀.1, hr_mem.2.1]
            · change ρ₀ < (1 : ℝ) * (p.1 + 1 / 2) at hp_far
              linarith [hρ₀.1]
          · have hp_gt : -1 / 2 < p.1 := (hStr2 hpS).2.1
            obtain ⟨r, hr, hFr⟩ := hM21 p hpS
            have hr_mem := hStr1 hr
            have hpr : p ≠ r := by intro h; rw [h] at hp_gt; linarith [hr_mem.2]
            have hqr : q = r := by
              rcases hNoTriple_F p hp q hq r hr_mem.1 hFeq hFr.symm with h1 | h2 | h3
              · exact False.elim (hpq h1)
              · exact False.elim (hpr h2)
              · exact h3
            cases σ_side_sel
            · change ρ₀ < (-1 : ℝ) * (p.1 + 1 / 2) at hp_far
              linarith [hρ₀.1]
            · change ρ₀ < (1 : ℝ) * (q.1 + 1 / 2) at hq_far
              rw [hqr] at hq_far; linarith [hρ₀.1, hr_mem.2]
    · 
      intro q hq hq_lo hq_hi p hp hp_lo hFeq
      have hpq : p ≠ q := by intro h; rw [h] at hp_lo; linarith [hρ₁.1]
      have hp_sing : p ∈ diskSingSet F_norm := ⟨hp, q, hq, hpq.symm, hFeq.symm⟩
      have hp_x : p.1 = 1 / 2 := hU1_sing hp (by linarith [hρ₁.1]) hp_sing
      have hq_x : q.1 = -1 / 2 := hPartner_pos hp hq hp_x hpq hFeq.symm
      rw [hq_x] at hq_lo
      linarith [hρ₀.1, show σ * (-1 / 2 + 1 / 2) = 0 by ring]
    · 
      intro p hp_col q hq hpq hq_hi hFeq
      have hp_sing : p ∈ diskSingSet F_norm := ⟨hp_col.1, q, hq, hpq.symm, hFeq⟩
      have hp_x : p.1 = -1 / 2 := hCollarSing p hp_col hp_sing
      have hq_x : q.1 = 1 / 2 := hPartner_neg hp_col.1 hq hp_x hpq hFeq
      linarith [hρ₁.1]

  obtain ⟨ρ₁, hρ₁, hInj_U1, hInj_seam, hLocPkg⟩ := h_s3
  let σ : ℝ := nobsSideSign σ_side_sel
  let arcPairs_cand := if σ_side_sel then pairsMid' else pairsLeft'
  have hσ_cases : σ = 1 ∨ σ = -1 := by cases σ_side_sel <;> simp [σ, nobsSideSign]
  have hσ_abs : |σ| = 1 := by rcases hσ_cases with h | h <;> simp [h]

  
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCoord_le_norm : ∀ (u : R3) (i : Fin 3), |u i| ≤ ‖u‖ := by
    intro u i
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u i
  have hNorm_sq3 : ∀ u : R3, ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 := by
    intro u
    have h := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) u
    rw [Fin.sum_univ_three] at h
    have h0 : ‖u.ofLp 0‖ ^ 2 = (u 0) ^ 2 := by change |u 0| ^ 2 = (u 0) ^ 2; exact sq_abs _
    have h1 : ‖u.ofLp 1‖ ^ 2 = (u 1) ^ 2 := by change |u 1| ^ 2 = (u 1) ^ 2; exact sq_abs _
    have h2 : ‖u.ofLp 2‖ ^ 2 = (u 2) ^ 2 := by change |u 2| ^ 2 = (u 2) ^ 2; exact sq_abs _
    linarith
  have hCont_mkCube : Continuous (fun pz : (ℝ × ℝ) × ℝ => mkCubePt pz.1 pz.2) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · change Continuous (fun pz : (ℝ × ℝ) × ℝ => pz.1.1); exact continuous_fst.comp continuous_fst
    · change Continuous (fun pz : (ℝ × ℝ) × ℝ => pz.1.2); exact continuous_snd.comp continuous_fst
    · change Continuous (fun pz : (ℝ × ℝ) × ℝ => pz.2); exact continuous_snd
  have hCont_mk0 : Continuous (fun p : ℝ × ℝ => mkCubePt p 0) :=
    hCont_mkCube.comp (continuous_id.prodMk continuous_const)
  have hMk_in_cube : ∀ {p : ℝ × ℝ} {z : ℝ},
      p ∈ closedSquare2 1 → |z| ≤ 1 → mkCubePt p z ∈ closedCube3 1 := by
    intro p z hp hz i
    fin_cases i
    · exact hp.1
    · exact hp.2
    · exact hz
  have hClosed_cube : IsClosed (closedCube3 1) := by
    have hEq : closedCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 1} := by
      ext x; simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
  have hCompact_cube : IsCompact (closedCube3 1) := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) hClosed_cube ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq := hNorm_sq3 x
    have h0 : (x 0) ^ 2 ≤ 1 := by nlinarith [abs_le.mp (hx 0)]
    have h1 : (x 1) ^ 2 ≤ 1 := by nlinarith [abs_le.mp (hx 1)]
    have h2 : (x 2) ^ 2 ≤ 1 := by nlinarith [abs_le.mp (hx 2)]
    nlinarith [norm_nonneg x]
  have hClosed_sq : IsClosed (closedSquare2 1) :=
    (isClosed_le continuous_fst.abs continuous_const).inter
      (isClosed_le continuous_snd.abs continuous_const)
  have hCompact_sq : IsCompact (closedSquare2 1) := by
    have hEq : closedSquare2 1 = Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
      ext ⟨x, y⟩; simp [closedSquare2, Set.mem_Icc, abs_le]; tauto
    rw [hEq]
    exact isCompact_Icc.prod isCompact_Icc

  
  have h_s4 : ∃ (ρ₀ η_out η_in ε₀ : ℝ),
      ρ₀ ∈ Set.Ioc (0 : ℝ) ρ₁ ∧
      0 < η_in ∧ η_in ≤ η_out ∧ η_out ≤ 1 / 2 ∧
      0 < ε₀ ∧ ε₀ ≤ η_in / 4 ∧
      (let X₁ := {x : R3 | x ∈ closedCube3 1 ∧ 1 / 2 - ρ₁ ≤ x 0 ∧ |x 2| ≤ η_out}
       let X₁_in := {x : R3 | x ∈ closedCube3 1 ∧ 1 / 2 - ρ₁ / 2 ≤ x 0 ∧ |x 2| ≤ η_in}
       let X₂ := {x : R3 | x ∈ closedCube3 1 ∧ (x 0, x 1) ∈ nobsCollar2D σ ρ₀ ∧ |x 2| ≤ ε₀}
       Set.InjOn F_norm X₁ ∧
       Set.InjOn F_norm X₂ ∧
       F_norm '' X₂ ⊆ F_norm '' {x : R3 | x ∈ X₁ ∧ x 0 ∈ Set.Icc (1 / 2 - ρ₁ / 2) (3 / 4)} ∧
       (∀ q ∈ closedSquare2 1, ρ₀ ≤ σ * (q.1 + 1 / 2) → q.1 ≤ 1 / 2 - ρ₁ →
         F_norm (mkCubePt q 0) ∉ F_norm '' X₁_in) ∧
       (∀ p ∈ nobsCollar2D σ ρ₀, ∀ q ∈ closedSquare2 1,
         ρ₀ < σ * (q.1 + 1 / 2) → q.1 ≤ 1 / 2 - ρ₁ →
         ∀ s ∈ Set.Icc (-ε₀) ε₀, F_norm (mkCubePt p s) ≠ F_norm (mkCubePt q 0))) := by
    
    let S_prod : Set (R3 × R3) := closedCube3 1 ×ˢ closedCube3 1
    have hClosed_Sprod : IsClosed S_prod := hClosed_cube.prod hClosed_cube
    have hComp_Sprod : IsCompact S_prod := hCompact_cube.prod hCompact_cube
    let g_F : R3 × R3 → ℝ := fun z => ‖F_norm z.1 - F_norm z.2‖
    have hCont_gF : ContinuousOn g_F S_prod := by
      refine continuous_norm.comp_continuousOn ?_
      exact (hCont_F.comp continuous_fst.continuousOn (fun z hz => hz.1)).sub
        (hCont_F.comp continuous_snd.continuousOn (fun z hz => hz.2))
    let B_far : Set (R3 × R3) :=
      (S_prod ∩ g_F ⁻¹' Set.Iic 0) ∩
      {z : R3 × R3 | r_loc ≤ ‖z.1 - z.2‖}
    have hClosed_Bfar : IsClosed B_far :=
      (hCont_gF.preimage_isClosed_of_isClosed hClosed_Sprod isClosed_Iic).inter
        (isClosed_le continuous_const (continuous_fst.sub continuous_snd).norm)
    have hComp_Bfar : IsCompact B_far :=
      IsCompact.of_isClosed_subset hComp_Sprod hClosed_Bfar (fun _ hz => hz.1.1)

    have hTubeInj : ∀ K : Set R3, IsCompact K → K.Nonempty → K ⊆ closedCube3 1 →
        Set.InjOn F_norm K →
        ∃ δ : ℝ, 0 < δ ∧ Set.InjOn F_norm {x ∈ closedCube3 1 | ∃ k ∈ K, ‖x - k‖ ≤ δ} := by
      intro K hCompK hNeK _hSubK hInjK
      by_cases hBne : B_far.Nonempty
      · let P_all := B_far ×ˢ (K ×ˢ K)
        have hCompP : IsCompact P_all := hComp_Bfar.prod (hCompK.prod hCompK)
        have hNeP : P_all.Nonempty := hBne.prod (hNeK.prod hNeK)
        let d_tube : (R3 × R3) × (R3 × R3) → ℝ :=
          fun w => max ‖w.1.1 - w.2.1‖ ‖w.1.2 - w.2.2‖
        have hCont_dtube : Continuous d_tube :=
          ((continuous_fst.comp continuous_fst).sub (continuous_fst.comp continuous_snd)).norm.max
            (((continuous_snd.comp continuous_fst).sub (continuous_snd.comp continuous_snd)).norm)
        obtain ⟨w₀, hw₀, hMin⟩ := hCompP.exists_isMinOn hNeP hCont_dtube.continuousOn
        have hMin' : ∀ w ∈ P_all, d_tube w₀ ≤ d_tube w := isMinOn_iff.mp hMin
        have hm_pos : 0 < d_tube w₀ := by
          have hnn : 0 ≤ d_tube w₀ := le_trans (norm_nonneg _) (le_max_left _ _)
          rcases lt_or_eq_of_le hnn with hpos | hzero
          · exact hpos
          · exfalso
            have h1 : ‖w₀.1.1 - w₀.2.1‖ ≤ 0 := by
              linarith [le_max_left ‖w₀.1.1 - w₀.2.1‖ ‖w₀.1.2 - w₀.2.2‖]
            have h2 : ‖w₀.1.2 - w₀.2.2‖ ≤ 0 := by
              linarith [le_max_right ‖w₀.1.1 - w₀.2.1‖ ‖w₀.1.2 - w₀.2.2‖]
            have heq1 : w₀.1.1 = w₀.2.1 :=
              sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h1 (norm_nonneg _)))
            have heq2 : w₀.1.2 = w₀.2.2 :=
              sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h2 (norm_nonneg _)))
            have hF0 : ‖F_norm w₀.1.1 - F_norm w₀.1.2‖ ≤ 0 := hw₀.1.1.2
            have hFeq : F_norm w₀.2.1 = F_norm w₀.2.2 := by
              rw [← heq1, ← heq2]
              exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hF0 (norm_nonneg _)))
            have hk_eq : w₀.2.1 = w₀.2.2 := hInjK hw₀.2.1 hw₀.2.2 hFeq
            have hrloc : r_loc ≤ ‖w₀.1.1 - w₀.1.2‖ := hw₀.1.2
            rw [heq1, heq2, hk_eq, sub_self, norm_zero] at hrloc
            linarith
        refine ⟨d_tube w₀ / 2, by linarith, ?_⟩
        intro x₁ ⟨hx₁_c, k₁, hk₁, hd₁⟩ x₂ ⟨hx₂_c, k₂, hk₂, hd₂⟩ hFeq
        rcases lt_or_ge ‖x₁ - x₂‖ r_loc with hlt | hge
        · exact hLocInj_F x₁ hx₁_c x₂ hx₂_c hlt hFeq
        · exfalso
          have hz_B : (x₁, x₂) ∈ B_far := by
            refine ⟨⟨⟨hx₁_c, hx₂_c⟩, ?_⟩, hge⟩
            change ‖F_norm x₁ - F_norm x₂‖ ≤ 0
            rw [hFeq, sub_self, norm_zero]
          have hle := hMin' ((x₁, x₂), (k₁, k₂)) ⟨hz_B, hk₁, hk₂⟩
          have hmax : d_tube ((x₁, x₂), (k₁, k₂)) ≤ d_tube w₀ / 2 := max_le hd₁ hd₂
          linarith
      · rw [Set.not_nonempty_iff_eq_empty] at hBne
        refine ⟨1, zero_lt_one, ?_⟩
        intro x₁ ⟨hx₁_c, _⟩ x₂ ⟨hx₂_c, _⟩ hFeq
        rcases lt_or_ge ‖x₁ - x₂‖ r_loc with hlt | hge
        · exact hLocInj_F x₁ hx₁_c x₂ hx₂_c hlt hFeq
        · exfalso
          have hz_B : (x₁, x₂) ∈ B_far := by
            refine ⟨⟨⟨hx₁_c, hx₂_c⟩, ?_⟩, hge⟩
            change ‖F_norm x₁ - F_norm x₂‖ ≤ 0
            rw [hFeq, sub_self, norm_zero]
          rw [hBne] at hz_B; exact hz_B

    
    let U₁_box : Set (ℝ × ℝ) := Set.Icc (1 / 2 - ρ₁) 1 ×ˢ Set.Icc (-1 : ℝ) 1
    let K₁ : Set R3 := (fun p => mkCubePt p 0) '' U₁_box
    have hComp_K₁ : IsCompact K₁ :=
      (isCompact_Icc.prod isCompact_Icc).image hCont_mk0
    have hNe_K₁ : K₁.Nonempty :=
      ⟨mkCubePt (1 / 2, 0) 0, Set.mem_image_of_mem _
        ⟨⟨by linarith [hρ₁.1], by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩⟩
    have hSub_K₁ : K₁ ⊆ closedCube3 1 := by
      rintro _ ⟨p, ⟨hp1, hp2⟩, rfl⟩
      exact hMk_in_cube ⟨abs_le.mpr ⟨by linarith [hρ₁.2, hp1.1], hp1.2⟩, abs_le.mpr hp2⟩ (by norm_num)
    have hInj_K₁ : Set.InjOn F_norm K₁ := by
      rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ hFeq
      have hp₁_U : p₁ ∈ {p ∈ closedSquare2 1 | 1 / 2 - ρ₁ ≤ p.1} :=
        ⟨⟨abs_le.mpr ⟨by linarith [hρ₁.2, hp₁.1.1], hp₁.1.2⟩, abs_le.mpr hp₁.2⟩, hp₁.1.1⟩
      have hp₂_U : p₂ ∈ {p ∈ closedSquare2 1 | 1 / 2 - ρ₁ ≤ p.1} :=
        ⟨⟨abs_le.mpr ⟨by linarith [hρ₁.2, hp₂.1.1], hp₂.1.2⟩, abs_le.mpr hp₂.2⟩, hp₂.1.1⟩
      rw [hInj_U1 hp₁_U hp₂_U hFeq]
    obtain ⟨δ₁, hδ₁, hInj_tube₁⟩ := hTubeInj K₁ hComp_K₁ hNe_K₁ hSub_K₁ hInj_K₁
    let η_out : ℝ := min (1 / 2) δ₁
    have hη_out_pos : 0 < η_out := lt_min (by norm_num) hδ₁
    have hη_out_le : η_out ≤ 1 / 2 := min_le_left _ _
    let X₁ : Set R3 := {x : R3 | x ∈ closedCube3 1 ∧ 1 / 2 - ρ₁ ≤ x 0 ∧ |x 2| ≤ η_out}
    have hInj_X₁ : Set.InjOn F_norm X₁ := by
      refine hInj_tube₁.mono ?_
      intro x ⟨hxc, hx0, hx2⟩
      refine ⟨hxc, mkCubePt (x 0, x 1) 0, ?_, ?_⟩
      · exact Set.mem_image_of_mem _ ⟨⟨hx0, (abs_le.mp (hxc 0)).2⟩, abs_le.mp (hxc 1)⟩
      · have hsq := hNorm_sq3 (x - mkCubePt (x 0, x 1) 0)
        have hc0 : (x - mkCubePt (x 0, x 1) 0) 0 = 0 := sub_self (x 0)
        have hc1 : (x - mkCubePt (x 0, x 1) 0) 1 = 0 := sub_self (x 1)
        have hc2 : (x - mkCubePt (x 0, x 1) 0) 2 = x 2 := sub_zero (x 2)
        rw [hc0, hc1, hc2] at hsq
        have hn_eq : ‖x - mkCubePt (x 0, x 1) 0‖ ^ 2 = |x 2| ^ 2 := by rw [sq_abs]; linarith
        have hn_le : ‖x - mkCubePt (x 0, x 1) 0‖ ≤ |x 2| := by
          nlinarith [norm_nonneg (x - mkCubePt (x 0, x 1) 0), abs_nonneg (x 2)]
        exact le_trans hn_le (le_trans hx2 (min_le_right _ _))

    
    let K₂ : Set R3 := (fun y : ℝ => mkCubePt (-1 / 2, y) 0) '' Set.Icc (-1 : ℝ) 1
    have hCont_seam0 : Continuous (fun y : ℝ => mkCubePt (-1 / 2, y) 0) :=
      hCont_mk0.comp (continuous_const.prodMk continuous_id)
    have hComp_K₂ : IsCompact K₂ := isCompact_Icc.image hCont_seam0
    have hNe_K₂ : K₂.Nonempty :=
      ⟨mkCubePt (-1 / 2, 0) 0, Set.mem_image_of_mem _ ⟨by norm_num, by norm_num⟩⟩
    have hSub_K₂ : K₂ ⊆ closedCube3 1 := by
      rintro _ ⟨y, hy, rfl⟩
      exact hMk_in_cube ⟨by norm_num, abs_le.mpr hy⟩ (by norm_num)
    have hInj_K₂ : Set.InjOn F_norm K₂ := by
      rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩ hFeq
      rw [hInj_seam hy₁ hy₂ hFeq]
    obtain ⟨δ₂, hδ₂, hInj_tube₂⟩ := hTubeInj K₂ hComp_K₂ hNe_K₂ hSub_K₂ hInj_K₂

    let r₁_pull : ℝ := min (ρ₁ / 2) (min (1 / 4) η_out)
    have hr₁_pull_pos : 0 < r₁_pull :=
      lt_min (by linarith [hρ₁.1]) (lt_min (by norm_num) hη_out_pos)
    let δ_fn : ℝ → ℝ := fun y =>
      if hy : y ∈ Set.Icc (-1 : ℝ) 1 then
        Classical.choose (hSeamCov y hy r₁_pull hr₁_pull_pos)
      else 1
    have hδ_fn_spec : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
        0 < δ_fn y ∧ ∀ q' ∈ closedSquare2 1, ∀ s : ℝ,
          |s| ≤ 1 → ‖mkCubePt q' s - mkCubePt (-1 / 2, y) 0‖ < δ_fn y →
          ∃ x₁ ∈ closedCube3 1,
            ‖x₁ - mkCubePt (1 / 2, σ_ori * y) 0‖ < r₁_pull ∧ F_norm (mkCubePt q' s) = F_norm x₁ := by
      intro y hy
      dsimp only [δ_fn]
      simp only [hy, ↓reduceDIte]
      exact Classical.choose_spec (hSeamCov y hy r₁_pull hr₁_pull_pos)

    obtain ⟨b', hb'_sub, hb'_fin, hb'_cov⟩ :=
      isCompact_Icc.elim_finite_subcover_image
        (b := Set.Icc (-1 : ℝ) 1)
        (c := fun y => Metric.ball y (δ_fn y / 2))
        (fun _ _ => Metric.isOpen_ball)
        (fun y hy => Set.mem_biUnion hy (Metric.mem_ball_self (by linarith [(hδ_fn_spec y hy).1])))
    let F_sub : Finset ℝ := hb'_fin.toFinset
    have hF_ne : F_sub.Nonempty := by
      have h0_mem := hb'_cov (show (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 by constructor <;> norm_num)
      rcases Set.mem_iUnion₂.mp h0_mem with ⟨y₀, hy₀, _⟩
      exact ⟨y₀, hb'_fin.mem_toFinset.mpr hy₀⟩
    let δ_cov : ℝ := F_sub.inf' hF_ne (fun y => δ_fn y / 2)
    have hδ_cov_pos : 0 < δ_cov := by
      rw [Finset.lt_inf'_iff hF_ne]
      intro y hy
      have hy_Icc := hb'_sub (hb'_fin.mem_toFinset.mp hy)
      linarith [(hδ_fn_spec y hy_Icc).1]

    let r_pull_eff : ℝ := min (δ₂ / 2) δ_cov
    have hr_eff_pos : 0 < r_pull_eff := lt_min (by linarith) hδ_cov_pos
    let ρ₀ : ℝ := min ρ₁ r_pull_eff
    have hρ₀ : ρ₀ ∈ Set.Ioc (0 : ℝ) ρ₁ := ⟨lt_min hρ₁.1 hr_eff_pos, min_le_left _ _⟩

    
    obtain ⟨_hCandSep, _hExtSing, _hColSing, hNoCol_far, hNoCol_cf⟩ := hLocPkg ρ₀ hρ₀
    let K_far : Set (ℝ × ℝ) :=
      {q ∈ closedSquare2 1 | ρ₀ ≤ σ * (q.1 + 1 / 2) ∧ q.1 ≤ 1 / 2 - ρ₁}
    have hClosed_Kfar : IsClosed K_far :=
      hClosed_sq.inter
        ((isClosed_le continuous_const (continuous_const.mul (continuous_fst.add continuous_const))).inter
          (isClosed_le continuous_fst continuous_const))
    have hComp_Kfar : IsCompact K_far :=
      IsCompact.of_isClosed_subset hCompact_sq hClosed_Kfar (fun _ hq => hq.1)

    let X₁_top : Set R3 := {x : R3 | x ∈ closedCube3 1 ∧ 1 / 2 - ρ₁ / 2 ≤ x 0 ∧ |x 2| ≤ η_out}
    have hClosed_X1top : IsClosed X₁_top :=
      hClosed_cube.inter
        ((isClosed_le continuous_const (hCont_coord 0)).inter
          (isClosed_le (hCont_coord 2).abs continuous_const))
    have hComp_X1top : IsCompact X₁_top :=
      IsCompact.of_isClosed_subset hCompact_cube hClosed_X1top (fun _ hx => hx.1)

    let P_far_in : Set ((ℝ × ℝ) × R3) := K_far ×ˢ X₁_top
    have hClosed_Pfi : IsClosed P_far_in := hClosed_Kfar.prod hClosed_X1top
    have hComp_Pfi : IsCompact P_far_in := hComp_Kfar.prod hComp_X1top
    let g_fi : (ℝ × ℝ) × R3 → ℝ := fun z => ‖F_norm (mkCubePt z.1 0) - F_norm z.2‖
    have hCont_gfi : ContinuousOn g_fi P_far_in := by
      refine continuous_norm.comp_continuousOn ?_
      have h1 : ContinuousOn (fun z : (ℝ × ℝ) × R3 => F_norm (mkCubePt z.1 0)) P_far_in :=
        hCont_F.comp (hCont_mk0.comp continuous_fst).continuousOn
          (fun z hz => hMk_in_cube hz.1.1 (by norm_num))
      have h2 : ContinuousOn (fun z : (ℝ × ℝ) × R3 => F_norm z.2) P_far_in :=
        hCont_F.comp continuous_snd.continuousOn (fun z hz => hz.2.1)
      exact h1.sub h2
    let B_far_in : Set ((ℝ × ℝ) × R3) := P_far_in ∩ g_fi ⁻¹' Set.Iic 0
    have hClosed_Bfi : IsClosed B_far_in :=
      hCont_gfi.preimage_isClosed_of_isClosed hClosed_Pfi isClosed_Iic
    have hComp_Bfi : IsCompact B_far_in :=
      IsCompact.of_isClosed_subset hComp_Pfi hClosed_Bfi (fun _ hz => hz.1)

    have hExists_ηin : ∃ η_in : ℝ, 0 < η_in ∧ η_in ≤ η_out ∧
        ∀ q ∈ K_far, ∀ x ∈ closedCube3 1, 1 / 2 - ρ₁ / 2 ≤ x 0 → |x 2| ≤ η_in →
          F_norm (mkCubePt q 0) ≠ F_norm x := by
      by_cases hBne : B_far_in.Nonempty
      · obtain ⟨z₀, hz₀, hMin⟩ :=
          hComp_Bfi.exists_isMinOn hBne ((hCont_coord 2).abs.comp continuous_snd).continuousOn
        have hMin' : ∀ z ∈ B_far_in, |z₀.2 2| ≤ |z.2 2| := isMinOn_iff.mp hMin
        have hz_pos : 0 < |z₀.2 2| := by
          rcases lt_or_eq_of_le (abs_nonneg (z₀.2 2)) with hpos | hzero
          · exact hpos
          · exfalso
            have hz2_eq0 : z₀.2 2 = 0 := abs_eq_zero.mp hzero.symm
            have hx_eq_mk : z₀.2 = mkCubePt (z₀.2 0, z₀.2 1) 0 := by
              ext i; fin_cases i
              · rfl
              · rfl
              · exact hz2_eq0
            have hFeq : F_norm (mkCubePt z₀.1 0) = F_norm (mkCubePt (z₀.2 0, z₀.2 1) 0) := by
              rw [← hx_eq_mk]
              exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hz₀.2 (norm_nonneg _)))
            exact hNoCol_far z₀.1 hz₀.1.1.1 hz₀.1.1.2.1 hz₀.1.1.2.2
              (z₀.2 0, z₀.2 1) ⟨hz₀.1.2.1 0, hz₀.1.2.1 1⟩ hz₀.1.2.2.1 hFeq
        let η_in : ℝ := min η_out (|z₀.2 2| / 2)
        refine ⟨η_in, lt_min hη_out_pos (by linarith), min_le_left _ _, ?_⟩
        intro q hq x hxc hx0 hx2 hFeq
        have hx_top : x ∈ X₁_top := ⟨hxc, hx0, le_trans hx2 (min_le_left _ _)⟩
        have hz_mem : (q, x) ∈ B_far_in := by
          refine ⟨⟨hq, hx_top⟩, ?_⟩
          change ‖F_norm (mkCubePt q 0) - F_norm x‖ ≤ 0
          rw [hFeq, sub_self, norm_zero]
        have hle := hMin' (q, x) hz_mem
        have hx2_le : |x 2| ≤ |z₀.2 2| / 2 := le_trans hx2 (min_le_right _ _)
        linarith
      · rw [Set.not_nonempty_iff_eq_empty] at hBne
        refine ⟨η_out, hη_out_pos, le_rfl, ?_⟩
        intro q hq x hxc hx0 hx2 hFeq
        have hz_mem : (q, x) ∈ B_far_in := by
          refine ⟨⟨hq, ⟨hxc, hx0, hx2⟩⟩, ?_⟩
          change ‖F_norm (mkCubePt q 0) - F_norm x‖ ≤ 0
          rw [hFeq, sub_self, norm_zero]
        rw [hBne] at hz_mem; exact hz_mem

    obtain ⟨η_in, hη_in_pos, hη_in_le, hFarSep⟩ := hExists_ηin

    
    have hClosed_col2D : IsClosed (nobsCollar2D σ ρ₀) :=
      hClosed_sq.inter
        ((isClosed_le continuous_const (continuous_const.mul (continuous_fst.add continuous_const))).inter
          (isClosed_le (continuous_const.mul (continuous_fst.add continuous_const)) continuous_const))
    have hComp_col2D : IsCompact (nobsCollar2D σ ρ₀) :=
      IsCompact.of_isClosed_subset hCompact_sq hClosed_col2D (fun _ hp => hp.1)

    let P_col : Set ((ℝ × ℝ) × (ℝ × ℝ) × ℝ) :=
      nobsCollar2D σ ρ₀ ×ˢ (K_far ×ˢ Set.Icc (-1 : ℝ) 1)
    have hClosed_Pcol : IsClosed P_col :=
      hClosed_col2D.prod (hClosed_Kfar.prod isClosed_Icc)
    have hComp_Pcol : IsCompact P_col :=
      hComp_col2D.prod (hComp_Kfar.prod isCompact_Icc)
    let g_cf : (ℝ × ℝ) × (ℝ × ℝ) × ℝ → ℝ :=
      fun z => ‖F_norm (mkCubePt z.1 z.2.2) - F_norm (mkCubePt z.2.1 0)‖
    have hCont_gcf : ContinuousOn g_cf P_col := by
      refine continuous_norm.comp_continuousOn ?_
      have h1 : ContinuousOn (fun z : (ℝ × ℝ) × (ℝ × ℝ) × ℝ => F_norm (mkCubePt z.1 z.2.2)) P_col :=
        hCont_F.comp
          (hCont_mkCube.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).continuousOn
          (fun z hz => hMk_in_cube hz.1.1 (abs_le.mpr hz.2.2))
      have h2 : ContinuousOn (fun z : (ℝ × ℝ) × (ℝ × ℝ) × ℝ => F_norm (mkCubePt z.2.1 0)) P_col :=
        hCont_F.comp
          (hCont_mk0.comp (continuous_fst.comp continuous_snd)).continuousOn
          (fun z hz => hMk_in_cube hz.2.1.1 (by norm_num))
      exact h1.sub h2
    let C_col : Set ((ℝ × ℝ) × (ℝ × ℝ) × ℝ) :=
      (P_col ∩ g_cf ⁻¹' Set.Iic 0) ∩
      {z : (ℝ × ℝ) × (ℝ × ℝ) × ℝ | r_loc / 2 ≤ ‖mkCubePt z.1 0 - mkCubePt z.2.1 0‖}
    have hClosed_Ccol : IsClosed C_col :=
      (hCont_gcf.preimage_isClosed_of_isClosed hClosed_Pcol isClosed_Iic).inter
        (isClosed_le continuous_const
          ((hCont_mk0.comp continuous_fst).sub (hCont_mk0.comp (continuous_fst.comp continuous_snd))).norm)
    have hComp_Ccol : IsCompact C_col :=
      IsCompact.of_isClosed_subset hComp_Pcol hClosed_Ccol (fun _ hz => hz.1.1)

    have hExists_εfar : ∃ ε_far : ℝ, 0 < ε_far ∧
        ∀ p ∈ nobsCollar2D σ ρ₀, ∀ q ∈ K_far, ∀ s ∈ Set.Icc (-1 : ℝ) 1,
          r_loc / 2 ≤ ‖mkCubePt p 0 - mkCubePt q 0‖ → |s| ≤ ε_far →
          F_norm (mkCubePt p s) ≠ F_norm (mkCubePt q 0) := by
      by_cases hCne : C_col.Nonempty
      · obtain ⟨z_m, hz_m, hMin⟩ :=
          hComp_Ccol.exists_isMinOn hCne
            ((continuous_snd.comp continuous_snd).abs).continuousOn
        have hMin' : ∀ z ∈ C_col, |z_m.2.2| ≤ |z.2.2| := isMinOn_iff.mp hMin
        have hs_pos : 0 < |z_m.2.2| := by
          rcases lt_or_eq_of_le (abs_nonneg z_m.2.2) with hpos | hzero
          · exact hpos
          · exfalso
            have hs0 : z_m.2.2 = 0 := abs_eq_zero.mp hzero.symm
            have hpq : z_m.1 ≠ z_m.2.1 := by
              intro hEq
              have hd := hz_m.2
              change r_loc / 2 ≤ ‖mkCubePt z_m.1 0 - mkCubePt z_m.2.1 0‖ at hd
              rw [hEq, sub_self, norm_zero] at hd
              linarith
            have hFeq : F_norm (mkCubePt z_m.1 0) = F_norm (mkCubePt z_m.2.1 0) := by
              have h0 : ‖F_norm (mkCubePt z_m.1 z_m.2.2) - F_norm (mkCubePt z_m.2.1 0)‖ ≤ 0 :=
                hz_m.1.2
              rw [hs0] at h0
              exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _)))
            exact hNoCol_cf z_m.1 hz_m.1.1.1 z_m.2.1 hz_m.1.1.2.1.1 hpq hz_m.1.1.2.1.2.2 hFeq
        refine ⟨|z_m.2.2| / 2, by linarith, ?_⟩
        intro p hp q hq s hs hdist hs_le hFeq
        have hz_mem : (p, q, s) ∈ C_col := by
          refine ⟨⟨⟨hp, hq, hs⟩, ?_⟩, hdist⟩
          change ‖F_norm (mkCubePt p s) - F_norm (mkCubePt q 0)‖ ≤ 0
          rw [hFeq, sub_self, norm_zero]
        linarith [hMin' (p, q, s) hz_mem]
      · rw [Set.not_nonempty_iff_eq_empty] at hCne
        refine ⟨1, zero_lt_one, ?_⟩
        intro p hp q hq s hs hdist _ hFeq
        have hz_mem : (p, q, s) ∈ C_col := by
          refine ⟨⟨⟨hp, hq, hs⟩, ?_⟩, hdist⟩
          change ‖F_norm (mkCubePt p s) - F_norm (mkCubePt q 0)‖ ≤ 0
          rw [hFeq, sub_self, norm_zero]
        rw [hCne] at hz_mem; exact hz_mem

    obtain ⟨ε_far, hε_far_pos, hAvoid_Ccol⟩ := hExists_εfar
    let ε₀ : ℝ := min (η_in / 4) (min r_pull_eff (min (r_loc / 4) ε_far))
    have hε₀_pos : 0 < ε₀ :=
      lt_min (by linarith) (lt_min hr_eff_pos (lt_min (by linarith) hε_far_pos))
    have hε₀_le : ε₀ ≤ η_in / 4 := min_le_left _ _
    have hε₀_eff : ε₀ ≤ r_pull_eff := le_trans (min_le_right _ _) (min_le_left _ _)
    have hε₀_rloc : ε₀ ≤ r_loc / 4 :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hε₀_far : ε₀ ≤ ε_far :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))

    let X₂ : Set R3 :=
      {x : R3 | x ∈ closedCube3 1 ∧ (x 0, x 1) ∈ nobsCollar2D σ ρ₀ ∧ |x 2| ≤ ε₀}

    have hCol_abs_x0 : ∀ x ∈ X₂, |x 0 + 1 / 2| ≤ ρ₀ := by
      intro x ⟨_, ⟨_, hlo, hhi⟩, _⟩
      have h1 : |σ * (x 0 + 1 / 2)| ≤ ρ₀ := abs_le.mpr ⟨by linarith [hρ₀.1], hhi⟩
      rwa [abs_mul, hσ_abs, one_mul] at h1

    
    have hInj_X₂ : Set.InjOn F_norm X₂ := by
      refine hInj_tube₂.mono ?_
      intro x hx
      refine ⟨hx.1, mkCubePt (-1 / 2, x 1) 0,
        Set.mem_image_of_mem _ (abs_le.mp (hx.1 1)), ?_⟩
      have hsq := hNorm_sq3 (x - mkCubePt (-1 / 2, x 1) 0)
      have hc0 : (x - mkCubePt (-1 / 2, x 1) 0) 0 = x 0 + 1 / 2 := by
        change x 0 - (-1 / 2) = x 0 + 1 / 2; ring
      have hc1 : (x - mkCubePt (-1 / 2, x 1) 0) 1 = 0 := sub_self (x 1)
      have hc2 : (x - mkCubePt (-1 / 2, x 1) 0) 2 = x 2 := sub_zero (x 2)
      rw [hc0, hc1, hc2] at hsq
      have ha0 : |x 0 + 1 / 2| ≤ δ₂ / 2 :=
        le_trans (hCol_abs_x0 x hx) (le_trans (min_le_right _ _) (min_le_left _ _))
      have ha2 : |x 2| ≤ δ₂ / 2 :=
        le_trans hx.2.2 (le_trans hε₀_eff (min_le_left _ _))
      have h0_sq : (x 0 + 1 / 2) ^ 2 ≤ (δ₂ / 2) ^ 2 := by
        rw [← sq_abs (x 0 + 1 / 2)]; nlinarith [abs_nonneg (x 0 + 1 / 2)]
      have h2_sq : (x 2) ^ 2 ≤ (δ₂ / 2) ^ 2 := by
        rw [← sq_abs (x 2)]; nlinarith [abs_nonneg (x 2)]
      nlinarith [norm_nonneg (x - mkCubePt (-1 / 2, x 1) 0)]

    
    have hImg_X₂ : F_norm '' X₂ ⊆
        F_norm '' {x : R3 | x ∈ X₁ ∧ x 0 ∈ Set.Icc (1 / 2 - ρ₁ / 2) (3 / 4)} := by
      rintro _ ⟨x, hx, rfl⟩
      have hx1_Icc : x 1 ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (hx.1 1)
      rcases Set.mem_iUnion₂.mp (hb'_cov hx1_Icc) with ⟨y_i, hy_i_b', hy_i_ball⟩
      have hy_i_Icc : y_i ∈ Set.Icc (-1 : ℝ) 1 := hb'_sub hy_i_b'
      have hy_i_F : y_i ∈ F_sub := hb'_fin.mem_toFinset.mpr hy_i_b'
      have hcov_le : δ_cov ≤ δ_fn y_i / 2 := Finset.inf'_le (fun y => δ_fn y / 2) hy_i_F
      obtain ⟨hδi_pos, hLift_yi⟩ := hδ_fn_spec y_i hy_i_Icc
      have hd1 : |x 1 - y_i| < δ_fn y_i / 2 := by
        simpa [Real.dist_eq] using Metric.mem_ball.mp hy_i_ball
      have hd0 : |x 0 + 1 / 2| ≤ δ_fn y_i / 2 :=
        le_trans (hCol_abs_x0 x hx)
          (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) hcov_le))
      have hd2 : |x 2| ≤ δ_fn y_i / 2 :=
        le_trans hx.2.2 (le_trans hε₀_eff (le_trans (min_le_right _ _) hcov_le))
      have hx_eq_mk : mkCubePt (x 0, x 1) (x 2) = x := by
        ext i; fin_cases i <;> rfl
      have hdist_lt : ‖mkCubePt (x 0, x 1) (x 2) - mkCubePt (-1 / 2, y_i) 0‖ < δ_fn y_i := by
        have hsq := hNorm_sq3 (mkCubePt (x 0, x 1) (x 2) - mkCubePt (-1 / 2, y_i) 0)
        have hc0 : (mkCubePt (x 0, x 1) (x 2) - mkCubePt (-1 / 2, y_i) 0) 0 = x 0 + 1 / 2 := by
          change x 0 - (-1 / 2) = x 0 + 1 / 2; ring
        have hc1 : (mkCubePt (x 0, x 1) (x 2) - mkCubePt (-1 / 2, y_i) 0) 1 = x 1 - y_i := rfl
        have hc2 : (mkCubePt (x 0, x 1) (x 2) - mkCubePt (-1 / 2, y_i) 0) 2 = x 2 := sub_zero _
        rw [hc0, hc1, hc2] at hsq
        have s0 : (x 0 + 1 / 2) ^ 2 ≤ (δ_fn y_i / 2) ^ 2 := by
          rw [← sq_abs (x 0 + 1 / 2)]; nlinarith [abs_nonneg (x 0 + 1 / 2)]
        have s1 : (x 1 - y_i) ^ 2 < (δ_fn y_i / 2) ^ 2 := by
          rw [← sq_abs (x 1 - y_i)]; nlinarith [abs_nonneg (x 1 - y_i)]
        have s2 : (x 2) ^ 2 ≤ (δ_fn y_i / 2) ^ 2 := by
          rw [← sq_abs (x 2)]; nlinarith [abs_nonneg (x 2)]
        nlinarith [norm_nonneg (mkCubePt (x 0, x 1) (x 2) - mkCubePt (-1 / 2, y_i) 0)]
      obtain ⟨z₁, hz₁_c, hz₁_dist, hz₁_Feq⟩ :=
        hLift_yi (x 0, x 1) hx.2.1.1 (x 2) (hx.1 2) hdist_lt
      rw [hx_eq_mk] at hz₁_Feq
      have hc0_le : |z₁ 0 - 1 / 2| < r₁_pull :=
        lt_of_le_of_lt (hCoord_le_norm (z₁ - mkCubePt (1 / 2, σ_ori * y_i) 0) 0) hz₁_dist
      have hc2_le : |z₁ 2| < r₁_pull := by
        have h := hCoord_le_norm (z₁ - mkCubePt (1 / 2, σ_ori * y_i) 0) 2
        change |z₁ 2 - 0| ≤ _ at h
        rw [sub_zero] at h
        exact lt_of_le_of_lt h hz₁_dist
      have hr_ρ : r₁_pull ≤ ρ₁ / 2 := min_le_left _ _
      have hr_14 : r₁_pull ≤ 1 / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
      have hr_η : r₁_pull ≤ η_out := le_trans (min_le_right _ _) (min_le_right _ _)
      have hz₁_x0 : z₁ 0 ∈ Set.Icc (1 / 2 - ρ₁ / 2) (3 / 4) :=
        ⟨by linarith [(abs_lt.mp hc0_le).1], by linarith [(abs_lt.mp hc0_le).2]⟩
      have hz₁_X₁ : z₁ ∈ X₁ :=
        ⟨hz₁_c, by linarith [hz₁_x0.1, hρ₁.1], le_of_lt (lt_of_lt_of_le hc2_le hr_η)⟩
      exact ⟨z₁, ⟨hz₁_X₁, hz₁_x0⟩, hz₁_Feq.symm⟩

    refine ⟨ρ₀, η_out, η_in, ε₀, hρ₀, hη_in_pos, hη_in_le, hη_out_le, hε₀_pos, hε₀_le,
      hInj_X₁, hInj_X₂, hImg_X₂, ?_, ?_⟩
    · intro q hq hq_lo hq_hi hIn
      rcases hIn with ⟨x, ⟨hxc, hx0, hx2⟩, hFeq⟩
      exact hFarSep q ⟨hq, hq_lo, hq_hi⟩ x hxc hx0 hx2 hFeq.symm
    · intro p hp q hq hq_gt hq_hi s hs hFeq
      have hs_abs : |s| ≤ ε₀ := abs_le.mpr hs
      have hs_le1 : |s| ≤ 1 := le_trans hs_abs (by linarith)
      rcases lt_or_ge ‖mkCubePt p 0 - mkCubePt q 0‖ (r_loc / 2) with hlt | hge
      · have hd_ps : ‖mkCubePt p s - mkCubePt p 0‖ = |s| := by
          have hsq := hNorm_sq3 (mkCubePt p s - mkCubePt p 0)
          have hc0 : (mkCubePt p s - mkCubePt p 0) 0 = 0 := sub_self p.1
          have hc1 : (mkCubePt p s - mkCubePt p 0) 1 = 0 := sub_self p.2
          have hc2 : (mkCubePt p s - mkCubePt p 0) 2 = s := sub_zero s
          rw [hc0, hc1, hc2] at hsq
          have hsq' : ‖mkCubePt p s - mkCubePt p 0‖ ^ 2 = |s| ^ 2 := by rw [sq_abs]; linarith
          nlinarith [norm_nonneg (mkCubePt p s - mkCubePt p 0), abs_nonneg s]
        have htot : ‖mkCubePt p s - mkCubePt q 0‖ < r_loc := by
          calc ‖mkCubePt p s - mkCubePt q 0‖
              = ‖(mkCubePt p s - mkCubePt p 0) + (mkCubePt p 0 - mkCubePt q 0)‖ := by abel_nf
            _ ≤ ‖mkCubePt p s - mkCubePt p 0‖ + ‖mkCubePt p 0 - mkCubePt q 0‖ := norm_add_le _ _
            _ < r_loc := by linarith [hd_ps]
        have hEq_pt := hLocInj_F _ (hMk_in_cube hp.1 hs_le1) _ (hMk_in_cube hq (by norm_num)) htot hFeq
        have hpq1 : p.1 = q.1 := congrArg (fun x : R3 => x 0) hEq_pt
        have hp_le : σ * (q.1 + 1 / 2) ≤ ρ₀ := hpq1 ▸ hp.2.2
        linarith
      · exact hAvoid_Ccol p hp q ⟨hq, le_of_lt hq_gt, hq_hi⟩ s (abs_le.mp hs_le1) hge
          (le_trans hs_abs hε₀_far) hFeq

  obtain ⟨ρ₀, η_out, η_in, ε₀, hρ₀_ρ₁, hη_in, hη_le, hη_out_le, hε₀, hε₀_le,
    hInj_X₁, hInj_X₂, hImg_X₂, hFarSep, hCollarFarSep⟩ := h_s4
  have hρ₀ : ρ₀ ∈ Set.Ioc (0 : ℝ) (1 / 8) := ⟨hρ₀_ρ₁.1, le_trans hρ₀_ρ₁.2 hρ₁.2⟩
  obtain ⟨hCandSep, hExtSing, hCollarSing, _, _⟩ := hLocPkg ρ₀ hρ₀_ρ₁

  let X₁ : Set R3 := {x : R3 | x ∈ closedCube3 1 ∧ 1 / 2 - ρ₁ ≤ x 0 ∧ |x 2| ≤ η_out}
  let X₁_in : Set R3 := {x : R3 | x ∈ closedCube3 1 ∧ 1 / 2 - ρ₁ / 2 ≤ x 0 ∧ |x 2| ≤ η_in}
  let X₂ : Set R3 := {x : R3 | x ∈ closedCube3 1 ∧ (x 0, x 1) ∈ nobsCollar2D σ ρ₀ ∧ |x 2| ≤ ε₀}

  
  have hInner_mkR3 : ∀ (a b c : ℝ) (x : R3),
      inner ℝ (BraidClosure.mkR3 a b c) x = a * x 0 + b * x 1 + c * x 2 := by
    intro a b c x
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [BraidClosure.mkR3]
    ring

  have hBoxCell_eq : ∀ a b : R3, polyCellSet (boxPolyCell a b) = closedBox3 a b := by
    intro a b
    ext x
    simp only [polyCellSet, boxPolyCell, List.mem_cons, List.not_mem_nil, or_false,
      closedBox3, Set.mem_ofPred_eq]
    constructor
    · intro hx i
      have h0p := hx _ (Or.inl rfl)
      have h0m := hx _ (Or.inr (Or.inl rfl))
      have h1p := hx _ (Or.inr (Or.inr (Or.inl rfl)))
      have h1m := hx _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      have h2p := hx _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      have h2m := hx _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      dsimp only at h0p h0m h1p h1m h2p h2m
      rw [hInner_mkR3] at h0p h0m h1p h1m h2p h2m
      fin_cases i
      · change a 0 ≤ x 0 ∧ x 0 ≤ b 0; exact ⟨by linarith, by linarith⟩
      · change a 1 ≤ x 1 ∧ x 1 ≤ b 1; exact ⟨by linarith, by linarith⟩
      · change a 2 ≤ x 2 ∧ x 2 ≤ b 2; exact ⟨by linarith, by linarith⟩
    · intro hx p hp
      have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> rw [hInner_mkR3] <;> linarith

  let a₁ : R3 := BraidClosure.mkR3 (1 / 2 - ρ₁) (-1) (-η_out)
  let b₁ : R3 := BraidClosure.mkR3 1 1 η_out
  let H_X₁ : PolyCell3 := boxPolyCell a₁ b₁
  have hHX₁ : polyCellSet H_X₁ = X₁ := by
    rw [hBoxCell_eq]
    ext x
    constructor
    · intro hx
      have h0 : 1 / 2 - ρ₁ ≤ x 0 ∧ x 0 ≤ 1 := hx 0
      have h1 : -1 ≤ x 1 ∧ x 1 ≤ 1 := hx 1
      have h2 : -η_out ≤ x 2 ∧ x 2 ≤ η_out := hx 2
      refine ⟨?_, h0.1, abs_le.mpr h2⟩
      intro i; fin_cases i
      · change |x 0| ≤ 1; exact abs_le.mpr ⟨by linarith [hρ₁.2], h0.2⟩
      · change |x 1| ≤ 1; exact abs_le.mpr h1
      · change |x 2| ≤ 1; exact abs_le.mpr ⟨by linarith [hη_out_le], by linarith [hη_out_le]⟩
    · rintro ⟨hxc, hx0, hx2⟩ i
      fin_cases i
      · change 1 / 2 - ρ₁ ≤ x 0 ∧ x 0 ≤ 1; exact ⟨hx0, (abs_le.mp (hxc 0)).2⟩
      · change -1 ≤ x 1 ∧ x 1 ≤ 1; exact abs_le.mp (hxc 1)
      · change -η_out ≤ x 2 ∧ x 2 ≤ η_out; exact abs_le.mp hx2

  let a₀ : ℝ := if σ_side_sel then -1 / 2 else -1 / 2 - ρ₀
  let b₀ : ℝ := if σ_side_sel then -1 / 2 + ρ₀ else -1 / 2
  let a₂ : R3 := BraidClosure.mkR3 a₀ (-1) (-ε₀)
  let b₂ : R3 := BraidClosure.mkR3 b₀ 1 ε₀
  let H_X₂ : PolyCell3 := boxPolyCell a₂ b₂
  have hHX₂ : polyCellSet H_X₂ = X₂ := by
    rw [hBoxCell_eq]
    ext x
    have hε₀_le1 : ε₀ ≤ 1 := by linarith
    constructor
    · intro hx
      have h0 : a₀ ≤ x 0 ∧ x 0 ≤ b₀ := hx 0
      have h1 : -1 ≤ x 1 ∧ x 1 ≤ 1 := hx 1
      have h2 : -ε₀ ≤ x 2 ∧ x 2 ≤ ε₀ := hx 2
      cases σ_side_sel <;> dsimp [a₀, b₀] at h0
      · have hx0_abs : |x 0| ≤ 1 := abs_le.mpr ⟨by linarith [hρ₀.2], by linarith⟩
        refine ⟨?_, ⟨⟨hx0_abs, abs_le.mpr h1⟩, ?_, ?_⟩, abs_le.mpr h2⟩
        · intro i; fin_cases i
          · change |x 0| ≤ 1; exact hx0_abs
          · change |x 1| ≤ 1; exact abs_le.mpr h1
          · change |x 2| ≤ 1; exact abs_le.mpr ⟨by linarith, by linarith⟩
        · change 0 ≤ (-1 : ℝ) * (x 0 + 1 / 2); linarith
        · change (-1 : ℝ) * (x 0 + 1 / 2) ≤ ρ₀; linarith
      · have hx0_abs : |x 0| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith [hρ₀.2]⟩
        refine ⟨?_, ⟨⟨hx0_abs, abs_le.mpr h1⟩, ?_, ?_⟩, abs_le.mpr h2⟩
        · intro i; fin_cases i
          · change |x 0| ≤ 1; exact hx0_abs
          · change |x 1| ≤ 1; exact abs_le.mpr h1
          · change |x 2| ≤ 1; exact abs_le.mpr ⟨by linarith, by linarith⟩
        · change 0 ≤ (1 : ℝ) * (x 0 + 1 / 2); linarith
        · change (1 : ℝ) * (x 0 + 1 / 2) ≤ ρ₀; linarith
    · rintro ⟨hxc, ⟨_, hlo, hhi⟩, hx2⟩ i
      fin_cases i
      · change a₀ ≤ x 0 ∧ x 0 ≤ b₀
        cases σ_side_sel <;> dsimp [a₀, b₀]
        · change 0 ≤ (-1 : ℝ) * (x 0 + 1 / 2) at hlo
          change (-1 : ℝ) * (x 0 + 1 / 2) ≤ ρ₀ at hhi
          exact ⟨by linarith, by linarith⟩
        · change 0 ≤ (1 : ℝ) * (x 0 + 1 / 2) at hlo
          change (1 : ℝ) * (x 0 + 1 / 2) ≤ ρ₀ at hhi
          exact ⟨by linarith, by linarith⟩
      · change -1 ≤ x 1 ∧ x 1 ≤ 1; exact abs_le.mp (hxc 1)
      · change -ε₀ ≤ x 2 ∧ x 2 ≤ ε₀; exact abs_le.mp hx2

  have isClosed_polyCell : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    have hEq : polyCellSet H = ⋂ p ∈ H, {x : R3 | inner ℝ p.1 x ≤ p.2} := by
      ext x; simp [polyCellSet]
    rw [hEq]
    exact isClosed_biInter fun p _ => isClosed_le (continuous_const.inner continuous_id) continuous_const

  have convex_polyCell : ∀ H : PolyCell3, Convex ℝ (polyCellSet H) := by
    intro H x hx y hy a b ha hb hab p hp
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc a * inner ℝ p.1 x + b * inner ℝ p.1 y
        ≤ a * p.2 + b * p.2 :=
          add_le_add (mul_le_mul_of_nonneg_left (hx p hp) ha)
            (mul_le_mul_of_nonneg_left (hy p hp) hb)
      _ = (a + b) * p.2 := by ring
      _ = p.2 := by rw [hab, one_mul]

  have hClosed_X₂ : IsClosed X₂ := hHX₂ ▸ isClosed_polyCell H_X₂
  have hComp_X₂ : IsCompact X₂ :=
    IsCompact.of_isClosed_subset hCompact_cube hClosed_X₂ (fun _ hx => hx.1)
  have hPart_HX₂ : IsPolyCellPartition X₂ [H_X₂] := by
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      simp only [List.mem_singleton] at hH
      subst hH
      rw [hBoxCell_eq]
      have ha₀_lt : a₀ < b₀ := by
        cases σ_side_sel <;> dsimp [a₀, b₀] <;> linarith [hρ₀.1]
      have hOpenBox : IsOpen (openBox3 a₂ b₂) := by
        have hEq : openBox3 a₂ b₂ = ⋂ i : Fin 3, {x : R3 | a₂ i < x i ∧ x i < b₂ i} := by
          ext x; simp [openBox3]
        rw [hEq]
        exact isOpen_iInter_of_finite fun i =>
          (isOpen_lt continuous_const (hCont_coord i)).inter
            (isOpen_lt (hCont_coord i) continuous_const)
      have hSubBox : openBox3 a₂ b₂ ⊆ closedBox3 a₂ b₂ :=
        fun _ hx i => ⟨le_of_lt (hx i).1, le_of_lt (hx i).2⟩
      refine ⟨BraidClosure.mkR3 ((a₀ + b₀) / 2) 0 0, interior_maximal hSubBox hOpenBox ?_⟩
      intro i; fin_cases i
      · change a₀ < (a₀ + b₀) / 2 ∧ (a₀ + b₀) / 2 < b₀; exact ⟨by linarith, by linarith⟩
      · change (-1 : ℝ) < 0 ∧ (0 : ℝ) < 1; norm_num
      · change -ε₀ < 0 ∧ 0 < ε₀; exact ⟨by linarith, by linarith⟩
    · intro i j hij
      have hi0 : i.val = 0 := Nat.lt_one_iff.mp i.isLt
      have hj0 : j.val = 0 := Nat.lt_one_iff.mp j.isLt
      exact False.elim (hij (Fin.ext (hi0.trans hj0.symm)))
    · ext x; simp [hHX₂]

  
  have h_s5 : ∃ Φ₂₁ : R3 → R3,
      IsPiecewiseAffineMapOn X₂ Φ₂₁ ∧
      Set.InjOn Φ₂₁ X₂ ∧
      Set.MapsTo Φ₂₁ X₂ X₁ ∧
      (∀ x ∈ X₂, F_norm (Φ₂₁ x) = F_norm x) := by
    
    have hClosed_X₁ : IsClosed X₁ := hHX₁ ▸ isClosed_polyCell H_X₁
    have hComp_X₁ : IsCompact X₁ :=
      IsCompact.of_isClosed_subset hCompact_cube hClosed_X₁ (fun _ hx => hx.1)
    have : CompactSpace ↥X₁ := isCompact_iff_compactSpace.mp hComp_X₁
    let f_sub : ↥X₁ → ↥(F_norm '' X₁) :=
      fun u => ⟨F_norm u.1, Set.mem_image_of_mem F_norm u.2⟩
    have hf_bij : Function.Bijective f_sub := by
      refine ⟨?_, ?_⟩
      · intro u₁ u₂ hEq
        exact Subtype.ext (hInj_X₁ u₁.2 u₂.2 (congrArg Subtype.val hEq))
      · rintro ⟨w, x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, rfl⟩
    let e_X₁ : ↥X₁ ≃ ↥(F_norm '' X₁) := Equiv.ofBijective f_sub hf_bij
    have hCont_e : Continuous e_X₁ := by
      change Continuous f_sub
      exact ((hCont_F.mono (fun _ hx => hx.1)).comp_continuous
        continuous_subtype_val (fun u => u.2)).subtype_mk _
    let hHomeo : ↥X₁ ≃ₜ ↥(F_norm '' X₁) := hCont_e.homeoOfEquivCompactToT2
    have hImg_sub_X₁ : F_norm '' X₂ ⊆ F_norm '' X₁ :=
      Set.Subset.trans hImg_X₂ (Set.image_mono (fun _ hx => hx.1))

    let Φ : R3 → R3 := fun y =>
      if hy : y ∈ X₂ then
        (hHomeo.symm ⟨F_norm y, hImg_sub_X₁ (Set.mem_image_of_mem F_norm hy)⟩).1
      else 0

    have hMaps_Φ : Set.MapsTo Φ X₂ X₁ := by
      intro y hy
      dsimp only [Φ]; simp only [hy, ↓reduceDIte]
      exact (hHomeo.symm _).2

    have hEqF_Φ : ∀ y ∈ X₂, F_norm (Φ y) = F_norm y := by
      intro y hy
      dsimp only [Φ]; simp only [hy, ↓reduceDIte]
      let w_sub : ↥(F_norm '' X₁) := ⟨F_norm y, hImg_sub_X₁ (Set.mem_image_of_mem F_norm hy)⟩
      have hright : hHomeo (hHomeo.symm w_sub) = w_sub := hHomeo.right_inv w_sub
      exact congrArg Subtype.val hright

    have hInj_Φ : Set.InjOn Φ X₂ := by
      intro y₁ hy₁ y₂ hy₂ hEq
      apply hInj_X₂ hy₁ hy₂
      rw [← hEqF_Φ y₁ hy₁, hEq, hEqF_Φ y₂ hy₂]

    have hCont_Φ : ContinuousOn Φ X₂ := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hDomEq : X₂.domRestrict Φ = fun u : ↥X₂ =>
          (hHomeo.symm ⟨F_norm u.1, hImg_sub_X₁ (Set.mem_image_of_mem F_norm u.2)⟩).1 := by
        ext u; dsimp [Set.domRestrict, Φ]; simp only [u.2, ↓reduceDIte]
      rw [hDomEq]
      have hCont_in : Continuous (fun u : ↥X₂ =>
          (⟨F_norm u.1, hImg_sub_X₁ (Set.mem_image_of_mem F_norm u.2)⟩ : ↥(F_norm '' X₁))) :=
        ((hCont_F.mono (fun _ hx => hx.1)).comp_continuous
          continuous_subtype_val (fun u => u.2)).subtype_mk _
      exact continuous_subtype_val.comp (hHomeo.continuous_invFun.comp hCont_in)

    
    let A_fwd : Fin cells_F.length → (R3 →ᵃ[ℝ] (Fin V.n → ℝ)) :=
      fun i => Classical.choose (hAff_only (cells_F[i.val]'i.isLt) (List.getElem_mem _))
    have hA_fwd_eq : ∀ (i : Fin cells_F.length),
        Set.EqOn F_norm (A_fwd i) (polyCellSet (cells_F[i.val]'i.isLt)) :=
      fun i => Classical.choose_spec (hAff_only (cells_F[i.val]'i.isLt) (List.getElem_mem _))

    have hCell_sub_cube : ∀ H ∈ cells_F, polyCellSet H ⊆ closedCube3 1 := by
      intro H hH x hx
      rw [hPart_F.2.2]
      exact ⟨H, hH, hx⟩

    have hKer_bot : ∀ i : Fin cells_F.length, (A_fwd i).linear.ker = ⊥ := by
      intro i
      rw [Submodule.eq_bot_iff]
      intro d hd
      by_contra hd_ne
      have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
      obtain ⟨x₀, hx₀⟩ := hPart_F.1 (cells_F[i.val]'i.isLt) (List.getElem_mem _)
      obtain ⟨r₀, hr₀_pos, hball_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
      let ρ : ℝ := min (r₀ / 2) (r_loc / 2)
      have hρ_pos : 0 < ρ := lt_min (by linarith) (by linarith)
      let s : ℝ := ρ / ‖d‖
      have hs_pos : 0 < s := div_pos hρ_pos hd_pos
      let x₁ : R3 := (s • d) +ᵥ x₀
      have hdiff : x₁ - x₀ = s • d := add_sub_cancel_right (s • d) x₀
      have hnorm_diff : ‖x₁ - x₀‖ = ρ := by
        rw [hdiff, norm_smul, Real.norm_of_nonneg (le_of_lt hs_pos)]
        exact div_mul_cancel₀ ρ (ne_of_gt hd_pos)
      have hx₀_cell : x₀ ∈ polyCellSet (cells_F[i.val]'i.isLt) :=
        hball_sub (Metric.mem_ball_self hr₀_pos)
      have hx₁_cell : x₁ ∈ polyCellSet (cells_F[i.val]'i.isLt) := by
        refine hball_sub (Metric.mem_ball.mpr ?_)
        rw [dist_eq_norm, hnorm_diff]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hSub_i := hCell_sub_cube (cells_F[i.val]'i.isLt) (List.getElem_mem _)
      have hFeq : F_norm x₁ = F_norm x₀ := by
        rw [hA_fwd_eq i hx₁_cell, hA_fwd_eq i hx₀_cell]
        change A_fwd i ((s • d) +ᵥ x₀) = A_fwd i x₀
        rw [(A_fwd i).map_vadd x₀ (s • d), map_smul, LinearMap.mem_ker.mp hd, smul_zero, zero_vadd]
      have hx_eq := hLocInj_F x₁ (hSub_i hx₁_cell) x₀ (hSub_i hx₀_cell)
        (by rw [hnorm_diff]; exact lt_of_le_of_lt (min_le_right _ _) (by linarith)) hFeq
      have hsd0 : s • d = 0 := by rw [← hdiff, hx_eq, sub_self]
      rcases smul_eq_zero.mp hsd0 with hs0 | hd0
      · linarith
      · exact hd_ne hd0

    let L_inv : Fin cells_F.length → ((Fin V.n → ℝ) →ₗ[ℝ] R3) :=
      fun i => Classical.choose (LinearMap.exists_leftInverse_of_injective (A_fwd i).linear (hKer_bot i))
    have hL_inv : ∀ (i : Fin cells_F.length) (u : R3), L_inv i ((A_fwd i).linear u) = u := by
      intro i u
      have h := Classical.choose_spec
        (LinearMap.exists_leftInverse_of_injective (A_fwd i).linear (hKer_bot i))
      exact LinearMap.congr_fun h u

    let A_inv : Fin cells_F.length → ((Fin V.n → ℝ) →ᵃ[ℝ] R3) :=
      fun i => (L_inv i).toAffineMap + AffineMap.const ℝ (Fin V.n → ℝ) (- L_inv i (A_fwd i 0))
    have hA_inv : ∀ (i : Fin cells_F.length) (u : R3), A_inv i (A_fwd i u) = u := by
      intro i u
      have hAu : A_fwd i u = (A_fwd i).linear u + A_fwd i 0 := by
        have h := (A_fwd i).map_vadd 0 u
        change A_fwd i (u + 0) = (A_fwd i).linear u + A_fwd i 0 at h
        rwa [add_zero] at h
      change L_inv i (A_fwd i u) + (- L_inv i (A_fwd i 0)) = u
      rw [hAu, map_add, hL_inv i u]
      abel

    
    have hCell_append : ∀ H₁ H₂ : PolyCell3,
        polyCellSet (H₁ ++ H₂) = polyCellSet H₁ ∩ polyCellSet H₂ := by
      intro H₁ H₂
      ext x
      simp only [polyCellSet, List.mem_append, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun h => ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩,
             fun ⟨h1, h2⟩ p hp => hp.elim (h1 p) (h2 p)⟩

    have hHalfSpace_int : ∀ (H : PolyCell3) (q : R3 × ℝ) (x : R3),
        (interior (polyCellSet H)).Nonempty → x ∈ polyCellSet H → inner ℝ q.1 x < q.2 →
        (interior (polyCellSet (H ++ [q]))).Nonempty := by
      intro H q x ⟨y, hy⟩ hx hlt
      obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
      let γ : ℝ → R3 := fun t => (1 - t) • x + t • y
      have hCont_γ : Continuous (fun t : ℝ => inner ℝ q.1 (γ t)) :=
        continuous_const.inner
          (((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const))
      have h0_lt : inner ℝ q.1 (γ 0) < q.2 := by simpa [γ] using hlt
      obtain ⟨δ, hδ_pos, hδ_lt⟩ :=
        Metric.isOpen_iff.mp (isOpen_lt hCont_γ continuous_const) 0 h0_lt
      let t₀ : ℝ := min (1 / 2) (δ / 2)
      have ht₀_pos : 0 < t₀ := lt_min (by norm_num) (by linarith)
      have ht₀_lt1 : t₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have hγ_q : inner ℝ q.1 (γ t₀) < q.2 := by
        apply hδ_lt
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
        exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
      have hγ_intH : γ t₀ ∈ interior (polyCellSet H) := by
        rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
        refine ⟨t₀ * r, mul_pos ht₀_pos hr_pos, ?_⟩
        intro z hz
        let y' : R3 := y + t₀⁻¹ • (z - γ t₀)
        have hy'_ball : y' ∈ Metric.ball y r := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hsub : y' - y = t₀⁻¹ • (z - γ t₀) := by dsimp [y']; abel
          rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt ht₀_pos))]
          have hdist : ‖z - γ t₀‖ < t₀ * r := by rwa [Metric.mem_ball, dist_eq_norm] at hz
          exact (inv_mul_lt_iff₀ ht₀_pos).mpr hdist
        have hz_eq : (1 - t₀) • x + t₀ • y' = z := by
          dsimp [y', γ]
          rw [smul_add, smul_smul, mul_inv_cancel₀ (ne_of_gt ht₀_pos), one_smul]
          abel
        rw [← hz_eq]
        exact convex_polyCell H hx (hball hy'_ball) (by linarith) (le_of_lt ht₀_pos) (by ring)
      let U_open : Set R3 := interior (polyCellSet H) ∩ {z : R3 | inner ℝ q.1 z < q.2}
      have hOpen_U : IsOpen U_open :=
        isOpen_interior.inter (isOpen_lt (continuous_const.inner continuous_id) continuous_const)
      have hSub_U : U_open ⊆ polyCellSet (H ++ [q]) := by
        intro z ⟨hzH, hzq⟩
        rw [hCell_append]
        refine ⟨interior_subset hzH, ?_⟩
        intro p' hp'
        simp only [List.mem_singleton] at hp'
        subst hp'
        exact le_of_lt hzq
      exact ⟨γ t₀, interior_maximal hSub_U hOpen_U ⟨hγ_intH, hγ_q⟩⟩

    have hSplitOne_sub : ∀ (p : R3 × ℝ) (H K : PolyCell3),
        K ∈ ocSplitPolyCellByPlane p H → polyCellSet K ⊆ polyCellSet H := by
      intro p H K hK
      unfold ocSplitPolyCellByPlane at hK
      split_ifs at hK with hp0
      · simp only [List.mem_singleton] at hK; subst hK; exact Set.Subset.rfl
      · rw [List.mem_filter] at hK
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hK
        rcases hK.1 with rfl | rfl <;> rw [hCell_append] <;> exact Set.inter_subset_left

    have hSplitOne_int : ∀ (p : R3 × ℝ) (H K : PolyCell3),
        (interior (polyCellSet H)).Nonempty → K ∈ ocSplitPolyCellByPlane p H →
        (interior (polyCellSet K)).Nonempty := by
      intro p H K hInt hK
      unfold ocSplitPolyCellByPlane at hK
      split_ifs at hK with hp0
      · simp only [List.mem_singleton] at hK; subst hK; exact hInt
      · rw [List.mem_filter] at hK
        exact @of_decide_eq_true _ (Classical.propDecidable _) hK.2

    have hSplitOne_cover : ∀ (p : R3 × ℝ) (H : PolyCell3) (x : R3),
        (interior (polyCellSet H)).Nonempty → x ∈ polyCellSet H →
        ∃ K ∈ ocSplitPolyCellByPlane p H, x ∈ polyCellSet K := by
      intro p H x hInt hx
      unfold ocSplitPolyCellByPlane
      split_ifs with hp0
      · exact ⟨H, List.mem_singleton_self _, hx⟩
      · have hp_ne : p.1 ≠ 0 := by
          intro h; exact hp0 (@decide_eq_true _ (Classical.propDecidable _) h)
        rcases lt_trichotomy (inner ℝ p.1 x) p.2 with hlt | heq | hgt
        · have hInt1 := hHalfSpace_int H p x hInt hx hlt
          refine ⟨H ++ [p], List.mem_filter.mpr ⟨List.mem_cons_self,
            @decide_eq_true _ (Classical.propDecidable _) hInt1⟩, ?_⟩
          rw [hCell_append]
          exact ⟨hx, fun q hq => by simp only [List.mem_singleton] at hq; subst hq; exact le_of_lt hlt⟩
        · have ⟨y, hy⟩ := hInt
          obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
          have hn_pos : 0 < ‖p.1‖ := norm_pos_iff.mpr hp_ne
          let t : ℝ := r / (2 * ‖p.1‖)
          have ht_pos : 0 < t := div_pos hr_pos (by linarith)
          let y_m : R3 := y - t • p.1
          let y_p : R3 := y + t • p.1
          have hym_H : y_m ∈ polyCellSet H := by
            refine hball (Metric.mem_ball.mpr ?_)
            rw [dist_eq_norm, show y_m - y = -(t • p.1) by (dsimp [y_m]; abel),
                norm_neg, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
            have : t * ‖p.1‖ = r / 2 := by dsimp [t]; field_simp [ne_of_gt hn_pos]
            linarith
          have hyp_H : y_p ∈ polyCellSet H := by
            refine hball (Metric.mem_ball.mpr ?_)
            rw [dist_eq_norm, show y_p - y = t • p.1 by (dsimp [y_p]; abel),
                norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
            have : t * ‖p.1‖ = r / 2 := by dsimp [t]; field_simp [ne_of_gt hn_pos]
            linarith
          have hdiff_inner : inner ℝ p.1 y_m < inner ℝ p.1 y_p := by
            dsimp [y_m, y_p]
            rw [inner_sub_right, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
            have : 0 < t * ‖p.1‖ ^ 2 := mul_pos ht_pos (sq_pos_of_pos hn_pos)
            linarith
          rcases lt_or_ge (inner ℝ p.1 y_m) p.2 with hm_lt | hm_ge
          · have hInt1 := hHalfSpace_int H p y_m hInt hym_H hm_lt
            refine ⟨H ++ [p], List.mem_filter.mpr ⟨List.mem_cons_self,
              @decide_eq_true _ (Classical.propDecidable _) hInt1⟩, ?_⟩
            rw [hCell_append]
            exact ⟨hx, fun q hq => by simp only [List.mem_singleton] at hq; subst hq; exact le_of_eq heq⟩
          · have hp_gt : inner ℝ (-p.1) y_p < -p.2 := by
              rw [inner_neg_left]; linarith
            have hInt2 := hHalfSpace_int H (-p.1, -p.2) y_p hInt hyp_H hp_gt
            refine ⟨H ++ [(-p.1, -p.2)], List.mem_filter.mpr
              ⟨List.mem_cons_of_mem _ List.mem_cons_self,
               @decide_eq_true _ (Classical.propDecidable _) hInt2⟩, ?_⟩
            rw [hCell_append]
            refine ⟨hx, fun q hq => ?_⟩
            simp only [List.mem_singleton] at hq; subst hq
            rw [inner_neg_left]; linarith
        · have hlt' : inner ℝ (-p.1) x < -p.2 := by rw [inner_neg_left]; linarith
          have hInt2 := hHalfSpace_int H (-p.1, -p.2) x hInt hx hlt'
          refine ⟨H ++ [(-p.1, -p.2)], List.mem_filter.mpr
            ⟨List.mem_cons_of_mem _ List.mem_cons_self,
             @decide_eq_true _ (Classical.propDecidable _) hInt2⟩, ?_⟩
          rw [hCell_append]
          exact ⟨hx, fun q hq => by simp only [List.mem_singleton] at hq; subst hq; exact le_of_lt hlt'⟩

    have hSplitOne_disj : ∀ (p : R3 × ℝ) (H : PolyCell3)
        (i j : Fin (ocSplitPolyCellByPlane p H).length), i ≠ j →
        Disjoint (interior (polyCellSet (ocSplitPolyCellByPlane p H)[i]))
                 (interior (polyCellSet (ocSplitPolyCellByPlane p H)[j])) := by
      intro p H
      suffices ∀ (L : List PolyCell3), L = ocSplitPolyCellByPlane p H →
          ∀ (i j : Fin L.length), i ≠ j →
            Disjoint (interior (polyCellSet L[i])) (interior (polyCellSet L[j])) from this _ rfl
      intro L hL
      unfold ocSplitPolyCellByPlane at hL
      split_ifs at hL with hp0
      · subst hL
        intro i j hij
        have hi0 : i.val = 0 := Nat.lt_one_iff.mp i.isLt
        have hj0 : j.val = 0 := Nat.lt_one_iff.mp j.isLt
        exact False.elim (hij (Fin.ext (hi0.trans hj0.symm)))
      · have hp_ne : p.1 ≠ 0 := by
          intro h; exact hp0 (@decide_eq_true _ (Classical.propDecidable _) h)
        have hDisj12 : Disjoint (interior (polyCellSet (H ++ [p])))
            (interior (polyCellSet (H ++ [(-p.1, -p.2)]))) := by
          rw [Set.disjoint_left]
          intro z hz1 hz2
          obtain ⟨r₁, hr₁, hb₁⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz1)
          obtain ⟨r₂, hr₂, hb₂⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz2)
          let r := min r₁ r₂
          have hr : 0 < r := lt_min hr₁ hr₂
          have hn_pos : 0 < ‖p.1‖ := norm_pos_iff.mpr hp_ne
          have hz_eq : inner ℝ p.1 z = p.2 := by
            have hm1 : z ∈ polyCellSet H ∩ polyCellSet [p] := by
              rw [← hCell_append]; exact hb₁ (Metric.mem_ball_self hr₁)
            have hm2 : z ∈ polyCellSet H ∩ polyCellSet [(-p.1, -p.2)] := by
              rw [← hCell_append]; exact hb₂ (Metric.mem_ball_self hr₂)
            have hle1 : inner ℝ p.1 z ≤ p.2 := hm1.2 p (List.mem_singleton_self p)
            have hle2 : inner ℝ (-p.1) z ≤ -p.2 := hm2.2 (-p.1, -p.2) (List.mem_singleton_self _)
            rw [inner_neg_left] at hle2
            linarith
          let t : ℝ := r / (2 * ‖p.1‖)
          have ht_pos : 0 < t := div_pos hr (by linarith)
          let z' : R3 := z + t • p.1
          have hz'_b1 : z' ∈ Metric.ball z r₁ := by
            rw [Metric.mem_ball, dist_eq_norm, show z' - z = t • p.1 by (dsimp [z']; abel),
                norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
            have : t * ‖p.1‖ = r / 2 := by dsimp [t]; field_simp [ne_of_gt hn_pos]
            exact lt_of_lt_of_le (by linarith) (min_le_left _ _)
          have hm_z' : z' ∈ polyCellSet H ∩ polyCellSet [p] := by
            rw [← hCell_append]; exact hb₁ hz'_b1
          have hle_z' : inner ℝ p.1 z' ≤ p.2 := hm_z'.2 p (List.mem_singleton_self p)
          dsimp [z'] at hle_z'
          rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hz_eq] at hle_z'
          have : 0 < t * ‖p.1‖ ^ 2 := mul_pos ht_pos (sq_pos_of_pos hn_pos)
          linarith
        let pred : PolyCell3 → Bool := fun H' =>
          @decide (interior (polyCellSet H')).Nonempty (Classical.propDecidable _)
        change L = [H ++ [p], H ++ [(-p.1, -p.2)]].filter pred at hL
        cases h1 : pred (H ++ [p]) <;> cases h2 : pred (H ++ [(-p.1, -p.2)]) <;>
          simp only [List.filter, h1, h2] at hL <;> subst hL
        · intro i; exact False.elim (Nat.not_lt_zero i.val i.isLt)
        · intro i j hij
          have hi0 : i.val = 0 := Nat.lt_one_iff.mp i.isLt
          have hj0 : j.val = 0 := Nat.lt_one_iff.mp j.isLt
          exact False.elim (hij (Fin.ext (hi0.trans hj0.symm)))
        · intro i j hij
          have hi0 : i.val = 0 := Nat.lt_one_iff.mp i.isLt
          have hj0 : j.val = 0 := Nat.lt_one_iff.mp j.isLt
          exact False.elim (hij (Fin.ext (hi0.trans hj0.symm)))
        · intro i j hij
          fin_cases i <;> fin_cases j
          · exact False.elim (hij rfl)
          · exact hDisj12
          · exact hDisj12.symm
          · exact False.elim (hij rfl)

    have hSplitOne_sign : ∀ (p : R3 × ℝ) (H K : PolyCell3),
        K ∈ ocSplitPolyCellByPlane p H →
        (∀ y ∈ polyCellSet K, inner ℝ p.1 y ≤ p.2) ∨
        (∀ y ∈ polyCellSet K, p.2 ≤ inner ℝ p.1 y) := by
      intro p H K hK
      unfold ocSplitPolyCellByPlane at hK
      split_ifs at hK with hp0
      · have hp_zero : p.1 = 0 := @of_decide_eq_true _ (Classical.propDecidable _) hp0
        rcases le_total 0 p.2 with h0 | h0
        · left; intro y _; rw [hp_zero, inner_zero_left]; exact h0
        · right; intro y _; rw [hp_zero, inner_zero_left]; exact h0
      · rw [List.mem_filter] at hK
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hK
        rcases hK.1 with rfl | rfl
        · left; intro y hy; rw [hCell_append] at hy
          exact hy.2 p (List.mem_singleton_self p)
        · right; intro y hy; rw [hCell_append] at hy
          have h := hy.2 (-p.1, -p.2) (List.mem_singleton_self _)
          rw [inner_neg_left] at h; linarith

    have hDisj_append : ∀ A B : List PolyCell3,
        (∀ i j : Fin A.length, i ≠ j →
          Disjoint (interior (polyCellSet A[i])) (interior (polyCellSet A[j]))) →
        (∀ i j : Fin B.length, i ≠ j →
          Disjoint (interior (polyCellSet B[i])) (interior (polyCellSet B[j]))) →
        (∀ K₁ ∈ A, ∀ K₂ ∈ B,
          Disjoint (interior (polyCellSet K₁)) (interior (polyCellSet K₂))) →
        ∀ i j : Fin (A ++ B).length, i ≠ j →
          Disjoint (interior (polyCellSet (A ++ B)[i])) (interior (polyCellSet (A ++ B)[j])) := by
      intro A B hA hB hAB i j hij
      let iv : ℕ := i.val
      let jv : ℕ := j.val
      have hiv : iv < A.length + B.length := by
        dsimp [iv]; rw [← List.length_append]; exact i.isLt
      have hjv : jv < A.length + B.length := by
        dsimp [jv]; rw [← List.length_append]; exact j.isLt
      change Disjoint (interior (polyCellSet ((A ++ B)[iv]'i.isLt)))
                      (interior (polyCellSet ((A ++ B)[jv]'j.isLt)))
      by_cases hi : iv < A.length <;> by_cases hj : jv < A.length
      · rw [List.getElem_append_left hi, List.getElem_append_left hj]
        refine hA ⟨iv, hi⟩ ⟨jv, hj⟩ ?_
        intro h
        have hv : iv = jv := congrArg (@Fin.val A.length) h
        exact hij (Fin.ext hv)
      · have hj' : jv - A.length < B.length := by omega
        rw [List.getElem_append_left hi, List.getElem_append_right (Nat.not_lt.mp hj)]
        exact hAB (A[iv]'hi) (List.getElem_mem _) (B[jv - A.length]'hj') (List.getElem_mem _)
      · have hi' : iv - A.length < B.length := by omega
        rw [List.getElem_append_right (Nat.not_lt.mp hi), List.getElem_append_left hj]
        exact (hAB (A[jv]'hj) (List.getElem_mem _) (B[iv - A.length]'hi') (List.getElem_mem _)).symm
      · have hi' : iv - A.length < B.length := by omega
        have hj' : jv - A.length < B.length := by omega
        rw [List.getElem_append_right (Nat.not_lt.mp hi), List.getElem_append_right (Nat.not_lt.mp hj)]
        refine hB ⟨iv - A.length, hi'⟩ ⟨jv - A.length, hj'⟩ ?_
        intro h
        have hv : iv - A.length = jv - A.length := congrArg Fin.val h
        exact hij (Fin.ext (by omega))

    have hSplitList_mem : ∀ (p : R3 × ℝ) (L : List PolyCell3) (K : PolyCell3),
        K ∈ ocSplitPolyCellsList p L ↔ ∃ H ∈ L, K ∈ ocSplitPolyCellByPlane p H := by
      intro p L K
      induction L with
      | nil => simp [ocSplitPolyCellsList]
      | cons hd tl ih =>
        simp only [ocSplitPolyCellsList, List.mem_append, List.mem_cons]
        constructor
        · rintro (h1 | h2)
          · exact ⟨hd, Or.inl rfl, h1⟩
          · obtain ⟨H, hH, hKH⟩ := ih.mp h2
            exact ⟨H, Or.inr hH, hKH⟩
        · rintro ⟨H, rfl | htl, hKH⟩
          · exact Or.inl hKH
          · exact Or.inr (ih.mpr ⟨H, htl, hKH⟩)

    have hSplitList_disj : ∀ (p : R3 × ℝ) (L : List PolyCell3),
        (∀ i j : Fin L.length, i ≠ j →
          Disjoint (interior (polyCellSet L[i])) (interior (polyCellSet L[j]))) →
        ∀ i j : Fin (ocSplitPolyCellsList p L).length, i ≠ j →
          Disjoint (interior (polyCellSet (ocSplitPolyCellsList p L)[i]))
                   (interior (polyCellSet (ocSplitPolyCellsList p L)[j])) := by
      intro p L hDisjL
      induction L with
      | nil =>
        intro i; exact False.elim (Nat.not_lt_zero i.val i.isLt)
      | cons hd tl ih =>
        dsimp only [ocSplitPolyCellsList]
        have hDisj_tl : ∀ i j : Fin tl.length, i ≠ j →
            Disjoint (interior (polyCellSet tl[i])) (interior (polyCellSet tl[j])) := by
          intro i j hij
          exact hDisjL i.succ j.succ (fun h => hij (Fin.succ_inj.mp h))
        refine hDisj_append _ _ (hSplitOne_disj p hd) (ih hDisj_tl) ?_
        intro K₁ hK₁ K₂ hK₂
        obtain ⟨H₂, hH₂, hK₂H⟩ := (hSplitList_mem p tl K₂).mp hK₂
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hH₂
        have h0_ne : (⟨0, Nat.zero_lt_succ tl.length⟩ : Fin (hd :: tl).length) ≠
            (⟨idx + 1, Nat.succ_lt_succ hidx⟩ : Fin (hd :: tl).length) := by
          intro h; exact Nat.succ_ne_zero idx (congrArg Fin.val h).symm
        have hBaseDisj : Disjoint (interior (polyCellSet hd)) (interior (polyCellSet tl[idx])) :=
          hDisjL ⟨0, Nat.zero_lt_succ _⟩ ⟨idx + 1, Nat.succ_lt_succ hidx⟩ h0_ne
        exact hBaseDisj.mono
          (interior_mono (hSplitOne_sub p hd K₁ hK₁))
          (interior_mono (hSplitOne_sub p tl[idx] K₂ hK₂H))

    have hSplitList_part : ∀ (p : R3 × ℝ) (L : List PolyCell3),
        IsPolyCellPartition X₂ L → IsPolyCellPartition X₂ (ocSplitPolyCellsList p L) := by
      intro p L ⟨hIntL, hDisjL, hCovL⟩
      refine ⟨?_, hSplitList_disj p L hDisjL, ?_⟩
      · intro K hK
        obtain ⟨H, hH, hKH⟩ := (hSplitList_mem p L K).mp hK
        exact hSplitOne_int p H K (hIntL H hH) hKH
      · ext x
        rw [hCovL]
        simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨H, hH, hxH⟩
          obtain ⟨K, hKH, hxK⟩ := hSplitOne_cover p H x (hIntL H hH) hxH
          exact ⟨K, (hSplitList_mem p L K).mpr ⟨H, hH, hKH⟩, hxK⟩
        · rintro ⟨K, hK, hxK⟩
          obtain ⟨H, hH, hKH⟩ := (hSplitList_mem p L K).mp hK
          exact ⟨H, hH, hSplitOne_sub p H K hKH hxK⟩

    have hSplitMany_spec : ∀ (ps : List (R3 × ℝ)) (L : List PolyCell3) (prev : List (R3 × ℝ)),
        IsPolyCellPartition X₂ L →
        (∀ H ∈ L, ∀ (q : R3 × ℝ), q ∈ prev →
          (∀ y ∈ polyCellSet H, inner ℝ q.1 y ≤ q.2) ∨
          (∀ y ∈ polyCellSet H, q.2 ≤ inner ℝ q.1 y)) →
        IsPolyCellPartition X₂ (ocSplitPolyCellsMany ps L) ∧
        (∀ K ∈ ocSplitPolyCellsMany ps L, ∀ (q : R3 × ℝ), q ∈ prev ++ ps →
          (∀ y ∈ polyCellSet K, inner ℝ q.1 y ≤ q.2) ∨
          (∀ y ∈ polyCellSet K, q.2 ≤ inner ℝ q.1 y)) := by
      intro ps
      induction ps with
      | nil =>
        intro L prev hPart hPrev
        dsimp only [ocSplitPolyCellsMany]
        rw [List.append_nil]
        exact ⟨hPart, hPrev⟩
      | cons p0 rest ih =>
        intro L prev hPart hPrev
        dsimp only [ocSplitPolyCellsMany]
        have hPart' := hSplitList_part p0 L hPart
        have hPrev' : ∀ K ∈ ocSplitPolyCellsList p0 L, ∀ (q : R3 × ℝ), q ∈ prev ++ [p0] →
            (∀ y ∈ polyCellSet K, inner ℝ q.1 y ≤ q.2) ∨
            (∀ y ∈ polyCellSet K, q.2 ≤ inner ℝ q.1 y) := by
          intro K hK q hq
          obtain ⟨H, hH, hKH⟩ := (hSplitList_mem p0 L K).mp hK
          have hSub := hSplitOne_sub p0 H K hKH
          rcases List.mem_append.mp hq with hq_prev | hq_p
          · rcases hPrev H hH q hq_prev with h1 | h2
            · exact Or.inl (fun y hy => h1 y (hSub hy))
            · exact Or.inr (fun y hy => h2 y (hSub hy))
          · simp only [List.mem_singleton] at hq_p; rw [hq_p]
            exact hSplitOne_sign p0 H K hKH
        obtain ⟨hP_out, hS_out⟩ := ih (ocSplitPolyCellsList p0 L) (prev ++ [p0]) hPart' hPrev'
        rw [List.append_assoc, List.singleton_append] at hS_out
        exact ⟨hP_out, hS_out⟩

    let allPlanes : List (R3 × ℝ) :=
      cells_F.flatten ++
      (List.finRange cells_F.length).flatMap (fun i =>
        (List.finRange cells_F.length).flatMap (fun j =>
          (H_X₁ ++ cells_F[j.val]'j.isLt).map (pullbackPlane3 ((A_inv j).comp (A_fwd i)))))

    let cells_ref : List PolyCell3 := ocSplitPolyCellsMany allPlanes [H_X₂]
    obtain ⟨hPart_ref, hSign_ref0⟩ :=
      hSplitMany_spec allPlanes [H_X₂] [] hPart_HX₂ (fun _ _ _ hq => by cases hq)
    have hSign_ref : ∀ K ∈ cells_ref, ∀ (p : R3 × ℝ), p ∈ allPlanes →
        (∀ y ∈ polyCellSet K, inner ℝ p.1 y ≤ p.2) ∨
        (∀ y ∈ polyCellSet K, p.2 ≤ inner ℝ p.1 y) := by
      simpa only [List.nil_append] using hSign_ref0

    have hBallProp : ∀ {K : PolyCell3} {p : R3 × ℝ} {y_star : R3} {δ : ℝ},
        K ∈ cells_ref → p ∈ allPlanes → 0 < δ →
        Metric.ball y_star δ ⊆ polyCellSet K →
        (∀ u ∈ Metric.ball y_star δ, inner ℝ p.1 u ≤ p.2) →
        ∀ y ∈ polyCellSet K, inner ℝ p.1 y ≤ p.2 := by
      intro K p y_star δ hK hp hδ hball_sub hball_le
      rcases hSign_ref K hK p hp with hle | hge
      · exact hle
      · by_cases hp0 : p.1 = 0
        · have hy_le := hball_le y_star (Metric.mem_ball_self hδ)
          rw [hp0, inner_zero_left] at hy_le
          intro y _; rw [hp0, inner_zero_left]; exact hy_le
        · exfalso
          have hn_pos : 0 < ‖p.1‖ := norm_pos_iff.mpr hp0
          let t : ℝ := δ / (2 * ‖p.1‖)
          have ht_pos : 0 < t := div_pos hδ (by linarith)
          let x_p : R3 := y_star + t • p.1
          have hxp_ball : x_p ∈ Metric.ball y_star δ := by
            rw [Metric.mem_ball, dist_eq_norm, show x_p - y_star = t • p.1 by (dsimp [x_p]; abel),
                norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
            have : t * ‖p.1‖ = δ / 2 := by dsimp [t]; field_simp [ne_of_gt hn_pos]
            linarith
          have h1 : inner ℝ p.1 x_p ≤ p.2 := hball_le x_p hxp_ball
          have h2 : p.2 ≤ inner ℝ p.1 y_star := hge y_star (hball_sub (Metric.mem_ball_self hδ))
          dsimp [x_p] at h1
          rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at h1
          have : 0 < t * ‖p.1‖ ^ 2 := mul_pos ht_pos (sq_pos_of_pos hn_pos)
          linarith

    have hPullPlane_iff : ∀ (M : R3 →ᵃ[ℝ] R3) (q : R3 × ℝ) (u : R3),
        inner ℝ (pullbackPlane3 M q).1 u ≤ (pullbackPlane3 M q).2 ↔ inner ℝ q.1 (M u) ≤ q.2 := by
      intro M q u
      have hMu : M u = M.linear u + M 0 := by
        have h := M.map_vadd 0 u
        change M (u + 0) = M.linear u + M 0 at h
        rwa [add_zero] at h
      dsimp only [pullbackPlane3]
      rw [LinearMap.adjoint_inner_left, hMu, inner_add_right]
      exact ⟨fun h => by linarith, fun h => by linarith⟩

    
    have hClosedCoverBall : ∀ (L : List (Set R3)) (U : Set R3),
        IsOpen U → U.Nonempty → (∀ C ∈ L, IsClosed C) → U ⊆ (⋃ C ∈ L, C) →
        ∃ C ∈ L, ∃ y : R3, ∃ δ : ℝ, 0 < δ ∧ Metric.ball y δ ⊆ U ∩ C := by
      intro L
      induction L with
      | nil =>
        intro U _ ⟨x, hx⟩ _ hSub
        have hx' := hSub hx; simp at hx'
      | cons C rest ih =>
        intro U hOpen hNe hCl hSub
        by_cases hUC : U ⊆ C
        · obtain ⟨y, hy⟩ := hNe
          obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp hOpen y hy
          exact ⟨C, List.mem_cons_self, y, δ, hδ, fun z hz => ⟨hb hz, hUC (hb hz)⟩⟩
        · obtain ⟨x₀, hx₀U, hx₀C⟩ := Set.not_subset.mp hUC
          let U' : Set R3 := U \ C
          have hOpen' : IsOpen U' := hOpen.sdiff (hCl C List.mem_cons_self)
          have hNe' : U'.Nonempty := ⟨x₀, hx₀U, hx₀C⟩
          have hSub' : U' ⊆ ⋃ D ∈ rest, D := by
            intro x ⟨hxU, hxC⟩
            rcases Set.mem_iUnion₂.mp (hSub hxU) with ⟨D, hD_cons, hxD⟩
            rcases List.mem_cons.mp hD_cons with rfl | hD_rest
            · exact False.elim (hxC hxD)
            · exact Set.mem_iUnion₂.mpr ⟨D, hD_rest, hxD⟩
          obtain ⟨D, hD, y, δ, hδ, hb⟩ :=
            ih U' hOpen' hNe' (fun D hD => hCl D (List.mem_cons_of_mem _ hD)) hSub'
          exact ⟨D, List.mem_cons_of_mem _ hD, y, δ, hδ,
            fun z hz => ⟨(hb hz).1.1, (hb hz).2⟩⟩

    refine ⟨Φ, ⟨hCont_Φ, cells_ref, hPart_ref, ?_⟩, hInj_Φ, hMaps_Φ, hEqF_Φ⟩
    intro K hK
    have hK_sub_X₂ : polyCellSet K ⊆ X₂ := by
      intro y hy; rw [hPart_ref.2.2]; exact ⟨K, hK, hy⟩

    
    let L_src : List (Set R3) :=
      (List.finRange cells_F.length).map (fun i => polyCellSet (cells_F[i.val]'i.isLt))
    have hSub_intK : interior (polyCellSet K) ⊆ ⋃ C ∈ L_src, C := by
      intro x hx
      have hxc : x ∈ closedCube3 1 := (hK_sub_X₂ (interior_subset hx)).1
      rw [hPart_F.2.2] at hxc
      rcases hxc with ⟨H, hH, hxH⟩
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hH
      refine Set.mem_iUnion₂.mpr ⟨_, List.mem_map.mpr ⟨⟨idx, hidx⟩, List.mem_finRange _, rfl⟩, hxH⟩
    obtain ⟨C_s, hCs_mem, y₁, δ₁, hδ₁_pos, hb₁⟩ :=
      hClosedCoverBall L_src (interior (polyCellSet K)) isOpen_interior (hPart_ref.1 K hK)
        (fun C hC => by
          rcases List.mem_map.mp hC with ⟨i, _, rfl⟩
          exact isClosed_polyCell _)
        hSub_intK
    rcases List.mem_map.mp hCs_mem with ⟨i_src, _, rfl⟩

    have hK_sub_src : polyCellSet K ⊆ polyCellSet (cells_F[i_src.val]'i_src.isLt) := by
      intro y hy p hp
      have hp_all : p ∈ allPlanes :=
        List.mem_append_left _ (List.mem_flatten.mpr ⟨_, List.getElem_mem _, hp⟩)
      exact hBallProp hK hp_all hδ₁_pos
        (fun u hu => interior_subset (hb₁ hu).1)
        (fun u hu => (hb₁ hu).2 p hp) y hy

    
    let C_tgt : Fin cells_F.length → Set R3 :=
      fun j => X₂ ∩ Φ ⁻¹' (polyCellSet (cells_F[j.val]'j.isLt))
    let L_tgt : List (Set R3) := (List.finRange cells_F.length).map C_tgt
    have hCl_tgt : ∀ C ∈ L_tgt, IsClosed C := by
      intro C hC
      rcases List.mem_map.mp hC with ⟨j, _, rfl⟩
      exact hCont_Φ.preimage_isClosed_of_isClosed hClosed_X₂ (isClosed_polyCell _)
    have hSub_b1 : Metric.ball y₁ δ₁ ⊆ ⋃ C ∈ L_tgt, C := by
      intro u hu
      have hu_X₂ : u ∈ X₂ := hK_sub_X₂ (interior_subset (hb₁ hu).1)
      have hΦu_c : Φ u ∈ closedCube3 1 := (hMaps_Φ hu_X₂).1
      rw [hPart_F.2.2] at hΦu_c
      rcases hΦu_c with ⟨H, hH, hΦH⟩
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hH
      exact Set.mem_iUnion₂.mpr
        ⟨C_tgt ⟨idx, hidx⟩, List.mem_map.mpr ⟨⟨idx, hidx⟩, List.mem_finRange _, rfl⟩,
         ⟨hu_X₂, hΦH⟩⟩
    obtain ⟨C_t, hCt_mem, y₂, δ₂, hδ₂_pos, hb₂⟩ :=
      hClosedCoverBall L_tgt (Metric.ball y₁ δ₁) Metric.isOpen_ball
        ⟨y₁, Metric.mem_ball_self hδ₁_pos⟩ hCl_tgt hSub_b1
    rcases List.mem_map.mp hCt_mem with ⟨i_tgt, _, rfl⟩

    let M_aff : R3 →ᵃ[ℝ] R3 := (A_inv i_tgt).comp (A_fwd i_src)
    have hΦ_eq_ball : ∀ u ∈ Metric.ball y₂ δ₂, Φ u = M_aff u := by
      intro u hu
      have hu_b1 : u ∈ Metric.ball y₁ δ₁ := (hb₂ hu).1
      have hu_K : u ∈ polyCellSet K := interior_subset (hb₁ hu_b1).1
      have hu_X₂ : u ∈ X₂ := hK_sub_X₂ hu_K
      have hu_tgt : Φ u ∈ polyCellSet (cells_F[i_tgt.val]'i_tgt.isLt) := (hb₂ hu).2.2
      have hA_eq : A_fwd i_tgt (Φ u) = A_fwd i_src u := by
        rw [← hA_fwd_eq i_tgt hu_tgt, ← hA_fwd_eq i_src (hK_sub_src hu_K)]
        exact hEqF_Φ u hu_X₂
      calc Φ u = A_inv i_tgt (A_fwd i_tgt (Φ u)) := (hA_inv i_tgt (Φ u)).symm
        _ = A_inv i_tgt (A_fwd i_src u) := by rw [hA_eq]
        _ = M_aff u := rfl

    
    let G₁ : R3 →ᵃ[ℝ] (Fin V.n → ℝ) := (A_fwd i_tgt).comp M_aff
    have hG_ball : ∀ u ∈ Metric.ball y₂ δ₂, G₁ u = A_fwd i_src u := by
      intro u hu
      have hu_b1 : u ∈ Metric.ball y₁ δ₁ := (hb₂ hu).1
      have hu_K : u ∈ polyCellSet K := interior_subset (hb₁ hu_b1).1
      have hu_X₂ : u ∈ X₂ := hK_sub_X₂ hu_K
      have hu_tgt : Φ u ∈ polyCellSet (cells_F[i_tgt.val]'i_tgt.isLt) := (hb₂ hu).2.2
      change A_fwd i_tgt (M_aff u) = A_fwd i_src u
      rw [← hΦ_eq_ball u hu, ← hA_fwd_eq i_tgt hu_tgt, ← hA_fwd_eq i_src (hK_sub_src hu_K)]
      exact hEqF_Φ u hu_X₂

    have hG_all : ∀ y : R3, G₁ y = A_fwd i_src y := by
      intro y
      have hy₂_eq : G₁ y₂ = A_fwd i_src y₂ := hG_ball y₂ (Metric.mem_ball_self hδ₂_pos)
      let v : R3 := y - y₂
      by_cases hv : v = 0
      · have hy_eq : y = y₂ := sub_eq_zero.mp hv
        rw [hy_eq]; exact hy₂_eq
      · have hn_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
        let t : ℝ := δ₂ / (2 * ‖v‖)
        have ht_pos : 0 < t := div_pos hδ₂_pos (by linarith)
        let u : R3 := (t • v) +ᵥ y₂
        have hu_sub : u - y₂ = t • v := add_sub_cancel_right (t • v) y₂
        have hu_ball : u ∈ Metric.ball y₂ δ₂ := by
          rw [Metric.mem_ball, dist_eq_norm, hu_sub,
              norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
          have : t * ‖v‖ = δ₂ / 2 := by dsimp [t]; field_simp [ne_of_gt hn_pos]
          linarith
        have hu_eq : G₁ u = A_fwd i_src u := hG_ball u hu_ball
        change G₁ ((t • v) +ᵥ y₂) = A_fwd i_src ((t • v) +ᵥ y₂) at hu_eq
        rw [G₁.map_vadd y₂ (t • v), (A_fwd i_src).map_vadd y₂ (t • v)] at hu_eq
        change G₁.linear (t • v) + G₁ y₂ = (A_fwd i_src).linear (t • v) + A_fwd i_src y₂ at hu_eq
        rw [hy₂_eq, add_right_cancel_iff, map_smul, map_smul] at hu_eq
        have hlin_eq : G₁.linear v = (A_fwd i_src).linear v := by
          calc G₁.linear v = t⁻¹ • (t • G₁.linear v) := by
                rw [smul_smul, inv_mul_cancel₀ (ne_of_gt ht_pos), one_smul]
            _ = t⁻¹ • (t • (A_fwd i_src).linear v) := by rw [hu_eq]
            _ = (A_fwd i_src).linear v := by
                rw [smul_smul, inv_mul_cancel₀ (ne_of_gt ht_pos), one_smul]
        have hy_vadd : y = v +ᵥ y₂ := (sub_add_cancel y y₂).symm
        rw [hy_vadd, G₁.map_vadd y₂ v, (A_fwd i_src).map_vadd y₂ v, hlin_eq, hy₂_eq]

    
    have hM_conf : ∀ y ∈ polyCellSet K,
        M_aff y ∈ X₁ ∧ M_aff y ∈ polyCellSet (cells_F[i_tgt.val]'i_tgt.isLt) := by
      have hSub_both : ∀ y ∈ polyCellSet K,
          M_aff y ∈ polyCellSet (H_X₁ ++ cells_F[i_tgt.val]'i_tgt.isLt) := by
        intro y hy q hq
        let pq := pullbackPlane3 M_aff q
        have hpq_all : pq ∈ allPlanes := by
          refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨i_src, List.mem_finRange _, ?_⟩)
          exact List.mem_flatMap.mpr
            ⟨i_tgt, List.mem_finRange _, List.mem_map.mpr ⟨q, hq, rfl⟩⟩
        have hb2_sub_K : Metric.ball y₂ δ₂ ⊆ polyCellSet K :=
          fun u hu => interior_subset (hb₁ (hb₂ hu).1).1
        have hb2_le : ∀ u ∈ Metric.ball y₂ δ₂, inner ℝ pq.1 u ≤ pq.2 := by
          intro u hu
          rw [hPullPlane_iff M_aff q u, ← hΦ_eq_ball u hu]
          have hu_X₂ : u ∈ X₂ := hK_sub_X₂ (hb2_sub_K hu)
          have hΦ_X₁ : Φ u ∈ polyCellSet H_X₁ := by rw [hHX₁]; exact hMaps_Φ hu_X₂
          have hΦ_tgt : Φ u ∈ polyCellSet (cells_F[i_tgt.val]'i_tgt.isLt) := (hb₂ hu).2.2
          have hmem_both : Φ u ∈ polyCellSet (H_X₁ ++ cells_F[i_tgt.val]'i_tgt.isLt) := by
            rw [hCell_append]; exact ⟨hΦ_X₁, hΦ_tgt⟩
          exact hmem_both q hq
        exact (hPullPlane_iff M_aff q y).mp (hBallProp hK hpq_all hδ₂_pos hb2_sub_K hb2_le y hy)
      intro y hy
      have hboth : M_aff y ∈ polyCellSet H_X₁ ∩ polyCellSet (cells_F[i_tgt.val]'i_tgt.isLt) := by
        rw [← hCell_append]; exact hSub_both y hy
      exact ⟨hHX₁ ▸ hboth.1, hboth.2⟩

    refine ⟨M_aff, ?_⟩
    intro y hy
    obtain ⟨hMy_X₁, hMy_tgt⟩ := hM_conf y hy
    have hy_X₂ : y ∈ X₂ := hK_sub_X₂ hy
    apply hInj_X₁ (hMaps_Φ hy_X₂) hMy_X₁
    rw [hEqF_Φ y hy_X₂, hA_fwd_eq i_src (hK_sub_src hy), hA_fwd_eq i_tgt hMy_tgt]
    exact (hG_all y).symm

  obtain ⟨Φ₂₁, hPA_Φ21, hInj_Φ21, hMaps_Φ21_X1, hEqF_Φ21⟩ := h_s5

  have hBounds_Φ21 : ∀ x ∈ X₂, Φ₂₁ x ∈ X₁ ∧ (Φ₂₁ x) 0 ∈ Set.Icc (1 / 2 - ρ₁ / 2) (3 / 4) := by
    intro x hx
    have hx_X₁ : Φ₂₁ x ∈ X₁ := hMaps_Φ21_X1 hx
    obtain ⟨z, ⟨hz_X₁, hz_0⟩, hFz⟩ := hImg_X₂ (Set.mem_image_of_mem F_norm hx)
    have hEq_z : Φ₂₁ x = z := hInj_X₁ hx_X₁ hz_X₁ ((hEqF_Φ21 x hx).trans hFz.symm)
    exact ⟨hx_X₁, hEq_z ▸ hz_0⟩

  
  have hSeam_in_X₂ : ∀ y ∈ Set.Icc (-1 : ℝ) 1, mkCubePt (-1 / 2, y) 0 ∈ X₂ := by
    intro y hy
    have hy_abs : |y| ≤ 1 := abs_le.mpr hy
    refine ⟨hMk_in_cube ⟨by norm_num, hy_abs⟩ (by norm_num),
      ⟨⟨by change |(-1 / 2 : ℝ)| ≤ 1; norm_num, by change |y| ≤ 1; exact hy_abs⟩, ?_, ?_⟩,
      by change |(0 : ℝ)| ≤ ε₀; rw [abs_zero]; linarith⟩
    · change 0 ≤ σ * (-1 / 2 + 1 / 2); linarith [show σ * (-1 / 2 + 1 / 2) = 0 by ring]
    · change σ * (-1 / 2 + 1 / 2) ≤ ρ₀; linarith [hρ₀.1, show σ * (-1 / 2 + 1 / 2) = 0 by ring]

  have hId_Φ21 : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      Φ₂₁ (mkCubePt (-1 / 2, y) 0) = mkCubePt (1 / 2, σ_ori * y) 0 := by
    intro y hy
    have hy_abs : |y| ≤ 1 := abs_le.mpr hy
    have hσy_abs : |σ_ori * y| ≤ 1 := by
      rcases hσ_ori with h | h <;> rw [h] <;> simpa using hy_abs
    have hx_X₂ : mkCubePt (-1 / 2, y) 0 ∈ X₂ := hSeam_in_X₂ y hy
    have hz_X₁ : mkCubePt (1 / 2, σ_ori * y) 0 ∈ X₁ :=
      ⟨hMk_in_cube ⟨by norm_num, hσy_abs⟩ (by norm_num),
       by change 1 / 2 - ρ₁ ≤ 1 / 2; linarith [hρ₁.1],
       by change |(0 : ℝ)| ≤ η_out; rw [abs_zero]; linarith⟩
    apply hInj_X₁ (hMaps_Φ21_X1 hx_X₂) hz_X₁
    rw [hEqF_Φ21 _ hx_X₂, hPairY y hy]

  have hAbs1_iff : ∀ x ∈ X₂, |(Φ₂₁ x) 1| = 1 ↔ |x 1| = 1 := by
    intro x hx
    have hx0_lt : |x 0| < 1 := by
      rcases hx.2.1.2 with ⟨hlo, hhi⟩
      have habs : |x 0 + 1 / 2| ≤ ρ₀ := by
        have h1 : |σ * (x 0 + 1 / 2)| ≤ ρ₀ := abs_le.mpr ⟨by linarith [hρ₀.1], hhi⟩
        rwa [abs_mul, hσ_abs, one_mul] at h1
      rcases abs_le.mp habs with ⟨ha, hb⟩
      exact abs_lt.mpr ⟨by linarith [hρ₀.2], by linarith [hρ₀.2]⟩
    have hΦ_bounds := hBounds_Φ21 x hx
    have hΦ0_lt : |(Φ₂₁ x) 0| < 1 :=
      abs_lt.mpr ⟨by linarith [hΦ_bounds.2.1, hρ₁.2], by linarith [hΦ_bounds.2.2]⟩
    have hMax_x : max (|x 0|) (|x 1|) = 1 ↔ |x 1| = 1 := by
      constructor
      · intro hm
        rcases max_choice (|x 0|) (|x 1|) with h | h <;> rw [h] at hm
        · linarith
        · exact hm
      · intro h1; rw [h1]; exact max_eq_right (le_of_lt hx0_lt)
    have hMax_Φ : max (|(Φ₂₁ x) 0|) (|(Φ₂₁ x) 1|) = 1 ↔ |(Φ₂₁ x) 1| = 1 := by
      constructor
      · intro hm
        rcases max_choice (|(Φ₂₁ x) 0|) (|(Φ₂₁ x) 1|) with h | h <;> rw [h] at hm
        · linarith
        · exact hm
      · intro h1; rw [h1]; exact max_eq_right (le_of_lt hΦ0_lt)
    rw [← hMax_Φ, ← hProp_F (Φ₂₁ x) hΦ_bounds.1.1, hEqF_Φ21 x hx, hProp_F x hx.1, hMax_x]

  have hDisj_Ioi_Iio : Disjoint (Set.Ioi (0 : ℝ)) (Set.Iio 0) :=
    Set.disjoint_left.mpr (fun _ h1 h2 => lt_asymm (Set.mem_Ioi.mp h1) (Set.mem_Iio.mp h2))

  have hBot_imp : ∀ x ∈ X₂, x 1 = -1 → (Φ₂₁ x) 1 = -σ_ori := by
    let X₂_bot : Set R3 := {x ∈ X₂ | x 1 = -1}
    have hConv_bot : Convex ℝ X₂_bot := by
      intro x₁ ⟨hx₁, heq₁⟩ x₂ ⟨hx₂, heq₂⟩ a b ha hb hab
      refine ⟨hHX₂ ▸ convex_polyCell H_X₂ (hHX₂.symm ▸ hx₁) (hHX₂.symm ▸ hx₂) ha hb hab, ?_⟩
      change a * x₁ 1 + b * x₂ 1 = -1
      rw [heq₁, heq₂]; linarith
    let g_bot : R3 → ℝ := fun x => -σ_ori * (Φ₂₁ x) 1
    have hCont_gbot : ContinuousOn g_bot X₂_bot :=
      continuousOn_const.mul
        ((hCont_coord 1).comp_continuousOn (hPA_Φ21.1.mono (fun _ hx => hx.1)))
    have hSub_gbot : g_bot '' X₂_bot ⊆ Set.Ioi 0 ∪ Set.Iio 0 := by
      rintro _ ⟨x, ⟨hx, hx1⟩, rfl⟩
      have habs1 : |(Φ₂₁ x) 1| = 1 := (hAbs1_iff x hx).mpr (by rw [hx1]; norm_num)
      have hne0 : g_bot x ≠ 0 := by
        intro h0
        have : |g_bot x| = 1 := by
          dsimp [g_bot]
          rw [abs_mul, abs_neg, habs1]
          rcases hσ_ori with h | h <;> simp [h]
        rw [h0, abs_zero] at this; norm_num at this
      exact (lt_or_gt_of_ne hne0).symm
    let xb0 : R3 := mkCubePt (-1 / 2, -1) 0
    have hxb0_mem : xb0 ∈ X₂_bot :=
      ⟨hSeam_in_X₂ (-1) ⟨by norm_num, by norm_num⟩, rfl⟩
    have hg_xb0 : 0 < g_bot xb0 := by
      dsimp [g_bot, xb0]
      rw [hId_Φ21 (-1) ⟨by norm_num, by norm_num⟩]
      change 0 < -σ_ori * (σ_ori * (-1))
      rcases hσ_ori with h | h <;> rw [h] <;> norm_num
    have hPos_all : g_bot '' X₂_bot ⊆ Set.Ioi 0 :=
      (hConv_bot.isPreconnected.image g_bot hCont_gbot).subset_left_of_subset_union
        isOpen_Ioi isOpen_Iio hDisj_Ioi_Iio hSub_gbot
        ⟨g_bot xb0, Set.mem_image_of_mem g_bot hxb0_mem, hg_xb0⟩
    intro x hx hx1
    have hg_pos : 0 < -σ_ori * (Φ₂₁ x) 1 :=
      hPos_all (Set.mem_image_of_mem g_bot ⟨hx, hx1⟩)
    have habs1 : |(Φ₂₁ x) 1| = 1 := (hAbs1_iff x hx).mpr (by rw [hx1]; norm_num)
    rcases eq_or_eq_neg_of_abs_eq habs1 with h1 | h1 <;>
      rcases hσ_ori with hσ | hσ <;> rw [h1, hσ] at hg_pos ⊢ <;> linarith

  have hTop_imp : ∀ x ∈ X₂, x 1 = 1 → (Φ₂₁ x) 1 = σ_ori := by
    let X₂_top : Set R3 := {x ∈ X₂ | x 1 = 1}
    have hConv_top : Convex ℝ X₂_top := by
      intro x₁ ⟨hx₁, heq₁⟩ x₂ ⟨hx₂, heq₂⟩ a b ha hb hab
      refine ⟨hHX₂ ▸ convex_polyCell H_X₂ (hHX₂.symm ▸ hx₁) (hHX₂.symm ▸ hx₂) ha hb hab, ?_⟩
      change a * x₁ 1 + b * x₂ 1 = 1
      rw [heq₁, heq₂]; linarith
    let g_top : R3 → ℝ := fun x => σ_ori * (Φ₂₁ x) 1
    have hCont_gtop : ContinuousOn g_top X₂_top :=
      continuousOn_const.mul
        ((hCont_coord 1).comp_continuousOn (hPA_Φ21.1.mono (fun _ hx => hx.1)))
    have hSub_gtop : g_top '' X₂_top ⊆ Set.Ioi 0 ∪ Set.Iio 0 := by
      rintro _ ⟨x, ⟨hx, hx1⟩, rfl⟩
      have habs1 : |(Φ₂₁ x) 1| = 1 := (hAbs1_iff x hx).mpr (by rw [hx1]; norm_num)
      have hne0 : g_top x ≠ 0 := by
        intro h0
        have : |g_top x| = 1 := by
          dsimp [g_top]
          rw [abs_mul, habs1]
          rcases hσ_ori with h | h <;> simp [h]
        rw [h0, abs_zero] at this; norm_num at this
      exact (lt_or_gt_of_ne hne0).symm
    let xt0 : R3 := mkCubePt (-1 / 2, 1) 0
    have hxt0_mem : xt0 ∈ X₂_top :=
      ⟨hSeam_in_X₂ 1 ⟨by norm_num, by norm_num⟩, rfl⟩
    have hg_xt0 : 0 < g_top xt0 := by
      dsimp [g_top, xt0]
      rw [hId_Φ21 1 ⟨by norm_num, by norm_num⟩]
      change 0 < σ_ori * (σ_ori * 1)
      rcases hσ_ori with h | h <;> rw [h] <;> norm_num
    have hPos_all : g_top '' X₂_top ⊆ Set.Ioi 0 :=
      (hConv_top.isPreconnected.image g_top hCont_gtop).subset_left_of_subset_union
        isOpen_Ioi isOpen_Iio hDisj_Ioi_Iio hSub_gtop
        ⟨g_top xt0, Set.mem_image_of_mem g_top hxt0_mem, hg_xt0⟩
    intro x hx hx1
    have hg_pos : 0 < σ_ori * (Φ₂₁ x) 1 :=
      hPos_all (Set.mem_image_of_mem g_top ⟨hx, hx1⟩)
    have habs1 : |(Φ₂₁ x) 1| = 1 := (hAbs1_iff x hx).mpr (by rw [hx1]; norm_num)
    rcases eq_or_eq_neg_of_abs_eq habs1 with h1 | h1 <;>
      rcases hσ_ori with hσ | hσ <;> rw [h1, hσ] at hg_pos ⊢ <;> linarith

  have hY_Φ21 : ∀ x ∈ X₂,
      ((Φ₂₁ x) 1 = -σ_ori ↔ x 1 = -1) ∧
      ((Φ₂₁ x) 1 = σ_ori ↔ x 1 = 1) ∧
      (|(Φ₂₁ x) 1| < 1 ↔ |x 1| < 1) := by
    intro x hx
    refine ⟨⟨?_, hBot_imp x hx⟩, ⟨?_, hTop_imp x hx⟩, ?_⟩
    · intro hEq
      have habs : |(Φ₂₁ x) 1| = 1 := by
        rw [hEq, abs_neg]; rcases hσ_ori with h | h <;> simp [h]
      rcases eq_or_eq_neg_of_abs_eq ((hAbs1_iff x hx).mp habs) with h1 | h1
      · exfalso
        have htop := hTop_imp x hx h1
        rw [hEq] at htop
        rcases hσ_ori with h | h <;> rw [h] at htop <;> norm_num at htop
      · exact h1
    · intro hEq
      have habs : |(Φ₂₁ x) 1| = 1 := by
        rw [hEq]; rcases hσ_ori with h | h <;> simp [h]
      rcases eq_or_eq_neg_of_abs_eq ((hAbs1_iff x hx).mp habs) with h1 | h1
      · exact h1
      · exfalso
        have hbot := hBot_imp x hx h1
        rw [hEq] at hbot
        rcases hσ_ori with h | h <;> rw [h] at hbot <;> norm_num at hbot
    · have hle_Φ : |(Φ₂₁ x) 1| ≤ 1 := (hMaps_Φ21_X1 hx).1 1
      have hle_x : |x 1| ≤ 1 := hx.1 1
      rw [lt_iff_le_and_ne, lt_iff_le_and_ne]
      exact ⟨fun ⟨_, hne⟩ => ⟨hle_x, fun h => hne ((hAbs1_iff x hx).mpr h)⟩,
             fun ⟨_, hne⟩ => ⟨hle_Φ, fun h => hne ((hAbs1_iff x hx).mp h)⟩⟩

  
  let S_punct : Set (ℝ × ℝ) := {q ∈ nobsCollar2D σ ρ₀ | q.1 ≠ -1 / 2}
  have hPunct_pos : ∀ q ∈ S_punct, 0 < σ * (q.1 + 1 / 2) := by
    intro q ⟨⟨_, hlo, _⟩, hne⟩
    rcases lt_or_eq_of_le hlo with hpos | hzero
    · exact hpos
    · exfalso
      have h0 : σ * (q.1 + 1 / 2) = 0 := hzero.symm
      rcases mul_eq_zero.mp h0 with hσ0 | hq0
      · rcases hσ_cases with h | h <;> rw [h] at hσ0 <;> norm_num at hσ0
      · exact hne (by linarith)

  have hConv_punct : Convex ℝ S_punct := by
    intro q₁ hq₁ q₂ hq₂ a b ha hb hab
    have hp₁ := hPunct_pos q₁ hq₁
    have hp₂ := hPunct_pos q₂ hq₂
    have hpos_ab : 0 < σ * ((a • q₁ + b • q₂).1 + 1 / 2) := by
      have hlin : σ * ((a • q₁ + b • q₂).1 + 1 / 2) =
          a * (σ * (q₁.1 + 1 / 2)) + b * (σ * (q₂.1 + 1 / 2)) := by
        dsimp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
        calc σ * (a * q₁.1 + b * q₂.1 + 1 / 2)
            = σ * (a * q₁.1 + b * q₂.1 + (a + b) * (1 / 2)) := by rw [hab, one_mul]
          _ = a * (σ * (q₁.1 + 1 / 2)) + b * (σ * (q₂.1 + 1 / 2)) := by ring
      rw [hlin]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        rw [hb1]; linarith
      · have h1 : 0 < a * (σ * (q₁.1 + 1 / 2)) := mul_pos ha_pos hp₁
        have h2 : 0 ≤ b * (σ * (q₂.1 + 1 / 2)) := mul_nonneg hb (le_of_lt hp₂)
        linarith
    refine ⟨⟨⟨?_, ?_⟩, le_of_lt hpos_ab, ?_⟩, ?_⟩
    · dsimp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
      rcases abs_le.mp hq₁.1.1.1 with ⟨l1, r1⟩
      rcases abs_le.mp hq₂.1.1.1 with ⟨l2, r2⟩
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    · dsimp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
      rcases abs_le.mp hq₁.1.1.2 with ⟨l1, r1⟩
      rcases abs_le.mp hq₂.1.1.2 with ⟨l2, r2⟩
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    · have hlin : σ * ((a • q₁ + b • q₂).1 + 1 / 2) =
          a * (σ * (q₁.1 + 1 / 2)) + b * (σ * (q₂.1 + 1 / 2)) := by
        dsimp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
        calc σ * (a * q₁.1 + b * q₂.1 + 1 / 2)
            = σ * (a * q₁.1 + b * q₂.1 + (a + b) * (1 / 2)) := by rw [hab, one_mul]
          _ = a * (σ * (q₁.1 + 1 / 2)) + b * (σ * (q₂.1 + 1 / 2)) := by ring
      rw [hlin]
      calc a * (σ * (q₁.1 + 1 / 2)) + b * (σ * (q₂.1 + 1 / 2))
          ≤ a * ρ₀ + b * ρ₀ :=
            add_le_add (mul_le_mul_of_nonneg_left hq₁.1.2.2 ha)
              (mul_le_mul_of_nonneg_left hq₂.1.2.2 hb)
        _ = (a + b) * ρ₀ := by ring
        _ = ρ₀ := by rw [hab, one_mul]
    · intro hEq
      rw [hEq] at hpos_ab
      linarith [show σ * (-1 / 2 + 1 / 2) = 0 by ring]

  let h_z : ℝ × ℝ → ℝ := fun q => (Φ₂₁ (mkCubePt q 0)) 2
  have hPunct_in_X₂ : ∀ q ∈ S_punct, mkCubePt q 0 ∈ X₂ := by
    intro q hq
    exact ⟨hMk_in_cube hq.1.1 (by norm_num), hq.1,
      by change |(0 : ℝ)| ≤ ε₀; rw [abs_zero]; linarith⟩
  have hCont_hz : ContinuousOn h_z S_punct :=
    (hCont_coord 2).comp_continuousOn
      (hPA_Φ21.1.comp hCont_mk0.continuousOn hPunct_in_X₂)

  have hhz_ne0 : ∀ q ∈ S_punct, h_z q ≠ 0 := by
    intro q hq hz0
    have hx_X₂ := hPunct_in_X₂ q hq
    have hΦ_b := hBounds_Φ21 _ hx_X₂
    let p₁ : ℝ × ℝ := ((Φ₂₁ (mkCubePt q 0)) 0, (Φ₂₁ (mkCubePt q 0)) 1)
    have hp₁_sq : p₁ ∈ closedSquare2 1 := ⟨hΦ_b.1.1 0, hΦ_b.1.1 1⟩
    have hΦ_eq_mk : Φ₂₁ (mkCubePt q 0) = mkCubePt p₁ 0 := by
      ext i; fin_cases i
      · rfl
      · rfl
      · exact hz0
    have hq_hi : q.1 ≤ -3 / 8 := by
      have habs : |q.1 + 1 / 2| ≤ ρ₀ := by
        have h1 : |σ * (q.1 + 1 / 2)| ≤ ρ₀ := abs_le.mpr ⟨by linarith [hρ₀.1, hq.1.2.1], hq.1.2.2⟩
        rwa [abs_mul, hσ_abs, one_mul] at h1
      linarith [(abs_le.mp habs).2, hρ₀.2]
    have hp₁_lo : 7 / 16 ≤ p₁.1 := by
      dsimp [p₁]; linarith [hΦ_b.2.1, hρ₁.2]
    have hpq : p₁ ≠ q := by intro h; rw [h] at hp₁_lo; linarith
    have hFeq : F_norm (mkCubePt q 0) = F_norm (mkCubePt p₁ 0) := by
      rw [← hΦ_eq_mk]; exact (hEqF_Φ21 _ hx_X₂).symm
    have hq_sing : q ∈ diskSingSet F_norm := ⟨hq.1.1, p₁, hp₁_sq, hpq, hFeq⟩
    exact hq.2 (hCollarSing q hq.1 hq_sing)

  let q_test : ℝ × ℝ := (-1 / 2 + σ * ρ₀, 0)
  have hq_test : q_test ∈ S_punct := by
    have hσ2 : σ * σ = 1 := by rcases hσ_cases with h | h <;> rw [h] <;> norm_num
    have hval : σ * (q_test.1 + 1 / 2) = ρ₀ := by
      dsimp [q_test]; calc σ * (-1 / 2 + σ * ρ₀ + 1 / 2) = (σ * σ) * ρ₀ := by ring
        _ = ρ₀ := by rw [hσ2, one_mul]
    have hx_abs : |q_test.1| ≤ 1 := by
      rcases hσ_cases with h | h <;> dsimp [q_test] <;> rw [h] <;>
        exact abs_le.mpr ⟨by linarith [hρ₀.1, hρ₀.2], by linarith [hρ₀.1, hρ₀.2]⟩
    refine ⟨⟨⟨hx_abs, by norm_num⟩, ?_, ?_⟩, ?_⟩
    · rw [hval]; linarith [hρ₀.1]
    · rw [hval]
    · intro hEq; rw [hEq] at hval; linarith [hρ₀.1, show σ * (-1 / 2 + 1 / 2) = 0 by ring]

  have hSub_hz : h_z '' S_punct ⊆ Set.Ioi 0 ∪ Set.Iio 0 := by
    rintro _ ⟨q, hq, rfl⟩
    exact (lt_or_gt_of_ne (hhz_ne0 q hq)).symm

  have hExists_σside : ∃ σ_side : ℝ, (σ_side = 1 ∨ σ_side = -1) ∧
      ∀ q ∈ nobsCollar2D σ ρ₀, q.1 ≠ -1 / 2 → 0 < σ_side * (Φ₂₁ (mkCubePt q 0)) 2 := by
    have hPre_img := hConv_punct.isPreconnected.image h_z hCont_hz
    rcases lt_or_gt_of_ne (hhz_ne0 q_test hq_test) with hneg | hpos
    · have hAll_neg : h_z '' S_punct ⊆ Set.Iio 0 :=
        hPre_img.subset_right_of_subset_union isOpen_Ioi isOpen_Iio hDisj_Ioi_Iio hSub_hz
          ⟨h_z q_test, Set.mem_image_of_mem h_z hq_test, hneg⟩
      refine ⟨-1, Or.inr rfl, ?_⟩
      intro q hq hne
      have hlt : h_z q < 0 := hAll_neg (Set.mem_image_of_mem h_z ⟨hq, hne⟩)
      dsimp [h_z] at hlt; linarith
    · have hAll_pos : h_z '' S_punct ⊆ Set.Ioi 0 :=
        hPre_img.subset_left_of_subset_union isOpen_Ioi isOpen_Iio hDisj_Ioi_Iio hSub_hz
          ⟨h_z q_test, Set.mem_image_of_mem h_z hq_test, hpos⟩
      refine ⟨1, Or.inl rfl, ?_⟩
      intro q hq hne
      have hgt : 0 < h_z q := hAll_pos (Set.mem_image_of_mem h_z ⟨hq, hne⟩)
      dsimp [h_z] at hgt; linarith

  obtain ⟨σ_side, hσ_side, hSign_Φ21⟩ := hExists_σside

  exact ⟨ρ₁, ρ₀, η_out, η_in, ε₀, σ_side, [H_X₂], Φ₂₁,
    hρ₁, hρ₀, hη_in, hη_le, hη_out_le, hε₀, hε₀_le, hσ_side,
    hCandSep, hExtSing, hInj_X₁, hInj_X₂, hFarSep, hCollarFarSep,
    hPart_HX₂, hPA_Φ21, hInj_Φ21, hBounds_Φ21, hEqF_Φ21, hId_Φ21, hY_Φ21, hSign_Φ21⟩


theorem zh_normalized_one_sided_bicollar_surgery : ∀ (N_base : ℕ) (M_carr M_bdry O_B : Set (Fin N_base → ℝ))
      (V : ZHLoopMan3 N_base)
      (F_norm : R3 → (Fin V.n → ℝ))
      (σ_ori : ℝ)
      (pairsLeft' pairsMid' pairsStraddle' : List (List (ℝ × ℝ) × List (ℝ × ℝ)))
      (σ_side_sel : Bool),
      IsOpen O_B →
      IsValidZHLoopMan3 M_carr M_bdry V →
      (σ_ori = 1 ∨ σ_ori = -1) →
      (∀ P ∈ pairsLeft',
        polyArcSet2D P.1 ⊆ {p ∈ closedSquare2 1 | p.1 < -1 / 2} ∧
        polyArcSet2D P.2 ⊆ {p ∈ closedSquare2 1 | p.1 < -1 / 2}) →
      (∀ P ∈ pairsMid',
        polyArcSet2D P.1 ⊆ {p ∈ closedSquare2 1 | -1 / 2 < p.1 ∧ p.1 < 1 / 2} ∧
        polyArcSet2D P.2 ⊆ {p ∈ closedSquare2 1 | -1 / 2 < p.1 ∧ p.1 < 1 / 2}) →
      (∀ P ∈ pairsStraddle',
        polyArcSet2D P.1 ⊆ {p ∈ closedSquare2 1 | p.1 < -1 / 2} ∧
        polyArcSet2D P.2 ⊆ {p ∈ closedSquare2 1 | -1 / 2 < p.1 ∧ p.1 < 1 / 2}) →
      (∀ y ∈ Set.Icc (-1 : ℝ) 1,
        F_norm (mkCubePt (-1 / 2, y) 0) = F_norm (mkCubePt (1 / 2, σ_ori * y) 0)) →
      ZHImmersedDiskBicollar O_B M_bdry V F_norm []
        ((vertArc2D (1 / 2), vertArc2D (-1 / 2)) ::
          (pairsLeft' ++ pairsMid' ++ pairsStraddle')) →
      ∃ (F_cand : R3 → (Fin V.n → ℝ))
        (arcPairs_cand : List (List (ℝ × ℝ) × List (ℝ × ℝ))),
        arcPairs_cand.length =
          (if σ_side_sel then pairsMid'.length else pairsLeft'.length) ∧
        ZHImmersedDiskBicollarGeom O_B V F_cand [] arcPairs_cand ∧
        (IsZHNullhomotopicLoopIn (O_B ∩ M_bdry) (zhBicollarRimLoop V F_cand) →
         IsZHNullhomotopicLoopIn (O_B ∩ M_bdry)
           (if σ_side_sel then
              zhCandModelLoopRight (fun p => V.baseMap (F_norm (mkCubePt p 0))) σ_ori
            else
              zhCandModelLoopLeft (fun p => V.baseMap (F_norm (mkCubePt p 0))) σ_ori)) :=
by
  have hHomotopy_engine :
      ∀ {α : Type} [TopologicalSpace α]
        (Y : Set α) (G_lat : R3 → α) (Φ₂₁ Ψ_cap : R3 → R3)
        (D_lid : Set R3) (γ_cand : ℝ → α)
        (σ_side_sel : Bool) (σ_ori ρ₀ s_star ε x_bot x_top : ℝ),
        ContinuousOn G_lat {z : R3 | z ∈ closedCube3 1 ∧ max (|z 0|) (|z 1|) = 1} →
        Set.MapsTo G_lat {z : R3 | z ∈ closedCube3 1 ∧ max (|z 0|) (|z 1|) = 1} Y →
        (σ_ori = 1 ∨ σ_ori = -1) →
        ρ₀ ∈ Set.Ioc (0 : ℝ) (1 / 8) →
        0 < s_star → 0 < ε → s_star + ε ≤ 1 / 2 →
        (let σ := nobsSideSign σ_side_sel
         let X₂ := {x : R3 | x ∈ closedCube3 1 ∧ (x 0, x 1) ∈ nobsCollar2D σ ρ₀ ∧ |x 2| ≤ s_star + ε}
         0 < σ * (x_bot + 1 / 2) → σ * (x_bot + 1 / 2) ≤ ρ₀ / 4 →
         0 < σ * (x_top + 1 / 2) → σ * (x_top + 1 / 2) ≤ ρ₀ / 4 →
         ContinuousOn Φ₂₁ X₂ →
         (∀ x ∈ X₂, max (|x 0|) (|x 1|) = 1 → Φ₂₁ x ∈ closedCube3 1 ∧ G_lat (Φ₂₁ x) = G_lat x) →
         (∀ x ∈ X₂, ((Φ₂₁ x) 1 = -σ_ori ↔ x 1 = -1) ∧ ((Φ₂₁ x) 1 = σ_ori ↔ x 1 = 1)) →
         Φ₂₁ (mkCubePt (-1 / 2, -1) 0) = mkCubePt (1 / 2, -σ_ori) 0 →
         Φ₂₁ (mkCubePt (-1 / 2, 1) 0) = mkCubePt (1 / 2, σ_ori) 0 →
         (∀ p : ℝ × ℝ,
           (mkCubePt (p.1, -1) 0 ∈ D_lid ↔ (|p.1| ≤ 1 ∧ σ * (p.1 - x_bot) ≤ 0)) ∧
           (mkCubePt (p.1, 1) 0 ∈ D_lid ↔ (|p.1| ≤ 1 ∧ σ * (p.1 - x_top) ≤ 0)) ∧
           (|p.2| ≤ 1 → (mkCubePt (-σ, p.2) 0 ∈ D_lid ∧ mkCubePt (σ, p.2) 0 ∉ D_lid))) →
         (let z_lid0 := (Φ₂₁ (mkCubePt (x_bot, -1) s_star)) 2
          (Φ₂₁ (mkCubePt (x_top, 1) s_star)) 2 = z_lid0 ∧
          |z_lid0| ≤ 1 ∧
          ∀ α_t ∈ Set.Icc (0 : ℝ) 1,
            if σ_side_sel then
              Ψ_cap (mkCubePt ((1 - α_t) * x_top + α_t * (-1), 1) 0) =
                (1 - α_t) • Φ₂₁ (mkCubePt (x_top, 1) s_star) + α_t • mkCubePt (1, σ_ori) z_lid0 ∧
              Ψ_cap (mkCubePt (-1, (1 - α_t) * 1 + α_t * (-1)) 0) =
                (1 - α_t) • mkCubePt (1, σ_ori) z_lid0 + α_t • mkCubePt (1, -σ_ori) z_lid0 ∧
              Ψ_cap (mkCubePt ((1 - α_t) * (-1) + α_t * x_bot, -1) 0) =
                (1 - α_t) • mkCubePt (1, -σ_ori) z_lid0 + α_t • Φ₂₁ (mkCubePt (x_bot, -1) s_star)
            else
              Ψ_cap (mkCubePt ((1 - α_t) * x_bot + α_t * 1, -1) 0) =
                (1 - α_t) • Φ₂₁ (mkCubePt (x_bot, -1) s_star) + α_t • mkCubePt (1, -σ_ori) z_lid0 ∧
              Ψ_cap (mkCubePt (1, (1 - α_t) * (-1) + α_t * 1) 0) =
                (1 - α_t) • mkCubePt (1, -σ_ori) z_lid0 + α_t • mkCubePt (1, σ_ori) z_lid0 ∧
              Ψ_cap (mkCubePt ((1 - α_t) * 1 + α_t * x_top, 1) 0) =
                (1 - α_t) • mkCubePt (1, σ_ori) z_lid0 + α_t • Φ₂₁ (mkCubePt (x_top, 1) s_star)) →
         (∀ t : ℝ,
           let p := sqPerimParam 1 (8 * t)
           (mkCubePt p 0 ∈ D_lid → γ_cand t = G_lat (Ψ_cap (mkCubePt p 0))) ∧
           (mkCubePt p 0 ∉ D_lid → γ_cand t = G_lat (nobsCollarShear3 σ ρ₀ s_star ε (mkCubePt p 0)))) →
         IsZHNullhomotopicLoopIn Y γ_cand →
         IsZHNullhomotopicLoopIn Y
           (if σ_side_sel then
              zhCandModelLoopRight (fun p => G_lat (mkCubePt p 0)) σ_ori
            else
              zhCandModelLoopLeft (fun p => G_lat (mkCubePt p 0)) σ_ori)) := by
    classical
    intro α _ Y G_lat Φ₂₁ Ψ_cap D_lid γ_cand σ_side_sel σ_ori ρ₀ s_star ε x_bot x_top
      hCont_G hMaps_G hσ_ori hρ₀ hs_star hε hsε_le
      σ X₂ hx_bot_pos hx_bot_le hx_top_pos hx_top_le hCont_Φ₂₁ hΦ₂₁_lat hΦ₂₁_y
      hΦ₂₁_bot0 hΦ₂₁_top0 hLid_perim hCap_trace hγ_cand hNullCand
    have hσ_cases : σ = 1 ∨ σ = -1 := by
      cases σ_side_sel <;> simp [σ, nobsSideSign]
    have hσ_abs : |σ| = 1 := by
      rcases hσ_cases with h | h <;> rw [h] <;> norm_num
    have hσ_ori_abs : |σ_ori| = 1 := by
      rcases hσ_ori with h | h <;> rw [h] <;> norm_num
    let I : Set ℝ := Set.Icc (0 : ℝ) 1
    let Sq : Set (ℝ × ℝ) := I ×ˢ I
    let B_lat : Set R3 := {z : R3 | z ∈ closedCube3 1 ∧ max (|z 0|) (|z 1|) = 1}
    have hCutoff_bounds : ∀ x₀ : ℝ, 0 ≤ nobsCollarCutoff σ ρ₀ x₀ ∧ nobsCollarCutoff σ ρ₀ x₀ ≤ 1 :=
      fun _ => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hCutoff_one : ∀ x₀ : ℝ, σ * (x₀ + 1 / 2) ≤ ρ₀ / 2 → nobsCollarCutoff σ ρ₀ x₀ = 1 := by
      intro x₀ hx₀
      unfold nobsCollarCutoff
      have hq : (σ * (x₀ + 1 / 2)) / (ρ₀ / 2) ≤ 1 := (div_le_one (by linarith [hρ₀.1])).mpr hx₀
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    have hCutoff_cont : Continuous (nobsCollarCutoff σ ρ₀) := by
      unfold nobsCollarCutoff
      exact continuous_const.max (continuous_const.min
        (continuous_const.sub ((continuous_const.mul (continuous_id.add continuous_const)).div_const _)))
    have hCont_mkR3 : ∀ {X : Type} [TopologicalSpace X] {f₀ f₁ f₂ : X → ℝ},
        Continuous f₀ → Continuous f₁ → Continuous f₂ →
        Continuous (fun x => BraidClosure.mkR3 (f₀ x) (f₁ x) (f₂ x)) := by
      intro X _ f₀ f₁ f₂ h0 h1 h2
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i <;> dsimp [BraidClosure.mkR3]
      · exact h0
      · exact h1
      · exact h2
    let concatH : (ℝ × ℝ → α) → (ℝ × ℝ → α) → ℝ × ℝ → α :=
      fun A B p => if p.1 ≤ 1 / 2 then A (2 * p.1, p.2) else B (2 * p.1 - 1, p.2)
    have hFreeTrans : ∀ {γ₀ γ₁ : ℝ → α} (H₀ : ℝ × ℝ → α),
        ContinuousOn H₀ Sq →
        (∀ s ∈ I, ∀ t ∈ I, H₀ (s, t) ∈ Y) →
        (∀ t ∈ I, H₀ (0, t) = γ₀ t ∧ H₀ (1, t) = γ₁ t) →
        (∀ s ∈ I, H₀ (s, 0) = H₀ (s, 1)) →
        IsZHNullhomotopicLoopIn Y γ₁ →
        IsZHNullhomotopicLoopIn Y γ₀ := by
      intro γ₀ γ₁ H₀ hCont₀ hMaps₀ hEnd₀ hPer₀ ⟨H₁, p₁, hp₁, hCont₁, hMaps₁, hPer₁, hEnd₁⟩
      let Sq₁ : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (1 / 2) ×ˢ I
      let Sq₂ : Set (ℝ × ℝ) := Set.Icc (1 / 2 : ℝ) 1 ×ˢ I
      have hSqUnion : Sq = Sq₁ ∪ Sq₂ := by
        ext ⟨s, t⟩
        simp only [Sq, Sq₁, Sq₂, I, Set.mem_prod, Set.mem_Icc, Set.mem_union]
        exact ⟨fun ⟨⟨hs0, hs1⟩, ht⟩ => (le_total s (1 / 2)).imp (fun h => ⟨⟨hs0, h⟩, ht⟩) (fun h => ⟨⟨h, hs1⟩, ht⟩),
               fun h => h.elim (fun ⟨⟨hs0, hs1⟩, ht⟩ => ⟨⟨hs0, by linarith⟩, ht⟩)
                               (fun ⟨⟨hs0, hs1⟩, ht⟩ => ⟨⟨by linarith, hs1⟩, ht⟩)⟩
      have hf1 : Continuous (fun p : ℝ × ℝ => (2 * p.1, p.2)) :=
        (continuous_const.mul continuous_fst).prodMk continuous_snd
      have hf2 : Continuous (fun p : ℝ × ℝ => (2 * p.1 - 1, p.2)) :=
        ((continuous_const.mul continuous_fst).sub continuous_const).prodMk continuous_snd
      have hC1 : ContinuousOn (concatH H₀ H₁) Sq₁ :=
        (hCont₀.comp hf1.continuousOn
          (fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩)).congr
          (fun p hp => if_pos hp.1.2)
      have hC2 : ContinuousOn (concatH H₀ H₁) Sq₂ := by
        refine (hCont₁.comp hf2.continuousOn
          (fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩)).congr (fun p hp => ?_)
        dsimp only [concatH, Function.comp_apply]
        split_ifs with hle
        · have hs : p.1 = 1 / 2 := le_antisymm hle hp.1.1
          rw [hs]; norm_num
          exact (hEnd₀ p.2 hp.2).2.trans (hEnd₁ p.2 hp.2).1.symm
        · rfl
      refine ⟨concatH H₀ H₁, p₁, hp₁, ?_, ?_, ?_, ?_⟩
      · change ContinuousOn (concatH H₀ H₁) Sq
        rw [hSqUnion]
        exact hC1.union_of_isClosed hC2 (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc)
      · intro s hs t ht
        dsimp only [concatH]
        split_ifs with hle
        · exact hMaps₀ (2 * s) ⟨by linarith [hs.1], by linarith [hle]⟩ t ht
        · exact hMaps₁ (2 * s - 1) ⟨by linarith [hle], by linarith [hs.2]⟩ t ht
      · intro s hs
        dsimp only [concatH]
        split_ifs with hle
        · exact hPer₀ (2 * s) ⟨by linarith [hs.1], by linarith [hle]⟩
        · exact hPer₁ (2 * s - 1) ⟨by linarith [hle], by linarith [hs.2]⟩
      · intro t ht
        dsimp only [concatH]
        exact ⟨by norm_num; exact (hEnd₀ t ht).1, by norm_num; exact (hEnd₁ t ht).2⟩

    let ramp : ℝ → ℝ → ℝ → ℝ := fun a b x => max 0 (min 1 ((x - a) / (b - a)))
    have hRamp_bounds : ∀ a b x : ℝ, 0 ≤ ramp a b x ∧ ramp a b x ≤ 1 :=
      fun _ _ _ => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hRamp_le : ∀ {a b x : ℝ}, a < b → x ≤ a → ramp a b x = 0 := by
      intro a b x hab hx
      dsimp only [ramp]
      have hq : (x - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      rw [min_eq_right (le_trans hq zero_le_one), max_eq_left hq]
    have hRamp_ge : ∀ {a b x : ℝ}, a < b → b ≤ x → ramp a b x = 1 := by
      intro a b x hab hx
      dsimp only [ramp]
      have hq : 1 ≤ (x - a) / (b - a) := (one_le_div (by linarith)).mpr (by linarith)
      rw [min_eq_left hq, max_eq_right zero_le_one]
    have hRamp_mid : ∀ {a b x : ℝ}, a < b → a ≤ x → x ≤ b → ramp a b x = (x - a) / (b - a) := by
      intro a b x hab hxa hxb
      dsimp only [ramp]
      have h0 : 0 ≤ (x - a) / (b - a) := div_nonneg (by linarith) (by linarith)
      have h1 : (x - a) / (b - a) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      rw [min_eq_right h1, max_eq_right h0]
    have hRamp_cont : ∀ {a b : ℝ}, a < b → Continuous (ramp a b) := by
      intro a b _
      exact continuous_const.max (continuous_const.min ((continuous_id.sub continuous_const).div_const _))

    let chain3 : ∀ {E : Type} [AddCommGroup E] [Module ℝ E],
        ℝ → ℝ → ℝ → ℝ → E → E → E → E → ℝ → E :=
      fun u₀ u₁ u₂ u₃ P₀ P₁ P₂ P₃ u =>
        P₀ + ramp u₀ u₁ u • (P₁ - P₀) + ramp u₁ u₂ u • (P₂ - P₁) + ramp u₂ u₃ u • (P₃ - P₂)
    have hChain3_seg1 : ∀ {E : Type} [AddCommGroup E] [Module ℝ E]
        {u₀ u₁ u₂ u₃ : ℝ} (P₀ P₁ P₂ P₃ : E) {u : ℝ},
        u₀ < u₁ → u₁ < u₂ → u₂ < u₃ → u₀ ≤ u → u ≤ u₁ →
        chain3 u₀ u₁ u₂ u₃ P₀ P₁ P₂ P₃ u =
          (1 - (u - u₀) / (u₁ - u₀)) • P₀ + ((u - u₀) / (u₁ - u₀)) • P₁ := by
      intro E _ _ u₀ u₁ u₂ u₃ P₀ P₁ P₂ P₃ u h01 h12 h23 hu0 hu1
      dsimp only [chain3]
      rw [hRamp_mid h01 hu0 hu1, hRamp_le h12 hu1, hRamp_le h23 (by linarith)]
      simp only [zero_smul, one_smul, add_zero, smul_sub, sub_smul]
      abel
    have hChain3_seg2 : ∀ {E : Type} [AddCommGroup E] [Module ℝ E]
        {u₀ u₁ u₂ u₃ : ℝ} (P₀ P₁ P₂ P₃ : E) {u : ℝ},
        u₀ < u₁ → u₁ < u₂ → u₂ < u₃ → u₁ ≤ u → u ≤ u₂ →
        chain3 u₀ u₁ u₂ u₃ P₀ P₁ P₂ P₃ u =
          (1 - (u - u₁) / (u₂ - u₁)) • P₁ + ((u - u₁) / (u₂ - u₁)) • P₂ := by
      intro E _ _ u₀ u₁ u₂ u₃ P₀ P₁ P₂ P₃ u h01 h12 h23 hu1 hu2
      dsimp only [chain3]
      rw [hRamp_ge h01 hu1, hRamp_mid h12 hu1 hu2, hRamp_le h23 hu2,
          one_smul, zero_smul, add_zero, smul_sub, sub_smul, one_smul]
      abel
    have hChain3_seg3 : ∀ {E : Type} [AddCommGroup E] [Module ℝ E]
        {u₀ u₁ u₂ u₃ : ℝ} (P₀ P₁ P₂ P₃ : E) {u : ℝ},
        u₀ < u₁ → u₁ < u₂ → u₂ < u₃ → u₂ ≤ u → u ≤ u₃ →
        chain3 u₀ u₁ u₂ u₃ P₀ P₁ P₂ P₃ u =
          (1 - (u - u₂) / (u₃ - u₂)) • P₂ + ((u - u₂) / (u₃ - u₂)) • P₃ := by
      intro E _ _ u₀ u₁ u₂ u₃ P₀ P₁ P₂ P₃ u h01 h12 h23 hu2 hu3
      dsimp only [chain3]
      rw [hRamp_ge h01 (by linarith), hRamp_ge h12 hu2, hRamp_mid h23 hu2 hu3,
          one_smul, one_smul, smul_sub, sub_smul, one_smul]
      abel

    have hSeg_Blat : ∀ {A B : R3} {w : ℝ},
        A ∈ closedCube3 1 → B ∈ closedCube3 1 → w ∈ I →
        ((A 0 = B 0 ∧ |A 0| = 1) ∨ (A 1 = B 1 ∧ |A 1| = 1)) →
        (1 - w) • A + w • B ∈ B_lat := by
      intro A B w hA hB hw hFace
      have hCube : (1 - w) • A + w • B ∈ closedCube3 1 := by
        intro i
        change |(1 - w) * A i + w * B i| ≤ 1
        calc |(1 - w) * A i + w * B i|
            ≤ |(1 - w) * A i| + |w * B i| := abs_add_le _ _
          _ = (1 - w) * |A i| + w * |B i| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hw.2]), abs_of_nonneg hw.1]
          _ ≤ (1 - w) * 1 + w * 1 :=
              add_le_add (mul_le_mul_of_nonneg_left (hA i) (by linarith [hw.2]))
                         (mul_le_mul_of_nonneg_left (hB i) hw.1)
          _ = 1 := by ring
      refine ⟨hCube, le_antisymm (max_le (hCube 0) (hCube 1)) ?_⟩
      rcases hFace with ⟨hEq0, hAbs0⟩ | ⟨hEq1, hAbs1⟩
      · have hz0 : ((1 - w) • A + w • B) 0 = A 0 := by
          change (1 - w) * A 0 + w * B 0 = A 0; rw [← hEq0]; ring
        rw [hz0, hAbs0]; exact le_max_left _ _
      · have hz1 : ((1 - w) • A + w • B) 1 = A 1 := by
          change (1 - w) * A 1 + w * B 1 = A 1; rw [← hEq1]; ring
        rw [hz1, hAbs1]; exact le_max_right _ _

    have hChain3_Blat : ∀ {u₀ u₁ u₂ u₃ : ℝ} {P₀ P₁ P₂ P₃ : R3} {u : ℝ},
        u₀ < u₁ → u₁ < u₂ → u₂ < u₃ → u₀ ≤ u → u ≤ u₃ →
        P₀ ∈ closedCube3 1 → P₁ ∈ closedCube3 1 → P₂ ∈ closedCube3 1 → P₃ ∈ closedCube3 1 →
        ((P₀ 0 = P₁ 0 ∧ |P₀ 0| = 1) ∨ (P₀ 1 = P₁ 1 ∧ |P₀ 1| = 1)) →
        ((P₁ 0 = P₂ 0 ∧ |P₁ 0| = 1) ∨ (P₁ 1 = P₂ 1 ∧ |P₁ 1| = 1)) →
        ((P₂ 0 = P₃ 0 ∧ |P₂ 0| = 1) ∨ (P₂ 1 = P₃ 1 ∧ |P₂ 1| = 1)) →
        chain3 u₀ u₁ u₂ u₃ P₀ P₁ P₂ P₃ u ∈ B_lat := by
      intro u₀ u₁ u₂ u₃ P₀ P₁ P₂ P₃ u h01 h12 h23 hu0 hu3 hP0 hP1 hP2 hP3 hF01 hF12 hF23
      rcases le_total u u₁ with hu1 | hu1
      · rw [hChain3_seg1 P₀ P₁ P₂ P₃ h01 h12 h23 hu0 hu1]
        exact hSeg_Blat hP0 hP1 ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩ hF01
      · rcases le_total u u₂ with hu2 | hu2
        · rw [hChain3_seg2 P₀ P₁ P₂ P₃ h01 h12 h23 hu1 hu2]
          exact hSeg_Blat hP1 hP2 ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩ hF12
        · rw [hChain3_seg3 P₀ P₁ P₂ P₃ h01 h12 h23 hu2 hu3]
          exact hSeg_Blat hP2 hP3 ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩ hF23

    have hx_bot_abs : |x_bot + 1 / 2| ≤ 1 / 32 := by
      have h1 : |σ * (x_bot + 1 / 2)| = |x_bot + 1 / 2| := by rw [abs_mul, hσ_abs, one_mul]
      rw [← h1, abs_of_pos hx_bot_pos]
      linarith [hρ₀.2]
    have hx_top_abs : |x_top + 1 / 2| ≤ 1 / 32 := by
      have h1 : |σ * (x_top + 1 / 2)| = |x_top + 1 / 2| := by rw [abs_mul, hσ_abs, one_mul]
      rw [← h1, abs_of_pos hx_top_pos]
      linarith [hρ₀.2]
    have hx_bot_bounds : -17 / 32 ≤ x_bot ∧ x_bot ≤ -15 / 32 :=
      ⟨by linarith [(abs_le.mp hx_bot_abs).1], by linarith [(abs_le.mp hx_bot_abs).2]⟩
    have hx_top_bounds : -17 / 32 ≤ x_top ∧ x_top ≤ -15 / 32 :=
      ⟨by linarith [(abs_le.mp hx_top_abs).1], by linarith [(abs_le.mp hx_top_abs).2]⟩

    let u_b0 : ℝ := x_bot - 1
    let u_t0 : ℝ := 3 - x_top
    have hub0_lt0 : u_b0 < 0 := by dsimp [u_b0]; linarith [hx_bot_bounds.2]
    have h0_lt2 : (0 : ℝ) < 2 := by norm_num
    have h2_lt_ut0 : 2 < u_t0 := by dsimp [u_t0]; linarith [hx_top_bounds.2]
    have hut0_lt4 : u_t0 < 4 := by dsimp [u_t0]; linarith [hx_top_bounds.1]
    have h4_lt6 : (4 : ℝ) < 6 := by norm_num
    have h6_lt_ub8 : 6 < u_b0 + 8 := by dsimp [u_b0]; linarith [hx_bot_bounds.1]
    have hub8_lt8 : u_b0 + 8 < 8 := by linarith

    let z_lid0 : ℝ := (Φ₂₁ (mkCubePt (x_bot, -1) s_star)) 2
    obtain ⟨_hz_top_eq, hz_lid0_abs, hPsi_segs⟩ := hCap_trace

    let xb : ℝ → ℝ := fun τ => (1 - τ) * x_bot + τ * (-1 / 2)
    let xt : ℝ → ℝ := fun τ => (1 - τ) * x_top + τ * (-1 / 2)
    let z_tilde_bot : ℝ → R3 := fun τ => mkCubePt (xb τ, -1) ((1 - τ) * s_star)
    let z_tilde_top : ℝ → R3 := fun τ => mkCubePt (xt τ, 1) ((1 - τ) * s_star)
    let z_lid_bot : ℝ → R3 := fun τ => Φ₂₁ (z_tilde_bot τ)
    let z_lid_top : ℝ → R3 := fun τ => Φ₂₁ (z_tilde_top τ)
    let c_minus : ℝ → R3 := fun τ => mkCubePt (1, -σ_ori) ((1 - τ) * z_lid0)
    let c_plus : ℝ → R3 := fun τ => mkCubePt (1, σ_ori) ((1 - τ) * z_lid0)

    have hxb_col : ∀ τ ∈ I, |xb τ| ≤ 1 ∧ 0 ≤ σ * (xb τ + 1 / 2) ∧ σ * (xb τ + 1 / 2) ≤ ρ₀ / 4 := by
      intro τ hτ
      have hlin : σ * (xb τ + 1 / 2) = (1 - τ) * (σ * (x_bot + 1 / 2)) := by dsimp [xb]; ring
      refine ⟨abs_le.mpr ⟨by dsimp [xb]; nlinarith [hτ.1, hτ.2, hx_bot_bounds.1],
                          by dsimp [xb]; nlinarith [hτ.1, hτ.2, hx_bot_bounds.2]⟩,
              by rw [hlin]; exact mul_nonneg (by linarith [hτ.2]) (le_of_lt hx_bot_pos),
              by rw [hlin]; nlinarith [hτ.1, hx_bot_pos, hx_bot_le]⟩
    have hxt_col : ∀ τ ∈ I, |xt τ| ≤ 1 ∧ 0 ≤ σ * (xt τ + 1 / 2) ∧ σ * (xt τ + 1 / 2) ≤ ρ₀ / 4 := by
      intro τ hτ
      have hlin : σ * (xt τ + 1 / 2) = (1 - τ) * (σ * (x_top + 1 / 2)) := by dsimp [xt]; ring
      refine ⟨abs_le.mpr ⟨by dsimp [xt]; nlinarith [hτ.1, hτ.2, hx_top_bounds.1],
                          by dsimp [xt]; nlinarith [hτ.1, hτ.2, hx_top_bounds.2]⟩,
              by rw [hlin]; exact mul_nonneg (by linarith [hτ.2]) (le_of_lt hx_top_pos),
              by rw [hlin]; nlinarith [hτ.1, hx_top_pos, hx_top_le]⟩

    have hz_tilde_bot_X2 : ∀ τ ∈ I, z_tilde_bot τ ∈ X₂ ∧ max (|(z_tilde_bot τ) 0|) (|(z_tilde_bot τ) 1|) = 1 := by
      intro τ hτ
      obtain ⟨h1, h2, h3⟩ := hxb_col τ hτ
      have hz0 : (z_tilde_bot τ) 0 = xb τ := rfl
      have hz1 : (z_tilde_bot τ) 1 = -1 := rfl
      have hz2_eq : (z_tilde_bot τ) 2 = (1 - τ) * s_star := rfl
      have hz2 : |(1 - τ) * s_star| ≤ s_star + ε := by
        rw [abs_of_nonneg (mul_nonneg (by linarith [hτ.2]) (le_of_lt hs_star))]
        nlinarith [hτ.1, hs_star, hε]
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · intro i; fin_cases i
        · exact h1
        · change |(-1 : ℝ)| ≤ 1; norm_num
        · change |(1 - τ) * s_star| ≤ 1; linarith [hsε_le]
      · rw [hz0, hz1]
        exact ⟨⟨h1, by norm_num⟩, h2, by linarith [hρ₀.1]⟩
      · rwa [hz2_eq]
      · rw [hz0, hz1, show |(-1 : ℝ)| = 1 by norm_num, max_eq_right h1]
    have hz_tilde_top_X2 : ∀ τ ∈ I, z_tilde_top τ ∈ X₂ ∧ max (|(z_tilde_top τ) 0|) (|(z_tilde_top τ) 1|) = 1 := by
      intro τ hτ
      obtain ⟨h1, h2, h3⟩ := hxt_col τ hτ
      have hz0 : (z_tilde_top τ) 0 = xt τ := rfl
      have hz1 : (z_tilde_top τ) 1 = 1 := rfl
      have hz2_eq : (z_tilde_top τ) 2 = (1 - τ) * s_star := rfl
      have hz2 : |(1 - τ) * s_star| ≤ s_star + ε := by
        rw [abs_of_nonneg (mul_nonneg (by linarith [hτ.2]) (le_of_lt hs_star))]
        nlinarith [hτ.1, hs_star, hε]
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · intro i; fin_cases i
        · exact h1
        · change |(1 : ℝ)| ≤ 1; norm_num
        · change |(1 - τ) * s_star| ≤ 1; linarith [hsε_le]
      · rw [hz0, hz1]
        exact ⟨⟨h1, by norm_num⟩, h2, by linarith [hρ₀.1]⟩
      · rwa [hz2_eq]
      · rw [hz0, hz1, show |(1 : ℝ)| = 1 by norm_num, max_eq_right h1]

    have hc_minus_cube : ∀ τ ∈ I, c_minus τ ∈ closedCube3 1 := by
      intro τ hτ i
      fin_cases i
      · change |(1 : ℝ)| ≤ 1; norm_num
      · change |-σ_ori| ≤ 1; rw [abs_neg, hσ_ori_abs]
      · change |(1 - τ) * z_lid0| ≤ 1
        rw [abs_mul, abs_of_nonneg (by linarith [hτ.2])]
        nlinarith [hτ.1, hz_lid0_abs, abs_nonneg z_lid0]
    have hc_plus_cube : ∀ τ ∈ I, c_plus τ ∈ closedCube3 1 := by
      intro τ hτ i
      fin_cases i
      · change |(1 : ℝ)| ≤ 1; norm_num
      · change |σ_ori| ≤ 1; rw [hσ_ori_abs]
      · change |(1 - τ) * z_lid0| ≤ 1
        rw [abs_mul, abs_of_nonneg (by linarith [hτ.2])]
        nlinarith [hτ.1, hz_lid0_abs, abs_nonneg z_lid0]

    let lidChain_L : ℝ → ℝ → R3 := fun τ u =>
      chain3 u_b0 0 2 u_t0 (z_lid_bot τ) (c_minus τ) (c_plus τ) (z_lid_top τ) u
    let lidChain_R : ℝ → ℝ → R3 := fun τ u =>
      chain3 u_t0 4 6 (u_b0 + 8) (z_lid_top τ) (c_plus τ) (c_minus τ) (z_lid_bot τ) u
    let keep2D_L : ℝ → ℝ → ℝ × ℝ := fun τ u =>
      chain3 u_t0 4 6 (u_b0 + 8) (xt τ, 1) (-1, 1) (-1, -1) (xb τ, -1) u
    let keep2D_R : ℝ → ℝ → ℝ × ℝ := fun τ u =>
      chain3 u_b0 0 2 u_t0 (xb τ, -1) (1, -1) (1, 1) (xt τ, 1) u
    let keepCurve_L : ℝ → ℝ → R3 := fun τ u =>
      let p := keep2D_L τ u
      mkCubePt p ((1 - τ) * s_star * nobsCollarCutoff σ ρ₀ p.1)
    let keepCurve_R : ℝ → ℝ → R3 := fun τ u =>
      let p := keep2D_R τ u
      mkCubePt p ((1 - τ) * s_star * nobsCollarCutoff σ ρ₀ p.1)

    have hCont_ztb : Continuous z_tilde_bot :=
      hCont_mkR3 (((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)) continuous_const
        ((continuous_const.sub continuous_id).mul continuous_const)
    have hCont_ztt : Continuous z_tilde_top :=
      hCont_mkR3 (((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)) continuous_const
        ((continuous_const.sub continuous_id).mul continuous_const)
    have hCont_z_lid_bot : ContinuousOn z_lid_bot I :=
      hCont_Φ₂₁.comp hCont_ztb.continuousOn (fun τ hτ => (hz_tilde_bot_X2 τ hτ).1)
    have hCont_z_lid_top : ContinuousOn z_lid_top I :=
      hCont_Φ₂₁.comp hCont_ztt.continuousOn (fun τ hτ => (hz_tilde_top_X2 τ hτ).1)
    have hCont_c_minus : Continuous c_minus :=
      hCont_mkR3 continuous_const continuous_const ((continuous_const.sub continuous_id).mul continuous_const)
    have hCont_c_plus : Continuous c_plus :=
      hCont_mkR3 continuous_const continuous_const ((continuous_const.sub continuous_id).mul continuous_const)

    have hCont_lidL_prod : ContinuousOn (fun p : ℝ × ℝ => lidChain_L p.1 p.2) (I ×ˢ Set.Icc u_b0 u_t0) := by
      have hzb : ContinuousOn (fun p : ℝ × ℝ => z_lid_bot p.1) (I ×ˢ Set.Icc u_b0 u_t0) :=
        hCont_z_lid_bot.comp continuousOn_fst (fun _ hp => hp.1)
      have hzt : ContinuousOn (fun p : ℝ × ℝ => z_lid_top p.1) (I ×ˢ Set.Icc u_b0 u_t0) :=
        hCont_z_lid_top.comp continuousOn_fst (fun _ hp => hp.1)
      have hcm : ContinuousOn (fun p : ℝ × ℝ => c_minus p.1) (I ×ˢ Set.Icc u_b0 u_t0) :=
        (hCont_c_minus.comp continuous_fst).continuousOn
      have hcp : ContinuousOn (fun p : ℝ × ℝ => c_plus p.1) (I ×ˢ Set.Icc u_b0 u_t0) :=
        (hCont_c_plus.comp continuous_fst).continuousOn
      exact ((hzb.add (((hRamp_cont hub0_lt0).comp continuous_snd).continuousOn.smul (hcm.sub hzb))).add
        (((hRamp_cont h0_lt2).comp continuous_snd).continuousOn.smul (hcp.sub hcm))).add
        (((hRamp_cont h2_lt_ut0).comp continuous_snd).continuousOn.smul (hzt.sub hcp))
    have hCont_lidR_prod : ContinuousOn (fun p : ℝ × ℝ => lidChain_R p.1 p.2) (I ×ˢ Set.Icc u_t0 (u_b0 + 8)) := by
      have hzb : ContinuousOn (fun p : ℝ × ℝ => z_lid_bot p.1) (I ×ˢ Set.Icc u_t0 (u_b0 + 8)) :=
        hCont_z_lid_bot.comp continuousOn_fst (fun _ hp => hp.1)
      have hzt : ContinuousOn (fun p : ℝ × ℝ => z_lid_top p.1) (I ×ˢ Set.Icc u_t0 (u_b0 + 8)) :=
        hCont_z_lid_top.comp continuousOn_fst (fun _ hp => hp.1)
      have hcm : ContinuousOn (fun p : ℝ × ℝ => c_minus p.1) (I ×ˢ Set.Icc u_t0 (u_b0 + 8)) :=
        (hCont_c_minus.comp continuous_fst).continuousOn
      have hcp : ContinuousOn (fun p : ℝ × ℝ => c_plus p.1) (I ×ˢ Set.Icc u_t0 (u_b0 + 8)) :=
        (hCont_c_plus.comp continuous_fst).continuousOn
      exact ((hzt.add (((hRamp_cont hut0_lt4).comp continuous_snd).continuousOn.smul (hcp.sub hzt))).add
        (((hRamp_cont h4_lt6).comp continuous_snd).continuousOn.smul (hcm.sub hcp))).add
        (((hRamp_cont h6_lt_ub8).comp continuous_snd).continuousOn.smul (hzb.sub hcm))
    have hCont_keepL_prod : Continuous (fun p : ℝ × ℝ => keepCurve_L p.1 p.2) := by
      have hxb_c : Continuous (fun p : ℝ × ℝ => xb p.1) :=
        ((continuous_const.sub continuous_fst).mul continuous_const).add (continuous_fst.mul continuous_const)
      have hxt_c : Continuous (fun p : ℝ × ℝ => xt p.1) :=
        ((continuous_const.sub continuous_fst).mul continuous_const).add (continuous_fst.mul continuous_const)
      have hp2d : Continuous (fun p : ℝ × ℝ => keep2D_L p.1 p.2) := by
        have hP0 : Continuous (fun p : ℝ × ℝ => (xt p.1, (1 : ℝ))) := hxt_c.prodMk continuous_const
        have hP1 : Continuous (fun _ : ℝ × ℝ => ((-1 : ℝ), (1 : ℝ))) := continuous_const
        have hP2 : Continuous (fun _ : ℝ × ℝ => ((-1 : ℝ), (-1 : ℝ))) := continuous_const
        have hP3 : Continuous (fun p : ℝ × ℝ => (xb p.1, (-1 : ℝ))) := hxb_c.prodMk continuous_const
        exact ((hP0.add (((hRamp_cont hut0_lt4).comp continuous_snd).smul (hP1.sub hP0))).add
          (((hRamp_cont h4_lt6).comp continuous_snd).smul (hP2.sub hP1))).add
          (((hRamp_cont h6_lt_ub8).comp continuous_snd).smul (hP3.sub hP2))
      exact hCont_mkR3 (continuous_fst.comp hp2d) (continuous_snd.comp hp2d)
        (((continuous_const.sub continuous_fst).mul continuous_const).mul
          (hCutoff_cont.comp (continuous_fst.comp hp2d)))
    have hCont_keepR_prod : Continuous (fun p : ℝ × ℝ => keepCurve_R p.1 p.2) := by
      have hxb_c : Continuous (fun p : ℝ × ℝ => xb p.1) :=
        ((continuous_const.sub continuous_fst).mul continuous_const).add (continuous_fst.mul continuous_const)
      have hxt_c : Continuous (fun p : ℝ × ℝ => xt p.1) :=
        ((continuous_const.sub continuous_fst).mul continuous_const).add (continuous_fst.mul continuous_const)
      have hp2d : Continuous (fun p : ℝ × ℝ => keep2D_R p.1 p.2) := by
        have hP0 : Continuous (fun p : ℝ × ℝ => (xb p.1, (-1 : ℝ))) := hxb_c.prodMk continuous_const
        have hP1 : Continuous (fun _ : ℝ × ℝ => ((1 : ℝ), (-1 : ℝ))) := continuous_const
        have hP2 : Continuous (fun _ : ℝ × ℝ => ((1 : ℝ), (1 : ℝ))) := continuous_const
        have hP3 : Continuous (fun p : ℝ × ℝ => (xt p.1, (1 : ℝ))) := hxt_c.prodMk continuous_const
        exact ((hP0.add (((hRamp_cont hub0_lt0).comp continuous_snd).smul (hP1.sub hP0))).add
          (((hRamp_cont h0_lt2).comp continuous_snd).smul (hP2.sub hP1))).add
          (((hRamp_cont h2_lt_ut0).comp continuous_snd).smul (hP3.sub hP2))
      exact hCont_mkR3 (continuous_fst.comp hp2d) (continuous_snd.comp hp2d)
        (((continuous_const.sub continuous_fst).mul continuous_const).mul
          (hCutoff_cont.comp (continuous_fst.comp hp2d)))

    have hLidL_Blat : ∀ τ ∈ I, ∀ u ∈ Set.Icc u_b0 u_t0, lidChain_L τ u ∈ B_lat := by
      intro τ hτ u hu
      have hzb_in := hz_tilde_bot_X2 τ hτ
      have hzt_in := hz_tilde_top_X2 τ hτ
      have hzb_c : z_lid_bot τ ∈ closedCube3 1 := (hΦ₂₁_lat _ hzb_in.1 hzb_in.2).1
      have hzt_c : z_lid_top τ ∈ closedCube3 1 := (hΦ₂₁_lat _ hzt_in.1 hzt_in.2).1
      have hzb_y : (z_lid_bot τ) 1 = -σ_ori := (hΦ₂₁_y _ hzb_in.1).1.mpr rfl
      have hzt_y : (z_lid_top τ) 1 = σ_ori := (hΦ₂₁_y _ hzt_in.1).2.mpr rfl
      exact hChain3_Blat hub0_lt0 h0_lt2 h2_lt_ut0 hu.1 hu.2 hzb_c (hc_minus_cube τ hτ)
        (hc_plus_cube τ hτ) hzt_c
        (Or.inr ⟨hzb_y, by rw [hzb_y, abs_neg, hσ_ori_abs]⟩)
        (Or.inl ⟨rfl, by change |(1 : ℝ)| = 1; norm_num⟩)
        (Or.inr ⟨hzt_y.symm, by change |σ_ori| = 1; exact hσ_ori_abs⟩)
    have hLidR_Blat : ∀ τ ∈ I, ∀ u ∈ Set.Icc u_t0 (u_b0 + 8), lidChain_R τ u ∈ B_lat := by
      intro τ hτ u hu
      have hzb_in := hz_tilde_bot_X2 τ hτ
      have hzt_in := hz_tilde_top_X2 τ hτ
      have hzb_c : z_lid_bot τ ∈ closedCube3 1 := (hΦ₂₁_lat _ hzb_in.1 hzb_in.2).1
      have hzt_c : z_lid_top τ ∈ closedCube3 1 := (hΦ₂₁_lat _ hzt_in.1 hzt_in.2).1
      have hzb_y : (z_lid_bot τ) 1 = -σ_ori := (hΦ₂₁_y _ hzb_in.1).1.mpr rfl
      have hzt_y : (z_lid_top τ) 1 = σ_ori := (hΦ₂₁_y _ hzt_in.1).2.mpr rfl
      exact hChain3_Blat hut0_lt4 h4_lt6 h6_lt_ub8 hu.1 hu.2 hzt_c (hc_plus_cube τ hτ)
        (hc_minus_cube τ hτ) hzb_c
        (Or.inr ⟨hzt_y, by rw [hzt_y, hσ_ori_abs]⟩)
        (Or.inl ⟨rfl, by change |(1 : ℝ)| = 1; norm_num⟩)
        (Or.inr ⟨hzb_y.symm, by change |-σ_ori| = 1; rw [abs_neg, hσ_ori_abs]⟩)

    have hKeep2D_Blat_aux : ∀ (p : ℝ × ℝ) (τ : ℝ),
        |p.1| ≤ 1 → |p.2| ≤ 1 → max (|p.1|) (|p.2|) = 1 → τ ∈ I →
        mkCubePt p ((1 - τ) * s_star * nobsCollarCutoff σ ρ₀ p.1) ∈ B_lat := by
      intro p τ hp1 hp2 hmax hτ
      have hc := hCutoff_bounds p.1
      have hz : |(1 - τ) * s_star * nobsCollarCutoff σ ρ₀ p.1| ≤ 1 := by
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by linarith [hτ.2]) (le_of_lt hs_star)) hc.1)]
        have hle : (1 - τ) * s_star * nobsCollarCutoff σ ρ₀ p.1 ≤ s_star := by
          calc (1 - τ) * s_star * nobsCollarCutoff σ ρ₀ p.1
              ≤ 1 * s_star * 1 := mul_le_mul (mul_le_mul_of_nonneg_right (by linarith [hτ.1]) (le_of_lt hs_star))
                hc.2 hc.1 (by linarith)
            _ = s_star := by ring
        linarith [hsε_le, hε]
      refine ⟨?_, hmax⟩
      intro i; fin_cases i
      · exact hp1
      · exact hp2
      · exact hz

    have hKeepL_Blat : ∀ τ ∈ I, ∀ u ∈ Set.Icc u_t0 (u_b0 + 8), keepCurve_L τ u ∈ B_lat := by
      intro τ hτ u hu
      have hxt1 := (hxt_col τ hτ).1
      have hxb1 := (hxb_col τ hτ).1
      rcases le_total u 4 with hu4 | hu4
      · have hp : keep2D_L τ u = (1 - (u - u_t0) / (4 - u_t0)) • (xt τ, (1 : ℝ)) +
            ((u - u_t0) / (4 - u_t0)) • ((-1 : ℝ), (1 : ℝ)) :=
          hChain3_seg1 _ _ _ _ hut0_lt4 h4_lt6 h6_lt_ub8 hu.1 hu4
        set w := (u - u_t0) / (4 - u_t0)
        have hw : w ∈ I := ⟨div_nonneg (by linarith [hu.1]) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
        have hp1 : |(keep2D_L τ u).1| ≤ 1 := by
          rw [hp]; change |(1 - w) * xt τ + w * (-1)| ≤ 1
          calc |(1 - w) * xt τ + w * (-1)|
              ≤ |(1 - w) * xt τ| + |w * (-1)| := abs_add_le _ _
            _ = (1 - w) * |xt τ| + w := by rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hw.2]), abs_of_nonneg hw.1]; norm_num
            _ ≤ (1 - w) * 1 + w := add_le_add (mul_le_mul_of_nonneg_left hxt1 (by linarith [hw.2])) le_rfl
            _ = 1 := by ring
        have hp2 : (keep2D_L τ u).2 = 1 := by rw [hp]; change (1 - w) * 1 + w * 1 = 1; ring
        exact hKeep2D_Blat_aux _ τ hp1 (by rw [hp2]; norm_num)
          (by rw [hp2, show |(1 : ℝ)| = 1 by norm_num, max_eq_right hp1]) hτ
      · rcases le_total u 6 with hu6 | hu6
        · have hp : keep2D_L τ u = (1 - (u - 4) / (6 - 4)) • ((-1 : ℝ), (1 : ℝ)) +
              ((u - 4) / (6 - 4)) • ((-1 : ℝ), (-1 : ℝ)) :=
            hChain3_seg2 _ _ _ _ hut0_lt4 h4_lt6 h6_lt_ub8 hu4 hu6
          set w := (u - 4) / (6 - 4)
          have hw : w ∈ I := ⟨div_nonneg (by linarith) (by norm_num), (div_le_one (by norm_num)).mpr (by linarith)⟩
          have hp1 : (keep2D_L τ u).1 = -1 := by rw [hp]; change (1 - w) * (-1) + w * (-1) = -1; ring
          have hp2 : |(keep2D_L τ u).2| ≤ 1 := by
            rw [hp]; change |(1 - w) * 1 + w * (-1)| ≤ 1
            rw [abs_le]; constructor <;> linarith [hw.1, hw.2]
          exact hKeep2D_Blat_aux _ τ (by rw [hp1]; norm_num) hp2
            (by rw [hp1, show |(-1 : ℝ)| = 1 by norm_num, max_eq_left hp2]) hτ
        · have hp : keep2D_L τ u = (1 - (u - 6) / (u_b0 + 8 - 6)) • ((-1 : ℝ), (-1 : ℝ)) +
              ((u - 6) / (u_b0 + 8 - 6)) • (xb τ, (-1 : ℝ)) :=
            hChain3_seg3 _ _ _ _ hut0_lt4 h4_lt6 h6_lt_ub8 hu6 hu.2
          set w := (u - 6) / (u_b0 + 8 - 6)
          have hw : w ∈ I := ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith [hu.2])⟩
          have hp1 : |(keep2D_L τ u).1| ≤ 1 := by
            rw [hp]; change |(1 - w) * (-1) + w * xb τ| ≤ 1
            calc |(1 - w) * (-1) + w * xb τ|
                ≤ |(1 - w) * (-1)| + |w * xb τ| := abs_add_le _ _
              _ = (1 - w) + w * |xb τ| := by rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hw.2]), abs_of_nonneg hw.1]; norm_num
              _ ≤ (1 - w) + w * 1 := add_le_add le_rfl (mul_le_mul_of_nonneg_left hxb1 hw.1)
              _ = 1 := by ring
          have hp2 : (keep2D_L τ u).2 = -1 := by rw [hp]; change (1 - w) * (-1) + w * (-1) = -1; ring
          exact hKeep2D_Blat_aux _ τ hp1 (by rw [hp2]; norm_num)
            (by rw [hp2, show |(-1 : ℝ)| = 1 by norm_num, max_eq_right hp1]) hτ

    have hKeepR_Blat : ∀ τ ∈ I, ∀ u ∈ Set.Icc u_b0 u_t0, keepCurve_R τ u ∈ B_lat := by
      intro τ hτ u hu
      have hxt1 := (hxt_col τ hτ).1
      have hxb1 := (hxb_col τ hτ).1
      rcases le_total u 0 with hu0 | hu0
      · have hp : keep2D_R τ u = (1 - (u - u_b0) / (0 - u_b0)) • (xb τ, (-1 : ℝ)) +
            ((u - u_b0) / (0 - u_b0)) • ((1 : ℝ), (-1 : ℝ)) :=
          hChain3_seg1 _ _ _ _ hub0_lt0 h0_lt2 h2_lt_ut0 hu.1 hu0
        set w := (u - u_b0) / (0 - u_b0)
        have hw : w ∈ I := ⟨div_nonneg (by linarith [hu.1]) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
        have hp1 : |(keep2D_R τ u).1| ≤ 1 := by
          rw [hp]; change |(1 - w) * xb τ + w * 1| ≤ 1
          calc |(1 - w) * xb τ + w * 1|
              ≤ |(1 - w) * xb τ| + |w * 1| := abs_add_le _ _
            _ = (1 - w) * |xb τ| + w := by rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hw.2]), abs_of_nonneg hw.1]; norm_num
            _ ≤ (1 - w) * 1 + w := add_le_add (mul_le_mul_of_nonneg_left hxb1 (by linarith [hw.2])) le_rfl
            _ = 1 := by ring
        have hp2 : (keep2D_R τ u).2 = -1 := by rw [hp]; change (1 - w) * (-1) + w * (-1) = -1; ring
        exact hKeep2D_Blat_aux _ τ hp1 (by rw [hp2]; norm_num)
          (by rw [hp2, show |(-1 : ℝ)| = 1 by norm_num, max_eq_right hp1]) hτ
      · rcases le_total u 2 with hu2 | hu2
        · have hp : keep2D_R τ u = (1 - (u - 0) / (2 - 0)) • ((1 : ℝ), (-1 : ℝ)) +
              ((u - 0) / (2 - 0)) • ((1 : ℝ), (1 : ℝ)) :=
            hChain3_seg2 _ _ _ _ hub0_lt0 h0_lt2 h2_lt_ut0 hu0 hu2
          set w := (u - 0) / (2 - 0)
          have hw : w ∈ I := ⟨div_nonneg (by linarith) (by norm_num), (div_le_one (by norm_num)).mpr (by linarith)⟩
          have hp1 : (keep2D_R τ u).1 = 1 := by rw [hp]; change (1 - w) * 1 + w * 1 = 1; ring
          have hp2 : |(keep2D_R τ u).2| ≤ 1 := by
            rw [hp]; change |(1 - w) * (-1) + w * 1| ≤ 1
            rw [abs_le]; constructor <;> linarith [hw.1, hw.2]
          exact hKeep2D_Blat_aux _ τ (by rw [hp1]; norm_num) hp2
            (by rw [hp1, show |(1 : ℝ)| = 1 by norm_num, max_eq_left hp2]) hτ
        · have hp : keep2D_R τ u = (1 - (u - 2) / (u_t0 - 2)) • ((1 : ℝ), (1 : ℝ)) +
              ((u - 2) / (u_t0 - 2)) • (xt τ, (1 : ℝ)) :=
            hChain3_seg3 _ _ _ _ hub0_lt0 h0_lt2 h2_lt_ut0 hu2 hu.2
          set w := (u - 2) / (u_t0 - 2)
          have hw : w ∈ I := ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith [hu.2])⟩
          have hp1 : |(keep2D_R τ u).1| ≤ 1 := by
            rw [hp]; change |(1 - w) * 1 + w * xt τ| ≤ 1
            calc |(1 - w) * 1 + w * xt τ|
                ≤ |(1 - w) * 1| + |w * xt τ| := abs_add_le _ _
              _ = (1 - w) + w * |xt τ| := by rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hw.2]), abs_of_nonneg hw.1]; norm_num
              _ ≤ (1 - w) + w * 1 := add_le_add le_rfl (mul_le_mul_of_nonneg_left hxt1 hw.1)
              _ = 1 := by ring
          have hp2 : (keep2D_R τ u).2 = 1 := by rw [hp]; change (1 - w) * 1 + w * 1 = 1; ring
          exact hKeep2D_Blat_aux _ τ hp1 (by rw [hp2]; norm_num)
            (by rw [hp2, show |(1 : ℝ)| = 1 by norm_num, max_eq_right hp1]) hτ

    have hSeam_top_eq : ∀ τ ∈ I,
        G_lat (lidChain_L τ u_t0) = G_lat (keepCurve_L τ u_t0) ∧
        G_lat (keepCurve_R τ u_t0) = G_lat (lidChain_R τ u_t0) := by
      intro τ hτ
      have hlidL : lidChain_L τ u_t0 = z_lid_top τ := by
        dsimp only [lidChain_L]
        rw [hChain3_seg3 _ _ _ _ hub0_lt0 h0_lt2 h2_lt_ut0 (le_of_lt h2_lt_ut0) le_rfl,
            div_self (by linarith), sub_self, zero_smul, one_smul, zero_add]
      have hlidR : lidChain_R τ u_t0 = z_lid_top τ := by
        dsimp only [lidChain_R]
        rw [hChain3_seg1 _ _ _ _ hut0_lt4 h4_lt6 h6_lt_ub8 le_rfl (le_of_lt hut0_lt4),
            sub_self, zero_div, sub_zero, one_smul, zero_smul, add_zero]
      have hkp2L : keep2D_L τ u_t0 = (xt τ, 1) := by
        dsimp only [keep2D_L]
        rw [hChain3_seg1 _ _ _ _ hut0_lt4 h4_lt6 h6_lt_ub8 le_rfl (le_of_lt hut0_lt4),
            sub_self, zero_div, sub_zero, one_smul, zero_smul, add_zero]
      have hkp2R : keep2D_R τ u_t0 = (xt τ, 1) := by
        dsimp only [keep2D_R]
        rw [hChain3_seg3 _ _ _ _ hub0_lt0 h0_lt2 h2_lt_ut0 (le_of_lt h2_lt_ut0) le_rfl,
            div_self (by linarith), sub_self, zero_smul, one_smul, zero_add]
      have hcut_xt : nobsCollarCutoff σ ρ₀ (xt τ) = 1 :=
        hCutoff_one (xt τ) (by linarith [(hxt_col τ hτ).2.2, hρ₀.1])
      have hkpL : keepCurve_L τ u_t0 = z_tilde_top τ := by
        dsimp only [keepCurve_L]; rw [hkp2L, hcut_xt, mul_one]
      have hkpR : keepCurve_R τ u_t0 = z_tilde_top τ := by
        dsimp only [keepCurve_R]; rw [hkp2R, hcut_xt, mul_one]
      have hGeq : G_lat (z_lid_top τ) = G_lat (z_tilde_top τ) :=
        (hΦ₂₁_lat _ (hz_tilde_top_X2 τ hτ).1 (hz_tilde_top_X2 τ hτ).2).2
      rw [hlidL, hlidR, hkpL, hkpR]
      exact ⟨hGeq, hGeq.symm⟩

    have hSeam_bot_eq : ∀ τ ∈ I,
        G_lat (lidChain_L τ u_b0) = G_lat (keepCurve_L τ (u_b0 + 8)) ∧
        G_lat (keepCurve_R τ u_b0) = G_lat (lidChain_R τ (u_b0 + 8)) := by
      intro τ hτ
      have hlidL : lidChain_L τ u_b0 = z_lid_bot τ := by
        dsimp only [lidChain_L]
        rw [hChain3_seg1 _ _ _ _ hub0_lt0 h0_lt2 h2_lt_ut0 le_rfl (le_of_lt hub0_lt0),
            sub_self, zero_div, sub_zero, one_smul, zero_smul, add_zero]
      have hlidR : lidChain_R τ (u_b0 + 8) = z_lid_bot τ := by
        dsimp only [lidChain_R]
        rw [hChain3_seg3 _ _ _ _ hut0_lt4 h4_lt6 h6_lt_ub8 (le_of_lt h6_lt_ub8) le_rfl,
            div_self (by linarith), sub_self, zero_smul, one_smul, zero_add]
      have hkp2L : keep2D_L τ (u_b0 + 8) = (xb τ, -1) := by
        dsimp only [keep2D_L]
        rw [hChain3_seg3 _ _ _ _ hut0_lt4 h4_lt6 h6_lt_ub8 (le_of_lt h6_lt_ub8) le_rfl,
            div_self (by linarith), sub_self, zero_smul, one_smul, zero_add]
      have hkp2R : keep2D_R τ u_b0 = (xb τ, -1) := by
        dsimp only [keep2D_R]
        rw [hChain3_seg1 _ _ _ _ hub0_lt0 h0_lt2 h2_lt_ut0 le_rfl (le_of_lt hub0_lt0),
            sub_self, zero_div, sub_zero, one_smul, zero_smul, add_zero]
      have hcut_xb : nobsCollarCutoff σ ρ₀ (xb τ) = 1 :=
        hCutoff_one (xb τ) (by linarith [(hxb_col τ hτ).2.2, hρ₀.1])
      have hkpL : keepCurve_L τ (u_b0 + 8) = z_tilde_bot τ := by
        dsimp only [keepCurve_L]; rw [hkp2L, hcut_xb, mul_one]
      have hkpR : keepCurve_R τ u_b0 = z_tilde_bot τ := by
        dsimp only [keepCurve_R]; rw [hkp2R, hcut_xb, mul_one]
      have hGeq : G_lat (z_lid_bot τ) = G_lat (z_tilde_bot τ) :=
        (hΦ₂₁_lat _ (hz_tilde_bot_X2 τ hτ).1 (hz_tilde_bot_X2 τ hτ).2).2
      rw [hlidL, hlidR, hkpL, hkpR]
      exact ⟨hGeq, hGeq.symm⟩

    let K₁_fund : ℝ × ℝ → α := fun p =>
      if p.2 ≤ u_t0 then
        (if σ_side_sel then G_lat (keepCurve_R p.1 p.2) else G_lat (lidChain_L p.1 p.2))
      else
        (if σ_side_sel then G_lat (lidChain_R p.1 p.2) else G_lat (keepCurve_L p.1 p.2))

    have hCont_K₁fund : ContinuousOn K₁_fund (I ×ˢ Set.Icc u_b0 (u_b0 + 8)) := by
      let D₁ : Set (ℝ × ℝ) := I ×ˢ Set.Icc u_b0 u_t0
      let D₂ : Set (ℝ × ℝ) := I ×ˢ Set.Icc u_t0 (u_b0 + 8)
      have hU : I ×ˢ Set.Icc u_b0 (u_b0 + 8) = D₁ ∪ D₂ := by
        ext ⟨τ, u⟩
        simp only [D₁, D₂, Set.mem_prod, Set.mem_Icc, Set.mem_union]
        exact ⟨fun ⟨hτ, hu0, hu1⟩ => (le_total u u_t0).imp (fun h => ⟨hτ, hu0, h⟩) (fun h => ⟨hτ, h, hu1⟩),
               fun h => h.elim (fun ⟨hτ, hu0, hu1⟩ => ⟨hτ, hu0, by linarith⟩)
                               (fun ⟨hτ, hu0, hu1⟩ => ⟨hτ, by linarith, hu1⟩)⟩
      have hCD1 : ContinuousOn K₁_fund D₁ := by
        cases σ_side_sel
        · exact (hCont_G.comp hCont_lidL_prod (fun p hp => hLidL_Blat p.1 hp.1 p.2 hp.2)).congr
            (fun p hp => by dsimp only [K₁_fund]; rw [if_pos hp.2.2]; rfl)
        · exact (hCont_G.comp hCont_keepR_prod.continuousOn (fun p hp => hKeepR_Blat p.1 hp.1 p.2 hp.2)).congr
            (fun p hp => by dsimp only [K₁_fund]; rw [if_pos hp.2.2]; rfl)
      have hCD2 : ContinuousOn K₁_fund D₂ := by
        cases σ_side_sel
        · refine (hCont_G.comp hCont_keepL_prod.continuousOn (fun p hp => hKeepL_Blat p.1 hp.1 p.2 hp.2)).congr
            (fun p hp => ?_)
          dsimp only [K₁_fund, Function.comp_apply]
          simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hle : p.2 ≤ u_t0
          · rw [if_pos hle]
            have hu : p.2 = u_t0 := le_antisymm hle hp.2.1
            rw [hu]; exact (hSeam_top_eq p.1 hp.1).1
          · rw [if_neg hle]
        · refine (hCont_G.comp hCont_lidR_prod (fun p hp => hLidR_Blat p.1 hp.1 p.2 hp.2)).congr
            (fun p hp => ?_)
          dsimp only [K₁_fund, Function.comp_apply]
          simp only [↓reduceIte]
          by_cases hle : p.2 ≤ u_t0
          · rw [if_pos hle]
            have hu : p.2 = u_t0 := le_antisymm hle hp.2.1
            rw [hu]; exact (hSeam_top_eq p.1 hp.1).2
          · rw [if_neg hle]
      rw [hU]
      exact hCD1.union_of_isClosed hCD2 (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc)

    have hMaps_K₁fund : ∀ τ ∈ I, ∀ u ∈ Set.Icc u_b0 (u_b0 + 8), K₁_fund (τ, u) ∈ Y := by
      intro τ hτ u hu
      dsimp only [K₁_fund]
      by_cases hle : u ≤ u_t0
      · rw [if_pos hle]
        cases σ_side_sel
        · exact hMaps_G (hLidL_Blat τ hτ u ⟨hu.1, hle⟩)
        · exact hMaps_G (hKeepR_Blat τ hτ u ⟨hu.1, hle⟩)
      · rw [if_neg hle]
        cases σ_side_sel
        · exact hMaps_G (hKeepL_Blat τ hτ u ⟨by linarith, hu.2⟩)
        · exact hMaps_G (hLidR_Blat τ hτ u ⟨by linarith, hu.2⟩)

    have hPer_K₁fund : ∀ τ ∈ I, K₁_fund (τ, u_b0) = K₁_fund (τ, u_b0 + 8) := by
      intro τ hτ
      dsimp only [K₁_fund]
      rw [if_pos (by linarith : u_b0 ≤ u_t0), if_neg (by linarith : ¬ (u_b0 + 8 ≤ u_t0))]
      cases σ_side_sel
      · exact (hSeam_bot_eq τ hτ).1
      · exact (hSeam_bot_eq τ hτ).2

    let K₁_two : ℝ × ℝ → α := fun p =>
      if p.2 ≤ u_b0 + 8 then K₁_fund p else K₁_fund (p.1, p.2 - 8)
    have hCont_K₁two : ContinuousOn K₁_two (I ×ˢ Set.Icc u_b0 (u_b0 + 16)) := by
      let P₁ : Set (ℝ × ℝ) := I ×ˢ Set.Icc u_b0 (u_b0 + 8)
      let P₂ : Set (ℝ × ℝ) := I ×ˢ Set.Icc (u_b0 + 8) (u_b0 + 16)
      have hU : I ×ˢ Set.Icc u_b0 (u_b0 + 16) = P₁ ∪ P₂ := by
        ext ⟨τ, u⟩
        simp only [P₁, P₂, Set.mem_prod, Set.mem_Icc, Set.mem_union]
        exact ⟨fun ⟨hτ, hu0, hu1⟩ => (le_total u (u_b0 + 8)).imp (fun h => ⟨hτ, hu0, h⟩) (fun h => ⟨hτ, h, hu1⟩),
               fun h => h.elim (fun ⟨hτ, hu0, hu1⟩ => ⟨hτ, hu0, by linarith⟩)
                               (fun ⟨hτ, hu0, hu1⟩ => ⟨hτ, by linarith, hu1⟩)⟩
      have hCP1 : ContinuousOn K₁_two P₁ :=
        hCont_K₁fund.congr (fun p hp => if_pos hp.2.2)
      have hf_sub8 : Continuous (fun p : ℝ × ℝ => (p.1, p.2 - 8)) :=
        continuous_fst.prodMk (continuous_snd.sub continuous_const)
      have hCP2 : ContinuousOn K₁_two P₂ := by
        refine (hCont_K₁fund.comp hf_sub8.continuousOn
          (fun p hp => ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩)).congr (fun p hp => ?_)
        rcases p with ⟨τ_p, u_p⟩
        dsimp only [K₁_two, hf_sub8, Function.comp_apply]
        split_ifs with hle
        · have hu : u_p = u_b0 + 8 := le_antisymm hle hp.2.1
          rw [hu, show u_b0 + 8 - 8 = u_b0 by ring]
          exact (hPer_K₁fund τ_p hp.1).symm
        · rfl
      rw [hU]
      exact hCP1.union_of_isClosed hCP2 (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc)

    have hMaps_K₁two : ∀ τ ∈ I, ∀ u ∈ Set.Icc u_b0 (u_b0 + 16), K₁_two (τ, u) ∈ Y := by
      intro τ hτ u hu
      dsimp only [K₁_two]
      split_ifs with hle
      · exact hMaps_K₁fund τ hτ u ⟨hu.1, hle⟩
      · exact hMaps_K₁fund τ hτ (u - 8) ⟨by linarith, by linarith [hu.2]⟩

    have hPer_K₁two : ∀ τ ∈ I, ∀ u ∈ Set.Icc u_b0 (u_b0 + 8), K₁_two (τ, u + 8) = K₁_two (τ, u) := by
      intro τ hτ u hu
      dsimp only [K₁_two]
      rw [if_pos hu.2]
      split_ifs with hle
      · have hu_eq : u = u_b0 := by linarith [hu.1]
        rw [hu_eq, (hPer_K₁fund τ hτ).symm]
      · rw [add_sub_cancel_right]

    have hSqPer : ∀ x : ℝ, sqPerimParam 1 (x + 8) = sqPerimParam 1 x := by
      intro x
      unfold sqPerimParam
      have hr : ¬ ((1 : ℝ) ≤ 0) := by norm_num
      simp only [hr, ↓reduceIte, mul_one]
      have hdiv : (x + 8) / 8 = x / 8 + 1 := by ring
      have hfl : Int.floor ((x + 8) / 8) = Int.floor (x / 8) + 1 := by rw [hdiv, Int.floor_add_one]
      have hu : x + 8 - 8 * (Int.floor ((x + 8) / 8) : ℝ) = x - 8 * (Int.floor (x / 8) : ℝ) := by
        rw [hfl]; push_cast; ring
      simp only [hu]
    have hSq_0_2 : ∀ x ∈ Set.Icc (0 : ℝ) 2, sqPerimParam 1 x = (1, x - 1) := by
      intro x hx
      unfold sqPerimParam
      have hr : ¬ ((1 : ℝ) ≤ 0) := by norm_num
      have hfl : Int.floor (x / 8) = 0 := Int.floor_eq_iff.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      simp only [hr, ↓reduceIte, mul_one, hfl, Int.cast_zero, mul_zero, sub_zero]
      split_ifs with h2 h4 h6
      · ext <;> dsimp <;> ring
      · have hx2 : x = 2 := by linarith [hx.2]
        rw [hx2]; norm_num
      · exfalso; linarith [hx.2]
      · exfalso; linarith [hx.2]
    have hSq_2_4 : ∀ x ∈ Set.Icc (2 : ℝ) 4, sqPerimParam 1 x = (3 - x, 1) := by
      intro x hx
      unfold sqPerimParam
      have hr : ¬ ((1 : ℝ) ≤ 0) := by norm_num
      have hfl : Int.floor (x / 8) = 0 := Int.floor_eq_iff.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      simp only [hr, ↓reduceIte, mul_one, hfl, Int.cast_zero, mul_zero, sub_zero]
      split_ifs with h2 h4 h6
      · exfalso; linarith [hx.1]
      · rfl
      · have hx4 : x = 4 := by linarith [hx.2]
        rw [hx4]; norm_num
      · exfalso; linarith [hx.2]
    have hSq_4_6 : ∀ x ∈ Set.Icc (4 : ℝ) 6, sqPerimParam 1 x = (-1, 5 - x) := by
      intro x hx
      unfold sqPerimParam
      have hr : ¬ ((1 : ℝ) ≤ 0) := by norm_num
      have hfl : Int.floor (x / 8) = 0 := Int.floor_eq_iff.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      simp only [hr, ↓reduceIte, mul_one, hfl, Int.cast_zero, mul_zero, sub_zero]
      split_ifs with h2 h4 h6
      · exfalso; linarith [hx.1]
      · exfalso; linarith [hx.1]
      · rfl
      · have hx6 : x = 6 := by linarith [hx.2]
        rw [hx6]; norm_num
    have hSq_6_8 : ∀ x ∈ Set.Icc (6 : ℝ) 8, sqPerimParam 1 x = (x - 7, -1) := by
      intro x hx
      rcases lt_or_eq_of_le hx.2 with hlt | rfl
      · unfold sqPerimParam
        have hr : ¬ ((1 : ℝ) ≤ 0) := by norm_num
        have hfl : Int.floor (x / 8) = 0 := Int.floor_eq_iff.mpr ⟨by linarith [hx.1], by linarith⟩
        simp only [hr, ↓reduceIte, mul_one, hfl, Int.cast_zero, mul_zero, sub_zero]
        rw [if_neg (by linarith [hx.1]), if_neg (by linarith [hx.1]), if_neg (by linarith [hx.1])]
        ext <;> dsimp <;> ring
      · rw [show (8 : ℝ) = 0 + 8 by ring, hSqPer 0, hSq_0_2 0 ⟨le_rfl, by norm_num⟩]
        norm_num
    have hSq_8_10 : ∀ x ∈ Set.Icc (8 : ℝ) 10, sqPerimParam 1 x = (1, x - 9) := by
      intro x hx
      rw [show x = (x - 8) + 8 by ring, hSqPer (x - 8), hSq_0_2 (x - 8) ⟨by linarith [hx.1], by linarith [hx.2]⟩]
      ext <;> dsimp <;> ring
    have hSq_10_12 : ∀ x ∈ Set.Icc (10 : ℝ) 12, sqPerimParam 1 x = (11 - x, 1) := by
      intro x hx
      rw [show x = (x - 8) + 8 by ring, hSqPer (x - 8), hSq_2_4 (x - 8) ⟨by linarith [hx.1], by linarith [hx.2]⟩]
      ext <;> dsimp <;> ring

    have hK₁_tau0 : ∀ t ∈ I, K₁_two (0, 8 * t) = γ_cand t := by
      intro t ht
      set u := 8 * t
      have hu_bounds : 0 ≤ u ∧ u ≤ 8 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hxb0 : xb 0 = x_bot := by dsimp [xb]; ring
      have hxt0 : xt 0 = x_top := by dsimp [xt]; ring
      have hzb0 : z_lid_bot 0 = Φ₂₁ (mkCubePt (x_bot, -1) s_star) := by
        dsimp [z_lid_bot, z_tilde_bot]; rw [hxb0, sub_zero, one_mul]
      have hzt0 : z_lid_top 0 = Φ₂₁ (mkCubePt (x_top, 1) s_star) := by
        dsimp [z_lid_top, z_tilde_top]; rw [hxt0, sub_zero, one_mul]
      have hcm0 : c_minus 0 = mkCubePt (1, -σ_ori) z_lid0 := by dsimp [c_minus]; rw [sub_zero, one_mul]
      have hcp0 : c_plus 0 = mkCubePt (1, σ_ori) z_lid0 := by dsimp [c_plus]; rw [sub_zero, one_mul]
      have hShear_p0 : ∀ p : ℝ × ℝ,
          nobsCollarShear3 σ ρ₀ s_star ε (mkCubePt p 0) = mkCubePt p (s_star * nobsCollarCutoff σ ρ₀ p.1) := by
        intro p
        ext i
        fin_cases i <;> simp [nobsCollarShear3, mkCubePt, BraidClosure.mkR3]
      rcases le_total u u_t0 with hu_ut0 | hu_ut0
      · have hu_ub8 : u ≤ u_b0 + 8 := by linarith
        dsimp only [K₁_two, K₁_fund]
        rw [if_pos hu_ub8, if_pos hu_ut0]
        rcases le_total u 2 with hu2 | hu2
        · have hsq : sqPerimParam 1 u = (1, u - 1) := hSq_0_2 u ⟨hu_bounds.1, hu2⟩
          have hy_abs : |u - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hu_bounds.1], by linarith⟩
          set α_t := (u - 0) / (2 - 0)
          have hα : α_t ∈ I := ⟨div_nonneg (by linarith [hu_bounds.1]) (by norm_num), (div_le_one (by norm_num)).mpr (by linarith)⟩
          cases σ_side_sel
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hmem : mkCubePt (1, u - 1) 0 ∈ D_lid := by
              simpa [σ, nobsSideSign] using ((hLid_perim (0, u - 1)).2.2 hy_abs).1
            rw [(hγ_cand t).1 (by rwa [hsq]), hsq]
            have hpsi := hPsi_segs α_t hα
            simp only [Bool.false_eq_true, ↓reduceIte] at hpsi
            have hlid : lidChain_L 0 u = Ψ_cap (mkCubePt (1, u - 1) 0) := by
              dsimp only [lidChain_L]
              rw [hChain3_seg2 _ _ _ _ hub0_lt0 h0_lt2 h2_lt_ut0 hu_bounds.1 hu2, hcm0, hcp0, ← hpsi.2.1]
              congr 2; ext <;> dsimp [α_t] <;> ring
            rw [hlid]
          · simp only [↓reduceIte]
            have hnmem : mkCubePt (1, u - 1) 0 ∉ D_lid := by
              simpa [σ, nobsSideSign] using ((hLid_perim (0, u - 1)).2.2 hy_abs).2
            rw [(hγ_cand t).2 (by rwa [hsq]), hsq, hShear_p0]
            have hkp : keep2D_R 0 u = (1, u - 1) := by
              dsimp only [keep2D_R]
              rw [hChain3_seg2 _ _ _ _ hub0_lt0 h0_lt2 h2_lt_ut0 hu_bounds.1 hu2]
              ext <;> dsimp <;> ring
            dsimp only [keepCurve_R]; rw [hkp, sub_zero, one_mul]
        · have hsq : sqPerimParam 1 u = (3 - u, 1) := hSq_2_4 u ⟨hu2, by linarith [hut0_lt4]⟩
          have hx_abs : |3 - u| ≤ 1 := abs_le.mpr ⟨by linarith [hut0_lt4], by linarith⟩
          set α_t := (u - 2) / (u_t0 - 2)
          have hα : α_t ∈ I := ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
          have hx_eq : (1 - α_t) * 1 + α_t * x_top = 3 - u := by
            dsimp [α_t, u_t0]
            have hne : 3 - x_top - 2 ≠ 0 := by linarith [hx_top_bounds.2]
            field_simp [hne]; ring
          cases σ_side_sel
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hmem : mkCubePt (3 - u, 1) 0 ∈ D_lid :=
              (hLid_perim (3 - u, 0)).2.1.mpr ⟨hx_abs, by change (-1 : ℝ) * (3 - u - x_top) ≤ 0; dsimp [u_t0] at hu_ut0; linarith⟩
            rw [(hγ_cand t).1 (by rwa [hsq]), hsq]
            have hpsi := hPsi_segs α_t hα
            simp only [Bool.false_eq_true, ↓reduceIte] at hpsi
            have hlid : lidChain_L 0 u = Ψ_cap (mkCubePt (3 - u, 1) 0) := by
              dsimp only [lidChain_L]
              rw [hChain3_seg3 _ _ _ _ hub0_lt0 h0_lt2 h2_lt_ut0 hu2 hu_ut0, hcp0, hzt0, ← hpsi.2.2, hx_eq]
            rw [hlid]
          · simp only [↓reduceIte]
            have hkp : keep2D_R 0 u = (3 - u, 1) := by
              dsimp only [keep2D_R]
              rw [hChain3_seg3 _ _ _ _ hub0_lt0 h0_lt2 h2_lt_ut0 hu2 hu_ut0, hxt0]
              ext
              · simpa using hx_eq
              · dsimp; ring
            rcases lt_or_eq_of_le hu_ut0 with hlt | heq
            · have hnmem : mkCubePt (3 - u, 1) 0 ∉ D_lid := by
                intro hm
                have hle := ((hLid_perim (3 - u, 0)).2.1.mp hm).2
                change (1 : ℝ) * (3 - u - x_top) ≤ 0 at hle
                dsimp [u_t0] at hlt; linarith
              rw [(hγ_cand t).2 (by rwa [hsq]), hsq, hShear_p0]
              dsimp only [keepCurve_R]; rw [hkp, sub_zero, one_mul]
            · have h3u : 3 - u = x_top := by dsimp [u_t0] at heq; linarith
              have hmem : mkCubePt (x_top, 1) 0 ∈ D_lid :=
                (hLid_perim (x_top, 0)).2.1.mpr ⟨by rw [← h3u]; exact hx_abs, by ring_nf; linarith⟩
              rw [(hγ_cand t).1 (by rwa [hsq, h3u]), hsq, h3u]
              have hpsi0 := hPsi_segs 0 ⟨le_rfl, zero_le_one⟩
              simp only [↓reduceIte, sub_zero, one_mul, zero_mul, add_zero, one_smul, zero_smul] at hpsi0
              rw [hpsi0.1]
              dsimp only [keepCurve_R]
              rw [hkp, h3u, sub_zero, one_mul, hCutoff_one x_top (by linarith [hx_top_le, hρ₀.1]), mul_one]
              exact ((hΦ₂₁_lat _ (by simpa [z_tilde_top, xt] using (hz_tilde_top_X2 0 ⟨le_rfl, zero_le_one⟩).1)
                (by simpa [z_tilde_top, xt] using (hz_tilde_top_X2 0 ⟨le_rfl, zero_le_one⟩).2)).2).symm
      · rcases le_total u (u_b0 + 8) with hu_ub8 | hu_ub8
        · dsimp only [K₁_two, K₁_fund]
          rw [if_pos hu_ub8]
          rcases eq_or_lt_of_le hu_ut0 with hu_eq | hut0_lt_u
          · rw [← hu_eq, if_pos le_rfl]
            have hsq : sqPerimParam 1 u_t0 = (x_top, 1) := by
              rw [hSq_2_4 u_t0 ⟨le_of_lt h2_lt_ut0, le_of_lt hut0_lt4⟩]; dsimp [u_t0]; ext <;> dsimp <;> ring
            have hsq_u : sqPerimParam 1 (8 * t) = (x_top, 1) := by
              change sqPerimParam 1 u = (x_top, 1)
              rw [← hu_eq, hsq]
            have hmem : mkCubePt (x_top, 1) 0 ∈ D_lid :=
              (hLid_perim (x_top, 0)).2.1.mpr ⟨abs_le.mpr ⟨by linarith [hx_top_bounds.1], by linarith [hx_top_bounds.2]⟩,
                by rw [sub_self, mul_zero]⟩
            rw [(hγ_cand t).1 (by rwa [hsq_u]), hsq_u]
            cases σ_side_sel
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have hpsi1 := hPsi_segs 1 ⟨zero_le_one, le_rfl⟩
              simp only [Bool.false_eq_true, ↓reduceIte, sub_self, zero_mul, one_mul, zero_add, zero_smul, one_smul] at hpsi1
              dsimp only [lidChain_L]
              rw [hChain3_seg3 _ _ _ _ hub0_lt0 h0_lt2 h2_lt_ut0 (le_of_lt h2_lt_ut0) le_rfl,
                  div_self (by linarith), sub_self, zero_smul, one_smul, zero_add, hzt0, hpsi1.2.2]
            · simp only [↓reduceIte]
              have hpsi0 := hPsi_segs 0 ⟨le_rfl, zero_le_one⟩
              simp only [↓reduceIte, sub_zero, one_mul, zero_mul, add_zero, one_smul, zero_smul] at hpsi0
              rw [hpsi0.1, (hSeam_top_eq 0 ⟨le_rfl, zero_le_one⟩).2]
              dsimp only [lidChain_R]
              rw [hChain3_seg1 _ _ _ _ hut0_lt4 h4_lt6 h6_lt_ub8 le_rfl (le_of_lt hut0_lt4),
                  sub_self, zero_div, sub_zero, one_smul, zero_smul, add_zero, hzt0]
          · rw [if_neg (not_le.mpr hut0_lt_u)]
            rcases le_total u 4 with hu4 | hu4
            · have hsq : sqPerimParam 1 u = (3 - u, 1) := hSq_2_4 u ⟨by linarith, hu4⟩
              have hx_abs : |3 - u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith [h2_lt_ut0]⟩
              set α_t := (u - u_t0) / (4 - u_t0)
              have hα : α_t ∈ I := ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
              have hx_eq : (1 - α_t) * x_top + α_t * (-1) = 3 - u := by
                dsimp [α_t, u_t0]
                have hne : 4 - (3 - x_top) ≠ 0 := by linarith [hx_top_bounds.1]
                field_simp [hne]; ring
              cases σ_side_sel
              · simp only [Bool.false_eq_true, ↓reduceIte]
                have hnmem : mkCubePt (3 - u, 1) 0 ∉ D_lid := by
                  intro hm
                  have hle := ((hLid_perim (3 - u, 0)).2.1.mp hm).2
                  change (-1 : ℝ) * (3 - u - x_top) ≤ 0 at hle
                  dsimp [u_t0] at hut0_lt_u; linarith
                rw [(hγ_cand t).2 (by rwa [hsq]), hsq, hShear_p0]
                have hkp : keep2D_L 0 u = (3 - u, 1) := by
                  dsimp only [keep2D_L]
                  rw [hChain3_seg1 _ _ _ _ hut0_lt4 h4_lt6 h6_lt_ub8 (le_of_lt hut0_lt_u) hu4, hxt0]
                  ext
                  · simpa using hx_eq
                  · dsimp; ring
                dsimp only [keepCurve_L]; rw [hkp, sub_zero, one_mul]
              · simp only [↓reduceIte]
                have hmem : mkCubePt (3 - u, 1) 0 ∈ D_lid :=
                  (hLid_perim (3 - u, 0)).2.1.mpr ⟨hx_abs, by change (1 : ℝ) * (3 - u - x_top) ≤ 0; dsimp [u_t0] at hut0_lt_u; linarith⟩
                rw [(hγ_cand t).1 (by rwa [hsq]), hsq]
                have hpsi := hPsi_segs α_t hα
                simp only [↓reduceIte] at hpsi
                have hlid : lidChain_R 0 u = Ψ_cap (mkCubePt (3 - u, 1) 0) := by
                  dsimp only [lidChain_R]
                  rw [hChain3_seg1 _ _ _ _ hut0_lt4 h4_lt6 h6_lt_ub8 (le_of_lt hut0_lt_u) hu4, hzt0, hcp0, ← hpsi.1, hx_eq]
                rw [hlid]
            · rcases le_total u 6 with hu6 | hu6
              · have hsq : sqPerimParam 1 u = (-1, 5 - u) := hSq_4_6 u ⟨hu4, hu6⟩
                have hy_abs : |5 - u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
                set α_t := (u - 4) / (6 - 4)
                have hα : α_t ∈ I := ⟨div_nonneg (by linarith) (by norm_num), (div_le_one (by norm_num)).mpr (by linarith)⟩
                cases σ_side_sel
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  have hnmem : mkCubePt (-1, 5 - u) 0 ∉ D_lid := by
                    simpa [σ, nobsSideSign] using ((hLid_perim (0, 5 - u)).2.2 hy_abs).2
                  rw [(hγ_cand t).2 (by rwa [hsq]), hsq, hShear_p0]
                  have hkp : keep2D_L 0 u = (-1, 5 - u) := by
                    dsimp only [keep2D_L]
                    rw [hChain3_seg2 _ _ _ _ hut0_lt4 h4_lt6 h6_lt_ub8 hu4 hu6]
                    ext <;> dsimp <;> ring
                  dsimp only [keepCurve_L]; rw [hkp, sub_zero, one_mul]
                · simp only [↓reduceIte]
                  have hmem : mkCubePt (-1, 5 - u) 0 ∈ D_lid := by
                    simpa [σ, nobsSideSign] using ((hLid_perim (0, 5 - u)).2.2 hy_abs).1
                  rw [(hγ_cand t).1 (by rwa [hsq]), hsq]
                  have hpsi := hPsi_segs α_t hα
                  simp only [↓reduceIte] at hpsi
                  have hlid : lidChain_R 0 u = Ψ_cap (mkCubePt (-1, 5 - u) 0) := by
                    dsimp only [lidChain_R]
                    rw [hChain3_seg2 _ _ _ _ hut0_lt4 h4_lt6 h6_lt_ub8 hu4 hu6, hcp0, hcm0, ← hpsi.2.1]
                    congr 2; ext <;> dsimp [α_t] <;> ring
                  rw [hlid]
              · have hsq : sqPerimParam 1 u = (u - 7, -1) := hSq_6_8 u ⟨hu6, by linarith⟩
                have hx_abs : |u - 7| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith [hub0_lt0]⟩
                set α_t := (u - 6) / (u_b0 + 8 - 6)
                have hα : α_t ∈ I := ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
                have hx_eq : (1 - α_t) * (-1) + α_t * x_bot = u - 7 := by
                  dsimp [α_t, u_b0]
                  have hne : x_bot - 1 + 8 - 6 ≠ 0 := by linarith [hx_bot_bounds.1]
                  field_simp [hne]; ring
                cases σ_side_sel
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  have hkp : keep2D_L 0 u = (u - 7, -1) := by
                    dsimp only [keep2D_L]
                    rw [hChain3_seg3 _ _ _ _ hut0_lt4 h4_lt6 h6_lt_ub8 hu6 hu_ub8, hxb0]
                    ext
                    · simpa using hx_eq
                    · dsimp; ring
                  rcases lt_or_eq_of_le hu_ub8 with hlt | heq
                  · have hnmem : mkCubePt (u - 7, -1) 0 ∉ D_lid := by
                      intro hm
                      have hle := ((hLid_perim (u - 7, 0)).1.mp hm).2
                      change (-1 : ℝ) * (u - 7 - x_bot) ≤ 0 at hle
                      dsimp [u_b0] at hlt; linarith
                    rw [(hγ_cand t).2 (by rwa [hsq]), hsq, hShear_p0]
                    dsimp only [keepCurve_L]; rw [hkp, sub_zero, one_mul]
                  · have hu7 : u - 7 = x_bot := by dsimp [u_b0] at heq; linarith
                    have hmem : mkCubePt (x_bot, -1) 0 ∈ D_lid :=
                      (hLid_perim (x_bot, 0)).1.mpr ⟨by rw [← hu7]; exact hx_abs, by rw [sub_self, mul_zero]⟩
                    rw [(hγ_cand t).1 (by rwa [hsq, hu7]), hsq, hu7]
                    have hpsi0 := hPsi_segs 0 ⟨le_rfl, zero_le_one⟩
                    simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, one_mul, zero_mul, add_zero, one_smul, zero_smul] at hpsi0
                    rw [hpsi0.1]
                    dsimp only [keepCurve_L]
                    rw [hkp, hu7, sub_zero, one_mul, hCutoff_one x_bot (by linarith [hx_bot_le, hρ₀.1]), mul_one]
                    exact ((hΦ₂₁_lat _ (by simpa [z_tilde_bot, xb] using (hz_tilde_bot_X2 0 ⟨le_rfl, zero_le_one⟩).1)
                      (by simpa [z_tilde_bot, xb] using (hz_tilde_bot_X2 0 ⟨le_rfl, zero_le_one⟩).2)).2).symm
                · simp only [↓reduceIte]
                  have hmem : mkCubePt (u - 7, -1) 0 ∈ D_lid :=
                    (hLid_perim (u - 7, 0)).1.mpr ⟨hx_abs, by change (1 : ℝ) * (u - 7 - x_bot) ≤ 0; dsimp [u_b0] at hu_ub8; linarith⟩
                  rw [(hγ_cand t).1 (by rwa [hsq]), hsq]
                  have hpsi := hPsi_segs α_t hα
                  simp only [↓reduceIte] at hpsi
                  have hlid : lidChain_R 0 u = Ψ_cap (mkCubePt (u - 7, -1) 0) := by
                    dsimp only [lidChain_R]
                    rw [hChain3_seg3 _ _ _ _ hut0_lt4 h4_lt6 h6_lt_ub8 hu6 hu_ub8, hcm0, hzb0, ← hpsi.2.2, hx_eq]
                  rw [hlid]
        · rcases eq_or_lt_of_le hu_ub8 with hu_eq | hub8_lt_u
          · dsimp only [K₁_two, K₁_fund]
            rw [← hu_eq, if_pos le_rfl, if_neg (by linarith : ¬ (u_b0 + 8 ≤ u_t0))]
            have hsq : sqPerimParam 1 (u_b0 + 8) = (x_bot, -1) := by
              rw [hSq_6_8 (u_b0 + 8) ⟨le_of_lt h6_lt_ub8, le_of_lt hub8_lt8⟩]; dsimp [u_b0]; ext <;> dsimp <;> ring
            have hsq_u : sqPerimParam 1 (8 * t) = (x_bot, -1) := by
              change sqPerimParam 1 u = (x_bot, -1)
              rw [← hu_eq, hsq]
            have hmem : mkCubePt (x_bot, -1) 0 ∈ D_lid :=
              (hLid_perim (x_bot, 0)).1.mpr ⟨abs_le.mpr ⟨by linarith [hx_bot_bounds.1], by linarith [hx_bot_bounds.2]⟩,
                by rw [sub_self, mul_zero]⟩
            rw [(hγ_cand t).1 (by rwa [hsq_u]), hsq_u]
            cases σ_side_sel
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have hpsi0 := hPsi_segs 0 ⟨le_rfl, zero_le_one⟩
              simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, one_mul, zero_mul, add_zero, one_smul, zero_smul] at hpsi0
              rw [hpsi0.1, ← (hSeam_bot_eq 0 ⟨le_rfl, zero_le_one⟩).1]
              dsimp only [lidChain_L]
              rw [hChain3_seg1 _ _ _ _ hub0_lt0 h0_lt2 h2_lt_ut0 le_rfl (le_of_lt hub0_lt0),
                  sub_self, zero_div, sub_zero, one_smul, zero_smul, add_zero, hzb0]
            · simp only [↓reduceIte]
              have hpsi1 := hPsi_segs 1 ⟨zero_le_one, le_rfl⟩
              simp only [↓reduceIte, sub_self, zero_mul, one_mul, zero_add, zero_smul, one_smul] at hpsi1
              dsimp only [lidChain_R]
              rw [hChain3_seg3 _ _ _ _ hut0_lt4 h4_lt6 h6_lt_ub8 (le_of_lt h6_lt_ub8) le_rfl,
                  div_self (by linarith), sub_self, zero_smul, one_smul, zero_add, hzb0, hpsi1.2.2]
          · dsimp only [K₁_two, K₁_fund]
            rw [if_neg (not_le.mpr hub8_lt_u), if_pos (by linarith : u - 8 ≤ u_t0)]
            have hsq : sqPerimParam 1 u = (u - 7, -1) := hSq_6_8 u ⟨by linarith, hu_bounds.2⟩
            have hx_abs : |u - 7| ≤ 1 := abs_le.mpr ⟨by linarith [hx_bot_bounds.1], by linarith⟩
            have hu8_lo : u_b0 ≤ u - 8 := by linarith
            have hu8_hi : u - 8 ≤ 0 := by linarith
            set α_t := (u - 8 - u_b0) / (0 - u_b0)
            have hα : α_t ∈ I := ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
            have hx_eq : (1 - α_t) * x_bot + α_t * 1 = u - 7 := by
              dsimp [α_t, u_b0]
              have hne : 0 - (x_bot - 1) ≠ 0 := by linarith [hx_bot_bounds.2]
              field_simp [hne]; ring
            cases σ_side_sel
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have hmem : mkCubePt (u - 7, -1) 0 ∈ D_lid :=
                (hLid_perim (u - 7, 0)).1.mpr ⟨hx_abs, by change (-1 : ℝ) * (u - 7 - x_bot) ≤ 0; dsimp [u_b0] at hub8_lt_u; linarith⟩
              rw [(hγ_cand t).1 (by rwa [hsq]), hsq]
              have hpsi := hPsi_segs α_t hα
              simp only [Bool.false_eq_true, ↓reduceIte] at hpsi
              have hlid : lidChain_L 0 (u - 8) = Ψ_cap (mkCubePt (u - 7, -1) 0) := by
                dsimp only [lidChain_L]
                rw [hChain3_seg1 _ _ _ _ hub0_lt0 h0_lt2 h2_lt_ut0 hu8_lo hu8_hi, hzb0, hcm0, ← hpsi.1, hx_eq]
              rw [hlid]
            · simp only [↓reduceIte]
              have hnmem : mkCubePt (u - 7, -1) 0 ∉ D_lid := by
                intro hm
                have hle := ((hLid_perim (u - 7, 0)).1.mp hm).2
                change (1 : ℝ) * (u - 7 - x_bot) ≤ 0 at hle
                dsimp [u_b0] at hub8_lt_u; linarith
              rw [(hγ_cand t).2 (by rwa [hsq]), hsq, hShear_p0]
              have hkp : keep2D_R 0 (u - 8) = (u - 7, -1) := by
                dsimp only [keep2D_R]
                rw [hChain3_seg1 _ _ _ _ hub0_lt0 h0_lt2 h2_lt_ut0 hu8_lo hu8_hi, hxb0]
                ext
                · change (1 - α_t) * x_bot + α_t * 1 = u - 7
                  exact hx_eq
                · dsimp; ring
              dsimp only [keepCurve_R]; rw [hkp, sub_zero, one_mul]

    have hConv_Icc : ∀ {a b x y s : ℝ}, s ∈ I → a ≤ x → x ≤ b → a ≤ y → y ≤ b →
        (1 - s) * x + s * y ∈ Set.Icc a b := by
      intro a b x y s hs hax hxb hay hyb
      refine ⟨?_, ?_⟩
      · calc a = (1 - s) * a + s * a := by ring
          _ ≤ (1 - s) * x + s * y := add_le_add
              (mul_le_mul_of_nonneg_left hax (by linarith [hs.2]))
              (mul_le_mul_of_nonneg_left hay hs.1)
      · calc (1 - s) * x + s * y
            ≤ (1 - s) * b + s * b := add_le_add
                (mul_le_mul_of_nonneg_left hxb (by linarith [hs.2]))
                (mul_le_mul_of_nonneg_left hyb hs.1)
          _ = b := by ring

    let γ_mid1 : ℝ → α := fun t => K₁_two (1, 8 * t)
    let H_stage1 : ℝ × ℝ → α := fun p => K₁_two (1 - p.1, 8 * p.2)
    have hf_st1 : Continuous (fun p : ℝ × ℝ => (1 - p.1, 8 * p.2)) :=
      (continuous_const.sub continuous_fst).prodMk (continuous_const.mul continuous_snd)
    have hNull_mid1 : IsZHNullhomotopicLoopIn Y γ_mid1 := by
      refine hFreeTrans H_stage1
        (hCont_K₁two.comp hf_st1.continuousOn
          (fun p hp => ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩,
            ⟨by linarith [hp.2.1, hub0_lt0], by linarith [hp.2.2, h6_lt_ub8]⟩⟩))
        (fun s hs t ht => hMaps_K₁two (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ (8 * t)
          ⟨by linarith [ht.1, hub0_lt0], by linarith [ht.2, h6_lt_ub8]⟩)
        (fun t ht => ⟨by dsimp [H_stage1, γ_mid1]; rw [sub_zero],
                      by dsimp [H_stage1]; rw [sub_self]; exact hK₁_tau0 t ht⟩)
        (fun s hs => by
          dsimp [H_stage1]
          rw [mul_zero, mul_one, ← zero_add (8 : ℝ)]
          exact (hPer_K₁two (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ 0
            ⟨le_of_lt hub0_lt0, by linarith [h6_lt_ub8]⟩).symm)
        hNullCand

    have hzb1 : z_lid_bot 1 = mkCubePt (1 / 2, -σ_ori) 0 := by
      have h : z_tilde_bot 1 = mkCubePt (-1 / 2, -1) 0 := by
        simp only [z_tilde_bot, xb, sub_self, zero_mul, zero_add, one_mul]
      dsimp [z_lid_bot]; rw [h, hΦ₂₁_bot0]
    have hzt1 : z_lid_top 1 = mkCubePt (1 / 2, σ_ori) 0 := by
      have h : z_tilde_top 1 = mkCubePt (-1 / 2, 1) 0 := by
        simp only [z_tilde_top, xt, sub_self, zero_mul, zero_add, one_mul]
      dsimp [z_lid_top]; rw [h, hΦ₂₁_top0]
    have hcm1 : c_minus 1 = mkCubePt (1, -σ_ori) 0 := by dsimp [c_minus]; rw [sub_self, zero_mul]
    have hcp1 : c_plus 1 = mkCubePt (1, σ_ori) 0 := by dsimp [c_plus]; rw [sub_self, zero_mul]

    let γ_bdry : ℝ × ℝ → α := fun p => G_lat (mkCubePt p 0)

    have hPerim_seam_seg : ∀ w : ℝ,
        (-1 ≤ w ∧ w ≤ -2 / 3 →
          sqPerimParam 1 (15 / 2 + (3 / 2) * (σ_ori * w + 1)) =
            ((1 - 3 * (w + 1)) * (1 / 2) + (3 * (w + 1)) * 1, -σ_ori)) ∧
        (-2 / 3 ≤ w ∧ w ≤ 2 / 3 →
          sqPerimParam 1 (15 / 2 + (3 / 2) * (σ_ori * w + 1)) =
            (1, (1 - (3 / 4) * (w + 2 / 3)) * (-σ_ori) + ((3 / 4) * (w + 2 / 3)) * σ_ori)) ∧
        (2 / 3 ≤ w ∧ w ≤ 1 →
          sqPerimParam 1 (15 / 2 + (3 / 2) * (σ_ori * w + 1)) =
            ((1 - 3 * (w - 2 / 3)) * 1 + (3 * (w - 2 / 3)) * (1 / 2), σ_ori)) := by
      intro w
      refine ⟨fun hw => ?_, fun hw => ?_, fun hw => ?_⟩
      · rcases hσ_ori with rfl | rfl
        · rw [hSq_6_8 _ ⟨by linarith [hw.1], by linarith [hw.2]⟩]; ext <;> dsimp <;> ring
        · rw [hSq_10_12 _ ⟨by linarith [hw.2], by linarith [hw.1]⟩]; ext <;> dsimp <;> ring
      · rcases hσ_ori with rfl | rfl
        · rw [hSq_8_10 _ ⟨by linarith [hw.1], by linarith [hw.2]⟩]; ext <;> dsimp <;> ring
        · rw [hSq_8_10 _ ⟨by linarith [hw.2], by linarith [hw.1]⟩]; ext <;> dsimp <;> ring
      · rcases hσ_ori with rfl | rfl
        · rw [hSq_10_12 _ ⟨by linarith [hw.1], by linarith [hw.2]⟩]; ext <;> dsimp <;> ring
        · rw [hSq_6_8 _ ⟨by linarith [hw.2], by linarith [hw.1]⟩]; ext <;> dsimp <;> ring

    have hMkCubePt_lin : ∀ (p₀ p₁ : ℝ × ℝ) (w : ℝ),
        (1 - w) • mkCubePt p₀ 0 + w • mkCubePt p₁ 0 = mkCubePt ((1 - w) • p₀ + w • p₁) 0 := by
      intro p₀ p₁ w
      ext i; fin_cases i <;> dsimp [mkCubePt, BraidClosure.mkR3] <;> ring

    cases σ_side_sel
    · simp only [Bool.false_eq_true, ↓reduceIte]
      let ψ8_L : ℝ → ℝ := fun t =>
        u_b0 +
        ramp 0 (1 / 24) t * (0 - u_b0) +
        ramp (1 / 24) (5 / 24) t * (2 - 0) +
        ramp (5 / 24) (1 / 4) t * (u_t0 - 2) +
        ramp (1 / 4) (3 / 8) t * (4 - u_t0) +
        ramp (3 / 8) (7 / 8) t * (6 - 4) +
        ramp (7 / 8) 1 t * (u_b0 + 8 - 6)
      have hCont_ψL : Continuous ψ8_L :=
        ((((((continuous_const.add ((hRamp_cont (by norm_num)).mul continuous_const)).add
          ((hRamp_cont (by norm_num)).mul continuous_const)).add
          ((hRamp_cont (by norm_num)).mul continuous_const)).add
          ((hRamp_cont (by norm_num)).mul continuous_const)).add
          ((hRamp_cont (by norm_num)).mul continuous_const)).add
          ((hRamp_cont (by norm_num)).mul continuous_const))
      have hψL_bounds : ∀ t : ℝ, u_b0 ≤ ψ8_L t ∧ ψ8_L t ≤ u_b0 + 8 := by
        intro t
        have r1 := hRamp_bounds 0 (1 / 24) t
        have r2 := hRamp_bounds (1 / 24) (5 / 24) t
        have r3 := hRamp_bounds (5 / 24) (1 / 4) t
        have r4 := hRamp_bounds (1 / 4) (3 / 8) t
        have r5 := hRamp_bounds (3 / 8) (7 / 8) t
        have r6 := hRamp_bounds (7 / 8) 1 t
        have h1a : 0 ≤ ramp 0 (1 / 24) t * (0 - u_b0) := mul_nonneg r1.1 (by linarith)
        have h2a : 0 ≤ ramp (1 / 24) (5 / 24) t * (2 - 0) := mul_nonneg r2.1 (by norm_num)
        have h3a : 0 ≤ ramp (5 / 24) (1 / 4) t * (u_t0 - 2) := mul_nonneg r3.1 (by linarith)
        have h4a : 0 ≤ ramp (1 / 4) (3 / 8) t * (4 - u_t0) := mul_nonneg r4.1 (by linarith)
        have h5a : 0 ≤ ramp (3 / 8) (7 / 8) t * (6 - 4) := mul_nonneg r5.1 (by norm_num)
        have h6a : 0 ≤ ramp (7 / 8) 1 t * (u_b0 + 8 - 6) := mul_nonneg r6.1 (by linarith)
        have h1b : ramp 0 (1 / 24) t * (0 - u_b0) ≤ 0 - u_b0 := by
          calc ramp 0 (1 / 24) t * (0 - u_b0) ≤ 1 * (0 - u_b0) := mul_le_mul_of_nonneg_right r1.2 (by linarith)
            _ = 0 - u_b0 := one_mul _
        have h2b : ramp (1 / 24) (5 / 24) t * (2 - 0) ≤ 2 := by linarith [r2.2]
        have h3b : ramp (5 / 24) (1 / 4) t * (u_t0 - 2) ≤ u_t0 - 2 := by
          calc ramp (5 / 24) (1 / 4) t * (u_t0 - 2) ≤ 1 * (u_t0 - 2) := mul_le_mul_of_nonneg_right r3.2 (by linarith)
            _ = u_t0 - 2 := one_mul _
        have h4b : ramp (1 / 4) (3 / 8) t * (4 - u_t0) ≤ 4 - u_t0 := by
          calc ramp (1 / 4) (3 / 8) t * (4 - u_t0) ≤ 1 * (4 - u_t0) := mul_le_mul_of_nonneg_right r4.2 (by linarith)
            _ = 4 - u_t0 := one_mul _
        have h5b : ramp (3 / 8) (7 / 8) t * (6 - 4) ≤ 2 := by linarith [r5.2]
        have h6b : ramp (7 / 8) 1 t * (u_b0 + 8 - 6) ≤ u_b0 + 8 - 6 := by
          calc ramp (7 / 8) 1 t * (u_b0 + 8 - 6) ≤ 1 * (u_b0 + 8 - 6) := mul_le_mul_of_nonneg_right r6.2 (by linarith)
            _ = u_b0 + 8 - 6 := one_mul _
        dsimp only [ψ8_L]
        exact ⟨by linarith, by linarith⟩
      have hψL_0 : ψ8_L 0 = u_b0 := by
        dsimp only [ψ8_L]
        rw [hRamp_le (by norm_num) le_rfl, hRamp_le (by norm_num) (by norm_num),
            hRamp_le (by norm_num) (by norm_num), hRamp_le (by norm_num) (by norm_num),
            hRamp_le (by norm_num) (by norm_num), hRamp_le (by norm_num) (by norm_num)]
        ring
      have hψL_1 : ψ8_L 1 = u_b0 + 8 := by
        dsimp only [ψ8_L]
        rw [hRamp_ge (by norm_num) (by norm_num), hRamp_ge (by norm_num) (by norm_num),
            hRamp_ge (by norm_num) (by norm_num), hRamp_ge (by norm_num) (by norm_num),
            hRamp_ge (by norm_num) (by norm_num), hRamp_ge (by norm_num) le_rfl]
        ring
      have hMatch_L : ∀ t ∈ I, K₁_two (1, ψ8_L t) = zhCandModelLoopLeft γ_bdry σ_ori t := by
        intro t ht
        have hψ_ub8 : ψ8_L t ≤ u_b0 + 8 := (hψL_bounds t).2
        dsimp only [K₁_two, K₁_fund]
        rw [if_pos hψ_ub8]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rcases le_total t (1 / 4) with ht14 | ht14
        · dsimp only [zhCandModelLoopLeft]
          rw [if_pos ht14]
          rcases le_total t (1 / 24) with ht124 | ht124
          · have hψ : ψ8_L t = u_b0 + (24 * t) * (0 - u_b0) := by
              dsimp only [ψ8_L]
              rw [hRamp_mid (by norm_num) ht.1 ht124,
                  hRamp_le (by norm_num) ht124, hRamp_le (by norm_num) (by linarith),
                  hRamp_le (by norm_num) (by linarith), hRamp_le (by norm_num) (by linarith),
                  hRamp_le (by norm_num) (by linarith)]
              ring
            have hu_le0 : ψ8_L t ≤ 0 := by
              have : (24 * t) * (0 - u_b0) ≤ 1 * (0 - u_b0) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
              linarith
            have hu_ge : u_b0 ≤ ψ8_L t := (hψL_bounds t).1
            rw [if_pos (by linarith : ψ8_L t ≤ u_t0)]
            dsimp only [lidChain_L]
            rw [hChain3_seg1 _ _ _ _ hub0_lt0 h0_lt2 h2_lt_ut0 hu_ge hu_le0, hzb1, hcm1, hMkCubePt_lin,
                (hPerim_seam_seg (-1 + 8 * t)).1 ⟨by linarith [ht.1], by linarith [ht124]⟩]
            have hfr : (ψ8_L t - u_b0) / (0 - u_b0) = 24 * t := by
              rw [hψ]; field_simp [show (0 : ℝ) - u_b0 ≠ 0 by linarith]; ring
            rw [hfr]; dsimp only [γ_bdry]; congr 2; ext <;> dsimp <;> ring
          · rcases le_total t (5 / 24) with ht524 | ht524
            · have hψ : ψ8_L t = 2 * ((t - 1 / 24) / (4 / 24)) := by
                dsimp only [ψ8_L]
                rw [hRamp_ge (by norm_num) ht124, hRamp_mid (by norm_num) ht124 ht524,
                    hRamp_le (by norm_num) ht524, hRamp_le (by norm_num) (by linarith),
                    hRamp_le (by norm_num) (by linarith), hRamp_le (by norm_num) (by linarith)]
                ring
              have hu_ge0 : 0 ≤ ψ8_L t := by rw [hψ]; linarith
              have hu_le2 : ψ8_L t ≤ 2 := by rw [hψ]; linarith
              rw [if_pos (by linarith : ψ8_L t ≤ u_t0)]
              dsimp only [lidChain_L]
              rw [hChain3_seg2 _ _ _ _ hub0_lt0 h0_lt2 h2_lt_ut0 hu_ge0 hu_le2, hcm1, hcp1, hMkCubePt_lin,
                  (hPerim_seam_seg (-1 + 8 * t)).2.1 ⟨by linarith, by linarith⟩]
              rw [hψ]; dsimp only [γ_bdry]; congr 2; ext <;> dsimp <;> ring
            · have hψ : ψ8_L t = 2 + (24 * (t - 5 / 24)) * (u_t0 - 2) := by
                dsimp only [ψ8_L]
                rw [hRamp_ge (by norm_num) (by linarith), hRamp_ge (by norm_num) ht524,
                    hRamp_mid (by norm_num) ht524 ht14,
                    hRamp_le (by norm_num) ht14, hRamp_le (by norm_num) (by linarith),
                    hRamp_le (by norm_num) (by linarith)]
                ring
              have hu_ge2 : 2 ≤ ψ8_L t := by
                have : 0 ≤ (24 * (t - 5 / 24)) * (u_t0 - 2) := mul_nonneg (by linarith) (by linarith)
                linarith
              have hu_le_ut0 : ψ8_L t ≤ u_t0 := by
                have : (24 * (t - 5 / 24)) * (u_t0 - 2) ≤ 1 * (u_t0 - 2) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
                linarith
              rw [if_pos hu_le_ut0]
              dsimp only [lidChain_L]
              rw [hChain3_seg3 _ _ _ _ hub0_lt0 h0_lt2 h2_lt_ut0 hu_ge2 hu_le_ut0, hcp1, hzt1, hMkCubePt_lin,
                  (hPerim_seam_seg (-1 + 8 * t)).2.2 ⟨by linarith, by linarith⟩]
              have hfr : (ψ8_L t - 2) / (u_t0 - 2) = 24 * (t - 5 / 24) := by
                rw [hψ]; field_simp [show u_t0 - 2 ≠ 0 by linarith]; ring
              rw [hfr]; dsimp only [γ_bdry]; congr 2; ext <;> dsimp <;> ring
        · rcases eq_or_lt_of_le ht14 with rfl | ht14_lt
          · have hψ : ψ8_L (1 / 4) = u_t0 := by
              dsimp only [ψ8_L]
              rw [hRamp_ge (by norm_num) (by norm_num), hRamp_ge (by norm_num) (by norm_num),
                  hRamp_ge (by norm_num) le_rfl, hRamp_le (by norm_num) le_rfl,
                  hRamp_le (by norm_num) (by norm_num), hRamp_le (by norm_num) (by norm_num)]
              ring
            rw [hψ, if_pos le_rfl]
            dsimp only [lidChain_L, zhCandModelLoopLeft]
            rw [if_pos le_rfl, hChain3_seg3 _ _ _ _ hub0_lt0 h0_lt2 h2_lt_ut0 (le_of_lt h2_lt_ut0) le_rfl,
                div_self (by linarith), sub_self, zero_smul, one_smul, zero_add, hzt1,
                (hPerim_seam_seg (-1 + 8 * (1 / 4))).2.2 ⟨by norm_num, by norm_num⟩]
            dsimp only [γ_bdry]; congr 2; ext <;> dsimp <;> ring
          · dsimp only [zhCandModelLoopLeft]
            rw [if_neg (not_le.mpr ht14_lt)]
            rcases le_total t (3 / 8) with ht38 | ht38
            · have hψ : ψ8_L t = u_t0 + (8 * (t - 1 / 4)) * (4 - u_t0) := by
                dsimp only [ψ8_L]
                rw [hRamp_ge (by norm_num) (by linarith), hRamp_ge (by norm_num) (by linarith),
                    hRamp_ge (by norm_num) (le_of_lt ht14_lt),
                    hRamp_mid (by norm_num) (le_of_lt ht14_lt) ht38,
                    hRamp_le (by norm_num) ht38, hRamp_le (by norm_num) (by linarith)]
                ring
              have hut0_lt_ψ : u_t0 < ψ8_L t := by
                have : 0 < (8 * (t - 1 / 4)) * (4 - u_t0) := mul_pos (by linarith) (by linarith)
                linarith
              have hψ_le4 : ψ8_L t ≤ 4 := by
                have : (8 * (t - 1 / 4)) * (4 - u_t0) ≤ 1 * (4 - u_t0) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
                linarith
              rw [if_neg (not_le.mpr hut0_lt_ψ)]
              dsimp only [keepCurve_L]
              rw [sub_self, zero_mul, zero_mul]
              have hkp : keep2D_L 1 (ψ8_L t) = sqPerimParam 1 (7 / 2 + 4 * (t - 1 / 4)) := by
                dsimp only [keep2D_L]
                rw [hChain3_seg1 _ _ _ _ hut0_lt4 h4_lt6 h6_lt_ub8 (le_of_lt hut0_lt_ψ) hψ_le4,
                    show xt 1 = -1 / 2 by (dsimp [xt]; ring),
                    hSq_2_4 _ ⟨by linarith, by linarith⟩]
                have hfr : (ψ8_L t - u_t0) / (4 - u_t0) = 8 * (t - 1 / 4) := by
                  rw [hψ]; field_simp [show 4 - u_t0 ≠ 0 by linarith]; ring
                rw [hfr]; ext <;> dsimp <;> ring
              rw [hkp]
            · rcases le_total t (7 / 8) with ht78 | ht78
              · have hψ : ψ8_L t = 4 + 4 * (t - 3 / 8) := by
                  dsimp only [ψ8_L]
                  rw [hRamp_ge (by norm_num) (by linarith), hRamp_ge (by norm_num) (by linarith),
                      hRamp_ge (by norm_num) (by linarith), hRamp_ge (by norm_num) ht38,
                      hRamp_mid (by norm_num) ht38 ht78, hRamp_le (by norm_num) ht78]
                  ring
                have hψ_ge4 : 4 ≤ ψ8_L t := by rw [hψ]; linarith
                have hψ_le6 : ψ8_L t ≤ 6 := by rw [hψ]; linarith
                rw [if_neg (by linarith : ¬ (ψ8_L t ≤ u_t0))]
                dsimp only [keepCurve_L]
                rw [sub_self, zero_mul, zero_mul]
                have hkp : keep2D_L 1 (ψ8_L t) = sqPerimParam 1 (7 / 2 + 4 * (t - 1 / 4)) := by
                  dsimp only [keep2D_L]
                  rw [hChain3_seg2 _ _ _ _ hut0_lt4 h4_lt6 h6_lt_ub8 hψ_ge4 hψ_le6,
                      hSq_4_6 _ ⟨by linarith, by linarith⟩, hψ]
                  ext <;> dsimp <;> ring
                rw [hkp]
              · have hψ : ψ8_L t = 6 + (8 * (t - 7 / 8)) * (u_b0 + 8 - 6) := by
                  dsimp only [ψ8_L]
                  rw [hRamp_ge (by norm_num) (by linarith), hRamp_ge (by norm_num) (by linarith),
                      hRamp_ge (by norm_num) (by linarith), hRamp_ge (by norm_num) (by linarith),
                      hRamp_ge (by norm_num) ht78, hRamp_mid (by norm_num) ht78 ht.2]
                  ring
                have hψ_ge6 : 6 ≤ ψ8_L t := by
                  have : 0 ≤ (8 * (t - 7 / 8)) * (u_b0 + 8 - 6) := mul_nonneg (by linarith) (by linarith)
                  linarith
                rw [if_neg (by linarith : ¬ (ψ8_L t ≤ u_t0))]
                dsimp only [keepCurve_L]
                rw [sub_self, zero_mul, zero_mul]
                have hkp : keep2D_L 1 (ψ8_L t) = sqPerimParam 1 (7 / 2 + 4 * (t - 1 / 4)) := by
                  dsimp only [keep2D_L]
                  rw [hChain3_seg3 _ _ _ _ hut0_lt4 h4_lt6 h6_lt_ub8 hψ_ge6 hψ_ub8,
                      show xb 1 = -1 / 2 by (dsimp [xb]; ring),
                      hSq_6_8 _ ⟨by linarith, by linarith [ht.2]⟩]
                  have hfr : (ψ8_L t - 6) / (u_b0 + 8 - 6) = 8 * (t - 7 / 8) := by
                    rw [hψ]; field_simp [show u_b0 + 8 - 6 ≠ 0 by linarith]; ring
                  rw [hfr]; ext <;> dsimp <;> ring
                rw [hkp]

      let H_stage2 : ℝ × ℝ → α := fun p => K₁_two (1, (1 - p.1) * ψ8_L p.2 + p.1 * (8 * p.2))
      have hf_st2L : Continuous (fun p : ℝ × ℝ => ((1 : ℝ), (1 - p.1) * ψ8_L p.2 + p.1 * (8 * p.2))) :=
        continuous_const.prodMk
          (((continuous_const.sub continuous_fst).mul (hCont_ψL.comp continuous_snd)).add
            (continuous_fst.mul (continuous_const.mul continuous_snd)))
      exact hFreeTrans H_stage2
        (hCont_K₁two.comp hf_st2L.continuousOn
          (fun p hp => ⟨⟨zero_le_one, le_rfl⟩,
            hConv_Icc hp.1 (hψL_bounds p.2).1 (by linarith [(hψL_bounds p.2).2])
              (by linarith [hp.2.1, hub0_lt0]) (by linarith [hp.2.2, h6_lt_ub8])⟩))
        (fun s hs t ht => hMaps_K₁two 1 ⟨zero_le_one, le_rfl⟩ _
          (hConv_Icc hs (hψL_bounds t).1 (by linarith [(hψL_bounds t).2])
            (by linarith [ht.1, hub0_lt0]) (by linarith [ht.2, h6_lt_ub8])))
        (fun t ht => ⟨by dsimp [H_stage2]; rw [sub_zero, one_mul, zero_mul, add_zero]; exact hMatch_L t ht,
                      by dsimp [H_stage2, γ_mid1]; rw [sub_self, zero_mul, one_mul, zero_add]⟩)
        (fun s hs => by
          dsimp [H_stage2]
          let u_s : ℝ := (1 - s) * u_b0 + s * 0
          have hus_mem : u_s ∈ Set.Icc u_b0 (u_b0 + 8) :=
            hConv_Icc hs le_rfl (by linarith) (le_of_lt hub0_lt0) (by linarith [h6_lt_ub8])
          have h0 : (1 - s) * ψ8_L 0 + s * (8 * 0) = u_s := by rw [hψL_0]; dsimp [u_s]; ring
          have h1 : (1 - s) * ψ8_L 1 + s * (8 * 1) = u_s + 8 := by rw [hψL_1]; dsimp [u_s]; ring
          rw [h0, h1]
          exact (hPer_K₁two 1 ⟨zero_le_one, le_rfl⟩ u_s hus_mem).symm)
        hNull_mid1

    · simp only [↓reduceIte]
      let ψ8_R : ℝ → ℝ := fun t =>
        (1 / 6 : ℝ) +
        ramp 0 (11 / 40) t * (2 - 1 / 6) +
        ramp (11 / 40) (1 / 2) t * (u_t0 - 2) +
        ramp (1 / 2) (13 / 24) t * (4 - u_t0) +
        ramp (13 / 24) (17 / 24) t * (6 - 4) +
        ramp (17 / 24) (3 / 4) t * (u_b0 + 8 - 6) +
        ramp (3 / 4) (39 / 40) t * (8 - (u_b0 + 8)) +
        ramp (39 / 40) 1 t * (49 / 6 - 8)
      have hCont_ψR : Continuous ψ8_R :=
        (((((((continuous_const.add ((hRamp_cont (by norm_num)).mul continuous_const)).add
          ((hRamp_cont (by norm_num)).mul continuous_const)).add
          ((hRamp_cont (by norm_num)).mul continuous_const)).add
          ((hRamp_cont (by norm_num)).mul continuous_const)).add
          ((hRamp_cont (by norm_num)).mul continuous_const)).add
          ((hRamp_cont (by norm_num)).mul continuous_const)).add
          ((hRamp_cont (by norm_num)).mul continuous_const))
      have hψR_bounds : ∀ t : ℝ, 1 / 6 ≤ ψ8_R t ∧ ψ8_R t ≤ 49 / 6 := by
        intro t
        have r1 := hRamp_bounds 0 (11 / 40) t
        have r2 := hRamp_bounds (11 / 40) (1 / 2) t
        have r3 := hRamp_bounds (1 / 2) (13 / 24) t
        have r4 := hRamp_bounds (13 / 24) (17 / 24) t
        have r5 := hRamp_bounds (17 / 24) (3 / 4) t
        have r6 := hRamp_bounds (3 / 4) (39 / 40) t
        have r7 := hRamp_bounds (39 / 40) 1 t
        have h1a : 0 ≤ ramp 0 (11 / 40) t * (2 - 1 / 6) := mul_nonneg r1.1 (by norm_num)
        have h2a : 0 ≤ ramp (11 / 40) (1 / 2) t * (u_t0 - 2) := mul_nonneg r2.1 (by linarith)
        have h3a : 0 ≤ ramp (1 / 2) (13 / 24) t * (4 - u_t0) := mul_nonneg r3.1 (by linarith)
        have h4a : 0 ≤ ramp (13 / 24) (17 / 24) t * (6 - 4) := mul_nonneg r4.1 (by norm_num)
        have h5a : 0 ≤ ramp (17 / 24) (3 / 4) t * (u_b0 + 8 - 6) := mul_nonneg r5.1 (by linarith)
        have h6a : 0 ≤ ramp (3 / 4) (39 / 40) t * (8 - (u_b0 + 8)) := mul_nonneg r6.1 (by linarith)
        have h7a : 0 ≤ ramp (39 / 40) 1 t * (49 / 6 - 8) := mul_nonneg r7.1 (by norm_num)
        have h1b : ramp 0 (11 / 40) t * (2 - 1 / 6) ≤ 2 - 1 / 6 := by linarith [r1.2]
        have h2b : ramp (11 / 40) (1 / 2) t * (u_t0 - 2) ≤ u_t0 - 2 := by
          calc ramp (11 / 40) (1 / 2) t * (u_t0 - 2) ≤ 1 * (u_t0 - 2) := mul_le_mul_of_nonneg_right r2.2 (by linarith)
            _ = u_t0 - 2 := one_mul _
        have h3b : ramp (1 / 2) (13 / 24) t * (4 - u_t0) ≤ 4 - u_t0 := by
          calc ramp (1 / 2) (13 / 24) t * (4 - u_t0) ≤ 1 * (4 - u_t0) := mul_le_mul_of_nonneg_right r3.2 (by linarith)
            _ = 4 - u_t0 := one_mul _
        have h4b : ramp (13 / 24) (17 / 24) t * (6 - 4) ≤ 2 := by linarith [r4.2]
        have h5b : ramp (17 / 24) (3 / 4) t * (u_b0 + 8 - 6) ≤ u_b0 + 8 - 6 := by
          calc ramp (17 / 24) (3 / 4) t * (u_b0 + 8 - 6) ≤ 1 * (u_b0 + 8 - 6) := mul_le_mul_of_nonneg_right r5.2 (by linarith)
            _ = u_b0 + 8 - 6 := one_mul _
        have h6b : ramp (3 / 4) (39 / 40) t * (8 - (u_b0 + 8)) ≤ 8 - (u_b0 + 8) := by
          calc ramp (3 / 4) (39 / 40) t * (8 - (u_b0 + 8)) ≤ 1 * (8 - (u_b0 + 8)) := mul_le_mul_of_nonneg_right r6.2 (by linarith)
            _ = 8 - (u_b0 + 8) := one_mul _
        have h7b : ramp (39 / 40) 1 t * (49 / 6 - 8) ≤ 49 / 6 - 8 := by linarith [r7.2]
        dsimp only [ψ8_R]
        exact ⟨by linarith, by linarith⟩
      have hψR_0 : ψ8_R 0 = 1 / 6 := by
        dsimp only [ψ8_R]
        rw [hRamp_le (by norm_num) le_rfl, hRamp_le (by norm_num) (by norm_num),
            hRamp_le (by norm_num) (by norm_num), hRamp_le (by norm_num) (by norm_num),
            hRamp_le (by norm_num) (by norm_num), hRamp_le (by norm_num) (by norm_num),
            hRamp_le (by norm_num) (by norm_num)]
        ring
      have hψR_1 : ψ8_R 1 = 49 / 6 := by
        dsimp only [ψ8_R]
        rw [hRamp_ge (by norm_num) (by norm_num), hRamp_ge (by norm_num) (by norm_num),
            hRamp_ge (by norm_num) (by norm_num), hRamp_ge (by norm_num) (by norm_num),
            hRamp_ge (by norm_num) (by norm_num), hRamp_ge (by norm_num) (by norm_num),
            hRamp_ge (by norm_num) le_rfl]
        ring
      have hMatch_R : ∀ t ∈ I, K₁_two (1, ψ8_R t) = zhCandModelLoopRight γ_bdry σ_ori t := by
        intro t ht
        rcases le_total t (1 / 2) with ht12 | ht12
        · dsimp only [zhCandModelLoopRight]
          rw [if_pos ht12]
          rcases le_total t (11 / 40) with ht11 | ht11
          · have hψ : ψ8_R t = 1 / 6 + (20 / 3) * t := by
              dsimp only [ψ8_R]
              rw [hRamp_mid (by norm_num) ht.1 ht11,
                  hRamp_le (by norm_num) ht11, hRamp_le (by norm_num) (by linarith),
                  hRamp_le (by norm_num) (by linarith), hRamp_le (by norm_num) (by linarith),
                  hRamp_le (by norm_num) (by linarith), hRamp_le (by norm_num) (by linarith)]
              ring
            have hu_ge0 : 0 ≤ ψ8_R t := by rw [hψ]; linarith [ht.1]
            have hu_le2 : ψ8_R t ≤ 2 := by rw [hψ]; linarith
            dsimp only [K₁_two, K₁_fund]
            rw [if_pos (by linarith : ψ8_R t ≤ u_b0 + 8), if_pos (by linarith : ψ8_R t ≤ u_t0)]
            simp only [↓reduceIte]
            dsimp only [keepCurve_R]
            rw [sub_self, zero_mul, zero_mul]
            have hkp : keep2D_R 1 (ψ8_R t) = sqPerimParam 1 (13 / 2 + (20 / 3) * (t + 1 / 4)) := by
              dsimp only [keep2D_R]
              rw [hChain3_seg2 _ _ _ _ hub0_lt0 h0_lt2 h2_lt_ut0 hu_ge0 hu_le2,
                  hSq_8_10 _ ⟨by linarith [ht.1], by linarith⟩, hψ]
              ext <;> dsimp <;> ring
            rw [hkp]
          · have hψ : ψ8_R t = 2 + ((t - 11 / 40) / (9 / 40)) * (u_t0 - 2) := by
              dsimp only [ψ8_R]
              rw [hRamp_ge (by norm_num) ht11, hRamp_mid (by norm_num) ht11 ht12,
                  hRamp_le (by norm_num) ht12, hRamp_le (by norm_num) (by linarith),
                  hRamp_le (by norm_num) (by linarith), hRamp_le (by norm_num) (by linarith),
                  hRamp_le (by norm_num) (by linarith)]
              ring
            have hu_ge2 : 2 ≤ ψ8_R t := by
              have : 0 ≤ ((t - 11 / 40) / (9 / 40)) * (u_t0 - 2) := mul_nonneg (by linarith) (by linarith)
              linarith
            have hu_le_ut0 : ψ8_R t ≤ u_t0 := by
              have : ((t - 11 / 40) / (9 / 40)) * (u_t0 - 2) ≤ 1 * (u_t0 - 2) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
              linarith
            dsimp only [K₁_two, K₁_fund]
            rw [if_pos (by linarith : ψ8_R t ≤ u_b0 + 8), if_pos hu_le_ut0]
            simp only [↓reduceIte]
            dsimp only [keepCurve_R]
            rw [sub_self, zero_mul, zero_mul]
            have hkp : keep2D_R 1 (ψ8_R t) = sqPerimParam 1 (13 / 2 + (20 / 3) * (t + 1 / 4)) := by
              dsimp only [keep2D_R]
              rw [hChain3_seg3 _ _ _ _ hub0_lt0 h0_lt2 h2_lt_ut0 hu_ge2 hu_le_ut0,
                  show xt 1 = -1 / 2 by (dsimp [xt]; ring),
                  hSq_10_12 _ ⟨by linarith, by linarith⟩]
              have hfr : (ψ8_R t - 2) / (u_t0 - 2) = (t - 11 / 40) / (9 / 40) := by
                rw [hψ]; field_simp [show u_t0 - 2 ≠ 0 by linarith]; ring
              rw [hfr]; ext <;> dsimp <;> ring
            rw [hkp]
        · rcases eq_or_lt_of_le ht12 with rfl | ht12_lt
          · have hψ : ψ8_R (1 / 2) = u_t0 := by
              dsimp only [ψ8_R]
              rw [hRamp_ge (by norm_num) (by norm_num), hRamp_ge (by norm_num) le_rfl,
                  hRamp_le (by norm_num) le_rfl, hRamp_le (by norm_num) (by norm_num),
                  hRamp_le (by norm_num) (by norm_num), hRamp_le (by norm_num) (by norm_num),
                  hRamp_le (by norm_num) (by norm_num)]
              ring
            dsimp only [K₁_two, K₁_fund, zhCandModelLoopRight]
            rw [hψ, if_pos (by linarith : u_t0 ≤ u_b0 + 8), if_pos le_rfl]
            simp only [↓reduceIte]
            rw [if_pos le_rfl]
            dsimp only [keepCurve_R]
            rw [sub_self, zero_mul, zero_mul]
            have hkp : keep2D_R 1 u_t0 = (-1 / 2, 1) := by
              dsimp only [keep2D_R]
              rw [hChain3_seg3 _ _ _ _ hub0_lt0 h0_lt2 h2_lt_ut0 (le_of_lt h2_lt_ut0) le_rfl,
                  div_self (by linarith), sub_self, zero_smul, one_smul, zero_add,
                  show xt 1 = -1 / 2 by (dsimp [xt]; ring)]
            have hsq : sqPerimParam 1 (13 / 2 + (20 / 3) * (1 / 2 + 1 / 4)) = (-1 / 2, 1) := by
              rw [hSq_10_12 _ ⟨by norm_num, by norm_num⟩]; ext <;> dsimp <;> ring
            rw [hkp, hsq]
          · rcases le_total t (3 / 4) with ht34 | ht34
            · dsimp only [zhCandModelLoopRight]
              rw [if_neg (not_le.mpr ht12_lt), if_pos ht34]
              rcases le_total t (13 / 24) with ht13 | ht13
              · have hψ : ψ8_R t = u_t0 + (24 * (t - 1 / 2)) * (4 - u_t0) := by
                  dsimp only [ψ8_R]
                  rw [hRamp_ge (by norm_num) (by linarith), hRamp_ge (by norm_num) (le_of_lt ht12_lt),
                      hRamp_mid (by norm_num) (le_of_lt ht12_lt) ht13,
                      hRamp_le (by norm_num) ht13, hRamp_le (by norm_num) (by linarith),
                      hRamp_le (by norm_num) (by linarith), hRamp_le (by norm_num) (by linarith)]
                  ring
                have hut0_lt_ψ : u_t0 < ψ8_R t := by
                  have : 0 < (24 * (t - 1 / 2)) * (4 - u_t0) := mul_pos (by linarith) (by linarith)
                  linarith
                have hψ_le4 : ψ8_R t ≤ 4 := by
                  have : (24 * (t - 1 / 2)) * (4 - u_t0) ≤ 1 * (4 - u_t0) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
                  linarith
                dsimp only [K₁_two, K₁_fund]
                rw [if_pos (by linarith : ψ8_R t ≤ u_b0 + 8), if_neg (not_le.mpr hut0_lt_ψ)]
                simp only [↓reduceIte]
                dsimp only [lidChain_R]
                rw [hChain3_seg1 _ _ _ _ hut0_lt4 h4_lt6 h6_lt_ub8 (le_of_lt hut0_lt_ψ) hψ_le4,
                    hzt1, hcp1, hMkCubePt_lin,
                    (hPerim_seam_seg (5 - 8 * t)).2.2 ⟨by linarith, by linarith⟩]
                have hfr : (ψ8_R t - u_t0) / (4 - u_t0) = 24 * (t - 1 / 2) := by
                  rw [hψ]; field_simp [show 4 - u_t0 ≠ 0 by linarith]; ring
                rw [hfr]; dsimp only [γ_bdry]; congr 2; ext <;> dsimp <;> ring
              · rcases le_total t (17 / 24) with ht17 | ht17
                · have hψ : ψ8_R t = 4 + 12 * (t - 13 / 24) := by
                    dsimp only [ψ8_R]
                    rw [hRamp_ge (by norm_num) (by linarith), hRamp_ge (by norm_num) (by linarith),
                        hRamp_ge (by norm_num) ht13, hRamp_mid (by norm_num) ht13 ht17,
                        hRamp_le (by norm_num) ht17, hRamp_le (by norm_num) (by linarith),
                        hRamp_le (by norm_num) (by linarith)]
                    ring
                  have hψ_ge4 : 4 ≤ ψ8_R t := by rw [hψ]; linarith
                  have hψ_le6 : ψ8_R t ≤ 6 := by rw [hψ]; linarith
                  dsimp only [K₁_two, K₁_fund]
                  rw [if_pos (by linarith : ψ8_R t ≤ u_b0 + 8), if_neg (by linarith : ¬ (ψ8_R t ≤ u_t0))]
                  simp only [↓reduceIte]
                  dsimp only [lidChain_R]
                  rw [hChain3_seg2 _ _ _ _ hut0_lt4 h4_lt6 h6_lt_ub8 hψ_ge4 hψ_le6,
                      hcp1, hcm1, hMkCubePt_lin,
                      (hPerim_seam_seg (5 - 8 * t)).2.1 ⟨by linarith, by linarith⟩, hψ]
                  dsimp only [γ_bdry]; congr 2; ext <;> dsimp <;> ring
                · have hψ : ψ8_R t = 6 + (24 * (t - 17 / 24)) * (u_b0 + 8 - 6) := by
                    dsimp only [ψ8_R]
                    rw [hRamp_ge (by norm_num) (by linarith), hRamp_ge (by norm_num) (by linarith),
                        hRamp_ge (by norm_num) (by linarith), hRamp_ge (by norm_num) ht17,
                        hRamp_mid (by norm_num) ht17 ht34,
                        hRamp_le (by norm_num) ht34, hRamp_le (by norm_num) (by linarith)]
                    ring
                  have hψ_ge6 : 6 ≤ ψ8_R t := by
                    have : 0 ≤ (24 * (t - 17 / 24)) * (u_b0 + 8 - 6) := mul_nonneg (by linarith) (by linarith)
                    linarith
                  have hψ_le_ub8 : ψ8_R t ≤ u_b0 + 8 := by
                    have : (24 * (t - 17 / 24)) * (u_b0 + 8 - 6) ≤ 1 * (u_b0 + 8 - 6) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
                    linarith
                  dsimp only [K₁_two, K₁_fund]
                  rw [if_pos hψ_le_ub8, if_neg (by linarith : ¬ (ψ8_R t ≤ u_t0))]
                  simp only [↓reduceIte]
                  dsimp only [lidChain_R]
                  rw [hChain3_seg3 _ _ _ _ hut0_lt4 h4_lt6 h6_lt_ub8 hψ_ge6 hψ_le_ub8,
                      hcm1, hzb1, hMkCubePt_lin,
                      (hPerim_seam_seg (5 - 8 * t)).1 ⟨by linarith, by linarith⟩]
                  have hfr : (ψ8_R t - 6) / (u_b0 + 8 - 6) = 24 * (t - 17 / 24) := by
                    rw [hψ]; field_simp [show u_b0 + 8 - 6 ≠ 0 by linarith]; ring
                  rw [hfr]; dsimp only [γ_bdry]; congr 2; ext <;> dsimp <;> ring
            · rcases eq_or_lt_of_le ht34 with rfl | ht34_lt
              · have hψ : ψ8_R (3 / 4) = u_b0 + 8 := by
                  dsimp only [ψ8_R]
                  rw [hRamp_ge (by norm_num) (by norm_num), hRamp_ge (by norm_num) (by norm_num),
                      hRamp_ge (by norm_num) (by norm_num), hRamp_ge (by norm_num) (by norm_num),
                      hRamp_ge (by norm_num) le_rfl, hRamp_le (by norm_num) le_rfl,
                      hRamp_le (by norm_num) (by norm_num)]
                  ring
                dsimp only [K₁_two, K₁_fund, zhCandModelLoopRight]
                rw [hψ, if_pos le_rfl, if_neg (by linarith : ¬ (u_b0 + 8 ≤ u_t0))]
                simp only [↓reduceIte]
                rw [if_neg (by norm_num), if_pos le_rfl]
                dsimp only [lidChain_R]
                rw [hChain3_seg3 _ _ _ _ hut0_lt4 h4_lt6 h6_lt_ub8 (le_of_lt h6_lt_ub8) le_rfl,
                    div_self (by linarith), sub_self, zero_smul, one_smul, zero_add, hzb1,
                    (hPerim_seam_seg (5 - 8 * (3 / 4))).1 ⟨by norm_num, by norm_num⟩]
                dsimp only [γ_bdry]; congr 2; ext <;> dsimp <;> ring
              · dsimp only [zhCandModelLoopRight]
                rw [if_neg (by linarith : ¬ (t ≤ 1 / 2)), if_neg (not_le.mpr ht34_lt)]
                rcases le_total t (39 / 40) with ht39 | ht39
                · have hψ : ψ8_R t = (u_b0 + 8) + ((t - 3 / 4) / (9 / 40)) * (8 - (u_b0 + 8)) := by
                    dsimp only [ψ8_R]
                    rw [hRamp_ge (by norm_num) (by linarith), hRamp_ge (by norm_num) (by linarith),
                        hRamp_ge (by norm_num) (by linarith), hRamp_ge (by norm_num) (by linarith),
                        hRamp_ge (by norm_num) (le_of_lt ht34_lt),
                        hRamp_mid (by norm_num) (le_of_lt ht34_lt) ht39,
                        hRamp_le (by norm_num) ht39]
                    ring
                  have hub8_lt_ψ : u_b0 + 8 < ψ8_R t := by
                    have : 0 < ((t - 3 / 4) / (9 / 40)) * (8 - (u_b0 + 8)) := mul_pos (by linarith) (by linarith)
                    linarith
                  have hψ_le8 : ψ8_R t ≤ 8 := by
                    have : ((t - 3 / 4) / (9 / 40)) * (8 - (u_b0 + 8)) ≤ 1 * (8 - (u_b0 + 8)) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
                    linarith
                  dsimp only [K₁_two, K₁_fund]
                  rw [if_neg (not_le.mpr hub8_lt_ψ), if_pos (by linarith : ψ8_R t - 8 ≤ u_t0)]
                  simp only [↓reduceIte]
                  dsimp only [keepCurve_R]
                  rw [sub_self, zero_mul, zero_mul]
                  have hkp : keep2D_R 1 (ψ8_R t - 8) = sqPerimParam 1 (13 / 2 + (20 / 3) * (t - 3 / 4)) := by
                    dsimp only [keep2D_R]
                    rw [hChain3_seg1 _ _ _ _ hub0_lt0 h0_lt2 h2_lt_ut0 (by linarith) (by linarith),
                        show xb 1 = -1 / 2 by (dsimp [xb]; ring),
                        hSq_6_8 _ ⟨by linarith, by linarith⟩]
                    have hfr : (ψ8_R t - 8 - u_b0) / (0 - u_b0) = (t - 3 / 4) / (9 / 40) := by
                      rw [hψ]; field_simp [show (0 : ℝ) - u_b0 ≠ 0 by linarith]; ring
                    rw [hfr]; ext <;> dsimp <;> ring
                  rw [hkp]
                · have hψ : ψ8_R t = 8 + (20 / 3) * (t - 39 / 40) := by
                    dsimp only [ψ8_R]
                    rw [hRamp_ge (by norm_num) (by linarith), hRamp_ge (by norm_num) (by linarith),
                        hRamp_ge (by norm_num) (by linarith), hRamp_ge (by norm_num) (by linarith),
                        hRamp_ge (by norm_num) (by linarith), hRamp_ge (by norm_num) ht39,
                        hRamp_mid (by norm_num) ht39 ht.2]
                    ring
                  have hub8_lt_ψ : u_b0 + 8 < ψ8_R t := by rw [hψ]; linarith
                  have hψ8_ge0 : 0 ≤ ψ8_R t - 8 := by rw [hψ]; linarith
                  have hψ8_le2 : ψ8_R t - 8 ≤ 2 := by rw [hψ]; linarith [ht.2]
                  dsimp only [K₁_two, K₁_fund]
                  rw [if_neg (not_le.mpr hub8_lt_ψ), if_pos (by linarith : ψ8_R t - 8 ≤ u_t0)]
                  simp only [↓reduceIte]
                  dsimp only [keepCurve_R]
                  rw [sub_self, zero_mul, zero_mul]
                  have hkp : keep2D_R 1 (ψ8_R t - 8) = sqPerimParam 1 (13 / 2 + (20 / 3) * (t - 3 / 4)) := by
                    dsimp only [keep2D_R]
                    rw [hChain3_seg2 _ _ _ _ hub0_lt0 h0_lt2 h2_lt_ut0 hψ8_ge0 hψ8_le2,
                        hSq_8_10 _ ⟨by linarith, by linarith [ht.2]⟩, hψ]
                    ext <;> dsimp <;> ring
                  rw [hkp]

      let H_stage2 : ℝ × ℝ → α := fun p => K₁_two (1, (1 - p.1) * ψ8_R p.2 + p.1 * (8 * p.2))
      have hf_st2R : Continuous (fun p : ℝ × ℝ => ((1 : ℝ), (1 - p.1) * ψ8_R p.2 + p.1 * (8 * p.2))) :=
        continuous_const.prodMk
          (((continuous_const.sub continuous_fst).mul (hCont_ψR.comp continuous_snd)).add
            (continuous_fst.mul (continuous_const.mul continuous_snd)))
      exact hFreeTrans H_stage2
        (hCont_K₁two.comp hf_st2R.continuousOn
          (fun p hp => ⟨⟨zero_le_one, le_rfl⟩,
            hConv_Icc hp.1 (by linarith [(hψR_bounds p.2).1, hub0_lt0])
              (by linarith [(hψR_bounds p.2).2, hx_bot_bounds.1])
              (by linarith [hp.2.1, hub0_lt0]) (by linarith [hp.2.2, h6_lt_ub8])⟩))
        (fun s hs t ht => hMaps_K₁two 1 ⟨zero_le_one, le_rfl⟩ _
          (hConv_Icc hs (by linarith [(hψR_bounds t).1, hub0_lt0])
            (by linarith [(hψR_bounds t).2, hx_bot_bounds.1])
            (by linarith [ht.1, hub0_lt0]) (by linarith [ht.2, h6_lt_ub8])))
        (fun t ht => ⟨by dsimp [H_stage2]; rw [sub_zero, one_mul, zero_mul, add_zero]; exact hMatch_R t ht,
                      by dsimp [H_stage2, γ_mid1]; rw [sub_self, zero_mul, one_mul, zero_add]⟩)
        (fun s hs => by
          dsimp [H_stage2]
          let u_s : ℝ := (1 - s) * (1 / 6) + s * 0
          have hus_mem : u_s ∈ Set.Icc u_b0 (u_b0 + 8) :=
            hConv_Icc hs (by linarith [hub0_lt0]) (by linarith [h6_lt_ub8])
              (le_of_lt hub0_lt0) (by linarith [h6_lt_ub8])
          have h0 : (1 - s) * ψ8_R 0 + s * (8 * 0) = u_s := by rw [hψR_0]; dsimp [u_s]; ring
          have h1 : (1 - s) * ψ8_R 1 + s * (8 * 1) = u_s + 8 := by rw [hψR_1]; dsimp [u_s]; ring
          rw [h0, h1]
          exact (hPer_K₁two 1 ⟨zero_le_one, le_rfl⟩ u_s hus_mem).symm)
        hNull_mid1

  classical
  intro N_base M_carr M_bdry O_B V F_norm σ_ori pairsLeft' pairsMid' pairsStraddle' σ_side_sel
    _hOpen hValid hσ_ori hSubL' hSubM' hSubS' hPairY hImmNorm
  let σ : ℝ := nobsSideSign σ_side_sel
  let arcPairs_cand : List (List (ℝ × ℝ) × List (ℝ × ℝ)) :=
    if σ_side_sel then pairsMid' else pairsLeft'

  
  have hσ_cases : σ = 1 ∨ σ = -1 := by
    cases σ_side_sel <;> simp [σ, nobsSideSign]
  have hσ_abs : |σ| = 1 := by
    rcases hσ_cases with h | h <;> simp [h]
  have hMk_0 : ∀ (p : ℝ × ℝ) (z : ℝ), (mkCubePt p z) 0 = p.1 := fun _ _ => rfl
  have hMk_1 : ∀ (p : ℝ × ℝ) (z : ℝ), (mkCubePt p z) 1 = p.2 := fun _ _ => rfl
  have hMk_2 : ∀ (p : ℝ × ℝ) (z : ℝ), (mkCubePt p z) 2 = z := fun _ _ => rfl
  have hMk_inj : ∀ {p q : ℝ × ℝ}, mkCubePt p 0 = mkCubePt q 0 → p = q := by
    intro p q hEq
    exact Prod.ext (congrArg (fun x : R3 => x 0) hEq) (congrArg (fun x : R3 => x 1) hEq)
  have hMk_in_cube : ∀ {p : ℝ × ℝ} {z : ℝ},
      p ∈ closedSquare2 1 → |z| ≤ 1 → mkCubePt p z ∈ closedCube3 1 := by
    intro p z hp hz i
    fin_cases i
    · exact hp.1
    · exact hp.2
    · exact hz

  have hCutoff_bounds : ∀ (ρ₀ x₀ : ℝ),
      0 ≤ nobsCollarCutoff σ ρ₀ x₀ ∧ nobsCollarCutoff σ ρ₀ x₀ ≤ 1 := by
    intro ρ₀ x₀
    exact ⟨le_max_left 0 _, max_le (by norm_num) (min_le_left 1 _)⟩
  have hCutoff_eq_zero : ∀ {ρ₀ x₀ : ℝ}, 0 < ρ₀ → ρ₀ ≤ σ * (x₀ + 1 / 2) →
      nobsCollarCutoff σ ρ₀ x₀ = 0 := by
    intro ρ₀ x₀ hρ₀ hge
    have hρ2 : 0 < ρ₀ / 2 := by linarith
    have hdiv : 2 ≤ (σ * (x₀ + 1 / 2)) / (ρ₀ / 2) :=
      (le_div_iff₀ hρ2).mpr (by linarith)
    have hle0 : min 1 (2 - (σ * (x₀ + 1 / 2)) / (ρ₀ / 2)) ≤ 0 :=
      le_trans (min_le_right 1 _) (by linarith)
    exact max_eq_left hle0

  have hShear_0 : ∀ (ρ₀ s_star ε : ℝ) (x : R3),
      (nobsCollarShear3 σ ρ₀ s_star ε x) 0 = x 0 := fun _ _ _ _ => rfl
  have hShear_1 : ∀ (ρ₀ s_star ε : ℝ) (x : R3),
      (nobsCollarShear3 σ ρ₀ s_star ε x) 1 = x 1 := fun _ _ _ _ => rfl
  have hShear_2 : ∀ (ρ₀ s_star ε : ℝ) (x : R3),
      (nobsCollarShear3 σ ρ₀ s_star ε x) 2 =
        s_star * nobsCollarCutoff σ ρ₀ (x 0) + ε * x 2 := fun _ _ _ _ => rfl
  have hShear_mk0_far : ∀ {ρ₀ s_star ε : ℝ} {p : ℝ × ℝ},
      0 < ρ₀ → ρ₀ ≤ σ * (p.1 + 1 / 2) →
      nobsCollarShear3 σ ρ₀ s_star ε (mkCubePt p 0) = mkCubePt p 0 := by
    intro ρ₀ s_star ε p hρ₀ hge
    have hcut : nobsCollarCutoff σ ρ₀ p.1 = 0 :=
      hCutoff_eq_zero hρ₀ hge
    ext i
    fin_cases i <;> simp [nobsCollarShear3, mkCubePt, BraidClosure.mkR3, hcut]

  have hShear_cont : ∀ (ρ₀ s_star ε : ℝ), Continuous (nobsCollarShear3 σ ρ₀ s_star ε) := by
    intro ρ₀ s_star ε
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    have hCoord : ∀ j : Fin 3, Continuous (fun x : R3 => x j) :=
      fun j => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j
    have hCutCont : Continuous (fun x : R3 => nobsCollarCutoff σ ρ₀ (x 0)) := by
      unfold nobsCollarCutoff
      exact continuous_const.max
        (continuous_const.min
          (continuous_const.sub
            (((continuous_const.mul ((hCoord 0).add continuous_const))).div_const (ρ₀ / 2))))
    fin_cases i <;> dsimp [nobsCollarShear3, BraidClosure.mkR3]
    · exact hCoord 0
    · exact hCoord 1
    · exact (continuous_const.mul hCutCont).add (continuous_const.mul (hCoord 2))

  have hShear_z_le : ∀ {ρ₀ s_star ε B : ℝ} {x : R3},
      0 < s_star → 0 < ε → s_star + ε ≤ B → |x 2| ≤ 1 →
      |(nobsCollarShear3 σ ρ₀ s_star ε x) 2| ≤ B := by
    intro ρ₀ s_star ε B x hs_pos hε_pos hsum hx2
    rw [hShear_2]
    obtain ⟨hc0, hc1⟩ := hCutoff_bounds ρ₀ (x 0)
    have h1 : |s_star * nobsCollarCutoff σ ρ₀ (x 0)| ≤ s_star := by
      rw [abs_of_nonneg (mul_nonneg (le_of_lt hs_pos) hc0)]
      nlinarith
    have h2 : |ε * x 2| ≤ ε := by
      rw [abs_mul, abs_of_pos hε_pos]
      nlinarith [abs_nonneg (x 2)]
    exact le_trans (abs_add_le _ _) (by linarith)

  have hShear_maps : ∀ {ρ₀ s_star ε : ℝ},
      0 < s_star → 0 < ε → s_star + ε ≤ 1 →
      Set.MapsTo (nobsCollarShear3 σ ρ₀ s_star ε) (closedCube3 1) (closedCube3 1) := by
    intro ρ₀ s_star ε hs_pos hε_pos hsum x hx i
    fin_cases i
    · exact hx 0
    · exact hx 1
    · exact hShear_z_le hs_pos hε_pos hsum (hx 2)

  have hShear_inj : ∀ {ρ₀ s_star ε : ℝ},
      0 < ε → Function.Injective (nobsCollarShear3 σ ρ₀ s_star ε) := by
    intro ρ₀ s_star ε hε x₁ x₂ hEq
    have h0 : x₁ 0 = x₂ 0 := by
      rw [← hShear_0 ρ₀ s_star ε x₁, hEq, hShear_0]
    have h1 : x₁ 1 = x₂ 1 := by
      rw [← hShear_1 ρ₀ s_star ε x₁, hEq, hShear_1]
    have h2 : s_star * nobsCollarCutoff σ ρ₀ (x₁ 0) + ε * x₁ 2 =
        s_star * nobsCollarCutoff σ ρ₀ (x₂ 0) + ε * x₂ 2 := by
      rw [← hShear_2 ρ₀ s_star ε x₁, hEq, hShear_2]
    rw [h0] at h2
    have h2' : x₁ 2 = x₂ 2 := mul_left_cancel₀ (ne_of_gt hε) (add_left_cancel h2)
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2'

  have hClamp_lip : ∀ a b : ℝ, |max (0 : ℝ) (min 1 a) - max (0 : ℝ) (min 1 b)| ≤ |a - b| := by
    have hMin_lip : ∀ a b : ℝ, |min (1 : ℝ) a - min 1 b| ≤ |a - b| := by
      intro a b
      rcases le_total (1 : ℝ) a with ha | ha <;> rcases le_total (1 : ℝ) b with hb | hb
      · simp only [min_eq_left ha, min_eq_left hb, sub_self, abs_zero]
        exact abs_nonneg _
      · simp only [min_eq_left ha, min_eq_right hb]
        rw [abs_le]
        exact ⟨by linarith [le_abs_self (a - b), neg_le_abs (a - b)],
               by linarith [le_abs_self (a - b), neg_le_abs (a - b)]⟩
      · simp only [min_eq_right ha, min_eq_left hb]
        rw [abs_le]
        exact ⟨by linarith [le_abs_self (a - b), neg_le_abs (a - b)],
               by linarith [le_abs_self (a - b), neg_le_abs (a - b)]⟩
      · simp only [min_eq_right ha, min_eq_right hb]
        exact le_rfl
    have hMax_lip : ∀ u v : ℝ, |max (0 : ℝ) u - max 0 v| ≤ |u - v| := by
      intro u v
      rcases le_total (0 : ℝ) u with hu | hu <;> rcases le_total (0 : ℝ) v with hv | hv
      · simp only [max_eq_right hu, max_eq_right hv]
        exact le_rfl
      · simp only [max_eq_right hu, max_eq_left hv]
        rw [abs_le]
        exact ⟨by linarith [le_abs_self (u - v), neg_le_abs (u - v)],
               by linarith [le_abs_self (u - v), neg_le_abs (u - v)]⟩
      · simp only [max_eq_left hu, max_eq_right hv]
        rw [abs_le]
        exact ⟨by linarith [le_abs_self (u - v), neg_le_abs (u - v)],
               by linarith [le_abs_self (u - v), neg_le_abs (u - v)]⟩
      · simp only [max_eq_left hu, max_eq_left hv, sub_self, abs_zero]
        exact abs_nonneg _
    intro a b
    exact le_trans (hMax_lip _ _) (hMin_lip a b)

  have hShear_lip3 : ∀ {ρ₀ s_star ε : ℝ},
      0 < ρ₀ → 0 < s_star → 2 * s_star ≤ ρ₀ → ε ∈ Set.Ioo (0 : ℝ) 1 →
      ∀ x₁ x₂ : R3,
        ‖nobsCollarShear3 σ ρ₀ s_star ε x₁ - nobsCollarShear3 σ ρ₀ s_star ε x₂‖ ≤
          3 * ‖x₁ - x₂‖ := by
    intro ρ₀ s_star ε hρ₀ hs_pos h2s hε x₁ x₂
    let y₁ := nobsCollarShear3 σ ρ₀ s_star ε x₁
    let y₂ := nobsCollarShear3 σ ρ₀ s_star ε x₂
    let d := ‖x₁ - x₂‖
    have hd_nonneg : 0 ≤ d := norm_nonneg _
    have hCoord_le : ∀ i : Fin 3, |x₁ i - x₂ i| ≤ d := by
      intro i
      have h := PiLp.norm_apply_le (x₁ - x₂) i
      rw [Real.norm_eq_abs] at h
      exact h
    have hρ2_pos : 0 < ρ₀ / 2 := by linarith
    let a₁ : ℝ := 2 - (σ * (x₁ 0 + 1 / 2)) / (ρ₀ / 2)
    let a₂ : ℝ := 2 - (σ * (x₂ 0 + 1 / 2)) / (ρ₀ / 2)
    have ha_diff : a₁ - a₂ = -(σ * (x₁ 0 - x₂ 0)) / (ρ₀ / 2) := by
      dsimp only [a₁, a₂]
      ring
    have ha_abs : |a₁ - a₂| = |x₁ 0 - x₂ 0| / (ρ₀ / 2) := by
      rw [ha_diff, abs_div, abs_neg, abs_mul, hσ_abs, one_mul, abs_of_pos hρ2_pos]
    have hCut_diff :
        |s_star * nobsCollarCutoff σ ρ₀ (x₁ 0) - s_star * nobsCollarCutoff σ ρ₀ (x₂ 0)| ≤
          |x₁ 0 - x₂ 0| := by
      rw [← mul_sub, abs_mul, abs_of_pos hs_pos]
      have h1 : s_star * |nobsCollarCutoff σ ρ₀ (x₁ 0) - nobsCollarCutoff σ ρ₀ (x₂ 0)| ≤
          s_star * |a₁ - a₂| :=
        mul_le_mul_of_nonneg_left (hClamp_lip a₁ a₂) (le_of_lt hs_pos)
      rw [ha_abs] at h1
      have hratio : s_star / (ρ₀ / 2) ≤ 1 := (div_le_one hρ2_pos).mpr (by linarith)
      have h2 : s_star * (|x₁ 0 - x₂ 0| / (ρ₀ / 2)) ≤ 1 * |x₁ 0 - x₂ 0| := by
        rw [show s_star * (|x₁ 0 - x₂ 0| / (ρ₀ / 2)) =
          (s_star / (ρ₀ / 2)) * |x₁ 0 - x₂ 0| by ring]
        exact mul_le_mul_of_nonneg_right hratio (abs_nonneg _)
      linarith
    have hy2_diff : |y₁ 2 - y₂ 2| ≤ 2 * d := by
      have hEq2 : y₁ 2 - y₂ 2 =
          (s_star * nobsCollarCutoff σ ρ₀ (x₁ 0) - s_star * nobsCollarCutoff σ ρ₀ (x₂ 0)) +
          ε * (x₁ 2 - x₂ 2) := by
        dsimp only [y₁, y₂]
        rw [hShear_2, hShear_2]
        ring
      rw [hEq2]
      have hε_part : |ε * (x₁ 2 - x₂ 2)| ≤ d := by
        rw [abs_mul, abs_of_pos hε.1]
        have hc2 := hCoord_le 2
        nlinarith [hε.2, abs_nonneg (x₁ 2 - x₂ 2)]
      have hc0 := hCoord_le 0
      exact le_trans (abs_add_le _ _) (by linarith)
    have hsq_y : ‖y₁ - y₂‖ ^ 2 = ∑ i : Fin 3, ‖(y₁ - y₂).ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) _
    have hsq_x : d ^ 2 = ∑ i : Fin 3, ‖(x₁ - x₂).ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) _
    rw [Fin.sum_univ_three] at hsq_y hsq_x
    have hyc0 : ‖(y₁ - y₂).ofLp 0‖ ^ 2 = (x₁ 0 - x₂ 0) ^ 2 := by
      change |y₁ 0 - y₂ 0| ^ 2 = (x₁ 0 - x₂ 0) ^ 2
      dsimp only [y₁, y₂]; rw [hShear_0, hShear_0, sq_abs]
    have hyc1 : ‖(y₁ - y₂).ofLp 1‖ ^ 2 = (x₁ 1 - x₂ 1) ^ 2 := by
      change |y₁ 1 - y₂ 1| ^ 2 = (x₁ 1 - x₂ 1) ^ 2
      dsimp only [y₁, y₂]; rw [hShear_1, hShear_1, sq_abs]
    have hyc2 : ‖(y₁ - y₂).ofLp 2‖ ^ 2 = |y₁ 2 - y₂ 2| ^ 2 := by
      change |y₁ 2 - y₂ 2| ^ 2 = |y₁ 2 - y₂ 2| ^ 2; rfl
    have hxc0 : ‖(x₁ - x₂).ofLp 0‖ ^ 2 = (x₁ 0 - x₂ 0) ^ 2 := by
      change |x₁ 0 - x₂ 0| ^ 2 = (x₁ 0 - x₂ 0) ^ 2; exact sq_abs _
    have hxc1 : ‖(x₁ - x₂).ofLp 1‖ ^ 2 = (x₁ 1 - x₂ 1) ^ 2 := by
      change |x₁ 1 - x₂ 1| ^ 2 = (x₁ 1 - x₂ 1) ^ 2; exact sq_abs _
    have hxc2 : ‖(x₁ - x₂).ofLp 2‖ ^ 2 = (x₁ 2 - x₂ 2) ^ 2 := by
      change |x₁ 2 - x₂ 2| ^ 2 = (x₁ 2 - x₂ 2) ^ 2; exact sq_abs _
    rw [hyc0, hyc1, hyc2] at hsq_y
    rw [hxc0, hxc1, hxc2] at hsq_x
    have hy2_sq : |y₁ 2 - y₂ 2| ^ 2 ≤ 4 * d ^ 2 := by
      nlinarith [abs_nonneg (y₁ 2 - y₂ 2)]
    have hx2_nonneg : 0 ≤ (x₁ 2 - x₂ 2) ^ 2 := sq_nonneg _
    have hnorm_sq_le : ‖y₁ - y₂‖ ^ 2 ≤ (3 * d) ^ 2 := by nlinarith
    nlinarith [norm_nonneg (y₁ - y₂)]

  
  have hImmNorm_copy := hImmNorm
  rcases hImmNorm with ⟨hCont_F, hMaps_F, ⟨cells_F, hPart_F, hAff_F⟩, hProp_F, hRim_F, _hEss_F,
    ⟨r_loc, hr_loc, hLocInj_F, hSingCov_F⟩, hNoTriple_F, _hCir_F, hArc_F, hPW_F, _hSingEq_F⟩

  
  obtain ⟨ρ₁, ρ₀, η_out, η_in, ε₀, σ_side, cells_X₂, Φ₂₁,
      hρ₁, hρ₀, hη_in, hη_le, hη_out_le, hε₀, hε₀_le, hσ_side,
      hCandSep, hExtSing, hInj_X1, hInj_X2, hFarSep, hCollarFarSep,
      hPart_X2, hPA_Φ21, hInj_Φ21, hMaps_Φ21, hEqF_Φ21, hId_Φ21, hY_Φ21, hSign_Φ21⟩ :=
    zh_nobs_arc_separation_and_collar_pa_pullback N_base O_B M_bdry V F_norm σ_ori
      pairsLeft' pairsMid' pairsStraddle' σ_side_sel
      hσ_ori hSubL' hSubM' hSubS' hPairY hImmNorm_copy

  let X₁ : Set R3 := {x : R3 | x ∈ closedCube3 1 ∧ 1 / 2 - ρ₁ ≤ x 0 ∧ |x 2| ≤ η_out}
  let X₁_in : Set R3 := {x : R3 | x ∈ closedCube3 1 ∧ 1 / 2 - ρ₁ / 2 ≤ x 0 ∧ |x 2| ≤ η_in}
  let X₂ : Set R3 := {x : R3 | x ∈ closedCube3 1 ∧ (x 0, x 1) ∈ nobsCollar2D σ ρ₀ ∧ |x 2| ≤ ε₀}

  have hBounds_Φ21_s5 : ∀ x ∈ X₂,
      |(Φ₂₁ x) 2| ≤ η_out ∧ (Φ₂₁ x) 0 ∈ Set.Icc (1 / 2 - ρ₁ / 2) (3 / 4) :=
    fun x hx => ⟨(hMaps_Φ21 x hx).1.2.2, (hMaps_Φ21 x hx).2⟩

  
  obtain ⟨s_star, ε, δ₀, x_bot, x_top, D_lid, W_keep, cells_lid, cells_keep, Ψ_cap,
      hs_pos, hε_pos, hsε_le_ε0, h2s_le_ρ0, hδ₀_pos, _h4sε_lt, _hδ₀_le_ηin,
      hx_bot_pos, hx_bot_le, hx_top_pos, hx_top_le,
      hClosed_D, hClosed_W, hUnion_DW, hDisj_intDW,
      hPart_D, hPart_W, hD_x0_le, hDisc_in_D_diff_W,
      hPA_cap, hInj_cap, hCap_bounds, hCap_bdry_iff,
      hSeam_eq, hCross_inj, hKeep_z_ne0, hPerim_D, hLid_bdry_trace⟩ :=
    nobs_inplace_collar_offset_lid_cap σ_side_sel σ_ori ρ₁ ρ₀ η_out η_in ε₀ σ_side cells_X₂ Φ₂₁
      hσ_ori hρ₁ hρ₀ hη_in hη_le hη_out_le hε₀ hε₀_le hσ_side
      hPart_X2 hPA_Φ21 hInj_Φ21 hBounds_Φ21_s5 hId_Φ21 hY_Φ21 hSign_Φ21

  
  let F_cand : R3 → (Fin V.n → ℝ) := fun x =>
    if x ∈ D_lid then F_norm (Ψ_cap x) else F_norm (nobsCollarShear3 σ ρ₀ s_star ε x)

  have hsε_le_half : s_star + ε ≤ 1 / 2 := by linarith
  have hsε_le_one : s_star + ε ≤ 1 := by linarith
  have hε_Ioo1 : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε_pos, by linarith⟩
  have hW_sub_cube : W_keep ⊆ closedCube3 1 := by
    intro x hx
    rw [← hUnion_DW]
    exact Or.inr hx

  have hCap_in_X1in : ∀ x ∈ D_lid, Ψ_cap x ∈ X₁_in := by
    intro x hx
    obtain ⟨h0_Icc, h1_abs, h2_abs, _⟩ := hCap_bounds x hx
    have hcube : Ψ_cap x ∈ closedCube3 1 := by
      intro i
      fin_cases i
      · change |(Ψ_cap x) 0| ≤ 1
        exact abs_le.mpr ⟨by linarith [hρ₁.1, hρ₁.2, h0_Icc.1], h0_Icc.2⟩
      · change |(Ψ_cap x) 1| ≤ 1
        exact h1_abs
      · change |(Ψ_cap x) 2| ≤ 1
        exact le_trans h2_abs (le_trans hη_le (by linarith [hη_out_le]))
    exact ⟨hcube, h0_Icc.1, h2_abs⟩
  have hX1in_sub_X1 : X₁_in ⊆ X₁ := by
    intro z ⟨hzc, hz0, hz2⟩
    exact ⟨hzc, by linarith [hρ₁.1], le_trans hz2 hη_le⟩
  have hCap_in_X1 : ∀ x ∈ D_lid, Ψ_cap x ∈ X₁ :=
    fun x hx => hX1in_sub_X1 (hCap_in_X1in x hx)
  have hCap_maps_cube : Set.MapsTo Ψ_cap D_lid (closedCube3 1) :=
    fun x hx => (hCap_in_X1 x hx).1

  have hShear_in_X2 : ∀ x ∈ closedCube3 1, (x 0, x 1) ∈ nobsCollar2D σ ρ₀ →
      nobsCollarShear3 σ ρ₀ s_star ε x ∈ X₂ := by
    intro x hx hcol
    exact ⟨hShear_maps hs_pos hε_pos hsε_le_one hx, hcol,
      hShear_z_le hs_pos hε_pos hsε_le_ε0 (hx 2)⟩

  have hEqOn_D : Set.EqOn F_cand (fun x => F_norm (Ψ_cap x)) D_lid := by
    intro x hx
    dsimp only [F_cand]
    simp only [hx, ↓reduceIte]

  have hEqOn_W : Set.EqOn F_cand
      (fun x => F_norm (nobsCollarShear3 σ ρ₀ s_star ε x)) W_keep := by
    intro x hx
    by_cases hD : x ∈ D_lid
    · obtain ⟨hsh_X2, hΨ_eq⟩ := hSeam_eq x ⟨hD, hx⟩
      dsimp only [F_cand]
      simp only [hD, ↓reduceIte]
      rw [hΨ_eq, hEqF_Φ21 _ hsh_X2]
    · dsimp only [F_cand]
      simp only [hD, ↓reduceIte]

  
  have hCont_on_D : ContinuousOn F_cand D_lid :=
    (hCont_F.comp hPA_cap.1 hCap_maps_cube).congr hEqOn_D
  have hCont_on_W : ContinuousOn F_cand W_keep := by
    have hMaps_W : Set.MapsTo (nobsCollarShear3 σ ρ₀ s_star ε) W_keep (closedCube3 1) :=
      fun x hx => hShear_maps hs_pos hε_pos hsε_le_one (hW_sub_cube hx)
    exact (hCont_F.comp (hShear_cont ρ₀ s_star ε).continuousOn hMaps_W).congr hEqOn_W
  have hCont_cand : ContinuousOn F_cand (closedCube3 1) := by
    rw [← hUnion_DW]
    exact hCont_on_D.union_of_isClosed hCont_on_W hClosed_D hClosed_W

  have hMaps_cand : Set.MapsTo F_cand (closedCube3 1) V.carrier := by
    intro x hx
    by_cases hD : x ∈ D_lid
    · rw [hEqOn_D hD]
      exact hMaps_F (hCap_maps_cube hD)
    · dsimp only [F_cand]
      simp only [hD, ↓reduceIte]
      exact hMaps_F (hShear_maps hs_pos hε_pos hsε_le_one hx)

  
  have hCells_cand : ∃ cells_cand : List PolyCell3,
      IsPolyCellPartition (closedCube3 1) cells_cand ∧
      ∀ H ∈ cells_cand,
        (∃ A : R3 →ᵃ[ℝ] (Fin V.n → ℝ), Set.EqOn F_cand A (polyCellSet H)) ∧
        (∃ t ∈ V.tets, F_cand '' (polyCellSet H) ⊆ simplexCarrier V.n (tetFinset t)) :=
    nobs_pasted_bicollar_cell_partition (zhToDummyCombMan V) F_norm F_cand σ ρ₀ s_star ε
      D_lid W_keep cells_F cells_lid cells_keep Ψ_cap
      hσ_cases hρ₀.1 hs_pos hε_pos hsε_le_one hCont_cand hPart_F hAff_F
      hUnion_DW hDisj_intDW hPart_D hPart_W hPA_cap hCap_maps_cube hEqOn_D hEqOn_W

  
  have hProp_cand : ∀ x ∈ closedCube3 1,
      F_cand x ∈ V.bdryCarrier ↔ max (|x 0|) (|x 1|) = 1 := by
    intro x hx
    by_cases hD : x ∈ D_lid
    · rw [hEqOn_D hD, hProp_F (Ψ_cap x) (hCap_maps_cube hD)]
      exact hCap_bdry_iff x hD
    · dsimp only [F_cand]
      simp only [hD, ↓reduceIte]
      exact hProp_F _ (hShear_maps hs_pos hε_pos hsε_le_one hx)

  have hRim_cand : ∀ x ∈ closedCube3 1, max (|x 0|) (|x 1|) = 1 →
      F_cand x ∉ V.newBdryCarrier ∧ V.baseMap (F_cand x) ∈ O_B := by
    intro x hx hmax
    by_cases hD : x ∈ D_lid
    · rw [hEqOn_D hD]
      exact hRim_F (Ψ_cap x) (hCap_maps_cube hD) ((hCap_bdry_iff x hD).mpr hmax)
    · dsimp only [F_cand]
      simp only [hD, ↓reduceIte]
      exact hRim_F _ (hShear_maps hs_pos hε_pos hsε_le_one hx) hmax

  
  let r'_0 : ℝ := min (r_loc / 3) (ρ₀ / 4)
  have hr'_0_pos : 0 < r'_0 := lt_min (by linarith) (by linarith [hρ₀.1])

  have hNotD_pos_side : ∀ {x : R3}, x ∈ closedCube3 1 → x ∉ D_lid →
      x ∈ W_keep ∧ 0 < σ * (x 0 + 1 / 2) := by
    intro x hx hnotD
    have hxW : x ∈ W_keep := by
      have hU := hx
      rw [← hUnion_DW] at hU
      rcases hU with hD | hW
      · exact absurd hD hnotD
      · exact hW
    have hpos : 0 < σ * (x 0 + 1 / 2) := by
      by_contra hle
      exact hnotD (hDisc_in_D_diff_W x hx (not_lt.mp hle)).1
    exact ⟨hxW, hpos⟩

  have hCross_loc : ∀ x₁ ∈ D_lid, ∀ x₂ ∈ closedCube3 1, x₂ ∉ D_lid →
      ‖x₁ - x₂‖ < r'_0 → F_cand x₁ = F_cand x₂ → x₁ = x₂ := by
    intro x₁ hx₁D x₂ hx₂_cube hx₂notD hdist hFeq
    obtain ⟨hx₂W, hx₂_pos⟩ := hNotD_pos_side hx₂_cube hx₂notD
    have hx₁_le : σ * (x₁ 0 + 1 / 2) ≤ ρ₀ / 4 := hD_x0_le x₁ hx₁D
    have hc0 : |x₂ 0 - x₁ 0| ≤ ‖x₁ - x₂‖ := by
      rw [norm_sub_rev]
      have h := PiLp.norm_apply_le (x₂ - x₁) 0
      rw [Real.norm_eq_abs] at h
      exact h
    have hdiff_lt : |σ * (x₂ 0 + 1 / 2) - σ * (x₁ 0 + 1 / 2)| < ρ₀ / 4 := by
      rw [show σ * (x₂ 0 + 1 / 2) - σ * (x₁ 0 + 1 / 2) = σ * (x₂ 0 - x₁ 0) by ring,
        abs_mul, hσ_abs, one_mul]
      exact lt_of_le_of_lt hc0 (lt_of_lt_of_le hdist (min_le_right _ _))
    have hx₂_le_ρ0 : σ * (x₂ 0 + 1 / 2) ≤ ρ₀ := by
      linarith [(abs_lt.mp hdiff_lt).2, hρ₀.1]
    have hx₂_col : (x₂ 0, x₂ 1) ∈ nobsCollar2D σ ρ₀ :=
      ⟨⟨hx₂_cube 0, hx₂_cube 1⟩, le_of_lt hx₂_pos, hx₂_le_ρ0⟩
    have hsh_X2 : nobsCollarShear3 σ ρ₀ s_star ε x₂ ∈ X₂ :=
      hShear_in_X2 x₂ hx₂_cube hx₂_col
    have hF_eq : F_norm (Ψ_cap x₁) = F_norm (Φ₂₁ (nobsCollarShear3 σ ρ₀ s_star ε x₂)) :=
      (hEqOn_D hx₁D).symm.trans (hFeq.trans ((hEqOn_W hx₂W).trans (hEqF_Φ21 _ hsh_X2).symm))
    have hΨ_eq : Ψ_cap x₁ = Φ₂₁ (nobsCollarShear3 σ ρ₀ s_star ε x₂) :=
      hInj_X1 (hCap_in_X1 x₁ hx₁D) (hMaps_Φ21 _ hsh_X2).1 hF_eq
    exact hCross_inj x₁ hx₁D x₂ hx₂W hx₂_col hΨ_eq

  have hLocInj0 : ∀ x₁ ∈ closedCube3 1, ∀ x₂ ∈ closedCube3 1,
      ‖x₁ - x₂‖ < r'_0 → F_cand x₁ = F_cand x₂ → x₁ = x₂ := by
    intro x₁ hx₁ x₂ hx₂ hdist hFeq
    by_cases hD₁ : x₁ ∈ D_lid <;> by_cases hD₂ : x₂ ∈ D_lid
    · rw [hEqOn_D hD₁, hEqOn_D hD₂] at hFeq
      exact hInj_cap hD₁ hD₂ (hInj_X1 (hCap_in_X1 x₁ hD₁) (hCap_in_X1 x₂ hD₂) hFeq)
    · exact hCross_loc x₁ hD₁ x₂ hx₂ hD₂ hdist hFeq
    · rw [norm_sub_rev] at hdist
      exact (hCross_loc x₂ hD₂ x₁ hx₁ hD₁ hdist hFeq.symm).symm
    · dsimp only [F_cand] at hFeq
      simp only [hD₁, hD₂, ↓reduceIte] at hFeq
      have hlt_rloc3 : ‖x₁ - x₂‖ < r_loc / 3 := lt_of_lt_of_le hdist (min_le_left _ _)
      have hsh_lt : ‖nobsCollarShear3 σ ρ₀ s_star ε x₁ - nobsCollarShear3 σ ρ₀ s_star ε x₂‖ < r_loc :=
        lt_of_le_of_lt (hShear_lip3 hρ₀.1 hs_pos h2s_le_ρ0 hε_Ioo1 x₁ x₂) (by linarith)
      have hsh_eq : nobsCollarShear3 σ ρ₀ s_star ε x₁ = nobsCollarShear3 σ ρ₀ s_star ε x₂ :=
        hLocInj_F _ (hShear_maps hs_pos hε_pos hsε_le_one hx₁)
          _ (hShear_maps hs_pos hε_pos hsε_le_one hx₂) hsh_lt hFeq
      exact hShear_inj hε_pos hsh_eq

  let r'_loc : ℝ := r'_0 / 2
  have hr'_loc_pos : 0 < r'_loc := by dsimp [r'_loc]; linarith
  have hLocInj_cand : ∀ x₁ ∈ closedCube3 1, ∀ x₂ ∈ closedCube3 1,
      ‖x₁ - x₂‖ < r'_loc → F_cand x₁ = F_cand x₂ → x₁ = x₂ :=
    fun x₁ hx₁ x₂ hx₂ hlt hEq =>
      hLocInj0 x₁ hx₁ x₂ hx₂ (lt_trans hlt (by dsimp [r'_loc]; linarith)) hEq

  
  have hFar_not_D : ∀ {r : ℝ × ℝ}, ρ₀ < σ * (r.1 + 1 / 2) → mkCubePt r 0 ∉ D_lid := by
    intro r hr hD
    have hle := hD_x0_le (mkCubePt r 0) hD
    rw [hMk_0] at hle
    linarith [hρ₀.1]

  have hFar_eq_Fnorm : ∀ {r : ℝ × ℝ}, ρ₀ < σ * (r.1 + 1 / 2) →
      F_cand (mkCubePt r 0) = F_norm (mkCubePt r 0) := by
    intro r hr
    have hnotD : mkCubePt r 0 ∉ D_lid := hFar_not_D hr
    dsimp only [F_cand]
    simp only [hnotD, ↓reduceIte]
    rw [hShear_mk0_far hρ₀.1 (le_of_lt hr)]

  have hNoLidSing : ∀ p ∈ closedSquare2 1, ∀ q ∈ closedSquare2 1,
      mkCubePt p 0 ∈ D_lid → F_cand (mkCubePt p 0) = F_cand (mkCubePt q 0) → p = q := by
    intro p _hp q hq hpD hFeq
    by_cases hqD : mkCubePt q 0 ∈ D_lid
    · rw [hEqOn_D hpD, hEqOn_D hqD] at hFeq
      exact hMk_inj (hInj_cap hpD hqD (hInj_X1 (hCap_in_X1 _ hpD) (hCap_in_X1 _ hqD) hFeq))
    · exfalso
      have hq_cube : mkCubePt q 0 ∈ closedCube3 1 := hMk_in_cube hq (by norm_num)
      obtain ⟨hqW, hq_pos⟩ := hNotD_pos_side hq_cube hqD
      rw [hMk_0] at hq_pos
      rcases le_or_gt (σ * (q.1 + 1 / 2)) ρ₀ with hq_le | hq_gt
      · have hq_col : q ∈ nobsCollar2D σ ρ₀ := ⟨hq, le_of_lt hq_pos, hq_le⟩
        have hsh_X2 : nobsCollarShear3 σ ρ₀ s_star ε (mkCubePt q 0) ∈ X₂ :=
          hShear_in_X2 (mkCubePt q 0) hq_cube hq_col
        have hF_eq : F_norm (Ψ_cap (mkCubePt p 0)) =
            F_norm (Φ₂₁ (nobsCollarShear3 σ ρ₀ s_star ε (mkCubePt q 0))) :=
          (hEqOn_D hpD).symm.trans (hFeq.trans ((hEqOn_W hqW).trans (hEqF_Φ21 _ hsh_X2).symm))
        have hΨ_eq : Ψ_cap (mkCubePt p 0) = Φ₂₁ (nobsCollarShear3 σ ρ₀ s_star ε (mkCubePt q 0)) :=
          hInj_X1 (hCap_in_X1 _ hpD) (hMaps_Φ21 _ hsh_X2).1 hF_eq
        have hpq := hCross_inj (mkCubePt p 0) hpD (mkCubePt q 0) hqW hq_col hΨ_eq
        exact hqD (hpq ▸ hpD)
      · have hF_eq : F_norm (Ψ_cap (mkCubePt p 0)) = F_norm (mkCubePt q 0) :=
          (hEqOn_D hpD).symm.trans (hFeq.trans (hFar_eq_Fnorm hq_gt))
        rcases le_or_gt (1 / 2 - ρ₁) q.1 with hq_x1 | hq_far
        · have hq_in_X1 : mkCubePt q 0 ∈ X₁ :=
            ⟨hq_cube, hq_x1, by rw [hMk_2, abs_zero]; linarith [hη_in, hη_le]⟩
          have hΨ_eq : Ψ_cap (mkCubePt p 0) = mkCubePt q 0 :=
            hInj_X1 (hCap_in_X1 _ hpD) hq_in_X1 hF_eq
          have hz0 : (Ψ_cap (mkCubePt p 0)) 2 = 0 := by rw [hΨ_eq, hMk_2]
          have hht := (hCap_bounds (mkCubePt p 0) hpD).2.2.2
          rw [hz0, mul_zero] at hht
          linarith [hδ₀_pos]
        · exact hFarSep q hq (le_of_lt hq_gt) (le_of_lt hq_far)
            ⟨Ψ_cap (mkCubePt p 0), hCap_in_X1in _ hpD, hF_eq⟩

  have hOnlyFarSing : ∀ p ∈ closedSquare2 1, ∀ q ∈ closedSquare2 1,
      p ≠ q → F_cand (mkCubePt p 0) = F_cand (mkCubePt q 0) →
      ρ₀ < σ * (p.1 + 1 / 2) := by
    intro p hp q hq hpq hFeq
    by_contra hle
    have hp_le : σ * (p.1 + 1 / 2) ≤ ρ₀ := not_lt.mp hle
    by_cases hpD : mkCubePt p 0 ∈ D_lid
    · exact hpq (hNoLidSing p hp q hq hpD hFeq)
    · by_cases hqD : mkCubePt q 0 ∈ D_lid
      · exact hpq (hNoLidSing q hq p hp hqD hFeq.symm).symm
      · have hp_cube : mkCubePt p 0 ∈ closedCube3 1 := hMk_in_cube hp (by norm_num)
        have hq_cube : mkCubePt q 0 ∈ closedCube3 1 := hMk_in_cube hq (by norm_num)
        obtain ⟨hpW, hp_pos⟩ := hNotD_pos_side hp_cube hpD
        obtain ⟨_hqW, hq_pos⟩ := hNotD_pos_side hq_cube hqD
        rw [hMk_0] at hp_pos hq_pos
        have hp_col : p ∈ nobsCollar2D σ ρ₀ := ⟨hp, le_of_lt hp_pos, hp_le⟩
        have hxp_X2 : nobsCollarShear3 σ ρ₀ s_star ε (mkCubePt p 0) ∈ X₂ :=
          hShear_in_X2 (mkCubePt p 0) hp_cube hp_col
        rcases le_or_gt (σ * (q.1 + 1 / 2)) ρ₀ with hq_le | hq_gt
        · have hq_col : q ∈ nobsCollar2D σ ρ₀ := ⟨hq, le_of_lt hq_pos, hq_le⟩
          have hxq_X2 : nobsCollarShear3 σ ρ₀ s_star ε (mkCubePt q 0) ∈ X₂ :=
            hShear_in_X2 (mkCubePt q 0) hq_cube hq_col
          have hF_sh : F_norm (nobsCollarShear3 σ ρ₀ s_star ε (mkCubePt p 0)) =
              F_norm (nobsCollarShear3 σ ρ₀ s_star ε (mkCubePt q 0)) := by
            dsimp only [F_cand] at hFeq
            simp only [hpD, hqD, ↓reduceIte] at hFeq
            exact hFeq
          have hsh_eq := hInj_X2 hxp_X2 hxq_X2 hF_sh
          exact hpq (hMk_inj (hShear_inj hε_pos hsh_eq))
        · have hF_eq : F_norm (nobsCollarShear3 σ ρ₀ s_star ε (mkCubePt p 0)) =
              F_norm (mkCubePt q 0) := by
            have hL : F_cand (mkCubePt p 0) =
                F_norm (nobsCollarShear3 σ ρ₀ s_star ε (mkCubePt p 0)) := by
              dsimp only [F_cand]; simp only [hpD, ↓reduceIte]
            exact hL.symm.trans (hFeq.trans (hFar_eq_Fnorm hq_gt))
          rcases le_or_gt (1 / 2 - ρ₁) q.1 with hq_x1 | hq_far
          · have hq_in_X1 : mkCubePt q 0 ∈ X₁ :=
              ⟨hq_cube, hq_x1, by rw [hMk_2, abs_zero]; linarith [hη_in, hη_le]⟩
            have hF_Φ : F_norm (Φ₂₁ (nobsCollarShear3 σ ρ₀ s_star ε (mkCubePt p 0))) =
                F_norm (mkCubePt q 0) :=
              (hEqF_Φ21 _ hxp_X2).trans hF_eq
            have hΦ_eq : Φ₂₁ (nobsCollarShear3 σ ρ₀ s_star ε (mkCubePt p 0)) = mkCubePt q 0 :=
              hInj_X1 (hMaps_Φ21 _ hxp_X2).1 hq_in_X1 hF_Φ
            have hz0 : (Φ₂₁ (nobsCollarShear3 σ ρ₀ s_star ε (mkCubePt p 0))) 2 = 0 := by
              rw [hΦ_eq, hMk_2]
            exact hKeep_z_ne0 (mkCubePt p 0) hpW hp_col hz0
          · let s_p : ℝ := s_star * nobsCollarCutoff σ ρ₀ p.1
            have hs_p_Icc : s_p ∈ Set.Icc (-ε₀) ε₀ := by
              obtain ⟨hc0, hc1⟩ := hCutoff_bounds ρ₀ p.1
              have hsp_nonneg : 0 ≤ s_p := mul_nonneg (le_of_lt hs_pos) hc0
              have hsp_le : s_p ≤ s_star := by dsimp [s_p]; nlinarith
              exact ⟨by linarith [hε₀], by linarith [hε_pos, hsε_le_ε0]⟩
            have hsh_eq_mk : nobsCollarShear3 σ ρ₀ s_star ε (mkCubePt p 0) = mkCubePt p s_p := by
              ext i
              fin_cases i <;> simp [nobsCollarShear3, mkCubePt, BraidClosure.mkR3, s_p]
            rw [hsh_eq_mk] at hF_eq
            exact hCollarFarSep p hp_col q hq hq_gt (le_of_lt hq_far) s_p hs_p_Icc hF_eq

  
  have hSingCov_cand : ∀ p ∈ diskSingSet F_cand, ∀ q ∈ closedSquare2 1, q ≠ p →
      F_cand (mkCubePt p 0) = F_cand (mkCubePt q 0) →
      2 * r'_loc ≤ ‖mkCubePt p 0 - mkCubePt q 0‖ ∧
      ∀ r₁ : ℝ, 0 < r₁ →
        ∃ δ : ℝ, 0 < δ ∧ ∀ q' ∈ closedSquare2 1, ∀ s : ℝ,
          |s| ≤ 1 → ‖mkCubePt q' s - mkCubePt q 0‖ < δ →
          ∃ x₁ ∈ closedCube3 1, ‖x₁ - mkCubePt p 0‖ < r₁ ∧ F_cand (mkCubePt q' s) = F_cand x₁ := by
    intro p hp q hq hqp hFeq
    have hp_sq : p ∈ closedSquare2 1 := hp.1
    have hp_cube : mkCubePt p 0 ∈ closedCube3 1 := hMk_in_cube hp_sq (by norm_num)
    have hq_cube : mkCubePt q 0 ∈ closedCube3 1 := hMk_in_cube hq (by norm_num)
    refine ⟨?_, ?_⟩
    · by_contra hlt
      have hlt0 : ‖mkCubePt p 0 - mkCubePt q 0‖ < r'_0 := by
        dsimp only [r'_loc] at hlt
        linarith
      exact hqp (hMk_inj (hLocInj0 _ hp_cube _ hq_cube hlt0 hFeq)).symm
    · intro r₁ hr₁
      have hp_far : ρ₀ < σ * (p.1 + 1 / 2) :=
        hOnlyFarSing p hp_sq q hq (Ne.symm hqp) hFeq
      have hq_far : ρ₀ < σ * (q.1 + 1 / 2) :=
        hOnlyFarSing q hq p hp_sq hqp hFeq.symm
      have hFeq_norm : F_norm (mkCubePt p 0) = F_norm (mkCubePt q 0) := by
        rwa [hFar_eq_Fnorm hp_far, hFar_eq_Fnorm hq_far] at hFeq
      have hp_sing_norm : p ∈ diskSingSet F_norm :=
        ⟨hp_sq, q, hq, hqp, hFeq_norm⟩
      let d_p : ℝ := σ * (p.1 + 1 / 2) - ρ₀
      let d_q : ℝ := σ * (q.1 + 1 / 2) - ρ₀
      have hd_p : 0 < d_p := by dsimp [d_p]; linarith
      have hd_q : 0 < d_q := by dsimp [d_q]; linarith
      let r_norm : ℝ := min ε (min (ε * r₁ / 2) d_p)
      have hr_norm_pos : 0 < r_norm :=
        lt_min hε_pos (lt_min (div_pos (mul_pos hε_pos hr₁) (by norm_num)) hd_p)
      obtain ⟨_, hCov_norm⟩ := hSingCov_F p hp_sing_norm q hq hqp hFeq_norm
      obtain ⟨δ_norm, hδ_norm_pos, hδ_norm⟩ := hCov_norm r_norm hr_norm_pos
      let δ : ℝ := min δ_norm d_q
      refine ⟨δ, lt_min hδ_norm_pos hd_q, ?_⟩
      intro q' hq' s hs hdist_q'
      have hq'_coord0 : |q'.1 - q.1| ≤ ‖mkCubePt q' s - mkCubePt q 0‖ := by
        have h := PiLp.norm_apply_le (mkCubePt q' s - mkCubePt q 0) 0
        rw [Real.norm_eq_abs] at h
        exact h
      have hq'_diff : |σ * (q'.1 + 1 / 2) - σ * (q.1 + 1 / 2)| < d_q := by
        rw [show σ * (q'.1 + 1 / 2) - σ * (q.1 + 1 / 2) = σ * (q'.1 - q.1) by ring,
            abs_mul, hσ_abs, one_mul]
        exact lt_of_le_of_lt hq'_coord0 (lt_of_lt_of_le hdist_q' (min_le_right _ _))
      have hq'_far : ρ₀ < σ * (q'.1 + 1 / 2) := by
        have hlo := (abs_lt.mp hq'_diff).1
        dsimp [d_q] at hlo
        linarith
      have hq'_notD : mkCubePt q' s ∉ D_lid := by
        intro hD
        have hle := hD_x0_le (mkCubePt q' s) hD
        rw [hMk_0] at hle
        linarith [hρ₀.1]
      have hcut_q' : nobsCollarCutoff σ ρ₀ q'.1 = 0 :=
        hCutoff_eq_zero hρ₀.1 (le_of_lt hq'_far)
      have hsh_q' : nobsCollarShear3 σ ρ₀ s_star ε (mkCubePt q' s) = mkCubePt q' (ε * s) := by
        ext i
        fin_cases i <;> simp [nobsCollarShear3, mkCubePt, BraidClosure.mkR3, hcut_q']
      have hFc_q' : F_cand (mkCubePt q' s) = F_norm (mkCubePt q' (ε * s)) := by
        dsimp only [F_cand]
        simp only [hq'_notD, ↓reduceIte, hsh_q']
      have hε_le1 : ε ≤ 1 := le_of_lt hε_Ioo1.2
      have hεs_abs : |ε * s| ≤ 1 := by
        rw [abs_mul, abs_of_pos hε_pos]
        calc ε * |s| ≤ 1 * 1 := mul_le_mul hε_le1 hs (abs_nonneg s) zero_le_one
          _ = 1 := one_mul 1
      have hdist_εs : ‖mkCubePt q' (ε * s) - mkCubePt q 0‖ < δ_norm := by
        have hsq1 : ‖mkCubePt q' (ε * s) - mkCubePt q 0‖ ^ 2 =
            (q'.1 - q.1) ^ 2 + (q'.2 - q.2) ^ 2 + (ε * s) ^ 2 := by
          have h := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (mkCubePt q' (ε * s) - mkCubePt q 0)
          rw [Fin.sum_univ_three] at h
          have hc0 : ‖(mkCubePt q' (ε * s) - mkCubePt q 0).ofLp 0‖ ^ 2 = (q'.1 - q.1) ^ 2 := by
            change |q'.1 - q.1| ^ 2 = (q'.1 - q.1) ^ 2; exact sq_abs _
          have hc1 : ‖(mkCubePt q' (ε * s) - mkCubePt q 0).ofLp 1‖ ^ 2 = (q'.2 - q.2) ^ 2 := by
            change |q'.2 - q.2| ^ 2 = (q'.2 - q.2) ^ 2; exact sq_abs _
          have hc2 : ‖(mkCubePt q' (ε * s) - mkCubePt q 0).ofLp 2‖ ^ 2 = (ε * s) ^ 2 := by
            change |ε * s - 0| ^ 2 = (ε * s) ^ 2; rw [sub_zero, sq_abs]
          rw [hc0, hc1, hc2] at h
          linarith
        have hsq2 : ‖mkCubePt q' s - mkCubePt q 0‖ ^ 2 =
            (q'.1 - q.1) ^ 2 + (q'.2 - q.2) ^ 2 + s ^ 2 := by
          have h := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (mkCubePt q' s - mkCubePt q 0)
          rw [Fin.sum_univ_three] at h
          have hc0 : ‖(mkCubePt q' s - mkCubePt q 0).ofLp 0‖ ^ 2 = (q'.1 - q.1) ^ 2 := by
            change |q'.1 - q.1| ^ 2 = (q'.1 - q.1) ^ 2; exact sq_abs _
          have hc1 : ‖(mkCubePt q' s - mkCubePt q 0).ofLp 1‖ ^ 2 = (q'.2 - q.2) ^ 2 := by
            change |q'.2 - q.2| ^ 2 = (q'.2 - q.2) ^ 2; exact sq_abs _
          have hc2 : ‖(mkCubePt q' s - mkCubePt q 0).ofLp 2‖ ^ 2 = s ^ 2 := by
            change |s - 0| ^ 2 = s ^ 2; rw [sub_zero, sq_abs]
          rw [hc0, hc1, hc2] at h
          linarith
        have hεs_sq : (ε * s) ^ 2 ≤ s ^ 2 := by
          have hε2 : ε ^ 2 ≤ 1 := by nlinarith [hε_pos, hε_le1]
          calc (ε * s) ^ 2 = ε ^ 2 * s ^ 2 := by ring
            _ ≤ 1 * s ^ 2 := mul_le_mul_of_nonneg_right hε2 (sq_nonneg s)
            _ = s ^ 2 := one_mul _
        have hle_norm : ‖mkCubePt q' (ε * s) - mkCubePt q 0‖ ≤ ‖mkCubePt q' s - mkCubePt q 0‖ := by
          nlinarith [norm_nonneg (mkCubePt q' (ε * s) - mkCubePt q 0),
                     norm_nonneg (mkCubePt q' s - mkCubePt q 0)]
        exact lt_of_le_of_lt hle_norm (lt_of_lt_of_le hdist_q' (min_le_left _ _))
      obtain ⟨y₁, hy₁_cube, hy₁_dist, hy₁_Feq⟩ := hδ_norm q' hq' (ε * s) hεs_abs hdist_εs
      let x₁ : R3 := BraidClosure.mkR3 (y₁ 0) (y₁ 1) (y₁ 2 / ε)
      have hx₁_0 : x₁ 0 = y₁ 0 := rfl
      have hy₁_c2 : |y₁ 2| < ε := by
        have h := PiLp.norm_apply_le (y₁ - mkCubePt p 0) 2
        rw [Real.norm_eq_abs] at h
        have h2 : |y₁ 2| ≤ ‖y₁ - mkCubePt p 0‖ := by
          change |y₁ 2 - 0| ≤ ‖y₁ - mkCubePt p 0‖ at h
          simpa only [sub_zero] using h
        exact lt_of_le_of_lt h2 (lt_of_lt_of_le hy₁_dist (min_le_left _ _))
      have hy₁_c0 : |y₁ 0 - p.1| < d_p := by
        have h := PiLp.norm_apply_le (y₁ - mkCubePt p 0) 0
        rw [Real.norm_eq_abs] at h
        have h0 : |y₁ 0 - p.1| ≤ ‖y₁ - mkCubePt p 0‖ := h
        exact lt_of_le_of_lt h0
          (lt_of_lt_of_le hy₁_dist (le_trans (min_le_right _ _) (min_le_right _ _)))
      have hx₁_cube : x₁ ∈ closedCube3 1 := by
        intro i
        fin_cases i
        · exact hy₁_cube 0
        · exact hy₁_cube 1
        · change |y₁ 2 / ε| ≤ 1
          rw [abs_div, abs_of_pos hε_pos]
          exact le_of_lt ((div_lt_one hε_pos).mpr hy₁_c2)
      have hx₁_diff : |σ * (x₁ 0 + 1 / 2) - σ * (p.1 + 1 / 2)| < d_p := by
        rw [hx₁_0, show σ * (y₁ 0 + 1 / 2) - σ * (p.1 + 1 / 2) = σ * (y₁ 0 - p.1) by ring,
            abs_mul, hσ_abs, one_mul]
        exact hy₁_c0
      have hx₁_far : ρ₀ < σ * (x₁ 0 + 1 / 2) := by
        have hlo := (abs_lt.mp hx₁_diff).1
        dsimp [d_p] at hlo
        linarith
      have hx₁_notD : x₁ ∉ D_lid := by
        intro hD
        have hle := hD_x0_le x₁ hD
        linarith [hρ₀.1]
      have hcut_x₁ : nobsCollarCutoff σ ρ₀ (x₁ 0) = 0 :=
        hCutoff_eq_zero hρ₀.1 (le_of_lt hx₁_far)
      have hsh_x₁ : nobsCollarShear3 σ ρ₀ s_star ε x₁ = y₁ := by
        ext i
        fin_cases i
        · rfl
        · rfl
        · change s_star * nobsCollarCutoff σ ρ₀ (x₁ 0) + ε * (y₁ 2 / ε) = y₁ 2
          rw [hcut_x₁, mul_zero, zero_add, mul_div_cancel₀ _ (ne_of_gt hε_pos)]
      have hFc_x₁ : F_cand x₁ = F_norm y₁ := by
        dsimp only [F_cand]
        simp only [hx₁_notD, ↓reduceIte, hsh_x₁]
      have hx₁_dist : ‖x₁ - mkCubePt p 0‖ < r₁ := by
        have hsq_x₁ : ‖x₁ - mkCubePt p 0‖ ^ 2 =
            (y₁ 0 - p.1) ^ 2 + (y₁ 1 - p.2) ^ 2 + (y₁ 2 / ε) ^ 2 := by
          have h := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (x₁ - mkCubePt p 0)
          rw [Fin.sum_univ_three] at h
          have hc0 : ‖(x₁ - mkCubePt p 0).ofLp 0‖ ^ 2 = (y₁ 0 - p.1) ^ 2 := by
            change |y₁ 0 - p.1| ^ 2 = (y₁ 0 - p.1) ^ 2; exact sq_abs _
          have hc1 : ‖(x₁ - mkCubePt p 0).ofLp 1‖ ^ 2 = (y₁ 1 - p.2) ^ 2 := by
            change |y₁ 1 - p.2| ^ 2 = (y₁ 1 - p.2) ^ 2; exact sq_abs _
          have hc2 : ‖(x₁ - mkCubePt p 0).ofLp 2‖ ^ 2 = (y₁ 2 / ε) ^ 2 := by
            change |y₁ 2 / ε - 0| ^ 2 = (y₁ 2 / ε) ^ 2; rw [sub_zero, sq_abs]
          rw [hc0, hc1, hc2] at h
          linarith
        have hsq_y₁ : ‖y₁ - mkCubePt p 0‖ ^ 2 =
            (y₁ 0 - p.1) ^ 2 + (y₁ 1 - p.2) ^ 2 + (y₁ 2) ^ 2 := by
          have h := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (y₁ - mkCubePt p 0)
          rw [Fin.sum_univ_three] at h
          have hc0 : ‖(y₁ - mkCubePt p 0).ofLp 0‖ ^ 2 = (y₁ 0 - p.1) ^ 2 := by
            change |y₁ 0 - p.1| ^ 2 = (y₁ 0 - p.1) ^ 2; exact sq_abs _
          have hc1 : ‖(y₁ - mkCubePt p 0).ofLp 1‖ ^ 2 = (y₁ 1 - p.2) ^ 2 := by
            change |y₁ 1 - p.2| ^ 2 = (y₁ 1 - p.2) ^ 2; exact sq_abs _
          have hc2 : ‖(y₁ - mkCubePt p 0).ofLp 2‖ ^ 2 = (y₁ 2) ^ 2 := by
            change |y₁ 2 - 0| ^ 2 = (y₁ 2) ^ 2; rw [sub_zero, sq_abs]
          rw [hc0, hc1, hc2] at h
          linarith
        have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε_pos
        have hε2_le1 : ε ^ 2 ≤ 1 := by nlinarith [hε_pos, hε_le1]
        have hmul_z : ε ^ 2 * (y₁ 2 / ε) ^ 2 = (y₁ 2) ^ 2 := by
          calc ε ^ 2 * (y₁ 2 / ε) ^ 2 = (ε * (y₁ 2 / ε)) ^ 2 := by ring
            _ = (y₁ 2) ^ 2 := by rw [mul_div_cancel₀ _ (ne_of_gt hε_pos)]
        have hmul_le : ε ^ 2 * ‖x₁ - mkCubePt p 0‖ ^ 2 ≤ ‖y₁ - mkCubePt p 0‖ ^ 2 := by
          rw [hsq_x₁, hsq_y₁]
          have ht0 : ε ^ 2 * (y₁ 0 - p.1) ^ 2 ≤ 1 * (y₁ 0 - p.1) ^ 2 :=
            mul_le_mul_of_nonneg_right hε2_le1 (sq_nonneg _)
          have ht1 : ε ^ 2 * (y₁ 1 - p.2) ^ 2 ≤ 1 * (y₁ 1 - p.2) ^ 2 :=
            mul_le_mul_of_nonneg_right hε2_le1 (sq_nonneg _)
          linarith
        have hy₁_lt_r : ‖y₁ - mkCubePt p 0‖ < ε * r₁ / 2 :=
          lt_of_lt_of_le hy₁_dist (le_trans (min_le_right _ _) (min_le_left _ _))
        have hy₁_sq_lt : ‖y₁ - mkCubePt p 0‖ ^ 2 < ε ^ 2 * (r₁ / 2) ^ 2 := by
          have h1 : ‖y₁ - mkCubePt p 0‖ ^ 2 < (ε * r₁ / 2) ^ 2 := by
            nlinarith [norm_nonneg (y₁ - mkCubePt p 0)]
          linarith [show (ε * r₁ / 2) ^ 2 = ε ^ 2 * (r₁ / 2) ^ 2 by ring]
        have hx₁_sq_lt : ‖x₁ - mkCubePt p 0‖ ^ 2 < (r₁ / 2) ^ 2 := by
          by_contra hge
          have hmul_ge : ε ^ 2 * (r₁ / 2) ^ 2 ≤ ε ^ 2 * ‖x₁ - mkCubePt p 0‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (not_lt.mp hge) (le_of_lt hε2_pos)
          linarith
        have hx₁_lt_half : ‖x₁ - mkCubePt p 0‖ < r₁ / 2 := by
          nlinarith [norm_nonneg (x₁ - mkCubePt p 0), hr₁]
        linarith
      exact ⟨x₁, hx₁_cube, hx₁_dist, hFc_q'.trans (hy₁_Feq.trans hFc_x₁.symm)⟩

  
  have hNoTriple_cand : ∀ p₁ ∈ closedSquare2 1, ∀ p₂ ∈ closedSquare2 1, ∀ p₃ ∈ closedSquare2 1,
      F_cand (mkCubePt p₁ 0) = F_cand (mkCubePt p₂ 0) →
      F_cand (mkCubePt p₁ 0) = F_cand (mkCubePt p₃ 0) →
      (p₁ = p₂ ∨ p₁ = p₃ ∨ p₂ = p₃) := by
    intro p₁ hp₁ p₂ hp₂ p₃ hp₃ h12 h13
    by_cases heq12 : p₁ = p₂
    · exact Or.inl heq12
    · by_cases heq13 : p₁ = p₃
      · exact Or.inr (Or.inl heq13)
      · have hr1 : ρ₀ < σ * (p₁.1 + 1 / 2) := hOnlyFarSing p₁ hp₁ p₂ hp₂ heq12 h12
        have hr2 : ρ₀ < σ * (p₂.1 + 1 / 2) := hOnlyFarSing p₂ hp₂ p₁ hp₁ (Ne.symm heq12) h12.symm
        have hr3 : ρ₀ < σ * (p₃.1 + 1 / 2) := hOnlyFarSing p₃ hp₃ p₁ hp₁ (Ne.symm heq13) h13.symm
        rw [hFar_eq_Fnorm hr1, hFar_eq_Fnorm hr2] at h12
        rw [hFar_eq_Fnorm hr1, hFar_eq_Fnorm hr3] at h13
        exact hNoTriple_F p₁ hp₁ p₂ hp₂ p₃ hp₃ h12 h13

  
  let allCurves_cand : List (Set (ℝ × ℝ)) :=
    (([] : List (List (ℝ × ℝ) × List (ℝ × ℝ))).flatMap
      (fun P => [polyEdgeSet2D P.1, polyEdgeSet2D P.2])) ++
    (arcPairs_cand.flatMap (fun P => [polyArcSet2D P.1, polyArcSet2D P.2]))

  have hCand_mem_norm : ∀ P ∈ arcPairs_cand,
      P ∈ (vertArc2D (1 / 2), vertArc2D (-1 / 2)) ::
        (pairsLeft' ++ pairsMid' ++ pairsStraddle') := by
    intro P hP
    refine List.mem_cons_of_mem _ ?_
    cases σ_side_sel
    · dsimp [arcPairs_cand] at hP
      exact List.mem_append_left _ (List.mem_append_left _ hP)
    · dsimp [arcPairs_cand] at hP
      exact List.mem_append_left _ (List.mem_append_right _ hP)

  have hPW_split : ∀ (A B : List (Set (ℝ × ℝ))),
      List.Pairwise Disjoint (A ++ B) → List.Pairwise Disjoint A ∧ List.Pairwise Disjoint B := by
    intro A B hPW
    induction A with
    | nil => exact ⟨List.Pairwise.nil, hPW⟩
    | cons hd tl ih =>
      rw [List.cons_append, List.pairwise_cons] at hPW
      obtain ⟨hA, hB⟩ := ih hPW.2
      exact ⟨List.pairwise_cons.mpr ⟨fun x hx => hPW.1 x (List.mem_append_left _ hx), hA⟩, hB⟩

  have hPW_cand : List.Pairwise Disjoint allCurves_cand := by
    dsimp only [allCurves_cand]
    rw [List.flatMap_nil, List.nil_append]
    have hPW0 : List.Pairwise Disjoint
        (((vertArc2D (1 / 2), vertArc2D (-1 / 2)) ::
          (pairsLeft' ++ pairsMid' ++ pairsStraddle')).flatMap
          (fun P => [polyArcSet2D P.1, polyArcSet2D P.2])) := by
      simpa only [List.flatMap_nil, List.nil_append] using hPW_F
    rw [List.flatMap_cons] at hPW0
    have hPW_rem := (hPW_split _ _ hPW0).2
    rw [List.flatMap_append, List.flatMap_append] at hPW_rem
    have hPW_LM := (hPW_split _ _ hPW_rem).1
    obtain ⟨hPW_L, hPW_M⟩ := hPW_split _ _ hPW_LM
    cases σ_side_sel
    · exact hPW_L
    · exact hPW_M

  have hFlatPairDisj : ∀ (L : List (List (ℝ × ℝ) × List (ℝ × ℝ))),
      List.Pairwise Disjoint (L.flatMap (fun P => [polyArcSet2D P.1, polyArcSet2D P.2])) →
      ∀ P ∈ L, Disjoint (polyArcSet2D P.1) (polyArcSet2D P.2) := by
    intro L hPW P hP
    induction L with
    | nil => cases hP
    | cons hd tl ih =>
      rw [List.flatMap_cons, List.cons_append, List.cons_append, List.nil_append,
        List.pairwise_cons] at hPW
      have hPW2 := List.pairwise_cons.mp hPW.2
      rcases List.mem_cons.mp hP with rfl | htl
      · exact hPW.1 (polyArcSet2D P.2) List.mem_cons_self
      · exact ih hPW2.2 htl

  have hCir_cand : ∀ P ∈ ([] : List (List (ℝ × ℝ) × List (ℝ × ℝ))),
      IsSimplePoly2D P.1 ∧ P.1.Nodup ∧
      polyEdgeSet2D P.1 ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} ∧
      IsSimplePoly2D P.2 ∧ P.2.Nodup ∧
      polyEdgeSet2D P.2 ⊆ {p : ℝ × ℝ | |p.1| < 1 ∧ |p.2| < 1} ∧
      (∀ p ∈ polyEdgeSet2D P.1, ∃ q ∈ polyEdgeSet2D P.2, F_cand (mkCubePt p 0) = F_cand (mkCubePt q 0)) ∧
      (∀ q ∈ polyEdgeSet2D P.2, ∃ p ∈ polyEdgeSet2D P.1, F_cand (mkCubePt p 0) = F_cand (mkCubePt q 0)) := by
    intro _ hP; cases hP

  have hArc_cand : ∀ P ∈ arcPairs_cand,
      IsProperSimpleArc2D P.1 ∧ IsProperSimpleArc2D P.2 ∧
      (∀ p ∈ polyArcSet2D P.1, ∃ q ∈ polyArcSet2D P.2,
        F_cand (mkCubePt p 0) = F_cand (mkCubePt q 0)) ∧
      (∀ q ∈ polyArcSet2D P.2, ∃ p ∈ polyArcSet2D P.1,
        F_cand (mkCubePt p 0) = F_cand (mkCubePt q 0)) := by
    intro P hP
    obtain ⟨h1, h2, hM12, hM21⟩ := hArc_F P (hCand_mem_norm P hP)
    refine ⟨h1, h2, ?_, ?_⟩
    · intro p hp
      obtain ⟨q, hq, heq⟩ := hM12 p hp
      have hp_far : ρ₀ < σ * (p.1 + 1 / 2) := by
        linarith [hCandSep P hP p (Or.inl hp), hρ₀.1]
      have hq_far : ρ₀ < σ * (q.1 + 1 / 2) := by
        linarith [hCandSep P hP q (Or.inr hq), hρ₀.1]
      exact ⟨q, hq, by rw [hFar_eq_Fnorm hp_far, hFar_eq_Fnorm hq_far, heq]⟩
    · intro q hq
      obtain ⟨p, hp, heq⟩ := hM21 q hq
      have hp_far : ρ₀ < σ * (p.1 + 1 / 2) := by
        linarith [hCandSep P hP p (Or.inl hp), hρ₀.1]
      have hq_far : ρ₀ < σ * (q.1 + 1 / 2) := by
        linarith [hCandSep P hP q (Or.inr hq), hρ₀.1]
      exact ⟨p, hp, by rw [hFar_eq_Fnorm hq_far, hFar_eq_Fnorm hp_far, heq]⟩

  have hSingEq_cand : diskSingSet F_cand = ⋃ S ∈ allCurves_cand, S := by
    have hAll_eq : allCurves_cand =
        arcPairs_cand.flatMap (fun P => [polyArcSet2D P.1, polyArcSet2D P.2]) := by
      dsimp only [allCurves_cand]
      rw [List.flatMap_nil, List.nil_append]
    rw [hAll_eq]
    ext p
    constructor
    · rintro ⟨hp_sq, q, hq_sq, hqp, hFeq⟩
      have hp_far : ρ₀ < σ * (p.1 + 1 / 2) := hOnlyFarSing p hp_sq q hq_sq (Ne.symm hqp) hFeq
      have hq_far : ρ₀ < σ * (q.1 + 1 / 2) := hOnlyFarSing q hq_sq p hp_sq hqp hFeq.symm
      have hFeq0 : F_norm (mkCubePt p 0) = F_norm (mkCubePt q 0) := by
        rwa [hFar_eq_Fnorm hp_far, hFar_eq_Fnorm hq_far] at hFeq
      exact hExtSing p hp_sq q hq_sq (Ne.symm hqp) hp_far hq_far hFeq0
    · intro hp_union
      rcases Set.mem_iUnion₂.mp hp_union with ⟨S, hS, hpS⟩
      rcases List.mem_flatMap.mp hS with ⟨P, hP, hSP⟩
      have hPW_arc : List.Pairwise Disjoint
          (arcPairs_cand.flatMap (fun Q => [polyArcSet2D Q.1, polyArcSet2D Q.2])) := by
        rwa [← hAll_eq]
      have hDisjP : Disjoint (polyArcSet2D P.1) (polyArcSet2D P.2) :=
        hFlatPairDisj arcPairs_cand hPW_arc P hP
      obtain ⟨hArc1, hArc2, hM12, hM21⟩ := hArc_cand P hP
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hSP
      rcases hSP with rfl | rfl
      · obtain ⟨q, hq, heq⟩ := hM12 p hpS
        have hqp : q ≠ p := fun h => Set.disjoint_left.mp hDisjP hpS (h ▸ hq)
        exact ⟨hArc1.2.2.2.2.1 hpS, q, hArc2.2.2.2.2.1 hq, hqp, heq⟩
      · obtain ⟨q, hq, heq⟩ := hM21 p hpS
        have hqp : q ≠ p := fun h => Set.disjoint_left.mp hDisjP (h ▸ hq) hpS
        exact ⟨hArc2.2.2.2.2.1 hpS, q, hArc1.2.2.2.2.1 hq, hqp, heq.symm⟩

  have hGeom_cand : ZHImmersedDiskBicollarGeom O_B V F_cand [] arcPairs_cand :=
    ⟨hCont_cand, hMaps_cand, hCells_cand, hProp_cand, hRim_cand,
     ⟨r'_loc, hr'_loc_pos, hLocInj_cand, hSingCov_cand⟩, hNoTriple_cand,
     hCir_cand, hArc_cand, hPW_cand, hSingEq_cand⟩

  
  let Y : Set (Fin N_base → ℝ) := O_B ∩ M_bdry
  let B_lat : Set R3 := {z : R3 | z ∈ closedCube3 1 ∧ max (|z 0|) (|z 1|) = 1}
  let G_lat : R3 → (Fin N_base → ℝ) := fun z => V.baseMap (F_norm z)

  let L_V : (Fin V.n → ℝ) →ₗ[ℝ] (Fin N_base → ℝ) := {
    toFun := V.baseMap
    map_add' := fun x y => by
      simp only [ZHLoopMan3.baseMap, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    map_smul' := fun r x => by
      simp only [ZHLoopMan3.baseMap, Pi.smul_apply, smul_eq_mul, mul_smul,
        RingHom.id_apply, Finset.smul_sum]
  }
  have hCont_Glat : ContinuousOn G_lat B_lat :=
    L_V.continuous_of_finiteDimensional.comp_continuousOn (hCont_F.mono (fun _ hz => hz.1))

  have hOldBdry_V : ∀ f ∈ V.oldBdry,
      V.isBdryFace f ∧ V.baseMap '' (simplexCarrier V.n f) ⊆ M_bdry := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h12⟩ := hValid
    exact h12

  have hMaps_Glat : Set.MapsTo G_lat B_lat Y := by
    intro z ⟨hzc, hmax⟩
    have hRim_z := hRim_F z hzc hmax
    have hBdry_z : F_norm z ∈ V.bdryCarrier := (hProp_F z hzc).mpr hmax
    rcases hBdry_z with ⟨f, hf_bdry, hFz_f⟩
    have hf_old : f ∈ V.oldBdry := by
      by_contra hf_not
      exact hRim_z.1 ⟨f, hf_bdry, hf_not, hFz_f⟩
    exact ⟨hRim_z.2, (hOldBdry_V f hf_old).2 (Set.mem_image_of_mem _ hFz_f)⟩

  let X₂_s7 : Set R3 :=
    {x : R3 | x ∈ closedCube3 1 ∧ (x 0, x 1) ∈ nobsCollar2D σ ρ₀ ∧ |x 2| ≤ s_star + ε}
  have hSub_X2_s7 : X₂_s7 ⊆ X₂ :=
    fun _ hx => ⟨hx.1, hx.2.1, le_trans hx.2.2 hsε_le_ε0⟩

  have hCont_Φ21_s7 : ContinuousOn Φ₂₁ X₂_s7 := hPA_Φ21.1.mono hSub_X2_s7
  have hGlat_Φ21_s7 : ∀ x ∈ X₂_s7, max (|x 0|) (|x 1|) = 1 →
      Φ₂₁ x ∈ closedCube3 1 ∧ G_lat (Φ₂₁ x) = G_lat x := by
    intro x hx _
    have hx2 := hSub_X2_s7 hx
    exact ⟨(hMaps_Φ21 x hx2).1.1, congrArg V.baseMap (hEqF_Φ21 x hx2)⟩

  have hY_Φ21_s7 : ∀ x ∈ X₂_s7,
      ((Φ₂₁ x) 1 = -σ_ori ↔ x 1 = -1) ∧
      ((Φ₂₁ x) 1 = σ_ori ↔ x 1 = 1) := by
    intro x hx
    have hx2 := hSub_X2_s7 hx
    exact ⟨(hY_Φ21 x hx2).1, (hY_Φ21 x hx2).2.1⟩

  have hBot_Φ21 : Φ₂₁ (mkCubePt (-1 / 2, -1) 0) = mkCubePt (1 / 2, -σ_ori) 0 := by
    have h := hId_Φ21 (-1) ⟨by norm_num, by norm_num⟩
    rwa [show σ_ori * (-1 : ℝ) = -σ_ori by ring] at h

  have hTop_Φ21 : Φ₂₁ (mkCubePt (-1 / 2, 1) 0) = mkCubePt (1 / 2, σ_ori) 0 := by
    have h := hId_Φ21 1 ⟨by norm_num, by norm_num⟩
    rwa [show σ_ori * (1 : ℝ) = σ_ori by ring] at h

  have hxbot_in_X2 : mkCubePt (x_bot, -1) s_star ∈ X₂ := by
    have h_abs_shift : |x_bot + 1 / 2| ≤ 1 / 32 := by
      have h1 : |σ * (x_bot + 1 / 2)| ≤ ρ₀ / 4 := by
        rw [abs_of_pos hx_bot_pos]
        exact hx_bot_le
      rw [abs_mul, hσ_abs, one_mul] at h1
      linarith [hρ₀.2]
    have hx_bot_abs : |x_bot| ≤ 1 := by
      rcases abs_le.mp h_abs_shift with ⟨hlo, hhi⟩
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hs_abs_le1 : |s_star| ≤ 1 := by
      rw [abs_of_pos hs_pos]
      linarith [hε_pos, hsε_le_one]
    have hs_abs_le_ε0 : |s_star| ≤ ε₀ := by
      rw [abs_of_pos hs_pos]
      linarith [hε_pos, hsε_le_ε0]
    have hxbot_col : (x_bot, (-1 : ℝ)) ∈ nobsCollar2D σ ρ₀ :=
      ⟨⟨hx_bot_abs, by norm_num⟩, le_of_lt hx_bot_pos,
       by linarith [hρ₀.1, hx_bot_le]⟩
    exact ⟨hMk_in_cube ⟨hx_bot_abs, by norm_num⟩ hs_abs_le1, hxbot_col, hs_abs_le_ε0⟩

  have hz_lid0_le1 : |(Φ₂₁ (mkCubePt (x_bot, -1) s_star)) 2| ≤ 1 :=
    (hMaps_Φ21 _ hxbot_in_X2).1.1 2

  have hLid_s7 :
      let z_lid0 := (Φ₂₁ (mkCubePt (x_bot, -1) s_star)) 2
      (Φ₂₁ (mkCubePt (x_top, 1) s_star)) 2 = z_lid0 ∧
      |z_lid0| ≤ 1 ∧
      ∀ α_t ∈ Set.Icc (0 : ℝ) 1,
        if σ_side_sel then
          Ψ_cap (mkCubePt ((1 - α_t) * x_top + α_t * (-1), 1) 0) =
            (1 - α_t) • Φ₂₁ (mkCubePt (x_top, 1) s_star) + α_t • mkCubePt (1, σ_ori) z_lid0 ∧
          Ψ_cap (mkCubePt (-1, (1 - α_t) * 1 + α_t * (-1)) 0) =
            (1 - α_t) • mkCubePt (1, σ_ori) z_lid0 + α_t • mkCubePt (1, -σ_ori) z_lid0 ∧
          Ψ_cap (mkCubePt ((1 - α_t) * (-1) + α_t * x_bot, -1) 0) =
            (1 - α_t) • mkCubePt (1, -σ_ori) z_lid0 + α_t • Φ₂₁ (mkCubePt (x_bot, -1) s_star)
        else
          Ψ_cap (mkCubePt ((1 - α_t) * x_bot + α_t * 1, -1) 0) =
            (1 - α_t) • Φ₂₁ (mkCubePt (x_bot, -1) s_star) + α_t • mkCubePt (1, -σ_ori) z_lid0 ∧
          Ψ_cap (mkCubePt (1, (1 - α_t) * (-1) + α_t * 1) 0) =
            (1 - α_t) • mkCubePt (1, -σ_ori) z_lid0 + α_t • mkCubePt (1, σ_ori) z_lid0 ∧
          Ψ_cap (mkCubePt ((1 - α_t) * 1 + α_t * x_top, 1) 0) =
            (1 - α_t) • mkCubePt (1, σ_ori) z_lid0 + α_t • Φ₂₁ (mkCubePt (x_top, 1) s_star) :=
    ⟨hLid_bdry_trace.1, hz_lid0_le1, hLid_bdry_trace.2⟩

  have hRimLoop_char : ∀ t : ℝ,
      let p := sqPerimParam 1 (8 * t)
      (mkCubePt p 0 ∈ D_lid →
        zhBicollarRimLoop V F_cand t = G_lat (Ψ_cap (mkCubePt p 0))) ∧
      (mkCubePt p 0 ∉ D_lid →
        zhBicollarRimLoop V F_cand t =
          G_lat (nobsCollarShear3 σ ρ₀ s_star ε (mkCubePt p 0))) := by
    intro t
    constructor
    · intro hIn
      change V.baseMap (F_cand (mkCubePt (sqPerimParam 1 (8 * t)) 0)) =
        G_lat (Ψ_cap (mkCubePt (sqPerimParam 1 (8 * t)) 0))
      dsimp only [F_cand, G_lat]
      simp only [hIn, ↓reduceIte]
    · intro hOut
      change V.baseMap (F_cand (mkCubePt (sqPerimParam 1 (8 * t)) 0)) =
        G_lat (nobsCollarShear3 σ ρ₀ s_star ε (mkCubePt (sqPerimParam 1 (8 * t)) 0))
      dsimp only [F_cand, G_lat]
      simp only [hOut, ↓reduceIte]

  have hImp_hom : IsZHNullhomotopicLoopIn Y (zhBicollarRimLoop V F_cand) →
      IsZHNullhomotopicLoopIn Y
        (if σ_side_sel then
           zhCandModelLoopRight (fun p => V.baseMap (F_norm (mkCubePt p 0))) σ_ori
         else
           zhCandModelLoopLeft (fun p => V.baseMap (F_norm (mkCubePt p 0))) σ_ori) :=
    fun hNull =>
      hHomotopy_engine Y G_lat Φ₂₁ Ψ_cap D_lid
        (zhBicollarRimLoop V F_cand) σ_side_sel σ_ori ρ₀ s_star ε x_bot x_top
        hCont_Glat hMaps_Glat hσ_ori hρ₀ hs_pos hε_pos hsε_le_half
        hx_bot_pos hx_bot_le hx_top_pos hx_top_le
        hCont_Φ21_s7 hGlat_Φ21_s7 hY_Φ21_s7 hBot_Φ21 hTop_Φ21
        hPerim_D hLid_s7 hRimLoop_char hNull

  refine ⟨F_cand, arcPairs_cand, ?_, hGeom_cand, hImp_hom⟩
  cases σ_side_sel <;> rfl

