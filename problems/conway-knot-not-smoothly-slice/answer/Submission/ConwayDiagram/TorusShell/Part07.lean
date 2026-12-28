import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part86

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem subshell_collar_adapted_chamber_partition (V_out O_in N_in O_sub : Set R3)
    (cells_W : List PolyCell3)
    (σ_ori : ℝ)
    (β_out β_in Φ_col : R3 → R3)
    (hComp_V : IsCompact V_out)
    (hOpen_Osub : IsOpen O_sub)
    (hSub_Osub : O_sub ⊆ N_in)
    (hSub_Nin : N_in ⊆ O_in)
    (hSub_Oin : O_in ⊆ V_out)
    (hInt_W : interior (V_out \ O_sub) = O_in \ N_in)
    (hSub_mid : annSubShell V_out O_sub Φ_col ⊆ O_in \ N_in)
    (hPart_W : IsPolyCellPartition (V_out \ O_sub) cells_W)
    (hσ_ori : σ_ori = 1 ∨ σ_ori = -1)
    (hOri_βout : HasOrientedPAOn σ_ori (plTorusShell (7 / 16) (1 / 2)) β_out)
    (hInj_βout : Set.InjOn β_out (plTorusShell (7 / 16) (1 / 2)))
    (hMaps_βout : Set.MapsTo β_out (plTorusShell (7 / 16) (1 / 2)) (V_out \ O_sub))
    (hOri_βin : HasOrientedPAOn σ_ori (plTorusShell (1 / 4) (5 / 16)) β_in)
    (hInj_βin : Set.InjOn β_in (plTorusShell (1 / 4) (5 / 16)))
    (hMaps_βin : Set.MapsTo β_in (plTorusShell (1 / 4) (5 / 16)) (V_out \ O_sub))
    (hPA_Φcol : IsPiecewiseAffineMapOn (V_out \ O_sub) Φ_col)
    (hMaps_Φcol : Set.MapsTo Φ_col (V_out \ O_sub) (plTorusShell (1 / 4) (1 / 2)))
    (hInv_βout : ∀ u ∈ plTorusShell (7 / 16) (1 / 2), Φ_col (β_out u) = u)
    (hInv_βin : ∀ v ∈ plTorusShell (1 / 4) (5 / 16), Φ_col (β_in v) = v)
    (hMid_Φcol : ∀ y ∈ V_out \ O_sub,
      y ∉ β_out '' {u : R3 | u ∈ plTorusShell (7 / 16) (1 / 2) ∧ 7 / 16 < plTorusDist u} →
      y ∉ β_in '' {v : R3 | v ∈ plTorusShell (1 / 4) (5 / 16) ∧ plTorusDist v < 5 / 16} →
      Φ_col y ∈ plTorusShell (5 / 16) (7 / 16)) :
    ∃ (R_box : ℝ) (planes : List (R3 × ℝ)) (sigs_W sigs_mid : List (List Bool)),
      IsAdaptedSubShellArrangement V_out O_sub σ_ori Φ_col R_box planes sigs_W sigs_mid :=
by
  classical
  let W : Set R3 := V_out \ O_sub
  let W_mid : Set R3 := annSubShell V_out O_sub Φ_col

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_dist : Continuous plTorusDist := by
    unfold plTorusDist
    exact (((((hCont_coord 0).abs.max (hCont_coord 1).abs).sub continuous_const).abs).max
      (hCont_coord 2).abs)
  have hInner : ∀ v u : R3, inner ℝ v u = v 0 * u 0 + v 1 * u 1 + v 2 * u 2 := by
    intro v u
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [mul_comm]
  have hMk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun x y z => by
    simp [BraidClosure.mkR3]
  have hMk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun x y z => by
    simp [BraidClosure.mkR3]
  have hMk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun x y z => by
    simp [BraidClosure.mkR3]

  let e₀ : R3 := BraidClosure.mkR3 1 0 0
  let e₁ : R3 := BraidClosure.mkR3 0 1 0
  let e₂ : R3 := BraidClosure.mkR3 0 0 1

  have hInner_e₀ : ∀ u : R3, inner ℝ e₀ u = u 0 := fun u => by
    rw [hInner]; simp [e₀, hMk0, hMk1, hMk2]
  have hInner_e₁ : ∀ u : R3, inner ℝ e₁ u = u 1 := fun u => by
    rw [hInner]; simp [e₁, hMk0, hMk1, hMk2]
  have hInner_e₂ : ∀ u : R3, inner ℝ e₂ u = u 2 := fun u => by
    rw [hInner]; simp [e₂, hMk0, hMk1, hMk2]

  have he₀_nz : e₀ ≠ 0 := by
    intro h
    have h0 : e₀ 0 = (0 : R3) 0 := congrArg (fun v : R3 => v 0) h
    simp [e₀, BraidClosure.mkR3] at h0
  have he₁_nz : e₁ ≠ 0 := by
    intro h
    have h1 : e₁ 1 = (0 : R3) 1 := congrArg (fun v : R3 => v 1) h
    simp [e₁, BraidClosure.mkR3] at h1
  have he₂_nz : e₂ ≠ 0 := by
    intro h
    have h2 : e₂ 2 = (0 : R3) 2 := congrArg (fun v : R3 => v 2) h
    simp [e₂, BraidClosure.mkR3] at h2

  
  
  
  let torusDistBranches : List (R3 × ℝ) :=
    [(e₀, -2), (-e₀, -2), (-e₀, 2), (e₀, 2),
     (e₁, -2), (-e₁, -2), (-e₁, 2), (e₁, 2),
     (e₂, 0), (-e₂, 0)]
  let torusSectorPlanes : List (R3 × ℝ) :=
    [(e₀, 0), (e₁, 0), (e₂, 0), (e₀ - e₁, 0), (e₀ + e₁, 0),
     (e₀, 2), (e₀, -2), (e₁, 2), (e₁, -2),
     (e₀ + e₂, 2), (e₀ + e₂, -2), (e₀ - e₂, 2), (e₀ - e₂, -2),
     (e₁ + e₂, 2), (e₁ + e₂, -2), (e₁ - e₂, 2), (e₁ - e₂, -2)]
  let levelRadii : List ℝ := [19 / 64, 39 / 128, 57 / 128, 29 / 64]
  let torusModelPlanes : List (R3 × ℝ) :=
    torusSectorPlanes ++
      levelRadii.flatMap (fun r₀ => torusDistBranches.map (fun q => (q.1, r₀ - q.2)))

  have hBranchNz : ∀ q ∈ torusDistBranches, q.1 ≠ 0 := by
    intro q hq
    dsimp only [torusDistBranches] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact he₀_nz
    · exact neg_ne_zero.mpr he₀_nz
    · exact neg_ne_zero.mpr he₀_nz
    · exact he₀_nz
    · exact he₁_nz
    · exact neg_ne_zero.mpr he₁_nz
    · exact neg_ne_zero.mpr he₁_nz
    · exact he₁_nz
    · exact he₂_nz
    · exact neg_ne_zero.mpr he₂_nz

  have hBranchLvl : ∀ q ∈ torusDistBranches, ∀ r₀ ∈ levelRadii,
      (q.1, r₀ - q.2) ∈ torusModelPlanes := by
    intro q hq r₀ hr₀
    exact List.mem_append_right _
      (List.mem_flatMap.mpr ⟨r₀, hr₀, List.mem_map.mpr ⟨q, hq, rfl⟩⟩)

  have hS1 : ∀ U : Set R3,
      (∀ p ∈ torusModelPlanes,
        (∀ u ∈ U, inner ℝ p.1 u ≤ p.2) ∨ (∀ u ∈ U, p.2 ≤ inner ℝ p.1 u)) →
      ((∀ u ∈ U, 0 ≤ u 0) ∨ (∀ u ∈ U, u 0 ≤ 0)) ∧
      (∃ q ∈ torusDistBranches, q.1 ≠ 0 ∧
        (∀ u ∈ U, plTorusDist u = inner ℝ q.1 u + q.2) ∧
        (∀ r₀ ∈ levelRadii, (q.1, r₀ - q.2) ∈ torusModelPlanes)) := by
    intro U hModel
    have hSec : ∀ p ∈ torusSectorPlanes,
        (∀ u ∈ U, inner ℝ p.1 u ≤ p.2) ∨ (∀ u ∈ U, p.2 ≤ inner ℝ p.1 u) :=
      fun p hp => hModel p (List.mem_append_left _ hp)
    have hSign0_raw := hSec (e₀, 0) (by simp [torusSectorPlanes])
    have hConj0 : (∀ u ∈ U, 0 ≤ u 0) ∨ (∀ u ∈ U, u 0 ≤ 0) := by
      rcases hSign0_raw with hle | hge
      · exact Or.inr (fun u hu => by simpa only [hInner_e₀] using hle u hu)
      · exact Or.inl (fun u hu => by simpa only [hInner_e₀] using hge u hu)
    refine ⟨hConj0, ?_⟩
    suffices hEx : ∃ q ∈ torusDistBranches, ∀ u ∈ U, plTorusDist u = inner ℝ q.1 u + q.2 by
      rcases hEx with ⟨q, hq, hEq⟩
      exact ⟨q, hq, hBranchNz q hq, hEq, hBranchLvl q hq⟩
    have hAbs0 : ∃ s₀ : ℝ, (s₀ = 1 ∨ s₀ = -1) ∧ ∀ u ∈ U, |u 0| = s₀ * inner ℝ e₀ u := by
      rcases hConj0 with hge | hle
      · exact ⟨1, Or.inl rfl, fun u hu => by rw [hInner_e₀, abs_of_nonneg (hge u hu), one_mul]⟩
      · exact ⟨-1, Or.inr rfl, fun u hu => by rw [hInner_e₀, abs_of_nonpos (hle u hu)]; ring⟩
    have hAbs1 : ∃ s₁ : ℝ, (s₁ = 1 ∨ s₁ = -1) ∧ ∀ u ∈ U, |u 1| = s₁ * inner ℝ e₁ u := by
      rcases hSec (e₁, 0) (by simp [torusSectorPlanes]) with hle | hge
      · refine ⟨-1, Or.inr rfl, fun u hu => ?_⟩
        have h : u 1 ≤ 0 := by simpa only [hInner_e₁] using hle u hu
        rw [hInner_e₁, abs_of_nonpos h]; ring
      · refine ⟨1, Or.inl rfl, fun u hu => ?_⟩
        have h : 0 ≤ u 1 := by simpa only [hInner_e₁] using hge u hu
        rw [hInner_e₁, abs_of_nonneg h, one_mul]
    have hAbs2 : ∃ s₂ : ℝ, (s₂ = 1 ∨ s₂ = -1) ∧ ∀ u ∈ U, |u 2| = s₂ * inner ℝ e₂ u := by
      rcases hSec (e₂, 0) (by simp [torusSectorPlanes]) with hle | hge
      · refine ⟨-1, Or.inr rfl, fun u hu => ?_⟩
        have h : u 2 ≤ 0 := by simpa only [hInner_e₂] using hle u hu
        rw [hInner_e₂, abs_of_nonpos h]; ring
      · refine ⟨1, Or.inl rfl, fun u hu => ?_⟩
        have h : 0 ≤ u 2 := by simpa only [hInner_e₂] using hge u hu
        rw [hInner_e₂, abs_of_nonneg h, one_mul]
    obtain ⟨s₀, hs₀, hs₀_eq⟩ := hAbs0
    obtain ⟨s₁, hs₁, hs₁_eq⟩ := hAbs1
    obtain ⟨s₂, hs₂, hs₂_eq⟩ := hAbs2
    have hCmp01 : (∀ u ∈ U, |u 0| ≤ |u 1|) ∨ (∀ u ∈ U, |u 1| ≤ |u 0|) := by
      rcases hs₀ with rfl | rfl <;> rcases hs₁ with rfl | rfl
      · rcases hSec (e₀ - e₁, 0) (by simp [torusSectorPlanes]) with hle | hge
        · exact Or.inl fun u hu => by
            have h := hle u hu; rw [inner_sub_left] at h; linarith [hs₀_eq u hu, hs₁_eq u hu]
        · exact Or.inr fun u hu => by
            have h := hge u hu; rw [inner_sub_left] at h; linarith [hs₀_eq u hu, hs₁_eq u hu]
      · rcases hSec (e₀ + e₁, 0) (by simp [torusSectorPlanes]) with hle | hge
        · exact Or.inl fun u hu => by
            have h := hle u hu; rw [inner_add_left] at h; linarith [hs₀_eq u hu, hs₁_eq u hu]
        · exact Or.inr fun u hu => by
            have h := hge u hu; rw [inner_add_left] at h; linarith [hs₀_eq u hu, hs₁_eq u hu]
      · rcases hSec (e₀ + e₁, 0) (by simp [torusSectorPlanes]) with hle | hge
        · exact Or.inr fun u hu => by
            have h := hle u hu; rw [inner_add_left] at h; linarith [hs₀_eq u hu, hs₁_eq u hu]
        · exact Or.inl fun u hu => by
            have h := hge u hu; rw [inner_add_left] at h; linarith [hs₀_eq u hu, hs₁_eq u hu]
      · rcases hSec (e₀ - e₁, 0) (by simp [torusSectorPlanes]) with hle | hge
        · exact Or.inr fun u hu => by
            have h := hle u hu; rw [inner_sub_left] at h; linarith [hs₀_eq u hu, hs₁_eq u hu]
        · exact Or.inl fun u hu => by
            have h := hge u hu; rw [inner_sub_left] at h; linarith [hs₀_eq u hu, hs₁_eq u hu]
    have hAxisBranch : ∀ (e_st : R3) (s_st : ℝ),
        (s_st = 1 ∨ s_st = -1) →
        (∀ u ∈ U, max (|u 0|) (|u 1|) = s_st * inner ℝ e_st u) →
        (e_st, 2) ∈ torusSectorPlanes →
        (e_st, -2) ∈ torusSectorPlanes →
        (e_st + e₂, 2) ∈ torusSectorPlanes →
        (e_st + e₂, -2) ∈ torusSectorPlanes →
        (e_st - e₂, 2) ∈ torusSectorPlanes →
        (e_st - e₂, -2) ∈ torusSectorPlanes →
        (e_st, -2) ∈ torusDistBranches →
        (-e_st, -2) ∈ torusDistBranches →
        (-e_st, 2) ∈ torusDistBranches →
        (e_st, 2) ∈ torusDistBranches →
        ∃ q ∈ torusDistBranches, ∀ u ∈ U, plTorusDist u = inner ℝ q.1 u + q.2 := by
      intro e_st s_st hs_st hM hp2 hm2 hadd_p2 hadd_m2 hsub_p2 hsub_m2 hb1 hb2 hb3 hb4
      have hbe2_p : (e₂, 0) ∈ torusDistBranches := by simp [torusDistBranches]
      have hbe2_m : (-e₂, 0) ∈ torusDistBranches := by simp [torusDistBranches]
      rcases hs_st with rfl | rfl <;> rcases hs₂ with rfl | rfl
      · rcases hSec (e_st, 2) hp2 with hle2 | hge2
        · rcases hSec (e_st + e₂, 2) hadd_p2 with hmit | hmit
          · refine ⟨(-e_st, 2), hb3, fun u hu => ?_⟩
            have h1 := hM u hu; have h2 := hs₂_eq u hu
            have h3 := hle2 u hu; have h4 := hmit u hu
            rw [inner_add_left] at h4
            dsimp only [plTorusDist]
            rw [h1, one_mul, abs_of_nonpos (by linarith), h2, one_mul,
              max_eq_left (by linarith), inner_neg_left]
            ring
          · refine ⟨(e₂, 0), hbe2_p, fun u hu => ?_⟩
            have h1 := hM u hu; have h2 := hs₂_eq u hu
            have h3 := hle2 u hu; have h4 := hmit u hu
            rw [inner_add_left] at h4
            dsimp only [plTorusDist]
            rw [h1, one_mul, abs_of_nonpos (by linarith), h2, one_mul,
              max_eq_right (by linarith)]
            ring
        · rcases hSec (e_st - e₂, 2) hsub_p2 with hmit | hmit
          · refine ⟨(e₂, 0), hbe2_p, fun u hu => ?_⟩
            have h1 := hM u hu; have h2 := hs₂_eq u hu
            have h3 := hge2 u hu; have h4 := hmit u hu
            rw [inner_sub_left] at h4
            dsimp only [plTorusDist]
            rw [h1, one_mul, abs_of_nonneg (by linarith), h2, one_mul,
              max_eq_right (by linarith)]
            ring
          · refine ⟨(e_st, -2), hb1, fun u hu => ?_⟩
            have h1 := hM u hu; have h2 := hs₂_eq u hu
            have h3 := hge2 u hu; have h4 := hmit u hu
            rw [inner_sub_left] at h4
            dsimp only [plTorusDist]
            rw [h1, one_mul, abs_of_nonneg (by linarith), h2, one_mul,
              max_eq_left (by linarith)]
            ring
      · rcases hSec (e_st, 2) hp2 with hle2 | hge2
        · rcases hSec (e_st - e₂, 2) hsub_p2 with hmit | hmit
          · refine ⟨(-e_st, 2), hb3, fun u hu => ?_⟩
            have h1 := hM u hu; have h2 := hs₂_eq u hu
            have h3 := hle2 u hu; have h4 := hmit u hu
            rw [inner_sub_left] at h4
            dsimp only [plTorusDist]
            rw [h1, one_mul, abs_of_nonpos (by linarith), h2,
              max_eq_left (by linarith), inner_neg_left]
            ring
          · refine ⟨(-e₂, 0), hbe2_m, fun u hu => ?_⟩
            have h1 := hM u hu; have h2 := hs₂_eq u hu
            have h3 := hle2 u hu; have h4 := hmit u hu
            rw [inner_sub_left] at h4
            dsimp only [plTorusDist]
            rw [h1, one_mul, abs_of_nonpos (by linarith), h2,
              max_eq_right (by linarith), inner_neg_left]
            ring
        · rcases hSec (e_st + e₂, 2) hadd_p2 with hmit | hmit
          · refine ⟨(-e₂, 0), hbe2_m, fun u hu => ?_⟩
            have h1 := hM u hu; have h2 := hs₂_eq u hu
            have h3 := hge2 u hu; have h4 := hmit u hu
            rw [inner_add_left] at h4
            dsimp only [plTorusDist]
            rw [h1, one_mul, abs_of_nonneg (by linarith), h2,
              max_eq_right (by linarith), inner_neg_left]
            ring
          · refine ⟨(e_st, -2), hb1, fun u hu => ?_⟩
            have h1 := hM u hu; have h2 := hs₂_eq u hu
            have h3 := hge2 u hu; have h4 := hmit u hu
            rw [inner_add_left] at h4
            dsimp only [plTorusDist]
            rw [h1, one_mul, abs_of_nonneg (by linarith), h2,
              max_eq_left (by linarith)]
            ring
      · rcases hSec (e_st, -2) hm2 with hle2 | hge2
        · rcases hSec (e_st + e₂, -2) hadd_m2 with hmit | hmit
          · refine ⟨(-e_st, -2), hb2, fun u hu => ?_⟩
            have h1 := hM u hu; have h2 := hs₂_eq u hu
            have h3 := hle2 u hu; have h4 := hmit u hu
            rw [inner_add_left] at h4
            dsimp only [plTorusDist]
            rw [h1, abs_of_nonneg (by linarith), h2, one_mul,
              max_eq_left (by linarith), inner_neg_left]
            ring
          · refine ⟨(e₂, 0), hbe2_p, fun u hu => ?_⟩
            have h1 := hM u hu; have h2 := hs₂_eq u hu
            have h3 := hle2 u hu; have h4 := hmit u hu
            rw [inner_add_left] at h4
            dsimp only [plTorusDist]
            rw [h1, abs_of_nonneg (by linarith), h2, one_mul,
              max_eq_right (by linarith)]
            ring
        · rcases hSec (e_st - e₂, -2) hsub_m2 with hmit | hmit
          · refine ⟨(e₂, 0), hbe2_p, fun u hu => ?_⟩
            have h1 := hM u hu; have h2 := hs₂_eq u hu
            have h3 := hge2 u hu; have h4 := hmit u hu
            rw [inner_sub_left] at h4
            dsimp only [plTorusDist]
            rw [h1, abs_of_nonpos (by linarith), h2, one_mul,
              max_eq_right (by linarith)]
            ring
          · refine ⟨(e_st, 2), hb4, fun u hu => ?_⟩
            have h1 := hM u hu; have h2 := hs₂_eq u hu
            have h3 := hge2 u hu; have h4 := hmit u hu
            rw [inner_sub_left] at h4
            dsimp only [plTorusDist]
            rw [h1, abs_of_nonpos (by linarith), h2, one_mul,
              max_eq_left (by linarith)]
            ring
      · rcases hSec (e_st, -2) hm2 with hle2 | hge2
        · rcases hSec (e_st - e₂, -2) hsub_m2 with hmit | hmit
          · refine ⟨(-e_st, -2), hb2, fun u hu => ?_⟩
            have h1 := hM u hu; have h2 := hs₂_eq u hu
            have h3 := hle2 u hu; have h4 := hmit u hu
            rw [inner_sub_left] at h4
            dsimp only [plTorusDist]
            rw [h1, abs_of_nonneg (by linarith), h2,
              max_eq_left (by linarith), inner_neg_left]
            ring
          · refine ⟨(-e₂, 0), hbe2_m, fun u hu => ?_⟩
            have h1 := hM u hu; have h2 := hs₂_eq u hu
            have h3 := hle2 u hu; have h4 := hmit u hu
            rw [inner_sub_left] at h4
            dsimp only [plTorusDist]
            rw [h1, abs_of_nonneg (by linarith), h2,
              max_eq_right (by linarith), inner_neg_left]
            ring
        · rcases hSec (e_st + e₂, -2) hadd_m2 with hmit | hmit
          · refine ⟨(-e₂, 0), hbe2_m, fun u hu => ?_⟩
            have h1 := hM u hu; have h2 := hs₂_eq u hu
            have h3 := hge2 u hu; have h4 := hmit u hu
            rw [inner_add_left] at h4
            dsimp only [plTorusDist]
            rw [h1, abs_of_nonpos (by linarith), h2,
              max_eq_right (by linarith), inner_neg_left]
            ring
          · refine ⟨(e_st, 2), hb4, fun u hu => ?_⟩
            have h1 := hM u hu; have h2 := hs₂_eq u hu
            have h3 := hge2 u hu; have h4 := hmit u hu
            rw [inner_add_left] at h4
            dsimp only [plTorusDist]
            rw [h1, abs_of_nonpos (by linarith), h2,
              max_eq_left (by linarith)]
            ring
    rcases hCmp01 with h01 | h10
    · refine hAxisBranch e₁ s₁ hs₁
        (fun u hu => by rw [max_eq_right (h01 u hu), hs₁_eq u hu])
        (by simp [torusSectorPlanes]) (by simp [torusSectorPlanes])
        (by simp [torusSectorPlanes]) (by simp [torusSectorPlanes])
        (by simp [torusSectorPlanes]) (by simp [torusSectorPlanes])
        (by simp [torusDistBranches]) (by simp [torusDistBranches])
        (by simp [torusDistBranches]) (by simp [torusDistBranches])
    · refine hAxisBranch e₀ s₀ hs₀
        (fun u hu => by rw [max_eq_left (h10 u hu), hs₀_eq u hu])
        (by simp [torusSectorPlanes]) (by simp [torusSectorPlanes])
        (by simp [torusSectorPlanes]) (by simp [torusSectorPlanes])
        (by simp [torusSectorPlanes]) (by simp [torusSectorPlanes])
        (by simp [torusDistBranches]) (by simp [torusDistBranches])
        (by simp [torusDistBranches]) (by simp [torusDistBranches])

  
  
  
  obtain ⟨R₀_ball, hSubBall⟩ := hComp_V.isBounded.subset_closedBall (0 : R3)
  let R_box : ℝ := max R₀_ball 0 + 1
  have hR_box : 0 < R_box := by
    dsimp only [R_box]
    linarith [le_max_right R₀_ball 0]
  have hV_cube : V_out ⊆ openCube3 R_box := by
    intro y hy i
    have hnorm : ‖y‖ ≤ R₀_ball := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hSubBall hy
    have hcoord : |y i| ≤ ‖y‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y i
    have hR0_le : R₀_ball ≤ max R₀_ball 0 := le_max_left R₀_ball 0
    dsimp only [R_box]
    linarith

  have hStrict_out : ∀ y ∈ W, 7 / 16 < plTorusDist (Φ_col y) →
      Φ_col y ∈ plTorusShell (7 / 16) (1 / 2) ∧ β_out (Φ_col y) = y := by
    intro y hy hgt
    have hy_not_in :
        y ∉ β_in '' {v : R3 | v ∈ plTorusShell (1 / 4) (5 / 16) ∧ plTorusDist v < 5 / 16} := by
      rintro ⟨v, ⟨hv_sh, hv_lt⟩, rfl⟩
      rw [hInv_βin v hv_sh] at hgt
      linarith
    have hy_in_out :
        y ∈ β_out '' {u : R3 | u ∈ plTorusShell (7 / 16) (1 / 2) ∧ 7 / 16 < plTorusDist u} := by
      by_contra hnot
      have hmid := (hMid_Φcol y hy hnot hy_not_in).2
      linarith
    rcases hy_in_out with ⟨u, ⟨hu_sh, _⟩, rfl⟩
    rw [hInv_βout u hu_sh]
    exact ⟨hu_sh, rfl⟩

  have hStrict_in : ∀ y ∈ W, plTorusDist (Φ_col y) < 5 / 16 →
      Φ_col y ∈ plTorusShell (1 / 4) (5 / 16) ∧ β_in (Φ_col y) = y := by
    intro y hy hlt
    have hy_not_out :
        y ∉ β_out '' {u : R3 | u ∈ plTorusShell (7 / 16) (1 / 2) ∧ 7 / 16 < plTorusDist u} := by
      rintro ⟨u, ⟨hu_sh, hu_gt⟩, rfl⟩
      rw [hInv_βout u hu_sh] at hlt
      linarith
    have hy_in_in :
        y ∈ β_in '' {v : R3 | v ∈ plTorusShell (1 / 4) (5 / 16) ∧ plTorusDist v < 5 / 16} := by
      by_contra hnot
      have hmid := (hMid_Φcol y hy hy_not_out hnot).1
      linarith
    rcases hy_in_in with ⟨v, ⟨hv_sh, _⟩, rfl⟩
    rw [hInv_βin v hv_sh]
    exact ⟨hv_sh, rfl⟩

  have hAff_decomp : ∀ (A : R3 →ᵃ[ℝ] R3) (x : R3), A x = A.linear x + A 0 := by
    intro A x
    simpa only [vadd_eq_add, add_zero] using A.map_vadd 0 x

  have hDetAdj : ∀ (A B : R3 →ᵃ[ℝ] R3) (y₁ : R3) (δ : ℝ),
      0 < δ →
      0 < σ_ori * LinearMap.det B.linear →
      (∀ x ∈ Metric.ball y₁ δ, B (A x) = x) →
      0 < σ_ori * LinearMap.det A.linear ∧
      (∀ w : R3, w ≠ 0 → LinearMap.adjoint A.linear w ≠ 0) := by
    intro A B y₁ δ hδ hDetB hBA
    have hy₁_eq : B (A y₁) = y₁ := hBA y₁ (Metric.mem_ball_self hδ)
    have hLeftInv : ∀ v : R3, B.linear (A.linear v) = v := by
      intro v
      by_cases hv : v = 0
      · subst hv; simp
      · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
        let t : ℝ := δ / (2 * ‖v‖)
        have ht_pos : 0 < t := div_pos hδ (by linarith)
        have ht_ne : t ≠ 0 := ne_of_gt ht_pos
        have hInBall : t • v + y₁ ∈ Metric.ball y₁ δ := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, norm_smul,
            Real.norm_of_nonneg (le_of_lt ht_pos)]
          have hmul : t * ‖v‖ = δ / 2 := by
            dsimp only [t]
            field_simp [ne_of_gt hv_pos]
          linarith
        have hEval := hBA (t • v + y₁) hInBall
        have hMapA : A (t • v + y₁) = t • A.linear v + A y₁ := by
          simpa only [vadd_eq_add, LinearMap.map_smul] using A.map_vadd y₁ (t • v)
        have hMapB : B (t • A.linear v + A y₁) = t • B.linear (A.linear v) + B (A y₁) := by
          simpa only [vadd_eq_add, LinearMap.map_smul] using B.map_vadd (A y₁) (t • A.linear v)
        rw [hMapA, hMapB, hy₁_eq] at hEval
        have hSmulEq : t • B.linear (A.linear v) = t • v := add_right_cancel hEval
        calc B.linear (A.linear v) = t⁻¹ • (t • B.linear (A.linear v)) :=
              (inv_smul_smul₀ ht_ne _).symm
          _ = t⁻¹ • (t • v) := by rw [hSmulEq]
          _ = v := inv_smul_smul₀ ht_ne v
    have hComp : B.linear.comp A.linear = LinearMap.id := LinearMap.ext hLeftInv
    have hDetProd : LinearMap.det B.linear * LinearMap.det A.linear = 1 := by
      simpa only [LinearMap.det_comp, LinearMap.det_id] using congrArg LinearMap.det hComp
    have hσ_sq : σ_ori * σ_ori = 1 := by
      rcases hσ_ori with rfl | rfl <;> norm_num
    have hSignedProd : (σ_ori * LinearMap.det B.linear) * (σ_ori * LinearMap.det A.linear) = 1 := by
      calc (σ_ori * LinearMap.det B.linear) * (σ_ori * LinearMap.det A.linear)
          = (σ_ori * σ_ori) * (LinearMap.det B.linear * LinearMap.det A.linear) := by ring
        _ = 1 * 1 := by rw [hσ_sq, hDetProd]
        _ = 1 := one_mul 1
    refine ⟨by nlinarith, ?_⟩
    intro w hw hAdj0
    have hInjA : Function.Injective A.linear := Function.LeftInverse.injective hLeftInv
    have hSurjA : Function.Surjective A.linear := LinearMap.injective_iff_surjective.mp hInjA
    obtain ⟨v, hv⟩ := hSurjA w
    have hInnerZero : inner ℝ w w = 0 := by
      calc inner ℝ w w = inner ℝ w (A.linear v) := by rw [hv]
        _ = inner ℝ (LinearMap.adjoint A.linear w) v :=
            (LinearMap.adjoint_inner_left A.linear v w).symm
        _ = inner ℝ (0 : R3) v := by rw [hAdj0]
        _ = 0 := inner_zero_left v
    exact hw (inner_self_eq_zero.mp hInnerZero)

  have hOpenCube : IsOpen (openCube3 R_box) := by
    have hEq : openCube3 R_box = ⋂ i : Fin 3, {x : R3 | |x i| < R_box} := by
      ext x; simp [openCube3]
    rw [hEq]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (hCont_coord i).abs continuous_const

  let Ω : Set R3 := interior W ∩ openCube3 R_box
  let Ω_mid : Set R3 := {x : R3 | x ∈ Ω ∧ 19 / 64 < plTorusDist (Φ_col x) ∧ plTorusDist (Φ_col x) < 29 / 64}

  have hOpen_Ω : IsOpen Ω := isOpen_interior.inter hOpenCube
  have hSub_Ω : W_mid ⊆ Ω := by
    intro y hy
    refine ⟨?_, hV_cube hy.1.1⟩
    rw [hInt_W]
    exact hSub_mid hy

  have hOpen_Ωmid : IsOpen Ω_mid := by
    have hCont_rΦ : ContinuousOn (fun x : R3 => plTorusDist (Φ_col x)) Ω :=
      hCont_dist.comp_continuousOn (hPA_Φcol.1.mono (fun _ hx => interior_subset hx.1))
    have hEq : Ω_mid = Ω ∩ (fun x : R3 => plTorusDist (Φ_col x)) ⁻¹' Set.Ioo (19 / 64 : ℝ) (29 / 64) :=
      rfl
    rw [hEq]
    exact hCont_rΦ.isOpen_inter_preimage hOpen_Ω isOpen_Ioo

  let radialScale : R3 → ℝ → R3 := fun u lam =>
    let M : ℝ := max (|u 0|) (|u 1|)
    let c : ℝ := (2 + lam * (M - 2)) / M
    BraidClosure.mkR3 (c * u 0) (c * u 1) (lam * u 2)

  have hRadialProps : ∀ u : R3, plTorusDist u ≤ 1 / 2 →
      radialScale u 1 = u ∧
      Continuous (fun lam : ℝ => radialScale u lam) ∧
      (∀ lam ∈ Set.Icc (1 / 2 : ℝ) (3 / 2),
        plTorusDist (radialScale u lam) = lam * plTorusDist u) := by
    intro u hu
    let M : ℝ := max (|u 0|) (|u 1|)
    have h1 : |M - 2| ≤ 1 / 2 := le_trans (le_max_left _ _) hu
    have hM_lo : 3 / 2 ≤ M := by linarith [(abs_le.mp h1).1]
    have hM_pos : 0 < M := by linarith
    have hM_ne : M ≠ 0 := ne_of_gt hM_pos
    refine ⟨?_, ?_, ?_⟩
    · ext i
      have hc1 : (2 + (1 : ℝ) * (M - 2)) / M = 1 := by
        rw [show 2 + (1 : ℝ) * (M - 2) = M by ring, div_self hM_ne]
      fin_cases i
      · change ((2 + (1 : ℝ) * (M - 2)) / M) * u 0 = u 0; rw [hc1, one_mul]
      · change ((2 + (1 : ℝ) * (M - 2)) / M) * u 1 = u 1; rw [hc1, one_mul]
      · change (1 : ℝ) * u 2 = u 2; rw [one_mul]
    · refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i <;> dsimp [radialScale, BraidClosure.mkR3]
      · exact (((continuous_const.add (continuous_id.mul continuous_const)).div_const M).mul
          continuous_const)
      · exact (((continuous_const.add (continuous_id.mul continuous_const)).div_const M).mul
          continuous_const)
      · exact continuous_id.mul continuous_const
    · intro lam ⟨hlam_lo, hlam_hi⟩
      have hlam_nonneg : 0 ≤ lam := by linarith
      have hnum_pos : 0 < 2 + lam * (M - 2) := by
        have hM2_lo : -(1 / 2 : ℝ) ≤ M - 2 := by linarith [(abs_le.mp h1).1]
        nlinarith
      have hc_pos : 0 < (2 + lam * (M - 2)) / M := div_pos hnum_pos hM_pos
      have hc_nonneg : 0 ≤ (2 + lam * (M - 2)) / M := le_of_lt hc_pos
      let c : ℝ := (2 + lam * (M - 2)) / M
      have hr0 : (radialScale u lam) 0 = c * u 0 := rfl
      have hr1 : (radialScale u lam) 1 = c * u 1 := rfl
      have hr2 : (radialScale u lam) 2 = lam * u 2 := rfl
      have hmax_c : max (|c * u 0|) (|c * u 1|) = 2 + lam * (M - 2) := by
        rw [abs_mul, abs_mul, abs_of_pos hc_pos, ← mul_max_of_nonneg _ _ hc_nonneg]
        dsimp only [c, M]
        exact div_mul_cancel₀ _ hM_ne
      dsimp only [plTorusDist]
      rw [hr0, hr1, hr2, hmax_c,
        show 2 + lam * (M - 2) - 2 = lam * (M - 2) by ring,
        abs_mul, abs_mul, abs_of_nonneg hlam_nonneg,
        ← mul_max_of_nonneg _ _ hlam_nonneg]

  have hClos_Ωmid : W_mid ⊆ closure Ω_mid := by
    intro y hy
    have hy_Ω : y ∈ Ω := hSub_Ω hy
    rcases hy with ⟨hyW, h19, h29⟩
    rw [mem_closure_iff]
    intro U_nhd hOpen_U hy_U
    rcases lt_or_eq_of_le h19 with hgt19 | heq19
    · rcases lt_or_eq_of_le h29 with hlt29 | heq29
      · exact ⟨y, hy_U, hy_Ω, hgt19, hlt29⟩
      · obtain ⟨hu_sh, hβ_y⟩ := hStrict_out y hyW (by linarith)
        let u : R3 := Φ_col y
        have hu_dist : plTorusDist u = 29 / 64 := heq29
        obtain ⟨hRad1, hRadCont, hRadDist⟩ := hRadialProps u hu_sh.2
        have hMapsRad : Set.MapsTo (radialScale u) (Set.Icc (31 / 32 : ℝ) 1)
            (plTorusShell (7 / 16) (1 / 2)) := by
          intro lam ⟨hlo, hhi⟩
          have hd := hRadDist lam ⟨by linarith, by linarith⟩
          rw [hu_dist] at hd
          exact ⟨show 7 / 16 ≤ plTorusDist (radialScale u lam) by linarith,
                 show plTorusDist (radialScale u lam) ≤ 1 / 2 by linarith⟩
        have hCont_bg : ContinuousOn (fun lam : ℝ => β_out (radialScale u lam))
            (Set.Icc (31 / 32 : ℝ) 1) :=
          hOri_βout.1.comp hRadCont.continuousOn hMapsRad
        obtain ⟨ε, hε, hBall_UO⟩ :=
          Metric.isOpen_iff.mp (hOpen_U.inter hOpen_Ω) y ⟨hy_U, hy_Ω⟩
        obtain ⟨δ, hδ, hCont_δ⟩ :=
          Metric.continuousOn_iff.mp hCont_bg 1 ⟨by norm_num, le_rfl⟩ ε hε
        let step : ℝ := min (δ / 2) (1 / 64)
        have hstep_pos : 0 < step := lt_min (by linarith) (by norm_num)
        have hstep_le1 : step ≤ δ / 2 := min_le_left _ _
        have hstep_le2 : step ≤ 1 / 64 := min_le_right _ _
        let lam₀ : ℝ := 1 - step
        have hlam₀_mem : lam₀ ∈ Set.Icc (31 / 32 : ℝ) 1 :=
          ⟨by dsimp [lam₀]; linarith, by dsimp [lam₀]; linarith⟩
        have hdist_lam₀ : dist lam₀ 1 < δ := by
          rw [Real.dist_eq, show lam₀ - 1 = -step by dsimp [lam₀]; ring,
            abs_neg, abs_of_pos hstep_pos]
          linarith
        have hInBall : β_out (radialScale u lam₀) ∈ Metric.ball y ε := by
          have hg1 : β_out (radialScale u 1) = y := by rw [hRad1]; exact hβ_y
          rw [← hg1]
          exact hCont_δ lam₀ hlam₀_mem hdist_lam₀
        obtain ⟨hy'_U, hy'_Ω⟩ := hBall_UO hInBall
        have hu'_sh : radialScale u lam₀ ∈ plTorusShell (7 / 16) (1 / 2) := hMapsRad hlam₀_mem
        have hd' : plTorusDist (Φ_col (β_out (radialScale u lam₀))) = lam₀ * (29 / 64) := by
          rw [hInv_βout _ hu'_sh, hRadDist lam₀ ⟨by linarith [hlam₀_mem.1], by linarith [hlam₀_mem.2]⟩,
            hu_dist]
        refine ⟨β_out (radialScale u lam₀), hy'_U, hy'_Ω, ?_, ?_⟩
        · rw [hd']; dsimp only [lam₀]; linarith
        · rw [hd']; dsimp only [lam₀]; linarith
    · have heq19' : plTorusDist (Φ_col y) = 19 / 64 := heq19.symm
      obtain ⟨hv_sh, hβ_y⟩ := hStrict_in y hyW (by linarith)
      let v : R3 := Φ_col y
      have hv_dist : plTorusDist v = 19 / 64 := heq19'
      obtain ⟨hRad1, hRadCont, hRadDist⟩ := hRadialProps v (by linarith [hv_sh.2])
      have hMapsRad : Set.MapsTo (radialScale v) (Set.Icc (1 : ℝ) (33 / 32))
          (plTorusShell (1 / 4) (5 / 16)) := by
        intro lam ⟨hlo, hhi⟩
        have hd := hRadDist lam ⟨by linarith, by linarith⟩
        rw [hv_dist] at hd
        exact ⟨show 1 / 4 ≤ plTorusDist (radialScale v lam) by linarith,
               show plTorusDist (radialScale v lam) ≤ 5 / 16 by linarith⟩
      have hCont_bg : ContinuousOn (fun lam : ℝ => β_in (radialScale v lam))
          (Set.Icc (1 : ℝ) (33 / 32)) :=
        hOri_βin.1.comp hRadCont.continuousOn hMapsRad
      obtain ⟨ε, hε, hBall_UO⟩ :=
        Metric.isOpen_iff.mp (hOpen_U.inter hOpen_Ω) y ⟨hy_U, hy_Ω⟩
      obtain ⟨δ, hδ, hCont_δ⟩ :=
        Metric.continuousOn_iff.mp hCont_bg 1 ⟨le_rfl, by norm_num⟩ ε hε
      let step : ℝ := min (δ / 2) (1 / 64)
      have hstep_pos : 0 < step := lt_min (by linarith) (by norm_num)
      have hstep_le1 : step ≤ δ / 2 := min_le_left _ _
      have hstep_le2 : step ≤ 1 / 64 := min_le_right _ _
      let lam₀ : ℝ := 1 + step
      have hlam₀_mem : lam₀ ∈ Set.Icc (1 : ℝ) (33 / 32) :=
        ⟨by dsimp [lam₀]; linarith, by dsimp [lam₀]; linarith⟩
      have hdist_lam₀ : dist lam₀ 1 < δ := by
        rw [Real.dist_eq, show lam₀ - 1 = step by dsimp [lam₀]; ring, abs_of_pos hstep_pos]
        linarith
      have hInBall : β_in (radialScale v lam₀) ∈ Metric.ball y ε := by
        have hg1 : β_in (radialScale v 1) = y := by rw [hRad1]; exact hβ_y
        rw [← hg1]
        exact hCont_δ lam₀ hlam₀_mem hdist_lam₀
      obtain ⟨hy'_U, hy'_Ω⟩ := hBall_UO hInBall
      have hv'_sh : radialScale v lam₀ ∈ plTorusShell (1 / 4) (5 / 16) := hMapsRad hlam₀_mem
      have hd' : plTorusDist (Φ_col (β_in (radialScale v lam₀))) = lam₀ * (19 / 64) := by
        rw [hInv_βin _ hv'_sh, hRadDist lam₀ ⟨by linarith [hlam₀_mem.1], by linarith [hlam₀_mem.2]⟩,
          hv_dist]
      refine ⟨β_in (radialScale v lam₀), hy'_U, hy'_Ω, ?_, ?_⟩
      · rw [hd']; dsimp only [lam₀]; linarith
      · rw [hd']; dsimp only [lam₀]; linarith

  
  
  
  obtain ⟨cells_Φ, hPart_Φ, hAff_Φ⟩ := hPA_Φcol.2
  obtain ⟨cells_βout, hPart_βout, hAff_βout⟩ := hOri_βout.2
  obtain ⟨cells_βin, hPart_βin, hAff_βin⟩ := hOri_βin.2

  let A_Φ : Fin cells_Φ.length → (R3 →ᵃ[ℝ] R3) :=
    fun i => Classical.choose (hAff_Φ (cells_Φ[i.val]'i.isLt) (List.getElem_mem _))
  have hA_Φ : ∀ i : Fin cells_Φ.length,
      Set.EqOn Φ_col (A_Φ i) (polyCellSet (cells_Φ[i.val]'i.isLt)) :=
    fun i => Classical.choose_spec (hAff_Φ (cells_Φ[i.val]'i.isLt) (List.getElem_mem _))

  let modelAll : List (R3 × ℝ) :=
    torusModelPlanes ++ cells_βout.flatten ++ cells_βin.flatten
  let pulledPlanes : List (R3 × ℝ) :=
    (List.finRange cells_Φ.length).flatMap (fun i =>
      modelAll.map (fun q =>
        (LinearMap.adjoint (A_Φ i).linear q.1, q.2 - inner ℝ q.1 (A_Φ i 0))))
  let rawPlanes : List (R3 × ℝ) :=
    cells_W.flatten ++ cells_Φ.flatten ++ pulledPlanes
  let planes : List (R3 × ℝ) :=
    rawPlanes.filter (fun p => @decide (p.1 ≠ 0) (Classical.propDecidable _))

  have hPlanes_nz : ∀ p ∈ planes, p.1 ≠ 0 := by
    intro p hp
    have hdec := (List.mem_filter.mp hp).2
    simpa only [decide_eq_true_eq] using hdec

  have hMemPlanes_of_raw : ∀ p ∈ rawPlanes, p.1 ≠ 0 → p ∈ planes := by
    intro p hp hnz
    exact List.mem_filter.mpr ⟨hp, by simpa only [decide_eq_true_eq] using hnz⟩

  have hCellW_in_planes : ∀ H ∈ cells_W, ∀ p ∈ H, p.1 ≠ 0 → p ∈ planes := by
    intro H hH p hp hnz
    apply hMemPlanes_of_raw
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatten.mpr ⟨H, hH, hp⟩))
    · exact hnz

  have hCellΦ_in_planes : ∀ H ∈ cells_Φ, ∀ p ∈ H, p.1 ≠ 0 → p ∈ planes := by
    intro H hH p hp hnz
    apply hMemPlanes_of_raw
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatten.mpr ⟨H, hH, hp⟩))
    · exact hnz

  have hPulled_in_planes : ∀ (i : Fin cells_Φ.length), ∀ q ∈ modelAll,
      LinearMap.adjoint (A_Φ i).linear q.1 ≠ 0 →
      (LinearMap.adjoint (A_Φ i).linear q.1, q.2 - inner ℝ q.1 (A_Φ i 0)) ∈ planes := by
    intro i q hq hnz
    apply hMemPlanes_of_raw
    · exact List.mem_append_right _
        (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨q, hq, rfl⟩⟩)
    · exact hnz

  
  
  
  let ch : List Bool → PolyCell3 := pullbackSignChamber R_box planes

  have hAllBool : ∀ n : ℕ,
      (allBoolLists n).Nodup ∧ ∀ σ : List Bool, σ ∈ allBoolLists n ↔ σ.length = n := by
    intro n
    induction n with
    | zero =>
      refine ⟨List.nodup_singleton [], fun σ => ?_⟩
      simp [allBoolLists, List.length_eq_zero_iff]
    | succ k ih =>
      refine ⟨?_, ?_⟩
      · dsimp only [allBoolLists]
        refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
        · exact ih.1.map (fun _ _ h => (List.cons.inj h).2)
        · exact ih.1.map (fun _ _ h => (List.cons.inj h).2)
        · intro l₁ hl₁ l₂ hl₂ hEq
          rcases List.mem_map.mp hl₁ with ⟨bs₁, _, rfl⟩
          rcases List.mem_map.mp hl₂ with ⟨bs₂, _, rfl⟩
          exact Bool.noConfusion (List.cons.inj hEq).1
      · intro σ
        cases σ with
        | nil =>
          simp [allBoolLists]
        | cons b bs =>
          cases b <;> simp [allBoolLists, ih.2]

  have hClosedCell : ∀ H : PolyCell3, IsClosed (polyCellSet H) := by
    intro H
    induction H with
    | nil =>
      have hEq : polyCellSet [] = Set.univ := by ext x; simp [polyCellSet]
      rw [hEq]; exact isClosed_univ
    | cons p Hs ih =>
      have hEq : polyCellSet (p :: Hs) = {x : R3 | inner ℝ p.1 x ≤ p.2} ∩ polyCellSet Hs := by
        ext x; simp [polyCellSet]
      rw [hEq]
      exact (isClosed_le (continuous_const.inner continuous_id) continuous_const).inter ih

  have hUnionClosed : ∀ L : List (List Bool),
      IsClosed {x : R3 | ∃ σ ∈ L, x ∈ polyCellSet (ch σ)} := by
    intro L
    induction L with
    | nil =>
      have hEq : {x : R3 | ∃ σ ∈ ([] : List (List Bool)), x ∈ polyCellSet (ch σ)} = ∅ := by
        ext x; simp
      rw [hEq]; exact isClosed_empty
    | cons σ Ls ih =>
      have hEq : {x : R3 | ∃ τ ∈ σ :: Ls, x ∈ polyCellSet (ch τ)} =
          polyCellSet (ch σ) ∪ {x : R3 | ∃ τ ∈ Ls, x ∈ polyCellSet (ch τ)} := by
        ext x; simp [or_and_right, exists_or]
      rw [hEq]
      exact (hClosedCell (ch σ)).union ih

  have hStrictInt : ∀ H : PolyCell3, (∀ r ∈ H, r.1 ≠ 0) →
      interior (polyCellSet H) = {x : R3 | ∀ r ∈ H, inner ℝ r.1 x < r.2} := by
    intro H hNz
    have hOpenStrict : ∀ K : PolyCell3, IsOpen {x : R3 | ∀ r ∈ K, inner ℝ r.1 x < r.2} := by
      intro K
      induction K with
      | nil =>
        have hEq : {x : R3 | ∀ r ∈ ([] : PolyCell3), inner ℝ r.1 x < r.2} = Set.univ := by
          ext x; simp
        rw [hEq]; exact isOpen_univ
      | cons r Ks ih =>
        have hEq : {x : R3 | ∀ q ∈ r :: Ks, inner ℝ q.1 x < q.2} =
            {x : R3 | inner ℝ r.1 x < r.2} ∩ {x : R3 | ∀ q ∈ Ks, inner ℝ q.1 x < q.2} := by
          ext x; simp
        rw [hEq]
        exact (isOpen_lt (continuous_const.inner continuous_id) continuous_const).inter ih
    refine Set.Subset.antisymm ?_
      (interior_maximal (fun x hx r hr => le_of_lt (hx r hr)) (hOpenStrict H))
    intro x hx r hr
    obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    have hr_pos : 0 < ‖r.1‖ := norm_pos_iff.mpr (hNz r hr)
    let t : ℝ := ε / (2 * ‖r.1‖)
    have ht_pos : 0 < t := div_pos hε (by linarith)
    have hInBall : x + t • r.1 ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (le_of_lt ht_pos)]
      have hmul : t * ‖r.1‖ = ε / 2 := by
        dsimp only [t]
        field_simp [ne_of_gt hr_pos]
      linarith
    have hle : inner ℝ r.1 (x + t • r.1) ≤ r.2 := interior_subset (hBall hInBall) r hr
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at hle
    have hpos_prod : 0 < t * ‖r.1‖ ^ 2 := mul_pos ht_pos (sq_pos_of_pos hr_pos)
    linarith

  have hCubePlaneNz : ∀ r ∈ pullbackCubePlanes R_box, r.1 ≠ 0 := by
    intro r hr
    dsimp only [pullbackCubePlanes] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact he₀_nz
    · intro h; have h0 := congrArg (fun v : R3 => v 0) h; simp [BraidClosure.mkR3] at h0
    · exact he₁_nz
    · intro h; have h1 := congrArg (fun v : R3 => v 1) h; simp [BraidClosure.mkR3] at h1
    · exact he₂_nz
    · intro h; have h2 := congrArg (fun v : R3 => v 2) h; simp [BraidClosure.mkR3] at h2

  have hChNz : ∀ (σ : List Bool), ∀ r ∈ ch σ, r.1 ≠ 0 := by
    intro σ r hr
    rcases List.mem_append.mp hr with hcube | hzip
    · exact hCubePlaneNz r hcube
    · rcases List.mem_iff_getElem.mp hzip with ⟨k, hk, rfl⟩
      rw [List.getElem_zipWith]
      have hp_nz : (planes[k]'(by rw [List.length_zipWith] at hk; omega)).1 ≠ 0 :=
        hPlanes_nz _ (List.getElem_mem _)
      cases σ[k]'(by rw [List.length_zipWith] at hk; omega)
      · exact neg_ne_zero.mpr hp_nz
      · exact hp_nz

  have hAvoidHyperplanes : ∀ (L : List (R3 × ℝ)), (∀ p ∈ L, p.1 ≠ 0) →
      ∀ (G : Set R3), IsOpen G → G.Nonempty →
      ∃ z ∈ G, ∀ p ∈ L, inner ℝ p.1 z ≠ p.2 := by
    intro L hLNz
    induction L with
    | nil =>
      intro G _ ⟨z, hz⟩
      exact ⟨z, hz, fun _ hp => nomatch hp⟩
    | cons p Ls ih =>
      intro G hOpenG ⟨x₀, hx₀⟩
      have hp_nz : p.1 ≠ 0 := hLNz p List.mem_cons_self
      let G' : Set R3 := G ∩ {x : R3 | inner ℝ p.1 x ≠ p.2}
      have hOpenG' : IsOpen G' :=
        hOpenG.inter (isClosed_eq (continuous_const.inner continuous_id) continuous_const).isOpen_compl
      have hNeG' : G'.Nonempty := by
        by_cases hne : inner ℝ p.1 x₀ ≠ p.2
        · exact ⟨x₀, hx₀, hne⟩
        · have hEq_p : inner ℝ p.1 x₀ = p.2 := Classical.not_not.mp hne
          obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp hOpenG x₀ hx₀
          have hp_pos : 0 < ‖p.1‖ := norm_pos_iff.mpr hp_nz
          let t : ℝ := ε / (2 * ‖p.1‖)
          have ht_pos : 0 < t := div_pos hε (by linarith)
          have hInBall : x₀ + t • p.1 ∈ Metric.ball x₀ ε := by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg (le_of_lt ht_pos)]
            have hmul : t * ‖p.1‖ = ε / 2 := by
              dsimp only [t]
              field_simp [ne_of_gt hp_pos]
            linarith
          refine ⟨x₀ + t • p.1, hBall hInBall, ?_⟩
          change inner ℝ p.1 (x₀ + t • p.1) ≠ p.2
          rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hEq_p]
          have hpos_prod : 0 < t * ‖p.1‖ ^ 2 := mul_pos ht_pos (sq_pos_of_pos hp_pos)
          linarith
      obtain ⟨z, ⟨hzG, hzp⟩, hzLs⟩ := ih (fun q hq => hLNz q (List.mem_cons_of_mem _ hq)) G' hOpenG' hNeG'
      exact ⟨z, hzG, fun q hq => by rcases List.mem_cons.mp hq with rfl | hq'; exact hzp; exact hzLs q hq'⟩

  have hOpenWitness : ∀ G : Set R3, IsOpen G → G.Nonempty → G ⊆ openCube3 R_box →
      ∃ σ ∈ allBoolLists planes.length, (interior (polyCellSet (ch σ)) ∩ G).Nonempty := by
    intro G hOpenG hNeG hSubCube
    obtain ⟨z, hzG, hzAvoid⟩ := hAvoidHyperplanes planes hPlanes_nz G hOpenG hNeG
    let σ : List Bool := planes.map (fun p => @decide (inner ℝ p.1 z ≤ p.2) (Classical.propDecidable _))
    have hσ_len : σ.length = planes.length := List.length_map _
    refine ⟨σ, (hAllBool planes.length).2 σ |>.mpr hσ_len, z, ?_, hzG⟩
    rw [hStrictInt (ch σ) (hChNz σ)]
    intro r hr
    rcases List.mem_append.mp hr with hcube | hzip
    · have hz_cube : z ∈ openCube3 R_box := hSubCube hzG
      have hz0 := abs_lt.mp (hz_cube 0)
      have hz1 := abs_lt.mp (hz_cube 1)
      have hz2 := abs_lt.mp (hz_cube 2)
      dsimp only [pullbackCubePlanes] at hcube
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcube
      rcases hcube with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hInner]; simp [hMk0, hMk1, hMk2]; linarith
      · rw [hInner]; simp [hMk0, hMk1, hMk2]; linarith
      · rw [hInner]; simp [hMk0, hMk1, hMk2]; linarith
      · rw [hInner]; simp [hMk0, hMk1, hMk2]; linarith
      · rw [hInner]; simp [hMk0, hMk1, hMk2]; linarith
      · rw [hInner]; simp [hMk0, hMk1, hMk2]; linarith
    · rcases List.mem_iff_getElem.mp hzip with ⟨k, hk, rfl⟩
      have hk_p : k < planes.length := by rw [List.length_zipWith] at hk; omega
      rw [List.getElem_zipWith]
      have hne_k : inner ℝ (planes[k]'hk_p).1 z ≠ (planes[k]'hk_p).2 :=
        hzAvoid _ (List.getElem_mem _)
      dsimp only [σ]
      rw [List.getElem_map]
      by_cases hle_k : inner ℝ (planes[k]'hk_p).1 z ≤ (planes[k]'hk_p).2
      · simp only [hle_k, decide_true, ↓reduceIte]
        exact lt_of_le_of_ne hle_k hne_k
      · simp only [hle_k, decide_false, Bool.false_eq_true, ↓reduceIte, inner_neg_left]
        linarith

  have hPlaneSignInCh : ∀ σ : List Bool, σ.length = planes.length →
      ∀ p ∈ planes, p ∈ ch σ ∨ (-p.1, -p.2) ∈ ch σ := by
    intro σ hσ_len p hp
    rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
    have hk_zip : k < (List.zipWith (fun p (b : Bool) => if b then p else (-p.1, -p.2)) planes σ).length := by
      simp [List.length_zipWith, hσ_len, hk]
    have hMem : (List.zipWith (fun p (b : Bool) => if b then p else (-p.1, -p.2)) planes σ)[k]'hk_zip ∈ ch σ :=
      List.mem_append_right _ (List.getElem_mem _)
    rw [List.getElem_zipWith] at hMem
    cases hbit : σ[k]'(by omega)
    · simp only [hbit, Bool.false_eq_true, ↓reduceIte] at hMem
      exact Or.inr hMem
    · simp only [hbit, ↓reduceIte] at hMem
      exact Or.inl hMem

  have hChamberRefinesCell : ∀ σ : List Bool, σ.length = planes.length →
      ∀ H : PolyCell3, (∀ p ∈ H, p.1 ≠ 0 → p ∈ planes) →
      (interior (polyCellSet (ch σ)) ∩ polyCellSet H).Nonempty →
      polyCellSet (ch σ) ⊆ polyCellSet H := by
    intro σ hσ_len H hH_planes ⟨y₀, hy₀_int, hy₀_H⟩ x hx p hp
    by_cases hp0 : p.1 = 0
    · have hy₀_le : inner ℝ p.1 y₀ ≤ p.2 := hy₀_H p hp
      simpa only [hp0, inner_zero_left] using hy₀_le
    · rcases hPlaneSignInCh σ hσ_len p (hH_planes p hp hp0) with hp_in | hneg_in
      · exact hx p hp_in
      · exfalso
        rw [hStrictInt (ch σ) (hChNz σ)] at hy₀_int
        have hlt : inner ℝ (-p.1) y₀ < -p.2 := hy₀_int (-p.1, -p.2) hneg_in
        rw [inner_neg_left] at hlt
        have hle : inner ℝ p.1 y₀ ≤ p.2 := hy₀_H p hp
        linarith

  have hChamberPullbackPlane : ∀ σ : List Bool, σ.length = planes.length →
      ∀ (A : R3 →ᵃ[ℝ] R3) (q : R3 × ℝ),
      (LinearMap.adjoint A.linear q.1 ≠ 0 →
        (LinearMap.adjoint A.linear q.1, q.2 - inner ℝ q.1 (A 0)) ∈ planes) →
      ((∀ x ∈ polyCellSet (ch σ), inner ℝ q.1 (A x) ≤ q.2) ∨
       (∀ x ∈ polyCellSet (ch σ), q.2 ≤ inner ℝ q.1 (A x))) ∧
      (LinearMap.adjoint A.linear q.1 ≠ 0 →
        ∀ x ∈ interior (polyCellSet (ch σ)), inner ℝ q.1 (A x) ≠ q.2) := by
    intro σ hσ_len A q hq_in
    let v_adj : R3 := LinearMap.adjoint A.linear q.1
    let b_adj : ℝ := q.2 - inner ℝ q.1 (A 0)
    have hId : ∀ x : R3, inner ℝ q.1 (A x) = inner ℝ v_adj x + inner ℝ q.1 (A 0) := by
      intro x
      rw [hAff_decomp A x, inner_add_right, ← LinearMap.adjoint_inner_left A.linear x q.1]
    by_cases hv : v_adj = 0
    · refine ⟨?_, fun hne => absurd hv hne⟩
      rcases le_total (inner ℝ q.1 (A 0)) q.2 with hle | hge
      · exact Or.inl fun x _ => by rw [hId x, hv, inner_zero_left, zero_add]; exact hle
      · exact Or.inr fun x _ => by rw [hId x, hv, inner_zero_left, zero_add]; exact hge
    · rcases hPlaneSignInCh σ hσ_len (v_adj, b_adj) (hq_in hv) with hp_in | hneg_in
      · refine ⟨Or.inl fun x hx => ?_, fun _ x hx_int => ?_⟩
        · have h := hx (v_adj, b_adj) hp_in
          rw [hId x]; dsimp only [b_adj] at h; linarith
        · rw [hStrictInt (ch σ) (hChNz σ)] at hx_int
          have h := hx_int (v_adj, b_adj) hp_in
          rw [hId x]; dsimp only [b_adj] at h; linarith
      · refine ⟨Or.inr fun x hx => ?_, fun _ x hx_int => ?_⟩
        · have h := hx (-v_adj, -b_adj) hneg_in
          rw [inner_neg_left] at h
          rw [hId x]; dsimp only [b_adj] at h; linarith
        · rw [hStrictInt (ch σ) (hChNz σ)] at hx_int
          have h := hx_int (-v_adj, -b_adj) hneg_in
          rw [inner_neg_left] at h
          rw [hId x]; dsimp only [b_adj] at h; linarith

  have hChamberPullbackCell : ∀ σ : List Bool, σ.length = planes.length →
      ∀ (A : R3 →ᵃ[ℝ] R3) (K : PolyCell3),
      (∀ q ∈ K, LinearMap.adjoint A.linear q.1 ≠ 0 →
        (LinearMap.adjoint A.linear q.1, q.2 - inner ℝ q.1 (A 0)) ∈ planes) →
      (∃ y₁ ∈ interior (polyCellSet (ch σ)), A y₁ ∈ polyCellSet K) →
      ∀ x ∈ polyCellSet (ch σ), A x ∈ polyCellSet K := by
    intro σ hσ_len A K hK_planes ⟨y₁, hy₁_int, hy₁_K⟩ x hx q hq
    by_cases hv : LinearMap.adjoint A.linear q.1 = 0
    · have hy₁_le : inner ℝ q.1 (A y₁) ≤ q.2 := hy₁_K q hq
      rw [hAff_decomp A y₁, inner_add_right, ← LinearMap.adjoint_inner_left A.linear y₁ q.1,
          hv, inner_zero_left, zero_add] at hy₁_le
      rw [hAff_decomp A x, inner_add_right, ← LinearMap.adjoint_inner_left A.linear x q.1,
          hv, inner_zero_left, zero_add]
      exact hy₁_le
    · obtain ⟨hSplit, hNeInt⟩ := hChamberPullbackPlane σ hσ_len A q (hK_planes q hq)
      have hy₁_le : inner ℝ q.1 (A y₁) ≤ q.2 := hy₁_K q hq
      have hy₁_ne : inner ℝ q.1 (A y₁) ≠ q.2 := hNeInt hv y₁ hy₁_int
      have hy₁_lt : inner ℝ q.1 (A y₁) < q.2 := lt_of_le_of_ne hy₁_le hy₁_ne
      rcases hSplit with hLeAll | hGeAll
      · exact hLeAll x hx
      · exfalso
        have hy₁_ge := hGeAll y₁ (interior_subset hy₁_int)
        linarith

  
  
  
  let sigs_W : List (List Bool) :=
    (allBoolLists planes.length).filter (fun σ =>
      @decide ((interior (polyCellSet (ch σ))).Nonempty ∧ polyCellSet (ch σ) ⊆ W)
        (Classical.propDecidable _))
  let sigs_mid : List (List Bool) :=
    sigs_W.filter (fun σ =>
      @decide (∀ y ∈ polyCellSet (ch σ),
        19 / 64 ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ 29 / 64)
        (Classical.propDecidable _))

  have hsigsW_nodup : sigs_W.Nodup := (hAllBool planes.length).1.filter _
  have hsigsMid_nodup : sigs_mid.Nodup := hsigsW_nodup.filter _
  have hsigsMid_sub : ∀ σ ∈ sigs_mid, σ ∈ sigs_W :=
    fun _ h => (List.mem_filter.mp h).1
  have hsigsW_iff : ∀ σ : List Bool, σ ∈ sigs_W ↔
      σ.length = planes.length ∧
      (interior (polyCellSet (ch σ))).Nonempty ∧
      polyCellSet (ch σ) ⊆ W := by
    intro σ
    simp only [sigs_W, List.mem_filter, (hAllBool planes.length).2, decide_eq_true_eq]

  have hsigsMid_iff_of_W : ∀ σ ∈ sigs_W,
      σ ∈ sigs_mid ↔
        ∀ y ∈ polyCellSet (ch σ),
          19 / 64 ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ 29 / 64 := by
    intro σ hσW
    simp only [sigs_mid, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hσW, h⟩⟩

  have hPerChamberCore : ∀ σ ∈ sigs_W,
      (∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_col A (polyCellSet (ch σ)) ∧
        ((∃ y ∈ interior (polyCellSet (ch σ)),
            7 / 16 < plTorusDist (Φ_col y) ∨ plTorusDist (Φ_col y) < 5 / 16) →
          0 < σ_ori * LinearMap.det A.linear)) ∧
      (∃ r_aff : R3 →ᵃ[ℝ] ℝ, Set.EqOn (fun y => plTorusDist (Φ_col y)) r_aff (polyCellSet (ch σ))) ∧
      ((∀ y ∈ polyCellSet (ch σ), 0 ≤ (Φ_col y) 0) ∨ (∀ y ∈ polyCellSet (ch σ), (Φ_col y) 0 ≤ 0)) ∧
      (∀ r₀ ∈ levelRadii,
        ((∀ y ∈ polyCellSet (ch σ), plTorusDist (Φ_col y) ≤ r₀) ∨
         (∀ y ∈ polyCellSet (ch σ), r₀ ≤ plTorusDist (Φ_col y))) ∧
        (∀ y ∈ interior (polyCellSet (ch σ)), plTorusDist (Φ_col y) ≠ r₀)) := by
    intro σ hσW
    obtain ⟨hσ_len, ⟨y₀, hy₀_int⟩, hσ_subW⟩ := (hsigsW_iff σ).mp hσW
    have hy₀_W : y₀ ∈ W := hσ_subW (interior_subset hy₀_int)
    have hy₀_cellΦ : y₀ ∈ {x : R3 | ∃ H ∈ cells_Φ, x ∈ polyCellSet H} := hPart_Φ.2.2 ▸ hy₀_W
    rcases hy₀_cellΦ with ⟨H_Φ, hH_Φ, hy₀_HΦ⟩
    rcases List.mem_iff_getElem.mp hH_Φ with ⟨idx, hidx, rfl⟩
    let i_Φ : Fin cells_Φ.length := ⟨idx, hidx⟩
    have hSubCellΦ : polyCellSet (ch σ) ⊆ polyCellSet (cells_Φ[i_Φ.val]'i_Φ.isLt) :=
      hChamberRefinesCell σ hσ_len _ (hCellΦ_in_planes _ (List.getElem_mem _))
        ⟨y₀, hy₀_int, hy₀_HΦ⟩
    let A : R3 →ᵃ[ℝ] R3 := A_Φ i_Φ
    have hEqA : Set.EqOn Φ_col A (polyCellSet (ch σ)) := (hA_Φ i_Φ).mono hSubCellΦ

    have hCollarHit : ∀ y₁ ∈ interior (polyCellSet (ch σ)),
        7 / 16 < plTorusDist (Φ_col y₁) ∨ plTorusDist (Φ_col y₁) < 5 / 16 →
        0 < σ_ori * LinearMap.det A.linear ∧
        (∀ w : R3, w ≠ 0 → LinearMap.adjoint A.linear w ≠ 0) := by
      intro y₁ hy₁_int hCol
      have hy₁_eqA : Φ_col y₁ = A y₁ := hEqA (interior_subset hy₁_int)
      have hCont_rA : Continuous (fun x : R3 => plTorusDist (A x)) :=
        hCont_dist.comp A.continuous_of_finiteDimensional
      rcases hCol with hgt | hlt
      · have hgtA : 7 / 16 < plTorusDist (A y₁) := hy₁_eqA ▸ hgt
        let O_ball : Set R3 := interior (polyCellSet (ch σ)) ∩ {x : R3 | 7 / 16 < plTorusDist (A x)}
        have hOpen_Ob : IsOpen O_ball :=
          isOpen_interior.inter (isOpen_lt continuous_const hCont_rA)
        obtain ⟨δ, hδ, hBall_sub⟩ := Metric.isOpen_iff.mp hOpen_Ob y₁ ⟨hy₁_int, hgtA⟩
        have hy₁_W : y₁ ∈ W := hσ_subW (interior_subset hy₁_int)
        have hu₁_sh : A y₁ ∈ plTorusShell (7 / 16) (1 / 2) :=
          hy₁_eqA ▸ (hStrict_out y₁ hy₁_W hgt).1
        have hu₁_cell : A y₁ ∈ {u : R3 | ∃ H ∈ cells_βout, u ∈ polyCellSet H} :=
          hPart_βout.2.2 ▸ hu₁_sh
        rcases hu₁_cell with ⟨H_b, hHb, hy₁_Hb⟩
        obtain ⟨B, hDetB, hEqB⟩ := hAff_βout H_b hHb
        have hSub_Hb : ∀ x ∈ polyCellSet (ch σ), A x ∈ polyCellSet H_b := by
          refine hChamberPullbackCell σ hσ_len A H_b ?_ ⟨y₁, hy₁_int, hy₁_Hb⟩
          intro q hq hnz
          exact hPulled_in_planes i_Φ q
            (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatten.mpr ⟨H_b, hHb, hq⟩)))
            hnz
        have hBA_ball : ∀ x ∈ Metric.ball y₁ δ, B (A x) = x := by
          intro x hx_ball
          obtain ⟨hx_int, hx_gtA⟩ := hBall_sub hx_ball
          have hx_ch : x ∈ polyCellSet (ch σ) := interior_subset hx_int
          have hx_W : x ∈ W := hσ_subW hx_ch
          have hx_eqA : Φ_col x = A x := hEqA hx_ch
          have hx_gt : 7 / 16 < plTorusDist (Φ_col x) := hx_eqA.symm ▸ hx_gtA
          have hβ_x : β_out (A x) = x := hx_eqA ▸ (hStrict_out x hx_W hx_gt).2
          rw [← hEqB (hSub_Hb x hx_ch), hβ_x]
        exact hDetAdj A B y₁ δ hδ hDetB hBA_ball
      · have hltA : plTorusDist (A y₁) < 5 / 16 := hy₁_eqA ▸ hlt
        let O_ball : Set R3 := interior (polyCellSet (ch σ)) ∩ {x : R3 | plTorusDist (A x) < 5 / 16}
        have hOpen_Ob : IsOpen O_ball :=
          isOpen_interior.inter (isOpen_lt hCont_rA continuous_const)
        obtain ⟨δ, hδ, hBall_sub⟩ := Metric.isOpen_iff.mp hOpen_Ob y₁ ⟨hy₁_int, hltA⟩
        have hy₁_W : y₁ ∈ W := hσ_subW (interior_subset hy₁_int)
        have hv₁_sh : A y₁ ∈ plTorusShell (1 / 4) (5 / 16) :=
          hy₁_eqA ▸ (hStrict_in y₁ hy₁_W hlt).1
        have hv₁_cell : A y₁ ∈ {v : R3 | ∃ H ∈ cells_βin, v ∈ polyCellSet H} :=
          hPart_βin.2.2 ▸ hv₁_sh
        rcases hv₁_cell with ⟨H_b, hHb, hy₁_Hb⟩
        obtain ⟨B, hDetB, hEqB⟩ := hAff_βin H_b hHb
        have hSub_Hb : ∀ x ∈ polyCellSet (ch σ), A x ∈ polyCellSet H_b := by
          refine hChamberPullbackCell σ hσ_len A H_b ?_ ⟨y₁, hy₁_int, hy₁_Hb⟩
          intro q hq hnz
          exact hPulled_in_planes i_Φ q
            (List.mem_append_right _ (List.mem_flatten.mpr ⟨H_b, hHb, hq⟩))
            hnz
        have hBA_ball : ∀ x ∈ Metric.ball y₁ δ, B (A x) = x := by
          intro x hx_ball
          obtain ⟨hx_int, hx_ltA⟩ := hBall_sub hx_ball
          have hx_ch : x ∈ polyCellSet (ch σ) := interior_subset hx_int
          have hx_W : x ∈ W := hσ_subW hx_ch
          have hx_eqA : Φ_col x = A x := hEqA hx_ch
          have hx_lt : plTorusDist (Φ_col x) < 5 / 16 := hx_eqA.symm ▸ hx_ltA
          have hβ_x : β_in (A x) = x := hx_eqA ▸ (hStrict_in x hx_W hx_lt).2
          rw [← hEqB (hSub_Hb x hx_ch), hβ_x]
        exact hDetAdj A B y₁ δ hδ hDetB hBA_ball

    have hModelSign : ∀ p ∈ torusModelPlanes,
        (∀ u ∈ A '' polyCellSet (ch σ), inner ℝ p.1 u ≤ p.2) ∨
        (∀ u ∈ A '' polyCellSet (ch σ), p.2 ≤ inner ℝ p.1 u) := by
      intro p hp
      have hp_all : p ∈ modelAll := List.mem_append_left _ (List.mem_append_left _ hp)
      rcases (hChamberPullbackPlane σ hσ_len A p (hPulled_in_planes i_Φ p hp_all)).1 with hle | hge
      · exact Or.inl (by rintro _ ⟨x, hx, rfl⟩; exact hle x hx)
      · exact Or.inr (by rintro _ ⟨x, hx, rfl⟩; exact hge x hx)

    obtain ⟨hSign0_U, q, _, hq_nz, hq_dist, hq_lvl⟩ := hS1 (A '' polyCellSet (ch σ)) hModelSign

    have hSign0_Φ : (∀ y ∈ polyCellSet (ch σ), 0 ≤ (Φ_col y) 0) ∨
        (∀ y ∈ polyCellSet (ch σ), (Φ_col y) 0 ≤ 0) := by
      rcases hSign0_U with hge | hle
      · exact Or.inl fun y hy => by rw [hEqA hy]; exact hge (A y) (Set.mem_image_of_mem A hy)
      · exact Or.inr fun y hy => by rw [hEqA hy]; exact hle (A y) (Set.mem_image_of_mem A hy)

    have hDistFormula : ∀ y ∈ polyCellSet (ch σ),
        plTorusDist (Φ_col y) = inner ℝ q.1 (A y) + q.2 := by
      intro y hy
      rw [hEqA hy]
      exact hq_dist (A y) (Set.mem_image_of_mem A hy)

    let r_lin : R3 →ₗ[ℝ] ℝ := {
      toFun := fun x => inner ℝ (LinearMap.adjoint A.linear q.1) x
      map_add' := fun x y => inner_add_right _ x y
      map_smul' := fun a x => by simp [inner_smul_right]
    }
    let r_aff : R3 →ᵃ[ℝ] ℝ := r_lin.toAffineMap + AffineMap.const ℝ R3 (inner ℝ q.1 (A 0) + q.2)
    have hEq_raff : Set.EqOn (fun y => plTorusDist (Φ_col y)) r_aff (polyCellSet (ch σ)) := by
      intro y hy
      change plTorusDist (Φ_col y) =
        inner ℝ (LinearMap.adjoint A.linear q.1) y + (inner ℝ q.1 (A 0) + q.2)
      rw [hDistFormula y hy, hAff_decomp A y, inner_add_right,
          ← LinearMap.adjoint_inner_left A.linear y q.1]
      ring

    have hLvlProps : ∀ r₀ ∈ levelRadii,
        ((∀ y ∈ polyCellSet (ch σ), plTorusDist (Φ_col y) ≤ r₀) ∨
         (∀ y ∈ polyCellSet (ch σ), r₀ ≤ plTorusDist (Φ_col y))) ∧
        (∀ y ∈ interior (polyCellSet (ch σ)), plTorusDist (Φ_col y) ≠ r₀) := by
      intro r₀ hr₀
      have hp_mod : (q.1, r₀ - q.2) ∈ modelAll :=
        List.mem_append_left _ (List.mem_append_left _ (hq_lvl r₀ hr₀))
      obtain ⟨hSplit, hNeInt⟩ :=
        hChamberPullbackPlane σ hσ_len A (q.1, r₀ - q.2) (hPulled_in_planes i_Φ _ hp_mod)
      refine ⟨?_, ?_⟩
      · rcases hSplit with hle | hge
        · exact Or.inl fun y hy => by have h := hle y hy; linarith [hDistFormula y hy]
        · exact Or.inr fun y hy => by have h := hge y hy; linarith [hDistFormula y hy]
      · intro y hy_int hEq_r₀
        have hr₀_collar : 7 / 16 < r₀ ∨ r₀ < 5 / 16 := by
          dsimp only [levelRadii] at hr₀
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr₀
          rcases hr₀ with rfl | rfl | rfl | rfl <;> norm_num
        have hy_collar : 7 / 16 < plTorusDist (Φ_col y) ∨ plTorusDist (Φ_col y) < 5 / 16 :=
          hEq_r₀.symm ▸ hr₀_collar
        have hAdjNz : LinearMap.adjoint A.linear q.1 ≠ 0 :=
          (hCollarHit y hy_int hy_collar).2 q.1 hq_nz
        have hNe := hNeInt hAdjNz y hy_int
        have hEqInner : inner ℝ q.1 (A y) = r₀ - q.2 := by
          linarith [hDistFormula y (interior_subset hy_int), hEq_r₀]
        exact hNe hEqInner

    refine ⟨⟨A, hEqA, fun ⟨y₁, hy₁_int, hCol⟩ => (hCollarHit y₁ hy₁_int hCol).1⟩,
            ⟨r_aff, hEq_raff⟩, hSign0_Φ, hLvlProps⟩

  
  
  
  let S_W : Set R3 := {x : R3 | ∃ σ ∈ sigs_W, x ∈ polyCellSet (ch σ)}
  let S_mid : Set R3 := {x : R3 | ∃ σ ∈ sigs_mid, x ∈ polyCellSet (ch σ)}

  have hΩ_sub_SW : Ω ⊆ S_W := by
    intro x hxΩ
    by_contra hxNot
    have hOpenDiff : IsOpen (Ω \ S_W) := hOpen_Ω.sdiff (hUnionClosed sigs_W)
    obtain ⟨σ, hσ_bool, z, hz_int, hz_Ω, hz_notSW⟩ :=
      hOpenWitness (Ω \ S_W) hOpenDiff ⟨x, hxΩ, hxNot⟩ (fun _ hw => hw.1.2)
    have hσ_len : σ.length = planes.length := (hAllBool planes.length).2 σ |>.mp hσ_bool
    have hz_W : z ∈ W := interior_subset hz_Ω.1
    have hz_cellW : z ∈ {w : R3 | ∃ H ∈ cells_W, w ∈ polyCellSet H} := hPart_W.2.2 ▸ hz_W
    rcases hz_cellW with ⟨H_W, hHW, hz_HW⟩
    have hSub_HW : polyCellSet (ch σ) ⊆ polyCellSet H_W :=
      hChamberRefinesCell σ hσ_len H_W (hCellW_in_planes H_W hHW) ⟨z, hz_int, hz_HW⟩
    have hSub_W : polyCellSet (ch σ) ⊆ W := fun w hw => by
      change w ∈ V_out \ O_sub
      rw [hPart_W.2.2]
      exact ⟨H_W, hHW, hSub_HW hw⟩
    have hσ_in_W : σ ∈ sigs_W := (hsigsW_iff σ).mpr ⟨hσ_len, ⟨z, hz_int⟩, hSub_W⟩
    exact hz_notSW ⟨σ, hσ_in_W, interior_subset hz_int⟩

  have hΩmid_sub_Smid : Ω_mid ⊆ S_mid := by
    intro x hxΩm
    by_contra hxNot
    have hOpenDiff : IsOpen (Ω_mid \ S_mid) := hOpen_Ωmid.sdiff (hUnionClosed sigs_mid)
    obtain ⟨σ, hσ_bool, z, hz_int, ⟨hz_Ω, hz_gt19, hz_lt29⟩, hz_notSmid⟩ :=
      hOpenWitness (Ω_mid \ S_mid) hOpenDiff ⟨x, hxΩm, hxNot⟩ (fun _ hw => hw.1.1.2)
    have hσ_len : σ.length = planes.length := (hAllBool planes.length).2 σ |>.mp hσ_bool
    have hz_W : z ∈ W := interior_subset hz_Ω.1
    have hz_cellW : z ∈ {w : R3 | ∃ H ∈ cells_W, w ∈ polyCellSet H} := hPart_W.2.2 ▸ hz_W
    rcases hz_cellW with ⟨H_W, hHW, hz_HW⟩
    have hSub_HW : polyCellSet (ch σ) ⊆ polyCellSet H_W :=
      hChamberRefinesCell σ hσ_len H_W (hCellW_in_planes H_W hHW) ⟨z, hz_int, hz_HW⟩
    have hSub_W : polyCellSet (ch σ) ⊆ W := fun w hw => by
      change w ∈ V_out \ O_sub
      rw [hPart_W.2.2]
      exact ⟨H_W, hHW, hSub_HW hw⟩
    have hσ_in_W : σ ∈ sigs_W := (hsigsW_iff σ).mpr ⟨hσ_len, ⟨z, hz_int⟩, hSub_W⟩
    have hLvl := (hPerChamberCore σ hσ_in_W).2.2.2
    have hSplit19 := (hLvl (19 / 64) (by simp [levelRadii])).1
    have hSplit29 := (hLvl (29 / 64) (by simp [levelRadii])).1
    have hz_ch : z ∈ polyCellSet (ch σ) := interior_subset hz_int
    have hGe19 : ∀ y ∈ polyCellSet (ch σ), 19 / 64 ≤ plTorusDist (Φ_col y) := by
      rcases hSplit19 with hle | hge
      · exfalso; linarith [hle z hz_ch]
      · exact hge
    have hLe29 : ∀ y ∈ polyCellSet (ch σ), plTorusDist (Φ_col y) ≤ 29 / 64 := by
      rcases hSplit29 with hle | hge
      · exact hle
      · exfalso; linarith [hge z hz_ch]
    have hσ_in_mid : σ ∈ sigs_mid :=
      (hsigsMid_iff_of_W σ hσ_in_W).mpr (fun y hy => ⟨hGe19 y hy, hLe29 y hy⟩)
    exact hz_notSmid ⟨σ, hσ_in_mid, hz_ch⟩

  have hWmid_eq : W_mid = S_mid := by
    refine Set.Subset.antisymm ?_ ?_
    · exact Set.Subset.trans hClos_Ωmid (closure_minimal hΩmid_sub_Smid (hUnionClosed sigs_mid))
    · rintro y ⟨σ, hσ_mid, hy_ch⟩
      have hσ_W : σ ∈ sigs_W := hsigsMid_sub σ hσ_mid
      have hy_W : y ∈ W := ((hsigsW_iff σ).mp hσ_W).2.2 hy_ch
      have hy_bounds := ((hsigsMid_iff_of_W σ hσ_W).mp hσ_mid) y hy_ch
      exact ⟨hy_W, hy_bounds.1, hy_bounds.2⟩

  have hBallCov : ∀ y ∈ W_mid, ∃ ρ > 0, Metric.ball y ρ ⊆ S_W := by
    intro y hy
    obtain ⟨ρ, hρ, hBall_Ω⟩ := Metric.isOpen_iff.mp hOpen_Ω y (hSub_Ω hy)
    exact ⟨ρ, hρ, Set.Subset.trans hBall_Ω hΩ_sub_SW⟩

  refine ⟨R_box, planes, sigs_W, sigs_mid,
    hR_box, hV_cube, hPlanes_nz, hsigsW_nodup, hsigsMid_nodup, hsigsMid_sub,
    hsigsW_iff, hWmid_eq, hBallCov, ?_⟩
  intro σ hσW
  obtain ⟨hA_det, hr_aff, hSign0_Φ, hLvl⟩ := hPerChamberCore σ hσW
  refine ⟨hA_det, hr_aff, hSign0_Φ, hsigsMid_iff_of_W σ hσW, ?_⟩
  intro hσMid
  have hBounds := (hsigsMid_iff_of_W σ hσW).mp hσMid
  have h19 := hLvl (19 / 64) (by simp [levelRadii])
  have h39 := hLvl (39 / 128) (by simp [levelRadii])
  have h57 := hLvl (57 / 128) (by simp [levelRadii])
  have h29 := hLvl (29 / 64) (by simp [levelRadii])
  refine ⟨?_, h39.1, h57.1⟩
  intro y hy_int
  have hy_ch : y ∈ polyCellSet (ch σ) := interior_subset hy_int
  obtain ⟨hle19, hle29⟩ := hBounds y hy_ch
  exact ⟨lt_of_le_of_ne hle19 (Ne.symm (h19.2 y hy_int)),
         lt_of_le_of_ne hle29 (h29.2 y hy_int),
         h39.2 y hy_int,
         h57.2 y hy_int⟩


theorem active_arrangement_stars_simplicial_and_orientation (hStar : SlicePolygonStarProp)
    (V_out O_sub : Set R3) (σ_ori : ℝ) (Φ_col : R3 → R3)
    (R_box : ℝ) (planes : List (R3 × ℝ)) (sigs_W sigs_mid : List (List Bool)) (c : ℝ)
    (hσ_ori : σ_ori = 1 ∨ σ_ori = -1)
    (hCont_Φcol : ContinuousOn Φ_col (V_out \ O_sub))
    (hMaps_Φcol : Set.MapsTo Φ_col (V_out \ O_sub) (plTorusShell (1 / 4) (1 / 2)))
    (hArr : IsAdaptedSubShellArrangement V_out O_sub σ_ori Φ_col R_box planes sigs_W sigs_mid)
    (hc_Ioo : c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64))
    (hc_gen : ∀ v ∈ pullbackArrVerts R_box planes, (Φ_col v) 1 ≠ c) :
    ∃ stars : List (List Bool × R3 × List R3),
      IsActiveArrangementStarBundle V_out O_sub σ_ori Φ_col R_box planes sigs_mid c stars :=
by
  classical
  
  have hMk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun _ _ _ => rfl
  have hMk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun _ _ _ => rfl
  have hMk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun _ _ _ => rfl
  have hInner3 : ∀ a b : R3, inner ℝ a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
    intro a b
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    change b 0 * a 0 + b 1 * a 1 + b 2 * a 2 = a 0 * b 0 + a 1 * b 1 + a 2 * b 2
    ring
  have hAff_coord1 : ∀ (A : R3 →ᵃ[ℝ] R3) (y : R3),
      (A y) 1 = inner ℝ (gradCoord1 A.linear) y + (A 0) 1 := by
    let e₀ : R3 := BraidClosure.mkR3 1 0 0
    let e₁ : R3 := BraidClosure.mkR3 0 1 0
    let e₂ : R3 := BraidClosure.mkR3 0 0 1
    have hx_decomp : ∀ x : R3, x = x 0 • e₀ + x 1 • e₁ + x 2 • e₂ := by
      intro x; ext i; fin_cases i
      · change x 0 = x 0 * e₀ 0 + x 1 * e₁ 0 + x 2 * e₂ 0; dsimp [e₀, e₁, e₂]; rw [hMk0, hMk0, hMk0]; ring
      · change x 1 = x 0 * e₀ 1 + x 1 * e₁ 1 + x 2 * e₂ 1; dsimp [e₀, e₁, e₂]; rw [hMk1, hMk1, hMk1]; ring
      · change x 2 = x 0 * e₀ 2 + x 1 * e₁ 2 + x 2 * e₂ 2; dsimp [e₀, e₁, e₂]; rw [hMk2, hMk2, hMk2]; ring
    intro A y
    have hLy : (A.linear y) 1 =
        y 0 * (A.linear e₀) 1 + y 1 * (A.linear e₁) 1 + y 2 * (A.linear e₂) 1 := by
      conv_lhs => rw [hx_decomp y]
      simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hgi : inner ℝ (gradCoord1 A.linear) y = (A.linear y) 1 := by
      rw [hInner3, hLy]
      dsimp only [gradCoord1, e₀, e₁, e₂]
      rw [hMk0, hMk1, hMk2]; ring
    rw [hgi]
    have hsub := congrArg (fun v : R3 => v 1) ((AffineMap.linear_apply_vsub A y 0).symm)
    simp only [vsub_eq_sub, sub_zero, PiLp.sub_apply] at hsub
    linarith

  have hSolve3_mem_verts : ∀ p₁ p₂ p₃ : R3 × ℝ,
      (∃ q ∈ pullbackCubePlanes R_box ++ planes, p₁ = q ∨ p₁ = (-q.1, -q.2)) →
      (∃ q ∈ pullbackCubePlanes R_box ++ planes, p₂ = q ∨ p₂ = (-q.1, -q.2)) →
      (∃ q ∈ pullbackCubePlanes R_box ++ planes, p₃ = q ∨ p₃ = (-q.1, -q.2)) →
      det3Vec p₁.1 p₂.1 p₃.1 ≠ 0 →
      pullbackSolve3 p₁ p₂ p₃ ∈ pullbackArrVerts R_box planes := by
    have hDet_neg1 : ∀ u v w : R3, det3Vec (-u) v w = -det3Vec u v w := by
      intro u v w; dsimp only [det3Vec]; simp only [PiLp.neg_apply]; ring
    have hDet_neg2 : ∀ u v w : R3, det3Vec u (-v) w = -det3Vec u v w := by
      intro u v w; dsimp only [det3Vec]; simp only [PiLp.neg_apply]; ring
    have hDet_neg3 : ∀ u v w : R3, det3Vec u v (-w) = -det3Vec u v w := by
      intro u v w; dsimp only [det3Vec]; simp only [PiLp.neg_apply]; ring
    have hCross_neg1 : ∀ u v : R3, crossR3 (-u) v = -crossR3 u v := by
      intro u v; ext i; fin_cases i
      · change (crossR3 (-u) v) 0 = -(crossR3 u v) 0; dsimp [crossR3]; rw [hMk0, hMk0]; ring
      · change (crossR3 (-u) v) 1 = -(crossR3 u v) 1; dsimp [crossR3]; rw [hMk1, hMk1]; ring
      · change (crossR3 (-u) v) 2 = -(crossR3 u v) 2; dsimp [crossR3]; rw [hMk2, hMk2]; ring
    have hCross_neg2 : ∀ u v : R3, crossR3 u (-v) = -crossR3 u v := by
      intro u v; ext i; fin_cases i
      · change (crossR3 u (-v)) 0 = -(crossR3 u v) 0; dsimp [crossR3]; rw [hMk0, hMk0]; ring
      · change (crossR3 u (-v)) 1 = -(crossR3 u v) 1; dsimp [crossR3]; rw [hMk1, hMk1]; ring
      · change (crossR3 u (-v)) 2 = -(crossR3 u v) 2; dsimp [crossR3]; rw [hMk2, hMk2]; ring
    have hS1 : ∀ a b d : R3 × ℝ, pullbackSolve3 (-a.1, -a.2) b d = pullbackSolve3 a b d := by
      intro a b d
      simp only [pullbackSolve3, hDet_neg1, hCross_neg1, hCross_neg2,
        div_neg, neg_div, neg_neg, neg_smul_neg]
    have hS2 : ∀ a b d : R3 × ℝ, pullbackSolve3 a (-b.1, -b.2) d = pullbackSolve3 a b d := by
      intro a b d
      simp only [pullbackSolve3, hDet_neg2, hCross_neg1, hCross_neg2,
        div_neg, neg_div, neg_neg, neg_smul_neg]
    have hS3 : ∀ a b d : R3 × ℝ, pullbackSolve3 a b (-d.1, -d.2) = pullbackSolve3 a b d := by
      intro a b d
      simp only [pullbackSolve3, hDet_neg3, hCross_neg1, hCross_neg2,
        div_neg, neg_div, neg_neg, neg_smul_neg]
    rintro p₁ p₂ p₃ ⟨q₁, hq₁, hp₁⟩ ⟨q₂, hq₂, hp₂⟩ ⟨q₃, hq₃, hp₃⟩ hDet
    have hEq_s : pullbackSolve3 p₁ p₂ p₃ = pullbackSolve3 q₁ q₂ q₃ := by
      rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl <;> rcases hp₃ with rfl | rfl <;>
        simp only [hS1, hS2, hS3]
    have hDet_q : det3Vec q₁.1 q₂.1 q₃.1 ≠ 0 := by
      intro h0; apply hDet
      rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl <;> rcases hp₃ with rfl | rfl <;>
        simp only [hDet_neg1, hDet_neg2, hDet_neg3, h0, neg_zero]
    rw [hEq_s]
    refine List.mem_flatMap.mpr ⟨q₁, hq₁, List.mem_flatMap.mpr ⟨q₂, hq₂, ?_⟩⟩
    refine List.mem_filterMap.mpr ⟨q₃, hq₃, ?_⟩
    dsimp; split_ifs with h
    · rfl
    · exact absurd (@decide_eq_true _ (Classical.propDecidable _) hDet_q) h

  rcases hArr with ⟨hR_pos, hV_sub_cube, hPlanes_nz, _, hNodup_mid, hMid_sub_W,
    hW_iff, hWmid_eq, hWmid_ball, hCh_props⟩

  have hCube_props : ∀ q ∈ pullbackCubePlanes R_box,
      q.1 ≠ 0 ∧ ∀ y ∈ openCube3 R_box, inner ℝ q.1 y < q.2 := by
    intro q hq
    simp only [pullbackCubePlanes, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨fun h => by have := congrArg (fun v : R3 => v 0) h; simp only [hMk0, PiLp.zero_apply] at this; norm_num at this, ?_⟩
      intro y hy; rw [hInner3, hMk0, hMk1, hMk2]; linarith [(abs_lt.mp (hy 0)).2]
    · refine ⟨fun h => by have := congrArg (fun v : R3 => v 0) h; simp only [hMk0, PiLp.zero_apply] at this; norm_num at this, ?_⟩
      intro y hy; rw [hInner3, hMk0, hMk1, hMk2]; linarith [(abs_lt.mp (hy 0)).1]
    · refine ⟨fun h => by have := congrArg (fun v : R3 => v 1) h; simp only [hMk1, PiLp.zero_apply] at this; norm_num at this, ?_⟩
      intro y hy; rw [hInner3, hMk0, hMk1, hMk2]; linarith [(abs_lt.mp (hy 1)).2]
    · refine ⟨fun h => by have := congrArg (fun v : R3 => v 1) h; simp only [hMk1, PiLp.zero_apply] at this; norm_num at this, ?_⟩
      intro y hy; rw [hInner3, hMk0, hMk1, hMk2]; linarith [(abs_lt.mp (hy 1)).1]
    · refine ⟨fun h => by have := congrArg (fun v : R3 => v 2) h; simp only [hMk2, PiLp.zero_apply] at this; norm_num at this, ?_⟩
      intro y hy; rw [hInner3, hMk0, hMk1, hMk2]; linarith [(abs_lt.mp (hy 2)).2]
    · refine ⟨fun h => by have := congrArg (fun v : R3 => v 2) h; simp only [hMk2, PiLp.zero_apply] at this; norm_num at this, ?_⟩
      intro y hy; rw [hInner3, hMk0, hMk1, hMk2]; linarith [(abs_lt.mp (hy 2)).1]

  have hCh_mem_allP : ∀ (σ : List Bool), ∀ p ∈ pullbackSignChamber R_box planes σ,
      p.1 ≠ 0 ∧ ∃ q ∈ pullbackCubePlanes R_box ++ planes, p = q ∨ p = (-q.1, -q.2) := by
    intro σ p hp
    rcases List.mem_append.mp hp with hcube | hzip
    · exact ⟨(hCube_props p hcube).1, p, List.mem_append_left _ hcube, Or.inl rfl⟩
    · rcases List.mem_iff_getElem.mp hzip with ⟨i, hi, rfl⟩
      rw [List.length_zipWith] at hi
      have hi_p : i < planes.length := lt_of_lt_of_le hi (Nat.min_le_left _ _)
      have hi_s : i < σ.length := lt_of_lt_of_le hi (Nat.min_le_right _ _)
      rw [List.getElem_zipWith]
      let q := planes[i]'hi_p
      have hq_mem : q ∈ planes := List.getElem_mem hi_p
      have hq_nz : q.1 ≠ 0 := hPlanes_nz q hq_mem
      cases σ[i]'hi_s
      · exact ⟨neg_ne_zero.mpr hq_nz, q, List.mem_append_right _ hq_mem, Or.inr rfl⟩
      · exact ⟨hq_nz, q, List.mem_append_right _ hq_mem, Or.inl rfl⟩

  have hPolyInt : ∀ H : PolyCell3, (∀ q ∈ H, q.1 ≠ 0) →
      interior (polyCellSet H) = {x : R3 | ∀ q ∈ H, inner ℝ q.1 x < q.2} := by
    intro H hH_nz
    refine Set.Subset.antisymm ?_ ?_
    · intro x hx q hq
      obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx)
      have hnrm_pos : 0 < ‖q.1‖ := norm_pos_iff.mpr (hH_nz q hq)
      have hqq_pos : 0 < inner ℝ q.1 q.1 := by
        rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos hnrm_pos
      let t : ℝ := ε / (2 * ‖q.1‖)
      have ht_pos : 0 < t := div_pos hε (by linarith)
      let z : R3 := x + t • q.1
      have hz_ball : z ∈ Metric.ball x ε := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (le_of_lt ht_pos)]
        have hcalc : t * ‖q.1‖ = ε / 2 := by dsimp only [t]; field_simp [ne_of_gt hnrm_pos]
        linarith
      have hle : inner ℝ q.1 z ≤ q.2 := interior_subset (hBall hz_ball) q hq
      have hiz : inner ℝ q.1 z = inner ℝ q.1 x + t * inner ℝ q.1 q.1 := by
        dsimp only [z]; rw [inner_add_right, inner_smul_right]
      have hprod_pos : 0 < t * inner ℝ q.1 q.1 := mul_pos ht_pos hqq_pos
      linarith
    · refine interior_maximal (fun x hx q hq => le_of_lt (hx q hq)) ?_
      clear hH_nz
      induction H with
      | nil =>
        have hEq : {x : R3 | ∀ q ∈ ([] : PolyCell3), inner ℝ q.1 x < q.2} = Set.univ := by
          ext x; simp
        rw [hEq]; exact isOpen_univ
      | cons q qs ih =>
        have hEq : {x : R3 | ∀ r ∈ q :: qs, inner ℝ r.1 x < r.2} =
            {x : R3 | inner ℝ q.1 x < q.2} ∩ {x : R3 | ∀ r ∈ qs, inner ℝ r.1 x < r.2} := by
          ext x; simp
        rw [hEq]
        exact (isOpen_lt (continuous_const.inner continuous_id) continuous_const).inter ih

  have hCh_sep : ∀ (σ₁ σ₂ : List Bool),
      σ₁.length = planes.length → σ₂.length = planes.length → σ₁ ≠ σ₂ →
      Disjoint (interior (polyCellSet (pullbackSignChamber R_box planes σ₁)))
        (polyCellSet (pullbackSignChamber R_box planes σ₂)) := by
    intro σ₁ σ₂ hlen₁ hlen₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have hEx_diff : ∃ i : ℕ, ∃ hi : i < planes.length,
        σ₁[i]'(hlen₁ ▸ hi) ≠ σ₂[i]'(hlen₂ ▸ hi) := by
      by_contra hall; push_neg at hall; apply hne
      refine List.ext_getElem (hlen₁.trans hlen₂.symm) fun i hi₁ _ => hall i (hlen₁ ▸ hi₁)
    rcases hEx_diff with ⟨i, hi_p, hdiff⟩
    have hi₁ : i < σ₁.length := hlen₁ ▸ hi_p
    have hi₂ : i < σ₂.length := hlen₂ ▸ hi_p
    let z₁ := List.zipWith (fun p (b : Bool) => if b then p else (-p.1, -p.2)) planes σ₁
    let z₂ := List.zipWith (fun p (b : Bool) => if b then p else (-p.1, -p.2)) planes σ₂
    have hiz₁ : i < z₁.length := by rw [List.length_zipWith, hlen₁, Nat.min_self]; exact hi_p
    have hiz₂ : i < z₂.length := by rw [List.length_zipWith, hlen₂, Nat.min_self]; exact hi_p
    rw [hPolyInt _ (fun q hq => (hCh_mem_allP σ₁ q hq).1)] at hx₁
    have hlt₁ : inner ℝ (z₁[i]'hiz₁).1 x < (z₁[i]'hiz₁).2 :=
      hx₁ _ (List.mem_append_right _ (List.getElem_mem hiz₁))
    have hle₂ : inner ℝ (z₂[i]'hiz₂).1 x ≤ (z₂[i]'hiz₂).2 :=
      hx₂ _ (List.mem_append_right _ (List.getElem_mem hiz₂))
    have hz₁_eq : z₁[i]'hiz₁ =
        if σ₁[i]'hi₁ then planes[i]'hi_p else (-(planes[i]'hi_p).1, -(planes[i]'hi_p).2) :=
      List.getElem_zipWith
    have hz₂_eq : z₂[i]'hiz₂ =
        if σ₂[i]'hi₂ then planes[i]'hi_p else (-(planes[i]'hi_p).1, -(planes[i]'hi_p).2) :=
      List.getElem_zipWith
    rw [hz₁_eq] at hlt₁; rw [hz₂_eq] at hle₂
    cases hb₁ : σ₁[i]'hi₁ <;> cases hb₂ : σ₂[i]'hi₂
    · exact hdiff (hb₁.trans hb₂.symm)
    · simp only [hb₁, hb₂, Bool.false_eq_true, ↓reduceIte] at hlt₁ hle₂; rw [inner_neg_left] at hlt₁; linarith
    · simp only [hb₁, hb₂, Bool.false_eq_true, ↓reduceIte] at hlt₁ hle₂; rw [inner_neg_left] at hle₂; linarith
    · exact hdiff (hb₁.trans hb₂.symm)

  
  have hStep1 : ∃ stars : List (List Bool × R3 × List R3),
      let ch := pullbackSignChamber R_box planes
      (stars.map Prod.fst).Nodup ∧
      (∀ σ : List Bool, σ ∈ stars.map Prod.fst ↔
        σ ∈ sigs_mid ∧
        {y : R3 | y ∈ polyCellSet (ch σ) ∧ 0 ≤ (Φ_col y) 0 ∧ (Φ_col y) 1 = c}.Nonempty) ∧
      (∀ s ∈ stars,
        (∀ y ∈ polyCellSet (ch s.1), 0 ≤ (Φ_col y) 0) ∧
        ∃ A : R3 →ᵃ[ℝ] R3,
          Set.EqOn Φ_col A (polyCellSet (ch s.1)) ∧
          ((∃ y ∈ interior (polyCellSet (ch s.1)),
              7 / 16 < plTorusDist (Φ_col y) ∨ plTorusDist (Φ_col y) < 5 / 16) →
            0 < σ_ori * LinearMap.det A.linear) ∧
          IsSlicePolygonStar (ch s.1) (gradCoord1 A.linear) (c - (A 0) 1) σ_ori s.2.1 s.2.2) ∧
      annSurfCarrier (starsTriList stars) =
        {y : R3 | y ∈ annSubShell V_out O_sub Φ_col ∧ 0 ≤ (Φ_col y) 0 ∧ (Φ_col y) 1 = c} := by
    let ch := pullbackSignChamber R_box planes
    have hEast_of_nonempty : ∀ σ ∈ sigs_W,
        {y : R3 | y ∈ polyCellSet (ch σ) ∧ 0 ≤ (Φ_col y) 0 ∧ (Φ_col y) 1 = c}.Nonempty →
        ∀ y ∈ polyCellSet (ch σ), 0 ≤ (Φ_col y) 0 := by
      rintro σ hσ_W ⟨y₀, hy₀_cell, hy₀_0, hy₀_1⟩
      have hy₀_W : y₀ ∈ V_out \ O_sub := ((hW_iff σ).mp hσ_W).2.2 hy₀_cell
      have hd_hi : plTorusDist (Φ_col y₀) ≤ 1 / 2 := (hMaps_Φcol hy₀_W).2
      have hM_sub : |max (|(Φ_col y₀) 0|) (|(Φ_col y₀) 1|) - 2| ≤ 1 / 2 :=
        le_trans (le_max_left _ _) hd_hi
      have hM_lo : 3 / 2 ≤ max (|(Φ_col y₀) 0|) (|(Φ_col y₀) 1|) := by
        linarith [(abs_le.mp hM_sub).1]
      rw [hy₀_1] at hM_lo
      have hc_abs : |c| < 1 / 64 := abs_lt.mpr hc_Ioo
      have h0_abs : 3 / 2 ≤ |(Φ_col y₀) 0| := by
        rcases le_max_iff.mp hM_lo with h0 | h1
        · exact h0
        · exfalso; linarith
      have hy₀_pos : 3 / 2 ≤ (Φ_col y₀) 0 := by rwa [abs_of_nonneg hy₀_0] at h0_abs
      rcases (hCh_props σ hσ_W).2.2.1 with hEast | hWest
      · exact hEast
      · exfalso; linarith [hWest y₀ hy₀_cell]
    let sigs_act : List (List Bool) :=
      sigs_mid.filter (fun σ =>
        @decide ({y : R3 | y ∈ polyCellSet (ch σ) ∧ 0 ≤ (Φ_col y) 0 ∧ (Φ_col y) 1 = c}.Nonempty)
          (Classical.propDecidable _))
    have hNodup_act : sigs_act.Nodup := hNodup_mid.filter _
    have hEx_star : ∀ σ ∈ sigs_act,
        (∀ y ∈ polyCellSet (ch σ), 0 ≤ (Φ_col y) 0) ∧
        ∃ (b : R3) (qs : List R3) (A : R3 →ᵃ[ℝ] R3),
          Set.EqOn Φ_col A (polyCellSet (ch σ)) ∧
          ((∃ y ∈ interior (polyCellSet (ch σ)),
              7 / 16 < plTorusDist (Φ_col y) ∨ plTorusDist (Φ_col y) < 5 / 16) →
            0 < σ_ori * LinearMap.det A.linear) ∧
          IsSlicePolygonStar (ch σ) (gradCoord1 A.linear) (c - (A 0) 1) σ_ori b qs := by
      intro σ hσ_act
      obtain ⟨hσ_mid, hdec⟩ := List.mem_filter.mp hσ_act
      have hne := of_decide_eq_true hdec
      have hσ_W : σ ∈ sigs_W := hMid_sub_W σ hσ_mid
      obtain ⟨_, hInt_ne, hSub_W⟩ := (hW_iff σ).mp hσ_W
      have hEast := hEast_of_nonempty σ hσ_W hne
      obtain ⟨A, hEq_A, hDet_A⟩ := (hCh_props σ hσ_W).1
      have hSub_cube : polyCellSet (ch σ) ⊆ closedCube3 R_box :=
        fun y hy i => le_of_lt (hV_sub_cube (hSub_W hy).1 i)
      have hPH_ne :
          {y : R3 | y ∈ polyCellSet (ch σ) ∧ inner ℝ (gradCoord1 A.linear) y = c - (A 0) 1}.Nonempty := by
        rcases hne with ⟨y₀, hy₀_cell, _, hy₀_1⟩
        refine ⟨y₀, hy₀_cell, ?_⟩
        have hAy₀ : (A y₀) 1 = c := by rw [← hEq_A hy₀_cell, hy₀_1]
        linarith [hAff_coord1 A y₀]
      have hGen_A : ∀ p₁ ∈ ch σ, ∀ p₂ ∈ ch σ, ∀ p₃ ∈ ch σ,
          det3Vec p₁.1 p₂.1 p₃.1 ≠ 0 →
          pullbackSolve3 p₁ p₂ p₃ ∈ polyCellSet (ch σ) →
          inner ℝ (gradCoord1 A.linear) (pullbackSolve3 p₁ p₂ p₃) ≠ c - (A 0) 1 := by
        intro p₁ hp₁ p₂ hp₂ p₃ hp₃ hDet hv_cell hEq_g
        let v := pullbackSolve3 p₁ p₂ p₃
        have hv_verts := hSolve3_mem_verts p₁ p₂ p₃
          (hCh_mem_allP σ p₁ hp₁).2 (hCh_mem_allP σ p₂ hp₂).2 (hCh_mem_allP σ p₃ hp₃).2 hDet
        have hv_c : (Φ_col v) 1 = c := by rw [hEq_A hv_cell, hAff_coord1 A v]; linarith
        exact hc_gen v hv_verts hv_c
      obtain ⟨b, qs, hStar_σ⟩ :=
        hStar R_box (ch σ) (gradCoord1 A.linear) (c - (A 0) 1) σ_ori
          hR_pos hSub_cube hInt_ne (fun p hp => (hCh_mem_allP σ p hp).1) hσ_ori hPH_ne hGen_A
      exact ⟨hEast, b, qs, A, hEq_A, hDet_A, hStar_σ⟩
    let stars : List (List Bool × R3 × List R3) :=
      sigs_act.attach.map fun ⟨σ, hσ⟩ =>
        (σ, Classical.choose (hEx_star σ hσ).2,
         Classical.choose (Classical.choose_spec (hEx_star σ hσ).2))
    have hMap_fst : stars.map Prod.fst = sigs_act := by
      dsimp only [stars]; rw [List.map_map]; change sigs_act.attach.map Subtype.val = sigs_act; simp
    have hC1 : (stars.map Prod.fst).Nodup := by rw [hMap_fst]; exact hNodup_act
    have hC2 : ∀ σ : List Bool, σ ∈ stars.map Prod.fst ↔
        σ ∈ sigs_mid ∧
        {y : R3 | y ∈ polyCellSet (ch σ) ∧ 0 ≤ (Φ_col y) 0 ∧ (Φ_col y) 1 = c}.Nonempty := by
      intro σ; rw [hMap_fst]; dsimp only [sigs_act]; rw [List.mem_filter]
      exact ⟨fun ⟨hm, hd⟩ => ⟨hm, of_decide_eq_true hd⟩,
        fun ⟨hm, hne⟩ => ⟨hm, decide_eq_true hne⟩⟩
    have hC3 : ∀ s ∈ stars,
        (∀ y ∈ polyCellSet (ch s.1), 0 ≤ (Φ_col y) 0) ∧
        ∃ A : R3 →ᵃ[ℝ] R3,
          Set.EqOn Φ_col A (polyCellSet (ch s.1)) ∧
          ((∃ y ∈ interior (polyCellSet (ch s.1)),
              7 / 16 < plTorusDist (Φ_col y) ∨ plTorusDist (Φ_col y) < 5 / 16) →
            0 < σ_ori * LinearMap.det A.linear) ∧
          IsSlicePolygonStar (ch s.1) (gradCoord1 A.linear) (c - (A 0) 1) σ_ori s.2.1 s.2.2 := by
      intro s hs
      rcases List.mem_map.mp hs with ⟨⟨σ, hσ⟩, _, rfl⟩
      exact ⟨(hEx_star σ hσ).1, Classical.choose_spec (Classical.choose_spec (hEx_star σ hσ).2)⟩
    refine ⟨stars, hC1, hC2, hC3, ?_⟩
    ext y
    constructor
    · rintro ⟨t, ht, hy_tri⟩
      rcases List.mem_flatMap.mp ht with ⟨s, hs, ht_s⟩
      have hs_mid : s.1 ∈ sigs_mid := ((hC2 s.1).mp (List.mem_map_of_mem hs)).1
      obtain ⟨hEast_s, A, hEq_A, _, hStar_s⟩ := hC3 s hs
      have hy_carr : y ∈ annSurfCarrier (pullbackStarTris s.2.1 s.2.2) := ⟨t, ht_s, hy_tri⟩
      rw [← hStar_s.2.2.2.2.2.1] at hy_carr
      rcases hy_carr with ⟨hy_cell, hy_inner⟩
      have hy_Wmid : y ∈ annSubShell V_out O_sub Φ_col := by
        rw [hWmid_eq]; exact ⟨s.1, hs_mid, hy_cell⟩
      have hy_c : (Φ_col y) 1 = c := by rw [hEq_A hy_cell, hAff_coord1 A y]; linarith
      exact ⟨hy_Wmid, hEast_s y hy_cell, hy_c⟩
    · rintro ⟨hy_Wmid, hy_0, hy_1⟩
      have hy_ex : ∃ σ ∈ sigs_mid, y ∈ polyCellSet (ch σ) := by rwa [hWmid_eq] at hy_Wmid
      rcases hy_ex with ⟨σ, hσ_mid, hy_cell⟩
      have hσ_fst : σ ∈ stars.map Prod.fst :=
        (hC2 σ).mpr ⟨hσ_mid, ⟨y, hy_cell, hy_0, hy_1⟩⟩
      rcases List.mem_map.mp hσ_fst with ⟨s, hs, hs1_eq⟩
      rw [← hs1_eq] at hy_cell
      obtain ⟨_, A, hEq_A, _, hStar_s⟩ := hC3 s hs
      have hy_PH : y ∈ {z : R3 | z ∈ polyCellSet (ch s.1) ∧
          inner ℝ (gradCoord1 A.linear) z = c - (A 0) 1} := by
        refine ⟨hy_cell, ?_⟩
        have hAy : (A y) 1 = c := by rw [← hEq_A hy_cell, hy_1]
        linarith [hAff_coord1 A y]
      rw [hStar_s.2.2.2.2.2.1] at hy_PH
      rcases hy_PH with ⟨t, ht_s, hy_tri⟩
      exact ⟨t, List.mem_flatMap.mpr ⟨s, hs, ht_s⟩, hy_tri⟩

  obtain ⟨stars, hConj1, hConj2, hConj3, hConj4⟩ := hStep1

  have hStars_nodup : stars.Nodup := List.Nodup.of_map Prod.fst hConj1
  have hStars_fst_inj : ∀ s₁ ∈ stars, ∀ s₂ ∈ stars, s₁.1 = s₂.1 → s₁ = s₂ :=
    (List.nodup_map_iff_inj_on hStars_nodup).mp hConj1
  have hStars_len : ∀ s ∈ stars, s.1 ∈ sigs_mid ∧ s.1 ∈ sigs_W ∧ s.1.length = planes.length := by
    intro s hs
    have hmid : s.1 ∈ sigs_mid := ((hConj2 s.1).mp (List.mem_map_of_mem hs)).1
    have hW : s.1 ∈ sigs_W := hMid_sub_W s.1 hmid
    exact ⟨hmid, hW, ((hW_iff s.1).mp hW).1⟩

  let ch := pullbackSignChamber R_box planes
  let sliceSet : List Bool → Set R3 := fun σ =>
    {y : R3 | y ∈ polyCellSet (ch σ) ∧ (Φ_col y) 1 = c}

  have hPH_eq_slice : ∀ (σ : List Bool) (A : R3 →ᵃ[ℝ] R3),
      Set.EqOn Φ_col A (polyCellSet (ch σ)) →
      {y : R3 | y ∈ polyCellSet (ch σ) ∧
        inner ℝ (gradCoord1 A.linear) y = c - (A 0) 1} = sliceSet σ := by
    intro σ A hEq_A
    ext y
    constructor
    · rintro ⟨hy_cell, hy_in⟩
      refine ⟨hy_cell, ?_⟩
      rw [hEq_A hy_cell, hAff_coord1 A y]; linarith
    · rintro ⟨hy_cell, hy_c⟩
      refine ⟨hy_cell, ?_⟩
      have hAy : (A y) 1 = c := by rw [← hEq_A hy_cell, hy_c]
      linarith [hAff_coord1 A y]

  have hConv_slice : ∀ s ∈ stars, Convex ℝ (sliceSet s.1) := by
    intro s hs
    obtain ⟨_, A, hEq_A, _, _⟩ := hConj3 s hs
    rw [← hPH_eq_slice s.1 A hEq_A]
    intro x ⟨hx_c, hx_l⟩ y ⟨hy_c, hy_l⟩ a b ha hb hab
    refine ⟨fun p hp => ?_, ?_⟩
    · rw [inner_add_right, inner_smul_right, inner_smul_right]
      calc a * inner ℝ p.1 x + b * inner ℝ p.1 y
          ≤ a * p.2 + b * p.2 :=
            add_le_add (mul_le_mul_of_nonneg_left (hx_c p hp) ha)
              (mul_le_mul_of_nonneg_left (hy_c p hp) hb)
        _ = (a + b) * p.2 := by ring
        _ = p.2 := by rw [hab, one_mul]
    · rw [inner_add_right, inner_smul_right, inner_smul_right, hx_l, hy_l]
      calc a * (c - (A 0) 1) + b * (c - (A 0) 1)
          = (a + b) * (c - (A 0) 1) := by ring
        _ = c - (A 0) 1 := by rw [hab, one_mul]

  have hTriBary : ∀ t : AnnTri3,
      annTriSet t = {y : R3 | ∃ w₀ w₁ w₂ : ℝ,
        0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
        y = w₀ • t.1 + w₁ • t.2.1 + w₂ • t.2.2} := by
    intro t
    refine Set.Subset.antisymm ?_ ?_
    · refine convexHull_min ?_ ?_
      · intro y hy
        rcases hy with rfl | rfl | rfl
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · rintro x ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hw, rfl⟩
          y ⟨u₀, u₁, u₂, hu₀, hu₁, hu₂, hu, rfl⟩ a b ha hb hab
        refine ⟨a * w₀ + b * u₀, a * w₁ + b * u₁, a * w₂ + b * u₂,
          by positivity, by positivity, by positivity, by nlinarith, ?_⟩
        ext i; (try simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]); ring
    · rintro y ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩
      have ht1 : t.1 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
      have ht21 : t.2.1 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
      have ht22 : t.2.2 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
      by_cases hw12 : w₁ + w₂ = 0
      · have hw1_0 : w₁ = 0 := by linarith
        have hw2_0 : w₂ = 0 := by linarith
        have hw0_1 : w₀ = 1 := by linarith
        simpa [hw0_1, hw1_0, hw2_0] using ht1
      · have hw12_pos : 0 < w₁ + w₂ := lt_of_le_of_ne (by linarith) (Ne.symm hw12)
        let z : R3 := (w₁ / (w₁ + w₂)) • t.2.1 + (w₂ / (w₁ + w₂)) • t.2.2
        have hz_mem : z ∈ annTriSet t :=
          (convex_convexHull ℝ _) ht21 ht22
            (div_nonneg hw₁ (le_of_lt hw12_pos))
            (div_nonneg hw₂ (le_of_lt hw12_pos))
            (by field_simp [hw12])
        have hEq_y : w₀ • t.1 + (w₁ + w₂) • z = w₀ • t.1 + w₁ • t.2.1 + w₂ • t.2.2 := by
          dsimp only [z]
          rw [smul_add, smul_smul, smul_smul,
            mul_div_cancel₀ _ hw12, mul_div_cancel₀ _ hw12, ← add_assoc]
        rw [← hEq_y]
        exact (convex_convexHull ℝ _) ht1 hz_mem hw₀ (le_of_lt hw12_pos) (by linarith)

  
  have hStep2 :
      let K_all := starsTriList stars
      K_all.Nodup ∧
      (∀ t ∈ K_all, ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3)) ∧
      (∀ t₁ ∈ K_all, ∀ t₂ ∈ K_all,
        annTriSet t₁ ∩ annTriSet t₂ =
          convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3))) ∧
      (∀ s₁ ∈ stars, ∀ s₂ ∈ stars, s₁.2.1 = s₂.2.1 → s₁ = s₂) ∧
      (∀ s₁ ∈ stars, ∀ s₂ ∈ stars, ∀ q ∈ s₂.2.2, s₁.2.1 ≠ q) ∧
      (∀ s ∈ stars, ∀ q : R3,
        (∃ s₀ ∈ stars, q ∈ s₀.2.2) → q ∈ polyCellSet (ch s.1) → q ∈ s.2.2) := by
    let K_all := starsTriList stars

    have hCh_sign_pair : ∀ (σ₁ σ₂ : List Bool), σ₂.length = planes.length →
        ∀ q ∈ ch σ₁, q ∈ ch σ₂ ∨ (-q.1, -q.2) ∈ ch σ₂ := by
      intro σ₁ σ₂ hlen₂ q hq
      rcases List.mem_append.mp hq with hcube | hzip
      · exact Or.inl (List.mem_append_left _ hcube)
      · rcases List.mem_iff_getElem.mp hzip with ⟨i, hi, rfl⟩
        rw [List.length_zipWith] at hi
        have hi_p : i < planes.length := lt_of_lt_of_le hi (Nat.min_le_left _ _)
        have hi_s1 : i < σ₁.length := lt_of_lt_of_le hi (Nat.min_le_right _ _)
        have hi_s2 : i < σ₂.length := hlen₂ ▸ hi_p
        rw [List.getElem_zipWith]
        let z₂ := List.zipWith (fun p (b : Bool) => if b then p else (-p.1, -p.2)) planes σ₂
        have hi_z2 : i < z₂.length := by rw [List.length_zipWith, hlen₂, Nat.min_self]; exact hi_p
        have hmem₂ : z₂[i]'hi_z2 ∈ ch σ₂ := List.mem_append_right _ (List.getElem_mem hi_z2)
        have hz2_eq : z₂[i]'hi_z2 =
            if σ₂[i]'hi_s2 then planes[i]'hi_p else (-(planes[i]'hi_p).1, -(planes[i]'hi_p).2) :=
          List.getElem_zipWith
        rw [hz2_eq] at hmem₂
        cases hb₁ : σ₁[i]'hi_s1 <;> cases hb₂ : σ₂[i]'hi_s2
        · simp only [Bool.false_eq_true, ↓reduceIte]
          simp only [hb₂, Bool.false_eq_true, ↓reduceIte] at hmem₂
          exact Or.inl hmem₂
        · simp only [Bool.false_eq_true, ↓reduceIte]
          simp only [hb₂, ↓reduceIte] at hmem₂
          refine Or.inr ?_; simpa only [neg_neg] using hmem₂
        · simp only [↓reduceIte]
          simp only [hb₂, Bool.false_eq_true, ↓reduceIte] at hmem₂
          exact Or.inr hmem₂
        · simp only [↓reduceIte]
          simp only [hb₂, ↓reduceIte] at hmem₂
          exact Or.inl hmem₂

    have hPerturb2 : ∀ (H : PolyCell3) (y x₁ x₂ : R3),
        (∀ p ∈ H, inner ℝ p.1 y < p.2 ∨
          (inner ℝ p.1 y = p.2 ∧ inner ℝ p.1 x₁ = p.2 ∧ inner ℝ p.1 x₂ = p.2)) →
        ∃ δ ∈ Set.Ioo (0 : ℝ) 1,
          (1 - δ) • y + δ • x₁ ∈ polyCellSet H ∧
          (1 - δ) • y + δ • x₂ ∈ polyCellSet H := by
      intro H y x₁ x₂ hH
      suffices hAux : ∃ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ δ ∈ Set.Ioo (0 : ℝ) ε,
          (1 - δ) • y + δ • x₁ ∈ polyCellSet H ∧
          (1 - δ) • y + δ • x₂ ∈ polyCellSet H by
        rcases hAux with ⟨ε, ⟨hε0, hε1⟩, hAll⟩
        exact ⟨ε / 2, ⟨by linarith, by linarith⟩, hAll (ε / 2) ⟨by linarith, by linarith⟩⟩
      induction H with
      | nil =>
        refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun δ _ => ⟨?_, ?_⟩⟩ <;> intro p hp <;> cases hp
      | cons p rest ih =>
        obtain ⟨ε_r, ⟨hεr0, hεr1⟩, hRest⟩ := ih (fun q hq => hH q (List.mem_cons_of_mem _ hq))
        rcases hH p List.mem_cons_self with hlt | ⟨hy_eq, hx1_eq, hx2_eq⟩
        · let gap : ℝ := p.2 - inner ℝ p.1 y
          have hgap : 0 < gap := sub_pos.mpr hlt
          let M : ℝ := |inner ℝ p.1 (x₁ - y)| + |inner ℝ p.1 (x₂ - y)| + 1
          have hM : 0 < M := by positivity
          let ε : ℝ := min ε_r (gap / M)
          refine ⟨ε, ⟨lt_min hεr0 (div_pos hgap hM), lt_of_le_of_lt (min_le_left _ _) hεr1⟩,
            fun δ ⟨hδ0, hδ_lt⟩ => ?_⟩
          have hδ_r : δ ∈ Set.Ioo (0 : ℝ) ε_r := ⟨hδ0, lt_of_lt_of_le hδ_lt (min_le_left _ _)⟩
          have hδM : δ * M < gap :=
            (lt_div_iff₀ hM).mp (lt_of_lt_of_le hδ_lt (min_le_right _ _))
          obtain ⟨hR1, hR2⟩ := hRest δ hδ_r
          have hStep : ∀ z : R3, |inner ℝ p.1 (z - y)| ≤ M →
              inner ℝ p.1 ((1 - δ) • y + δ • z) ≤ p.2 := by
            intro z hzM
            have hlin : (1 - δ) • y + δ • z = y + δ • (z - y) := by
              ext i; (try simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]); ring
            rw [hlin, inner_add_right, inner_smul_right]
            have hle2 : δ * inner ℝ p.1 (z - y) ≤ δ * M :=
              mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hzM) (le_of_lt hδ0)
            dsimp only [gap] at hδM; linarith
          refine ⟨?_, ?_⟩
          · intro q hq; rcases List.mem_cons.mp hq with hq_eq | hq_rest
            · rw [hq_eq]; exact hStep x₁ (by dsimp only [M]; linarith [abs_nonneg (inner ℝ p.1 (x₂ - y))])
            · exact hR1 q hq_rest
          · intro q hq; rcases List.mem_cons.mp hq with hq_eq | hq_rest
            · rw [hq_eq]; exact hStep x₂ (by dsimp only [M]; linarith [abs_nonneg (inner ℝ p.1 (x₁ - y))])
            · exact hR2 q hq_rest
        · refine ⟨ε_r, ⟨hεr0, hεr1⟩, fun δ hδ => ?_⟩
          obtain ⟨hR1, hR2⟩ := hRest δ hδ
          refine ⟨?_, ?_⟩
          · intro q hq; rcases List.mem_cons.mp hq with hq_eq | hq_rest
            · rw [hq_eq, inner_add_right, inner_smul_right, inner_smul_right, hy_eq, hx1_eq]; linarith
            · exact hR1 q hq_rest
          · intro q hq; rcases List.mem_cons.mp hq with hq_eq | hq_rest
            · rw [hq_eq, inner_add_right, inner_smul_right, inner_smul_right, hy_eq, hx2_eq]; linarith
            · exact hR2 q hq_rest

    have hC9 : ∀ s₁ ∈ stars, ∀ s₂ ∈ stars, s₁.2.1 = s₂.2.1 → s₁ = s₂ := by
      intro s₁ hs₁ s₂ hs₂ hEq_b
      obtain ⟨_, _, _, _, hStar₁⟩ := hConj3 s₁ hs₁
      obtain ⟨_, _, _, _, hStar₂⟩ := hConj3 s₂ hs₂
      have hb₁_int : s₁.2.1 ∈ interior (polyCellSet (ch s₁.1)) := hStar₁.2.2.1
      have hb₂_cell : s₁.2.1 ∈ polyCellSet (ch s₂.1) := hEq_b ▸ interior_subset hStar₂.2.2.1
      by_contra hne
      have hne_fst : s₁.1 ≠ s₂.1 := fun h => hne (hStars_fst_inj s₁ hs₁ s₂ hs₂ h)
      exact Set.disjoint_left.mp
        (hCh_sep s₁.1 s₂.1 (hStars_len s₁ hs₁).2.2 (hStars_len s₂ hs₂).2.2 hne_fst)
        hb₁_int hb₂_cell

    have hC10 : ∀ s₁ ∈ stars, ∀ s₂ ∈ stars, ∀ q ∈ s₂.2.2, s₁.2.1 ≠ q := by
      intro s₁ hs₁ s₂ hs₂ q hq hEq
      obtain ⟨_, _, _, _, hStar₁⟩ := hConj3 s₁ hs₁
      obtain ⟨_, _, _, _, hStar₂⟩ := hConj3 s₂ hs₂
      obtain ⟨hq_PH, _, p₁, hp₁_mem, _, _, hp₁_eq, _⟩ := hStar₂.2.2.2.2.1 q hq
      have hb₁_int : q ∈ interior (polyCellSet (ch s₁.1)) := hEq ▸ hStar₁.2.2.1
      have hs_eq : s₁.1 = s₂.1 := by
        by_contra hne_fst
        exact Set.disjoint_left.mp
          (hCh_sep s₁.1 s₂.1 (hStars_len s₁ hs₁).2.2 (hStars_len s₂ hs₂).2.2 hne_fst)
          hb₁_int hq_PH.1
      rw [hs_eq, hPolyInt (ch s₂.1) (fun r hr => (hCh_mem_allP s₂.1 r hr).1)] at hb₁_int
      linarith [hb₁_int p₁ hp₁_mem]

    have hC5 : K_all.Nodup := by
      dsimp only [K_all, starsTriList]
      refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
      · intro s hs; obtain ⟨_, _, _, _, hStar_s⟩ := hConj3 s hs; exact hStar_s.2.2.2.2.2.2.2.2.1
      · refine hStars_nodup.pairwise_of_forall_ne fun s₁ hs₁ s₂ hs₂ hne => ?_
        change List.Disjoint _ _; rw [List.disjoint_left]
        intro t ht₁ ht₂
        rcases List.mem_map.mp ht₁ with ⟨_, _, ht₁_eq⟩
        rcases List.mem_map.mp ht₂ with ⟨_, _, ht₂_eq⟩
        exact hne (hC9 s₁ hs₁ s₂ hs₂
          ((congrArg Prod.fst ht₁_eq).trans (congrArg Prod.fst ht₂_eq).symm))

    have hC7 : ∀ t ∈ K_all, ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) := by
      intro t ht
      rcases List.mem_flatMap.mp ht with ⟨s, hs, ht_s⟩
      obtain ⟨_, _, _, _, hStar_s⟩ := hConj3 s hs
      exact hStar_s.2.2.2.2.2.2.2.2.2.2.1 t ht_s

    have hMidpointExt : ∀ s₀ ∈ stars, ∀ q ∈ s₀.2.2, ∀ s ∈ stars,
        q ∈ polyCellSet (ch s.1) →
        q ∈ sliceSet s.1 ∧
        ∀ x₁ ∈ sliceSet s.1, ∀ x₂ ∈ sliceSet s.1, q = (1 / 2 : ℝ) • (x₁ + x₂) → x₁ = x₂ := by
      intro s₀ hs₀ q hq₀ s hs hq_cell
      obtain ⟨_, A₀, hEq₀, _, hStar₀⟩ := hConj3 s₀ hs₀
      obtain ⟨hq_PH₀, hExt₀, _⟩ := hStar₀.2.2.2.2.1 q hq₀
      have hq_slice₀ : q ∈ sliceSet s₀.1 := by rw [← hPH_eq_slice s₀.1 A₀ hEq₀]; exact hq_PH₀
      have hq_slice : q ∈ sliceSet s.1 := ⟨hq_cell, hq_slice₀.2⟩
      refine ⟨hq_slice, fun x₁ hx₁ x₂ hx₂ hmid => ?_⟩
      have hCond : ∀ p ∈ ch s₀.1, inner ℝ p.1 q < p.2 ∨
          (inner ℝ p.1 q = p.2 ∧ inner ℝ p.1 x₁ = p.2 ∧ inner ℝ p.1 x₂ = p.2) := by
        intro p hp
        rcases lt_or_eq_of_le (hq_slice₀.1 p hp) with hlt | heq
        · exact Or.inl hlt
        · right
          have havg : inner ℝ p.1 q = (1 / 2) * (inner ℝ p.1 x₁ + inner ℝ p.1 x₂) := by
            rw [hmid, inner_smul_right, inner_add_right]
          rcases hCh_sign_pair s₀.1 s.1 (hStars_len s hs).2.2 p hp with hp_in | hp_neg
          · have h1 := hx₁.1 p hp_in; have h2 := hx₂.1 p hp_in
            exact ⟨heq, by linarith, by linarith⟩
          · have h1 := hx₁.1 (-p.1, -p.2) hp_neg; have h2 := hx₂.1 (-p.1, -p.2) hp_neg
            dsimp only at h1 h2; rw [inner_neg_left] at h1 h2
            exact ⟨heq, by linarith, by linarith⟩
      obtain ⟨δ, ⟨hδ0, hδ1⟩, hz₁_c0, hz₂_c0⟩ := hPerturb2 (ch s₀.1) q x₁ x₂ hCond
      let z₁ : R3 := (1 - δ) • q + δ • x₁
      let z₂ : R3 := (1 - δ) • q + δ • x₂
      have hz₁_s : z₁ ∈ sliceSet s.1 :=
        (hConv_slice s hs) hq_slice hx₁ (by linarith) (le_of_lt hδ0) (by ring)
      have hz₂_s : z₂ ∈ sliceSet s.1 :=
        (hConv_slice s hs) hq_slice hx₂ (by linarith) (le_of_lt hδ0) (by ring)
      have hz₁_PH₀ : z₁ ∈ {y : R3 | y ∈ polyCellSet (ch s₀.1) ∧
          inner ℝ (gradCoord1 A₀.linear) y = c - (A₀ 0) 1} := by
        rw [hPH_eq_slice s₀.1 A₀ hEq₀]; exact ⟨hz₁_c0, hz₁_s.2⟩
      have hz₂_PH₀ : z₂ ∈ {y : R3 | y ∈ polyCellSet (ch s₀.1) ∧
          inner ℝ (gradCoord1 A₀.linear) y = c - (A₀ 0) 1} := by
        rw [hPH_eq_slice s₀.1 A₀ hEq₀]; exact ⟨hz₂_c0, hz₂_s.2⟩
      have hz_mid : q = (1 / 2 : ℝ) • (z₁ + z₂) := by
        dsimp only [z₁, z₂]
        have htmp : (1 / 2 : ℝ) • (((1 - δ) • q + δ • x₁) + ((1 - δ) • q + δ • x₂)) =
            (1 - δ) • q + δ • ((1 / 2 : ℝ) • (x₁ + x₂)) := by
          ext i; (try simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]); ring
        rw [htmp, ← hmid]
        ext i; (try simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]); ring
      have hz_eq : z₁ = z₂ := hExt₀ z₁ hz₁_PH₀ z₂ hz₂_PH₀ hz_mid
      have hsub_z : δ • (x₁ - x₂) = 0 := by
        calc δ • (x₁ - x₂) = z₁ - z₂ := by
              dsimp only [z₁, z₂]
              ext i; (try simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]); ring
          _ = 0 := sub_eq_zero.mpr hz_eq
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub_z).resolve_left (ne_of_gt hδ0))

    have hSegEndpointOfExt : ∀ (P : Set R3) (q a b : R3) (α : ℝ),
        Convex ℝ P →
        (∀ x₁ ∈ P, ∀ x₂ ∈ P, q = (1 / 2 : ℝ) • (x₁ + x₂) → x₁ = x₂) →
        a ∈ P → b ∈ P → a ≠ b → 0 ≤ α → α ≤ 1 → q = (1 - α) • a + α • b →
        α = 0 ∨ α = 1 := by
      intro P q a b α hConv hExt ha hb hab hα0 hα1 hq
      rcases eq_or_lt_of_le hα0 with rfl | hα_pos
      · exact Or.inl rfl
      · rcases eq_or_lt_of_le hα1 with h1 | hα_lt
        · exact Or.inr h1
        · exfalso
          let τ : ℝ := min α (1 - α) / 2
          have hτ_pos : 0 < τ := div_pos (lt_min hα_pos (by linarith)) (by norm_num)
          have hτ_le1 : τ ≤ α / 2 := by dsimp only [τ]; linarith [min_le_left α (1 - α)]
          have hτ_le2 : τ ≤ (1 - α) / 2 := by dsimp only [τ]; linarith [min_le_right α (1 - α)]
          let x₁ : R3 := (1 - (α + τ)) • a + (α + τ) • b
          let x₂ : R3 := (1 - (α - τ)) • a + (α - τ) • b
          have hx₁_P : x₁ ∈ P := hConv ha hb (by linarith) (by linarith) (by ring)
          have hx₂_P : x₂ ∈ P := hConv ha hb (by linarith) (by linarith) (by ring)
          have hmid : q = (1 / 2 : ℝ) • (x₁ + x₂) := by
            rw [hq]; dsimp only [x₁, x₂]
            ext i; (try simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]); ring
          have heq : x₁ = x₂ := hExt x₁ hx₁_P x₂ hx₂_P hmid
          have hdiff : (2 * τ) • (b - a) = 0 := by
            calc (2 * τ) • (b - a) = x₁ - x₂ := by
                  dsimp only [x₁, x₂]
                  ext i; (try simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]); ring
              _ = 0 := sub_eq_zero.mpr heq
          exact hab (sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_left (by linarith))).symm

    have hC11 : ∀ s ∈ stars, ∀ q : R3,
        (∃ s₀ ∈ stars, q ∈ s₀.2.2) → q ∈ polyCellSet (ch s.1) → q ∈ s.2.2 := by
      rintro s hs q ⟨s₀, hs₀, hq₀⟩ hq_cell
      obtain ⟨hq_slice, hExt_q⟩ := hMidpointExt s₀ hs₀ q hq₀ s hs hq_cell
      obtain ⟨_, A, hEq_A, _, hStar_s⟩ := hConj3 s hs
      have hCarr_eq : sliceSet s.1 = annSurfCarrier (pullbackStarTris s.2.1 s.2.2) := by
        rw [← hPH_eq_slice s.1 A hEq_A]; exact hStar_s.2.2.2.2.2.1
      have hq_carr : q ∈ annSurfCarrier (pullbackStarTris s.2.1 s.2.2) := hCarr_eq ▸ hq_slice
      rcases hq_carr with ⟨t, ht_s, hq_tri⟩
      have ht_sub : annTriSet t ⊆ sliceSet s.1 := fun z hz => hCarr_eq.symm ▸ ⟨t, ht_s, hz⟩
      have hNonCol_t : ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) :=
        hStar_s.2.2.2.2.2.2.2.2.2.2.1 t ht_s
      have hDist_t : t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 := by
        refine ⟨fun h => hNonCol_t ?_, fun h => hNonCol_t ?_, fun h => hNonCol_t ?_⟩
        · have hset : ({t.1, t.2.1, t.2.2} : Set R3) = {t.2.1, t.2.2} := by
            ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, h]; tauto
          rw [hset]; exact collinear_pair ℝ _ _
        · have hset : ({t.1, t.2.1, t.2.2} : Set R3) = {t.1, t.2.2} := by
            ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, h]; tauto
          rw [hset]; exact collinear_pair ℝ _ _
        · have hset : ({t.1, t.2.1, t.2.2} : Set R3) = {t.1, t.2.1} := by
            ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, h]; tauto
          rw [hset]; exact collinear_pair ℝ _ _
      rw [hTriBary t] at hq_tri
      rcases hq_tri with ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, hq_eq⟩
      have hNoTwoPos : ∀ (a b d : R3) (wa wb wd : ℝ),
          a ≠ b →
          (∀ z : R3, (∃ u₀ u₁ u₂ : ℝ, 0 ≤ u₀ ∧ 0 ≤ u₁ ∧ 0 ≤ u₂ ∧ u₀ + u₁ + u₂ = 1 ∧
            z = u₀ • a + u₁ • b + u₂ • d) → z ∈ sliceSet s.1) →
          0 ≤ wd → wa + wb + wd = 1 → q = wa • a + wb • b + wd • d →
          ¬ (0 < wa ∧ 0 < wb) := by
        rintro a b d wa wb wd hab hMem wd_nn hw_sum hq_ab ⟨hwa_pos, hwb_pos⟩
        let η : ℝ := min wa wb / 2
        have hη_pos : 0 < η := div_pos (lt_min hwa_pos hwb_pos) (by norm_num)
        have hη_a : η ≤ wa / 2 := by dsimp only [η]; linarith [min_le_left wa wb]
        have hη_b : η ≤ wb / 2 := by dsimp only [η]; linarith [min_le_right wa wb]
        let u₁ : R3 := (wa + η) • a + (wb - η) • b + wd • d
        let u₂ : R3 := (wa - η) • a + (wb + η) • b + wd • d
        have hu₁_s : u₁ ∈ sliceSet s.1 :=
          hMem u₁ ⟨wa + η, wb - η, wd, by linarith, by linarith, wd_nn, by linarith, rfl⟩
        have hu₂_s : u₂ ∈ sliceSet s.1 :=
          hMem u₂ ⟨wa - η, wb + η, wd, by linarith, by linarith, wd_nn, by linarith, rfl⟩
        have hmid : q = (1 / 2 : ℝ) • (u₁ + u₂) := by
          rw [hq_ab]; dsimp only [u₁, u₂]
          ext i; (try simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]); ring
        have hu_eq : u₁ = u₂ := hExt_q u₁ hu₁_s u₂ hu₂_s hmid
        have hdiff : (2 * η) • (a - b) = 0 := by
          calc (2 * η) • (a - b) = u₁ - u₂ := by
                dsimp only [u₁, u₂]
                ext i; (try simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]); ring
            _ = 0 := sub_eq_zero.mpr hu_eq
        exact hab (sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_left (by linarith)))
      have hMem012 : ∀ z : R3, (∃ u₀ u₁ u₂ : ℝ, 0 ≤ u₀ ∧ 0 ≤ u₁ ∧ 0 ≤ u₂ ∧ u₀ + u₁ + u₂ = 1 ∧
          z = u₀ • t.1 + u₁ • t.2.1 + u₂ • t.2.2) → z ∈ sliceSet s.1 :=
        fun z hz => ht_sub ((hTriBary t).symm ▸ hz)
      have hn01 : ¬ (0 < w₀ ∧ 0 < w₁) :=
        hNoTwoPos t.1 t.2.1 t.2.2 w₀ w₁ w₂ hDist_t.1 hMem012 hw₂ hsum hq_eq
      have hn02 : ¬ (0 < w₀ ∧ 0 < w₂) := by
        refine hNoTwoPos t.1 t.2.2 t.2.1 w₀ w₂ w₁ hDist_t.2.2 ?_ hw₁ (by linarith) ?_
        · rintro z ⟨u₀, u₂, u₁, hu₀, hu₂, hu₁, hus, rfl⟩
          exact hMem012 _ ⟨u₀, u₁, u₂, hu₀, hu₁, hu₂, by linarith, by abel⟩
        · rw [hq_eq]; abel
      have hn12 : ¬ (0 < w₁ ∧ 0 < w₂) := by
        refine hNoTwoPos t.2.1 t.2.2 t.1 w₁ w₂ w₀ hDist_t.2.1 ?_ hw₀ (by linarith) ?_
        · rintro z ⟨u₁, u₂, u₀, hu₁, hu₂, hu₀, hus, rfl⟩
          exact hMem012 _ ⟨u₀, u₁, u₂, hu₀, hu₁, hu₂, by linarith, by abel⟩
        · rw [hq_eq]; abel
      have hq_vert : q = t.1 ∨ q = t.2.1 ∨ q = t.2.2 := by
        rcases eq_or_lt_of_le hw₀ with rfl | hw0_pos
        · rcases eq_or_lt_of_le hw₁ with rfl | hw1_pos
          · have hw2_1 : w₂ = 1 := by linarith
            right; right; rw [hq_eq, hw2_1]; simp only [zero_smul, one_smul, zero_add]
          · have hw2_0 : w₂ = 0 := le_antisymm (not_lt.mp fun h => hn12 ⟨hw1_pos, h⟩) hw₂
            have hw1_1 : w₁ = 1 := by linarith
            right; left; rw [hq_eq, hw1_1, hw2_0]; simp only [zero_smul, one_smul, zero_add, add_zero]
        · have hw1_0 : w₁ = 0 := le_antisymm (not_lt.mp fun h => hn01 ⟨hw0_pos, h⟩) hw₁
          have hw2_0 : w₂ = 0 := le_antisymm (not_lt.mp fun h => hn02 ⟨hw0_pos, h⟩) hw₂
          have hw0_1 : w₀ = 1 := by linarith
          left; rw [hq_eq, hw0_1, hw1_0, hw2_0]; simp only [zero_smul, one_smul, add_zero]
      rcases List.mem_map.mp ht_s with ⟨j, _, ht_eq⟩
      rw [← ht_eq] at hq_vert
      dsimp only at hq_vert
      rcases hq_vert with hq_b | hq_1 | hq_2
      · exfalso; exact hC10 s hs s₀ hs₀ q hq₀ hq_b.symm
      · rw [hq_1]; exact List.getElem_mem _
      · rw [hq_2]; exact List.getElem_mem _

    have hC8 : ∀ t₁ ∈ K_all, ∀ t₂ ∈ K_all,
        annTriSet t₁ ∩ annTriSet t₂ =
          convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3)) := by
      intro t₁ ht₁ t₂ ht₂
      refine Set.Subset.antisymm ?_
        (Set.subset_inter (convexHull_mono Set.inter_subset_left)
          (convexHull_mono Set.inter_subset_right))
      rcases List.mem_flatMap.mp ht₁ with ⟨s₁, hs₁, ht₁_s⟩
      rcases List.mem_flatMap.mp ht₂ with ⟨s₂, hs₂, ht₂_s⟩
      by_cases hs_eq : s₁ = s₂
      · subst hs_eq
        obtain ⟨_, _, _, _, hStar₁⟩ := hConj3 s₁ hs₁
        exact (hStar₁.2.2.2.2.2.2.2.2.2.2.2.2 t₁ ht₁_s t₂ ht₂_s).subset
      · intro y ⟨hy₁, hy₂⟩
        have hne_fst : s₁.1 ≠ s₂.1 := fun h => hs_eq (hStars_fst_inj s₁ hs₁ s₂ hs₂ h)
        obtain ⟨_, A₁, hEq₁, _, hStar₁⟩ := hConj3 s₁ hs₁
        obtain ⟨_, A₂, hEq₂, _, hStar₂⟩ := hConj3 s₂ hs₂
        have hCarr₁ : sliceSet s₁.1 = annSurfCarrier (pullbackStarTris s₁.2.1 s₁.2.2) := by
          rw [← hPH_eq_slice s₁.1 A₁ hEq₁]; exact hStar₁.2.2.2.2.2.1
        have hCarr₂ : sliceSet s₂.1 = annSurfCarrier (pullbackStarTris s₂.2.1 s₂.2.2) := by
          rw [← hPH_eq_slice s₂.1 A₂ hEq₂]; exact hStar₂.2.2.2.2.2.1
        have hy_s₁ : y ∈ sliceSet s₁.1 := hCarr₁.symm ▸ ⟨t₁, ht₁_s, hy₁⟩
        have hy_s₂ : y ∈ sliceSet s₂.1 := hCarr₂.symm ▸ ⟨t₂, ht₂_s, hy₂⟩
        rcases List.mem_map.mp ht₁_s with ⟨j₁, _, ht₁_eq⟩
        rcases List.mem_map.mp ht₂_s with ⟨j₂, _, ht₂_eq⟩
        let q₁a := s₁.2.2[j₁.val]'j₁.isLt
        let q₁b := s₁.2.2[(j₁.val + 1) % s₁.2.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j₁.isLt))
        let q₂a := s₂.2.2[j₂.val]'j₂.isLt
        let q₂b := s₂.2.2[(j₂.val + 1) % s₂.2.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j₂.isLt))
        have hq₁a_mem : q₁a ∈ s₁.2.2 := List.getElem_mem _
        have hq₁b_mem : q₁b ∈ s₁.2.2 := List.getElem_mem _
        have hq₂a_mem : q₂a ∈ s₂.2.2 := List.getElem_mem _
        have hq₂b_mem : q₂b ∈ s₂.2.2 := List.getElem_mem _
        have hq₁a_s : q₁a ∈ sliceSet s₁.1 := by
          rw [← hPH_eq_slice s₁.1 A₁ hEq₁]; exact (hStar₁.2.2.2.2.1 q₁a hq₁a_mem).1
        have hq₁b_s : q₁b ∈ sliceSet s₁.1 := by
          rw [← hPH_eq_slice s₁.1 A₁ hEq₁]; exact (hStar₁.2.2.2.2.1 q₁b hq₁b_mem).1
        have hq₂a_s : q₂a ∈ sliceSet s₂.1 := by
          rw [← hPH_eq_slice s₂.1 A₂ hEq₂]; exact (hStar₂.2.2.2.2.1 q₂a hq₂a_mem).1
        have hq₂b_s : q₂b ∈ sliceSet s₂.1 := by
          rw [← hPH_eq_slice s₂.1 A₂ hEq₂]; exact (hStar₂.2.2.2.2.1 q₂b hq₂b_mem).1
        have hq₁_ne : q₁a ≠ q₁b := by
          intro hEq; have hk3 := hStar₁.1
          have hidx := (List.Nodup.getElem_inj_iff hStar₁.2.1).mp hEq
          by_cases hlt : j₁.val + 1 < s₁.2.2.length
          · rw [Nat.mod_eq_of_lt hlt] at hidx; omega
          · have hj_last : j₁.val + 1 = s₁.2.2.length := by omega
            rw [hj_last, Nat.mod_self] at hidx; omega
        have hq₂_ne : q₂a ≠ q₂b := by
          intro hEq; have hk3 := hStar₂.1
          have hidx := (List.Nodup.getElem_inj_iff hStar₂.2.1).mp hEq
          by_cases hlt : j₂.val + 1 < s₂.2.2.length
          · rw [Nat.mod_eq_of_lt hlt] at hidx; omega
          · have hj_last : j₂.val + 1 = s₂.2.2.length := by omega
            rw [hj_last, Nat.mod_self] at hidx; omega
        have hZeroApex : ∀ (s_a s_b : List Bool × R3 × List R3) (hs_a : s_a ∈ stars)
            (hs_b : s_b ∈ stars) (t_a : AnnTri3),
            s_a.1 ≠ s_b.1 →
            s_a.2.1 ∈ interior (polyCellSet (ch s_a.1)) →
            t_a.1 = s_a.2.1 →
            t_a.2.1 ∈ polyCellSet (ch s_a.1) →
            t_a.2.2 ∈ polyCellSet (ch s_a.1) →
            y ∈ annTriSet t_a →
            y ∈ polyCellSet (ch s_b.1) →
            ∃ α ∈ Set.Icc (0 : ℝ) 1, y = (1 - α) • t_a.2.1 + α • t_a.2.2 := by
          intro s_a s_b hs_a hs_b t_a hne_ab hb_int ht_1 ht_21 ht_22 hy_ta hy_cb
          rw [hTriBary t_a] at hy_ta
          rcases hy_ta with ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, hy_eq⟩
          have hw0_zero : w₀ = 0 := by
            rcases eq_or_lt_of_le hw₀ with rfl | hw0_pos
            · rfl
            · exfalso
              have hy_int : y ∈ interior (polyCellSet (ch s_a.1)) := by
                rw [hPolyInt (ch s_a.1) (fun r hr => (hCh_mem_allP s_a.1 r hr).1)]
                intro p hp
                have hb_lt : inner ℝ p.1 t_a.1 < p.2 := by
                  rw [ht_1]
                  exact ((hPolyInt (ch s_a.1) (fun r hr => (hCh_mem_allP s_a.1 r hr).1)) ▸ hb_int) p hp
                have h21_le := ht_21 p hp
                have h22_le := ht_22 p hp
                rw [hy_eq, inner_add_right, inner_add_right,
                  inner_smul_right, inner_smul_right, inner_smul_right]
                have h0 := mul_lt_mul_of_pos_left hb_lt hw0_pos
                have h1 := mul_le_mul_of_nonneg_left h21_le hw₁
                have h2 := mul_le_mul_of_nonneg_left h22_le hw₂
                have hs : w₀ * p.2 + w₁ * p.2 + w₂ * p.2 = p.2 := by
                  calc w₀ * p.2 + w₁ * p.2 + w₂ * p.2 = (w₀ + w₁ + w₂) * p.2 := by ring
                    _ = p.2 := by rw [hsum, one_mul]
                linarith
              exact Set.disjoint_left.mp
                (hCh_sep s_a.1 s_b.1 (hStars_len s_a hs_a).2.2 (hStars_len s_b hs_b).2.2 hne_ab)
                hy_int hy_cb
          refine ⟨w₂, ⟨hw₂, by linarith⟩, ?_⟩
          have hw1_eq : w₁ = 1 - w₂ := by linarith
          rw [hy_eq, hw0_zero, hw1_eq, zero_smul, zero_add]
        obtain ⟨α₁, ⟨hα₁0, hα₁1⟩, hy_seg₁⟩ :=
          hZeroApex s₁ s₂ hs₁ hs₂ t₁ hne_fst hStar₁.2.2.1
            (congrArg Prod.fst ht₁_eq.symm)
            (by rw [← ht₁_eq]; exact hq₁a_s.1) (by rw [← ht₁_eq]; exact hq₁b_s.1) hy₁ hy_s₂.1
        obtain ⟨α₂, ⟨hα₂0, hα₂1⟩, hy_seg₂⟩ :=
          hZeroApex s₂ s₁ hs₂ hs₁ t₂ hne_fst.symm hStar₂.2.2.1
            (congrArg Prod.fst ht₂_eq.symm)
            (by rw [← ht₂_eq]; exact hq₂a_s.1) (by rw [← ht₂_eq]; exact hq₂b_s.1) hy₂ hy_s₁.1
        have ht₁_21 : t₁.2.1 = q₁a := by rw [← ht₁_eq]
        have ht₁_22 : t₁.2.2 = q₁b := by rw [← ht₁_eq]
        have ht₂_21 : t₂.2.1 = q₂a := by rw [← ht₂_eq]
        have ht₂_22 : t₂.2.2 = q₂b := by rw [← ht₂_eq]
        rw [ht₁_21, ht₁_22] at hy_seg₁
        rw [ht₂_21, ht₂_22] at hy_seg₂
        let V₁ : Set R3 := {t₁.1, t₁.2.1, t₁.2.2}
        let V₂ : Set R3 := {t₂.1, t₂.2.1, t₂.2.2}
        have hq₁a_V₁ : q₁a ∈ V₁ := by simp [V₁, ht₁_21]
        have hq₁b_V₁ : q₁b ∈ V₁ := by simp [V₁, ht₁_22]
        have hq₂a_V₂ : q₂a ∈ V₂ := by simp [V₂, ht₂_21]
        have hq₂b_V₂ : q₂b ∈ V₂ := by simp [V₂, ht₂_22]
        by_cases hEnd₁ : α₁ = 0 ∨ α₁ = 1
        · have hy_mem₁ : y ∈ s₁.2.2 ∧ y ∈ V₁ := by
            rcases hEnd₁ with rfl | rfl
            · simp only [sub_zero, one_smul, zero_smul, add_zero] at hy_seg₁
              rw [hy_seg₁]; exact ⟨hq₁a_mem, hq₁a_V₁⟩
            · simp only [sub_self, zero_smul, one_smul, zero_add] at hy_seg₁
              rw [hy_seg₁]; exact ⟨hq₁b_mem, hq₁b_V₁⟩
          have hEnd₂ : α₂ = 0 ∨ α₂ = 1 :=
            hSegEndpointOfExt (sliceSet s₂.1) y q₂a q₂b α₂ (hConv_slice s₂ hs₂)
              (hMidpointExt s₁ hs₁ y hy_mem₁.1 s₂ hs₂ hy_s₂.1).2
              hq₂a_s hq₂b_s hq₂_ne hα₂0 hα₂1 hy_seg₂
          have hy_V₂ : y ∈ V₂ := by
            rcases hEnd₂ with rfl | rfl
            · simp only [sub_zero, one_smul, zero_smul, add_zero] at hy_seg₂; rwa [hy_seg₂]
            · simp only [sub_self, zero_smul, one_smul, zero_add] at hy_seg₂; rwa [hy_seg₂]
          exact subset_convexHull ℝ (V₁ ∩ V₂) ⟨hy_mem₁.2, hy_V₂⟩
        · by_cases hEnd₂ : α₂ = 0 ∨ α₂ = 1
          · have hy_mem₂ : y ∈ s₂.2.2 ∧ y ∈ V₂ := by
              rcases hEnd₂ with rfl | rfl
              · simp only [sub_zero, one_smul, zero_smul, add_zero] at hy_seg₂
                rw [hy_seg₂]; exact ⟨hq₂a_mem, hq₂a_V₂⟩
              · simp only [sub_self, zero_smul, one_smul, zero_add] at hy_seg₂
                rw [hy_seg₂]; exact ⟨hq₂b_mem, hq₂b_V₂⟩
            exact absurd
              (hSegEndpointOfExt (sliceSet s₁.1) y q₁a q₁b α₁ (hConv_slice s₁ hs₁)
                (hMidpointExt s₂ hs₂ y hy_mem₂.1 s₁ hs₁ hy_s₁.1).2
                hq₁a_s hq₁b_s hq₁_ne hα₁0 hα₁1 hy_seg₁) hEnd₁
          · push_neg at hEnd₁ hEnd₂
            have hα₁_pos : 0 < α₁ := lt_of_le_of_ne hα₁0 hEnd₁.1.symm
            have hα₁_lt : α₁ < 1 := lt_of_le_of_ne hα₁1 hEnd₁.2
            have hα₂_pos : 0 < α₂ := lt_of_le_of_ne hα₂0 hEnd₂.1.symm
            have hα₂_lt : α₂ < 1 := lt_of_le_of_ne hα₂1 hEnd₂.2
            let τ : ℝ := min α₂ (1 - α₂) / 2
            have hτ_pos : 0 < τ := div_pos (lt_min hα₂_pos (by linarith)) (by norm_num)
            have hτ_le1 : τ ≤ α₂ / 2 := by dsimp only [τ]; linarith [min_le_left α₂ (1 - α₂)]
            have hτ_le2 : τ ≤ (1 - α₂) / 2 := by dsimp only [τ]; linarith [min_le_right α₂ (1 - α₂)]
            let z_p : R3 := (1 - (α₂ + τ)) • q₂a + (α₂ + τ) • q₂b
            let z_m : R3 := (1 - (α₂ - τ)) • q₂a + (α₂ - τ) • q₂b
            have hzp_s₂ : z_p ∈ sliceSet s₂.1 :=
              (hConv_slice s₂ hs₂) hq₂a_s hq₂b_s (by linarith) (by linarith) (by ring)
            have hzm_s₂ : z_m ∈ sliceSet s₂.1 :=
              (hConv_slice s₂ hs₂) hq₂a_s hq₂b_s (by linarith) (by linarith) (by ring)
            have hy_mid_z : y = (1 / 2 : ℝ) • (z_p + z_m) := by
              rw [hy_seg₂]; dsimp only [z_p, z_m]
              ext i; (try simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]); ring
            obtain ⟨p_fac, hp_fac_mem, _, hp_fac_iff⟩ := hStar₁.2.2.2.2.2.2.2.1 j₁
            have hy_PH₁ : y ∈ {z : R3 | z ∈ polyCellSet (ch s₁.1) ∧
                inner ℝ (gradCoord1 A₁.linear) z = c - (A₁ 0) 1} := by
              rw [hPH_eq_slice s₁.1 A₁ hEq₁]; exact hy_s₁
            have hp_fac_y : inner ℝ p_fac.1 y = p_fac.2 :=
              (hp_fac_iff y hy_PH₁).mpr ⟨1 - α₁, α₁, by linarith, hα₁0, by ring, hy_seg₁.symm⟩
            have hCond_z : ∀ p ∈ ch s₁.1, inner ℝ p.1 y < p.2 ∨
                (inner ℝ p.1 y = p.2 ∧ inner ℝ p.1 z_p = p.2 ∧ inner ℝ p.1 z_m = p.2) := by
              intro p hp
              rcases lt_or_eq_of_le (hy_s₁.1 p hp) with hlt | heq
              · exact Or.inl hlt
              · right
                have havg : inner ℝ p.1 y = (1 / 2) * (inner ℝ p.1 z_p + inner ℝ p.1 z_m) := by
                  rw [hy_mid_z, inner_smul_right, inner_add_right]
                rcases hCh_sign_pair s₁.1 s₂.1 (hStars_len s₂ hs₂).2.2 p hp with hp_in | hp_neg
                · have h1 := hzp_s₂.1 p hp_in; have h2 := hzm_s₂.1 p hp_in
                  exact ⟨heq, by linarith, by linarith⟩
                · have h1 := hzp_s₂.1 (-p.1, -p.2) hp_neg; have h2 := hzm_s₂.1 (-p.1, -p.2) hp_neg
                  dsimp only at h1 h2; rw [inner_neg_left] at h1 h2
                  exact ⟨heq, by linarith, by linarith⟩
            obtain ⟨δ, ⟨hδ0, hδ1⟩, hw_cell₁, _⟩ := hPerturb2 (ch s₁.1) y z_p z_m hCond_z
            let w : R3 := (1 - δ) • y + δ • z_p
            have hw_s₂ : w ∈ sliceSet s₂.1 :=
              (hConv_slice s₂ hs₂) hy_s₂ hzp_s₂ (by linarith) (le_of_lt hδ0) (by ring)
            have hw_PH₁ : w ∈ {z : R3 | z ∈ polyCellSet (ch s₁.1) ∧
                inner ℝ (gradCoord1 A₁.linear) z = c - (A₁ 0) 1} := by
              rw [hPH_eq_slice s₁.1 A₁ hEq₁]; exact ⟨hw_cell₁, hw_s₂.2⟩
            have hp_fac_zp : inner ℝ p_fac.1 z_p = p_fac.2 := by
              rcases hCond_z p_fac hp_fac_mem with hlt | ⟨_, hzp_eq, _⟩
              · linarith
              · exact hzp_eq
            have hp_fac_w : inner ℝ p_fac.1 w = p_fac.2 := by
              dsimp only [w]
              rw [inner_add_right, inner_smul_right, inner_smul_right, hp_fac_y, hp_fac_zp]; ring
            rcases (hp_fac_iff w hw_PH₁).mp hp_fac_w with ⟨u₁_w, β₁, _, _, hub₁, hw_eq₁⟩
            have hu₁_eq : u₁_w = 1 - β₁ := by linarith
            rw [hu₁_eq] at hw_eq₁
            have hδτ_ne : δ * τ ≠ 0 := ne_of_gt (mul_pos hδ0 hτ_pos)
            let lam : ℝ := (β₁ - α₁) / (δ * τ)
            have hDir_eq : (δ * τ) • (q₂b - q₂a) = (β₁ - α₁) • (q₁b - q₁a) := by
              calc (δ * τ) • (q₂b - q₂a) = w - y := by
                    dsimp only [w, z_p]; rw [hy_seg₂]
                    ext i; (try simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]); ring
                _ = (β₁ - α₁) • (q₁b - q₁a) := by
                    rw [← hw_eq₁, hy_seg₁]
                    ext i; (try simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]); ring
            have hq₂_dir : q₂b - q₂a = lam • (q₁b - q₁a) := by
              calc q₂b - q₂a = (δ * τ)⁻¹ • ((δ * τ) • (q₂b - q₂a)) :=
                    (inv_smul_smul₀ hδτ_ne _).symm
                _ = lam • (q₁b - q₁a) := by rw [hDir_eq, smul_smul, inv_mul_eq_div]
            have hlam_ne : lam ≠ 0 := by
              intro h0; rw [h0, zero_smul] at hq₂_dir
              exact hq₂_ne (sub_eq_zero.mp hq₂_dir).symm
            let t_a : ℝ := α₁ - α₂ * lam
            let t_b : ℝ := α₁ + (1 - α₂) * lam
            have hq₂a_line : q₂a = (1 - t_a) • q₁a + t_a • q₁b := by
              have hy_diff : y - α₂ • (q₂b - q₂a) = q₂a := by
                rw [hy_seg₂]
                ext i; (try simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]); ring
              rw [← hy_diff, hq₂_dir, hy_seg₁]; dsimp only [t_a]
              ext i; (try simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]); ring
            have hq₂b_line : q₂b = (1 - t_b) • q₁a + t_b • q₁b := by
              have hsum_q : q₂b = q₂a + (q₂b - q₂a) := by abel
              rw [hsum_q, hq₂_dir, hq₂a_line]; dsimp only [t_b]
              ext i; (try simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]); ring
            have hcomb_t : (1 - α₂) * t_a + α₂ * t_b = α₁ := by dsimp only [t_a, t_b]; ring
            have hdiff_t : t_b - t_a = lam := by dsimp only [t_a, t_b]; ring
            have hn_ta_int : ¬ (0 < t_a ∧ t_a < 1) := by
              rintro ⟨h0, h1⟩
              have hq₂a_s₁ : q₂a ∈ sliceSet s₁.1 := by
                rw [hq₂a_line]
                exact (hConv_slice s₁ hs₁) hq₁a_s hq₁b_s (by linarith) (le_of_lt h0) (by ring)
              rcases hSegEndpointOfExt (sliceSet s₁.1) q₂a q₁a q₁b t_a (hConv_slice s₁ hs₁)
                (hMidpointExt s₂ hs₂ q₂a hq₂a_mem s₁ hs₁ hq₂a_s₁.1).2
                hq₁a_s hq₁b_s hq₁_ne (le_of_lt h0) (le_of_lt h1) hq₂a_line with hEq0 | hEq1 <;>
                linarith
            have hn_tb_int : ¬ (0 < t_b ∧ t_b < 1) := by
              rintro ⟨h0, h1⟩
              have hq₂b_s₁ : q₂b ∈ sliceSet s₁.1 := by
                rw [hq₂b_line]
                exact (hConv_slice s₁ hs₁) hq₁a_s hq₁b_s (by linarith) (le_of_lt h0) (by ring)
              rcases hSegEndpointOfExt (sliceSet s₁.1) q₂b q₁a q₁b t_b (hConv_slice s₁ hs₁)
                (hMidpointExt s₂ hs₂ q₂b hq₂b_mem s₁ hs₁ hq₂b_s₁.1).2
                hq₁a_s hq₁b_s hq₁_ne (le_of_lt h0) (le_of_lt h1) hq₂b_line with hEq0 | hEq1 <;>
                linarith
            have hInvSeg : ∀ (r : ℝ) (q_r : R3),
                q_r ∈ s₁.2.2 → q_r = (1 - r) • q₁a + r • q₁b →
                ¬ (0 < (r - t_a) / (t_b - t_a) ∧ 0 < (t_b - r) / (t_b - t_a)) := by
              rintro r q_r hqr_mem hqr_eq ⟨hμ0, h1m0⟩
              let μ : ℝ := (r - t_a) / (t_b - t_a)
              have htb_ta_ne : t_b - t_a ≠ 0 := by rw [hdiff_t]; exact hlam_ne
              have h1m : 1 - μ = (t_b - r) / (t_b - t_a) := by
                dsimp only [μ]; field_simp [htb_ta_ne]; ring
              have hμ1 : μ < 1 := by linarith
              have hqr_line2 : q_r = (1 - μ) • q₂a + μ • q₂b := by
                have hlin_c1 : ((t_b - r) / (t_b - t_a)) * (1 - t_a) +
                    ((r - t_a) / (t_b - t_a)) * (1 - t_b) = 1 - r := by
                  field_simp [htb_ta_ne]; ring
                have hlin_c2 : ((t_b - r) / (t_b - t_a)) * t_a +
                    ((r - t_a) / (t_b - t_a)) * t_b = r := by
                  field_simp [htb_ta_ne]; ring
                rw [hq₂a_line, hq₂b_line, hqr_eq, h1m]; dsimp only [μ]
                have hcomb_vec :
                    ((t_b - r) / (t_b - t_a)) • ((1 - t_a) • q₁a + t_a • q₁b) +
                      ((r - t_a) / (t_b - t_a)) • ((1 - t_b) • q₁a + t_b • q₁b) =
                    (((t_b - r) / (t_b - t_a)) * (1 - t_a) +
                      ((r - t_a) / (t_b - t_a)) * (1 - t_b)) • q₁a +
                    (((t_b - r) / (t_b - t_a)) * t_a +
                      ((r - t_a) / (t_b - t_a)) * t_b) • q₁b := by
                  ext i; (try simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]); ring
                rw [hcomb_vec, hlin_c1, hlin_c2]
              have hqr_s₂ : q_r ∈ sliceSet s₂.1 := by
                rw [hqr_line2]
                exact (hConv_slice s₂ hs₂) hq₂a_s hq₂b_s (by linarith) (le_of_lt hμ0) (by ring)
              rcases hSegEndpointOfExt (sliceSet s₂.1) q_r q₂a q₂b μ (hConv_slice s₂ hs₂)
                (hMidpointExt s₁ hs₁ q_r hqr_mem s₂ hs₂ hqr_s₂.1).2
                hq₂a_s hq₂b_s hq₂_ne (le_of_lt hμ0) (le_of_lt hμ1) hqr_line2 with hEq0 | hEq1
              · dsimp only [μ] at hEq0; linarith
              · dsimp only [μ] at hEq1; linarith
            have hn_ta_neg : ¬ (t_a < 0) := by
              intro hneg
              have htb_pos : 0 < t_b := by nlinarith
              have hpos_d : 0 < t_b - t_a := by linarith
              exact hInvSeg 0 q₁a hq₁a_mem (by simp)
                ⟨div_pos (by linarith) hpos_d, div_pos (by linarith) hpos_d⟩
            have hn_tb_neg : ¬ (t_b < 0) := by
              intro hneg
              have hta_pos : 0 < t_a := by nlinarith
              have hneg_d : t_b - t_a < 0 := by linarith
              exact hInvSeg 0 q₁a hq₁a_mem (by simp)
                ⟨div_pos_of_neg_of_neg (by linarith) hneg_d,
                 div_pos_of_neg_of_neg (by linarith) hneg_d⟩
            have hn_ta_gt1 : ¬ (1 < t_a) := by
              intro hgt1
              have htb_lt1 : t_b < 1 := by nlinarith
              have hneg_d : t_b - t_a < 0 := by linarith
              exact hInvSeg 1 q₁b hq₁b_mem (by simp)
                ⟨div_pos_of_neg_of_neg (by linarith) hneg_d,
                 div_pos_of_neg_of_neg (by linarith) hneg_d⟩
            have hn_tb_gt1 : ¬ (1 < t_b) := by
              intro hgt1
              have hta_lt1 : t_a < 1 := by nlinarith
              have hpos_d : 0 < t_b - t_a := by linarith
              exact hInvSeg 1 q₁b hq₁b_mem (by simp)
                ⟨div_pos (by linarith) hpos_d, div_pos (by linarith) hpos_d⟩
            have hta_01 : t_a = 0 ∨ t_a = 1 := by
              rcases lt_or_eq_of_le (not_lt.mp hn_ta_neg) with hpos | h0
              · rcases lt_or_eq_of_le (not_lt.mp hn_ta_gt1) with hlt1 | h1
                · exact absurd ⟨hpos, hlt1⟩ hn_ta_int
                · exact Or.inr h1
              · exact Or.inl h0.symm
            have htb_01 : t_b = 0 ∨ t_b = 1 := by
              rcases lt_or_eq_of_le (not_lt.mp hn_tb_neg) with hpos | h0
              · rcases lt_or_eq_of_le (not_lt.mp hn_tb_gt1) with hlt1 | h1
                · exact absurd ⟨hpos, hlt1⟩ hn_tb_int
                · exact Or.inr h1
              · exact Or.inl h0.symm
            have hBoth_V₁V₂ : q₁a ∈ V₁ ∩ V₂ ∧ q₁b ∈ V₁ ∩ V₂ := by
              rcases hta_01 with hta0 | hta1 <;> rcases htb_01 with htb0 | htb1
              · exfalso; apply hlam_ne; rw [← hdiff_t, hta0, htb0, sub_self]
              · have heq_a : q₂a = q₁a := by rw [hq₂a_line, hta0]; simp only [sub_zero, one_smul, zero_smul, add_zero]
                have heq_b : q₂b = q₁b := by rw [hq₂b_line, htb1]; simp only [sub_self, zero_smul, one_smul, zero_add]
                exact ⟨⟨hq₁a_V₁, heq_a ▸ hq₂a_V₂⟩, ⟨hq₁b_V₁, heq_b ▸ hq₂b_V₂⟩⟩
              · have heq_a : q₂a = q₁b := by rw [hq₂a_line, hta1]; simp only [sub_self, zero_smul, one_smul, zero_add]
                have heq_b : q₂b = q₁a := by rw [hq₂b_line, htb0]; simp only [sub_zero, one_smul, zero_smul, add_zero]
                exact ⟨⟨hq₁a_V₁, heq_b ▸ hq₂b_V₂⟩, ⟨hq₁b_V₁, heq_a ▸ hq₂a_V₂⟩⟩
              · exfalso; apply hlam_ne; rw [← hdiff_t, hta1, htb1, sub_self]
            rw [hy_seg₁]
            exact (convex_convexHull ℝ (V₁ ∩ V₂))
              (subset_convexHull ℝ _ hBoth_V₁V₂.1)
              (subset_convexHull ℝ _ hBoth_V₁V₂.2)
              (by linarith) hα₁0 (by ring)

    exact ⟨hC5, hC7, hC8, hC9, hC10, hC11⟩

  obtain ⟨hConj5, hConj7, hConj8, hConj9, hConj10, hConj11⟩ := hStep2

  
  have hStep3 :
      let K_all := starsTriList stars
      let W_mid := annSubShell V_out O_sub Φ_col
      (annDirEdges K_all).Nodup ∧
      (∀ s ∈ stars, ∀ j : Fin s.2.2.length,
        let q_a := s.2.2[j.val]'j.isLt
        let q_b := s.2.2[(j.val + 1) % s.2.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))
        let m := (1 / 2 : ℝ) • (q_a + q_b)
        ((19 / 64 < plTorusDist (Φ_col m) ∧ plTorusDist (Φ_col m) < 29 / 64) →
          (q_b, q_a) ∈ annDirEdges K_all) ∧
        ((q_b, q_a) ∈ annDirEdges K_all →
          ∃ ρ₀ > 0, Metric.ball m ρ₀ ⊆ W_mid)) := by
    let K_all := starsTriList stars
    let W_mid := annSubShell V_out O_sub Φ_col

    have hCross_double_right : ∀ a b d : R3,
        crossR3 a (crossR3 b d) = (inner ℝ a d) • b - (inner ℝ a b) • d := by
      intro a b d; ext i; fin_cases i
      · change (crossR3 a (crossR3 b d)) 0 = inner ℝ a d * b 0 - inner ℝ a b * d 0
        rw [hInner3 a d, hInner3 a b]; dsimp only [crossR3]; rw [hMk0, hMk1, hMk2]; ring
      · change (crossR3 a (crossR3 b d)) 1 = inner ℝ a d * b 1 - inner ℝ a b * d 1
        rw [hInner3 a d, hInner3 a b]; dsimp only [crossR3]; rw [hMk1, hMk0, hMk2]; ring
      · change (crossR3 a (crossR3 b d)) 2 = inner ℝ a d * b 2 - inner ℝ a b * d 2
        rw [hInner3 a d, hInner3 a b]; dsimp only [crossR3]; rw [hMk2, hMk0, hMk1]; ring
    have hCross_double_left : ∀ a b d : R3,
        crossR3 (crossR3 a b) d = (inner ℝ a d) • b - (inner ℝ b d) • a := by
      intro a b d; ext i; fin_cases i
      · change (crossR3 (crossR3 a b) d) 0 = inner ℝ a d * b 0 - inner ℝ b d * a 0
        rw [hInner3 a d, hInner3 b d]; dsimp only [crossR3]; rw [hMk0, hMk1, hMk2]; ring
      · change (crossR3 (crossR3 a b) d) 1 = inner ℝ a d * b 1 - inner ℝ b d * a 1
        rw [hInner3 a d, hInner3 b d]; dsimp only [crossR3]; rw [hMk1, hMk0, hMk2]; ring
      · change (crossR3 (crossR3 a b) d) 2 = inner ℝ a d * b 2 - inner ℝ b d * a 2
        rw [hInner3 a d, hInner3 b d]; dsimp only [crossR3]; rw [hMk2, hMk0, hMk1]; ring
    have hDet_eq_inner_cross : ∀ a b d : R3, det3Vec a b d = inner ℝ (crossR3 a b) d := by
      intro a b d; rw [hInner3]; dsimp only [det3Vec, crossR3]; rw [hMk0, hMk1, hMk2]; ring
    have hCramer : ∀ a b d x : R3,
        (det3Vec a b d) • x =
          (inner ℝ a x) • crossR3 b d + (inner ℝ b x) • crossR3 d a +
          (inner ℝ d x) • crossR3 a b := by
      intro a b d x; ext i; fin_cases i
      · change det3Vec a b d * x 0 =
          inner ℝ a x * (crossR3 b d) 0 + inner ℝ b x * (crossR3 d a) 0 + inner ℝ d x * (crossR3 a b) 0
        rw [hInner3 a x, hInner3 b x, hInner3 d x]; dsimp only [det3Vec, crossR3]
        rw [hMk0, hMk0, hMk0]; ring
      · change det3Vec a b d * x 1 =
          inner ℝ a x * (crossR3 b d) 1 + inner ℝ b x * (crossR3 d a) 1 + inner ℝ d x * (crossR3 a b) 1
        rw [hInner3 a x, hInner3 b x, hInner3 d x]; dsimp only [det3Vec, crossR3]
        rw [hMk1, hMk1, hMk1]; ring
      · change det3Vec a b d * x 2 =
          inner ℝ a x * (crossR3 b d) 2 + inner ℝ b x * (crossR3 d a) 2 + inner ℝ d x * (crossR3 a b) 2
        rw [hInner3 a x, hInner3 b x, hInner3 d x]; dsimp only [det3Vec, crossR3]
        rw [hMk2, hMk2, hMk2]; ring
    have hSolve3_eq : ∀ (p₁ p₂ p₃ : R3 × ℝ) (x : R3),
        det3Vec p₁.1 p₂.1 p₃.1 ≠ 0 →
        inner ℝ p₁.1 x = p₁.2 → inner ℝ p₂.1 x = p₂.2 → inner ℝ p₃.1 x = p₃.2 →
        x = pullbackSolve3 p₁ p₂ p₃ := by
      intro p₁ p₂ p₃ x hD h1 h2 h3
      have hcr := hCramer p₁.1 p₂.1 p₃.1 x
      rw [h1, h2, h3] at hcr
      calc x = (det3Vec p₁.1 p₂.1 p₃.1)⁻¹ • ((det3Vec p₁.1 p₂.1 p₃.1) • x) :=
            (inv_smul_smul₀ hD x).symm
        _ = pullbackSolve3 p₁ p₂ p₃ := by
            rw [hcr]; dsimp only [pullbackSolve3]
            ext i; (try simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inv_mul_eq_div]); ring
    have hParallel_of_cross_eq_zero : ∀ a b : R3,
        a ≠ 0 → crossR3 a b = 0 → b = (inner ℝ a b / inner ℝ a a) • a := by
      intro a b ha hcr
      have h0 : crossR3 a (crossR3 a b) = 0 := by
        rw [hcr]; ext i; fin_cases i
        · change (crossR3 a 0) 0 = 0; dsimp only [crossR3]; rw [hMk0]; (try simp only [PiLp.zero_apply]); ring
        · change (crossR3 a 0) 1 = 0; dsimp only [crossR3]; rw [hMk1]; (try simp only [PiLp.zero_apply]); ring
        · change (crossR3 a 0) 2 = 0; dsimp only [crossR3]; rw [hMk2]; (try simp only [PiLp.zero_apply]); ring
      rw [hCross_double_right a a b, sub_eq_zero] at h0
      have haa : inner ℝ a a ≠ 0 := inner_self_eq_zero.not.mpr ha
      calc b = (inner ℝ a a)⁻¹ • ((inner ℝ a a) • b) := (inv_smul_smul₀ haa b).symm
        _ = (inner ℝ a b / inner ℝ a a) • a := by rw [← h0, smul_smul, inv_mul_eq_div]
    have hWall_orth : ∀ a g : R3, inner ℝ a (crossR3 a (crossR3 g a)) = 0 := by
      intro a g; rw [hInner3]; dsimp only [crossR3]; rw [hMk0, hMk1, hMk2, hMk0, hMk1, hMk2]; ring
    have hWall_pos : ∀ a g : R3, crossR3 a g ≠ 0 → 0 < inner ℝ g (crossR3 a (crossR3 g a)) := by
      intro a g hne
      have hga_ne : crossR3 g a ≠ 0 := by
        intro h0; apply hne
        have hanti : crossR3 a g = -crossR3 g a := by
          ext i; fin_cases i
          · change (crossR3 a g) 0 = -(crossR3 g a) 0; dsimp [crossR3]; rw [hMk0, hMk0]; ring
          · change (crossR3 a g) 1 = -(crossR3 g a) 1; dsimp [crossR3]; rw [hMk1, hMk1]; ring
          · change (crossR3 a g) 2 = -(crossR3 g a) 2; dsimp [crossR3]; rw [hMk2, hMk2]; ring
        rw [hanti, h0, neg_zero]
      have hEq : inner ℝ g (crossR3 a (crossR3 g a)) = inner ℝ (crossR3 g a) (crossR3 g a) := by
        rw [hInner3, hInner3]; dsimp only [crossR3]; rw [hMk0, hMk1, hMk2, hMk0, hMk1, hMk2]; ring
      rw [hEq, real_inner_self_eq_norm_sq]
      exact sq_pos_of_pos (norm_pos_iff.mpr hga_ne)
    have hMidDet_id : ∀ (q_a q_b b u : R3) (s : ℝ),
        let m := (1 / 2 : ℝ) • (q_a + q_b)
        det3Vec (q_a - b) ((m + s • u) - b) (q_b - b) =
          s * inner ℝ (crossR3 (q_b - q_a) u) (b - m) := by
      intro q_a q_b b u s; dsimp only
      rw [hInner3]; dsimp only [det3Vec, crossR3]; rw [hMk0, hMk1, hMk2]
      change (q_a 0 - b 0) * (((1 / 2 * (q_a 1 + q_b 1) + s * u 1) - b 1) * (q_b 2 - b 2) -
          ((1 / 2 * (q_a 2 + q_b 2) + s * u 2) - b 2) * (q_b 1 - b 1)) -
        (q_a 1 - b 1) * (((1 / 2 * (q_a 0 + q_b 0) + s * u 0) - b 0) * (q_b 2 - b 2) -
          ((1 / 2 * (q_a 2 + q_b 2) + s * u 2) - b 2) * (q_b 0 - b 0)) +
        (q_a 2 - b 2) * (((1 / 2 * (q_a 0 + q_b 0) + s * u 0) - b 0) * (q_b 1 - b 1) -
          ((1 / 2 * (q_a 1 + q_b 1) + s * u 1) - b 1) * (q_b 0 - b 0)) =
        s * (((q_b 1 - q_a 1) * u 2 - (q_b 2 - q_a 2) * u 1) * (b 0 - 1 / 2 * (q_a 0 + q_b 0)) +
          ((q_b 2 - q_a 2) * u 0 - (q_b 0 - q_a 0) * u 2) * (b 1 - 1 / 2 * (q_a 1 + q_b 1)) +
          ((q_b 0 - q_a 0) * u 1 - (q_b 1 - q_a 1) * u 0) * (b 2 - 1 / 2 * (q_a 2 + q_b 2)))
      ring

    have hEdgeWallMaster : ∀ (s₁ : List Bool × R3 × List R3) (hs₁ : s₁ ∈ stars)
        (j₁ : Fin s₁.2.2.length),
        let q_a := s₁.2.2[j₁.val]'j₁.isLt
        let q_b := s₁.2.2[(j₁.val + 1) % s₁.2.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j₁.isLt))
        let m := (1 / 2 : ℝ) • (q_a + q_b)
        ∃ (σ_p : List Bool) (p₀_n : R3) (p₀_d ρ_s : ℝ),
          p₀_n ≠ 0 ∧ 0 < ρ_s ∧
          σ_p ≠ s₁.1 ∧ σ_p ∈ sigs_W ∧
          m ∈ polyCellSet (ch σ_p) ∧
          Metric.ball m ρ_s ⊆ polyCellSet (ch s₁.1) ∪ polyCellSet (ch σ_p) ∧
          (∀ x ∈ Metric.ball m ρ_s, p₀_d < inner ℝ p₀_n x → x ∈ interior (polyCellSet (ch σ_p))) ∧
          inner ℝ p₀_n m = p₀_d ∧
          (∀ σ' ∈ sigs_W, σ' ≠ s₁.1 → m ∈ polyCellSet (ch σ') → σ' = σ_p) ∧
          (∀ s₂ ∈ stars, s₂.1 = σ_p →
            (s₂.2.1, q_a, q_b) ∉ pullbackStarTris s₂.2.1 s₂.2.2 ∧
            (s₂.2.1, q_b, q_a) ∈ pullbackStarTris s₂.2.1 s₂.2.2) := by
      intro s₁ hs₁ j₁; dsimp only
      let σ₁ := s₁.1
      let b₁ := s₁.2.1
      let qs₁ := s₁.2.2
      let k₁ := qs₁.length
      let q_a := qs₁[j₁.val]'j₁.isLt
      let q_b := qs₁[(j₁.val + 1) % k₁]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j₁.isLt))
      let v_e := q_b - q_a
      let m := (1 / 2 : ℝ) • (q_a + q_b)
      obtain ⟨hσ₁_mid, hσ₁_W, hσ₁_len⟩ := hStars_len s₁ hs₁
      obtain ⟨_, A₁, hEq₁, _, hStar₁⟩ := hConj3 s₁ hs₁
      let g₁ := gradCoord1 A₁.linear
      let d₁ := c - (A₁ 0) 1
      have hqa_mem : q_a ∈ qs₁ := List.getElem_mem _
      have hqb_mem : q_b ∈ qs₁ := List.getElem_mem _
      have hqa_PH : q_a ∈ {y : R3 | y ∈ polyCellSet (ch σ₁) ∧ inner ℝ g₁ y = d₁} :=
        (hStar₁.2.2.2.2.1 q_a hqa_mem).1
      have hqb_PH : q_b ∈ {y : R3 | y ∈ polyCellSet (ch σ₁) ∧ inner ℝ g₁ y = d₁} :=
        (hStar₁.2.2.2.2.1 q_b hqb_mem).1
      have hm_seg : m ∈ segment ℝ q_a q_b :=
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by dsimp only [m]; rw [smul_add]⟩
      have hm_s₁ : m ∈ sliceSet σ₁ := by
        have hqa_s : q_a ∈ sliceSet σ₁ := by rw [← hPH_eq_slice σ₁ A₁ hEq₁]; exact hqa_PH
        have hqb_s : q_b ∈ sliceSet σ₁ := by rw [← hPH_eq_slice σ₁ A₁ hEq₁]; exact hqb_PH
        have hm_eq : m = (1 - (1 / 2 : ℝ)) • q_a + (1 / 2 : ℝ) • q_b := by
          dsimp only [m]; ext i; (try simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]); ring
        rw [hm_eq]
        exact (hConv_slice s₁ hs₁) hqa_s hqb_s (by norm_num) (by norm_num) (by ring)
      have hm_PH : m ∈ {y : R3 | y ∈ polyCellSet (ch σ₁) ∧ inner ℝ g₁ y = d₁} := by
        rw [hPH_eq_slice σ₁ A₁ hEq₁]; exact hm_s₁
      have hqa_ne_qb : q_a ≠ q_b := by
        intro hEq; have hk3 : 3 ≤ k₁ := hStar₁.1
        have hj_lt : j₁.val < k₁ := j₁.isLt
        have hidx := (List.Nodup.getElem_inj_iff hStar₁.2.1).mp hEq
        by_cases hlt : j₁.val + 1 < k₁
        · rw [Nat.mod_eq_of_lt hlt] at hidx; omega
        · have hj_last : j₁.val + 1 = k₁ := by omega
          rw [hj_last, Nat.mod_self] at hidx; omega
      have hve_nz : v_e ≠ 0 := sub_ne_zero.mpr hqa_ne_qb.symm
      have hm_openCube : m ∈ openCube3 R_box :=
        hV_sub_cube (((hW_iff σ₁).mp hσ₁_W).2.2 hm_s₁.1).1
      obtain ⟨p₀, hp₀_mem, hp₀_cr, hp₀_iff⟩ := hStar₁.2.2.2.2.2.2.2.1 j₁
      have hp₀_nz : p₀.1 ≠ 0 := (hCh_mem_allP σ₁ p₀ hp₀_mem).1
      have hp₀_qa : inner ℝ p₀.1 q_a = p₀.2 :=
        (hp₀_iff q_a hqa_PH).mpr (left_mem_segment ℝ q_a q_b)
      have hp₀_qb : inner ℝ p₀.1 q_b = p₀.2 :=
        (hp₀_iff q_b hqb_PH).mpr (right_mem_segment ℝ q_a q_b)
      have hp₀_m : inner ℝ p₀.1 m = p₀.2 := (hp₀_iff m hm_PH).mpr hm_seg
      have hp₀_ve : inner ℝ p₀.1 v_e = 0 := by
        dsimp only [v_e]; rw [inner_sub_right, hp₀_qb, hp₀_qa, sub_self]
      have hp₀_b₁ : inner ℝ p₀.1 b₁ < p₀.2 :=
        ((hPolyInt (ch σ₁) (fun r hr => (hCh_mem_allP σ₁ r hr).1)) ▸ hStar₁.2.2.1) p₀ hp₀_mem
      have hp₀_idx : ∃ i₀ : ℕ, ∃ hi₀ : i₀ < planes.length,
          inner ℝ (planes[i₀]'hi₀).1 m = (planes[i₀]'hi₀).2 ∧
          p₀ = (if σ₁[i₀]'(hσ₁_len ▸ hi₀) then planes[i₀]'hi₀
            else (-(planes[i₀]'hi₀).1, -(planes[i₀]'hi₀).2)) := by
        rcases List.mem_append.mp hp₀_mem with hcube | hzip
        · exfalso; linarith [(hCube_props p₀ hcube).2 m hm_openCube]
        · rcases List.mem_iff_getElem.mp hzip with ⟨i₀, hi₀, hEq_p0⟩
          rw [List.length_zipWith, hσ₁_len, Nat.min_self] at hi₀
          rw [List.getElem_zipWith] at hEq_p0
          refine ⟨i₀, hi₀, ?_, hEq_p0.symm⟩
          cases hb0 : s₁.1[i₀]'(hσ₁_len ▸ hi₀)
          · simp only [hb0, Bool.false_eq_true, ↓reduceIte] at hEq_p0
            rw [← hEq_p0, inner_neg_left] at hp₀_m; linarith
          · simp only [hb0, ↓reduceIte] at hEq_p0
            rw [← hEq_p0] at hp₀_m; exact hp₀_m

      have hActive_parallel : ∀ (i : ℕ) (hi : i < planes.length),
          let p := planes[i]'hi
          inner ℝ p.1 m = p.2 →
          let q_1i := if σ₁[i]'(hσ₁_len ▸ hi) then p else (-p.1, -p.2)
          let q_pi := if !(σ₁[i]'(hσ₁_len ▸ hi)) then p else (-p.1, -p.2)
          ∃ κ : ℝ, 0 < κ ∧
            (∀ x : R3, inner ℝ q_1i.1 x - q_1i.2 = κ * (inner ℝ p₀.1 x - p₀.2)) ∧
            (∀ x : R3, inner ℝ q_pi.1 x - q_pi.2 = -κ * (inner ℝ p₀.1 x - p₀.2)) := by
        intro i hi p hm_p q_1i q_pi
        have hp_mem : p ∈ planes := List.getElem_mem hi
        have hp_nz : p.1 ≠ 0 := hPlanes_nz p hp_mem
        let z₁ := List.zipWith (fun q (b : Bool) => if b then q else (-q.1, -q.2)) planes σ₁
        have hiz₁ : i < z₁.length := by rw [List.length_zipWith, hσ₁_len, Nat.min_self]; exact hi
        have hq1_mem : q_1i ∈ ch σ₁ := by
          have hmem := List.mem_append_right (pullbackCubePlanes R_box) (List.getElem_mem hiz₁)
          rwa [List.getElem_zipWith] at hmem
        have havg_p : inner ℝ p.1 m = (1 / 2) * (inner ℝ p.1 q_a + inner ℝ p.1 q_b) := by
          dsimp only [m]; rw [inner_smul_right, inner_add_right]
        have hp_qa_qb : inner ℝ p.1 q_a = p.2 ∧ inner ℝ p.1 q_b = p.2 := by
          have hqa_le := hqa_PH.1 q_1i hq1_mem; have hqb_le := hqb_PH.1 q_1i hq1_mem
          dsimp only [q_1i] at hqa_le hqb_le
          cases hb : σ₁[i]'(hσ₁_len ▸ hi)
          · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hqa_le hqb_le
            rw [inner_neg_left] at hqa_le hqb_le; exact ⟨by linarith, by linarith⟩
          · simp only [hb, ↓reduceIte] at hqa_le hqb_le
            exact ⟨by linarith, by linarith⟩
        have hp_ve : inner ℝ p.1 v_e = 0 := by
          dsimp only [v_e]; rw [inner_sub_right, hp_qa_qb.2, hp_qa_qb.1, sub_self]
        have hcr_zero : crossR3 p₀.1 p.1 = 0 := by
          by_contra hcr_nz
          let w_cr := crossR3 p₀.1 p.1
          have hw_ve : crossR3 w_cr v_e = 0 := by
            dsimp only [w_cr]; rw [hCross_double_left, hp₀_ve, hp_ve, zero_smul, zero_smul, sub_self]
          have hve_par : v_e = (inner ℝ w_cr v_e / inner ℝ w_cr w_cr) • w_cr :=
            hParallel_of_cross_eq_zero w_cr v_e hcr_nz hw_ve
          obtain ⟨_, _, r₁, hr₁_mem, r₂, hr₂_mem, hDet_r, hr₁_qa, hr₂_qa⟩ :=
            hStar₁.2.2.2.2.1 q_a hqa_mem
          have hg₁_ve : inner ℝ g₁ v_e = 0 := by
            dsimp only [v_e]; rw [inner_sub_right, hqb_PH.2, hqa_PH.2, sub_self]
          have hEx_r : ∃ r_s ∈ ch σ₁, inner ℝ r_s.1 q_a = r_s.2 ∧ inner ℝ r_s.1 v_e ≠ 0 := by
            by_contra hall_r; push_neg at hall_r
            have hr1_0 := hall_r r₁ hr₁_mem hr₁_qa
            have hr2_0 := hall_r r₂ hr₂_mem hr₂_qa
            have hcr_v := hCramer r₁.1 r₂.1 g₁ v_e
            rw [hr1_0, hr2_0, hg₁_ve, zero_smul, zero_smul, zero_smul, add_zero, add_zero] at hcr_v
            exact smul_ne_zero hDet_r hve_nz hcr_v
          rcases hEx_r with ⟨r_s, hrs_mem, hrs_qa, hrs_ve⟩
          have hDet_ppr : det3Vec p₀.1 p.1 r_s.1 ≠ 0 := by
            rw [hDet_eq_inner_cross]; intro h0; apply hrs_ve
            have h0' : inner ℝ r_s.1 w_cr = 0 := by
              rw [hInner3]; dsimp only [w_cr]; rw [hInner3] at h0; linarith
            rw [hve_par, inner_smul_right, h0', mul_zero]
          have hqa_solve : q_a = pullbackSolve3 p₀ p r_s :=
            hSolve3_eq p₀ p r_s q_a hDet_ppr hp₀_qa hp_qa_qb.1 hrs_qa
          have hqa_verts : q_a ∈ pullbackArrVerts R_box planes := by
            rw [hqa_solve]
            exact hSolve3_mem_verts p₀ p r_s
              (hCh_mem_allP σ₁ p₀ hp₀_mem).2
              ⟨p, List.mem_append_right _ hp_mem, Or.inl rfl⟩
              (hCh_mem_allP σ₁ r_s hrs_mem).2 hDet_ppr
          have hqa_c : (Φ_col q_a) 1 = c := by
            have hqa_s : q_a ∈ sliceSet σ₁ := by rw [← hPH_eq_slice σ₁ A₁ hEq₁]; exact hqa_PH
            exact hqa_s.2
          exact hc_gen q_a hqa_verts hqa_c
        let μ : ℝ := inner ℝ p₀.1 p.1 / inner ℝ p₀.1 p₀.1
        have hp_eq_μ : p.1 = μ • p₀.1 := hParallel_of_cross_eq_zero p₀.1 p.1 hp₀_nz hcr_zero
        have hp2_eq : p.2 = μ * p₀.2 := by
          rw [← hm_p, hp_eq_μ, inner_smul_left, starRingEnd_apply, star_trivial, hp₀_m]
        have hp_eval : ∀ x : R3, inner ℝ p.1 x - p.2 = μ * (inner ℝ p₀.1 x - p₀.2) := by
          intro x; rw [hp_eq_μ, hp2_eq, inner_smul_left, starRingEnd_apply, star_trivial]; ring
        have hqb1_lt : inner ℝ q_1i.1 b₁ < q_1i.2 :=
          ((hPolyInt (ch σ₁) (fun r hr => (hCh_mem_allP σ₁ r hr).1)) ▸ hStar₁.2.2.1) q_1i hq1_mem
        cases hb : σ₁[i]'(hσ₁_len ▸ hi)
        · dsimp only [q_1i, q_pi]
          (try simp only [hb, Bool.not_false, Bool.false_eq_true, ↓reduceIte])
          dsimp only [q_1i] at hqb1_lt
          (try simp only [hb, Bool.false_eq_true, ↓reduceIte] at hqb1_lt)
          rw [inner_neg_left] at hqb1_lt
          have hpb1_pos : 0 < inner ℝ p.1 b₁ - p.2 := by linarith
          rw [hp_eval b₁] at hpb1_pos
          refine ⟨-μ, by nlinarith, fun x => by rw [inner_neg_left]; linarith [hp_eval x],
            fun x => by linarith [hp_eval x]⟩
        · dsimp only [q_1i, q_pi]
          (try simp only [hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte])
          dsimp only [q_1i] at hqb1_lt
          (try simp only [hb, ↓reduceIte] at hqb1_lt)
          have hpb1_neg : inner ℝ p.1 b₁ - p.2 < 0 := by linarith
          rw [hp_eval b₁] at hpb1_neg
          refine ⟨μ, by nlinarith, hp_eval, fun x => by rw [inner_neg_left]; linarith [hp_eval x]⟩

      let σ_p : List Bool :=
        List.zipWith (fun p (b : Bool) =>
          if @decide (inner ℝ p.1 m = p.2) (Classical.propDecidable _) then !b else b) planes σ₁
      have hσp_len : σ_p.length = planes.length := by
        dsimp only [σ_p]; rw [List.length_zipWith, hσ₁_len, Nat.min_self]
      have hσp_ne : σ_p ≠ σ₁ := by
        rcases hp₀_idx with ⟨i₀, hi₀, hm_i₀, _⟩
        intro hEq
        have hget' : σ_p[i₀]'(hσp_len ▸ hi₀) = σ₁[i₀]'(hσ₁_len ▸ hi₀) := by simp [hEq]
        dsimp only [σ_p] at hget'
        rw [List.getElem_zipWith, if_pos (decide_eq_true hm_i₀)] at hget'
        cases σ₁[i₀]'(hσ₁_len ▸ hi₀) <;> simp at hget'

      have hm_in_σp : m ∈ polyCellSet (ch σ_p) := by
        intro q hq
        rcases List.mem_append.mp hq with hcube | hzip
        · exact le_of_lt ((hCube_props q hcube).2 m hm_openCube)
        · rcases List.mem_iff_getElem.mp hzip with ⟨i, hi, rfl⟩
          rw [List.length_zipWith, hσp_len, Nat.min_self] at hi
          rw [List.getElem_zipWith]
          have hσp_i : σ_p[i]'(hσp_len ▸ hi) =
              (if @decide (inner ℝ (planes[i]'hi).1 m = (planes[i]'hi).2)
                (Classical.propDecidable _) then !(σ₁[i]'(hσ₁_len ▸ hi))
               else σ₁[i]'(hσ₁_len ▸ hi)) := List.getElem_zipWith
          rw [hσp_i]
          by_cases hact : inner ℝ (planes[i]'hi).1 m = (planes[i]'hi).2
          · rw [if_pos (decide_eq_true hact)]
            obtain ⟨κ, _, _, hq_pi⟩ := hActive_parallel i hi hact
            have hqm := hq_pi m
            rw [hp₀_m, sub_self, mul_zero] at hqm
            linarith
          · have hnd : ¬ (@decide (inner ℝ (planes[i]'hi).1 m = (planes[i]'hi).2)
                (Classical.propDecidable _) = true) := fun hd => hact (of_decide_eq_true hd)
            rw [if_neg hnd]
            let z₁ := List.zipWith (fun p (b : Bool) => if b then p else (-p.1, -p.2)) planes σ₁
            have hiz₁ : i < z₁.length := by rw [List.length_zipWith, hσ₁_len, Nat.min_self]; exact hi
            have hle := hm_s₁.1 (z₁[i]'hiz₁) (List.mem_append_right _ (List.getElem_mem hiz₁))
            rwa [List.getElem_zipWith] at hle

      have hInactBall : ∀ L : List (R3 × ℝ), ∃ ρ_L > 0,
          ∀ p ∈ L, inner ℝ p.1 m ≠ p.2 → ∀ x ∈ Metric.ball m ρ_L,
            (inner ℝ p.1 m < p.2 → inner ℝ p.1 x < p.2) ∧
            (p.2 < inner ℝ p.1 m → p.2 < inner ℝ p.1 x) := by
        intro L
        induction L with
        | nil => exact ⟨1, by norm_num, fun p hp => False.elim (List.not_mem_nil hp)⟩
        | cons p rest ih =>
          obtain ⟨ρ_r, hρ_r, hRest⟩ := ih
          by_cases hact : inner ℝ p.1 m = p.2
          · refine ⟨ρ_r, hρ_r, fun q hq hnq x hx => ?_⟩
            rcases List.mem_cons.mp hq with hq_eq | hq_rest
            · rw [hq_eq] at hnq; exact absurd hact hnq
            · exact hRest q hq_rest hnq x hx
          · let gap : ℝ := |inner ℝ p.1 m - p.2|
            have hgap : 0 < gap := abs_pos.mpr (sub_ne_zero.mpr hact)
            let M : ℝ := ‖p.1‖ + 1
            have hM : 0 < M := by positivity
            let ρ : ℝ := min ρ_r (gap / M)
            refine ⟨ρ, lt_min hρ_r (div_pos hgap hM), fun q hq hnq x hx => ?_⟩
            rcases List.mem_cons.mp hq with hq_eq | hq_rest
            · rw [hq_eq]
              have hdist : ‖x - m‖ < gap / M := by
                rw [← dist_eq_norm]
                exact lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_right _ _)
              have hdiff_lt : |inner ℝ p.1 x - inner ℝ p.1 m| < gap := by
                calc |inner ℝ p.1 x - inner ℝ p.1 m|
                    = |inner ℝ p.1 (x - m)| := by rw [← inner_sub_right]
                  _ ≤ ‖p.1‖ * ‖x - m‖ := abs_real_inner_le_norm p.1 (x - m)
                  _ ≤ M * ‖x - m‖ :=
                      mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (norm_nonneg _)
                  _ < M * (gap / M) := mul_lt_mul_of_pos_left hdist hM
                  _ = gap := mul_div_cancel₀ gap (ne_of_gt hM)
              rcases abs_lt.mp hdiff_lt with ⟨hlo, hhi⟩
              refine ⟨fun hm_lt => ?_, fun hm_gt => ?_⟩
              · have hg_eq : gap = p.2 - inner ℝ p.1 m := by
                  dsimp [gap]; rw [abs_of_neg (by linarith)]; ring
                linarith
              · have hg_eq : gap = inner ℝ p.1 m - p.2 := by
                  dsimp [gap]; exact abs_of_pos (by linarith)
                linarith
            · exact hRest q hq_rest hnq x
                (Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_left _ _)))

      obtain ⟨ρ_pl, hρ_pl, hPl_clear⟩ := hInactBall planes
      let ρ_cube : ℝ := min (R_box - |m 0|) (min (R_box - |m 1|) (R_box - |m 2|))
      have hρ_cube : 0 < ρ_cube :=
        lt_min (sub_pos.mpr (hm_openCube 0))
          (lt_min (sub_pos.mpr (hm_openCube 1)) (sub_pos.mpr (hm_openCube 2)))
      let ρ_s : ℝ := min ρ_cube ρ_pl
      have hρ_s : 0 < ρ_s := lt_min hρ_cube hρ_pl

      have hBall_openCube : ∀ x ∈ Metric.ball m ρ_s, x ∈ openCube3 R_box := by
        intro x hx k
        have hdist : ‖x - m‖ < ρ_cube := by
          rw [← dist_eq_norm]
          exact lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_left _ _)
        have hcoord : |x k - m k| ≤ ‖x - m‖ := by
          simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - m) k
        have htri : |x k| ≤ |m k| + |x k - m k| := by
          calc |x k| = |m k + (x k - m k)| := by ring_nf
            _ ≤ |m k| + |x k - m k| := abs_add_le _ _
        have hle : ρ_cube ≤ R_box - |m k| := by
          fin_cases k
          · exact min_le_left _ _
          · exact le_trans (min_le_right _ _) (min_le_left _ _)
          · exact le_trans (min_le_right _ _) (min_le_right _ _)
        change |x k| < R_box
        linarith

      have hBall_σ₁ : ∀ x ∈ Metric.ball m ρ_s,
          inner ℝ p₀.1 x ≤ p₀.2 → x ∈ polyCellSet (ch σ₁) := by
        intro x hx hle q hq
        rcases List.mem_append.mp hq with hcube | hzip
        · exact le_of_lt ((hCube_props q hcube).2 x (hBall_openCube x hx))
        · rcases List.mem_iff_getElem.mp hzip with ⟨i, hi, rfl⟩
          rw [List.length_zipWith, hσ₁_len, Nat.min_self] at hi
          rw [List.getElem_zipWith]
          by_cases hact : inner ℝ (planes[i]'hi).1 m = (planes[i]'hi).2
          · obtain ⟨κ, hκ, hq_1i, _⟩ := hActive_parallel i hi hact
            have hprod : κ * (inner ℝ p₀.1 x - p₀.2) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (le_of_lt hκ) (by linarith)
            linarith [hq_1i x]
          · have hx_pl : x ∈ Metric.ball m ρ_pl :=
              Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_right _ _))
            have hcl := hPl_clear (planes[i]'hi) (List.getElem_mem hi) hact x hx_pl
            let z₁ := List.zipWith (fun p (b : Bool) => if b then p else (-p.1, -p.2)) planes σ₁
            have hiz₁ : i < z₁.length := by rw [List.length_zipWith, hσ₁_len, Nat.min_self]; exact hi
            have hm_le := hm_s₁.1 (z₁[i]'hiz₁) (List.mem_append_right _ (List.getElem_mem hiz₁))
            rw [List.getElem_zipWith] at hm_le
            cases hb : σ₁[i]'(hσ₁_len ▸ hi)
            · simp only [Bool.false_eq_true, ↓reduceIte]
              simp only [hb, Bool.false_eq_true, ↓reduceIte] at hm_le
              rw [inner_neg_left] at hm_le ⊢
              have hm_gt : (planes[i]'hi).2 < inner ℝ (planes[i]'hi).1 m :=
                lt_of_le_of_ne (by linarith) (Ne.symm hact)
              linarith [hcl.2 hm_gt]
            · simp only [↓reduceIte]
              simp only [hb, ↓reduceIte] at hm_le
              exact le_of_lt (hcl.1 (lt_of_le_of_ne hm_le hact))

      have hBall_σp_strict : ∀ x ∈ Metric.ball m ρ_s,
          (p₀.2 ≤ inner ℝ p₀.1 x → x ∈ polyCellSet (ch σ_p)) ∧
          (p₀.2 < inner ℝ p₀.1 x → x ∈ interior (polyCellSet (ch σ_p))) := by
        intro x hx
        have hCore : ∀ q ∈ ch σ_p,
            (p₀.2 ≤ inner ℝ p₀.1 x → inner ℝ q.1 x ≤ q.2) ∧
            (p₀.2 < inner ℝ p₀.1 x → inner ℝ q.1 x < q.2) := by
          intro q hq
          rcases List.mem_append.mp hq with hcube | hzip
          · have hlt := (hCube_props q hcube).2 x (hBall_openCube x hx)
            exact ⟨fun _ => le_of_lt hlt, fun _ => hlt⟩
          · rcases List.mem_iff_getElem.mp hzip with ⟨i, hi, rfl⟩
            rw [List.length_zipWith, hσp_len, Nat.min_self] at hi
            rw [List.getElem_zipWith]
            have hσp_i : σ_p[i]'(hσp_len ▸ hi) =
                (if @decide (inner ℝ (planes[i]'hi).1 m = (planes[i]'hi).2)
                  (Classical.propDecidable _) then !(σ₁[i]'(hσ₁_len ▸ hi))
                 else σ₁[i]'(hσ₁_len ▸ hi)) := List.getElem_zipWith
            rw [hσp_i]
            by_cases hact : inner ℝ (planes[i]'hi).1 m = (planes[i]'hi).2
            · rw [if_pos (decide_eq_true hact)]
              obtain ⟨κ, hκ, _, hq_pi⟩ := hActive_parallel i hi hact
              refine ⟨fun hge => ?_, fun hgt => ?_⟩
              · have hprod : -κ * (inner ℝ p₀.1 x - p₀.2) ≤ 0 := by nlinarith
                linarith [hq_pi x]
              · have hprod : -κ * (inner ℝ p₀.1 x - p₀.2) < 0 := by nlinarith
                linarith [hq_pi x]
            · have hnd : ¬ (@decide (inner ℝ (planes[i]'hi).1 m = (planes[i]'hi).2)
                  (Classical.propDecidable _) = true) := fun hd => hact (of_decide_eq_true hd)
              rw [if_neg hnd]
              have hx_pl : x ∈ Metric.ball m ρ_pl :=
                Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_right _ _))
              have hcl := hPl_clear (planes[i]'hi) (List.getElem_mem hi) hact x hx_pl
              let z₁ := List.zipWith (fun p (b : Bool) => if b then p else (-p.1, -p.2)) planes σ₁
              have hiz₁ : i < z₁.length := by rw [List.length_zipWith, hσ₁_len, Nat.min_self]; exact hi
              have hm_le := hm_s₁.1 (z₁[i]'hiz₁) (List.mem_append_right _ (List.getElem_mem hiz₁))
              rw [List.getElem_zipWith] at hm_le
              have hstrict : inner ℝ
                  (if σ₁[i]'(hσ₁_len ▸ hi) then planes[i]'hi
                   else (-(planes[i]'hi).1, -(planes[i]'hi).2)).1 x <
                  (if σ₁[i]'(hσ₁_len ▸ hi) then planes[i]'hi
                   else (-(planes[i]'hi).1, -(planes[i]'hi).2)).2 := by
                cases hb : σ₁[i]'(hσ₁_len ▸ hi)
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  simp only [hb, Bool.false_eq_true, ↓reduceIte] at hm_le
                  rw [inner_neg_left] at hm_le ⊢
                  have hm_gt : (planes[i]'hi).2 < inner ℝ (planes[i]'hi).1 m :=
                    lt_of_le_of_ne (by linarith) (Ne.symm hact)
                  linarith [hcl.2 hm_gt]
                · simp only [↓reduceIte]
                  simp only [hb, ↓reduceIte] at hm_le
                  exact hcl.1 (lt_of_le_of_ne hm_le hact)
              exact ⟨fun _ => le_of_lt hstrict, fun _ => hstrict⟩
        refine ⟨fun hge q hq => (hCore q hq).1 hge, fun hgt => ?_⟩
        rw [hPolyInt (ch σ_p) (fun r hr => (hCh_mem_allP σ_p r hr).1)]
        exact fun q hq => (hCore q hq).2 hgt

      have hBall_union : Metric.ball m ρ_s ⊆ polyCellSet (ch σ₁) ∪ polyCellSet (ch σ_p) := by
        intro x hx
        rcases le_total (inner ℝ p₀.1 x) p₀.2 with hle | hge
        · exact Or.inl (hBall_σ₁ x hx hle)
        · exact Or.inr ((hBall_σp_strict x hx).1 hge)

      have hm_Wmid : m ∈ W_mid := by
        dsimp only [W_mid]; rw [hWmid_eq]; exact ⟨σ₁, hσ₁_mid, hm_s₁.1⟩
      obtain ⟨ρ_arr, hρ_arr, hBall_arr⟩ := hWmid_ball m hm_Wmid
      have hnrm_p₀ : 0 < ‖p₀.1‖ := norm_pos_iff.mpr hp₀_nz
      have hqq_p₀ : 0 < inner ℝ p₀.1 p₀.1 := by
        rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos hnrm_p₀
      let δ_arr : ℝ := min ρ_s ρ_arr / (2 * ‖p₀.1‖)
      have hδ_arr_pos : 0 < δ_arr := div_pos (lt_min hρ_s hρ_arr) (by linarith)
      let x_arr : R3 := m + δ_arr • p₀.1
      have hdist_xarr : dist x_arr m = min ρ_s ρ_arr / 2 := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (le_of_lt hδ_arr_pos)]
        dsimp only [δ_arr]; field_simp [ne_of_gt hnrm_p₀]
      have hxarr_s : x_arr ∈ Metric.ball m ρ_s := by
        rw [Metric.mem_ball, hdist_xarr]; linarith [min_le_left ρ_s ρ_arr, lt_min hρ_s hρ_arr]
      have hxarr_a : x_arr ∈ Metric.ball m ρ_arr := by
        rw [Metric.mem_ball, hdist_xarr]; linarith [min_le_right ρ_s ρ_arr, lt_min hρ_s hρ_arr]
      have hxarr_gt : p₀.2 < inner ℝ p₀.1 x_arr := by
        dsimp only [x_arr]; rw [inner_add_right, hp₀_m, inner_smul_right]; nlinarith
      have hxarr_int : x_arr ∈ interior (polyCellSet (ch σ_p)) :=
        (hBall_σp_strict x_arr hxarr_s).2 hxarr_gt
      rcases hBall_arr hxarr_a with ⟨σ', hσ'_W, hxarr_σ'⟩
      have hσp_eq_σ' : σ_p = σ' := by
        by_contra hne_p
        exact Set.disjoint_left.mp
          (hCh_sep σ_p σ' hσp_len ((hW_iff σ').mp hσ'_W).1 hne_p) hxarr_int hxarr_σ'
      have hσp_W : σ_p ∈ sigs_W := hσp_eq_σ' ▸ hσ'_W

      have hUniq_σp : ∀ σ' ∈ sigs_W, σ' ≠ σ₁ → m ∈ polyCellSet (ch σ') → σ' = σ_p := by
        intro σ' hσ'_W hne' hm_σ'
        obtain ⟨hσ'_len, ⟨z', hz'_int⟩, _⟩ := (hW_iff σ').mp hσ'_W
        rw [hPolyInt (ch σ') (fun r hr => (hCh_mem_allP σ' r hr).1)] at hz'_int
        have hInact_eq : ∀ (i : ℕ) (hi : i < planes.length),
            inner ℝ (planes[i]'hi).1 m ≠ (planes[i]'hi).2 →
            σ'[i]'(hσ'_len ▸ hi) = σ₁[i]'(hσ₁_len ▸ hi) := by
          intro i hi hnq
          let zw₁ := List.zipWith (fun p (b : Bool) => if b then p else (-p.1, -p.2)) planes σ₁
          let zw' := List.zipWith (fun p (b : Bool) => if b then p else (-p.1, -p.2)) planes σ'
          have hiz₁ : i < zw₁.length := by rw [List.length_zipWith, hσ₁_len, Nat.min_self]; exact hi
          have hiz' : i < zw'.length := by rw [List.length_zipWith, hσ'_len, Nat.min_self]; exact hi
          have hm₁ := hm_s₁.1 (zw₁[i]'hiz₁) (List.mem_append_right _ (List.getElem_mem hiz₁))
          have hm' := hm_σ' (zw'[i]'hiz') (List.mem_append_right _ (List.getElem_mem hiz'))
          rw [List.getElem_zipWith] at hm₁ hm'
          cases hb' : σ'[i]'(hσ'_len ▸ hi) <;> cases hb₁ : σ₁[i]'(hσ₁_len ▸ hi)
          · rfl
          · exfalso
            simp only [hb', Bool.false_eq_true, ↓reduceIte] at hm'
            simp only [hb₁, ↓reduceIte] at hm₁
            rw [inner_neg_left] at hm'
            exact hnq (le_antisymm hm₁ (by linarith))
          · exfalso
            simp only [hb', ↓reduceIte] at hm'
            simp only [hb₁, Bool.false_eq_true, ↓reduceIte] at hm₁
            rw [inner_neg_left] at hm₁
            exact hnq (le_antisymm hm' (by linarith))
          · rfl
        have hEx_act_flip : ∃ i : ℕ, ∃ hi : i < planes.length,
            inner ℝ (planes[i]'hi).1 m = (planes[i]'hi).2 ∧
            σ'[i]'(hσ'_len ▸ hi) = !(σ₁[i]'(hσ₁_len ▸ hi)) := by
          by_contra hno; push_neg at hno; apply hne'
          refine List.ext_getElem (hσ'_len.trans hσ₁_len.symm) fun i hi' hi₁ => ?_
          have hi : i < planes.length := hσ'_len ▸ hi'
          by_cases hact : inner ℝ (planes[i]'hi).1 m = (planes[i]'hi).2
          · have hneq := hno i hi hact
            have h1 : σ'[i]'hi' = σ'[i]'(hσ'_len ▸ hi) := rfl
            have h2 : σ₁[i]'hi₁ = σ₁[i]'(hσ₁_len ▸ hi) := rfl
            rw [h1, h2]
            cases hb' : σ'[i]'(hσ'_len ▸ hi) <;> cases hb1 : σ₁[i]'(hσ₁_len ▸ hi)
            · rfl
            · rw [hb', hb1] at hneq; exact absurd rfl hneq
            · rw [hb', hb1] at hneq; exact absurd rfl hneq
            · rfl
          · exact hInact_eq i hi hact
        rcases hEx_act_flip with ⟨i_f, hi_f, hact_f, hflip_f⟩
        have hz'_gt : p₀.2 < inner ℝ p₀.1 z' := by
          obtain ⟨κ, hκ, _, hq_pi⟩ := hActive_parallel i_f hi_f hact_f
          let zw' := List.zipWith (fun p (b : Bool) => if b then p else (-p.1, -p.2)) planes σ'
          have hiz' : i_f < zw'.length := by
            rw [List.length_zipWith, hσ'_len, Nat.min_self]; exact hi_f
          have hlt := hz'_int (zw'[i_f]'hiz') (List.mem_append_right _ (List.getElem_mem hiz'))
          rw [List.getElem_zipWith, hflip_f] at hlt
          have hneg_prod : -κ * (inner ℝ p₀.1 z' - p₀.2) < 0 := by linarith [hq_pi z']
          nlinarith
        refine List.ext_getElem (hσ'_len.trans hσp_len.symm) fun i hi' hip => ?_
        have hi : i < planes.length := hσ'_len ▸ hi'
        have hσp_i : σ_p[i]'hip =
            (if @decide (inner ℝ (planes[i]'hi).1 m = (planes[i]'hi).2)
              (Classical.propDecidable _) then !(σ₁[i]'(hσ₁_len ▸ hi))
             else σ₁[i]'(hσ₁_len ▸ hi)) := List.getElem_zipWith
        rw [hσp_i]
        by_cases hact : inner ℝ (planes[i]'hi).1 m = (planes[i]'hi).2
        · rw [if_pos (decide_eq_true hact)]
          by_contra hne_b
          have heq_b : σ'[i]'hi' = σ₁[i]'(hσ₁_len ▸ hi) := by
            cases hb' : σ'[i]'hi' <;> cases hb1 : σ₁[i]'(hσ₁_len ▸ hi)
            · rfl
            · rw [hb', hb1] at hne_b; exact absurd rfl hne_b
            · rw [hb', hb1] at hne_b; exact absurd rfl hne_b
            · rfl
          obtain ⟨κ, hκ, hq_1i, _⟩ := hActive_parallel i hi hact
          let zw' := List.zipWith (fun p (b : Bool) => if b then p else (-p.1, -p.2)) planes σ'
          have hiz' : i < zw'.length := by rw [List.length_zipWith, hσ'_len, Nat.min_self]; exact hi
          have hlt := hz'_int (zw'[i]'hiz') (List.mem_append_right _ (List.getElem_mem hiz'))
          rw [List.getElem_zipWith, heq_b] at hlt
          have hneg_prod : κ * (inner ℝ p₀.1 z' - p₀.2) < 0 := by linarith [hq_1i z']
          nlinarith
        · have hnd : ¬ (@decide (inner ℝ (planes[i]'hi).1 m = (planes[i]'hi).2)
              (Classical.propDecidable _) = true) := fun hd => hact (of_decide_eq_true hd)
          rw [if_neg hnd]
          exact hInact_eq i hi hact

      have hOpp_ori : ∀ s₂ ∈ stars, s₂.1 = σ_p →
          (s₂.2.1, q_a, q_b) ∉ pullbackStarTris s₂.2.1 s₂.2.2 ∧
          (s₂.2.1, q_b, q_a) ∈ pullbackStarTris s₂.2.1 s₂.2.2 := by
        intro s₂ hs₂ hs₂_1
        let b₂ := s₂.2.1
        obtain ⟨_, A₂, hEq₂, _, hStar₂⟩ := hConj3 s₂ hs₂
        let g₂ := gradCoord1 A₂.linear
        let d₂ := c - (A₂ 0) 1
        have hb₂_gt : p₀.2 < inner ℝ p₀.1 b₂ := by
          rcases hp₀_idx with ⟨i₀, hi₀, hm_i₀, hp₀_eq⟩
          let zw_p := List.zipWith (fun p (b : Bool) => if b then p else (-p.1, -p.2)) planes σ_p
          have hiz_p : i₀ < zw_p.length := by
            rw [List.length_zipWith, hσp_len, Nat.min_self]; exact hi₀
          have hb₂_int : b₂ ∈ interior (polyCellSet (ch σ_p)) := hs₂_1 ▸ hStar₂.2.2.1
          rw [hPolyInt (ch σ_p) (fun r hr => (hCh_mem_allP σ_p r hr).1)] at hb₂_int
          have hlt := hb₂_int (zw_p[i₀]'hiz_p) (List.mem_append_right _ (List.getElem_mem hiz_p))
          rw [List.getElem_zipWith] at hlt
          have hσp_i₀ : σ_p[i₀]'(hσp_len ▸ hi₀) = !(σ₁[i₀]'(hσ₁_len ▸ hi₀)) := by
            have h : σ_p[i₀]'(hσp_len ▸ hi₀) =
                (if @decide (inner ℝ (planes[i₀]'hi₀).1 m = (planes[i₀]'hi₀).2)
                  (Classical.propDecidable _) then !(σ₁[i₀]'(hσ₁_len ▸ hi₀))
                 else σ₁[i₀]'(hσ₁_len ▸ hi₀)) := List.getElem_zipWith
            rwa [if_pos (decide_eq_true hm_i₀)] at h
          rw [hσp_i₀] at hlt
          cases hb0 : σ₁[i₀]'(hσ₁_len ▸ hi₀)
          · simp only [hb0, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hp₀_eq hlt
            rw [hp₀_eq, inner_neg_left]; linarith
          · simp only [hb0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp₀_eq hlt
            rw [hp₀_eq]; rw [inner_neg_left] at hlt; linarith
        have hNotSame : (b₂, q_a, q_b) ∉ pullbackStarTris b₂ s₂.2.2 := by
          intro hBad
          let u_wall : R3 := crossR3 p₀.1 (crossR3 g₁ p₀.1)
          have hu_orth : inner ℝ p₀.1 u_wall = 0 := hWall_orth p₀.1 g₁
          have hu_g1_pos : 0 < inner ℝ g₁ u_wall := hWall_pos p₀.1 g₁ hp₀_cr
          have hu_nz : u_wall ≠ 0 := by
            intro h0; rw [h0, inner_zero_right] at hu_g1_pos; exact lt_irrefl 0 hu_g1_pos
          have hnrm_u : 0 < ‖u_wall‖ := norm_pos_iff.mpr hu_nz
          let s : ℝ := ρ_s / (2 * ‖u_wall‖)
          have hs_pos : 0 < s := div_pos hρ_s (by linarith)
          let w_pos : R3 := m + s • u_wall
          have hw_ball : w_pos ∈ Metric.ball m ρ_s := by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg (le_of_lt hs_pos)]
            have hcalc : s * ‖u_wall‖ = ρ_s / 2 := by dsimp only [s]; field_simp [ne_of_gt hnrm_u]
            linarith
          have hp₀_w : inner ℝ p₀.1 w_pos = p₀.2 := by
            dsimp only [w_pos]
            rw [inner_add_right, hp₀_m, inner_smul_right, hu_orth, mul_zero, add_zero]
          have hw_c1 : w_pos ∈ polyCellSet (ch σ₁) := hBall_σ₁ w_pos hw_ball (le_of_eq hp₀_w)
          have hw_cp : w_pos ∈ polyCellSet (ch σ_p) :=
            (hBall_σp_strict w_pos hw_ball).1 (le_of_eq hp₀_w.symm)
          have hg1_w : d₁ < inner ℝ g₁ w_pos := by
            dsimp only [w_pos]; rw [inner_add_right, hm_PH.2, inner_smul_right]; nlinarith
          have hg2_w : d₂ < inner ℝ g₂ w_pos := by
            have hΦ_w : c < (Φ_col w_pos) 1 := by
              rw [hEq₁ hw_c1, hAff_coord1 A₁ w_pos]; dsimp only [d₁] at hg1_w; linarith
            have hwc_s2 : w_pos ∈ polyCellSet (ch s₂.1) := hs₂_1 ▸ hw_cp
            rw [hEq₂ hwc_s2, hAff_coord1 A₂ w_pos] at hΦ_w
            dsimp only [d₂]; linarith
          have ht₁_mem : (b₁, q_a, q_b) ∈ pullbackStarTris b₁ qs₁ :=
            List.mem_map.mpr ⟨j₁, List.mem_finRange j₁, rfl⟩
          have hDet1 := hStar₁.2.2.2.2.2.2.2.2.2.2.2.1 (b₁, q_a, q_b) ht₁_mem w_pos hg1_w
          have hDet2 := hStar₂.2.2.2.2.2.2.2.2.2.2.2.1 (b₂, q_a, q_b) hBad w_pos hg2_w
          have hσ_sq : σ_ori * σ_ori = 1 := by rcases hσ_ori with rfl | rfl <;> norm_num
          have hProd_pos : 0 < det3Vec (q_a - b₁) (w_pos - b₁) (q_b - b₁) *
              det3Vec (q_a - b₂) (w_pos - b₂) (q_b - b₂) := by
            have hm_p := mul_pos hDet1 hDet2
            have hid : (σ_ori * det3Vec (q_a - b₁) (w_pos - b₁) (q_b - b₁)) *
                (σ_ori * det3Vec (q_a - b₂) (w_pos - b₂) (q_b - b₂)) =
                det3Vec (q_a - b₁) (w_pos - b₁) (q_b - b₁) *
                det3Vec (q_a - b₂) (w_pos - b₂) (q_b - b₂) := by
              calc _ = (σ_ori * σ_ori) * (det3Vec (q_a - b₁) (w_pos - b₁) (q_b - b₁) *
                    det3Vec (q_a - b₂) (w_pos - b₂) (q_b - b₂)) := by ring
                _ = _ := by rw [hσ_sq, one_mul]
            linarith
          have hcr_vu : crossR3 p₀.1 (crossR3 v_e u_wall) = 0 := by
            rw [hCross_double_right, hu_orth, hp₀_ve, zero_smul, zero_smul, sub_self]
          let κ_w : ℝ := inner ℝ p₀.1 (crossR3 v_e u_wall) / inner ℝ p₀.1 p₀.1
          have hvu_par : crossR3 v_e u_wall = κ_w • p₀.1 :=
            hParallel_of_cross_eq_zero p₀.1 (crossR3 v_e u_wall) hp₀_nz hcr_vu
          have hD_eval : ∀ b : R3,
              det3Vec (q_a - b) (w_pos - b) (q_b - b) =
                (s * κ_w) * (inner ℝ p₀.1 b - p₀.2) := by
            intro b; dsimp only [w_pos]
            rw [hMidDet_id q_a q_b b u_wall s]
            change s * inner ℝ (crossR3 v_e u_wall) (b - m) = _
            rw [hvu_par, inner_smul_left, starRingEnd_apply, star_trivial,
              inner_sub_right, hp₀_m]; ring
          rw [hD_eval b₁, hD_eval b₂] at hProd_pos
          have hProd_le : ((s * κ_w) * (inner ℝ p₀.1 b₁ - p₀.2)) *
              ((s * κ_w) * (inner ℝ p₀.1 b₂ - p₀.2)) ≤ 0 := by
            have hid2 : ((s * κ_w) * (inner ℝ p₀.1 b₁ - p₀.2)) *
                ((s * κ_w) * (inner ℝ p₀.1 b₂ - p₀.2)) =
                (s * κ_w) ^ 2 * ((inner ℝ p₀.1 b₁ - p₀.2) * (inner ℝ p₀.1 b₂ - p₀.2)) := by ring
            rw [hid2]
            exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
              (le_of_lt (mul_neg_of_neg_of_pos (by linarith) (by linarith)))
          linarith
        refine ⟨hNotSame, ?_⟩
        have hm_s₂ : m ∈ sliceSet s₂.1 := ⟨hs₂_1 ▸ hm_in_σp, hm_s₁.2⟩
        have hCarr₂ : sliceSet s₂.1 = annSurfCarrier (pullbackStarTris b₂ s₂.2.2) := by
          rw [← hPH_eq_slice s₂.1 A₂ hEq₂]; exact hStar₂.2.2.2.2.2.1
        rcases (hCarr₂ ▸ hm_s₂ : m ∈ annSurfCarrier (pullbackStarTris b₂ s₂.2.2)) with
          ⟨t₂, ht₂_s, hm_t₂⟩
        rcases List.mem_map.mp ht₂_s with ⟨j₂, _, ht₂_eq⟩
        let u_a := s₂.2.2[j₂.val]'j₂.isLt
        let u_b := s₂.2.2[(j₂.val + 1) % s₂.2.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j₂.isLt))
        have hua_mem : u_a ∈ s₂.2.2 := List.getElem_mem _
        have hub_mem : u_b ∈ s₂.2.2 := List.getElem_mem _
        have ht₁_K : (b₁, q_a, q_b) ∈ K_all :=
          List.mem_flatMap.mpr ⟨s₁, hs₁, List.mem_map.mpr ⟨j₁, List.mem_finRange j₁, rfl⟩⟩
        have ht₂_K : (b₂, u_a, u_b) ∈ K_all :=
          List.mem_flatMap.mpr ⟨s₂, hs₂, ht₂_eq ▸ ht₂_s⟩
        have hm_t₁ : m ∈ annTriSet (b₁, q_a, q_b) := by
          rw [hTriBary]
          exact ⟨0, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num,
            by dsimp only [m]; rw [zero_smul, zero_add, smul_add]⟩
        have hm_inter : m ∈ convexHull ℝ
            (({b₁, q_a, q_b} : Set R3) ∩ ({b₂, u_a, u_b} : Set R3)) := by
          rw [← hConj8 (b₁, q_a, q_b) ht₁_K (b₂, u_a, u_b) ht₂_K]
          exact ⟨hm_t₁, ht₂_eq ▸ hm_t₂⟩
        have hSub_inter : (({b₁, q_a, q_b} : Set R3) ∩ ({b₂, u_a, u_b} : Set R3)) ⊆
            ({q_a, q_b} : Set R3) ∩ ({u_a, u_b} : Set R3) := by
          rintro z ⟨hz1, hz2⟩
          have hzb1 : z ≠ b₁ := by
            rintro rfl
            rcases hz2 with hbb | hbu | hbu
            · have hs_eq := hConj9 s₁ hs₁ s₂ hs₂ hbb
              exact hσp_ne (hs₂_1.symm.trans (congrArg Prod.fst hs_eq.symm))
            · exact hConj10 s₁ hs₁ s₂ hs₂ u_a hua_mem hbu
            · exact hConj10 s₁ hs₁ s₂ hs₂ u_b hub_mem hbu
          have hzb2 : z ≠ b₂ := by
            rintro rfl
            rcases hz1 with hbb | hbu | hbu
            · exact hzb1 hbb
            · exact hConj10 s₂ hs₂ s₁ hs₁ q_a hqa_mem hbu
            · exact hConj10 s₂ hs₂ s₁ hs₁ q_b hqb_mem hbu
          exact ⟨hz1.resolve_left hzb1, hz2.resolve_left hzb2⟩
        have hm_ch2 : m ∈ convexHull ℝ (({q_a, q_b} : Set R3) ∩ ({u_a, u_b} : Set R3)) :=
          convexHull_mono hSub_inter hm_inter
        have hqa_in_u : q_a ∈ ({u_a, u_b} : Set R3) := by
          by_contra hnot
          have hsub_b : (({q_a, q_b} : Set R3) ∩ ({u_a, u_b} : Set R3)) ⊆ {q_b} := by
            rintro z ⟨rfl | rfl, hzu⟩
            · exact absurd hzu hnot
            · exact rfl
          have hm_b : m ∈ convexHull ℝ ({q_b} : Set R3) := convexHull_mono hsub_b hm_ch2
          rw [convexHull_singleton, Set.mem_singleton_iff] at hm_b
          have heq_ab : q_a = q_b := by
            ext i; have hi := congrArg (fun v : R3 => v i) hm_b
            dsimp only [m] at hi
            simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] at hi
            linarith
          exact hqa_ne_qb heq_ab
        have hqb_in_u : q_b ∈ ({u_a, u_b} : Set R3) := by
          by_contra hnot
          have hsub_a : (({q_a, q_b} : Set R3) ∩ ({u_a, u_b} : Set R3)) ⊆ {q_a} := by
            rintro z ⟨rfl | rfl, hzu⟩
            · exact rfl
            · exact absurd hzu hnot
          have hm_a : m ∈ convexHull ℝ ({q_a} : Set R3) := convexHull_mono hsub_a hm_ch2
          rw [convexHull_singleton, Set.mem_singleton_iff] at hm_a
          have heq_ab : q_a = q_b := by
            ext i; have hi := congrArg (fun v : R3 => v i) hm_a
            dsimp only [m] at hi
            simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] at hi
            linarith
          exact hqa_ne_qb heq_ab
        rcases hqa_in_u with hqa_ua | hqa_ub <;> rcases hqb_in_u with hqb_ua | hqb_ub
        · exact absurd (hqa_ua.trans hqb_ua.symm) hqa_ne_qb
        · exfalso; rw [hqa_ua, hqb_ub, ht₂_eq] at hNotSame; exact hNotSame ht₂_s
        · rw [hqb_ua, hqa_ub, ht₂_eq]; exact ht₂_s
        · exact absurd (hqa_ub.trans hqb_ub.symm) hqa_ne_qb

      exact ⟨σ_p, p₀.1, p₀.2, ρ_s, hp₀_nz, hρ_s, hσp_ne, hσp_W, hm_in_σp,
        hBall_union, fun x hx hgt => (hBall_σp_strict x hx).2 hgt, hp₀_m,
        hUniq_σp, hOpp_ori⟩

    have hC6 : (annDirEdges K_all).Nodup := by
      have hFlat : annDirEdges K_all =
          stars.flatMap (fun s => annDirEdges (pullbackStarTris s.2.1 s.2.2)) := by
        dsimp only [K_all, starsTriList, annDirEdges]; rw [List.flatMap_assoc]
      rw [hFlat]
      refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
      · intro s hs; obtain ⟨_, _, _, _, hStar_s⟩ := hConj3 s hs
        exact hStar_s.2.2.2.2.2.2.2.2.2.1
      · refine hStars_nodup.pairwise_of_forall_ne fun s₁ hs₁ s₂ hs₂ hne => ?_
        change List.Disjoint _ _; rw [List.disjoint_left]
        intro e he₁ he₂
        rcases List.mem_flatMap.mp he₁ with ⟨t₁, ht₁_s, he_t₁⟩
        rcases List.mem_flatMap.mp he₂ with ⟨t₂, ht₂_s, he_t₂⟩
        rcases List.mem_map.mp ht₁_s with ⟨j₁, _, ht₁_eq⟩
        rcases List.mem_map.mp ht₂_s with ⟨j₂, _, ht₂_eq⟩
        rw [← ht₁_eq] at he_t₁; rw [← ht₂_eq] at he_t₂
        let q_a := s₁.2.2[j₁.val]'j₁.isLt
        let q_b := s₁.2.2[(j₁.val + 1) % s₁.2.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j₁.isLt))
        let u_a := s₂.2.2[j₂.val]'j₂.isLt
        let u_b := s₂.2.2[(j₂.val + 1) % s₂.2.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j₂.isLt))
        have hqa_mem : q_a ∈ s₁.2.2 := List.getElem_mem _
        have hqb_mem : q_b ∈ s₁.2.2 := List.getElem_mem _
        have hua_mem : u_a ∈ s₂.2.2 := List.getElem_mem _
        have hub_mem : u_b ∈ s₂.2.2 := List.getElem_mem _
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he_t₁ he_t₂
        have he_eq_q : e = (q_a, q_b) := by
          rcases he_t₁ with rfl | he_mid | rfl
          · exfalso; rcases he_t₂ with h | h | h
            · exact hne (hConj9 s₁ hs₁ s₂ hs₂ (Prod.mk.inj h).1)
            · exact hConj10 s₁ hs₁ s₂ hs₂ u_a hua_mem (Prod.mk.inj h).1
            · exact hConj10 s₁ hs₁ s₂ hs₂ u_b hub_mem (Prod.mk.inj h).1
          · exact he_mid
          · exfalso; rcases he_t₂ with h | h | h
            · exact hConj10 s₁ hs₁ s₂ hs₂ u_a hua_mem (Prod.mk.inj h).2
            · exact hConj10 s₁ hs₁ s₂ hs₂ u_b hub_mem (Prod.mk.inj h).2
            · exact hne (hConj9 s₁ hs₁ s₂ hs₂ (Prod.mk.inj h).2)
        rw [he_eq_q] at he_t₂
        have hu_eq_q : u_a = q_a ∧ u_b = q_b := by
          rcases he_t₂ with h | h | h
          · exfalso; exact hConj10 s₂ hs₂ s₁ hs₁ q_a hqa_mem (Prod.mk.inj h).1.symm
          · exact ⟨(Prod.mk.inj h).1.symm, (Prod.mk.inj h).2.symm⟩
          · exfalso; exact hConj10 s₂ hs₂ s₁ hs₁ q_b hqb_mem (Prod.mk.inj h).2.symm
        obtain ⟨σ_p, _, _, _, _, _, _, _, _, _, _, _, hUniq_σp, hOpp_ori⟩ :=
          hEdgeWallMaster s₁ hs₁ j₁
        let m := (1 / 2 : ℝ) • (q_a + q_b)
        obtain ⟨_, _, _, _, hStar₂⟩ := hConj3 s₂ hs₂
        have hm_t₂ : m ∈ annTriSet t₂ := by
          rw [← ht₂_eq, hTriBary]
          refine ⟨0, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
          change m = 0 • s₂.2.1 + (1 / 2 : ℝ) • u_a + (1 / 2 : ℝ) • u_b
          rw [hu_eq_q.1, hu_eq_q.2, zero_smul, zero_add, ← smul_add]
        have hm_s₂_cell : m ∈ polyCellSet (ch s₂.1) := by
          have hm_carr : m ∈ annSurfCarrier (pullbackStarTris s₂.2.1 s₂.2.2) := ⟨t₂, ht₂_s, hm_t₂⟩
          rw [← hStar₂.2.2.2.2.2.1] at hm_carr; exact hm_carr.1
        have hne_fst : s₂.1 ≠ s₁.1 := fun h => hne (hStars_fst_inj s₁ hs₁ s₂ hs₂ h.symm)
        have hs₂_eq_p : s₂.1 = σ_p :=
          hUniq_σp s₂.1 (hStars_len s₂ hs₂).2.1 hne_fst hm_s₂_cell
        have ht₂_bad : (s₂.2.1, q_a, q_b) ∈ pullbackStarTris s₂.2.1 s₂.2.2 := by
          have hEq_t2 : t₂ = (s₂.2.1, q_a, q_b) := by
            rw [← ht₂_eq]; exact Prod.ext rfl (Prod.ext hu_eq_q.1 hu_eq_q.2)
          rwa [← hEq_t2]
        exact (hOpp_ori s₂ hs₂ hs₂_eq_p).1 ht₂_bad

    have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
      fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
    have hCont_dist : Continuous plTorusDist := by
      unfold plTorusDist
      exact (((((hCont_coord 0).abs.max (hCont_coord 1).abs).sub continuous_const).abs).max
        (hCont_coord 2).abs)
    have hCont_rΦ : ContinuousOn (fun y : R3 => plTorusDist (Φ_col y)) (V_out \ O_sub) :=
      hCont_dist.comp_continuousOn hCont_Φcol

    refine ⟨hC6, fun s₁ hs₁ j₁ => ?_⟩
    dsimp only
    let q_a := s₁.2.2[j₁.val]'j₁.isLt
    let q_b := s₁.2.2[(j₁.val + 1) % s₁.2.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j₁.isLt))
    let m := (1 / 2 : ℝ) • (q_a + q_b)
    have hqa_mem : q_a ∈ s₁.2.2 := List.getElem_mem _
    have hqb_mem : q_b ∈ s₁.2.2 := List.getElem_mem _
    obtain ⟨hσ₁_mid, hσ₁_W, _⟩ := hStars_len s₁ hs₁
    obtain ⟨hEast₁, A₁, hEq₁, _, hStar₁⟩ := hConj3 s₁ hs₁
    have hm_s₁ : m ∈ sliceSet s₁.1 := by
      have hqa_s : q_a ∈ sliceSet s₁.1 := by
        rw [← hPH_eq_slice s₁.1 A₁ hEq₁]; exact (hStar₁.2.2.2.2.1 q_a hqa_mem).1
      have hqb_s : q_b ∈ sliceSet s₁.1 := by
        rw [← hPH_eq_slice s₁.1 A₁ hEq₁]; exact (hStar₁.2.2.2.2.1 q_b hqb_mem).1
      have hm_eq : m = (1 - (1 / 2 : ℝ)) • q_a + (1 / 2 : ℝ) • q_b := by
        dsimp only [m]; ext i; (try simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]); ring
      rw [hm_eq]
      exact (hConv_slice s₁ hs₁) hqa_s hqb_s (by norm_num) (by norm_num) (by ring)
    have hm_W : m ∈ V_out \ O_sub := ((hW_iff s₁.1).mp hσ₁_W).2.2 hm_s₁.1
    obtain ⟨σ_p, p₀_n, p₀_d, ρ_s, hp₀_nz, hρ_s, hσp_ne, hσp_W, hm_in_σp,
      hBall_union, hBall_int_p, hp₀_m, hUniq_σp, hOpp_ori⟩ :=
      hEdgeWallMaster s₁ hs₁ j₁
    refine ⟨?_, ?_⟩
    · rintro ⟨h19, h29⟩
      let ε_r : ℝ := min (plTorusDist (Φ_col m) - 19 / 64) (29 / 64 - plTorusDist (Φ_col m))
      have hε_r : 0 < ε_r := lt_min (by linarith) (by linarith)
      obtain ⟨ρ_r, hρ_r, hCont_m⟩ := Metric.continuousOn_iff.mp hCont_rΦ m hm_W ε_r hε_r
      have hnrm_p : 0 < ‖p₀_n‖ := norm_pos_iff.mpr hp₀_nz
      have hqq_p : 0 < inner ℝ p₀_n p₀_n := by
        rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos hnrm_p
      let δ : ℝ := min ρ_s ρ_r / (2 * ‖p₀_n‖)
      have hδ_pos : 0 < δ := div_pos (lt_min hρ_s hρ_r) (by linarith)
      let x_p : R3 := m + δ • p₀_n
      have hdist_xp : dist x_p m = min ρ_s ρ_r / 2 := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (le_of_lt hδ_pos)]
        dsimp only [δ]; field_simp [ne_of_gt hnrm_p]
      have hxp_ball_s : x_p ∈ Metric.ball m ρ_s := by
        rw [Metric.mem_ball, hdist_xp]; linarith [min_le_left ρ_s ρ_r, lt_min hρ_s hρ_r]
      have hxp_dist_r : dist x_p m < ρ_r := by
        rw [hdist_xp]; linarith [min_le_right ρ_s ρ_r, lt_min hρ_s hρ_r]
      have hxp_gt : p₀_d < inner ℝ p₀_n x_p := by
        dsimp only [x_p]; rw [inner_add_right, hp₀_m, inner_smul_right]; nlinarith
      have hxp_int : x_p ∈ interior (polyCellSet (ch σ_p)) := hBall_int_p x_p hxp_ball_s hxp_gt
      have hxp_W : x_p ∈ V_out \ O_sub :=
        ((hW_iff σ_p).mp hσp_W).2.2 (interior_subset hxp_int)
      have hxp_close : |plTorusDist (Φ_col x_p) - plTorusDist (Φ_col m)| < ε_r := by
        simpa only [Real.dist_eq] using hCont_m x_p hxp_W hxp_dist_r
      rcases abs_lt.mp hxp_close with ⟨hlo_r, hhi_r⟩
      have hε_le1 : ε_r ≤ plTorusDist (Φ_col m) - 19 / 64 := min_le_left _ _
      have hε_le2 : ε_r ≤ 29 / 64 - plTorusDist (Φ_col m) := min_le_right _ _
      have hxp_Wmid : x_p ∈ W_mid := ⟨hxp_W, by linarith, by linarith⟩
      have hxp_ex : ∃ σ'' ∈ sigs_mid, x_p ∈ polyCellSet (ch σ'') := by
        dsimp only [W_mid] at hxp_Wmid; rwa [hWmid_eq] at hxp_Wmid
      rcases hxp_ex with ⟨σ'', hσ''_mid, hxp_σ''⟩
      have hσp_eq_σ'' : σ_p = σ'' := by
        by_contra hne_p
        exact Set.disjoint_left.mp
          (hCh_sep σ_p σ'' ((hW_iff σ_p).mp hσp_W).1
            ((hW_iff σ'').mp (hMid_sub_W σ'' hσ''_mid)).1 hne_p)
          hxp_int hxp_σ''
      have hσp_mid : σ_p ∈ sigs_mid := hσp_eq_σ'' ▸ hσ''_mid
      have hσp_fst : σ_p ∈ stars.map Prod.fst :=
        (hConj2 σ_p).mpr ⟨hσp_mid, ⟨m, hm_in_σp, hEast₁ m hm_s₁.1, hm_s₁.2⟩⟩
      rcases List.mem_map.mp hσp_fst with ⟨s₂, hs₂, hs₂_1⟩
      have ht₂_K : (s₂.2.1, q_b, q_a) ∈ K_all :=
        List.mem_flatMap.mpr ⟨s₂, hs₂, (hOpp_ori s₂ hs₂ hs₂_1).2⟩
      exact List.mem_flatMap.mpr ⟨(s₂.2.1, q_b, q_a), ht₂_K,
        List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))⟩
    · intro hRevEdge
      rcases List.mem_flatMap.mp hRevEdge with ⟨t₂, ht₂_K, he_t₂⟩
      rcases List.mem_flatMap.mp ht₂_K with ⟨s₂, hs₂, ht₂_s⟩
      rcases List.mem_map.mp ht₂_s with ⟨j₂, _, ht₂_eq⟩
      rw [← ht₂_eq] at he_t₂
      let u_a := s₂.2.2[j₂.val]'j₂.isLt
      let u_b := s₂.2.2[(j₂.val + 1) % s₂.2.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j₂.isLt))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he_t₂
      have hu_eq_q : u_a = q_b ∧ u_b = q_a := by
        rcases he_t₂ with h | h | h
        · exfalso; exact hConj10 s₂ hs₂ s₁ hs₁ q_b hqb_mem (Prod.mk.inj h).1.symm
        · exact ⟨(Prod.mk.inj h).1.symm, (Prod.mk.inj h).2.symm⟩
        · exfalso; exact hConj10 s₂ hs₂ s₁ hs₁ q_a hqa_mem (Prod.mk.inj h).2.symm
      have hs₂_ne_s₁ : s₂ ≠ s₁ := by
        intro hs_eq; subst s₂
        have hk3 : 3 ≤ s₁.2.2.length := hStar₁.1
        have hj1_lt : j₁.val < s₁.2.2.length := j₁.isLt
        have hj2_lt : j₂.val < s₁.2.2.length := j₂.isLt
        have hidx1 := (List.Nodup.getElem_inj_iff hStar₁.2.1).mp hu_eq_q.1
        have hidx2 := (List.Nodup.getElem_inj_iff hStar₁.2.1).mp hu_eq_q.2
        by_cases h1 : j₁.val + 1 < s₁.2.2.length
        · rw [Nat.mod_eq_of_lt h1] at hidx1
          by_cases h2 : j₂.val + 1 < s₁.2.2.length
          · rw [Nat.mod_eq_of_lt h2] at hidx2; omega
          · have hj2_last : j₂.val + 1 = s₁.2.2.length := by omega
            rw [hj2_last, Nat.mod_self] at hidx2; omega
        · have hj1_last : j₁.val + 1 = s₁.2.2.length := by omega
          rw [hj1_last, Nat.mod_self] at hidx1
          have h2 : j₂.val + 1 < s₁.2.2.length := by omega
          rw [Nat.mod_eq_of_lt h2] at hidx2; omega
      have hne_fst : s₂.1 ≠ s₁.1 := fun h => hs₂_ne_s₁ (hStars_fst_inj s₂ hs₂ s₁ hs₁ h)
      obtain ⟨_, _, _, _, hStar₂⟩ := hConj3 s₂ hs₂
      have hm_t₂ : m ∈ annTriSet t₂ := by
        rw [← ht₂_eq, hTriBary]
        refine ⟨0, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
        change m = 0 • s₂.2.1 + (1 / 2 : ℝ) • u_a + (1 / 2 : ℝ) • u_b
        rw [hu_eq_q.1, hu_eq_q.2, zero_smul, zero_add, ← smul_add, add_comm]
      have hm_s₂_cell : m ∈ polyCellSet (ch s₂.1) := by
        have hm_carr : m ∈ annSurfCarrier (pullbackStarTris s₂.2.1 s₂.2.2) := ⟨t₂, ht₂_s, hm_t₂⟩
        rw [← hStar₂.2.2.2.2.2.1] at hm_carr; exact hm_carr.1
      have hs₂_eq_p : s₂.1 = σ_p :=
        hUniq_σp s₂.1 (hStars_len s₂ hs₂).2.1 hne_fst hm_s₂_cell
      have hσp_mid : σ_p ∈ sigs_mid := hs₂_eq_p ▸ (hStars_len s₂ hs₂).1
      refine ⟨ρ_s, hρ_s, fun x hx => ?_⟩
      rw [hWmid_eq]
      rcases hBall_union hx with hx₁ | hxp
      · exact ⟨s₁.1, hσ₁_mid, hx₁⟩
      · exact ⟨σ_p, hσp_mid, hxp⟩

  obtain ⟨hConj6, hConj12⟩ := hStep3
  exact ⟨stars, hConj1, hConj2, hConj3, hConj4, hConj5, hConj6,
    hConj7, hConj8, hConj9, hConj10, hConj11, hConj12⟩


theorem collar_slice_radial_and_bdry_carrier_eq (V_out O_sub : Set R3) (β_out β_in Φ_col : R3 → R3) (c : ℝ) (K : List AnnTri3)
    (hCont_βout : ContinuousOn β_out (plTorusShell (7 / 16) (1 / 2)))
    (hInj_βout : Set.InjOn β_out (plTorusShell (7 / 16) (1 / 2)))
    (hMaps_βout : Set.MapsTo β_out (plTorusShell (7 / 16) (1 / 2)) (V_out \ O_sub))
    (hCont_βin : ContinuousOn β_in (plTorusShell (1 / 4) (5 / 16)))
    (hInj_βin : Set.InjOn β_in (plTorusShell (1 / 4) (5 / 16)))
    (hMaps_βin : Set.MapsTo β_in (plTorusShell (1 / 4) (5 / 16)) (V_out \ O_sub))
    (hCont_Φcol : ContinuousOn Φ_col (V_out \ O_sub))
    (hMaps_Φcol : Set.MapsTo Φ_col (V_out \ O_sub) (plTorusShell (1 / 4) (1 / 2)))
    (hInv_βout : ∀ u ∈ plTorusShell (7 / 16) (1 / 2), Φ_col (β_out u) = u)
    (hInv_βin : ∀ v ∈ plTorusShell (1 / 4) (5 / 16), Φ_col (β_in v) = v)
    (hMid_Φcol : ∀ y ∈ V_out \ O_sub,
      y ∉ β_out '' {u : R3 | u ∈ plTorusShell (7 / 16) (1 / 2) ∧ 7 / 16 < plTorusDist u} →
      y ∉ β_in '' {v : R3 | v ∈ plTorusShell (1 / 4) (5 / 16) ∧ plTorusDist v < 5 / 16} →
      Φ_col y ∈ plTorusShell (5 / 16) (7 / 16))
    (hc_Ioo : c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64))
    (hCarrier : annSurfCarrier K =
      {y : R3 | y ∈ annSubShell V_out O_sub Φ_col ∧ 0 ≤ (Φ_col y) 0 ∧ (Φ_col y) 1 = c})
    (hTris : ∀ t ∈ K,
      (∃ r_aff : R3 →ᵃ[ℝ] ℝ, Set.EqOn (fun y => plTorusDist (Φ_col y)) r_aff (annTriSet t)) ∧
      19 / 64 < plTorusDist (Φ_col t.1) ∧
      plTorusDist (Φ_col t.1) < 29 / 64 ∧
      (t.2.1, t.1) ∈ annDirEdges K ∧
      (t.1, t.2.2) ∈ annDirEdges K ∧
      (((19 / 64 < plTorusDist (Φ_col ((1 / 2 : ℝ) • (t.2.1 + t.2.2))) ∧
          plTorusDist (Φ_col ((1 / 2 : ℝ) • (t.2.1 + t.2.2))) < 29 / 64) →
        (t.2.2, t.2.1) ∈ annDirEdges K) ∧
       ((t.2.2, t.2.1) ∈ annDirEdges K →
        ∃ ρ₀ > 0, Metric.ball ((1 / 2 : ℝ) • (t.2.1 + t.2.2)) ρ₀ ⊆
          annSubShell V_out O_sub Φ_col))) :
    annBdryCarrier K =
      (β_out '' {u : R3 | u ∈ plTorusBdry (29 / 64) ∧ 0 ≤ u 0 ∧ u 1 = c}) ∪
      (β_in '' {v : R3 | v ∈ plTorusBdry (19 / 64) ∧ 0 ≤ v 0 ∧ v 1 = c}) :=
by
  have hc_abs : |c| < 1 / 64 := abs_lt.mpr ⟨hc_Ioo.1, hc_Ioo.2⟩

  have hMkCont : ∀ {f₀ f₁ f₂ : ℝ → ℝ},
      Continuous f₀ → Continuous f₁ → Continuous f₂ →
      Continuous (fun t : ℝ => BraidClosure.mkR3 (f₀ t) (f₁ t) (f₂ t)) := by
    intro f₀ f₁ f₂ hf₀ hf₁ hf₂
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> dsimp [BraidClosure.mkR3]
    · exact hf₀
    · exact hf₁
    · exact hf₂

  
  have hEastSq : ∀ (r : ℝ), r ≤ 1 / 2 → ∀ (w : R3),
      (w ∈ plTorusBdry r ∧ 0 ≤ w 0 ∧ w 1 = c) ↔
        (max (|w 0 - 2|) (|w 2|) = r ∧ w 1 = c) := by
    intro r hr_hi w
    constructor
    · rintro ⟨hw_bdry, hw0, hw1⟩
      have hd : max (|max (|w 0|) (|w 1|) - 2|) (|w 2|) = r := hw_bdry
      have hsub_le : |max (|w 0|) (|w 1|) - 2| ≤ 1 / 2 :=
        le_trans (le_max_left _ _) (le_trans (le_of_eq hd) hr_hi)
      have hm_lo : 3 / 2 ≤ max (|w 0|) (|w 1|) := by linarith [(abs_le.mp hsub_le).1]
      have hw1_lt : |w 1| < 1 / 64 := by rw [hw1]; exact hc_abs
      have hw0_abs_lo : 3 / 2 ≤ |w 0| := by
        rcases le_max_iff.mp hm_lo with h0 | h1
        · exact h0
        · linarith
      have hmax_w : max (|w 0|) (|w 1|) = w 0 := by
        rw [max_eq_left (by linarith : |w 1| ≤ |w 0|), abs_of_nonneg hw0]
      rw [hmax_w] at hd
      exact ⟨hd, hw1⟩
    · rintro ⟨hmax_eq, hw1⟩
      have hsub_le : |w 0 - 2| ≤ 1 / 2 :=
        le_trans (le_max_left _ _) (le_trans (le_of_eq hmax_eq) hr_hi)
      have hw0_lo : 3 / 2 ≤ w 0 := by linarith [(abs_le.mp hsub_le).1]
      have hw0_nonneg : 0 ≤ w 0 := by linarith
      have hw1_lt : |w 1| < 1 / 64 := by rw [hw1]; exact hc_abs
      have hw0_abs : |w 0| = w 0 := abs_of_nonneg hw0_nonneg
      have hmax_w : max (|w 0|) (|w 1|) = w 0 := by
        rw [hw0_abs]
        exact max_eq_left (by linarith : |w 1| ≤ w 0)
      have hd : plTorusDist w = r := by
        dsimp only [plTorusDist]
        rw [hmax_w]
        exact hmax_eq
      exact ⟨hd, hw0_nonneg, hw1⟩

  
  let sliceRad : R3 → ℝ → R3 := fun u lam =>
    BraidClosure.mkR3 (2 + lam * (u 0 - 2)) c (lam * u 2)

  have hRadProps : ∀ (r₀ : ℝ), 0 < r₀ → r₀ ≤ 1 / 2 →
      ∀ (u : R3), u ∈ plTorusBdry r₀ → 0 ≤ u 0 → u 1 = c →
        Continuous (sliceRad u) ∧
        sliceRad u 1 = u ∧
        (∀ lam : ℝ, 0 ≤ lam → lam * r₀ ≤ 1 / 2 →
          plTorusDist (sliceRad u lam) = lam * r₀ ∧
          0 ≤ (sliceRad u lam) 0 ∧
          (sliceRad u lam) 1 = c) := by
    intro r₀ _ hr₀_hi u hu_bdry hu0 hu1
    have hu_sq : max (|u 0 - 2|) (|u 2|) = r₀ :=
      ((hEastSq r₀ hr₀_hi u).mp ⟨hu_bdry, hu0, hu1⟩).1
    refine ⟨?_, ?_, ?_⟩
    · exact hMkCont
        (continuous_const.add (continuous_id.mul continuous_const))
        continuous_const
        (continuous_id.mul continuous_const)
    · ext i
      fin_cases i
      · change 2 + (1 : ℝ) * (u 0 - 2) = u 0; ring
      · change c = u 1; exact hu1.symm
      · change (1 : ℝ) * u 2 = u 2; exact one_mul (u 2)
    · intro lam hlam0 hlam_hi
      let w : R3 := sliceRad u lam
      have hw0 : w 0 = 2 + lam * (u 0 - 2) := rfl
      have hw1 : w 1 = c := rfl
      have hw2 : w 2 = lam * u 2 := rfl
      have hw_max : max (|w 0 - 2|) (|w 2|) = lam * r₀ := by
        rw [hw0, hw2, show 2 + lam * (u 0 - 2) - 2 = lam * (u 0 - 2) by ring,
          abs_mul, abs_mul, abs_of_nonneg hlam0,
          ← mul_max_of_nonneg _ _ hlam0, hu_sq]
      have hw_east := (hEastSq (lam * r₀) hlam_hi w).mpr ⟨hw_max, hw1⟩
      exact ⟨hw_east.1, hw_east.2.1, hw_east.2.2⟩

  have hConvAbs : ∀ {r₀ s a b : ℝ}, 0 ≤ s → s ≤ 1 → |a| ≤ r₀ → |b| ≤ r₀ →
      |(1 - s) * a + s * b| ≤ r₀ := by
    intro r₀ s a b hs0 hs1 ha hb
    have h1s : 0 ≤ 1 - s := by linarith
    rcases abs_le.mp ha with ⟨ha1, ha2⟩
    rcases abs_le.mp hb with ⟨hb1, hb2⟩
    refine abs_le.mpr ⟨?_, ?_⟩
    · have hL1 := mul_le_mul_of_nonneg_left ha1 h1s
      have hL2 := mul_le_mul_of_nonneg_left hb1 hs0
      linarith
    · have hR1 := mul_le_mul_of_nonneg_left ha2 h1s
      have hR2 := mul_le_mul_of_nonneg_left hb2 hs0
      linarith

  have hSlideCurve : ∀ (r₀ : ℝ), 0 < r₀ → r₀ ≤ 1 / 2 →
      ∀ (u : R3), u ∈ plTorusBdry r₀ → 0 ≤ u 0 → u 1 = c →
        ∃ γ : ℝ → R3,
          Continuous γ ∧
          Function.Injective γ ∧
          γ 0 = u ∧
          (∀ s ∈ Set.Icc (0 : ℝ) 1,
            γ s ∈ plTorusBdry r₀ ∧ 0 ≤ (γ s) 0 ∧ (γ s) 1 = c) := by
    intro r₀ hr₀_pos hr₀_hi u hu_bdry hu0 hu1
    have hu_sq : max (|u 0 - 2|) (|u 2|) = r₀ :=
      ((hEastSq r₀ hr₀_hi u).mp ⟨hu_bdry, hu0, hu1⟩).1
    have hu0_le : |u 0 - 2| ≤ r₀ := le_trans (le_max_left _ _) (le_of_eq hu_sq)
    have hu2_le : |u 2| ≤ r₀ := le_trans (le_max_right _ _) (le_of_eq hu_sq)
    rcases le_total (|u 2|) (|u 0 - 2|) with hcase | hcase
    · have hu0_eq : |u 0 - 2| = r₀ := by
        rw [← hu_sq, max_eq_left hcase]
      let z_tgt : ℝ := if u 2 ≤ 0 then r₀ else -r₀
      have hz_props : z_tgt - u 2 ≠ 0 ∧ |z_tgt| = r₀ := by
        dsimp only [z_tgt]
        split_ifs with h2
        · exact ⟨ne_of_gt (by linarith), abs_of_pos hr₀_pos⟩
        · exact ⟨ne_of_lt (by linarith), (abs_neg r₀).trans (abs_of_pos hr₀_pos)⟩
      let γ : ℝ → R3 := fun s =>
        BraidClosure.mkR3 (u 0) c ((1 - s) * u 2 + s * z_tgt)
      refine ⟨γ, ?_, ?_, ?_, ?_⟩
      · exact hMkCont continuous_const continuous_const
          (((continuous_const.sub continuous_id).mul continuous_const).add
            (continuous_id.mul continuous_const))
      · intro s₁ s₂ hEq
        have hc2 : (γ s₁) 2 = (γ s₂) 2 := congrArg (fun v : R3 => v 2) hEq
        change (1 - s₁) * u 2 + s₁ * z_tgt = (1 - s₂) * u 2 + s₂ * z_tgt at hc2
        have hmul : (s₁ - s₂) * (z_tgt - u 2) = 0 := by
          calc (s₁ - s₂) * (z_tgt - u 2)
              = ((1 - s₁) * u 2 + s₁ * z_tgt) - ((1 - s₂) * u 2 + s₂ * z_tgt) := by ring
            _ = 0 := sub_eq_zero.mpr hc2
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hz_props.1)
      · ext i
        fin_cases i
        · change u 0 = u 0; rfl
        · change c = u 1; exact hu1.symm
        · change (1 - (0 : ℝ)) * u 2 + (0 : ℝ) * z_tgt = u 2; ring
      · intro s ⟨hs0, hs1⟩
        have hγ0 : (γ s) 0 = u 0 := rfl
        have hγ1 : (γ s) 1 = c := rfl
        have hγ2 : (γ s) 2 = (1 - s) * u 2 + s * z_tgt := rfl
        have hγ2_le : |(γ s) 2| ≤ r₀ := by
          rw [hγ2]
          exact hConvAbs hs0 hs1 hu2_le (le_of_eq hz_props.2)
        have hγ_max : max (|(γ s) 0 - 2|) (|(γ s) 2|) = r₀ := by
          rw [hγ0, hu0_eq, max_eq_left hγ2_le]
        exact (hEastSq r₀ hr₀_hi (γ s)).mpr ⟨hγ_max, hγ1⟩
    · have hu2_eq : |u 2| = r₀ := by
        rw [← hu_sq, max_eq_right hcase]
      let x_tgt : ℝ := if u 0 ≤ 2 then 2 + r₀ else 2 - r₀
      have hx_props : x_tgt - u 0 ≠ 0 ∧ |x_tgt - 2| = r₀ := by
        dsimp only [x_tgt]
        split_ifs with h0
        · refine ⟨ne_of_gt (by linarith), ?_⟩
          rw [show 2 + r₀ - 2 = r₀ by ring]
          exact abs_of_pos hr₀_pos
        · refine ⟨ne_of_lt (by linarith), ?_⟩
          rw [show 2 - r₀ - 2 = -r₀ by ring]
          exact (abs_neg r₀).trans (abs_of_pos hr₀_pos)
      let γ : ℝ → R3 := fun s =>
        BraidClosure.mkR3 ((1 - s) * u 0 + s * x_tgt) c (u 2)
      refine ⟨γ, ?_, ?_, ?_, ?_⟩
      · exact hMkCont
          (((continuous_const.sub continuous_id).mul continuous_const).add
            (continuous_id.mul continuous_const))
          continuous_const
          continuous_const
      · intro s₁ s₂ hEq
        have hc0 : (γ s₁) 0 = (γ s₂) 0 := congrArg (fun v : R3 => v 0) hEq
        change (1 - s₁) * u 0 + s₁ * x_tgt = (1 - s₂) * u 0 + s₂ * x_tgt at hc0
        have hmul : (s₁ - s₂) * (x_tgt - u 0) = 0 := by
          calc (s₁ - s₂) * (x_tgt - u 0)
              = ((1 - s₁) * u 0 + s₁ * x_tgt) - ((1 - s₂) * u 0 + s₂ * x_tgt) := by ring
            _ = 0 := sub_eq_zero.mpr hc0
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hx_props.1)
      · ext i
        fin_cases i
        · change (1 - (0 : ℝ)) * u 0 + (0 : ℝ) * x_tgt = u 0; ring
        · change c = u 1; exact hu1.symm
        · change u 2 = u 2; rfl
      · intro s ⟨hs0, hs1⟩
        have hγ0 : (γ s) 0 = (1 - s) * u 0 + s * x_tgt := rfl
        have hγ1 : (γ s) 1 = c := rfl
        have hγ2 : (γ s) 2 = u 2 := rfl
        have hγ0_le : |(γ s) 0 - 2| ≤ r₀ := by
          rw [hγ0, show (1 - s) * u 0 + s * x_tgt - 2 =
              (1 - s) * (u 0 - 2) + s * (x_tgt - 2) by ring]
          exact hConvAbs hs0 hs1 hu0_le (le_of_eq hx_props.2)
        have hγ_max : max (|(γ s) 0 - 2|) (|(γ s) 2|) = r₀ := by
          rw [hγ2, hu2_eq, max_eq_right hγ0_le]
        exact (hEastSq r₀ hr₀_hi (γ s)).mpr ⟨hγ_max, hγ1⟩

  
  have hStrict_out : ∀ y ∈ V_out \ O_sub, 7 / 16 < plTorusDist (Φ_col y) →
      Φ_col y ∈ plTorusShell (7 / 16) (1 / 2) ∧ β_out (Φ_col y) = y := by
    intro y hy hgt
    have hy_not_in :
        y ∉ β_in '' {v : R3 | v ∈ plTorusShell (1 / 4) (5 / 16) ∧ plTorusDist v < 5 / 16} := by
      rintro ⟨v, ⟨hv_sh, hv_lt⟩, rfl⟩
      rw [hInv_βin v hv_sh] at hgt
      linarith
    have hy_in_out :
        y ∈ β_out '' {u : R3 | u ∈ plTorusShell (7 / 16) (1 / 2) ∧ 7 / 16 < plTorusDist u} := by
      by_contra hnot
      have hmid := (hMid_Φcol y hy hnot hy_not_in).2
      linarith
    rcases hy_in_out with ⟨u, ⟨hu_sh, _⟩, rfl⟩
    rw [hInv_βout u hu_sh]
    exact ⟨hu_sh, rfl⟩

  have hStrict_in : ∀ y ∈ V_out \ O_sub, plTorusDist (Φ_col y) < 5 / 16 →
      Φ_col y ∈ plTorusShell (1 / 4) (5 / 16) ∧ β_in (Φ_col y) = y := by
    intro y hy hlt
    have hy_not_out :
        y ∉ β_out '' {u : R3 | u ∈ plTorusShell (7 / 16) (1 / 2) ∧ 7 / 16 < plTorusDist u} := by
      rintro ⟨u, ⟨hu_sh, _⟩, rfl⟩
      rw [hInv_βout u hu_sh] at hlt
      linarith
    have hy_in_in :
        y ∈ β_in '' {v : R3 | v ∈ plTorusShell (1 / 4) (5 / 16) ∧ plTorusDist v < 5 / 16} := by
      by_contra hnot
      have hmid := (hMid_Φcol y hy hy_not_out hnot).1
      linarith
    rcases hy_in_in with ⟨v, ⟨hv_sh, _⟩, rfl⟩
    rw [hInv_βin v hv_sh]
    exact ⟨hv_sh, rfl⟩

  
  let r_fn : R3 → ℝ := fun y => plTorusDist (Φ_col y)

  have hSurfProps : ∀ y ∈ annSurfCarrier K,
      y ∈ V_out \ O_sub ∧
      19 / 64 ≤ r_fn y ∧ r_fn y ≤ 29 / 64 ∧
      0 ≤ (Φ_col y) 0 ∧ (Φ_col y) 1 = c := by
    intro y hy
    rw [hCarrier] at hy
    exact ⟨hy.1.1, hy.1.2.1, hy.1.2.2, hy.2.1, hy.2.2⟩

  have hMemBdryEdges : ∀ e : R3 × R3,
      e ∈ annBdryEdges K ↔ e ∈ annDirEdges K ∧ (e.2, e.1) ∉ annDirEdges K := by
    intro e
    simp only [annBdryEdges, List.mem_filter, decide_eq_true_eq]

  have hAffDecomp : ∀ (f : R3 →ᵃ[ℝ] ℝ) (x : R3), f x = f.linear x + f 0 := by
    intro f x
    have h0 := f.linear_apply_vsub x 0
    simp only [vsub_eq_sub, sub_zero] at h0
    linarith

  have hAff2 : ∀ (f : R3 →ᵃ[ℝ] ℝ) (a b : R3) (u v : ℝ),
      u + v = 1 → f (u • a + v • b) = u * f a + v * f b := by
    intro f a b u v huv
    rw [hAffDecomp f, hAffDecomp f a, hAffDecomp f b,
      map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    calc u * f.linear a + v * f.linear b + f 0
        = u * f.linear a + v * f.linear b + (u + v) * f 0 := by rw [huv, one_mul]
      _ = u * (f.linear a + f 0) + v * (f.linear b + f 0) := by ring

  have hAff3 : ∀ (f : R3 →ᵃ[ℝ] ℝ) (a b d : R3) (w₀ w₁ w₂ : ℝ),
      w₀ + w₁ + w₂ = 1 →
      f (w₀ • a + w₁ • b + w₂ • d) = w₀ * f a + w₁ * f b + w₂ * f d := by
    intro f a b d w₀ w₁ w₂ hw
    rw [hAffDecomp f, hAffDecomp f a, hAffDecomp f b, hAffDecomp f d,
      map_add, map_add, map_smul, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    calc w₀ * f.linear a + w₁ * f.linear b + w₂ * f.linear d + f 0
        = w₀ * f.linear a + w₁ * f.linear b + w₂ * f.linear d + (w₀ + w₁ + w₂) * f 0 := by
            rw [hw, one_mul]
      _ = w₀ * (f.linear a + f 0) + w₁ * (f.linear b + f 0) + w₂ * (f.linear d + f 0) := by
            ring

  have hTriMem : ∀ t : AnnTri3,
      t.1 ∈ annTriSet t ∧
      t.2.1 ∈ annTriSet t ∧
      t.2.2 ∈ annTriSet t ∧
      segment ℝ t.2.1 t.2.2 ⊆ annTriSet t ∧
      (1 / 2 : ℝ) • (t.2.1 + t.2.2) ∈ segment ℝ t.2.1 t.2.2 := by
    intro t
    have h1 : t.1 ∈ annTriSet t := subset_convexHull ℝ _ (Set.mem_insert _ _)
    have h2 : t.2.1 ∈ annTriSet t :=
      subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    have h3 : t.2.2 ∈ annTriSet t :=
      subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    refine ⟨h1, h2, h3, (convex_convexHull ℝ _).segment_subset h2 h3, ?_⟩
    exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
      (smul_add (1 / 2 : ℝ) t.2.1 t.2.2).symm⟩

  have hTriWeights : ∀ t : AnnTri3,
      annTriSet t ⊆ {y : R3 | ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧
        w₀ + w₁ + w₂ = 1 ∧ w₀ • t.1 + w₁ • t.2.1 + w₂ • t.2.2 = y} := by
    intro t
    refine convexHull_min ?_ ?_
    · intro x hx
      rcases hx with rfl | rfl | h3
      · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · rw [Set.mem_singleton_iff] at h3
        subst h3
        exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    · intro x hx y hy a b ha hb hab
      rcases hx with ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hw_sum, rfl⟩
      rcases hy with ⟨u₀, u₁, u₂, hu₀, hu₁, hu₂, hu_sum, rfl⟩
      refine ⟨a * w₀ + b * u₀, a * w₁ + b * u₁, a * w₂ + b * u₂,
        by positivity, by positivity, by positivity, ?_, ?_⟩
      · calc (a * w₀ + b * u₀) + (a * w₁ + b * u₁) + (a * w₂ + b * u₂)
            = a * (w₀ + w₁ + w₂) + b * (u₀ + u₁ + u₂) := by ring
          _ = a * 1 + b * 1 := by rw [hw_sum, hu_sum]
          _ = 1 := by linarith
      · module

  
  have hSeg_eq_hull : ∀ a b : R3, segment ℝ a b = convexHull ℝ ({a, b} : Set R3) := by
    intro a b
    refine Set.Subset.antisymm ?_ ?_
    · exact (convex_convexHull ℝ ({a, b} : Set R3)).segment_subset
        (subset_convexHull ℝ _ (Set.mem_insert a {b}))
        (subset_convexHull ℝ _ (Set.mem_insert_of_mem a (Set.mem_singleton b)))
    · refine convexHull_min ?_ ?_
      · intro x hx
        rcases hx with rfl | hxb
        · exact ⟨1, 0, by norm_num, by norm_num, by norm_num, by simp⟩
        · rw [Set.mem_singleton_iff] at hxb
          subst hxb
          exact ⟨0, 1, by norm_num, by norm_num, by norm_num, by simp⟩
      · intro x hx y hy u v hu hv huv
        rcases hx with ⟨w₀, w₁, hw₀, hw₁, hw_sum, rfl⟩
        rcases hy with ⟨z₀, z₁, hz₀, hz₁, hz_sum, rfl⟩
        refine ⟨u * w₀ + v * z₀, u * w₁ + v * z₁,
          by positivity, by positivity, ?_, ?_⟩
        · calc (u * w₀ + v * z₀) + (u * w₁ + v * z₁)
              = u * (w₀ + w₁) + v * (z₀ + z₁) := by ring
            _ = u * 1 + v * 1 := by rw [hw_sum, hz_sum]
            _ = 1 := by linarith
        · module

  have hCl_segs : ∀ L : List (R3 × R3),
      IsClosed {y : R3 | ∃ e ∈ L, y ∈ segment ℝ e.1 e.2} := by
    intro L
    induction L with
    | nil =>
      have hEmpty : {y : R3 | ∃ e ∈ ([] : List (R3 × R3)), y ∈ segment ℝ e.1 e.2} = ∅ := by
        ext y; simp
      rw [hEmpty]
      exact isClosed_empty
    | cons e rest ih =>
      have hUnion : {y : R3 | ∃ e' ∈ e :: rest, y ∈ segment ℝ e'.1 e'.2} =
          segment ℝ e.1 e.2 ∪ {y : R3 | ∃ e' ∈ rest, y ∈ segment ℝ e'.1 e'.2} := by
        ext y
        constructor
        · rintro ⟨e', he', hy⟩
          rcases List.mem_cons.mp he' with rfl | hrest
          · exact Or.inl hy
          · exact Or.inr ⟨e', hrest, hy⟩
        · rintro (hy | ⟨e', hrest, hy⟩)
          · exact ⟨e, List.mem_cons.mpr (Or.inl rfl), hy⟩
          · exact ⟨e', List.mem_cons.mpr (Or.inr hrest), hy⟩
      rw [hUnion]
      have hCl_e : IsClosed (segment ℝ e.1 e.2) := by
        rw [hSeg_eq_hull e.1 e.2]
        exact (Set.Finite.isCompact_convexHull ℝ (Set.toFinite ({e.1, e.2} : Set R3))).isClosed
      exact hCl_e.union ih

  have hCl_bdry : IsClosed (annBdryCarrier K) := hCl_segs (annBdryEdges K)

  
  let allVerts : List R3 := K.flatMap fun t => [t.1, t.2.1, t.2.2]
  let S_bad : Set R3 := {w : R3 | w ∈ allVerts}
  have hFin_bad : S_bad.Finite := List.finite_toSet allVerts

  have hOpen_pin : ∀ y ∈ annSurfCarrier K,
      (r_fn y = 29 / 64 ∨ r_fn y = 19 / 64) →
      y ∉ S_bad →
      ∃ t ∈ K,
        (t.2.1, t.2.2) ∈ annDirEdges K ∧
        y ∈ segment ℝ t.2.1 t.2.2 ∧
        r_fn ((1 / 2 : ℝ) • (t.2.1 + t.2.2)) = r_fn y := by
    intro y hy_surf hy_ext hy_not_bad
    rcases hy_surf with ⟨t, ht, hy_tri⟩
    obtain ⟨⟨r_aff, hr_aff⟩, ht1_lo, ht1_hi, _, _, _, _⟩ := hTris t ht
    obtain ⟨ht1_mem, ht21_mem, ht22_mem, hseg_sub, hmid_seg⟩ := hTriMem t
    have he_dir : (t.2.1, t.2.2) ∈ annDirEdges K :=
      List.mem_flatMap.mpr ⟨t, ht, by simp⟩
    have ht21_bad : t.2.1 ∈ S_bad :=
      List.mem_flatMap.mpr ⟨t, ht, by simp⟩
    have ht22_bad : t.2.2 ∈ S_bad :=
      List.mem_flatMap.mpr ⟨t, ht, by simp⟩
    have hr_t1_lo : 19 / 64 < r_aff t.1 := by
      have heq : r_fn t.1 = r_aff t.1 := hr_aff ht1_mem
      linarith
    have hr_t1_hi : r_aff t.1 < 29 / 64 := by
      have heq : r_fn t.1 = r_aff t.1 := hr_aff ht1_mem
      linarith
    have hr_t21_bds : 19 / 64 ≤ r_aff t.2.1 ∧ r_aff t.2.1 ≤ 29 / 64 := by
      have hb := hSurfProps t.2.1 ⟨t, ht, ht21_mem⟩
      have heq : r_fn t.2.1 = r_aff t.2.1 := hr_aff ht21_mem
      exact ⟨by linarith [hb.2.1], by linarith [hb.2.2.1]⟩
    have hr_t22_bds : 19 / 64 ≤ r_aff t.2.2 ∧ r_aff t.2.2 ≤ 29 / 64 := by
      have hb := hSurfProps t.2.2 ⟨t, ht, ht22_mem⟩
      have heq : r_fn t.2.2 = r_aff t.2.2 := hr_aff ht22_mem
      exact ⟨by linarith [hb.2.1], by linarith [hb.2.2.1]⟩
    obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hw_sum, hy_comb⟩ := hTriWeights t hy_tri
    have hry_aff : r_fn y = w₀ * r_aff t.1 + w₁ * r_aff t.2.1 + w₂ * r_aff t.2.2 := by
      have heq : r_fn y = r_aff y := hr_aff hy_tri
      rw [heq, ← hy_comb]
      exact hAff3 r_aff t.1 t.2.1 t.2.2 w₀ w₁ w₂ hw_sum
    have hw₀_zero : w₀ = 0 := by
      rcases lt_or_eq_of_le hw₀ with hw₀_pos | hw₀_z
      · exfalso
        rcases hy_ext with hy29 | hy19
        · nlinarith [hr_t21_bds.2, hr_t22_bds.2]
        · nlinarith [hr_t21_bds.1, hr_t22_bds.1]
      · exact hw₀_z.symm
    have hw12_sum : w₁ + w₂ = 1 := by linarith
    have hy_seg_eq : w₁ • t.2.1 + w₂ • t.2.2 = y := by
      rw [← hy_comb, hw₀_zero, zero_smul, zero_add]
    have hy_in_seg : y ∈ segment ℝ t.2.1 t.2.2 :=
      ⟨w₁, w₂, hw₁, hw₂, hw12_sum, hy_seg_eq⟩
    have hw₁_pos : 0 < w₁ := by
      rcases lt_or_eq_of_le hw₁ with hpos | hz
      · exact hpos
      · exfalso
        have hw₂_one : w₂ = 1 := by linarith
        have hy_eq : y = t.2.2 := by
          rw [← hy_seg_eq, ← hz, hw₂_one, zero_smul, one_smul, zero_add]
        exact hy_not_bad (hy_eq ▸ ht22_bad)
    have hw₂_pos : 0 < w₂ := by
      rcases lt_or_eq_of_le hw₂ with hpos | hz
      · exact hpos
      · exfalso
        have hw₁_one : w₁ = 1 := by linarith
        have hy_eq : y = t.2.1 := by
          rw [← hy_seg_eq, ← hz, hw₁_one, one_smul, zero_smul, add_zero]
        exact hy_not_bad (hy_eq ▸ ht21_bad)
    have hry_aff2 : r_fn y = w₁ * r_aff t.2.1 + w₂ * r_aff t.2.2 := by
      rw [hw₀_zero, zero_mul, zero_add] at hry_aff
      exact hry_aff
    have hm_mem : (1 / 2 : ℝ) • (t.2.1 + t.2.2) ∈ annTriSet t := hseg_sub hmid_seg
    have hrm_aff : r_fn ((1 / 2 : ℝ) • (t.2.1 + t.2.2)) =
        (1 / 2 : ℝ) * r_aff t.2.1 + (1 / 2 : ℝ) * r_aff t.2.2 := by
      have heq : r_fn ((1 / 2 : ℝ) • (t.2.1 + t.2.2)) =
          r_aff ((1 / 2 : ℝ) • (t.2.1 + t.2.2)) := hr_aff hm_mem
      rw [heq, smul_add]
      exact hAff2 r_aff t.2.1 t.2.2 (1 / 2) (1 / 2) (by norm_num)
    refine ⟨t, ht, he_dir, hy_in_seg, ?_⟩
    rcases hy_ext with hy29 | hy19
    · have h21_eq : r_aff t.2.1 = 29 / 64 := by nlinarith [hr_t21_bds.2, hr_t22_bds.2]
      have h22_eq : r_aff t.2.2 = 29 / 64 := by nlinarith [hr_t21_bds.2, hr_t22_bds.2]
      rw [hrm_aff, h21_eq, h22_eq, hy29]
      ring
    · have h21_eq : r_aff t.2.1 = 19 / 64 := by nlinarith [hr_t21_bds.1, hr_t22_bds.1]
      have h22_eq : r_aff t.2.2 = 19 / 64 := by nlinarith [hr_t21_bds.1, hr_t22_bds.1]
      rw [hrm_aff, h21_eq, h22_eq, hy19]
      ring

  
  let I_rad : Set ℝ := Set.Icc (63 / 64 : ℝ) (65 / 64)

  have hEsc_out : ∀ m ∈ annSurfCarrier K, r_fn m = 29 / 64 →
      ¬ (∃ ρ₀ > 0, Metric.ball m ρ₀ ⊆ annSubShell V_out O_sub Φ_col) := by
    rintro m hm_surf hm_r ⟨ρ₀, hρ₀, hBall_sub⟩
    obtain ⟨hm_W, _, _, hm_0, hm_1⟩ := hSurfProps m hm_surf
    let u_m : R3 := Φ_col m
    have hu_bdry : u_m ∈ plTorusBdry (29 / 64) := hm_r
    have hβ_um : β_out u_m = m :=
      (hStrict_out m hm_W (by dsimp only [r_fn] at hm_r; linarith)).2
    obtain ⟨hg_cont, hg_one, hg_dist⟩ :=
      hRadProps (29 / 64) (by norm_num) (by norm_num) u_m hu_bdry hm_0 hm_1
    have hMaps_g : Set.MapsTo (sliceRad u_m) I_rad (plTorusShell (7 / 16) (1 / 2)) := by
      intro lam hlam
      have hd := (hg_dist lam (by linarith [hlam.1]) (by linarith [hlam.2])).1
      exact ⟨by linarith [hlam.1], by linarith [hlam.2]⟩
    let f : ℝ → R3 := fun lam => β_out (sliceRad u_m lam)
    have hCont_f : ContinuousOn f I_rad :=
      hCont_βout.comp hg_cont.continuousOn hMaps_g
    have hf_one : f 1 = m := by
      dsimp only [f]
      rw [hg_one, hβ_um]
    obtain ⟨δ, hδ, hCont_δ⟩ :=
      Metric.continuousOn_iff.mp hCont_f 1 ⟨by norm_num, by norm_num⟩ ρ₀ hρ₀
    let ε : ℝ := min (δ / 2) (1 / 64)
    have hε_pos : 0 < ε := lt_min (by linarith) (by norm_num)
    have hε_le1 : ε ≤ δ / 2 := min_le_left _ _
    have hε_le2 : ε ≤ 1 / 64 := min_le_right _ _
    let lam_p : ℝ := 1 + ε
    have hlam_mem : lam_p ∈ I_rad := ⟨by dsimp [lam_p]; linarith, by dsimp [lam_p]; linarith⟩
    have hdist_lam : dist lam_p 1 < δ := by
      rw [Real.dist_eq, show lam_p - 1 = ε by dsimp [lam_p]; ring, abs_of_pos hε_pos]
      linarith
    have hf_ball : f lam_p ∈ Metric.ball m ρ₀ := by
      rw [← hf_one]
      exact hCont_δ lam_p hlam_mem hdist_lam
    have hr_le : plTorusDist (Φ_col (f lam_p)) ≤ 29 / 64 := (hBall_sub hf_ball).2.2
    have hΦ_eq : Φ_col (f lam_p) = sliceRad u_m lam_p := hInv_βout _ (hMaps_g hlam_mem)
    have hr_eq : plTorusDist (Φ_col (f lam_p)) = lam_p * (29 / 64) := by
      rw [hΦ_eq]
      exact (hg_dist lam_p (by linarith [hlam_mem.1]) (by linarith [hlam_mem.2])).1
    dsimp only [lam_p] at hr_eq
    linarith

  have hEsc_in : ∀ m ∈ annSurfCarrier K, r_fn m = 19 / 64 →
      ¬ (∃ ρ₀ > 0, Metric.ball m ρ₀ ⊆ annSubShell V_out O_sub Φ_col) := by
    rintro m hm_surf hm_r ⟨ρ₀, hρ₀, hBall_sub⟩
    obtain ⟨hm_W, _, _, hm_0, hm_1⟩ := hSurfProps m hm_surf
    let u_m : R3 := Φ_col m
    have hu_bdry : u_m ∈ plTorusBdry (19 / 64) := hm_r
    have hβ_um : β_in u_m = m :=
      (hStrict_in m hm_W (by dsimp only [r_fn] at hm_r; linarith)).2
    obtain ⟨hg_cont, hg_one, hg_dist⟩ :=
      hRadProps (19 / 64) (by norm_num) (by norm_num) u_m hu_bdry hm_0 hm_1
    have hMaps_g : Set.MapsTo (sliceRad u_m) I_rad (plTorusShell (1 / 4) (5 / 16)) := by
      intro lam hlam
      have hd := (hg_dist lam (by linarith [hlam.1]) (by linarith [hlam.2])).1
      exact ⟨by linarith [hlam.1], by linarith [hlam.2]⟩
    let f : ℝ → R3 := fun lam => β_in (sliceRad u_m lam)
    have hCont_f : ContinuousOn f I_rad :=
      hCont_βin.comp hg_cont.continuousOn hMaps_g
    have hf_one : f 1 = m := by
      dsimp only [f]
      rw [hg_one, hβ_um]
    obtain ⟨δ, hδ, hCont_δ⟩ :=
      Metric.continuousOn_iff.mp hCont_f 1 ⟨by norm_num, by norm_num⟩ ρ₀ hρ₀
    let ε : ℝ := min (δ / 2) (1 / 64)
    have hε_pos : 0 < ε := lt_min (by linarith) (by norm_num)
    have hε_le1 : ε ≤ δ / 2 := min_le_left _ _
    have hε_le2 : ε ≤ 1 / 64 := min_le_right _ _
    let lam_m : ℝ := 1 - ε
    have hlam_mem : lam_m ∈ I_rad := ⟨by dsimp [lam_m]; linarith, by dsimp [lam_m]; linarith⟩
    have hdist_lam : dist lam_m 1 < δ := by
      rw [Real.dist_eq, show lam_m - 1 = -ε by dsimp [lam_m]; ring, abs_neg, abs_of_pos hε_pos]
      linarith
    have hf_ball : f lam_m ∈ Metric.ball m ρ₀ := by
      rw [← hf_one]
      exact hCont_δ lam_m hlam_mem hdist_lam
    have hr_ge : 19 / 64 ≤ plTorusDist (Φ_col (f lam_m)) := (hBall_sub hf_ball).2.1
    have hΦ_eq : Φ_col (f lam_m) = sliceRad u_m lam_m := hInv_βin _ (hMaps_g hlam_mem)
    have hr_eq : plTorusDist (Φ_col (f lam_m)) = lam_m * (19 / 64) := by
      rw [hΦ_eq]
      exact (hg_dist lam_m (by linarith [hlam_mem.1]) (by linarith [hlam_mem.2])).1
    dsimp only [lam_m] at hr_eq
    linarith

  
  have hCurve_cl : ∀ (h : ℝ → R3),
      ContinuousOn h (Set.Icc (0 : ℝ) 1) →
      Set.InjOn h (Set.Icc (0 : ℝ) 1) →
      (∀ s ∈ Set.Ioo (0 : ℝ) 1, h s ∉ S_bad → h s ∈ annBdryCarrier K) →
      h 0 ∈ annBdryCarrier K := by
    intro h hCont hInj hGood
    rw [← hCl_bdry.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨δ, hδ, hBall⟩ :=
      Metric.continuousOn_iff.mp hCont 0 ⟨le_rfl, zero_le_one⟩ ε hε
    let η : ℝ := min δ 1
    have hη_pos : 0 < η := lt_min hδ zero_lt_one
    have hη_le_δ : η ≤ δ := min_le_left δ 1
    have hη_le_1 : η ≤ 1 := min_le_right δ 1
    let A : Set ℝ := {s : ℝ | s ∈ Set.Ioo (0 : ℝ) η ∧ h s ∈ S_bad}
    have hA_sub : A ⊆ Set.Icc (0 : ℝ) 1 :=
      fun s hs => ⟨le_of_lt hs.1.1, le_trans (le_of_lt hs.1.2) hη_le_1⟩
    have hFinA : A.Finite :=
      Set.Finite.of_injOn (fun s hs => hs.2) (hInj.mono hA_sub) hFin_bad
    obtain ⟨s₀, hs₀_Ioo, hs₀_notA⟩ := ((Set.Ioo_infinite hη_pos).sdiff hFinA).nonempty
    have hs₀_not_bad : h s₀ ∉ S_bad := fun hbad => hs₀_notA ⟨hs₀_Ioo, hbad⟩
    have hs₀_01 : s₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs₀_Ioo.1, lt_of_lt_of_le hs₀_Ioo.2 hη_le_1⟩
    have hs₀_Icc : s₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hs₀_01.1, le_of_lt hs₀_01.2⟩
    have hdist_s₀ : dist s₀ 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs₀_01.1]
      exact lt_of_lt_of_le hs₀_Ioo.2 hη_le_δ
    refine ⟨h s₀, hGood s₀ hs₀_01 hs₀_not_bad, ?_⟩
    rw [dist_comm]
    exact hBall s₀ hs₀_Icc hdist_s₀

  
  refine Set.Subset.antisymm ?_ ?_
  · 
    rintro y ⟨e, he_bdry, hy_seg⟩
    obtain ⟨he_dir, he_not_rev⟩ := (hMemBdryEdges e).mp he_bdry
    rcases List.mem_flatMap.mp he_dir with ⟨t, ht, he_tri⟩
    obtain ⟨⟨r_aff, hr_aff⟩, _, _, hrev1, hrev2, hmid_imp, _⟩ := hTris t ht
    obtain ⟨_, ht21_mem, ht22_mem, hseg_sub, hmid_seg⟩ := hTriMem t
    have he_eq : e = (t.2.1, t.2.2) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he_tri
      rcases he_tri with rfl | rfl | rfl
      · exfalso; exact he_not_rev hrev1
      · rfl
      · exfalso; exact he_not_rev hrev2
    subst he_eq
    have hy_tri : y ∈ annTriSet t := hseg_sub hy_seg
    have hy_surf : y ∈ annSurfCarrier K := ⟨t, ht, hy_tri⟩
    obtain ⟨hy_W, _, _, hy_0, hy_1⟩ := hSurfProps y hy_surf
    let m : R3 := (1 / 2 : ℝ) • (t.2.1 + t.2.2)
    have hm_tri : m ∈ annTriSet t := hseg_sub hmid_seg
    have hm_bds := hSurfProps m ⟨t, ht, hm_tri⟩
    have hr_t21_bds : 19 / 64 ≤ r_aff t.2.1 ∧ r_aff t.2.1 ≤ 29 / 64 := by
      have hb := hSurfProps t.2.1 ⟨t, ht, ht21_mem⟩
      have heq : r_fn t.2.1 = r_aff t.2.1 := hr_aff ht21_mem
      exact ⟨by linarith [hb.2.1], by linarith [hb.2.2.1]⟩
    have hr_t22_bds : 19 / 64 ≤ r_aff t.2.2 ∧ r_aff t.2.2 ≤ 29 / 64 := by
      have hb := hSurfProps t.2.2 ⟨t, ht, ht22_mem⟩
      have heq : r_fn t.2.2 = r_aff t.2.2 := hr_aff ht22_mem
      exact ⟨by linarith [hb.2.1], by linarith [hb.2.2.1]⟩
    have hrm_eq_aff : r_fn m = r_aff m := hr_aff hm_tri
    have hrm_avg : r_aff m = (1 / 2 : ℝ) * r_aff t.2.1 + (1 / 2 : ℝ) * r_aff t.2.2 := by
      dsimp only [m]
      rw [smul_add]
      exact hAff2 r_aff t.2.1 t.2.2 (1 / 2) (1 / 2) (by norm_num)
    have hnot_mid : ¬ (19 / 64 < r_fn m ∧ r_fn m < 29 / 64) :=
      fun h_open => he_not_rev (hmid_imp h_open)
    have hm_ext : r_aff m = 29 / 64 ∨ r_aff m = 19 / 64 := by
      by_contra hneither
      push_neg at hneither
      have hgt : 19 / 64 < r_fn m :=
        lt_of_le_of_ne hm_bds.2.1 (by rw [hrm_eq_aff]; exact hneither.2.symm)
      have hlt : r_fn m < 29 / 64 :=
        lt_of_le_of_ne hm_bds.2.2.1 (by rw [hrm_eq_aff]; exact hneither.1)
      exact hnot_mid ⟨hgt, hlt⟩
    rcases hy_seg with ⟨u_w, v_w, _, _, huv_sum, hy_comb⟩
    dsimp only at hy_comb
    have hry_aff : r_fn y = u_w * r_aff t.2.1 + v_w * r_aff t.2.2 := by
      have heq : r_fn y = r_aff y := hr_aff hy_tri
      rw [heq, ← hy_comb]
      exact hAff2 r_aff t.2.1 t.2.2 u_w v_w huv_sum
    rcases hm_ext with hm29 | hm19
    · have h21_eq : r_aff t.2.1 = 29 / 64 := by linarith [hr_t21_bds.2, hr_t22_bds.2]
      have h22_eq : r_aff t.2.2 = 29 / 64 := by linarith [hr_t21_bds.2, hr_t22_bds.2]
      have hry29 : plTorusDist (Φ_col y) = 29 / 64 := by
        change r_fn y = 29 / 64
        rw [hry_aff, h21_eq, h22_eq]
        calc u_w * (29 / 64) + v_w * (29 / 64) = (u_w + v_w) * (29 / 64) := by ring
          _ = 29 / 64 := by rw [huv_sum, one_mul]
      left
      exact ⟨Φ_col y, ⟨hry29, hy_0, hy_1⟩, (hStrict_out y hy_W (by linarith)).2⟩
    · have h21_eq : r_aff t.2.1 = 19 / 64 := by linarith [hr_t21_bds.1, hr_t22_bds.1]
      have h22_eq : r_aff t.2.2 = 19 / 64 := by linarith [hr_t21_bds.1, hr_t22_bds.1]
      have hry19 : plTorusDist (Φ_col y) = 19 / 64 := by
        change r_fn y = 19 / 64
        rw [hry_aff, h21_eq, h22_eq]
        calc u_w * (19 / 64) + v_w * (19 / 64) = (u_w + v_w) * (19 / 64) := by ring
          _ = 19 / 64 := by rw [huv_sum, one_mul]
      right
      exact ⟨Φ_col y, ⟨hry19, hy_0, hy_1⟩, (hStrict_in y hy_W (by linarith)).2⟩
  · 
    rintro y (⟨u, ⟨hu_bdry, hu0, hu1⟩, rfl⟩ | ⟨v, ⟨hv_bdry, hv0, hv1⟩, rfl⟩)
    · obtain ⟨γ, hCont_γ, hInj_γ, hγ0, hγ_mem⟩ :=
        hSlideCurve (29 / 64) (by norm_num) (by norm_num) u hu_bdry hu0 hu1
      have hMaps_γ : Set.MapsTo γ (Set.Icc (0 : ℝ) 1) (plTorusShell (7 / 16) (1 / 2)) := by
        intro s hs
        have hd : plTorusDist (γ s) = 29 / 64 := (hγ_mem s hs).1
        exact ⟨by linarith, by linarith⟩
      let h : ℝ → R3 := fun s => β_out (γ s)
      have h0_eq : h 0 = β_out u := by dsimp only [h]; rw [hγ0]
      rw [← h0_eq]
      refine hCurve_cl h
        (hCont_βout.comp hCont_γ.continuousOn hMaps_γ)
        (hInj_βout.comp hInj_γ.injOn hMaps_γ) ?_
      intro s hs hs_not_bad
      have hs_Icc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hs.1, le_of_lt hs.2⟩
      obtain ⟨hγs_bdry, hγs0, hγs1⟩ := hγ_mem s hs_Icc
      have hγs_sh : γ s ∈ plTorusShell (7 / 16) (1 / 2) := hMaps_γ hs_Icc
      have hhs_W : h s ∈ V_out \ O_sub := hMaps_βout hγs_sh
      have hΦ_hs : Φ_col (h s) = γ s := hInv_βout (γ s) hγs_sh
      have hhs_r : r_fn (h s) = 29 / 64 := by
        dsimp only [r_fn]
        rw [hΦ_hs]
        exact hγs_bdry
      have hhs_surf : h s ∈ annSurfCarrier K := by
        rw [hCarrier]
        refine ⟨⟨hhs_W, by linarith [hhs_r], by linarith [hhs_r]⟩, ?_, ?_⟩
        · rw [hΦ_hs]; exact hγs0
        · rw [hΦ_hs]; exact hγs1
      obtain ⟨t, ht, he_dir, hhs_seg, hm_r⟩ :=
        hOpen_pin (h s) hhs_surf (Or.inl hhs_r) hs_not_bad
      obtain ⟨_, _, _, hseg_sub, hmid_seg⟩ := hTriMem t
      have hm_surf : (1 / 2 : ℝ) • (t.2.1 + t.2.2) ∈ annSurfCarrier K :=
        ⟨t, ht, hseg_sub hmid_seg⟩
      have hnot_rev : (t.2.2, t.2.1) ∉ annDirEdges K := fun hrev =>
        hEsc_out _ hm_surf (hm_r.trans hhs_r) ((hTris t ht).2.2.2.2.2.2 hrev)
      exact ⟨(t.2.1, t.2.2), (hMemBdryEdges (t.2.1, t.2.2)).mpr ⟨he_dir, hnot_rev⟩, hhs_seg⟩
    · obtain ⟨γ, hCont_γ, hInj_γ, hγ0, hγ_mem⟩ :=
        hSlideCurve (19 / 64) (by norm_num) (by norm_num) v hv_bdry hv0 hv1
      have hMaps_γ : Set.MapsTo γ (Set.Icc (0 : ℝ) 1) (plTorusShell (1 / 4) (5 / 16)) := by
        intro s hs
        have hd : plTorusDist (γ s) = 19 / 64 := (hγ_mem s hs).1
        exact ⟨by linarith, by linarith⟩
      let h : ℝ → R3 := fun s => β_in (γ s)
      have h0_eq : h 0 = β_in v := by dsimp only [h]; rw [hγ0]
      rw [← h0_eq]
      refine hCurve_cl h
        (hCont_βin.comp hCont_γ.continuousOn hMaps_γ)
        (hInj_βin.comp hInj_γ.injOn hMaps_γ) ?_
      intro s hs hs_not_bad
      have hs_Icc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hs.1, le_of_lt hs.2⟩
      obtain ⟨hγs_bdry, hγs0, hγs1⟩ := hγ_mem s hs_Icc
      have hγs_sh : γ s ∈ plTorusShell (1 / 4) (5 / 16) := hMaps_γ hs_Icc
      have hhs_W : h s ∈ V_out \ O_sub := hMaps_βin hγs_sh
      have hΦ_hs : Φ_col (h s) = γ s := hInv_βin (γ s) hγs_sh
      have hhs_r : r_fn (h s) = 19 / 64 := by
        dsimp only [r_fn]
        rw [hΦ_hs]
        exact hγs_bdry
      have hhs_surf : h s ∈ annSurfCarrier K := by
        rw [hCarrier]
        refine ⟨⟨hhs_W, by linarith [hhs_r], by linarith [hhs_r]⟩, ?_, ?_⟩
        · rw [hΦ_hs]; exact hγs0
        · rw [hΦ_hs]; exact hγs1
      obtain ⟨t, ht, he_dir, hhs_seg, hm_r⟩ :=
        hOpen_pin (h s) hhs_surf (Or.inr hhs_r) hs_not_bad
      obtain ⟨_, _, _, hseg_sub, hmid_seg⟩ := hTriMem t
      have hm_surf : (1 / 2 : ℝ) • (t.2.1 + t.2.2) ∈ annSurfCarrier K :=
        ⟨t, ht, hseg_sub hmid_seg⟩
      have hnot_rev : (t.2.2, t.2.1) ∉ annDirEdges K := fun hrev =>
        hEsc_in _ hm_surf (hm_r.trans hhs_r) ((hTris t ht).2.2.2.2.2.2 hrev)
      exact ⟨(t.2.1, t.2.2), (hMemBdryEdges (t.2.1, t.2.2)).mpr ⟨he_dir, hnot_rev⟩, hhs_seg⟩


theorem interior_slice_vertex_punctured_witness (V_out O_sub : Set R3) (σ_ori : ℝ) (Φ_col : R3 → R3)
    (R_box : ℝ) (planes : List (R3 × ℝ)) (sigs_W sigs_mid : List (List Bool))
    (c : ℝ) (stars : List (List Bool × R3 × List R3)) (q : R3) (δ₁ : ℝ)
    (hCont_Φcol : ContinuousOn Φ_col (V_out \ O_sub))
    (hMaps_Φcol : Set.MapsTo Φ_col (V_out \ O_sub) (plTorusShell (1 / 4) (1 / 2)))
    (hArr : IsAdaptedSubShellArrangement V_out O_sub σ_ori Φ_col R_box planes sigs_W sigs_mid)
    (hc_Ioo : c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64))
    (hc_gen : ∀ v ∈ pullbackArrVerts R_box planes, (Φ_col v) 1 ≠ c)
    (hBundle : IsActiveArrangementStarBundle V_out O_sub σ_ori Φ_col R_box planes sigs_mid c stars)
    (hq_star : ∃ s₀ ∈ stars, q ∈ s₀.2.2)
    (hq_int : 19 / 64 < plTorusDist (Φ_col q) ∧ plTorusDist (Φ_col q) < 29 / 64)
    (hδ₁ : 0 < δ₁) :
    ∃ Z : Set R3,
      IsPreconnected Z ∧
      Z ⊆ (annSurfCarrier (starsTriList stars) ∩ Metric.ball q δ₁) \ {q} ∧
      (∀ s ∈ stars, q ∈ s.2.2 → (Z ∩ annSurfCarrier (pullbackStarTris s.2.1 s.2.2)).Nonempty) :=
by
  classical
  let _ := hMaps_Φcol
  have hInner3 : ∀ a b : R3, inner ℝ a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
    intro a b
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    change b 0 * a 0 + b 1 * a 1 + b 2 * a 2 = a 0 * b 0 + a 1 * b 1 + a 2 * b 2
    ring
  have hCross_orth_left : ∀ a b : R3, inner ℝ (crossR3 a b) a = 0 := by
    intro a b
    rw [hInner3]
    change (a 1 * b 2 - a 2 * b 1) * a 0 + (a 2 * b 0 - a 0 * b 2) * a 1 +
      (a 0 * b 1 - a 1 * b 0) * a 2 = 0
    ring
  have hCross_orth_right : ∀ a b : R3, inner ℝ (crossR3 a b) b = 0 := by
    intro a b
    rw [hInner3]
    change (a 1 * b 2 - a 2 * b 1) * b 0 + (a 2 * b 0 - a 0 * b 2) * b 1 +
      (a 0 * b 1 - a 1 * b 0) * b 2 = 0
    ring
  have hCross_norm : ∀ a b : R3,
      inner ℝ (crossR3 a b) (crossR3 a b) = inner ℝ a a * inner ℝ b b - inner ℝ a b ^ 2 := by
    intro a b
    rw [hInner3, hInner3 a a, hInner3 b b, hInner3 a b]
    change (a 1 * b 2 - a 2 * b 1) * (a 1 * b 2 - a 2 * b 1) +
      (a 2 * b 0 - a 0 * b 2) * (a 2 * b 0 - a 0 * b 2) +
      (a 0 * b 1 - a 1 * b 0) * (a 0 * b 1 - a 1 * b 0) = _
    ring
  have hInner_cross_det : ∀ w a b : R3, inner ℝ w (crossR3 a b) = det3Vec a b w := by
    intro w a b
    rw [hInner3]
    dsimp only [det3Vec]
    change w 0 * (a 1 * b 2 - a 2 * b 1) + w 1 * (a 2 * b 0 - a 0 * b 2) +
      w 2 * (a 0 * b 1 - a 1 * b 0) = _
    ring
  have hCramer : ∀ a b d x : R3,
      (det3Vec a b d) • x =
        inner ℝ a x • crossR3 b d + inner ℝ b x • crossR3 d a + inner ℝ d x • crossR3 a b := by
    intro a b d x
    rw [hInner3 a x, hInner3 b x, hInner3 d x]
    dsimp only [det3Vec]
    ext i
    fin_cases i <;> simp [crossR3, BraidClosure.mkR3] <;> ring
  have hOrthoExpand : ∀ u v w : R3,
      (inner ℝ u u * inner ℝ v v - inner ℝ u v ^ 2) • w =
        (inner ℝ v v * inner ℝ w u - inner ℝ u v * inner ℝ w v) • u +
        (inner ℝ u u * inner ℝ w v - inner ℝ u v * inner ℝ w u) • v +
        inner ℝ w (crossR3 u v) • crossR3 u v := by
    intro u v w
    rw [hInner3 u u, hInner3 v v, hInner3 u v, hInner3 w u, hInner3 w v, hInner3 w (crossR3 u v)]
    ext i
    fin_cases i <;> simp [crossR3, BraidClosure.mkR3] <;> ring

  let e₀ : R3 := BraidClosure.mkR3 1 0 0
  let e₁ : R3 := BraidClosure.mkR3 0 1 0
  let e₂ : R3 := BraidClosure.mkR3 0 0 1
  have hx_decomp : ∀ x : R3, x = x 0 • e₀ + x 1 • e₁ + x 2 • e₂ := by
    intro x
    ext i
    fin_cases i <;> simp [e₀, e₁, e₂, BraidClosure.mkR3]
  have hGrad_inner : ∀ (L : R3 →ₗ[ℝ] R3) (x : R3),
      inner ℝ (gradCoord1 L) x = (L x) 1 := by
    intro L x
    rw [hInner3]
    have hLx : (L x) 1 = x 0 * (L e₀) 1 + x 1 * (L e₁) 1 + x 2 * (L e₂) 1 := by
      conv_lhs => rw [hx_decomp x]
      simp [map_add, map_smul]
    rw [hLx]
    change (L e₀) 1 * x 0 + (L e₁) 1 * x 1 + (L e₂) 1 * x 2 = _
    ring
  have hAff_coord1_eq : ∀ (A : R3 →ᵃ[ℝ] R3) (y : R3),
      (A y) 1 = inner ℝ (gradCoord1 A.linear) y + (A 0) 1 := by
    intro A y
    rw [hGrad_inner A.linear y]
    have hsub : A y - A 0 = A.linear (y - 0) := (AffineMap.linear_apply_vsub A y 0).symm
    have hsub1 := congrArg (fun v : R3 => v 1) hsub
    simp only [sub_zero] at hsub1
    change (A y) 1 - (A 0) 1 = (A.linear y) 1 at hsub1
    linarith
  have hAff_shift1 : ∀ (A : R3 →ᵃ[ℝ] R3) (x v : R3) (τ : ℝ),
      (A (x + τ • v)) 1 = (A x) 1 + τ * inner ℝ (gradCoord1 A.linear) v := by
    intro A x v τ
    rw [hAff_coord1_eq A (x + τ • v), hAff_coord1_eq A x, inner_add_right, inner_smul_right]
    ring

  have hS1 : ∀ (u : R3) (δ₂ : ℝ), u ≠ 0 → 0 < δ₂ →
      ∃ (φ : ℝ × ℝ → R3) (r₂ : ℝ),
        0 < r₂ ∧
        Continuous φ ∧
        IsPreconnected {p : ℝ × ℝ | |p.1| < r₂ ∧ |p.2| < r₂ ∧ p ≠ (0, 0)} ∧
        (∀ p : ℝ × ℝ, |p.1| < r₂ ∧ |p.2| < r₂ ∧ p ≠ (0, 0) →
          φ p ∈ Metric.ball q δ₂ ∧ ∀ τ : ℝ, φ p + τ • u ≠ q) ∧
        (∀ w : R3, w ≠ 0 → inner ℝ w u = 0 →
          ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ t : ℝ, φ (t * a, t * b) = q + t • w) := by
    intro u δ₂ hu hδ₂
    let v₁ : R3 := if crossR3 u e₀ ≠ 0 then crossR3 u e₀ else crossR3 u e₁
    let v₂ : R3 := crossR3 u v₁
    have hv₁_nz : v₁ ≠ 0 := by
      by_cases hc0 : crossR3 u e₀ = 0
      · have hv₁_eq : v₁ = crossR3 u e₁ := by simp [v₁, hc0]
        rw [hv₁_eq]
        intro hc1
        have hu2 : u 2 = 0 := by
          have h1 := congrArg (fun z : R3 => z 1) hc0
          change u 2 * 1 - u 0 * 0 = 0 at h1
          linarith
        have hu1 : u 1 = 0 := by
          have h2 := congrArg (fun z : R3 => z 2) hc0
          change u 0 * 0 - u 1 * 1 = 0 at h2
          linarith
        have hu0 : u 0 = 0 := by
          have h2 := congrArg (fun z : R3 => z 2) hc1
          change u 0 * 1 - u 1 * 0 = 0 at h2
          linarith
        apply hu
        ext i
        fin_cases i
        · exact hu0
        · exact hu1
        · exact hu2
      · simp [v₁, hc0]
    have hv₁_orth_u : inner ℝ v₁ u = 0 := by
      dsimp only [v₁]
      split_ifs
      · exact hCross_orth_left u e₀
      · exact hCross_orth_left u e₁
    have hu_orth_v₁ : inner ℝ u v₁ = 0 := by
      rw [real_inner_comm]
      exact hv₁_orth_u
    have hv₂_orth_u : inner ℝ v₂ u = 0 := hCross_orth_left u v₁
    have hv₂_orth_v₁ : inner ℝ v₂ v₁ = 0 := hCross_orth_right u v₁
    have hu_pos : 0 < inner ℝ u u := real_inner_self_pos.mpr hu
    have hv₁_pos : 0 < inner ℝ v₁ v₁ := real_inner_self_pos.mpr hv₁_nz
    have hv₂_sq_eq : inner ℝ v₂ v₂ = inner ℝ u u * inner ℝ v₁ v₁ := by
      dsimp only [v₂]
      rw [hCross_norm u v₁, hu_orth_v₁]
      ring
    have hv₂_pos : 0 < inner ℝ v₂ v₂ := by
      rw [hv₂_sq_eq]
      exact mul_pos hu_pos hv₁_pos
    let φ : ℝ × ℝ → R3 := fun p => q + p.1 • v₁ + p.2 • v₂
    let denom : ℝ := ‖v₁‖ + ‖v₂‖ + 1
    have hdenom_pos : 0 < denom := by
      dsimp only [denom]
      linarith [norm_nonneg v₁, norm_nonneg v₂]
    let r₂ : ℝ := δ₂ / denom
    have hr₂ : 0 < r₂ := div_pos hδ₂ hdenom_pos
    have hCont_φ : Continuous φ :=
      (continuous_const.add (continuous_fst.smul continuous_const)).add
        (continuous_snd.smul continuous_const)
    have hPre_Sq : IsPreconnected {p : ℝ × ℝ | |p.1| < r₂ ∧ |p.2| < r₂ ∧ p ≠ (0, 0)} := by
      let R_E : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < r₂ ∧ -r₂ < p.2 ∧ p.2 < r₂}
      let R_N : Set (ℝ × ℝ) := {p | -r₂ < p.1 ∧ p.1 < r₂ ∧ 0 < p.2 ∧ p.2 < r₂}
      let R_W : Set (ℝ × ℝ) := {p | -r₂ < p.1 ∧ p.1 < 0 ∧ -r₂ < p.2 ∧ p.2 < r₂}
      let R_S : Set (ℝ × ℝ) := {p | -r₂ < p.1 ∧ p.1 < r₂ ∧ -r₂ < p.2 ∧ p.2 < 0}
      have hBoxConv : ∀ a₁ b₁ a₂ b₂ : ℝ,
          Convex ℝ {p : ℝ × ℝ | a₁ < p.1 ∧ p.1 < b₁ ∧ a₂ < p.2 ∧ p.2 < b₂} := by
        intro a₁ b₁ a₂ b₂ x hx y hy α β hα hβ hαβ
        have hLo : ∀ {a c₀ d₀ : ℝ}, a < c₀ → a < d₀ → a < α * c₀ + β * d₀ := by
          intro a c₀ d₀ hc₀ hd₀
          calc a = (α + β) * a := by rw [hαβ, one_mul]
            _ = α * a + β * a := by ring
            _ < α * c₀ + β * d₀ := by
              rcases eq_or_lt_of_le hα with rfl | hα_pos
              · have hβ1 : β = 1 := by linarith
                subst hβ1; linarith
              · nlinarith
        have hHi : ∀ {b c₀ d₀ : ℝ}, c₀ < b → d₀ < b → α * c₀ + β * d₀ < b := by
          intro b c₀ d₀ hc₀ hd₀
          calc α * c₀ + β * d₀ < α * b + β * b := by
                rcases eq_or_lt_of_le hα with rfl | hα_pos
                · have hβ1 : β = 1 := by linarith
                  subst hβ1; linarith
                · nlinarith
            _ = (α + β) * b := by ring
            _ = b := by rw [hαβ, one_mul]
        rcases hx with ⟨hx1a, hx1b, hx2a, hx2b⟩
        rcases hy with ⟨hy1a, hy1b, hy2a, hy2b⟩
        exact ⟨hLo hx1a hy1a, hHi hx1b hy1b, hLo hx2a hy2a, hHi hx2b hy2b⟩
      have hPE : IsPreconnected R_E := (hBoxConv _ _ _ _).isPreconnected
      have hPN : IsPreconnected R_N := (hBoxConv _ _ _ _).isPreconnected
      have hPW : IsPreconnected R_W := (hBoxConv _ _ _ _).isPreconnected
      have hPS : IsPreconnected R_S := (hBoxConv _ _ _ _).isPreconnected
      have hEN : IsPreconnected (R_E ∪ R_N) := by
        refine hPE.union (r₂ / 2, r₂ / 2) ?_ ?_ hPN
        · exact ⟨by linarith, by linarith, by linarith, by linarith⟩
        · exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      have hENW : IsPreconnected ((R_E ∪ R_N) ∪ R_W) := by
        refine hEN.union (-(r₂ / 2), r₂ / 2) ?_ ?_ hPW
        · exact Or.inr ⟨by linarith, by linarith, by linarith, by linarith⟩
        · exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      have hENWS : IsPreconnected (((R_E ∪ R_N) ∪ R_W) ∪ R_S) := by
        refine hENW.union (-(r₂ / 2), -(r₂ / 2)) ?_ ?_ hPS
        · exact Or.inr ⟨by linarith, by linarith, by linarith, by linarith⟩
        · exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      have hSq_eq : {p : ℝ × ℝ | |p.1| < r₂ ∧ |p.2| < r₂ ∧ p ≠ (0, 0)} =
          (((R_E ∪ R_N) ∪ R_W) ∪ R_S) := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_union, R_E, R_N, R_W, R_S]
        constructor
        · rintro ⟨hp1, hp2, hp_ne⟩
          rcases abs_lt.mp hp1 with ⟨h1lo, h1hi⟩
          rcases abs_lt.mp hp2 with ⟨h2lo, h2hi⟩
          by_cases h10 : p.1 = 0
          · have h20 : p.2 ≠ 0 := by
              intro h20
              exact hp_ne (Prod.ext h10 h20)
            rcases lt_or_gt_of_ne h20 with h2neg | h2pos
            · exact Or.inr ⟨h1lo, h1hi, h2lo, h2neg⟩
            · exact Or.inl (Or.inl (Or.inr ⟨h1lo, h1hi, h2pos, h2hi⟩))
          · rcases lt_or_gt_of_ne h10 with h1neg | h1pos
            · exact Or.inl (Or.inr ⟨h1lo, h1neg, h2lo, h2hi⟩)
            · exact Or.inl (Or.inl (Or.inl ⟨h1pos, h1hi, h2lo, h2hi⟩))
        · rintro (((hE | hN) | hW) | hS)
          · rcases hE with ⟨h1a, h1b, h2a, h2b⟩
            exact ⟨abs_lt.mpr ⟨by linarith, h1b⟩, abs_lt.mpr ⟨h2a, h2b⟩,
              fun h => by have := congrArg Prod.fst h; dsimp at this; linarith⟩
          · rcases hN with ⟨h1a, h1b, h2a, h2b⟩
            exact ⟨abs_lt.mpr ⟨h1a, h1b⟩, abs_lt.mpr ⟨by linarith, h2b⟩,
              fun h => by have := congrArg Prod.snd h; dsimp at this; linarith⟩
          · rcases hW with ⟨h1a, h1b, h2a, h2b⟩
            exact ⟨abs_lt.mpr ⟨h1a, by linarith⟩, abs_lt.mpr ⟨h2a, h2b⟩,
              fun h => by have := congrArg Prod.fst h; dsimp at this; linarith⟩
          · rcases hS with ⟨h1a, h1b, h2a, h2b⟩
            exact ⟨abs_lt.mpr ⟨h1a, h1b⟩, abs_lt.mpr ⟨h2a, by linarith⟩,
              fun h => by have := congrArg Prod.snd h; dsimp at this; linarith⟩
      rw [hSq_eq]
      exact hENWS
    refine ⟨φ, r₂, hr₂, hCont_φ, hPre_Sq, ?_, ?_⟩
    · rintro p ⟨hp1, hp2, hp_ne⟩
      let d : R3 := p.1 • v₁ + p.2 • v₂
      have hφ_sub : φ p - q = d := by
        dsimp only [φ, d]
        abel
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, hφ_sub]
        have htri : ‖d‖ ≤ |p.1| * ‖v₁‖ + |p.2| * ‖v₂‖ := by
          dsimp only [d]
          calc ‖p.1 • v₁ + p.2 • v₂‖
              ≤ ‖p.1 • v₁‖ + ‖p.2 • v₂‖ := norm_add_le _ _
            _ = |p.1| * ‖v₁‖ + |p.2| * ‖v₂‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        have hle1 : |p.1| * ‖v₁‖ ≤ r₂ * ‖v₁‖ :=
          mul_le_mul_of_nonneg_right (le_of_lt hp1) (norm_nonneg v₁)
        have hle2 : |p.2| * ‖v₂‖ ≤ r₂ * ‖v₂‖ :=
          mul_le_mul_of_nonneg_right (le_of_lt hp2) (norm_nonneg v₂)
        have hlt_denom : r₂ * (‖v₁‖ + ‖v₂‖) < δ₂ := by
          calc r₂ * (‖v₁‖ + ‖v₂‖) < r₂ * denom := by
                dsimp only [denom]; nlinarith [hr₂]
            _ = δ₂ := div_mul_cancel₀ δ₂ (ne_of_gt hdenom_pos)
        linarith
      · intro τ hEq
        have hd_tau : d + τ • u = 0 := by
          have hsub : (φ p + τ • u) - q = 0 := by rw [hEq, sub_self]
          calc d + τ • u = (φ p - q) + τ • u := by rw [hφ_sub]
            _ = (φ p + τ • u) - q := by abel
            _ = 0 := hsub
        have hd_orth_u : inner ℝ u d = 0 := by
          dsimp only [d]
          rw [inner_add_right, inner_smul_right, inner_smul_right,
            hu_orth_v₁, real_inner_comm v₂ u, hv₂_orth_u]
          ring
        have hd_nz : d ≠ 0 := by
          intro hd0
          have hp1_0 : p.1 = 0 := by
            have hiv1 : inner ℝ d v₁ = 0 := by rw [hd0, inner_zero_left]
            dsimp only [d] at hiv1
            rw [inner_add_left, inner_smul_left, inner_smul_left, hv₂_orth_v₁] at hiv1
            change p.1 * inner ℝ v₁ v₁ + p.2 * 0 = 0 at hiv1
            nlinarith [hv₁_pos]
          have hp2_0 : p.2 = 0 := by
            have hiv2 : inner ℝ d v₂ = 0 := by rw [hd0, inner_zero_left]
            dsimp only [d] at hiv2
            rw [inner_add_left, inner_smul_left, inner_smul_left,
              real_inner_comm v₂ v₁, hv₂_orth_v₁] at hiv2
            change p.1 * 0 + p.2 * inner ℝ v₂ v₂ = 0 at hiv2
            nlinarith [hv₂_pos]
          exact hp_ne (Prod.ext hp1_0 hp2_0)
        have hd_pos : 0 < inner ℝ d d := real_inner_self_pos.mpr hd_nz
        have h0_eq : inner ℝ (d + τ • u) d = 0 := by rw [hd_tau, inner_zero_left]
        rw [inner_add_left, inner_smul_left, hd_orth_u] at h0_eq
        change inner ℝ d d + τ * 0 = 0 at h0_eq
        linarith
    · intro w hw_nz hw_orth
      let a : ℝ := inner ℝ w v₁ / inner ℝ v₁ v₁
      let b : ℝ := inner ℝ w v₂ / inner ℝ v₂ v₂
      have hw_eq : w = a • v₁ + b • v₂ := by
        have hexp := hOrthoExpand u v₁ w
        change (inner ℝ u u * inner ℝ v₁ v₁ - inner ℝ u v₁ ^ 2) • w =
          (inner ℝ v₁ v₁ * inner ℝ w u - inner ℝ u v₁ * inner ℝ w v₁) • u +
          (inner ℝ u u * inner ℝ w v₁ - inner ℝ u v₁ * inner ℝ w u) • v₁ +
          inner ℝ w v₂ • v₂ at hexp
        rw [hu_orth_v₁, hw_orth, ← hv₂_sq_eq] at hexp
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
          mul_zero, zero_mul, zero_smul, zero_add] at hexp
        have hv₂_ne : inner ℝ v₂ v₂ ≠ 0 := ne_of_gt hv₂_pos
        have hv₁_ne : inner ℝ v₁ v₁ ≠ 0 := ne_of_gt hv₁_pos
        have hu_ne : inner ℝ u u ≠ 0 := ne_of_gt hu_pos
        calc w = (inner ℝ v₂ v₂)⁻¹ • (inner ℝ v₂ v₂ • w) := (inv_smul_smul₀ hv₂_ne w).symm
          _ = (inner ℝ v₂ v₂)⁻¹ • ((inner ℝ u u * inner ℝ w v₁) • v₁ + inner ℝ w v₂ • v₂) := by
              rw [hexp]
          _ = ((inner ℝ v₂ v₂)⁻¹ * (inner ℝ u u * inner ℝ w v₁)) • v₁ +
              ((inner ℝ v₂ v₂)⁻¹ * inner ℝ w v₂) • v₂ := by
              rw [smul_add, smul_smul, smul_smul]
          _ = a • v₁ + b • v₂ := by
              congr 1
              · congr 1
                rw [hv₂_sq_eq]
                dsimp only [a]
                field_simp [hu_ne, hv₁_ne]
              · congr 1
                dsimp only [b]
                field_simp [hv₂_ne]
      have hab_nz : a ≠ 0 ∨ b ≠ 0 := by
        by_contra hnot
        have ha0 : a = 0 := by_contra fun ha => hnot (Or.inl ha)
        have hb0 : b = 0 := by_contra fun hb => hnot (Or.inr hb)
        apply hw_nz
        rw [hw_eq, ha0, hb0, zero_smul, zero_smul, add_zero]
      refine ⟨a, b, hab_nz, ?_⟩
      intro t
      dsimp only [φ]
      rw [hw_eq]
      module

  let ch := pullbackSignChamber R_box planes
  let K_all := starsTriList stars
  let W := V_out \ O_sub
  let W_mid := annSubShell V_out O_sub Φ_col
  rcases hArr with ⟨_, _, hPlanes_nz, _, _, hMid_sub_W, hW_iff, _, hWmid_ball, hCh_props⟩
  rcases hBundle with ⟨_, hAct_iff, hStars_prop, hCarrier, _, _, _, _, _, _, _, _⟩
  obtain ⟨s₀, hs₀, hq₀⟩ := hq_star
  obtain ⟨_, A₀, hEqOn_A₀, _, hStar₀⟩ := hStars_prop s₀ hs₀
  obtain ⟨hq_PH₀, _, p₁, hp₁, p₂, hp₂, hDet₀, hAct₁, hAct₂⟩ := hStar₀.2.2.2.2.1 q hq₀
  have hPH₀_eq := hStar₀.2.2.2.2.2.1
  have hq_carr₀ : q ∈ annSurfCarrier (pullbackStarTris s₀.2.1 s₀.2.2) := by
    rwa [← hPH₀_eq]
  have hq_Kall : q ∈ annSurfCarrier K_all := by
    rcases hq_carr₀ with ⟨t₀, ht₀, hq_t₀⟩
    exact ⟨t₀, List.mem_flatMap.mpr ⟨s₀, hs₀, ht₀⟩, hq_t₀⟩
  have hq_Sc : q ∈ {y : R3 | y ∈ W_mid ∧ 0 ≤ (Φ_col y) 0 ∧ (Φ_col y) 1 = c} := by
    rwa [← hCarrier]
  rcases hq_Sc with ⟨hq_mid, hq_0, hq_c⟩
  obtain ⟨ρ₀, hρ₀, hBall_ch⟩ := hWmid_ball q hq_mid
  have hBall_W : Metric.ball q ρ₀ ⊆ W := by
    intro x hx
    obtain ⟨σ, hσ_W, hx_σ⟩ := hBall_ch hx
    exact ((hW_iff σ).mp hσ_W).2.2 hx_σ

  let allP := pullbackCubePlanes R_box ++ planes
  let signedAllP := allP ++ allP.map (fun r => (-r.1, -r.2))
  have hCube_nz : ∀ p ∈ pullbackCubePlanes R_box, p.1 ≠ 0 := by
    intro p hp
    simp only [pullbackCubePlanes, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> intro h0
    · have := congrArg (fun v : R3 => v 0) h0; simp [BraidClosure.mkR3] at this
    · have := congrArg (fun v : R3 => v 0) h0; simp [BraidClosure.mkR3] at this
    · have := congrArg (fun v : R3 => v 1) h0; simp [BraidClosure.mkR3] at this
    · have := congrArg (fun v : R3 => v 1) h0; simp [BraidClosure.mkR3] at this
    · have := congrArg (fun v : R3 => v 2) h0; simp [BraidClosure.mkR3] at this
    · have := congrArg (fun v : R3 => v 2) h0; simp [BraidClosure.mkR3] at this
  have hZipMem : ∀ (xs : List (R3 × ℝ)) (ys : List Bool) (p : R3 × ℝ),
      p ∈ List.zipWith (fun r (b : Bool) => if b then r else (-r.1, -r.2)) xs ys →
      ∃ r ∈ xs, p = r ∨ p = (-r.1, -r.2) := by
    intro xs
    induction xs with
    | nil =>
      intro ys p hp; simp at hp
    | cons x rest ih =>
      intro ys p hp
      cases ys with
      | nil => simp at hp
      | cons b bs =>
        simp only [List.zipWith_cons_cons, List.mem_cons] at hp
        rcases hp with rfl | hrest
        · cases b
          · exact ⟨x, List.mem_cons.mpr (Or.inl rfl), Or.inr rfl⟩
          · exact ⟨x, List.mem_cons.mpr (Or.inl rfl), Or.inl rfl⟩
        · obtain ⟨r, hr, hcases⟩ := ih bs p hrest
          exact ⟨r, List.mem_cons.mpr (Or.inr hr), hcases⟩
  have hCh_mem_props : ∀ (σ : List Bool), ∀ p ∈ ch σ,
      p.1 ≠ 0 ∧ p ∈ signedAllP ∧ (∃ r ∈ allP, p = r ∨ p = (-r.1, -r.2)) := by
    intro σ p hp
    rcases List.mem_append.mp hp with hp_cube | hp_zip
    · have hp_all : p ∈ allP := List.mem_append_left _ hp_cube
      exact ⟨hCube_nz p hp_cube, List.mem_append_left _ hp_all, p, hp_all, Or.inl rfl⟩
    · obtain ⟨r, hr_pl, hcases⟩ := hZipMem planes σ p hp_zip
      have hr_all : r ∈ allP := List.mem_append_right _ hr_pl
      have hr_nz : r.1 ≠ 0 := hPlanes_nz r hr_pl
      rcases hcases with hpr | hpr
      · rw [hpr]
        exact ⟨hr_nz, List.mem_append_left _ hr_all, r, hr_all, Or.inl rfl⟩
      · rw [hpr]
        exact ⟨neg_ne_zero.mpr hr_nz,
          List.mem_append_right _ (List.mem_map.mpr ⟨r, hr_all, rfl⟩),
          r, hr_all, Or.inr rfl⟩
  have hSolve3_eq : ∀ (r₁ r₂ r₃ : R3 × ℝ) (x : R3),
      det3Vec r₁.1 r₂.1 r₃.1 ≠ 0 →
      inner ℝ r₁.1 x = r₁.2 →
      inner ℝ r₂.1 x = r₂.2 →
      inner ℝ r₃.1 x = r₃.2 →
      x = pullbackSolve3 r₁ r₂ r₃ := by
    intro r₁ r₂ r₃ x hD h1 h2 h3
    let D := det3Vec r₁.1 r₂.1 r₃.1
    have hDx : D • x = r₁.2 • crossR3 r₂.1 r₃.1 + r₂.2 • crossR3 r₃.1 r₁.1 +
        r₃.2 • crossR3 r₁.1 r₂.1 := by
      dsimp only [D]
      rw [hCramer r₁.1 r₂.1 r₃.1 x, h1, h2, h3]
    calc x = D⁻¹ • (D • x) := (inv_smul_smul₀ hD x).symm
      _ = D⁻¹ • (r₁.2 • crossR3 r₂.1 r₃.1 + r₂.2 • crossR3 r₃.1 r₁.1 +
            r₃.2 • crossR3 r₁.1 r₂.1) := by rw [hDx]
      _ = pullbackSolve3 r₁ r₂ r₃ := by
          dsimp only [pullbackSolve3, D]
          rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul]
          simp only [inv_mul_eq_div]

  let g₀ : R3 := gradCoord1 A₀.linear
  let u_raw : R3 := crossR3 p₁.1 p₂.1
  have hg₀_uraw_ne : inner ℝ g₀ u_raw ≠ 0 := by
    dsimp only [u_raw, g₀]
    rw [hInner_cross_det]
    exact hDet₀
  let u_q : R3 := if 0 < inner ℝ g₀ u_raw then u_raw else -u_raw
  let α₀ : ℝ := inner ℝ g₀ u_q
  have hα₀ : 0 < α₀ := by
    dsimp only [α₀, u_q]
    split_ifs with hpos
    · exact hpos
    · rw [inner_neg_right]
      rcases lt_or_gt_of_ne hg₀_uraw_ne with hneg | hgt
      · linarith
      · exact absurd hgt hpos
  have hu_q : u_q ≠ 0 := by
    intro hu0
    have : α₀ = 0 := by dsimp only [α₀]; rw [hu0, inner_zero_right]
    linarith [hα₀]

  have hOrth : ∀ (σ : List Bool), ∀ p ∈ ch σ, inner ℝ p.1 q = p.2 → inner ℝ p.1 u_q = 0 := by
    intro σ p₃ hp₃ hAct₃
    by_contra h_ne
    have hDet3 : det3Vec p₁.1 p₂.1 p₃.1 ≠ 0 := by
      rw [← hInner_cross_det p₃.1 p₁.1 p₂.1]
      change inner ℝ p₃.1 u_raw ≠ 0
      intro h0
      apply h_ne
      dsimp only [u_q]
      split_ifs
      · exact h0
      · rw [inner_neg_right, h0, neg_zero]
    obtain ⟨_, _, r₁, hr₁_all, hr₁_eq⟩ := hCh_mem_props s₀.1 p₁ hp₁
    obtain ⟨_, _, r₂, hr₂_all, hr₂_eq⟩ := hCh_mem_props s₀.1 p₂ hp₂
    obtain ⟨_, _, r₃, hr₃_all, hr₃_eq⟩ := hCh_mem_props σ p₃ hp₃
    have hUnneg : ∀ (p r : R3 × ℝ), (p = r ∨ p = (-r.1, -r.2)) → inner ℝ p.1 q = p.2 →
        inner ℝ r.1 q = r.2 ∧ ∃ s : ℝ, s ≠ 0 ∧ p.1 = s • r.1 := by
      rintro p r (hpr | hpr) hAct
      · rw [hpr] at hAct ⊢
        exact ⟨hAct, 1, one_ne_zero, (one_smul ℝ r.1).symm⟩
      · rw [hpr] at hAct ⊢
        dsimp only at hAct
        rw [inner_neg_left] at hAct
        exact ⟨by linarith, -1, neg_ne_zero.mpr one_ne_zero, by simp⟩
    obtain ⟨hAct_r1, s₁, hs₁, hp1_eq⟩ := hUnneg p₁ r₁ hr₁_eq hAct₁
    obtain ⟨hAct_r2, s₂, hs₂, hp2_eq⟩ := hUnneg p₂ r₂ hr₂_eq hAct₂
    obtain ⟨hAct_r3, s₃, hs₃, hp3_eq⟩ := hUnneg p₃ r₃ hr₃_eq hAct₃
    have hDet_r : det3Vec r₁.1 r₂.1 r₃.1 ≠ 0 := by
      intro h0
      apply hDet3
      rw [hp1_eq, hp2_eq, hp3_eq]
      have hscale : det3Vec (s₁ • r₁.1) (s₂ • r₂.1) (s₃ • r₃.1) =
          s₁ * s₂ * s₃ * det3Vec r₁.1 r₂.1 r₃.1 := by
        dsimp only [det3Vec]
        simp only [PiLp.smul_apply, smul_eq_mul]
        ring
      rw [hscale, h0, mul_zero]
    have hq_solve : q = pullbackSolve3 r₁ r₂ r₃ :=
      hSolve3_eq r₁ r₂ r₃ q hDet_r hAct_r1 hAct_r2 hAct_r3
    have hq_verts : q ∈ pullbackArrVerts R_box planes := by
      rw [hq_solve]
      dsimp only [pullbackArrVerts]
      refine List.mem_flatMap.mpr ⟨r₁, hr₁_all, List.mem_flatMap.mpr ⟨r₂, hr₂_all,
        List.mem_filterMap.mpr ⟨r₃, hr₃_all, ?_⟩⟩⟩
      have hdec : @decide (det3Vec r₁.1 r₂.1 r₃.1 ≠ 0) (Classical.propDecidable _) = true :=
        @decide_eq_true _ (Classical.propDecidable _) hDet_r
      rw [hdec]
      rfl
    exact hc_gen q hq_verts hq_c

  have hIntNeg : ∀ (σ : List Bool) (b : R3) (p : R3 × ℝ),
      p ∈ ch σ → b ∈ interior (polyCellSet (ch σ)) → inner ℝ p.1 q = p.2 →
      inner ℝ p.1 (b - q) < 0 := by
    intro σ b p hp hb hAct
    have hp_nz : p.1 ≠ 0 := (hCh_mem_props σ p hp).1
    have hp_norm_pos : 0 < ‖p.1‖ := norm_pos_iff.mpr hp_nz
    have hp_inner_pos : 0 < inner ℝ p.1 p.1 := real_inner_self_pos.mpr hp_nz
    obtain ⟨ε, hε, hBall_b⟩ := Metric.isOpen_iff.mp isOpen_interior b hb
    let δ_b : ℝ := ε / (2 * ‖p.1‖)
    have hδ_b_pos : 0 < δ_b := div_pos hε (by linarith)
    let z : R3 := b + δ_b • p.1
    have hz_ball : z ∈ Metric.ball b ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : z - b = δ_b • p.1 := by dsimp only [z]; abel
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hδ_b_pos]
      have hprod : δ_b * ‖p.1‖ = ε / 2 := by
        dsimp only [δ_b]
        field_simp [ne_of_gt hp_norm_pos]
      linarith
    have hz_cell : z ∈ polyCellSet (ch σ) := interior_subset (hBall_b hz_ball)
    have hz_le : inner ℝ p.1 z ≤ p.2 := hz_cell p hp
    dsimp only [z] at hz_le
    rw [inner_add_right, inner_smul_right] at hz_le
    have hpos_step : 0 < δ_b * inner ℝ p.1 p.1 := mul_pos hδ_b_pos hp_inner_pos
    rw [inner_sub_right, hAct]
    linarith

  have hClearanceList : ∀ L : List (R3 × ℝ),
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ p ∈ L, ∀ y ∈ Metric.ball q ρ,
        (inner ℝ p.1 q < p.2 → inner ℝ p.1 y < p.2) ∧
        (p.2 < inner ℝ p.1 q → p.2 < inner ℝ p.1 y) := by
    intro L
    induction L with
    | nil =>
      exact ⟨1, zero_lt_one, fun _ hp => nomatch hp⟩
    | cons p rest ih =>
      obtain ⟨ρ_rest, hρ_rest, hIH⟩ := ih
      by_cases hEq : inner ℝ p.1 q = p.2
      · refine ⟨ρ_rest, hρ_rest, ?_⟩
        intro p' hp' y hy
        rcases List.mem_cons.mp hp' with rfl | hmem
        · exact ⟨fun hlt => by linarith, fun hgt => by linarith⟩
        · exact hIH p' hmem y hy
      · let gap : ℝ := |inner ℝ p.1 q - p.2|
        have hgap_pos : 0 < gap := abs_pos.mpr (sub_ne_zero.mpr hEq)
        have hden_pos : 0 < ‖p.1‖ + 1 := by linarith [norm_nonneg p.1]
        let ρ_p : ℝ := gap / (‖p.1‖ + 1)
        have hρ_p : 0 < ρ_p := div_pos hgap_pos hden_pos
        refine ⟨min ρ_rest ρ_p, lt_min hρ_rest hρ_p, ?_⟩
        intro p' hp' y hy
        rcases List.mem_cons.mp hp' with hp'_eq | hmem
        · rw [hp'_eq]
          have hy_p : dist y q < ρ_p :=
            lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_right _ _)
          rw [dist_eq_norm] at hy_p
          have hcs : |inner ℝ p.1 y - inner ℝ p.1 q| ≤ ‖p.1‖ * ‖y - q‖ := by
            rw [← inner_sub_right]
            exact abs_real_inner_le_norm p.1 (y - q)
          have hmul_le : ‖p.1‖ * ‖y - q‖ ≤ ‖p.1‖ * ρ_p :=
            mul_le_mul_of_nonneg_left (le_of_lt hy_p) (norm_nonneg p.1)
          have hmul_lt : ‖p.1‖ * ρ_p < gap := by
            calc ‖p.1‖ * ρ_p < (‖p.1‖ + 1) * ρ_p := by nlinarith [hρ_p]
              _ = gap := mul_div_cancel₀ gap (ne_of_gt hden_pos)
          have hdiff_lt : |inner ℝ p.1 y - inner ℝ p.1 q| < |inner ℝ p.1 q - p.2| :=
            lt_of_le_of_lt (le_trans hcs hmul_le) hmul_lt
          constructor
          · intro hlt
            have hgap_eq : |inner ℝ p.1 q - p.2| = -(inner ℝ p.1 q - p.2) :=
              abs_of_neg (sub_neg.mpr hlt)
            rw [hgap_eq] at hdiff_lt
            linarith [(abs_lt.mp hdiff_lt).2]
          · intro hgt
            have hgap_eq : |inner ℝ p.1 q - p.2| = inner ℝ p.1 q - p.2 :=
              abs_of_pos (sub_pos.mpr hgt)
            rw [hgap_eq] at hdiff_lt
            linarith [(abs_lt.mp hdiff_lt).1]
        · exact hIH p' hmem y (Metric.ball_subset_ball (min_le_left _ _) hy)

  obtain ⟨ρ_inact, hρ_inact, hClear⟩ := hClearanceList signedAllP
  have hCyl : ∀ (σ : List Bool) (x : R3) (τ : ℝ),
      x ∈ Metric.ball q ρ_inact →
      x + τ • u_q ∈ Metric.ball q ρ_inact →
      x ∈ polyCellSet (ch σ) →
      q ∈ polyCellSet (ch σ) ∧ x + τ • u_q ∈ polyCellSet (ch σ) := by
    intro σ x τ hx hxτ hx_ch
    have hq_ch : q ∈ polyCellSet (ch σ) := by
      intro p hp
      have hp_mem : p ∈ signedAllP := (hCh_mem_props σ p hp).2.1
      by_contra hnot
      have hgt : p.2 < inner ℝ p.1 q := not_le.mp hnot
      have hx_gt : p.2 < inner ℝ p.1 x := (hClear p hp_mem x hx).2 hgt
      linarith [hx_ch p hp]
    refine ⟨hq_ch, ?_⟩
    intro p hp
    have hp_mem : p ∈ signedAllP := (hCh_mem_props σ p hp).2.1
    rcases lt_or_eq_of_le (hq_ch p hp) with hlt | heq
    · exact le_of_lt ((hClear p hp_mem (x + τ • u_q) hxτ).1 hlt)
    · rw [inner_add_right, inner_smul_right, hOrth σ p hp heq, mul_zero, add_zero]
      exact hx_ch p hp

  have hSlope : ∀ σ ∈ sigs_W, q ∈ polyCellSet (ch σ) →
      ∀ x ∈ polyCellSet (ch σ), ∀ τ : ℝ, x + τ • u_q ∈ polyCellSet (ch σ) →
        (Φ_col (x + τ • u_q)) 1 = (Φ_col x) 1 + τ * α₀ := by
    intro σ hσ_W hq_σ x hx_σ τ hxτ_σ
    have hden_u : 0 < 2 * (‖u_q‖ + 1) := by linarith [norm_nonneg u_q]
    let t_star : ℝ := ρ_inact / (2 * (‖u_q‖ + 1))
    have ht_star : 0 < t_star := div_pos hρ_inact hden_u
    have hq_ball : q ∈ Metric.ball q ρ_inact := Metric.mem_ball_self hρ_inact
    have hqt_ball : q + t_star • u_q ∈ Metric.ball q ρ_inact := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_pos ht_star]
      have hle : t_star * ‖u_q‖ < t_star * (‖u_q‖ + 1) := by nlinarith [ht_star]
      have heq : t_star * (‖u_q‖ + 1) = ρ_inact / 2 := by
        dsimp only [t_star]
        field_simp [ne_of_gt (show 0 < ‖u_q‖ + 1 by linarith [norm_nonneg u_q])]
      linarith
    have hqt_s0 : q + t_star • u_q ∈ polyCellSet (ch s₀.1) :=
      (hCyl s₀.1 q t_star hq_ball hqt_ball hq_PH₀.1).2
    have hqt_σ : q + t_star • u_q ∈ polyCellSet (ch σ) :=
      (hCyl σ q t_star hq_ball hqt_ball hq_σ).2
    obtain ⟨A_σ, hEqOn_Aσ, _⟩ := (hCh_props σ hσ_W).1
    have hDiff0 : (Φ_col (q + t_star • u_q)) 1 - (Φ_col q) 1 = t_star * α₀ := by
      rw [hEqOn_A₀ hqt_s0, hEqOn_A₀ hq_PH₀.1, hAff_shift1 A₀ q u_q t_star]
      dsimp only [α₀, g₀]
      ring
    have hDiffσ : (Φ_col (q + t_star • u_q)) 1 - (Φ_col q) 1 =
        t_star * inner ℝ (gradCoord1 A_σ.linear) u_q := by
      rw [hEqOn_Aσ hqt_σ, hEqOn_Aσ hq_σ, hAff_shift1 A_σ q u_q t_star]
      ring
    have hGrad_eq : inner ℝ (gradCoord1 A_σ.linear) u_q = α₀ :=
      mul_left_cancel₀ (ne_of_gt ht_star) (hDiffσ.symm.trans hDiff0)
    rw [hEqOn_Aσ hxτ_σ, hEqOn_Aσ hx_σ, hAff_shift1 A_σ x u_q τ, hGrad_eq]

  have hCont_coord : ∀ i : Fin 3, Continuous (fun u : R3 => u i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_dist : Continuous plTorusDist := by
    unfold plTorusDist
    exact (((((hCont_coord 0).abs.max (hCont_coord 1).abs).sub continuous_const).abs).max
      (hCont_coord 2).abs)
  have hq0_pos : 0 < (Φ_col q) 0 := by
    have hd29 : plTorusDist (Φ_col q) < 29 / 64 := hq_int.2
    have h1 : |max (|(Φ_col q) 0|) (|(Φ_col q) 1|) - 2| < 29 / 64 :=
      lt_of_le_of_lt (le_max_left _ _) hd29
    have hm_gt : (3 / 2 : ℝ) ≤ max (|(Φ_col q) 0|) (|(Φ_col q) 1|) := by
      linarith [(abs_lt.mp h1).1]
    have hc_abs : |(Φ_col q) 1| < 1 / 64 := by
      rw [hq_c]
      exact abs_lt.mpr hc_Ioo
    rcases le_max_iff.mp hm_gt with h0_ge | h1_ge
    · rw [abs_of_nonneg hq_0] at h0_ge
      linarith
    · linarith
  let U_tgt : Set R3 :=
    {u : R3 | 19 / 64 < plTorusDist u} ∩
      ({u : R3 | plTorusDist u < 29 / 64} ∩ {u : R3 | 0 < u 0})
  have hOpen_Utgt : IsOpen U_tgt :=
    (isOpen_lt continuous_const hCont_dist).inter
      ((isOpen_lt hCont_dist continuous_const).inter (isOpen_lt continuous_const (hCont_coord 0)))
  have hΦq_Utgt : Φ_col q ∈ U_tgt := ⟨hq_int.1, hq_int.2, hq0_pos⟩
  have hW_nhds : W ∈ nhds q :=
    Filter.mem_of_superset (Metric.ball_mem_nhds q hρ₀) hBall_W
  have hContAt_Φ : ContinuousAt Φ_col q := hCont_Φcol.continuousAt hW_nhds
  obtain ⟨ε_Φ, hε_Φ, hBall_Utgt⟩ :=
    Metric.mem_nhds_iff.mp (hContAt_Φ.preimage_mem_nhds (hOpen_Utgt.mem_nhds hΦq_Utgt))
  let ρ : ℝ := min (min ρ₀ ρ_inact) (min δ₁ ε_Φ)
  have hρ : 0 < ρ := lt_min (lt_min hρ₀ hρ_inact) (lt_min hδ₁ hε_Φ)
  have hρ_le_ρ₀ : ρ ≤ ρ₀ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hρ_le_inact : ρ ≤ ρ_inact := le_trans (min_le_left _ _) (min_le_right _ _)
  have hρ_le_δ₁ : ρ ≤ δ₁ := le_trans (min_le_right _ _) (min_le_left _ _)
  have hρ_le_εΦ : ρ ≤ ε_Φ := le_trans (min_le_right _ _) (min_le_right _ _)
  have hBall_mid : ∀ z ∈ Metric.ball q ρ,
      z ∈ W_mid ∧ 0 ≤ (Φ_col z) 0 ∧ z ∈ Metric.ball q δ₁ := by
    intro z hz
    have hz_W : z ∈ W := hBall_W (lt_of_lt_of_le hz hρ_le_ρ₀)
    have hz_U : Φ_col z ∈ U_tgt := hBall_Utgt (lt_of_lt_of_le hz hρ_le_εΦ)
    exact ⟨⟨hz_W, le_of_lt hz_U.1, le_of_lt hz_U.2.1⟩,
      le_of_lt hz_U.2.2, lt_of_lt_of_le hz hρ_le_δ₁⟩

  let π_q : R3 → R3 := fun x => x + ((c - (Φ_col x) 1) / α₀) • u_q
  have hContOn_Φ1 : ContinuousOn (fun x : R3 => (Φ_col x) 1) W :=
    (hCont_coord 1).comp_continuousOn hCont_Φcol
  have hContOn_π : ContinuousOn π_q W :=
    continuousOn_id.add (((continuousOn_const.sub hContOn_Φ1).div_const α₀).smul continuousOn_const)
  have hπ_q_eq : π_q q = q := by
    dsimp only [π_q]
    rw [hq_c, sub_self, zero_div, zero_smul, add_zero]
  have hContAt_π : ContinuousAt π_q q := hContOn_π.continuousAt hW_nhds
  have hBall_π_nhds : Metric.ball q ρ ∈ nhds (π_q q) := by
    rw [hπ_q_eq]
    exact Metric.ball_mem_nhds q hρ
  obtain ⟨δ_cont, hδ_cont, hBall_cont⟩ :=
    Metric.mem_nhds_iff.mp (hContAt_π.preimage_mem_nhds hBall_π_nhds)
  let δ₂ : ℝ := min (ρ / 2) δ_cont
  have hδ₂ : 0 < δ₂ := lt_min (half_pos hρ) hδ_cont
  have hδ₂_le_ρ : δ₂ ≤ ρ := le_trans (min_le_left _ _) (by linarith [hρ])
  have hδ₂_le_cont : δ₂ ≤ δ_cont := min_le_right _ _
  have hCont_π_ball : ContinuousOn π_q (Metric.ball q δ₂) :=
    hContOn_π.mono (fun x hx => hBall_W (lt_of_lt_of_le hx (le_trans hδ₂_le_ρ hρ_le_ρ₀)))
  have hBall_π : ∀ x ∈ Metric.ball q δ₂, x ∈ Metric.ball q ρ ∧ π_q x ∈ Metric.ball q ρ :=
    fun x hx => ⟨lt_of_lt_of_le hx hδ₂_le_ρ, hBall_cont (lt_of_lt_of_le hx hδ₂_le_cont)⟩

  obtain ⟨φ, r₂, hr₂, hCont_φ, hPre_Sq, hSq_props, hRay⟩ := hS1 u_q δ₂ hu_q hδ₂
  let Sq : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.1| < r₂ ∧ |p.2| < r₂ ∧ p ≠ (0, 0)}
  let Z : Set R3 := (π_q ∘ φ) '' Sq
  refine ⟨Z, ?_, ?_, ?_⟩
  · exact hPre_Sq.image (π_q ∘ φ)
      (hCont_π_ball.comp hCont_φ.continuousOn (fun p hp => (hSq_props p hp).1))
  · rintro z ⟨p, hp, rfl⟩
    dsimp only [Function.comp_apply]
    obtain ⟨hx_δ₂, hx_not_q⟩ := hSq_props p hp
    obtain ⟨hx_ρ, hπ_ρ⟩ := hBall_π (φ p) hx_δ₂
    let τ_x : ℝ := (c - (Φ_col (φ p)) 1) / α₀
    have hπ_def : π_q (φ p) = φ p + τ_x • u_q := rfl
    have hx_inact : φ p ∈ Metric.ball q ρ_inact := lt_of_lt_of_le hx_ρ hρ_le_inact
    have hπ_inact : φ p + τ_x • u_q ∈ Metric.ball q ρ_inact := by
      rw [← hπ_def]
      exact lt_of_lt_of_le hπ_ρ hρ_le_inact
    obtain ⟨σ, hσ_W, hx_σ⟩ := hBall_ch (lt_of_lt_of_le hx_ρ hρ_le_ρ₀)
    obtain ⟨hq_σ, hπ_σ⟩ := hCyl σ (φ p) τ_x hx_inact hπ_inact hx_σ
    have hΦ1_eq_c : (Φ_col (π_q (φ p))) 1 = c := by
      rw [hπ_def, hSlope σ hσ_W hq_σ (φ p) hx_σ τ_x hπ_σ]
      dsimp only [τ_x]
      have hmul : (c - (Φ_col (φ p)) 1) / α₀ * α₀ = c - (Φ_col (φ p)) 1 :=
        div_mul_cancel₀ _ (ne_of_gt hα₀)
      linarith
    obtain ⟨hπ_mid, hπ_0, hπ_δ₁⟩ := hBall_mid (π_q (φ p)) hπ_ρ
    have hπ_Kall : π_q (φ p) ∈ annSurfCarrier K_all := by
      rw [hCarrier]
      exact ⟨hπ_mid, hπ_0, hΦ1_eq_c⟩
    refine ⟨⟨hπ_Kall, hπ_δ₁⟩, ?_⟩
    rw [Set.mem_singleton_iff, hπ_def]
    exact hx_not_q τ_x
  · intro s hs hq_s
    let b_s : R3 := s.2.1
    have hs_fst : s.1 ∈ stars.map Prod.fst := List.mem_map_of_mem hs
    have hs_mid : s.1 ∈ sigs_mid := ((hAct_iff s.1).mp hs_fst).1
    have hs_W : s.1 ∈ sigs_W := hMid_sub_W s.1 hs_mid
    obtain ⟨_, A_s, hEqOn_As, _, hStar_s⟩ := hStars_prop s hs
    have hb_int : b_s ∈ interior (polyCellSet (ch s.1)) := hStar_s.2.2.1
    have hb_g : inner ℝ (gradCoord1 A_s.linear) b_s = c - (A_s 0) 1 := hStar_s.2.2.2.1
    obtain ⟨hq_Ps, _, ps₁, hps₁, _, _, _, hAct_ps₁, _⟩ := hStar_s.2.2.2.2.1 q hq_s
    have hPH_s := hStar_s.2.2.2.2.2.1
    have huq_sq_ne : inner ℝ u_q u_q ≠ 0 := inner_self_eq_zero.not.mpr hu_q
    let lam_s : ℝ := inner ℝ (b_s - q) u_q / inner ℝ u_q u_q
    let w_s : R3 := (b_s - q) - lam_s • u_q
    have hw_orth : inner ℝ w_s u_q = 0 := by
      dsimp only [w_s, lam_s]
      rw [inner_sub_left, inner_smul_left]
      change inner ℝ (b_s - q) u_q - (inner ℝ (b_s - q) u_q / inner ℝ u_q u_q) * inner ℝ u_q u_q = 0
      rw [div_mul_cancel₀ _ huq_sq_ne, sub_self]
    have hw_nz : w_s ≠ 0 := by
      have hps1_u : inner ℝ ps₁.1 u_q = 0 := hOrth s.1 ps₁ hps₁ hAct_ps₁
      have hps1_neg : inner ℝ ps₁.1 (b_s - q) < 0 := hIntNeg s.1 b_s ps₁ hps₁ hb_int hAct_ps₁
      intro hw0
      have h0 : inner ℝ ps₁.1 w_s = 0 := by rw [hw0, inner_zero_right]
      dsimp only [w_s] at h0
      rw [inner_sub_right, inner_smul_right, hps1_u, mul_zero, sub_zero] at h0
      linarith
    obtain ⟨a_s, b_s', hab_nz, hφ_ray⟩ := hRay w_s hw_nz hw_orth
    let D_ab : ℝ := |a_s| + |b_s'| + 1
    let D_bw : ℝ := ‖b_s - q‖ + ‖w_s‖ + 1
    have hD_ab : 0 < D_ab := by dsimp only [D_ab]; linarith [abs_nonneg a_s, abs_nonneg b_s']
    have hD_bw : 0 < D_bw := by dsimp only [D_bw]; linarith [norm_nonneg (b_s - q), norm_nonneg w_s]
    let t : ℝ := min (1 / 2) (min (r₂ / D_ab) (ρ / D_bw))
    have ht_pos : 0 < t :=
      lt_min (by norm_num) (lt_min (div_pos hr₂ hD_ab) (div_pos hρ hD_bw))
    have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
    have ht_le_ab : t ≤ r₂ / D_ab := le_trans (min_le_right _ _) (min_le_left _ _)
    have ht_le_bw : t ≤ ρ / D_bw := le_trans (min_le_right _ _) (min_le_right _ _)
    let p_t : ℝ × ℝ := (t * a_s, t * b_s')
    have hpt_Sq : p_t ∈ Sq := by
      dsimp only [Sq, p_t]
      have hta : |t * a_s| < r₂ := by
        rw [abs_mul, abs_of_pos ht_pos]
        calc t * |a_s| < t * D_ab := by
              dsimp only [D_ab]; nlinarith [ht_pos, abs_nonneg b_s']
          _ ≤ (r₂ / D_ab) * D_ab := mul_le_mul_of_nonneg_right ht_le_ab (le_of_lt hD_ab)
          _ = r₂ := div_mul_cancel₀ r₂ (ne_of_gt hD_ab)
      have htb : |t * b_s'| < r₂ := by
        rw [abs_mul, abs_of_pos ht_pos]
        calc t * |b_s'| < t * D_ab := by
              dsimp only [D_ab]; nlinarith [ht_pos, abs_nonneg a_s]
          _ ≤ (r₂ / D_ab) * D_ab := mul_le_mul_of_nonneg_right ht_le_ab (le_of_lt hD_ab)
          _ = r₂ := div_mul_cancel₀ r₂ (ne_of_gt hD_ab)
      have hpt_ne : ((t * a_s, t * b_s') : ℝ × ℝ) ≠ (0, 0) := by
        intro h0
        have ha0 : t * a_s = 0 := congrArg Prod.fst h0
        have hb0 : t * b_s' = 0 := congrArg Prod.snd h0
        rcases hab_nz with hanz | hbnz
        · exact mul_ne_zero (ne_of_gt ht_pos) hanz ha0
        · exact mul_ne_zero (ne_of_gt ht_pos) hbnz hb0
      exact ⟨hta, htb, hpt_ne⟩
    let y_t : R3 := (1 - t) • q + t • b_s
    have hyt_sub : y_t - q = t • (b_s - q) := by
      dsimp only [y_t]
      module
    have hyt_Ps : y_t ∈ {y : R3 | y ∈ polyCellSet (ch s.1) ∧
        inner ℝ (gradCoord1 A_s.linear) y = c - (A_s 0) 1} := by
      have hb_ch : b_s ∈ polyCellSet (ch s.1) := interior_subset hb_int
      have h1t_nonneg : 0 ≤ 1 - t := by linarith [ht_le_half]
      have ht_nonneg : 0 ≤ t := le_of_lt ht_pos
      refine ⟨?_, ?_⟩
      · intro p hp
        dsimp only [y_t]
        rw [inner_add_right, inner_smul_right, inner_smul_right]
        have hq_le : inner ℝ p.1 q ≤ p.2 := hq_Ps.1 p hp
        have hb_le : inner ℝ p.1 b_s ≤ p.2 := hb_ch p hp
        calc (1 - t) * inner ℝ p.1 q + t * inner ℝ p.1 b_s
            ≤ (1 - t) * p.2 + t * p.2 :=
              add_le_add (mul_le_mul_of_nonneg_left hq_le h1t_nonneg)
                (mul_le_mul_of_nonneg_left hb_le ht_nonneg)
          _ = p.2 := by ring
      · dsimp only [y_t]
        rw [inner_add_right, inner_smul_right, inner_smul_right, hq_Ps.2, hb_g]
        ring
    have hyt_carr : y_t ∈ annSurfCarrier (pullbackStarTris s.2.1 s.2.2) := by
      rwa [← hPH_s]
    have hΦ_yt : (Φ_col y_t) 1 = c := by
      rw [hEqOn_As hyt_Ps.1, hAff_coord1_eq A_s y_t, hyt_Ps.2]
      ring
    have hφ_pt_eq : φ p_t = y_t + (-(t * lam_s)) • u_q := by
      dsimp only [p_t]
      rw [hφ_ray t]
      dsimp only [y_t, w_s]
      module
    have hyt_ρ : y_t ∈ Metric.ball q ρ := by
      rw [Metric.mem_ball, dist_eq_norm, hyt_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
      calc t * ‖b_s - q‖ < t * D_bw := by
            dsimp only [D_bw]; nlinarith [ht_pos, norm_nonneg w_s]
        _ ≤ (ρ / D_bw) * D_bw := mul_le_mul_of_nonneg_right ht_le_bw (le_of_lt hD_bw)
        _ = ρ := div_mul_cancel₀ ρ (ne_of_gt hD_bw)
    have hφ_ρ : φ p_t ∈ Metric.ball q ρ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : φ p_t - q = t • w_s := by
        dsimp only [p_t]
        rw [hφ_ray t, add_sub_cancel_left]
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
      calc t * ‖w_s‖ < t * D_bw := by
            dsimp only [D_bw]; nlinarith [ht_pos, norm_nonneg (b_s - q)]
        _ ≤ (ρ / D_bw) * D_bw := mul_le_mul_of_nonneg_right ht_le_bw (le_of_lt hD_bw)
        _ = ρ := div_mul_cancel₀ ρ (ne_of_gt hD_bw)
    have hyt_inact : y_t ∈ Metric.ball q ρ_inact :=
      Metric.ball_subset_ball hρ_le_inact hyt_ρ
    have hφ_inact : y_t + (-(t * lam_s)) • u_q ∈ Metric.ball q ρ_inact := by
      rw [← hφ_pt_eq]
      exact Metric.ball_subset_ball hρ_le_inact hφ_ρ
    have hφ_ch : φ p_t ∈ polyCellSet (ch s.1) := by
      rw [hφ_pt_eq]
      exact (hCyl s.1 y_t (-(t * lam_s)) hyt_inact hφ_inact hyt_Ps.1).2
    have hφ_plus : φ p_t + (t * lam_s) • u_q = y_t := by
      rw [hφ_pt_eq]
      module
    have hyt_from_φ : φ p_t + (t * lam_s) • u_q ∈ polyCellSet (ch s.1) := by
      rw [hφ_plus]
      exact hyt_Ps.1
    have hSlope_eq : (Φ_col y_t) 1 = (Φ_col (φ p_t)) 1 + (t * lam_s) * α₀ := by
      conv_lhs => rw [← hφ_plus]
      exact hSlope s.1 hs_W hq_Ps.1 (φ p_t) hφ_ch (t * lam_s) hyt_from_φ
    have hτ_eq : (c - (Φ_col (φ p_t)) 1) / α₀ = t * lam_s := by
      have hnum : c - (Φ_col (φ p_t)) 1 = (t * lam_s) * α₀ := by linarith [hΦ_yt, hSlope_eq]
      rw [hnum, mul_div_cancel_right₀ _ (ne_of_gt hα₀)]
    have hπ_φ_eq : π_q (φ p_t) = y_t := by
      dsimp only [π_q]
      rw [hτ_eq, hφ_plus]
    exact ⟨y_t, ⟨p_t, hpt_Sq, hπ_φ_eq⟩, hyt_carr⟩


theorem collar_bdry_slice_vertex_punctured_witness (V_out O_sub : Set R3) (β_out β_in Φ_col : R3 → R3)
    (c : ℝ) (q : R3) (δ₁ : ℝ)
    (hCont_βout : ContinuousOn β_out (plTorusShell (7 / 16) (1 / 2)))
    (hInj_βout : Set.InjOn β_out (plTorusShell (7 / 16) (1 / 2)))
    (hMaps_βout : Set.MapsTo β_out (plTorusShell (7 / 16) (1 / 2)) (V_out \ O_sub))
    (hCont_βin : ContinuousOn β_in (plTorusShell (1 / 4) (5 / 16)))
    (hInj_βin : Set.InjOn β_in (plTorusShell (1 / 4) (5 / 16)))
    (hMaps_βin : Set.MapsTo β_in (plTorusShell (1 / 4) (5 / 16)) (V_out \ O_sub))
    (hCont_Φcol : ContinuousOn Φ_col (V_out \ O_sub))
    (hMaps_Φcol : Set.MapsTo Φ_col (V_out \ O_sub) (plTorusShell (1 / 4) (1 / 2)))
    (hInv_βout : ∀ u ∈ plTorusShell (7 / 16) (1 / 2), Φ_col (β_out u) = u)
    (hInv_βin : ∀ v ∈ plTorusShell (1 / 4) (5 / 16), Φ_col (β_in v) = v)
    (hMid_Φcol : ∀ y ∈ V_out \ O_sub,
      y ∉ β_out '' {u : R3 | u ∈ plTorusShell (7 / 16) (1 / 2) ∧ 7 / 16 < plTorusDist u} →
      y ∉ β_in '' {v : R3 | v ∈ plTorusShell (1 / 4) (5 / 16) ∧ plTorusDist v < 5 / 16} →
      Φ_col y ∈ plTorusShell (5 / 16) (7 / 16))
    (hc_Ioo : c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64))
    (hq_Sc : q ∈ annSubShell V_out O_sub Φ_col ∧ 0 ≤ (Φ_col q) 0 ∧ (Φ_col q) 1 = c)
    (hq_bdry : plTorusDist (Φ_col q) = 29 / 64 ∨ plTorusDist (Φ_col q) = 19 / 64)
    (hδ₁ : 0 < δ₁) :
    let S_c : Set R3 :=
      {y : R3 | y ∈ annSubShell V_out O_sub Φ_col ∧ 0 ≤ (Φ_col y) 0 ∧ (Φ_col y) 1 = c}
    ∃ Z : Set R3,
      IsPreconnected Z ∧
      Z ⊆ (S_c ∩ Metric.ball q δ₁) \ {q} ∧
      (∀ b : R3, b ≠ q → segment ℝ q b ⊆ S_c → (Z ∩ segment ℝ q b).Nonempty) :=
by
  intro S_c
  have _ := hMaps_Φcol
  have hc_abs : |c| < 1 / 64 := abs_lt.mpr ⟨hc_Ioo.1, hc_Ioo.2⟩
  
  have hCoord_le_dist : ∀ (u v : R3) (i : Fin 3), |u i - v i| ≤ dist u v := by
    intro u v i
    rw [dist_eq_norm]
    have h : |(u - v) i| ≤ ‖u - v‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (u - v) i
    simpa using h
  have hDist_lt_two_r : ∀ (u v : R3) (r : ℝ),
      0 < r → u 1 = c → v 1 = c → |u 0 - v 0| < r → |u 2 - v 2| < r → dist u v < 2 * r := by
    intro u v r hr hu1 hv1 h0 h2
    rw [dist_eq_norm]
    have hsq : ‖u - v‖ ^ 2 = ∑ i : Fin 3, ‖(u - v).ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (u - v)
    rw [Fin.sum_univ_three] at hsq
    have hp0 : ‖(u - v).ofLp 0‖ ^ 2 = |u 0 - v 0| ^ 2 := by simp [Real.norm_eq_abs]
    have hp1 : ‖(u - v).ofLp 1‖ ^ 2 = |u 1 - v 1| ^ 2 := by simp [Real.norm_eq_abs]
    have hp2 : ‖(u - v).ofLp 2‖ ^ 2 = |u 2 - v 2| ^ 2 := by simp [Real.norm_eq_abs]
    rw [hp0, hp1, hp2, hu1, hv1, sub_self, abs_zero] at hsq
    have ha0 : 0 ≤ |u 0 - v 0| := abs_nonneg _
    have ha2 : 0 ≤ |u 2 - v 2| := abs_nonneg _
    have hn : 0 ≤ ‖u - v‖ := norm_nonneg _
    nlinarith
  have hConvexBox : ∀ {α β a b x₀ r : ℝ},
      0 < α → 0 ≤ β → α + β = 1 → |a - x₀| < r → |b - x₀| < r →
      |(α * a + β * b) - x₀| < r := by
    intro α β a b x₀ r hα_pos hβ hαβ ha hb
    have htri : |(α * a + β * b) - x₀| ≤ α * |a - x₀| + β * |b - x₀| := by
      calc |(α * a + β * b) - x₀|
          = |α * (a - x₀) + β * (b - x₀)| := congrArg abs (by
              calc (α * a + β * b) - x₀
                  = (α * a + β * b) - (α + β) * x₀ := by rw [hαβ, one_mul]
                _ = α * (a - x₀) + β * (b - x₀) := by ring)
        _ ≤ |α * (a - x₀)| + |β * (b - x₀)| := abs_add_le _ _
        _ = α * |a - x₀| + β * |b - x₀| := by
            rw [abs_mul, abs_mul, abs_of_pos hα_pos, abs_of_nonneg hβ]
    have h1 : α * |a - x₀| < α * r := mul_lt_mul_of_pos_left ha hα_pos
    have h2 : β * |b - x₀| ≤ β * r := mul_le_mul_of_nonneg_left (le_of_lt hb) hβ
    have h3 : α * r + β * r = r := by
      calc α * r + β * r = (α + β) * r := by ring
        _ = r := by rw [hαβ, one_mul]
    linarith
  
  have hEastDist_a : ∀ w : R3,
      0 ≤ w 0 → w 1 = c → plTorusDist w ≤ 1 / 2 → plTorusDist w = max (|w 0 - 2|) (|w 2|) := by
    intro w hw0 hw1 hdist
    have h1 : |max (|w 0|) (|w 1|) - 2| ≤ 1 / 2 := le_trans (le_max_left _ _) hdist
    have hm_lo : 3 / 2 ≤ max (|w 0|) (|w 1|) := by linarith [(abs_le.mp h1).1]
    have hw1_abs : |w 1| < 1 / 64 := by rwa [hw1]
    have hw0_ge : 3 / 2 ≤ w 0 := by
      rcases le_max_iff.mp hm_lo with h0_big | h1_big
      · rwa [abs_of_nonneg hw0] at h0_big
      · linarith
    have hmax_eq : max (|w 0|) (|w 1|) = w 0 := by
      rw [abs_of_nonneg hw0]
      exact max_eq_left (by linarith)
    dsimp only [plTorusDist]
    rw [hmax_eq]
  have hEastDist_b : ∀ w : R3,
      w 1 = c → max (|w 0 - 2|) (|w 2|) ≤ 1 / 2 →
      0 ≤ w 0 ∧ plTorusDist w = max (|w 0 - 2|) (|w 2|) := by
    intro w hw1 hsq_le
    have h0_le : |w 0 - 2| ≤ 1 / 2 := le_trans (le_max_left _ _) hsq_le
    have hw0_ge : 3 / 2 ≤ w 0 := by linarith [(abs_le.mp h0_le).1]
    have hw0 : 0 ≤ w 0 := by linarith
    have hw1_abs : |w 1| < 1 / 64 := by rwa [hw1]
    have hmax_eq : max (|w 0|) (|w 1|) = w 0 := by
      rw [abs_of_nonneg hw0]
      exact max_eq_left (by linarith)
    refine ⟨hw0, ?_⟩
    dsimp only [plTorusDist]
    rw [hmax_eq]
  
  have hStrict_out : ∀ y ∈ V_out \ O_sub,
      7 / 16 < plTorusDist (Φ_col y) →
      Φ_col y ∈ plTorusShell (7 / 16) (1 / 2) ∧ β_out (Φ_col y) = y := by
    intro y hy_W hgt
    have hy_not_in : y ∉ β_in '' {v : R3 | v ∈ plTorusShell (1 / 4) (5 / 16) ∧ plTorusDist v < 5 / 16} := by
      rintro ⟨v, ⟨hv_sh, hv_lt⟩, rfl⟩
      rw [hInv_βin v hv_sh] at hgt
      linarith
    have hy_in_out : y ∈ β_out '' {u : R3 | u ∈ plTorusShell (7 / 16) (1 / 2) ∧ 7 / 16 < plTorusDist u} := by
      by_contra hy_not_out
      have hmid := hMid_Φcol y hy_W hy_not_out hy_not_in
      linarith [hmid.2]
    rcases hy_in_out with ⟨u, ⟨hu_sh, _⟩, rfl⟩
    rw [hInv_βout u hu_sh]
    exact ⟨hu_sh, rfl⟩
  have hStrict_in : ∀ y ∈ V_out \ O_sub,
      plTorusDist (Φ_col y) < 5 / 16 →
      Φ_col y ∈ plTorusShell (1 / 4) (5 / 16) ∧ β_in (Φ_col y) = y := by
    intro y hy_W hlt
    have hy_not_out : y ∉ β_out '' {u : R3 | u ∈ plTorusShell (7 / 16) (1 / 2) ∧ 7 / 16 < plTorusDist u} := by
      rintro ⟨u, ⟨hu_sh, hu_gt⟩, rfl⟩
      rw [hInv_βout u hu_sh] at hlt
      linarith
    have hy_in_in : y ∈ β_in '' {v : R3 | v ∈ plTorusShell (1 / 4) (5 / 16) ∧ plTorusDist v < 5 / 16} := by
      by_contra hy_not_in
      have hmid := hMid_Φcol y hy_W hy_not_out hy_not_in
      linarith [hmid.1]
    rcases hy_in_in with ⟨v, ⟨hv_sh, _⟩, rfl⟩
    rw [hInv_βin v hv_sh]
    exact ⟨hv_sh, rfl⟩
  
  have hq_W : q ∈ V_out \ O_sub := hq_Sc.1.1
  have hq_0 : 0 ≤ (Φ_col q) 0 := hq_Sc.2.1
  have hq_1 : (Φ_col q) 1 = c := hq_Sc.2.2
  have hTransfer : ∀ (U_sh : Set R3) (β : R3 → R3),
      ContinuousOn β U_sh →
      Set.InjOn β U_sh →
      Set.MapsTo β U_sh (V_out \ O_sub) →
      (∀ w ∈ U_sh, Φ_col (β w) = w) →
      Φ_col q ∈ U_sh →
      β (Φ_col q) = q →
      (∀ δ_β : ℝ, 0 < δ_β →
        ∃ (r : ℝ) (M : Set R3),
          0 < r ∧
          IsPreconnected M ∧
          (∀ w ∈ M,
            w ∈ U_sh ∧
            19 / 64 ≤ plTorusDist w ∧
            plTorusDist w ≤ 29 / 64 ∧
            0 ≤ w 0 ∧
            w 1 = c ∧
            dist w (Φ_col q) < δ_β ∧
            w ≠ Φ_col q) ∧
          (∀ y : R3, y ∈ S_c → dist (Φ_col y) (Φ_col q) < r →
            β (Φ_col y) = y ∧ (Φ_col y ≠ Φ_col q → Φ_col y ∈ M))) →
      ∃ Z : Set R3,
        IsPreconnected Z ∧
        Z ⊆ (S_c ∩ Metric.ball q δ₁) \ {q} ∧
        (∀ b : R3, b ≠ q → segment ℝ q b ⊆ S_c → (Z ∩ segment ℝ q b).Nonempty) := by
    intro U_sh β hCont_β hInj_β hMaps_β hInv_β hq_Ush hβq hModel
    obtain ⟨δ_β, hδ_β_pos, hCont_δβ⟩ :=
      Metric.continuousOn_iff.mp hCont_β (Φ_col q) hq_Ush δ₁ hδ₁
    obtain ⟨r, M, hr_pos, hPreM, hM_props, hM_hit⟩ := hModel δ_β hδ_β_pos
    refine ⟨β '' M, ?_, ?_, ?_⟩
    · exact hPreM.image β (hCont_β.mono (fun w hw => (hM_props w hw).1))
    · rintro z ⟨w, hwM, rfl⟩
      obtain ⟨hw_Ush, hw_19, hw_29, hw_0, hw_1, hw_dist, hw_ne⟩ := hM_props w hwM
      have hβw_W : β w ∈ V_out \ O_sub := hMaps_β hw_Ush
      have hΦβw : Φ_col (β w) = w := hInv_β w hw_Ush
      have hβw_Sc : β w ∈ S_c := by
        refine ⟨⟨hβw_W, ?_, ?_⟩, ?_, ?_⟩
        · rwa [hΦβw]
        · rwa [hΦβw]
        · rwa [hΦβw]
        · rwa [hΦβw]
      have hβw_ball : β w ∈ Metric.ball q δ₁ := by
        rw [Metric.mem_ball, ← hβq]
        exact hCont_δβ w hw_Ush hw_dist
      have hβw_ne : β w ∉ ({q} : Set R3) := by
        rw [Set.mem_singleton_iff]
        intro hEq
        apply hw_ne
        exact hInj_β hw_Ush hq_Ush (hEq.trans hβq.symm)
      exact ⟨⟨hβw_Sc, hβw_ball⟩, hβw_ne⟩
    · intro b hb_ne hSeg
      obtain ⟨δ_Φ, hδ_Φ_pos, hCont_δΦ⟩ :=
        Metric.continuousOn_iff.mp hCont_Φcol q hq_W r hr_pos
      let D : ℝ := ‖b - q‖ + 1
      have hnorm_bq : 0 ≤ ‖b - q‖ := norm_nonneg _
      have hD_pos : 0 < D := by dsimp [D]; linarith
      have h2D_pos : 0 < 2 * D := by linarith
      let t : ℝ := min (1 / 2) (δ_Φ / (2 * D))
      have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hδ_Φ_pos h2D_pos)
      have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
      have ht_le_div : t ≤ δ_Φ / (2 * D) := min_le_right _ _
      let y_t : R3 := (1 - t) • q + t • b
      have hy_seg : y_t ∈ segment ℝ q b :=
        ⟨1 - t, t, by linarith, le_of_lt ht_pos, by ring, rfl⟩
      have hy_Sc : y_t ∈ S_c := hSeg hy_seg
      have hy_W : y_t ∈ V_out \ O_sub := hy_Sc.1.1
      have hy_sub : y_t - q = t • (b - q) := by
        dsimp only [y_t]
        rw [sub_smul, one_smul, smul_sub]
        abel
      have hy_ne : y_t ≠ q := by
        intro hEq
        have hzero : t • (b - q) = 0 := by rw [← hy_sub, hEq, sub_self]
        rcases smul_eq_zero.mp hzero with ht0 | hbq0
        · linarith
        · exact hb_ne (sub_eq_zero.mp hbq0)
      have hdist_yq : dist y_t q < δ_Φ := by
        rw [dist_eq_norm, hy_sub, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
        have hle1 : t * ‖b - q‖ ≤ t * D :=
          mul_le_mul_of_nonneg_left (by dsimp [D]; linarith) (le_of_lt ht_pos)
        have hle2 : t * D ≤ (δ_Φ / (2 * D)) * D :=
          mul_le_mul_of_nonneg_right ht_le_div (le_of_lt hD_pos)
        have hdiv_eq : (δ_Φ / (2 * D)) * D = δ_Φ / 2 := by
          have hD_ne : D ≠ 0 := ne_of_gt hD_pos
          field_simp [hD_ne]
        linarith
      have hdist_Φ : dist (Φ_col y_t) (Φ_col q) < r := hCont_δΦ y_t hy_W hdist_yq
      obtain ⟨hβy, hMemM⟩ := hM_hit y_t hy_Sc hdist_Φ
      have hΦ_ne : Φ_col y_t ≠ Φ_col q := by
        intro hΦeq
        apply hy_ne
        calc y_t = β (Φ_col y_t) := hβy.symm
          _ = β (Φ_col q) := by rw [hΦeq]
          _ = q := hβq
      exact ⟨y_t, ⟨Φ_col y_t, hMemM hΦ_ne, hβy⟩, hy_seg⟩
  
  have hOuterModel : ∀ (u_star : R3) (δ_β : ℝ),
      0 ≤ u_star 0 →
      u_star 1 = c →
      plTorusDist u_star = 29 / 64 →
      0 < δ_β →
      ∃ (r : ℝ) (M : Set R3),
        0 < r ∧
        IsPreconnected M ∧
        (∀ w ∈ M,
          w ∈ plTorusShell (7 / 16) (1 / 2) ∧
          19 / 64 ≤ plTorusDist w ∧
          plTorusDist w ≤ 29 / 64 ∧
          0 ≤ w 0 ∧
          w 1 = c ∧
          dist w u_star < δ_β ∧
          w ≠ u_star) ∧
        (∀ u : R3, 0 ≤ u 0 → u 1 = c → plTorusDist u ≤ 29 / 64 → dist u u_star < r →
          7 / 16 < plTorusDist u ∧ (u ≠ u_star → u ∈ M)) := by
    intro u_star δ_β hu_0 hu_1 hu_29 hδ_β_pos
    have hu_star_sq : max (|u_star 0 - 2|) (|u_star 2|) = 29 / 64 := by
      have h := hEastDist_a u_star hu_0 hu_1 (by linarith [hu_29])
      linarith [hu_29]
    have hu_star_0_le : |u_star 0 - 2| ≤ 29 / 64 :=
      (le_max_left _ _).trans_eq hu_star_sq
    have hu_star_2_le : |u_star 2| ≤ 29 / 64 :=
      (le_max_right _ _).trans_eq hu_star_sq
    let r : ℝ := min (1 / 256) (δ_β / 4)
    have hr_pos : 0 < r := lt_min (by norm_num) (by linarith)
    have hr_256 : r ≤ 1 / 256 := min_le_left _ _
    have hr_δ : r ≤ δ_β / 4 := min_le_right _ _
    let M : Set R3 :=
      {u : R3 | u 1 = c ∧
        max (|u 0 - 2|) (|u 2|) ≤ 29 / 64 ∧
        max (|u 0 - u_star 0|) (|u 2 - u_star 2|) < r ∧
        u ≠ u_star}
    let w₁ : R3 := BraidClosure.mkR3 (2 + (1 - r / 2) * (u_star 0 - 2)) c ((1 - r / 2) * (u_star 2))
    have hw₁_0 : w₁ 0 = 2 + (1 - r / 2) * (u_star 0 - 2) := by simp [w₁, BraidClosure.mkR3]
    have hw₁_1 : w₁ 1 = c := by simp [w₁, BraidClosure.mkR3]
    have hw₁_2 : w₁ 2 = (1 - r / 2) * (u_star 2) := by simp [w₁, BraidClosure.mkR3]
    have h1mr_pos : 0 < 1 - r / 2 := by linarith
    have hw₁_sq0 : |w₁ 0 - 2| ≤ (1 - r / 2) * (29 / 64) := by
      have hEq : w₁ 0 - 2 = (1 - r / 2) * (u_star 0 - 2) := by rw [hw₁_0]; ring
      rw [hEq, abs_mul, abs_of_pos h1mr_pos]
      exact mul_le_mul_of_nonneg_left hu_star_0_le (le_of_lt h1mr_pos)
    have hw₁_sq2 : |w₁ 2| ≤ (1 - r / 2) * (29 / 64) := by
      rw [hw₁_2, abs_mul, abs_of_pos h1mr_pos]
      exact mul_le_mul_of_nonneg_left hu_star_2_le (le_of_lt h1mr_pos)
    have hw₁_diff0 : |w₁ 0 - u_star 0| < r := by
      have hEq : w₁ 0 - u_star 0 = -(r / 2) * (u_star 0 - 2) := by rw [hw₁_0]; ring
      have hneg_abs : |-(r / 2)| = r / 2 := by rw [abs_neg, abs_of_pos (by linarith)]
      rw [hEq, abs_mul, hneg_abs]
      have hle : (r / 2) * |u_star 0 - 2| ≤ (r / 2) * (29 / 64) :=
        mul_le_mul_of_nonneg_left hu_star_0_le (by linarith)
      linarith
    have hw₁_diff2 : |w₁ 2 - u_star 2| < r := by
      have hEq : w₁ 2 - u_star 2 = -(r / 2) * (u_star 2) := by rw [hw₁_2]; ring
      have hneg_abs : |-(r / 2)| = r / 2 := by rw [abs_neg, abs_of_pos (by linarith)]
      rw [hEq, abs_mul, hneg_abs]
      have hle : (r / 2) * |u_star 2| ≤ (r / 2) * (29 / 64) :=
        mul_le_mul_of_nonneg_left hu_star_2_le (by linarith)
      linarith
    have hOuter1D : ∀ {α β a b : ℝ},
        0 ≤ α → 0 ≤ β → α + β = 1 →
        |a| ≤ (1 - r / 2) * (29 / 64) → |b| ≤ 29 / 64 →
        |α * a + β * b| ≤ 29 / 64 - α * (29 * r / 128) := by
      intro α β a b hα hβ hαβ ha hb
      have htri : |α * a + β * b| ≤ α * |a| + β * |b| := by
        calc |α * a + β * b|
            ≤ |α * a| + |β * b| := abs_add_le _ _
          _ = α * |a| + β * |b| := by rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ]
      have h1 : α * |a| ≤ α * ((1 - r / 2) * (29 / 64)) := mul_le_mul_of_nonneg_left ha hα
      have h2 : β * |b| ≤ β * (29 / 64) := mul_le_mul_of_nonneg_left hb hβ
      have h3 : α * ((1 - r / 2) * (29 / 64)) + β * (29 / 64) = 29 / 64 - α * (29 * r / 128) := by
        calc α * ((1 - r / 2) * (29 / 64)) + β * (29 / 64)
            = (α + β) * (29 / 64) - α * (29 * r / 128) := by ring
          _ = 29 / 64 - α * (29 * r / 128) := by rw [hαβ, one_mul]
      linarith
    have hSegSub : ∀ u ∈ M, segment ℝ w₁ u ⊆ M := by
      rintro u ⟨hu_c, hu_sq, hu_box, hu_ne⟩ z ⟨α, β, hα, hβ, hαβ, rfl⟩
      rcases eq_or_lt_of_le hα with rfl | hα_pos
      · have hβ1 : β = 1 := by linarith
        subst hβ1
        rw [zero_smul, one_smul, zero_add]
        exact ⟨hu_c, hu_sq, hu_box, hu_ne⟩
      · have hu_sq0 : |u 0 - 2| ≤ 29 / 64 := le_trans (le_max_left _ _) hu_sq
        have hu_sq2 : |u 2| ≤ 29 / 64 := le_trans (le_max_right _ _) hu_sq
        have hu_box0 : |u 0 - u_star 0| < r := lt_of_le_of_lt (le_max_left _ _) hu_box
        have hu_box2 : |u 2 - u_star 2| < r := lt_of_le_of_lt (le_max_right _ _) hu_box
        have hz_1 : (α • w₁ + β • u) 1 = c := by
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hw₁_1, hu_c]
          calc α * c + β * c = (α + β) * c := by ring
            _ = c := by rw [hαβ, one_mul]
        have hz_sq0 : |(α • w₁ + β • u) 0 - 2| ≤ 29 / 64 - α * (29 * r / 128) := by
          have hEq : (α • w₁ + β • u) 0 - 2 = α * (w₁ 0 - 2) + β * (u 0 - 2) := by
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            linarith [hαβ]
          rw [hEq]
          exact hOuter1D (le_of_lt hα_pos) hβ hαβ hw₁_sq0 hu_sq0
        have hz_sq2 : |(α • w₁ + β • u) 2| ≤ 29 / 64 - α * (29 * r / 128) := by
          have hEq : (α • w₁ + β • u) 2 = α * w₁ 2 + β * u 2 := by
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          rw [hEq]
          exact hOuter1D (le_of_lt hα_pos) hβ hαβ hw₁_sq2 hu_sq2
        have hαr_pos : 0 < α * (29 * r / 128) := mul_pos hα_pos (by linarith)
        have hz_sq_lt : max (|(α • w₁ + β • u) 0 - 2|) (|(α • w₁ + β • u) 2|) < 29 / 64 :=
          max_lt (by linarith) (by linarith)
        have hz_ne : α • w₁ + β • u ≠ u_star := by
          intro hEq
          rw [hEq, hu_star_sq] at hz_sq_lt
          exact lt_irrefl _ hz_sq_lt
        have hz_box0 : |(α • w₁ + β • u) 0 - u_star 0| < r := by
          simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
            hConvexBox hα_pos hβ hαβ hw₁_diff0 hu_box0
        have hz_box2 : |(α • w₁ + β • u) 2 - u_star 2| < r := by
          simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
            hConvexBox hα_pos hβ hαβ hw₁_diff2 hu_box2
        exact ⟨hz_1, le_of_lt hz_sq_lt, max_lt hz_box0 hz_box2, hz_ne⟩
    have hPreM : IsPreconnected M :=
      isPreconnected_of_forall w₁ (fun u hu =>
        ⟨segment ℝ w₁ u, hSegSub u hu, left_mem_segment ℝ w₁ u, right_mem_segment ℝ w₁ u,
          (convex_segment w₁ u).isPreconnected⟩)
    have hLower : ∀ u : R3,
        max (|u 0 - u_star 0|) (|u 2 - u_star 2|) < r →
        7 / 16 < max (|u 0 - 2|) (|u 2|) := by
      intro u hu_box
      have hd0 : |u 0 - u_star 0| < r := lt_of_le_of_lt (le_max_left _ _) hu_box
      have hd2 : |u 2 - u_star 2| < r := lt_of_le_of_lt (le_max_right _ _) hu_box
      have hge : 29 / 64 ≤ max (|u_star 0 - 2|) (|u_star 2|) := le_of_eq hu_star_sq.symm
      rcases le_max_iff.mp hge with h0_big | h2_big
      · have htri : |u_star 0 - 2| ≤ |u 0 - 2| + |u 0 - u_star 0| := by
          calc |u_star 0 - 2|
              = |(u 0 - 2) + (u_star 0 - u 0)| := congrArg abs (by ring)
            _ ≤ |u 0 - 2| + |u_star 0 - u 0| := abs_add_le _ _
            _ = |u 0 - 2| + |u 0 - u_star 0| := by rw [abs_sub_comm (u_star 0) (u 0)]
        exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
      · have htri : |u_star 2| ≤ |u 2| + |u 2 - u_star 2| := by
          calc |u_star 2|
              = |u 2 + (u_star 2 - u 2)| := congrArg abs (by ring)
            _ ≤ |u 2| + |u_star 2 - u 2| := abs_add_le _ _
            _ = |u 2| + |u 2 - u_star 2| := by rw [abs_sub_comm (u_star 2) (u 2)]
        exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
    refine ⟨r, M, hr_pos, hPreM, ?_, ?_⟩
    · rintro w ⟨hw_1, hw_sq, hw_box, hw_ne⟩
      obtain ⟨hw_0, hw_dist_eq⟩ := hEastDist_b w hw_1 (by linarith)
      have hw_gt : 7 / 16 < plTorusDist w := by rw [hw_dist_eq]; exact hLower w hw_box
      have hw_le : plTorusDist w ≤ 29 / 64 := by rw [hw_dist_eq]; exact hw_sq
      have hw_d0 : |w 0 - u_star 0| < r := lt_of_le_of_lt (le_max_left _ _) hw_box
      have hw_d2 : |w 2 - u_star 2| < r := lt_of_le_of_lt (le_max_right _ _) hw_box
      have hw_2r : dist w u_star < 2 * r :=
        hDist_lt_two_r w u_star r hr_pos hw_1 hu_1 hw_d0 hw_d2
      exact ⟨⟨by linarith, by linarith⟩, by linarith, hw_le, hw_0, hw_1, by linarith, hw_ne⟩
    · intro u hu0 hu1 hu29 hdist
      have hu_dist_eq : plTorusDist u = max (|u 0 - 2|) (|u 2|) :=
        hEastDist_a u hu0 hu1 (by linarith)
      have hu_d0 : |u 0 - u_star 0| < r := lt_of_le_of_lt (hCoord_le_dist u u_star 0) hdist
      have hu_d2 : |u 2 - u_star 2| < r := lt_of_le_of_lt (hCoord_le_dist u u_star 2) hdist
      have hu_box : max (|u 0 - u_star 0|) (|u 2 - u_star 2|) < r := max_lt hu_d0 hu_d2
      refine ⟨by rw [hu_dist_eq]; exact hLower u hu_box, fun hu_ne => ⟨hu1, ?_, hu_box, hu_ne⟩⟩
      rwa [← hu_dist_eq]
  
  have hSign : ∀ d : ℝ,
      let s : ℝ := if 0 ≤ d then 1 else -1
      |s| = 1 ∧ s * s = 1 ∧ s * d = |d| ∧ (∀ x : ℝ, s * x ≤ |x| ∧ -|x| ≤ s * x) := by
    intro d
    dsimp only
    refine ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num, ?_, ?_⟩
    · split_ifs with hd
      · rw [one_mul, abs_of_nonneg hd]
      · rw [neg_one_mul, abs_of_neg (not_le.mp hd)]
    · intro x
      rcases le_total 0 x with hx | hx
      · rw [abs_of_nonneg hx]
        split_ifs <;> constructor <;> linarith
      · rw [abs_of_nonpos hx]
        split_ifs <;> constructor <;> linarith
  have hGuarded1D : ∀ (d_star d_v d_w d_z r α β : ℝ),
      |d_star| ≤ 19 / 64 →
      0 < r →
      r ≤ 1 / 256 →
      r ≤ (if |d_star| < 19 / 64 then 19 / 64 - |d_star| else 1) / 2 →
      |d_v - d_star| < r →
      19 / 64 ≤ |d_v| →
      (if 0 ≤ d_star then (1 : ℝ) else -1) * d_w = |d_star| + r / 2 →
      0 < α → 0 ≤ β → α + β = 1 →
      d_z = α * d_w + β * d_v →
      19 / 64 < |d_z| := by
    intro d_star d_v d_w d_z r α β hd_le hr_pos hr_256 hr_gap hdiff hd_v hdw hα_pos hβ hαβ hdz
    have hd_eq : |d_star| = 19 / 64 := by
      rcases lt_or_eq_of_le hd_le with hd_lt | hd_eq
      · exfalso
        simp only [hd_lt, ↓reduceIte] at hr_gap
        have htri : |d_v| ≤ |d_star| + |d_v - d_star| := by
          calc |d_v|
              = |d_star + (d_v - d_star)| := congrArg abs (by ring)
            _ ≤ |d_star| + |d_v - d_star| := abs_add_le _ _
        linarith
      · exact hd_eq
    let s : ℝ := if 0 ≤ d_star then 1 else -1
    obtain ⟨hs_abs, _, hs_d, hs_bd⟩ := hSign d_star
    change |s| = 1 at hs_abs
    change s * d_star = |d_star| at hs_d
    change ∀ x : ℝ, s * x ≤ |x| ∧ -|x| ≤ s * x at hs_bd
    change s * d_w = |d_star| + r / 2 at hdw
    have hsv_pos : 0 < s * d_v := by
      have hdecomp : s * d_v = s * d_star + s * (d_v - d_star) := by ring
      have hlo : -|d_v - d_star| ≤ s * (d_v - d_star) := (hs_bd (d_v - d_star)).2
      linarith
    have hsv_eq : s * d_v = |d_v| := by
      calc s * d_v = |s * d_v| := (abs_of_pos hsv_pos).symm
        _ = |s| * |d_v| := abs_mul s d_v
        _ = |d_v| := by rw [hs_abs, one_mul]
    have hsv_ge : 19 / 64 ≤ s * d_v := by linarith
    have hsw_eq : s * d_w = 19 / 64 + r / 2 := by linarith
    have hsz_ge : 19 / 64 + α * (r / 2) ≤ s * d_z := by
      have hdecomp : s * d_z = α * (s * d_w) + β * (s * d_v) := by rw [hdz]; ring
      have h1 : α * (19 / 64 + r / 2) = α * (s * d_w) := by rw [hsw_eq]
      have h2 : β * (19 / 64) ≤ β * (s * d_v) := mul_le_mul_of_nonneg_left hsv_ge hβ
      have h3 : α * (19 / 64 + r / 2) + β * (19 / 64) = 19 / 64 + α * (r / 2) := by
        calc α * (19 / 64 + r / 2) + β * (19 / 64)
            = (α + β) * (19 / 64) + α * (r / 2) := by ring
          _ = 19 / 64 + α * (r / 2) := by rw [hαβ, one_mul]
      linarith
    have hdz_ge : 19 / 64 + α * (r / 2) ≤ |d_z| := le_trans hsz_ge (hs_bd d_z).1
    have hαr_pos : 0 < α * (r / 2) := mul_pos hα_pos (by linarith)
    linarith
  have hInnerModel : ∀ (v_star : R3) (δ_β : ℝ),
      0 ≤ v_star 0 →
      v_star 1 = c →
      plTorusDist v_star = 19 / 64 →
      0 < δ_β →
      ∃ (r : ℝ) (M : Set R3),
        0 < r ∧
        IsPreconnected M ∧
        (∀ w ∈ M,
          w ∈ plTorusShell (1 / 4) (5 / 16) ∧
          19 / 64 ≤ plTorusDist w ∧
          plTorusDist w ≤ 29 / 64 ∧
          0 ≤ w 0 ∧
          w 1 = c ∧
          dist w v_star < δ_β ∧
          w ≠ v_star) ∧
        (∀ v : R3, 0 ≤ v 0 → v 1 = c → 19 / 64 ≤ plTorusDist v → plTorusDist v ≤ 29 / 64 →
          dist v v_star < r → plTorusDist v < 5 / 16 ∧ (v ≠ v_star → v ∈ M)) := by
    intro v_star δ_β hv_0 hv_1 hv_19 hδ_β_pos
    have hv_star_sq : max (|v_star 0 - 2|) (|v_star 2|) = 19 / 64 := by
      have h := hEastDist_a v_star hv_0 hv_1 (by linarith [hv_19])
      linarith [hv_19]
    have hv_star_0_le : |v_star 0 - 2| ≤ 19 / 64 :=
      (le_max_left _ _).trans_eq hv_star_sq
    have hv_star_2_le : |v_star 2| ≤ 19 / 64 :=
      (le_max_right _ _).trans_eq hv_star_sq
    let g₀ : ℝ := if |v_star 0 - 2| < 19 / 64 then 19 / 64 - |v_star 0 - 2| else 1
    let g₂ : ℝ := if |v_star 2| < 19 / 64 then 19 / 64 - |v_star 2| else 1
    have hg₀_pos : 0 < g₀ := by dsimp [g₀]; split_ifs <;> linarith
    have hg₂_pos : 0 < g₂ := by dsimp [g₂]; split_ifs <;> linarith
    let r : ℝ := min (min (1 / 256) (δ_β / 4)) (min (g₀ / 2) (g₂ / 2))
    have hr_pos : 0 < r :=
      lt_min (lt_min (by norm_num) (by linarith)) (lt_min (by linarith) (by linarith))
    have hr_256 : r ≤ 1 / 256 := le_trans (min_le_left _ _) (min_le_left _ _)
    have hr_δ : r ≤ δ_β / 4 := le_trans (min_le_left _ _) (min_le_right _ _)
    have hr_g₀ : r ≤ g₀ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hr_g₂ : r ≤ g₂ / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    let s₀ : ℝ := if 0 ≤ v_star 0 - 2 then 1 else -1
    let s₂ : ℝ := if 0 ≤ v_star 2 then 1 else -1
    obtain ⟨hs₀_abs, hs₀_sq, hs₀_d, _⟩ := hSign (v_star 0 - 2)
    obtain ⟨hs₂_abs, hs₂_sq, hs₂_d, _⟩ := hSign (v_star 2)
    change |s₀| = 1 at hs₀_abs
    change s₀ * s₀ = 1 at hs₀_sq
    change s₀ * (v_star 0 - 2) = |v_star 0 - 2| at hs₀_d
    change |s₂| = 1 at hs₂_abs
    change s₂ * s₂ = 1 at hs₂_sq
    change s₂ * (v_star 2) = |v_star 2| at hs₂_d
    let M : Set R3 :=
      {v : R3 | v 1 = c ∧
        19 / 64 ≤ max (|v 0 - 2|) (|v 2|) ∧
        max (|v 0 - v_star 0|) (|v 2 - v_star 2|) < r ∧
        v ≠ v_star}
    let w₁ : R3 := BraidClosure.mkR3 (v_star 0 + s₀ * (r / 2)) c (v_star 2 + s₂ * (r / 2))
    have hw₁_0 : w₁ 0 = v_star 0 + s₀ * (r / 2) := by simp [w₁, BraidClosure.mkR3]
    have hw₁_1 : w₁ 1 = c := by simp [w₁, BraidClosure.mkR3]
    have hw₁_2 : w₁ 2 = v_star 2 + s₂ * (r / 2) := by simp [w₁, BraidClosure.mkR3]
    have hsw₁_0 : s₀ * (w₁ 0 - 2) = |v_star 0 - 2| + r / 2 := by
      calc s₀ * (w₁ 0 - 2)
          = s₀ * (v_star 0 - 2) + (s₀ * s₀) * (r / 2) := by rw [hw₁_0]; ring
        _ = |v_star 0 - 2| + r / 2 := by rw [hs₀_d, hs₀_sq, one_mul]
    have hsw₁_2 : s₂ * (w₁ 2) = |v_star 2| + r / 2 := by
      calc s₂ * (w₁ 2)
          = s₂ * (v_star 2) + (s₂ * s₂) * (r / 2) := by rw [hw₁_2]; ring
        _ = |v_star 2| + r / 2 := by rw [hs₂_d, hs₂_sq, one_mul]
    have hw₁_diff0 : |w₁ 0 - v_star 0| < r := by
      have hEq : w₁ 0 - v_star 0 = s₀ * (r / 2) := by rw [hw₁_0]; ring
      rw [hEq, abs_mul, hs₀_abs, one_mul, abs_of_pos (by linarith)]
      linarith
    have hw₁_diff2 : |w₁ 2 - v_star 2| < r := by
      have hEq : w₁ 2 - v_star 2 = s₂ * (r / 2) := by rw [hw₁_2]; ring
      rw [hEq, abs_mul, hs₂_abs, one_mul, abs_of_pos (by linarith)]
      linarith
    have hSegSub : ∀ v ∈ M, segment ℝ w₁ v ⊆ M := by
      rintro v ⟨hv_c, hv_sq, hv_box, hv_ne⟩ z ⟨α, β, hα, hβ, hαβ, rfl⟩
      rcases eq_or_lt_of_le hα with rfl | hα_pos
      · have hβ1 : β = 1 := by linarith
        subst hβ1
        rw [zero_smul, one_smul, zero_add]
        exact ⟨hv_c, hv_sq, hv_box, hv_ne⟩
      · have hv_box0 : |v 0 - v_star 0| < r := lt_of_le_of_lt (le_max_left _ _) hv_box
        have hv_box2 : |v 2 - v_star 2| < r := lt_of_le_of_lt (le_max_right _ _) hv_box
        have hz_1 : (α • w₁ + β • v) 1 = c := by
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hw₁_1, hv_c]
          calc α * c + β * c = (α + β) * c := by ring
            _ = c := by rw [hαβ, one_mul]
        have hz_box0 : |(α • w₁ + β • v) 0 - v_star 0| < r := by
          simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
            hConvexBox hα_pos hβ hαβ hw₁_diff0 hv_box0
        have hz_box2 : |(α • w₁ + β • v) 2 - v_star 2| < r := by
          simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
            hConvexBox hα_pos hβ hαβ hw₁_diff2 hv_box2
        have hz_sq_gt : 19 / 64 < max (|(α • w₁ + β • v) 0 - 2|) (|(α • w₁ + β • v) 2|) := by
          rcases le_max_iff.mp hv_sq with hv0_ge | hv2_ge
          · have hdiff0 : |(v 0 - 2) - (v_star 0 - 2)| < r := by
              simpa only [sub_sub_sub_cancel_right] using hv_box0
            have hdz0 : (α • w₁ + β • v) 0 - 2 = α * (w₁ 0 - 2) + β * (v 0 - 2) := by
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
              linarith [hαβ]
            exact lt_of_lt_of_le
              (hGuarded1D (v_star 0 - 2) (v 0 - 2) (w₁ 0 - 2) ((α • w₁ + β • v) 0 - 2) r α β
                hv_star_0_le hr_pos hr_256 hr_g₀ hdiff0 hv0_ge hsw₁_0 hα_pos hβ hαβ hdz0)
              (le_max_left _ _)
          · have hdz2 : (α • w₁ + β • v) 2 = α * w₁ 2 + β * v 2 := by
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            exact lt_of_lt_of_le
              (hGuarded1D (v_star 2) (v 2) (w₁ 2) ((α • w₁ + β • v) 2) r α β
                hv_star_2_le hr_pos hr_256 hr_g₂ hv_box2 hv2_ge hsw₁_2 hα_pos hβ hαβ hdz2)
              (le_max_right _ _)
        have hz_ne : α • w₁ + β • v ≠ v_star := by
          intro hEq
          rw [hEq, hv_star_sq] at hz_sq_gt
          exact lt_irrefl _ hz_sq_gt
        exact ⟨hz_1, le_of_lt hz_sq_gt, max_lt hz_box0 hz_box2, hz_ne⟩
    have hPreM : IsPreconnected M :=
      isPreconnected_of_forall w₁ (fun v hv =>
        ⟨segment ℝ w₁ v, hSegSub v hv, left_mem_segment ℝ w₁ v, right_mem_segment ℝ w₁ v,
          (convex_segment w₁ v).isPreconnected⟩)
    have hUpper : ∀ v : R3,
        max (|v 0 - v_star 0|) (|v 2 - v_star 2|) < r →
        max (|v 0 - 2|) (|v 2|) < 5 / 16 := by
      intro v hv_box
      have hd0 : |v 0 - v_star 0| < r := lt_of_le_of_lt (le_max_left _ _) hv_box
      have hd2 : |v 2 - v_star 2| < r := lt_of_le_of_lt (le_max_right _ _) hv_box
      have h0_lt : |v 0 - 2| < 5 / 16 := by
        have htri : |v 0 - 2| ≤ |v_star 0 - 2| + |v 0 - v_star 0| := by
          calc |v 0 - 2|
              = |(v_star 0 - 2) + (v 0 - v_star 0)| := congrArg abs (by ring)
            _ ≤ |v_star 0 - 2| + |v 0 - v_star 0| := abs_add_le _ _
        linarith
      have h2_lt : |v 2| < 5 / 16 := by
        have htri : |v 2| ≤ |v_star 2| + |v 2 - v_star 2| := by
          calc |v 2|
              = |v_star 2 + (v 2 - v_star 2)| := congrArg abs (by ring)
            _ ≤ |v_star 2| + |v 2 - v_star 2| := abs_add_le _ _
        linarith
      exact max_lt h0_lt h2_lt
    refine ⟨r, M, hr_pos, hPreM, ?_, ?_⟩
    · rintro w ⟨hw_1, hw_sq, hw_box, hw_ne⟩
      have hw_lt_516 : max (|w 0 - 2|) (|w 2|) < 5 / 16 := hUpper w hw_box
      obtain ⟨hw_0, hw_dist_eq⟩ := hEastDist_b w hw_1 (by linarith)
      have hw_ge : 19 / 64 ≤ plTorusDist w := by rw [hw_dist_eq]; exact hw_sq
      have hw_lt : plTorusDist w < 5 / 16 := by rw [hw_dist_eq]; exact hw_lt_516
      have hw_d0 : |w 0 - v_star 0| < r := lt_of_le_of_lt (le_max_left _ _) hw_box
      have hw_d2 : |w 2 - v_star 2| < r := lt_of_le_of_lt (le_max_right _ _) hw_box
      have hw_2r : dist w v_star < 2 * r :=
        hDist_lt_two_r w v_star r hr_pos hw_1 hv_1 hw_d0 hw_d2
      exact ⟨⟨by linarith, by linarith⟩, hw_ge, by linarith, hw_0, hw_1, by linarith, hw_ne⟩
    · intro v hv0 hv1 hv19 hv29 hdist
      have hv_dist_eq : plTorusDist v = max (|v 0 - 2|) (|v 2|) :=
        hEastDist_a v hv0 hv1 (by linarith)
      have hv_d0 : |v 0 - v_star 0| < r := lt_of_le_of_lt (hCoord_le_dist v v_star 0) hdist
      have hv_d2 : |v 2 - v_star 2| < r := lt_of_le_of_lt (hCoord_le_dist v v_star 2) hdist
      have hv_box : max (|v 0 - v_star 0|) (|v 2 - v_star 2|) < r := max_lt hv_d0 hv_d2
      refine ⟨by rw [hv_dist_eq]; exact hUpper v hv_box, fun hv_ne => ⟨hv1, ?_, hv_box, hv_ne⟩⟩
      rwa [← hv_dist_eq]
  
  rcases hq_bdry with h29 | h19
  · obtain ⟨hq_Ush, hβq⟩ := hStrict_out q hq_W (by linarith [h29])
    refine hTransfer (plTorusShell (7 / 16) (1 / 2)) β_out
      hCont_βout hInj_βout hMaps_βout hInv_βout hq_Ush hβq ?_
    intro δ_β hδ_β_pos
    obtain ⟨r, M, hr_pos, hPreM, hM_props, hM_hit⟩ :=
      hOuterModel (Φ_col q) δ_β hq_0 hq_1 h29 hδ_β_pos
    refine ⟨r, M, hr_pos, hPreM, hM_props, ?_⟩
    intro y hy_Sc hdist
    obtain ⟨hgt, hmem⟩ := hM_hit (Φ_col y) hy_Sc.2.1 hy_Sc.2.2 hy_Sc.1.2.2 hdist
    exact ⟨(hStrict_out y hy_Sc.1.1 hgt).2, hmem⟩
  · obtain ⟨hq_Ush, hβq⟩ := hStrict_in q hq_W (by linarith [h19])
    refine hTransfer (plTorusShell (1 / 4) (5 / 16)) β_in
      hCont_βin hInj_βin hMaps_βin hInv_βin hq_Ush hβq ?_
    intro δ_β hδ_β_pos
    obtain ⟨r, M, hr_pos, hPreM, hM_props, hM_hit⟩ :=
      hInnerModel (Φ_col q) δ_β hq_0 hq_1 h19 hδ_β_pos
    refine ⟨r, M, hr_pos, hPreM, hM_props, ?_⟩
    intro y hy_Sc hdist
    obtain ⟨hlt, hmem⟩ := hM_hit (Φ_col y) hy_Sc.2.1 hy_Sc.2.2 hy_Sc.1.2.1 hy_Sc.1.2.2 hdist
    exact ⟨(hStrict_in y hy_Sc.1.1 hlt).2, hmem⟩


theorem slice_vertex_link_arrows_connected_deg_le_one (V_out O_sub : Set R3) (σ_ori : ℝ) (β_out β_in Φ_col : R3 → R3)
    (R_box : ℝ) (planes : List (R3 × ℝ)) (sigs_W sigs_mid : List (List Bool))
    (c : ℝ) (stars : List (List Bool × R3 × List R3))
    (hσ_ori : σ_ori = 1 ∨ σ_ori = -1)
    (hCont_βout : ContinuousOn β_out (plTorusShell (7 / 16) (1 / 2)))
    (hInj_βout : Set.InjOn β_out (plTorusShell (7 / 16) (1 / 2)))
    (hMaps_βout : Set.MapsTo β_out (plTorusShell (7 / 16) (1 / 2)) (V_out \ O_sub))
    (hCont_βin : ContinuousOn β_in (plTorusShell (1 / 4) (5 / 16)))
    (hInj_βin : Set.InjOn β_in (plTorusShell (1 / 4) (5 / 16)))
    (hMaps_βin : Set.MapsTo β_in (plTorusShell (1 / 4) (5 / 16)) (V_out \ O_sub))
    (hCont_Φcol : ContinuousOn Φ_col (V_out \ O_sub))
    (hMaps_Φcol : Set.MapsTo Φ_col (V_out \ O_sub) (plTorusShell (1 / 4) (1 / 2)))
    (hInv_βout : ∀ u ∈ plTorusShell (7 / 16) (1 / 2), Φ_col (β_out u) = u)
    (hInv_βin : ∀ v ∈ plTorusShell (1 / 4) (5 / 16), Φ_col (β_in v) = v)
    (hMid_Φcol : ∀ y ∈ V_out \ O_sub,
      y ∉ β_out '' {u : R3 | u ∈ plTorusShell (7 / 16) (1 / 2) ∧ 7 / 16 < plTorusDist u} →
      y ∉ β_in '' {v : R3 | v ∈ plTorusShell (1 / 4) (5 / 16) ∧ plTorusDist v < 5 / 16} →
      Φ_col y ∈ plTorusShell (5 / 16) (7 / 16))
    (hArr : IsAdaptedSubShellArrangement V_out O_sub σ_ori Φ_col R_box planes sigs_W sigs_mid)
    (hc_Ioo : c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64))
    (hc_gen : ∀ v ∈ pullbackArrVerts R_box planes, (Φ_col v) 1 ≠ c)
    (hBundle : IsActiveArrangementStarBundle V_out O_sub σ_ori Φ_col R_box planes sigs_mid c stars) :
    ∀ v ∈ annSurfVerts (starsTriList stars),
      let arrows := annLinkArrows (starsTriList stars) v
      arrows ≠ [] ∧
      arrows.Nodup ∧
      (∀ e ∈ arrows, e.1 ≠ v ∧ e.2 ≠ v) ∧
      (∀ e ∈ arrows, e.1 ≠ e.2) ∧
      (∀ e ∈ arrows, (e.2, e.1) ∉ arrows) ∧
      (∀ e₁ ∈ arrows, ∀ e₂ ∈ arrows, e₁.1 = e₂.1 → e₁ = e₂) ∧
      (∀ e₁ ∈ arrows, ∀ e₂ ∈ arrows, e₁.2 = e₂.2 → e₁ = e₂) ∧
      (∀ e₁ ∈ arrows, ∀ e₂ ∈ arrows,
        Relation.ReflTransGen
          (fun x y => x ∈ arrows ∧ y ∈ arrows ∧ (x.2 = y.1 ∨ y.2 = x.1)) e₁ e₂) :=
by
  intro v hv
  obtain ⟨hNodup_fst, _, hStars_prop, hCarrier, _, hNodup_E,
    hNonCol, hSimp, hCent_inj, hCent_disj, _, _⟩ := id hBundle
  have hPoly : ∀ s ∈ stars, 3 ≤ s.2.2.length ∧ s.2.2.Nodup := by
    intro s hs
    obtain ⟨_, _, _, _, hStar_s⟩ := hStars_prop s hs
    exact ⟨hStar_s.1, hStar_s.2.1⟩
  refine star_bundle_link_arrows_deg_and_clopen_reduction stars v
    hNodup_fst hNodup_E hNonCol hSimp hPoly hCent_inj hCent_disj hv ?_
  intro hq_star δ₁ hδ₁
  have hMemTri : ∀ s ∈ stars, v ∈ s.2.2 →
      ∃ t ∈ pullbackStarTris s.2.1 s.2.2,
        v ∈ ({t.1, t.2.1, t.2.2} : Set R3) ∧
        s.2.1 ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by
    intro s _ hv_s
    obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp hv_s
    let j : Fin s.2.2.length := ⟨i, hi⟩
    let t : AnnTri3 :=
      (s.2.1, s.2.2[j.val]'j.isLt,
       s.2.2[(j.val + 1) % s.2.2.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))
    have ht_mem : t ∈ pullbackStarTris s.2.1 s.2.2 :=
      List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
    have hv_vert : v ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by
      have ht21 : t.2.1 = v := hi_eq
      rw [← ht21]
      exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    have hb_vert : s.2.1 ∈ ({t.1, t.2.1, t.2.2} : Set R3) :=
      Set.mem_insert _ _
    exact ⟨t, ht_mem, hv_vert, hb_vert⟩
  obtain ⟨s₀, hs₀, hv_s₀⟩ := hq_star
  obtain ⟨t₀, ht₀_star, hv_t₀, _⟩ := hMemTri s₀ hs₀ hv_s₀
  have ht₀_K : t₀ ∈ starsTriList stars :=
    List.mem_flatMap.mpr ⟨s₀, hs₀, ht₀_star⟩
  have hv_carr : v ∈ annSurfCarrier (starsTriList stars) :=
    ⟨t₀, ht₀_K, subset_convexHull ℝ _ hv_t₀⟩
  let S_c : Set R3 :=
    {y : R3 | y ∈ annSubShell V_out O_sub Φ_col ∧ 0 ≤ (Φ_col y) 0 ∧ (Φ_col y) 1 = c}
  have hv_Sc : v ∈ S_c := by
    change v ∈ {y : R3 | y ∈ annSubShell V_out O_sub Φ_col ∧ 0 ≤ (Φ_col y) 0 ∧ (Φ_col y) 1 = c}
    rwa [← hCarrier]
  have h19 : 19 / 64 ≤ plTorusDist (Φ_col v) := hv_Sc.1.2.1
  have h29 : plTorusDist (Φ_col v) ≤ 29 / 64 := hv_Sc.1.2.2
  have hIntOrBdry :
      (19 / 64 < plTorusDist (Φ_col v) ∧ plTorusDist (Φ_col v) < 29 / 64) ∨
      (plTorusDist (Φ_col v) = 29 / 64 ∨ plTorusDist (Φ_col v) = 19 / 64) := by
    rcases lt_or_eq_of_le h19 with h19_lt | h19_eq
    · rcases lt_or_eq_of_le h29 with h29_lt | h29_eq
      · exact Or.inl ⟨h19_lt, h29_lt⟩
      · exact Or.inr (Or.inl h29_eq)
    · exact Or.inr (Or.inr h19_eq.symm)
  rcases hIntOrBdry with hv_int | hv_bdry
  · exact interior_slice_vertex_punctured_witness V_out O_sub σ_ori Φ_col
      R_box planes sigs_W sigs_mid c stars v δ₁
      hCont_Φcol hMaps_Φcol hArr hc_Ioo hc_gen hBundle ⟨s₀, hs₀, hv_s₀⟩ hv_int hδ₁
  · obtain ⟨Z, hPreZ, hSubZ, hChord⟩ :=
      collar_bdry_slice_vertex_punctured_witness V_out O_sub β_out β_in Φ_col c v δ₁
        hCont_βout hInj_βout hMaps_βout hCont_βin hInj_βin hMaps_βin
        hCont_Φcol hMaps_Φcol hInv_βout hInv_βin hMid_Φcol hc_Ioo hv_Sc hv_bdry hδ₁
    refine ⟨Z, hPreZ, ?_, ?_⟩
    · rw [hCarrier]
      exact hSubZ
    · intro s hs hv_s
      obtain ⟨t_s, ht_s_star, hv_ts, hb_ts⟩ := hMemTri s hs hv_s
      have ht_s_K : t_s ∈ starsTriList stars :=
        List.mem_flatMap.mpr ⟨s, hs, ht_s_star⟩
      have hSeg_tri : segment ℝ v s.2.1 ⊆ annTriSet t_s :=
        segment_subset_convexHull hv_ts hb_ts
      have hSeg_Sc : segment ℝ v s.2.1 ⊆ S_c := by
        intro y hy
        change y ∈ {y : R3 | y ∈ annSubShell V_out O_sub Φ_col ∧ 0 ≤ (Φ_col y) 0 ∧ (Φ_col y) 1 = c}
        rw [← hCarrier]
        exact ⟨t_s, ht_s_K, hSeg_tri hy⟩
      have hb_ne : s.2.1 ≠ v := hCent_disj s hs s hs v hv_s
      obtain ⟨y, hyZ, hySeg⟩ := hChord s.2.1 hb_ne hSeg_Sc
      exact ⟨y, hyZ, ⟨t_s, ht_s_star, hSeg_tri hySeg⟩⟩

