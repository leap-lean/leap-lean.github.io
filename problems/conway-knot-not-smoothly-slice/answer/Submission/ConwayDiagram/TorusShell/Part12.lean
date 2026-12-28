import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part86
import Submission.ConwayDiagram.TorusShell.Part11

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem radial_cone_square_to_parallelogram_transfer : ∀ (hCutPlanes : ∀ (planes : List (R3 × ℝ)) (S : List AnnTri3),
        IsOrientedTriSurf2 S →
        (let S' := cutSurfByPlanes planes S;
         (S ≠ [] → S' ≠ []) ∧ IsOrientedTriSurf2 S' ∧
         annSurfCarrier S' = annSurfCarrier S ∧ annBdryCarrier S' = annBdryCarrier S ∧
         annNegTwoChi S' = annNegTwoChi S ∧
         (∀ t' ∈ S', ∃ t ∈ S, annTriSet t' ⊆ annTriSet t) ∧
         (∀ t' ∈ S', ∀ p ∈ planes,
           (∀ y ∈ annTriSet t', inner ℝ p.1 y ≤ p.2) ∨
           (∀ y ∈ annTriSet t', p.2 ≤ inner ℝ p.1 y))))
      (K_sq : List AnnTri3) (Ψ_sq : ℝ × ℝ → R3) (g_in g_out : R3 → R3)
      (M_in k M_out : ℕ) (s_pts : List ℝ) (x_in' x_out' : ℤ → ℝ),
      let L := M_in + k + M_out + k
      (hMin : 1 ≤ M_in) → (hk : 1 ≤ k) → (hMout : 1 ≤ M_out) →
      K_sq ≠ [] →
      IsPAOnTriSurf K_sq (lift02 '' closedSquare2 1) (fun u => Ψ_sq (u 0, u 2)) →
      (∀ d ∈ K_sq, 0 < annTriDet02 d) →
      annBdryCarrier K_sq =
        lift02 '' {p : ℝ × ℝ | p ∈ closedSquare2 1 ∧ max (|p.1|) (|p.2|) = 1} →
      (hLen_s : s_pts.length = L + 1) →
      s_pts.head? = some 0 →
      s_pts.getLast? = some 8 →
      StrictMono (fun i : Fin s_pts.length => s_pts[i.val]'i.isLt) →
      StrictMono x_in' →
      (∀ m : ℤ, x_in' (m + (M_in : ℤ)) = x_in' m + 4) →
      StrictMono x_out' →
      (∀ m : ℤ, x_out' (m + (M_out : ℤ)) = x_out' m + 4) →
      (∀ j : Fin M_in, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
        let s := (1 - lam) * (s_pts[j.val]'(by have hj := j.isLt; dsimp only [L] at *; omega)) +
                 lam * (s_pts[j.val + 1]'(by have hj := j.isLt; dsimp only [L] at *; omega))
        Ψ_sq (sqPerimParam 1 s) =
          g_in (modelCoreStripMap ((1 - lam) * x_in' (j.val : ℤ) + lam * x_in' ((j.val : ℤ) + 1), 0))) →
      (∀ j : Fin M_out, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
        let idx := M_in + k + M_out - j.val
        let s := (1 - lam) * (s_pts[idx]'(by have hj := j.isLt; dsimp only [idx, L] at *; omega)) +
                 lam * (s_pts[idx - 1]'(by have hj := j.isLt; dsimp only [idx, L] at *; omega))
        Ψ_sq (sqPerimParam 1 s) =
          g_out (modelCoreStripMap ((1 - lam) * x_out' (j.val : ℤ) + lam * x_out' ((j.val : ℤ) + 1), 1))) →
      (∀ p₁ ∈ closedSquare2 1, ∀ p₂ ∈ closedSquare2 1,
        Ψ_sq p₁ = Ψ_sq p₂ ↔
          p₁ = p₂ ∨
          ∃ (i : Fin k) (lam : ℝ), lam ∈ Set.Icc (0 : ℝ) 1 ∧
            let pR := sqPerimParam 1
              ((1 - lam) * (s_pts[M_in + i.val]'(by have hi := i.isLt; dsimp only [L] at *; omega)) +
               lam * (s_pts[M_in + i.val + 1]'(by have hi := i.isLt; dsimp only [L] at *; omega)))
            let pL := sqPerimParam 1
              ((1 - lam) * (s_pts[L - i.val]'(by have hi := i.isLt; dsimp only [L] at *; omega)) +
               lam * (s_pts[L - 1 - i.val]'(by have hi := i.isLt; dsimp only [L] at *; omega)))
            (p₁ = pL ∧ p₂ = pR) ∨ (p₁ = pR ∧ p₂ = pL)) →
      ∃ (K_P : List AnnTri3) (F_P : R3 → R3),
        let x_in0 := x_in' 0
        let x_out0 := x_out' 0
        K_P ≠ [] ∧
        IsPAOnTriSurf K_P (slantedPara3 x_in0 x_out0) F_P ∧
        (∀ d ∈ K_P, 0 < annTriDet02 d) ∧
        annBdryCarrier K_P = slantedParaBdry3 x_in0 x_out0 ∧
        F_P '' slantedPara3 x_in0 x_out0 = Ψ_sq '' closedSquare2 1 ∧
        (∀ x ∈ Set.Icc x_in0 (x_in0 + 4),
          F_P (lift02 (x, 0)) = g_in (modelCoreStripMap (x, 0))) ∧
        (∀ x ∈ Set.Icc x_out0 (x_out0 + 4),
          F_P (lift02 (x, 1)) = g_out (modelCoreStripMap (x, 1))) ∧
        (∀ u₁ ∈ slantedPara3 x_in0 x_out0, ∀ u₂ ∈ slantedPara3 x_in0 x_out0,
          F_P u₁ = F_P u₂ ↔
            u₁ = u₂ ∨
            ∃ y ∈ Set.Icc (0 : ℝ) 1,
              (u₁ = lift02 (paraLeftPt x_in0 x_out0 y) ∧
               u₂ = lift02 (paraLeftPt x_in0 x_out0 y + (4, 0))) ∨
              (u₁ = lift02 (paraLeftPt x_in0 x_out0 y + (4, 0)) ∧
               u₂ = lift02 (paraLeftPt x_in0 x_out0 y))) :=
by
  intro hCutPlanes K_sq Ψ_sq g_in g_out M_in k M_out s_pts x_in' x_out' L
    hMin hk hMout hNe_sq hPA_sq hDet_sq hBdry_sq
    hLen_s hHead_s hLast_s hMono_s
    hMono_xin' hPer_xin' hMono_xout' hPer_xout'
    hBot_Ψsq hTop_Ψsq hTwin_Ψsq
  let x_in0 : ℝ := x_in' 0
  let x_out0 : ℝ := x_out' 0
  obtain ⟨hOri_sq, hCar_sq, hCont_Ψlift, hAff_sq⟩ := hPA_sq

  have hPerim_in_sq : ∀ s : ℝ, sqPerimParam 1 s ∈ closedSquare2 1 := by
    intro s
    have hr : ¬ ((1 : ℝ) ≤ 0) := by norm_num
    let u : ℝ := s - (8 * (1 : ℝ)) * (Int.floor (s / (8 * (1 : ℝ))) : ℝ)
    have hfl_le : (Int.floor (s / (8 * (1 : ℝ))) : ℝ) ≤ s / (8 * (1 : ℝ)) := Int.floor_le _
    have hlt_fl : s / (8 * (1 : ℝ)) < (Int.floor (s / (8 * (1 : ℝ))) : ℝ) + 1 :=
      Int.lt_floor_add_one _
    have hu0 : 0 ≤ u := by dsimp only [u]; linarith
    have hu8 : u < 8 := by dsimp only [u]; linarith
    unfold sqPerimParam closedSquare2
    simp only [hr, ↓reduceIte]
    change |(if u < 2 * 1 then ((1 : ℝ), -1 + u)
      else if u < 4 * 1 then (3 * 1 - u, 1)
      else if u < 6 * 1 then (-1, 5 * 1 - u)
      else (-7 * 1 + u, -1)).1| ≤ 1 ∧
      |(if u < 2 * 1 then ((1 : ℝ), -1 + u)
      else if u < 4 * 1 then (3 * 1 - u, 1)
      else if u < 6 * 1 then (-1, 5 * 1 - u)
      else (-7 * 1 + u, -1)).2| ≤ 1
    split_ifs <;> refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩,
      abs_le.mpr ⟨by linarith, by linarith⟩⟩

  have hLift02_eta : ∀ w ∈ lift02 '' closedSquare2 1,
      (w 0, w 2) ∈ closedSquare2 1 ∧ lift02 (w 0, w 2) = w := by
    rintro w ⟨p, hp, rfl⟩
    refine ⟨hp, ?_⟩
    ext i
    fin_cases i <;> rfl

  have hConv08 : ∀ {a b lam : ℝ},
      a ∈ Set.Icc (0 : ℝ) 8 → b ∈ Set.Icc (0 : ℝ) 8 → lam ∈ Set.Icc (0 : ℝ) 1 →
      (1 - lam) * a + lam * b ∈ Set.Icc (0 : ℝ) 8 := by
    rintro a b lam ⟨ha0, ha8⟩ ⟨hb0, hb8⟩ ⟨hl0, hl1⟩
    exact ⟨by nlinarith, by nlinarith⟩

  obtain ⟨τ, τ_inv, ts, hs_Icc, hτ0, hτ8, hMono_τ, hMaps_τ, hMaps_τinv,
      hLeft_τ, hRight_τ, hLen_ts, hFirst_ts, hLast_ts, hMono_ts,
      hMem0, hMem2, hMem4, hMem6, hMem8, hSectors,
      hBot_sync, hTop_sync, hCut_sync, hCut_cover⟩ :=
    perim_piecewise_affine_reparam_and_seam_sync M_in k M_out s_pts x_in' x_out'
      hMin hk hMout hLen_s hHead_s hLast_s hMono_s
      hMono_xin' hPer_xin' hMono_xout' hPer_xout'

  obtain ⟨Φ_tilde, Φ_tilde_inv, hCont_Φ, hCont_Φinv, hMaps_Φ, hMaps_Φinv,
      hLeft_Φ, hRight_Φ, hBdry_Φ, hBot_Φ, hTop_Φ, hCut_Φ, hTri_Φ⟩ :=
    radial_sector_square_to_para_pl_homeo x_in0 x_out0 τ τ_inv ts
      hτ0 hτ8 hMono_τ hMaps_τ hMaps_τinv hLeft_τ hRight_τ
      hLen_ts hFirst_ts hLast_ts hMono_ts
      hMem0 hMem2 hMem4 hMem6 hMem8 hSectors

  let radPlanes : List (R3 × ℝ) :=
    ts.map (fun t => let p := sqPerimParam 1 t; (BraidClosure.mkR3 (-p.2) 0 p.1, (0 : ℝ)))
  let K_sq_rad : List AnnTri3 := cutSurfByPlanes radPlanes K_sq
  obtain ⟨hNe_rad_imp, hOri_rad, hCar_rad, hBdry_rad, _hChi_rad, hSub_rad, hSign_rad⟩ :=
    hCutPlanes radPlanes K_sq hOri_sq
  have hNe_rad : K_sq_rad ≠ [] := hNe_rad_imp hNe_sq
  have hDet_rad : ∀ d ∈ K_sq_rad, 0 < annTriDet02 d :=
    cut_surf_by_planes_preserves_pos_det02 radPlanes K_sq hDet_sq
  have hCar_rad_eq : annSurfCarrier K_sq_rad = lift02 '' closedSquare2 1 :=
    hCar_rad.trans hCar_sq
  have hTriSub_sq : ∀ d ∈ K_sq_rad, annTriSet d ⊆ lift02 '' closedSquare2 1 := by
    intro d hd y hy
    rw [← hCar_rad_eq]
    exact ⟨d, hd, hy⟩
  have hInj_Φ : Set.InjOn Φ_tilde (lift02 '' closedSquare2 1) := by
    intro u₁ hu₁ u₂ hu₂ hEq
    calc u₁ = Φ_tilde_inv (Φ_tilde u₁) := (hLeft_Φ u₁ hu₁).symm
      _ = Φ_tilde_inv (Φ_tilde u₂) := by rw [hEq]
      _ = u₂ := hLeft_Φ u₂ hu₂
  have hAff_Φ_rad : ∀ d ∈ K_sq_rad, ∃ B : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_tilde B (annTriSet d) := by
    intro d hd
    obtain ⟨_, B, _, hEqB, _, _⟩ :=
      hTri_Φ d (hTriSub_sq d hd) (hDet_rad d hd) (hSign_rad d hd)
    exact ⟨B, hEqB⟩

  let K_P : List AnnTri3 := K_sq_rad.map (fun d => (Φ_tilde d.1, Φ_tilde d.2.1, Φ_tilde d.2.2))
  let F_P : R3 → R3 := fun v => Ψ_sq ((Φ_tilde_inv v) 0, (Φ_tilde_inv v) 2)
  obtain ⟨hOri_KP, hCar_KP, hBdry_KP, _hChi_KP⟩ :=
    tri_surf_inj_piecewise_affine_pushforward K_sq_rad (lift02 '' closedSquare2 1) Φ_tilde
      hOri_rad hCar_rad_eq.subset hInj_Φ hAff_Φ_rad

  refine ⟨K_P, F_P, ?_⟩
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · 
    intro hEmpty
    exact hNe_rad (List.map_eq_nil_iff.mp hEmpty)
  · 
    refine ⟨hOri_KP, ?_, ?_, ?_⟩
    · rw [hCar_KP, hCar_rad_eq]
      apply Set.Subset.antisymm
      · rintro v ⟨u, hu, rfl⟩
        exact hMaps_Φ hu
      · intro v hv
        exact ⟨Φ_tilde_inv v, hMaps_Φinv hv, hRight_Φ v hv⟩
    · change ContinuousOn ((fun u : R3 => Ψ_sq (u 0, u 2)) ∘ Φ_tilde_inv) (slantedPara3 x_in0 x_out0)
      exact hCont_Ψlift.comp hCont_Φinv hMaps_Φinv
    · intro d' hd'
      rcases List.mem_map.mp hd' with ⟨d, hd, rfl⟩
      obtain ⟨d₀, hd₀, hSub_d₀⟩ := hSub_rad d hd
      obtain ⟨A₀, hA₀⟩ := hAff_sq d₀ hd₀
      obtain ⟨_, _, B_inv, _, hEq_Binv, hMaps_Binv⟩ :=
        hTri_Φ d (hTriSub_sq d hd) (hDet_rad d hd) (hSign_rad d hd)
      refine ⟨A₀.comp B_inv, fun v hv => ?_⟩
      change (fun u : R3 => Ψ_sq (u 0, u 2)) (Φ_tilde_inv v) = A₀ (B_inv v)
      rw [hEq_Binv hv]
      exact hA₀ (hSub_d₀ (hMaps_Binv hv))
  · 
    intro d' hd'
    rcases List.mem_map.mp hd' with ⟨d, hd, rfl⟩
    exact (hTri_Φ d (hTriSub_sq d hd) (hDet_rad d hd) (hSign_rad d hd)).1
  · 
    rw [hBdry_KP, hBdry_rad, hBdry_sq, hBdry_Φ]
  · 
    apply Set.Subset.antisymm
    · rintro y ⟨v, hv, rfl⟩
      obtain ⟨hp, _⟩ := hLift02_eta (Φ_tilde_inv v) (hMaps_Φinv hv)
      exact ⟨((Φ_tilde_inv v) 0, (Φ_tilde_inv v) 2), hp, rfl⟩
    · rintro y ⟨p, hp, rfl⟩
      have hu_mem : lift02 p ∈ lift02 '' closedSquare2 1 := ⟨p, hp, rfl⟩
      have hv_mem : Φ_tilde (lift02 p) ∈ slantedPara3 x_in0 x_out0 := hMaps_Φ hu_mem
      refine ⟨Φ_tilde (lift02 p), hv_mem, ?_⟩
      dsimp only [F_P]
      rw [hLeft_Φ (lift02 p) hu_mem]
      rfl
  · 
    intro x hx
    obtain ⟨j, lam, hlam, hx_eq, hτ_s⟩ := hBot_sync x hx
    have hj0_lt : j.val < s_pts.length := by have := j.isLt; omega
    have hj1_lt : j.val + 1 < s_pts.length := by have := j.isLt; omega
    let s : ℝ := (1 - lam) * (s_pts[j.val]'hj0_lt) + lam * (s_pts[j.val + 1]'hj1_lt)
    have hs_mem : s ∈ Set.Icc (0 : ℝ) 8 :=
      hConv08 (hs_Icc ⟨j.val, hj0_lt⟩) (hs_Icc ⟨j.val + 1, hj1_lt⟩) hlam
    have hΦ_eq : Φ_tilde (lift02 (sqPerimParam 1 s)) = lift02 (x, 0) :=
      hBot_Φ s hs_mem x hx hτ_s
    have hu_mem : lift02 (sqPerimParam 1 s) ∈ lift02 '' closedSquare2 1 :=
      ⟨sqPerimParam 1 s, hPerim_in_sq s, rfl⟩
    have hinv_eq : Φ_tilde_inv (lift02 (x, 0)) = lift02 (sqPerimParam 1 s) := by
      rw [← hΦ_eq, hLeft_Φ _ hu_mem]
    dsimp only [F_P]
    rw [hinv_eq]
    change Ψ_sq (sqPerimParam 1 s) = g_in (modelCoreStripMap (x, 0))
    have hbot := hBot_Ψsq j lam hlam
    dsimp only at hbot
    rw [hbot, ← hx_eq]
  · 
    intro x hx
    obtain ⟨j, lam, hlam, hx_eq, hτ_s⟩ := hTop_sync x hx
    let idx : ℕ := M_in + k + M_out - j.val
    have hidx_lt : idx < s_pts.length := by have := j.isLt; dsimp only [idx, L] at *; omega
    have hidx1_lt : idx - 1 < s_pts.length := by have := j.isLt; dsimp only [idx, L] at *; omega
    let s : ℝ := (1 - lam) * (s_pts[idx]'hidx_lt) + lam * (s_pts[idx - 1]'hidx1_lt)
    have hs_mem : s ∈ Set.Icc (0 : ℝ) 8 :=
      hConv08 (hs_Icc ⟨idx, hidx_lt⟩) (hs_Icc ⟨idx - 1, hidx1_lt⟩) hlam
    have hΦ_eq : Φ_tilde (lift02 (sqPerimParam 1 s)) = lift02 (x, 1) :=
      hTop_Φ s hs_mem x hx hτ_s
    have hu_mem : lift02 (sqPerimParam 1 s) ∈ lift02 '' closedSquare2 1 :=
      ⟨sqPerimParam 1 s, hPerim_in_sq s, rfl⟩
    have hinv_eq : Φ_tilde_inv (lift02 (x, 1)) = lift02 (sqPerimParam 1 s) := by
      rw [← hΦ_eq, hLeft_Φ _ hu_mem]
    dsimp only [F_P]
    rw [hinv_eq]
    change Ψ_sq (sqPerimParam 1 s) = g_out (modelCoreStripMap (x, 1))
    have htop := hTop_Ψsq j lam hlam
    dsimp only at htop
    rw [htop, ← hx_eq]
  · 
    intro u₁ hu₁ u₂ hu₂
    obtain ⟨hp₁, hη₁⟩ := hLift02_eta (Φ_tilde_inv u₁) (hMaps_Φinv hu₁)
    obtain ⟨hp₂, hη₂⟩ := hLift02_eta (Φ_tilde_inv u₂) (hMaps_Φinv hu₂)
    let p₁ : ℝ × ℝ := ((Φ_tilde_inv u₁) 0, (Φ_tilde_inv u₁) 2)
    let p₂ : ℝ × ℝ := ((Φ_tilde_inv u₂) 0, (Φ_tilde_inv u₂) 2)
    have hu₁_eq : u₁ = Φ_tilde (lift02 p₁) := by
      dsimp only [p₁]
      rw [hη₁, hRight_Φ u₁ hu₁]
    have hu₂_eq : u₂ = Φ_tilde (lift02 p₂) := by
      dsimp only [p₂]
      rw [hη₂, hRight_Φ u₂ hu₂]
    change Ψ_sq p₁ = Ψ_sq p₂ ↔ _
    constructor
    · intro hΨ_eq
      rcases (hTwin_Ψsq p₁ hp₁ p₂ hp₂).mp hΨ_eq with hp_eq | ⟨i, lam, hlam, hcases⟩
      · left
        rw [hu₁_eq, hu₂_eq, hp_eq]
      · right
        obtain ⟨hy_mem, hτ_R, hτ_L⟩ := hCut_sync i lam hlam
        let y : ℝ := ((i.val : ℝ) + lam) / (k : ℝ)
        have hR0_lt : M_in + i.val < s_pts.length := by have := i.isLt; omega
        have hR1_lt : M_in + i.val + 1 < s_pts.length := by have := i.isLt; omega
        have hL0_lt : L - i.val < s_pts.length := by have := i.isLt; dsimp only [L] at *; omega
        have hL1_lt : L - 1 - i.val < s_pts.length := by have := i.isLt; dsimp only [L] at *; omega
        let sR : ℝ := (1 - lam) * (s_pts[M_in + i.val]'hR0_lt) +
                      lam * (s_pts[M_in + i.val + 1]'hR1_lt)
        let sL : ℝ := (1 - lam) * (s_pts[L - i.val]'hL0_lt) +
                      lam * (s_pts[L - 1 - i.val]'hL1_lt)
        have hsR_mem : sR ∈ Set.Icc (0 : ℝ) 8 :=
          hConv08 (hs_Icc ⟨M_in + i.val, hR0_lt⟩) (hs_Icc ⟨M_in + i.val + 1, hR1_lt⟩) hlam
        have hsL_mem : sL ∈ Set.Icc (0 : ℝ) 8 :=
          hConv08 (hs_Icc ⟨L - i.val, hL0_lt⟩) (hs_Icc ⟨L - 1 - i.val, hL1_lt⟩) hlam
        have hΦ_R : Φ_tilde (lift02 (sqPerimParam 1 sR)) =
            lift02 (paraLeftPt x_in0 x_out0 y + (4, 0)) :=
          (hCut_Φ sR hsR_mem y hy_mem).1 hτ_R
        have hΦ_L : Φ_tilde (lift02 (sqPerimParam 1 sL)) =
            lift02 (paraLeftPt x_in0 x_out0 y) :=
          (hCut_Φ sL hsL_mem y hy_mem).2 hτ_L
        refine ⟨y, hy_mem, ?_⟩
        dsimp only at hcases
        rcases hcases with ⟨hp₁_eq, hp₂_eq⟩ | ⟨hp₁_eq, hp₂_eq⟩
        · left
          exact ⟨by rw [hu₁_eq, hp₁_eq]; exact hΦ_L,
                 by rw [hu₂_eq, hp₂_eq]; exact hΦ_R⟩
        · right
          exact ⟨by rw [hu₁_eq, hp₁_eq]; exact hΦ_R,
                 by rw [hu₂_eq, hp₂_eq]; exact hΦ_L⟩
    · rintro (rfl | ⟨y, hy_mem, hcases⟩)
      · rfl
      · obtain ⟨i, lam, hlam, hy_eq⟩ := hCut_cover y hy_mem
        obtain ⟨_, hτ_R, hτ_L⟩ := hCut_sync i lam hlam
        have hR0_lt : M_in + i.val < s_pts.length := by have := i.isLt; omega
        have hR1_lt : M_in + i.val + 1 < s_pts.length := by have := i.isLt; omega
        have hL0_lt : L - i.val < s_pts.length := by have := i.isLt; dsimp only [L] at *; omega
        have hL1_lt : L - 1 - i.val < s_pts.length := by have := i.isLt; dsimp only [L] at *; omega
        let sR : ℝ := (1 - lam) * (s_pts[M_in + i.val]'hR0_lt) +
                      lam * (s_pts[M_in + i.val + 1]'hR1_lt)
        let sL : ℝ := (1 - lam) * (s_pts[L - i.val]'hL0_lt) +
                      lam * (s_pts[L - 1 - i.val]'hL1_lt)
        have hsR_mem : sR ∈ Set.Icc (0 : ℝ) 8 :=
          hConv08 (hs_Icc ⟨M_in + i.val, hR0_lt⟩) (hs_Icc ⟨M_in + i.val + 1, hR1_lt⟩) hlam
        have hsL_mem : sL ∈ Set.Icc (0 : ℝ) 8 :=
          hConv08 (hs_Icc ⟨L - i.val, hL0_lt⟩) (hs_Icc ⟨L - 1 - i.val, hL1_lt⟩) hlam
        have hΦ_R : Φ_tilde (lift02 (sqPerimParam 1 sR)) =
            lift02 (paraLeftPt x_in0 x_out0 y + (4, 0)) := by
          rw [hy_eq]
          exact (hCut_Φ sR hsR_mem (((i.val : ℝ) + lam) / (k : ℝ))
            (hy_eq ▸ hy_mem)).1 hτ_R
        have hΦ_L : Φ_tilde (lift02 (sqPerimParam 1 sL)) =
            lift02 (paraLeftPt x_in0 x_out0 y) := by
          rw [hy_eq]
          exact (hCut_Φ sL hsL_mem (((i.val : ℝ) + lam) / (k : ℝ))
            (hy_eq ▸ hy_mem)).2 hτ_L
        have huR_mem : lift02 (sqPerimParam 1 sR) ∈ lift02 '' closedSquare2 1 :=
          ⟨sqPerimParam 1 sR, hPerim_in_sq sR, rfl⟩
        have huL_mem : lift02 (sqPerimParam 1 sL) ∈ lift02 '' closedSquare2 1 :=
          ⟨sqPerimParam 1 sL, hPerim_in_sq sL, rfl⟩
        have hinv_R : Φ_tilde_inv (lift02 (paraLeftPt x_in0 x_out0 y + (4, 0))) =
            lift02 (sqPerimParam 1 sR) := by
          rw [← hΦ_R, hLeft_Φ _ huR_mem]
        have hinv_L : Φ_tilde_inv (lift02 (paraLeftPt x_in0 x_out0 y)) =
            lift02 (sqPerimParam 1 sL) := by
          rw [← hΦ_L, hLeft_Φ _ huL_mem]
        refine (hTwin_Ψsq p₁ hp₁ p₂ hp₂).mpr (Or.inr ⟨i, lam, hlam, ?_⟩)
        dsimp only
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · left
          refine ⟨?_, ?_⟩
          · dsimp only [p₁]; rw [hinv_L]; rfl
          · dsimp only [p₂]; rw [hinv_R]; rfl
        · right
          refine ⟨?_, ?_⟩
          · dsimp only [p₁]; rw [hinv_R]; rfl
          · dsimp only [p₂]; rw [hinv_L]; rfl


theorem parallelogram_fold_to_core_tri_surf : ∀ (hCutPlanes : ∀ (planes : List (R3 × ℝ)) (S : List AnnTri3),
        IsOrientedTriSurf2 S →
        (let S' := cutSurfByPlanes planes S;
         (S ≠ [] → S' ≠ []) ∧ IsOrientedTriSurf2 S' ∧
         annSurfCarrier S' = annSurfCarrier S ∧ annBdryCarrier S' = annBdryCarrier S ∧
         annNegTwoChi S' = annNegTwoChi S ∧
         (∀ t' ∈ S', ∃ t ∈ S, annTriSet t' ⊆ annTriSet t) ∧
         (∀ t' ∈ S', ∀ p ∈ planes,
           (∀ y ∈ annTriSet t', inner ℝ p.1 y ≤ p.2) ∨
           (∀ y ∈ annTriSet t', p.2 ≤ inner ℝ p.1 y))))
      (hStripCont : ContinuousOn modelCoreStripMap {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ 1})
      (hStripAff : ∀ m : ℤ,
        let cellLo : Set (ℝ × ℝ) :=
          {p : ℝ × ℝ | (m : ℝ) ≤ p.1 ∧ p.1 ≤ (m : ℝ) + 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ p.1 - (m : ℝ)}
        let cellHi : Set (ℝ × ℝ) :=
          {p : ℝ × ℝ | (m : ℝ) ≤ p.1 ∧ p.1 ≤ (m : ℝ) + 1 ∧ p.1 - (m : ℝ) ≤ p.2 ∧ p.2 ≤ 1}
        (∃ A_lo : (ℝ × ℝ) →ᵃ[ℝ] R3,
          Set.EqOn modelCoreStripMap A_lo cellLo ∧
          ∀ T : Tri2D, triHull2D T ⊆ cellLo →
            0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
            0 < annTriDet02 (modelCoreStripMap T.1, modelCoreStripMap T.2.2, modelCoreStripMap T.2.1)) ∧
        (∃ A_hi : (ℝ × ℝ) →ᵃ[ℝ] R3,
          Set.EqOn modelCoreStripMap A_hi cellHi ∧
          ∀ T : Tri2D, triHull2D T ⊆ cellHi →
            0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
            0 < annTriDet02 (modelCoreStripMap T.1, modelCoreStripMap T.2.2, modelCoreStripMap T.2.1)))
      (hStripRad : ∀ p : ℝ × ℝ, 0 ≤ p.2 → p.2 ≤ 1 →
        modelCoreStripMap p ∈ annModelCore ∧
        plTorusDist (modelCoreStripMap p) = (1 - p.2) * (39 / 128) + p.2 * (57 / 128))
      (hStripSurj : ∀ x_in0 x_out0 : ℝ,
        (fun u : R3 => modelCoreStripMap (u 0, u 2)) '' slantedPara3 x_in0 x_out0 = annModelCore)
      (hStripEq : ∀ p₁ : ℝ × ℝ, 0 ≤ p₁.2 → p₁.2 ≤ 1 →
        ∀ p₂ : ℝ × ℝ, 0 ≤ p₂.2 → p₂.2 ≤ 1 →
          (modelCoreStripMap p₁ = modelCoreStripMap p₂ ↔
            p₁.2 = p₂.2 ∧ ∃ q : ℤ, p₁.1 - p₂.1 = 4 * (q : ℝ)))
      (x_in0 x_out0 : ℝ) (K_P : List AnnTri3) (F_P g_in g_out : R3 → R3),
      K_P ≠ [] →
      IsPAOnTriSurf K_P (slantedPara3 x_in0 x_out0) F_P →
      (∀ d ∈ K_P, 0 < annTriDet02 d) →
      annBdryCarrier K_P = slantedParaBdry3 x_in0 x_out0 →
      (∀ x ∈ Set.Icc x_in0 (x_in0 + 4),
        F_P (lift02 (x, 0)) = g_in (modelCoreStripMap (x, 0))) →
      (∀ x ∈ Set.Icc x_out0 (x_out0 + 4),
        F_P (lift02 (x, 1)) = g_out (modelCoreStripMap (x, 1))) →
      (∀ u₁ ∈ slantedPara3 x_in0 x_out0, ∀ u₂ ∈ slantedPara3 x_in0 x_out0,
        F_P u₁ = F_P u₂ ↔
          u₁ = u₂ ∨
          ∃ y ∈ Set.Icc (0 : ℝ) 1,
            (u₁ = lift02 (paraLeftPt x_in0 x_out0 y) ∧
             u₂ = lift02 (paraLeftPt x_in0 x_out0 y + (4, 0))) ∨
            (u₁ = lift02 (paraLeftPt x_in0 x_out0 y + (4, 0)) ∧
             u₂ = lift02 (paraLeftPt x_in0 x_out0 y))) →
      ∃ (domTris_core : List AnnTri3) (f_core : R3 → R3),
        IsPAOnTriSurf domTris_core annModelCore f_core ∧
        (∀ d ∈ domTris_core, 0 < annTriDet02 d) ∧
        Set.InjOn f_core annModelCore ∧
        f_core '' annModelCore = F_P '' slantedPara3 x_in0 x_out0 ∧
        (∀ v ∈ annModelMid, plTorusDist v = 39 / 128 → f_core v = g_in v) ∧
        (∀ u ∈ annModelMid, plTorusDist u = 57 / 128 → f_core u = g_out u) :=
by
  classical
  intro hCutPlanes _hStripCont hStripAff hStripRad hStripSurj hStripEq
    x_in0 x_out0 K_P F_P g_in g_out
    hNe_P hPA_P hDet_P hBdry_P hBot_FP hTop_FP hTwin_FP
  obtain ⟨hOri_P, hCarrier_P, _hCont_FP, hAff_FP_P⟩ := hPA_P
  
  have hStep1 : ∃ (K_sync : List AnnTri3) (ys : List ℝ),
      K_sync ≠ [] ∧
      IsOrientedTriSurf2 K_sync ∧
      annSurfCarrier K_sync = slantedPara3 x_in0 x_out0 ∧
      annBdryCarrier K_sync = slantedParaBdry3 x_in0 x_out0 ∧
      (∀ d ∈ K_sync, ∃ d₀ ∈ K_P, annTriSet d ⊆ annTriSet d₀) ∧
      (∀ d ∈ K_sync, 0 < annTriDet02 d) ∧
      (∀ d ∈ K_sync, ∀ z₁ ∈ annTriSet d, ∀ z₂ ∈ annTriSet d, |z₁ 0 - z₂ 0| ≤ 1 / 2) ∧
      (∀ d ∈ K_sync, ∃ m : ℤ,
        (∀ z ∈ annTriSet d,
          (m : ℝ) ≤ z 0 ∧ z 0 ≤ (m : ℝ) + 1 ∧ 0 ≤ z 2 ∧ z 2 ≤ z 0 - (m : ℝ)) ∨
        (∀ z ∈ annTriSet d,
          (m : ℝ) ≤ z 0 ∧ z 0 ≤ (m : ℝ) + 1 ∧ z 0 - (m : ℝ) ≤ z 2 ∧ z 2 ≤ 1)) ∧
      2 ≤ ys.length ∧
      (∀ h0 : 0 < ys.length, ys[0]'h0 = 0) ∧
      (∀ hL : ys.length - 1 < ys.length, ys[ys.length - 1]'hL = 1) ∧
      StrictMono (fun i : Fin ys.length => ys[i.val]'i.isLt) ∧
      (∀ v ∈ annSurfVerts K_sync, v 2 ∈ ys) ∧
      (∀ d ∈ K_sync, ∀ c ∈ ys,
        (∀ z ∈ annTriSet d, z 2 ≤ c) ∨ (∀ z ∈ annTriSet d, c ≤ z 2)) ∧
      (∀ k : ℕ, ∀ hk : k + 1 < ys.length,
        (lift02 (paraLeftPt x_in0 x_out0 (ys[k + 1]'hk)),
         lift02 (paraLeftPt x_in0 x_out0 (ys[k]'(Nat.lt_of_succ_lt hk)))) ∈
          annBdryEdges K_sync ∧
        (lift02 (paraLeftPt x_in0 x_out0 (ys[k]'(Nat.lt_of_succ_lt hk)) + (4, 0)),
         lift02 (paraLeftPt x_in0 x_out0 (ys[k + 1]'hk) + (4, 0))) ∈
          annBdryEdges K_sync) := by
    have hExtR3 : ∀ u v : R3, u 0 = v 0 → u 1 = v 1 → u 2 = v 2 → u = v := by
      intro u v h0 h1 h2; ext i; fin_cases i; exact h0; exact h1; exact h2
    have hMem_verts : ∀ (K : List AnnTri3) (v : R3),
        v ∈ annSurfVerts K ↔ ∃ d ∈ K, v ∈ ([d.1, d.2.1, d.2.2] : List R3) := by
      intro K v
      dsimp only [annSurfVerts]
      rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap]
    have hInner_mkR3 : ∀ (a c : ℝ) (z : R3),
        inner ℝ (BraidClosure.mkR3 a 0 c) z = a * z 0 + c * z 2 := by
      intro a c z
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [BraidClosure.mkR3, mul_comm]
    have hEdgeRoot_dir : ∀ (w : R3) (b : ℝ) (p q : R3),
        (inner ℝ w p - b) * (inner ℝ w q - b) < 0 →
        let hp := inner ℝ w p - b
        let hq := inner ℝ w q - b
        let lam := -hp / (hq - hp)
        0 < lam ∧ lam < 1 ∧ inner ℝ w ((1 - lam) • p + lam • q) = b := by
      intro w b p q hneg
      dsimp only
      let hp := inner ℝ w p - b
      let hq := inner ℝ w q - b
      change hp * hq < 0 at hneg
      have hcases : (hp < 0 ∧ 0 < hq) ∨ (0 < hp ∧ hq < 0) := by
        rcases lt_trichotomy hp 0 with h1 | h1 | h1
        · refine Or.inl ⟨h1, ?_⟩
          rcases lt_trichotomy hq 0 with h2 | h2 | h2
          · exfalso; nlinarith
          · exfalso; rw [h2] at hneg; linarith
          · exact h2
        · exfalso; rw [h1] at hneg; linarith
        · refine Or.inr ⟨h1, ?_⟩
          rcases lt_trichotomy hq 0 with h2 | h2 | h2
          · exact h2
          · exfalso; rw [h2] at hneg; linarith
          · exfalso; nlinarith
      have hbounds : 0 < -hp / (hq - hp) ∧ -hp / (hq - hp) < 1 := by
        rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
        · have h_eq : -hp / (hq - hp) = hp / (hp - hq) := by
            rw [show hq - hp = -(hp - hq) by ring, neg_div_neg_eq]
          rw [h_eq]
          exact ⟨div_pos h1 (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
      refine ⟨hbounds.1, hbounds.2, ?_⟩
      have hne : hq - hp ≠ 0 := by rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      have hp_val : inner ℝ w p = hp + b := by dsimp only [hp]; ring
      have hq_val : inner ℝ w q = hq + b := by dsimp only [hq]; ring
      rw [hp_val, hq_val]
      field_simp [hne]
      ring
    have hEdgeRoot : ∀ (w : R3) (b : ℝ) (p q : R3),
        (inner ℝ w p - b) * (inner ℝ w q - b) < 0 →
        ∃ lam ∈ Set.Ioo (0 : ℝ) 1,
          edgeRoot w b p q = (1 - lam) • p + lam • q ∧
          inner ℝ w (edgeRoot w b p q) = b := by
      intro w b p q hneg
      unfold edgeRoot
      split_ifs with hlex
      · obtain ⟨h0, h1, hb_eq⟩ := hEdgeRoot_dir w b p q hneg
        exact ⟨-(inner ℝ w p - b) / ((inner ℝ w q - b) - (inner ℝ w p - b)), ⟨h0, h1⟩, rfl, hb_eq⟩
      · have hneg' : (inner ℝ w q - b) * (inner ℝ w p - b) < 0 := by linarith
        obtain ⟨h0, h1, hb_eq⟩ := hEdgeRoot_dir w b q p hneg'
        let μ0 := -(inner ℝ w q - b) / ((inner ℝ w p - b) - (inner ℝ w q - b))
        refine ⟨1 - μ0, ⟨by dsimp [μ0]; linarith, by dsimp [μ0]; linarith⟩, ?_, hb_eq⟩
        change (1 - μ0) • q + μ0 • p = (1 - (1 - μ0)) • p + (1 - μ0) • q
        module
    have hDet_rot : ∀ A B C : R3, annTriDet02 (B, C, A) = annTriDet02 (A, B, C) := by
      intro A B C; dsimp only [annTriDet02]; ring
    have hSplit1 : ∀ (w : R3) (b : ℝ) (A B C : R3),
        0 < annTriDet02 (A, B, C) →
        (inner ℝ w B - b) * (inner ℝ w C - b) < 0 →
        let M := edgeRoot w b B C
        0 < annTriDet02 (A, B, M) ∧ 0 < annTriDet02 (A, M, C) ∧ inner ℝ w M = b := by
      intro w b A B C hD hneg
      obtain ⟨lam, ⟨hlam0, hlam1⟩, hM_eq, hM_in⟩ := hEdgeRoot w b B C hneg
      dsimp only
      rw [hM_eq]
      have h1 : annTriDet02 (A, B, (1 - lam) • B + lam • C) = lam * annTriDet02 (A, B, C) := by
        simp only [annTriDet02, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have h2 : annTriDet02 (A, (1 - lam) • B + lam • C, C) = (1 - lam) * annTriDet02 (A, B, C) := by
        simp only [annTriDet02, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [h1, h2]
      exact ⟨by nlinarith, by nlinarith, hM_eq ▸ hM_in⟩
    have hSplit2 : ∀ (w : R3) (b : ℝ) (A B C : R3),
        0 < annTriDet02 (A, B, C) →
        (inner ℝ w A - b) * (inner ℝ w B - b) < 0 →
        (inner ℝ w A - b) * (inner ℝ w C - b) < 0 →
        let M₁ := edgeRoot w b A B
        let M₂ := edgeRoot w b A C
        0 < annTriDet02 (A, M₁, M₂) ∧ 0 < annTriDet02 (M₁, B, C) ∧
        0 < annTriDet02 (M₁, C, M₂) ∧ inner ℝ w M₁ = b ∧ inner ℝ w M₂ = b := by
      intro w b A B C hD hneg1 hneg2
      obtain ⟨α, ⟨hα0, hα1⟩, hM1_eq, hM1_in⟩ := hEdgeRoot w b A B hneg1
      obtain ⟨β, ⟨hβ0, hβ1⟩, hM2_eq, hM2_in⟩ := hEdgeRoot w b A C hneg2
      dsimp only
      rw [hM1_eq, hM2_eq]
      have h1 : annTriDet02 (A, (1 - α) • A + α • B, (1 - β) • A + β • C) =
          α * β * annTriDet02 (A, B, C) := by
        simp only [annTriDet02, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have h2 : annTriDet02 ((1 - α) • A + α • B, B, C) =
          (1 - α) * annTriDet02 (A, B, C) := by
        simp only [annTriDet02, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have h3 : annTriDet02 ((1 - α) • A + α • B, C, (1 - β) • A + β • C) =
          α * (1 - β) * annTriDet02 (A, B, C) := by
        simp only [annTriDet02, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [h1, h2, h3]
      have hαβ : 0 < α * β := mul_pos hα0 hβ0
      have hα1β : 0 < α * (1 - β) := mul_pos hα0 (by linarith)
      exact ⟨by nlinarith, by nlinarith, by nlinarith, hM1_eq ▸ hM1_in, hM2_eq ▸ hM2_in⟩
    have hSign_zero : ∀ x y z : ℝ,
        ¬ ((0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z) ∨ (x ≤ 0 ∧ y ≤ 0 ∧ z ≤ 0)) →
        x = 0 → y * z < 0 := by
      intro x y z hnot hx0
      rcases lt_trichotomy y 0 with hy | rfl | hy <;>
        rcases lt_trichotomy z 0 with hz | rfl | hz
      · exfalso; exact hnot (Or.inr ⟨by linarith, by linarith, by linarith⟩)
      · exfalso; exact hnot (Or.inr ⟨by linarith, by linarith, by linarith⟩)
      · nlinarith
      · exfalso; exact hnot (Or.inr ⟨by linarith, by linarith, by linarith⟩)
      · exfalso; exact hnot (Or.inl ⟨by linarith, by linarith, by linarith⟩)
      · exfalso; exact hnot (Or.inl ⟨by linarith, by linarith, by linarith⟩)
      · nlinarith
      · exfalso; exact hnot (Or.inl ⟨by linarith, by linarith, by linarith⟩)
      · exfalso; exact hnot (Or.inl ⟨by linarith, by linarith, by linarith⟩)
    have hSign_else : ∀ a b c : ℝ,
        ¬ ((0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c) ∨ (a ≤ 0 ∧ b ≤ 0 ∧ c ≤ 0)) →
        a ≠ 0 → b ≠ 0 → c ≠ 0 →
        ¬ (a * b < 0 ∧ a * c < 0) →
        ¬ (b * c < 0 ∧ b * a < 0) →
        c * a < 0 ∧ c * b < 0 := by
      intro a b c hnot ha0 hb0 hc0 hna hnb
      rcases lt_or_gt_of_ne ha0 with ha | ha <;>
        rcases lt_or_gt_of_ne hb0 with hb | hb <;>
        rcases lt_or_gt_of_ne hc0 with hc | hc
      · exfalso; exact hnot (Or.inr ⟨le_of_lt ha, le_of_lt hb, le_of_lt hc⟩)
      · exact ⟨by nlinarith, by nlinarith⟩
      · exfalso; exact hnb ⟨by nlinarith, by nlinarith⟩
      · exfalso; exact hna ⟨by nlinarith, by nlinarith⟩
      · exfalso; exact hna ⟨by nlinarith, by nlinarith⟩
      · exfalso; exact hnb ⟨by nlinarith, by nlinarith⟩
      · exact ⟨by nlinarith, by nlinarith⟩
      · exfalso; exact hnot (Or.inl ⟨le_of_lt ha, le_of_lt hb, le_of_lt hc⟩)
    have hCutTri : ∀ (w : R3) (b : ℝ) (t : AnnTri3),
        0 < annTriDet02 t →
        ∀ τ ∈ cutTriByPlane w b t,
          0 < annTriDet02 τ ∧
          ∀ v ∈ ([τ.1, τ.2.1, τ.2.2] : List R3),
            v ∈ ([t.1, t.2.1, t.2.2] : List R3) ∨ inner ℝ w v = b := by
      intro w b t hDet τ hτ
      let p₀ := t.1; let p₁ := t.2.1; let p₂ := t.2.2
      let h : R3 → ℝ := fun x => inner ℝ w x - b
      unfold cutTriByPlane at hτ
      simp only [decide_eq_true_eq] at hτ
      split_ifs at hτ with hSame hz0 hz1 hz2 hs0 hs1
      · rcases List.mem_singleton.mp hτ with rfl
        exact ⟨hDet, fun v hv => Or.inl hv⟩
      · have hneg : h p₁ * h p₂ < 0 := hSign_zero (h p₀) (h p₁) (h p₂) hSame hz0
        obtain ⟨hD1, hD2, hIn⟩ := hSplit1 w b p₀ p₁ p₂ hDet hneg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
        rcases hτ with rfl | rfl
        · refine ⟨hD1, ?_⟩
          intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact Or.inl (by simp [p₀])
          · exact Or.inl (by simp [p₁])
          · exact Or.inr hIn
        · refine ⟨hD2, ?_⟩
          intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact Or.inl (by simp [p₀])
          · exact Or.inr hIn
          · exact Or.inl (by simp [p₂])
      · have hSame' : ¬ ((0 ≤ h p₁ ∧ 0 ≤ h p₂ ∧ 0 ≤ h p₀) ∨ (h p₁ ≤ 0 ∧ h p₂ ≤ 0 ∧ h p₀ ≤ 0)) := by
          tauto
        have hneg : h p₂ * h p₀ < 0 := hSign_zero (h p₁) (h p₂) (h p₀) hSame' hz1
        have hDet' : 0 < annTriDet02 (p₁, p₂, p₀) := by rw [hDet_rot]; exact hDet
        obtain ⟨hD1, hD2, hIn⟩ := hSplit1 w b p₁ p₂ p₀ hDet' hneg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
        rcases hτ with rfl | rfl
        · refine ⟨hD1, ?_⟩
          intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact Or.inl (by simp [p₁])
          · exact Or.inl (by simp [p₂])
          · exact Or.inr hIn
        · refine ⟨hD2, ?_⟩
          intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact Or.inl (by simp [p₁])
          · exact Or.inr hIn
          · exact Or.inl (by simp [p₀])
      · have hSame' : ¬ ((0 ≤ h p₂ ∧ 0 ≤ h p₀ ∧ 0 ≤ h p₁) ∨ (h p₂ ≤ 0 ∧ h p₀ ≤ 0 ∧ h p₁ ≤ 0)) := by
          tauto
        have hneg : h p₀ * h p₁ < 0 := hSign_zero (h p₂) (h p₀) (h p₁) hSame' hz2
        have hDet' : 0 < annTriDet02 (p₂, p₀, p₁) := by rw [hDet_rot, hDet_rot]; exact hDet
        obtain ⟨hD1, hD2, hIn⟩ := hSplit1 w b p₂ p₀ p₁ hDet' hneg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
        rcases hτ with rfl | rfl
        · refine ⟨hD1, ?_⟩
          intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact Or.inl (by simp [p₂])
          · exact Or.inl (by simp [p₀])
          · exact Or.inr hIn
        · refine ⟨hD2, ?_⟩
          intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact Or.inl (by simp [p₂])
          · exact Or.inr hIn
          · exact Or.inl (by simp [p₁])
      · obtain ⟨hD1, hD2, hD3, hIn1, hIn2⟩ := hSplit2 w b p₀ p₁ p₂ hDet hs0.1 hs0.2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
        rcases hτ with rfl | rfl | rfl
        · refine ⟨hD1, ?_⟩
          intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact Or.inl (by simp [p₀])
          · exact Or.inr hIn1
          · exact Or.inr hIn2
        · refine ⟨hD2, ?_⟩
          intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact Or.inr hIn1
          · exact Or.inl (by simp [p₁])
          · exact Or.inl (by simp [p₂])
        · refine ⟨hD3, ?_⟩
          intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact Or.inr hIn1
          · exact Or.inl (by simp [p₂])
          · exact Or.inr hIn2
      · have hDet' : 0 < annTriDet02 (p₁, p₂, p₀) := by rw [hDet_rot]; exact hDet
        obtain ⟨hD1, hD2, hD3, hIn1, hIn2⟩ := hSplit2 w b p₁ p₂ p₀ hDet' hs1.1 hs1.2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
        rcases hτ with rfl | rfl | rfl
        · refine ⟨hD1, ?_⟩
          intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact Or.inl (by simp [p₁])
          · exact Or.inr hIn1
          · exact Or.inr hIn2
        · refine ⟨hD2, ?_⟩
          intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact Or.inr hIn1
          · exact Or.inl (by simp [p₂])
          · exact Or.inl (by simp [p₀])
        · refine ⟨hD3, ?_⟩
          intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact Or.inr hIn1
          · exact Or.inl (by simp [p₀])
          · exact Or.inr hIn2
      · obtain ⟨hs2_0, hs2_1⟩ := hSign_else (h p₀) (h p₁) (h p₂) hSame hz0 hz1 hz2 hs0 hs1
        have hDet' : 0 < annTriDet02 (p₂, p₀, p₁) := by rw [hDet_rot, hDet_rot]; exact hDet
        obtain ⟨hD1, hD2, hD3, hIn1, hIn2⟩ := hSplit2 w b p₂ p₀ p₁ hDet' hs2_0 hs2_1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
        rcases hτ with rfl | rfl | rfl
        · refine ⟨hD1, ?_⟩
          intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact Or.inl (by simp [p₂])
          · exact Or.inr hIn1
          · exact Or.inr hIn2
        · refine ⟨hD2, ?_⟩
          intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact Or.inr hIn1
          · exact Or.inl (by simp [p₀])
          · exact Or.inl (by simp [p₁])
        · refine ⟨hD3, ?_⟩
          intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact Or.inr hIn1
          · exact Or.inl (by simp [p₁])
          · exact Or.inr hIn2
    have hFold_det : ∀ (planes : List (R3 × ℝ)) (S : List AnnTri3),
        (∀ d ∈ S, 0 < annTriDet02 d) →
        ∀ d ∈ cutSurfByPlanes planes S, 0 < annTriDet02 d := by
      intro planes
      induction planes with
      | nil => intro S hS; exact hS
      | cons p ps ih =>
        intro S hS
        apply ih (cutSurfByPlane p.1 p.2 S)
        intro τ hτ
        rcases List.mem_flatMap.mp hτ with ⟨t, ht, hτ_mem⟩
        exact (hCutTri p.1 p.2 t (hS t ht) τ hτ_mem).1
    have hFold_horiz_verts : ∀ (planes : List (R3 × ℝ)) (S : List AnnTri3) (ys_set : Set ℝ),
        (∀ d ∈ S, 0 < annTriDet02 d) →
        (∀ p ∈ planes, p.1 = BraidClosure.mkR3 0 0 1 ∧ p.2 ∈ ys_set) →
        (∀ d ∈ S, ∀ v ∈ ([d.1, d.2.1, d.2.2] : List R3), v 2 ∈ ys_set) →
        ∀ d ∈ cutSurfByPlanes planes S, ∀ v ∈ ([d.1, d.2.1, d.2.2] : List R3), v 2 ∈ ys_set := by
      intro planes
      induction planes with
      | nil => intro S _ _ _ hV; exact hV
      | cons p ps ih =>
        intro S ys_set hDetS hPlanes hVS
        have hp := hPlanes p (by simp)
        have hDetNext : ∀ d ∈ cutSurfByPlane p.1 p.2 S, 0 < annTriDet02 d := by
          intro τ hτ
          rcases List.mem_flatMap.mp hτ with ⟨t, ht, hτ_mem⟩
          exact (hCutTri p.1 p.2 t (hDetS t ht) τ hτ_mem).1
        apply ih (cutSurfByPlane p.1 p.2 S) ys_set hDetNext (fun q hq => hPlanes q (by simp [hq]))
        intro τ hτ v hv
        rcases List.mem_flatMap.mp hτ with ⟨t, ht, hτ_mem⟩
        rcases (hCutTri p.1 p.2 t (hDetS t ht) τ hτ_mem).2 v hv with hv_old | hv_in
        · exact hVS t ht v hv_old
        · rw [hp.1, hInner_mkR3 0 1 v] at hv_in
          have hv2 : v 2 = p.2 := by linarith
          rw [hv2]; exact hp.2
    let m_lo : ℤ := Int.floor (min x_in0 x_out0) - 2
    let m_hi : ℤ := Int.floor (max x_in0 x_out0) + 7
    have hm_diff_pos : 0 ≤ m_hi - m_lo := by
      have hfl_mono : Int.floor (min x_in0 x_out0) ≤ Int.floor (max x_in0 x_out0) :=
        Int.floor_mono (min_le_max)
      dsimp only [m_lo, m_hi]
      omega
    let N_span : ℕ := (m_hi - m_lo).toNat
    have hN_span_int : (N_span : ℤ) = m_hi - m_lo := Int.toNat_of_nonneg hm_diff_pos
    have hPara_xbounds : ∀ z ∈ slantedPara3 x_in0 x_out0,
        (m_lo : ℝ) + 1 < z 0 ∧ z 0 < (m_hi : ℝ) - 1 := by
      intro z hz
      have hy0 := hz.2.1
      have hy1 := hz.2.2.1
      have hx_lo := hz.2.2.2.1
      have hx_hi := hz.2.2.2.2
      have h1y : 0 ≤ 1 - z 2 := by linarith
      have hmin_le : min x_in0 x_out0 ≤ (1 - z 2) * x_in0 + z 2 * x_out0 := by
        calc min x_in0 x_out0
            = (1 - z 2) * min x_in0 x_out0 + z 2 * min x_in0 x_out0 := by ring
          _ ≤ (1 - z 2) * x_in0 + z 2 * x_out0 :=
              add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) h1y)
                         (mul_le_mul_of_nonneg_left (min_le_right _ _) hy0)
      have hmax_ge : (1 - z 2) * x_in0 + z 2 * x_out0 ≤ max x_in0 x_out0 := by
        calc (1 - z 2) * x_in0 + z 2 * x_out0
            ≤ (1 - z 2) * max x_in0 x_out0 + z 2 * max x_in0 x_out0 :=
              add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) h1y)
                         (mul_le_mul_of_nonneg_left (le_max_right _ _) hy0)
          _ = max x_in0 x_out0 := by ring
      have hfl1 : (Int.floor (min x_in0 x_out0) : ℝ) ≤ min x_in0 x_out0 := Int.floor_le _
      have hfl2 : max x_in0 x_out0 < (Int.floor (max x_in0 x_out0) : ℝ) + 1 := Int.lt_floor_add_one _
      have hmlo_cast : (m_lo : ℝ) = (Int.floor (min x_in0 x_out0) : ℝ) - 2 := by
        dsimp only [m_lo]; push_cast; ring
      have hmhi_cast : (m_hi : ℝ) = (Int.floor (max x_in0 x_out0) : ℝ) + 7 := by
        dsimp only [m_hi]; push_cast; ring
      exact ⟨by linarith, by linarith⟩
    let e₀ : R3 := BraidClosure.mkR3 1 0 0
    let e₂ : R3 := BraidClosure.mkR3 0 0 1
    let w_diag : R3 := BraidClosure.mkR3 1 0 (-1)
    let vertPlanes : List (R3 × ℝ) :=
      (List.range (2 * N_span + 1)).map fun (i : ℕ) => (e₀, ((2 * m_lo + (i : ℤ) : ℤ) : ℝ) / 2)
    let diagPlanes : List (R3 × ℝ) :=
      (List.range (N_span + 1)).map fun (i : ℕ) => (w_diag, ((m_lo + (i : ℤ) : ℤ) : ℝ))
    let gridPlanes : List (R3 × ℝ) := vertPlanes ++ diagPlanes
    let K_grid : List AnnTri3 := cutSurfByPlanes gridPlanes K_P
    obtain ⟨_, hOri_grid, hCarrier_grid, _, _, _, _⟩ := hCutPlanes gridPlanes K_P hOri_P
    have hDet_grid : ∀ d ∈ K_grid, 0 < annTriDet02 d := hFold_det gridPlanes K_P hDet_P
    let cyRaw : List ℝ := (0 : ℝ) :: (1 : ℝ) :: (annSurfVerts K_grid).map (fun v => v 2)
    let S_y : Finset ℝ := cyRaw.toFinset
    let ys : List ℝ := S_y.sort (· ≤ ·)
    let horizPlanes : List (R3 × ℝ) := ys.map fun c => (e₂, c)
    let K_sync : List AnnTri3 := cutSurfByPlanes horizPlanes K_grid
    have hK_sync_eq : K_sync = cutSurfByPlanes (gridPlanes ++ horizPlanes) K_P := by
      dsimp only [K_sync, K_grid, cutSurfByPlanes]
      rw [← List.foldl_append]
    obtain ⟨hNe_imp_sync, hOri_sync, hCarrier_sync_raw, hBdry_sync_raw, _, hSub_sync_raw, hSign_all⟩ :=
      hCutPlanes (gridPlanes ++ horizPlanes) K_P hOri_P
    rw [← hK_sync_eq] at hNe_imp_sync hOri_sync hCarrier_sync_raw hBdry_sync_raw hSub_sync_raw hSign_all
    have hNe_sync : K_sync ≠ [] := hNe_imp_sync hNe_P
    have hCarrier_sync : annSurfCarrier K_sync = slantedPara3 x_in0 x_out0 :=
      hCarrier_sync_raw.trans hCarrier_P
    have hBdry_sync : annBdryCarrier K_sync = slantedParaBdry3 x_in0 x_out0 :=
      hBdry_sync_raw.trans hBdry_P
    have hDet_sync : ∀ d ∈ K_sync, 0 < annTriDet02 d := by
      rw [hK_sync_eq]
      exact hFold_det (gridPlanes ++ horizPlanes) K_P hDet_P
    have hMem_vert : ∀ n : ℤ, 2 * m_lo ≤ n → n ≤ 2 * m_hi →
        (e₀, (n : ℝ) / 2) ∈ gridPlanes ++ horizPlanes := by
      intro n hn_lo hn_hi
      apply List.mem_append_left
      apply List.mem_append_left
      dsimp only [vertPlanes]
      rw [List.mem_map]
      let i : ℕ := (n - 2 * m_lo).toNat
      have hi_int : (i : ℤ) = n - 2 * m_lo := Int.toNat_of_nonneg (by omega)
      have hi_lt : i < 2 * N_span + 1 := by omega
      refine ⟨i, List.mem_range.mpr hi_lt, ?_⟩
      have heq : 2 * m_lo + (i : ℤ) = n := by omega
      rw [heq]
    have hMem_diag : ∀ m : ℤ, m_lo ≤ m → m ≤ m_hi →
        (w_diag, (m : ℝ)) ∈ gridPlanes ++ horizPlanes := by
      intro m hm_lo hm_hi
      apply List.mem_append_left
      apply List.mem_append_right
      dsimp only [diagPlanes]
      rw [List.mem_map]
      let i : ℕ := (m - m_lo).toNat
      have hi_int : (i : ℤ) = m - m_lo := Int.toNat_of_nonneg (by omega)
      have hi_lt : i < N_span + 1 := by omega
      refine ⟨i, List.mem_range.mpr hi_lt, ?_⟩
      have heq : m_lo + (i : ℤ) = m := by omega
      rw [heq]
    have hCentroid_strict : ∀ (d : AnnTri3) (α γ β : ℝ),
        0 < annTriDet02 d →
        (α ≠ 0 ∨ γ ≠ 0) →
        let g : R3 := (1 / 3 : ℝ) • d.1 + (1 / 3 : ℝ) • d.2.1 + (1 / 3 : ℝ) • d.2.2
        g ∈ annTriSet d ∧
        ((∀ z ∈ annTriSet d, α * z 0 + γ * z 2 ≤ β) → α * g 0 + γ * g 2 < β) ∧
        ((∀ z ∈ annTriSet d, β ≤ α * z 0 + γ * z 2) → β < α * g 0 + γ * g 2) := by
      intro d α γ β hD hαγ
      dsimp only
      let a := d.1; let b := d.2.1; let c := d.2.2
      let g : R3 := (1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c
      have ha : a ∈ annTriSet d := subset_convexHull ℝ _ (by simp [a])
      have hb : b ∈ annTriSet d := subset_convexHull ℝ _ (by simp [b])
      have hc : c ∈ annTriSet d := subset_convexHull ℝ _ (by simp [c])
      have hbc : (1 / 2 : ℝ) • b + (1 / 2 : ℝ) • c ∈ annTriSet d :=
        convex_convexHull ℝ _ hb hc (by norm_num) (by norm_num) (by norm_num)
      have hg_eq : g = (1 / 3 : ℝ) • a + (2 / 3 : ℝ) • ((1 / 2 : ℝ) • b + (1 / 2 : ℝ) • c) := by
        dsimp only [g]; module
      have hg_mem : g ∈ annTriSet d := by
        rw [hg_eq]
        exact convex_convexHull ℝ _ ha hbc (by norm_num) (by norm_num) (by norm_num)
      have hNotAllEq : ¬ (α * a 0 + γ * a 2 = β ∧ α * b 0 + γ * b 2 = β ∧ α * c 0 + γ * c 2 = β) := by
        rintro ⟨hea, heb, hec⟩
        rcases hαγ with hα0 | hγ0
        · have hid : α * annTriDet02 (a, b, c) =
              ((α * b 0 + γ * b 2) - (α * a 0 + γ * a 2)) * (c 2 - a 2) -
              (b 2 - a 2) * ((α * c 0 + γ * c 2) - (α * a 0 + γ * a 2)) := by
            dsimp only [annTriDet02]; ring
          rw [hea, heb, hec] at hid
          have hzero : α * annTriDet02 (a, b, c) = 0 := by linarith
          rcases mul_eq_zero.mp hzero with h1 | h2
          · exact hα0 h1
          · dsimp only [a, b, c] at h2; linarith
        · have hid : γ * annTriDet02 (a, b, c) =
              (b 0 - a 0) * ((α * c 0 + γ * c 2) - (α * a 0 + γ * a 2)) -
              ((α * b 0 + γ * b 2) - (α * a 0 + γ * a 2)) * (c 0 - a 0) := by
            dsimp only [annTriDet02]; ring
          rw [hea, heb, hec] at hid
          have hzero : γ * annTriDet02 (a, b, c) = 0 := by linarith
          rcases mul_eq_zero.mp hzero with h1 | h2
          · exact hγ0 h1
          · dsimp only [a, b, c] at h2; linarith
      have hg_lin : α * g 0 + γ * g 2 =
          (1 / 3 : ℝ) * ((α * a 0 + γ * a 2) + (α * b 0 + γ * b 2) + (α * c 0 + γ * c 2)) := by
        dsimp only [g]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      refine ⟨hg_mem, ?_, ?_⟩
      · intro hle
        have hla := hle a ha; have hlb := hle b hb; have hlc := hle c hc
        by_contra hge
        have heq_sum : (α * a 0 + γ * a 2) + (α * b 0 + γ * b 2) + (α * c 0 + γ * c 2) = 3 * β := by
          linarith
        exact hNotAllEq ⟨by linarith, by linarith, by linarith⟩
      · intro hge
        have hla := hge a ha; have hlb := hge b hb; have hlc := hge c hc
        by_contra hle
        have heq_sum : (α * a 0 + γ * a 2) + (α * b 0 + γ * b 2) + (α * c 0 + γ * c 2) = 3 * β := by
          linarith
        exact hNotAllEq ⟨by linarith, by linarith, by linarith⟩
    have hCellAndWidth : ∀ d ∈ K_sync,
        (∀ z₁ ∈ annTriSet d, ∀ z₂ ∈ annTriSet d, |z₁ 0 - z₂ 0| ≤ 1 / 2) ∧
        (∃ m : ℤ,
          (∀ z ∈ annTriSet d,
            (m : ℝ) ≤ z 0 ∧ z 0 ≤ (m : ℝ) + 1 ∧ 0 ≤ z 2 ∧ z 2 ≤ z 0 - (m : ℝ)) ∨
          (∀ z ∈ annTriSet d,
            (m : ℝ) ≤ z 0 ∧ z 0 ≤ (m : ℝ) + 1 ∧ z 0 - (m : ℝ) ≤ z 2 ∧ z 2 ≤ 1)) := by
      intro d hd
      have hD := hDet_sync d hd
      let g : R3 := (1 / 3 : ℝ) • d.1 + (1 / 3 : ℝ) • d.2.1 + (1 / 3 : ℝ) • d.2.2
      obtain ⟨hg_mem, _, _⟩ := hCentroid_strict d 1 0 0 hD (Or.inl one_ne_zero)
      have hg_para : g ∈ slantedPara3 x_in0 x_out0 := by
        rw [← hCarrier_sync]; exact ⟨d, hd, hg_mem⟩
      obtain ⟨hg_xlo, hg_xhi⟩ := hPara_xbounds g hg_para
      let n₂ : ℤ := Int.floor (2 * g 0)
      have hn₂_le : (n₂ : ℝ) ≤ 2 * g 0 := Int.floor_le _
      have hn₂_lt : 2 * g 0 < (n₂ : ℝ) + 1 := Int.lt_floor_add_one _
      have hn₂_lo_r : (2 * m_lo : ℝ) < (n₂ : ℝ) := by linarith
      have hn₂_hi_r : ((n₂ + 1 : ℤ) : ℝ) < (2 * m_hi : ℝ) := by push_cast; linarith
      have hn₂_lo : 2 * m_lo ≤ n₂ := le_of_lt (by exact_mod_cast hn₂_lo_r)
      have hn₂_hi : n₂ + 1 ≤ 2 * m_hi := le_of_lt (by exact_mod_cast hn₂_hi_r)
      have hp_lo := hSign_all d hd (e₀, (n₂ : ℝ) / 2) (hMem_vert n₂ hn₂_lo (by omega))
      have hp_hi := hSign_all d hd (e₀, ((n₂ + 1 : ℤ) : ℝ) / 2) (hMem_vert (n₂ + 1) (by omega) hn₂_hi)
      have hd_xlo : ∀ z ∈ annTriSet d, (n₂ : ℝ) / 2 ≤ z 0 := by
        rcases hp_lo with hle | hge
        · exfalso
          have hle' : ∀ z ∈ annTriSet d, 1 * z 0 + 0 * z 2 ≤ (n₂ : ℝ) / 2 := by
            intro z hz; have h := hle z hz; dsimp only [e₀] at h; rw [hInner_mkR3] at h; linarith
          have hlt := (hCentroid_strict d 1 0 ((n₂ : ℝ) / 2) hD (Or.inl one_ne_zero)).2.1 hle'
          dsimp only [g] at *; linarith
        · intro z hz; have h := hge z hz; dsimp only [e₀] at h; rw [hInner_mkR3] at h; linarith
      have hd_xhi : ∀ z ∈ annTriSet d, z 0 ≤ ((n₂ + 1 : ℤ) : ℝ) / 2 := by
        rcases hp_hi with hle | hge
        · intro z hz; have h := hle z hz; dsimp only [e₀] at h; rw [hInner_mkR3] at h; linarith
        · exfalso
          have hge' : ∀ z ∈ annTriSet d, ((n₂ + 1 : ℤ) : ℝ) / 2 ≤ 1 * z 0 + 0 * z 2 := by
            intro z hz; have h := hge z hz; dsimp only [e₀] at h; rw [hInner_mkR3] at h; linarith
          have hgt := (hCentroid_strict d 1 0 (((n₂ + 1 : ℤ) : ℝ) / 2) hD (Or.inl one_ne_zero)).2.2 hge'
          dsimp only [g] at *; push_cast at hgt; linarith
      refine ⟨?_, ?_⟩
      · intro z₁ hz₁ z₂ hz₂
        have h1a := hd_xlo z₁ hz₁; have h1b := hd_xhi z₁ hz₁
        have h2a := hd_xlo z₂ hz₂; have h2b := hd_xhi z₂ hz₂
        push_cast at h1b h2b
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · let m : ℤ := n₂ / 2
        have hm_bounds : 2 * m ≤ n₂ ∧ n₂ + 1 ≤ 2 * m + 2 ∧ m_lo ≤ m ∧ m ≤ m_hi := by
          dsimp only [m]; omega
        have hm_le_n2 : (m : ℝ) ≤ (n₂ : ℝ) / 2 := by
          have h1 : ((2 * m : ℤ) : ℝ) ≤ (n₂ : ℝ) := by exact_mod_cast hm_bounds.1
          push_cast at h1; linarith
        have hn2_le_m1 : ((n₂ + 1 : ℤ) : ℝ) / 2 ≤ (m : ℝ) + 1 := by
          have h2 : ((n₂ + 1 : ℤ) : ℝ) ≤ ((2 * m + 2 : ℤ) : ℝ) := by exact_mod_cast hm_bounds.2.1
          push_cast at h2 ⊢; linarith
        have hp_diag := hSign_all d hd (w_diag, (m : ℝ)) (hMem_diag m hm_bounds.2.2.1 hm_bounds.2.2.2)
        refine ⟨m, ?_⟩
        rcases hp_diag with hle | hge
        · right
          intro z hz
          have hz_para : z ∈ slantedPara3 x_in0 x_out0 := by rw [← hCarrier_sync]; exact ⟨d, hd, hz⟩
          have hd_z := hle z hz
          dsimp only [w_diag] at hd_z; rw [hInner_mkR3] at hd_z
          exact ⟨le_trans hm_le_n2 (hd_xlo z hz), le_trans (hd_xhi z hz) hn2_le_m1,
            by linarith, hz_para.2.2.1⟩
        · left
          intro z hz
          have hz_para : z ∈ slantedPara3 x_in0 x_out0 := by rw [← hCarrier_sync]; exact ⟨d, hd, hz⟩
          have hd_z := hge z hz
          dsimp only [w_diag] at hd_z; rw [hInner_mkR3] at hd_z
          exact ⟨le_trans hm_le_n2 (hd_xlo z hz), le_trans (hd_xhi z hz) hn2_le_m1,
            hz_para.2.1, by linarith⟩
    have hMem_ys_iff : ∀ y : ℝ, y ∈ ys ↔ y ∈ cyRaw := by
      intro y; dsimp only [ys, S_y]; rw [Finset.mem_sort, List.mem_toFinset]
    have h0_mem_ys : (0 : ℝ) ∈ ys := (hMem_ys_iff 0).mpr (by simp [cyRaw])
    have h1_mem_ys : (1 : ℝ) ∈ ys := (hMem_ys_iff 1).mpr (by simp [cyRaw])
    have h2_ys : 2 ≤ ys.length := by
      dsimp only [ys]
      rw [Finset.length_sort]
      have hsub : ({(0 : ℝ), 1} : Finset ℝ) ⊆ S_y := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact List.mem_toFinset.mpr (by simp [cyRaw])
        · exact List.mem_toFinset.mpr (by simp [cyRaw])
      have hcard : ({(0 : ℝ), 1} : Finset ℝ).card = 2 :=
        Finset.card_pair (by norm_num)
      linarith [Finset.card_le_card hsub]
    have hMono_ys : StrictMono (fun i : Fin ys.length => ys[i.val]'i.isLt) := by
      have hPair : List.Pairwise (· ≤ ·) ys := S_y.pairwise_sort (· ≤ ·)
      have hNodup : ys.Nodup := S_y.sort_nodup (· ≤ ·)
      intro i j hij
      have hle : ys[i.val]'i.isLt ≤ ys[j.val]'j.isLt :=
        List.pairwise_iff_getElem.mp hPair i.val j.val i.isLt j.isLt hij
      have hne : ys[i.val]'i.isLt ≠ ys[j.val]'j.isLt := by
        intro heq
        have hinj := List.nodup_iff_injective_get.mp hNodup
        have hij_eq : i = j := hinj heq
        exact ne_of_lt hij hij_eq
      exact lt_of_le_of_ne hle hne
    have hBounds_ys : ∀ y ∈ ys, 0 ≤ y ∧ y ≤ 1 := by
      intro y hy
      rw [hMem_ys_iff] at hy
      dsimp only [cyRaw] at hy
      simp only [List.mem_cons, List.mem_map] at hy
      rcases hy with rfl | rfl | ⟨v, hv, rfl⟩
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨zero_le_one, le_rfl⟩
      · rcases (hMem_verts K_grid v).mp hv with ⟨t, ht, hv_t⟩
        have hv_mem : v ∈ annTriSet t := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_t
          rcases hv_t with rfl | rfl | rfl <;> exact subset_convexHull ℝ _ (by simp)
        have hv_para : v ∈ slantedPara3 x_in0 x_out0 := by
          rw [← hCarrier_P, ← hCarrier_grid]; exact ⟨t, ht, hv_mem⟩
        exact ⟨hv_para.2.1, hv_para.2.2.1⟩
    have hys_first : ∀ h0 : 0 < ys.length, ys[0]'h0 = 0 := by
      intro h0
      rcases List.mem_iff_getElem.mp h0_mem_ys with ⟨i, hi, hi_eq⟩
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · exact hi_eq
      · exfalso
        have hlt : ys[0]'h0 < ys[i]'hi := hMono_ys (a := ⟨0, h0⟩) (b := ⟨i, hi⟩) hipos
        have hge : (0 : ℝ) ≤ ys[0]'h0 := (hBounds_ys _ (List.getElem_mem h0)).1
        linarith
    have hys_last : ∀ hL : ys.length - 1 < ys.length, ys[ys.length - 1]'hL = 1 := by
      intro hL
      rcases List.mem_iff_getElem.mp h1_mem_ys with ⟨i, hi, hi_eq⟩
      rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hi) with hilt | rfl
      · exfalso
        have hlt : ys[i]'hi < ys[ys.length - 1]'hL :=
          hMono_ys (a := ⟨i, hi⟩) (b := ⟨ys.length - 1, hL⟩) hilt
        have hle : ys[ys.length - 1]'hL ≤ 1 := (hBounds_ys _ (List.getElem_mem hL)).2
        linarith
      · exact hi_eq
    have hVerts_sync_in_ys : ∀ v ∈ annSurfVerts K_sync, v 2 ∈ ys := by
      have hGridV : ∀ d ∈ K_grid, ∀ v ∈ ([d.1, d.2.1, d.2.2] : List R3), v 2 ∈ {y : ℝ | y ∈ ys} := by
        intro d hd v hv
        change v 2 ∈ ys
        rw [hMem_ys_iff]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_map.mpr ⟨v, (hMem_verts K_grid v).mpr ⟨d, hd, hv⟩, rfl⟩))
      have hHorizP : ∀ p ∈ horizPlanes, p.1 = BraidClosure.mkR3 0 0 1 ∧ p.2 ∈ {y : ℝ | y ∈ ys} := by
        intro p hp
        dsimp only [horizPlanes] at hp
        rcases List.mem_map.mp hp with ⟨c, hc, rfl⟩
        exact ⟨rfl, hc⟩
      have hSyncD := hFold_horiz_verts horizPlanes K_grid {y : ℝ | y ∈ ys} hDet_grid hHorizP hGridV
      intro v hv
      rcases (hMem_verts K_sync v).mp hv with ⟨d, hd, hv_d⟩
      exact hSyncD d hd v hv_d
    have hHorizSign : ∀ d ∈ K_sync, ∀ c ∈ ys,
        (∀ z ∈ annTriSet d, z 2 ≤ c) ∨ (∀ z ∈ annTriSet d, c ≤ z 2) := by
      intro d hd c hc
      have hp_mem : (e₂, c) ∈ gridPlanes ++ horizPlanes :=
        List.mem_append_right _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
      rcases hSign_all d hd (e₂, c) hp_mem with hle | hge
      · left; intro z hz; have h := hle z hz; dsimp only [e₂] at h; rw [hInner_mkR3] at h; linarith
      · right; intro z hz; have h := hge z hz; dsimp only [e₂] at h; rw [hInner_mkR3] at h; linarith
    have hCutBdryEdges : ∀ k : ℕ, ∀ hk : k + 1 < ys.length,
        (lift02 (paraLeftPt x_in0 x_out0 (ys[k + 1]'hk)),
         lift02 (paraLeftPt x_in0 x_out0 (ys[k]'(Nat.lt_of_succ_lt hk)))) ∈
          annBdryEdges K_sync ∧
        (lift02 (paraLeftPt x_in0 x_out0 (ys[k]'(Nat.lt_of_succ_lt hk)) + (4, 0)),
         lift02 (paraLeftPt x_in0 x_out0 (ys[k + 1]'hk) + (4, 0))) ∈
          annBdryEdges K_sync := by
      intro k hk
      have hk0 : k < ys.length := Nat.lt_of_succ_lt hk
      let y_lo : ℝ := ys[k]'hk0
      let y_hi : ℝ := ys[k + 1]'hk
      have hy_lt : y_lo < y_hi := hMono_ys (a := ⟨k, hk0⟩) (b := ⟨k + 1, hk⟩) (Nat.lt_succ_self k)
      have hylo_bounds := hBounds_ys y_lo (List.getElem_mem hk0)
      have hyhi_bounds := hBounds_ys y_hi (List.getElem_mem hk)
      let y_mid : ℝ := (y_lo + y_hi) / 2
      have hymid_lo : y_lo < y_mid := by dsimp only [y_mid]; linarith
      have hymid_hi : y_mid < y_hi := by dsimp only [y_mid]; linarith
      have hymid_not_ys : y_mid ∉ ys := by
        intro hmem
        rcases List.mem_iff_getElem.mp hmem with ⟨j, hj, hj_eq⟩
        rcases le_or_gt j k with hjk | hjk
        · have hle : ys[j]'hj ≤ y_lo := by
            rcases lt_or_eq_of_le hjk with hlt | rfl
            · exact le_of_lt (hMono_ys (a := ⟨j, hj⟩) (b := ⟨k, hk0⟩) hlt)
            · exact le_rfl
          linarith
        · have hge : y_hi ≤ ys[j]'hj := by
            have hk1j : k + 1 ≤ j := hjk
            rcases lt_or_eq_of_le hk1j with hlt | rfl
            · exact le_of_lt (hMono_ys (a := ⟨k + 1, hk⟩) (b := ⟨j, hj⟩) hlt)
            · exact le_rfl
          linarith
      have hIdx_squeeze : ∀ y ∈ ys, y_lo ≤ y → y ≤ y_hi → y = y_lo ∨ y = y_hi := by
        intro y hy h1 h2
        rcases List.mem_iff_getElem.mp hy with ⟨j, hj, rfl⟩
        have hjk : k ≤ j := by
          by_contra hlt
          have hlt' : j < k := Nat.lt_of_not_ge hlt
          linarith [hMono_ys (a := ⟨j, hj⟩) (b := ⟨k, hk0⟩) hlt']
        have hjk1 : j ≤ k + 1 := by
          by_contra hgt
          have hgt' : k + 1 < j := Nat.lt_of_not_ge hgt
          linarith [hMono_ys (a := ⟨k + 1, hk⟩) (b := ⟨j, hj⟩) hgt']
        have hj_cases : j = k ∨ j = k + 1 := by omega
        rcases hj_cases with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hEdge_tri : ∀ e ∈ annBdryEdges K_sync,
          ∃ (d : AnnTri3) (c : R3),
            d ∈ K_sync ∧
            e.1 ∈ annSurfVerts K_sync ∧ e.2 ∈ annSurfVerts K_sync ∧
            e.1 ∈ annTriSet d ∧ e.2 ∈ annTriSet d ∧ c ∈ annTriSet d ∧
            annTriDet02 (e.1, e.2, c) = annTriDet02 d := by
        intro e he
        have he_dir : e ∈ annDirEdges K_sync := (List.mem_filter.mp he).1
        dsimp only [annDirEdges] at he_dir
        rcases List.mem_flatMap.mp he_dir with ⟨d, hd, he_d⟩
        have hv1 : d.1 ∈ annSurfVerts K_sync := (hMem_verts K_sync d.1).mpr ⟨d, hd, by simp⟩
        have hv2 : d.2.1 ∈ annSurfVerts K_sync := (hMem_verts K_sync d.2.1).mpr ⟨d, hd, by simp⟩
        have hv3 : d.2.2 ∈ annSurfVerts K_sync := (hMem_verts K_sync d.2.2).mpr ⟨d, hd, by simp⟩
        have ht1 : d.1 ∈ annTriSet d := subset_convexHull ℝ _ (by simp)
        have ht2 : d.2.1 ∈ annTriSet d := subset_convexHull ℝ _ (by simp)
        have ht3 : d.2.2 ∈ annTriSet d := subset_convexHull ℝ _ (by simp)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he_d
        rcases he_d with rfl | rfl | rfl
        · exact ⟨d, d.2.2, hd, hv1, hv2, ht1, ht2, ht3, rfl⟩
        · exact ⟨d, d.1, hd, hv2, hv3, ht2, ht3, ht1, hDet_rot d.1 d.2.1 d.2.2⟩
        · exact ⟨d, d.2.1, hd, hv3, hv1, ht3, ht1, ht2,
            (hDet_rot d.2.1 d.2.2 d.1).trans (hDet_rot d.1 d.2.1 d.2.2)⟩
      constructor
      · let m_L : R3 := lift02 (paraLeftPt x_in0 x_out0 y_mid)
        have hmL_bdry : m_L ∈ slantedParaBdry3 x_in0 x_out0 := by
          refine ⟨⟨by simp [m_L, lift02, paraLeftPt, BraidClosure.mkR3],
            by simp [m_L, lift02, paraLeftPt, BraidClosure.mkR3]; linarith,
            by simp [m_L, lift02, paraLeftPt, BraidClosure.mkR3]; linarith,
            by simp [m_L, lift02, paraLeftPt, BraidClosure.mkR3],
            by simp [m_L, lift02, paraLeftPt, BraidClosure.mkR3]⟩,
            Or.inr (Or.inr (Or.inl (by simp [m_L, lift02, paraLeftPt, BraidClosure.mkR3])))⟩
        rw [← hBdry_sync] at hmL_bdry
        rcases hmL_bdry with ⟨e, he, hmL_seg⟩
        obtain ⟨d, c₁, hd, he1_v, he2_v, he1_t, he2_t, hc1_t, hDet_ec⟩ := hEdge_tri e he
        rw [segment_eq_image₂] at hmL_seg
        rcases hmL_seg with ⟨⟨α, β⟩, ⟨hα0, hβ0, hαβ⟩, hmL_eq⟩
        dsimp only at hα0 hβ0 hαβ hmL_eq
        have hmL_t : m_L ∈ annTriSet d := by
          rw [← hmL_eq]; exact convex_convexHull ℝ _ he1_t he2_t hα0 hβ0 hαβ
        have hmL_2 : m_L 2 = y_mid := by simp [m_L, lift02, paraLeftPt, BraidClosure.mkR3]
        have he1_ys : e.1 2 ∈ ys := hVerts_sync_in_ys e.1 he1_v
        have he2_ys : e.2 2 ∈ ys := hVerts_sync_in_ys e.2 he2_v
        have hα_pos : 0 < α := by
          rcases eq_or_lt_of_le hα0 with rfl | hpos
          · exfalso
            have hβ1 : β = 1 := by linarith
            rw [zero_smul, hβ1, one_smul, zero_add] at hmL_eq
            rw [← hmL_eq] at hmL_2
            exact hymid_not_ys (hmL_2 ▸ he2_ys)
          · exact hpos
        have hβ_pos : 0 < β := by
          rcases eq_or_lt_of_le hβ0 with rfl | hpos
          · exfalso
            have hα1 : α = 1 := by linarith
            rw [hα1, one_smul, zero_smul, add_zero] at hmL_eq
            rw [← hmL_eq] at hmL_2
            exact hymid_not_ys (hmL_2 ▸ he1_ys)
          · exact hpos
        have he1_para : e.1 ∈ slantedPara3 x_in0 x_out0 := by rw [← hCarrier_sync]; exact ⟨d, hd, he1_t⟩
        have he2_para : e.2 ∈ slantedPara3 x_in0 x_out0 := by rw [← hCarrier_sync]; exact ⟨d, hd, he2_t⟩
        have hc1_para : c₁ ∈ slantedPara3 x_in0 x_out0 := by rw [← hCarrier_sync]; exact ⟨d, hd, hc1_t⟩
        let ℓ_L : R3 → ℝ := fun u => u 0 - ((1 - u 2) * x_in0 + u 2 * x_out0)
        have hℓ_e1_ge : 0 ≤ ℓ_L e.1 := by dsimp only [ℓ_L]; linarith [he1_para.2.2.2.1]
        have hℓ_e2_ge : 0 ≤ ℓ_L e.2 := by dsimp only [ℓ_L]; linarith [he2_para.2.2.2.1]
        have hℓ_c1_ge : 0 ≤ ℓ_L c₁ := by dsimp only [ℓ_L]; linarith [hc1_para.2.2.2.1]
        have hℓ_comb : α * ℓ_L e.1 + β * ℓ_L e.2 = 0 := by
          calc α * ℓ_L e.1 + β * ℓ_L e.2
              = (α • e.1 + β • e.2) 0 -
                ((α + β - (α • e.1 + β • e.2) 2) * x_in0 + (α • e.1 + β • e.2) 2 * x_out0) := by
                dsimp only [ℓ_L]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
            _ = m_L 0 - ((1 - m_L 2) * x_in0 + m_L 2 * x_out0) := by rw [hmL_eq, hαβ]
            _ = 0 := by simp [m_L, lift02, paraLeftPt, BraidClosure.mkR3]
        have hℓ_e1_zero : ℓ_L e.1 = 0 := by nlinarith
        have hℓ_e2_zero : ℓ_L e.2 = 0 := by nlinarith
        have he1_eq : e.1 = lift02 (paraLeftPt x_in0 x_out0 (e.1 2)) := by
          apply hExtR3
          · simp [lift02, paraLeftPt, BraidClosure.mkR3]; dsimp only [ℓ_L] at hℓ_e1_zero; linarith
          · simpa [lift02, paraLeftPt, BraidClosure.mkR3] using he1_para.1
          · simp [lift02, paraLeftPt, BraidClosure.mkR3]
        have he2_eq : e.2 = lift02 (paraLeftPt x_in0 x_out0 (e.2 2)) := by
          apply hExtR3
          · simp [lift02, paraLeftPt, BraidClosure.mkR3]; dsimp only [ℓ_L] at hℓ_e2_zero; linarith
          · simpa [lift02, paraLeftPt, BraidClosure.mkR3] using he2_para.1
          · simp [lift02, paraLeftPt, BraidClosure.mkR3]
        have hd_ylo : ∀ z ∈ annTriSet d, y_lo ≤ z 2 := by
          rcases hHorizSign d hd y_lo (List.getElem_mem hk0) with hle | hge
          · exfalso; linarith [hle m_L hmL_t]
          · exact hge
        have hd_yhi : ∀ z ∈ annTriSet d, z 2 ≤ y_hi := by
          rcases hHorizSign d hd y_hi (List.getElem_mem hk) with hle | hge
          · exact hle
          · exfalso; linarith [hge m_L hmL_t]
        have he1_cases := hIdx_squeeze (e.1 2) he1_ys (hd_ylo e.1 he1_t) (hd_yhi e.1 he1_t)
        have he2_cases := hIdx_squeeze (e.2 2) he2_ys (hd_ylo e.2 he2_t) (hd_yhi e.2 he2_t)
        have hDet_pos : 0 < annTriDet02 (e.1, e.2, c₁) := by rw [hDet_ec]; exact hDet_sync d hd
        have hDet_L : annTriDet02 (e.1, e.2, c₁) = -(e.2 2 - e.1 2) * ℓ_L c₁ := by
          conv_lhs => rw [he1_eq, he2_eq]
          simp [annTriDet02, lift02, paraLeftPt, BraidClosure.mkR3, ℓ_L]
          ring
        have he2_lt_e1 : e.2 2 < e.1 2 := by nlinarith
        have hy_pair : e.1 2 = y_hi ∧ e.2 2 = y_lo := by
          rcases he1_cases with h1 | h1 <;> rcases he2_cases with h2 | h2
          · exfalso; linarith
          · exfalso; linarith
          · exact ⟨h1, h2⟩
          · exfalso; linarith
        have he_target : e = (lift02 (paraLeftPt x_in0 x_out0 y_hi),
                              lift02 (paraLeftPt x_in0 x_out0 y_lo)) := by
          ext1
          · rw [he1_eq, hy_pair.1]
          · rw [he2_eq, hy_pair.2]
        exact he_target ▸ he
      · let m_R : R3 := lift02 (paraLeftPt x_in0 x_out0 y_mid + (4, 0))
        have hmR_bdry : m_R ∈ slantedParaBdry3 x_in0 x_out0 := by
          refine ⟨⟨by simp [m_R, lift02, paraLeftPt, BraidClosure.mkR3],
            by simp [m_R, lift02, paraLeftPt, BraidClosure.mkR3]; linarith,
            by simp [m_R, lift02, paraLeftPt, BraidClosure.mkR3]; linarith,
            by simp [m_R, lift02, paraLeftPt, BraidClosure.mkR3],
            by simp [m_R, lift02, paraLeftPt, BraidClosure.mkR3]⟩,
            Or.inr (Or.inr (Or.inr (by simp [m_R, lift02, paraLeftPt, BraidClosure.mkR3])))⟩
        rw [← hBdry_sync] at hmR_bdry
        rcases hmR_bdry with ⟨e, he, hmR_seg⟩
        obtain ⟨d, c₂, hd, he1_v, he2_v, he1_t, he2_t, hc2_t, hDet_ec⟩ := hEdge_tri e he
        rw [segment_eq_image₂] at hmR_seg
        rcases hmR_seg with ⟨⟨α, β⟩, ⟨hα0, hβ0, hαβ⟩, hmR_eq⟩
        dsimp only at hα0 hβ0 hαβ hmR_eq
        have hmR_t : m_R ∈ annTriSet d := by
          rw [← hmR_eq]; exact convex_convexHull ℝ _ he1_t he2_t hα0 hβ0 hαβ
        have hmR_2 : m_R 2 = y_mid := by simp [m_R, lift02, paraLeftPt, BraidClosure.mkR3]
        have he1_ys : e.1 2 ∈ ys := hVerts_sync_in_ys e.1 he1_v
        have he2_ys : e.2 2 ∈ ys := hVerts_sync_in_ys e.2 he2_v
        have hα_pos : 0 < α := by
          rcases eq_or_lt_of_le hα0 with rfl | hpos
          · exfalso
            have hβ1 : β = 1 := by linarith
            rw [zero_smul, hβ1, one_smul, zero_add] at hmR_eq
            rw [← hmR_eq] at hmR_2
            exact hymid_not_ys (hmR_2 ▸ he2_ys)
          · exact hpos
        have hβ_pos : 0 < β := by
          rcases eq_or_lt_of_le hβ0 with rfl | hpos
          · exfalso
            have hα1 : α = 1 := by linarith
            rw [hα1, one_smul, zero_smul, add_zero] at hmR_eq
            rw [← hmR_eq] at hmR_2
            exact hymid_not_ys (hmR_2 ▸ he1_ys)
          · exact hpos
        have he1_para : e.1 ∈ slantedPara3 x_in0 x_out0 := by rw [← hCarrier_sync]; exact ⟨d, hd, he1_t⟩
        have he2_para : e.2 ∈ slantedPara3 x_in0 x_out0 := by rw [← hCarrier_sync]; exact ⟨d, hd, he2_t⟩
        have hc2_para : c₂ ∈ slantedPara3 x_in0 x_out0 := by rw [← hCarrier_sync]; exact ⟨d, hd, hc2_t⟩
        let ℓ_R : R3 → ℝ := fun u => ((1 - u 2) * x_in0 + u 2 * x_out0 + 4) - u 0
        have hℓ_e1_ge : 0 ≤ ℓ_R e.1 := by dsimp only [ℓ_R]; linarith [he1_para.2.2.2.2]
        have hℓ_e2_ge : 0 ≤ ℓ_R e.2 := by dsimp only [ℓ_R]; linarith [he2_para.2.2.2.2]
        have hℓ_c2_ge : 0 ≤ ℓ_R c₂ := by dsimp only [ℓ_R]; linarith [hc2_para.2.2.2.2]
        have hℓ_comb : α * ℓ_R e.1 + β * ℓ_R e.2 = 0 := by
          calc α * ℓ_R e.1 + β * ℓ_R e.2
              = ((α + β - (α • e.1 + β • e.2) 2) * x_in0 + (α • e.1 + β • e.2) 2 * x_out0 + 4 * (α + β)) -
                (α • e.1 + β • e.2) 0 := by
                dsimp only [ℓ_R]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
            _ = ((1 - m_R 2) * x_in0 + m_R 2 * x_out0 + 4) - m_R 0 := by rw [hmR_eq, hαβ]; ring
            _ = 0 := by simp [m_R, lift02, paraLeftPt, BraidClosure.mkR3]
        have hℓ_e1_zero : ℓ_R e.1 = 0 := by nlinarith
        have hℓ_e2_zero : ℓ_R e.2 = 0 := by nlinarith
        have he1_eq : e.1 = lift02 (paraLeftPt x_in0 x_out0 (e.1 2) + (4, 0)) := by
          apply hExtR3
          · simp [lift02, paraLeftPt, BraidClosure.mkR3]; dsimp only [ℓ_R] at hℓ_e1_zero; linarith
          · simpa [lift02, paraLeftPt, BraidClosure.mkR3] using he1_para.1
          · simp [lift02, paraLeftPt, BraidClosure.mkR3]
        have he2_eq : e.2 = lift02 (paraLeftPt x_in0 x_out0 (e.2 2) + (4, 0)) := by
          apply hExtR3
          · simp [lift02, paraLeftPt, BraidClosure.mkR3]; dsimp only [ℓ_R] at hℓ_e2_zero; linarith
          · simpa [lift02, paraLeftPt, BraidClosure.mkR3] using he2_para.1
          · simp [lift02, paraLeftPt, BraidClosure.mkR3]
        have hd_ylo : ∀ z ∈ annTriSet d, y_lo ≤ z 2 := by
          rcases hHorizSign d hd y_lo (List.getElem_mem hk0) with hle | hge
          · exfalso; linarith [hle m_R hmR_t]
          · exact hge
        have hd_yhi : ∀ z ∈ annTriSet d, z 2 ≤ y_hi := by
          rcases hHorizSign d hd y_hi (List.getElem_mem hk) with hle | hge
          · exact hle
          · exfalso; linarith [hge m_R hmR_t]
        have he1_cases := hIdx_squeeze (e.1 2) he1_ys (hd_ylo e.1 he1_t) (hd_yhi e.1 he1_t)
        have he2_cases := hIdx_squeeze (e.2 2) he2_ys (hd_ylo e.2 he2_t) (hd_yhi e.2 he2_t)
        have hDet_pos : 0 < annTriDet02 (e.1, e.2, c₂) := by rw [hDet_ec]; exact hDet_sync d hd
        have hDet_R : annTriDet02 (e.1, e.2, c₂) = (e.2 2 - e.1 2) * ℓ_R c₂ := by
          conv_lhs => rw [he1_eq, he2_eq]
          simp [annTriDet02, lift02, paraLeftPt, BraidClosure.mkR3, ℓ_R]
          ring
        have he1_lt_e2 : e.1 2 < e.2 2 := by nlinarith
        have hy_pair : e.1 2 = y_lo ∧ e.2 2 = y_hi := by
          rcases he1_cases with h1 | h1 <;> rcases he2_cases with h2 | h2
          · exfalso; linarith
          · exact ⟨h1, h2⟩
          · exfalso; linarith
          · exfalso; linarith
        have he_target : e = (lift02 (paraLeftPt x_in0 x_out0 y_lo + (4, 0)),
                              lift02 (paraLeftPt x_in0 x_out0 y_hi + (4, 0))) := by
          ext1
          · rw [he1_eq, hy_pair.1]
          · rw [he2_eq, hy_pair.2]
        exact he_target ▸ he
    exact ⟨K_sync, ys, hNe_sync, hOri_sync, hCarrier_sync, hBdry_sync, hSub_sync_raw,
      hDet_sync, fun d hd => (hCellAndWidth d hd).1, fun d hd => (hCellAndWidth d hd).2,
      h2_ys, hys_first, hys_last, hMono_ys, hVerts_sync_in_ys, hHorizSign, hCutBdryEdges⟩
  obtain ⟨K_sync, ys, _hNe_sync, hOri_sync, hCarrier_sync, _hBdry_sync, hSub_KP,
    hDet_sync, hWidth_sync, hCell_sync, h2_ys, hys_first, hys_last,
    hMono_ys, hVerts_ys, hHorizSign, hCutBdryEdges⟩ := hStep1
  let μ : R3 → R3 := fun u => modelCoreStripMap (u 0, u 2)
  let foldTri : AnnTri3 → AnnTri3 := fun d => (μ d.1, μ d.2.2, μ d.2.1)
  let domTris_core : List AnnTri3 := K_sync.map foldTri
  
  have hStep2 :
      domTris_core.Nodup ∧
      (annDirEdges domTris_core).Nodup ∧
      (∀ d' ∈ domTris_core,
        0 < annTriDet02 d' ∧ ¬ Collinear ℝ ({d'.1, d'.2.1, d'.2.2} : Set R3)) ∧
      (∀ t₁ ∈ domTris_core, ∀ t₂ ∈ domTris_core,
        annTriSet t₁ ∩ annTriSet t₂ =
          convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3))) ∧
      annSurfCarrier domTris_core = annModelCore ∧
      (∀ d ∈ K_sync,
        0 < annTriDet02 (μ d.1, μ d.2.2, μ d.2.1) ∧
        ∃ B : R3 →ᵃ[ℝ] R3,
          Set.EqOn μ B (annTriSet d) ∧
          annTriSet (μ d.1, μ d.2.2, μ d.2.1) = μ '' annTriSet d) := by
    have hExtR3 : ∀ u v : R3, u 0 = v 0 → u 1 = v 1 → u 2 = v 2 → u = v := by
      intro u v h0 h1 h2; ext i; fin_cases i; exact h0; exact h1; exact h2
    have hMem_verts : ∀ (K : List AnnTri3) (v : R3),
        v ∈ annSurfVerts K ↔ ∃ d ∈ K, v ∈ ([d.1, d.2.1, d.2.2] : List R3) := by
      intro K v
      dsimp only [annSurfVerts]
      rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap]
    let π₀₂ : R3 →ₗ[ℝ] (ℝ × ℝ) := {
      toFun := fun u => (u 0, u 2)
      map_add' := fun x y => by simp only [PiLp.add_apply]; rfl
      map_smul' := fun r x => by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; rfl
    }
    have hPush : ∀ d ∈ K_sync,
        0 < annTriDet02 (μ d.1, μ d.2.2, μ d.2.1) ∧
        ∃ B : R3 →ᵃ[ℝ] R3,
          Set.EqOn μ B (annTriSet d) ∧
          annTriSet (μ d.1, μ d.2.2, μ d.2.1) = μ '' annTriSet d := by
      intro d hd
      let T : Tri2D := (π₀₂ d.1, π₀₂ d.2.1, π₀₂ d.2.2)
      have hHull_eq : triHull2D T = π₀₂ '' annTriSet d := by
        dsimp only [triHull2D, annTriSet, T]
        have hSet_img : ({π₀₂ d.1, π₀₂ d.2.1, π₀₂ d.2.2} : Set (ℝ × ℝ)) =
            π₀₂ '' ({d.1, d.2.1, d.2.2} : Set R3) := by simp
        rw [hSet_img, ← π₀₂.image_convexHull]
      have hDet2 : 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) := hDet_sync d hd
      have hSet_swap : ({d.1, d.2.2, d.2.1} : Set R3) = {d.1, d.2.1, d.2.2} := by
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      have hd1_mem : d.1 ∈ annTriSet d := subset_convexHull ℝ _ (by simp)
      have hd21_mem : d.2.1 ∈ annTriSet d := subset_convexHull ℝ _ (by simp)
      have hd22_mem : d.2.2 ∈ annTriSet d := subset_convexHull ℝ _ (by simp)
      obtain ⟨m, hm_cases⟩ := hCell_sync d hd
      rcases hm_cases with hLo | hHi
      · obtain ⟨A_lo, hEq_lo, hDet_lo⟩ := (hStripAff m).1
        have hSub_lo : triHull2D T ⊆
            {p : ℝ × ℝ | (m : ℝ) ≤ p.1 ∧ p.1 ≤ (m : ℝ) + 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ p.1 - (m : ℝ)} := by
          rw [hHull_eq]
          rintro _ ⟨z, hz, rfl⟩
          exact hLo z hz
        have hDT_pos : 0 < annTriDet02 (μ d.1, μ d.2.2, μ d.2.1) := hDet_lo T hSub_lo hDet2
        let B : R3 →ᵃ[ℝ] R3 := A_lo.comp π₀₂.toAffineMap
        have hEq_B : Set.EqOn μ B (annTriSet d) := by
          intro z hz
          have hp_mem : π₀₂ z ∈ triHull2D T := by rw [hHull_eq]; exact Set.mem_image_of_mem _ hz
          exact hEq_lo (hSub_lo hp_mem)
        refine ⟨hDT_pos, B, hEq_B, ?_⟩
        calc annTriSet (μ d.1, μ d.2.2, μ d.2.1)
            = convexHull ℝ ({B d.1, B d.2.2, B d.2.1} : Set R3) := by
              dsimp only [annTriSet]
              rw [hEq_B hd1_mem, hEq_B hd22_mem, hEq_B hd21_mem]
          _ = convexHull ℝ (B '' ({d.1, d.2.2, d.2.1} : Set R3)) := by
              simp only [Set.image_insert_eq, Set.image_singleton]
          _ = B '' convexHull ℝ ({d.1, d.2.2, d.2.1} : Set R3) :=
              (B.image_convexHull _).symm
          _ = B '' annTriSet d := by dsimp only [annTriSet]; rw [hSet_swap]
          _ = μ '' annTriSet d := hEq_B.symm.image_eq
      · obtain ⟨A_hi, hEq_hi, hDet_hi⟩ := (hStripAff m).2
        have hSub_hi : triHull2D T ⊆
            {p : ℝ × ℝ | (m : ℝ) ≤ p.1 ∧ p.1 ≤ (m : ℝ) + 1 ∧ p.1 - (m : ℝ) ≤ p.2 ∧ p.2 ≤ 1} := by
          rw [hHull_eq]
          rintro _ ⟨z, hz, rfl⟩
          exact hHi z hz
        have hDT_pos : 0 < annTriDet02 (μ d.1, μ d.2.2, μ d.2.1) := hDet_hi T hSub_hi hDet2
        let B : R3 →ᵃ[ℝ] R3 := A_hi.comp π₀₂.toAffineMap
        have hEq_B : Set.EqOn μ B (annTriSet d) := by
          intro z hz
          have hp_mem : π₀₂ z ∈ triHull2D T := by rw [hHull_eq]; exact Set.mem_image_of_mem _ hz
          exact hEq_hi (hSub_hi hp_mem)
        refine ⟨hDT_pos, B, hEq_B, ?_⟩
        calc annTriSet (μ d.1, μ d.2.2, μ d.2.1)
            = convexHull ℝ ({B d.1, B d.2.2, B d.2.1} : Set R3) := by
              dsimp only [annTriSet]
              rw [hEq_B hd1_mem, hEq_B hd22_mem, hEq_B hd21_mem]
          _ = convexHull ℝ (B '' ({d.1, d.2.2, d.2.1} : Set R3)) := by
              simp only [Set.image_insert_eq, Set.image_singleton]
          _ = B '' convexHull ℝ ({d.1, d.2.2, d.2.1} : Set R3) :=
              (B.image_convexHull _).symm
          _ = B '' annTriSet d := by dsimp only [annTriSet]; rw [hSet_swap]
          _ = μ '' annTriSet d := hEq_B.symm.image_eq
    have hDetNC_core : ∀ d' ∈ domTris_core,
        0 < annTriDet02 d' ∧ ¬ Collinear ℝ ({d'.1, d'.2.1, d'.2.2} : Set R3) := by
      intro d' hd'
      rcases List.mem_map.mp hd' with ⟨d, hd, rfl⟩
      have hDT := (hPush d hd).1
      refine ⟨hDT, ?_⟩
      intro hCol
      rw [collinear_iff_of_mem (p₀ := (foldTri d).1) (by simp)] at hCol
      rcases hCol with ⟨v, hv⟩
      obtain ⟨r₁, hr₁⟩ := hv (foldTri d).2.1 (by simp)
      obtain ⟨r₂, hr₂⟩ := hv (foldTri d).2.2 (by simp)
      rw [vadd_eq_add] at hr₁ hr₂
      have hzero : annTriDet02 (foldTri d) = 0 := by
        dsimp only [annTriDet02]
        rw [hr₁, hr₂]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      dsimp only [foldTri] at hzero
      linarith
    have hCarrier_core : annSurfCarrier domTris_core = annModelCore := by
      rw [← hStripSurj x_in0 x_out0, ← hCarrier_sync]
      ext y
      constructor
      · rintro ⟨d', hd', hy⟩
        rcases List.mem_map.mp hd' with ⟨d, hd, rfl⟩
        dsimp only [foldTri] at hy
        rw [(hPush d hd).2.choose_spec.2] at hy
        rcases hy with ⟨z, hz, rfl⟩
        exact ⟨z, ⟨d, hd, hz⟩, rfl⟩
      · rintro ⟨z, ⟨d, hd, hz⟩, rfl⟩
        refine ⟨foldTri d, List.mem_map_of_mem hd, ?_⟩
        dsimp only [foldTri]
        rw [(hPush d hd).2.choose_spec.2]
        exact Set.mem_image_of_mem μ hz
    have hQuot_para : ∀ z₁ ∈ slantedPara3 x_in0 x_out0, ∀ z₂ ∈ slantedPara3 x_in0 x_out0,
        μ z₁ = μ z₂ →
        ∃ q : ℤ, z₁ 2 = z₂ 2 ∧ z₁ 0 - z₂ 0 = 4 * (q : ℝ) ∧
          ((q = 0 ∧ z₁ = z₂) ∨
           (q = -1 ∧ z₁ = lift02 (paraLeftPt x_in0 x_out0 (z₁ 2)) ∧
                     z₂ = lift02 (paraLeftPt x_in0 x_out0 (z₁ 2) + (4, 0))) ∨
           (q = 1 ∧ z₁ = lift02 (paraLeftPt x_in0 x_out0 (z₁ 2) + (4, 0)) ∧
                    z₂ = lift02 (paraLeftPt x_in0 x_out0 (z₁ 2)))) := by
      intro z₁ hz₁ z₂ hz₂ hEq
      obtain ⟨hy_eq, q, hq⟩ :=
        (hStripEq (z₁ 0, z₁ 2) hz₁.2.1 hz₁.2.2.1 (z₂ 0, z₂ 2) hz₂.2.1 hz₂.2.2.1).mp hEq
      dsimp only at hy_eq hq
      have h1_lo := hz₁.2.2.2.1; have h1_hi := hz₁.2.2.2.2
      have h2_lo := hz₂.2.2.2.1; have h2_hi := hz₂.2.2.2.2
      rw [← hy_eq] at h2_lo h2_hi
      have hq_lo : (-1 : ℝ) ≤ (q : ℝ) := by linarith
      have hq_hi : (q : ℝ) ≤ 1 := by linarith
      have hq_ilo : (-1 : ℤ) ≤ q := by exact_mod_cast hq_lo
      have hq_ihi : q ≤ 1 := by exact_mod_cast hq_hi
      have hq_cases : q = 0 ∨ q = -1 ∨ q = 1 := by omega
      refine ⟨q, hy_eq, hq, ?_⟩
      rcases hq_cases with rfl | rfl | rfl
      · left
        refine ⟨rfl, ?_⟩
        apply hExtR3
        · push_cast at hq; linarith
        · exact hz₁.1.trans hz₂.1.symm
        · exact hy_eq
      · right; left
        refine ⟨rfl, ?_, ?_⟩
        · apply hExtR3
          · simp [lift02, paraLeftPt, BraidClosure.mkR3]; push_cast at hq; linarith
          · simpa [lift02, paraLeftPt, BraidClosure.mkR3] using hz₁.1
          · simp [lift02, paraLeftPt, BraidClosure.mkR3]
        · apply hExtR3
          · simp [lift02, paraLeftPt, BraidClosure.mkR3]; push_cast at hq; linarith
          · simpa [lift02, paraLeftPt, BraidClosure.mkR3] using hz₂.1
          · simpa [lift02, paraLeftPt, BraidClosure.mkR3] using hy_eq.symm
      · right; right
        refine ⟨rfl, ?_, ?_⟩
        · apply hExtR3
          · simp [lift02, paraLeftPt, BraidClosure.mkR3]; push_cast at hq; linarith
          · simpa [lift02, paraLeftPt, BraidClosure.mkR3] using hz₁.1
          · simp [lift02, paraLeftPt, BraidClosure.mkR3]
        · apply hExtR3
          · simp [lift02, paraLeftPt, BraidClosure.mkR3]; push_cast at hq; linarith
          · simpa [lift02, paraLeftPt, BraidClosure.mkR3] using hz₂.1
          · simpa [lift02, paraLeftPt, BraidClosure.mkR3] using hy_eq.symm
    have hShiftLock : ∀ (d₁ d₂ : AnnTri3), d₁ ∈ K_sync → d₂ ∈ K_sync →
        ∀ z₁ ∈ annTriSet d₁, ∀ z₁' ∈ annTriSet d₁,
        ∀ z₂ ∈ annTriSet d₂, ∀ z₂' ∈ annTriSet d₂,
        ∀ q q' : ℤ,
          z₁ 0 - z₂ 0 = 4 * (q : ℝ) →
          z₁' 0 - z₂' 0 = 4 * (q' : ℝ) →
          q = q' := by
      intro d₁ d₂ hd₁ hd₂ z₁ hz₁ z₁' hz₁' z₂ hz₂ z₂' hz₂' q q' hq hq'
      have hw1 := abs_le.mp (hWidth_sync d₁ hd₁ z₁ hz₁ z₁' hz₁')
      have hw2 := abs_le.mp (hWidth_sync d₂ hd₂ z₂ hz₂ z₂' hz₂')
      have hdiff_lo : (-1 : ℝ) < ((q - q' : ℤ) : ℝ) := by push_cast; linarith
      have hdiff_hi : ((q - q' : ℤ) : ℝ) < 1 := by push_cast; linarith
      have hilo : (-1 : ℤ) < q - q' := by exact_mod_cast hdiff_lo
      have hihi : q - q' < 1 := by exact_mod_cast hdiff_hi
      omega
    have hDet_L_zero : ∀ y₁ y₂ y₃ : ℝ,
        annTriDet02 (lift02 (paraLeftPt x_in0 x_out0 y₁),
                     lift02 (paraLeftPt x_in0 x_out0 y₂),
                     lift02 (paraLeftPt x_in0 x_out0 y₃)) = 0 := by
      intro y₁ y₂ y₃
      simp [annTriDet02, lift02, paraLeftPt, BraidClosure.mkR3]
      ring
    have hDet_R_zero : ∀ y₁ y₂ y₃ : ℝ,
        annTriDet02 (lift02 (paraLeftPt x_in0 x_out0 y₁ + (4, 0)),
                     lift02 (paraLeftPt x_in0 x_out0 y₂ + (4, 0)),
                     lift02 (paraLeftPt x_in0 x_out0 y₃ + (4, 0))) = 0 := by
      intro y₁ y₂ y₃
      simp [annTriDet02, lift02, paraLeftPt, BraidClosure.mkR3]
      ring
    have hNodup_core : domTris_core.Nodup := by
      refine hOri_sync.1.map_on ?_
      intro d₁ hd₁ d₂ hd₂ hEq
      have hEq1 : μ d₁.1 = μ d₂.1 := congr_arg Prod.fst hEq
      have hEq22 : μ d₁.2.2 = μ d₂.2.2 := congr_arg (Prod.fst ∘ Prod.snd) hEq
      have hEq21 : μ d₁.2.1 = μ d₂.2.1 := congr_arg (Prod.snd ∘ Prod.snd) hEq
      have ht1_1 : d₁.1 ∈ annTriSet d₁ := subset_convexHull ℝ _ (by simp)
      have ht1_21 : d₁.2.1 ∈ annTriSet d₁ := subset_convexHull ℝ _ (by simp)
      have ht1_22 : d₁.2.2 ∈ annTriSet d₁ := subset_convexHull ℝ _ (by simp)
      have ht2_1 : d₂.1 ∈ annTriSet d₂ := subset_convexHull ℝ _ (by simp)
      have ht2_21 : d₂.2.1 ∈ annTriSet d₂ := subset_convexHull ℝ _ (by simp)
      have ht2_22 : d₂.2.2 ∈ annTriSet d₂ := subset_convexHull ℝ _ (by simp)
      have hp1_1 : d₁.1 ∈ slantedPara3 x_in0 x_out0 := by rw [← hCarrier_sync]; exact ⟨d₁, hd₁, ht1_1⟩
      have hp1_21 : d₁.2.1 ∈ slantedPara3 x_in0 x_out0 := by rw [← hCarrier_sync]; exact ⟨d₁, hd₁, ht1_21⟩
      have hp1_22 : d₁.2.2 ∈ slantedPara3 x_in0 x_out0 := by rw [← hCarrier_sync]; exact ⟨d₁, hd₁, ht1_22⟩
      have hp2_1 : d₂.1 ∈ slantedPara3 x_in0 x_out0 := by rw [← hCarrier_sync]; exact ⟨d₂, hd₂, ht2_1⟩
      have hp2_21 : d₂.2.1 ∈ slantedPara3 x_in0 x_out0 := by rw [← hCarrier_sync]; exact ⟨d₂, hd₂, ht2_21⟩
      have hp2_22 : d₂.2.2 ∈ slantedPara3 x_in0 x_out0 := by rw [← hCarrier_sync]; exact ⟨d₂, hd₂, ht2_22⟩
      obtain ⟨q₁, _, hq₁, hc₁⟩ := hQuot_para d₁.1 hp1_1 d₂.1 hp2_1 hEq1
      obtain ⟨q₂, _, hq₂, hc₂⟩ := hQuot_para d₁.2.1 hp1_21 d₂.2.1 hp2_21 hEq21
      obtain ⟨q₃, _, hq₃, hc₃⟩ := hQuot_para d₁.2.2 hp1_22 d₂.2.2 hp2_22 hEq22
      have hq12 : q₁ = q₂ := hShiftLock d₁ d₂ hd₁ hd₂ _ ht1_1 _ ht1_21 _ ht2_1 _ ht2_21 q₁ q₂ hq₁ hq₂
      have hq13 : q₁ = q₃ := hShiftLock d₁ d₂ hd₁ hd₂ _ ht1_1 _ ht1_22 _ ht2_1 _ ht2_22 q₁ q₃ hq₁ hq₃
      subst hq12; subst hq13
      rcases hc₁ with ⟨rfl, he1⟩ | ⟨rfl, hl1, _⟩ | ⟨rfl, hr1, _⟩
      · have he2 : d₁.2.1 = d₂.2.1 := by rcases hc₂ with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩; exact h; omega; omega
        have he3 : d₁.2.2 = d₂.2.2 := by rcases hc₃ with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩; exact h; omega; omega
        ext1; exact he1; ext1; exact he2; exact he3
      · exfalso
        have hl2 : d₁.2.1 = lift02 (paraLeftPt x_in0 x_out0 (d₁.2.1 2)) := by
          rcases hc₂ with ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨h, _⟩; omega; exact h; omega
        have hl3 : d₁.2.2 = lift02 (paraLeftPt x_in0 x_out0 (d₁.2.2 2)) := by
          rcases hc₃ with ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨h, _⟩; omega; exact h; omega
        have hD := hDet_sync d₁ hd₁
        have hD_eq : annTriDet02 d₁ = 0 := by
          change annTriDet02 (d₁.1, d₁.2.1, d₁.2.2) = 0
          rw [hl1, hl2, hl3, hDet_L_zero]
        linarith
      · exfalso
        have hr2 : d₁.2.1 = lift02 (paraLeftPt x_in0 x_out0 (d₁.2.1 2) + (4, 0)) := by
          rcases hc₂ with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩; omega; omega; exact h
        have hr3 : d₁.2.2 = lift02 (paraLeftPt x_in0 x_out0 (d₁.2.2 2) + (4, 0)) := by
          rcases hc₃ with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩; omega; omega; exact h
        have hD := hDet_sync d₁ hd₁
        have hD_eq : annTriDet02 d₁ = 0 := by
          change annTriDet02 (d₁.1, d₁.2.1, d₁.2.2) = 0
          rw [hr1, hr2, hr3, hDet_R_zero]
        linarith
    have hDirEdges_perm : ∀ L : List AnnTri3,
        (annDirEdges (L.map foldTri)).Perm ((annDirEdges L).map (fun e => (μ e.2, μ e.1))) := by
      intro L
      induction L with
      | nil => simp [annDirEdges]
      | cons d rest ih =>
        dsimp only [annDirEdges] at ih ⊢
        simp only [List.map_cons, List.flatMap_cons, List.map_append]
        refine List.Perm.append ?_ ih
        dsimp only [foldTri, List.map]
        let eA := (μ d.1, μ d.2.2)
        let eB := (μ d.2.2, μ d.2.1)
        let eC := (μ d.2.1, μ d.1)
        change [eA, eB, eC].Perm [eC, eB, eA]
        have hrev : [eA, eB, eC].reverse = [eC, eB, eA] := rfl
        rw [← hrev]
        exact (List.reverse_perm [eA, eB, eC]).symm
    have hDet_rot : ∀ A B C : R3, annTriDet02 (B, C, A) = annTriDet02 (A, B, C) := by
      intro A B C; dsimp only [annTriDet02]; ring
    have hDirNodup_core : (annDirEdges domTris_core).Nodup := by
      rw [(hDirEdges_perm K_sync).nodup_iff]
      refine hOri_sync.2.1.map_on ?_
      intro e₁ he₁ e₂ he₂ hEq
      have hEq_b : μ e₁.2 = μ e₂.2 := congr_arg Prod.fst hEq
      have hEq_a : μ e₁.1 = μ e₂.1 := congr_arg Prod.snd hEq
      have hEdge_data : ∀ e ∈ annDirEdges K_sync,
          ∃ (d : AnnTri3) (c : R3),
            d ∈ K_sync ∧ e.1 ∈ annTriSet d ∧ e.2 ∈ annTriSet d ∧ c ∈ annTriSet d ∧
            annTriDet02 (e.1, e.2, c) = annTriDet02 d := by
        intro e he
        dsimp only [annDirEdges] at he
        rcases List.mem_flatMap.mp he with ⟨d, hd, he_d⟩
        have ht1 : d.1 ∈ annTriSet d := subset_convexHull ℝ _ (by simp)
        have ht2 : d.2.1 ∈ annTriSet d := subset_convexHull ℝ _ (by simp)
        have ht3 : d.2.2 ∈ annTriSet d := subset_convexHull ℝ _ (by simp)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he_d
        rcases he_d with rfl | rfl | rfl
        · exact ⟨d, d.2.2, hd, ht1, ht2, ht3, rfl⟩
        · exact ⟨d, d.1, hd, ht2, ht3, ht1, hDet_rot d.1 d.2.1 d.2.2⟩
        · exact ⟨d, d.2.1, hd, ht3, ht1, ht2, (hDet_rot d.2.1 d.2.2 d.1).trans (hDet_rot d.1 d.2.1 d.2.2)⟩
      obtain ⟨d₁, c₁, hd₁, ha₁_t, hb₁_t, hc₁_t, hDet₁⟩ := hEdge_data e₁ he₁
      obtain ⟨d₂, c₂, hd₂, ha₂_t, hb₂_t, hc₂_t, hDet₂⟩ := hEdge_data e₂ he₂
      have ha₁_p : e₁.1 ∈ slantedPara3 x_in0 x_out0 := by rw [← hCarrier_sync]; exact ⟨d₁, hd₁, ha₁_t⟩
      have hb₁_p : e₁.2 ∈ slantedPara3 x_in0 x_out0 := by rw [← hCarrier_sync]; exact ⟨d₁, hd₁, hb₁_t⟩
      have hc₁_p : c₁ ∈ slantedPara3 x_in0 x_out0 := by rw [← hCarrier_sync]; exact ⟨d₁, hd₁, hc₁_t⟩
      have ha₂_p : e₂.1 ∈ slantedPara3 x_in0 x_out0 := by rw [← hCarrier_sync]; exact ⟨d₂, hd₂, ha₂_t⟩
      have hb₂_p : e₂.2 ∈ slantedPara3 x_in0 x_out0 := by rw [← hCarrier_sync]; exact ⟨d₂, hd₂, hb₂_t⟩
      have hc₂_p : c₂ ∈ slantedPara3 x_in0 x_out0 := by rw [← hCarrier_sync]; exact ⟨d₂, hd₂, hc₂_t⟩
      obtain ⟨q_a, hya, hqa, hca⟩ := hQuot_para e₁.1 ha₁_p e₂.1 ha₂_p hEq_a
      obtain ⟨q_b, hyb, hqb, hcb⟩ := hQuot_para e₁.2 hb₁_p e₂.2 hb₂_p hEq_b
      have hq_ab : q_a = q_b := hShiftLock d₁ d₂ hd₁ hd₂ _ ha₁_t _ hb₁_t _ ha₂_t _ hb₂_t q_a q_b hqa hqb
      subst hq_ab
      rcases hca with ⟨rfl, hea⟩ | ⟨rfl, hla1, hra2⟩ | ⟨rfl, hra1, hla2⟩
      · have heb : e₁.2 = e₂.2 := by rcases hcb with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩; exact h; omega; omega
        exact Prod.ext hea heb
      · exfalso
        obtain ⟨hlb1, hrb2⟩ : e₁.2 = lift02 (paraLeftPt x_in0 x_out0 (e₁.2 2)) ∧
            e₂.2 = lift02 (paraLeftPt x_in0 x_out0 (e₁.2 2) + (4, 0)) := by
          rcases hcb with ⟨h, _⟩ | ⟨_, h1, h2⟩ | ⟨h, _⟩; omega; exact ⟨h1, h2⟩; omega
        have hD1_pos : 0 < annTriDet02 (e₁.1, e₁.2, c₁) := hDet₁ ▸ hDet_sync d₁ hd₁
        have hD2_pos : 0 < annTriDet02 (e₂.1, e₂.2, c₂) := hDet₂ ▸ hDet_sync d₂ hd₂
        have hD1_val : annTriDet02 (e₁.1, e₁.2, c₁) =
            -(e₁.2 2 - e₁.1 2) * (c₁ 0 - ((1 - c₁ 2) * x_in0 + c₁ 2 * x_out0)) := by
          conv_lhs => rw [hla1, hlb1]
          simp only [annTriDet02, lift02, paraLeftPt, BraidClosure.mkR3]; norm_num; ring
        have hD2_val : annTriDet02 (e₂.1, e₂.2, c₂) =
            (e₁.2 2 - e₁.1 2) * (((1 - c₂ 2) * x_in0 + c₂ 2 * x_out0 + 4) - c₂ 0) := by
          conv_lhs => rw [hra2, hrb2]
          simp only [annTriDet02, lift02, paraLeftPt, BraidClosure.mkR3]; norm_num; ring
        have hc1_ge : 0 ≤ c₁ 0 - ((1 - c₁ 2) * x_in0 + c₁ 2 * x_out0) := by linarith [hc₁_p.2.2.2.1]
        have hc2_ge : 0 ≤ ((1 - c₂ 2) * x_in0 + c₂ 2 * x_out0 + 4) - c₂ 0 := by linarith [hc₂_p.2.2.2.2]
        have hlt1 : e₁.2 2 < e₁.1 2 := by nlinarith
        have hlt2 : e₁.1 2 < e₁.2 2 := by nlinarith
        linarith
      · exfalso
        obtain ⟨hrb1, hlb2⟩ : e₁.2 = lift02 (paraLeftPt x_in0 x_out0 (e₁.2 2) + (4, 0)) ∧
            e₂.2 = lift02 (paraLeftPt x_in0 x_out0 (e₁.2 2)) := by
          rcases hcb with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h1, h2⟩; omega; omega; exact ⟨h1, h2⟩
        have hD1_pos : 0 < annTriDet02 (e₁.1, e₁.2, c₁) := hDet₁ ▸ hDet_sync d₁ hd₁
        have hD2_pos : 0 < annTriDet02 (e₂.1, e₂.2, c₂) := hDet₂ ▸ hDet_sync d₂ hd₂
        have hD1_val : annTriDet02 (e₁.1, e₁.2, c₁) =
            (e₁.2 2 - e₁.1 2) * (((1 - c₁ 2) * x_in0 + c₁ 2 * x_out0 + 4) - c₁ 0) := by
          conv_lhs => rw [hra1, hrb1]
          simp only [annTriDet02, lift02, paraLeftPt, BraidClosure.mkR3]; norm_num; ring
        have hD2_val : annTriDet02 (e₂.1, e₂.2, c₂) =
            -(e₁.2 2 - e₁.1 2) * (c₂ 0 - ((1 - c₂ 2) * x_in0 + c₂ 2 * x_out0)) := by
          conv_lhs => rw [hla2, hlb2]
          simp only [annTriDet02, lift02, paraLeftPt, BraidClosure.mkR3]; norm_num; ring
        have hc1_ge : 0 ≤ ((1 - c₁ 2) * x_in0 + c₁ 2 * x_out0 + 4) - c₁ 0 := by linarith [hc₁_p.2.2.2.2]
        have hc2_ge : 0 ≤ c₂ 0 - ((1 - c₂ 2) * x_in0 + c₂ 2 * x_out0) := by linarith [hc₂_p.2.2.2.1]
        have hlt1 : e₁.1 2 < e₁.2 2 := by nlinarith
        have hlt2 : e₁.2 2 < e₁.1 2 := by nlinarith
        linarith
    have hBary3 : ∀ (t : AnnTri3) (z : R3), z ∈ annTriSet t →
        ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
          z = w₀ • t.1 + w₁ • t.2.1 + w₂ • t.2.2 := by
      intro t
      let S_b : Set R3 := {z : R3 | ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧
        w₀ + w₁ + w₂ = 1 ∧ z = w₀ • t.1 + w₁ • t.2.1 + w₂ • t.2.2}
      have hSub : ({t.1, t.2.1, t.2.2} : Set R3) ⊆ S_b := by
        intro x hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by norm_num, by simp⟩
      have hConv : Convex ℝ S_b := by
        rintro x ⟨x₀, x₁, x₂, hx0, hx1, hx2, hxs, rfl⟩ y ⟨y₀, y₁, y₂, hy0, hy1, hy2, hys, rfl⟩ a b ha hb hab
        refine ⟨a * x₀ + b * y₀, a * x₁ + b * y₁, a * x₂ + b * y₂,
          by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_⟩
        module
      exact convexHull_min hSub hConv
    have hCutFace : ∀ (d : AnnTri3) (c_shift : ℝ), d ∈ K_sync →
        (∀ z ∈ slantedPara3 x_in0 x_out0,
          0 ≤ (if c_shift = 0 then z 0 - ((1 - z 2) * x_in0 + z 2 * x_out0)
               else ((1 - z 2) * x_in0 + z 2 * x_out0 + 4) - z 0)) →
        (c_shift = 0 ∨ c_shift = 4) →
        ∀ z ∈ annTriSet d,
          z 0 = (1 - z 2) * x_in0 + z 2 * x_out0 + c_shift →
          z ∈ ({d.1, d.2.1, d.2.2} : Set R3) ∨
          ∃ u v : R3,
            u ∈ ({d.1, d.2.1, d.2.2} : Set R3) ∧
            v ∈ ({d.1, d.2.1, d.2.2} : Set R3) ∧
            u 0 = (1 - u 2) * x_in0 + u 2 * x_out0 + c_shift ∧
            v 0 = (1 - v 2) * x_in0 + v 2 * x_out0 + c_shift ∧
            u 2 < z 2 ∧ z 2 < v 2 ∧
            ∃ lam ∈ Set.Ioo (0 : ℝ) 1, z = (1 - lam) • u + lam • v := by
      intro d c_shift hd hNonneg hc_cases z hz hz_line
      let σ : ℝ := if c_shift = 0 then 1 else -1
      let ℓ : R3 → ℝ := fun u => σ * (u 0 - ((1 - u 2) * x_in0 + u 2 * x_out0 + c_shift))
      have hσ_ne : σ ≠ 0 := by dsimp only [σ]; split_ifs <;> norm_num
      have hℓ_nonneg : ∀ x ∈ annTriSet d, 0 ≤ ℓ x := by
        intro x hx
        have hx_p : x ∈ slantedPara3 x_in0 x_out0 := by rw [← hCarrier_sync]; exact ⟨d, hd, hx⟩
        have hn := hNonneg x hx_p
        dsimp only [ℓ, σ]
        rcases hc_cases with rfl | rfl
        · simp only [↓reduceIte] at hn ⊢; linarith
        · have hne4 : (4 : ℝ) ≠ 0 := by norm_num
          simp only [hne4, ↓reduceIte] at hn ⊢; linarith
      have hℓ_zero_iff : ∀ x : R3, ℓ x = 0 ↔ x 0 = (1 - x 2) * x_in0 + x 2 * x_out0 + c_shift := by
        intro x; dsimp only [ℓ]
        rw [mul_eq_zero]
        constructor
        · rintro (h1 | h2); exfalso; exact hσ_ne h1; linarith
        · intro h; right; linarith
      obtain ⟨w₀, w₁, w₂, hw0, hw1, hw2, hws, hz_comb⟩ := hBary3 d z hz
      have hv1_t : d.1 ∈ annTriSet d := subset_convexHull ℝ _ (by simp)
      have hv2_t : d.2.1 ∈ annTriSet d := subset_convexHull ℝ _ (by simp)
      have hv3_t : d.2.2 ∈ annTriSet d := subset_convexHull ℝ _ (by simp)
      have hl1 := hℓ_nonneg d.1 hv1_t
      have hl2 := hℓ_nonneg d.2.1 hv2_t
      have hl3 := hℓ_nonneg d.2.2 hv3_t
      have hl_sum : w₀ * ℓ d.1 + w₁ * ℓ d.2.1 + w₂ * ℓ d.2.2 = 0 := by
        have hz_l0 : ℓ z = 0 := (hℓ_zero_iff z).mpr hz_line
        calc w₀ * ℓ d.1 + w₁ * ℓ d.2.1 + w₂ * ℓ d.2.2
            = σ * ((w₀ • d.1 + w₁ • d.2.1 + w₂ • d.2.2) 0 -
                (((w₀ + w₁ + w₂) - (w₀ • d.1 + w₁ • d.2.1 + w₂ • d.2.2) 2) * x_in0 +
                 (w₀ • d.1 + w₁ • d.2.1 + w₂ • d.2.2) 2 * x_out0 + (w₀ + w₁ + w₂) * c_shift)) := by
              dsimp only [ℓ]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          _ = ℓ z := by rw [← hz_comb, hws]; dsimp only [ℓ]; ring
          _ = 0 := hz_l0
      have hOneZero : w₀ = 0 ∨ w₁ = 0 ∨ w₂ = 0 := by
        by_contra hAllPos
        have hw0_ne : w₀ ≠ 0 := fun h => hAllPos (Or.inl h)
        have hw1_ne : w₁ ≠ 0 := fun h => hAllPos (Or.inr (Or.inl h))
        have hw2_ne : w₂ ≠ 0 := fun h => hAllPos (Or.inr (Or.inr h))
        have hw0p : 0 < w₀ := lt_of_le_of_ne hw0 (Ne.symm hw0_ne)
        have hw1p : 0 < w₁ := lt_of_le_of_ne hw1 (Ne.symm hw1_ne)
        have hw2p : 0 < w₂ := lt_of_le_of_ne hw2 (Ne.symm hw2_ne)
        have he1 : ℓ d.1 = 0 := by nlinarith
        have he2 : ℓ d.2.1 = 0 := by nlinarith
        have he3 : ℓ d.2.2 = 0 := by nlinarith
        have hx1 := (hℓ_zero_iff d.1).mp he1
        have hx2 := (hℓ_zero_iff d.2.1).mp he2
        have hx3 := (hℓ_zero_iff d.2.2).mp he3
        have hD_zero : annTriDet02 d = 0 := by
          dsimp only [annTriDet02]; rw [hx1, hx2, hx3]; ring
        linarith [hDet_sync d hd]
      have h2Pt : ∃ p q : R3, p ∈ ({d.1, d.2.1, d.2.2} : Set R3) ∧ q ∈ ({d.1, d.2.1, d.2.2} : Set R3) ∧
          ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α + β = 1 ∧ z = α • p + β • q ∧ α * ℓ p + β * ℓ q = 0 := by
        rcases hOneZero with rfl | rfl | rfl
        · refine ⟨d.2.1, d.2.2, by simp, by simp, w₁, w₂, hw1, hw2, by linarith, ?_, by linarith⟩
          rw [hz_comb]; simp
        · refine ⟨d.1, d.2.2, by simp, by simp, w₀, w₂, hw0, hw2, by linarith, ?_, by linarith⟩
          rw [hz_comb]; simp
        · refine ⟨d.1, d.2.1, by simp, by simp, w₀, w₁, hw0, hw1, by linarith, ?_, by linarith⟩
          rw [hz_comb]; simp
      rcases h2Pt with ⟨p, q, hp_v, hq_v, α, β, hα0, hβ0, hαβ, hz_pq, hl_pq⟩
      rcases eq_or_lt_of_le hα0 with rfl | hα_pos
      · left; have hβ1 : β = 1 := by linarith
        rw [hz_pq, zero_smul, hβ1, one_smul, zero_add]; exact hq_v
      · rcases eq_or_lt_of_le hβ0 with rfl | hβ_pos
        · left; have hα1 : α = 1 := by linarith
          rw [hz_pq, hα1, one_smul, zero_smul, add_zero]; exact hp_v
        · have hp_t : p ∈ annTriSet d := subset_convexHull ℝ _ hp_v
          have hq_t : q ∈ annTriSet d := subset_convexHull ℝ _ hq_v
          have hlp0 : ℓ p = 0 := by nlinarith [hℓ_nonneg p hp_t, hℓ_nonneg q hq_t]
          have hlq0 : ℓ q = 0 := by nlinarith [hℓ_nonneg p hp_t, hℓ_nonneg q hq_t]
          have hxp := (hℓ_zero_iff p).mp hlp0
          have hxq := (hℓ_zero_iff q).mp hlq0
          have hz2_eq : z 2 = α * p 2 + β * q 2 := by
            rw [hz_pq]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          rcases lt_trichotomy (p 2) (q 2) with hpq2 | hpq2 | hpq2
          · right
            refine ⟨p, q, hp_v, hq_v, hxp, hxq,
              by rw [hz2_eq, show α = 1 - β by linarith]; nlinarith,
              by rw [hz2_eq, show β = 1 - α by linarith]; nlinarith,
              β, ⟨hβ_pos, by linarith⟩, ?_⟩
            rw [hz_pq, show α = 1 - β by linarith]
          · left
            have hp_para : p ∈ slantedPara3 x_in0 x_out0 := by rw [← hCarrier_sync]; exact ⟨d, hd, hp_t⟩
            have hq_para : q ∈ slantedPara3 x_in0 x_out0 := by rw [← hCarrier_sync]; exact ⟨d, hd, hq_t⟩
            have hpq_eq : p = q := by
              apply hExtR3
              · rw [hxp, hxq, hpq2]
              · exact hp_para.1.trans hq_para.1.symm
              · exact hpq2
            rw [hz_pq, ← hpq_eq, ← add_smul, hαβ, one_smul]
            exact hp_v
          · right
            refine ⟨q, p, hq_v, hp_v, hxq, hxp,
              by rw [hz2_eq, show β = 1 - α by linarith]; nlinarith,
              by rw [hz2_eq, show α = 1 - β by linarith]; nlinarith,
              α, ⟨hα_pos, by linarith⟩, ?_⟩
            rw [hz_pq, show β = 1 - α by linarith, add_comm]
    have hConf_q_neg1 : ∀ (d₁ d₂ : AnnTri3), d₁ ∈ K_sync → d₂ ∈ K_sync →
        ∀ z₁ ∈ annTriSet d₁, ∀ z₂ ∈ annTriSet d₂,
        ∀ y : ℝ, y ∈ Set.Icc (0 : ℝ) 1 →
          z₁ = lift02 (paraLeftPt x_in0 x_out0 y) →
          z₂ = lift02 (paraLeftPt x_in0 x_out0 y + (4, 0)) →
          μ z₁ ∈ convexHull ℝ
            (({(foldTri d₁).1, (foldTri d₁).2.1, (foldTri d₁).2.2} : Set R3) ∩
             ({(foldTri d₂).1, (foldTri d₂).2.1, (foldTri d₂).2.2} : Set R3)) := by
      intro d₁ d₂ hd₁ hd₂ z₁ hz₁ z₂ hz₂ y hy hz₁_eq hz₂_eq
      have hV_mem_ys : ∀ (d : AnnTri3), d ∈ K_sync → ∀ v ∈ ({d.1, d.2.1, d.2.2} : Set R3), v 2 ∈ ys := by
        intro d hd v hv
        apply hVerts_ys v
        refine (hMem_verts K_sync v).mpr ⟨d, hd, ?_⟩
        rcases hv with rfl | rfl | rfl <;> simp
      have hImg_in_fold : ∀ (d : AnnTri3) (v : R3),
          v ∈ ({d.1, d.2.1, d.2.2} : Set R3) →
          μ v ∈ ({(foldTri d).1, (foldTri d).2.1, (foldTri d).2.2} : Set R3) := by
        intro d v hv
        dsimp only [foldTri]
        rcases hv with rfl | rfl | rfl <;> simp
      have hz1_2 : z₁ 2 = y := by rw [hz₁_eq]; simp [lift02, paraLeftPt, BraidClosure.mkR3]
      have hz2_2 : z₂ 2 = y := by rw [hz₂_eq]; simp [lift02, paraLeftPt, BraidClosure.mkR3]
      have hz1_line : z₁ 0 = (1 - z₁ 2) * x_in0 + z₁ 2 * x_out0 + 0 := by
        rw [hz₁_eq]; simp [lift02, paraLeftPt, BraidClosure.mkR3]
      have hz2_line : z₂ 0 = (1 - z₂ 2) * x_in0 + z₂ 2 * x_out0 + 4 := by
        rw [hz₂_eq]; simp [lift02, paraLeftPt, BraidClosure.mkR3]
      have hNonneg0 : ∀ z ∈ slantedPara3 x_in0 x_out0,
          0 ≤ (if (0 : ℝ) = 0 then z 0 - ((1 - z 2) * x_in0 + z 2 * x_out0)
               else ((1 - z 2) * x_in0 + z 2 * x_out0 + 4) - z 0) := by
        intro z hz; simp only [↓reduceIte]; linarith [hz.2.2.2.1]
      have hNonneg4 : ∀ z ∈ slantedPara3 x_in0 x_out0,
          0 ≤ (if (4 : ℝ) = 0 then z 0 - ((1 - z 2) * x_in0 + z 2 * x_out0)
               else ((1 - z 2) * x_in0 + z 2 * x_out0 + 4) - z 0) := by
        intro z hz; have hne : (4 : ℝ) ≠ 0 := by norm_num
        simp only [hne, ↓reduceIte]; linarith [hz.2.2.2.2]
      have hμ_eq : μ z₁ = μ z₂ := by
        have hz1_pair : (z₁ 0, z₁ 2) = ((1 - y) * x_in0 + y * x_out0, y) := by
          rw [hz₁_eq]; simp [lift02, paraLeftPt, BraidClosure.mkR3]
        have hz2_pair : (z₂ 0, z₂ 2) = ((1 - y) * x_in0 + y * x_out0 + 4, y) := by
          rw [hz₂_eq]; simp [lift02, paraLeftPt, BraidClosure.mkR3]
        dsimp only [μ]
        rw [hz1_pair, hz2_pair]
        exact (hStripEq ((1 - y) * x_in0 + y * x_out0, y) hy.1 hy.2
          ((1 - y) * x_in0 + y * x_out0 + 4, y) hy.1 hy.2).mpr ⟨rfl, -1, by push_cast; ring⟩
      have hf1 := hCutFace d₁ 0 hd₁ hNonneg0 (Or.inl rfl) z₁ hz₁ hz1_line
      have hf2 := hCutFace d₂ 4 hd₂ hNonneg4 (Or.inr rfl) z₂ hz₂ hz2_line
      rcases hf1 with hv1 | ⟨u₁, v₁, hu1_v, hv1_v, hu1_x, hv1_x, hu1_lt, hv1_gt, lam₁, hlam₁, hz1_seg⟩
      · have hy_ys : y ∈ ys := hz1_2 ▸ hV_mem_ys d₁ hd₁ z₁ hv1
        rcases hf2 with hv2 | ⟨u₂, v₂, hu2_v, hv2_v, _, _, hu2_lt, hv2_gt, _⟩
        · refine subset_convexHull ℝ _ ⟨hImg_in_fold d₁ z₁ hv1, ?_⟩
          rw [hμ_eq]; exact hImg_in_fold d₂ z₂ hv2
        · exfalso
          have hu2_t : u₂ ∈ annTriSet d₂ := subset_convexHull ℝ _ hu2_v
          have hv2_t : v₂ ∈ annTriSet d₂ := subset_convexHull ℝ _ hv2_v
          rcases hHorizSign d₂ hd₂ y hy_ys with hle | hge
          · linarith [hle v₂ hv2_t]
          · linarith [hge u₂ hu2_t]
      · rcases hf2 with hv2 | ⟨u₂, v₂, hu2_v, hv2_v, hu2_x, hv2_x, hu2_lt, hv2_gt, _⟩
        · exfalso
          have hy_ys : y ∈ ys := hz2_2 ▸ hV_mem_ys d₂ hd₂ z₂ hv2
          have hu1_t : u₁ ∈ annTriSet d₁ := subset_convexHull ℝ _ hu1_v
          have hv1_t : v₁ ∈ annTriSet d₁ := subset_convexHull ℝ _ hv1_v
          rcases hHorizSign d₁ hd₁ y hy_ys with hle | hge
          · linarith [hle v₁ hv1_t]
          · linarith [hge u₁ hu1_t]
        · have hu1_ys : u₁ 2 ∈ ys := hV_mem_ys d₁ hd₁ u₁ hu1_v
          have hv1_ys : v₁ 2 ∈ ys := hV_mem_ys d₁ hd₁ v₁ hv1_v
          have hu2_ys : u₂ 2 ∈ ys := hV_mem_ys d₂ hd₂ u₂ hu2_v
          have hv2_ys : v₂ 2 ∈ ys := hV_mem_ys d₂ hd₂ v₂ hv2_v
          have hu1_t : u₁ ∈ annTriSet d₁ := subset_convexHull ℝ _ hu1_v
          have hv1_t : v₁ ∈ annTriSet d₁ := subset_convexHull ℝ _ hv1_v
          have hu2_t : u₂ ∈ annTriSet d₂ := subset_convexHull ℝ _ hu2_v
          have hv2_t : v₂ ∈ annTriSet d₂ := subset_convexHull ℝ _ hv2_v
          have hu2_le_u1 : u₂ 2 ≤ u₁ 2 := by
            rcases hHorizSign d₁ hd₁ (u₂ 2) hu2_ys with hle | hge
            · exfalso; linarith [hle z₁ hz₁]
            · exact hge u₁ hu1_t
          have hu1_le_u2 : u₁ 2 ≤ u₂ 2 := by
            rcases hHorizSign d₂ hd₂ (u₁ 2) hu1_ys with hle | hge
            · exfalso; linarith [hle z₂ hz₂]
            · exact hge u₂ hu2_t
          have hv1_le_v2 : v₁ 2 ≤ v₂ 2 := by
            rcases hHorizSign d₁ hd₁ (v₂ 2) hv2_ys with hle | hge
            · exact hle v₁ hv1_t
            · exfalso; linarith [hge z₁ hz₁]
          have hv2_le_v1 : v₂ 2 ≤ v₁ 2 := by
            rcases hHorizSign d₂ hd₂ (v₁ 2) hv1_ys with hle | hge
            · exact hle v₂ hv2_t
            · exfalso; linarith [hge z₂ hz₂]
          have hu_eq2 : u₁ 2 = u₂ 2 := le_antisymm hu1_le_u2 hu2_le_u1
          have hv_eq2 : v₁ 2 = v₂ 2 := le_antisymm hv1_le_v2 hv2_le_v1
          have hu1_p : u₁ ∈ slantedPara3 x_in0 x_out0 := by rw [← hCarrier_sync]; exact ⟨d₁, hd₁, hu1_t⟩
          have hv1_p : v₁ ∈ slantedPara3 x_in0 x_out0 := by rw [← hCarrier_sync]; exact ⟨d₁, hd₁, hv1_t⟩
          have hu2_p : u₂ ∈ slantedPara3 x_in0 x_out0 := by rw [← hCarrier_sync]; exact ⟨d₂, hd₂, hu2_t⟩
          have hv2_p : v₂ ∈ slantedPara3 x_in0 x_out0 := by rw [← hCarrier_sync]; exact ⟨d₂, hd₂, hv2_t⟩
          have hμ_u : μ u₁ = μ u₂ := by
            dsimp only [μ]
            exact (hStripEq (u₁ 0, u₁ 2) hu1_p.2.1 hu1_p.2.2.1
              (u₂ 0, u₂ 2) hu2_p.2.1 hu2_p.2.2.1).mpr
              ⟨hu_eq2, -1, by dsimp only; rw [hu1_x, hu2_x, hu_eq2]; push_cast; ring⟩
          have hμ_v : μ v₁ = μ v₂ := by
            dsimp only [μ]
            exact (hStripEq (v₁ 0, v₁ 2) hv1_p.2.1 hv1_p.2.2.1
              (v₂ 0, v₂ 2) hv2_p.2.1 hv2_p.2.2.1).mpr
              ⟨hv_eq2, -1, by dsimp only; rw [hv1_x, hv2_x, hv_eq2]; push_cast; ring⟩
          have hμu_inter : μ u₁ ∈
              ({(foldTri d₁).1, (foldTri d₁).2.1, (foldTri d₁).2.2} : Set R3) ∩
              ({(foldTri d₂).1, (foldTri d₂).2.1, (foldTri d₂).2.2} : Set R3) :=
            ⟨hImg_in_fold d₁ u₁ hu1_v, hμ_u ▸ hImg_in_fold d₂ u₂ hu2_v⟩
          have hμv_inter : μ v₁ ∈
              ({(foldTri d₁).1, (foldTri d₁).2.1, (foldTri d₁).2.2} : Set R3) ∩
              ({(foldTri d₂).1, (foldTri d₂).2.1, (foldTri d₂).2.2} : Set R3) :=
            ⟨hImg_in_fold d₁ v₁ hv1_v, hμ_v ▸ hImg_in_fold d₂ v₂ hv2_v⟩
          obtain ⟨B₁, hEq_B₁, _⟩ := (hPush d₁ hd₁).2
          have hμz1_comb : μ z₁ = (1 - lam₁) • μ u₁ + lam₁ • μ v₁ := by
            rw [hEq_B₁ hz₁, hEq_B₁ hu1_t, hEq_B₁ hv1_t, hz1_seg]
            have hline : (1 - lam₁) • u₁ + lam₁ • v₁ = AffineMap.lineMap u₁ v₁ lam₁ := by
              rw [AffineMap.lineMap_apply_module]
            rw [hline, B₁.apply_lineMap, AffineMap.lineMap_apply_module]
          rw [hμz1_comb]
          exact convex_convexHull ℝ _ (subset_convexHull ℝ _ hμu_inter) (subset_convexHull ℝ _ hμv_inter)
            (by linarith [hlam₁.2]) (le_of_lt hlam₁.1) (by ring)
    have hConf_core : ∀ t₁ ∈ domTris_core, ∀ t₂ ∈ domTris_core,
        annTriSet t₁ ∩ annTriSet t₂ =
          convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3)) := by
      intro t₁ ht₁ t₂ ht₂
      refine Set.Subset.antisymm ?_ ?_
      · rintro y ⟨hy₁, hy₂⟩
        rcases List.mem_map.mp ht₁ with ⟨d₁, hd₁, rfl⟩
        rcases List.mem_map.mp ht₂ with ⟨d₂, hd₂, rfl⟩
        obtain ⟨_, B₁, hEq_B₁, hSet₁⟩ := hPush d₁ hd₁
        obtain ⟨_, _, _, hSet₂⟩ := hPush d₂ hd₂
        dsimp only [foldTri] at hy₁ hy₂
        rw [hSet₁] at hy₁; rw [hSet₂] at hy₂
        rcases hy₁ with ⟨z₁, hz₁, rfl⟩
        rcases hy₂ with ⟨z₂, hz₂, hEq⟩
        have hz₁_p : z₁ ∈ slantedPara3 x_in0 x_out0 := by rw [← hCarrier_sync]; exact ⟨d₁, hd₁, hz₁⟩
        have hz₂_p : z₂ ∈ slantedPara3 x_in0 x_out0 := by rw [← hCarrier_sync]; exact ⟨d₂, hd₂, hz₂⟩
        obtain ⟨q, hy_eq, _, hcases⟩ := hQuot_para z₁ hz₁_p z₂ hz₂_p hEq.symm
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, hl1, hr2⟩ | ⟨rfl, hr1, hl2⟩
        · have hz_inter : z₁ ∈ annTriSet d₁ ∩ annTriSet d₂ := ⟨hz₁, hz₂⟩
          rw [hOri_sync.2.2.2.1 d₁ hd₁ d₂ hd₂] at hz_inter
          rw [hEq_B₁ hz₁]
          have hImg : B₁ z₁ ∈ B₁ '' convexHull ℝ
              (({d₁.1, d₁.2.1, d₁.2.2} : Set R3) ∩ ({d₂.1, d₂.2.1, d₂.2.2} : Set R3)) :=
            Set.mem_image_of_mem B₁ hz_inter
          rw [B₁.image_convexHull] at hImg
          refine convexHull_mono ?_ hImg
          rintro _ ⟨v, ⟨hv1, hv2⟩, rfl⟩
          have hv_t1 : v ∈ annTriSet d₁ := subset_convexHull ℝ _ hv1
          rw [← hEq_B₁ hv_t1]
          dsimp only [foldTri]
          exact ⟨by rcases hv1 with rfl | rfl | rfl <;> simp,
                 by rcases hv2 with rfl | rfl | rfl <;> simp⟩
        · exact hConf_q_neg1 d₁ d₂ hd₁ hd₂ z₁ hz₁ z₂ hz₂ (z₁ 2) ⟨hz₁_p.2.1, hz₁_p.2.2.1⟩ hl1 hr2
        · rw [Set.inter_comm]
          rw [hEq.symm]
          exact hConf_q_neg1 d₂ d₁ hd₂ hd₁ z₂ hz₂ z₁ hz₁ (z₁ 2) ⟨hz₁_p.2.1, hz₁_p.2.2.1⟩ hl2 hr1
      · refine convexHull_min ?_ ((convex_convexHull ℝ _).inter (convex_convexHull ℝ _))
        intro x ⟨hx₁, hx₂⟩
        exact ⟨subset_convexHull ℝ _ hx₁, subset_convexHull ℝ _ hx₂⟩
    exact ⟨hNodup_core, hDirNodup_core, hDetNC_core, hConf_core, hCarrier_core, hPush⟩
  obtain ⟨hNodup_core, hDirNodup_core, hDetNC_core, hConf_core, hCarrier_core, hPush⟩ := hStep2
  
  have hFans_core : ∀ v ∈ annSurfVerts domTris_core,
      IsValidVertexFan (annLinkArrows domTris_core v) v := by
    have hDet_fold : ∀ d ∈ K_sync, 0 < annTriDet02 (μ d.1, μ d.2.2, μ d.2.1) :=
      fun d hd => (hPush d hd).1
    have hExtR3 : ∀ u v : R3, u 0 = v 0 → u 1 = v 1 → u 2 = v 2 → u = v := by
      intro u v h0 h1 h2; ext i; fin_cases i; exact h0; exact h1; exact h2
    have hMem_verts : ∀ (K : List AnnTri3) (v : R3),
        v ∈ annSurfVerts K ↔ ∃ d ∈ K, v ∈ ([d.1, d.2.1, d.2.2] : List R3) := by
      intro K v
      dsimp only [annSurfVerts]
      rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap]
    let revμ : R3 × R3 → R3 × R3 := fun e => (μ e.2, μ e.1)
    let adjPairs : List R3 → List (R3 × R3) := fun us => us.zip us.tail
    have hPerm_cons_snoc : ∀ (x : R3 × R3) (L : List (R3 × R3)), (x :: L).Perm (L ++ [x]) := by
      intro x L
      induction L with
      | nil => exact List.Perm.refl _
      | cons y ys ih => exact (List.Perm.swap y x ys).trans (ih.cons y)
    have hPerm_append_comm : ∀ P Q : List (R3 × R3), (P ++ Q).Perm (Q ++ P) := by
      intro P Q
      induction P with
      | nil => simp
      | cons x xs ih =>
        rw [List.cons_append]
        exact (ih.cons x).trans List.perm_middle.symm
    have hAdj_eq_lin : ∀ us : List R3,
        ((List.finRange (us.length - 1)).map fun i =>
          (us[i.val]'(by omega), us[i.val + 1]'(by omega))) = adjPairs us := by
      intro us
      apply List.ext_getElem
      · simp only [List.length_map, List.length_finRange, adjPairs, List.length_zip, List.length_tail]
        omega
      · intro i h1 h2
        simp [adjPairs]
    have hAdj_eq_cyc : ∀ (u₀ : R3) (rest : List R3),
        let us := u₀ :: rest
        ((List.finRange us.length).map fun i =>
          (us[i.val]'i.isLt,
           us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) =
          adjPairs (us ++ [u₀]) := by
      intro u₀ rest
      dsimp only
      apply List.ext_getElem
      · simp [adjPairs]
      · intro i h1 h2
        have h1' : i < (u₀ :: rest).length := by simpa using h1
        simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast, adjPairs,
          List.getElem_zip, List.getElem_tail]
        ext1
        · exact (List.getElem_append_left h1').symm
        · dsimp only
          have hle : i + 1 ≤ (u₀ :: rest).length := h1'
          rcases lt_or_eq_of_le hle with hlt | heq
          · have hmod : (i + 1) % (u₀ :: rest).length = i + 1 := Nat.mod_eq_of_lt hlt
            simp only [hmod]
            exact (List.getElem_append_left hlt).symm
          · have hmod : (i + 1) % (u₀ :: rest).length = 0 := by rw [heq, Nat.mod_self]
            simp only [hmod, heq]
            rw [List.getElem_append_right le_rfl]
            simp
    have hAdj_splice : ∀ (X : List R3) (a : R3) (Y : List R3),
        adjPairs (X ++ a :: Y) = adjPairs (X ++ [a]) ++ adjPairs (a :: Y) := by
      intro X a Y
      induction X with
      | nil => rfl
      | cons x₀ xs ih =>
        cases xs with
        | nil => rfl
        | cons x₁ xs' =>
          change (x₀, x₁) :: adjPairs ((x₁ :: xs') ++ a :: Y) =
            ((x₀, x₁) :: adjPairs ((x₁ :: xs') ++ [a])) ++ adjPairs (a :: Y)
          rw [ih]
          exact List.cons_append.symm
    have hAdj_rev_perm : ∀ us : List R3,
        ((adjPairs us).map revμ).Perm (adjPairs ((us.reverse).map μ)) := by
      intro us
      induction us with
      | nil => simp [adjPairs]
      | cons a rest ih =>
        cases rest with
        | nil => simp [adjPairs]
        | cons b bs =>
          change (revμ (a, b) :: (adjPairs (b :: bs)).map revμ).Perm _
          have hrev1 : ((a :: b :: bs).reverse).map μ =
              (((b :: bs).reverse).map μ) ++ [μ a] := by
            rw [List.reverse_cons, List.map_append, List.map_singleton]
          have hrev2 : ((b :: bs).reverse).map μ = (bs.reverse.map μ) ++ [μ b] := by
            rw [List.reverse_cons, List.map_append, List.map_singleton]
          rw [hrev1, hrev2, List.append_assoc]
          change (revμ (a, b) :: (adjPairs (b :: bs)).map revμ).Perm
            (adjPairs ((bs.reverse.map μ) ++ μ b :: [μ a]))
          rw [hAdj_splice (bs.reverse.map μ) (μ b) [μ a], ← hrev2]
          have hpair : adjPairs [μ b, μ a] = [revμ (a, b)] := rfl
          rw [hpair]
          exact (ih.cons (revμ (a, b))).trans (hPerm_cons_snoc _ _)
    have hAdj_cyc_rev_perm : ∀ (us : List R3), 3 ≤ us.length →
        let us' := (us.reverse).map μ
        3 ≤ us'.length ∧
        (((List.finRange us.length).map fun i =>
          (us[i.val]'i.isLt,
           us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))).map revμ).Perm
        ((List.finRange us'.length).map fun i =>
          (us'[i.val]'i.isLt,
           us'[(i.val + 1) % us'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) := by
      intro us h3
      dsimp only
      have hlen' : ((us.reverse).map μ).length = us.length := by simp
      refine ⟨by omega, ?_⟩
      rcases us with _ | ⟨u₀, _ | ⟨u₁, u_tail⟩⟩
      · simp at h3
      · simp at h3
      · let rest := u₁ :: u_tail
        rw [hAdj_eq_cyc u₀ rest]
        have hne_rev : ((rest.reverse).map μ) ≠ [] := by simp [rest]
        cases h_rr : (rest.reverse).map μ with
        | nil => exact absurd h_rr hne_rev
        | cons r₀ r_mid =>
          have hus'_eq : ((u₀ :: rest).reverse).map μ = r₀ :: (r_mid ++ [μ u₀]) := by
            rw [List.reverse_cons, List.map_append, List.map_singleton, h_rr, List.cons_append]
          rw [hus'_eq, hAdj_eq_cyc r₀ (r_mid ++ [μ u₀])]
          have hp1 := hAdj_rev_perm ((u₀ :: rest) ++ [u₀])
          have hrev_full : (((u₀ :: rest) ++ [u₀]).reverse).map μ =
              μ u₀ :: r₀ :: (r_mid ++ [μ u₀]) := by
            rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
              List.map_cons, hus'_eq]
          rw [hrev_full] at hp1
          have hlhs_adj : adjPairs (μ u₀ :: r₀ :: (r_mid ++ [μ u₀])) =
              (μ u₀, r₀) :: adjPairs (r₀ :: (r_mid ++ [μ u₀])) := rfl
          have hrhs_adj : adjPairs ((r₀ :: (r_mid ++ [μ u₀])) ++ [r₀]) =
              adjPairs (r₀ :: (r_mid ++ [μ u₀])) ++ [(μ u₀, r₀)] := by
            have heq_list : (r₀ :: (r_mid ++ [μ u₀])) ++ [r₀] =
                (r₀ :: r_mid) ++ μ u₀ :: [r₀] := by simp
            rw [heq_list, hAdj_splice (r₀ :: r_mid) (μ u₀) [r₀]]
            rfl
          rw [hlhs_adj] at hp1
          rw [hrhs_adj]
          exact hp1.trans (hPerm_cons_snoc _ _)
    have hAdj_fst : ∀ us : List R3, (adjPairs us).map Prod.fst = us.dropLast := by
      intro us
      induction us with
      | nil => rfl
      | cons a rest ih =>
        cases rest with
        | nil => rfl
        | cons b bs =>
          change a :: ((adjPairs (b :: bs)).map Prod.fst) = a :: (b :: bs).dropLast
          rw [ih]
    have hAdj_snd : ∀ us : List R3, (adjPairs us).map Prod.snd = us.tail := by
      intro us
      induction us with
      | nil => rfl
      | cons a rest ih =>
        cases rest with
        | nil => rfl
        | cons b bs =>
          cases bs with
          | nil => rfl
          | cons c cs =>
            change b :: ((adjPairs (b :: c :: cs)).map Prod.snd) = b :: c :: cs
            rw [ih]; rfl
    have hFilterMap_or : ∀ (L : List AnnTri3) (f g : AnnTri3 → Option (R3 × R3)),
        (∀ t ∈ L, f t = none ∨ g t = none) →
        (L.filterMap fun t => (f t).or (g t)).Perm (L.filterMap f ++ L.filterMap g) := by
      intro L f g
      induction L with
      | nil => intro _; simp
      | cons t ts ih =>
        intro hDisj
        have ht := hDisj t (by simp)
        have ih_ts := ih (fun x hx => hDisj x (by simp [hx]))
        rcases ht with hf0 | hg0
        · cases hg : g t with
          | none =>
            simp only [List.filterMap_cons, hf0, hg, Option.none_or]
            exact ih_ts
          | some val =>
            simp only [List.filterMap_cons, hf0, hg, Option.none_or]
            exact (ih_ts.cons val).trans List.perm_middle.symm
        · cases hf : f t with
          | none =>
            simp only [List.filterMap_cons, hf, hg0, Option.or_none]
            exact ih_ts
          | some val =>
            simp only [List.filterMap_cons, hf, hg0, Option.or_none, List.cons_append]
            exact ih_ts.cons val
    have hDistinct_fold : ∀ d ∈ K_sync,
        μ d.1 ≠ μ d.2.2 ∧ μ d.2.2 ≠ μ d.2.1 ∧ μ d.1 ≠ μ d.2.1 := by
      intro d hd
      have hD : 0 < annTriDet02 (μ d.1, μ d.2.2, μ d.2.1) := hDet_fold d hd
      dsimp only [annTriDet02] at hD
      refine ⟨?_, ?_, ?_⟩
      · intro h; rw [h] at hD; linarith
      · intro h; rw [h] at hD; linarith
      · intro h; rw [h] at hD; linarith
    have hDistinct_sync : ∀ d ∈ K_sync,
        d.1 ≠ d.2.1 ∧ d.2.1 ≠ d.2.2 ∧ d.1 ≠ d.2.2 := by
      intro d hd
      obtain ⟨h1, h2, h3⟩ := hDistinct_fold d hd
      exact ⟨fun h => h3 (congr_arg μ h), fun h => h2 (congr_arg μ h.symm), fun h => h1 (congr_arg μ h)⟩
    have hVert_para : ∀ p ∈ annSurfVerts K_sync, p ∈ slantedPara3 x_in0 x_out0 := by
      intro p hp
      rcases (hMem_verts K_sync p).mp hp with ⟨d, hd, hp_d⟩
      rw [← hCarrier_sync]
      refine ⟨d, hd, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_d
      rcases hp_d with rfl | rfl | rfl <;> exact subset_convexHull ℝ _ (by simp)
    have hQuot_para : ∀ z₁ ∈ slantedPara3 x_in0 x_out0, ∀ z₂ ∈ slantedPara3 x_in0 x_out0,
        μ z₁ = μ z₂ →
        z₁ = z₂ ∨
        (z₁ = lift02 (paraLeftPt x_in0 x_out0 (z₁ 2)) ∧
         z₂ = lift02 (paraLeftPt x_in0 x_out0 (z₁ 2) + (4, 0))) ∨
        (z₁ = lift02 (paraLeftPt x_in0 x_out0 (z₁ 2) + (4, 0)) ∧
         z₂ = lift02 (paraLeftPt x_in0 x_out0 (z₁ 2))) := by
      intro z₁ hz₁ z₂ hz₂ hEq
      obtain ⟨hy_eq, q, hq⟩ :=
        (hStripEq (z₁ 0, z₁ 2) hz₁.2.1 hz₁.2.2.1 (z₂ 0, z₂ 2) hz₂.2.1 hz₂.2.2.1).mp hEq
      dsimp only at hy_eq hq
      have h1_lo := hz₁.2.2.2.1; have h1_hi := hz₁.2.2.2.2
      have h2_lo := hz₂.2.2.2.1; have h2_hi := hz₂.2.2.2.2
      rw [← hy_eq] at h2_lo h2_hi
      have hq_lo : (-1 : ℝ) ≤ (q : ℝ) := by linarith
      have hq_hi : (q : ℝ) ≤ 1 := by linarith
      have hq_ilo : (-1 : ℤ) ≤ q := by exact_mod_cast hq_lo
      have hq_ihi : q ≤ 1 := by exact_mod_cast hq_hi
      have hq_cases : q = 0 ∨ q = -1 ∨ q = 1 := by omega
      rcases hq_cases with rfl | rfl | rfl
      · left
        apply hExtR3
        · push_cast at hq; linarith
        · exact hz₁.1.trans hz₂.1.symm
        · exact hy_eq
      · right; left
        refine ⟨?_, ?_⟩
        · apply hExtR3
          · simp [lift02, paraLeftPt, BraidClosure.mkR3]; push_cast at hq; linarith
          · simpa [lift02, paraLeftPt, BraidClosure.mkR3] using hz₁.1
          · simp [lift02, paraLeftPt, BraidClosure.mkR3]
        · apply hExtR3
          · simp [lift02, paraLeftPt, BraidClosure.mkR3]; push_cast at hq; linarith
          · simpa [lift02, paraLeftPt, BraidClosure.mkR3] using hz₂.1
          · simpa [lift02, paraLeftPt, BraidClosure.mkR3] using hy_eq.symm
      · right; right
        refine ⟨?_, ?_⟩
        · apply hExtR3
          · simp [lift02, paraLeftPt, BraidClosure.mkR3]; push_cast at hq; linarith
          · simpa [lift02, paraLeftPt, BraidClosure.mkR3] using hz₁.1
          · simp [lift02, paraLeftPt, BraidClosure.mkR3]
        · apply hExtR3
          · simp [lift02, paraLeftPt, BraidClosure.mkR3]; push_cast at hq; linarith
          · simpa [lift02, paraLeftPt, BraidClosure.mkR3] using hz₂.1
          · simpa [lift02, paraLeftPt, BraidClosure.mkR3] using hy_eq.symm
    have hBounds_ys : ∀ k : Fin ys.length, 0 ≤ ys[k.val]'k.isLt ∧ ys[k.val]'k.isLt ≤ 1 := by
      intro k
      have h0 : 0 < ys.length := by omega
      have hL : ys.length - 1 < ys.length := by omega
      constructor
      · rw [← hys_first h0]
        rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
        · have heq : (⟨0, h0⟩ : Fin ys.length) = k := Fin.ext hk0.symm
          exact le_of_eq (congr_arg (fun i : Fin ys.length => ys[i.val]'i.isLt) heq)
        · exact le_of_lt (hMono_ys (a := ⟨0, h0⟩) (b := k) hkpos)
      · rw [← hys_last hL]
        rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt k.isLt) with hklt | hkeq
        · exact le_of_lt (hMono_ys (a := k) (b := ⟨ys.length - 1, hL⟩) hklt)
        · have heq : k = ⟨ys.length - 1, hL⟩ := Fin.ext hkeq
          exact le_of_eq (congr_arg (fun i : Fin ys.length => ys[i.val]'i.isLt) heq)
    let pL_at : ℝ → R3 := fun y => lift02 (paraLeftPt x_in0 x_out0 y)
    let pR_at : ℝ → R3 := fun y => lift02 (paraLeftPt x_in0 x_out0 y + (4, 0))
    have hμ_LR : ∀ k : Fin ys.length, μ (pL_at (ys[k.val]'k.isLt)) = μ (pR_at (ys[k.val]'k.isLt)) := by
      intro k
      obtain ⟨hy0, hy1⟩ := hBounds_ys k
      let yk := ys[k.val]'k.isLt
      have h1 : (pL_at yk 0, pL_at yk 2) = ((1 - yk) * x_in0 + yk * x_out0, yk) := by
        simp [pL_at, lift02, paraLeftPt, BraidClosure.mkR3]
      have h2 : (pR_at yk 0, pR_at yk 2) = ((1 - yk) * x_in0 + yk * x_out0 + 4, yk) := by
        simp [pR_at, lift02, paraLeftPt, BraidClosure.mkR3]
      dsimp only [μ]
      rw [h1, h2]
      exact (hStripEq _ hy0 hy1 _ hy0 hy1).mpr ⟨rfl, -1, by push_cast; ring⟩
    have hArrow_mem_tri : ∀ (p : R3) (e : R3 × R3),
        e ∈ annLinkArrows K_sync p →
        ∃ d ∈ K_sync,
          p ∈ ({d.1, d.2.1, d.2.2} : Set R3) ∧
          e.1 ∈ ({d.1, d.2.1, d.2.2} : Set R3) ∧
          e.2 ∈ ({d.1, d.2.1, d.2.2} : Set R3) := by
      intro p e he
      dsimp only [annLinkArrows] at he
      rcases List.mem_filterMap.mp he with ⟨d, hd, h_opt⟩
      simp only [decide_eq_true_eq] at h_opt
      split_ifs at h_opt with h1 h2 h3
      · cases h_opt; subst h1; exact ⟨d, hd, by simp, by simp, by simp⟩
      · cases h_opt; subst h2; exact ⟨d, hd, by simp, by simp, by simp⟩
      · cases h_opt; subst h3; exact ⟨d, hd, by simp, by simp, by simp⟩
    have hFan_nbr : ∀ (p : R3) (us : List R3),
        ((3 ≤ us.length ∧
            (annLinkArrows K_sync p).Perm ((List.finRange us.length).map fun i =>
              (us[i.val]'i.isLt,
               us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))) ∨
         (2 ≤ us.length ∧
            (annLinkArrows K_sync p).Perm ((List.finRange (us.length - 1)).map fun i =>
              (us[i.val]'(by omega), us[i.val + 1]'(by omega))))) →
        ∀ u ∈ us, ∃ d ∈ K_sync,
          p ∈ ({d.1, d.2.1, d.2.2} : Set R3) ∧ u ∈ ({d.1, d.2.1, d.2.2} : Set R3) := by
      intro p us hFan u hu
      rcases List.mem_iff_getElem.mp hu with ⟨i, hi, rfl⟩
      rcases hFan with ⟨h3, hPerm⟩ | ⟨h2, hPerm⟩
      · have he_rhs : (us[i]'hi, us[(i + 1) % us.length]'(Nat.mod_lt _ (by omega))) ∈
            (List.finRange us.length).map fun j =>
              (us[j.val]'j.isLt, us[(j.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt))) :=
          List.mem_map.mpr ⟨⟨i, hi⟩, List.mem_finRange _, rfl⟩
        obtain ⟨d, hd, hp_d, hu_d, _⟩ := hArrow_mem_tri p _ (hPerm.mem_iff.mpr he_rhs)
        exact ⟨d, hd, hp_d, hu_d⟩
      · rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hi) with hilt | hieq
        · have he_rhs : (us[i]'hi, us[i + 1]'(by omega)) ∈
              (List.finRange (us.length - 1)).map fun j =>
                (us[j.val]'(by omega), us[j.val + 1]'(by omega)) :=
            List.mem_map.mpr ⟨⟨i, hilt⟩, List.mem_finRange _, rfl⟩
          obtain ⟨d, hd, hp_d, hu_d, _⟩ := hArrow_mem_tri p _ (hPerm.mem_iff.mpr he_rhs)
          exact ⟨d, hd, hp_d, hu_d⟩
        · have hi_pos : 1 ≤ i := by omega
          have he_rhs : (us[i - 1]'(by omega), us[i]'hi) ∈
              (List.finRange (us.length - 1)).map fun j =>
                (us[j.val]'(by omega), us[j.val + 1]'(by omega)) := by
            refine List.mem_map.mpr ⟨⟨i - 1, by omega⟩, List.mem_finRange _, ?_⟩
            simp only [show i - 1 + 1 = i by omega]
          obtain ⟨d, hd, hp_d, _, hu_d⟩ := hArrow_mem_tri p _ (hPerm.mem_iff.mpr he_rhs)
          exact ⟨d, hd, hp_d, hu_d⟩
    have hInj_1ring : ∀ p ∈ annSurfVerts K_sync, ∀ us : List R3,
        (∀ u ∈ us, ∃ d ∈ K_sync,
          p ∈ ({d.1, d.2.1, d.2.2} : Set R3) ∧ u ∈ ({d.1, d.2.1, d.2.2} : Set R3)) →
        ∀ w₁ ∈ p :: us, ∀ w₂ ∈ p :: us, μ w₁ = μ w₂ → w₁ = w₂ := by
      intro p hp us hNbr w₁ hw₁ w₂ hw₂ hEq
      have hClose : ∀ w ∈ p :: us, w ∈ slantedPara3 x_in0 x_out0 ∧ |w 0 - p 0| ≤ 1 / 2 := by
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hw_us
        · exact ⟨hVert_para w hp, by simp⟩
        · obtain ⟨d, hd, hp_d, hw_d⟩ := hNbr w hw_us
          have hp_t : p ∈ annTriSet d := subset_convexHull ℝ _ hp_d
          have hw_t : w ∈ annTriSet d := subset_convexHull ℝ _ hw_d
          exact ⟨by rw [← hCarrier_sync]; exact ⟨d, hd, hw_t⟩, hWidth_sync d hd w hw_t p hp_t⟩
      obtain ⟨hw₁_p, hw₁_d⟩ := hClose w₁ hw₁
      obtain ⟨hw₂_p, hw₂_d⟩ := hClose w₂ hw₂
      obtain ⟨hy_eq, q, hq⟩ :=
        (hStripEq (w₁ 0, w₁ 2) hw₁_p.2.1 hw₁_p.2.2.1 (w₂ 0, w₂ 2) hw₂_p.2.1 hw₂_p.2.2.1).mp hEq
      dsimp only at hy_eq hq
      have hd1 := abs_le.mp hw₁_d
      have hd2 := abs_le.mp hw₂_d
      have hq_lo : (-1 : ℝ) < (q : ℝ) := by linarith
      have hq_hi : (q : ℝ) < 1 := by linarith
      have hilo : (-1 : ℤ) < q := by exact_mod_cast hq_lo
      have hihi : q < 1 := by exact_mod_cast hq_hi
      have hq0 : q = 0 := by omega
      rw [hq0] at hq
      apply hExtR3
      · push_cast at hq; linarith
      · exact hw₁_p.1.trans hw₂_p.1.symm
      · exact hy_eq
    have hDirEdge_iff_arrow : ∀ (p u : R3),
        ((p, u) ∈ annDirEdges K_sync ↔ u ∈ (annLinkArrows K_sync p).map Prod.fst) ∧
        ((u, p) ∈ annDirEdges K_sync ↔ u ∈ (annLinkArrows K_sync p).map Prod.snd) := by
      intro p u
      constructor
      · constructor
        · intro he
          dsimp only [annDirEdges] at he
          rcases List.mem_flatMap.mp he with ⟨d, hd, he_d⟩
          obtain ⟨hn12, hn23, hn13⟩ := hDistinct_sync d hd
          rw [List.mem_map]
          dsimp only [annLinkArrows]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he_d
          rcases he_d with heq | heq | heq
          · cases heq
            refine ⟨(d.2.1, d.2.2), List.mem_filterMap.mpr ⟨d, hd, ?_⟩, rfl⟩
            simp
          · cases heq
            refine ⟨(d.2.2, d.1), List.mem_filterMap.mpr ⟨d, hd, ?_⟩, rfl⟩
            simp [Ne.symm hn12]
          · cases heq
            refine ⟨(d.1, d.2.1), List.mem_filterMap.mpr ⟨d, hd, ?_⟩, rfl⟩
            simp [Ne.symm hn13, Ne.symm hn23]
        · intro hu_fst
          rcases List.mem_map.mp hu_fst with ⟨e, he, rfl⟩
          dsimp only [annLinkArrows] at he
          rcases List.mem_filterMap.mp he with ⟨d, hd, h_opt⟩
          simp only [decide_eq_true_eq] at h_opt
          dsimp only [annDirEdges]
          rw [List.mem_flatMap]
          split_ifs at h_opt with h1 h2 h3
          · cases h_opt; subst h1; exact ⟨d, hd, by simp⟩
          · cases h_opt; subst h2; exact ⟨d, hd, by simp⟩
          · cases h_opt; subst h3; exact ⟨d, hd, by simp⟩
      · constructor
        · intro he
          dsimp only [annDirEdges] at he
          rcases List.mem_flatMap.mp he with ⟨d, hd, he_d⟩
          obtain ⟨hn12, hn23, hn13⟩ := hDistinct_sync d hd
          rw [List.mem_map]
          dsimp only [annLinkArrows]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he_d
          rcases he_d with heq | heq | heq
          · cases heq
            refine ⟨(d.2.2, d.1), List.mem_filterMap.mpr ⟨d, hd, ?_⟩, rfl⟩
            simp [Ne.symm hn12]
          · cases heq
            refine ⟨(d.1, d.2.1), List.mem_filterMap.mpr ⟨d, hd, ?_⟩, rfl⟩
            simp [Ne.symm hn13, Ne.symm hn23]
          · cases heq
            refine ⟨(d.2.1, d.2.2), List.mem_filterMap.mpr ⟨d, hd, ?_⟩, rfl⟩
            simp
        · intro hu_snd
          rcases List.mem_map.mp hu_snd with ⟨e, he, rfl⟩
          dsimp only [annLinkArrows] at he
          rcases List.mem_filterMap.mp he with ⟨d, hd, h_opt⟩
          simp only [decide_eq_true_eq] at h_opt
          dsimp only [annDirEdges]
          rw [List.mem_flatMap]
          split_ifs at h_opt with h1 h2 h3
          · cases h_opt; subst h1; exact ⟨d, hd, by simp⟩
          · cases h_opt; subst h2; exact ⟨d, hd, by simp⟩
          · cases h_opt; subst h3; exact ⟨d, hd, by simp⟩
    have hCyc_no_bdry : ∀ (p : R3) (us : List R3),
        3 ≤ us.length →
        (annLinkArrows K_sync p).Perm ((List.finRange us.length).map fun i =>
          (us[i.val]'i.isLt,
           us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) →
        ∀ u : R3, (p, u) ∉ annBdryEdges K_sync ∧ (u, p) ∉ annBdryEdges K_sync := by
      intro p us h3 hPerm u
      cases us with
      | nil => simp at h3
      | cons u₀ rest =>
        rw [hAdj_eq_cyc u₀ rest] at hPerm
        have hFst : ((annLinkArrows K_sync p).map Prod.fst).Perm (((u₀ :: rest) ++ [u₀]).dropLast) := by
          rw [← hAdj_fst]; exact hPerm.map Prod.fst
        have hSnd : ((annLinkArrows K_sync p).map Prod.snd).Perm (((u₀ :: rest) ++ [u₀]).tail) := by
          rw [← hAdj_snd]; exact hPerm.map Prod.snd
        have hdl : ((u₀ :: rest) ++ [u₀]).dropLast = u₀ :: rest := List.dropLast_concat
        have htl : ((u₀ :: rest) ++ [u₀]).tail = rest ++ [u₀] := rfl
        have hMem_fst : ∀ x : R3, x ∈ (annLinkArrows K_sync p).map Prod.fst ↔ x ∈ u₀ :: rest := by
          intro x; rw [hFst.mem_iff, hdl]
        have hMem_snd : ∀ x : R3, x ∈ (annLinkArrows K_sync p).map Prod.snd ↔ x ∈ u₀ :: rest := by
          intro x; rw [hSnd.mem_iff, htl]; simp [or_comm]
        constructor
        · intro hb
          obtain ⟨hd1, hd2⟩ := List.mem_filter.mp hb
          simp only [decide_eq_true_eq] at hd2
          have hm := (hMem_fst u).mp ((hDirEdge_iff_arrow p u).1.mp hd1)
          exact hd2 ((hDirEdge_iff_arrow p u).2.mpr ((hMem_snd u).mpr hm))
        · intro hb
          obtain ⟨hd1, hd2⟩ := List.mem_filter.mp hb
          simp only [decide_eq_true_eq] at hd2
          have hm := (hMem_snd u).mp ((hDirEdge_iff_arrow p u).2.mp hd1)
          exact hd2 ((hDirEdge_iff_arrow p u).1.mpr ((hMem_fst u).mpr hm))
    have hLin_bdry_ends : ∀ (p : R3) (us : List R3),
        us.Nodup → 2 ≤ us.length →
        (annLinkArrows K_sync p).Perm ((List.finRange (us.length - 1)).map fun i =>
          (us[i.val]'(by omega), us[i.val + 1]'(by omega))) →
        (∀ u : R3, (p, u) ∈ annBdryEdges K_sync → ∀ h0 : 0 < us.length, u = us[0]'h0) ∧
        (∀ u : R3, (u, p) ∈ annBdryEdges K_sync → ∀ hL : us.length - 1 < us.length, u = us[us.length - 1]'hL) := by
      intro p us hNodup h2 hPerm
      rw [hAdj_eq_lin us] at hPerm
      have hFst : ((annLinkArrows K_sync p).map Prod.fst).Perm us.dropLast := by
        rw [← hAdj_fst]; exact hPerm.map Prod.fst
      have hSnd : ((annLinkArrows K_sync p).map Prod.snd).Perm us.tail := by
        rw [← hAdj_snd]; exact hPerm.map Prod.snd
      constructor
      · intro u hb h0
        obtain ⟨hd1, hd2⟩ := List.mem_filter.mp hb
        simp only [decide_eq_true_eq] at hd2
        have hu_dl : u ∈ us.dropLast := hFst.mem_iff.mp ((hDirEdge_iff_arrow p u).1.mp hd1)
        have hu_ntl : u ∉ us.tail := fun h => hd2 ((hDirEdge_iff_arrow p u).2.mpr (hSnd.mem_iff.mpr h))
        cases us with
        | nil => simp at h2
        | cons u₀ rest =>
          have hu_mem : u ∈ u₀ :: rest := (List.dropLast_sublist _).subset hu_dl
          rcases List.mem_cons.mp hu_mem with rfl | hrest
          · rfl
          · exfalso; exact hu_ntl hrest
      · intro u hb hL
        obtain ⟨hd1, hd2⟩ := List.mem_filter.mp hb
        simp only [decide_eq_true_eq] at hd2
        have hu_tl : u ∈ us.tail := hSnd.mem_iff.mp ((hDirEdge_iff_arrow p u).2.mp hd1)
        have hu_ndl : u ∉ us.dropLast := fun h => hd2 ((hDirEdge_iff_arrow p u).1.mpr (hFst.mem_iff.mpr h))
        have hne : us ≠ [] := by intro h; simp [h] at h2
        have hu_mem : u ∈ us := (List.tail_sublist us).subset hu_tl
        rw [← List.dropLast_append_getLast hne] at hu_mem
        rcases List.mem_append.mp hu_mem with hdl | hlast
        · exfalso; exact hu_ndl hdl
        · rw [List.mem_singleton.mp hlast, List.getLast_eq_getElem]
    let emitOpt : R3 → AnnTri3 → Option (R3 × R3) := fun v t =>
      if @decide (v = t.1) (Classical.propDecidable _) then some (t.2.1, t.2.2)
      else if @decide (v = t.2.1) (Classical.propDecidable _) then some (t.2.2, t.1)
      else if @decide (v = t.2.2) (Classical.propDecidable _) then some (t.1, t.2.1)
      else none
    have hLink_eq_filterMap : ∀ (L : List AnnTri3) (v : R3),
        annLinkArrows L v = L.filterMap (emitOpt v) := fun _ _ => rfl
    have hMap_rev_filterMap : ∀ (L : List AnnTri3) (p : R3),
        (annLinkArrows L p).map revμ = L.filterMap (fun d => (emitOpt p d).map revμ) := by
      intro L p
      rw [hLink_eq_filterMap]
      induction L with
      | nil => rfl
      | cons d ds ih =>
        cases h_opt : emitOpt p d with
        | none => simp [h_opt, ih]
        | some e => simp [h_opt, ih]
    have hEmit_fold_single : ∀ (v p : R3) (d : AnnTri3),
        d ∈ K_sync →
        (∀ x ∈ ({d.1, d.2.1, d.2.2} : Set R3), v = μ x ↔ p = x) →
        emitOpt v (foldTri d) = (emitOpt p d).map revμ := by
      intro v p d hd hiff
      obtain ⟨hf1, hf2, hf3⟩ := hDistinct_fold d hd
      obtain ⟨hs1, hs2, hs3⟩ := hDistinct_sync d hd
      have hi1 := hiff d.1 (by simp)
      have hi2 := hiff d.2.1 (by simp)
      have hi3 := hiff d.2.2 (by simp)
      dsimp only [emitOpt, foldTri, revμ]
      by_cases hp1 : p = d.1
      · have hv1 : v = μ d.1 := hi1.mpr hp1
        simp [hp1, hv1]
      · have hv1 : v ≠ μ d.1 := fun h => hp1 (hi1.mp h)
        by_cases hp2 : p = d.2.1
        · have hv3 : v = μ d.2.1 := hi2.mpr hp2
          simp [hp2, hv3, Ne.symm hf3, Ne.symm hf2, Ne.symm hs1]
        · have hv3 : v ≠ μ d.2.1 := fun h => hp2 (hi2.mp h)
          by_cases hp3 : p = d.2.2
          · have hv2 : v = μ d.2.2 := hi3.mpr hp3
            simp [hp3, hv2, Ne.symm hf1, Ne.symm hs3, Ne.symm hs2]
          · have hv2 : v ≠ μ d.2.2 := fun h => hp3 (hi3.mp h)
            simp [hp1, hp2, hp3, hv1, hv2, hv3]
    intro v hv_core
    have hv_pre : ∃ p ∈ annSurfVerts K_sync, v = μ p := by
      rcases (hMem_verts domTris_core v).mp hv_core with ⟨d', hd', hv_d'⟩
      rcases List.mem_map.mp hd' with ⟨d, hd, rfl⟩
      dsimp only [foldTri] at hv_d'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_d'
      rcases hv_d' with rfl | rfl | rfl
      · exact ⟨d.1, (hMem_verts K_sync d.1).mpr ⟨d, hd, by simp⟩, rfl⟩
      · exact ⟨d.2.2, (hMem_verts K_sync d.2.2).mpr ⟨d, hd, by simp⟩, rfl⟩
      · exact ⟨d.2.1, (hMem_verts K_sync d.2.1).mpr ⟨d, hd, by simp⟩, rfl⟩
    by_cases hCutV : ∃ k : Fin ys.length, v = μ (pL_at (ys[k.val]'k.isLt))
    · rcases hCutV with ⟨k, rfl⟩
      let y_k : ℝ := ys[k.val]'k.isLt
      let p_L : R3 := pL_at y_k
      let p_R : R3 := pR_at y_k
      let v_cut : R3 := μ p_L
      have hv_eq_R : v_cut = μ p_R := hμ_LR k
      have hLR_bdry :
          (∃ uL, (p_L, uL) ∈ annBdryEdges K_sync ∨ (uL, p_L) ∈ annBdryEdges K_sync) ∧
          (∃ uR, (p_R, uR) ∈ annBdryEdges K_sync ∨ (uR, p_R) ∈ annBdryEdges K_sync) := by
        by_cases hk1 : k.val + 1 < ys.length
        · obtain ⟨hbL, hbR⟩ := hCutBdryEdges k.val hk1
          exact ⟨⟨pL_at (ys[k.val + 1]'hk1), Or.inr hbL⟩,
                 ⟨pR_at (ys[k.val + 1]'hk1), Or.inl hbR⟩⟩
        · have hk_pos : 1 ≤ k.val := by have := k.isLt; omega
          have hkm1 : (k.val - 1) + 1 < ys.length := by have := k.isLt; omega
          obtain ⟨hbL, hbR⟩ := hCutBdryEdges (k.val - 1) hkm1
          have hidx : k.val - 1 + 1 = k.val := by omega
          simp only [hidx] at hbL hbR
          exact ⟨⟨pL_at (ys[k.val - 1]'(Nat.lt_of_succ_lt hkm1)), Or.inl hbL⟩,
                 ⟨pR_at (ys[k.val - 1]'(Nat.lt_of_succ_lt hkm1)), Or.inr hbR⟩⟩
      have hEdge_end_in_verts : ∀ e ∈ annBdryEdges K_sync,
          e.1 ∈ annSurfVerts K_sync ∧ e.2 ∈ annSurfVerts K_sync := by
        intro e he
        have hd := (List.mem_filter.mp he).1
        dsimp only [annDirEdges] at hd
        rcases List.mem_flatMap.mp hd with ⟨t, ht, he_t⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he_t
        rcases he_t with rfl | rfl | rfl
        · exact ⟨(hMem_verts K_sync _).mpr ⟨t, ht, by simp⟩, (hMem_verts K_sync _).mpr ⟨t, ht, by simp⟩⟩
        · exact ⟨(hMem_verts K_sync _).mpr ⟨t, ht, by simp⟩, (hMem_verts K_sync _).mpr ⟨t, ht, by simp⟩⟩
        · exact ⟨(hMem_verts K_sync _).mpr ⟨t, ht, by simp⟩, (hMem_verts K_sync _).mpr ⟨t, ht, by simp⟩⟩
      have hpL_vert : p_L ∈ annSurfVerts K_sync := by
        rcases hLR_bdry.1 with ⟨uL, h | h⟩
        · exact (hEdge_end_in_verts _ h).1
        · exact (hEdge_end_in_verts _ h).2
      have hpR_vert : p_R ∈ annSurfVerts K_sync := by
        rcases hLR_bdry.2 with ⟨uR, h | h⟩
        · exact (hEdge_end_in_verts _ h).1
        · exact (hEdge_end_in_verts _ h).2
      have hpL_para : p_L ∈ slantedPara3 x_in0 x_out0 := hVert_para p_L hpL_vert
      have hpR_para : p_R ∈ slantedPara3 x_in0 x_out0 := hVert_para p_R hpR_vert
      have hPre_vcut : ∀ x ∈ slantedPara3 x_in0 x_out0, v_cut = μ x ↔ (p_L = x ∨ p_R = x) := by
        intro x hx
        constructor
        · intro hEq
          rcases hQuot_para p_L hpL_para x hx hEq with h1 | ⟨_, h2⟩ | ⟨h3, _⟩
          · exact Or.inl h1
          · right
            have hpL2 : p_L 2 = y_k := by simp [p_L, pL_at, lift02, paraLeftPt, BraidClosure.mkR3]
            rw [hpL2] at h2
            exact h2.symm
          · exfalso
            have h0_diff : p_L 0 = (lift02 (paraLeftPt x_in0 x_out0 (p_L 2) + (4, 0))) 0 :=
              congr_arg (fun z : R3 => z 0) h3
            simp [p_L, pL_at, lift02, paraLeftPt, BraidClosure.mkR3] at h0_diff
        · rintro (rfl | rfl)
          · rfl
          · exact hv_eq_R
      have hNoBoth : ∀ d ∈ K_sync,
          ¬ (p_L ∈ ({d.1, d.2.1, d.2.2} : Set R3) ∧ p_R ∈ ({d.1, d.2.1, d.2.2} : Set R3)) := by
        rintro d hd ⟨hL_d, hR_d⟩
        have hw := abs_le.mp (hWidth_sync d hd p_R (subset_convexHull ℝ _ hR_d) p_L (subset_convexHull ℝ _ hL_d))
        have hdiff4 : p_R 0 - p_L 0 = 4 := by
          simp [p_L, p_R, pL_at, pR_at, lift02, paraLeftPt, BraidClosure.mkR3]
        linarith
      have hDisj_emit : ∀ d ∈ K_sync,
          (emitOpt p_L d).map revμ = none ∨ (emitOpt p_R d).map revμ = none := by
        intro d hd
        by_cases hL_d : p_L ∈ ({d.1, d.2.1, d.2.2} : Set R3)
        · right
          have hR_nd : p_R ∉ ({d.1, d.2.1, d.2.2} : Set R3) := fun h => hNoBoth d hd ⟨hL_d, h⟩
          have hn1 : p_R ≠ d.1 := fun h => hR_nd (by simp [h])
          have hn2 : p_R ≠ d.2.1 := fun h => hR_nd (by simp [h])
          have hn3 : p_R ≠ d.2.2 := fun h => hR_nd (by simp [h])
          simp [emitOpt, hn1, hn2, hn3]
        · left
          have hn1 : p_L ≠ d.1 := fun h => hL_d (by simp [h])
          have hn2 : p_L ≠ d.2.1 := fun h => hL_d (by simp [h])
          have hn3 : p_L ≠ d.2.2 := fun h => hL_d (by simp [h])
          simp [emitOpt, hn1, hn2, hn3]
      have hEmit_or : ∀ d ∈ K_sync,
          emitOpt v_cut (foldTri d) = ((emitOpt p_L d).map revμ).or ((emitOpt p_R d).map revμ) := by
        intro d hd
        by_cases hL_d : p_L ∈ ({d.1, d.2.1, d.2.2} : Set R3)
        · have hR_nd : p_R ∉ ({d.1, d.2.1, d.2.2} : Set R3) := fun h => hNoBoth d hd ⟨hL_d, h⟩
          have hR_none : (emitOpt p_R d).map revμ = none := by
            have hn1 : p_R ≠ d.1 := fun h => hR_nd (by simp [h])
            have hn2 : p_R ≠ d.2.1 := fun h => hR_nd (by simp [h])
            have hn3 : p_R ≠ d.2.2 := fun h => hR_nd (by simp [h])
            simp [emitOpt, hn1, hn2, hn3]
          rw [hR_none, Option.or_none]
          refine hEmit_fold_single v_cut p_L d hd ?_
          intro x hx
          have hx_p : x ∈ slantedPara3 x_in0 x_out0 := by
            rw [← hCarrier_sync]; exact ⟨d, hd, subset_convexHull ℝ _ hx⟩
          rw [hPre_vcut x hx_p]
          exact ⟨fun h => h.resolve_right (fun hr => hR_nd (hr ▸ hx)), Or.inl⟩
        · have hL_none : (emitOpt p_L d).map revμ = none := by
            have hn1 : p_L ≠ d.1 := fun h => hL_d (by simp [h])
            have hn2 : p_L ≠ d.2.1 := fun h => hL_d (by simp [h])
            have hn3 : p_L ≠ d.2.2 := fun h => hL_d (by simp [h])
            simp [emitOpt, hn1, hn2, hn3]
          rw [hL_none, Option.none_or]
          refine hEmit_fold_single v_cut p_R d hd ?_
          intro x hx
          have hx_p : x ∈ slantedPara3 x_in0 x_out0 := by
            rw [← hCarrier_sync]; exact ⟨d, hd, subset_convexHull ℝ _ hx⟩
          rw [hPre_vcut x hx_p]
          exact ⟨fun h => h.resolve_left (fun hl => hL_d (hl ▸ hx)), Or.inr⟩
      have hArrows_split_perm :
          (annLinkArrows domTris_core v_cut).Perm
            (((annLinkArrows K_sync p_L).map revμ) ++ ((annLinkArrows K_sync p_R).map revμ)) := by
        have heq_fm : annLinkArrows domTris_core v_cut =
            K_sync.filterMap (fun d => ((emitOpt p_L d).map revμ).or ((emitOpt p_R d).map revμ)) := by
          rw [hLink_eq_filterMap, List.filterMap_map]
          exact List.filterMap_congr (fun d hd => hEmit_or d hd)
        rw [heq_fm, hMap_rev_filterMap K_sync p_L, hMap_rev_filterMap K_sync p_R]
        exact hFilterMap_or K_sync _ _ hDisj_emit
      obtain ⟨us_L, hNod_L, hpL_not, hFan_L⟩ := hOri_sync.2.2.2.2 p_L hpL_vert
      obtain ⟨us_R, hNod_R, hpR_not, hFan_R⟩ := hOri_sync.2.2.2.2 p_R hpR_vert
      have hNbr_L := hFan_nbr p_L us_L hFan_L
      have hNbr_R := hFan_nbr p_R us_R hFan_R
      have hInj_L := hInj_1ring p_L hpL_vert us_L hNbr_L
      have hInj_R := hInj_1ring p_R hpR_vert us_R hNbr_R
      have hLin_L : 2 ≤ us_L.length ∧
          (annLinkArrows K_sync p_L).Perm ((List.finRange (us_L.length - 1)).map fun i =>
            (us_L[i.val]'(by omega), us_L[i.val + 1]'(by omega))) := by
        rcases hFan_L with ⟨h3, hP⟩ | hLin
        · exfalso
          rcases hLR_bdry.1 with ⟨uL, hb | hb⟩
          · exact (hCyc_no_bdry p_L us_L h3 hP uL).1 hb
          · exact (hCyc_no_bdry p_L us_L h3 hP uL).2 hb
        · exact hLin
      have hLin_R : 2 ≤ us_R.length ∧
          (annLinkArrows K_sync p_R).Perm ((List.finRange (us_R.length - 1)).map fun i =>
            (us_R[i.val]'(by omega), us_R[i.val + 1]'(by omega))) := by
        rcases hFan_R with ⟨h3, hP⟩ | hLin
        · exfalso
          rcases hLR_bdry.2 with ⟨uR, hb | hb⟩
          · exact (hCyc_no_bdry p_R us_R h3 hP uR).1 hb
          · exact (hCyc_no_bdry p_R us_R h3 hP uR).2 hb
        · exact hLin
      have h2L : 2 ≤ us_L.length := hLin_L.1
      have h2R : 2 ≤ us_R.length := hLin_R.1
      obtain ⟨hEndL_0, hEndL_last⟩ := hLin_bdry_ends p_L us_L hNod_L h2L hLin_L.2
      obtain ⟨hEndR_0, hEndR_last⟩ := hLin_bdry_ends p_R us_R hNod_R h2R hLin_R.2
      have hPerm_rev_L : ((annLinkArrows K_sync p_L).map revμ).Perm (adjPairs ((us_L.reverse).map μ)) := by
        have hp := hLin_L.2; rw [hAdj_eq_lin] at hp
        exact (hp.map revμ).trans (hAdj_rev_perm us_L)
      have hPerm_rev_R : ((annLinkArrows K_sync p_R).map revμ).Perm (adjPairs ((us_R.reverse).map μ)) := by
        have hp := hLin_R.2; rw [hAdj_eq_lin] at hp
        exact (hp.map revμ).trans (hAdj_rev_perm us_R)
      have hCross_coll : ∀ x ∈ us_L, ∀ y ∈ us_R, μ x = μ y →
          ∃ j : Fin ys.length, (j.val + 1 = k.val ∨ j.val = k.val + 1) ∧
            x = pL_at (ys[j.val]'j.isLt) ∧ y = pR_at (ys[j.val]'j.isLt) := by
        intro x hx y hy hEq
        obtain ⟨dL, hdL, hpL_dL, hx_dL⟩ := hNbr_L x hx
        obtain ⟨dR, hdR, hpR_dR, hy_dR⟩ := hNbr_R y hy
        have hx_t : x ∈ annTriSet dL := subset_convexHull ℝ _ hx_dL
        have hpL_t : p_L ∈ annTriSet dL := subset_convexHull ℝ _ hpL_dL
        have hy_t : y ∈ annTriSet dR := subset_convexHull ℝ _ hy_dR
        have hpR_t : p_R ∈ annTriSet dR := subset_convexHull ℝ _ hpR_dR
        have hx_p : x ∈ slantedPara3 x_in0 x_out0 := by rw [← hCarrier_sync]; exact ⟨dL, hdL, hx_t⟩
        have hy_p : y ∈ slantedPara3 x_in0 x_out0 := by rw [← hCarrier_sync]; exact ⟨dR, hdR, hy_t⟩
        have hwL := abs_le.mp (hWidth_sync dL hdL x hx_t p_L hpL_t)
        have hwR := abs_le.mp (hWidth_sync dR hdR y hy_t p_R hpR_t)
        have hpRL_diff : p_R 0 - p_L 0 = 4 := by
          simp [p_L, p_R, pL_at, pR_at, lift02, paraLeftPt, BraidClosure.mkR3]
        have hyx_ge3 : 3 ≤ y 0 - x 0 := by linarith
        obtain ⟨hx_cut, hy_cut⟩ : x = pL_at (x 2) ∧ y = pR_at (x 2) := by
          rcases hQuot_para x hx_p y hy_p hEq with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exfalso; linarith
          · exact ⟨h1, h2⟩
          · exfalso
            have hdiff : x 0 - y 0 = 4 := by
              conv_lhs => rw [h1, h2]
              simp [lift02, paraLeftPt, BraidClosure.mkR3]
            linarith
        have hx_vert : x ∈ annSurfVerts K_sync := by
          refine (hMem_verts K_sync x).mpr ⟨dL, hdL, ?_⟩
          rcases hx_dL with rfl | rfl | rfl <;> simp
        rcases List.mem_iff_getElem.mp (hVerts_ys x hx_vert) with ⟨j_val, hj_lt, hx2_eq⟩
        let j : Fin ys.length := ⟨j_val, hj_lt⟩
        have hj_ne_k : j_val ≠ k.val := by
          intro hjk
          have hy_eq_k : ys[j_val]'hj_lt = y_k := by
            have hfin : j = k := Fin.ext hjk
            exact congr_arg (fun i : Fin ys.length => ys[i.val]'i.isLt) hfin
          have hx_eq_pL : x = p_L := by
            calc x = pL_at (x 2) := hx_cut
              _ = pL_at (ys[j_val]'hj_lt) := by rw [hx2_eq]
              _ = p_L := by rw [hy_eq_k]
          exact hpL_not (hx_eq_pL ▸ hx)
        have hj_adj : j_val + 1 = k.val ∨ j_val = k.val + 1 := by
          by_contra hnot_adj
          have hcases : j_val + 1 < k.val ∨ k.val + 1 < j_val := by omega
          have hpL_2 : p_L 2 = y_k := by simp [p_L, pL_at, lift02, paraLeftPt, BraidClosure.mkR3]
          rcases hcases with hlt | hgt
          · have hkm1_lt : k.val - 1 < ys.length := by have := k.isLt; omega
            have h1 : ys[j_val]'hj_lt < ys[k.val - 1]'hkm1_lt :=
              hMono_ys (a := j) (b := ⟨k.val - 1, hkm1_lt⟩) (show j_val < k.val - 1 by omega)
            have h2 : ys[k.val - 1]'hkm1_lt < y_k :=
              hMono_ys (a := ⟨k.val - 1, hkm1_lt⟩) (b := k) (show k.val - 1 < k.val by omega)
            rcases hHorizSign dL hdL (ys[k.val - 1]'hkm1_lt) (List.getElem_mem hkm1_lt) with hle | hge
            · linarith [hle p_L hpL_t]
            · linarith [hge x hx_t]
          · have hk1_lt : k.val + 1 < ys.length := by omega
            have h1 : y_k < ys[k.val + 1]'hk1_lt :=
              hMono_ys (a := k) (b := ⟨k.val + 1, hk1_lt⟩) (show k.val < k.val + 1 by omega)
            have h2 : ys[k.val + 1]'hk1_lt < ys[j_val]'hj_lt :=
              hMono_ys (a := ⟨k.val + 1, hk1_lt⟩) (b := j) hgt
            rcases hHorizSign dL hdL (ys[k.val + 1]'hk1_lt) (List.getElem_mem hk1_lt) with hle | hge
            · linarith [hle x hx_t]
            · linarith [hge p_L hpL_t]
        exact ⟨j, hj_adj, hx2_eq ▸ hx_cut, hx2_eq ▸ hy_cut⟩
      have hHead_not_rev_dl : ∀ (us : List R3) (h0 : 0 < us.length),
          us.Nodup → us[0]'h0 ∉ us.reverse.dropLast ∧
          ∀ hne : us.reverse ≠ [], us.reverse.getLast hne = us[0]'h0 := by
        intro us h0 hNod
        cases us with
        | nil => simp at h0
        | cons u₀ rest =>
          have hlast : ∀ hne : (u₀ :: rest).reverse ≠ [], (u₀ :: rest).reverse.getLast hne = u₀ := by
            intro hne
            simp [List.reverse_cons]
          refine ⟨?_, hlast⟩
          have hne : (u₀ :: rest).reverse ≠ [] := by simp
          have hnod_rev : (u₀ :: rest).reverse.Nodup := List.nodup_reverse.mpr hNod
          rw [← List.dropLast_append_getLast hne] at hnod_rev
          change u₀ ∉ (u₀ :: rest).reverse.dropLast
          intro hmem
          exact (List.nodup_append.mp hnod_rev).2.2 _ hmem _ (List.mem_singleton_self _) (hlast hne).symm
      have hLast_eq_rev_head : ∀ (us : List R3) (h2 : 2 ≤ us.length),
          ∃ rest_r : List R3, (us.reverse).map μ =
            μ (us[us.length - 1]'(by omega)) :: rest_r := by
        intro us h2
        have hne_r : us.reverse ≠ [] := by
          intro h; have := congr_arg List.length h; simp only [List.length_reverse, List.length_nil] at this; omega
        cases h_ur : us.reverse with
        | nil => exact absurd h_ur hne_r
        | cons r₀ r_tail =>
          refine ⟨r_tail.map μ, ?_⟩
          simp only [List.map_cons]
          have hr0 : r₀ = us[us.length - 1]'(by omega) := by
            have hget : us.reverse[0]'(by simp [h_ur]) = r₀ := by simp [h_ur]
            rw [List.getElem_reverse] at hget
            simpa using hget.symm
          rw [hr0]
      rcases Nat.eq_zero_or_pos k.val with hk_zero | hk_pos
      · have hk1 : 1 < ys.length := by omega
        have hbdry0 := hCutBdryEdges 0 (by simpa using hk1)
        have hyk_eq : y_k = ys[0]'(by omega) := by simp [y_k, hk_zero]
        have hpL_end : us_L[us_L.length - 1]'(by omega) = pL_at (ys[1]'hk1) :=
          (hEndL_last _ (by simpa [p_L, hyk_eq] using hbdry0.1) (by omega)).symm
        have hpR_start : us_R[0]'(by omega) = pR_at (ys[1]'hk1) :=
          (hEndR_0 _ (by simpa [p_R, hyk_eq] using hbdry0.2) (by omega)).symm
        let X : List R3 := (us_R.reverse.dropLast).map μ
        let Y : List R3 := (us_L.reverse).map μ
        let us_fold : List R3 := X ++ Y
        have hw1_eq : μ (pR_at (ys[1]'hk1)) = μ (pL_at (ys[1]'hk1)) := (hμ_LR ⟨1, hk1⟩).symm
        obtain ⟨Y_tail, hY_cons⟩ := hLast_eq_rev_head us_L h2L
        rw [hpL_end] at hY_cons
        have hR_split : (us_R.reverse).map μ = X ++ [μ (pL_at (ys[1]'hk1))] := by
          have hne_r : us_R.reverse ≠ [] := by
            intro h; have := congr_arg List.length h; simp only [List.length_reverse, List.length_nil] at this; omega
          conv_lhs => rw [← List.dropLast_append_getLast hne_r, List.map_append, List.map_singleton]
          rw [(hHead_not_rev_dl us_R (by omega) hNod_R).2 hne_r, hpR_start, hw1_eq]
        have hNod_X : X.Nodup :=
          ((List.dropLast_sublist _).nodup (List.nodup_reverse.mpr hNod_R)).map_on (by
            intro a ha b hb heq
            exact hInj_R a (List.mem_cons_of_mem _ (List.mem_reverse.mp ((List.dropLast_sublist _).subset ha)))
                         b (List.mem_cons_of_mem _ (List.mem_reverse.mp ((List.dropLast_sublist _).subset hb))) heq)
        have hNod_Y : Y.Nodup :=
          (List.nodup_reverse.mpr hNod_L).map_on (by
            intro a ha b hb heq
            exact hInj_L a (List.mem_cons_of_mem _ (List.mem_reverse.mp ha))
                         b (List.mem_cons_of_mem _ (List.mem_reverse.mp hb)) heq)
        have hNod_fold : us_fold.Nodup := by
          refine List.nodup_append.mpr ⟨hNod_X, hNod_Y, ?_⟩
          intro u huX _ huY rfl
          rcases List.mem_map.mp huX with ⟨y, hy_dl, rfl⟩
          rcases List.mem_map.mp huY with ⟨x, hx_rev, hμ_eq⟩
          have hy_R : y ∈ us_R := List.mem_reverse.mp ((List.dropLast_sublist _).subset hy_dl)
          have hx_L : x ∈ us_L := List.mem_reverse.mp hx_rev
          obtain ⟨j, hj_adj, _, hy_eq_j⟩ := hCross_coll x hx_L y hy_R hμ_eq
          have hj1 : j = ⟨1, hk1⟩ := Fin.ext (show j.val = 1 by omega)
          rw [hj1] at hy_eq_j
          have hy_start : y = us_R[0]'(by omega) := hy_eq_j.trans hpR_start.symm
          exact (hHead_not_rev_dl us_R (by omega) hNod_R).1 (hy_start ▸ hy_dl)
        have hv_not_fold : v_cut ∉ us_fold := by
          intro hmem
          rcases List.mem_append.mp hmem with hX | hY
          · rcases List.mem_map.mp hX with ⟨y, hy_dl, heq⟩
            have hy_R : y ∈ us_R := List.mem_reverse.mp ((List.dropLast_sublist _).subset hy_dl)
            rw [hv_eq_R] at heq
            have hy_eq : y = p_R := hInj_R y (List.mem_cons_of_mem _ hy_R) p_R List.mem_cons_self heq
            exact hpR_not (hy_eq ▸ hy_R)
          · rcases List.mem_map.mp hY with ⟨x, hx_rev, heq⟩
            have hx_L : x ∈ us_L := List.mem_reverse.mp hx_rev
            have hx_eq : x = p_L := hInj_L x (List.mem_cons_of_mem _ hx_L) p_L List.mem_cons_self heq
            exact hpL_not (hx_eq ▸ hx_L)
        have h2_fold : 2 ≤ us_fold.length := by
          have hlenY : Y.length = us_L.length := by simp [Y]
          have : us_L.length ≤ us_fold.length := by simp [us_fold, hlenY]
          omega
        refine ⟨us_fold, hNod_fold, hv_not_fold, Or.inr ⟨h2_fold, ?_⟩⟩
        rw [hAdj_eq_lin us_fold]
        have hAdj_fold : adjPairs us_fold =
            adjPairs ((us_R.reverse).map μ) ++ adjPairs ((us_L.reverse).map μ) := by
          dsimp only [us_fold, Y]
          conv_lhs => rw [hY_cons]
          rw [hAdj_splice X (μ (pL_at (ys[1]'hk1))) Y_tail, ← hR_split, ← hY_cons]
        rw [hAdj_fold]
        exact hArrows_split_perm.trans
          ((hPerm_append_comm _ _).trans (hPerm_rev_R.append hPerm_rev_L))
      · by_cases hk1 : k.val + 1 < ys.length
        · have hkm1 : k.val - 1 < ys.length := by omega
          have hkm1_succ : (k.val - 1) + 1 < ys.length := by omega
          have hbdry_prev := hCutBdryEdges (k.val - 1) hkm1_succ
          have hbdry_next := hCutBdryEdges k.val hk1
          have hidx : k.val - 1 + 1 = k.val := by omega
          simp only [hidx] at hbdry_prev
          have hpL_start : us_L[0]'(by omega) = pL_at (ys[k.val - 1]'hkm1) :=
            (hEndL_0 _ hbdry_prev.1 (by omega)).symm
          have hpL_end : us_L[us_L.length - 1]'(by omega) = pL_at (ys[k.val + 1]'hk1) :=
            (hEndL_last _ hbdry_next.1 (by omega)).symm
          have hpR_start : us_R[0]'(by omega) = pR_at (ys[k.val + 1]'hk1) :=
            (hEndR_0 _ hbdry_next.2 (by omega)).symm
          have hpR_end : us_R[us_R.length - 1]'(by omega) = pR_at (ys[k.val - 1]'hkm1) :=
            (hEndR_last _ hbdry_prev.2 (by omega)).symm
          have h3_L : 3 ≤ us_L.length := by
            by_contra hlt3
            have heq2 : us_L.length = 2 := by omega
            have h1_eq : us_L[1]'(by omega) = pL_at (ys[k.val + 1]'hk1) := by
              simpa [heq2] using hpL_end
            have harr_rhs : (us_L[0]'(by omega), us_L[1]'(by omega)) ∈
                (List.finRange (us_L.length - 1)).map fun i =>
                  (us_L[i.val]'(by omega), us_L[i.val + 1]'(by omega)) :=
              List.mem_map.mpr ⟨⟨0, by omega⟩, List.mem_finRange _, rfl⟩
            obtain ⟨d, hd, _, he1_d, he2_d⟩ := hArrow_mem_tri p_L _ (hLin_L.2.mem_iff.mpr harr_rhs)
            rw [hpL_start] at he1_d; rw [h1_eq] at he2_d
            have ht1 : pL_at (ys[k.val - 1]'hkm1) ∈ annTriSet d := subset_convexHull ℝ _ he1_d
            have ht2 : pL_at (ys[k.val + 1]'hk1) ∈ annTriSet d := subset_convexHull ℝ _ he2_d
            have hy_lo : (pL_at (ys[k.val - 1]'hkm1)) 2 < y_k := by
              simp [pL_at, lift02, paraLeftPt, BraidClosure.mkR3]
              exact hMono_ys (a := ⟨k.val - 1, hkm1⟩) (b := k) (show k.val - 1 < k.val by omega)
            have hy_hi : y_k < (pL_at (ys[k.val + 1]'hk1)) 2 := by
              simp [pL_at, lift02, paraLeftPt, BraidClosure.mkR3]
              exact hMono_ys (a := k) (b := ⟨k.val + 1, hk1⟩) (show k.val < k.val + 1 by omega)
            rcases hHorizSign d hd y_k (List.getElem_mem k.isLt) with hle | hge
            · linarith [hle _ ht2]
            · linarith [hge _ ht1]
          let A : List R3 := (us_L.reverse.dropLast).map μ
          let B : List R3 := (us_R.reverse.dropLast).map μ
          let us_fold : List R3 := A ++ B
          have hlen_A : 2 ≤ A.length := by simp [A]; omega
          have hlen_B : 1 ≤ B.length := by simp [B]; omega
          have h3_fold : 3 ≤ us_fold.length := by simp [us_fold]; omega
          let w_plus : R3 := μ (pL_at (ys[k.val + 1]'hk1))
          let w_minus : R3 := μ (pL_at (ys[k.val - 1]'hkm1))
          have hw_plus_R : μ (pR_at (ys[k.val + 1]'hk1)) = w_plus := (hμ_LR ⟨k.val + 1, hk1⟩).symm
          have hw_minus_R : μ (pR_at (ys[k.val - 1]'hkm1)) = w_minus := (hμ_LR ⟨k.val - 1, hkm1⟩).symm
          have hA_head : ∃ A_tail : List R3, A = w_plus :: A_tail := by
            cases hA_eq : A with
            | nil => exfalso; simp [hA_eq] at hlen_A
            | cons a₀ A_tail =>
              refine ⟨A_tail, ?_⟩
              have ha0 : a₀ = w_plus := by
                have hget : A[0]'(by simp [hA_eq]) = a₀ := by simp [hA_eq]
                dsimp only [A] at hget
                rw [List.getElem_map, List.getElem_dropLast, List.getElem_reverse] at hget
                have hidx_L : us_L.length - 1 - 0 = us_L.length - 1 := by omega
                simp only [hidx_L, hpL_end] at hget
                exact hget.symm
              rw [ha0]
          have hB_head : ∃ B_tail : List R3, B = w_minus :: B_tail := by
            cases hB_eq : B with
            | nil => exfalso; simp [hB_eq] at hlen_B
            | cons b₀ B_tail =>
              refine ⟨B_tail, ?_⟩
              have hb0 : b₀ = w_minus := by
                have hget : B[0]'(by simp [hB_eq]) = b₀ := by simp [hB_eq]
                dsimp only [B] at hget
                rw [List.getElem_map, List.getElem_dropLast, List.getElem_reverse] at hget
                have hidx_R : us_R.length - 1 - 0 = us_R.length - 1 := by omega
                simp only [hidx_R, hpR_end, hw_minus_R] at hget
                exact hget.symm
              rw [hb0]
          obtain ⟨A_tail, hA_cons⟩ := hA_head
          obtain ⟨B_tail, hB_cons⟩ := hB_head
          have hL_split : (us_L.reverse).map μ = A ++ [w_minus] := by
            have hne_l : us_L.reverse ≠ [] := by
              intro h; have := congr_arg List.length h; simp only [List.length_reverse, List.length_nil] at this; omega
            conv_lhs => rw [← List.dropLast_append_getLast hne_l, List.map_append, List.map_singleton]
            rw [(hHead_not_rev_dl us_L (by omega) hNod_L).2 hne_l, hpL_start]
          have hR_split : (us_R.reverse).map μ = B ++ [w_plus] := by
            have hne_r : us_R.reverse ≠ [] := by
              intro h; have := congr_arg List.length h; simp only [List.length_reverse, List.length_nil] at this; omega
            conv_lhs => rw [← List.dropLast_append_getLast hne_r, List.map_append, List.map_singleton]
            rw [(hHead_not_rev_dl us_R (by omega) hNod_R).2 hne_r, hpR_start, hw_plus_R]
          have hNod_A : A.Nodup :=
            ((List.dropLast_sublist _).nodup (List.nodup_reverse.mpr hNod_L)).map_on (by
              intro a ha b hb heq
              exact hInj_L a (List.mem_cons_of_mem _ (List.mem_reverse.mp ((List.dropLast_sublist _).subset ha)))
                           b (List.mem_cons_of_mem _ (List.mem_reverse.mp ((List.dropLast_sublist _).subset hb))) heq)
          have hNod_B : B.Nodup :=
            ((List.dropLast_sublist _).nodup (List.nodup_reverse.mpr hNod_R)).map_on (by
              intro a ha b hb heq
              exact hInj_R a (List.mem_cons_of_mem _ (List.mem_reverse.mp ((List.dropLast_sublist _).subset ha)))
                           b (List.mem_cons_of_mem _ (List.mem_reverse.mp ((List.dropLast_sublist _).subset hb))) heq)
          have hNod_fold : us_fold.Nodup := by
            refine List.nodup_append.mpr ⟨hNod_A, hNod_B, ?_⟩
            intro u huA _ huB rfl
            rcases List.mem_map.mp huA with ⟨x, hx_dl, rfl⟩
            rcases List.mem_map.mp huB with ⟨y, hy_dl, hμ_eq⟩
            have hx_L : x ∈ us_L := List.mem_reverse.mp ((List.dropLast_sublist _).subset hx_dl)
            have hy_R : y ∈ us_R := List.mem_reverse.mp ((List.dropLast_sublist _).subset hy_dl)
            obtain ⟨j, hj_adj, hx_eq_j, hy_eq_j⟩ := hCross_coll x hx_L y hy_R hμ_eq.symm
            rcases hj_adj with hjm1 | hjp1
            · have hjk_m1 : j = ⟨k.val - 1, hkm1⟩ := Fin.ext (show j.val = k.val - 1 by omega)
              rw [hjk_m1] at hx_eq_j
              have hx_start : x = us_L[0]'(by omega) := hx_eq_j.trans hpL_start.symm
              exact (hHead_not_rev_dl us_L (by omega) hNod_L).1 (hx_start ▸ hx_dl)
            · have hjk_p1 : j = ⟨k.val + 1, hk1⟩ := Fin.ext hjp1
              rw [hjk_p1] at hy_eq_j
              have hy_start : y = us_R[0]'(by omega) := hy_eq_j.trans hpR_start.symm
              exact (hHead_not_rev_dl us_R (by omega) hNod_R).1 (hy_start ▸ hy_dl)
          have hv_not_fold : v_cut ∉ us_fold := by
            intro hmem
            rcases List.mem_append.mp hmem with hA | hB
            · rcases List.mem_map.mp hA with ⟨x, hx_dl, heq⟩
              have hx_L : x ∈ us_L := List.mem_reverse.mp ((List.dropLast_sublist _).subset hx_dl)
              have hx_eq : x = p_L := hInj_L x (List.mem_cons_of_mem _ hx_L) p_L List.mem_cons_self heq
              exact hpL_not (hx_eq ▸ hx_L)
            · rcases List.mem_map.mp hB with ⟨y, hy_dl, heq⟩
              have hy_R : y ∈ us_R := List.mem_reverse.mp ((List.dropLast_sublist _).subset hy_dl)
              rw [hv_eq_R] at heq
              have hy_eq : y = p_R := hInj_R y (List.mem_cons_of_mem _ hy_R) p_R List.mem_cons_self heq
              exact hpR_not (hy_eq ▸ hy_R)
          refine ⟨us_fold, hNod_fold, hv_not_fold, Or.inl ⟨h3_fold, ?_⟩⟩
          have hfold_cons : us_fold = w_plus :: (A_tail ++ B) := by
            dsimp only [us_fold]; rw [hA_cons, List.cons_append]
          have hCyc_eq : ((List.finRange us_fold.length).map fun i =>
              (us_fold[i.val]'i.isLt,
               us_fold[(i.val + 1) % us_fold.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))) =
              adjPairs ((us_L.reverse).map μ) ++ adjPairs ((us_R.reverse).map μ) := by
            conv_lhs => rw [hfold_cons]
            rw [hAdj_eq_cyc w_plus (A_tail ++ B)]
            have hlist_eq : (w_plus :: (A_tail ++ B)) ++ [w_plus] =
                A ++ w_minus :: (B_tail ++ [w_plus]) := by
              rw [hA_cons, hB_cons]; simp
            rw [hlist_eq, hAdj_splice A w_minus (B_tail ++ [w_plus]), ← hL_split]
            have hB_eq2 : w_minus :: (B_tail ++ [w_plus]) = B ++ [w_plus] := by
              rw [hB_cons, List.cons_append]
            rw [hB_eq2, ← hR_split]
          rw [hCyc_eq]
          exact hArrows_split_perm.trans (hPerm_rev_L.append hPerm_rev_R)
        · have hk_eq : k.val = ys.length - 1 := by have := k.isLt; omega
          have hkm1 : k.val - 1 < ys.length := by have := k.isLt; omega
          have hkm1_succ : (k.val - 1) + 1 < ys.length := by have := k.isLt; omega
          have hbdry_prev := hCutBdryEdges (k.val - 1) hkm1_succ
          have hidx : k.val - 1 + 1 = k.val := by omega
          simp only [hidx] at hbdry_prev
          have hpL_start : us_L[0]'(by omega) = pL_at (ys[k.val - 1]'hkm1) :=
            (hEndL_0 _ hbdry_prev.1 (by omega)).symm
          have hpR_end : us_R[us_R.length - 1]'(by omega) = pR_at (ys[k.val - 1]'hkm1) :=
            (hEndR_last _ hbdry_prev.2 (by omega)).symm
          let X : List R3 := (us_L.reverse.dropLast).map μ
          let Y : List R3 := (us_R.reverse).map μ
          let us_fold : List R3 := X ++ Y
          have hw_prev : μ (pL_at (ys[k.val - 1]'hkm1)) = μ (pR_at (ys[k.val - 1]'hkm1)) :=
            hμ_LR ⟨k.val - 1, hkm1⟩
          obtain ⟨Y_tail, hY_cons⟩ := hLast_eq_rev_head us_R h2R
          rw [hpR_end] at hY_cons
          have hL_split : (us_L.reverse).map μ = X ++ [μ (pR_at (ys[k.val - 1]'hkm1))] := by
            have hne_l : us_L.reverse ≠ [] := by
              intro h; have := congr_arg List.length h; simp only [List.length_reverse, List.length_nil] at this; omega
            conv_lhs => rw [← List.dropLast_append_getLast hne_l, List.map_append, List.map_singleton]
            rw [(hHead_not_rev_dl us_L (by omega) hNod_L).2 hne_l, hpL_start, hw_prev]
          have hNod_X : X.Nodup :=
            ((List.dropLast_sublist _).nodup (List.nodup_reverse.mpr hNod_L)).map_on (by
              intro a ha b hb heq
              exact hInj_L a (List.mem_cons_of_mem _ (List.mem_reverse.mp ((List.dropLast_sublist _).subset ha)))
                           b (List.mem_cons_of_mem _ (List.mem_reverse.mp ((List.dropLast_sublist _).subset hb))) heq)
          have hNod_Y : Y.Nodup :=
            (List.nodup_reverse.mpr hNod_R).map_on (by
              intro a ha b hb heq
              exact hInj_R a (List.mem_cons_of_mem _ (List.mem_reverse.mp ha))
                           b (List.mem_cons_of_mem _ (List.mem_reverse.mp hb)) heq)
          have hNod_fold : us_fold.Nodup := by
            refine List.nodup_append.mpr ⟨hNod_X, hNod_Y, ?_⟩
            intro u huX _ huY rfl
            rcases List.mem_map.mp huX with ⟨x, hx_dl, rfl⟩
            rcases List.mem_map.mp huY with ⟨y, hy_rev, hμ_eq⟩
            have hx_L : x ∈ us_L := List.mem_reverse.mp ((List.dropLast_sublist _).subset hx_dl)
            have hy_R : y ∈ us_R := List.mem_reverse.mp hy_rev
            obtain ⟨j, hj_adj, hx_eq_j, _⟩ := hCross_coll x hx_L y hy_R hμ_eq.symm
            have hj_prev : j = ⟨k.val - 1, hkm1⟩ := Fin.ext (show j.val = k.val - 1 by have := j.isLt; omega)
            rw [hj_prev] at hx_eq_j
            have hx_start : x = us_L[0]'(by omega) := hx_eq_j.trans hpL_start.symm
            exact (hHead_not_rev_dl us_L (by omega) hNod_L).1 (hx_start ▸ hx_dl)
          have hv_not_fold : v_cut ∉ us_fold := by
            intro hmem
            rcases List.mem_append.mp hmem with hX | hY
            · rcases List.mem_map.mp hX with ⟨x, hx_dl, heq⟩
              have hx_L : x ∈ us_L := List.mem_reverse.mp ((List.dropLast_sublist _).subset hx_dl)
              have hx_eq : x = p_L := hInj_L x (List.mem_cons_of_mem _ hx_L) p_L List.mem_cons_self heq
              exact hpL_not (hx_eq ▸ hx_L)
            · rcases List.mem_map.mp hY with ⟨y, hy_rev, heq⟩
              have hy_R : y ∈ us_R := List.mem_reverse.mp hy_rev
              rw [hv_eq_R] at heq
              have hy_eq : y = p_R := hInj_R y (List.mem_cons_of_mem _ hy_R) p_R List.mem_cons_self heq
              exact hpR_not (hy_eq ▸ hy_R)
          have h2_fold : 2 ≤ us_fold.length := by
            have hlenY : Y.length = us_R.length := by simp [Y]
            have : us_R.length ≤ us_fold.length := by simp [us_fold, hlenY]
            omega
          refine ⟨us_fold, hNod_fold, hv_not_fold, Or.inr ⟨h2_fold, ?_⟩⟩
          rw [hAdj_eq_lin us_fold]
          have hAdj_fold : adjPairs us_fold =
              adjPairs ((us_L.reverse).map μ) ++ adjPairs ((us_R.reverse).map μ) := by
            dsimp only [us_fold, Y]
            conv_lhs => rw [hY_cons]
            rw [hAdj_splice X (μ (pR_at (ys[k.val - 1]'hkm1))) Y_tail, ← hL_split, ← hY_cons]
          rw [hAdj_fold]
          exact hArrows_split_perm.trans (hPerm_rev_L.append hPerm_rev_R)
    · rcases hv_pre with ⟨p, hp_vert, rfl⟩
      have hp_para : p ∈ slantedPara3 x_in0 x_out0 := hVert_para p hp_vert
      have hp_not_cut : p ≠ pL_at (p 2) ∧ p ≠ pR_at (p 2) := by
        constructor
        · intro hpL
          rcases List.mem_iff_getElem.mp (hVerts_ys p hp_vert) with ⟨k_val, hk_lt, hp2⟩
          refine hCutV ⟨⟨k_val, hk_lt⟩, ?_⟩
          calc μ p = μ (pL_at (p 2)) := congr_arg μ hpL
            _ = μ (pL_at (ys[k_val]'hk_lt)) := by rw [hp2]
        · intro hpR
          rcases List.mem_iff_getElem.mp (hVerts_ys p hp_vert) with ⟨k_val, hk_lt, hp2⟩
          refine hCutV ⟨⟨k_val, hk_lt⟩, ?_⟩
          rw [hμ_LR ⟨k_val, hk_lt⟩]
          calc μ p = μ (pR_at (p 2)) := congr_arg μ hpR
            _ = μ (pR_at (ys[k_val]'hk_lt)) := by rw [hp2]
      have hPre_unique : ∀ x ∈ slantedPara3 x_in0 x_out0, μ p = μ x ↔ p = x := by
        intro x hx
        constructor
        · intro hEq
          rcases hQuot_para p hp_para x hx hEq with h1 | ⟨hL, _⟩ | ⟨hR, _⟩
          · exact h1
          · exfalso; exact hp_not_cut.1 hL
          · exfalso; exact hp_not_cut.2 hR
        · rintro rfl; rfl
      have hArrows_eq : annLinkArrows domTris_core (μ p) = (annLinkArrows K_sync p).map revμ := by
        rw [hLink_eq_filterMap, List.filterMap_map, hMap_rev_filterMap]
        refine List.filterMap_congr (fun d hd => hEmit_fold_single (μ p) p d hd ?_)
        intro x hx
        exact hPre_unique x (by rw [← hCarrier_sync]; exact ⟨d, hd, subset_convexHull ℝ _ hx⟩)
      obtain ⟨us, hNod, hp_not_us, hFan⟩ := hOri_sync.2.2.2.2 p hp_vert
      have hNbr := hFan_nbr p us hFan
      have hInj := hInj_1ring p hp_vert us hNbr
      let us' : List R3 := (us.reverse).map μ
      have hNod' : us'.Nodup :=
        (List.nodup_reverse.mpr hNod).map_on (by
          intro a ha b hb heq
          exact hInj a (List.mem_cons_of_mem _ (List.mem_reverse.mp ha))
                     b (List.mem_cons_of_mem _ (List.mem_reverse.mp hb)) heq)
      have hp_not_us' : μ p ∉ us' := by
        intro hmem
        rcases List.mem_map.mp hmem with ⟨x, hx_rev, heq⟩
        have hx_us : x ∈ us := List.mem_reverse.mp hx_rev
        have hxp : x = p := hInj x (List.mem_cons_of_mem _ hx_us) p List.mem_cons_self heq
        exact hp_not_us (hxp ▸ hx_us)
      refine ⟨us', hNod', hp_not_us', ?_⟩
      rw [hArrows_eq]
      rcases hFan with ⟨h3, hPerm⟩ | ⟨h2, hPerm⟩
      · obtain ⟨h3', hCycPerm⟩ := hAdj_cyc_rev_perm us h3
        exact Or.inl ⟨h3', (hPerm.map revμ).trans hCycPerm⟩
      · refine Or.inr ⟨by simp [us']; exact h2, ?_⟩
        rw [hAdj_eq_lin us']
        rw [hAdj_eq_lin us] at hPerm
        exact (hPerm.map revμ).trans (hAdj_rev_perm us)
  
  have hAff_FP : ∀ d ∈ K_sync, ∃ A_d : R3 →ᵃ[ℝ] R3, Set.EqOn F_P A_d (annTriSet d) := by
    intro d hd
    obtain ⟨d₀, hd₀, hsub⟩ := hSub_KP d hd
    obtain ⟨A_d, hEq⟩ := hAff_FP_P d₀ hd₀
    exact ⟨A_d, hEq.mono hsub⟩
  
  have hStep4 : ∃ f_core : R3 → R3,
      ContinuousOn f_core annModelCore ∧
      (∀ d' ∈ domTris_core, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn f_core A (annTriSet d')) ∧
      Set.InjOn f_core annModelCore ∧
      f_core '' annModelCore = F_P '' slantedPara3 x_in0 x_out0 ∧
      (∀ v ∈ annModelMid, plTorusDist v = 39 / 128 → f_core v = g_in v) ∧
      (∀ u ∈ annModelMid, plTorusDist u = 57 / 128 → f_core u = g_out u) := by
    have hEq_lift_L : ∀ z : R3, z 1 = 0 → z 0 = (1 - z 2) * x_in0 + z 2 * x_out0 →
        z = lift02 (paraLeftPt x_in0 x_out0 (z 2)) := by
      intro z hz1 hz0
      ext i; fin_cases i
      · change z 0 = (lift02 (paraLeftPt x_in0 x_out0 (z 2))) 0
        simpa [lift02, paraLeftPt, BraidClosure.mkR3] using hz0
      · change z 1 = (lift02 (paraLeftPt x_in0 x_out0 (z 2))) 1
        simpa [lift02, paraLeftPt, BraidClosure.mkR3] using hz1
      · change z 2 = (lift02 (paraLeftPt x_in0 x_out0 (z 2))) 2
        simp [lift02, paraLeftPt, BraidClosure.mkR3]
    have hEq_lift_R : ∀ z : R3, z 1 = 0 → z 0 = (1 - z 2) * x_in0 + z 2 * x_out0 + 4 →
        z = lift02 (paraLeftPt x_in0 x_out0 (z 2) + (4, 0)) := by
      intro z hz1 hz0
      ext i; fin_cases i
      · change z 0 = (lift02 (paraLeftPt x_in0 x_out0 (z 2) + (4, 0))) 0
        simpa [lift02, paraLeftPt, BraidClosure.mkR3] using hz0
      · change z 1 = (lift02 (paraLeftPt x_in0 x_out0 (z 2) + (4, 0))) 1
        simpa [lift02, paraLeftPt, BraidClosure.mkR3] using hz1
      · change z 2 = (lift02 (paraLeftPt x_in0 x_out0 (z 2) + (4, 0))) 2
        simp [lift02, paraLeftPt, BraidClosure.mkR3]
    have hKernel : ∀ z₁ ∈ slantedPara3 x_in0 x_out0, ∀ z₂ ∈ slantedPara3 x_in0 x_out0,
        μ z₁ = μ z₂ ↔ F_P z₁ = F_P z₂ := by
      intro z₁ hz₁ z₂ hz₂
      rw [hTwin_FP z₁ hz₁ z₂ hz₂]
      dsimp only [μ]
      rw [hStripEq (z₁ 0, z₁ 2) hz₁.2.1 hz₁.2.2.1 (z₂ 0, z₂ 2) hz₂.2.1 hz₂.2.2.1]
      dsimp only
      constructor
      · rintro ⟨hy_eq, q, hq⟩
        have h1_lo := hz₁.2.2.2.1
        have h1_hi := hz₁.2.2.2.2
        have h2_lo := hz₂.2.2.2.1
        have h2_hi := hz₂.2.2.2.2
        rw [← hy_eq] at h2_lo h2_hi
        have hq_lo : (-1 : ℝ) ≤ (q : ℝ) := by linarith
        have hq_hi : (q : ℝ) ≤ 1 := by linarith
        have hq_int_lo : (-1 : ℤ) ≤ q := by exact_mod_cast hq_lo
        have hq_int_hi : q ≤ 1 := by exact_mod_cast hq_hi
        have hq_cases : q = 0 ∨ q = -1 ∨ q = 1 := by omega
        rcases hq_cases with rfl | rfl | rfl
        · left
          have hx_eq : z₁ 0 = z₂ 0 := by push_cast at hq; linarith
          ext i; fin_cases i
          · exact hx_eq
          · exact hz₁.1.trans hz₂.1.symm
          · exact hy_eq
        · right
          refine ⟨z₁ 2, ⟨hz₁.2.1, hz₁.2.2.1⟩, Or.inl ⟨?_, ?_⟩⟩
          · exact hEq_lift_L z₁ hz₁.1 (by push_cast at hq; linarith)
          · rw [hy_eq]
            exact hEq_lift_R z₂ hz₂.1 (by rw [← hy_eq]; push_cast at hq; linarith)
        · right
          refine ⟨z₁ 2, ⟨hz₁.2.1, hz₁.2.2.1⟩, Or.inr ⟨?_, ?_⟩⟩
          · exact hEq_lift_R z₁ hz₁.1 (by push_cast at hq; linarith)
          · rw [hy_eq]
            exact hEq_lift_L z₂ hz₂.1 (by rw [← hy_eq]; push_cast at hq; linarith)
      · rintro (rfl | ⟨y, hy, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩)
        · exact ⟨rfl, 0, by simp⟩
        · refine ⟨by simp [lift02, paraLeftPt, BraidClosure.mkR3], -1, ?_⟩
          change (lift02 (paraLeftPt x_in0 x_out0 y)) 0 -
            (lift02 (paraLeftPt x_in0 x_out0 y + (4, 0))) 0 = 4 * ((-1 : ℤ) : ℝ)
          simp [lift02, paraLeftPt, BraidClosure.mkR3]
        · refine ⟨by simp [lift02, paraLeftPt, BraidClosure.mkR3], 1, ?_⟩
          change (lift02 (paraLeftPt x_in0 x_out0 y + (4, 0))) 0 -
            (lift02 (paraLeftPt x_in0 x_out0 y)) 0 = 4 * ((1 : ℤ) : ℝ)
          simp [lift02, paraLeftPt, BraidClosure.mkR3]
    have hPre : ∀ u ∈ annModelCore, ∃ z ∈ slantedPara3 x_in0 x_out0, μ z = u := by
      intro u hu
      rw [← hStripSurj x_in0 x_out0] at hu
      rcases hu with ⟨z, hz, rfl⟩
      exact ⟨z, hz, rfl⟩
    let f_core : R3 → R3 := fun u =>
      if hu : u ∈ annModelCore then F_P (Classical.choose (hPre u hu)) else 0
    have hFactor : ∀ z ∈ slantedPara3 x_in0 x_out0, f_core (μ z) = F_P z := by
      intro z hz
      have hμz : μ z ∈ annModelCore := by
        rw [← hStripSurj x_in0 x_out0]
        exact Set.mem_image_of_mem μ hz
      dsimp only [f_core]
      simp only [hμz, ↓reduceDIte]
      have hspec := Classical.choose_spec (hPre (μ z) hμz)
      exact (hKernel _ hspec.1 z hz).mp hspec.2
    have hInj_core : Set.InjOn f_core annModelCore := by
      intro u₁ hu₁ u₂ hu₂ hfeq
      obtain ⟨z₁, hz₁, rfl⟩ := hPre u₁ hu₁
      obtain ⟨z₂, hz₂, rfl⟩ := hPre u₂ hu₂
      rw [hFactor z₁ hz₁, hFactor z₂ hz₂] at hfeq
      exact (hKernel z₁ hz₁ z₂ hz₂).mpr hfeq
    have hImg_core : f_core '' annModelCore = F_P '' slantedPara3 x_in0 x_out0 := by
      rw [← hStripSurj x_in0 x_out0, Set.image_image]
      exact Set.image_congr hFactor
    have hSeam_in : ∀ v ∈ annModelMid, plTorusDist v = 39 / 128 → f_core v = g_in v := by
      intro v hv hdist
      have hv_core : v ∈ annModelCore := ⟨hv, by linarith, by linarith⟩
      obtain ⟨z, hz, hv_eq⟩ := hPre v hv_core
      have hrad := (hStripRad (z 0, z 2) hz.2.1 hz.2.2.1).2
      change plTorusDist (μ z) = (1 - z 2) * (39 / 128) + z 2 * (57 / 128) at hrad
      rw [hv_eq, hdist] at hrad
      have hz2 : z 2 = 0 := by linarith
      have hz_lift : z = lift02 (z 0, 0) := by
        ext i; fin_cases i
        · simp [lift02, BraidClosure.mkR3]
        · simpa [lift02, BraidClosure.mkR3] using hz.1
        · simpa [lift02, BraidClosure.mkR3] using hz2
      have hx_mem : z 0 ∈ Set.Icc x_in0 (x_in0 + 4) := by
        have h1 := hz.2.2.2.1
        have h2 := hz.2.2.2.2
        rw [hz2] at h1 h2
        exact ⟨by linarith, by linarith⟩
      calc f_core v = f_core (μ z) := by rw [hv_eq]
        _ = F_P z := hFactor z hz
        _ = F_P (lift02 (z 0, 0)) := congr_arg F_P hz_lift
        _ = g_in (modelCoreStripMap (z 0, 0)) := hBot_FP (z 0) hx_mem
        _ = g_in (μ z) := by dsimp only [μ]; rw [hz2]
        _ = g_in v := by rw [hv_eq]
    have hSeam_out : ∀ u ∈ annModelMid, plTorusDist u = 57 / 128 → f_core u = g_out u := by
      intro u hu hdist
      have hu_core : u ∈ annModelCore := ⟨hu, by linarith, by linarith⟩
      obtain ⟨z, hz, hu_eq⟩ := hPre u hu_core
      have hrad := (hStripRad (z 0, z 2) hz.2.1 hz.2.2.1).2
      change plTorusDist (μ z) = (1 - z 2) * (39 / 128) + z 2 * (57 / 128) at hrad
      rw [hu_eq, hdist] at hrad
      have hz2 : z 2 = 1 := by linarith
      have hz_lift : z = lift02 (z 0, 1) := by
        ext i; fin_cases i
        · simp [lift02, BraidClosure.mkR3]
        · simpa [lift02, BraidClosure.mkR3] using hz.1
        · simpa [lift02, BraidClosure.mkR3] using hz2
      have hx_mem : z 0 ∈ Set.Icc x_out0 (x_out0 + 4) := by
        have h1 := hz.2.2.2.1
        have h2 := hz.2.2.2.2
        rw [hz2] at h1 h2
        exact ⟨by linarith, by linarith⟩
      calc f_core u = f_core (μ z) := by rw [hu_eq]
        _ = F_P z := hFactor z hz
        _ = F_P (lift02 (z 0, 1)) := congr_arg F_P hz_lift
        _ = g_out (modelCoreStripMap (z 0, 1)) := hTop_FP (z 0) hx_mem
        _ = g_out (μ z) := by dsimp only [μ]; rw [hz2]
        _ = g_out u := by rw [hu_eq]
    have hAff_core : ∀ d' ∈ domTris_core, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn f_core A (annTriSet d') := by
      intro d' hd'
      rcases List.mem_map.mp hd' with ⟨d, hd, rfl⟩
      obtain ⟨A_d, hEq_Ad⟩ := hAff_FP d hd
      obtain ⟨hDT, B_d, hEq_Bd, hSet_d⟩ := hPush d hd
      let p₀ := d.1
      let p₁ := d.2.1
      let p₂ := d.2.2
      let q₀ := μ p₀
      let q₁ := μ p₁
      let q₂ := μ p₂
      let D_T : ℝ := annTriDet02 (q₀, q₂, q₁)
      have hDT_pos : 0 < D_T := hDT
      have hDT_ne : D_T ≠ 0 := ne_of_gt hDT_pos
      let L_d : R3 →ₗ[ℝ] R3 := {
        toFun := fun w =>
          ((w 0 * (q₁ 2 - q₀ 2) - w 2 * (q₁ 0 - q₀ 0)) / D_T) • (p₂ - p₀) +
          (((q₂ 0 - q₀ 0) * w 2 - (q₂ 2 - q₀ 2) * w 0) / D_T) • (p₁ - p₀)
        map_add' := fun x y => by
          simp only [PiLp.add_apply]
          have h1 : ((x 0 + y 0) * (q₁ 2 - q₀ 2) - (x 2 + y 2) * (q₁ 0 - q₀ 0)) / D_T =
              (x 0 * (q₁ 2 - q₀ 2) - x 2 * (q₁ 0 - q₀ 0)) / D_T +
              (y 0 * (q₁ 2 - q₀ 2) - y 2 * (q₁ 0 - q₀ 0)) / D_T := by ring
          have h2 : ((q₂ 0 - q₀ 0) * (x 2 + y 2) - (q₂ 2 - q₀ 2) * (x 0 + y 0)) / D_T =
              ((q₂ 0 - q₀ 0) * x 2 - (q₂ 2 - q₀ 2) * x 0) / D_T +
              ((q₂ 0 - q₀ 0) * y 2 - (q₂ 2 - q₀ 2) * y 0) / D_T := by ring
          rw [h1, h2, add_smul, add_smul]
          abel
        map_smul' := fun r x => by
          simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
          have h1 : ((r * x 0) * (q₁ 2 - q₀ 2) - (r * x 2) * (q₁ 0 - q₀ 0)) / D_T =
              r * ((x 0 * (q₁ 2 - q₀ 2) - x 2 * (q₁ 0 - q₀ 0)) / D_T) := by ring
          have h2 : ((q₂ 0 - q₀ 0) * (r * x 2) - (q₂ 2 - q₀ 2) * (r * x 0)) / D_T =
              r * (((q₂ 0 - q₀ 0) * x 2 - (q₂ 2 - q₀ 2) * x 0) / D_T) := by ring
          rw [h1, h2, mul_smul, mul_smul, smul_add]
      }
      let C_d : R3 →ᵃ[ℝ] R3 := L_d.toAffineMap + AffineMap.const ℝ R3 (p₀ - L_d q₀)
      have hCd_apply : ∀ u : R3, C_d u = p₀ + L_d (u - q₀) := by
        intro u
        change L_d u + (p₀ - L_d q₀) = p₀ + L_d (u - q₀)
        rw [map_sub]
        abel
      have hCd_q0 : C_d q₀ = p₀ := by
        rw [hCd_apply, sub_self, map_zero, add_zero]
      have hCd_q2 : C_d q₂ = p₂ := by
        rw [hCd_apply]
        change p₀ + ((((q₂ - q₀) 0 * (q₁ 2 - q₀ 2) - (q₂ - q₀) 2 * (q₁ 0 - q₀ 0)) / D_T) • (p₂ - p₀) +
          (((q₂ 0 - q₀ 0) * (q₂ - q₀) 2 - (q₂ 2 - q₀ 2) * (q₂ - q₀) 0) / D_T) • (p₁ - p₀)) = p₂
        simp only [PiLp.sub_apply]
        have hc1 : ((q₂ 0 - q₀ 0) * (q₁ 2 - q₀ 2) - (q₂ 2 - q₀ 2) * (q₁ 0 - q₀ 0)) / D_T = 1 := by
          change D_T / D_T = 1
          exact div_self hDT_ne
        have hc2 : ((q₂ 0 - q₀ 0) * (q₂ 2 - q₀ 2) - (q₂ 2 - q₀ 2) * (q₂ 0 - q₀ 0)) / D_T = 0 := by
          ring
        rw [hc1, hc2, one_smul, zero_smul, add_zero, add_sub_cancel]
      have hCd_q1 : C_d q₁ = p₁ := by
        rw [hCd_apply]
        change p₀ + ((((q₁ - q₀) 0 * (q₁ 2 - q₀ 2) - (q₁ - q₀) 2 * (q₁ 0 - q₀ 0)) / D_T) • (p₂ - p₀) +
          (((q₂ 0 - q₀ 0) * (q₁ - q₀) 2 - (q₂ 2 - q₀ 2) * (q₁ - q₀) 0) / D_T) • (p₁ - p₀)) = p₁
        simp only [PiLp.sub_apply]
        have hc1 : ((q₁ 0 - q₀ 0) * (q₁ 2 - q₀ 2) - (q₁ 2 - q₀ 2) * (q₁ 0 - q₀ 0)) / D_T = 0 := by
          ring
        have hc2 : ((q₂ 0 - q₀ 0) * (q₁ 2 - q₀ 2) - (q₂ 2 - q₀ 2) * (q₁ 0 - q₀ 0)) / D_T = 1 := by
          change D_T / D_T = 1
          exact div_self hDT_ne
        rw [hc1, hc2, zero_smul, one_smul, zero_add, add_sub_cancel]
      let CB : R3 →ᵃ[ℝ] R3 := C_d.comp B_d
      have hFix_set : Convex ℝ {z : R3 | CB z = z} := by
        intro x hx y hy a b ha hb hab
        have hx' : CB x = x := hx
        have hy' : CB y = y := hy
        change CB (a • x + b • y) = a • x + b • y
        have hcomb : a • x + b • y = AffineMap.lineMap x y b := by
          rw [AffineMap.lineMap_apply_module, show 1 - b = a by linarith]
        rw [hcomb, CB.apply_lineMap, hx', hy']
      have hp0_mem : p₀ ∈ annTriSet d := subset_convexHull ℝ _ (by simp [p₀])
      have hp1_mem : p₁ ∈ annTriSet d := subset_convexHull ℝ _ (by simp [p₁])
      have hp2_mem : p₂ ∈ annTriSet d := subset_convexHull ℝ _ (by simp [p₂])
      have hFix_verts : ({p₀, p₁, p₂} : Set R3) ⊆ {z : R3 | CB z = z} := by
        intro z hz
        rcases hz with rfl | rfl | rfl
        · change C_d (B_d p₀) = p₀; rw [← hEq_Bd hp0_mem]; exact hCd_q0
        · change C_d (B_d p₁) = p₁; rw [← hEq_Bd hp1_mem]; exact hCd_q1
        · change C_d (B_d p₂) = p₂; rw [← hEq_Bd hp2_mem]; exact hCd_q2
      have hFix_tri : ∀ z ∈ annTriSet d, C_d (B_d z) = z :=
        fun z hz => convexHull_min hFix_verts hFix_set hz
      refine ⟨A_d.comp C_d, ?_⟩
      intro u hu
      dsimp only [foldTri] at hu
      rw [hSet_d] at hu
      rcases hu with ⟨z, hz, rfl⟩
      have hz_para : z ∈ slantedPara3 x_in0 x_out0 := by
        rw [← hCarrier_sync]
        exact ⟨d, hd, hz⟩
      rw [hFactor z hz_para, hEq_Ad hz]
      change A_d z = A_d (C_d (μ z))
      rw [hEq_Bd hz, hFix_tri z hz]
    have hClosed_tri : ∀ t : AnnTri3, IsClosed (annTriSet t) := by
      intro t
      let Q : Set (ℝ × ℝ) :=
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ∩ {p : ℝ × ℝ | p.1 + p.2 ≤ 1}
      have hComp_Q : IsCompact Q :=
        (isCompact_Icc.prod isCompact_Icc).inter_right
          (isClosed_le (continuous_fst.add continuous_snd) continuous_const)
      let φ : ℝ × ℝ → R3 := fun p => (1 - p.1 - p.2) • t.1 + p.1 • t.2.1 + p.2 • t.2.2
      have hCont_φ : Continuous φ :=
        ((((continuous_const.sub continuous_fst).sub continuous_snd).smul continuous_const).add
          (continuous_fst.smul continuous_const)).add (continuous_snd.smul continuous_const)
      have hEq_tri : annTriSet t = φ '' Q := by
        refine Set.Subset.antisymm ?_ ?_
        · refine convexHull_min ?_ ?_
          · intro x hx
            rcases hx with rfl | rfl | rfl
            · exact ⟨(0, 0), ⟨⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩, by norm_num⟩, by simp [φ]⟩
            · exact ⟨(1, 0), ⟨⟨⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩⟩, by norm_num⟩, by simp [φ]⟩
            · exact ⟨(0, 1), ⟨⟨⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩⟩, by norm_num⟩, by simp [φ]⟩
          · rintro _ ⟨p₁, ⟨⟨⟨hp1a, hp1b⟩, ⟨hp1c, hp1d⟩⟩, hp1s⟩, rfl⟩
                   _ ⟨p₂, ⟨⟨⟨hp2a, hp2b⟩, ⟨hp2c, hp2d⟩⟩, hp2s⟩, rfl⟩ a b ha hb hab
            change p₁.1 + p₁.2 ≤ 1 at hp1s
            change p₂.1 + p₂.2 ≤ 1 at hp2s
            refine ⟨(a * p₁.1 + b * p₂.1, a * p₁.2 + b * p₂.2),
              ⟨⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩,
                show (a * p₁.1 + b * p₂.1) + (a * p₁.2 + b * p₂.2) ≤ 1 by nlinarith⟩, ?_⟩
            dsimp only [φ]
            rw [show 1 - (a * p₁.1 + b * p₂.1) - (a * p₁.2 + b * p₂.2) =
              a * (1 - p₁.1 - p₁.2) + b * (1 - p₂.1 - p₂.2) by linarith]
            module
        · rintro _ ⟨p, ⟨⟨⟨hpa, _⟩, ⟨hpc, _⟩⟩, hps⟩, rfl⟩
          change p.1 + p.2 ≤ 1 at hps
          have ht1 : t.1 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
          have ht2 : t.2.1 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
          have ht3 : t.2.2 ∈ annTriSet t := subset_convexHull ℝ _ (by simp)
          rcases eq_or_lt_of_le (add_nonneg hpa hpc) with hs0 | hs_pos
          · have hp1 : p.1 = 0 := by linarith
            have hp2 : p.2 = 0 := by linarith
            dsimp only [φ]; rw [hp1, hp2]; simpa using ht1
          · let s : ℝ := p.1 + p.2
            have hs_ne : s ≠ 0 := ne_of_gt hs_pos
            have hq_mem : (p.1 / s) • t.2.1 + (p.2 / s) • t.2.2 ∈ annTriSet t :=
              convex_convexHull ℝ _ ht2 ht3 (div_nonneg hpa (le_of_lt hs_pos))
                (div_nonneg hpc (le_of_lt hs_pos)) (by dsimp [s]; field_simp [hs_ne])
            have hφ_eq : φ p = (1 - s) • t.1 + s • ((p.1 / s) • t.2.1 + (p.2 / s) • t.2.2) := by
              dsimp only [φ, s]
              rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hs_ne, mul_div_cancel₀ _ hs_ne]
              abel_nf
            rw [hφ_eq]
            exact convex_convexHull ℝ _ ht1 hq_mem (by dsimp [s]; linarith) (le_of_lt hs_pos) (by ring)
      rw [hEq_tri]
      exact (hComp_Q.image hCont_φ).isClosed
    have hCont_list : ∀ L : List AnnTri3,
        (∀ d' ∈ L, d' ∈ domTris_core) →
        IsClosed (annSurfCarrier L) ∧ ContinuousOn f_core (annSurfCarrier L) := by
      intro L
      induction L with
      | nil =>
        intro _
        have hEmpty : annSurfCarrier [] = ∅ := by
          ext y; simp [annSurfCarrier]
        rw [hEmpty]
        exact ⟨isClosed_empty, continuousOn_empty f_core⟩
      | cons d' rest ih =>
        intro hSub
        have hd'_mem : d' ∈ domTris_core := hSub d' (by simp)
        obtain ⟨hCl_rest, hCont_rest⟩ := ih (fun t ht => hSub t (by simp [ht]))
        have hUnion : annSurfCarrier (d' :: rest) = annTriSet d' ∪ annSurfCarrier rest := by
          ext y; simp [annSurfCarrier]
        have hCl_d' : IsClosed (annTriSet d') := hClosed_tri d'
        obtain ⟨A, hEq_A⟩ := hAff_core d' hd'_mem
        have hCont_d' : ContinuousOn f_core (annTriSet d') :=
          A.continuous_of_finiteDimensional.continuousOn.congr hEq_A
        rw [hUnion]
        exact ⟨hCl_d'.union hCl_rest,
          hCont_d'.union_of_isClosed hCont_rest hCl_d' hCl_rest⟩
    have hCont_core : ContinuousOn f_core annModelCore := by
      rw [← hCarrier_core]
      exact (hCont_list domTris_core (fun _ h => h)).2
    exact ⟨f_core, hCont_core, hAff_core, hInj_core, hImg_core, hSeam_in, hSeam_out⟩
  obtain ⟨f_core, hCont_core, hAff_core, hInj_core, hImg_core, hSeam_in, hSeam_out⟩ := hStep4
  exact ⟨domTris_core, f_core,
    ⟨⟨hNodup_core, hDirNodup_core, fun d' hd' => (hDetNC_core d' hd').2, hConf_core, hFans_core⟩,
     hCarrier_core, hCont_core, hAff_core⟩,
    fun d' hd' => (hDetNC_core d' hd').1,
    hInj_core, hImg_core, hSeam_in, hSeam_out⟩


theorem three_zone_annulus_seam_sync_and_paste : ∀ (hCutPlanes : ∀ (planes : List (R3 × ℝ)) (S : List AnnTri3),
        IsOrientedTriSurf2 S →
        (let S' := cutSurfByPlanes planes S;
         (S ≠ [] → S' ≠ []) ∧ IsOrientedTriSurf2 S' ∧
         annSurfCarrier S' = annSurfCarrier S ∧ annBdryCarrier S' = annBdryCarrier S ∧
         annNegTwoChi S' = annNegTwoChi S ∧
         (∀ t' ∈ S', ∃ t ∈ S, annTriSet t' ⊆ annTriSet t) ∧
         (∀ t' ∈ S', ∀ p ∈ planes,
           (∀ y ∈ annTriSet t', inner ℝ p.1 y ≤ p.2) ∨
           (∀ y ∈ annTriSet t', p.2 ≤ inner ℝ p.1 y))))
      (domTris_in' domTris_core domTris_out' : List AnnTri3)
      (g_in f_core g_out : R3 → R3),
      IsPAOnTriSurf domTris_in' annModelIn g_in →
      (∀ d ∈ domTris_in', 0 < annTriDet02 d) →
      Set.InjOn g_in annModelIn →
      IsPAOnTriSurf domTris_core annModelCore f_core →
      (∀ d ∈ domTris_core, 0 < annTriDet02 d) →
      Set.InjOn f_core annModelCore →
      IsPAOnTriSurf domTris_out' annModelOut g_out →
      (∀ d ∈ domTris_out', 0 < annTriDet02 d) →
      Set.InjOn g_out annModelOut →
      Disjoint (g_in '' annModelIn) (g_out '' annModelOut) →
      (∀ v ∈ annModelIn, g_in v ∈ f_core '' annModelCore → plTorusDist v = 39 / 128) →
      (∀ u ∈ annModelOut, g_out u ∈ f_core '' annModelCore → plTorusDist u = 57 / 128) →
      (∀ v ∈ annModelMid, plTorusDist v = 39 / 128 → f_core v = g_in v) →
      (∀ u ∈ annModelMid, plTorusDist u = 57 / 128 → f_core u = g_out u) →
      ∃ (domTris : List AnnTri3) (f_ann : R3 → R3),
        IsPAOnTriSurf domTris annModelMid f_ann ∧
        Set.InjOn f_ann annModelMid ∧
        f_ann '' annModelMid =
          (g_in '' annModelIn) ∪ (f_core '' annModelCore) ∪ (g_out '' annModelOut) ∧
        (∀ u ∈ annModelMid, 57 / 128 ≤ plTorusDist u → f_ann u = g_out u) ∧
        (∀ v ∈ annModelMid, plTorusDist v ≤ 39 / 128 → f_ann v = g_in v) :=
by
  classical
  intro hCutPlanes domTris_in' domTris_core domTris_out' g_in f_core g_out
    hPA_in hDet_in hInj_in
    hPA_core hDet_core hInj_core
    hPA_out hDet_out hInj_out
    hDisj_io hConf_in hConf_out hAgree_in hAgree_out

  
  
  
  have hmk0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := fun _ _ _ => rfl
  have hmk1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := fun _ _ _ => rfl
  have hmk2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := fun _ _ _ => rfl

  have hInner02 : ∀ (a b : ℝ) (y : R3),
      inner ℝ (BraidClosure.mkR3 a 0 b) y = a * y 0 + b * y 2 := by
    intro a b y
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [BraidClosure.mkR3]
    ring

  let edgePlane : R3 → R3 → R3 × ℝ := fun p q =>
    (BraidClosure.mkR3 (-(q 2 - p 2)) 0 (q 0 - p 0),
     -(q 2 - p 2) * p 0 + (q 0 - p 0) * p 2)

  have hEdgePlane_eval : ∀ p q y : R3,
      inner ℝ (edgePlane p q).1 y - (edgePlane p q).2 = annTriDet02 (p, q, y) := by
    intro p q y
    dsimp only [edgePlane, annTriDet02]
    rw [hInner02]
    ring

  have hDet_cyc1 : ∀ a b c : R3, annTriDet02 (b, c, a) = annTriDet02 (a, b, c) := by
    intro a b c; simp only [annTriDet02]; ring

  have hDet_cyc2 : ∀ a b c : R3, annTriDet02 (c, a, b) = annTriDet02 (a, b, c) := by
    intro a b c; simp only [annTriDet02]; ring

  have hDet_swap : ∀ p q y : R3, annTriDet02 (q, p, y) = -annTriDet02 (p, q, y) := by
    intro p q y; simp only [annTriDet02]; ring

  
  
  
  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

  have hCont_rho : Continuous (fun u : R3 => max (|u 0 - 2|) (|u 2|)) :=
    ((hCont_coord 0).sub continuous_const).abs.max (hCont_coord 2).abs

  have hClosed_frame : ∀ r₁ r₂ : ℝ, IsClosed (planarFrame 0 r₁ r₂) := fun r₁ r₂ =>
    (isClosed_le continuous_const hCont_rho).inter
      ((isClosed_le hCont_rho continuous_const).inter
        (isClosed_eq (hCont_coord 1) continuous_const))

  have hDist_mid : ∀ u ∈ annModelMid, plTorusDist u = max (|u 0 - 2|) (|u 2|) := by
    intro u hu
    have hu0 : 0 ≤ u 0 := hu.1.2.1
    have hu1 : u 1 = 0 := hu.2.2.2
    dsimp only [plTorusDist]
    rw [hu1, abs_zero, abs_of_nonneg hu0, max_eq_left hu0]

  have hMid_eq : annModelMid = planarFrame 0 (19 / 64) (29 / 64) := by
    ext u
    constructor
    · intro hu
      have hd := hDist_mid u hu
      exact ⟨hd ▸ hu.2.1, hd ▸ hu.2.2.1, hu.2.2.2⟩
    · rintro ⟨hlo, hhi, hu1⟩
      have h0_abs : |u 0 - 2| ≤ 29 / 64 := le_trans (le_max_left _ _) hhi
      have hu0 : 0 ≤ u 0 := by linarith [(abs_le.mp h0_abs).1]
      have hd : plTorusDist u = max (|u 0 - 2|) (|u 2|) := by
        dsimp only [plTorusDist]
        rw [hu1, abs_zero, abs_of_nonneg hu0, max_eq_left hu0]
      refine ⟨⟨⟨by linarith, by linarith⟩, hu0, by rw [hu1, abs_zero]; norm_num⟩,
        by linarith, by linarith, hu1⟩

  have hIn_eq : annModelIn = planarFrame 0 (19 / 64) (39 / 128) := by
    ext v
    constructor
    · rintro ⟨hvmid, hvhi⟩
      have hd := hDist_mid v hvmid
      rw [hMid_eq] at hvmid
      exact ⟨hvmid.1, hd ▸ hvhi, hvmid.2.2⟩
    · rintro ⟨hlo, hhi, hv1⟩
      have hvmid : v ∈ annModelMid := by
        rw [hMid_eq]; exact ⟨hlo, by linarith, hv1⟩
      exact ⟨hvmid, (hDist_mid v hvmid).symm ▸ hhi⟩

  have hCore_eq : annModelCore = planarFrame 0 (39 / 128) (57 / 128) := by
    ext v
    constructor
    · rintro ⟨hvmid, hvlo, hvhi⟩
      have hd := hDist_mid v hvmid
      rw [hMid_eq] at hvmid
      exact ⟨hd ▸ hvlo, hd ▸ hvhi, hvmid.2.2⟩
    · rintro ⟨hlo, hhi, hv1⟩
      have hvmid : v ∈ annModelMid := by
        rw [hMid_eq]; exact ⟨by linarith, by linarith, hv1⟩
      have hd := hDist_mid v hvmid
      exact ⟨hvmid, hd.symm ▸ hlo, hd.symm ▸ hhi⟩

  have hOut_eq : annModelOut = planarFrame 0 (57 / 128) (29 / 64) := by
    ext u
    constructor
    · rintro ⟨humid, hulo⟩
      have hd := hDist_mid u humid
      rw [hMid_eq] at humid
      exact ⟨hd ▸ hulo, humid.2.1, humid.2.2⟩
    · rintro ⟨hlo, hhi, hu1⟩
      have humid : u ∈ annModelMid := by
        rw [hMid_eq]; exact ⟨by linarith, hhi, hu1⟩
      exact ⟨humid, (hDist_mid u humid).symm ▸ hlo⟩

  have hClosed_in : IsClosed annModelIn := hIn_eq ▸ hClosed_frame (19 / 64) (39 / 128)
  have hClosed_core : IsClosed annModelCore := hCore_eq ▸ hClosed_frame (39 / 128) (57 / 128)
  have hClosed_out : IsClosed annModelOut := hOut_eq ▸ hClosed_frame (57 / 128) (29 / 64)

  have hMid_union : annModelMid = (annModelIn ∪ annModelCore) ∪ annModelOut := by
    ext u
    constructor
    · intro hu
      rcases le_total (plTorusDist u) (39 / 128) with h1 | h1
      · exact Or.inl (Or.inl ⟨hu, h1⟩)
      · rcases le_total (plTorusDist u) (57 / 128) with h2 | h2
        · exact Or.inl (Or.inr ⟨hu, h1, h2⟩)
        · exact Or.inr ⟨hu, h2⟩
    · rintro ((hin | hcore) | hout)
      · exact hin.1
      · exact hcore.1
      · exact hout.1

  let f_ann : R3 → R3 := fun x =>
    if plTorusDist x ≤ 39 / 128 then g_in x
    else if 57 / 128 ≤ plTorusDist x then g_out x
    else f_core x

  have hIn_f : ∀ v ∈ annModelMid, plTorusDist v ≤ 39 / 128 → f_ann v = g_in v := by
    intro v _ hv
    dsimp only [f_ann]
    rw [if_pos hv]

  have hOut_f : ∀ u ∈ annModelMid, 57 / 128 ≤ plTorusDist u → f_ann u = g_out u := by
    intro u _ hu
    have hn : ¬ (plTorusDist u ≤ 39 / 128) := by linarith
    dsimp only [f_ann]
    rw [if_neg hn, if_pos hu]

  have hEqOn_in : Set.EqOn f_ann g_in annModelIn :=
    fun v hv => hIn_f v hv.1 hv.2

  have hEqOn_out : Set.EqOn f_ann g_out annModelOut :=
    fun u hu => hOut_f u hu.1 hu.2

  have hEqOn_core : Set.EqOn f_ann f_core annModelCore := by
    rintro x ⟨hx_mid, hlo, hhi⟩
    dsimp only [f_ann]
    split_ifs with h1 h2
    · exact (hAgree_in x hx_mid (le_antisymm h1 hlo)).symm
    · exact (hAgree_out x hx_mid (le_antisymm hhi h2)).symm
    · rfl

  have hCont_f : ContinuousOn f_ann annModelMid := by
    have h1 : ContinuousOn f_ann annModelIn := hPA_in.2.2.1.congr hEqOn_in
    have h2 : ContinuousOn f_ann annModelCore := hPA_core.2.2.1.congr hEqOn_core
    have h3 : ContinuousOn f_ann annModelOut := hPA_out.2.2.1.congr hEqOn_out
    rw [hMid_union]
    exact (h1.union_of_isClosed h2 hClosed_in hClosed_core).union_of_isClosed
      h3 (hClosed_in.union hClosed_core) hClosed_out

  have hImg_f : f_ann '' annModelMid =
      (g_in '' annModelIn) ∪ (f_core '' annModelCore) ∪ (g_out '' annModelOut) := by
    rw [hMid_union, Set.image_union, Set.image_union,
      hEqOn_in.image_eq, hEqOn_core.image_eq, hEqOn_out.image_eq]

  have hInCoreEq : ∀ v ∈ annModelIn, ∀ w ∈ annModelCore, g_in v = f_core w → v = w := by
    intro v hv w hw hvw
    have hd : plTorusDist v = 39 / 128 := hConf_in v hv ⟨w, hw, hvw.symm⟩
    have hv_core : v ∈ annModelCore := ⟨hv.1, le_of_eq hd.symm, by linarith⟩
    exact hInj_core hv_core hw ((hAgree_in v hv.1 hd).trans hvw)

  have hOutCoreEq : ∀ u ∈ annModelOut, ∀ w ∈ annModelCore, g_out u = f_core w → u = w := by
    intro u hu w hw huw
    have hd : plTorusDist u = 57 / 128 := hConf_out u hu ⟨w, hw, huw.symm⟩
    have hu_core : u ∈ annModelCore := ⟨hu.1, by linarith, le_of_eq hd⟩
    exact hInj_core hu_core hw ((hAgree_out u hu.1 hd).trans huw)

  have hInj_f : Set.InjOn f_ann annModelMid := by
    intro x₁ hx₁ x₂ hx₂ hEq
    rw [hMid_union] at hx₁ hx₂
    rcases hx₁ with (hin₁ | hcore₁) | hout₁ <;> rcases hx₂ with (hin₂ | hcore₂) | hout₂
    · rw [hEqOn_in hin₁, hEqOn_in hin₂] at hEq
      exact hInj_in hin₁ hin₂ hEq
    · rw [hEqOn_in hin₁, hEqOn_core hcore₂] at hEq
      exact hInCoreEq x₁ hin₁ x₂ hcore₂ hEq
    · rw [hEqOn_in hin₁, hEqOn_out hout₂] at hEq
      exfalso
      exact Set.disjoint_left.mp hDisj_io ⟨x₁, hin₁, rfl⟩ ⟨x₂, hout₂, hEq.symm⟩
    · rw [hEqOn_core hcore₁, hEqOn_in hin₂] at hEq
      exact (hInCoreEq x₂ hin₂ x₁ hcore₁ hEq.symm).symm
    · rw [hEqOn_core hcore₁, hEqOn_core hcore₂] at hEq
      exact hInj_core hcore₁ hcore₂ hEq
    · rw [hEqOn_core hcore₁, hEqOn_out hout₂] at hEq
      exact (hOutCoreEq x₂ hout₂ x₁ hcore₁ hEq.symm).symm
    · rw [hEqOn_out hout₁, hEqOn_in hin₂] at hEq
      exfalso
      exact Set.disjoint_left.mp hDisj_io ⟨x₂, hin₂, rfl⟩ ⟨x₁, hout₁, hEq⟩
    · rw [hEqOn_out hout₁, hEqOn_core hcore₂] at hEq
      exact hOutCoreEq x₁ hout₁ x₂ hcore₂ hEq
    · rw [hEqOn_out hout₁, hEqOn_out hout₂] at hEq
      exact hInj_out hout₁ hout₂ hEq

  
  
  
  have hConv3_mem : ∀ {a b c : R3} {α β γ : ℝ},
      0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
      α • a + β • b + γ • c ∈ annTriSet (a, b, c) := by
    intro a b c α β γ hα hβ hγ hsum
    have ha_mem : a ∈ annTriSet (a, b, c) := subset_convexHull ℝ _ (by simp)
    have hb_mem : b ∈ annTriSet (a, b, c) := subset_convexHull ℝ _ (by simp)
    have hc_mem : c ∈ annTriSet (a, b, c) := subset_convexHull ℝ _ (by simp)
    by_cases hbc : β + γ = 0
    · have hβ0 : β = 0 := by linarith
      have hγ0 : γ = 0 := by linarith
      have hα1 : α = 1 := by linarith
      rw [hα1, hβ0, hγ0, one_smul, zero_smul, zero_smul, add_zero, add_zero]
      exact ha_mem
    · have hbc_pos : 0 < β + γ := lt_of_le_of_ne (by linarith) (Ne.symm hbc)
      have hbc_ne : β + γ ≠ 0 := ne_of_gt hbc_pos
      let q : R3 := (β / (β + γ)) • b + (γ / (β + γ)) • c
      have hq_mem : q ∈ annTriSet (a, b, c) :=
        convex_convexHull ℝ _ hb_mem hc_mem
          (div_nonneg hβ (le_of_lt hbc_pos))
          (div_nonneg hγ (le_of_lt hbc_pos))
          (by field_simp [hbc_ne])
      have h_eq : α • a + β • b + γ • c = α • a + (β + γ) • q := by
        dsimp only [q]
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hbc_ne,
            mul_div_cancel₀ _ hbc_ne, ← add_assoc]
      rw [h_eq]
      exact convex_convexHull ℝ _ ha_mem hq_mem hα (le_of_lt hbc_pos) (by linarith)

  have hConv3_unpack : ∀ {a b c y : R3},
      y ∈ annTriSet (a, b, c) →
      ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
        y = α • a + β • b + γ • c := by
    intro a b c y hy
    let S : Set R3 := {z : R3 | ∃ α β γ : ℝ,
      0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧ z = α • a + β • b + γ • c}
    have hSub : ({a, b, c} : Set R3) ⊆ S := by
      intro z hz
      rcases hz with rfl | rfl | rfl
      · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by norm_num, by simp⟩
      · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by norm_num, by simp⟩
      · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by norm_num, by simp⟩
    have hConvS : Convex ℝ S := by
      rintro z₁ ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hs₁, rfl⟩
             z₂ ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hs₂, rfl⟩ u v hu hv huv
      refine ⟨u * α₁ + v * α₂, u * β₁ + v * β₂, u * γ₁ + v * γ₂,
        by nlinarith, by nlinarith, by nlinarith, ?_, ?_⟩
      · calc (u * α₁ + v * α₂) + (u * β₁ + v * β₂) + (u * γ₁ + v * γ₂)
            = u * (α₁ + β₁ + γ₁) + v * (α₂ + β₂ + γ₂) := by ring
          _ = u * 1 + v * 1 := by rw [hs₁, hs₂]
          _ = 1 := by linarith
      · module
    exact convexHull_min hSub hConvS hy

  have hZeroDroppedConv3 : ∀ {E : Set R3} {p₀ p₁ p₂ : R3} {α β γ : ℝ},
      0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
      (α ≠ 0 → p₀ ∈ E) → (β ≠ 0 → p₁ ∈ E) → (γ ≠ 0 → p₂ ∈ E) →
      α • p₀ + β • p₁ + γ • p₂ ∈ convexHull ℝ E := by
    intro E p₀ p₁ p₂ α β γ hα hβ hγ hsum hp₀ hp₁ hp₂
    have hne_some : α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0 := by
      by_contra hall
      push_neg at hall
      linarith
    have hE_ne : E.Nonempty := by
      rcases hne_some with h0 | h1 | h2
      · exact ⟨p₀, hp₀ h0⟩
      · exact ⟨p₁, hp₁ h1⟩
      · exact ⟨p₂, hp₂ h2⟩
    obtain ⟨q_def, hq_def⟩ := hE_ne
    let p₀' : R3 := if α = 0 then q_def else p₀
    let p₁' : R3 := if β = 0 then q_def else p₁
    let p₂' : R3 := if γ = 0 then q_def else p₂
    have hSubE : ({p₀', p₁', p₂'} : Set R3) ⊆ E := by
      intro z hz
      rcases hz with rfl | rfl | rfl
      · dsimp only [p₀']; split_ifs with h0; exact hq_def; exact hp₀ h0
      · dsimp only [p₁']; split_ifs with h1; exact hq_def; exact hp₁ h1
      · dsimp only [p₂']; split_ifs with h2; exact hq_def; exact hp₂ h2
    have h0_eq : α • p₀ = α • p₀' := by
      dsimp only [p₀']; split_ifs with h0; rw [h0, zero_smul, zero_smul]; rfl
    have h1_eq : β • p₁ = β • p₁' := by
      dsimp only [p₁']; split_ifs with h1; rw [h1, zero_smul, zero_smul]; rfl
    have h2_eq : γ • p₂ = γ • p₂' := by
      dsimp only [p₂']; split_ifs with h2; rw [h2, zero_smul, zero_smul]; rfl
    rw [h0_eq, h1_eq, h2_eq]
    exact convexHull_mono hSubE (hConv3_mem hα hβ hγ hsum)

  have hTriMemIff : ∀ {a b c y : R3},
      a 1 = 0 → b 1 = 0 → c 1 = 0 →
      0 < annTriDet02 (a, b, c) → y 1 = 0 →
      (y ∈ annTriSet (a, b, c) ↔
        0 ≤ annTriDet02 (a, b, y) ∧
        0 ≤ annTriDet02 (b, c, y) ∧
        0 ≤ annTriDet02 (c, a, y)) := by
    intro a b c y ha1 hb1 hc1 hDt hy1
    constructor
    · intro hy
      obtain ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩ := hConv3_unpack hy
      have h1 : annTriDet02 (a, b, α • a + β • b + γ • c) = γ * annTriDet02 (a, b, c) := by
        have hγ_eq : γ = 1 - α - β := by linarith
        simp only [annTriDet02, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [hγ_eq]; ring
      have h2 : annTriDet02 (b, c, α • a + β • b + γ • c) = α * annTriDet02 (a, b, c) := by
        have hα_eq : α = 1 - β - γ := by linarith
        simp only [annTriDet02, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [hα_eq]; ring
      have h3 : annTriDet02 (c, a, α • a + β • b + γ • c) = β * annTriDet02 (a, b, c) := by
        have hβ_eq : β = 1 - α - γ := by linarith
        simp only [annTriDet02, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [hβ_eq]; ring
      exact ⟨h1 ▸ mul_nonneg hγ (le_of_lt hDt),
             h2 ▸ mul_nonneg hα (le_of_lt hDt),
             h3 ▸ mul_nonneg hβ (le_of_lt hDt)⟩
    · rintro ⟨hd_ab, hd_bc, hd_ca⟩
      let D : ℝ := annTriDet02 (a, b, c)
      have hD_pos : 0 < D := hDt
      have hD_ne : D ≠ 0 := ne_of_gt hD_pos
      let α : ℝ := annTriDet02 (b, c, y) / D
      let β : ℝ := annTriDet02 (c, a, y) / D
      let γ : ℝ := annTriDet02 (a, b, y) / D
      have hα : 0 ≤ α := div_nonneg hd_bc (le_of_lt hD_pos)
      have hβ : 0 ≤ β := div_nonneg hd_ca (le_of_lt hD_pos)
      have hγ : 0 ≤ γ := div_nonneg hd_ab (le_of_lt hD_pos)
      have hsum : α + β + γ = 1 := by
        dsimp only [α, β, γ]
        field_simp [hD_ne]
        dsimp only [D, annTriDet02]
        ring
      have hy_eq : y = α • a + β • b + γ • c := by
        ext i
        fin_cases i
        · change y 0 = α * a 0 + β * b 0 + γ * c 0
          dsimp only [α, β, γ]
          field_simp [hD_ne]
          dsimp only [D, annTriDet02]
          ring
        · change y 1 = α * a 1 + β * b 1 + γ * c 1
          rw [hy1, ha1, hb1, hc1]
          ring
        · change y 2 = α * a 2 + β * b 2 + γ * c 2
          dsimp only [α, β, γ]
          field_simp [hD_ne]
          dsimp only [D, annTriDet02]
          ring
      rw [hy_eq]
      exact hConv3_mem hα hβ hγ hsum

  have hDet_noncollinear : ∀ t : AnnTri3,
      0 < annTriDet02 t → ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) := by
    intro t hDt hCol
    rw [collinear_iff_exists_forall_eq_smul_vadd] at hCol
    rcases hCol with ⟨p₀, v, hMem⟩
    obtain ⟨r₀, hr₀⟩ := hMem t.1 (by simp)
    obtain ⟨r₁, hr₁⟩ := hMem t.2.1 (by simp)
    obtain ⟨r₂, hr₂⟩ := hMem t.2.2 (by simp)
    simp only [vadd_eq_add] at hr₀ hr₁ hr₂
    have h0 : annTriDet02 t = 0 := by
      rw [show annTriDet02 t = annTriDet02 (t.1, t.2.1, t.2.2) from rfl, hr₀, hr₁, hr₂]
      simp only [annTriDet02, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    linarith

  have hLine_collinear : ∀ (p q : R3) (d : AnnTri3),
      p ≠ q → p 1 = 0 → q 1 = 0 →
      d.1 1 = 0 → d.2.1 1 = 0 → d.2.2 1 = 0 →
      annTriDet02 (p, q, d.1) = 0 →
      annTriDet02 (p, q, d.2.1) = 0 →
      annTriDet02 (p, q, d.2.2) = 0 →
      Collinear ℝ ({d.1, d.2.1, d.2.2} : Set R3) := by
    intro p q d hpq hp1 hq1 hd01 hd11 hd21 hdet0 hdet1 hdet2
    have hSq_pos : 0 < (q 0 - p 0) ^ 2 + (q 2 - p 2) ^ 2 := by
      by_contra hle
      have h0_eq : q 0 = p 0 := by nlinarith [sq_nonneg (q 0 - p 0), sq_nonneg (q 2 - p 2)]
      have h2_eq : q 2 = p 2 := by nlinarith [sq_nonneg (q 0 - p 0), sq_nonneg (q 2 - p 2)]
      apply hpq
      ext i
      fin_cases i
      · exact h0_eq.symm
      · exact hp1.trans hq1.symm
      · exact h2_eq.symm
    have hSq_ne : (q 0 - p 0) ^ 2 + (q 2 - p 2) ^ 2 ≠ 0 := ne_of_gt hSq_pos
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨p, q - p, ?_⟩
    intro z hz
    have hz_props : z 1 = 0 ∧ annTriDet02 (p, q, z) = 0 := by
      rcases hz with rfl | rfl | rfl
      · exact ⟨hd01, hdet0⟩
      · exact ⟨hd11, hdet1⟩
      · exact ⟨hd21, hdet2⟩
    have hz1 : z 1 = 0 := hz_props.1
    have hcross : (q 0 - p 0) * (z 2 - p 2) = (q 2 - p 2) * (z 0 - p 0) :=
      sub_eq_zero.mp hz_props.2
    let r : ℝ := ((q 0 - p 0) * (z 0 - p 0) + (q 2 - p 2) * (z 2 - p 2)) /
      ((q 0 - p 0) ^ 2 + (q 2 - p 2) ^ 2)
    refine ⟨r, ?_⟩
    rw [vadd_eq_add]
    ext i
    fin_cases i
    · change z 0 = r * (q 0 - p 0) + p 0
      dsimp only [r]
      field_simp [hSq_ne]
      linear_combination -(q 2 - p 2) * hcross
    · change z 1 = r * (q 1 - p 1) + p 1
      rw [hz1, hp1, hq1]
      ring
    · change z 2 = r * (q 2 - p 2) + p 2
      dsimp only [r]
      field_simp [hSq_ne]
      linear_combination (q 0 - p 0) * hcross

  
  
  
  let uZ : Fin 8 → ℤ × ℤ := fun u =>
    match u.val with
    | 0 => (19, -19)
    | 1 => (19, 19)
    | 2 => (-19, 19)
    | 3 => (-19, -19)
    | 4 => (29, -29)
    | 5 => (29, 29)
    | 6 => (-29, 29)
    | _ => (-29, -29)

  let vK : Fin 8 → R3 := fun u =>
    BraidClosure.mkR3 (2 + ((uZ u).1 : ℝ) / 64) 0 (((uZ u).2 : ℝ) / 64)

  have hvK0 : ∀ u : Fin 8, (vK u) 0 = 2 + ((uZ u).1 : ℝ) / 64 := fun _ => rfl
  have hvK1 : ∀ u : Fin 8, (vK u) 1 = 0 := fun _ => rfl
  have hvK2 : ∀ u : Fin 8, (vK u) 2 = ((uZ u).2 : ℝ) / 64 := fun _ => rfl

  have hInj_uZ : Function.Injective uZ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only [uZ] at hij <;> first | rfl | nomatch hij

  have hInj_vK : Function.Injective vK := by
    intro i j hij
    have h0 : 2 + ((uZ i).1 : ℝ) / 64 = 2 + ((uZ j).1 : ℝ) / 64 :=
      congr_arg (fun x : R3 => x 0) hij
    have h2 : ((uZ i).2 : ℝ) / 64 = ((uZ j).2 : ℝ) / 64 :=
      congr_arg (fun x : R3 => x 2) hij
    have h1_int : (uZ i).1 = (uZ j).1 := by
      have hr : ((uZ i).1 : ℝ) = ((uZ j).1 : ℝ) := by linarith
      exact_mod_cast hr
    have h2_int : (uZ i).2 = (uZ j).2 := by
      have hr : ((uZ i).2 : ℝ) = ((uZ j).2 : ℝ) := by linarith
      exact_mod_cast hr
    exact hInj_uZ (Prod.ext h1_int h2_int)

  let triIdx : Fin 8 → Fin 8 × Fin 8 × Fin 8 := fun r =>
    match r.val with
    | 0 => (0, 4, 5)
    | 1 => (0, 5, 1)
    | 2 => (1, 5, 6)
    | 3 => (1, 6, 2)
    | 4 => (2, 6, 7)
    | 5 => (2, 7, 3)
    | 6 => (3, 7, 4)
    | _ => (3, 4, 0)

  let idxK : List (Fin 8 × Fin 8 × Fin 8) := (List.finRange 8).map triIdx
  let mapTri : (Fin 8 × Fin 8 × Fin 8) → AnnTri3 := fun q => (vK q.1, vK q.2.1, vK q.2.2)
  let K_mid₀ : List AnnTri3 := idxK.map mapTri

  have hInj_mapTri : Function.Injective mapTri := by
    rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
    dsimp only [mapTri] at h
    injection h with ha hbc
    injection hbc with hb hc
    rw [hInj_vK ha, hInj_vK hb, hInj_vK hc]

  have hNodup_idxK : idxK.Nodup := by
    dsimp only [idxK, triIdx]
    decide

  have hNodup_Kmid0 : K_mid₀.Nodup := hNodup_idxK.map hInj_mapTri

  have hNodup_edges0 : (annDirEdges K_mid₀).Nodup := by
    have hInj_pair : Function.Injective (Prod.map vK vK) :=
      fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => Prod.ext (hInj_vK (congr_arg Prod.fst h))
        (hInj_vK (congr_arg Prod.snd h))
    have hEq_edges : ∀ L : List (Fin 8 × Fin 8 × Fin 8),
        annDirEdges (L.map mapTri) =
          (L.flatMap fun q => [(q.1, q.2.1), (q.2.1, q.2.2), (q.2.2, q.1)]).map
            (Prod.map vK vK) := by
      intro L
      induction L with
      | nil => rfl
      | cons q rest ih =>
        simp only [List.map_cons, annDirEdges, List.flatMap_cons, List.map_append]
        rw [← ih]
        rfl
    have hNodup_idxE :
        (idxK.flatMap fun q => [(q.1, q.2.1), (q.2.1, q.2.2), (q.2.2, q.1)]).Nodup := by
      dsimp only [idxK, triIdx]
      decide
    dsimp only [K_mid₀]
    rw [hEq_edges idxK]
    exact hNodup_idxE.map hInj_pair

  have hDet_Kmid0_idx : ∀ r : Fin 8, 0 < annTriDet02 (mapTri (triIdx r)) := by
    intro r
    fin_cases r <;>
      (simp only [mapTri, triIdx, annTriDet02, hvK0, hvK2, uZ]; norm_num)

  have hDet_Kmid0 : ∀ t ∈ K_mid₀, 0 < annTriDet02 t := by
    intro t ht
    rcases List.mem_map.mp ht with ⟨q, hq, rfl⟩
    rcases List.mem_map.mp hq with ⟨r, _, rfl⟩
    exact hDet_Kmid0_idx r

  
  let rotVec90 : ℕ → ℤ × ℤ → ℤ × ℤ := fun k p =>
    match k with
    | 0 => p
    | 1 => (-p.2, p.1)
    | 2 => (-p.1, -p.2)
    | _ => (p.2, -p.1)

  let baseSep : ℕ → ℕ → ℤ × ℤ × ℤ := fun b d =>
    if b = 0 then
      match d with
      | 1 => (-24, 5, -551)
      | 2 => (-1, 1, 0)
      | 3 => (-11, 9, -50)
      | 4 => (-1, 0, 0)
      | 5 => (-1, 0, 0)
      | 6 => (-9, -11, 58)
      | 7 => (-1, -1, 0)
      | _ => (0, 0, 0)
    else
      match d with
      | 0 => (24, -5, 551)
      | 2 => (-1, 1, 0)
      | 3 => (-11, 9, -38)
      | 4 => (-1, 0, 0)
      | 5 => (-1, 0, 0)
      | 6 => (-9, -11, 50)
      | 7 => (-9, -11, 38)
      | _ => (0, 0, 0)

  let sepVec : Fin 8 → Fin 8 → ℤ × ℤ × ℤ := fun r s =>
    let k := r.val / 2
    let b := r.val % 2
    let d := (s.val + 8 - 2 * k) % 8
    let base := baseSep b d
    let w := rotVec90 k (base.1, base.2.1)
    (w.1, w.2, base.2.2)

  let triVertList : Fin 8 → List (Fin 8) := fun r =>
    let q := triIdx r
    [q.1, q.2.1, q.2.2]

  have hSepZ : ∀ r s : Fin 8, r ≠ s →
      let wc := sepVec r s
      (∀ u ∈ triVertList r, wc.1 * (uZ u).1 + wc.2.1 * (uZ u).2 ≤ wc.2.2) ∧
      (∀ u ∈ triVertList s, wc.2.2 ≤ wc.1 * (uZ u).1 + wc.2.1 * (uZ u).2) ∧
      (∀ u ∈ triVertList r,
        wc.1 * (uZ u).1 + wc.2.1 * (uZ u).2 = wc.2.2 → u ∈ triVertList s) := by
    intro r s hne
    fin_cases r <;> fin_cases s <;>
      first
      | exact absurd rfl hne
      | (dsimp only [sepVec, baseSep, rotVec90, triVertList, triIdx, uZ]; decide)

  have hHull_Kmid0 : ∀ t₁ ∈ K_mid₀, ∀ t₂ ∈ K_mid₀,
      annTriSet t₁ ∩ annTriSet t₂ =
        convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3)) := by
    intro t₁ ht₁ t₂ ht₂
    refine Set.Subset.antisymm ?_ (fun y hy =>
      ⟨convexHull_mono Set.inter_subset_left hy, convexHull_mono Set.inter_subset_right hy⟩)
    rcases List.mem_map.mp ht₁ with ⟨q₁, hq₁, rfl⟩
    rcases List.mem_map.mp hq₁ with ⟨r, _, rfl⟩
    rcases List.mem_map.mp ht₂ with ⟨q₂, hq₂, rfl⟩
    rcases List.mem_map.mp hq₂ with ⟨s, _, rfl⟩
    by_cases hrs : r = s
    · subst hrs
      rw [Set.inter_self, Set.inter_self]
      exact Set.Subset.rfl
    · obtain ⟨hLe_r, hGe_s, hZero_rs⟩ := hSepZ r s hrs
      let wc := sepVec r s
      let ℓ : R3 → ℝ := fun y =>
        (wc.1 : ℝ) * (64 * (y 0 - 2)) + (wc.2.1 : ℝ) * (64 * y 2) - (wc.2.2 : ℝ)
      have hℓ_vK : ∀ u : Fin 8,
          ℓ (vK u) = ((wc.1 * (uZ u).1 + wc.2.1 * (uZ u).2 - wc.2.2 : ℤ) : ℝ) := by
        intro u
        dsimp only [ℓ]
        rw [hvK0, hvK2]
        push_cast
        ring
      have hℓ_aff : ∀ {p₀ p₁ p₂ : R3} {α β γ : ℝ}, α + β + γ = 1 →
          ℓ (α • p₀ + β • p₁ + γ • p₂) = α * ℓ p₀ + β * ℓ p₁ + γ * ℓ p₂ := by
        intro p₀ p₁ p₂ α β γ hsum
        have hγ_eq : γ = 1 - α - β := by linarith
        dsimp only [ℓ]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [hγ_eq]
        ring
      have hVert_le : ∀ u ∈ triVertList r, ℓ (vK u) ≤ 0 := by
        intro u hu
        rw [hℓ_vK]
        have hz : wc.1 * (uZ u).1 + wc.2.1 * (uZ u).2 - wc.2.2 ≤ 0 :=
          sub_nonpos.mpr (hLe_r u hu)
        exact_mod_cast hz
      have hVert_ge : ∀ u ∈ triVertList s, 0 ≤ ℓ (vK u) := by
        intro u hu
        rw [hℓ_vK]
        have hz : 0 ≤ wc.1 * (uZ u).1 + wc.2.1 * (uZ u).2 - wc.2.2 :=
          sub_nonneg.mpr (hGe_s u hu)
        exact_mod_cast hz
      rintro y ⟨hy_r, hy_s⟩
      have hℓ_y_nonneg : 0 ≤ ℓ y := by
        obtain ⟨α', β', γ', hα', hβ', hγ', hs', rfl⟩ := hConv3_unpack hy_s
        dsimp only [mapTri] at *
        rw [hℓ_aff hs']
        have h0 : 0 ≤ ℓ (vK (triIdx s).1) := hVert_ge _ (by simp [triVertList])
        have h1 : 0 ≤ ℓ (vK (triIdx s).2.1) := hVert_ge _ (by simp [triVertList])
        have h2 : 0 ≤ ℓ (vK (triIdx s).2.2) := hVert_ge _ (by simp [triVertList])
        nlinarith
      obtain ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩ := hConv3_unpack hy_r
      dsimp only [mapTri] at hℓ_y_nonneg ⊢
      rw [hℓ_aff hsum] at hℓ_y_nonneg
      let u₀ := (triIdx r).1
      let u₁ := (triIdx r).2.1
      let u₂ := (triIdx r).2.2
      have hl0 : ℓ (vK u₀) ≤ 0 := hVert_le u₀ (by simp [triVertList, u₀])
      have hl1 : ℓ (vK u₁) ≤ 0 := hVert_le u₁ (by simp [triVertList, u₁])
      have hl2 : ℓ (vK u₂) ≤ 0 := hVert_le u₂ (by simp [triVertList, u₂])
      have hm0 : α * ℓ (vK u₀) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα hl0
      have hm1 : β * ℓ (vK u₁) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hβ hl1
      have hm2 : γ * ℓ (vK u₂) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hγ hl2
      have hz0 : α * ℓ (vK u₀) = 0 := by linarith
      have hz1 : β * ℓ (vK u₁) = 0 := by linarith
      have hz2 : γ * ℓ (vK u₂) = 0 := by linarith
      have hMem_s : ∀ u ∈ triVertList r, ℓ (vK u) = 0 →
          vK u ∈ ({(mapTri (triIdx s)).1, (mapTri (triIdx s)).2.1,
            (mapTri (triIdx s)).2.2} : Set R3) := by
        intro u hu hzero
        rw [hℓ_vK] at hzero
        have hz_int : wc.1 * (uZ u).1 + wc.2.1 * (uZ u).2 - wc.2.2 = 0 := by
          exact_mod_cast hzero
        have hus : u ∈ triVertList s := hZero_rs u hu (sub_eq_zero.mp hz_int)
        simp only [triVertList, List.mem_cons, List.not_mem_nil, or_false] at hus
        rcases hus with h | h | h <;> rw [h] <;> simp [mapTri]
      refine hZeroDroppedConv3 hα hβ hγ hsum ?_ ?_ ?_
      · intro hα_ne
        have hl0_eq : ℓ (vK u₀) = 0 := (mul_eq_zero.mp hz0).resolve_left hα_ne
        exact ⟨by simp [mapTri, u₀], hMem_s u₀ (by simp [triVertList, u₀]) hl0_eq⟩
      · intro hβ_ne
        have hl1_eq : ℓ (vK u₁) = 0 := (mul_eq_zero.mp hz1).resolve_left hβ_ne
        exact ⟨by simp [mapTri, u₁], hMem_s u₁ (by simp [triVertList, u₁]) hl1_eq⟩
      · intro hγ_ne
        have hl2_eq : ℓ (vK u₂) = 0 := (mul_eq_zero.mp hz2).resolve_left hγ_ne
        exact ⟨by simp [mapTri, u₂], hMem_s u₂ (by simp [triVertList, u₂]) hl2_eq⟩

  
  have hDecTrue : ∀ (P : Prop) (inst : Decidable P), (@decide P inst = true) ↔ P := by
    intro P inst
    by_cases h : P
    · rw [@decide_eq_true P inst h]
      simp [h]
    · rw [@decide_eq_false P inst h]
      simp [h]

  have hFilterMap_optMap : ∀ {α β γ : Type} (f : β → γ) (g : α → Option β) (L : List α),
      L.filterMap (fun a => (g a).map f) = (L.filterMap g).map f := by
    intro α β γ f g L
    induction L with
    | nil => rfl
    | cons a rest ih =>
      cases hga : g a with
      | none => simp [List.filterMap_cons, hga, ih]
      | some b => simp [List.filterMap_cons, hga, ih]

  let usIdx : Fin 8 → List (Fin 8) := fun i =>
    match i.val with
    | 0 => [3, 4, 5, 1]
    | 1 => [0, 5, 6, 2]
    | 2 => [1, 6, 7, 3]
    | 3 => [2, 7, 4, 0]
    | 4 => [5, 0, 3, 7]
    | 5 => [6, 1, 0, 4]
    | 6 => [7, 2, 1, 5]
    | _ => [4, 3, 2, 6]

  let idxArrowFn : Fin 8 → (Fin 8 × Fin 8 × Fin 8) → Option (Fin 8 × Fin 8) := fun i q =>
    if decide (i = q.1) then some (q.2.1, q.2.2)
    else if decide (i = q.2.1) then some (q.2.2, q.1)
    else if decide (i = q.2.2) then some (q.1, q.2.1)
    else none

  have hIdxFans : ∀ i : Fin 8,
      (usIdx i).Nodup ∧ i ∉ usIdx i ∧ 2 ≤ (usIdx i).length ∧
      (idxK.filterMap (idxArrowFn i)).Perm
        ((List.finRange ((usIdx i).length - 1)).map fun k =>
          ((usIdx i)[k.val]'(by have := k.isLt; omega),
           (usIdx i)[k.val + 1]'(by have := k.isLt; omega))) := by
    intro i
    fin_cases i <;>
      (dsimp only [usIdx, idxK, triIdx, idxArrowFn];
       refine ⟨by decide, by decide, by decide, by decide⟩)

  have hFans_Kmid0 : ∀ v ∈ annSurfVerts K_mid₀, IsValidVertexFan (annLinkArrows K_mid₀ v) v := by
    intro v hv
    have hv_ex : ∃ i : Fin 8, v = vK i := by
      unfold annSurfVerts at hv
      have hv_flat : v ∈ K_mid₀.flatMap (fun t => [t.1, t.2.1, t.2.2]) := by
        simpa only [List.mem_dedup] using hv
      rcases List.mem_flatMap.mp hv_flat with ⟨t, ht, hvt⟩
      rcases List.mem_map.mp ht with ⟨q, _, rfl⟩
      simp only [mapTri, List.mem_cons, List.not_mem_nil, or_false] at hvt
      rcases hvt with rfl | rfl | rfl
      · exact ⟨q.1, rfl⟩
      · exact ⟨q.2.1, rfl⟩
      · exact ⟨q.2.2, rfl⟩
    rcases hv_ex with ⟨i, rfl⟩
    obtain ⟨hNod_i, hNotMem_i, hLen_i, hPerm_i⟩ := hIdxFans i
    have hArrows_eq : annLinkArrows K_mid₀ (vK i) =
        (idxK.filterMap (idxArrowFn i)).map (Prod.map vK vK) := by
      dsimp only [annLinkArrows, K_mid₀]
      rw [List.filterMap_map]
      have hFunEq :
          ((fun t : AnnTri3 =>
              if @decide (vK i = t.1) (Classical.propDecidable _) then some (t.2.1, t.2.2)
              else if @decide (vK i = t.2.1) (Classical.propDecidable _) then some (t.2.2, t.1)
              else if @decide (vK i = t.2.2) (Classical.propDecidable _) then some (t.1, t.2.1)
              else none) ∘ mapTri) =
          (fun q => (idxArrowFn i q).map (Prod.map vK vK)) := by
        funext q
        dsimp only [Function.comp, mapTri, idxArrowFn]
        simp only [hDecTrue, hInj_vK.eq_iff]
        split_ifs <;> rfl
      rw [hFunEq]
      exact hFilterMap_optMap (Prod.map vK vK) (idxArrowFn i) idxK
    let us : List R3 := (usIdx i).map vK
    refine ⟨us, hNod_i.map hInj_vK, ?_, Or.inr ⟨by rw [List.length_map]; exact hLen_i, ?_⟩⟩
    · intro hmem
      rcases List.mem_map.mp hmem with ⟨j, hj, hij⟩
      exact hNotMem_i (hInj_vK hij ▸ hj)
    · rw [hArrows_eq]
      refine (hPerm_i.map (Prod.map vK vK)).trans ?_
      have hListEq :
          ((List.finRange ((usIdx i).length - 1)).map fun k =>
            ((usIdx i)[k.val]'(by have := k.isLt; omega),
             (usIdx i)[k.val + 1]'(by have := k.isLt; omega))).map (Prod.map vK vK) =
          (List.finRange (us.length - 1)).map fun k =>
            (us[k.val]'(by have := k.isLt; omega),
             us[k.val + 1]'(by have := k.isLt; omega)) := by
        refine List.ext_getElem ?_ ?_
        · simp [us]
        · intro n hn₁ hn₂
          simp [us, Prod.map]
      rw [hListEq]

  have hOri_Kmid0 : IsOrientedTriSurf2 K_mid₀ :=
    ⟨hNodup_Kmid0, hNodup_edges0,
     fun t ht => hDet_noncollinear t (hDet_Kmid0 t ht),
     hHull_Kmid0, hFans_Kmid0⟩

  have hvK0_sub : ∀ u : Fin 8, (vK u) 0 - 2 = ((uZ u).1 : ℝ) / 64 := by
    intro u; rw [hvK0]; ring

  have hCarr_Kmid0 : annSurfCarrier K_mid₀ = annModelMid := by
    rw [hMid_eq]
    refine Set.Subset.antisymm ?_ ?_
    · rintro y ⟨t, ht, hyt⟩
      rcases List.mem_map.mp ht with ⟨q, hq, rfl⟩
      rcases List.mem_map.mp hq with ⟨r, _, rfl⟩
      obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hy_eq⟩ := hConv3_unpack hyt
      have hc0 : y 0 - 2 =
          α * (((uZ (triIdx r).1).1 : ℝ) / 64) +
          β * (((uZ (triIdx r).2.1).1 : ℝ) / 64) +
          γ * (((uZ (triIdx r).2.2).1 : ℝ) / 64) := by
        have hγ_eq : γ = 1 - α - β := by linarith
        rw [hy_eq]
        dsimp only [mapTri]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hvK0]
        rw [hγ_eq]
        ring
      have hc1 : y 1 = 0 := by
        rw [hy_eq]
        dsimp only [mapTri]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hvK1]
        ring
      have hc2 : y 2 =
          α * (((uZ (triIdx r).1).2 : ℝ) / 64) +
          β * (((uZ (triIdx r).2.1).2 : ℝ) / 64) +
          γ * (((uZ (triIdx r).2.2).2 : ℝ) / 64) := by
        rw [hy_eq]
        dsimp only [mapTri]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hvK2]
      fin_cases r
      · dsimp only [triIdx, uZ] at hc0 hc2; norm_num at hc0 hc2
        exact ⟨le_trans (by linarith : (19 / 64 : ℝ) ≤ y 0 - 2)
                 (le_trans (le_abs_self _) (le_max_left _ _)),
               max_le (abs_le.mpr ⟨by linarith, by linarith⟩)
                 (abs_le.mpr ⟨by linarith, by linarith⟩), hc1⟩
      · dsimp only [triIdx, uZ] at hc0 hc2; norm_num at hc0 hc2
        exact ⟨le_trans (by linarith : (19 / 64 : ℝ) ≤ y 0 - 2)
                 (le_trans (le_abs_self _) (le_max_left _ _)),
               max_le (abs_le.mpr ⟨by linarith, by linarith⟩)
                 (abs_le.mpr ⟨by linarith, by linarith⟩), hc1⟩
      · dsimp only [triIdx, uZ] at hc0 hc2; norm_num at hc0 hc2
        exact ⟨le_trans (by linarith : (19 / 64 : ℝ) ≤ y 2)
                 (le_trans (le_abs_self _) (le_max_right _ _)),
               max_le (abs_le.mpr ⟨by linarith, by linarith⟩)
                 (abs_le.mpr ⟨by linarith, by linarith⟩), hc1⟩
      · dsimp only [triIdx, uZ] at hc0 hc2; norm_num at hc0 hc2
        exact ⟨le_trans (by linarith : (19 / 64 : ℝ) ≤ y 2)
                 (le_trans (le_abs_self _) (le_max_right _ _)),
               max_le (abs_le.mpr ⟨by linarith, by linarith⟩)
                 (abs_le.mpr ⟨by linarith, by linarith⟩), hc1⟩
      · dsimp only [triIdx, uZ] at hc0 hc2; norm_num at hc0 hc2
        exact ⟨le_trans (by linarith : (19 / 64 : ℝ) ≤ -(y 0 - 2))
                 (le_trans (neg_le_abs _) (le_max_left _ _)),
               max_le (abs_le.mpr ⟨by linarith, by linarith⟩)
                 (abs_le.mpr ⟨by linarith, by linarith⟩), hc1⟩
      · dsimp only [triIdx, uZ] at hc0 hc2; norm_num at hc0 hc2
        exact ⟨le_trans (by linarith : (19 / 64 : ℝ) ≤ -(y 0 - 2))
                 (le_trans (neg_le_abs _) (le_max_left _ _)),
               max_le (abs_le.mpr ⟨by linarith, by linarith⟩)
                 (abs_le.mpr ⟨by linarith, by linarith⟩), hc1⟩
      · dsimp only [triIdx, uZ] at hc0 hc2; norm_num at hc0 hc2
        exact ⟨le_trans (by linarith : (19 / 64 : ℝ) ≤ -y 2)
                 (le_trans (neg_le_abs _) (le_max_right _ _)),
               max_le (abs_le.mpr ⟨by linarith, by linarith⟩)
                 (abs_le.mpr ⟨by linarith, by linarith⟩), hc1⟩
      · dsimp only [triIdx, uZ] at hc0 hc2; norm_num at hc0 hc2
        exact ⟨le_trans (by linarith : (19 / 64 : ℝ) ≤ -y 2)
                 (le_trans (neg_le_abs _) (le_max_right _ _)),
               max_le (abs_le.mpr ⟨by linarith, by linarith⟩)
                 (abs_le.mpr ⟨by linarith, by linarith⟩), hc1⟩
    · rintro u ⟨hlo, hhi, hu1⟩
      have hMemIdx : ∀ r : Fin 8, mapTri (triIdx r) ∈ K_mid₀ := fun r =>
        List.mem_map.mpr ⟨triIdx r, List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩, rfl⟩
      have h0_abs : |u 0 - 2| ≤ 29 / 64 := le_trans (le_max_left _ _) hhi
      have h2_abs : |u 2| ≤ 29 / 64 := le_trans (le_max_right _ _) hhi
      have hd0 : 0 < annTriDet02 (vK 0, vK 4, vK 5) := hDet_Kmid0_idx 0
      have hd1 : 0 < annTriDet02 (vK 0, vK 5, vK 1) := hDet_Kmid0_idx 1
      have hd2 : 0 < annTriDet02 (vK 1, vK 5, vK 6) := hDet_Kmid0_idx 2
      have hd3 : 0 < annTriDet02 (vK 1, vK 6, vK 2) := hDet_Kmid0_idx 3
      have hd4 : 0 < annTriDet02 (vK 2, vK 6, vK 7) := hDet_Kmid0_idx 4
      have hd5 : 0 < annTriDet02 (vK 2, vK 7, vK 3) := hDet_Kmid0_idx 5
      have hd6 : 0 < annTriDet02 (vK 3, vK 7, vK 4) := hDet_Kmid0_idx 6
      have hd7 : 0 < annTriDet02 (vK 3, vK 4, vK 0) := hDet_Kmid0_idx 7
      rcases max_choice (|u 0 - 2|) (|u 2|) with hch | hch
      · rcases le_abs.mp (hch ▸ hlo) with hpos | hneg
        · 
          have hu2_bds : -(u 0 - 2) ≤ u 2 ∧ u 2 ≤ u 0 - 2 :=
            abs_le.mp (le_trans (hch ▸ le_max_right _ _)
              (le_of_eq (abs_of_nonneg (by linarith))))
          have hu0_hi : u 0 - 2 ≤ 29 / 64 := (abs_le.mp h0_abs).2
          rcases le_total (annTriDet02 (vK 0, vK 5, u)) 0 with hdiag | hdiag
          · refine ⟨mapTri (triIdx 0), hMemIdx 0, ?_⟩
            change u ∈ annTriSet (vK 0, vK 4, vK 5)
            refine (hTriMemIff (hvK1 0) (hvK1 4) (hvK1 5) hd0 hu1).mpr
              ⟨?_, ?_, by rw [hDet_swap]; linarith⟩
            · dsimp only [annTriDet02]; rw [hvK0, hvK0, hvK2, hvK2]; dsimp only [uZ]; norm_num; linarith
            · dsimp only [annTriDet02]; rw [hvK0, hvK0, hvK2, hvK2]; dsimp only [uZ]; norm_num; linarith
          · refine ⟨mapTri (triIdx 1), hMemIdx 1, ?_⟩
            change u ∈ annTriSet (vK 0, vK 5, vK 1)
            refine (hTriMemIff (hvK1 0) (hvK1 5) (hvK1 1) hd1 hu1).mpr ⟨hdiag, ?_, ?_⟩
            · dsimp only [annTriDet02]; rw [hvK0, hvK0, hvK2, hvK2]; dsimp only [uZ]; norm_num; linarith
            · dsimp only [annTriDet02]; rw [hvK0, hvK0, hvK2, hvK2]; dsimp only [uZ]; norm_num; linarith
        · 
          have hu2_bds : u 0 - 2 ≤ u 2 ∧ u 2 ≤ -(u 0 - 2) := by
            have h := abs_le.mp (le_trans (hch ▸ le_max_right _ _)
              (le_of_eq (abs_of_nonpos (by linarith))))
            exact ⟨by linarith [h.1], h.2⟩
          have hu0_lo : -(29 / 64 : ℝ) ≤ u 0 - 2 := (abs_le.mp h0_abs).1
          rcases le_total (annTriDet02 (vK 2, vK 7, u)) 0 with hdiag | hdiag
          · refine ⟨mapTri (triIdx 4), hMemIdx 4, ?_⟩
            change u ∈ annTriSet (vK 2, vK 6, vK 7)
            refine (hTriMemIff (hvK1 2) (hvK1 6) (hvK1 7) hd4 hu1).mpr
              ⟨?_, ?_, by rw [hDet_swap]; linarith⟩
            · dsimp only [annTriDet02]; rw [hvK0, hvK0, hvK2, hvK2]; dsimp only [uZ]; norm_num; linarith
            · dsimp only [annTriDet02]; rw [hvK0, hvK0, hvK2, hvK2]; dsimp only [uZ]; norm_num; linarith
          · refine ⟨mapTri (triIdx 5), hMemIdx 5, ?_⟩
            change u ∈ annTriSet (vK 2, vK 7, vK 3)
            refine (hTriMemIff (hvK1 2) (hvK1 7) (hvK1 3) hd5 hu1).mpr ⟨hdiag, ?_, ?_⟩
            · dsimp only [annTriDet02]; rw [hvK0, hvK0, hvK2, hvK2]; dsimp only [uZ]; norm_num; linarith
            · dsimp only [annTriDet02]; rw [hvK0, hvK0, hvK2, hvK2]; dsimp only [uZ]; norm_num; linarith
      · rcases le_abs.mp (hch ▸ hlo) with hpos | hneg
        · 
          have hu0_bds : -u 2 ≤ u 0 - 2 ∧ u 0 - 2 ≤ u 2 :=
            abs_le.mp (le_trans (hch ▸ le_max_left _ _)
              (le_of_eq (abs_of_nonneg (by linarith))))
          have hu2_hi : u 2 ≤ 29 / 64 := (abs_le.mp h2_abs).2
          rcases le_total (annTriDet02 (vK 1, vK 6, u)) 0 with hdiag | hdiag
          · refine ⟨mapTri (triIdx 2), hMemIdx 2, ?_⟩
            change u ∈ annTriSet (vK 1, vK 5, vK 6)
            refine (hTriMemIff (hvK1 1) (hvK1 5) (hvK1 6) hd2 hu1).mpr
              ⟨?_, ?_, by rw [hDet_swap]; linarith⟩
            · dsimp only [annTriDet02]; rw [hvK0, hvK0, hvK2, hvK2]; dsimp only [uZ]; norm_num; linarith
            · dsimp only [annTriDet02]; rw [hvK0, hvK0, hvK2, hvK2]; dsimp only [uZ]; norm_num; linarith
          · refine ⟨mapTri (triIdx 3), hMemIdx 3, ?_⟩
            change u ∈ annTriSet (vK 1, vK 6, vK 2)
            refine (hTriMemIff (hvK1 1) (hvK1 6) (hvK1 2) hd3 hu1).mpr ⟨hdiag, ?_, ?_⟩
            · dsimp only [annTriDet02]; rw [hvK0, hvK0, hvK2, hvK2]; dsimp only [uZ]; norm_num; linarith
            · dsimp only [annTriDet02]; rw [hvK0, hvK0, hvK2, hvK2]; dsimp only [uZ]; norm_num; linarith
        · 
          have hu0_bds : u 2 ≤ u 0 - 2 ∧ u 0 - 2 ≤ -u 2 := by
            have h := abs_le.mp (le_trans (hch ▸ le_max_left _ _)
              (le_of_eq (abs_of_nonpos (by linarith))))
            exact ⟨by linarith [h.1], h.2⟩
          have hu2_lo : -(29 / 64 : ℝ) ≤ u 2 := (abs_le.mp h2_abs).1
          rcases le_total (annTriDet02 (vK 3, vK 4, u)) 0 with hdiag | hdiag
          · refine ⟨mapTri (triIdx 6), hMemIdx 6, ?_⟩
            change u ∈ annTriSet (vK 3, vK 7, vK 4)
            refine (hTriMemIff (hvK1 3) (hvK1 7) (hvK1 4) hd6 hu1).mpr
              ⟨?_, ?_, by rw [hDet_swap]; linarith⟩
            · dsimp only [annTriDet02]; rw [hvK0, hvK0, hvK2, hvK2]; dsimp only [uZ]; norm_num; linarith
            · dsimp only [annTriDet02]; rw [hvK0, hvK0, hvK2, hvK2]; dsimp only [uZ]; norm_num; linarith
          · refine ⟨mapTri (triIdx 7), hMemIdx 7, ?_⟩
            change u ∈ annTriSet (vK 3, vK 4, vK 0)
            refine (hTriMemIff (hvK1 3) (hvK1 4) (hvK1 0) hd7 hu1).mpr ⟨hdiag, ?_, ?_⟩
            · dsimp only [annTriDet02]; rw [hvK0, hvK0, hvK2, hvK2]; dsimp only [uZ]; norm_num; linarith
            · dsimp only [annTriDet02]; rw [hvK0, hvK0, hvK2, hvK2]; dsimp only [uZ]; norm_num; linarith

  
  
  
  let e₀ : R3 := BraidClosure.mkR3 1 0 0
  let e₂ : R3 := BraidClosure.mkR3 0 0 1

  have he₀_inner : ∀ y : R3, inner ℝ e₀ y = y 0 := by
    intro y; dsimp only [e₀]; rw [hInner02]; ring

  have he₂_inner : ∀ y : R3, inner ℝ e₂ y = y 2 := by
    intro y; dsimp only [e₂]; rw [hInner02]; ring

  let seamPlanes : List (R3 × ℝ) :=
    [(e₀, 2 + 39 / 128), (e₀, 2 - 39 / 128), (e₂, 39 / 128), (e₂, -(39 / 128)),
     (e₀, 2 + 57 / 128), (e₀, 2 - 57 / 128), (e₂, 57 / 128), (e₂, -(57 / 128))]

  let triPlanes : AnnTri3 → List (R3 × ℝ) := fun t =>
    [edgePlane t.1 t.2.1, edgePlane t.2.1 t.2.2, edgePlane t.2.2 t.1]

  let allZones : List AnnTri3 := domTris_in' ++ domTris_core ++ domTris_out'
  let allPlanes : List (R3 × ℝ) := seamPlanes ++ allZones.flatMap triPlanes
  let domTris : List AnnTri3 := cutSurfByPlanes allPlanes K_mid₀

  obtain ⟨_, hOri_dom, hCarr_dom_raw, _, _, _, hSign_dom⟩ :=
    hCutPlanes allPlanes K_mid₀ hOri_Kmid0
  have hCarr_dom : annSurfCarrier domTris = annModelMid :=
    hCarr_dom_raw.trans hCarr_Kmid0

  have hDom_sub_mid : ∀ d ∈ domTris, annTriSet d ⊆ annModelMid := by
    intro d hd y hy
    rw [← hCarr_dom]
    exact ⟨d, hd, hy⟩

  have hSeamSplit : ∀ d ∈ domTris, ∀ r : ℝ,
      (e₀, 2 + r) ∈ allPlanes → (e₀, 2 - r) ∈ allPlanes →
      (e₂, r) ∈ allPlanes → (e₂, -r) ∈ allPlanes →
      (∀ y ∈ annTriSet d, plTorusDist y ≤ r) ∨
      (∀ y ∈ annTriSet d, r ≤ plTorusDist y) := by
    intro d hd r hp1 hp2 hp3 hp4
    rcases hSign_dom d hd (e₀, 2 + r) hp1 with h1_le | h1_ge
    · rcases hSign_dom d hd (e₀, 2 - r) hp2 with h2_le | h2_ge
      · right
        intro y hy
        have hymid := hDom_sub_mid d hd hy
        rw [hDist_mid y hymid]
        have hy0 : y 0 ≤ 2 - r := by have := h2_le y hy; rwa [he₀_inner] at this
        have habs : r ≤ |y 0 - 2| := by linarith [neg_le_abs (y 0 - 2)]
        exact le_trans habs (le_max_left _ _)
      · rcases hSign_dom d hd (e₂, r) hp3 with h3_le | h3_ge
        · rcases hSign_dom d hd (e₂, -r) hp4 with h4_le | h4_ge
          · right
            intro y hy
            have hymid := hDom_sub_mid d hd hy
            rw [hDist_mid y hymid]
            have hy2 : y 2 ≤ -r := by have := h4_le y hy; rwa [he₂_inner] at this
            have habs : r ≤ |y 2| := by linarith [neg_le_abs (y 2)]
            exact le_trans habs (le_max_right _ _)
          · left
            intro y hy
            have hymid := hDom_sub_mid d hd hy
            rw [hDist_mid y hymid]
            have hy0_hi : y 0 ≤ 2 + r := by have := h1_le y hy; rwa [he₀_inner] at this
            have hy0_lo : 2 - r ≤ y 0 := by have := h2_ge y hy; rwa [he₀_inner] at this
            have hy2_hi : y 2 ≤ r := by have := h3_le y hy; rwa [he₂_inner] at this
            have hy2_lo : -r ≤ y 2 := by have := h4_ge y hy; rwa [he₂_inner] at this
            exact max_le (abs_le.mpr ⟨by linarith, by linarith⟩)
              (abs_le.mpr ⟨hy2_lo, hy2_hi⟩)
        · right
          intro y hy
          have hymid := hDom_sub_mid d hd hy
          rw [hDist_mid y hymid]
          have hy2 : r ≤ y 2 := by have := h3_ge y hy; rwa [he₂_inner] at this
          exact le_trans (le_trans hy2 (le_abs_self _)) (le_max_right _ _)
    · right
      intro y hy
      have hymid := hDom_sub_mid d hd hy
      rw [hDist_mid y hymid]
      have hy0 : 2 + r ≤ y 0 := by have := h1_ge y hy; rwa [he₀_inner] at this
      have habs : r ≤ |y 0 - 2| := by linarith [le_abs_self (y 0 - 2)]
      exact le_trans habs (le_max_left _ _)

  have hZoneParent : ∀ (K_z : List AnnTri3) (X_z : Set R3),
      annSurfCarrier K_z = X_z →
      X_z ⊆ annModelMid →
      (∀ t ∈ K_z, t ∈ allZones ∧ 0 < annTriDet02 t) →
      ∀ d ∈ domTris, annTriSet d ⊆ X_z →
      ∃ t ∈ K_z, annTriSet d ⊆ annTriSet t := by
    intro K_z X_z hCarr_z hSub_z hZone_t d hd hd_sub
    have hNonCol_d : ¬ Collinear ℝ ({d.1, d.2.1, d.2.2} : Set R3) :=
      hOri_dom.2.2.1 d hd
    have hd0_mem : d.1 ∈ annTriSet d := subset_convexHull ℝ _ (by simp)
    have hd1_mem : d.2.1 ∈ annTriSet d := subset_convexHull ℝ _ (by simp)
    have hd2_mem : d.2.2 ∈ annTriSet d := subset_convexHull ℝ _ (by simp)
    have hd01 : d.1 1 = 0 := (hSub_z (hd_sub hd0_mem)).2.2.2
    have hd11 : d.2.1 1 = 0 := (hSub_z (hd_sub hd1_mem)).2.2.2
    have hd21 : d.2.2 1 = 0 := (hSub_z (hd_sub hd2_mem)).2.2.2
    let g_d : R3 := (1 / 3 : ℝ) • d.1 + (1 / 3 : ℝ) • d.2.1 + (1 / 3 : ℝ) • d.2.2
    have hgd_mem : g_d ∈ annTriSet d :=
      hConv3_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hgd_in_K : g_d ∈ annSurfCarrier K_z := hCarr_z.symm ▸ hd_sub hgd_mem
    rcases hgd_in_K with ⟨⟨a, b, c⟩, ht_Kz, hgd_in_t⟩
    obtain ⟨ht_all, hDt⟩ := hZone_t (a, b, c) ht_Kz
    have ht_sub_mid : annTriSet (a, b, c) ⊆ annModelMid := by
      intro y hy
      apply hSub_z
      rw [← hCarr_z]
      exact ⟨(a, b, c), ht_Kz, hy⟩
    have ht01 : a 1 = 0 := (ht_sub_mid (subset_convexHull ℝ _ (by simp))).2.2.2
    have ht11 : b 1 = 0 := (ht_sub_mid (subset_convexHull ℝ _ (by simp))).2.2.2
    have ht21 : c 1 = 0 := (ht_sub_mid (subset_convexHull ℝ _ (by simp))).2.2.2
    have hgd1 : g_d 1 = 0 := (hSub_z (hd_sub hgd_mem)).2.2.2
    obtain ⟨hgd_ab, hgd_bc, hgd_ca⟩ :=
      (hTriMemIff ht01 ht11 ht21 hDt hgd1).mp hgd_in_t
    have hEdgePos : ∀ p q : R3,
        edgePlane p q ∈ allPlanes → p ≠ q → p 1 = 0 → q 1 = 0 →
        0 ≤ annTriDet02 (p, q, g_d) →
        ∀ y ∈ annTriSet d, 0 ≤ annTriDet02 (p, q, y) := by
      intro p q hep_mem hpq hp1 hq1 hgd_nonneg
      have hDet_avg : annTriDet02 (p, q, g_d) =
          (1 / 3 : ℝ) * (annTriDet02 (p, q, d.1) +
            annTriDet02 (p, q, d.2.1) + annTriDet02 (p, q, d.2.2)) := by
        dsimp only [g_d, annTriDet02]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rcases hSign_dom d hd (edgePlane p q) hep_mem with hle | hge
      · exfalso
        have h0_le : annTriDet02 (p, q, d.1) ≤ 0 := by
          have := hle d.1 hd0_mem; linarith [hEdgePlane_eval p q d.1]
        have h1_le : annTriDet02 (p, q, d.2.1) ≤ 0 := by
          have := hle d.2.1 hd1_mem; linarith [hEdgePlane_eval p q d.2.1]
        have h2_le : annTriDet02 (p, q, d.2.2) ≤ 0 := by
          have := hle d.2.2 hd2_mem; linarith [hEdgePlane_eval p q d.2.2]
        have h0_z : annTriDet02 (p, q, d.1) = 0 := by linarith
        have h1_z : annTriDet02 (p, q, d.2.1) = 0 := by linarith
        have h2_z : annTriDet02 (p, q, d.2.2) = 0 := by linarith
        exact hNonCol_d (hLine_collinear p q d hpq hp1 hq1 hd01 hd11 hd21 h0_z h1_z h2_z)
      · intro y hy
        have := hge y hy
        linarith [hEdgePlane_eval p q y]
    have hNe_01 : a ≠ b := by
      intro heq
      have h0 : annTriDet02 (a, b, c) = 0 := by simp [annTriDet02, heq]
      linarith
    have hNe_12 : b ≠ c := by
      intro heq
      have h0 : annTriDet02 (b, c, a) = 0 := by simp [annTriDet02, heq]
      rw [hDet_cyc1] at h0
      linarith
    have hNe_20 : c ≠ a := by
      intro heq
      have h0 : annTriDet02 (c, a, b) = 0 := by simp [annTriDet02, heq]
      rw [hDet_cyc2] at h0
      linarith
    have hep_01 : edgePlane a b ∈ allPlanes :=
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨(a, b, c), ht_all, by simp [triPlanes]⟩)
    have hep_12 : edgePlane b c ∈ allPlanes :=
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨(a, b, c), ht_all, by simp [triPlanes]⟩)
    have hep_20 : edgePlane c a ∈ allPlanes :=
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨(a, b, c), ht_all, by simp [triPlanes]⟩)
    refine ⟨(a, b, c), ht_Kz, ?_⟩
    intro y hy
    have hy1 : y 1 = 0 := (hSub_z (hd_sub hy)).2.2.2
    exact (hTriMemIff ht01 ht11 ht21 hDt hy1).mpr
      ⟨hEdgePos a b hep_01 hNe_01 ht01 ht11 hgd_ab y hy,
       hEdgePos b c hep_12 hNe_12 ht11 ht21 hgd_bc y hy,
       hEdgePos c a hep_20 hNe_20 ht21 ht01 hgd_ca y hy⟩

  have hAff_dom : ∀ d ∈ domTris, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn f_ann A (annTriSet d) := by
    intro d hd
    have hmem_seam : ∀ p ∈ seamPlanes, p ∈ allPlanes :=
      fun p hp => List.mem_append_left _ hp
    rcases hSeamSplit d hd (39 / 128)
        (hmem_seam _ (by simp [seamPlanes])) (hmem_seam _ (by simp [seamPlanes]))
        (hmem_seam _ (by simp [seamPlanes])) (hmem_seam _ (by simp [seamPlanes])) with
      hIn_d | hGe39_d
    · have hd_in : annTriSet d ⊆ annModelIn :=
        fun y hy => ⟨hDom_sub_mid d hd hy, hIn_d y hy⟩
      obtain ⟨t, ht, hsub_dt⟩ := hZoneParent domTris_in' annModelIn hPA_in.2.1
        (fun _ hv => hv.1)
        (fun t ht => ⟨List.mem_append_left _ (List.mem_append_left _ ht), hDet_in t ht⟩)
        d hd hd_in
      obtain ⟨A, hA⟩ := hPA_in.2.2.2 t ht
      exact ⟨A, (hEqOn_in.mono hd_in).trans (hA.mono hsub_dt)⟩
    · rcases hSeamSplit d hd (57 / 128)
          (hmem_seam _ (by simp [seamPlanes])) (hmem_seam _ (by simp [seamPlanes]))
          (hmem_seam _ (by simp [seamPlanes])) (hmem_seam _ (by simp [seamPlanes])) with
        hLe57_d | hOut_d
      · have hd_core : annTriSet d ⊆ annModelCore :=
          fun y hy => ⟨hDom_sub_mid d hd hy, hGe39_d y hy, hLe57_d y hy⟩
        obtain ⟨t, ht, hsub_dt⟩ := hZoneParent domTris_core annModelCore hPA_core.2.1
          (fun _ hv => hv.1)
          (fun t ht => ⟨List.mem_append_left _ (List.mem_append_right _ ht), hDet_core t ht⟩)
          d hd hd_core
        obtain ⟨A, hA⟩ := hPA_core.2.2.2 t ht
        exact ⟨A, (hEqOn_core.mono hd_core).trans (hA.mono hsub_dt)⟩
      · have hd_out : annTriSet d ⊆ annModelOut :=
          fun y hy => ⟨hDom_sub_mid d hd hy, hOut_d y hy⟩
        obtain ⟨t, ht, hsub_dt⟩ := hZoneParent domTris_out' annModelOut hPA_out.2.1
          (fun _ hu => hu.1)
          (fun t ht => ⟨List.mem_append_right _ ht, hDet_out t ht⟩)
          d hd hd_out
        obtain ⟨A, hA⟩ := hPA_out.2.2.2 t ht
        exact ⟨A, (hEqOn_out.mono hd_out).trans (hA.mono hsub_dt)⟩

  exact ⟨domTris, f_ann, ⟨hOri_dom, hCarr_dom, hCont_f, hAff_dom⟩,
    hInj_f, hImg_f, hOut_f, hIn_f⟩


theorem parallelogram_strip_fold_and_three_zone_paste : ∀ (g_in g_out : R3 → R3) (domTris_in' domTris_out' : List AnnTri3)
      (uTris : List Tri2D) (Ψ_sq : ℝ × ℝ → R3)
      (M_in k M_out : ℕ) (s_pts : List ℝ) (x_in' x_out' : ℤ → ℝ),
      let L := M_in + k + M_out + k
      (hMin : 3 ≤ M_in) → (hk : 1 ≤ k) → (hMout : 3 ≤ M_out) →
      IsPAOnTriSurf domTris_in' annModelIn g_in →
      (∀ d ∈ domTris_in', 0 < annTriDet02 d) →
      Set.InjOn g_in annModelIn →
      IsPAOnTriSurf domTris_out' annModelOut g_out →
      (∀ d ∈ domTris_out', 0 < annTriDet02 d) →
      Set.InjOn g_out annModelOut →
      Disjoint (g_in '' annModelIn) (g_out '' annModelOut) →
      (∀ v ∈ annModelIn, g_in v ∈ Ψ_sq '' closedSquare2 1 → plTorusDist v = 39 / 128) →
      (∀ u ∈ annModelOut, g_out u ∈ Ψ_sq '' closedSquare2 1 → plTorusDist u = 57 / 128) →
      IsPosConformingTri2D (closedSquare2 1) uTris →
      ContinuousOn Ψ_sq (closedSquare2 1) →
      (∀ T ∈ uTris, ∃ A : (ℝ × ℝ) →ᵃ[ℝ] R3, Set.EqOn Ψ_sq A (triHull2D T)) →
      (hLen_s : s_pts.length = L + 1) →
      s_pts.head? = some 0 →
      s_pts.getLast? = some 8 →
      StrictMono (fun i : Fin s_pts.length => s_pts[i.val]'i.isLt) →
      StrictMono x_in' →
      (∀ m : ℤ, x_in' (m + (M_in : ℤ)) = x_in' m + 4) →
      (∀ q : ℤ, ∃ m : ℤ, x_in' m = (q : ℝ)) →
      StrictMono x_out' →
      (∀ m : ℤ, x_out' (m + (M_out : ℤ)) = x_out' m + 4) →
      (∀ q : ℤ, ∃ m : ℤ, x_out' m = (q : ℝ)) →
      (∀ j : Fin M_in, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
        let s := (1 - lam) * (s_pts[j.val]'(by have hj := j.isLt; dsimp only [L] at *; omega)) +
                 lam * (s_pts[j.val + 1]'(by have hj := j.isLt; dsimp only [L] at *; omega))
        Ψ_sq (sqPerimParam 1 s) =
          g_in (modelCoreStripMap ((1 - lam) * x_in' (j.val : ℤ) + lam * x_in' ((j.val : ℤ) + 1), 0))) →
      (∀ j : Fin M_out, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
        let idx := M_in + k + M_out - j.val
        let s := (1 - lam) * (s_pts[idx]'(by have hj := j.isLt; dsimp only [idx, L] at *; omega)) +
                 lam * (s_pts[idx - 1]'(by have hj := j.isLt; dsimp only [idx, L] at *; omega))
        Ψ_sq (sqPerimParam 1 s) =
          g_out (modelCoreStripMap ((1 - lam) * x_out' (j.val : ℤ) + lam * x_out' ((j.val : ℤ) + 1), 1))) →
      (∀ p₁ ∈ closedSquare2 1, ∀ p₂ ∈ closedSquare2 1,
        Ψ_sq p₁ = Ψ_sq p₂ ↔
          p₁ = p₂ ∨
          ∃ (i : Fin k) (lam : ℝ), lam ∈ Set.Icc (0 : ℝ) 1 ∧
            let pR := sqPerimParam 1
              ((1 - lam) * (s_pts[M_in + i.val]'(by have hi := i.isLt; dsimp only [L] at *; omega)) +
               lam * (s_pts[M_in + i.val + 1]'(by have hi := i.isLt; dsimp only [L] at *; omega)))
            let pL := sqPerimParam 1
              ((1 - lam) * (s_pts[L - i.val]'(by have hi := i.isLt; dsimp only [L] at *; omega)) +
               lam * (s_pts[L - 1 - i.val]'(by have hi := i.isLt; dsimp only [L] at *; omega)))
            (p₁ = pL ∧ p₂ = pR) ∨ (p₁ = pR ∧ p₂ = pL)) →
      ∃ (domTris : List AnnTri3) (f_ann : R3 → R3),
        IsPAOnTriSurf domTris annModelMid f_ann ∧
        Set.InjOn f_ann annModelMid ∧
        f_ann '' annModelMid =
          (g_in '' annModelIn) ∪ (Ψ_sq '' closedSquare2 1) ∪ (g_out '' annModelOut) ∧
        (∀ u ∈ annModelMid, 57 / 128 ≤ plTorusDist u → f_ann u = g_out u) ∧
        (∀ v ∈ annModelMid, plTorusDist v ≤ 39 / 128 → f_ann v = g_in v) :=
by
  intro g_in g_out domTris_in' domTris_out' uTris Ψ_sq M_in k M_out s_pts x_in' x_out'
    L hMin hk hMout
    hPA_in' hDet_in' hInj_in
    hPA_out' hDet_out' hInj_out
    hDisj_g hSeam_in hSeam_out
    hPos_uTris hCont_Ψsq hAff_Ψsq
    hLen_s hHead_s hLast_s hMono_s
    hMono_xin' hPer_xin' _hSurj_xin'
    hMono_xout' hPer_xout' _hSurj_xout'
    hBot_Ψsq hTop_Ψsq hTwin_Ψsq
  
  
  let jOfInt : ℤ → Fin 4 := fun m =>
    match (m % 4).toNat with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨2, by decide⟩
    | _ => ⟨3, by decide⟩
  have hj_succ : ∀ m : ℤ, jOfInt (m + 1) = nextCornerIdx (jOfInt m) := by
    intro m
    have hcases : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
    rcases hcases with h | h | h | h
    · have h1 : (m + 1) % 4 = 1 := by omega
      dsimp only [jOfInt]; rw [h, h1]; decide
    · have h1 : (m + 1) % 4 = 2 := by omega
      dsimp only [jOfInt]; rw [h, h1]; decide
    · have h1 : (m + 1) % 4 = 3 := by omega
      dsimp only [jOfInt]; rw [h, h1]; decide
    · have h1 : (m + 1) % 4 = 0 := by omega
      dsimp only [jOfInt]; rw [h, h1]; decide
  have hj_per : ∀ (m q : ℤ), jOfInt (m + 4 * q) = jOfInt m := by
    intro m q
    have hmod : (m + 4 * q) % 4 = m % 4 := by omega
    dsimp only [jOfInt]
    rw [hmod]
  have hj_inj : ∀ (m₁ m₂ : ℤ), jOfInt m₁ = jOfInt m₂ → m₁ % 4 = m₂ % 4 := by
    intro m₁ m₂ heq
    have hc1 : m₁ % 4 = 0 ∨ m₁ % 4 = 1 ∨ m₁ % 4 = 2 ∨ m₁ % 4 = 3 := by omega
    have hc2 : m₂ % 4 = 0 ∨ m₂ % 4 = 1 ∨ m₂ % 4 = 2 ∨ m₂ % 4 = 3 := by omega
    rcases hc1 with h1 | h1 | h1 | h1 <;> rcases hc2 with h2 | h2 | h2 | h2 <;>
      (dsimp only [jOfInt] at heq; rw [h1, h2] at heq; first | omega | nomatch heq)
  let mkAff2D : R3 → R3 → R3 → ((ℝ × ℝ) →ᵃ[ℝ] R3) := fun u v c₀ =>
    ((LinearMap.fst ℝ ℝ ℝ).smulRight u + (LinearMap.snd ℝ ℝ ℝ).smulRight v).toAffineMap +
      AffineMap.const ℝ (ℝ × ℝ) c₀
  have hmkAff_apply : ∀ (u v c₀ : R3) (p : ℝ × ℝ),
      mkAff2D u v c₀ p = p.1 • u + p.2 • v + c₀ := fun _ _ _ _ => rfl
  have hmkAff_det : ∀ (u v c₀ : R3) (T : Tri2D),
      annTriDet02 (mkAff2D u v c₀ T.1, mkAff2D u v c₀ T.2.2, mkAff2D u v c₀ T.2.1) =
        -(u 0 * v 2 - u 2 * v 0) * det2D (T.2.1 - T.1) (T.2.2 - T.1) := by
    intro u v c₀ T
    simp only [annTriDet02, det2D, hmkAff_apply, PiLp.add_apply, PiLp.smul_apply,
      Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
    ring
  have hStripAff : ∀ m : ℤ,
      let cellLo : Set (ℝ × ℝ) :=
        {p : ℝ × ℝ | (m : ℝ) ≤ p.1 ∧ p.1 ≤ (m : ℝ) + 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ p.1 - (m : ℝ)}
      let cellHi : Set (ℝ × ℝ) :=
        {p : ℝ × ℝ | (m : ℝ) ≤ p.1 ∧ p.1 ≤ (m : ℝ) + 1 ∧ p.1 - (m : ℝ) ≤ p.2 ∧ p.2 ≤ 1}
      (∃ A_lo : (ℝ × ℝ) →ᵃ[ℝ] R3,
        Set.EqOn modelCoreStripMap A_lo cellLo ∧
        ∀ T : Tri2D, triHull2D T ⊆ cellLo →
          0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
          0 < annTriDet02 (modelCoreStripMap T.1, modelCoreStripMap T.2.2, modelCoreStripMap T.2.1)) ∧
      (∃ A_hi : (ℝ × ℝ) →ᵃ[ℝ] R3,
        Set.EqOn modelCoreStripMap A_hi cellHi ∧
        ∀ T : Tri2D, triHull2D T ⊆ cellHi →
          0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
          0 < annTriDet02 (modelCoreStripMap T.1, modelCoreStripMap T.2.2, modelCoreStripMap T.2.1)) := by
    intro m
    dsimp only
    let j := jOfInt m
    let j1 := nextCornerIdx j
    let u_lo : R3 := modelCoreCornerIn j1 - modelCoreCornerIn j
    let v_lo : R3 := modelCoreCornerOut j1 - modelCoreCornerIn j1
    let c_lo : R3 := (1 + (m : ℝ)) • modelCoreCornerIn j - (m : ℝ) • modelCoreCornerIn j1
    let A_lo := mkAff2D u_lo v_lo c_lo
    let u_hi : R3 := modelCoreCornerOut j1 - modelCoreCornerOut j
    let v_hi : R3 := modelCoreCornerOut j - modelCoreCornerIn j
    let c_hi : R3 := modelCoreCornerIn j + (m : ℝ) • (modelCoreCornerOut j - modelCoreCornerOut j1)
    let A_hi := mkAff2D u_hi v_hi c_hi
    have hEq_lo : Set.EqOn modelCoreStripMap A_lo
        {p : ℝ × ℝ | (m : ℝ) ≤ p.1 ∧ p.1 ≤ (m : ℝ) + 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ p.1 - (m : ℝ)} := by
      rintro p ⟨hp1_lo, hp1_hi, hp2_lo, hp2_hi⟩
      rcases lt_or_eq_of_le hp1_hi with hp1_lt | hp1_eq
      · have hfl : Int.floor p.1 = m := Int.floor_eq_iff.mpr ⟨hp1_lo, hp1_lt⟩
        have hcond : p.2 ≤ p.1 - (Int.floor p.1 : ℝ) := by rw [hfl]; exact hp2_hi
        change (if p.2 ≤ p.1 - (Int.floor p.1 : ℝ) then _ else _) = A_lo p
        rw [if_pos hcond, hmkAff_apply]
        dsimp only [u_lo, v_lo, c_lo]
        change (1 - (p.1 - (Int.floor p.1 : ℝ))) • modelCoreCornerIn (jOfInt (Int.floor p.1)) +
          ((p.1 - (Int.floor p.1 : ℝ)) - p.2) • modelCoreCornerIn (nextCornerIdx (jOfInt (Int.floor p.1))) +
          p.2 • modelCoreCornerOut (nextCornerIdx (jOfInt (Int.floor p.1))) = _
        rw [hfl]
        dsimp only [j, j1]
        module
      · have hp1_cast : p.1 = ((m + 1 : ℤ) : ℝ) := by push_cast; exact hp1_eq
        have hfl : Int.floor p.1 = m + 1 := by rw [hp1_cast, Int.floor_intCast]
        have hs0 : p.1 - (Int.floor p.1 : ℝ) = 0 := by rw [hfl, hp1_cast]; ring
        rcases eq_or_lt_of_le hp2_lo with hp2_zero | hp2_pos
        · have hp2_z : p.2 = 0 := hp2_zero.symm
          have hcond : p.2 ≤ p.1 - (Int.floor p.1 : ℝ) := by linarith
          change (if p.2 ≤ p.1 - (Int.floor p.1 : ℝ) then _ else _) = A_lo p
          rw [if_pos hcond, hmkAff_apply]
          change (1 - (p.1 - (Int.floor p.1 : ℝ))) • modelCoreCornerIn (jOfInt (Int.floor p.1)) +
            ((p.1 - (Int.floor p.1 : ℝ)) - p.2) • modelCoreCornerIn (nextCornerIdx (jOfInt (Int.floor p.1))) +
            p.2 • modelCoreCornerOut (nextCornerIdx (jOfInt (Int.floor p.1))) = _
          rw [hs0, hfl, hj_succ m, hp1_eq, hp2_z]
          dsimp only [u_lo, v_lo, c_lo, j, j1]
          module
        · have hcond : ¬ (p.2 ≤ p.1 - (Int.floor p.1 : ℝ)) := by linarith
          change (if p.2 ≤ p.1 - (Int.floor p.1 : ℝ) then _ else _) = A_lo p
          rw [if_neg hcond, hmkAff_apply]
          change (1 - p.2) • modelCoreCornerIn (jOfInt (Int.floor p.1)) +
            (p.1 - (Int.floor p.1 : ℝ)) • modelCoreCornerOut (nextCornerIdx (jOfInt (Int.floor p.1))) +
            (p.2 - (p.1 - (Int.floor p.1 : ℝ))) • modelCoreCornerOut (jOfInt (Int.floor p.1)) = _
          rw [hs0, hfl, hj_succ m, hp1_eq]
          dsimp only [u_lo, v_lo, c_lo, j, j1]
          module
    have hEq_hi : Set.EqOn modelCoreStripMap A_hi
        {p : ℝ × ℝ | (m : ℝ) ≤ p.1 ∧ p.1 ≤ (m : ℝ) + 1 ∧ p.1 - (m : ℝ) ≤ p.2 ∧ p.2 ≤ 1} := by
      rintro p ⟨hp1_lo, hp1_hi, hp2_lo, hp2_hi⟩
      rcases lt_or_eq_of_le hp1_hi with hp1_lt | hp1_eq
      · have hfl : Int.floor p.1 = m := Int.floor_eq_iff.mpr ⟨hp1_lo, hp1_lt⟩
        rcases eq_or_lt_of_le hp2_lo with hp2_diag | hp2_gt
        · have hp2_eq : p.2 = p.1 - (m : ℝ) := hp2_diag.symm
          have hcond : p.2 ≤ p.1 - (Int.floor p.1 : ℝ) := by rw [hfl, hp2_eq]
          change (if p.2 ≤ p.1 - (Int.floor p.1 : ℝ) then _ else _) = A_hi p
          rw [if_pos hcond, hmkAff_apply]
          change (1 - (p.1 - (Int.floor p.1 : ℝ))) • modelCoreCornerIn (jOfInt (Int.floor p.1)) +
            ((p.1 - (Int.floor p.1 : ℝ)) - p.2) • modelCoreCornerIn (nextCornerIdx (jOfInt (Int.floor p.1))) +
            p.2 • modelCoreCornerOut (nextCornerIdx (jOfInt (Int.floor p.1))) = _
          rw [hfl, hp2_eq]
          dsimp only [u_hi, v_hi, c_hi, j, j1]
          module
        · have hcond : ¬ (p.2 ≤ p.1 - (Int.floor p.1 : ℝ)) := by rw [hfl]; linarith
          change (if p.2 ≤ p.1 - (Int.floor p.1 : ℝ) then _ else _) = A_hi p
          rw [if_neg hcond, hmkAff_apply]
          change (1 - p.2) • modelCoreCornerIn (jOfInt (Int.floor p.1)) +
            (p.1 - (Int.floor p.1 : ℝ)) • modelCoreCornerOut (nextCornerIdx (jOfInt (Int.floor p.1))) +
            (p.2 - (p.1 - (Int.floor p.1 : ℝ))) • modelCoreCornerOut (jOfInt (Int.floor p.1)) = _
          rw [hfl]
          dsimp only [u_hi, v_hi, c_hi, j, j1]
          module
      · have hp2_one : p.2 = 1 := by linarith
        have hp1_cast : p.1 = ((m + 1 : ℤ) : ℝ) := by push_cast; exact hp1_eq
        have hfl : Int.floor p.1 = m + 1 := by rw [hp1_cast, Int.floor_intCast]
        have hs0 : p.1 - (Int.floor p.1 : ℝ) = 0 := by rw [hfl, hp1_cast]; ring
        have hcond : ¬ (p.2 ≤ p.1 - (Int.floor p.1 : ℝ)) := by linarith
        change (if p.2 ≤ p.1 - (Int.floor p.1 : ℝ) then _ else _) = A_hi p
        rw [if_neg hcond, hmkAff_apply]
        change (1 - p.2) • modelCoreCornerIn (jOfInt (Int.floor p.1)) +
          (p.1 - (Int.floor p.1 : ℝ)) • modelCoreCornerOut (nextCornerIdx (jOfInt (Int.floor p.1))) +
          (p.2 - (p.1 - (Int.floor p.1 : ℝ))) • modelCoreCornerOut (jOfInt (Int.floor p.1)) = _
        rw [hs0, hfl, hj_succ m, hp1_eq, hp2_one]
        dsimp only [u_hi, v_hi, c_hi, j, j1]
        module
    have hDet_lo_neg : u_lo 0 * v_lo 2 - u_lo 2 * v_lo 0 < 0 := by
      have hj_fin : ∀ r : Fin 4,
          (modelCoreCornerIn (nextCornerIdx r) - modelCoreCornerIn r) 0 *
            (modelCoreCornerOut (nextCornerIdx r) - modelCoreCornerIn (nextCornerIdx r)) 2 -
          (modelCoreCornerIn (nextCornerIdx r) - modelCoreCornerIn r) 2 *
            (modelCoreCornerOut (nextCornerIdx r) - modelCoreCornerIn (nextCornerIdx r)) 0 < 0 := by
        intro r
        fin_cases r <;>
          (simp only [nextCornerIdx, modelCoreCornerIn, modelCoreCornerOut, stdCorner2,
            PiLp.sub_apply, BraidClosure.mkR3]; norm_num)
      exact hj_fin j
    have hDet_hi_neg : u_hi 0 * v_hi 2 - u_hi 2 * v_hi 0 < 0 := by
      have hj_fin : ∀ r : Fin 4,
          (modelCoreCornerOut (nextCornerIdx r) - modelCoreCornerOut r) 0 *
            (modelCoreCornerOut r - modelCoreCornerIn r) 2 -
          (modelCoreCornerOut (nextCornerIdx r) - modelCoreCornerOut r) 2 *
            (modelCoreCornerOut r - modelCoreCornerIn r) 0 < 0 := by
        intro r
        fin_cases r <;>
          (simp only [nextCornerIdx, modelCoreCornerIn, modelCoreCornerOut, stdCorner2,
            PiLp.sub_apply, BraidClosure.mkR3]; norm_num)
      exact hj_fin j
    refine ⟨⟨A_lo, hEq_lo, ?_⟩, ⟨A_hi, hEq_hi, ?_⟩⟩
    · intro T hSub hDet
      have h1 : T.1 ∈ {p : ℝ × ℝ | (m : ℝ) ≤ p.1 ∧ p.1 ≤ (m : ℝ) + 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ p.1 - (m : ℝ)} :=
        hSub (subset_convexHull ℝ _ (by simp))
      have h2 : T.2.1 ∈ {p : ℝ × ℝ | (m : ℝ) ≤ p.1 ∧ p.1 ≤ (m : ℝ) + 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ p.1 - (m : ℝ)} :=
        hSub (subset_convexHull ℝ _ (by simp))
      have h3 : T.2.2 ∈ {p : ℝ × ℝ | (m : ℝ) ≤ p.1 ∧ p.1 ≤ (m : ℝ) + 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ p.1 - (m : ℝ)} :=
        hSub (subset_convexHull ℝ _ (by simp))
      rw [hEq_lo h1, hEq_lo h3, hEq_lo h2, hmkAff_det]
      nlinarith
    · intro T hSub hDet
      have h1 : T.1 ∈ {p : ℝ × ℝ | (m : ℝ) ≤ p.1 ∧ p.1 ≤ (m : ℝ) + 1 ∧ p.1 - (m : ℝ) ≤ p.2 ∧ p.2 ≤ 1} :=
        hSub (subset_convexHull ℝ _ (by simp))
      have h2 : T.2.1 ∈ {p : ℝ × ℝ | (m : ℝ) ≤ p.1 ∧ p.1 ≤ (m : ℝ) + 1 ∧ p.1 - (m : ℝ) ≤ p.2 ∧ p.2 ≤ 1} :=
        hSub (subset_convexHull ℝ _ (by simp))
      have h3 : T.2.2 ∈ {p : ℝ × ℝ | (m : ℝ) ≤ p.1 ∧ p.1 ≤ (m : ℝ) + 1 ∧ p.1 - (m : ℝ) ≤ p.2 ∧ p.2 ≤ 1} :=
        hSub (subset_convexHull ℝ _ (by simp))
      rw [hEq_hi h1, hEq_hi h3, hEq_hi h2, hmkAff_det]
      nlinarith
  have hStripCont : ContinuousOn modelCoreStripMap {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ 1} := by
    intro p₀ hp₀
    let k_fl : ℤ := Int.floor p₀.1
    let cellLoSet : ℤ → Set (ℝ × ℝ) := fun m =>
      {p : ℝ × ℝ | (m : ℝ) ≤ p.1 ∧ p.1 ≤ (m : ℝ) + 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ p.1 - (m : ℝ)}
    let cellHiSet : ℤ → Set (ℝ × ℝ) := fun m =>
      {p : ℝ × ℝ | (m : ℝ) ≤ p.1 ∧ p.1 ≤ (m : ℝ) + 1 ∧ p.1 - (m : ℝ) ≤ p.2 ∧ p.2 ≤ 1}
    have hCl_lo : ∀ m : ℤ, IsClosed (cellLoSet m) := by
      intro m
      have hEq : cellLoSet m =
          {p : ℝ × ℝ | (m : ℝ) ≤ p.1} ∩ {p : ℝ × ℝ | p.1 ≤ (m : ℝ) + 1} ∩
          {p : ℝ × ℝ | (0 : ℝ) ≤ p.2} ∩ {p : ℝ × ℝ | p.2 ≤ p.1 - (m : ℝ)} := by
        ext p; simp only [cellLoSet, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
      rw [hEq]
      exact (((isClosed_le continuous_const continuous_fst).inter
        (isClosed_le continuous_fst continuous_const)).inter
        (isClosed_le continuous_const continuous_snd)).inter
        (isClosed_le continuous_snd (continuous_fst.sub continuous_const))
    have hCl_hi : ∀ m : ℤ, IsClosed (cellHiSet m) := by
      intro m
      have hEq : cellHiSet m =
          {p : ℝ × ℝ | (m : ℝ) ≤ p.1} ∩ {p : ℝ × ℝ | p.1 ≤ (m : ℝ) + 1} ∩
          {p : ℝ × ℝ | p.1 - (m : ℝ) ≤ p.2} ∩ {p : ℝ × ℝ | p.2 ≤ (1 : ℝ)} := by
        ext p; simp only [cellHiSet, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
      rw [hEq]
      exact (((isClosed_le continuous_const continuous_fst).inter
        (isClosed_le continuous_fst continuous_const)).inter
        (isClosed_le (continuous_fst.sub continuous_const) continuous_snd)).inter
        (isClosed_le continuous_snd continuous_const)
    have hCont_lo : ∀ m : ℤ, ContinuousOn modelCoreStripMap (cellLoSet m) := by
      intro m
      obtain ⟨A_lo, hEq, _⟩ := (hStripAff m).1
      exact A_lo.continuous_of_finiteDimensional.continuousOn.congr hEq
    have hCont_hi : ∀ m : ℤ, ContinuousOn modelCoreStripMap (cellHiSet m) := by
      intro m
      obtain ⟨A_hi, hEq, _⟩ := (hStripAff m).2
      exact A_hi.continuous_of_finiteDimensional.continuousOn.congr hEq
    let X_k : Set (ℝ × ℝ) :=
      (cellLoSet (k_fl - 1) ∪ cellHiSet (k_fl - 1)) ∪ (cellLoSet k_fl ∪ cellHiSet k_fl)
    have hCont_Xk : ContinuousOn modelCoreStripMap X_k :=
      ((hCont_lo (k_fl - 1)).union_of_isClosed (hCont_hi (k_fl - 1)) (hCl_lo (k_fl - 1)) (hCl_hi (k_fl - 1))).union_of_isClosed
        ((hCont_lo k_fl).union_of_isClosed (hCont_hi k_fl) (hCl_lo k_fl) (hCl_hi k_fl))
        ((hCl_lo (k_fl - 1)).union (hCl_hi (k_fl - 1))) ((hCl_lo k_fl).union (hCl_hi k_fl))
    have hp₀_k1 : ((k_fl - 1 : ℤ) : ℝ) < p₀.1 := by
      have hfl : (k_fl : ℝ) ≤ p₀.1 := Int.floor_le p₀.1
      push_cast; linarith
    have hp₀_k2 : p₀.1 < (k_fl : ℝ) + 1 := Int.lt_floor_add_one p₀.1
    let U_k : Set (ℝ × ℝ) := {p : ℝ × ℝ | ((k_fl - 1 : ℤ) : ℝ) < p.1 ∧ p.1 < (k_fl : ℝ) + 1}
    have hOpen_Uk : IsOpen U_k :=
      (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)
    have hSub_Uk : {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ 1} ∩ U_k ⊆ X_k := by
      rintro p ⟨⟨hy0, hy1⟩, hk1, hk2⟩
      rcases le_total p.1 (k_fl : ℝ) with hle | hge
      · left
        have hk1_le : ((k_fl - 1 : ℤ) : ℝ) ≤ p.1 := le_of_lt hk1
        have hk1_hi : p.1 ≤ ((k_fl - 1 : ℤ) : ℝ) + 1 := by push_cast; linarith
        rcases le_total p.2 (p.1 - ((k_fl - 1 : ℤ) : ℝ)) with hd | hd
        · exact Or.inl ⟨hk1_le, hk1_hi, hy0, hd⟩
        · exact Or.inr ⟨hk1_le, hk1_hi, hd, hy1⟩
      · right
        have hk_hi : p.1 ≤ (k_fl : ℝ) + 1 := le_of_lt hk2
        rcases le_total p.2 (p.1 - (k_fl : ℝ)) with hd | hd
        · exact Or.inl ⟨hge, hk_hi, hy0, hd⟩
        · exact Or.inr ⟨hge, hk_hi, hd, hy1⟩
    have hp₀_Xk : p₀ ∈ X_k := hSub_Uk ⟨hp₀, hp₀_k1, hp₀_k2⟩
    exact (hCont_Xk p₀ hp₀_Xk).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (inter_mem_nhdsWithin _ (hOpen_Uk.mem_nhds ⟨hp₀_k1, hp₀_k2⟩)) hSub_Uk)
  let rFn : ℝ → ℝ := fun y => (1 - y) * (39 / 128) + y * (57 / 128)
  let tauFn : ℝ → ℝ → ℝ := fun s y =>
    if y ≤ s then (2 * s - 1 - y) * (39 / 128) + y * (57 / 128)
    else -(1 - y) * (39 / 128) + (2 * s - y) * (57 / 128)
  have hTau_bounds : ∀ s y : ℝ, 0 ≤ s → s < 1 → 0 ≤ y → y ≤ 1 →
      -rFn y ≤ tauFn s y ∧ tauFn s y < rFn y := by
    intro s y hs0 hs1 hy0 hy1
    dsimp only [tauFn, rFn]
    split_ifs with hys
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
  have hTau_mono : ∀ s₁ s₂ y : ℝ, s₁ < s₂ → tauFn s₁ y < tauFn s₂ y := by
    intro s₁ s₂ y hlt
    dsimp only [tauFn]
    split_ifs with h1 h2 h2
    · linarith
    · exfalso; linarith
    · linarith
    · linarith
  have hTau_surj : ∀ y t : ℝ, 0 ≤ y → y ≤ 1 → -rFn y ≤ t → t < rFn y →
      ∃ s : ℝ, 0 ≤ s ∧ s < 1 ∧ tauFn s y = t := by
    intro y t hy0 hy1 ht_lo ht_hi
    dsimp only [rFn] at ht_lo ht_hi
    let t_mid : ℝ := -(1 - y) * (39 / 128) + y * (57 / 128)
    by_cases hlt : t < t_mid
    · refine ⟨(t + (1 - y) * (39 / 128) + y * (57 / 128)) / (57 / 64), ?_, ?_, ?_⟩
      · linarith
      · have hsy : (t + (1 - y) * (39 / 128) + y * (57 / 128)) / (57 / 64) < y := by
          dsimp only [t_mid] at hlt; linarith
        linarith
      · have hsy : (t + (1 - y) * (39 / 128) + y * (57 / 128)) / (57 / 64) < y := by
          dsimp only [t_mid] at hlt; linarith
        dsimp only [tauFn]
        rw [if_neg (not_le.mpr hsy)]
        ring
    · have hge : t_mid ≤ t := not_lt.mp hlt
      refine ⟨(t + (1 + y) * (39 / 128) - y * (57 / 128)) / (39 / 64), ?_, ?_, ?_⟩
      · have hys : y ≤ (t + (1 + y) * (39 / 128) - y * (57 / 128)) / (39 / 64) := by
          dsimp only [t_mid] at hge; linarith
        linarith
      · linarith
      · have hys : y ≤ (t + (1 + y) * (39 / 128) - y * (57 / 128)) / (39 / 64) := by
          dsimp only [t_mid] at hge; linarith
        dsimp only [tauFn]
        rw [if_pos hys]
        ring
  have hCoord : ∀ p : ℝ × ℝ,
      let m := Int.floor p.1
      let s := p.1 - (m : ℝ)
      let j := jOfInt m
      let u := modelCoreStripMap p
      u 1 = 0 ∧
      (j.val = 0 → u 0 - 2 = rFn p.2 ∧ u 2 = tauFn s p.2) ∧
      (j.val = 1 → u 0 - 2 = -tauFn s p.2 ∧ u 2 = rFn p.2) ∧
      (j.val = 2 → u 0 - 2 = -rFn p.2 ∧ u 2 = -tauFn s p.2) ∧
      (j.val = 3 → u 0 - 2 = tauFn s p.2 ∧ u 2 = -rFn p.2) := by
    intro p
    let m := Int.floor p.1
    let s := p.1 - (m : ℝ)
    have hgen : ∀ r : Fin 4,
        let r1 := nextCornerIdx r
        let u : R3 := if p.2 ≤ s then
            (1 - s) • modelCoreCornerIn r + (s - p.2) • modelCoreCornerIn r1 +
              p.2 • modelCoreCornerOut r1
          else
            (1 - p.2) • modelCoreCornerIn r + s • modelCoreCornerOut r1 +
              (p.2 - s) • modelCoreCornerOut r
        u 1 = 0 ∧
        (r.val = 0 → u 0 - 2 = rFn p.2 ∧ u 2 = tauFn s p.2) ∧
        (r.val = 1 → u 0 - 2 = -tauFn s p.2 ∧ u 2 = rFn p.2) ∧
        (r.val = 2 → u 0 - 2 = -rFn p.2 ∧ u 2 = -tauFn s p.2) ∧
        (r.val = 3 → u 0 - 2 = tauFn s p.2 ∧ u 2 = -rFn p.2) := by
      intro r
      fin_cases r <;> by_cases hys : p.2 ≤ s <;>
        (simp only [hys, ↓reduceIte, nextCornerIdx, modelCoreCornerIn, modelCoreCornerOut,
          stdCorner2, rFn, tauFn, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, BraidClosure.mkR3];
         norm_num; constructor <;> ring)
    exact hgen (jOfInt m)
  have hStripRad : ∀ p : ℝ × ℝ, 0 ≤ p.2 → p.2 ≤ 1 →
      modelCoreStripMap p ∈ annModelCore ∧
      plTorusDist (modelCoreStripMap p) = (1 - p.2) * (39 / 128) + p.2 * (57 / 128) := by
    intro p hy0 hy1
    let m := Int.floor p.1
    let s := p.1 - (m : ℝ)
    let j := jOfInt m
    let u := modelCoreStripMap p
    have hs0 : 0 ≤ s := by dsimp only [s]; linarith [Int.floor_le p.1]
    have hs1 : s < 1 := by dsimp only [s]; linarith [Int.lt_floor_add_one p.1]
    obtain ⟨ht_lo, ht_hi⟩ := hTau_bounds s p.2 hs0 hs1 hy0 hy1
    obtain ⟨hu1, hc0, hc1, hc2, hc3⟩ := hCoord p
    have hr_lo : 39 / 128 ≤ rFn p.2 := by dsimp only [rFn]; linarith
    have hr_hi : rFn p.2 ≤ 57 / 128 := by dsimp only [rFn]; linarith
    have hw_bounds : |u 0 - 2| ≤ rFn p.2 ∧ |u 2| ≤ rFn p.2 ∧ rFn p.2 ≤ max (|u 0 - 2|) (|u 2|) := by
      have hj4 : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 := by have := j.isLt; omega
      rcases hj4 with h0 | h1 | h2 | h3
      · obtain ⟨hw0, hw2⟩ := hc0 h0
        refine ⟨by rw [hw0, abs_of_nonneg (by linarith)], abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
        calc rFn p.2 = |u 0 - 2| := by rw [hw0, abs_of_nonneg (by linarith)]
          _ ≤ max (|u 0 - 2|) (|u 2|) := le_max_left _ _
      · obtain ⟨hw0, hw2⟩ := hc1 h1
        refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by rw [hw2, abs_of_nonneg (by linarith)], ?_⟩
        calc rFn p.2 = |u 2| := by rw [hw2, abs_of_nonneg (by linarith)]
          _ ≤ max (|u 0 - 2|) (|u 2|) := le_max_right _ _
      · obtain ⟨hw0, hw2⟩ := hc2 h2
        refine ⟨by rw [hw0, abs_neg, abs_of_nonneg (by linarith)], abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
        calc rFn p.2 = |u 0 - 2| := by rw [hw0, abs_neg, abs_of_nonneg (by linarith)]
          _ ≤ max (|u 0 - 2|) (|u 2|) := le_max_left _ _
      · obtain ⟨hw0, hw2⟩ := hc3 h3
        refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by rw [hw2, abs_neg, abs_of_nonneg (by linarith)], ?_⟩
        calc rFn p.2 = |u 2| := by rw [hw2, abs_neg, abs_of_nonneg (by linarith)]
          _ ≤ max (|u 0 - 2|) (|u 2|) := le_max_right _ _
    have hu0_pos : 0 ≤ u 0 := by linarith [(abs_le.mp hw_bounds.1).1]
    have hmax01 : max (|u 0|) (|u 1|) = u 0 := by
      rw [hu1, abs_zero, abs_of_nonneg hu0_pos, max_eq_left hu0_pos]
    have hdist : plTorusDist u = rFn p.2 := by
      dsimp only [plTorusDist]
      rw [hmax01]
      exact le_antisymm (max_le hw_bounds.1 hw_bounds.2.1) hw_bounds.2.2
    refine ⟨?_, hdist⟩
    refine ⟨⟨⟨⟨by linarith, by linarith⟩, hu0_pos, by rw [hu1, abs_zero]; norm_num⟩,
      by linarith, by linarith, hu1⟩, by linarith, by linarith⟩
  have hStripEq : ∀ p₁ : ℝ × ℝ, 0 ≤ p₁.2 → p₁.2 ≤ 1 →
      ∀ p₂ : ℝ × ℝ, 0 ≤ p₂.2 → p₂.2 ≤ 1 →
        (modelCoreStripMap p₁ = modelCoreStripMap p₂ ↔
          p₁.2 = p₂.2 ∧ ∃ q : ℤ, p₁.1 - p₂.1 = 4 * (q : ℝ)) := by
    intro p₁ hy₁0 hy₁1 p₂ hy₂0 hy₂1
    constructor
    · intro hEq
      have hd1 := (hStripRad p₁ hy₁0 hy₁1).2
      have hd2 := (hStripRad p₂ hy₂0 hy₂1).2
      rw [hEq] at hd1
      have hy_eq : p₁.2 = p₂.2 := by linarith
      refine ⟨hy_eq, ?_⟩
      let m₁ := Int.floor p₁.1
      let s₁ := p₁.1 - (m₁ : ℝ)
      let j₁ := jOfInt m₁
      let m₂ := Int.floor p₂.1
      let s₂ := p₂.1 - (m₂ : ℝ)
      let j₂ := jOfInt m₂
      have hs₁0 : 0 ≤ s₁ := by dsimp only [s₁]; linarith [Int.floor_le p₁.1]
      have hs₁1 : s₁ < 1 := by dsimp only [s₁]; linarith [Int.lt_floor_add_one p₁.1]
      have hs₂0 : 0 ≤ s₂ := by dsimp only [s₂]; linarith [Int.floor_le p₂.1]
      have hs₂1 : s₂ < 1 := by dsimp only [s₂]; linarith [Int.lt_floor_add_one p₂.1]
      obtain ⟨ht₁_lo, ht₁_hi⟩ := hTau_bounds s₁ p₁.2 hs₁0 hs₁1 hy₁0 hy₁1
      obtain ⟨ht₂_lo, ht₂_hi⟩ := hTau_bounds s₂ p₁.2 hs₂0 hs₂1 hy₁0 hy₁1
      have hr_pos : 0 < rFn p₁.2 := by dsimp only [rFn]; linarith
      obtain ⟨_, h1c0, h1c1, h1c2, h1c3⟩ := hCoord p₁
      obtain ⟨_, h2c0, h2c1, h2c2, h2c3⟩ := hCoord p₂
      have hEq0 : (modelCoreStripMap p₁) 0 - 2 = (modelCoreStripMap p₂) 0 - 2 := by rw [hEq]
      have hEq2 : (modelCoreStripMap p₁) 2 = (modelCoreStripMap p₂) 2 := by rw [hEq]
      rw [← hy_eq] at h2c0 h2c1 h2c2 h2c3
      have hj_eq_and_tau : j₁ = j₂ ∧ tauFn s₁ p₁.2 = tauFn s₂ p₁.2 := by
        have hc1_4 : j₁.val = 0 ∨ j₁.val = 1 ∨ j₁.val = 2 ∨ j₁.val = 3 := by have := j₁.isLt; omega
        have hc2_4 : j₂.val = 0 ∨ j₂.val = 1 ∨ j₂.val = 2 ∨ j₂.val = 3 := by have := j₂.isLt; omega
        rcases hc1_4 with ha | ha | ha | ha <;> rcases hc2_4 with hb | hb | hb | hb
        · exact ⟨Fin.ext (ha.trans hb.symm), (h1c0 ha).2.symm.trans (hEq2.trans (h2c0 hb).2)⟩
        · exfalso; linarith [(h1c0 ha).2, (h2c1 hb).2]
        · exfalso; linarith [(h1c0 ha).1, (h2c2 hb).1]
        · exfalso; linarith [(h1c0 ha).1, (h2c3 hb).1]
        · exfalso; linarith [(h1c1 ha).2, (h2c0 hb).2]
        · refine ⟨Fin.ext (ha.trans hb.symm), ?_⟩
          linarith [(h1c1 ha).1, (h2c1 hb).1]
        · exfalso; linarith [(h1c1 ha).1, (h2c2 hb).1]
        · exfalso; linarith [(h1c1 ha).2, (h2c3 hb).2]
        · exfalso; linarith [(h1c2 ha).1, (h2c0 hb).1]
        · exfalso; linarith [(h1c2 ha).1, (h2c1 hb).1]
        · refine ⟨Fin.ext (ha.trans hb.symm), ?_⟩
          linarith [(h1c2 ha).2, (h2c2 hb).2]
        · exfalso; linarith [(h1c2 ha).2, (h2c3 hb).2]
        · exfalso; linarith [(h1c3 ha).1, (h2c0 hb).1]
        · exfalso; linarith [(h1c3 ha).2, (h2c1 hb).2]
        · exfalso; linarith [(h1c3 ha).2, (h2c2 hb).2]
        · exact ⟨Fin.ext (ha.trans hb.symm), (h1c3 ha).1.symm.trans (hEq0.trans (h2c3 hb).1)⟩
      have hs_eq : s₁ = s₂ := by
        rcases lt_trichotomy s₁ s₂ with hlt | heq | hgt
        · exfalso; linarith [hTau_mono s₁ s₂ p₁.2 hlt, hj_eq_and_tau.2]
        · exact heq
        · exfalso; linarith [hTau_mono s₂ s₁ p₁.2 hgt, hj_eq_and_tau.2]
      have hm_mod : m₁ % 4 = m₂ % 4 := hj_inj m₁ m₂ hj_eq_and_tau.1
      let q : ℤ := (m₁ - m₂) / 4
      have hm_diff : m₁ - m₂ = 4 * q := by omega
      refine ⟨q, ?_⟩
      have hm_real : (m₁ : ℝ) - (m₂ : ℝ) = 4 * (q : ℝ) := by exact_mod_cast hm_diff
      have hp_diff : p₁.1 - p₂.1 = ((m₁ : ℝ) + s₁) - ((m₂ : ℝ) + s₂) := by
        dsimp only [s₁, s₂]; ring
      rw [hp_diff, hs_eq]
      linarith
    · rintro ⟨hy_eq, q, hq⟩
      have hp1_eq : p₁.1 = p₂.1 + ((4 * q : ℤ) : ℝ) := by push_cast; linarith
      have hfl : Int.floor p₁.1 = Int.floor p₂.1 + 4 * q := by
        rw [hp1_eq, Int.floor_add_intCast]
      have hs_eq : p₁.1 - (Int.floor p₁.1 : ℝ) = p₂.1 - (Int.floor p₂.1 : ℝ) := by
        rw [hfl, hp1_eq]; push_cast; ring
      have hj_eq : jOfInt (Int.floor p₁.1) = jOfInt (Int.floor p₂.1) := by
        rw [hfl, hj_per]
      change (let m := Int.floor p₁.1; let s := p₁.1 - (m : ℝ); let j := jOfInt m; let j1 := nextCornerIdx j;
        if p₁.2 ≤ s then (1 - s) • modelCoreCornerIn j + (s - p₁.2) • modelCoreCornerIn j1 + p₁.2 • modelCoreCornerOut j1
        else (1 - p₁.2) • modelCoreCornerIn j + s • modelCoreCornerOut j1 + (p₁.2 - s) • modelCoreCornerOut j) =
        (let m := Int.floor p₂.1; let s := p₂.1 - (m : ℝ); let j := jOfInt m; let j1 := nextCornerIdx j;
        if p₂.2 ≤ s then (1 - s) • modelCoreCornerIn j + (s - p₂.2) • modelCoreCornerIn j1 + p₂.2 • modelCoreCornerOut j1
        else (1 - p₂.2) • modelCoreCornerIn j + s • modelCoreCornerOut j1 + (p₂.2 - s) • modelCoreCornerOut j)
      dsimp only
      rw [hs_eq, hj_eq, hy_eq]
  have hStripSurj : ∀ x_in0 x_out0 : ℝ,
      (fun u : R3 => modelCoreStripMap (u 0, u 2)) '' slantedPara3 x_in0 x_out0 = annModelCore := by
    intro x_in0 x_out0
    refine Set.Subset.antisymm ?_ ?_
    · rintro y ⟨u, hu, rfl⟩
      exact (hStripRad (u 0, u 2) hu.2.1 hu.2.2.1).1
    · intro v hv
      have hv0_nonneg : 0 ≤ v 0 := hv.1.1.2.1
      have hv1_zero : v 1 = 0 := hv.1.2.2.2
      let r : ℝ := plTorusDist v
      have hr_lo : 39 / 128 ≤ r := hv.2.1
      have hr_hi : r ≤ 57 / 128 := hv.2.2
      have hr_pos : 0 < r := by linarith
      have hmax01 : max (|v 0|) (|v 1|) = v 0 := by
        rw [hv1_zero, abs_zero, abs_of_nonneg hv0_nonneg, max_eq_left hv0_nonneg]
      have hmax_w : max (|v 0 - 2|) (|v 2|) = r := by
        dsimp only [r, plTorusDist]
        rw [hmax01]
      let y : ℝ := (r - 39 / 128) / (9 / 64)
      have hy0 : 0 ≤ y := by dsimp only [y]; linarith
      have hy1 : y ≤ 1 := by dsimp only [y]; linarith
      have hry : rFn y = r := by dsimp only [rFn, y]; ring
      let w₀ : ℝ := v 0 - 2
      let w₂ : ℝ := v 2
      have hw0_abs : |w₀| ≤ r := hmax_w ▸ le_max_left _ _
      have hw2_abs : |w₂| ≤ r := hmax_w ▸ le_max_right _ _
      rcases abs_le.mp hw0_abs with ⟨hw0_lo, hw0_hi⟩
      rcases abs_le.mp hw2_abs with ⟨hw2_lo, hw2_hi⟩
      have h4sides :
          (w₀ = r ∧ w₂ < r) ∨ (w₂ = r ∧ -r < w₀) ∨
          (w₀ = -r ∧ -r < w₂) ∨ (w₂ = -r ∧ w₀ < r) := by
        rcases max_choice (|w₀|) (|w₂|) with hch | hch
        · have habs : |w₀| = r := hch.symm.trans hmax_w
          rcases eq_or_eq_neg_of_abs_eq habs with hp | hn
          · rcases lt_or_eq_of_le hw2_hi with hlt | heq
            · exact Or.inl ⟨hp, hlt⟩
            · exact Or.inr (Or.inl ⟨heq, by linarith⟩)
          · rcases lt_or_eq_of_le hw2_lo with hlt | heq
            · exact Or.inr (Or.inr (Or.inl ⟨by linarith, hlt⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, by linarith⟩))
        · have habs : |w₂| = r := hch.symm.trans hmax_w
          rcases eq_or_eq_neg_of_abs_eq habs with hp | hn
          · rcases lt_or_eq_of_le hw0_lo with hlt | heq
            · exact Or.inr (Or.inl ⟨hp, hlt⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨heq.symm, by linarith⟩))
          · rcases lt_or_eq_of_le hw0_hi with hlt | heq
            · exact Or.inr (Or.inr (Or.inr ⟨by linarith, hlt⟩))
            · exact Or.inl ⟨heq, by linarith⟩
      have hex_x0 : ∃ x₀ : ℝ, modelCoreStripMap (x₀, y) = v := by
        rcases h4sides with ⟨hside, hlt⟩ | ⟨hside, hgt⟩ | ⟨hside, hgt⟩ | ⟨hside, hlt⟩
        · obtain ⟨s, hs0, hs1, hts⟩ := hTau_surj y w₂ hy0 hy1 (by rw [hry]; exact hw2_lo) (by rw [hry]; exact hlt)
          refine ⟨s, ?_⟩
          have hfl : Int.floor s = 0 := Int.floor_eq_iff.mpr ⟨by norm_num; exact hs0, by norm_num; exact hs1⟩
          obtain ⟨hu1, hc0, _, _, _⟩ := hCoord (s, y)
          dsimp only at hu1 hc0
          have hj0 : (jOfInt (Int.floor s)).val = 0 := by rw [hfl]; rfl
          obtain ⟨hu0, hu2⟩ := hc0 hj0
          rw [hfl, Int.cast_zero, sub_zero] at hu2
          rw [hry] at hu0
          rw [hts] at hu2
          ext i; fin_cases i
          · change (modelCoreStripMap (s, y)) 0 = v 0; linarith
          · change (modelCoreStripMap (s, y)) 1 = v 1; rw [hu1, hv1_zero]
          · change (modelCoreStripMap (s, y)) 2 = v 2; exact hu2
        · obtain ⟨s, hs0, hs1, hts⟩ := hTau_surj y (-w₀) hy0 hy1 (by rw [hry]; linarith) (by rw [hry]; linarith)
          refine ⟨1 + s, ?_⟩
          have hfl : Int.floor (1 + s) = 1 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
          obtain ⟨hu1, _, hc1, _, _⟩ := hCoord (1 + s, y)
          dsimp only at hu1 hc1
          have hj1 : (jOfInt (Int.floor (1 + s))).val = 1 := by rw [hfl]; rfl
          obtain ⟨hu0, hu2⟩ := hc1 hj1
          have hs_sub : 1 + s - (Int.floor (1 + s) : ℝ) = s := by rw [hfl]; norm_num
          rw [hs_sub, hts, neg_neg] at hu0
          rw [hry] at hu2
          ext i; fin_cases i
          · change (modelCoreStripMap (1 + s, y)) 0 = v 0; linarith
          · change (modelCoreStripMap (1 + s, y)) 1 = v 1; rw [hu1, hv1_zero]
          · change (modelCoreStripMap (1 + s, y)) 2 = v 2; linarith
        · obtain ⟨s, hs0, hs1, hts⟩ := hTau_surj y (-w₂) hy0 hy1 (by rw [hry]; linarith) (by rw [hry]; linarith)
          refine ⟨2 + s, ?_⟩
          have hfl : Int.floor (2 + s) = 2 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
          obtain ⟨hu1, _, _, hc2, _⟩ := hCoord (2 + s, y)
          dsimp only at hu1 hc2
          have hj2 : (jOfInt (Int.floor (2 + s))).val = 2 := by rw [hfl]; rfl
          obtain ⟨hu0, hu2⟩ := hc2 hj2
          have hs_sub : 2 + s - (Int.floor (2 + s) : ℝ) = s := by rw [hfl]; norm_num
          rw [hry] at hu0
          rw [hs_sub, hts, neg_neg] at hu2
          ext i; fin_cases i
          · change (modelCoreStripMap (2 + s, y)) 0 = v 0; linarith
          · change (modelCoreStripMap (2 + s, y)) 1 = v 1; rw [hu1, hv1_zero]
          · change (modelCoreStripMap (2 + s, y)) 2 = v 2; exact hu2
        · obtain ⟨s, hs0, hs1, hts⟩ := hTau_surj y w₀ hy0 hy1 (by rw [hry]; exact hw0_lo) (by rw [hry]; exact hlt)
          refine ⟨3 + s, ?_⟩
          have hfl : Int.floor (3 + s) = 3 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
          obtain ⟨hu1, _, _, _, hc3⟩ := hCoord (3 + s, y)
          dsimp only at hu1 hc3
          have hj3 : (jOfInt (Int.floor (3 + s))).val = 3 := by rw [hfl]; rfl
          obtain ⟨hu0, hu2⟩ := hc3 hj3
          have hs_sub : 3 + s - (Int.floor (3 + s) : ℝ) = s := by rw [hfl]; norm_num
          rw [hs_sub, hts] at hu0
          rw [hry] at hu2
          ext i; fin_cases i
          · change (modelCoreStripMap (3 + s, y)) 0 = v 0; linarith
          · change (modelCoreStripMap (3 + s, y)) 1 = v 1; rw [hu1, hv1_zero]
          · change (modelCoreStripMap (3 + s, y)) 2 = v 2; linarith
      obtain ⟨x₀, hx₀⟩ := hex_x0
      let x_base : ℝ := (1 - y) * x_in0 + y * x_out0
      let q : ℤ := -Int.floor ((x₀ - x_base) / 4)
      let x : ℝ := x₀ + 4 * (q : ℝ)
      have hfl_le : (Int.floor ((x₀ - x_base) / 4) : ℝ) ≤ (x₀ - x_base) / 4 := Int.floor_le _
      have hfl_gt : (x₀ - x_base) / 4 < (Int.floor ((x₀ - x_base) / 4) : ℝ) + 1 := Int.lt_floor_add_one _
      have hq_cast : (q : ℝ) = -(Int.floor ((x₀ - x_base) / 4) : ℝ) := by dsimp only [q]; push_cast; rfl
      have hx_lo : x_base ≤ x := by dsimp only [x]; rw [hq_cast]; linarith
      have hx_hi : x ≤ x_base + 4 := by dsimp only [x]; rw [hq_cast]; linarith
      refine ⟨lift02 (x, y), ?_, ?_⟩
      · exact ⟨rfl, hy0, hy1, hx_lo, hx_hi⟩
      · change modelCoreStripMap (x, y) = v
        have hper : modelCoreStripMap (x, y) = modelCoreStripMap (x₀, y) :=
          (hStripEq (x, y) hy0 hy1 (x₀, y) hy0 hy1).mpr ⟨rfl, q, by dsimp only [x]; ring⟩
        exact hper.trans hx₀
  
  obtain ⟨K_sq, hNe_sq, hPA_sq, hDet_sq, hBdry_sq⟩ :=
    pos_conforming_sq_to_oriented_tri_surf uTris Ψ_sq hPos_uTris hCont_Ψsq hAff_Ψsq
  obtain ⟨K_P, F_P, hNe_KP, hPA_KP, hDet_KP, hBdry_KP, hImg_FP, hBot_FP, hTop_FP, hTwin_FP⟩ :=
    radial_cone_square_to_parallelogram_transfer
      cut_surf_by_planes_preserves_surf_and_chi K_sq Ψ_sq g_in g_out
      M_in k M_out s_pts x_in' x_out'
      (by omega) hk (by omega)
      hNe_sq hPA_sq hDet_sq hBdry_sq
      hLen_s hHead_s hLast_s hMono_s
      hMono_xin' hPer_xin' hMono_xout' hPer_xout'
      hBot_Ψsq hTop_Ψsq hTwin_Ψsq
  obtain ⟨domTris_core, f_core, hPA_core, hDet_core, hInj_core, hImg_core,
      hSeam_core_in, hSeam_core_out⟩ :=
    parallelogram_fold_to_core_tri_surf
      cut_surf_by_planes_preserves_surf_and_chi
      hStripCont hStripAff hStripRad hStripSurj hStripEq
      (x_in' 0) (x_out' 0) K_P F_P g_in g_out
      hNe_KP hPA_KP hDet_KP hBdry_KP hBot_FP hTop_FP hTwin_FP
  have hImg_core_sq : f_core '' annModelCore = Ψ_sq '' closedSquare2 1 :=
    hImg_core.trans hImg_FP
  have hSeam_in_core : ∀ v ∈ annModelIn, g_in v ∈ f_core '' annModelCore → plTorusDist v = 39 / 128 := by
    intro v hv hg
    rw [hImg_core_sq] at hg
    exact hSeam_in v hv hg
  have hSeam_out_core : ∀ u ∈ annModelOut, g_out u ∈ f_core '' annModelCore → plTorusDist u = 57 / 128 := by
    intro u hu hg
    rw [hImg_core_sq] at hg
    exact hSeam_out u hu hg
  obtain ⟨domTris, f_ann, hPA_ann, hInj_ann, hImg_ann, hOut_ann, hIn_ann⟩ :=
    three_zone_annulus_seam_sync_and_paste
      cut_surf_by_planes_preserves_surf_and_chi
      domTris_in' domTris_core domTris_out'
      g_in f_core g_out
      hPA_in' hDet_in' hInj_in
      hPA_core hDet_core hInj_core
      hPA_out' hDet_out' hInj_out
      hDisj_g hSeam_in_core hSeam_out_core
      hSeam_core_in hSeam_core_out
  rw [hImg_core_sq] at hImg_ann
  exact ⟨domTris, f_ann, hPA_ann, hInj_ann, hImg_ann, hOut_ann, hIn_ann⟩


theorem genus_zero_core_annulus_pl_parameterization : ∀ (β_out β_in Φ_col : R3 → R3) (c : ℝ) (K_core domTris_in domTris_out : List AnnTri3),
      c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) →
      K_core ≠ [] →
      IsOrientedTriSurf2 K_core →
      IsPreconnected (annSurfCarrier K_core) →
      annNegTwoChi K_core = 0 →
      ContinuousOn β_out (plTorusShell (7 / 16) (1 / 2)) →
      Set.InjOn β_out (plTorusShell (7 / 16) (1 / 2)) →
      ContinuousOn β_in (plTorusShell (1 / 4) (5 / 16)) →
      Set.InjOn β_in (plTorusShell (1 / 4) (5 / 16)) →
      Disjoint (β_out '' plTorusShell (7 / 16) (1 / 2)) (β_in '' plTorusShell (1 / 4) (5 / 16)) →
      ContinuousOn Φ_col (annSurfCarrier K_core) →
      Set.MapsTo Φ_col (annSurfCarrier K_core) (plTorusShell (1 / 4) (1 / 2)) →
      (∀ u ∈ plTorusShell (7 / 16) (1 / 2), Φ_col (β_out u) = u) →
      (∀ v ∈ plTorusShell (1 / 4) (5 / 16), Φ_col (β_in v) = v) →
      (∀ y ∈ annSurfCarrier K_core,
        39 / 128 ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ 57 / 128) →
      annBdryCarrier K_core =
        (β_out '' {u : R3 | u ∈ plTorusBdry (57 / 128) ∧ 0 ≤ u 0 ∧ u 1 = c}) ∪
        (β_in '' {v : R3 | v ∈ plTorusBdry (39 / 128) ∧ 0 ≤ v 0 ∧ v 1 = c}) →
      IsPAOnTriSurf domTris_in annModelIn
        (fun v => β_in (BraidClosure.mkR3 (v 0) c (v 2))) →
      IsPAOnTriSurf domTris_out annModelOut
        (fun u => β_out (BraidClosure.mkR3 (u 0) c (u 2))) →
      ∃ (domTris : List AnnTri3) (f_ann : R3 → R3),
        IsPAOnTriSurf domTris annModelMid f_ann ∧
        Set.InjOn f_ann annModelMid ∧
        f_ann '' annModelMid =
          (β_in '' {v : R3 | v ∈ plTorusShell (19 / 64) (39 / 128) ∧ 0 ≤ v 0 ∧ v 1 = c}) ∪
          annSurfCarrier K_core ∪
          (β_out '' {u : R3 | u ∈ plTorusShell (57 / 128) (29 / 64) ∧ 0 ≤ u 0 ∧ u 1 = c}) ∧
        (∀ u ∈ annModelMid, 57 / 128 ≤ plTorusDist u →
          f_ann u = β_out (BraidClosure.mkR3 (u 0) c (u 2))) ∧
        (∀ v ∈ annModelMid, plTorusDist v ≤ 39 / 128 →
          f_ann v = β_in (BraidClosure.mkR3 (v 0) c (v 2))) :=
by
  intro β_out β_in Φ_col c K_core domTris_in domTris_out
    hc hK_ne hK_surf hK_conn hK_chi
    hCont_out hInj_out hCont_in hInj_in hDisj
    hCont_Φ hMaps_Φ hInv_out hInv_in hCore_r hBdry hPA_in hPA_out
  have hc_abs : |c| < 1 / 64 := abs_lt.mpr ⟨hc.1, hc.2⟩

  let ι_c : R3 → R3 := fun u => BraidClosure.mkR3 (u 0) c (u 2)
  let g_in : R3 → R3 := fun v => β_in (ι_c v)
  let g_out : R3 → R3 := fun u => β_out (ι_c u)

  
  have hDist_small_y : ∀ w : R3, 0 ≤ w 0 → |w 1| < 1 / 64 → plTorusDist w ≤ 29 / 64 →
      99 / 64 ≤ w 0 ∧ plTorusDist w = max (|w 0 - 2|) (|w 2|) := by
    intro w hw0 hw1 hdist
    have h1 : |max (|w 0|) (|w 1|) - 2| ≤ 29 / 64 :=
      le_trans (le_max_left _ _) hdist
    have hm_lo : 99 / 64 ≤ max (|w 0|) (|w 1|) := by
      linarith [(abs_le.mp h1).1]
    have hmax_eq : max (|w 0|) (|w 1|) = w 0 := by
      rcases max_choice (|w 0|) (|w 1|) with hch | hch
      · rw [hch, abs_of_nonneg hw0]
      · exfalso; linarith
    rw [hmax_eq] at hm_lo
    refine ⟨hm_lo, ?_⟩
    dsimp only [plTorusDist]
    rw [hmax_eq]

  have hDist_ιc : ∀ u ∈ annModelMid, plTorusDist (ι_c u) = plTorusDist u := by
    intro u hu
    have hu0 : 0 ≤ u 0 := hu.1.2.1
    have hu1 : u 1 = 0 := hu.2.2.2
    have hu_hi : plTorusDist u ≤ 29 / 64 := hu.2.2.1
    have hu1_lt : |u 1| < 1 / 64 := by rw [hu1, abs_zero]; norm_num
    obtain ⟨hu0_lo, hdu⟩ := hDist_small_y u hu0 hu1_lt hu_hi
    have h0_ι : (ι_c u) 0 = u 0 := rfl
    have h1_ι : (ι_c u) 1 = c := rfl
    have h2_ι : (ι_c u) 2 = u 2 := rfl
    have hmax_ι : max (|(ι_c u) 0|) (|(ι_c u) 1|) = u 0 := by
      rw [h0_ι, h1_ι, abs_of_nonneg hu0]
      exact max_eq_left (by linarith)
    dsimp only [plTorusDist] at hdu ⊢
    rw [hmax_ι, h2_ι, ← hdu]

  have hInj_ιc : Set.InjOn ι_c annModelMid := by
    intro u₁ hu₁ u₂ hu₂ hEq
    have h0 : u₁ 0 = u₂ 0 := by
      have h := congr_arg (fun x : R3 => x 0) hEq
      simpa [ι_c, BraidClosure.mkR3] using h
    have h2 : u₁ 2 = u₂ 2 := by
      have h := congr_arg (fun x : R3 => x 2) hEq
      simpa [ι_c, BraidClosure.mkR3] using h
    have h1 : u₁ 1 = u₂ 1 := hu₁.2.2.2.trans hu₂.2.2.2.symm
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

  have hMaps_ι_in : Set.MapsTo ι_c annModelIn (plTorusShell (1 / 4) (5 / 16)) := by
    intro v hv
    have hd : plTorusDist (ι_c v) = plTorusDist v := hDist_ιc v hv.1
    exact ⟨by linarith [hv.1.2.1], by linarith [hv.2]⟩

  have hMaps_ι_out : Set.MapsTo ι_c annModelOut (plTorusShell (7 / 16) (1 / 2)) := by
    intro u hu
    have hd : plTorusDist (ι_c u) = plTorusDist u := hDist_ιc u hu.1
    exact ⟨by linarith [hu.2], by linarith [hu.1.2.2.1]⟩

  have hInj_gin : Set.InjOn g_in annModelIn := by
    intro v₁ hv₁ v₂ hv₂ hEq
    exact hInj_ιc hv₁.1 hv₂.1 (hInj_in (hMaps_ι_in hv₁) (hMaps_ι_in hv₂) hEq)

  have hInj_gout : Set.InjOn g_out annModelOut := by
    intro u₁ hu₁ u₂ hu₂ hEq
    exact hInj_ιc hu₁.1 hu₂.1 (hInj_out (hMaps_ι_out hu₁) (hMaps_ι_out hu₂) hEq)

  have hDisj_g : Disjoint (g_in '' annModelIn) (g_out '' annModelOut) := by
    refine hDisj.symm.mono ?_ ?_
    · rintro y ⟨v, hv, rfl⟩
      exact Set.mem_image_of_mem β_in (hMaps_ι_in hv)
    · rintro y ⟨u, hu, rfl⟩
      exact Set.mem_image_of_mem β_out (hMaps_ι_out hu)

  have hImg_gin :
      g_in '' annModelIn =
        β_in '' {v : R3 | v ∈ plTorusShell (19 / 64) (39 / 128) ∧ 0 ≤ v 0 ∧ v 1 = c} := by
    ext y
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨ι_c v, ?_, rfl⟩
      have hd : plTorusDist (ι_c v) = plTorusDist v := hDist_ιc v hv.1
      exact ⟨⟨by linarith [hv.1.2.1], by linarith [hv.2]⟩, hv.1.1.2.1, rfl⟩
    · rintro ⟨w, ⟨⟨hw_lo, hw_hi⟩, hw0, hw1⟩, rfl⟩
      let v : R3 := BraidClosure.mkR3 (w 0) 0 (w 2)
      have hw1_lt : |w 1| < 1 / 64 := by rw [hw1]; exact hc_abs
      obtain ⟨_, hdw⟩ := hDist_small_y w hw0 hw1_lt (by linarith)
      have hv0 : v 0 = w 0 := rfl
      have hv1 : v 1 = 0 := rfl
      have hv2 : v 2 = w 2 := rfl
      have hdv : plTorusDist v = plTorusDist w := by
        rw [hdw]
        dsimp only [plTorusDist]
        rw [hv0, hv1, hv2, abs_zero, abs_of_nonneg hw0, max_eq_left hw0]
      have hv_mid : v ∈ annModelMid := by
        refine ⟨⟨⟨by linarith, by linarith⟩, ?_, ?_⟩, by linarith, by linarith, hv1⟩
        · rw [hv0]; exact hw0
        · rw [hv1, abs_zero]; norm_num
      have hv_in : v ∈ annModelIn := ⟨hv_mid, by linarith⟩
      have hι_eq : ι_c v = w := by
        ext i
        fin_cases i
        · rfl
        · exact hw1.symm
        · rfl
      exact ⟨v, hv_in, by dsimp only [g_in]; rw [hι_eq]⟩

  have hImg_gout :
      g_out '' annModelOut =
        β_out '' {u : R3 | u ∈ plTorusShell (57 / 128) (29 / 64) ∧ 0 ≤ u 0 ∧ u 1 = c} := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨ι_c u, ?_, rfl⟩
      have hd : plTorusDist (ι_c u) = plTorusDist u := hDist_ιc u hu.1
      exact ⟨⟨by linarith [hu.2], by linarith [hu.1.2.2.1]⟩, hu.1.1.2.1, rfl⟩
    · rintro ⟨w, ⟨⟨hw_lo, hw_hi⟩, hw0, hw1⟩, rfl⟩
      let u : R3 := BraidClosure.mkR3 (w 0) 0 (w 2)
      have hw1_lt : |w 1| < 1 / 64 := by rw [hw1]; exact hc_abs
      obtain ⟨_, hdw⟩ := hDist_small_y w hw0 hw1_lt hw_hi
      have hu0 : u 0 = w 0 := rfl
      have hu1 : u 1 = 0 := rfl
      have hu2 : u 2 = w 2 := rfl
      have hdu : plTorusDist u = plTorusDist w := by
        rw [hdw]
        dsimp only [plTorusDist]
        rw [hu0, hu1, hu2, abs_zero, abs_of_nonneg hw0, max_eq_left hw0]
      have hu_mid : u ∈ annModelMid := by
        refine ⟨⟨⟨by linarith, by linarith⟩, ?_, ?_⟩, by linarith, by linarith, hu1⟩
        · rw [hu0]; exact hw0
        · rw [hu1, abs_zero]; norm_num
      have hu_out : u ∈ annModelOut := ⟨hu_mid, by linarith⟩
      have hι_eq : ι_c u = w := by
        ext i
        fin_cases i
        · rfl
        · exact hw1.symm
        · rfl
      exact ⟨u, hu_out, by dsimp only [g_out]; rw [hι_eq]⟩

  have hSeam_in : ∀ v ∈ annModelIn, g_in v ∈ annSurfCarrier K_core →
      plTorusDist v = 39 / 128 := by
    intro v hv hg
    have hr_lo : 39 / 128 ≤ plTorusDist (Φ_col (g_in v)) := (hCore_r (g_in v) hg).1
    dsimp only [g_in] at hr_lo
    rw [hInv_in (ι_c v) (hMaps_ι_in hv), hDist_ιc v hv.1] at hr_lo
    exact le_antisymm hv.2 hr_lo

  have hSeam_out : ∀ u ∈ annModelOut, g_out u ∈ annSurfCarrier K_core →
      plTorusDist u = 57 / 128 := by
    intro u hu hg
    have hr_hi : plTorusDist (Φ_col (g_out u)) ≤ 57 / 128 := (hCore_r (g_out u) hg).2
    dsimp only [g_out] at hr_hi
    rw [hInv_out (ι_c u) (hMaps_ι_out hu), hDist_ιc u hu.1] at hr_hi
    exact le_antisymm hr_hi hu.2

  
  let S_sq : Set (ℝ × ℝ) := {w : ℝ × ℝ | max (|w.1|) (|w.2|) = 1}
  have hCont_sqInv : ContinuousOn sqCircleInv S_sq := by
    let E_side : Set (ℝ × ℝ) := {w : ℝ × ℝ | w.1 = 1 ∧ |w.2| ≤ 1}
    let N_side : Set (ℝ × ℝ) := {w : ℝ × ℝ | |w.1| ≤ 1 ∧ w.2 = 1}
    let W_side : Set (ℝ × ℝ) := {w : ℝ × ℝ | w.1 = -1 ∧ |w.2| ≤ 1}
    let S_side : Set (ℝ × ℝ) := {w : ℝ × ℝ | |w.1| ≤ 1 ∧ w.2 = -1}
    have hCl_E : IsClosed E_side :=
      (isClosed_eq continuous_fst continuous_const).inter
        (isClosed_le continuous_snd.abs continuous_const)
    have hCl_N : IsClosed N_side :=
      (isClosed_le continuous_fst.abs continuous_const).inter
        (isClosed_eq continuous_snd continuous_const)
    have hCl_W : IsClosed W_side :=
      (isClosed_eq continuous_fst continuous_const).inter
        (isClosed_le continuous_snd.abs continuous_const)
    have hCl_S : IsClosed S_side :=
      (isClosed_le continuous_fst.abs continuous_const).inter
        (isClosed_eq continuous_snd continuous_const)
    have hS_union : S_sq = ((E_side ∪ N_side) ∪ W_side) ∪ S_side := by
      ext w
      simp only [S_sq, E_side, N_side, W_side, S_side, Set.mem_setOf_eq, Set.mem_union]
      constructor
      · intro hm
        have hw1 : |w.1| ≤ 1 := hm ▸ le_max_left _ _
        have hw2 : |w.2| ≤ 1 := hm ▸ le_max_right _ _
        rcases max_choice (|w.1|) (|w.2|) with hch | hch
        · rcases eq_or_eq_neg_of_abs_eq (hch.symm.trans hm) with h1 | h1
          · exact Or.inl (Or.inl (Or.inl ⟨h1, hw2⟩))
          · exact Or.inl (Or.inr ⟨h1, hw2⟩)
        · rcases eq_or_eq_neg_of_abs_eq (hch.symm.trans hm) with h2 | h2
          · exact Or.inl (Or.inl (Or.inr ⟨hw1, h2⟩))
          · exact Or.inr ⟨hw1, h2⟩
      · rintro (((⟨h1, hw2⟩ | ⟨hw1, h2⟩) | ⟨h1, hw2⟩) | ⟨hw1, h2⟩)
        · rw [h1, abs_one]; exact max_eq_left hw2
        · rw [h2, abs_one]; exact max_eq_right hw1
        · rw [h1, abs_neg, abs_one]; exact max_eq_left hw2
        · rw [h2, abs_neg, abs_one]; exact max_eq_right hw1
    have hOneNeZero : (1 : ℝ) ≠ 0 := one_ne_zero
    have hEq_E : Set.EqOn sqCircleInv
        (fun w : ℝ × ℝ => QuotientAddGroup.mk ((1 + w.2) / 8)) E_side := by
      rintro w ⟨hw1, hw2⟩
      have hr : max (|w.1|) (|w.2|) = 1 := by rw [hw1, abs_one]; exact max_eq_left hw2
      unfold sqCircleInv sqPerimCoord
      dsimp only
      rw [hr]
      by_cases hlt : w.2 < 1
      · have hc1 : w.1 = 1 ∧ w.2 < 1 := ⟨hw1, hlt⟩
        rw [if_neg hOneNeZero, if_pos hc1]
      · have hw2_eq : w.2 = 1 := le_antisymm (abs_le.mp hw2).2 (not_lt.mp hlt)
        have hnc1 : ¬ (w.1 = 1 ∧ w.2 < 1) := fun h => hlt h.2
        have hc2 : w.2 = 1 ∧ (-1 : ℝ) < w.1 := ⟨hw2_eq, by linarith⟩
        rw [if_neg hOneNeZero, if_neg hnc1, if_pos hc2]
        exact congr_arg QuotientAddGroup.mk (by linarith)
    have hEq_N : Set.EqOn sqCircleInv
        (fun w : ℝ × ℝ => QuotientAddGroup.mk ((3 - w.1) / 8)) N_side := by
      rintro w ⟨hw1, hw2⟩
      have hr : max (|w.1|) (|w.2|) = 1 := by rw [hw2, abs_one]; exact max_eq_right hw1
      have hnc1 : ¬ (w.1 = 1 ∧ w.2 < 1) := by rw [hw2]; intro h; linarith [h.2]
      unfold sqCircleInv sqPerimCoord
      dsimp only
      rw [hr]
      by_cases hgt : (-1 : ℝ) < w.1
      · have hc2 : w.2 = 1 ∧ (-1 : ℝ) < w.1 := ⟨hw2, hgt⟩
        rw [if_neg hOneNeZero, if_neg hnc1, if_pos hc2]
        exact congr_arg QuotientAddGroup.mk (by ring)
      · have hw1_eq : w.1 = -1 := le_antisymm (not_lt.mp hgt) (abs_le.mp hw1).1
        have hnc2 : ¬ (w.2 = 1 ∧ (-1 : ℝ) < w.1) := fun h => hgt h.2
        have hc3 : w.1 = -1 ∧ (-1 : ℝ) < w.2 := ⟨hw1_eq, by linarith⟩
        rw [if_neg hOneNeZero, if_neg hnc1, if_neg hnc2, if_pos hc3]
        exact congr_arg QuotientAddGroup.mk (by linarith)
    have hEq_W : Set.EqOn sqCircleInv
        (fun w : ℝ × ℝ => QuotientAddGroup.mk ((5 - w.2) / 8)) W_side := by
      rintro w ⟨hw1, hw2⟩
      have hr : max (|w.1|) (|w.2|) = 1 := by
        rw [hw1, abs_neg, abs_one]; exact max_eq_left hw2
      have hnc1 : ¬ (w.1 = 1 ∧ w.2 < 1) := by rw [hw1]; intro h; linarith [h.1]
      have hnc2 : ¬ (w.2 = 1 ∧ (-1 : ℝ) < w.1) := by rw [hw1]; intro h; linarith [h.2]
      unfold sqCircleInv sqPerimCoord
      dsimp only
      rw [hr]
      by_cases hgt : (-1 : ℝ) < w.2
      · have hc3 : w.1 = -1 ∧ (-1 : ℝ) < w.2 := ⟨hw1, hgt⟩
        rw [if_neg hOneNeZero, if_neg hnc1, if_neg hnc2, if_pos hc3]
        exact congr_arg QuotientAddGroup.mk (by ring)
      · have hw2_eq : w.2 = -1 := le_antisymm (not_lt.mp hgt) (abs_le.mp hw2).1
        have hnc3 : ¬ (w.1 = -1 ∧ (-1 : ℝ) < w.2) := fun h => hgt h.2
        rw [if_neg hOneNeZero, if_neg hnc1, if_neg hnc2, if_neg hnc3]
        exact congr_arg QuotientAddGroup.mk (by linarith)
    have hEq_S : Set.EqOn sqCircleInv
        (fun w : ℝ × ℝ => QuotientAddGroup.mk ((7 + w.1) / 8)) S_side := by
      rintro w ⟨hw1, hw2⟩
      have hr : max (|w.1|) (|w.2|) = 1 := by
        rw [hw2, abs_neg, abs_one]; exact max_eq_right hw1
      have hnc2 : ¬ (w.2 = 1 ∧ (-1 : ℝ) < w.1) := by rw [hw2]; intro h; linarith [h.1]
      have hnc3 : ¬ (w.1 = -1 ∧ (-1 : ℝ) < w.2) := by rw [hw2]; intro h; linarith [h.2]
      unfold sqCircleInv sqPerimCoord
      dsimp only
      rw [hr]
      by_cases h1 : w.1 = 1
      · have hc1 : w.1 = 1 ∧ w.2 < 1 := ⟨h1, by linarith⟩
        rw [if_neg hOneNeZero, if_pos hc1]
        dsimp only
        rw [hw2, h1, show ((1 : ℝ) + -1) / 8 = 0 by norm_num,
            show ((7 : ℝ) + 1) / 8 = 1 by norm_num]
        exact QuotientAddGroup.eq.mpr ⟨1, by simp⟩
      · have hnc1 : ¬ (w.1 = 1 ∧ w.2 < 1) := fun h => h1 h.1
        rw [if_neg hOneNeZero, if_neg hnc1, if_neg hnc2, if_neg hnc3]
        exact congr_arg QuotientAddGroup.mk (by ring)
    have hCont_mk : Continuous (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) :=
      continuous_quotient_mk'
    have hCont_E : ContinuousOn sqCircleInv E_side :=
      (hCont_mk.comp ((continuous_const.add continuous_snd).div_const 8)).continuousOn.congr hEq_E
    have hCont_N : ContinuousOn sqCircleInv N_side :=
      (hCont_mk.comp ((continuous_const.sub continuous_fst).div_const 8)).continuousOn.congr hEq_N
    have hCont_W : ContinuousOn sqCircleInv W_side :=
      (hCont_mk.comp ((continuous_const.sub continuous_snd).div_const 8)).continuousOn.congr hEq_W
    have hCont_S : ContinuousOn sqCircleInv S_side :=
      (hCont_mk.comp ((continuous_const.add continuous_fst).div_const 8)).continuousOn.congr hEq_S
    rw [hS_union]
    exact ((hCont_E.union_of_isClosed hCont_N hCl_E hCl_N).union_of_isClosed
      hCont_W (hCl_E.union hCl_N) hCl_W).union_of_isClosed
      hCont_S ((hCl_E.union hCl_N).union hCl_W) hCl_S

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_M : Continuous (fun u : R3 => max (|u 0|) (|u 1|)) :=
    (hCont_coord 0).abs.max (hCont_coord 1).abs
  have hCont_dist : Continuous plTorusDist := by
    unfold plTorusDist
    exact ((hCont_M.sub continuous_const).abs).max (hCont_coord 2).abs

  let normMer : R3 → ℝ × ℝ := fun u =>
    ((max (|u 0|) (|u 1|) - 2) / plTorusDist u, u 2 / plTorusDist u)
  have hCont_normMer : ContinuousOn normMer (plTorusShell (1 / 4) (1 / 2)) := by
    refine ContinuousOn.prodMk ?_ ?_
    · exact ((hCont_M.sub continuous_const).continuousOn.div hCont_dist.continuousOn
        (fun u hu => ne_of_gt (by linarith [hu.1])))
    · exact (hCont_coord 2).continuousOn.div hCont_dist.continuousOn
        (fun u hu => ne_of_gt (by linarith [hu.1]))
  have hMaps_normMer : Set.MapsTo normMer (plTorusShell (1 / 4) (1 / 2)) S_sq := by
    intro u hu
    have hr_pos : 0 < plTorusDist u := by linarith [hu.1]
    have hr_ne : plTorusDist u ≠ 0 := ne_of_gt hr_pos
    change max (|(max (|u 0|) (|u 1|) - 2) / plTorusDist u|) (|u 2 / plTorusDist u|) = 1
    rw [abs_div, abs_div, abs_of_pos hr_pos, div_eq_mul_inv, div_eq_mul_inv,
        ← max_mul_of_nonneg _ _ (inv_nonneg.mpr (le_of_lt hr_pos))]
    exact mul_inv_cancel₀ hr_ne

  let θ_map : R3 → AddCircle (1 : ℝ) := fun y => (modelTorusProj (Φ_col y)).2
  have hCont_θ : ContinuousOn θ_map (annSurfCarrier K_core) :=
    (hCont_sqInv.comp hCont_normMer hMaps_normMer).comp hCont_Φ hMaps_Φ

  
  obtain ⟨domTris_in', domTris_out', n_core, tris_core, pos_core,
      cyc_in, cyc_out, hIn, hOut, x_in, x_out, ε_out,
      hPA_in', hDet_in', hPA_out', hDet_out',
      hComb_core, hChi_core, hImg_core, hInj_core,
      h3In, h3Out, hNodup_in, hNodup_out, hDisj_cyc, hPerm_bdry,
      hMono_xin, hPer_xin, hSurj_xin,
      hε_out_cases, hMono_xout_ε, hPer_xout, hSurj_xout,
      hSeg_in, hSeg_out, hAng_in, hAng_out⟩ :=
    core_annulus_seam_sync_and_comb_lifting β_out β_in Φ_col c K_core domTris_in domTris_out
      hc hK_ne hK_surf hK_conn hK_chi
      hCont_out hInj_out hCont_in hInj_in hDisj
      hInv_out hInv_in hBdry hPA_in hPA_out

  obtain ⟨n_cut, k, s_in, s_out, tris_cut, π_cut, bdry_cut, hk, hLen_bdry,
      hComb_cut, hChi_cut, hBdry_cut, hImg_push,
      hBdry_in_map, hBdry_out_map, hBdry_cut_pair, hTwin_equiv⟩ :=
    comb_annulus_shortest_seam_slit_to_disk n_core tris_core cyc_in cyc_out hIn hOut
      hComb_core hChi_core h3In h3Out hNodup_in hNodup_out hDisj_cyc hPerm_bdry

  obtain ⟨uTris, g_sq, s_pts, hLen_s_raw,
      hPos_uTris, hCont_gsq, hBij_gsq, hAff_gsq,
      hHead_s, hLast_s, hMono_s, hBdry_gsq⟩ :=
    comb_disk_square_pl_parameterization n_cut tris_cut bdry_cut
      hComb_cut hChi_cut hBdry_cut

  let M_in : ℕ := cyc_in.length
  let M_out : ℕ := cyc_out.length
  let L : ℕ := M_in + k + M_out + k
  have hLen_L : bdry_cut.length = L := hLen_bdry
  have hLen_s : s_pts.length = L + 1 := by rw [hLen_s_raw, hLen_L]

  let pushBaryLin : (Fin n_cut → ℝ) →ₗ[ℝ] (Fin n_core → ℝ) := {
    toFun := pushBary π_cut
    map_add' := fun x y => by
      ext j
      simp only [pushBary, Pi.add_apply, Finset.sum_add_distrib]
    map_smul' := fun r x => by
      ext j
      simp only [pushBary, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]
  }
  let geomEvalLin : (Fin n_core → ℝ) →ₗ[ℝ] R3 := {
    toFun := combGeomEval pos_core
    map_add' := fun x y => by
      simp only [combGeomEval, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    map_smul' := fun r x => by
      simp only [combGeomEval, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul,
        ← Finset.smul_sum]
  }
  let L_eval : (Fin n_cut → ℝ) →ₗ[ℝ] R3 := geomEvalLin.comp pushBaryLin

  have hCont_L : Continuous L_eval := by
    change Continuous (fun w : Fin n_cut → ℝ =>
      ∑ j : Fin n_core, (∑ i ∈ Finset.univ.filter (fun i => π_cut i = j), w i) • pos_core j)
    exact continuous_finset_sum _ fun j _ =>
      (continuous_finset_sum _ fun i _ => continuous_apply i).smul continuous_const

  have hPush_single : ∀ u : Fin n_cut,
      pushBary π_cut (Pi.single u (1 : ℝ)) = Pi.single (π_cut u) (1 : ℝ) := by
    intro u
    ext j
    simp only [pushBary, Pi.single_apply]
    by_cases h : π_cut u = j
    · subst h
      rw [Finset.sum_eq_single u]
      · simp
      · intro b _ hb; simp [hb]
      · intro hu; exfalso; exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩)
    · rw [Finset.sum_eq_zero]
      · have hne : j ≠ π_cut u := Ne.symm h
        simp [hne]
      · intro b hb
        have hb_eq : π_cut b = j := (Finset.mem_filter.mp hb).2
        have hbu : b ≠ u := fun heq => h (heq ▸ hb_eq)
        simp [hbu]

  have hGeom_single : ∀ v : Fin n_core,
      combGeomEval pos_core (Pi.single v (1 : ℝ)) = pos_core v := by
    intro v
    dsimp only [combGeomEval]
    rw [Finset.sum_eq_single v]
    · simp
    · intro b _ hb; simp [hb]
    · intro hv; exfalso; exact hv (Finset.mem_univ v)

  have hL_comb : ∀ (u v : Fin n_cut) (α β : ℝ),
      L_eval (α • Pi.single u (1 : ℝ) + β • Pi.single v (1 : ℝ)) =
        α • pos_core (π_cut u) + β • pos_core (π_cut v) := by
    intro u v α β
    rw [map_add, map_smul, map_smul]
    change α • combGeomEval pos_core (pushBary π_cut (Pi.single u 1)) +
      β • combGeomEval pos_core (pushBary π_cut (Pi.single v 1)) = _
    rw [hPush_single, hPush_single, hGeom_single, hGeom_single]

  let Ψ_sq : ℝ × ℝ → R3 := fun p => L_eval (g_sq p)

  have hCont_Ψsq : ContinuousOn Ψ_sq (closedSquare2 1) :=
    hCont_L.comp_continuousOn hCont_gsq

  have hAff_Ψsq : ∀ T ∈ uTris, ∃ A : (ℝ × ℝ) →ᵃ[ℝ] R3, Set.EqOn Ψ_sq A (triHull2D T) := by
    intro T hT
    obtain ⟨A_T, hA_T⟩ := hAff_gsq T hT
    refine ⟨L_eval.toAffineMap.comp A_T, ?_⟩
    intro p hp
    change L_eval (g_sq p) = L_eval (A_T p)
    rw [hA_T hp]

  have hImg_Ψsq : Ψ_sq '' closedSquare2 1 = annSurfCarrier K_core := by
    change (fun p => combGeomEval pos_core (pushBary π_cut (g_sq p))) '' closedSquare2 1 = _
    rw [← Set.image_image (combGeomEval pos_core) (fun p => pushBary π_cut (g_sq p)),
        ← Set.image_image (pushBary π_cut) g_sq,
        hBij_gsq.image_eq, hImg_push, hImg_core]

  have hMaps_Ψsq : Set.MapsTo Ψ_sq (closedSquare2 1) (annSurfCarrier K_core) := by
    intro p hp
    rw [← hImg_Ψsq]
    exact Set.mem_image_of_mem Ψ_sq hp

  let x_in' : ℤ → ℝ := fun m => x_in ((s_in : ℤ) + m)
  let x_out' : ℤ → ℝ := fun m => x_out ((s_out : ℤ) + m)

  have hPer_xin' : ∀ m : ℤ, x_in' (m + (M_in : ℤ)) = x_in' m + 4 := by
    intro m
    dsimp only [x_in', M_in]
    rw [show (s_in : ℤ) + (m + (cyc_in.length : ℤ)) = ((s_in : ℤ) + m) + (cyc_in.length : ℤ) by ring]
    exact hPer_xin ((s_in : ℤ) + m)

  have hPer_xout'_ε : ∀ m : ℤ, x_out' (m + (M_out : ℤ)) = x_out' m + 4 * ε_out := by
    intro m
    dsimp only [x_out', M_out]
    rw [show (s_out : ℤ) + (m + (cyc_out.length : ℤ)) = ((s_out : ℤ) + m) + (cyc_out.length : ℤ) by ring]
    exact hPer_xout ((s_out : ℤ) + m)

  have hBot_Ψsq : ∀ j : Fin M_in, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      let s := (1 - lam) * (s_pts[j.val]'(by have hj := j.isLt; dsimp only [L] at *; omega)) +
               lam * (s_pts[j.val + 1]'(by have hj := j.isLt; dsimp only [L] at *; omega))
      Ψ_sq (sqPerimParam 1 s) =
        g_in (modelCoreStripMap ((1 - lam) * x_in' (j.val : ℤ) + lam * x_in' ((j.val : ℤ) + 1), 0)) := by
    intro j lam hlam
    have hj_lt : j.val < bdry_cut.length := by
      have hj := j.isLt; dsimp only [M_in] at hj; omega
    have hj1_lt : j.val + 1 < bdry_cut.length := by
      have hj := j.isLt; dsimp only [M_in] at hj; omega
    have hmod : (j.val + 1) % bdry_cut.length = j.val + 1 := Nat.mod_eq_of_lt hj1_lt
    have hgsq := hBdry_gsq ⟨j.val, hj_lt⟩ lam hlam
    dsimp only at hgsq ⊢
    change L_eval (g_sq _) = _
    rw [hgsq, hL_comb]
    have h1_map := hBdry_in_map j.val (le_of_lt j.isLt)
    have h2_map := hBdry_in_map (j.val + 1) (Nat.succ_le_of_lt j.isLt)
    have h2_eq : bdry_cut[(j.val + 1) % bdry_cut.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hj_lt)) =
        bdry_cut[j.val + 1]'hj1_lt := by
      simp only [hmod]
    rw [h2_eq, h1_map, h2_map]
    have hseg := hSeg_in ((s_in : ℤ) + (j.val : ℤ)) lam hlam
    dsimp only [g_in, ι_c, x_in'] at hseg ⊢
    rw [show (s_in : ℤ) + ((j.val : ℤ) + 1) = (s_in : ℤ) + (j.val : ℤ) + 1 by ring]
    rw [show ((j.val + 1 : ℕ) : ℤ) = (j.val : ℤ) + 1 by push_cast; ring,
        show (s_in : ℤ) + ((j.val : ℤ) + 1) = (s_in : ℤ) + (j.val : ℤ) + 1 by ring]
    exact hseg.symm

  have hTop_Ψsq : ∀ j : Fin M_out, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      let idx := M_in + k + M_out - j.val
      let s := (1 - lam) * (s_pts[idx]'(by have hj := j.isLt; dsimp only [idx, L] at *; omega)) +
               lam * (s_pts[idx - 1]'(by have hj := j.isLt; dsimp only [idx, L] at *; omega))
      Ψ_sq (sqPerimParam 1 s) =
        g_out (modelCoreStripMap ((1 - lam) * x_out' (j.val : ℤ) + lam * x_out' ((j.val : ℤ) + 1), 1)) := by
    intro j lam hlam
    let idx : ℕ := M_in + k + M_out - j.val
    have hj := j.isLt
    have hidx_pos : 1 ≤ idx := by dsimp only [idx, M_in, M_out] at *; omega
    have hidx_lt : idx < bdry_cut.length := by dsimp only [idx, M_in, M_out] at *; omega
    have hidx1_lt : idx - 1 < bdry_cut.length := by omega
    let μ : ℝ := 1 - lam
    have hμ : μ ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [μ]; linarith [hlam.2], by dsimp [μ]; linarith [hlam.1]⟩
    have hgsq := hBdry_gsq ⟨idx - 1, hidx1_lt⟩ μ hμ
    dsimp only [μ] at hgsq
    have hs_eq :
        (1 - lam) * (s_pts[idx]'(by dsimp only [idx, L] at *; omega)) +
          lam * (s_pts[idx - 1]'(by dsimp only [idx, L] at *; omega)) =
        (1 - (1 - lam)) * (s_pts[idx - 1]'(by omega)) +
          (1 - lam) * (s_pts[idx - 1 + 1]'(by omega)) := by
      have hidx_add : idx - 1 + 1 = idx := by omega
      simp only [hidx_add]
      ring
    dsimp only
    change L_eval (g_sq _) = _
    rw [hs_eq, hgsq, hL_comb]
    have hmod : (idx - 1 + 1) % bdry_cut.length = idx := by
      rw [show idx - 1 + 1 = idx by omega]
      exact Nat.mod_eq_of_lt hidx_lt
    have h_bdry_idx :
        bdry_cut[(idx - 1 + 1) % bdry_cut.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hidx1_lt)) =
          bdry_cut[M_in + k + M_out - j.val]'hidx_lt := by
      simp only [hmod, idx]
    have h_bdry_idx1 :
        bdry_cut[idx - 1]'hidx1_lt =
          bdry_cut[M_in + k + M_out - (j.val + 1)]'(by dsimp only [M_in, M_out] at *; omega) := by
      have hsub : idx - 1 = M_in + k + M_out - (j.val + 1) := by dsimp only [idx]; omega
      simp only [hsub]
    rw [h_bdry_idx, h_bdry_idx1,
        hBdry_out_map j.val (le_of_lt hj),
        hBdry_out_map (j.val + 1) (Nat.succ_le_of_lt hj)]
    have h1mlam : (1 - (1 - lam)) = lam := by ring
    rw [h1mlam, add_comm (lam • _) ((1 - lam) • _)]
    have hseg := hSeg_out ((s_out : ℤ) + (j.val : ℤ)) lam hlam
    dsimp only [g_out, ι_c, x_out'] at hseg ⊢
    rw [show ((j.val + 1 : ℕ) : ℤ) = (j.val : ℤ) + 1 by push_cast; ring,
        show (s_out : ℤ) + ((j.val : ℤ) + 1) = (s_out : ℤ) + (j.val : ℤ) + 1 by ring]
    exact hseg.symm

  have hCut_gsq : ∀ (i : Fin k) (lam : ℝ), lam ∈ Set.Icc (0 : ℝ) 1 →
      let sR := (1 - lam) * (s_pts[M_in + i.val]'(by have hi := i.isLt; dsimp only [L] at *; omega)) +
                lam * (s_pts[M_in + i.val + 1]'(by have hi := i.isLt; dsimp only [L] at *; omega))
      let sL := (1 - lam) * (s_pts[L - i.val]'(by have hi := i.isLt; dsimp only [L] at *; omega)) +
                lam * (s_pts[L - 1 - i.val]'(by have hi := i.isLt; dsimp only [L] at *; omega))
      g_sq (sqPerimParam 1 sR) =
        (1 - lam) • Pi.single (bdry_cut[M_in + i.val]'(by
          have hi := i.isLt; dsimp only [M_in] at *; omega)) (1 : ℝ) +
        lam • Pi.single (bdry_cut[M_in + i.val + 1]'(by
          have hi := i.isLt; dsimp only [M_in] at *; omega)) (1 : ℝ) ∧
      g_sq (sqPerimParam 1 sL) =
        (1 - lam) • Pi.single (bdry_cut[(L - i.val) % L]'(by
          have hL_pos : 0 < L := by dsimp only [L, M_in, M_out] at *; omega
          have hmod : (L - i.val) % L < L := Nat.mod_lt _ hL_pos
          dsimp only [L, M_in, M_out] at *; omega)) (1 : ℝ) +
        lam • Pi.single (bdry_cut[L - 1 - i.val]'(by
          have hi := i.isLt; dsimp only [L, M_in, M_out] at *; omega)) (1 : ℝ) := by
    intro i lam hlam
    have hi := i.isLt
    have hR_lt : M_in + i.val < bdry_cut.length := by dsimp only [M_in] at *; omega
    have hR1_lt : M_in + i.val + 1 < bdry_cut.length := by dsimp only [M_in] at *; omega
    have hR_mod : (M_in + i.val + 1) % bdry_cut.length = M_in + i.val + 1 :=
      Nat.mod_eq_of_lt hR1_lt
    refine ⟨?_, ?_⟩
    · have hgsqR := hBdry_gsq ⟨M_in + i.val, hR_lt⟩ lam hlam
      dsimp only at hgsqR ⊢
      rw [hgsqR]
      have h_eq :
          bdry_cut[(M_in + i.val + 1) % bdry_cut.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hR_lt)) =
            bdry_cut[M_in + i.val + 1]'hR1_lt := by
        simp only [hR_mod]
      rw [h_eq]
    · let idxL : ℕ := L - 1 - i.val
      have hidxL_lt : idxL < bdry_cut.length := by dsimp only [idxL, L, M_in, M_out] at *; omega
      let μ : ℝ := 1 - lam
      have hμ : μ ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [μ]; linarith [hlam.2], by dsimp [μ]; linarith [hlam.1]⟩
      have hgsqL := hBdry_gsq ⟨idxL, hidxL_lt⟩ μ hμ
      dsimp only [μ] at hgsqL
      have hidxL_succ : idxL + 1 = L - i.val := by dsimp only [idxL, L, M_in, M_out] at *; omega
      have hsL_eq :
          (1 - lam) * (s_pts[L - i.val]'(by dsimp only [L] at *; omega)) +
            lam * (s_pts[L - 1 - i.val]'(by dsimp only [L] at *; omega)) =
          (1 - (1 - lam)) * (s_pts[idxL]'(by omega)) +
            (1 - lam) * (s_pts[idxL + 1]'(by omega)) := by
        simp only [hidxL_succ, idxL]
        ring
      rw [hsL_eq, hgsqL]
      have h_eq2 :
          bdry_cut[(idxL + 1) % bdry_cut.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hidxL_lt)) =
            bdry_cut[(L - i.val) % L]'(by
              have hL_pos : 0 < L := by dsimp only [L, M_in, M_out] at *; omega
              have hmod : (L - i.val) % L < L := Nat.mod_lt _ hL_pos
              dsimp only [L, M_in, M_out] at *; omega) := by
        simp only [hidxL_succ, hLen_L]
      rw [h_eq2, show (1 - (1 - lam)) = lam by ring, add_comm]

  have hCut_Ψsq : ∀ i : Fin k, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      let sR := (1 - lam) * (s_pts[M_in + i.val]'(by have hi := i.isLt; dsimp only [L] at *; omega)) +
                lam * (s_pts[M_in + i.val + 1]'(by have hi := i.isLt; dsimp only [L] at *; omega))
      let sL := (1 - lam) * (s_pts[L - i.val]'(by have hi := i.isLt; dsimp only [L] at *; omega)) +
                lam * (s_pts[L - 1 - i.val]'(by have hi := i.isLt; dsimp only [L] at *; omega))
      Ψ_sq (sqPerimParam 1 sL) = Ψ_sq (sqPerimParam 1 sR) := by
    intro i lam hlam
    obtain ⟨hR, hL⟩ := hCut_gsq i lam hlam
    dsimp only at hR hL ⊢
    change L_eval (g_sq _) = L_eval (g_sq _)
    rw [hL, hR, hL_comb, hL_comb]
    have hi := i.isLt
    have hp0 := hBdry_cut_pair i.val (le_of_lt hi)
    have hp1 := hBdry_cut_pair (i.val + 1) (Nat.succ_le_of_lt hi)
    have hmod1 : (L - (i.val + 1)) % L = L - 1 - i.val := by
      have hlt : L - (i.val + 1) < L := by dsimp only [L, M_in, M_out] at *; omega
      rw [Nat.mod_eq_of_lt hlt]
      omega
    have hb1 :
        bdry_cut[L - 1 - i.val]'(by dsimp only [L, M_in, M_out] at *; omega) =
          bdry_cut[(L - (i.val + 1)) % L]'(by
            have hL_pos : 0 < L := by dsimp only [L, M_in, M_out] at *; omega
            have hmod : (L - (i.val + 1)) % L < L := Nat.mod_lt _ hL_pos
            dsimp only [L, M_in, M_out] at *; omega) := by
      simp only [hmod1]
    rw [hp0, hb1, hp1]
    dsimp only [M_in]
    simp only [Nat.add_assoc]

  have hBot_θ : ∀ j : Fin M_in, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      let s := (1 - lam) * (s_pts[j.val]'(by have hj := j.isLt; dsimp only [L] at *; omega)) +
               lam * (s_pts[j.val + 1]'(by have hj := j.isLt; dsimp only [L] at *; omega))
      θ_map (Ψ_sq (sqPerimParam 1 s)) =
        QuotientAddGroup.mk (((1 - lam) * x_in' (j.val : ℤ) + lam * x_in' ((j.val : ℤ) + 1)) / 4) := by
    intro j lam hlam
    dsimp only
    rw [hBot_Ψsq j lam hlam]
    exact hAng_in ((1 - lam) * x_in' (j.val : ℤ) + lam * x_in' ((j.val : ℤ) + 1))

  have hTop_θ : ∀ j : Fin M_out, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      let idx := M_in + k + M_out - j.val
      let s := (1 - lam) * (s_pts[idx]'(by have hj := j.isLt; dsimp only [idx, L] at *; omega)) +
               lam * (s_pts[idx - 1]'(by have hj := j.isLt; dsimp only [idx, L] at *; omega))
      θ_map (Ψ_sq (sqPerimParam 1 s)) =
        QuotientAddGroup.mk (((1 - lam) * x_out' (j.val : ℤ) + lam * x_out' ((j.val : ℤ) + 1)) / 4) := by
    intro j lam hlam
    dsimp only
    rw [hTop_Ψsq j lam hlam]
    exact hAng_out ((1 - lam) * x_out' (j.val : ℤ) + lam * x_out' ((j.val : ℤ) + 1))

  have hε_out_one : ε_out = 1 :=
    square_annulus_quotient_winding_coherence Ψ_sq θ_map (annSurfCarrier K_core)
      M_in k M_out s_pts x_in' x_out' ε_out
      (by dsimp only [M_in]; omega) hk (by dsimp only [M_out]; omega)
      hCont_Ψsq hMaps_Ψsq hCont_θ hLen_s hHead_s hLast_s hMono_s
      hPer_xin' hε_out_cases hPer_xout'_ε hBot_θ hTop_θ hCut_Ψsq

  have hMono_xin' : StrictMono x_in' := by
    intro a b hab
    exact hMono_xin (by omega)

  have hSurj_xin' : ∀ q : ℤ, ∃ m : ℤ, x_in' m = (q : ℝ) := by
    intro q
    obtain ⟨m₀, hm₀⟩ := hSurj_xin q
    refine ⟨m₀ - (s_in : ℤ), ?_⟩
    dsimp only [x_in']
    rw [show (s_in : ℤ) + (m₀ - (s_in : ℤ)) = m₀ by ring, hm₀]

  have hMono_xout' : StrictMono x_out' := by
    intro a b hab
    have hpos := hMono_xout_ε ((s_out : ℤ) + a) ((s_out : ℤ) + b) (by omega)
    rw [hε_out_one, one_mul] at hpos
    dsimp only [x_out']
    linarith

  have hPer_xout' : ∀ m : ℤ, x_out' (m + (M_out : ℤ)) = x_out' m + 4 := by
    intro m
    have hp := hPer_xout'_ε m
    rw [hε_out_one, mul_one] at hp
    exact hp

  have hSurj_xout' : ∀ q : ℤ, ∃ m : ℤ, x_out' m = (q : ℝ) := by
    intro q
    obtain ⟨m₀, hm₀⟩ := hSurj_xout q
    refine ⟨m₀ - (s_out : ℤ), ?_⟩
    dsimp only [x_out']
    rw [show (s_out : ℤ) + (m₀ - (s_out : ℤ)) = m₀ by ring, hm₀]

  have hPerim_in_sq : ∀ s : ℝ, sqPerimParam 1 s ∈ closedSquare2 1 := by
    intro s
    have hr : ¬ ((1 : ℝ) ≤ 0) := by norm_num
    let u : ℝ := s - (8 * (1 : ℝ)) * (Int.floor (s / (8 * (1 : ℝ))) : ℝ)
    have hfl_le : (Int.floor (s / (8 * (1 : ℝ))) : ℝ) ≤ s / (8 * (1 : ℝ)) := Int.floor_le _
    have hlt_fl : s / (8 * (1 : ℝ)) < (Int.floor (s / (8 * (1 : ℝ))) : ℝ) + 1 :=
      Int.lt_floor_add_one _
    have hu0 : 0 ≤ u := by dsimp only [u]; linarith
    have hu8 : u < 8 := by dsimp only [u]; linarith
    unfold sqPerimParam closedSquare2
    simp only [hr, ↓reduceIte, Set.mem_setOf_eq]
    change |(if u < 2 * 1 then ((1 : ℝ), -1 + u)
      else if u < 4 * 1 then (3 * 1 - u, 1)
      else if u < 6 * 1 then (-1, 5 * 1 - u)
      else (-7 * 1 + u, -1)).1| ≤ 1 ∧
      |(if u < 2 * 1 then ((1 : ℝ), -1 + u)
      else if u < 4 * 1 then (3 * 1 - u, 1)
      else if u < 6 * 1 then (-1, 5 * 1 - u)
      else (-7 * 1 + u, -1)).2| ≤ 1
    split_ifs <;> refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩,
      abs_le.mpr ⟨by linarith, by linarith⟩⟩

  have hTwin_Ψsq : ∀ p₁ ∈ closedSquare2 1, ∀ p₂ ∈ closedSquare2 1,
      Ψ_sq p₁ = Ψ_sq p₂ ↔
        p₁ = p₂ ∨
        ∃ (i : Fin k) (lam : ℝ), lam ∈ Set.Icc (0 : ℝ) 1 ∧
          let pR := sqPerimParam 1
            ((1 - lam) * (s_pts[M_in + i.val]'(by have hi := i.isLt; dsimp only [L] at *; omega)) +
             lam * (s_pts[M_in + i.val + 1]'(by have hi := i.isLt; dsimp only [L] at *; omega)))
          let pL := sqPerimParam 1
            ((1 - lam) * (s_pts[L - i.val]'(by have hi := i.isLt; dsimp only [L] at *; omega)) +
             lam * (s_pts[L - 1 - i.val]'(by have hi := i.isLt; dsimp only [L] at *; omega)))
          (p₁ = pL ∧ p₂ = pR) ∨ (p₁ = pR ∧ p₂ = pL) := by
    intro p₁ hp₁ p₂ hp₂
    have hw₁_mem : g_sq p₁ ∈ combCarrier n_cut tris_cut := hBij_gsq.mapsTo hp₁
    have hw₂_mem : g_sq p₂ ∈ combCarrier n_cut tris_cut := hBij_gsq.mapsTo hp₂
    have hpb₁_mem : pushBary π_cut (g_sq p₁) ∈ combCarrier n_core tris_core := by
      rw [← hImg_push]; exact Set.mem_image_of_mem _ hw₁_mem
    have hpb₂_mem : pushBary π_cut (g_sq p₂) ∈ combCarrier n_core tris_core := by
      rw [← hImg_push]; exact Set.mem_image_of_mem _ hw₂_mem
    constructor
    · intro hEq
      have hpb_eq : pushBary π_cut (g_sq p₁) = pushBary π_cut (g_sq p₂) :=
        hInj_core hpb₁_mem hpb₂_mem hEq
      rcases (hTwin_equiv (g_sq p₁) hw₁_mem (g_sq p₂) hw₂_mem).mp hpb_eq with
        hw_eq | ⟨i, lam, hlam, hcases⟩
      · exact Or.inl (hBij_gsq.injOn hp₁ hp₂ hw_eq)
      · refine Or.inr ⟨i, lam, hlam, ?_⟩
        obtain ⟨hR, hL⟩ := hCut_gsq i lam hlam
        dsimp only at hR hL hcases ⊢
        let pR := sqPerimParam 1
          ((1 - lam) * (s_pts[M_in + i.val]'(by have hi := i.isLt; dsimp only [L] at *; omega)) +
           lam * (s_pts[M_in + i.val + 1]'(by have hi := i.isLt; dsimp only [L] at *; omega)))
        let pL := sqPerimParam 1
          ((1 - lam) * (s_pts[L - i.val]'(by have hi := i.isLt; dsimp only [L] at *; omega)) +
           lam * (s_pts[L - 1 - i.val]'(by have hi := i.isLt; dsimp only [L] at *; omega)))
        have hpR_sq : pR ∈ closedSquare2 1 := hPerim_in_sq _
        have hpL_sq : pL ∈ closedSquare2 1 := hPerim_in_sq _
        rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← hL] at h1
          rw [← hR] at h2
          exact Or.inl ⟨hBij_gsq.injOn hp₁ hpL_sq h1, hBij_gsq.injOn hp₂ hpR_sq h2⟩
        · rw [← hR] at h1
          rw [← hL] at h2
          exact Or.inr ⟨hBij_gsq.injOn hp₁ hpR_sq h1, hBij_gsq.injOn hp₂ hpL_sq h2⟩
    · rintro (rfl | ⟨i, lam, hlam, hcases⟩)
      · rfl
      · have hcut := hCut_Ψsq i lam hlam
        dsimp only at hcut hcases
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hcut
        · exact hcut.symm

  have hSeam_in_Ψ : ∀ v ∈ annModelIn, g_in v ∈ Ψ_sq '' closedSquare2 1 →
      plTorusDist v = 39 / 128 := by
    intro v hv hg
    rw [hImg_Ψsq] at hg
    exact hSeam_in v hv hg

  have hSeam_out_Ψ : ∀ u ∈ annModelOut, g_out u ∈ Ψ_sq '' closedSquare2 1 →
      plTorusDist u = 57 / 128 := by
    intro u hu hg
    rw [hImg_Ψsq] at hg
    exact hSeam_out u hu hg

  obtain ⟨domTris, f_ann, hPA_f, hInj_f, hImg_f, hOut_f, hIn_f⟩ :=
    parallelogram_strip_fold_and_three_zone_paste g_in g_out domTris_in' domTris_out'
      uTris Ψ_sq M_in k M_out s_pts x_in' x_out'
      h3In hk h3Out
      hPA_in' hDet_in' hInj_gin
      hPA_out' hDet_out' hInj_gout
      hDisj_g hSeam_in_Ψ hSeam_out_Ψ
      hPos_uTris hCont_Ψsq hAff_Ψsq
      hLen_s hHead_s hLast_s hMono_s
      hMono_xin' hPer_xin' hSurj_xin'
      hMono_xout' hPer_xout' hSurj_xout'
      hBot_Ψsq hTop_Ψsq hTwin_Ψsq

  rw [hImg_gin, hImg_Ψsq, hImg_gout] at hImg_f
  exact ⟨domTris, f_ann, hPA_f, hInj_f, hImg_f, hOut_f, hIn_f⟩

