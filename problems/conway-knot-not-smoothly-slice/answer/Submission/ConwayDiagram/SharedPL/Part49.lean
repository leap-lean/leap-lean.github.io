import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part27
import Submission.ConwayDiagram.SharedPL.Part48

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem nobs_rim_loop_homotopy_to_cand_model : ∀ (Y : Set R3) (G_lat Φ₂₁ Ψ_cap : R3 → R3)
      (D_lid : Set R3) (γ_cand : ℝ → R3)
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
       (∀ x ∈ X₂,
         ((Φ₂₁ x) 1 = -σ_ori ↔ x 1 = -1) ∧
         ((Φ₂₁ x) 1 = σ_ori ↔ x 1 = 1) ∧
         |(Φ₂₁ x) 0| ≤ 3 / 4) →
       Φ₂₁ (mkCubePt (-1 / 2, -1) 0) = mkCubePt (1 / 2, -σ_ori) 0 →
       Φ₂₁ (mkCubePt (-1 / 2, 1) 0) = mkCubePt (1 / 2, σ_ori) 0 →
       (∀ p : ℝ × ℝ,
         (mkCubePt (p.1, -1) 0 ∈ D_lid ↔ (|p.1| ≤ 1 ∧ σ * (p.1 - x_bot) ≤ 0)) ∧
         (mkCubePt (p.1, 1) 0 ∈ D_lid ↔ (|p.1| ≤ 1 ∧ σ * (p.1 - x_top) ≤ 0)) ∧
         (|p.2| ≤ 1 → (mkCubePt (-σ, p.2) 0 ∈ D_lid ∧ mkCubePt (σ, p.2) 0 ∉ D_lid))) →
       (let z_lid0 := (Φ₂₁ (mkCubePt (x_bot, -1) s_star)) 2
        (Φ₂₁ (mkCubePt (x_top, 1) s_star)) 2 = z_lid0 ∧
        |z_lid0| ≤ 1 ∧
        ∀ α ∈ Set.Icc (0 : ℝ) 1,
          if σ_side_sel then
            Ψ_cap (mkCubePt ((1 - α) * x_top + α * (-1), 1) 0) =
              (1 - α) • Φ₂₁ (mkCubePt (x_top, 1) s_star) + α • mkCubePt (1, σ_ori) z_lid0 ∧
            Ψ_cap (mkCubePt (-1, (1 - α) * 1 + α * (-1)) 0) =
              (1 - α) • mkCubePt (1, σ_ori) z_lid0 + α • mkCubePt (1, -σ_ori) z_lid0 ∧
            Ψ_cap (mkCubePt ((1 - α) * (-1) + α * x_bot, -1) 0) =
              (1 - α) • mkCubePt (1, -σ_ori) z_lid0 + α • Φ₂₁ (mkCubePt (x_bot, -1) s_star)
          else
            Ψ_cap (mkCubePt ((1 - α) * x_bot + α * 1, -1) 0) =
              (1 - α) • Φ₂₁ (mkCubePt (x_bot, -1) s_star) + α • mkCubePt (1, -σ_ori) z_lid0 ∧
            Ψ_cap (mkCubePt (1, (1 - α) * (-1) + α * 1) 0) =
              (1 - α) • mkCubePt (1, -σ_ori) z_lid0 + α • mkCubePt (1, σ_ori) z_lid0 ∧
            Ψ_cap (mkCubePt ((1 - α) * 1 + α * x_top, 1) 0) =
              (1 - α) • mkCubePt (1, σ_ori) z_lid0 + α • Φ₂₁ (mkCubePt (x_top, 1) s_star)) →
       (∀ t : ℝ,
         let p := sqPerimParam 1 (8 * t)
         (mkCubePt p 0 ∈ D_lid → γ_cand t = G_lat (Ψ_cap (mkCubePt p 0))) ∧
         (mkCubePt p 0 ∉ D_lid → γ_cand t = G_lat (nobsCollarShear3 σ ρ₀ s_star ε (mkCubePt p 0)))) →
       IsNullhomotopicLoopIn Y γ_cand →
       IsNullhomotopicLoopIn Y
         (if σ_side_sel then
            candModelLoopRight (fun p => G_lat (mkCubePt p 0)) σ_ori
          else
            candModelLoopLeft (fun p => G_lat (mkCubePt p 0)) σ_ori)) :=
by
  intro Y G_lat Φ₂₁ Ψ_cap D_lid γ_cand σ_side_sel σ_ori ρ₀ s_star ε x_bot x_top
    hCont_Glat hMaps_Glat hσ_ori hρ₀ hs_pos hε_pos hsε_le_half
    σ X₂
    hx_bot_pos hx_bot_le hx_top_pos hx_top_le
    hCont_Φ hGlat_Φ hY_Φ hBot_Φ hTop_Φ
    hPerim_D hLid hRimLoop hNull
  let B_lat : Set R3 := {z : R3 | z ∈ closedCube3 1 ∧ max (|z 0|) (|z 1|) = 1}
  let z_lid0 : ℝ := (Φ₂₁ (mkCubePt (x_bot, -1) s_star)) 2
  let γ_bdry : ℝ × ℝ → R3 := fun p => G_lat (mkCubePt p 0)
  let I : Set ℝ := Set.Icc (0 : ℝ) 1
  have hz_lid0_abs : |z_lid0| ≤ 1 := hLid.2.1
  have hLid_trace := hLid.2.2

  
  
  
  have hConv_in_Icc : ∀ {L U x y α : ℝ},
      L ≤ x → x ≤ U → L ≤ y → y ≤ U → α ∈ I →
      (1 - α) * x + α * y ∈ Set.Icc L U := by
    intro L U x y α hxL hxU hyL hyU ⟨hα0, hα1⟩
    have h1α : 0 ≤ 1 - α := by linarith
    refine ⟨?_, ?_⟩
    · calc L = (1 - α) * L + α * L := by ring
        _ ≤ (1 - α) * x + α * y :=
            add_le_add (mul_le_mul_of_nonneg_left hxL h1α)
              (mul_le_mul_of_nonneg_left hyL hα0)
    · calc (1 - α) * x + α * y
          ≤ (1 - α) * U + α * U :=
            add_le_add (mul_le_mul_of_nonneg_left hxU h1α)
              (mul_le_mul_of_nonneg_left hyU hα0)
        _ = U := by ring

  have hConv_seg : ∀ {a b α : ℝ}, a ≤ b → α ∈ I →
      (1 - α) * a + α * b ∈ Set.Icc a b :=
    fun hab hα => hConv_in_Icc le_rfl hab hab le_rfl hα

  let concatH : (ℝ × ℝ → R3) → (ℝ × ℝ → R3) → (ℝ × ℝ → R3) :=
    fun A B p => if p.1 ≤ 1 / 2 then A (2 * p.1, p.2) else B (2 * p.1 - 1, p.2)

  have hConcat : ∀ {A B : ℝ × ℝ → R3},
      ContinuousOn A (I ×ˢ I) →
      ContinuousOn B (I ×ˢ I) →
      (∀ s ∈ I, ∀ t ∈ I, A (s, t) ∈ Y) →
      (∀ s ∈ I, ∀ t ∈ I, B (s, t) ∈ Y) →
      (∀ t ∈ I, A (1, t) = B (0, t)) →
      (∀ s ∈ I, A (s, 0) = A (s, 1)) →
      (∀ s ∈ I, B (s, 0) = B (s, 1)) →
      ContinuousOn (concatH A B) (I ×ˢ I) ∧
      (∀ s ∈ I, ∀ t ∈ I, concatH A B (s, t) ∈ Y) ∧
      (∀ t ∈ I, concatH A B (0, t) = A (0, t) ∧ concatH A B (1, t) = B (1, t)) ∧
      (∀ s ∈ I, concatH A B (s, 0) = concatH A B (s, 1)) := by
    intro A B hCA hCB hMA hMB hSeam hPA hPB
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hSplit : I ×ˢ I =
          (Set.Icc (0 : ℝ) (1 / 2) ×ˢ I) ∪ (Set.Icc (1 / 2 : ℝ) 1 ×ˢ I) := by
        ext ⟨s, t⟩
        simp only [I, Set.mem_prod, Set.mem_union, Set.mem_Icc]
        constructor
        · rintro ⟨⟨hs0, hs1⟩, ht⟩
          rcases le_total s (1 / 2) with hle | hge
          · exact Or.inl ⟨⟨hs0, hle⟩, ht⟩
          · exact Or.inr ⟨⟨hge, hs1⟩, ht⟩
        · rintro (⟨⟨hs0, hle⟩, ht⟩ | ⟨⟨hge, hs1⟩, ht⟩)
          · exact ⟨⟨hs0, by linarith⟩, ht⟩
          · exact ⟨⟨by linarith, hs1⟩, ht⟩
      have hMap1 : Continuous (fun p : ℝ × ℝ => ((2 : ℝ) * p.1, p.2)) :=
        ((continuous_const.mul continuous_fst).prodMk continuous_snd)
      have hMap2 : Continuous (fun p : ℝ × ℝ => ((2 : ℝ) * p.1 - 1, p.2)) :=
        (((continuous_const.mul continuous_fst).sub continuous_const).prodMk continuous_snd)
      have hC1 : ContinuousOn (concatH A B) (Set.Icc (0 : ℝ) (1 / 2) ×ˢ I) := by
        refine (hCA.comp hMap1.continuousOn
          (fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩)).congr ?_
        intro p hp
        exact if_pos hp.1.2
      have hC2 : ContinuousOn (concatH A B) (Set.Icc (1 / 2 : ℝ) 1 ×ˢ I) := by
        refine (hCB.comp hMap2.continuousOn
          (fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩)).congr ?_
        intro p hp
        dsimp only [concatH, Function.comp_apply]
        by_cases hle : p.1 ≤ 1 / 2
        · have heq : p.1 = 1 / 2 := le_antisymm hle hp.1.1
          rw [if_pos hle, heq]
          norm_num
          exact hSeam p.2 hp.2
        · exact if_neg hle
      rw [hSplit]
      exact hC1.union_of_isClosed hC2 (isClosed_Icc.prod isClosed_Icc)
        (isClosed_Icc.prod isClosed_Icc)
    · intro s hs t ht
      dsimp only [concatH]
      split_ifs with hle
      · exact hMA (2 * s) ⟨by linarith [hs.1], by linarith⟩ t ht
      · exact hMB (2 * s - 1) ⟨by linarith, by linarith [hs.2]⟩ t ht
    · intro t _ht
      dsimp only [concatH]
      norm_num
    · intro s hs
      dsimp only [concatH]
      split_ifs with hle
      · exact hPA (2 * s) ⟨by linarith [hs.1], by linarith⟩
      · exact hPB (2 * s - 1) ⟨by linarith, by linarith [hs.2]⟩

  have hFreeStep : ∀ {α β : ℝ → R3} (H : ℝ × ℝ → R3),
      ContinuousOn H (I ×ˢ I) →
      (∀ s ∈ I, ∀ t ∈ I, H (s, t) ∈ Y) →
      (∀ t ∈ I, H (0, t) = α t ∧ H (1, t) = β t) →
      (∀ s ∈ I, H (s, 0) = H (s, 1)) →
      IsNullhomotopicLoopIn Y β →
      IsNullhomotopicLoopIn Y α := by
    intro α β H hCH hMH hEH hPH ⟨H_β, hCβ, hMβ, hEβ, hPβ⟩
    let H_dr : ℝ × ℝ → R3 := fun p => H ((1 : ℝ) - p.1, (0 : ℝ))
    have h0_I : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
    have hMap_dr : Continuous (fun p : ℝ × ℝ => ((1 : ℝ) - p.1, (0 : ℝ))) :=
      ((continuous_const.sub continuous_fst).prodMk continuous_const)
    have hC_dr : ContinuousOn H_dr (I ×ˢ I) :=
      hCH.comp hMap_dr.continuousOn
        (fun p hp => ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, h0_I⟩)
    have hM_dr : ∀ s ∈ I, ∀ t ∈ I, H_dr (s, t) ∈ Y :=
      fun s hs _ _ => hMH (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ 0 h0_I
    have hSeam1 : ∀ t ∈ I, H_β (1, t) = H_dr (0, t) := by
      intro t ht
      dsimp only [H_dr]
      rw [sub_zero, (hEβ t ht).2, (hEH 0 h0_I).2]
    obtain ⟨hC_tail, hM_tail, hE_tail, hP_tail⟩ :=
      hConcat hCβ hC_dr hMβ hM_dr hSeam1 hPβ (fun _ _ => rfl)
    have hSeam0 : ∀ t ∈ I, H (1, t) = concatH H_β H_dr (0, t) := by
      intro t ht
      rw [(hE_tail t ht).1, (hEH t ht).2, (hEβ t ht).1]
    obtain ⟨hC_tot, hM_tot, hE_tot, hP_tot⟩ :=
      hConcat hCH hC_tail hMH hM_tail hSeam0 hPH hP_tail
    refine ⟨concatH H (concatH H_β H_dr), hC_tot, hM_tot, ?_, hP_tot⟩
    intro t ht
    refine ⟨(hE_tot t ht).1.trans (hEH t ht).1, ?_⟩
    rw [(hE_tot t ht).2, (hE_tail t ht).2]
    dsimp only [H_dr]
    rw [sub_self, (hEH 0 h0_I).1]

  
  
  
  have hσ_cases : σ = 1 ∨ σ = -1 := by
    cases σ_side_sel <;> simp [σ, nobsSideSign]
  have hσ_abs : |σ| = 1 := by
    rcases hσ_cases with h | h <;> simp [h]
  have hσ_ori_abs : |σ_ori| = 1 := by
    rcases hσ_ori with h | h <;> simp [h]
  have hσ_neg_ori_abs : |-σ_ori| = 1 := by
    rw [abs_neg, hσ_ori_abs]

  have hx_bot_shift_abs : |x_bot + 1 / 2| ≤ 1 / 32 := by
    have h1 : |σ * (x_bot + 1 / 2)| ≤ ρ₀ / 4 := by
      rw [abs_of_pos hx_bot_pos]; exact hx_bot_le
    rw [abs_mul, hσ_abs, one_mul] at h1
    linarith [hρ₀.2]
  have hx_top_shift_abs : |x_top + 1 / 2| ≤ 1 / 32 := by
    have h1 : |σ * (x_top + 1 / 2)| ≤ ρ₀ / 4 := by
      rw [abs_of_pos hx_top_pos]; exact hx_top_le
    rw [abs_mul, hσ_abs, one_mul] at h1
    linarith [hρ₀.2]
  have hx_bot_Ioo : -1 < x_bot ∧ x_bot < 1 := by
    rcases abs_le.mp hx_bot_shift_abs with ⟨hlo, hhi⟩
    exact ⟨by linarith, by linarith⟩
  have hx_top_Ioo : -1 < x_top ∧ x_top < 1 := by
    rcases abs_le.mp hx_top_shift_abs with ⟨hlo, hhi⟩
    exact ⟨by linarith, by linarith⟩
  have hx_bot_abs : |x_bot| ≤ 1 := abs_le.mpr ⟨le_of_lt hx_bot_Ioo.1, le_of_lt hx_bot_Ioo.2⟩
  have hx_top_abs : |x_top| ≤ 1 := abs_le.mpr ⟨le_of_lt hx_top_Ioo.1, le_of_lt hx_top_Ioo.2⟩

  let u_top0 : ℝ := 3 - x_top
  let u_bot0 : ℝ := 7 + x_bot
  have hu_top0 : 2 < u_top0 ∧ u_top0 < 4 :=
    ⟨by dsimp [u_top0]; linarith, by dsimp [u_top0]; linarith⟩
  have hu_bot0 : 6 < u_bot0 ∧ u_bot0 < 8 :=
    ⟨by dsimp [u_bot0]; linarith, by dsimp [u_bot0]; linarith⟩

  have hCut_bounds : ∀ x₀ : ℝ, 0 ≤ nobsCollarCutoff σ ρ₀ x₀ ∧ nobsCollarCutoff σ ρ₀ x₀ ≤ 1 :=
    fun _ => ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩
  have hCut_cont : Continuous (fun x₀ : ℝ => nobsCollarCutoff σ ρ₀ x₀) := by
    unfold nobsCollarCutoff
    exact continuous_const.max
      (continuous_const.min
        (continuous_const.sub
          ((continuous_const.mul (continuous_id.add continuous_const)).div_const (ρ₀ / 2))))
  have hCut_eq_one : ∀ {x₀ : ℝ}, σ * (x₀ + 1 / 2) ≤ ρ₀ / 2 → nobsCollarCutoff σ ρ₀ x₀ = 1 := by
    intro x₀ hle
    have hρ2 : 0 < ρ₀ / 2 := by linarith [hρ₀.1]
    have hdiv : (σ * (x₀ + 1 / 2)) / (ρ₀ / 2) ≤ 1 := (div_le_one hρ2).mpr hle
    have hge1 : 1 ≤ 2 - (σ * (x₀ + 1 / 2)) / (ρ₀ / 2) := by linarith
    unfold nobsCollarCutoff
    rw [min_eq_left hge1, max_eq_right zero_le_one]
  have hCut_eq_zero : ∀ {x₀ : ℝ}, ρ₀ ≤ σ * (x₀ + 1 / 2) → nobsCollarCutoff σ ρ₀ x₀ = 0 := by
    intro x₀ hge
    have hρ2 : 0 < ρ₀ / 2 := by linarith [hρ₀.1]
    have hdiv : 2 ≤ (σ * (x₀ + 1 / 2)) / (ρ₀ / 2) := (le_div_iff₀ hρ2).mpr (by linarith)
    have hle0 : min 1 (2 - (σ * (x₀ + 1 / 2)) / (ρ₀ / 2)) ≤ 0 :=
      le_trans (min_le_right 1 _) (by linarith)
    exact max_eq_left hle0
  have hCut_bot : nobsCollarCutoff σ ρ₀ x_bot = 1 :=
    hCut_eq_one (by linarith [hx_bot_le, hρ₀.1])
  have hCut_top : nobsCollarCutoff σ ρ₀ x_top = 1 :=
    hCut_eq_one (by linarith [hx_top_le, hρ₀.1])
  have hCut_outer : nobsCollarCutoff σ ρ₀ σ = 0 := by
    apply hCut_eq_zero
    rcases hσ_cases with h | h <;> [rw [h]; rw [h]] <;> linarith [hρ₀.2]

  have hCont_mk3_1d : ∀ (fx fy fz : ℝ → ℝ),
      Continuous fx → Continuous fy → Continuous fz →
      Continuous (fun t : ℝ => mkCubePt (fx t, fy t) (fz t)) := by
    intro fx fy fz hx hy hz
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> dsimp [mkCubePt, BraidClosure.mkR3]
    · exact hx
    · exact hy
    · exact hz
  have hCont_mk3_2d : ∀ (fx fy fz : ℝ × ℝ → ℝ),
      Continuous fx → Continuous fy → Continuous fz →
      Continuous (fun w : ℝ × ℝ => mkCubePt (fx w, fy w) (fz w)) := by
    intro fx fy fz hx hy hz
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> dsimp [mkCubePt, BraidClosure.mkR3]
    · exact hx
    · exact hy
    · exact hz

  have hConv_abs1 : ∀ {a b α : ℝ}, |a| ≤ 1 → |b| ≤ 1 → α ∈ I →
      |(1 - α) * a + α * b| ≤ 1 := by
    intro a b α ha hb hα
    rcases abs_le.mp ha with ⟨ha1, ha2⟩
    rcases abs_le.mp hb with ⟨hb1, hb2⟩
    exact abs_le.mpr (hConv_in_Icc ha1 ha2 hb1 hb2 hα)

  have hMk_in_Blat : ∀ {px py z : ℝ},
      |px| ≤ 1 → |py| ≤ 1 → |z| ≤ 1 → (|px| = 1 ∨ |py| = 1) →
      mkCubePt (px, py) z ∈ B_lat := by
    intro px py z hpx hpy hz hor
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · exact hpx
      · exact hpy
      · exact hz
    · change max (|px|) (|py|) = 1
      refine le_antisymm (max_le hpx hpy) ?_
      rcases hor with hx1 | hy1
      · rw [← hx1]; exact le_max_left _ _
      · rw [← hy1]; exact le_max_right _ _

  have hLerp_in_Blat : ∀ {a b : R3} {α : ℝ},
      a ∈ closedCube3 1 → b ∈ closedCube3 1 → α ∈ I →
      ((a 0 = b 0 ∧ |a 0| = 1) ∨ (a 1 = b 1 ∧ |a 1| = 1)) →
      (1 - α) • a + α • b ∈ B_lat := by
    intro a b α ha hb hα hor
    have hcube : (1 - α) • a + α • b ∈ closedCube3 1 := by
      intro i
      change |(1 - α) * a i + α * b i| ≤ 1
      exact hConv_abs1 (ha i) (hb i) hα
    refine ⟨hcube, le_antisymm (max_le (hcube 0) (hcube 1)) ?_⟩
    rcases hor with ⟨h0eq, h0abs⟩ | ⟨h1eq, h1abs⟩
    · have hc : ((1 - α) • a + α • b) 0 = a 0 := by
        change (1 - α) * a 0 + α * b 0 = a 0
        rw [← h0eq]; ring
      rw [hc, h0abs]
      exact le_max_left _ _
    · have hc : ((1 - α) • a + α • b) 1 = a 1 := by
        change (1 - α) * a 1 + α * b 1 = a 1
        rw [← h1eq]; ring
      rw [hc, h1abs]
      exact le_max_right _ _

  have hMk_lerp : ∀ (p q : ℝ × ℝ) (z₁ z₂ α : ℝ),
      (1 - α) • mkCubePt p z₁ + α • mkCubePt q z₂ =
        mkCubePt ((1 - α) * p.1 + α * q.1, (1 - α) * p.2 + α * q.2)
          ((1 - α) * z₁ + α * z₂) := by
    intro p q z₁ z₂ α
    ext i
    fin_cases i <;> simp [mkCubePt, BraidClosure.mkR3]

  
  
  
  have hSq_lt8 : ∀ {u : ℝ}, 0 ≤ u → u < 8 →
      sqPerimParam 1 u =
        if u < 2 then (1, -1 + u)
        else if u < 4 then (3 - u, 1)
        else if u < 6 then (-1, 5 - u)
        else (-7 + u, -1) := by
    intro u hu0 hu8
    have h1 : ¬ ((1 : ℝ) ≤ 0) := by norm_num
    have hfl : Int.floor (u / 8) = 0 := by
      rw [Int.floor_eq_iff]
      exact ⟨by linarith, by linarith⟩
    simp only [sqPerimParam, h1, ↓reduceIte, mul_one, hfl, Int.cast_zero, mul_zero, sub_zero]

  have hSq_add8 : ∀ x : ℝ, sqPerimParam 1 (x + 8) = sqPerimParam 1 x := by
    intro x
    have h1 : ¬ ((1 : ℝ) ≤ 0) := by norm_num
    simp only [sqPerimParam, h1, ↓reduceIte]
    have hdiv : (x + 8) / (8 * 1) = x / (8 * 1) + 1 := by ring
    have hu : x + 8 - 8 * 1 * ↑⌊(x + 8) / (8 * 1)⌋ = x - 8 * 1 * ↑⌊x / (8 * 1)⌋ := by
      rw [hdiv, Int.floor_add_one]
      push_cast
      ring
    simp only [hu]

  have hSq_02 : ∀ u ∈ Set.Icc (0 : ℝ) 2, sqPerimParam 1 u = (1, -1 + u) := by
    intro u ⟨hu0, hu2⟩
    rw [hSq_lt8 hu0 (by linarith)]
    rcases lt_or_eq_of_le hu2 with hlt | rfl
    · simp only [hlt, ↓reduceIte]
    · norm_num

  have hSq_24 : ∀ u ∈ Set.Icc (2 : ℝ) 4, sqPerimParam 1 u = (3 - u, 1) := by
    intro u ⟨hu2, hu4⟩
    rw [hSq_lt8 (by linarith) (by linarith)]
    have hn2 : ¬ (u < 2) := not_lt.mpr hu2
    rcases lt_or_eq_of_le hu4 with hlt | rfl
    · simp only [hn2, hlt, ↓reduceIte]
    · norm_num

  have hSq_46 : ∀ u ∈ Set.Icc (4 : ℝ) 6, sqPerimParam 1 u = (-1, 5 - u) := by
    intro u ⟨hu4, hu6⟩
    rw [hSq_lt8 (by linarith) (by linarith)]
    have hn2 : ¬ (u < 2) := by linarith
    have hn4 : ¬ (u < 4) := not_lt.mpr hu4
    rcases lt_or_eq_of_le hu6 with hlt | rfl
    · simp only [hn2, hn4, hlt, ↓reduceIte]
    · norm_num

  have hSq_68 : ∀ u ∈ Set.Icc (6 : ℝ) 8, sqPerimParam 1 u = (-7 + u, -1) := by
    intro u ⟨hu6, hu8⟩
    rcases lt_or_eq_of_le hu8 with hlt | rfl
    · rw [hSq_lt8 (by linarith) hlt]
      have hn2 : ¬ (u < 2) := by linarith
      have hn4 : ¬ (u < 4) := by linarith
      have hn6 : ¬ (u < 6) := not_lt.mpr hu6
      simp only [hn2, hn4, hn6, ↓reduceIte]
    · rw [show (8 : ℝ) = 0 + 8 by ring, hSq_add8, hSq_02 0 ⟨le_rfl, by norm_num⟩]
      norm_num

  have hSq_8_10 : ∀ u ∈ Set.Icc (8 : ℝ) 10, sqPerimParam 1 u = (1, -9 + u) := by
    intro u ⟨hu8, hu10⟩
    rw [show u = (u - 8) + 8 by ring, hSq_add8,
      hSq_02 (u - 8) ⟨by linarith, by linarith⟩]
    ext <;> dsimp <;> ring

  have hSq_10_12 : ∀ u ∈ Set.Icc (10 : ℝ) 12, sqPerimParam 1 u = (11 - u, 1) := by
    intro u ⟨hu10, hu12⟩
    rw [show u = (u - 8) + 8 by ring, hSq_add8,
      hSq_24 (u - 8) ⟨by linarith, by linarith⟩]
    ext <;> dsimp <;> ring

  have hCand_1_eq_0 : γ_cand 1 = γ_cand 0 := by
    have hp : sqPerimParam 1 (8 * 1) = sqPerimParam 1 (8 * 0) := by
      rw [mul_one, mul_zero, show (8 : ℝ) = 0 + 8 by ring, hSq_add8]
    by_cases hIn : mkCubePt (sqPerimParam 1 (8 * 0)) 0 ∈ D_lid
    · rw [(hRimLoop 1).1 (by rwa [hp]), (hRimLoop 0).1 hIn, hp]
    · rw [(hRimLoop 1).2 (by rwa [hp]), (hRimLoop 0).2 hIn, hp]

  have hShear_mk0 : ∀ (px py : ℝ),
      nobsCollarShear3 σ ρ₀ s_star ε (mkCubePt (px, py) 0) =
        mkCubePt (px, py) (s_star * nobsCollarCutoff σ ρ₀ px) := by
    intro px py
    ext i
    fin_cases i <;> simp [nobsCollarShear3, mkCubePt, BraidClosure.mkR3]

  let ramp : ℝ → ℝ → ℝ → ℝ :=
    fun a b t => max (0 : ℝ) (min 1 ((t - a) / (b - a)))

  have hRamp_cont : ∀ a b : ℝ, Continuous (fun t => ramp a b t) :=
    fun a b => continuous_const.max
      (continuous_const.min ((continuous_id.sub continuous_const).div_const (b - a)))
  have hRamp_bounds : ∀ a b t : ℝ, 0 ≤ ramp a b t ∧ ramp a b t ≤ 1 :=
    fun _ _ _ => ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩
  have hRamp_le : ∀ {a b t : ℝ}, a < b → t ≤ a → ramp a b t = 0 := by
    intro a b t hab hle
    have hdiv : (t - a) / (b - a) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (le_of_lt (sub_pos.mpr hab))
    exact max_eq_left (le_trans (min_le_right 1 _) hdiv)
  have hRamp_ge : ∀ {a b t : ℝ}, a < b → b ≤ t → ramp a b t = 1 := by
    intro a b t hab hge
    have hdiv : 1 ≤ (t - a) / (b - a) :=
      (one_le_div (sub_pos.mpr hab)).mpr (by linarith)
    unfold ramp
    rw [min_eq_left hdiv, max_eq_right zero_le_one]
  have hRamp_mem : ∀ {a b t : ℝ}, a < b → a ≤ t → t ≤ b →
      ramp a b t = (t - a) / (b - a) := by
    intro a b t hab ha hb
    have hba : 0 < b - a := sub_pos.mpr hab
    have h0 : 0 ≤ (t - a) / (b - a) := div_nonneg (sub_nonneg.mpr ha) (le_of_lt hba)
    have h1 : (t - a) / (b - a) ≤ 1 := (div_le_one hba).mpr (by linarith)
    unfold ramp
    rw [min_eq_right h1, max_eq_right h0]

  
  
  
  have hStage1 : ∃ (g₁ : ℝ → R3) (K₁ : ℝ × ℝ → R3),
      ContinuousOn g₁ (Set.Icc (-8 : ℝ) 16) ∧
      (∀ u ∈ Set.Icc (-8 : ℝ) 16, g₁ u ∈ Y) ∧
      (∀ u ∈ Set.Icc (-8 : ℝ) 8, g₁ (u + 8) = g₁ u) ∧
      (∀ α ∈ I,
        if σ_side_sel then
          g₁ ((1 - α) * 0 + α * 2) = γ_bdry (1, -1 + 2 * α) ∧
          g₁ ((1 - α) * 2 + α * u_top0) = γ_bdry (1 - (3 / 2) * α, 1) ∧
          g₁ ((1 - α) * u_top0 + α * 4) = γ_bdry ((1 + α) / 2, σ_ori) ∧
          g₁ ((1 - α) * 4 + α * 6) = γ_bdry (1, (1 - 2 * α) * σ_ori) ∧
          g₁ ((1 - α) * 6 + α * u_bot0) = γ_bdry (1 - α / 2, -σ_ori) ∧
          g₁ ((1 - α) * u_bot0 + α * 8) = γ_bdry (-1 / 2 + (3 / 2) * α, -1)
        else
          g₁ ((1 - α) * 0 + α * 2) = γ_bdry (1, (-1 + 2 * α) * σ_ori) ∧
          g₁ ((1 - α) * 2 + α * u_top0) = γ_bdry (1 - α / 2, σ_ori) ∧
          g₁ ((1 - α) * u_top0 + α * 4) = γ_bdry (-1 / 2 - α / 2, 1) ∧
          g₁ ((1 - α) * 4 + α * 6) = γ_bdry (-1, 1 - 2 * α) ∧
          g₁ ((1 - α) * 6 + α * u_bot0) = γ_bdry (-1 + α / 2, -1) ∧
          g₁ ((1 - α) * u_bot0 + α * 8) = γ_bdry ((1 + α) / 2, -σ_ori)) ∧
      ContinuousOn K₁ (I ×ˢ I) ∧
      (∀ s ∈ I, ∀ t ∈ I, K₁ (s, t) ∈ Y) ∧
      (∀ t ∈ I, K₁ (0, t) = g₁ (8 * t) ∧ K₁ (1, t) = γ_cand t) ∧
      (∀ s ∈ I, K₁ (s, 0) = K₁ (s, 1)) := by
    let zt_bot : ℝ → R3 :=
      fun τ => mkCubePt ((1 - τ) * x_bot + τ * (-1 / 2), -1) ((1 - τ) * s_star)
    let zt_top : ℝ → R3 :=
      fun τ => mkCubePt ((1 - τ) * x_top + τ * (-1 / 2), 1) ((1 - τ) * s_star)
    let x_zt_bot : ℝ → ℝ := fun τ => (1 - τ) * x_bot + τ * (-1 / 2)
    let x_zt_top : ℝ → ℝ := fun τ => (1 - τ) * x_top + τ * (-1 / 2)
    let zl_bot : ℝ → R3 := fun τ => Φ₂₁ (zt_bot τ)
    let zl_top : ℝ → R3 := fun τ => Φ₂₁ (zt_top τ)
    let c_neg : ℝ → R3 := fun τ => mkCubePt (1, -σ_ori) ((1 - τ) * z_lid0)
    let c_pos : ℝ → R3 := fun τ => mkCubePt (1, σ_ori) ((1 - τ) * z_lid0)

    have hCont_x_bot : Continuous x_zt_bot :=
      ((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)
    have hCont_x_top : Continuous x_zt_top :=
      ((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)
    have hCont_zt_bot : Continuous zt_bot :=
      hCont_mk3_1d _ _ _ hCont_x_bot continuous_const
        ((continuous_const.sub continuous_id).mul continuous_const)
    have hCont_zt_top : Continuous zt_top :=
      hCont_mk3_1d _ _ _ hCont_x_top continuous_const
        ((continuous_const.sub continuous_id).mul continuous_const)
    have hCont_c_neg : Continuous c_neg :=
      hCont_mk3_1d _ _ _ continuous_const continuous_const
        ((continuous_const.sub continuous_id).mul continuous_const)
    have hCont_c_pos : Continuous c_pos :=
      hCont_mk3_1d _ _ _ continuous_const continuous_const
        ((continuous_const.sub continuous_id).mul continuous_const)

    have hZt_bot_mem : ∀ τ ∈ I, zt_bot τ ∈ X₂ ∧ zt_bot τ ∈ B_lat := by
      intro τ hτ
      have hx_abs : |x_zt_bot τ| ≤ 1 := hConv_abs1 hx_bot_abs (by norm_num) hτ
      have hz_nonneg : 0 ≤ (1 - τ) * s_star :=
        mul_nonneg (by linarith [hτ.2]) (le_of_lt hs_pos)
      have hz_le_s : |(1 - τ) * s_star| ≤ s_star := by
        rw [abs_of_nonneg hz_nonneg]
        exact mul_le_of_le_one_left (le_of_lt hs_pos) (by linarith [hτ.1])
      have hz_le_se : |(1 - τ) * s_star| ≤ s_star + ε := by linarith
      have hz_le_1 : |(1 - τ) * s_star| ≤ 1 := by linarith
      have hBlat : zt_bot τ ∈ B_lat :=
        hMk_in_Blat hx_abs (by norm_num) hz_le_1 (Or.inr (by norm_num))
      have hsh : σ * (((1 - τ) * x_bot + τ * (-1 / 2)) + 1 / 2) =
          (1 - τ) * (σ * (x_bot + 1 / 2)) := by ring
      have hcol0 : 0 ≤ σ * ((zt_bot τ) 0 + 1 / 2) := by
        change 0 ≤ σ * (((1 - τ) * x_bot + τ * (-1 / 2)) + 1 / 2)
        rw [hsh]
        exact mul_nonneg (by linarith [hτ.2]) (le_of_lt hx_bot_pos)
      have hcol1 : σ * ((zt_bot τ) 0 + 1 / 2) ≤ ρ₀ := by
        change σ * (((1 - τ) * x_bot + τ * (-1 / 2)) + 1 / 2) ≤ ρ₀
        rw [hsh]
        have hle_q : (1 - τ) * (σ * (x_bot + 1 / 2)) ≤ 1 * (ρ₀ / 4) :=
          mul_le_mul (by linarith [hτ.1]) hx_bot_le (le_of_lt hx_bot_pos) zero_le_one
        linarith [hρ₀.1]
      exact ⟨⟨hBlat.1, ⟨⟨hBlat.1 0, hBlat.1 1⟩, hcol0, hcol1⟩, hz_le_se⟩, hBlat⟩

    have hZt_top_mem : ∀ τ ∈ I, zt_top τ ∈ X₂ ∧ zt_top τ ∈ B_lat := by
      intro τ hτ
      have hx_abs : |x_zt_top τ| ≤ 1 := hConv_abs1 hx_top_abs (by norm_num) hτ
      have hz_nonneg : 0 ≤ (1 - τ) * s_star :=
        mul_nonneg (by linarith [hτ.2]) (le_of_lt hs_pos)
      have hz_le_s : |(1 - τ) * s_star| ≤ s_star := by
        rw [abs_of_nonneg hz_nonneg]
        exact mul_le_of_le_one_left (le_of_lt hs_pos) (by linarith [hτ.1])
      have hz_le_se : |(1 - τ) * s_star| ≤ s_star + ε := by linarith
      have hz_le_1 : |(1 - τ) * s_star| ≤ 1 := by linarith
      have hBlat : zt_top τ ∈ B_lat :=
        hMk_in_Blat hx_abs (by norm_num) hz_le_1 (Or.inr (by norm_num))
      have hsh : σ * (((1 - τ) * x_top + τ * (-1 / 2)) + 1 / 2) =
          (1 - τ) * (σ * (x_top + 1 / 2)) := by ring
      have hcol0 : 0 ≤ σ * ((zt_top τ) 0 + 1 / 2) := by
        change 0 ≤ σ * (((1 - τ) * x_top + τ * (-1 / 2)) + 1 / 2)
        rw [hsh]
        exact mul_nonneg (by linarith [hτ.2]) (le_of_lt hx_top_pos)
      have hcol1 : σ * ((zt_top τ) 0 + 1 / 2) ≤ ρ₀ := by
        change σ * (((1 - τ) * x_top + τ * (-1 / 2)) + 1 / 2) ≤ ρ₀
        rw [hsh]
        have hle_q : (1 - τ) * (σ * (x_top + 1 / 2)) ≤ 1 * (ρ₀ / 4) :=
          mul_le_mul (by linarith [hτ.1]) hx_top_le (le_of_lt hx_top_pos) zero_le_one
        linarith [hρ₀.1]
      exact ⟨⟨hBlat.1, ⟨⟨hBlat.1 0, hBlat.1 1⟩, hcol0, hcol1⟩, hz_le_se⟩, hBlat⟩

    have hCont_zl_bot : ContinuousOn zl_bot I :=
      hCont_Φ.comp hCont_zt_bot.continuousOn (fun τ hτ => (hZt_bot_mem τ hτ).1)
    have hCont_zl_top : ContinuousOn zl_top I :=
      hCont_Φ.comp hCont_zt_top.continuousOn (fun τ hτ => (hZt_top_mem τ hτ).1)

    have hZl_bot_props : ∀ τ ∈ I,
        zl_bot τ ∈ closedCube3 1 ∧ (zl_bot τ) 1 = -σ_ori ∧
        G_lat (zl_bot τ) = G_lat (zt_bot τ) := by
      intro τ hτ
      obtain ⟨hX2, hBl⟩ := hZt_bot_mem τ hτ
      obtain ⟨hCube, hEqG⟩ := hGlat_Φ (zt_bot τ) hX2 hBl.2
      exact ⟨hCube, (hY_Φ (zt_bot τ) hX2).1.mpr rfl, hEqG⟩

    have hZl_top_props : ∀ τ ∈ I,
        zl_top τ ∈ closedCube3 1 ∧ (zl_top τ) 1 = σ_ori ∧
        G_lat (zl_top τ) = G_lat (zt_top τ) := by
      intro τ hτ
      obtain ⟨hX2, hBl⟩ := hZt_top_mem τ hτ
      obtain ⟨hCube, hEqG⟩ := hGlat_Φ (zt_top τ) hX2 hBl.2
      exact ⟨hCube, (hY_Φ (zt_top τ) hX2).2.1.mpr rfl, hEqG⟩

    have hC_neg_Blat : ∀ τ ∈ I, c_neg τ ∈ B_lat := by
      intro τ hτ
      have hz : |(1 - τ) * z_lid0| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg (by linarith [hτ.2])]
        exact le_trans (mul_le_of_le_one_left (abs_nonneg _) (by linarith [hτ.1])) hz_lid0_abs
      exact hMk_in_Blat (by norm_num) (le_of_eq hσ_neg_ori_abs) hz (Or.inl (by norm_num))

    have hC_pos_Blat : ∀ τ ∈ I, c_pos τ ∈ B_lat := by
      intro τ hτ
      have hz : |(1 - τ) * z_lid0| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg (by linarith [hτ.2])]
        exact le_trans (mul_le_of_le_one_left (abs_nonneg _) (by linarith [hτ.1])) hz_lid0_abs
      exact hMk_in_Blat (by norm_num) (le_of_eq hσ_ori_abs) hz (Or.inl (by norm_num))

    have hx_bot0 : x_zt_bot 0 = x_bot := by dsimp [x_zt_bot]; ring
    have hx_top0 : x_zt_top 0 = x_top := by dsimp [x_zt_top]; ring
    have hx_bot1 : x_zt_bot 1 = -1 / 2 := by dsimp [x_zt_bot]; ring
    have hx_top1 : x_zt_top 1 = -1 / 2 := by dsimp [x_zt_top]; ring
    have hzt_bot0 : zt_bot 0 = mkCubePt (x_bot, -1) s_star := by
      ext i; fin_cases i <;> simp [zt_bot, mkCubePt, BraidClosure.mkR3]
    have hzt_top0 : zt_top 0 = mkCubePt (x_top, 1) s_star := by
      ext i; fin_cases i <;> simp [zt_top, mkCubePt, BraidClosure.mkR3]
    have hzt_bot1 : zt_bot 1 = mkCubePt (-1 / 2, -1) 0 := by
      ext i; fin_cases i <;> simp [zt_bot, mkCubePt, BraidClosure.mkR3]
    have hzt_top1 : zt_top 1 = mkCubePt (-1 / 2, 1) 0 := by
      ext i; fin_cases i <;> simp [zt_top, mkCubePt, BraidClosure.mkR3]
    have hzl_bot0 : zl_bot 0 = Φ₂₁ (mkCubePt (x_bot, -1) s_star) := by
      dsimp only [zl_bot]; rw [hzt_bot0]
    have hzl_top0 : zl_top 0 = Φ₂₁ (mkCubePt (x_top, 1) s_star) := by
      dsimp only [zl_top]; rw [hzt_top0]
    have hzl_bot1 : zl_bot 1 = mkCubePt (1 / 2, -σ_ori) 0 := by
      dsimp only [zl_bot]; rw [hzt_bot1, hBot_Φ]
    have hzl_top1 : zl_top 1 = mkCubePt (1 / 2, σ_ori) 0 := by
      dsimp only [zl_top]; rw [hzt_top1, hTop_Φ]
    have hc_neg0 : c_neg 0 = mkCubePt (1, -σ_ori) z_lid0 := by
      ext i; fin_cases i <;> simp [c_neg, mkCubePt, BraidClosure.mkR3]
    have hc_pos0 : c_pos 0 = mkCubePt (1, σ_ori) z_lid0 := by
      ext i; fin_cases i <;> simp [c_pos, mkCubePt, BraidClosure.mkR3]
    have hc_neg1 : c_neg 1 = mkCubePt (1, -σ_ori) 0 := by
      ext i; fin_cases i <;> simp [c_neg, mkCubePt, BraidClosure.mkR3]
    have hc_pos1 : c_pos 1 = mkCubePt (1, σ_ori) 0 := by
      ext i; fin_cases i <;> simp [c_pos, mkCubePt, BraidClosure.mkR3]

    let lidStrip : ℝ → ℝ → (ℝ → R3) → (ℝ → R3) → ℝ × ℝ → R3 :=
      fun a b A B p =>
        let α := (p.2 - a) / (b - a)
        G_lat ((1 - α) • A p.1 + α • B p.1)

    have hLidStrip : ∀ (a b : ℝ) (A B : ℝ → R3),
        a < b →
        ContinuousOn A I →
        ContinuousOn B I →
        (∀ τ ∈ I, A τ ∈ closedCube3 1 ∧ B τ ∈ closedCube3 1 ∧
          ((A τ 0 = B τ 0 ∧ |A τ 0| = 1) ∨ (A τ 1 = B τ 1 ∧ |A τ 1| = 1))) →
        ContinuousOn (lidStrip a b A B) (I ×ˢ Set.Icc a b) ∧
        (∀ τ ∈ I, ∀ u ∈ Set.Icc a b, lidStrip a b A B (τ, u) ∈ Y) ∧
        (∀ τ : ℝ, lidStrip a b A B (τ, a) = G_lat (A τ)) ∧
        (∀ τ : ℝ, lidStrip a b A B (τ, b) = G_lat (B τ)) ∧
        (∀ (τ α : ℝ), lidStrip a b A B (τ, (1 - α) * a + α * b) =
          G_lat ((1 - α) • A τ + α • B τ)) := by
      intro a b A B hab hCA hCB hAB
      have hba_pos : 0 < b - a := sub_pos.mpr hab
      have hba_ne : b - a ≠ 0 := ne_of_gt hba_pos
      let raw : ℝ × ℝ → R3 := fun p =>
        ((1 - (p.2 - a) / (b - a))) • A p.1 + ((p.2 - a) / (b - a)) • B p.1
      have hα_cont : Continuous (fun p : ℝ × ℝ => (p.2 - a) / (b - a)) :=
        (continuous_snd.sub continuous_const).div_const (b - a)
      have hRaw_cont : ContinuousOn raw (I ×ˢ Set.Icc a b) :=
        ((continuous_const.sub hα_cont).continuousOn.smul
          (hCA.comp continuous_fst.continuousOn (fun _ hp => hp.1))).add
        (hα_cont.continuousOn.smul
          (hCB.comp continuous_fst.continuousOn (fun _ hp => hp.1)))
      have hRaw_maps : Set.MapsTo raw (I ×ˢ Set.Icc a b) B_lat := by
        rintro ⟨τ, u⟩ ⟨hτ, hu⟩
        have hα_I : (u - a) / (b - a) ∈ I :=
          ⟨div_nonneg (sub_nonneg.mpr hu.1) (le_of_lt hba_pos),
           (div_le_one hba_pos).mpr (by linarith [hu.2])⟩
        obtain ⟨hAc, hBc, hor⟩ := hAB τ hτ
        exact hLerp_in_Blat hAc hBc hα_I hor
      refine ⟨hCont_Glat.comp hRaw_cont hRaw_maps,
        fun τ hτ u hu => hMaps_Glat (hRaw_maps ⟨hτ, hu⟩), ?_, ?_, ?_⟩
      · intro τ
        dsimp only [lidStrip]
        rw [sub_self, zero_div, sub_zero, one_smul, zero_smul, add_zero]
      · intro τ
        dsimp only [lidStrip]
        rw [div_self hba_ne, sub_self, zero_smul, one_smul, zero_add]
      · intro τ α
        dsimp only [lidStrip]
        have hratio : ((1 - α) * a + α * b - a) / (b - a) = α := by
          field_simp [hba_ne]; ring
        rw [hratio]

    let shearStrip : ℝ → ℝ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ → ℝ → ℝ × ℝ → R3 :=
      fun a b fL fR cL cR y₀ p =>
        let α := (p.2 - a) / (b - a)
        G_lat (mkCubePt ((1 - α) * fL p.1 + α * fR p.1, y₀)
          ((1 - p.1) * s_star * nobsCollarCutoff σ ρ₀ ((1 - α) * cL + α * cR)))

    have hShearStrip : ∀ (a b : ℝ) (fL fR : ℝ → ℝ) (cL cR y₀ : ℝ),
        a < b →
        |y₀| = 1 →
        Continuous fL →
        Continuous fR →
        (∀ τ ∈ I, |fL τ| ≤ 1 ∧ |fR τ| ≤ 1) →
        ContinuousOn (shearStrip a b fL fR cL cR y₀) (I ×ˢ Set.Icc a b) ∧
        (∀ τ ∈ I, ∀ u ∈ Set.Icc a b, shearStrip a b fL fR cL cR y₀ (τ, u) ∈ Y) ∧
        (∀ τ : ℝ, shearStrip a b fL fR cL cR y₀ (τ, a) =
          G_lat (mkCubePt (fL τ, y₀) ((1 - τ) * s_star * nobsCollarCutoff σ ρ₀ cL))) ∧
        (∀ τ : ℝ, shearStrip a b fL fR cL cR y₀ (τ, b) =
          G_lat (mkCubePt (fR τ, y₀) ((1 - τ) * s_star * nobsCollarCutoff σ ρ₀ cR))) ∧
        (∀ (τ α : ℝ), shearStrip a b fL fR cL cR y₀ (τ, (1 - α) * a + α * b) =
          G_lat (mkCubePt ((1 - α) * fL τ + α * fR τ, y₀)
            ((1 - τ) * s_star * nobsCollarCutoff σ ρ₀ ((1 - α) * cL + α * cR)))) := by
      intro a b fL fR cL cR y₀ hab hy₀ hCL hCR hf_abs
      have hba_pos : 0 < b - a := sub_pos.mpr hab
      have hba_ne : b - a ≠ 0 := ne_of_gt hba_pos
      let α_fn : ℝ × ℝ → ℝ := fun p => (p.2 - a) / (b - a)
      have hα_cont : Continuous α_fn :=
        (continuous_snd.sub continuous_const).div_const (b - a)
      let raw : ℝ × ℝ → R3 := fun p =>
        mkCubePt ((1 - α_fn p) * fL p.1 + α_fn p * fR p.1, y₀)
          ((1 - p.1) * s_star * nobsCollarCutoff σ ρ₀ ((1 - α_fn p) * cL + α_fn p * cR))
      have hRaw_cont : Continuous raw :=
        hCont_mk3_2d _ _ _
          (((continuous_const.sub hα_cont).mul (hCL.comp continuous_fst)).add
            (hα_cont.mul (hCR.comp continuous_fst)))
          continuous_const
          (((continuous_const.sub continuous_fst).mul continuous_const).mul
            (hCut_cont.comp
              (((continuous_const.sub hα_cont).mul continuous_const).add
                (hα_cont.mul continuous_const))))
      have hRaw_maps : Set.MapsTo raw (I ×ˢ Set.Icc a b) B_lat := by
        rintro ⟨τ, u⟩ ⟨hτ, hu⟩
        have hα_I : α_fn (τ, u) ∈ I :=
          ⟨div_nonneg (sub_nonneg.mpr hu.1) (le_of_lt hba_pos),
           (div_le_one hba_pos).mpr (by linarith [hu.2])⟩
        obtain ⟨hL1, hR1⟩ := hf_abs τ hτ
        have hx1 : |(1 - α_fn (τ, u)) * fL τ + α_fn (τ, u) * fR τ| ≤ 1 :=
          hConv_abs1 hL1 hR1 hα_I
        obtain ⟨hc0, hc1⟩ := hCut_bounds ((1 - α_fn (τ, u)) * cL + α_fn (τ, u) * cR)
        have hz_nonneg : 0 ≤ (1 - τ) * s_star *
            nobsCollarCutoff σ ρ₀ ((1 - α_fn (τ, u)) * cL + α_fn (τ, u) * cR) :=
          mul_nonneg (mul_nonneg (by linarith [hτ.2]) (le_of_lt hs_pos)) hc0
        have hz_le : |(1 - τ) * s_star *
            nobsCollarCutoff σ ρ₀ ((1 - α_fn (τ, u)) * cL + α_fn (τ, u) * cR)| ≤ 1 := by
          rw [abs_of_nonneg hz_nonneg]
          have h1 : (1 - τ) * s_star ≤ s_star :=
            mul_le_of_le_one_left (le_of_lt hs_pos) (by linarith [hτ.1])
          have h2 : ((1 - τ) * s_star) *
              nobsCollarCutoff σ ρ₀ ((1 - α_fn (τ, u)) * cL + α_fn (τ, u) * cR) ≤ s_star * 1 :=
            mul_le_mul h1 hc1 hc0 (le_of_lt hs_pos)
          linarith
        exact hMk_in_Blat hx1 (le_of_eq hy₀) hz_le (Or.inr hy₀)
      refine ⟨hCont_Glat.comp hRaw_cont.continuousOn hRaw_maps,
        fun τ hτ u hu => hMaps_Glat (hRaw_maps ⟨hτ, hu⟩), ?_, ?_, ?_⟩
      · intro τ
        dsimp only [shearStrip]
        rw [sub_self, zero_div, sub_zero, one_mul, zero_mul, add_zero, one_mul, zero_mul, add_zero]
      · intro τ
        dsimp only [shearStrip]
        rw [div_self hba_ne, sub_self, zero_mul, one_mul, zero_add, zero_mul, one_mul, zero_add]
      · intro τ α
        dsimp only [shearStrip]
        have hratio : ((1 - α) * a + α * b - a) / (b - a) = α := by
          field_simp [hba_ne]; ring
        rw [hratio]

    have hPaste2 : ∀ {a b c : ℝ} {P Q : ℝ × ℝ → R3},
        a ≤ b → b ≤ c →
        ContinuousOn P (I ×ˢ Set.Icc a b) →
        ContinuousOn Q (I ×ˢ Set.Icc b c) →
        (∀ τ ∈ I, P (τ, b) = Q (τ, b)) →
        let PQ : ℝ × ℝ → R3 := fun p => if p.2 ≤ b then P p else Q p
        ContinuousOn PQ (I ×ˢ Set.Icc a c) ∧
        (∀ τ ∈ I, ∀ u ∈ Set.Icc a b, PQ (τ, u) = P (τ, u)) ∧
        (∀ τ ∈ I, ∀ u ∈ Set.Icc b c, PQ (τ, u) = Q (τ, u)) := by
      intro a b c P Q hab hbc hCP hCQ hSeam
      let PQ : ℝ × ℝ → R3 := fun p => if p.2 ≤ b then P p else Q p
      have hLeft : ∀ τ ∈ I, ∀ u ∈ Set.Icc a b, PQ (τ, u) = P (τ, u) :=
        fun _ _ _ hu => if_pos hu.2
      have hRight : ∀ τ ∈ I, ∀ u ∈ Set.Icc b c, PQ (τ, u) = Q (τ, u) := by
        intro τ hτ u hu
        dsimp only [PQ]
        by_cases hle : u ≤ b
        · have heq : u = b := le_antisymm hle hu.1
          rw [if_pos hle, heq]
          exact hSeam τ hτ
        · exact if_neg hle
      have hSplit : I ×ˢ Set.Icc a c = (I ×ˢ Set.Icc a b) ∪ (I ×ˢ Set.Icc b c) := by
        ext ⟨τ, u⟩
        simp only [Set.mem_prod, Set.mem_union, Set.mem_Icc]
        constructor
        · rintro ⟨hτ, hu_a, hu_c⟩
          rcases le_total u b with hle | hge
          · exact Or.inl ⟨hτ, hu_a, hle⟩
          · exact Or.inr ⟨hτ, hge, hu_c⟩
        · rintro (⟨hτ, hu_a, hle⟩ | ⟨hτ, hge, hu_c⟩)
          · exact ⟨hτ, hu_a, le_trans hle hbc⟩
          · exact ⟨hτ, le_trans hab hge, hu_c⟩
      have hCont : ContinuousOn PQ (I ×ˢ Set.Icc a c) := by
        rw [hSplit]
        exact (hCP.congr (fun p hp => hLeft p.1 hp.1 p.2 hp.2)).union_of_isClosed
          (hCQ.congr (fun p hp => hRight p.1 hp.1 p.2 hp.2))
          (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc)
      exact ⟨hCont, hLeft, hRight⟩

    have hPaste6 : ∀ (P₀ P₁ P₂ P₃ P₄ P₅ : ℝ × ℝ → R3),
        ContinuousOn P₀ (I ×ˢ Set.Icc 0 2) →
        ContinuousOn P₁ (I ×ˢ Set.Icc 2 u_top0) →
        ContinuousOn P₂ (I ×ˢ Set.Icc u_top0 4) →
        ContinuousOn P₃ (I ×ˢ Set.Icc 4 6) →
        ContinuousOn P₄ (I ×ˢ Set.Icc 6 u_bot0) →
        ContinuousOn P₅ (I ×ˢ Set.Icc u_bot0 8) →
        (∀ τ ∈ I, ∀ u ∈ Set.Icc 0 2, P₀ (τ, u) ∈ Y) →
        (∀ τ ∈ I, ∀ u ∈ Set.Icc 2 u_top0, P₁ (τ, u) ∈ Y) →
        (∀ τ ∈ I, ∀ u ∈ Set.Icc u_top0 4, P₂ (τ, u) ∈ Y) →
        (∀ τ ∈ I, ∀ u ∈ Set.Icc 4 6, P₃ (τ, u) ∈ Y) →
        (∀ τ ∈ I, ∀ u ∈ Set.Icc 6 u_bot0, P₄ (τ, u) ∈ Y) →
        (∀ τ ∈ I, ∀ u ∈ Set.Icc u_bot0 8, P₅ (τ, u) ∈ Y) →
        (∀ τ ∈ I, P₀ (τ, 2) = P₁ (τ, 2)) →
        (∀ τ ∈ I, P₁ (τ, u_top0) = P₂ (τ, u_top0)) →
        (∀ τ ∈ I, P₂ (τ, 4) = P₃ (τ, 4)) →
        (∀ τ ∈ I, P₃ (τ, 6) = P₄ (τ, 6)) →
        (∀ τ ∈ I, P₄ (τ, u_bot0) = P₅ (τ, u_bot0)) →
        ∃ F : ℝ × ℝ → R3,
          ContinuousOn F (I ×ˢ Set.Icc 0 8) ∧
          (∀ τ ∈ I, ∀ u ∈ Set.Icc 0 8, F (τ, u) ∈ Y) ∧
          (∀ τ ∈ I, ∀ u ∈ Set.Icc 0 2, F (τ, u) = P₀ (τ, u)) ∧
          (∀ τ ∈ I, ∀ u ∈ Set.Icc 2 u_top0, F (τ, u) = P₁ (τ, u)) ∧
          (∀ τ ∈ I, ∀ u ∈ Set.Icc u_top0 4, F (τ, u) = P₂ (τ, u)) ∧
          (∀ τ ∈ I, ∀ u ∈ Set.Icc 4 6, F (τ, u) = P₃ (τ, u)) ∧
          (∀ τ ∈ I, ∀ u ∈ Set.Icc 6 u_bot0, F (τ, u) = P₄ (τ, u)) ∧
          (∀ τ ∈ I, ∀ u ∈ Set.Icc u_bot0 8, F (τ, u) = P₅ (τ, u)) := by
      intro P₀ P₁ P₂ P₃ P₄ P₅ hC0 hC1 hC2 hC3 hC4 hC5 hM0 hM1 hM2 hM3 hM4 hM5
        hS01 hS12 hS23 hS34 hS45
      let F45 : ℝ × ℝ → R3 := fun p => if p.2 ≤ u_bot0 then P₄ p else P₅ p
      let F35 : ℝ × ℝ → R3 := fun p => if p.2 ≤ 6 then P₃ p else F45 p
      let F25 : ℝ × ℝ → R3 := fun p => if p.2 ≤ 4 then P₂ p else F35 p
      let F15 : ℝ × ℝ → R3 := fun p => if p.2 ≤ u_top0 then P₁ p else F25 p
      let F05 : ℝ × ℝ → R3 := fun p => if p.2 ≤ 2 then P₀ p else F15 p
      obtain ⟨hC45, hL45, hR45⟩ :=
        hPaste2 (le_of_lt hu_bot0.1) (le_of_lt hu_bot0.2) hC4 hC5 hS45
      obtain ⟨hC35, hL35, hR35⟩ :=
        hPaste2 (by norm_num : (4 : ℝ) ≤ 6) (by linarith [hu_bot0.2] : (6 : ℝ) ≤ 8) hC3 hC45
          (fun τ hτ => (hS34 τ hτ).trans (hL45 τ hτ 6 ⟨le_rfl, le_of_lt hu_bot0.1⟩).symm)
      obtain ⟨hC25, hL25, hR25⟩ :=
        hPaste2 (le_of_lt hu_top0.2) (by norm_num : (4 : ℝ) ≤ 8) hC2 hC35
          (fun τ hτ => (hS23 τ hτ).trans (hL35 τ hτ 4 ⟨le_rfl, by norm_num⟩).symm)
      obtain ⟨hC15, hL15, hR15⟩ :=
        hPaste2 (le_of_lt hu_top0.1) (by linarith [hu_top0.2] : u_top0 ≤ 8) hC1 hC25
          (fun τ hτ => (hS12 τ hτ).trans (hL25 τ hτ u_top0 ⟨le_rfl, le_of_lt hu_top0.2⟩).symm)
      obtain ⟨hC05, hL05, hR05⟩ :=
        hPaste2 (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 8) hC0 hC15
          (fun τ hτ => (hS01 τ hτ).trans (hL15 τ hτ 2 ⟨le_rfl, le_of_lt hu_top0.1⟩).symm)
      have hE0 : ∀ τ ∈ I, ∀ u ∈ Set.Icc 0 2, F05 (τ, u) = P₀ (τ, u) := hL05
      have hE1 : ∀ τ ∈ I, ∀ u ∈ Set.Icc 2 u_top0, F05 (τ, u) = P₁ (τ, u) :=
        fun τ hτ u hu => (hR05 τ hτ u ⟨hu.1, by linarith [hu.2, hu_top0.2]⟩).trans (hL15 τ hτ u hu)
      have hE2 : ∀ τ ∈ I, ∀ u ∈ Set.Icc u_top0 4, F05 (τ, u) = P₂ (τ, u) :=
        fun τ hτ u hu =>
          (hR05 τ hτ u ⟨by linarith [hu.1, hu_top0.1], by linarith [hu.2]⟩).trans
            ((hR15 τ hτ u ⟨hu.1, by linarith [hu.2]⟩).trans (hL25 τ hτ u hu))
      have hE3 : ∀ τ ∈ I, ∀ u ∈ Set.Icc 4 6, F05 (τ, u) = P₃ (τ, u) :=
        fun τ hτ u hu =>
          (hR05 τ hτ u ⟨by linarith [hu.1], by linarith [hu.2]⟩).trans
            ((hR15 τ hτ u ⟨by linarith [hu.1, hu_top0.2], by linarith [hu.2]⟩).trans
              ((hR25 τ hτ u ⟨hu.1, by linarith [hu.2]⟩).trans (hL35 τ hτ u hu)))
      have hE4 : ∀ τ ∈ I, ∀ u ∈ Set.Icc 6 u_bot0, F05 (τ, u) = P₄ (τ, u) :=
        fun τ hτ u hu =>
          (hR05 τ hτ u ⟨by linarith [hu.1], by linarith [hu.2, hu_bot0.2]⟩).trans
            ((hR15 τ hτ u ⟨by linarith [hu.1, hu_top0.2], by linarith [hu.2, hu_bot0.2]⟩).trans
              ((hR25 τ hτ u ⟨by linarith [hu.1], by linarith [hu.2, hu_bot0.2]⟩).trans
                ((hR35 τ hτ u ⟨hu.1, by linarith [hu.2, hu_bot0.2]⟩).trans (hL45 τ hτ u hu))))
      have hE5 : ∀ τ ∈ I, ∀ u ∈ Set.Icc u_bot0 8, F05 (τ, u) = P₅ (τ, u) :=
        fun τ hτ u hu =>
          (hR05 τ hτ u ⟨by linarith [hu.1, hu_bot0.1], hu.2⟩).trans
            ((hR15 τ hτ u ⟨by linarith [hu.1, hu_top0.2, hu_bot0.1], hu.2⟩).trans
              ((hR25 τ hτ u ⟨by linarith [hu.1, hu_bot0.1], hu.2⟩).trans
                ((hR35 τ hτ u ⟨by linarith [hu.1, hu_bot0.1], hu.2⟩).trans (hR45 τ hτ u hu))))
      refine ⟨F05, hC05, ?_, hE0, hE1, hE2, hE3, hE4, hE5⟩
      intro τ hτ u hu
      rcases le_total u 2 with h2 | h2
      · rw [hE0 τ hτ u ⟨hu.1, h2⟩]; exact hM0 τ hτ u ⟨hu.1, h2⟩
      · rcases le_total u u_top0 with htop | htop
        · rw [hE1 τ hτ u ⟨h2, htop⟩]; exact hM1 τ hτ u ⟨h2, htop⟩
        · rcases le_total u 4 with h4 | h4
          · rw [hE2 τ hτ u ⟨htop, h4⟩]; exact hM2 τ hτ u ⟨htop, h4⟩
          · rcases le_total u 6 with h6 | h6
            · rw [hE3 τ hτ u ⟨h4, h6⟩]; exact hM3 τ hτ u ⟨h4, h6⟩
            · rcases le_total u u_bot0 with hbot | hbot
              · rw [hE4 τ hτ u ⟨h6, hbot⟩]; exact hM4 τ hτ u ⟨h6, hbot⟩
              · rw [hE5 τ hτ u ⟨hbot, hu.2⟩]; exact hM5 τ hτ u ⟨hbot, hu.2⟩

    have hExtG1 : ∀ (F₁ : ℝ × ℝ → R3),
        ContinuousOn F₁ (I ×ˢ Set.Icc 0 8) →
        (∀ τ ∈ I, ∀ u ∈ Set.Icc 0 8, F₁ (τ, u) ∈ Y) →
        (∀ τ ∈ I, F₁ (τ, 0) = F₁ (τ, 8)) →
        (∀ t : ℝ, 0 ≤ t → t < 1 → F₁ (0, 8 * t) = γ_cand t) →
        ∃ (g₁ : ℝ → R3) (K₁ : ℝ × ℝ → R3),
          ContinuousOn g₁ (Set.Icc (-8 : ℝ) 16) ∧
          (∀ u ∈ Set.Icc (-8 : ℝ) 16, g₁ u ∈ Y) ∧
          (∀ u ∈ Set.Icc (-8 : ℝ) 8, g₁ (u + 8) = g₁ u) ∧
          (∀ u ∈ Set.Icc (0 : ℝ) 8, g₁ u = F₁ (1, u)) ∧
          ContinuousOn K₁ (I ×ˢ I) ∧
          (∀ s ∈ I, ∀ t ∈ I, K₁ (s, t) ∈ Y) ∧
          (∀ t ∈ I, K₁ (0, t) = g₁ (8 * t) ∧ K₁ (1, t) = γ_cand t) ∧
          (∀ s ∈ I, K₁ (s, 0) = K₁ (s, 1)) := by
      intro F₁ hCF hMF hPerF hAt0_lt1
      have h0_I : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
      have h1_I : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
      have hAt0 : ∀ t ∈ I, F₁ (0, 8 * t) = γ_cand t := by
        intro t ht
        rcases lt_or_eq_of_le ht.2 with ht1 | rfl
        · exact hAt0_lt1 t ht.1 ht1
        · rw [mul_one, ← hPerF 0 h0_I, hCand_1_eq_0, ← hAt0_lt1 0 le_rfl zero_lt_one, mul_zero]
      let f₁ : ℝ → R3 := fun u => F₁ (1, u)
      have hCf₁ : ContinuousOn f₁ (Set.Icc 0 8) :=
        hCF.comp ((continuous_const.prodMk continuous_id).continuousOn)
          (fun u hu => ⟨h1_I, hu⟩)
      have hPer_f₁ : f₁ 0 = f₁ 8 := hPerF 1 h1_I
      let g_hi : ℝ → R3 := fun u => if u ≤ 8 then f₁ u else f₁ (u - 8)
      have hSplit_hi : Set.Icc (0 : ℝ) 16 = Set.Icc (0 : ℝ) 8 ∪ Set.Icc (8 : ℝ) 16 := by
        ext u; simp only [Set.mem_Icc, Set.mem_union]
        exact ⟨fun ⟨h0, h16⟩ => (le_total u 8).imp (fun h => ⟨h0, h⟩) (fun h => ⟨h, h16⟩),
          fun h => h.elim (fun ⟨h0, h8⟩ => ⟨h0, by linarith⟩) (fun ⟨h8, h16⟩ => ⟨by linarith, h16⟩)⟩
      have hC_hi : ContinuousOn g_hi (Set.Icc 0 16) := by
        rw [hSplit_hi]
        have h1 : ContinuousOn g_hi (Set.Icc 0 8) :=
          hCf₁.congr (fun u hu => if_pos hu.2)
        have h2 : ContinuousOn g_hi (Set.Icc 8 16) := by
          have hSub8 : Continuous (fun u : ℝ => u - (8 : ℝ)) := continuous_id.sub continuous_const
          refine (hCf₁.comp hSub8.continuousOn
            (fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩)).congr ?_
          intro u hu
          dsimp only [g_hi, Function.comp_apply]
          by_cases hle : u ≤ 8
          · have heq : u = 8 := le_antisymm hle hu.1
            rw [if_pos hle, heq, sub_self, hPer_f₁]
          · exact if_neg hle
        exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
      let g₁ : ℝ → R3 := fun u => if u ≤ 0 then f₁ (u + 8) else g_hi u
      have hSplit_all : Set.Icc (-8 : ℝ) 16 = Set.Icc (-8 : ℝ) 0 ∪ Set.Icc (0 : ℝ) 16 := by
        ext u; simp only [Set.mem_Icc, Set.mem_union]
        exact ⟨fun ⟨hm8, h16⟩ => (le_total u 0).imp (fun h => ⟨hm8, h⟩) (fun h => ⟨h, h16⟩),
          fun h => h.elim (fun ⟨hm8, h0⟩ => ⟨hm8, by linarith⟩) (fun ⟨h0, h16⟩ => ⟨by linarith, h16⟩)⟩
      have hCg₁ : ContinuousOn g₁ (Set.Icc (-8) 16) := by
        rw [hSplit_all]
        have hAdd8 : Continuous (fun u : ℝ => u + (8 : ℝ)) := continuous_id.add continuous_const
        have h1 : ContinuousOn g₁ (Set.Icc (-8) 0) :=
          (hCf₁.comp hAdd8.continuousOn
            (fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩)).congr (fun u hu => if_pos hu.2)
        have h2 : ContinuousOn g₁ (Set.Icc 0 16) := by
          refine hC_hi.congr ?_
          intro u hu
          dsimp only [g₁]
          by_cases hle : u ≤ 0
          · have heq : u = 0 := le_antisymm hle hu.1
            rw [if_pos hle, heq, zero_add]
            dsimp only [g_hi]
            rw [if_pos (by norm_num : (0 : ℝ) ≤ 8), hPer_f₁]
          · exact if_neg hle
        exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
      have hg₁_Icc08 : ∀ u ∈ Set.Icc (0 : ℝ) 8, g₁ u = f₁ u := by
        intro u hu
        dsimp only [g₁, g_hi]
        by_cases hle0 : u ≤ 0
        · have heq : u = 0 := le_antisymm hle0 hu.1
          rw [if_pos hle0, heq, zero_add, hPer_f₁]
        · rw [if_neg hle0, if_pos hu.2]
      have hMg₁ : ∀ u ∈ Set.Icc (-8 : ℝ) 16, g₁ u ∈ Y := by
        intro u hu
        dsimp only [g₁, g_hi]
        split_ifs with h0 h8
        · exact hMF 1 h1_I (u + 8) ⟨by linarith [hu.1], by linarith⟩
        · exact hMF 1 h1_I u ⟨by linarith, h8⟩
        · exact hMF 1 h1_I (u - 8) ⟨by linarith, by linarith [hu.2]⟩
      have hPerg₁ : ∀ u ∈ Set.Icc (-8 : ℝ) 8, g₁ (u + 8) = g₁ u := by
        intro u hu
        by_cases hle0 : u ≤ 0
        · rw [hg₁_Icc08 (u + 8) ⟨by linarith [hu.1], by linarith⟩]
          dsimp only [g₁]
          rw [if_pos hle0]
        · rw [hg₁_Icc08 u ⟨by linarith, hu.2⟩]
          have hn0 : ¬ (u + 8 ≤ 0) := by linarith
          have hn8 : ¬ (u + 8 ≤ 8) := by linarith
          dsimp only [g₁, g_hi]
          rw [if_neg hn0, if_neg hn8, add_sub_cancel_right]
      let K₁ : ℝ × ℝ → R3 := fun p => F₁ ((1 : ℝ) - p.1, (8 : ℝ) * p.2)
      have hMap_K1 : Continuous (fun p : ℝ × ℝ => ((1 : ℝ) - p.1, (8 : ℝ) * p.2)) :=
        ((continuous_const.sub continuous_fst).prodMk (continuous_const.mul continuous_snd))
      have hCK₁ : ContinuousOn K₁ (I ×ˢ I) :=
        hCF.comp hMap_K1.continuousOn
          (fun p hp => ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩,
            ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩)
      refine ⟨g₁, K₁, hCg₁, hMg₁, hPerg₁, hg₁_Icc08, hCK₁, ?_, ?_, ?_⟩
      · intro s hs t ht
        exact hMF (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
          (8 * t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      · intro t ht
        refine ⟨?_, ?_⟩
        · dsimp only [K₁]
          rw [sub_zero, hg₁_Icc08 (8 * t) ⟨by linarith [ht.1], by linarith [ht.2]⟩]
        · dsimp only [K₁]
          rw [sub_self, hAt0 t ht]
      · intro s hs
        dsimp only [K₁]
        rw [mul_zero, mul_one]
        exact hPerF (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩

    cases σ_side_sel
    · 
      simp only [Bool.false_eq_true, ↓reduceIte] at hLid_trace ⊢
      have hσ_val : σ = -1 := rfl
      have hCut_neg1 : nobsCollarCutoff σ ρ₀ (-1) = 0 := hCut_outer

      let P₀ := lidStrip 0 2 c_neg c_pos
      let P₁ := lidStrip 2 u_top0 c_pos zl_top
      let P₂ := shearStrip u_top0 4 x_zt_top (fun _ => -1) x_top (-1) 1
      let P₃ := lidStrip 4 6 (fun _ => mkCubePt (-1, 1) 0) (fun _ => mkCubePt (-1, -1) 0)
      let P₄ := shearStrip 6 u_bot0 (fun _ => -1) x_zt_bot (-1) x_bot (-1)
      let P₅ := lidStrip u_bot0 8 zl_bot c_neg

      obtain ⟨hCP0, hMP0, hLP0, hRP0, hAP0⟩ :=
        hLidStrip 0 2 c_neg c_pos (by norm_num) hCont_c_neg.continuousOn hCont_c_pos.continuousOn
          (fun τ hτ => ⟨(hC_neg_Blat τ hτ).1, (hC_pos_Blat τ hτ).1, Or.inl ⟨rfl, abs_one⟩⟩)
      obtain ⟨hCP1, hMP1, hLP1, hRP1, hAP1⟩ :=
        hLidStrip 2 u_top0 c_pos zl_top hu_top0.1 hCont_c_pos.continuousOn hCont_zl_top
          (fun τ hτ => ⟨(hC_pos_Blat τ hτ).1, (hZl_top_props τ hτ).1,
            Or.inr ⟨(hZl_top_props τ hτ).2.1.symm, hσ_ori_abs⟩⟩)
      obtain ⟨hCP2, hMP2, hLP2, hRP2, hAP2⟩ :=
        hShearStrip u_top0 4 x_zt_top (fun _ => -1) x_top (-1) 1
          hu_top0.2 (by norm_num) hCont_x_top continuous_const
          (fun τ hτ => ⟨(hZt_top_mem τ hτ).2.1 0, by norm_num⟩)
      have hConst_m1_1 : mkCubePt (-1, 1) 0 ∈ B_lat :=
        hMk_in_Blat (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num))
      have hConst_m1_m1 : mkCubePt (-1, -1) 0 ∈ B_lat :=
        hMk_in_Blat (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num))
      obtain ⟨hCP3, hMP3, hLP3, hRP3, hAP3⟩ :=
        hLidStrip 4 6 (fun _ => mkCubePt (-1, 1) 0) (fun _ => mkCubePt (-1, -1) 0)
          (by norm_num) continuous_const.continuousOn continuous_const.continuousOn
          (fun _ _ => ⟨hConst_m1_1.1, hConst_m1_m1.1, Or.inl ⟨rfl, by change |(-1 : ℝ)| = 1; norm_num⟩⟩)
      obtain ⟨hCP4, hMP4, hLP4, hRP4, hAP4⟩ :=
        hShearStrip 6 u_bot0 (fun _ => -1) x_zt_bot (-1) x_bot (-1)
          hu_bot0.1 (by norm_num) continuous_const hCont_x_bot
          (fun τ hτ => ⟨by norm_num, (hZt_bot_mem τ hτ).2.1 0⟩)
      obtain ⟨hCP5, hMP5, hLP5, hRP5, hAP5⟩ :=
        hLidStrip u_bot0 8 zl_bot c_neg hu_bot0.2 hCont_zl_bot hCont_c_neg.continuousOn
          (fun τ hτ => ⟨(hZl_bot_props τ hτ).1, (hC_neg_Blat τ hτ).1,
            Or.inr ⟨(hZl_bot_props τ hτ).2.1, by rw [(hZl_bot_props τ hτ).2.1]; exact hσ_neg_ori_abs⟩⟩)

      have hSeam12 : ∀ τ ∈ I, P₁ (τ, u_top0) = P₂ (τ, u_top0) := by
        intro τ hτ
        dsimp only [P₁, P₂]
        rw [hRP1, hLP2, hCut_top, mul_one, (hZl_top_props τ hτ).2.2]
      have hSeam23 : ∀ τ ∈ I, P₂ (τ, 4) = P₃ (τ, 4) := by
        intro τ _
        dsimp only [P₂, P₃]
        rw [hRP2, hLP3, hCut_neg1, mul_zero]
      have hSeam34 : ∀ τ ∈ I, P₃ (τ, 6) = P₄ (τ, 6) := by
        intro τ _
        dsimp only [P₃, P₄]
        rw [hRP3, hLP4, hCut_neg1, mul_zero]
      have hSeam45 : ∀ τ ∈ I, P₄ (τ, u_bot0) = P₅ (τ, u_bot0) := by
        intro τ hτ
        dsimp only [P₄, P₅]
        rw [hRP4, hLP5, hCut_bot, mul_one, (hZl_bot_props τ hτ).2.2]

      obtain ⟨F₁, hCF1, hMF1, hEF0, hEF1, hEF2, hEF3, hEF4, hEF5⟩ :=
        hPaste6 P₀ P₁ P₂ P₃ P₄ P₅ hCP0 hCP1 hCP2 hCP3 hCP4 hCP5
          hMP0 hMP1 hMP2 hMP3 hMP4 hMP5
          (fun τ _ => by dsimp only [P₀, P₁]; exact (hRP0 τ).trans (hLP1 τ).symm)
          hSeam12 hSeam23 hSeam34 hSeam45

      have hPerF1 : ∀ τ ∈ I, F₁ (τ, 0) = F₁ (τ, 8) := by
        intro τ hτ
        rw [hEF0 τ hτ 0 ⟨le_rfl, by norm_num⟩, hEF5 τ hτ 8 ⟨le_of_lt hu_bot0.2, le_rfl⟩]
        dsimp only [P₀, P₅]
        rw [hLP0, hRP5]

      have hAt0_lt1 : ∀ t : ℝ, 0 ≤ t → t < 1 → F₁ (0, 8 * t) = γ_cand t := by
        intro t ht0 ht1
        have h0_I : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
        let u : ℝ := 8 * t
        have hu0 : 0 ≤ u := by dsimp [u]; linarith
        have hu8 : u < 8 := by dsimp [u]; linarith
        by_cases h2 : u < 2
        · have hp : sqPerimParam 1 (8 * t) = (1, -1 + u) := hSq_02 u ⟨hu0, le_of_lt h2⟩
          have hIn : mkCubePt (sqPerimParam 1 (8 * t)) 0 ∈ D_lid := by
            rw [hp]
            have hmem := ((hPerim_D (0, -1 + u)).2.2 (abs_le.mpr ⟨by linarith, by linarith⟩)).1
            simpa only [hσ_val, neg_neg] using hmem
          let α : ℝ := u / 2
          have hα : α ∈ I := ⟨by dsimp [α]; linarith, by dsimp [α]; linarith⟩
          have hu_eq : u = (1 - α) * 0 + α * 2 := by dsimp only [α]; ring
          rw [(hRimLoop t).1 hIn, hp, hEF0 0 h0_I u ⟨hu0, le_of_lt h2⟩]
          dsimp only [P₀]
          change lidStrip 0 2 c_neg c_pos (0, u) = G_lat (Ψ_cap (mkCubePt (1, -1 + u) 0))
          rw [hu_eq, hAP0, hc_neg0, hc_pos0,
            show -1 + ((1 - α) * 0 + α * 2) = (1 - α) * (-1) + α * 1 by ring,
            (hLid_trace α hα).2.1]
        · by_cases htop : u ≤ u_top0
          · have hu2 : 2 ≤ u := not_lt.mp h2
            have hp : sqPerimParam 1 (8 * t) = (3 - u, 1) :=
              hSq_24 u ⟨hu2, le_trans htop (le_of_lt hu_top0.2)⟩
            have hIn : mkCubePt (sqPerimParam 1 (8 * t)) 0 ∈ D_lid := by
              rw [hp, (hPerim_D (3 - u, 1)).2.1]
              exact ⟨abs_le.mpr ⟨by linarith [hu_top0.2], by linarith⟩,
                by rw [hσ_val]; dsimp [u_top0] at htop; linarith⟩
            let α : ℝ := (u - 2) / (u_top0 - 2)
            have hpos : 0 < u_top0 - 2 := sub_pos.mpr hu_top0.1
            have hne : u_top0 - 2 ≠ 0 := ne_of_gt hpos
            have hα : α ∈ I := ⟨div_nonneg (by linarith) (le_of_lt hpos),
              (div_le_one hpos).mpr (by linarith)⟩
            have hu_eq : u = (1 - α) * 2 + α * u_top0 := by
              dsimp only [α]; field_simp [hne]; ring
            have hx_eq : 3 - u = (1 - α) * 1 + α * x_top := by
              rw [hu_eq]; dsimp only [u_top0]; ring
            rw [(hRimLoop t).1 hIn, hp, hEF1 0 h0_I u ⟨hu2, htop⟩]
            dsimp only [P₁]
            change lidStrip 2 u_top0 c_pos zl_top (0, u) = G_lat (Ψ_cap (mkCubePt (3 - u, 1) 0))
            rw [hx_eq, (hLid_trace α hα).2.2, hu_eq, hAP1, hc_pos0, hzl_top0]
          · by_cases h4 : u < 4
            · have hutop : u_top0 < u := not_le.mp htop
              have hp : sqPerimParam 1 (8 * t) = (3 - u, 1) :=
                hSq_24 u ⟨by linarith [hu_top0.1], le_of_lt h4⟩
              have hOut : mkCubePt (sqPerimParam 1 (8 * t)) 0 ∉ D_lid := by
                rw [hp, (hPerim_D (3 - u, 1)).2.1]
                intro h; rw [hσ_val] at h; dsimp [u_top0] at hutop; linarith [h.2]
              let α : ℝ := (u - u_top0) / (4 - u_top0)
              have hpos : 0 < 4 - u_top0 := sub_pos.mpr hu_top0.2
              have hne : 4 - u_top0 ≠ 0 := ne_of_gt hpos
              have hu_eq : u = (1 - α) * u_top0 + α * 4 := by
                dsimp only [α]; field_simp [hne]; ring
              have hx_eq : (1 - α) * x_top + α * (-1) = 3 - u := by
                rw [hu_eq]; dsimp only [u_top0]; ring
              rw [(hRimLoop t).2 hOut, hp, hShear_mk0,
                hEF2 0 h0_I u ⟨le_of_lt hutop, le_of_lt h4⟩]
              dsimp only [P₂]
              change shearStrip u_top0 4 x_zt_top (fun _ => -1) x_top (-1) 1 (0, u) =
                G_lat (mkCubePt (3 - u, 1) (s_star * nobsCollarCutoff σ ρ₀ (3 - u)))
              rw [← hx_eq, hu_eq, hAP2, hx_top0, sub_zero, one_mul]
            · by_cases h6 : u < 6
              · have hu4 : 4 ≤ u := not_lt.mp h4
                have hp : sqPerimParam 1 (8 * t) = (-1, 5 - u) := hSq_46 u ⟨hu4, le_of_lt h6⟩
                have hOut : mkCubePt (sqPerimParam 1 (8 * t)) 0 ∉ D_lid := by
                  rw [hp]
                  have hmem := ((hPerim_D (0, 5 - u)).2.2 (abs_le.mpr ⟨by linarith, by linarith⟩)).2
                  rwa [hσ_val] at hmem
                let α : ℝ := (u - 4) / 2
                have hu_eq : u = (1 - α) * 4 + α * 6 := by dsimp only [α]; ring
                rw [(hRimLoop t).2 hOut, hp, hShear_mk0, hCut_neg1, mul_zero,
                  hEF3 0 h0_I u ⟨hu4, le_of_lt h6⟩]
                dsimp only [P₃]
                change lidStrip 4 6 _ _ (0, u) = G_lat (mkCubePt (-1, 5 - u) 0)
                rw [hu_eq, hAP3, hMk_lerp]
                congr 1; ext i; fin_cases i <;> simp [mkCubePt, BraidClosure.mkR3] <;> ring
              · by_cases hbot : u < u_bot0
                · have hu6 : 6 ≤ u := not_lt.mp h6
                  have hp : sqPerimParam 1 (8 * t) = (-7 + u, -1) := hSq_68 u ⟨hu6, le_of_lt hu8⟩
                  have hOut : mkCubePt (sqPerimParam 1 (8 * t)) 0 ∉ D_lid := by
                    rw [hp, (hPerim_D (-7 + u, -1)).1]
                    intro h; rw [hσ_val] at h; dsimp [u_bot0] at hbot; linarith [h.2]
                  let α : ℝ := (u - 6) / (u_bot0 - 6)
                  have hpos : 0 < u_bot0 - 6 := sub_pos.mpr hu_bot0.1
                  have hne : u_bot0 - 6 ≠ 0 := ne_of_gt hpos
                  have hu_eq : u = (1 - α) * 6 + α * u_bot0 := by
                    dsimp only [α]; field_simp [hne]; ring
                  have hx_eq : (1 - α) * (-1) + α * x_bot = -7 + u := by
                    rw [hu_eq]; dsimp only [u_bot0]; ring
                  rw [(hRimLoop t).2 hOut, hp, hShear_mk0,
                    hEF4 0 h0_I u ⟨hu6, le_of_lt hbot⟩]
                  dsimp only [P₄]
                  change shearStrip 6 u_bot0 (fun _ => -1) x_zt_bot (-1) x_bot (-1) (0, u) =
                    G_lat (mkCubePt (-7 + u, -1) (s_star * nobsCollarCutoff σ ρ₀ (-7 + u)))
                  rw [← hx_eq, hu_eq, hAP4, hx_bot0, sub_zero, one_mul]
                · have hubot : u_bot0 ≤ u := not_lt.mp hbot
                  have hp : sqPerimParam 1 (8 * t) = (-7 + u, -1) :=
                    hSq_68 u ⟨by linarith [hu_bot0.1], le_of_lt hu8⟩
                  have hIn : mkCubePt (sqPerimParam 1 (8 * t)) 0 ∈ D_lid := by
                    rw [hp, (hPerim_D (-7 + u, -1)).1]
                    exact ⟨abs_le.mpr ⟨by linarith [hu_bot0.1], by linarith⟩,
                      by rw [hσ_val]; dsimp [u_bot0] at hubot; linarith⟩
                  let α : ℝ := (u - u_bot0) / (8 - u_bot0)
                  have hpos : 0 < 8 - u_bot0 := sub_pos.mpr hu_bot0.2
                  have hne : 8 - u_bot0 ≠ 0 := ne_of_gt hpos
                  have hα : α ∈ I := ⟨div_nonneg (by linarith) (le_of_lt hpos),
                    (div_le_one hpos).mpr (by linarith)⟩
                  have hu_eq : u = (1 - α) * u_bot0 + α * 8 := by
                    dsimp only [α]; field_simp [hne]; ring
                  have hx_eq : -7 + u = (1 - α) * x_bot + α * 1 := by
                    rw [hu_eq]; dsimp only [u_bot0]; ring
                  rw [(hRimLoop t).1 hIn, hp, hEF5 0 h0_I u ⟨hubot, le_of_lt hu8⟩]
                  dsimp only [P₅]
                  change lidStrip u_bot0 8 zl_bot c_neg (0, u) =
                    G_lat (Ψ_cap (mkCubePt (-7 + u, -1) 0))
                  rw [hx_eq, (hLid_trace α hα).1, hu_eq, hAP5, hzl_bot0, hc_neg0]

      obtain ⟨g₁, K₁, hCg1, hMg1, hPerg1, hg1_08, hCK1, hMK1, hEK1, hPK1⟩ :=
        hExtG1 F₁ hCF1 hMF1 hPerF1 hAt0_lt1
      have h1_I : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
      refine ⟨g₁, K₁, hCg1, hMg1, hPerg1, ?_, hCK1, hMK1, hEK1, hPK1⟩
      intro α hα
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · have hu := hConv_seg (by norm_num : (0 : ℝ) ≤ 2) hα
        rw [hg1_08 _ ⟨hu.1, by linarith [hu.2]⟩, hEF0 1 h1_I _ hu]
        dsimp only [P₀, γ_bdry]
        rw [hAP0, hc_neg1, hc_pos1, hMk_lerp]
        congr 1; ext i; fin_cases i <;> simp [mkCubePt, BraidClosure.mkR3] <;> ring
      · have hu := hConv_seg (le_of_lt hu_top0.1) hα
        rw [hg1_08 _ ⟨by linarith [hu.1], by linarith [hu.2, hu_top0.2]⟩, hEF1 1 h1_I _ hu]
        dsimp only [P₁, γ_bdry]
        rw [hAP1, hc_pos1, hzl_top1, hMk_lerp]
        congr 1; ext i; fin_cases i <;> simp [mkCubePt, BraidClosure.mkR3] <;> ring
      · have hu := hConv_seg (le_of_lt hu_top0.2) hα
        rw [hg1_08 _ ⟨by linarith [hu.1, hu_top0.1], by linarith [hu.2]⟩, hEF2 1 h1_I _ hu]
        dsimp only [P₂, γ_bdry]
        rw [hAP2, hx_top1]
        congr 1; ext i; fin_cases i <;> simp [mkCubePt, BraidClosure.mkR3] <;> ring
      · have hu := hConv_seg (by norm_num : (4 : ℝ) ≤ 6) hα
        rw [hg1_08 _ ⟨by linarith [hu.1], by linarith [hu.2]⟩, hEF3 1 h1_I _ hu]
        dsimp only [P₃, γ_bdry]
        rw [hAP3, hMk_lerp]
        congr 1; ext i; fin_cases i <;> simp [mkCubePt, BraidClosure.mkR3] <;> ring
      · have hu := hConv_seg (le_of_lt hu_bot0.1) hα
        rw [hg1_08 _ ⟨by linarith [hu.1], by linarith [hu.2, hu_bot0.2]⟩, hEF4 1 h1_I _ hu]
        dsimp only [P₄, γ_bdry]
        rw [hAP4, hx_bot1]
        congr 1; ext i; fin_cases i <;> simp [mkCubePt, BraidClosure.mkR3] <;> ring
      · have hu := hConv_seg (le_of_lt hu_bot0.2) hα
        rw [hg1_08 _ ⟨by linarith [hu.1, hu_bot0.1], hu.2⟩, hEF5 1 h1_I _ hu]
        dsimp only [P₅, γ_bdry]
        rw [hAP5, hzl_bot1, hc_neg1, hMk_lerp]
        congr 1; ext i; fin_cases i <;> simp [mkCubePt, BraidClosure.mkR3] <;> ring

    · 
      simp only [↓reduceIte] at hLid_trace ⊢
      have hσ_val : σ = 1 := rfl
      have hCut_pos1 : nobsCollarCutoff σ ρ₀ 1 = 0 := hCut_outer

      let P₀ := lidStrip 0 2 (fun _ => mkCubePt (1, -1) 0) (fun _ => mkCubePt (1, 1) 0)
      let P₁ := shearStrip 2 u_top0 (fun _ => 1) x_zt_top 1 x_top 1
      let P₂ := lidStrip u_top0 4 zl_top c_pos
      let P₃ := lidStrip 4 6 c_pos c_neg
      let P₄ := lidStrip 6 u_bot0 c_neg zl_bot
      let P₅ := shearStrip u_bot0 8 x_zt_bot (fun _ => 1) x_bot 1 (-1)

      have hConst_1_m1 : mkCubePt (1, -1) 0 ∈ B_lat :=
        hMk_in_Blat (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num))
      have hConst_1_1 : mkCubePt (1, 1) 0 ∈ B_lat :=
        hMk_in_Blat (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num))
      obtain ⟨hCP0, hMP0, hLP0, hRP0, hAP0⟩ :=
        hLidStrip 0 2 (fun _ => mkCubePt (1, -1) 0) (fun _ => mkCubePt (1, 1) 0)
          (by norm_num) continuous_const.continuousOn continuous_const.continuousOn
          (fun _ _ => ⟨hConst_1_m1.1, hConst_1_1.1, Or.inl ⟨rfl, abs_one⟩⟩)
      obtain ⟨hCP1, hMP1, hLP1, hRP1, hAP1⟩ :=
        hShearStrip 2 u_top0 (fun _ => 1) x_zt_top 1 x_top 1
          hu_top0.1 (by norm_num) continuous_const hCont_x_top
          (fun τ hτ => ⟨by norm_num, (hZt_top_mem τ hτ).2.1 0⟩)
      obtain ⟨hCP2, hMP2, hLP2, hRP2, hAP2⟩ :=
        hLidStrip u_top0 4 zl_top c_pos hu_top0.2 hCont_zl_top hCont_c_pos.continuousOn
          (fun τ hτ => ⟨(hZl_top_props τ hτ).1, (hC_pos_Blat τ hτ).1,
            Or.inr ⟨(hZl_top_props τ hτ).2.1, by rw [(hZl_top_props τ hτ).2.1]; exact hσ_ori_abs⟩⟩)
      obtain ⟨hCP3, hMP3, hLP3, hRP3, hAP3⟩ :=
        hLidStrip 4 6 c_pos c_neg (by norm_num) hCont_c_pos.continuousOn hCont_c_neg.continuousOn
          (fun τ hτ => ⟨(hC_pos_Blat τ hτ).1, (hC_neg_Blat τ hτ).1, Or.inl ⟨rfl, abs_one⟩⟩)
      obtain ⟨hCP4, hMP4, hLP4, hRP4, hAP4⟩ :=
        hLidStrip 6 u_bot0 c_neg zl_bot hu_bot0.1 hCont_c_neg.continuousOn hCont_zl_bot
          (fun τ hτ => ⟨(hC_neg_Blat τ hτ).1, (hZl_bot_props τ hτ).1,
            Or.inr ⟨(hZl_bot_props τ hτ).2.1.symm, hσ_neg_ori_abs⟩⟩)
      obtain ⟨hCP5, hMP5, hLP5, hRP5, hAP5⟩ :=
        hShearStrip u_bot0 8 x_zt_bot (fun _ => 1) x_bot 1 (-1)
          hu_bot0.2 (by norm_num) hCont_x_bot continuous_const
          (fun τ hτ => ⟨(hZt_bot_mem τ hτ).2.1 0, by norm_num⟩)

      have hSeam01 : ∀ τ ∈ I, P₀ (τ, 2) = P₁ (τ, 2) := by
        intro τ _
        dsimp only [P₀, P₁]
        rw [hRP0, hLP1, hCut_pos1, mul_zero]
      have hSeam12 : ∀ τ ∈ I, P₁ (τ, u_top0) = P₂ (τ, u_top0) := by
        intro τ hτ
        dsimp only [P₁, P₂]
        rw [hRP1, hLP2, hCut_top, mul_one, (hZl_top_props τ hτ).2.2]
      have hSeam45 : ∀ τ ∈ I, P₄ (τ, u_bot0) = P₅ (τ, u_bot0) := by
        intro τ hτ
        dsimp only [P₄, P₅]
        rw [hRP4, hLP5, hCut_bot, mul_one, (hZl_bot_props τ hτ).2.2]

      obtain ⟨F₁, hCF1, hMF1, hEF0, hEF1, hEF2, hEF3, hEF4, hEF5⟩ :=
        hPaste6 P₀ P₁ P₂ P₃ P₄ P₅ hCP0 hCP1 hCP2 hCP3 hCP4 hCP5
          hMP0 hMP1 hMP2 hMP3 hMP4 hMP5
          hSeam01 hSeam12
          (fun τ _ => by dsimp only [P₂, P₃]; exact (hRP2 τ).trans (hLP3 τ).symm)
          (fun τ _ => by dsimp only [P₃, P₄]; exact (hRP3 τ).trans (hLP4 τ).symm)
          hSeam45

      have hPerF1 : ∀ τ ∈ I, F₁ (τ, 0) = F₁ (τ, 8) := by
        intro τ hτ
        rw [hEF0 τ hτ 0 ⟨le_rfl, by norm_num⟩, hEF5 τ hτ 8 ⟨le_of_lt hu_bot0.2, le_rfl⟩]
        dsimp only [P₀, P₅]
        rw [hLP0, hRP5, hCut_pos1, mul_zero]

      have hAt0_lt1 : ∀ t : ℝ, 0 ≤ t → t < 1 → F₁ (0, 8 * t) = γ_cand t := by
        intro t ht0 ht1
        have h0_I : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
        let u : ℝ := 8 * t
        have hu0 : 0 ≤ u := by dsimp [u]; linarith
        have hu8 : u < 8 := by dsimp [u]; linarith
        by_cases h2 : u < 2
        · have hp : sqPerimParam 1 (8 * t) = (1, -1 + u) := hSq_02 u ⟨hu0, le_of_lt h2⟩
          have hOut : mkCubePt (sqPerimParam 1 (8 * t)) 0 ∉ D_lid := by
            rw [hp]
            have hmem := ((hPerim_D (0, -1 + u)).2.2 (abs_le.mpr ⟨by linarith, by linarith⟩)).2
            rwa [hσ_val] at hmem
          let α : ℝ := u / 2
          have hu_eq : u = (1 - α) * 0 + α * 2 := by dsimp only [α]; ring
          rw [(hRimLoop t).2 hOut, hp, hShear_mk0, hCut_pos1, mul_zero,
            hEF0 0 h0_I u ⟨hu0, le_of_lt h2⟩]
          dsimp only [P₀]
          change lidStrip 0 2 _ _ (0, u) = G_lat (mkCubePt (1, -1 + u) 0)
          rw [hu_eq, hAP0, hMk_lerp]
          congr 1; ext i; fin_cases i <;> simp [mkCubePt, BraidClosure.mkR3] <;> ring
        · by_cases htop : u < u_top0
          · have hu2 : 2 ≤ u := not_lt.mp h2
            have hp : sqPerimParam 1 (8 * t) = (3 - u, 1) :=
              hSq_24 u ⟨hu2, by linarith [hu_top0.2]⟩
            have hOut : mkCubePt (sqPerimParam 1 (8 * t)) 0 ∉ D_lid := by
              rw [hp, (hPerim_D (3 - u, 1)).2.1]
              intro h; rw [hσ_val] at h; dsimp [u_top0] at htop; linarith [h.2]
            let α : ℝ := (u - 2) / (u_top0 - 2)
            have hpos : 0 < u_top0 - 2 := sub_pos.mpr hu_top0.1
            have hne : u_top0 - 2 ≠ 0 := ne_of_gt hpos
            have hu_eq : u = (1 - α) * 2 + α * u_top0 := by
              dsimp only [α]; field_simp [hne]; ring
            have hx_eq : (1 - α) * 1 + α * x_top = 3 - u := by
              rw [hu_eq]; dsimp only [u_top0]; ring
            rw [(hRimLoop t).2 hOut, hp, hShear_mk0,
              hEF1 0 h0_I u ⟨hu2, le_of_lt htop⟩]
            dsimp only [P₁]
            change shearStrip 2 u_top0 (fun _ => 1) x_zt_top 1 x_top 1 (0, u) =
              G_lat (mkCubePt (3 - u, 1) (s_star * nobsCollarCutoff σ ρ₀ (3 - u)))
            rw [← hx_eq, hu_eq, hAP1, hx_top0, sub_zero, one_mul]
          · by_cases h4 : u < 4
            · have hutop : u_top0 ≤ u := not_lt.mp htop
              have hp : sqPerimParam 1 (8 * t) = (3 - u, 1) :=
                hSq_24 u ⟨by linarith [hu_top0.1], le_of_lt h4⟩
              have hIn : mkCubePt (sqPerimParam 1 (8 * t)) 0 ∈ D_lid := by
                rw [hp, (hPerim_D (3 - u, 1)).2.1]
                exact ⟨abs_le.mpr ⟨by linarith, by linarith [hu_top0.1]⟩,
                  by rw [hσ_val]; dsimp [u_top0] at hutop; linarith⟩
              let α : ℝ := (u - u_top0) / (4 - u_top0)
              have hpos : 0 < 4 - u_top0 := sub_pos.mpr hu_top0.2
              have hne : 4 - u_top0 ≠ 0 := ne_of_gt hpos
              have hα : α ∈ I := ⟨div_nonneg (by linarith) (le_of_lt hpos),
                (div_le_one hpos).mpr (by linarith)⟩
              have hu_eq : u = (1 - α) * u_top0 + α * 4 := by
                dsimp only [α]; field_simp [hne]; ring
              have hx_eq : 3 - u = (1 - α) * x_top + α * (-1) := by
                rw [hu_eq]; dsimp only [u_top0]; ring
              rw [(hRimLoop t).1 hIn, hp, hEF2 0 h0_I u ⟨hutop, le_of_lt h4⟩]
              dsimp only [P₂]
              change lidStrip u_top0 4 zl_top c_pos (0, u) =
                G_lat (Ψ_cap (mkCubePt (3 - u, 1) 0))
              rw [hx_eq, (hLid_trace α hα).1, hu_eq, hAP2, hzl_top0, hc_pos0]
            · by_cases h6 : u < 6
              · have hu4 : 4 ≤ u := not_lt.mp h4
                have hp : sqPerimParam 1 (8 * t) = (-1, 5 - u) := hSq_46 u ⟨hu4, le_of_lt h6⟩
                have hIn : mkCubePt (sqPerimParam 1 (8 * t)) 0 ∈ D_lid := by
                  rw [hp]
                  have hmem := ((hPerim_D (0, 5 - u)).2.2 (abs_le.mpr ⟨by linarith, by linarith⟩)).1
                  simpa only [hσ_val] using hmem
                let α : ℝ := (u - 4) / 2
                have hα : α ∈ I := ⟨by dsimp [α]; linarith, by dsimp [α]; linarith⟩
                have hu_eq : u = (1 - α) * 4 + α * 6 := by dsimp only [α]; ring
                rw [(hRimLoop t).1 hIn, hp, hEF3 0 h0_I u ⟨hu4, le_of_lt h6⟩]
                dsimp only [P₃]
                change lidStrip 4 6 c_pos c_neg (0, u) =
                  G_lat (Ψ_cap (mkCubePt (-1, 5 - u) 0))
                rw [hu_eq, hAP3, hc_pos0, hc_neg0,
                  show 5 - ((1 - α) * 4 + α * 6) = (1 - α) * 1 + α * (-1) by ring,
                  (hLid_trace α hα).2.1]
              · by_cases hbot : u ≤ u_bot0
                · have hu6 : 6 ≤ u := not_lt.mp h6
                  have hp : sqPerimParam 1 (8 * t) = (-7 + u, -1) :=
                    hSq_68 u ⟨hu6, le_trans hbot (le_of_lt hu_bot0.2)⟩
                  have hIn : mkCubePt (sqPerimParam 1 (8 * t)) 0 ∈ D_lid := by
                    rw [hp, (hPerim_D (-7 + u, -1)).1]
                    exact ⟨abs_le.mpr ⟨by linarith, by linarith [hu_bot0.2]⟩,
                      by rw [hσ_val]; dsimp [u_bot0] at hbot; linarith⟩
                  let α : ℝ := (u - 6) / (u_bot0 - 6)
                  have hpos : 0 < u_bot0 - 6 := sub_pos.mpr hu_bot0.1
                  have hne : u_bot0 - 6 ≠ 0 := ne_of_gt hpos
                  have hα : α ∈ I := ⟨div_nonneg (by linarith) (le_of_lt hpos),
                    (div_le_one hpos).mpr (by linarith)⟩
                  have hu_eq : u = (1 - α) * 6 + α * u_bot0 := by
                    dsimp only [α]; field_simp [hne]; ring
                  have hx_eq : -7 + u = (1 - α) * (-1) + α * x_bot := by
                    rw [hu_eq]; dsimp only [u_bot0]; ring
                  rw [(hRimLoop t).1 hIn, hp, hEF4 0 h0_I u ⟨hu6, hbot⟩]
                  dsimp only [P₄]
                  change lidStrip 6 u_bot0 c_neg zl_bot (0, u) =
                    G_lat (Ψ_cap (mkCubePt (-7 + u, -1) 0))
                  rw [hx_eq, (hLid_trace α hα).2.2, hu_eq, hAP4, hc_neg0, hzl_bot0]
                · have hubot : u_bot0 < u := not_le.mp hbot
                  have hp : sqPerimParam 1 (8 * t) = (-7 + u, -1) :=
                    hSq_68 u ⟨by linarith [hu_bot0.1], le_of_lt hu8⟩
                  have hOut : mkCubePt (sqPerimParam 1 (8 * t)) 0 ∉ D_lid := by
                    rw [hp, (hPerim_D (-7 + u, -1)).1]
                    intro h; rw [hσ_val] at h; dsimp [u_bot0] at hubot; linarith [h.2]
                  let α : ℝ := (u - u_bot0) / (8 - u_bot0)
                  have hpos : 0 < 8 - u_bot0 := sub_pos.mpr hu_bot0.2
                  have hne : 8 - u_bot0 ≠ 0 := ne_of_gt hpos
                  have hu_eq : u = (1 - α) * u_bot0 + α * 8 := by
                    dsimp only [α]; field_simp [hne]; ring
                  have hx_eq : (1 - α) * x_bot + α * 1 = -7 + u := by
                    rw [hu_eq]; dsimp only [u_bot0]; ring
                  rw [(hRimLoop t).2 hOut, hp, hShear_mk0,
                    hEF5 0 h0_I u ⟨le_of_lt hubot, le_of_lt hu8⟩]
                  dsimp only [P₅]
                  change shearStrip u_bot0 8 x_zt_bot (fun _ => 1) x_bot 1 (-1) (0, u) =
                    G_lat (mkCubePt (-7 + u, -1) (s_star * nobsCollarCutoff σ ρ₀ (-7 + u)))
                  rw [← hx_eq, hu_eq, hAP5, hx_bot0, sub_zero, one_mul]

      obtain ⟨g₁, K₁, hCg1, hMg1, hPerg1, hg1_08, hCK1, hMK1, hEK1, hPK1⟩ :=
        hExtG1 F₁ hCF1 hMF1 hPerF1 hAt0_lt1
      have h1_I : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
      refine ⟨g₁, K₁, hCg1, hMg1, hPerg1, ?_, hCK1, hMK1, hEK1, hPK1⟩
      intro α hα
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · have hu := hConv_seg (by norm_num : (0 : ℝ) ≤ 2) hα
        rw [hg1_08 _ ⟨hu.1, by linarith [hu.2]⟩, hEF0 1 h1_I _ hu]
        dsimp only [P₀, γ_bdry]
        rw [hAP0, hMk_lerp]
        congr 1; ext i; fin_cases i <;> simp [mkCubePt, BraidClosure.mkR3] <;> ring
      · have hu := hConv_seg (le_of_lt hu_top0.1) hα
        rw [hg1_08 _ ⟨by linarith [hu.1], by linarith [hu.2, hu_top0.2]⟩, hEF1 1 h1_I _ hu]
        dsimp only [P₁, γ_bdry]
        rw [hAP1, hx_top1]
        congr 1; ext i; fin_cases i <;> simp [mkCubePt, BraidClosure.mkR3] <;> ring
      · have hu := hConv_seg (le_of_lt hu_top0.2) hα
        rw [hg1_08 _ ⟨by linarith [hu.1, hu_top0.1], by linarith [hu.2]⟩, hEF2 1 h1_I _ hu]
        dsimp only [P₂, γ_bdry]
        rw [hAP2, hzl_top1, hc_pos1, hMk_lerp]
        congr 1; ext i; fin_cases i <;> simp [mkCubePt, BraidClosure.mkR3] <;> ring
      · have hu := hConv_seg (by norm_num : (4 : ℝ) ≤ 6) hα
        rw [hg1_08 _ ⟨by linarith [hu.1], by linarith [hu.2]⟩, hEF3 1 h1_I _ hu]
        dsimp only [P₃, γ_bdry]
        rw [hAP3, hc_pos1, hc_neg1, hMk_lerp]
        congr 1; ext i; fin_cases i <;> simp [mkCubePt, BraidClosure.mkR3] <;> ring
      · have hu := hConv_seg (le_of_lt hu_bot0.1) hα
        rw [hg1_08 _ ⟨by linarith [hu.1], by linarith [hu.2, hu_bot0.2]⟩, hEF4 1 h1_I _ hu]
        dsimp only [P₄, γ_bdry]
        rw [hAP4, hc_neg1, hzl_bot1, hMk_lerp]
        congr 1; ext i; fin_cases i <;> simp [mkCubePt, BraidClosure.mkR3] <;> ring
      · have hu := hConv_seg (le_of_lt hu_bot0.2) hα
        rw [hg1_08 _ ⟨by linarith [hu.1, hu_bot0.1], hu.2⟩, hEF5 1 h1_I _ hu]
        dsimp only [P₅, γ_bdry]
        rw [hAP5, hx_bot1]
        congr 1; ext i; fin_cases i <;> simp [mkCubePt, BraidClosure.mkR3] <;> ring

  obtain ⟨g₁, K₁, hCg1, hMg1, hPerg1, hg1_segs, hCK1, hMK1, hEK1, hPK1⟩ := hStage1
  have hNull_g1 : IsNullhomotopicLoopIn Y (fun t => g₁ (8 * t)) :=
    hFreeStep K₁ hCK1 hMK1 hEK1 hPK1 hNull

  
  
  
  cases σ_side_sel
  · simp only [Bool.false_eq_true, ↓reduceIte] at hg1_segs ⊢
    let Φ_L : ℝ → ℝ := fun t =>
      (u_bot0 - 8) +
      (8 - u_bot0) * ramp 0 (1 / 24) t +
      2 * ramp (1 / 24) (5 / 24) t +
      (u_top0 - 2) * ramp (5 / 24) (1 / 4) t +
      (4 - u_top0) * ramp (1 / 4) (3 / 8) t +
      2 * ramp (3 / 8) (7 / 8) t +
      (u_bot0 - 6) * ramp (7 / 8) 1 t

    have hCont_ΦL : Continuous Φ_L :=
      ((((((continuous_const.add (continuous_const.mul (hRamp_cont _ _))).add
        (continuous_const.mul (hRamp_cont _ _))).add
        (continuous_const.mul (hRamp_cont _ _))).add
        (continuous_const.mul (hRamp_cont _ _))).add
        (continuous_const.mul (hRamp_cont _ _))).add
        (continuous_const.mul (hRamp_cont _ _)))

    have hΦL_bounds : ∀ t : ℝ, Φ_L t ∈ Set.Icc (-8 : ℝ) 16 := by
      intro t
      obtain ⟨r0a, r0b⟩ := hRamp_bounds 0 (1 / 24) t
      obtain ⟨r1a, r1b⟩ := hRamp_bounds (1 / 24) (5 / 24) t
      obtain ⟨r2a, r2b⟩ := hRamp_bounds (5 / 24) (1 / 4) t
      obtain ⟨r3a, r3b⟩ := hRamp_bounds (1 / 4) (3 / 8) t
      obtain ⟨r4a, r4b⟩ := hRamp_bounds (3 / 8) (7 / 8) t
      obtain ⟨r5a, r5b⟩ := hRamp_bounds (7 / 8) 1 t
      have t0a : 0 ≤ (8 - u_bot0) * ramp 0 (1 / 24) t := mul_nonneg (by linarith [hu_bot0.2]) r0a
      have t0b : (8 - u_bot0) * ramp 0 (1 / 24) t ≤ 8 - u_bot0 :=
        mul_le_of_le_one_right (by linarith [hu_bot0.2]) r0b
      have t2a : 0 ≤ (u_top0 - 2) * ramp (5 / 24) (1 / 4) t :=
        mul_nonneg (by linarith [hu_top0.1]) r2a
      have t2b : (u_top0 - 2) * ramp (5 / 24) (1 / 4) t ≤ u_top0 - 2 :=
        mul_le_of_le_one_right (by linarith [hu_top0.1]) r2b
      have t3a : 0 ≤ (4 - u_top0) * ramp (1 / 4) (3 / 8) t :=
        mul_nonneg (by linarith [hu_top0.2]) r3a
      have t3b : (4 - u_top0) * ramp (1 / 4) (3 / 8) t ≤ 4 - u_top0 :=
        mul_le_of_le_one_right (by linarith [hu_top0.2]) r3b
      have t5a : 0 ≤ (u_bot0 - 6) * ramp (7 / 8) 1 t :=
        mul_nonneg (by linarith [hu_bot0.1]) r5a
      have t5b : (u_bot0 - 6) * ramp (7 / 8) 1 t ≤ u_bot0 - 6 :=
        mul_le_of_le_one_right (by linarith [hu_bot0.1]) r5b
      dsimp only [Φ_L]
      exact ⟨by linarith [hu_bot0.1], by linarith [hu_bot0.2]⟩

    have hΦL_0 : Φ_L 0 = u_bot0 - 8 := by
      dsimp only [Φ_L]
      rw [hRamp_le (by norm_num) le_rfl, hRamp_le (by norm_num) (by norm_num),
        hRamp_le (by norm_num) (by norm_num), hRamp_le (by norm_num) (by norm_num),
        hRamp_le (by norm_num) (by norm_num), hRamp_le (by norm_num) (by norm_num)]
      ring

    have hΦL_1 : Φ_L 1 = u_bot0 := by
      dsimp only [Φ_L]
      rw [hRamp_ge (by norm_num) (by norm_num), hRamp_ge (by norm_num) (by norm_num),
        hRamp_ge (by norm_num) (by norm_num), hRamp_ge (by norm_num) (by norm_num),
        hRamp_ge (by norm_num) (by norm_num), hRamp_ge (by norm_num) le_rfl]
      ring

    let K₂ : ℝ × ℝ → R3 := fun p => g₁ (((1 : ℝ) - p.1) * Φ_L p.2 + p.1 * ((8 : ℝ) * p.2))
    have hK₂_arg_mem : ∀ s ∈ I, ∀ t ∈ I,
        (1 - s) * Φ_L t + s * (8 * t) ∈ Set.Icc (-8 : ℝ) 16 :=
      fun s hs t ht => hConv_in_Icc (hΦL_bounds t).1 (hΦL_bounds t).2
        (by linarith [ht.1]) (by linarith [ht.2]) hs
    have hMap_K2 : Continuous (fun p : ℝ × ℝ => ((1 : ℝ) - p.1) * Φ_L p.2 + p.1 * ((8 : ℝ) * p.2)) :=
      (((continuous_const.sub continuous_fst).mul (hCont_ΦL.comp continuous_snd)).add
        (continuous_fst.mul (continuous_const.mul continuous_snd)))
    have hCK2 : ContinuousOn K₂ (I ×ˢ I) :=
      hCg1.comp hMap_K2.continuousOn (fun p hp => hK₂_arg_mem p.1 hp.1 p.2 hp.2)
    have hMK2 : ∀ s ∈ I, ∀ t ∈ I, K₂ (s, t) ∈ Y :=
      fun s hs t ht => hMg1 _ (hK₂_arg_mem s hs t ht)
    have hPK2 : ∀ s ∈ I, K₂ (s, 0) = K₂ (s, 1) := by
      intro s hs
      dsimp only [K₂]
      rw [hΦL_0, hΦL_1, mul_zero, mul_zero, add_zero, mul_one]
      have hshift : (1 - s) * u_bot0 + s * 8 = (1 - s) * (u_bot0 - 8) + 8 := by ring
      have harg : (1 - s) * (u_bot0 - 8) + s * 0 ∈ Set.Icc (-8 : ℝ) 8 :=
        hConv_in_Icc (by linarith [hu_bot0.1]) (by linarith [hu_bot0.2])
          (by norm_num) (by norm_num) hs
      rw [mul_zero, add_zero] at harg
      rw [hshift, hPerg1 _ harg]
    have hEK2 : ∀ t ∈ I,
        K₂ (0, t) = candModelLoopLeft γ_bdry σ_ori t ∧ K₂ (1, t) = g₁ (8 * t) := by
      intro t ht
      refine ⟨?_, by dsimp only [K₂]; ring_nf⟩
      dsimp only [K₂]
      rw [sub_zero, one_mul, zero_mul, add_zero]
      by_cases ht1 : t ≤ 1 / 24
      · have hΦ : Φ_L t = ((1 - 24 * t) * u_bot0 + (24 * t) * 8) - 8 := by
          dsimp only [Φ_L]
          rw [hRamp_mem (by norm_num) ht.1 ht1,
            hRamp_le (by norm_num) ht1,
            hRamp_le (by norm_num) (by linarith),
            hRamp_le (by norm_num) (by linarith),
            hRamp_le (by norm_num) (by linarith),
            hRamp_le (by norm_num) (by linarith)]
          ring
        have hα : 24 * t ∈ I := ⟨by linarith [ht.1], by linarith⟩
        have hSeg := hConv_seg (le_of_lt hu_bot0.2) hα
        have hMem : Φ_L t ∈ Set.Icc (-8 : ℝ) 8 :=
          ⟨by rw [hΦ]; linarith [hSeg.1, hu_bot0.1], by rw [hΦ]; linarith [hSeg.2]⟩
        rw [← hPerg1 (Φ_L t) hMem, hΦ, sub_add_cancel, (hg1_segs (24 * t) hα).2.2.2.2.2]
        dsimp only [candModelLoopLeft]
        rw [if_pos (by linarith : t ≤ 1 / 4)]
        rcases hσ_ori with h1 | hm1
        · rw [h1, hSq_68 _ ⟨by linarith [ht.1], by linarith⟩]
          congr 1; ext <;> dsimp <;> ring
        · rw [hm1, hSq_10_12 _ ⟨by linarith, by linarith [ht.1]⟩]
          congr 1; ext <;> dsimp <;> ring
      · by_cases ht2 : t ≤ 5 / 24
        · have ht1' : 1 / 24 ≤ t := le_of_lt (not_le.mp ht1)
          have hΦ : Φ_L t = (1 - (6 * t - 1 / 4)) * 0 + (6 * t - 1 / 4) * 2 := by
            dsimp only [Φ_L]
            rw [hRamp_ge (by norm_num) ht1',
              hRamp_mem (by norm_num) ht1' ht2,
              hRamp_le (by norm_num) ht2,
              hRamp_le (by norm_num) (by linarith),
              hRamp_le (by norm_num) (by linarith),
              hRamp_le (by norm_num) (by linarith)]
            ring
          have hα : 6 * t - 1 / 4 ∈ I := ⟨by linarith, by linarith⟩
          rw [hΦ, (hg1_segs _ hα).1]
          dsimp only [candModelLoopLeft]
          rw [if_pos (by linarith : t ≤ 1 / 4)]
          rcases hσ_ori with h1 | hm1
          · rw [h1, hSq_8_10 _ ⟨by linarith, by linarith⟩]
            congr 1; ext <;> dsimp <;> ring
          · rw [hm1, hSq_8_10 _ ⟨by linarith, by linarith⟩]
            congr 1; ext <;> dsimp <;> ring
        · by_cases ht3 : t ≤ 1 / 4
          · have ht2' : 5 / 24 ≤ t := le_of_lt (not_le.mp ht2)
            have hΦ : Φ_L t = (1 - (24 * t - 5)) * 2 + (24 * t - 5) * u_top0 := by
              dsimp only [Φ_L]
              rw [hRamp_ge (by norm_num) (by linarith),
                hRamp_ge (by norm_num) ht2',
                hRamp_mem (by norm_num) ht2' ht3,
                hRamp_le (by norm_num) ht3,
                hRamp_le (by norm_num) (by linarith),
                hRamp_le (by norm_num) (by linarith)]
              ring
            have hα : 24 * t - 5 ∈ I := ⟨by linarith, by linarith⟩
            rw [hΦ, (hg1_segs _ hα).2.1]
            dsimp only [candModelLoopLeft]
            rw [if_pos ht3]
            rcases hσ_ori with h1 | hm1
            · rw [h1, hSq_10_12 _ ⟨by linarith, by linarith⟩]
              congr 1; ext <;> dsimp <;> ring
            · rw [hm1, hSq_68 _ ⟨by linarith, by linarith⟩]
              congr 1; ext <;> dsimp <;> ring
          · by_cases ht4 : t ≤ 3 / 8
            · have ht3' : 1 / 4 ≤ t := le_of_lt (not_le.mp ht3)
              have hΦ : Φ_L t = (1 - (8 * t - 2)) * u_top0 + (8 * t - 2) * 4 := by
                dsimp only [Φ_L]
                rw [hRamp_ge (by norm_num) (by linarith),
                  hRamp_ge (by norm_num) (by linarith),
                  hRamp_ge (by norm_num) ht3',
                  hRamp_mem (by norm_num) ht3' ht4,
                  hRamp_le (by norm_num) ht4,
                  hRamp_le (by norm_num) (by linarith)]
                ring
              have hα : 8 * t - 2 ∈ I := ⟨by linarith, by linarith⟩
              rw [hΦ, (hg1_segs _ hα).2.2.1]
              dsimp only [candModelLoopLeft]
              rw [if_neg ht3, hSq_24 _ ⟨by linarith, by linarith⟩]
              congr 1; ext <;> dsimp <;> ring
            · by_cases ht5 : t ≤ 7 / 8
              · have ht4' : 3 / 8 ≤ t := le_of_lt (not_le.mp ht4)
                have hΦ : Φ_L t = (1 - (2 * t - 3 / 4)) * 4 + (2 * t - 3 / 4) * 6 := by
                  dsimp only [Φ_L]
                  rw [hRamp_ge (by norm_num) (by linarith),
                    hRamp_ge (by norm_num) (by linarith),
                    hRamp_ge (by norm_num) (by linarith),
                    hRamp_ge (by norm_num) ht4',
                    hRamp_mem (by norm_num) ht4' ht5,
                    hRamp_le (by norm_num) ht5]
                  ring
                have hα : 2 * t - 3 / 4 ∈ I := ⟨by linarith, by linarith⟩
                rw [hΦ, (hg1_segs _ hα).2.2.2.1]
                dsimp only [candModelLoopLeft]
                rw [if_neg ht3, hSq_46 _ ⟨by linarith, by linarith⟩]
                congr 1; ext <;> dsimp <;> ring
              · have ht5' : 7 / 8 ≤ t := le_of_lt (not_le.mp ht5)
                have hΦ : Φ_L t = (1 - (8 * t - 7)) * 6 + (8 * t - 7) * u_bot0 := by
                  dsimp only [Φ_L]
                  rw [hRamp_ge (by norm_num) (by linarith),
                    hRamp_ge (by norm_num) (by linarith),
                    hRamp_ge (by norm_num) (by linarith),
                    hRamp_ge (by norm_num) (by linarith),
                    hRamp_ge (by norm_num) ht5',
                    hRamp_mem (by norm_num) ht5' ht.2]
                  ring
                have hα : 8 * t - 7 ∈ I := ⟨by linarith, by linarith [ht.2]⟩
                rw [hΦ, (hg1_segs _ hα).2.2.2.2.1]
                dsimp only [candModelLoopLeft]
                rw [if_neg ht3, hSq_68 _ ⟨by linarith, by linarith [ht.2]⟩]
                congr 1; ext <;> dsimp <;> ring

    exact hFreeStep K₂ hCK2 hMK2 hEK2 hPK2 hNull_g1

  · simp only [↓reduceIte] at hg1_segs ⊢
    let Φ_R : ℝ → ℝ := fun t =>
      (1 / 6 : ℝ) +
      (11 / 6 : ℝ) * ramp 0 (11 / 40) t +
      (u_top0 - 2) * ramp (11 / 40) (1 / 2) t +
      (4 - u_top0) * ramp (1 / 2) (13 / 24) t +
      2 * ramp (13 / 24) (17 / 24) t +
      (u_bot0 - 6) * ramp (17 / 24) (3 / 4) t +
      (8 - u_bot0) * ramp (3 / 4) (39 / 40) t +
      (1 / 6 : ℝ) * ramp (39 / 40) 1 t

    have hCont_ΦR : Continuous Φ_R :=
      (((((((continuous_const.add (continuous_const.mul (hRamp_cont _ _))).add
        (continuous_const.mul (hRamp_cont _ _))).add
        (continuous_const.mul (hRamp_cont _ _))).add
        (continuous_const.mul (hRamp_cont _ _))).add
        (continuous_const.mul (hRamp_cont _ _))).add
        (continuous_const.mul (hRamp_cont _ _))).add
        (continuous_const.mul (hRamp_cont _ _)))

    have hΦR_bounds : ∀ t : ℝ, Φ_R t ∈ Set.Icc (-8 : ℝ) 16 := by
      intro t
      obtain ⟨r0a, r0b⟩ := hRamp_bounds 0 (11 / 40) t
      obtain ⟨r1a, r1b⟩ := hRamp_bounds (11 / 40) (1 / 2) t
      obtain ⟨r2a, r2b⟩ := hRamp_bounds (1 / 2) (13 / 24) t
      obtain ⟨r3a, r3b⟩ := hRamp_bounds (13 / 24) (17 / 24) t
      obtain ⟨r4a, r4b⟩ := hRamp_bounds (17 / 24) (3 / 4) t
      obtain ⟨r5a, r5b⟩ := hRamp_bounds (3 / 4) (39 / 40) t
      obtain ⟨r6a, r6b⟩ := hRamp_bounds (39 / 40) 1 t
      have t1a : 0 ≤ (u_top0 - 2) * ramp (11 / 40) (1 / 2) t :=
        mul_nonneg (by linarith [hu_top0.1]) r1a
      have t1b : (u_top0 - 2) * ramp (11 / 40) (1 / 2) t ≤ u_top0 - 2 :=
        mul_le_of_le_one_right (by linarith [hu_top0.1]) r1b
      have t2a : 0 ≤ (4 - u_top0) * ramp (1 / 2) (13 / 24) t :=
        mul_nonneg (by linarith [hu_top0.2]) r2a
      have t2b : (4 - u_top0) * ramp (1 / 2) (13 / 24) t ≤ 4 - u_top0 :=
        mul_le_of_le_one_right (by linarith [hu_top0.2]) r2b
      have t4a : 0 ≤ (u_bot0 - 6) * ramp (17 / 24) (3 / 4) t :=
        mul_nonneg (by linarith [hu_bot0.1]) r4a
      have t4b : (u_bot0 - 6) * ramp (17 / 24) (3 / 4) t ≤ u_bot0 - 6 :=
        mul_le_of_le_one_right (by linarith [hu_bot0.1]) r4b
      have t5a : 0 ≤ (8 - u_bot0) * ramp (3 / 4) (39 / 40) t :=
        mul_nonneg (by linarith [hu_bot0.2]) r5a
      have t5b : (8 - u_bot0) * ramp (3 / 4) (39 / 40) t ≤ 8 - u_bot0 :=
        mul_le_of_le_one_right (by linarith [hu_bot0.2]) r5b
      dsimp only [Φ_R]
      exact ⟨by linarith, by linarith⟩

    have hΦR_0 : Φ_R 0 = 1 / 6 := by
      dsimp only [Φ_R]
      rw [hRamp_le (by norm_num) le_rfl, hRamp_le (by norm_num) (by norm_num),
        hRamp_le (by norm_num) (by norm_num), hRamp_le (by norm_num) (by norm_num),
        hRamp_le (by norm_num) (by norm_num), hRamp_le (by norm_num) (by norm_num),
        hRamp_le (by norm_num) (by norm_num)]
      ring

    have hΦR_1 : Φ_R 1 = 49 / 6 := by
      dsimp only [Φ_R]
      rw [hRamp_ge (by norm_num) (by norm_num), hRamp_ge (by norm_num) (by norm_num),
        hRamp_ge (by norm_num) (by norm_num), hRamp_ge (by norm_num) (by norm_num),
        hRamp_ge (by norm_num) (by norm_num), hRamp_ge (by norm_num) (by norm_num),
        hRamp_ge (by norm_num) le_rfl]
      ring

    let K₂ : ℝ × ℝ → R3 := fun p => g₁ (((1 : ℝ) - p.1) * Φ_R p.2 + p.1 * ((8 : ℝ) * p.2))
    have hK₂_arg_mem : ∀ s ∈ I, ∀ t ∈ I,
        (1 - s) * Φ_R t + s * (8 * t) ∈ Set.Icc (-8 : ℝ) 16 :=
      fun s hs t ht => hConv_in_Icc (hΦR_bounds t).1 (hΦR_bounds t).2
        (by linarith [ht.1]) (by linarith [ht.2]) hs
    have hMap_K2 : Continuous (fun p : ℝ × ℝ => ((1 : ℝ) - p.1) * Φ_R p.2 + p.1 * ((8 : ℝ) * p.2)) :=
      (((continuous_const.sub continuous_fst).mul (hCont_ΦR.comp continuous_snd)).add
        (continuous_fst.mul (continuous_const.mul continuous_snd)))
    have hCK2 : ContinuousOn K₂ (I ×ˢ I) :=
      hCg1.comp hMap_K2.continuousOn (fun p hp => hK₂_arg_mem p.1 hp.1 p.2 hp.2)
    have hMK2 : ∀ s ∈ I, ∀ t ∈ I, K₂ (s, t) ∈ Y :=
      fun s hs t ht => hMg1 _ (hK₂_arg_mem s hs t ht)
    have hPK2 : ∀ s ∈ I, K₂ (s, 0) = K₂ (s, 1) := by
      intro s hs
      dsimp only [K₂]
      rw [hΦR_0, hΦR_1, mul_zero, mul_zero, add_zero, mul_one]
      have hshift : (1 - s) * (49 / 6 : ℝ) + s * 8 = (1 - s) * (1 / 6) + 8 := by ring
      rw [hshift, hPerg1 ((1 - s) * (1 / 6))
        ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩]
    have hEK2 : ∀ t ∈ I,
        K₂ (0, t) = candModelLoopRight γ_bdry σ_ori t ∧ K₂ (1, t) = g₁ (8 * t) := by
      intro t ht
      refine ⟨?_, by dsimp only [K₂]; ring_nf⟩
      dsimp only [K₂]
      rw [sub_zero, one_mul, zero_mul, add_zero]
      by_cases ht1 : t ≤ 11 / 40
      · have hΦ : Φ_R t = (1 - (1 / 12 + (10 / 3) * t)) * 0 + (1 / 12 + (10 / 3) * t) * 2 := by
          dsimp only [Φ_R]
          rw [hRamp_mem (by norm_num) ht.1 ht1,
            hRamp_le (by norm_num) ht1,
            hRamp_le (by norm_num) (by linarith),
            hRamp_le (by norm_num) (by linarith),
            hRamp_le (by norm_num) (by linarith),
            hRamp_le (by norm_num) (by linarith),
            hRamp_le (by norm_num) (by linarith)]
          ring
        have hα : 1 / 12 + (10 / 3) * t ∈ I := ⟨by linarith [ht.1], by linarith⟩
        rw [hΦ, (hg1_segs _ hα).1]
        dsimp only [candModelLoopRight]
        rw [if_pos (by linarith : t ≤ 1 / 2), hSq_8_10 _ ⟨by linarith [ht.1], by linarith⟩]
        congr 1; ext <;> dsimp <;> ring
      · by_cases ht2 : t ≤ 1 / 2
        · have ht1' : 11 / 40 ≤ t := le_of_lt (not_le.mp ht1)
          have hΦ : Φ_R t = (1 - (40 / 9) * (t - 11 / 40)) * 2 +
              ((40 / 9) * (t - 11 / 40)) * u_top0 := by
            dsimp only [Φ_R]
            rw [hRamp_ge (by norm_num) ht1',
              hRamp_mem (by norm_num) ht1' ht2,
              hRamp_le (by norm_num) ht2,
              hRamp_le (by norm_num) (by linarith),
              hRamp_le (by norm_num) (by linarith),
              hRamp_le (by norm_num) (by linarith),
              hRamp_le (by norm_num) (by linarith)]
            ring
          have hα : (40 / 9) * (t - 11 / 40) ∈ I := ⟨by linarith, by linarith⟩
          rw [hΦ, (hg1_segs _ hα).2.1]
          dsimp only [candModelLoopRight]
          rw [if_pos ht2, hSq_10_12 _ ⟨by linarith, by linarith⟩]
          congr 1; ext <;> dsimp <;> ring
        · by_cases ht3 : t ≤ 13 / 24
          · have ht2' : 1 / 2 ≤ t := le_of_lt (not_le.mp ht2)
            have hΦ : Φ_R t = (1 - (24 * t - 12)) * u_top0 + (24 * t - 12) * 4 := by
              dsimp only [Φ_R]
              rw [hRamp_ge (by norm_num) (by linarith),
                hRamp_ge (by norm_num) ht2',
                hRamp_mem (by norm_num) ht2' ht3,
                hRamp_le (by norm_num) ht3,
                hRamp_le (by norm_num) (by linarith),
                hRamp_le (by norm_num) (by linarith),
                hRamp_le (by norm_num) (by linarith)]
              ring
            have hα : 24 * t - 12 ∈ I := ⟨by linarith, by linarith⟩
            rw [hΦ, (hg1_segs _ hα).2.2.1]
            dsimp only [candModelLoopRight]
            rw [if_neg ht2, if_pos (by linarith : t ≤ 3 / 4)]
            rcases hσ_ori with h1 | hm1
            · rw [h1, hSq_10_12 _ ⟨by linarith, by linarith⟩]
              congr 1; ext <;> dsimp <;> ring
            · rw [hm1, hSq_68 _ ⟨by linarith, by linarith⟩]
              congr 1; ext <;> dsimp <;> ring
          · by_cases ht4 : t ≤ 17 / 24
            · have ht3' : 13 / 24 ≤ t := le_of_lt (not_le.mp ht3)
              have hΦ : Φ_R t = (1 - (6 * t - 13 / 4)) * 4 + (6 * t - 13 / 4) * 6 := by
                dsimp only [Φ_R]
                rw [hRamp_ge (by norm_num) (by linarith),
                  hRamp_ge (by norm_num) (by linarith),
                  hRamp_ge (by norm_num) ht3',
                  hRamp_mem (by norm_num) ht3' ht4,
                  hRamp_le (by norm_num) ht4,
                  hRamp_le (by norm_num) (by linarith),
                  hRamp_le (by norm_num) (by linarith)]
                ring
              have hα : 6 * t - 13 / 4 ∈ I := ⟨by linarith, by linarith⟩
              rw [hΦ, (hg1_segs _ hα).2.2.2.1]
              dsimp only [candModelLoopRight]
              rw [if_neg ht2, if_pos (by linarith : t ≤ 3 / 4)]
              rcases hσ_ori with h1 | hm1
              · rw [h1, hSq_8_10 _ ⟨by linarith, by linarith⟩]
                congr 1; ext <;> dsimp <;> ring
              · rw [hm1, hSq_8_10 _ ⟨by linarith, by linarith⟩]
                congr 1; ext <;> dsimp <;> ring
            · by_cases ht5 : t ≤ 3 / 4
              · have ht4' : 17 / 24 ≤ t := le_of_lt (not_le.mp ht4)
                have hΦ : Φ_R t = (1 - (24 * t - 17)) * 6 + (24 * t - 17) * u_bot0 := by
                  dsimp only [Φ_R]
                  rw [hRamp_ge (by norm_num) (by linarith),
                    hRamp_ge (by norm_num) (by linarith),
                    hRamp_ge (by norm_num) (by linarith),
                    hRamp_ge (by norm_num) ht4',
                    hRamp_mem (by norm_num) ht4' ht5,
                    hRamp_le (by norm_num) ht5,
                    hRamp_le (by norm_num) (by linarith)]
                  ring
                have hα : 24 * t - 17 ∈ I := ⟨by linarith, by linarith⟩
                rw [hΦ, (hg1_segs _ hα).2.2.2.2.1]
                dsimp only [candModelLoopRight]
                rw [if_neg ht2, if_pos ht5]
                rcases hσ_ori with h1 | hm1
                · rw [h1, hSq_68 _ ⟨by linarith, by linarith⟩]
                  congr 1; ext <;> dsimp <;> ring
                · rw [hm1, hSq_10_12 _ ⟨by linarith, by linarith⟩]
                  congr 1; ext <;> dsimp <;> ring
              · by_cases ht6 : t ≤ 39 / 40
                · have ht5' : 3 / 4 ≤ t := le_of_lt (not_le.mp ht5)
                  have hΦ : Φ_R t = (1 - (40 / 9) * (t - 3 / 4)) * u_bot0 +
                      ((40 / 9) * (t - 3 / 4)) * 8 := by
                    dsimp only [Φ_R]
                    rw [hRamp_ge (by norm_num) (by linarith),
                      hRamp_ge (by norm_num) (by linarith),
                      hRamp_ge (by norm_num) (by linarith),
                      hRamp_ge (by norm_num) (by linarith),
                      hRamp_ge (by norm_num) ht5',
                      hRamp_mem (by norm_num) ht5' ht6,
                      hRamp_le (by norm_num) ht6]
                    ring
                  have hα : (40 / 9) * (t - 3 / 4) ∈ I := ⟨by linarith, by linarith⟩
                  rw [hΦ, (hg1_segs _ hα).2.2.2.2.2]
                  dsimp only [candModelLoopRight]
                  rw [if_neg ht2, if_neg ht5, hSq_68 _ ⟨by linarith, by linarith⟩]
                  congr 1; ext <;> dsimp <;> ring
                · have ht6' : 39 / 40 ≤ t := le_of_lt (not_le.mp ht6)
                  let α : ℝ := (10 / 3) * (t - 39 / 40)
                  have hα : α ∈ I := ⟨by dsimp [α]; linarith, by dsimp [α]; linarith [ht.2]⟩
                  have hΦ : Φ_R t = ((1 - α) * 0 + α * 2) + 8 := by
                    dsimp only [Φ_R, α]
                    rw [hRamp_ge (by norm_num) (by linarith),
                      hRamp_ge (by norm_num) (by linarith),
                      hRamp_ge (by norm_num) (by linarith),
                      hRamp_ge (by norm_num) (by linarith),
                      hRamp_ge (by norm_num) (by linarith),
                      hRamp_ge (by norm_num) ht6',
                      hRamp_mem (by norm_num) ht6' ht.2]
                    ring
                  rw [hΦ, hPerg1 ((1 - α) * 0 + α * 2)
                    ⟨by linarith [hα.1], by linarith [hα.2]⟩, (hg1_segs α hα).1]
                  dsimp only [candModelLoopRight, α]
                  rw [if_neg ht2, if_neg ht5, hSq_8_10 _ ⟨by linarith, by linarith [ht.2]⟩]
                  congr 1; ext <;> dsimp <;> ring

    exact hFreeStep K₂ hCK2 hMK2 hEK2 hPK2 hNull_g1


theorem normalized_one_sided_bicollar_surgery : ∀ (M O_B : Set R3) (V : CombMan3) (F_norm : R3 → (Fin V.n → ℝ))
      (σ_ori : ℝ)
      (pairsLeft' pairsMid' pairsStraddle' : List (List (ℝ × ℝ) × List (ℝ × ℝ)))
      (σ_side_sel : Bool),
      IsOpen O_B →
      IsValidCombMan3 M V →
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
      ImmersedDiskBicollar M O_B V F_norm []
        ((vertArc2D (1 / 2), vertArc2D (-1 / 2)) ::
          (pairsLeft' ++ pairsMid' ++ pairsStraddle')) →
      ∃ (F_cand : R3 → (Fin V.n → ℝ))
        (arcPairs_cand : List (List (ℝ × ℝ) × List (ℝ × ℝ))),
        arcPairs_cand.length =
          (if σ_side_sel then pairsMid'.length else pairsLeft'.length) ∧
        ImmersedDiskBicollarGeom M O_B V F_cand [] arcPairs_cand ∧
        (IsNullhomotopicLoopIn (O_B ∩ (M \ interior M)) (bicollarRimLoop V F_cand) →
         IsNullhomotopicLoopIn (O_B ∩ (M \ interior M))
           (if σ_side_sel then
              candModelLoopRight (fun p => V.geomMap (F_norm (mkCubePt p 0))) σ_ori
            else
              candModelLoopLeft (fun p => V.geomMap (F_norm (mkCubePt p 0))) σ_ori)) :=
by
  classical
  intro M O_B V F_norm σ_ori pairsLeft' pairsMid' pairsStraddle' σ_side_sel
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
    ⟨r_loc, hr_loc, hLocInj_F, _hSingCov_F⟩, hNoTriple_F, _hCir_F, hArc_F, hPW_F, _hSingEq_F⟩

  
  have hSurj_fn : ∀ r_l : ℝ, IsLocallyInjCombBicollar V F_norm r_l →
      ∀ x₀ ∈ closedCube3 1, |x₀ 2| < 1 →
      ∀ r₁ : ℝ, 0 < r₁ → r₁ ≤ r_l →
      ∃ η_open : ℝ, 0 < η_open ∧
        ∀ w ∈ V.carrier, ‖w - F_norm x₀‖ < η_open →
        ∃ x₁ ∈ closedCube3 1, ‖x₁ - x₀‖ < r₁ ∧ F_norm x₁ = w :=
    fun r_l hBic => comb_bicollar_star_local_surjectivity M V F_norm r_l hValid hBic

  obtain ⟨ρ₁, ρ₀, η_out, η_in, ε₀, σ_side, cells_X₂, Φ₂₁,
      hρ₁, hρ₀, hη_in, hη_le, hη_out_le, hε₀, hε₀_le, hσ_side,
      hCandSep, hExtSing, hInj_X1, hInj_X2, hFarSep, hCollarFarSep,
      hPart_X2, hPA_Φ21, hInj_Φ21, hMaps_Φ21, hEqF_Φ21, hId_Φ21, hY_Φ21, hSign_Φ21⟩ :=
    nobs_arc_separation_and_collar_pa_pullback M O_B V F_norm σ_ori
      pairsLeft' pairsMid' pairsStraddle' σ_side_sel
      hValid hσ_ori hSubL' hSubM' hSubS' hPairY hImmNorm_copy hSurj_fn

  let X₁ : Set R3 := {x : R3 | x ∈ closedCube3 1 ∧ 1 / 2 - ρ₁ ≤ x 0 ∧ |x 2| ≤ η_out}
  let X₁_in : Set R3 := {x : R3 | x ∈ closedCube3 1 ∧ 1 / 2 - ρ₁ / 2 ≤ x 0 ∧ |x 2| ≤ η_in}
  let X₂ : Set R3 := {x : R3 | x ∈ closedCube3 1 ∧ (x 0, x 1) ∈ nobsCollar2D σ ρ₀ ∧ |x 2| ≤ ε₀}

  have hBounds_Φ21_s5 : ∀ x ∈ X₂,
      |(Φ₂₁ x) 2| ≤ η_out ∧ (Φ₂₁ x) 0 ∈ Set.Icc (1 / 2 - ρ₁ / 2) (3 / 4) :=
    fun x hx => ⟨(hMaps_Φ21 x hx).1.2.2, (hMaps_Φ21 x hx).2⟩

  
  obtain ⟨s_star, ε, δ₀, x_bot, x_top, D_lid, W_keep, cells_lid, cells_keep, Ψ_cap,
      hs_pos, hε_pos, hsε_le_ε0, h2s_le_ρ0, hδ₀_pos, h4sε_lt, hδ₀_le_ηin,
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
  have hD_sub_cube : D_lid ⊆ closedCube3 1 := by
    intro x hx
    rw [← hUnion_DW]
    exact Or.inl hx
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
    nobs_pasted_bicollar_cell_partition V F_norm F_cand σ ρ₀ s_star ε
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
      F_cand x ∉ V.newBdryCarrier ∧ V.geomMap (F_cand x) ∈ O_B := by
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

  have hBic_cand : IsLocallyInjCombBicollar V F_cand r'_0 :=
    ⟨hr'_0_pos, hCont_cand, hMaps_cand, hCells_cand, hProp_cand, hLocInj0⟩
  have hSurj_cand := comb_bicollar_star_local_surjectivity M V F_cand r'_0 hValid hBic_cand

  let r'_loc : ℝ := r'_0 / 2
  have hr'_loc_pos : 0 < r'_loc := by dsimp [r'_loc]; linarith
  have hLocInj_cand : ∀ x₁ ∈ closedCube3 1, ∀ x₂ ∈ closedCube3 1,
      ‖x₁ - x₂‖ < r'_loc → F_cand x₁ = F_cand x₂ → x₁ = x₂ :=
    fun x₁ hx₁ x₂ hx₂ hlt hEq =>
      hLocInj0 x₁ hx₁ x₂ hx₂ (lt_trans hlt (by dsimp [r'_loc]; linarith)) hEq

  have hSingCov_cand : ∀ p ∈ diskSingSet F_cand, ∀ q ∈ closedSquare2 1, q ≠ p →
      F_cand (mkCubePt p 0) = F_cand (mkCubePt q 0) →
      2 * r'_loc ≤ ‖mkCubePt p 0 - mkCubePt q 0‖ ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ q' ∈ closedSquare2 1, ∀ s : ℝ,
        |s| ≤ 1 → ‖mkCubePt q' s - mkCubePt q 0‖ < δ →
        ∃ x₁ ∈ closedCube3 1, ‖x₁ - mkCubePt p 0‖ < r'_loc ∧ F_cand (mkCubePt q' s) = F_cand x₁ := by
    intro p hp q hq hqp hFeq
    have hp_cube : mkCubePt p 0 ∈ closedCube3 1 := hMk_in_cube hp.1 (by norm_num)
    have hq_cube : mkCubePt q 0 ∈ closedCube3 1 := hMk_in_cube hq (by norm_num)
    refine ⟨?_, ?_⟩
    · by_contra hlt
      have hlt0 : ‖mkCubePt p 0 - mkCubePt q 0‖ < r'_0 := by
        dsimp only [r'_loc] at hlt
        linarith
      exact hqp (hMk_inj (hLocInj0 _ hp_cube _ hq_cube hlt0 hFeq)).symm
    · have hp_z : |(mkCubePt p 0) 2| < 1 := by
        rw [hMk_2]
        norm_num
      obtain ⟨η_open, hη_open, hSurj_p⟩ :=
        hSurj_cand (mkCubePt p 0) hp_cube hp_z r'_loc hr'_loc_pos (by dsimp [r'_loc]; linarith)
      obtain ⟨δ, hδ_pos, hCont_q⟩ :=
        Metric.continuousOn_iff.mp hCont_cand (mkCubePt q 0) hq_cube η_open hη_open
      refine ⟨δ, hδ_pos, ?_⟩
      intro q' hq' s hs hdist_q'
      have hq'_cube : mkCubePt q' s ∈ closedCube3 1 := hMk_in_cube hq' hs
      have hdist_F : ‖F_cand (mkCubePt q' s) - F_cand (mkCubePt p 0)‖ < η_open := by
        rw [hFeq, ← dist_eq_norm]
        exact hCont_q (mkCubePt q' s) hq'_cube (by rwa [dist_eq_norm])
      obtain ⟨x₁, hx₁_cube, hx₁_lt, hx₁_eq⟩ :=
        hSurj_p (F_cand (mkCubePt q' s)) (hMaps_cand hq'_cube) hdist_F
      exact ⟨x₁, hx₁_cube, hx₁_lt, hx₁_eq.symm⟩

  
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

  have hGeom_cand : ImmersedDiskBicollarGeom M O_B V F_cand [] arcPairs_cand :=
    ⟨hCont_cand, hMaps_cand, hCells_cand, hProp_cand, hRim_cand,
     ⟨r'_loc, hr'_loc_pos, hLocInj_cand, hSingCov_cand⟩, hNoTriple_cand,
     hCir_cand, hArc_cand, hPW_cand, hSingEq_cand⟩

  
  let Y : Set R3 := O_B ∩ (M \ interior M)
  let B_lat : Set R3 := {z : R3 | z ∈ closedCube3 1 ∧ max (|z 0|) (|z 1|) = 1}
  let G_lat : R3 → R3 := fun z => V.geomMap (F_norm z)

  let L_V : (Fin V.n → ℝ) →ₗ[ℝ] R3 := {
    toFun := V.geomMap
    map_add' := fun x y => by
      simp only [CombMan3.geomMap, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    map_smul' := fun r x => by
      simp only [CombMan3.geomMap, Pi.smul_apply, smul_eq_mul, mul_smul,
        RingHom.id_apply, Finset.smul_sum]
  }
  have hCont_Glat : ContinuousOn G_lat B_lat :=
    L_V.continuous_of_finiteDimensional.comp_continuousOn (hCont_F.mono (fun _ hz => hz.1))

  have hMaps_Glat : Set.MapsTo G_lat B_lat Y := by
    intro z ⟨hzc, hmax⟩
    have hRim_z := hRim_F z hzc hmax
    have hBdry_z : F_norm z ∈ V.bdryCarrier := (hProp_F z hzc).mpr hmax
    rcases hBdry_z with ⟨f, hf_bdry, hFz_f⟩
    have hf_old : f ∈ V.oldBdry := by
      by_contra hf_not
      exact hRim_z.1 ⟨f, hf_bdry, hf_not, hFz_f⟩
    have hSub_old := (hValid.2.2.2.2.2.2.2.2.2.2 f hf_old).2
    exact ⟨hRim_z.2, hSub_old (Set.mem_image_of_mem _ hFz_f)⟩

  let X₂_s7 : Set R3 :=
    {x : R3 | x ∈ closedCube3 1 ∧ (x 0, x 1) ∈ nobsCollar2D σ ρ₀ ∧ |x 2| ≤ s_star + ε}
  have hSub_X2_s7 : X₂_s7 ⊆ X₂ :=
    fun _ hx => ⟨hx.1, hx.2.1, le_trans hx.2.2 hsε_le_ε0⟩

  have hCont_Φ21_s7 : ContinuousOn Φ₂₁ X₂_s7 := hPA_Φ21.1.mono hSub_X2_s7
  have hGlat_Φ21_s7 : ∀ x ∈ X₂_s7, max (|x 0|) (|x 1|) = 1 →
      Φ₂₁ x ∈ closedCube3 1 ∧ G_lat (Φ₂₁ x) = G_lat x := by
    intro x hx _
    have hx2 := hSub_X2_s7 hx
    exact ⟨(hMaps_Φ21 x hx2).1.1, congrArg V.geomMap (hEqF_Φ21 x hx2)⟩

  have hY_Φ21_s7 : ∀ x ∈ X₂_s7,
      ((Φ₂₁ x) 1 = -σ_ori ↔ x 1 = -1) ∧
      ((Φ₂₁ x) 1 = σ_ori ↔ x 1 = 1) ∧
      |(Φ₂₁ x) 0| ≤ 3 / 4 := by
    intro x hx
    have hx2 := hSub_X2_s7 hx
    obtain ⟨hy_neg, hy_pos, _⟩ := hY_Φ21 x hx2
    obtain ⟨hlo, hhi⟩ := (hMaps_Φ21 x hx2).2
    refine ⟨hy_neg, hy_pos, abs_le.mpr ⟨by linarith [hρ₁.2], hhi⟩⟩

  have hBot_Φ21 : Φ₂₁ (mkCubePt (-1 / 2, -1) 0) = mkCubePt (1 / 2, -σ_ori) 0 := by
    have h := hId_Φ21 (-1) ⟨by norm_num, by norm_num⟩
    rwa [show σ_ori * (-1 : ℝ) = -σ_ori by ring] at h

  have hTop_Φ21 : Φ₂₁ (mkCubePt (-1 / 2, 1) 0) = mkCubePt (1 / 2, σ_ori) 0 := by
    have h := hId_Φ21 1 ⟨by norm_num, by norm_num⟩
    rwa [show σ_ori * (1 : ℝ) = σ_ori by ring] at h

  have hxbot_in_X2 : mkCubePt (x_bot, -1) s_star ∈ X₂ := by
    have hx_bot_pos' : 0 < σ * (x_bot + 1 / 2) := hx_bot_pos
    have hx_bot_le' : σ * (x_bot + 1 / 2) ≤ ρ₀ / 4 := hx_bot_le
    have h_abs_shift : |x_bot + 1 / 2| ≤ 1 / 32 := by
      have h1 : |σ * (x_bot + 1 / 2)| ≤ ρ₀ / 4 := by
        rw [abs_of_pos hx_bot_pos']
        exact hx_bot_le'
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
      ⟨⟨hx_bot_abs, by norm_num⟩, le_of_lt hx_bot_pos',
       by linarith [hρ₀.1, hx_bot_le']⟩
    exact ⟨hMk_in_cube ⟨hx_bot_abs, by norm_num⟩ hs_abs_le1, hxbot_col, hs_abs_le_ε0⟩

  have hz_lid0_le1 : |(Φ₂₁ (mkCubePt (x_bot, -1) s_star)) 2| ≤ 1 :=
    (hMaps_Φ21 _ hxbot_in_X2).1.1 2

  have hLid_s7 :
      let z_lid0 := (Φ₂₁ (mkCubePt (x_bot, -1) s_star)) 2
      (Φ₂₁ (mkCubePt (x_top, 1) s_star)) 2 = z_lid0 ∧
      |z_lid0| ≤ 1 ∧
      ∀ α ∈ Set.Icc (0 : ℝ) 1,
        if σ_side_sel then
          Ψ_cap (mkCubePt ((1 - α) * x_top + α * (-1), 1) 0) =
            (1 - α) • Φ₂₁ (mkCubePt (x_top, 1) s_star) + α • mkCubePt (1, σ_ori) z_lid0 ∧
          Ψ_cap (mkCubePt (-1, (1 - α) * 1 + α * (-1)) 0) =
            (1 - α) • mkCubePt (1, σ_ori) z_lid0 + α • mkCubePt (1, -σ_ori) z_lid0 ∧
          Ψ_cap (mkCubePt ((1 - α) * (-1) + α * x_bot, -1) 0) =
            (1 - α) • mkCubePt (1, -σ_ori) z_lid0 + α • Φ₂₁ (mkCubePt (x_bot, -1) s_star)
        else
          Ψ_cap (mkCubePt ((1 - α) * x_bot + α * 1, -1) 0) =
            (1 - α) • Φ₂₁ (mkCubePt (x_bot, -1) s_star) + α • mkCubePt (1, -σ_ori) z_lid0 ∧
          Ψ_cap (mkCubePt (1, (1 - α) * (-1) + α * 1) 0) =
            (1 - α) • mkCubePt (1, -σ_ori) z_lid0 + α • mkCubePt (1, σ_ori) z_lid0 ∧
          Ψ_cap (mkCubePt ((1 - α) * 1 + α * x_top, 1) 0) =
            (1 - α) • mkCubePt (1, σ_ori) z_lid0 + α • Φ₂₁ (mkCubePt (x_top, 1) s_star) :=
    ⟨hLid_bdry_trace.1, hz_lid0_le1, hLid_bdry_trace.2⟩

  have hRimLoop_char : ∀ t : ℝ,
      let p := sqPerimParam 1 (8 * t)
      (mkCubePt p 0 ∈ D_lid →
        bicollarRimLoop V F_cand t = G_lat (Ψ_cap (mkCubePt p 0))) ∧
      (mkCubePt p 0 ∉ D_lid →
        bicollarRimLoop V F_cand t =
          G_lat (nobsCollarShear3 σ ρ₀ s_star ε (mkCubePt p 0))) := by
    intro t
    constructor
    · intro hIn
      change V.geomMap (F_cand (mkCubePt (sqPerimParam 1 (8 * t)) 0)) =
        G_lat (Ψ_cap (mkCubePt (sqPerimParam 1 (8 * t)) 0))
      dsimp only [F_cand, G_lat]
      simp only [hIn, ↓reduceIte]
    · intro hOut
      change V.geomMap (F_cand (mkCubePt (sqPerimParam 1 (8 * t)) 0)) =
        G_lat (nobsCollarShear3 σ ρ₀ s_star ε (mkCubePt (sqPerimParam 1 (8 * t)) 0))
      dsimp only [F_cand, G_lat]
      simp only [hOut, ↓reduceIte]

  have hImp_hom : IsNullhomotopicLoopIn Y (bicollarRimLoop V F_cand) →
      IsNullhomotopicLoopIn Y
        (if σ_side_sel then
           candModelLoopRight (fun p => V.geomMap (F_norm (mkCubePt p 0))) σ_ori
         else
           candModelLoopLeft (fun p => V.geomMap (F_norm (mkCubePt p 0))) σ_ori) :=
    fun hNull =>
      nobs_rim_loop_homotopy_to_cand_model Y G_lat Φ₂₁ Ψ_cap D_lid
        (bicollarRimLoop V F_cand) σ_side_sel σ_ori ρ₀ s_star ε x_bot x_top
        hCont_Glat hMaps_Glat hσ_ori hρ₀ hs_pos hε_pos hsε_le_half
        hx_bot_pos hx_bot_le hx_top_pos hx_top_le
        hCont_Φ21_s7 hGlat_Φ21_s7 hY_Φ21_s7 hBot_Φ21 hTop_Φ21
        hPerim_D hLid_s7 hRimLoop_char hNull

  refine ⟨F_cand, arcPairs_cand, ?_, hGeom_cand, hImp_hom⟩
  cases σ_side_sel <;> rfl


theorem half_square_rim_essentiality_selection : ∀ (Y : Set R3) (γ_bdry : ℝ × ℝ → R3) (σ_ori : ℝ),
      ContinuousOn γ_bdry {p : ℝ × ℝ | max (|p.1|) (|p.2|) = 1} →
      Set.MapsTo γ_bdry {p : ℝ × ℝ | max (|p.1|) (|p.2|) = 1} Y →
      (σ_ori = 1 ∨ σ_ori = -1) →
      γ_bdry (-1 / 2, -1) = γ_bdry (1 / 2, -σ_ori) →
      γ_bdry (-1 / 2, 1) = γ_bdry (1 / 2, σ_ori) →
      IsNullhomotopicLoopIn Y (candModelLoopLeft γ_bdry σ_ori) →
      IsNullhomotopicLoopIn Y (candModelLoopRight γ_bdry σ_ori) →
      IsNullhomotopicLoopIn Y (fun t => γ_bdry (sqPerimParam 1 (8 * t))) :=
by
  intro Y γ_bdry σ_ori hCont hMaps hσ hBot hTop hNullL hNullR
  let I : Set ℝ := Set.Icc (0 : ℝ) 1
  let Sq : Set (ℝ × ℝ) := I ×ˢ I
  have h0I : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have h1I : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩

  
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
    · constructor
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
    · constructor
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
    · constructor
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
    · constructor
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
      refine hf1.continuousOn.congr ?_
      intro x hx
      refine hSq_Icc (k - 1) x ⟨hx.1, ?_⟩
      have h1 : 8 * (k : ℝ) = 8 * (((k - 1 : ℤ) : ℝ) + 1) := by push_cast; ring
      linarith [hx.2]
    have hCont2 : ContinuousOn (fun x : ℝ => sqPerimParam 1 x)
        (Set.Icc (8 * (k : ℝ)) (8 * ((k + 1 : ℤ) : ℝ))) := by
      have hf2 : Continuous (fun x : ℝ => sqWave (x - 8 * (k : ℝ))) :=
        hWave_cont.comp (continuous_id.sub continuous_const)
      refine hf2.continuousOn.congr ?_
      intro x hx
      refine hSq_Icc k x ⟨hx.1, ?_⟩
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

  have hSqMem : ∀ x : ℝ, sqPerimParam 1 x ∈ {p : ℝ × ℝ | max (|p.1|) (|p.2|) = 1} :=
    fun x => (hSq_rem x).2

  have hSqPer : ∀ x : ℝ, sqPerimParam 1 (x + 8) = sqPerimParam 1 x := by
    intro x
    have hdiv : (x + 8) / 8 = x / 8 + 1 := by ring
    have hfl : Int.floor ((x + 8) / 8) = Int.floor (x / 8) + 1 := by
      rw [hdiv, Int.floor_add_one]
    rw [(hSq_rem (x + 8)).1, (hSq_rem x).1, hfl]
    congr 1
    push_cast; ring

  have hSq72 : sqPerimParam 1 (7 / 2) = (-1 / 2, 1) := by
    rw [hSq_Icc 0 (7 / 2) ⟨by norm_num, by norm_num⟩]
    dsimp only [sqWave]; norm_num
  have hSq132 : sqPerimParam 1 (13 / 2) = (-1 / 2, -1) := by
    rw [hSq_Icc 0 (13 / 2) ⟨by norm_num, by norm_num⟩]
    dsimp only [sqWave]; norm_num
  have hSq152 : sqPerimParam 1 (15 / 2) = (1 / 2, -1) := by
    rw [hSq_Icc 0 (15 / 2) ⟨by norm_num, by norm_num⟩]
    dsimp only [sqWave]; norm_num
  have hSq212 : sqPerimParam 1 (21 / 2) = (1 / 2, 1) := by
    rw [hSq_Icc 1 (21 / 2) ⟨by norm_num, by norm_num⟩]
    dsimp only [sqWave]; norm_num

  
  let concatH : (ℝ × ℝ → R3) → (ℝ × ℝ → R3) → ℝ × ℝ → R3 :=
    fun A B p => if p.1 ≤ 1 / 2 then A (2 * p.1, p.2) else B (2 * p.1 - 1, p.2)

  have hConcatCont : ∀ {A B : ℝ × ℝ → R3},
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
        refine hComp.congr (fun p hp => ?_)
        dsimp only [concatH]
        exact if_pos hp.1.2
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
          rw [hs]
          norm_num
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
      dsimp only [concatH]
      constructor <;> norm_num

  
  let γ_L : ℝ → R3 := candModelLoopLeft γ_bdry σ_ori
  obtain ⟨H_L, hContHL, hMapsHL, hEndHL, hPerHL⟩ := hNullL
  have hHL00 : H_L (0, 0) = γ_L 0 := (hEndHL 0 h0I).1
  have hHL01 : H_L (0, 1) = γ_L 0 := (hPerHL 0 h0I).symm.trans hHL00

  let τ_col : ℝ → ℝ := fun t => min 1 (min (3 * t) (3 - 3 * t))
  let σ_col : ℝ × ℝ → ℝ := fun p => min p.1 (min (3 * p.2) (3 - 3 * p.2))
  let θ_col : ℝ × ℝ → ℝ := fun p =>
    max 0 (min 1 ((3 * p.2 - p.1) / max 1 (3 - 2 * p.1)))
  let G₁ : ℝ × ℝ → R3 := fun p => H_L (σ_col p, θ_col p)
  let G₂ : ℝ × ℝ → R3 := fun p => H_L ((1 - p.1) * τ_col p.2, 0)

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
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · exact le_min hp.1.1 (le_min (by linarith [hp.2.1]) (by linarith [hp.2.2]))
    · exact le_trans (min_le_left _ _) hp.1.2
    · exact le_max_left _ _
    · exact max_le zero_le_one (min_le_left _ _)

  have hContG₁ : ContinuousOn G₁ Sq :=
    hContHL.comp hCont_στ.continuousOn hMaps_στ

  have hCont_τ : Continuous τ_col :=
    continuous_const.min ((continuous_const.mul continuous_id).min
      (continuous_const.sub (continuous_const.mul continuous_id)))

  have hτ_mem : ∀ t ∈ I, τ_col t ∈ I := fun t ht =>
    ⟨le_min zero_le_one (le_min (by linarith [ht.1]) (by linarith [ht.2])),
     min_le_left _ _⟩

  have hMaps_G₂_arg : Set.MapsTo (fun p : ℝ × ℝ => ((1 - p.1) * τ_col p.2, (0 : ℝ))) Sq Sq := by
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
      dsimp only [θ_col]
      rw [hden1, div_one]
    have hG2_0 : G₂ (0, t) = H_L (τ_col t, 0) := by
      dsimp only [G₂]
      rw [sub_zero, one_mul]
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

  let H_based : ℝ × ℝ → R3 := concatH G₁ G₂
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
    dsimp only [H_based]
    rw [(hEnd_Hb t).1]
    dsimp only [G₁, σ_col, θ_col]
    have hσ0 : min (0 : ℝ) (min (3 * t) (3 - 3 * t)) = 0 :=
      min_eq_left (le_min (by linarith [ht.1]) (by linarith [ht.2]))
    have hθ0 : max (0 : ℝ) (min 1 ((3 * t - 0) / max 1 (3 - 2 * 0))) = t := by
      have hdiv : (3 * t - 0) / max (1 : ℝ) (3 - 2 * 0) = t := by
        rw [max_eq_right (by norm_num : (1 : ℝ) ≤ 3 - 2 * 0)]
        ring
      rw [hdiv, min_eq_right ht.2, max_eq_right ht.1]
    rw [hσ0, hθ0, (hEndHL t ht).1]

  have hHb_bot : ∀ t ∈ I, H_based (1, t) = γ_L 0 := by
    intro t _
    dsimp only [H_based]
    rw [(hEnd_Hb t).2]
    dsimp only [G₂]
    rw [sub_self, zero_mul, hHL00]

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
            rw [max_eq_right (by linarith [hu.2])]
            ring
          rw [hmax_eq]
          have hq : (1 : ℝ) ≤ (3 * 1 - 2 * s) / (3 - 4 * s) := by
            rw [le_div_iff₀ (by linarith [hu.2])]
            linarith [hu.1]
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
  let K : ℝ × ℝ → R3 := fun p => H_based (Q_fan p)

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
    refine ⟨⟨mul_nonneg hp.2.1 hb1.1, ?_⟩, ⟨?_, ?_⟩⟩
    · nlinarith [hp.2.1, hp.2.2, hb1.1, hb1.2]
    · nlinarith [hp.2.1, hp.2.2, hb2.1]
    · nlinarith [hp.2.1, hp.2.2, hb2.2]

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
          dsimp only [β₂]
          rw [min_eq_left (by linarith), max_eq_right zero_le_one]
        rw [hb2, (hHb_sides (β₁ v) (hβ1_mem v hv)).2]
      · by_cases hv2 : v ≤ 2 / 3
        · have hb1 : β₁ v = 1 := by
            dsimp only [β₁]
            rw [min_eq_left (le_min (by linarith) (by linarith))]
          rw [hb1, hHb_bot (β₂ v) (hβ2_mem v hv)]
        · have hb2 : β₂ v = 0 := by
            dsimp only [β₂]
            rw [min_eq_right (by linarith), max_eq_left (by linarith)]
          rw [hb2, (hHb_sides (β₁ v) (hβ1_mem v hv)).1]

  
  have hFreeTrans : ∀ {γ₀ γ₁ : ℝ → R3} (H₀ : ℝ × ℝ → R3),
      ContinuousOn H₀ Sq →
      (∀ s ∈ I, ∀ t ∈ I, H₀ (s, t) ∈ Y) →
      (∀ t ∈ I, H₀ (0, t) = γ₀ t ∧ H₀ (1, t) = γ₁ t) →
      (∀ s ∈ I, H₀ (s, 0) = H₀ (s, 1)) →
      IsNullhomotopicLoopIn Y γ₁ →
      IsNullhomotopicLoopIn Y γ₀ := by
    intro γ₀ γ₁ H₀ hCont₀ hMaps₀ hEnd₀ hPer₀ ⟨H₁, hCont₁, hMaps₁, hEnd₁, hPer₁⟩
    let H₂ : ℝ × ℝ → R3 := fun p => H₀ (1 - p.1, 0)
    have hCont₂ : ContinuousOn H₂ Sq :=
      hCont₀.comp (((continuous_const.sub continuous_fst).prodMk continuous_const).continuousOn)
        (fun p hp => ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, h0I⟩)
    have hMatch₁₂ : ∀ t ∈ I, H₁ (1, t) = H₂ (0, t) := by
      intro t ht
      dsimp only [H₂]
      rw [sub_zero, (hEnd₁ t ht).2, (hEnd₀ 0 h0I).2]
    obtain ⟨hCont₁₂, hMaps₁₂_aux, hEnd₁₂⟩ := hConcatCont hCont₁ hCont₂ hMatch₁₂
    have hMatch₀_₁₂ : ∀ t ∈ I, H₀ (1, t) = concatH H₁ H₂ (0, t) := by
      intro t ht
      rw [(hEnd₁₂ t).1, (hEnd₁ t ht).1, (hEnd₀ t ht).2]
    obtain ⟨hContTot, hMapsTot_aux, hEndTot⟩ := hConcatCont hCont₀ hCont₁₂ hMatch₀_₁₂
    refine ⟨concatH H₀ (concatH H₁ H₂), hContTot, ?_, ?_, ?_⟩
    · intro s hs t ht
      refine hMapsTot_aux s hs t ht (fun u hu => hMaps₀ u hu t ht) (fun u hu => ?_)
      exact hMaps₁₂_aux u hu t ht (fun w hw => hMaps₁ w hw t ht)
        (fun w hw => hMaps₀ (1 - w) ⟨by linarith [hw.2], by linarith [hw.1]⟩ 0 h0I)
    · intro t ht
      refine ⟨(hEndTot t).1.trans (hEnd₀ t ht).1, ?_⟩
      rw [(hEndTot t).2, (hEnd₁₂ t).2]
      dsimp only [H₂]
      rw [sub_self, (hEnd₀ 0 h0I).1]
    · intro s hs
      dsimp only [concatH]
      split_ifs with hle hle2
      · exact hPer₀ (2 * s) ⟨by linarith [hs.1], by linarith [hle]⟩
      · exact hPer₁ (2 * (2 * s - 1)) ⟨by linarith [hle], by linarith [hle2]⟩
      · rfl

  let γ_R : ℝ → R3 := candModelLoopRight γ_bdry σ_ori
  let γ_R_sh : ℝ → R3 := fun t => if t ≤ 1 / 4 then γ_R (t + 3 / 4) else γ_R (t - 1 / 4)
  have hNullR_sh : IsNullhomotopicLoopIn Y γ_R_sh := by
    obtain ⟨H_R, hContHR, hMapsHR, hEndHR, hPerHR⟩ := hNullR
    let H_sh : ℝ × ℝ → R3 := fun p =>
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
        refine (hContHR.comp hf1.continuousOn
          (fun p hp => ⟨hp.1, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩)).congr ?_
        intro p hp
        dsimp only [H_sh]
        exact if_pos hp.2.2
      have hCR2 : ContinuousOn H_sh R₂ := by
        have hf2 : Continuous (fun p : ℝ × ℝ => (p.1, p.2 - (1 / 4 : ℝ))) :=
          continuous_fst.prodMk (continuous_snd.sub continuous_const)
        refine (hContHR.comp hf2.continuousOn
          (fun p hp => ⟨hp.1, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩)).congr ?_
        intro p hp
        dsimp only [H_sh, Function.comp_apply]
        split_ifs with hle
        · have ht : p.2 = 1 / 4 := le_antisymm hle hp.2.1
          rw [ht]
          norm_num
          exact (hPerHR p.1 hp.1).symm
        · rfl
      rw [hRUnion]
      exact hCR1.union_of_isClosed hCR2
        (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc)
    let H_dr : ℝ × ℝ → R3 := fun p => H_R (0, 1 - (1 / 4) * p.1)
    have hCont_dr : ContinuousOn H_dr Sq :=
      hContHR.comp
        ((continuous_const.prodMk
          (continuous_const.sub (continuous_const.mul continuous_fst))).continuousOn)
        (fun p hp => ⟨h0I, ⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩⟩)
    have hMatch_sh_dr : ∀ t ∈ I, H_sh (1, t) = H_dr (0, t) := by
      intro t ht
      dsimp only [H_sh, H_dr]
      rw [mul_zero, sub_zero, (hPerHR 0 h0I).symm, (hEndHR 0 h0I).1]
      split_ifs with hle
      · exact (hEndHR (t + 3 / 4) ⟨by linarith [ht.1], by linarith [hle]⟩).2
      · exact (hEndHR (t - 1 / 4) ⟨by linarith [hle], by linarith [ht.2]⟩).2
    obtain ⟨hCont_tot, hMaps_tot_aux, hEnd_tot⟩ := hConcatCont hCont_sh hCont_dr hMatch_sh_dr
    refine ⟨concatH H_sh H_dr, hCont_tot, ?_, ?_, ?_⟩
    · intro s hs t ht
      refine hMaps_tot_aux s hs t ht (fun u hu => ?_) (fun u hu => ?_)
      · dsimp only [H_sh]
        split_ifs with hle
        · exact hMapsHR u hu (t + 3 / 4) ⟨by linarith [ht.1], by linarith [hle]⟩
        · exact hMapsHR u hu (t - 1 / 4) ⟨by linarith [hle], by linarith [ht.2]⟩
      · exact hMapsHR 0 h0I (1 - (1 / 4) * u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
    · intro t ht
      refine ⟨?_, ?_⟩
      · rw [(hEnd_tot t).1]
        dsimp only [H_sh, γ_R_sh]
        split_ifs with hle
        · exact (hEndHR (t + 3 / 4) ⟨by linarith [ht.1], by linarith [hle]⟩).1
        · exact (hEndHR (t - 1 / 4) ⟨by linarith [hle], by linarith [ht.2]⟩).1
      · rw [(hEnd_tot t).2]
        dsimp only [H_dr, γ_R_sh]
        norm_num
        exact (hEndHR (3 / 4) ⟨by norm_num, by norm_num⟩).1
    · intro s hs
      dsimp only [concatH]
      split_ifs with hle
      · dsimp only [H_sh]
        norm_num
      · rfl

  
  let φ : ℝ → R3 := fun x => γ_bdry (sqPerimParam 1 x)
  have hφ_cont : Continuous φ := hCont.comp_continuous hSqCont hSqMem
  have hφ_mem : ∀ x : ℝ, φ x ∈ Y := fun x => hMaps (hSqMem x)
  have hφ_per : ∀ x : ℝ, φ (x + 8) = φ x := fun x => congrArg γ_bdry (hSqPer x)

  have hSeam_bot : φ (15 / 2 + (3 / 2) * (-σ_ori + 1)) = φ (13 / 2) := by
    dsimp only [φ]
    rw [hSq132]
    rcases hσ with rfl | rfl
    · rw [show (15 / 2 : ℝ) + (3 / 2) * (-1 + 1) = 15 / 2 by norm_num, hSq152]
      exact hBot.symm
    · rw [show (15 / 2 : ℝ) + (3 / 2) * (- -1 + 1) = 21 / 2 by norm_num, hSq212]
      simpa only [neg_neg] using hBot.symm

  have hSeam_top : φ (15 / 2 + (3 / 2) * (σ_ori + 1)) = φ (23 / 2) := by
    have h23 : φ (23 / 2) = γ_bdry (-1 / 2, 1) := by
      rw [show (23 / 2 : ℝ) = 7 / 2 + 8 by norm_num, hφ_per]
      dsimp only [φ]
      rw [hSq72]
    rw [h23]
    dsimp only [φ]
    rcases hσ with rfl | rfl
    · rw [show (15 / 2 : ℝ) + (3 / 2) * (1 + 1) = 21 / 2 by norm_num, hSq212]
      exact hTop.symm
    · rw [show (15 / 2 : ℝ) + (3 / 2) * (-1 + 1) = 15 / 2 by norm_num, hSq152]
      exact hTop.symm

  have hK_v0 : ∀ v ∈ I, K (v, 0) = φ (23 / 2) := by
    intro v hv
    rw [(hSideK v hv).1]
    dsimp only [γ_L, candModelLoopLeft]
    rw [if_pos (le_refl (1 / 4 : ℝ))]
    change φ (15 / 2 + (3 / 2) * (σ_ori * (-1 + 8 * (1 / 4)) + 1)) = φ (23 / 2)
    rw [show (-1 : ℝ) + 8 * (1 / 4) = 1 by norm_num, mul_one]
    exact hSeam_top

  have hK_v1 : ∀ v ∈ I, K (v, 1) = φ (13 / 2) := by
    intro v hv
    rw [(hSideK v hv).2]
    dsimp only [γ_L, candModelLoopLeft]
    rw [if_pos (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    change φ (15 / 2 + (3 / 2) * (σ_ori * (-1 + 8 * 0) + 1)) = φ (13 / 2)
    rw [show σ_ori * (-1 + 8 * (0 : ℝ)) = -σ_ori by ring]
    exact hSeam_bot

  let γ_mid : ℝ → R3 := fun t => φ (max (13 / 2 + (20 / 3) * t) (5 / 2 + 12 * t))
  let M_rep : ℝ × ℝ → R3 := fun p =>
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
      refine hfS1.continuousOn.congr ?_
      intro p hp
      dsimp only [M_rep]
      exact if_pos hp.2.2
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

  have hNull_mid : IsNullhomotopicLoopIn Y γ_mid := by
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
          rw [harg]
          dsimp only [γ_L, candModelLoopLeft]
          rw [if_neg (by linarith : ¬ (3 * t - 2 ≤ 1 / 4))]
          change φ (7 / 2 + 4 * (3 * t - 2 - 1 / 4)) =
            φ (max (13 / 2 + (20 / 3) * t) (5 / 2 + 12 * t))
          rw [max_eq_right (by linarith : (13 / 2 : ℝ) + (20 / 3) * t ≤ 5 / 2 + 12 * t),
              show (5 / 2 : ℝ) + 12 * t = (7 / 2 + 4 * (3 * t - 2 - 1 / 4)) + 8 by ring,
              hφ_per]
      · dsimp only [M_rep, γ_R_sh, γ_R, candModelLoopRight]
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
              rw [harg]
              dsimp only [γ_L, candModelLoopLeft]
              rw [if_pos (by linarith : 1 - t ≤ 1 / 4)]
              change φ (15 / 2 + (3 / 2) * (σ_ori * (-1 + 8 * (1 - t)) + 1)) =
                φ (15 / 2 + (3 / 2) * (σ_ori * (5 - 8 * (t - 1 / 4)) + 1))
              congr 1; ring
    · intro v hv
      dsimp only [M_rep]
      rw [if_pos (by norm_num : (0 : ℝ) ≤ 3 / 4),
          if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 3 / 4)),
          mul_zero, add_zero, show (4 : ℝ) * 1 - 3 = 1 by norm_num, hK_v1 v hv]

  let M_perim : ℝ × ℝ → R3 := fun p =>
    φ ((1 - p.1) * (8 * p.2) + p.1 * max (13 / 2 + (20 / 3) * p.2) (5 / 2 + 12 * p.2))

  have hCont_Mperim : Continuous M_perim :=
    hφ_cont.comp (((continuous_const.sub continuous_fst).mul
      (continuous_const.mul continuous_snd)).add
      (continuous_fst.mul
        ((continuous_const.add (continuous_const.mul continuous_snd)).max
          (continuous_const.add (continuous_const.mul continuous_snd)))))

  refine hFreeTrans M_perim hCont_Mperim.continuousOn
    (fun _ _ _ _ => hφ_mem _) ?_ ?_ hNull_mid
  · intro t _
    dsimp only [M_perim, γ_mid, φ]
    constructor <;> congr 1 <;> congr 1 <;> ring
  · intro s _
    dsimp only [M_perim]
    have hm0 : max (13 / 2 + (20 / 3) * (0 : ℝ)) (5 / 2 + 12 * 0) = 13 / 2 := by norm_num
    have hm1 : max (13 / 2 + (20 / 3) * (1 : ℝ)) (5 / 2 + 12 * 1) = 29 / 2 := by norm_num
    rw [hm0, hm1,
        show (1 - s) * (8 * (0 : ℝ)) + s * (13 / 2) = (13 / 2) * s by ring,
        show (1 - s) * (8 * (1 : ℝ)) + s * (29 / 2) = (13 / 2) * s + 8 by ring,
        hφ_per]


theorem outermost_double_arc_bicollar_surgery : ∀ (M O_B : Set R3) (V : CombMan3) (F : R3 → (Fin V.n → ℝ))
      (arcPairs : List (List (ℝ × ℝ) × List (ℝ × ℝ))),
      IsOpen O_B →
      IsValidCombMan3 M V →
      ImmersedDiskBicollar M O_B V F [] arcPairs →
      arcPairs ≠ [] →
      ∃ (F' : R3 → (Fin V.n → ℝ))
        (arcPairs' : List (List (ℝ × ℝ) × List (ℝ × ℝ))),
        arcPairs'.length < arcPairs.length ∧
        ImmersedDiskBicollar M O_B V F' [] arcPairs' :=
by
  classical
  intro M O_B V F arcPairs hOpen hValid hImm hNe
  let Y : Set R3 := O_B ∩ (M \ interior M)
  let S_bdry : Set (ℝ × ℝ) := {p : ℝ × ℝ | max (|p.1|) (|p.2|) = 1}

  
  have hImmIff : ∀ (G : R3 → (Fin V.n → ℝ))
      (cirP arcP : List (List (ℝ × ℝ) × List (ℝ × ℝ))),
      ImmersedDiskBicollar M O_B V G cirP arcP ↔
        ImmersedDiskBicollarGeom M O_B V G cirP arcP ∧
        ¬ IsNullhomotopicLoopIn Y (bicollarRimLoop V G) := by
    intro G cirP arcP
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      exact ⟨⟨h1, h2, h3, h4, h5, h7, h8, h9⟩, h6⟩
    · rintro ⟨⟨h1, h2, h3, h4, h5, h7, h8, h9⟩, h6⟩
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

  let L_V : (Fin V.n → ℝ) →ₗ[ℝ] R3 := {
    toFun := V.geomMap
    map_add' := fun x y => by
      simp only [CombMan3.geomMap, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    map_smul' := fun r x => by
      simp only [CombMan3.geomMap, Pi.smul_apply, smul_eq_mul, mul_smul,
        RingHom.id_apply, Finset.smul_sum]
  }
  have hCont_geom : Continuous V.geomMap := L_V.continuous_of_finiteDimensional

  have hCont_coord : ∀ i : Fin 3, Continuous (fun x : R3 => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hCont_xy : Continuous (fun x : R3 => (x 0, x 1)) :=
    (hCont_coord 0).prodMk (hCont_coord 1)
  have hCont_mkpz : Continuous (fun q : (ℝ × ℝ) × ℝ => mkCubePt q.1 q.2) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> dsimp [mkCubePt, BraidClosure.mkR3]
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst
    · exact continuous_snd
  have hCont_mk0 : Continuous (fun p : ℝ × ℝ => mkCubePt p 0) :=
    hCont_mkpz.comp (continuous_id.prodMk continuous_const)

  have hSq_mks : ∀ p : ℝ × ℝ, p ∈ closedSquare2 1 → ∀ s : ℝ, |s| ≤ 1 →
      mkCubePt p s ∈ closedCube3 1 := by
    intro p hp s hs i
    fin_cases i
    · exact hp.1
    · exact hp.2
    · exact hs
  have hSq_mk0 : ∀ p : ℝ × ℝ, p ∈ closedSquare2 1 → mkCubePt p 0 ∈ closedCube3 1 :=
    fun p hp => hSq_mks p hp 0 (by norm_num)
  have hMaps_mk0_bdry : Set.MapsTo (fun p : ℝ × ℝ => mkCubePt p 0) S_bdry (closedCube3 1) := by
    intro p hp
    have hp_eq : max (|p.1|) (|p.2|) = 1 := hp
    exact hSq_mk0 p ⟨le_trans (le_max_left _ _) (le_of_eq hp_eq),
      le_trans (le_max_right _ _) (le_of_eq hp_eq)⟩
  have hMkXY : ∀ (p : ℝ × ℝ) (z : ℝ), ((mkCubePt p z) 0, (mkCubePt p z) 1) = p :=
    fun _ _ => Prod.ext rfl rfl
  have hMkZ : ∀ (p : ℝ × ℝ) (z : ℝ), (mkCubePt p z) 2 = z := fun _ _ => rfl

  have hBdryMapProps : ∀ (G : R3 → (Fin V.n → ℝ)),
      ContinuousOn G (closedCube3 1) →
      (∀ x ∈ closedCube3 1, G x ∈ V.bdryCarrier ↔ max (|x 0|) (|x 1|) = 1) →
      (∀ x ∈ closedCube3 1, max (|x 0|) (|x 1|) = 1 →
        G x ∉ V.newBdryCarrier ∧ V.geomMap (G x) ∈ O_B) →
      ContinuousOn (fun p : ℝ × ℝ => V.geomMap (G (mkCubePt p 0))) S_bdry ∧
      Set.MapsTo (fun p : ℝ × ℝ => V.geomMap (G (mkCubePt p 0))) S_bdry Y := by
    intro G hCG hBdryG hRimG
    refine ⟨hCont_geom.comp_continuousOn (hCG.comp hCont_mk0.continuousOn hMaps_mk0_bdry), ?_⟩
    intro p hp
    let x : R3 := mkCubePt p 0
    have hx : x ∈ closedCube3 1 := hMaps_mk0_bdry hp
    have hmax_x : max (|x 0|) (|x 1|) = 1 := hp
    have hRim_x := hRimG x hx hmax_x
    have hBdry_x : G x ∈ V.bdryCarrier := (hBdryG x hx).mpr hmax_x
    rcases hBdry_x with ⟨f, hf_bdry, hGx_f⟩
    have hf_old : f ∈ V.oldBdry := by
      by_contra hf_not
      exact hRim_x.1 ⟨f, hf_bdry, hf_not, hGx_f⟩
    have hSub_old := (hValid.2.2.2.2.2.2.2.2.2.2 f hf_old).2
    exact ⟨hRim_x.2, hSub_old (Set.mem_image_of_mem _ hGx_f)⟩

  
  obtain ⟨hF_cont, hF_maps, ⟨cells_F, hPart_F, hAff_F⟩, hF_bdry, hF_rim, hF_ess,
    ⟨r_loc, hr_loc, hF_locInj, _hF_cross⟩, hF_triple, _hF_cir, hF_arc, hF_pw, hF_singEq⟩ := hImm

  have hArcProper : ∀ P ∈ arcPairs, IsProperSimpleArc2D P.1 ∧ IsProperSimpleArc2D P.2 :=
    fun P hP => ⟨(hF_arc P hP).1, (hF_arc P hP).2.1⟩
  have hArcDisj :
      List.Pairwise Disjoint (arcPairs.flatMap (fun P => [polyArcSet2D P.1, polyArcSet2D P.2])) := by
    simpa only [List.flatMap_nil, List.nil_append] using hF_pw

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

  obtain ⟨Φ, Φ_inv, A₁, A₂, pairsLeft, pairsMid, pairsStraddle,
      hPL_Φ, hMemA, hImgA₁, hImgA₂, hLenSum, hLeftP, hMidP, hStradP,
      hPullPairs, hNormDisjUnion⟩ :=
    outermost_arc_three_slab_pl_homeo arcPairs hNe hArcProper hArcDisj

  
  have hA_props : IsProperSimpleArc2D A₁ ∧ IsProperSimpleArc2D A₂ ∧
      Disjoint (polyArcSet2D A₁) (polyArcSet2D A₂) ∧
      (∀ p ∈ polyArcSet2D A₁, ∃ q ∈ polyArcSet2D A₂, F (mkCubePt p 0) = F (mkCubePt q 0)) ∧
      (∀ q ∈ polyArcSet2D A₂, ∃ p ∈ polyArcSet2D A₁, F (mkCubePt p 0) = F (mkCubePt q 0)) := by
    rcases hMemA with h12 | h21
    · obtain ⟨hp1, hp2, hm12, hm21⟩ := hF_arc (A₁, A₂) h12
      exact ⟨hp1, hp2, hFlatPairDisj arcPairs hArcDisj (A₁, A₂) h12, hm12, hm21⟩
    · obtain ⟨hp2, hp1, hm21, hm12⟩ := hF_arc (A₂, A₁) h21
      refine ⟨hp1, hp2, (hFlatPairDisj arcPairs hArcDisj (A₂, A₁) h21).symm, ?_, ?_⟩
      · intro p hp
        obtain ⟨q, hq, heq⟩ := hm12 p hp
        exact ⟨q, hq, heq.symm⟩
      · intro q hq
        obtain ⟨p, hp, heq⟩ := hm21 q hq
        exact ⟨p, hp, heq.symm⟩
  obtain ⟨hPropA₁, hPropA₂, hDisjA, hPairA₁₂, hPairA₂₁⟩ := hA_props

  have hCellsF_aff : ∃ cells : List PolyCell3,
      IsPolyCellPartition (closedCube3 1) cells ∧
      ∀ H ∈ cells, ∃ A : R3 →ᵃ[ℝ] (Fin V.n → ℝ), Set.EqOn F A (polyCellSet H) :=
    ⟨cells_F, hPart_F, fun H hH => (hAff_F H hH).1⟩

  obtain ⟨σ_ori, Ψ_y, Ψ_y_inv, Θ, Θ_inv,
      hσ_ori, hPL_Ψy, hPL_Θ, hFst_Ψy, _hBdry_Ψy, hComp_Θ, hPair_Θ⟩ :=
    pyab_y_shear_and_sq2_pl_comp V F Φ Φ_inv A₁ A₂
      hF_cont hCellsF_aff hF_bdry hF_triple
      hPropA₁ hPropA₂ hDisjA hPairA₁₂ hPairA₂₁
      hPL_Φ hImgA₁ hImgA₂

  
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
  let remPairs := pairsLeft ++ pairsMid ++ pairsStraddle
  let remPairs' := pairsLeft' ++ pairsMid' ++ pairsStraddle'
  let arcPairs₁ := (vertArc2D (1 / 2), vertArc2D (-1 / 2)) :: remPairs
  let arcPairs_norm := (vertArc2D (1 / 2), vertArc2D (-1 / 2)) :: remPairs'
  let curvePair : List (ℝ × ℝ) × List (ℝ × ℝ) → List (Set (ℝ × ℝ)) :=
    fun P => [polyArcSet2D P.1, polyArcSet2D P.2]

  have hLenL : pairsLeft'.length = pairsLeft.length := List.length_map _
  have hLenM : pairsMid'.length = pairsMid.length := List.length_map _

  have hSubL' : ∀ P ∈ pairsLeft',
      polyArcSet2D P.1 ⊆ {p ∈ closedSquare2 1 | p.1 < -1 / 2} ∧
      polyArcSet2D P.2 ⊆ {p ∈ closedSquare2 1 | p.1 < -1 / 2} := by
    intro P' hP'
    rcases List.mem_map.mp hP' with ⟨P, hP, rfl⟩
    obtain ⟨hP1, hP2, hSub1, hSub2⟩ := hLeftP P hP
    exact ⟨hSlabSub P.1 (fun x => x < -1 / 2) hP1 hSub1,
      hSlabSub P.2 (fun x => x < -1 / 2) hP2 hSub2⟩

  have hSubM' : ∀ P ∈ pairsMid',
      polyArcSet2D P.1 ⊆ {p ∈ closedSquare2 1 | -1 / 2 < p.1 ∧ p.1 < 1 / 2} ∧
      polyArcSet2D P.2 ⊆ {p ∈ closedSquare2 1 | -1 / 2 < p.1 ∧ p.1 < 1 / 2} := by
    intro P' hP'
    rcases List.mem_map.mp hP' with ⟨P, hP, rfl⟩
    obtain ⟨hP1, hP2, hSub1, hSub2⟩ := hMidP P hP
    exact ⟨hSlabSub P.1 (fun x => -1 / 2 < x ∧ x < 1 / 2) hP1 hSub1,
      hSlabSub P.2 (fun x => -1 / 2 < x ∧ x < 1 / 2) hP2 hSub2⟩

  have hSubS' : ∀ P ∈ pairsStraddle',
      polyArcSet2D P.1 ⊆ {p ∈ closedSquare2 1 | p.1 < -1 / 2} ∧
      polyArcSet2D P.2 ⊆ {p ∈ closedSquare2 1 | -1 / 2 < p.1 ∧ p.1 < 1 / 2} := by
    intro P' hP'
    rcases List.mem_map.mp hP' with ⟨P, hP, rfl⟩
    obtain ⟨hP1, hP2, hSub1, hSub2⟩ := hStradP P hP
    exact ⟨hSlabSub P.1 (fun x => x < -1 / 2) hP1 hSub1,
      hSlabSub P.2 (fun x => -1 / 2 < x ∧ x < 1 / 2) hP2 hSub2⟩

  have hRemProper : ∀ P ∈ remPairs, IsProperSimpleArc2D P.1 ∧ IsProperSimpleArc2D P.2 := by
    intro P hP
    rcases List.mem_append.mp hP with hLM | hS
    · rcases List.mem_append.mp hLM with hL | hM
      · exact ⟨(hLeftP P hL).1, (hLeftP P hL).2.1⟩
      · exact ⟨(hMidP P hM).1, (hMidP P hM).2.1⟩
    · exact ⟨(hStradP P hS).1, (hStradP P hS).2.1⟩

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
      (arcPairs_norm.flatMap curvePair).map (fun S => Ψ_y '' S) = arcPairs₁.flatMap curvePair := by
    simp only [arcPairs_norm, arcPairs₁, List.flatMap_cons, List.map_append, hRemPairsEq,
      hMapTail remPairs hRemProper, curvePair, List.map_cons, List.map_nil,
      hΨy_vert (1 / 2) (by norm_num), hΨy_vert (-1 / 2) (by norm_num)]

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

  have hProper_norm : ∀ P' ∈ arcPairs_norm, IsProperSimpleArc2D P'.1 ∧ IsProperSimpleArc2D P'.2 := by
    intro P' hP'
    rcases List.mem_cons.mp hP' with rfl | hRem'
    · exact ⟨hPropPosHalf, hPropNegHalf⟩
    · rw [hRemPairsEq, List.mem_map] at hRem'
      rcases hRem' with ⟨P, hP, rfl⟩
      obtain ⟨hP1, hP2⟩ := hRemProper P hP
      exact ⟨(hPullArc P.1 hP1).1, (hPullArc P.2 hP2).1⟩

  have hSubSq_norm : ∀ S ∈ arcPairs_norm.flatMap curvePair, S ⊆ closedSquare2 1 := by
    intro S hS
    rcases List.mem_flatMap.mp hS with ⟨P', hP', hSP⟩
    obtain ⟨h1, h2⟩ := hProper_norm P' hP'
    simp only [curvePair, List.mem_cons, List.not_mem_nil, or_false] at hSP
    rcases hSP with rfl | rfl
    · exact h1.2.2.2.2.1
    · exact h2.2.2.2.2.1

  have hΘ_img_eq : ∀ {S : Set (ℝ × ℝ)}, S ⊆ closedSquare2 1 →
      Θ '' S = Φ '' (Ψ_y '' S) := by
    intro S hS
    exact (Set.image_congr (fun p hp => (hComp_Θ p (hS hp)).1)).trans
      (Set.image_image Φ Ψ_y S).symm

  have hMapPairs_norm : ∀ P' ∈ arcPairs_norm, ∃ P₀ ∈ arcPairs,
      (Θ '' polyArcSet2D P'.1 = polyArcSet2D P₀.1 ∧
       Θ '' polyArcSet2D P'.2 = polyArcSet2D P₀.2) ∨
      (Θ '' polyArcSet2D P'.1 = polyArcSet2D P₀.2 ∧
       Θ '' polyArcSet2D P'.2 = polyArcSet2D P₀.1) := by
    intro P' hP'
    rcases List.mem_cons.mp hP' with rfl | hRem'
    · have hΘ_pos : Θ '' polyArcSet2D (vertArc2D (1 / 2)) = polyArcSet2D A₁ := by
        rw [hΘ_img_eq hPropPosHalf.2.2.2.2.1, hΨy_vert (1 / 2) (by norm_num), hImgA₁]
      have hΘ_neg : Θ '' polyArcSet2D (vertArc2D (-1 / 2)) = polyArcSet2D A₂ := by
        rw [hΘ_img_eq hPropNegHalf.2.2.2.2.1, hΨy_vert (-1 / 2) (by norm_num), hImgA₂]
      rcases hMemA with h12 | h21
      · exact ⟨(A₁, A₂), h12, Or.inl ⟨hΘ_pos, hΘ_neg⟩⟩
      · exact ⟨(A₂, A₁), h21, Or.inr ⟨hΘ_pos, hΘ_neg⟩⟩
    · rw [hRemPairsEq, List.mem_map] at hRem'
      rcases hRem' with ⟨P, hP, rfl⟩
      obtain ⟨hP1, hP2⟩ := hRemProper P hP
      obtain ⟨hPA1, hImg1, _⟩ := hPullArc P.1 hP1
      obtain ⟨hPA2, hImg2, _⟩ := hPullArc P.2 hP2
      have hΘ1 : Θ '' polyArcSet2D (pullArc P.1) = Φ '' polyArcSet2D P.1 := by
        rw [hΘ_img_eq hPA1.2.2.2.2.1, hImg1]
      have hΘ2 : Θ '' polyArcSet2D (pullArc P.2) = Φ '' polyArcSet2D P.2 := by
        rw [hΘ_img_eq hPA2.2.2.2.2.1, hImg2]
      obtain ⟨P₀, hP₀, hOr⟩ := hPullPairs P hP
      refine ⟨P₀, hP₀, ?_⟩
      rcases hOr with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact Or.inl ⟨hΘ1.trans e1, hΘ2.trans e2⟩
      · exact Or.inr ⟨hΘ1.trans e1, hΘ2.trans e2⟩

  have hDisj_norm : List.Pairwise Disjoint (arcPairs_norm.flatMap curvePair) := by
    have hpm : List.Pairwise Disjoint ((arcPairs_norm.flatMap curvePair).map (fun S => Ψ_y '' S)) := by
      rwa [hMapCurves]
    refine (List.pairwise_map.mp hpm).imp ?_
    intro S₁ S₂ hDisjImg
    rw [Set.disjoint_left] at hDisjImg ⊢
    intro p hp₁ hp₂
    exact hDisjImg (Set.mem_image_of_mem Ψ_y hp₁) (Set.mem_image_of_mem Ψ_y hp₂)

  have hUnion_norm :
      (⋃ S ∈ arcPairs_norm.flatMap curvePair, Θ '' S) =
        (⋃ S ∈ arcPairs.flatMap curvePair, S) := by
    rw [← hUnion₁, ← hMapCurves]
    ext q
    simp only [Set.mem_iUnion, List.mem_map, exists_prop]
    constructor
    · rintro ⟨S, hS, hq⟩
      rw [hΘ_img_eq (hSubSq_norm S hS)] at hq
      exact ⟨Ψ_y '' S, ⟨S, hS, rfl⟩, hq⟩
    · rintro ⟨_, ⟨S, hS, rfl⟩, hq⟩
      rw [← hΘ_img_eq (hSubSq_norm S hS)] at hq
      exact ⟨S, hS, hq⟩

  
  obtain ⟨hΘ_cont, hΘinv_cont, hΘ_maps, hΘinv_maps, hΘ_left, hΘ_right, hΘ_rim,
    ⟨domTris, ⟨hDet, hDisj2D, hCov2D⟩, hAffΘ⟩, _, ⟨θ, hCont_θ, hPer_θ, hEq_θ⟩⟩ := hPL_Θ

  let Θ₃ : R3 → R3 := fun x => mkCubePt (Θ (x 0, x 1)) (x 2)
  let Θ₃_inv : R3 → R3 := fun y => mkCubePt (Θ_inv (y 0, y 1)) (y 2)
  let F_norm : R3 → (Fin V.n → ℝ) := fun x => F (Θ₃ x)

  have hPairY : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      F_norm (mkCubePt (-1 / 2, y) 0) = F_norm (mkCubePt (1 / 2, σ_ori * y) 0) := by
    intro y hy
    simpa only [F_norm, Θ₃, hMkXY, hMkZ] using hPair_Θ y hy

  have hMaps_xy : Set.MapsTo (fun x : R3 => (x 0, x 1)) (closedCube3 1) (closedSquare2 1) :=
    fun x hx => ⟨hx 0, hx 1⟩
  have hCont_Θ₃ : ContinuousOn Θ₃ (closedCube3 1) :=
    hCont_mkpz.comp_continuousOn
      ((hΘ_cont.comp hCont_xy.continuousOn hMaps_xy).prodMk (hCont_coord 2).continuousOn)
  have hMaps_Θ₃ : Set.MapsTo Θ₃ (closedCube3 1) (closedCube3 1) :=
    fun x hx => hSq_mks (Θ (x 0, x 1)) (hΘ_maps (hMaps_xy hx)) (x 2) (hx 2)
  have hLeft_Θ₃ : ∀ x ∈ closedCube3 1, Θ₃_inv (Θ₃ x) = x := by
    intro x hx
    dsimp only [Θ₃, Θ₃_inv]
    rw [hMkXY, hMkZ, hΘ_left (x 0, x 1) (hMaps_xy hx)]
    ext k; fin_cases k <;> rfl
  have hRim_Θ₃ : ∀ x ∈ closedCube3 1,
      max (|(Θ₃ x) 0|) (|(Θ₃ x) 1|) = 1 ↔ max (|x 0|) (|x 1|) = 1 :=
    fun x hx => hΘ_rim (x 0, x 1) (hMaps_xy hx)

  have hCont_Fnorm : ContinuousOn F_norm (closedCube3 1) :=
    hF_cont.comp hCont_Θ₃ hMaps_Θ₃
  have hMaps_Fnorm : Set.MapsTo F_norm (closedCube3 1) V.carrier :=
    hF_maps.comp hMaps_Θ₃
  have hBdry_Fnorm : ∀ x ∈ closedCube3 1,
      F_norm x ∈ V.bdryCarrier ↔ max (|x 0|) (|x 1|) = 1 :=
    fun x hx => (hF_bdry (Θ₃ x) (hMaps_Θ₃ hx)).trans (hRim_Θ₃ x hx)
  have hRim_Fnorm : ∀ x ∈ closedCube3 1, max (|x 0|) (|x 1|) = 1 →
      F_norm x ∉ V.newBdryCarrier ∧ V.geomMap (F_norm x) ∈ O_B :=
    fun x hx hmax => hF_rim (Θ₃ x) (hMaps_Θ₃ hx) ((hRim_Θ₃ x hx).mpr hmax)

  
  have hPrismSpec : ∀ T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
      (∀ x : R3, x ∈ polyCellSet (ocTriPrismCell3 1 T) ↔
        (x 0, x 1) ∈ triHull2D T ∧ |x 2| ≤ 1) ∧
      (interior (polyCellSet (ocTriPrismCell3 1 T))).Nonempty ∧
      (∀ x : R3, x ∈ interior (polyCellSet (ocTriPrismCell3 1 T)) →
        (x 0, x 1) ∈ interior (triHull2D T)) := by
    have hInnerMk : ∀ (v : ℝ × ℝ) (z₀ : ℝ) (x : R3),
        inner ℝ (mkCubePt v z₀) x = v.1 * x 0 + v.2 * x 1 + z₀ * x 2 := by
      intro v z₀ x
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp only [mkCubePt, BraidClosure.mkR3, RCLike.inner_apply, conj_trivial]
      norm_num
      ring
    rintro ⟨A, B, C⟩ hDT
    dsimp only at hDT
    let D : ℝ := det2D (B - A) (C - A)
    have hD_pos : 0 < D := hDT
    have hD_ne : D ≠ 0 := ne_of_gt hD_pos
    let nAB : ℝ × ℝ := ((B - A).2, -(B - A).1)
    let nBC : ℝ × ℝ := ((C - B).2, -(C - B).1)
    let nCA : ℝ × ℝ := ((A - C).2, -(A - C).1)
    let β₁ : ℝ × ℝ → ℝ := fun q => det2D (q - A) (C - A) / D
    let β₂ : ℝ × ℝ → ℝ := fun q => det2D (B - A) (q - A) / D
    let β₀ : ℝ × ℝ → ℝ := fun q => 1 - β₁ q - β₂ q
    have hIdAB : ∀ q : ℝ × ℝ, dot2D nAB q - dot2D nAB A = -D * β₂ q := by
      intro q
      dsimp only [β₂]
      rw [neg_mul, mul_div_cancel₀ _ hD_ne]
      dsimp only [nAB, dot2D, det2D]
      simp only [Prod.fst_sub, Prod.snd_sub]
      ring
    have hIdBC : ∀ q : ℝ × ℝ, dot2D nBC q - dot2D nBC B = -D * β₀ q := by
      intro q
      dsimp only [β₀, β₁, β₂]
      field_simp [hD_ne]
      dsimp only [nBC, D, dot2D, det2D]
      simp only [Prod.fst_sub, Prod.snd_sub]
      ring
    have hIdCA : ∀ q : ℝ × ℝ, dot2D nCA q - dot2D nCA C = -D * β₁ q := by
      intro q
      dsimp only [β₁]
      rw [neg_mul, mul_div_cancel₀ _ hD_ne]
      dsimp only [nCA, dot2D, det2D]
      simp only [Prod.fst_sub, Prod.snd_sub]
      ring
    have hBaryEq : ∀ q : ℝ × ℝ, q = β₀ q • A + β₁ q • B + β₂ q • C := by
      intro q
      ext <;> {
        dsimp only [β₀, β₁, β₂, Prod.smul_fst, Prod.smul_snd,
          Prod.fst_add, Prod.snd_add, smul_eq_mul]
        field_simp [hD_ne]
        dsimp only [D, det2D]
        simp only [Prod.fst_sub, Prod.snd_sub]
        ring
      }
    have hTriHullEq : triHull2D (A, B, C) =
        {q : ℝ × ℝ | dot2D nAB q ≤ dot2D nAB A ∧
          dot2D nBC q ≤ dot2D nBC B ∧ dot2D nCA q ≤ dot2D nCA C} := by
      apply Set.Subset.antisymm
      · refine convexHull_min ?_ ?_
        · intro q hq
          have hD' : 0 < (B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1) := hD_pos
          rcases hq with hqA | hqB | hqC
          · rw [hqA]
            refine ⟨le_rfl, ?_, ?_⟩
            · dsimp only [nBC, dot2D, Prod.fst_sub, Prod.snd_sub]; nlinarith
            · dsimp only [nCA, dot2D, Prod.fst_sub, Prod.snd_sub]; nlinarith
          · rw [hqB]
            refine ⟨?_, le_rfl, ?_⟩
            · dsimp only [nAB, dot2D, Prod.fst_sub, Prod.snd_sub]; nlinarith
            · dsimp only [nCA, dot2D, Prod.fst_sub, Prod.snd_sub]; nlinarith
          · rw [hqC]
            refine ⟨?_, ?_, le_rfl⟩
            · dsimp only [nAB, dot2D, Prod.fst_sub, Prod.snd_sub]; nlinarith
            · dsimp only [nBC, dot2D, Prod.fst_sub, Prod.snd_sub]; nlinarith
        · intro q₁ hq₁ q₂ hq₂ a b ha hb hab
          have hLin : ∀ (n : ℝ × ℝ) (c : ℝ),
              dot2D n q₁ ≤ c → dot2D n q₂ ≤ c → dot2D n (a • q₁ + b • q₂) ≤ c := by
            intro n c h1 h2
            have hexp : dot2D n (a • q₁ + b • q₂) = a * dot2D n q₁ + b * dot2D n q₂ := by
              dsimp only [dot2D, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
              ring
            rw [hexp]
            calc a * dot2D n q₁ + b * dot2D n q₂
                ≤ a * c + b * c :=
                  add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
              _ = (a + b) * c := by ring
              _ = c := by rw [hab, one_mul]
          exact ⟨hLin nAB _ hq₁.1 hq₂.1, hLin nBC _ hq₁.2.1 hq₂.2.1, hLin nCA _ hq₁.2.2 hq₂.2.2⟩
      · rintro q ⟨h1, h2, h3⟩
        have hb2 : 0 ≤ β₂ q := by have := hIdAB q; nlinarith
        have hb0 : 0 ≤ β₀ q := by have := hIdBC q; nlinarith
        have hb1 : 0 ≤ β₁ q := by have := hIdCA q; nlinarith
        have hA_mem : A ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (Or.inl rfl)
        have hB_mem : B ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (Or.inr (Or.inl rfl))
        have hC_mem : C ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (Or.inr (Or.inr rfl))
        rw [hBaryEq q]
        rcases eq_or_lt_of_le (add_nonneg hb1 hb2) with h12_zero | h12_pos
        · have hb1_z : β₁ q = 0 := by linarith
          have hb2_z : β₂ q = 0 := by linarith
          have hb0_o : β₀ q = 1 := by dsimp only [β₀]; linarith
          rw [hb1_z, hb2_z, hb0_o, one_smul, zero_smul, zero_smul, add_zero, add_zero]
          exact hA_mem
        · let s := β₁ q + β₂ q
          have hs_pos : 0 < s := h12_pos
          let qBC : ℝ × ℝ := (β₁ q / s) • B + (β₂ q / s) • C
          have hqBC : qBC ∈ triHull2D (A, B, C) :=
            (convex_convexHull ℝ _) hB_mem hC_mem
              (div_nonneg hb1 (le_of_lt hs_pos)) (div_nonneg hb2 (le_of_lt hs_pos))
              (by dsimp only [s]; field_simp [ne_of_gt hs_pos])
          have hcomb : β₀ q • A + β₁ q • B + β₂ q • C = β₀ q • A + s • qBC := by
            dsimp only [qBC]
            rw [smul_add, smul_smul, smul_smul,
                mul_div_cancel₀ _ (ne_of_gt hs_pos), mul_div_cancel₀ _ (ne_of_gt hs_pos), add_assoc]
          rw [hcomb]
          exact (convex_convexHull ℝ _) hA_mem hqBC hb0 (le_of_lt hs_pos)
            (by dsimp only [β₀, s]; ring)
    have hPrismEq : ∀ x : R3, x ∈ polyCellSet (ocTriPrismCell3 1 (A, B, C)) ↔
        (x 0, x 1) ∈ triHull2D (A, B, C) ∧ |x 2| ≤ 1 := by
      intro x
      rw [hTriHullEq]
      simp only [polyCellSet, ocTriPrismCell3, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil,
        or_false, forall_eq_or_imp, forall_eq]
      rw [hInnerMk nAB 0 x, hInnerMk nBC 0 x, hInnerMk nCA 0 x,
          hInnerMk (0, 0) 1 x, hInnerMk (0, 0) (-1) x]
      change (nAB.1 * x 0 + nAB.2 * x 1 + 0 * x 2 ≤ dot2D nAB A ∧
              nBC.1 * x 0 + nBC.2 * x 1 + 0 * x 2 ≤ dot2D nBC B ∧
              nCA.1 * x 0 + nCA.2 * x 1 + 0 * x 2 ≤ dot2D nCA C ∧
              0 * x 0 + 0 * x 1 + 1 * x 2 ≤ 1 ∧
              0 * x 0 + 0 * x 1 + -1 * x 2 ≤ 1) ↔
             (dot2D nAB (x 0, x 1) ≤ dot2D nAB A ∧
              dot2D nBC (x 0, x 1) ≤ dot2D nBC B ∧
              dot2D nCA (x 0, x 1) ≤ dot2D nCA C) ∧ |x 2| ≤ 1
      simp only [dot2D, zero_mul, add_zero, zero_add, one_mul, neg_one_mul, abs_le]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5⟩
        exact ⟨⟨h1, h2, h3⟩, ⟨by linarith, h4⟩⟩
      · rintro ⟨⟨h1, h2, h3⟩, ⟨h5, h4⟩⟩
        exact ⟨h1, h2, h3, h4, by linarith⟩
    refine ⟨hPrismEq, ?_, ?_⟩
    · let q_c : ℝ × ℝ := (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
      let x_c : R3 := mkCubePt q_c 0
      let O_T : Set R3 := {x : R3 | ∀ p ∈ ocTriPrismCell3 1 (A, B, C), inner ℝ p.1 x < p.2}
      have hOpen_OT : IsOpen O_T := by
        have hEq : O_T = ⋂ p ∈ ocTriPrismCell3 1 (A, B, C), {x : R3 | inner ℝ p.1 x < p.2} := by
          ext x; simp [O_T]
        rw [hEq]
        exact Set.Finite.isOpen_biInter (List.finite_toSet _)
          (fun p _ => isOpen_lt (continuous_const.inner continuous_id) continuous_const)
      have hSub_OT : O_T ⊆ polyCellSet (ocTriPrismCell3 1 (A, B, C)) :=
        fun x hx p hp => le_of_lt (hx p hp)
      refine ⟨x_c, interior_maximal hSub_OT hOpen_OT ?_⟩
      simp only [O_T, ocTriPrismCell3, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil,
        or_false, forall_eq_or_imp, forall_eq]
      rw [hInnerMk nAB 0 x_c, hInnerMk nBC 0 x_c, hInnerMk nCA 0 x_c,
          hInnerMk (0, 0) 1 x_c, hInnerMk (0, 0) (-1) x_c]
      have hx2 : x_c 2 = 0 := rfl
      rw [hx2]
      have hD' : 0 < (B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1) := hD_pos
      refine ⟨?_, ?_, ?_, by norm_num, by norm_num⟩
      · change nAB.1 * q_c.1 + nAB.2 * q_c.2 + 0 * 0 < dot2D nAB A
        dsimp only [nAB, q_c, dot2D, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
          Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
        nlinarith
      · change nBC.1 * q_c.1 + nBC.2 * q_c.2 + 0 * 0 < dot2D nBC B
        dsimp only [nBC, q_c, dot2D, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
          Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
        nlinarith
      · change nCA.1 * q_c.1 + nCA.2 * q_c.2 + 0 * 0 < dot2D nCA C
        dsimp only [nCA, q_c, dot2D, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
          Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
        nlinarith
    · intro x hx
      obtain ⟨ε, hε, hBall'⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
      have hBall : Metric.ball x ε ⊆ polyCellSet (ocTriPrismCell3 1 (A, B, C)) :=
        hBall'.trans interior_subset
      refine interior_maximal ?_ Metric.isOpen_ball (Metric.mem_ball_self (half_pos hε))
      intro q hq
      rw [Metric.mem_ball, Prod.dist_eq] at hq
      have hq1 : |q.1 - x 0| < ε / 2 := lt_of_le_of_lt (le_max_left _ _) hq
      have hq2 : |q.2 - x 1| < ε / 2 := lt_of_le_of_lt (le_max_right _ _) hq
      let y : R3 := mkCubePt q (x 2)
      have hy_ball : y ∈ Metric.ball x ε := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsq : ‖y - x‖ ^ 2 = ∑ i : Fin 3, ‖(y - x).ofLp i‖ ^ 2 :=
          PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) (y - x)
        rw [Fin.sum_univ_three] at hsq
        have h0 : ‖(y - x).ofLp 0‖ ^ 2 = |q.1 - x 0| ^ 2 := by
          simp [y, mkCubePt, BraidClosure.mkR3, Real.norm_eq_abs]
        have h1 : ‖(y - x).ofLp 1‖ ^ 2 = |q.2 - x 1| ^ 2 := by
          simp [y, mkCubePt, BraidClosure.mkR3, Real.norm_eq_abs]
        have h2 : ‖(y - x).ofLp 2‖ ^ 2 = 0 := by
          simp [y, mkCubePt, BraidClosure.mkR3]
        rw [h0, h1, h2] at hsq
        have hs1 : |q.1 - x 0| ^ 2 < (ε / 2) ^ 2 := by nlinarith [abs_nonneg (q.1 - x 0)]
        have hs2 : |q.2 - x 1| ^ 2 < (ε / 2) ^ 2 := by nlinarith [abs_nonneg (q.2 - x 1)]
        have hnorm_sq_lt : ‖y - x‖ ^ 2 < ε ^ 2 := by nlinarith
        nlinarith [norm_nonneg (y - x)]
      have hy_prism := (hPrismEq y).mp (hBall hy_ball)
      have hy_tri := hy_prism.1
      have hy01 : (y 0, y 1) = q := Prod.ext rfl rfl
      rwa [hy01] at hy_tri

  let cells_hole : List PolyCell3 := domTris.map (ocTriPrismCell3 1)
  have hPart_hole : IsPolyCellPartition (closedCube3 1) cells_hole := by
    refine ⟨?_, ?_, ?_⟩
    · intro H hH
      rcases List.mem_map.mp hH with ⟨T, hT, rfl⟩
      exact (hPrismSpec T (hDet T hT)).2.1
    · intro i j hij
      have hi : i.val < domTris.length := by simpa only [cells_hole, List.length_map] using i.isLt
      have hj : j.val < domTris.length := by simpa only [cells_hole, List.length_map] using j.isLt
      change Disjoint (interior (polyCellSet ((domTris.map (ocTriPrismCell3 1))[i.val]'i.isLt)))
        (interior (polyCellSet ((domTris.map (ocTriPrismCell3 1))[j.val]'j.isLt)))
      rw [List.getElem_map, List.getElem_map]
      rw [Set.disjoint_left]
      intro z hz₁ hz₂
      have hzt₁ := (hPrismSpec (domTris[i.val]'hi) (hDet _ (List.getElem_mem _))).2.2 z hz₁
      have hzt₂ := (hPrismSpec (domTris[j.val]'hj) (hDet _ (List.getElem_mem _))).2.2 z hz₂
      have hij' : (⟨i.val, hi⟩ : Fin domTris.length) ≠ ⟨j.val, hj⟩ :=
        fun h => hij (Fin.ext (Fin.mk.inj h))
      exact Set.disjoint_left.mp (hDisj2D ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij') hzt₁ hzt₂
    · ext x
      simp only [cells_hole, Set.mem_ofPred_eq, List.mem_map]
      constructor
      · intro hx
        have hx_sq : (x 0, x 1) ∈ closedSquare2 1 := ⟨hx 0, hx 1⟩
        rw [hCov2D] at hx_sq
        rcases hx_sq with ⟨T, hT, hx_tri⟩
        exact ⟨ocTriPrismCell3 1 T, ⟨T, hT, rfl⟩,
          ((hPrismSpec T (hDet T hT)).1 x).mpr ⟨hx_tri, hx 2⟩⟩
      · rintro ⟨_, ⟨T, hT, rfl⟩, hx_cell⟩
        obtain ⟨hx_tri, hx2⟩ := ((hPrismSpec T (hDet T hT)).1 x).mp hx_cell
        have hx_sq : (x 0, x 1) ∈ closedSquare2 1 := by
          rw [hCov2D]
          exact ⟨T, hT, hx_tri⟩
        intro k
        fin_cases k
        · exact hx_sq.1
        · exact hx_sq.2
        · exact hx2

  have hPA_Θ₃ : IsPiecewiseAffineMapOn (closedCube3 1) Θ₃ := by
    refine ⟨hCont_Θ₃, cells_hole, hPart_hole, ?_⟩
    intro H hH
    rcases List.mem_map.mp hH with ⟨T, hT, rfl⟩
    obtain ⟨A_T, hEq_AT⟩ := hAffΘ T hT
    let L_T : R3 →ₗ[ℝ] R3 := {
      toFun := fun u => mkCubePt (A_T.linear (u 0, u 1)) (u 2)
      map_add' := fun u v => by
        have hxy : ((u + v) 0, (u + v) 1) = (u 0, u 1) + (v 0, v 1) := Prod.ext rfl rfl
        rw [hxy, map_add]
        ext k; fin_cases k <;> simp [mkCubePt, BraidClosure.mkR3]
      map_smul' := fun r u => by
        have hxy : ((r • u) 0, (r • u) 1) = r • (u 0, u 1) := Prod.ext rfl rfl
        rw [hxy, map_smul]
        ext k; fin_cases k <;> simp [mkCubePt, BraidClosure.mkR3]
    }
    let M_T : R3 →ᵃ[ℝ] R3 := L_T.toAffineMap + AffineMap.const ℝ R3 (mkCubePt (A_T 0) 0)
    refine ⟨M_T, fun x hx => ?_⟩
    have hx_tri : (x 0, x 1) ∈ triHull2D T :=
      (((hPrismSpec T (hDet T hT)).1 x).mp hx).1
    have hAp : A_T (x 0, x 1) = A_T.linear (x 0, x 1) + A_T 0 := by
      simpa only [vadd_eq_add, add_zero] using A_T.map_vadd (0 : ℝ × ℝ) (x 0, x 1)
    have hMT : M_T x = mkCubePt (A_T (x 0, x 1)) (x 2) := by
      change L_T x + mkCubePt (A_T 0) 0 = mkCubePt (A_T (x 0, x 1)) (x 2)
      rw [hAp]
      ext k; fin_cases k <;> simp [L_T, mkCubePt, BraidClosure.mkR3]
    change mkCubePt (Θ (x 0, x 1)) (x 2) = M_T x
    rw [hMT, hEq_AT hx_tri]

  have hPart_empty : IsPolyCellPartition (∅ : Set R3) ([] : List PolyCell3) := by
    refine ⟨fun _ h => False.elim (List.not_mem_nil h), fun i => Fin.elim0 i, ?_⟩
    ext x; simp

  have hClause3 : ∃ cells_norm : List PolyCell3,
      IsPolyCellPartition (closedCube3 1) cells_norm ∧
      ∀ H ∈ cells_norm,
        (∃ A : R3 →ᵃ[ℝ] (Fin V.n → ℝ), Set.EqOn F_norm A (polyCellSet H)) ∧
        (∃ t ∈ V.tets, F_norm '' (polyCellSet H) ⊆ simplexCarrier V.n (tetFinset t)) :=
    bicollar_cap_and_rescale_cell_partition V F F_norm (1 / 2) (closedCube3 1) ∅
      cells_F cells_hole [] Θ₃
      ⟨by norm_num, by norm_num⟩
      hCont_Fnorm hPart_F hAff_F
      (Set.union_empty (closedCube3 1))
      (by rw [Set.disjoint_left]; intro _ _ h; exact interior_subset h)
      hPart_hole hPart_empty hPA_Θ₃ hMaps_Θ₃
      (fun _ _ => rfl)
      (fun _ h => False.elim h)

  
  have hClause6 : ¬ IsNullhomotopicLoopIn Y (bicollarRimLoop V F_norm) := by
    intro hNull'
    obtain ⟨hCont_γF, hMaps_γF⟩ := hBdryMapProps F hF_cont hF_bdry hF_rim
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

    let I : Set ℝ := Set.Icc (0 : ℝ) 1
    let Sq : Set (ℝ × ℝ) := I ×ˢ I
    have h0I : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
    let φ : ℝ → R3 := fun x => V.geomMap (F (mkCubePt (sqPerimParam 1 x) 0))
    have hφ_cont : Continuous φ := hCont_γF.comp_continuous hSqCont hSqMem
    have hφ_mem : ∀ x : ℝ, φ x ∈ Y := fun x => hMaps_γF (hSqMem x)
    have hφ_per : ∀ x : ℝ, φ (x + 8) = φ x :=
      fun x => congrArg (fun p => V.geomMap (F (mkCubePt p 0))) (hSqPer x)

    let concatH : (ℝ × ℝ → R3) → (ℝ × ℝ → R3) → ℝ × ℝ → R3 :=
      fun A B p => if p.1 ≤ 1 / 2 then A (2 * p.1, p.2) else B (2 * p.1 - 1, p.2)
    have hConcatCont : ∀ {A B : ℝ × ℝ → R3},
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
        dsimp only [concatH]
        constructor <;> norm_num

    obtain ⟨H₁, hCont₁, hMaps₁, hEnd₁, hPer₁⟩ := hNull'
    let H₀ : ℝ × ℝ → R3 := fun p => φ (8 * ((1 - p.1) * p.2 + p.1 * θ p.2))
    have hCont₀ : ContinuousOn H₀ Sq := by
      have hθ_snd : ContinuousOn (fun p : ℝ × ℝ => θ p.2) Sq :=
        hCont_θ.comp continuous_snd.continuousOn (fun _ hp => hp.2)
      have hArg : ContinuousOn (fun p : ℝ × ℝ => 8 * ((1 - p.1) * p.2 + p.1 * θ p.2)) Sq :=
        continuous_const.continuousOn.mul
          (((continuous_const.sub continuous_fst).mul continuous_snd).continuousOn.add
            (continuous_fst.continuousOn.mul hθ_snd))
      exact hφ_cont.comp_continuousOn hArg
    have hEnd₀ : ∀ t ∈ I, H₀ (0, t) = bicollarRimLoop V F t ∧
        H₀ (1, t) = bicollarRimLoop V F_norm t := by
      intro t ht
      refine ⟨?_, ?_⟩
      · change φ (8 * ((1 - 0) * t + 0 * θ t)) =
          V.geomMap (F (mkCubePt (sqPerimParam 1 (8 * t)) 0))
        dsimp only [φ]
        congr 3; ring
      · have h1 : H₀ (1, t) = φ (8 * θ t) := by
          dsimp only [H₀]; congr 1; ring
        have h2 : φ (8 * θ t) = bicollarRimLoop V F_norm t := by
          change V.geomMap (F (mkCubePt (sqPerimParam 1 (8 * θ t)) 0)) =
            V.geomMap (F (Θ₃ (mkCubePt (sqPerimParam 1 (8 * t)) 0)))
          dsimp only [Θ₃]
          rw [hMkXY, hMkZ, hEq_θ t ht]
        exact h1.trans h2
    have hPer₀ : ∀ s ∈ I, H₀ (s, 0) = H₀ (s, 1) := by
      intro s _
      dsimp only [H₀]
      rw [hPer_θ,
          show 8 * ((1 - s) * 1 + s * (θ 0 + 1)) = 8 * ((1 - s) * 0 + s * θ 0) + 8 by ring,
          hφ_per]

    let H₂ : ℝ × ℝ → R3 := fun p => H₀ (1 - p.1, 0)
    have hCont₂ : ContinuousOn H₂ Sq :=
      hCont₀.comp (((continuous_const.sub continuous_fst).prodMk continuous_const).continuousOn)
        (fun p hp => ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, h0I⟩)
    have hMatch₁₂ : ∀ t ∈ I, H₁ (1, t) = H₂ (0, t) := by
      intro t ht
      dsimp only [H₂]
      rw [sub_zero, (hEnd₁ t ht).2, (hEnd₀ 0 h0I).2]
    obtain ⟨hCont₁₂, hMaps₁₂_aux, hEnd₁₂⟩ := hConcatCont hCont₁ hCont₂ hMatch₁₂
    have hMatch₀_₁₂ : ∀ t ∈ I, H₀ (1, t) = concatH H₁ H₂ (0, t) := by
      intro t ht
      rw [(hEnd₁₂ t).1, (hEnd₁ t ht).1, (hEnd₀ t ht).2]
    obtain ⟨hContTot, hMapsTot_aux, hEndTot⟩ := hConcatCont hCont₀ hCont₁₂ hMatch₀_₁₂
    refine hF_ess ⟨concatH H₀ (concatH H₁ H₂), hContTot, ?_, ?_, ?_⟩
    · intro s hs t ht
      refine hMapsTot_aux s hs t ht (fun _ _ => hφ_mem _) (fun u hu => ?_)
      exact hMaps₁₂_aux u hu t ht (fun w hw => hMaps₁ w hw t ht) (fun _ _ => hφ_mem _)
    · intro t ht
      refine ⟨(hEndTot t).1.trans (hEnd₀ t ht).1, ?_⟩
      rw [(hEndTot t).2, (hEnd₁₂ t).2]
      dsimp only [H₂]
      rw [sub_self, (hEnd₀ 0 h0I).1]
      rfl
    · intro s hs
      dsimp only [concatH]
      split_ifs with hle hle2
      · exact hPer₀ (2 * s) ⟨by linarith [hs.1], by linarith [hle]⟩
      · exact hPer₁ (2 * (2 * s - 1)) ⟨by linarith [hle], by linarith [hle2]⟩
      · rfl

  
  have hClosedCube1 : IsClosed (closedCube3 1) := by
    have hEq : closedCube3 1 = ⋂ i : Fin 3, {x : R3 | |x i| ≤ 1} := by
      ext x; simp [closedCube3]
    rw [hEq]
    exact isClosed_iInter fun i => isClosed_le (hCont_coord i).abs continuous_const
  have hCompactCube1 : IsCompact (closedCube3 1) := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) 2) hClosedCube1 ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ∀ i : Fin 3, |x i| ^ 2 ≤ 1 := by
      intro i
      nlinarith [hx i, abs_nonneg (x i)]
    have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x.ofLp i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) x
    rw [Fin.sum_univ_three] at hnorm_sq
    have h0' : ‖x.ofLp 0‖ ^ 2 = |x 0| ^ 2 := by simp [Real.norm_eq_abs]
    have h1' : ‖x.ofLp 1‖ ^ 2 = |x 1| ^ 2 := by simp [Real.norm_eq_abs]
    have h2' : ‖x.ofLp 2‖ ^ 2 = |x 2| ^ 2 := by simp [Real.norm_eq_abs]
    nlinarith [hsq 0, hsq 1, hsq 2, norm_nonneg x]

  obtain ⟨r'_0, hr'_0_pos, hUC_Θ₃⟩ :=
    Metric.uniformContinuousOn_iff.mp
      (hCompactCube1.uniformContinuousOn_of_continuous hCont_Θ₃) r_loc hr_loc
  have hLocInj0_norm : ∀ x₁ ∈ closedCube3 1, ∀ x₂ ∈ closedCube3 1,
      ‖x₁ - x₂‖ < r'_0 → F_norm x₁ = F_norm x₂ → x₁ = x₂ := by
    intro x₁ hx₁ x₂ hx₂ hdist hEq
    have hdist_Θ : ‖Θ₃ x₁ - Θ₃ x₂‖ < r_loc := by
      rw [← dist_eq_norm]
      exact hUC_Θ₃ x₁ hx₁ x₂ hx₂ (by rwa [dist_eq_norm])
    have hΘ_eq : Θ₃ x₁ = Θ₃ x₂ :=
      hF_locInj (Θ₃ x₁) (hMaps_Θ₃ hx₁) (Θ₃ x₂) (hMaps_Θ₃ hx₂) hdist_Θ hEq
    calc x₁ = Θ₃_inv (Θ₃ x₁) := (hLeft_Θ₃ x₁ hx₁).symm
      _ = Θ₃_inv (Θ₃ x₂) := by rw [hΘ_eq]
      _ = x₂ := hLeft_Θ₃ x₂ hx₂

  have hBic_norm : IsLocallyInjCombBicollar V F_norm r'_0 :=
    ⟨hr'_0_pos, hCont_Fnorm, hMaps_Fnorm, hClause3, hBdry_Fnorm, hLocInj0_norm⟩
  have hSurj_norm := comb_bicollar_star_local_surjectivity M V F_norm r'_0 hValid hBic_norm

  let r'_loc : ℝ := r'_0 / 2
  have hr'_loc_pos : 0 < r'_loc := half_pos hr'_0_pos
  have hClause7 : ∃ r_l : ℝ, 0 < r_l ∧
      (∀ x₁ ∈ closedCube3 1, ∀ x₂ ∈ closedCube3 1, ‖x₁ - x₂‖ < r_l → F_norm x₁ = F_norm x₂ → x₁ = x₂) ∧
      (∀ p ∈ diskSingSet F_norm, ∀ q ∈ closedSquare2 1, q ≠ p →
        F_norm (mkCubePt p 0) = F_norm (mkCubePt q 0) →
        2 * r_l ≤ ‖mkCubePt p 0 - mkCubePt q 0‖ ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ q' ∈ closedSquare2 1, ∀ s : ℝ,
          |s| ≤ 1 → ‖mkCubePt q' s - mkCubePt q 0‖ < δ →
          ∃ x₁ ∈ closedCube3 1, ‖x₁ - mkCubePt p 0‖ < r_l ∧ F_norm (mkCubePt q' s) = F_norm x₁) := by
    refine ⟨r'_loc, hr'_loc_pos,
      fun x₁ hx₁ x₂ hx₂ hlt hEq =>
        hLocInj0_norm x₁ hx₁ x₂ hx₂ (lt_trans hlt (by dsimp [r'_loc]; linarith)) hEq, ?_⟩
    intro p hp_sing q hq_sq hqp hFeq
    have hp_cube : mkCubePt p 0 ∈ closedCube3 1 := hSq_mk0 p hp_sing.1
    have hq_cube : mkCubePt q 0 ∈ closedCube3 1 := hSq_mk0 q hq_sq
    refine ⟨?_, ?_⟩
    · by_contra hlt_sep
      have hlt0 : ‖mkCubePt p 0 - mkCubePt q 0‖ < r'_0 := by
        dsimp only [r'_loc] at hlt_sep
        linarith
      have hmk_eq : mkCubePt p 0 = mkCubePt q 0 :=
        hLocInj0_norm (mkCubePt p 0) hp_cube (mkCubePt q 0) hq_cube hlt0 hFeq
      have hpq : p = q := by rw [← hMkXY p 0, ← hMkXY q 0, hmk_eq]
      exact hqp hpq.symm
    · have hp_z : |(mkCubePt p 0) 2| < 1 := by
        rw [hMkZ]; norm_num
      obtain ⟨η_open, hη_open, hSurj_p⟩ :=
        hSurj_norm (mkCubePt p 0) hp_cube hp_z r'_loc hr'_loc_pos (by dsimp [r'_loc]; linarith)
      obtain ⟨δ, hδ_pos, hCont_q⟩ :=
        Metric.continuousOn_iff.mp hCont_Fnorm (mkCubePt q 0) hq_cube η_open hη_open
      refine ⟨δ, hδ_pos, ?_⟩
      intro q' hq' s hs hdist_q'
      have hq'_cube : mkCubePt q' s ∈ closedCube3 1 := hSq_mks q' hq' s hs
      have hdist_F : ‖F_norm (mkCubePt q' s) - F_norm (mkCubePt p 0)‖ < η_open := by
        rw [hFeq, ← dist_eq_norm]
        exact hCont_q (mkCubePt q' s) hq'_cube (by rwa [dist_eq_norm])
      obtain ⟨x₁, hx₁_cube, hx₁_lt, hx₁_eq⟩ :=
        hSurj_p (F_norm (mkCubePt q' s)) (hMaps_Fnorm hq'_cube) hdist_F
      exact ⟨x₁, hx₁_cube, hx₁_lt, hx₁_eq.symm⟩

  
  have hImmNorm : ImmersedDiskBicollar M O_B V F_norm [] arcPairs_norm := by
    refine ⟨hCont_Fnorm, hMaps_Fnorm, hClause3, hBdry_Fnorm, hRim_Fnorm,
      hClause6, hClause7, ?_, ?_⟩
    · intro p₁ hp₁ p₂ hp₂ p₃ hp₃ h12 h13
      have h12' : F (mkCubePt (Θ p₁) 0) = F (mkCubePt (Θ p₂) 0) := by
        simpa only [F_norm, Θ₃, hMkXY, hMkZ] using h12
      have h13' : F (mkCubePt (Θ p₁) 0) = F (mkCubePt (Θ p₃) 0) := by
        simpa only [F_norm, Θ₃, hMkXY, hMkZ] using h13
      rcases hF_triple (Θ p₁) (hΘ_maps hp₁) (Θ p₂) (hΘ_maps hp₂) (Θ p₃) (hΘ_maps hp₃) h12' h13'
        with hEq | hEq | hEq
      · left; rw [← hΘ_left p₁ hp₁, ← hΘ_left p₂ hp₂, hEq]
      · right; left; rw [← hΘ_left p₁ hp₁, ← hΘ_left p₃ hp₃, hEq]
      · right; right; rw [← hΘ_left p₂ hp₂, ← hΘ_left p₃ hp₃, hEq]
    · have hPullPartner : ∀ {S₁ S₂ T₁ T₂ : Set (ℝ × ℝ)},
          Θ '' S₁ = T₁ → Θ '' S₂ = T₂ →
          (∀ u ∈ T₁, ∃ v ∈ T₂, F (mkCubePt u 0) = F (mkCubePt v 0)) →
          ∀ p ∈ S₁, ∃ q ∈ S₂, F_norm (mkCubePt p 0) = F_norm (mkCubePt q 0) := by
        intro S₁ S₂ T₁ T₂ h1 h2 hUV p hp
        have hΘp : Θ p ∈ T₁ := h1 ▸ Set.mem_image_of_mem Θ hp
        obtain ⟨v, hv, hEq⟩ := hUV (Θ p) hΘp
        rw [← h2] at hv
        rcases hv with ⟨q, hq, rfl⟩
        refine ⟨q, hq, ?_⟩
        simpa only [F_norm, Θ₃, hMkXY, hMkZ] using hEq
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro P ⟨⟩
      · intro P' hP'
        obtain ⟨hProp1, hProp2⟩ := hProper_norm P' hP'
        obtain ⟨P₀, hP₀, hOr⟩ := hMapPairs_norm P' hP'
        obtain ⟨_, _, hP₀_12, hP₀_21⟩ := hF_arc P₀ hP₀
        have hP₀_21' : ∀ u ∈ polyArcSet2D P₀.2, ∃ v ∈ polyArcSet2D P₀.1,
            F (mkCubePt u 0) = F (mkCubePt v 0) :=
          fun u hu => let ⟨v, hv, heq⟩ := hP₀_21 u hu; ⟨v, hv, heq.symm⟩
        rcases hOr with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · refine ⟨hProp1, hProp2, hPullPartner h1 h2 hP₀_12, fun q hq => ?_⟩
          obtain ⟨p, hp, heq⟩ := hPullPartner h2 h1 hP₀_21' q hq
          exact ⟨p, hp, heq.symm⟩
        · refine ⟨hProp1, hProp2, hPullPartner h1 h2 hP₀_21', fun q hq => ?_⟩
          obtain ⟨p, hp, heq⟩ := hPullPartner h2 h1 hP₀_12 q hq
          exact ⟨p, hp, heq.symm⟩
      · simpa only [List.flatMap_nil, List.nil_append] using hDisj_norm
      · simp only [List.flatMap_nil, List.nil_append]
        have hSingF_eq : diskSingSet F = ⋃ S ∈ arcPairs_norm.flatMap curvePair, Θ '' S := by
          have h0 := hF_singEq
          simp only [List.flatMap_nil, List.nil_append] at h0
          exact h0.trans hUnion_norm.symm
        ext p
        simp only [Set.mem_iUnion, exists_prop]
        constructor
        · rintro ⟨hp_sq, q, hq_sq, hqp, hEq⟩
          have hΘq_ne : Θ q ≠ Θ p := by
            intro hEqΘ
            apply hqp
            rw [← hΘ_left q hq_sq, ← hΘ_left p hp_sq, hEqΘ]
          have hΘp_sing : Θ p ∈ diskSingSet F := by
            refine ⟨hΘ_maps hp_sq, Θ q, hΘ_maps hq_sq, hΘq_ne, ?_⟩
            simpa only [F_norm, Θ₃, hMkXY, hMkZ] using hEq
          rw [hSingF_eq] at hΘp_sing
          simp only [Set.mem_iUnion, exists_prop] at hΘp_sing
          rcases hΘp_sing with ⟨S, hS, p', hp'S, hΘeq⟩
          have hp'_sq : p' ∈ closedSquare2 1 := hSubSq_norm S hS hp'S
          have hp_eq : p = p' := by
            rw [← hΘ_left p hp_sq, ← hΘ_left p' hp'_sq, hΘeq]
          exact ⟨S, hS, hp_eq ▸ hp'S⟩
        · rintro ⟨S, hS, hpS⟩
          have hp_sq : p ∈ closedSquare2 1 := hSubSq_norm S hS hpS
          have hΘp_sing : Θ p ∈ diskSingSet F := by
            rw [hSingF_eq]
            exact Set.mem_biUnion hS (Set.mem_image_of_mem Θ hpS)
          rcases hΘp_sing with ⟨_, q₀, hq₀_sq, hq₀_ne, hEq₀⟩
          let q : ℝ × ℝ := Θ_inv q₀
          have hq_sq : q ∈ closedSquare2 1 := hΘinv_maps hq₀_sq
          have hΘq : Θ q = q₀ := hΘ_right q₀ hq₀_sq
          have hqp : q ≠ p := by
            intro hEq_qp
            exact hq₀_ne (hΘq.symm.trans (congrArg Θ hEq_qp))
          refine ⟨hp_sq, q, hq_sq, hqp, ?_⟩
          change F (mkCubePt (Θ p) 0) = F (mkCubePt (Θ q) 0)
          rw [hΘq]
          exact hEq₀

  
  obtain ⟨F_L, arcPairs_L, hCandLenL, hGeomL, hImpL⟩ :=
    normalized_one_sided_bicollar_surgery M O_B V F_norm σ_ori
      pairsLeft' pairsMid' pairsStraddle' false
      hOpen hValid hσ_ori hSubL' hSubM' hSubS' hPairY hImmNorm
  obtain ⟨F_R, arcPairs_R, hCandLenR, hGeomR, hImpR⟩ :=
    normalized_one_sided_bicollar_surgery M O_B V F_norm σ_ori
      pairsLeft' pairsMid' pairsStraddle' true
      hOpen hValid hσ_ori hSubL' hSubM' hSubS' hPairY hImmNorm
  simp only [Bool.false_eq_true, ↓reduceIte] at hCandLenL hImpL
  simp only [↓reduceIte] at hCandLenR hImpR
  have hLtL : arcPairs_L.length < arcPairs.length := by omega
  have hLtR : arcPairs_R.length < arcPairs.length := by omega

  by_cases hNullL : IsNullhomotopicLoopIn Y (bicollarRimLoop V F_L)
  · have hNotNullR : ¬ IsNullhomotopicLoopIn Y (bicollarRimLoop V F_R) := by
      intro hNullR
      let γ_bdry : ℝ × ℝ → R3 := fun p => V.geomMap (F_norm (mkCubePt p 0))
      obtain ⟨hCont_γ, hMaps_γ⟩ :=
        hBdryMapProps F_norm hCont_Fnorm hBdry_Fnorm hRim_Fnorm
      have hBot : γ_bdry (-1 / 2, -1) = γ_bdry (1 / 2, -σ_ori) := by
        have h := hPairY (-1) ⟨by norm_num, by norm_num⟩
        rw [show σ_ori * (-1 : ℝ) = -σ_ori by ring] at h
        exact congrArg V.geomMap h
      have hTop : γ_bdry (-1 / 2, 1) = γ_bdry (1 / 2, σ_ori) := by
        have h := hPairY 1 ⟨by norm_num, by norm_num⟩
        rw [show σ_ori * (1 : ℝ) = σ_ori by ring] at h
        exact congrArg V.geomMap h
      have hNullOrig : IsNullhomotopicLoopIn Y (bicollarRimLoop V F_norm) :=
        half_square_rim_essentiality_selection Y γ_bdry σ_ori
          hCont_γ hMaps_γ hσ_ori hBot hTop (hImpL hNullL) (hImpR hNullR)
      exact hClause6 hNullOrig
    exact ⟨F_R, arcPairs_R, hLtR, (hImmIff F_R [] arcPairs_R).mpr ⟨hGeomR, hNotNullR⟩⟩
  · exact ⟨F_L, arcPairs_L, hLtL, (hImmIff F_L [] arcPairs_L).mpr ⟨hGeomL, hNullL⟩⟩


theorem embedded_bicollar_slice_to_proper_disk : ∀ (M O_B : Set R3) (V : CombMan3) (F : R3 → (Fin V.n → ℝ)),
      IsValidCombMan3 M V →
      ImmersedDiskBicollar M O_B V F [] [] →
      ProperEmbeddedDisk M O_B V :=
by
  classical
  intro M O_B V F _hValid hImm
  obtain ⟨hCont_F, hMaps_F, ⟨cells, hPart, hAff_cells⟩, hProp_F, hRim_F, hEss_F,
    _, _, ⟨_, _, _, hSing_eq⟩⟩ := hImm

  
  have hSing_empty : diskSingSet F = ∅ := by
    ext p
    rw [hSing_eq]
    simp
  have hMk0 : ∀ (p : ℝ × ℝ) (z : ℝ), (mkCubePt p z) 0 = p.1 := by
    intro p z
    simp [mkCubePt, BraidClosure.mkR3]
  have hMk1 : ∀ (p : ℝ × ℝ) (z : ℝ), (mkCubePt p z) 1 = p.2 := by
    intro p z
    simp [mkCubePt, BraidClosure.mkR3]
  have hMk2 : ∀ (p : ℝ × ℝ) (z : ℝ), (mkCubePt p z) 2 = z := by
    intro p z
    simp [mkCubePt, BraidClosure.mkR3]
  have hMkInCube : ∀ p ∈ closedSquare2 1, mkCubePt p 0 ∈ closedCube3 1 := by
    intro p hp i
    fin_cases i
    · change |(mkCubePt p 0) 0| ≤ 1; rw [hMk0]; exact hp.1
    · change |(mkCubePt p 0) 1| ≤ 1; rw [hMk1]; exact hp.2
    · change |(mkCubePt p 0) 2| ≤ 1; rw [hMk2]; norm_num
  have hInnerSlice : ∀ (a : R3) (p : ℝ × ℝ),
      inner ℝ a (mkCubePt p 0) = a 0 * p.1 + a 1 * p.2 := by
    intro a p
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    change inner ℝ (a 0) ((mkCubePt p 0) 0) + inner ℝ (a 1) ((mkCubePt p 0) 1) +
      inner ℝ (a 2) ((mkCubePt p 0) 2) = a 0 * p.1 + a 1 * p.2
    rw [hMk0, hMk1, hMk2]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  let L_slice : (ℝ × ℝ) →ₗ[ℝ] R3 := {
    toFun := fun p => mkCubePt p 0
    map_add' := fun p q => by
      ext i
      fin_cases i <;> simp [mkCubePt, BraidClosure.mkR3]
    map_smul' := fun r p => by
      ext i
      fin_cases i <;> simp [mkCubePt, BraidClosure.mkR3]
  }
  have hCont_slice : Continuous (fun p : ℝ × ℝ => mkCubePt p 0) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> dsimp [mkCubePt, BraidClosure.mkR3]
    · exact continuous_fst
    · exact continuous_snd
    · exact continuous_const

  
  let g : ℝ × ℝ → (Fin V.n → ℝ) := fun p => F (mkCubePt p 0)
  have hCont_g : ContinuousOn g (closedSquare2 1) :=
    hCont_F.comp hCont_slice.continuousOn (fun p hp => hMkInCube p hp)
  have hInj_g : Set.InjOn g (closedSquare2 1) := by
    intro p₁ hp₁ p₂ hp₂ hg_eq
    by_contra hp_ne
    have hp₁_sing : p₁ ∈ diskSingSet F := ⟨hp₁, p₂, hp₂, Ne.symm hp_ne, hg_eq⟩
    rw [hSing_empty] at hp₁_sing
    exact hp₁_sing
  have hMaps_g : Set.MapsTo g (closedSquare2 1) V.carrier :=
    fun p hp => hMaps_F (hMkInCube p hp)
  have hProp_g : ∀ p ∈ closedSquare2 1, g p ∈ V.bdryCarrier ↔ max (|p.1|) (|p.2|) = 1 := by
    intro p hp
    have h := hProp_F (mkCubePt p 0) (hMkInCube p hp)
    rwa [hMk0, hMk1] at h
  have hRim_g : ∀ p ∈ closedSquare2 1, max (|p.1|) (|p.2|) = 1 →
      g p ∉ V.newBdryCarrier ∧ V.geomMap (g p) ∈ O_B := by
    intro p hp hmax
    refine hRim_F (mkCubePt p 0) (hMkInCube p hp) ?_
    rwa [hMk0, hMk1]

  
  have hTriBary : ∀ (A B C x : ℝ × ℝ),
      x ∈ triHull2D (A, B, C) ↔
        ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧ α • A + β • B + γ • C = x := by
    intro A B C x
    constructor
    · intro hx
      let S : Set (ℝ × ℝ) := {q | ∃ α β γ : ℝ,
        0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧ α • A + β • B + γ • C = q}
      have hVerts : ({A, B, C} : Set (ℝ × ℝ)) ⊆ S := by
        intro q hq
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with rfl | rfl | rfl
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      have hConvS : Convex ℝ S := by
        rintro q₁ ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hsum₁, rfl⟩
          q₂ ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hsum₂, rfl⟩ u v hu hv huv
        refine ⟨u * α₁ + v * α₂, u * β₁ + v * β₂, u * γ₁ + v * γ₂,
          by positivity, by positivity, by positivity, ?_, ?_⟩
        · calc (u * α₁ + v * α₂) + (u * β₁ + v * β₂) + (u * γ₁ + v * γ₂)
              = u * (α₁ + β₁ + γ₁) + v * (α₂ + β₂ + γ₂) := by ring
            _ = u * 1 + v * 1 := by rw [hsum₁, hsum₂]
            _ = 1 := by linarith
        · ext
          · change (u * α₁ + v * α₂) * A.1 + (u * β₁ + v * β₂) * B.1 + (u * γ₁ + v * γ₂) * C.1 =
              u * (α₁ * A.1 + β₁ * B.1 + γ₁ * C.1) + v * (α₂ * A.1 + β₂ * B.1 + γ₂ * C.1)
            ring
          · change (u * α₁ + v * α₂) * A.2 + (u * β₁ + v * β₂) * B.2 + (u * γ₁ + v * γ₂) * C.2 =
              u * (α₁ * A.2 + β₁ * B.2 + γ₁ * C.2) + v * (α₂ * A.2 + β₂ * B.2 + γ₂ * C.2)
            ring
      exact convexHull_min hVerts hConvS hx
    · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
      have hA : A ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (by simp)
      have hB : B ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (by simp)
      have hC : C ∈ triHull2D (A, B, C) := subset_convexHull ℝ _ (by simp)
      have hConv := convex_convexHull ℝ ({A, B, C} : Set (ℝ × ℝ))
      by_cases hβγ : β + γ = 0
      · have hβ0 : β = 0 := by linarith
        have hγ0 : γ = 0 := by linarith
        have hα1 : α = 1 := by linarith
        subst hβ0 hγ0 hα1
        simpa using hA
      · have hβγ_pos : 0 < β + γ := lt_of_le_of_ne (by linarith) (Ne.symm hβγ)
        let Q : ℝ × ℝ := (β / (β + γ)) • B + (γ / (β + γ)) • C
        have hQ : Q ∈ triHull2D (A, B, C) := by
          refine hConv hB hC (div_nonneg hβ (le_of_lt hβγ_pos))
            (div_nonneg hγ (le_of_lt hβγ_pos)) ?_
          rw [← add_div, div_self hβγ]
        have hComb : α • A + (β + γ) • Q = α • A + β • B + γ • C := by
          ext
          · change α * A.1 + (β + γ) * ((β / (β + γ)) * B.1 + (γ / (β + γ)) * C.1) =
              α * A.1 + β * B.1 + γ * C.1
            field_simp [hβγ]
            ring
          · change α * A.2 + (β + γ) * ((β / (β + γ)) * B.2 + (γ / (β + γ)) * C.2) =
              α * A.2 + β * B.2 + γ * C.2
            field_simp [hβγ]
            ring
        rw [← hComb]
        exact hConv hA hQ hα (le_of_lt hβγ_pos) (by linarith)

  have hHalfConvLe : ∀ (a₁ a₂ c : ℝ), Convex ℝ {p : ℝ × ℝ | a₁ * p.1 + a₂ * p.2 ≤ c} := by
    intro a₁ a₂ c p₁ hp₁ p₂ hp₂ u v hu hv huv
    change a₁ * (u * p₁.1 + v * p₂.1) + a₂ * (u * p₁.2 + v * p₂.2) ≤ c
    have h1 : a₁ * p₁.1 + a₂ * p₁.2 ≤ c := hp₁
    have h2 : a₁ * p₂.1 + a₂ * p₂.2 ≤ c := hp₂
    calc a₁ * (u * p₁.1 + v * p₂.1) + a₂ * (u * p₁.2 + v * p₂.2)
        = u * (a₁ * p₁.1 + a₂ * p₁.2) + v * (a₁ * p₂.1 + a₂ * p₂.2) := by ring
      _ ≤ u * c + v * c := add_le_add (mul_le_mul_of_nonneg_left h1 hu)
            (mul_le_mul_of_nonneg_left h2 hv)
      _ = (u + v) * c := by ring
      _ = c := by rw [huv, one_mul]

  have hHalfConvGe : ∀ (a₁ a₂ c : ℝ), Convex ℝ {p : ℝ × ℝ | c ≤ a₁ * p.1 + a₂ * p.2} := by
    intro a₁ a₂ c p₁ hp₁ p₂ hp₂ u v hu hv huv
    change c ≤ a₁ * (u * p₁.1 + v * p₂.1) + a₂ * (u * p₁.2 + v * p₂.2)
    have h1 : c ≤ a₁ * p₁.1 + a₂ * p₁.2 := hp₁
    have h2 : c ≤ a₁ * p₂.1 + a₂ * p₂.2 := hp₂
    calc c = (u + v) * c := by rw [huv, one_mul]
      _ = u * c + v * c := by ring
      _ ≤ u * (a₁ * p₁.1 + a₂ * p₁.2) + v * (a₁ * p₂.1 + a₂ * p₂.2) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 hu) (mul_le_mul_of_nonneg_left h2 hv)
      _ = a₁ * (u * p₁.1 + v * p₂.1) + a₂ * (u * p₁.2 + v * p₂.2) := by ring

  have hHalfDisj : ∀ {X₁ X₂ : Set (ℝ × ℝ)} (a₁ a₂ c : ℝ),
      (∃ x y : ℝ × ℝ, a₁ * x.1 + a₂ * x.2 < a₁ * y.1 + a₂ * y.2) →
      (∀ p ∈ X₁, a₁ * p.1 + a₂ * p.2 ≤ c) →
      (∀ p ∈ X₂, c ≤ a₁ * p.1 + a₂ * p.2) →
      Disjoint (interior X₁) (interior X₂) := by
    intro X₁ X₂ a₁ a₂ c ⟨x₀, y₀, hStrict⟩ hLe hGe
    have hSqPos : 0 < a₁ ^ 2 + a₂ ^ 2 := by
      rcases ne_or_eq a₁ 0 with ha₁ | rfl
      · positivity
      · have ha₂ : a₂ ≠ 0 := by
          intro h0
          subst h0
          linarith
        positivity
    rw [Set.disjoint_left]
    intro p hp₁ hp₂
    have hp_le : a₁ * p.1 + a₂ * p.2 ≤ c := hLe p (interior_subset hp₁)
    have hp_ge : c ≤ a₁ * p.1 + a₂ * p.2 := hGe p (interior_subset hp₂)
    have hp_eq : a₁ * p.1 + a₂ * p.2 = c := le_antisymm hp_le hp_ge
    obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior p hp₁
    let M_n : ℝ := |a₁| + |a₂| + 1
    have hM_pos : 0 < M_n := by positivity
    let δ : ℝ := ε / (2 * M_n)
    have hδ_pos : 0 < δ := div_pos hε (by positivity)
    let q : ℝ × ℝ := (p.1 + δ * a₁, p.2 + δ * a₂)
    have hδM : δ * M_n = ε / 2 := by
      dsimp only [δ]
      field_simp [ne_of_gt hM_pos]
    have hq_ball : q ∈ Metric.ball p ε := by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have hd1 : |(p.1 + δ * a₁) - p.1| < ε := by
        rw [show (p.1 + δ * a₁) - p.1 = δ * a₁ by ring, abs_mul, abs_of_pos hδ_pos]
        have hle : δ * |a₁| ≤ δ * M_n := by
          refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hδ_pos)
          dsimp only [M_n]
          linarith [abs_nonneg a₂]
        linarith
      have hd2 : |(p.2 + δ * a₂) - p.2| < ε := by
        rw [show (p.2 + δ * a₂) - p.2 = δ * a₂ by ring, abs_mul, abs_of_pos hδ_pos]
        have hle : δ * |a₂| ≤ δ * M_n := by
          refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hδ_pos)
          dsimp only [M_n]
          linarith [abs_nonneg a₁]
        linarith
      exact max_lt hd1 hd2
    have hq_le : a₁ * q.1 + a₂ * q.2 ≤ c := hLe q (interior_subset (hBall hq_ball))
    have hq_val : a₁ * q.1 + a₂ * q.2 = c + δ * (a₁ ^ 2 + a₂ ^ 2) := by
      dsimp only [q]
      linarith [show a₁ * (p.1 + δ * a₁) + a₂ * (p.2 + δ * a₂) =
        (a₁ * p.1 + a₂ * p.2) + δ * (a₁ ^ 2 + a₂ ^ 2) by ring]
    have hpos_prod : 0 < δ * (a₁ ^ 2 + a₂ ^ 2) := mul_pos hδ_pos hSqPos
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
    ext p
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto

  have hSplitEdge : ∀ (U V W : ℝ × ℝ) (θ : ℝ),
      0 < det2D (V - U) (W - U) →
      0 < θ → θ < 1 →
      let P : ℝ × ℝ := (1 - θ) • V + θ • W
      0 < det2D (V - U) (P - U) ∧
      0 < det2D (P - U) (W - U) ∧
      Disjoint (interior (triHull2D (U, V, P))) (interior (triHull2D (U, P, W))) ∧
      triHull2D (U, V, W) = triHull2D (U, V, P) ∪ triHull2D (U, P, W) := by
    intro U V W θ hDet hθ0 hθ1 P
    have hDet1 : det2D (V - U) (P - U) = θ * det2D (V - U) (W - U) := by
      dsimp [P, det2D]
      ring
    have hDet2 : det2D (P - U) (W - U) = (1 - θ) * det2D (V - U) (W - U) := by
      dsimp [P, det2D]
      ring
    have hPos1 : 0 < det2D (V - U) (P - U) := by
      rw [hDet1]
      exact mul_pos hθ0 hDet
    have hPos2 : 0 < det2D (P - U) (W - U) := by
      rw [hDet2]
      exact mul_pos (by linarith) hDet
    refine ⟨hPos1, hPos2, ?_, ?_⟩
    · let a₁ : ℝ := -(P.2 - U.2)
      let a₂ : ℝ := P.1 - U.1
      let c : ℝ := a₁ * U.1 + a₂ * U.2
      have hEval : ∀ q : ℝ × ℝ, a₁ * q.1 + a₂ * q.2 - c = det2D (P - U) (q - U) := by
        intro q
        dsimp [a₁, a₂, c, det2D]
        ring
      have hV_lt : a₁ * V.1 + a₂ * V.2 < c := by
        have h : det2D (P - U) (V - U) = -det2D (V - U) (P - U) := by
          dsimp [det2D]; ring
        linarith [hEval V, h, hPos1]
      have hW_gt : c < a₁ * W.1 + a₂ * W.2 := by
        linarith [hEval W, hPos2]
      have hSub1 : triHull2D (U, V, P) ⊆ {q : ℝ × ℝ | a₁ * q.1 + a₂ * q.2 ≤ c} := by
        refine convexHull_min ?_ (hHalfConvLe a₁ a₂ c)
        intro q hq
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with hqU | hqV | hqP
        · rw [hqU]; change a₁ * U.1 + a₂ * U.2 ≤ c; linarith
        · rw [hqV]; change a₁ * V.1 + a₂ * V.2 ≤ c; linarith
        · rw [hqP]; change a₁ * P.1 + a₂ * P.2 ≤ c
          have hP0 : det2D (P - U) (P - U) = 0 := by dsimp [det2D]; ring
          linarith [hEval P, hP0]
      have hSub2 : triHull2D (U, P, W) ⊆ {q : ℝ × ℝ | c ≤ a₁ * q.1 + a₂ * q.2} := by
        refine convexHull_min ?_ (hHalfConvGe a₁ a₂ c)
        intro q hq
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with hqU | hqP | hqW
        · rw [hqU]; change c ≤ a₁ * U.1 + a₂ * U.2; linarith
        · rw [hqP]; change c ≤ a₁ * P.1 + a₂ * P.2
          have hP0 : det2D (P - U) (P - U) = 0 := by dsimp [det2D]; ring
          linarith [hEval P, hP0]
        · rw [hqW]; change c ≤ a₁ * W.1 + a₂ * W.2; linarith
      exact hHalfDisj a₁ a₂ c ⟨V, W, lt_trans hV_lt hW_gt⟩ hSub1 hSub2
    · refine Set.Subset.antisymm ?_ ?_
      · intro x hx
        obtain ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩ := (hTriBary U V W x).mp hx
        rcases le_total (γ * (1 - θ)) (β * θ) with hle | hge
        · left
          refine (hTriBary U V P _).mpr ⟨α, β - (γ / θ) * (1 - θ), γ / θ, hα, ?_, ?_, ?_, ?_⟩
          · have heq : β - (γ / θ) * (1 - θ) = (β * θ - γ * (1 - θ)) / θ := by
              field_simp [ne_of_gt hθ0]
            rw [heq]
            exact div_nonneg (by linarith) (le_of_lt hθ0)
          · exact div_nonneg hγ (le_of_lt hθ0)
          · have h1 : -(γ / θ) * (1 - θ) + γ / θ = γ := by
              field_simp [ne_of_gt hθ0]
              ring
            linarith
          · ext
            · change α * U.1 + (β - (γ / θ) * (1 - θ)) * V.1 +
                (γ / θ) * ((1 - θ) * V.1 + θ * W.1) = α * U.1 + β * V.1 + γ * W.1
              field_simp [ne_of_gt hθ0]
              ring
            · change α * U.2 + (β - (γ / θ) * (1 - θ)) * V.2 +
                (γ / θ) * ((1 - θ) * V.2 + θ * W.2) = α * U.2 + β * V.2 + γ * W.2
              field_simp [ne_of_gt hθ0]
              ring
        · right
          have h1θ : 0 < 1 - θ := by linarith
          refine (hTriBary U P W _).mpr
            ⟨α, β / (1 - θ), γ - (β / (1 - θ)) * θ, hα, ?_, ?_, ?_, ?_⟩
          · exact div_nonneg hβ (le_of_lt h1θ)
          · have heq : γ - (β / (1 - θ)) * θ = (γ * (1 - θ) - β * θ) / (1 - θ) := by
              field_simp [ne_of_gt h1θ]
            rw [heq]
            exact div_nonneg (by linarith) (le_of_lt h1θ)
          · have h1 : β / (1 - θ) - (β / (1 - θ)) * θ = β := by
              field_simp [ne_of_gt h1θ]
            linarith
          · ext
            · change α * U.1 + (β / (1 - θ)) * ((1 - θ) * V.1 + θ * W.1) +
                (γ - (β / (1 - θ)) * θ) * W.1 = α * U.1 + β * V.1 + γ * W.1
              field_simp [ne_of_gt h1θ]
              ring
            · change α * U.2 + (β / (1 - θ)) * ((1 - θ) * V.2 + θ * W.2) +
                (γ - (β / (1 - θ)) * θ) * W.2 = α * U.2 + β * V.2 + γ * W.2
              field_simp [ne_of_gt h1θ]
              ring
      · have hU : U ∈ triHull2D (U, V, W) := subset_convexHull ℝ _ (by simp)
        have hV : V ∈ triHull2D (U, V, W) := subset_convexHull ℝ _ (by simp)
        have hW : W ∈ triHull2D (U, V, W) := subset_convexHull ℝ _ (by simp)
        have hP : P ∈ triHull2D (U, V, W) :=
          (convex_convexHull ℝ ({U, V, W} : Set (ℝ × ℝ))) hV hW
            (by linarith) (le_of_lt hθ0) (by ring)
        refine Set.union_subset (convexHull_min ?_ (convex_convexHull ℝ _))
          (convexHull_min ?_ (convex_convexHull ℝ _))
        · intro q hq
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
          rcases hq with rfl | rfl | rfl <;> assumption
        · intro q hq
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
          rcases hq with rfl | rfl | rfl <;> assumption

  let DisjIntRel : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → Prop :=
    fun S₁ S₂ => Disjoint (interior (triHull2D S₁)) (interior (triHull2D S₂))

  have hSignTri : ∀ (a₁ a₂ c : ℝ) (S : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      ((a₁ * S.1.1 + a₂ * S.1.2 - c ≤ 0 ∧
        a₁ * S.2.1.1 + a₂ * S.2.1.2 - c ≤ 0 ∧
        a₁ * S.2.2.1 + a₂ * S.2.2.2 - c ≤ 0) ∨
       (0 ≤ a₁ * S.1.1 + a₂ * S.1.2 - c ∧
        0 ≤ a₁ * S.2.1.1 + a₂ * S.2.1.2 - c ∧
        0 ≤ a₁ * S.2.2.1 + a₂ * S.2.2.2 - c)) →
      (∀ p ∈ triHull2D S, a₁ * p.1 + a₂ * p.2 ≤ c) ∨
      (∀ p ∈ triHull2D S, c ≤ a₁ * p.1 + a₂ * p.2) := by
    intro a₁ a₂ c S hVerts
    rcases hVerts with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · left
      refine convexHull_min ?_ (hHalfConvLe a₁ a₂ c)
      intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl <;>
        (change a₁ * _ + a₂ * _ ≤ c; linarith)
    · right
      refine convexHull_min ?_ (hHalfConvGe a₁ a₂ c)
      intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl <;>
        (change c ≤ a₁ * _ + a₂ * _; linarith)

  have hEdgeZero : ∀ (a₁ a₂ c : ℝ) (x y : ℝ × ℝ),
      let l : ℝ × ℝ → ℝ := fun p => a₁ * p.1 + a₂ * p.2 - c
      ((l x < 0 ∧ 0 < l y) ∨ (0 < l x ∧ l y < 0)) →
      let θ : ℝ := (-l x) / (l y - l x)
      let P : ℝ × ℝ := (1 - θ) • x + θ • y
      0 < θ ∧ θ < 1 ∧ l P = 0 := by
    intro a₁ a₂ c x y l hOpp θ P
    have hne : l y - l x ≠ 0 := by
      rcases hOpp with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> linarith
    have hθ0 : 0 < θ := by
      dsimp only [θ]
      rcases hOpp with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact div_pos (by linarith) (by linarith)
      · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
    have h1θ0 : 0 < 1 - θ := by
      have hEq : 1 - θ = l y / (l y - l x) := by
        dsimp only [θ]
        field_simp [hne]
        ring
      rw [hEq]
      rcases hOpp with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact div_pos hy (by linarith)
      · exact div_pos_of_neg_of_neg hy (by linarith)
    have hlP : l P = 0 := by
      change a₁ * ((1 - θ) * x.1 + θ * y.1) + a₂ * ((1 - θ) * x.2 + θ * y.2) - c = 0
      have hLin : a₁ * ((1 - θ) * x.1 + θ * y.1) + a₂ * ((1 - θ) * x.2 + θ * y.2) - c =
          (1 - θ) * l x + θ * l y := by
        dsimp only [l]
        ring
      rw [hLin]
      dsimp only [θ]
      field_simp [hne]
      ring
    exact ⟨hθ0, by linarith, hlP⟩

  have hCutZero : ∀ (a₁ a₂ c : ℝ) (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      let l : ℝ × ℝ → ℝ := fun p => a₁ * p.1 + a₂ * p.2 - c
      0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
      l T.1 = 0 →
      ((l T.2.1 < 0 ∧ 0 < l T.2.2) ∨ (0 < l T.2.1 ∧ l T.2.2 < 0)) →
      ∃ sub : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        (∀ S ∈ sub, 0 < det2D (S.2.1 - S.1) (S.2.2 - S.1)) ∧
        List.Pairwise DisjIntRel sub ∧
        triHull2D T = {p : ℝ × ℝ | ∃ S ∈ sub, p ∈ triHull2D S} ∧
        (∀ S ∈ sub,
          (∀ p ∈ triHull2D S, a₁ * p.1 + a₂ * p.2 ≤ c) ∨
          (∀ p ∈ triHull2D S, c ≤ a₁ * p.1 + a₂ * p.2)) := by
    intro a₁ a₂ c T l hDet hA0 hOpp
    let θ : ℝ := (-l T.2.1) / (l T.2.2 - l T.2.1)
    let P : ℝ × ℝ := (1 - θ) • T.2.1 + θ • T.2.2
    obtain ⟨hθ0, hθ1, hlP⟩ := hEdgeZero a₁ a₂ c T.2.1 T.2.2 hOpp
    obtain ⟨hPos1, hPos2, hDisj, hUnion⟩ := hSplitEdge T.1 T.2.1 T.2.2 θ hDet hθ0 hθ1
    have hDisj' : DisjIntRel (T.1, T.2.1, P) (T.1, P, T.2.2) := hDisj
    have hUnion' : triHull2D T = triHull2D (T.1, T.2.1, P) ∪ triHull2D (T.1, P, T.2.2) := hUnion
    refine ⟨[(T.1, T.2.1, P), (T.1, P, T.2.2)], ?_, ?_, ?_, ?_⟩
    · intro S hS
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl | rfl
      · exact hPos1
      · exact hPos2
    · simp [hDisj']
    · rw [hUnion']
      ext p
      simp
    · intro S hS
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl | rfl
      · apply hSignTri a₁ a₂ c (T.1, T.2.1, P)
        rcases hOpp with ⟨hB, _⟩ | ⟨hB, _⟩
        · exact Or.inl ⟨by linarith [hA0], by linarith [hB], by linarith [hlP]⟩
        · exact Or.inr ⟨by linarith [hA0], by linarith [hB], by linarith [hlP]⟩
      · apply hSignTri a₁ a₂ c (T.1, P, T.2.2)
        rcases hOpp with ⟨_, hC⟩ | ⟨_, hC⟩
        · exact Or.inr ⟨by linarith [hA0], by linarith [hlP], by linarith [hC]⟩
        · exact Or.inl ⟨by linarith [hA0], by linarith [hlP], by linarith [hC]⟩

  have hCutStrict : ∀ (a₁ a₂ c : ℝ) (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      let l : ℝ × ℝ → ℝ := fun p => a₁ * p.1 + a₂ * p.2 - c
      0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
      ((l T.1 < 0 ∧ 0 < l T.2.1 ∧ 0 < l T.2.2) ∨
       (0 < l T.1 ∧ l T.2.1 < 0 ∧ l T.2.2 < 0)) →
      ∃ sub : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        (∀ S ∈ sub, 0 < det2D (S.2.1 - S.1) (S.2.2 - S.1)) ∧
        List.Pairwise DisjIntRel sub ∧
        triHull2D T = {p : ℝ × ℝ | ∃ S ∈ sub, p ∈ triHull2D S} ∧
        (∀ S ∈ sub,
          (∀ p ∈ triHull2D S, a₁ * p.1 + a₂ * p.2 ≤ c) ∨
          (∀ p ∈ triHull2D S, c ≤ a₁ * p.1 + a₂ * p.2)) := by
    intro a₁ a₂ c T l hDet hSigns
    have hOpp1 : (l T.1 < 0 ∧ 0 < l T.2.1) ∨ (0 < l T.1 ∧ l T.2.1 < 0) := by
      rcases hSigns with ⟨hA, hB, _⟩ | ⟨hA, hB, _⟩
      · exact Or.inl ⟨hA, hB⟩
      · exact Or.inr ⟨hA, hB⟩
    have hOpp2 : (l T.2.2 < 0 ∧ 0 < l T.1) ∨ (0 < l T.2.2 ∧ l T.1 < 0) := by
      rcases hSigns with ⟨hA, _, hC⟩ | ⟨hA, _, hC⟩
      · exact Or.inr ⟨hC, hA⟩
      · exact Or.inl ⟨hC, hA⟩
    let θ₁ : ℝ := (-l T.1) / (l T.2.1 - l T.1)
    let P₁ : ℝ × ℝ := (1 - θ₁) • T.1 + θ₁ • T.2.1
    obtain ⟨hθ₁0, hθ₁1, hlP₁⟩ := hEdgeZero a₁ a₂ c T.1 T.2.1 hOpp1
    have hDetRot : 0 < det2D (T.1 - T.2.2) (T.2.1 - T.2.2) := by
      have h := hRotDet (rot2D T)
      rw [hRotDet T] at h
      simpa [rot2D] using h.symm ▸ hDet
    obtain ⟨hPosM₁, hPosS₀, hDisjM₁S₀, hUnion0⟩ :=
      hSplitEdge T.2.2 T.1 T.2.1 θ₁ hDetRot hθ₁0 hθ₁1
    let M₁ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := (T.2.2, T.1, P₁)
    let S₀ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := (T.2.2, P₁, T.2.1)
    have hDetM₁Rot : 0 < det2D (T.2.2 - P₁) (T.1 - P₁) := by
      have h := hRotDet (rot2D M₁)
      rw [hRotDet M₁] at h
      simpa [rot2D, M₁] using h.symm ▸ hPosM₁
    let θ₂ : ℝ := (-l T.2.2) / (l T.1 - l T.2.2)
    let P₂ : ℝ × ℝ := (1 - θ₂) • T.2.2 + θ₂ • T.1
    obtain ⟨hθ₂0, hθ₂1, hlP₂⟩ := hEdgeZero a₁ a₂ c T.2.2 T.1 hOpp2
    obtain ⟨hPosS₁, hPosS₂, hDisjS₁S₂, hUnion1⟩ :=
      hSplitEdge P₁ T.2.2 T.1 θ₂ hDetM₁Rot hθ₂0 hθ₂1
    let S₁ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := (P₁, T.2.2, P₂)
    let S₂ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := (P₁, P₂, T.1)
    have hHullRotT : triHull2D (T.2.2, T.1, T.2.1) = triHull2D T := by
      simpa [rot2D] using (hRotHull (rot2D T)).trans (hRotHull T)
    have hHullRotM₁ : triHull2D (P₁, T.2.2, T.1) = triHull2D M₁ := by
      simpa [rot2D, M₁] using (hRotHull (rot2D M₁)).trans (hRotHull M₁)
    have hUnionM₁ : triHull2D M₁ = triHull2D S₁ ∪ triHull2D S₂ :=
      hHullRotM₁.symm.trans hUnion1
    have hDisj01 : DisjIntRel S₀ S₁ :=
      hDisjM₁S₀.symm.mono le_rfl (interior_mono (hUnionM₁ ▸ Set.subset_union_left))
    have hDisj02 : DisjIntRel S₀ S₂ :=
      hDisjM₁S₀.symm.mono le_rfl (interior_mono (hUnionM₁ ▸ Set.subset_union_right))
    have hDisj12 : DisjIntRel S₁ S₂ := hDisjS₁S₂
    have hUnion0' : triHull2D (T.2.2, T.1, T.2.1) = triHull2D M₁ ∪ triHull2D S₀ := hUnion0
    refine ⟨[S₀, S₁, S₂], ?_, ?_, ?_, ?_⟩
    · intro S hS
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl | rfl | rfl
      · exact hPosS₀
      · exact hPosS₁
      · exact hPosS₂
    · simp [hDisj01, hDisj02, hDisj12]
    · rw [← hHullRotT, hUnion0', hUnionM₁]
      ext p
      simp
      tauto
    · intro S hS
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl | rfl | rfl
      · apply hSignTri a₁ a₂ c S₀
        rcases hSigns with ⟨_, hB, hC⟩ | ⟨_, hB, hC⟩
        · exact Or.inr ⟨by linarith [hC], by linarith [hlP₁], by linarith [hB]⟩
        · exact Or.inl ⟨by linarith [hC], by linarith [hlP₁], by linarith [hB]⟩
      · apply hSignTri a₁ a₂ c S₁
        rcases hSigns with ⟨_, _, hC⟩ | ⟨_, _, hC⟩
        · exact Or.inr ⟨by linarith [hlP₁], by linarith [hC], by linarith [hlP₂]⟩
        · exact Or.inl ⟨by linarith [hlP₁], by linarith [hC], by linarith [hlP₂]⟩
      · apply hSignTri a₁ a₂ c S₂
        rcases hSigns with ⟨hA, _, _⟩ | ⟨hA, _, _⟩
        · exact Or.inl ⟨by linarith [hlP₁], by linarith [hlP₂], by linarith [hA]⟩
        · exact Or.inr ⟨by linarith [hlP₁], by linarith [hlP₂], by linarith [hA]⟩

  have hCutOne : ∀ (a₁ a₂ c : ℝ) (T : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
      0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) →
      ∃ sub : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
        (∀ S ∈ sub, 0 < det2D (S.2.1 - S.1) (S.2.2 - S.1)) ∧
        List.Pairwise DisjIntRel sub ∧
        triHull2D T = {p : ℝ × ℝ | ∃ S ∈ sub, p ∈ triHull2D S} ∧
        (∀ S ∈ sub,
          (∀ p ∈ triHull2D S, a₁ * p.1 + a₂ * p.2 ≤ c) ∨
          (∀ p ∈ triHull2D S, c ≤ a₁ * p.1 + a₂ * p.2)) := by
    intro a₁ a₂ c T hDet
    let l : ℝ × ℝ → ℝ := fun p => a₁ * p.1 + a₂ * p.2 - c
    by_cases hUn : (l T.1 ≤ 0 ∧ l T.2.1 ≤ 0 ∧ l T.2.2 ≤ 0) ∨
        (0 ≤ l T.1 ∧ 0 ≤ l T.2.1 ∧ 0 ≤ l T.2.2)
    · refine ⟨[T], ?_, by simp, ?_, ?_⟩
      · intro S hS
        rw [List.mem_singleton.mp hS]
        exact hDet
      · ext p; simp
      · intro S hS
        rw [List.mem_singleton.mp hS]
        exact hSignTri a₁ a₂ c T hUn
    · have hDet1 : 0 < det2D ((rot2D T).2.1 - (rot2D T).1) ((rot2D T).2.2 - (rot2D T).1) := by
        rw [hRotDet]; exact hDet
      have hDet2 : 0 < det2D ((rot2D (rot2D T)).2.1 - (rot2D (rot2D T)).1)
          ((rot2D (rot2D T)).2.2 - (rot2D (rot2D T)).1) := by
        rw [hRotDet, hRotDet]; exact hDet
      by_cases hA0 : l T.1 = 0
      · have hOpp : (l T.2.1 < 0 ∧ 0 < l T.2.2) ∨ (0 < l T.2.1 ∧ l T.2.2 < 0) := by
          rcases le_or_gt (l T.2.1) 0 with hB | hB <;>
            rcases le_or_gt (l T.2.2) 0 with hC | hC
          · exfalso; exact hUn (Or.inl ⟨by linarith, hB, hC⟩)
          · rcases lt_or_eq_of_le hB with hBlt | hBeq
            · exact Or.inl ⟨hBlt, hC⟩
            · exfalso; exact hUn (Or.inr ⟨by linarith, by linarith, le_of_lt hC⟩)
          · rcases lt_or_eq_of_le hC with hClt | hCeq
            · exact Or.inr ⟨hB, hClt⟩
            · exfalso; exact hUn (Or.inr ⟨by linarith, le_of_lt hB, by linarith⟩)
          · exfalso; exact hUn (Or.inr ⟨by linarith, le_of_lt hB, le_of_lt hC⟩)
        exact hCutZero a₁ a₂ c T hDet hA0 hOpp
      · by_cases hB0 : l T.2.1 = 0
        · have hOpp : (l T.2.2 < 0 ∧ 0 < l T.1) ∨ (0 < l T.2.2 ∧ l T.1 < 0) := by
            rcases lt_or_gt_of_ne hA0 with hA | hA <;>
              rcases le_or_gt (l T.2.2) 0 with hC | hC
            · exfalso; exact hUn (Or.inl ⟨le_of_lt hA, by linarith, hC⟩)
            · exact Or.inr ⟨hC, hA⟩
            · rcases lt_or_eq_of_le hC with hClt | hCeq
              · exact Or.inl ⟨hClt, hA⟩
              · exfalso; exact hUn (Or.inr ⟨le_of_lt hA, by linarith, by linarith⟩)
            · exfalso; exact hUn (Or.inr ⟨le_of_lt hA, by linarith, le_of_lt hC⟩)
          obtain ⟨sub, h1, h2, h3, h4⟩ := hCutZero a₁ a₂ c (rot2D T) hDet1 hB0 hOpp
          rw [hRotHull] at h3
          exact ⟨sub, h1, h2, h3, h4⟩
        · by_cases hC0 : l T.2.2 = 0
          · have hOpp : (l T.1 < 0 ∧ 0 < l T.2.1) ∨ (0 < l T.1 ∧ l T.2.1 < 0) := by
              rcases lt_or_gt_of_ne hA0 with hA | hA <;>
                rcases lt_or_gt_of_ne hB0 with hB | hB
              · exfalso; exact hUn (Or.inl ⟨le_of_lt hA, le_of_lt hB, by linarith⟩)
              · exact Or.inl ⟨hA, hB⟩
              · exact Or.inr ⟨hA, hB⟩
              · exfalso; exact hUn (Or.inr ⟨le_of_lt hA, le_of_lt hB, by linarith⟩)
            obtain ⟨sub, h1, h2, h3, h4⟩ := hCutZero a₁ a₂ c (rot2D (rot2D T)) hDet2 hC0 hOpp
            rw [hRotHull, hRotHull] at h3
            exact ⟨sub, h1, h2, h3, h4⟩
          · rcases lt_or_gt_of_ne hA0 with hA | hA <;>
              rcases lt_or_gt_of_ne hB0 with hB | hB <;>
              rcases lt_or_gt_of_ne hC0 with hC | hC
            · exfalso; exact hUn (Or.inl ⟨le_of_lt hA, le_of_lt hB, le_of_lt hC⟩)
            · obtain ⟨sub, h1, h2, h3, h4⟩ :=
                hCutStrict a₁ a₂ c (rot2D (rot2D T)) hDet2 (Or.inr ⟨hC, hA, hB⟩)
              rw [hRotHull, hRotHull] at h3
              exact ⟨sub, h1, h2, h3, h4⟩
            · obtain ⟨sub, h1, h2, h3, h4⟩ :=
                hCutStrict a₁ a₂ c (rot2D T) hDet1 (Or.inr ⟨hB, hC, hA⟩)
              rw [hRotHull] at h3
              exact ⟨sub, h1, h2, h3, h4⟩
            · exact hCutStrict a₁ a₂ c T hDet (Or.inl ⟨hA, hB, hC⟩)
            · exact hCutStrict a₁ a₂ c T hDet (Or.inr ⟨hA, hB, hC⟩)
            · obtain ⟨sub, h1, h2, h3, h4⟩ :=
                hCutStrict a₁ a₂ c (rot2D T) hDet1 (Or.inl ⟨hB, hC, hA⟩)
              rw [hRotHull] at h3
              exact ⟨sub, h1, h2, h3, h4⟩
            · obtain ⟨sub, h1, h2, h3, h4⟩ :=
                hCutStrict a₁ a₂ c (rot2D (rot2D T)) hDet2 (Or.inl ⟨hC, hA, hB⟩)
              rw [hRotHull, hRotHull] at h3
              exact ⟨sub, h1, h2, h3, h4⟩
            · exfalso; exact hUn (Or.inr ⟨le_of_lt hA, le_of_lt hB, le_of_lt hC⟩)

  
  let v₀₀ : ℝ × ℝ := (-1, -1)
  let v₁₀ : ℝ × ℝ := (1, -1)
  let v₁₁ : ℝ × ℝ := (1, 1)
  let v₀₁ : ℝ × ℝ := (-1, 1)
  let B₁ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := (v₀₀, v₁₀, v₁₁)
  let B₂ : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := (v₀₀, v₁₁, v₀₁)
  let baseTris : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) := [B₁, B₂]

  have hBaseDet : ∀ T ∈ baseTris, 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) := by
    intro T hT
    simp only [baseTris, List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl <;>
      norm_num [B₁, B₂, v₀₀, v₁₀, v₁₁, v₀₁, det2D]

  have hBasePW : List.Pairwise DisjIntRel baseTris := by
    have hSub1 : triHull2D B₁ ⊆ {p : ℝ × ℝ | (-1 : ℝ) * p.1 + 1 * p.2 ≤ 0} := by
      refine convexHull_min ?_ (hHalfConvLe (-1) 1 0)
      intro q hq
      simp only [B₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl <;> norm_num [v₀₀, v₁₀, v₁₁]
    have hSub2 : triHull2D B₂ ⊆ {p : ℝ × ℝ | (0 : ℝ) ≤ (-1 : ℝ) * p.1 + 1 * p.2} := by
      refine convexHull_min ?_ (hHalfConvGe (-1) 1 0)
      intro q hq
      simp only [B₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl <;> norm_num [v₀₀, v₁₁, v₀₁]
    have hDisj12 : DisjIntRel B₁ B₂ :=
      hHalfDisj (-1) 1 0 ⟨v₁₀, v₀₁, by norm_num [v₁₀, v₀₁]⟩ hSub1 hSub2
    simp [baseTris, DisjIntRel, hDisj12]

  have hConvSq : Convex ℝ (closedSquare2 1) := by
    intro p₁ hp₁ p₂ hp₂ u v hu hv huv
    refine ⟨?_, ?_⟩
    · change |u * p₁.1 + v * p₂.1| ≤ 1
      calc |u * p₁.1 + v * p₂.1|
          ≤ |u * p₁.1| + |v * p₂.1| := abs_add_le _ _
        _ = u * |p₁.1| + v * |p₂.1| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
        _ ≤ u * 1 + v * 1 := add_le_add (mul_le_mul_of_nonneg_left hp₁.1 hu)
              (mul_le_mul_of_nonneg_left hp₂.1 hv)
        _ = 1 := by linarith
    · change |u * p₁.2 + v * p₂.2| ≤ 1
      calc |u * p₁.2 + v * p₂.2|
          ≤ |u * p₁.2| + |v * p₂.2| := abs_add_le _ _
        _ = u * |p₁.2| + v * |p₂.2| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
        _ ≤ u * 1 + v * 1 := add_le_add (mul_le_mul_of_nonneg_left hp₁.2 hu)
              (mul_le_mul_of_nonneg_left hp₂.2 hv)
        _ = 1 := by linarith

  have hBaseCov : closedSquare2 1 = {p : ℝ × ℝ | ∃ T ∈ baseTris, p ∈ triHull2D T} := by
    refine Set.Subset.antisymm ?_ ?_
    · intro p hp
      rcases abs_le.mp hp.1 with ⟨hx_lo, hx_hi⟩
      rcases abs_le.mp hp.2 with ⟨hy_lo, hy_hi⟩
      rcases le_total p.2 p.1 with hyx | hxy
      · refine ⟨B₁, by simp [baseTris], ?_⟩
        refine (hTriBary v₀₀ v₁₀ v₁₁ p).mpr
          ⟨(1 - p.1) / 2, (p.1 - p.2) / 2, (1 + p.2) / 2,
            by linarith, by linarith, by linarith, by ring, ?_⟩
        ext <;> dsimp [v₀₀, v₁₀, v₁₁] <;> ring
      · refine ⟨B₂, by simp [baseTris], ?_⟩
        refine (hTriBary v₀₀ v₁₁ v₀₁ p).mpr
          ⟨(1 - p.2) / 2, (1 + p.1) / 2, (p.2 - p.1) / 2,
            by linarith, by linarith, by linarith, by ring, ?_⟩
        ext <;> dsimp [v₀₀, v₁₁, v₀₁] <;> ring
    · rintro p ⟨T, hT, hpT⟩
      simp only [baseTris, List.mem_cons, List.not_mem_nil, or_false] at hT
      rcases hT with rfl | rfl
      · refine convexHull_min ?_ hConvSq hpT
        intro q hq
        simp only [B₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with rfl | rfl | rfl <;>
          (simp only [closedSquare2, Set.mem_setOf_eq, v₀₀, v₁₀, v₁₁]; norm_num)
      · refine convexHull_min ?_ hConvSq hpT
        intro q hq
        simp only [B₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with rfl | rfl | rfl <;>
          (simp only [closedSquare2, Set.mem_setOf_eq, v₀₀, v₁₁, v₀₁]; norm_num)

  have hIndLines : ∀ (L : List ((ℝ × ℝ) × ℝ)),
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
      intro _ _ q hq
      exact False.elim (List.not_mem_nil hq)
    | cons q₀ rest ih =>
      obtain ⟨K, hDetK, hPWK, hCovK, hSignK⟩ := ih
      let subFn : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) →
          List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) := fun T =>
        if h : 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) then
          Classical.choose (hCutOne q₀.1.1 q₀.1.2 q₀.2 T h)
        else [T]
      have hSubSpec : ∀ T ∈ K,
          (∀ S ∈ subFn T, 0 < det2D (S.2.1 - S.1) (S.2.2 - S.1)) ∧
          List.Pairwise DisjIntRel (subFn T) ∧
          triHull2D T = {p : ℝ × ℝ | ∃ S ∈ subFn T, p ∈ triHull2D S} ∧
          (∀ S ∈ subFn T,
            (∀ p ∈ triHull2D S, q₀.1.1 * p.1 + q₀.1.2 * p.2 ≤ q₀.2) ∨
            (∀ p ∈ triHull2D S, q₀.2 ≤ q₀.1.1 * p.1 + q₀.1.2 * p.2)) := by
        intro T hT
        have hpos : 0 < det2D (T.2.1 - T.1) (T.2.2 - T.1) := hDetK T hT
        have hEq : subFn T = Classical.choose (hCutOne q₀.1.1 q₀.1.2 q₀.2 T hpos) :=
          dif_pos hpos
        rw [hEq]
        exact Classical.choose_spec (hCutOne q₀.1.1 q₀.1.2 q₀.2 T hpos)
      have hSubHull : ∀ T ∈ K, ∀ S ∈ subFn T, triHull2D S ⊆ triHull2D T := by
        intro T hT S hS p hp
        rw [(hSubSpec T hT).2.2.1]
        exact ⟨S, hS, hp⟩
      let K' : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) := K.flatMap subFn
      refine ⟨K', ?_, ?_, ?_, ?_⟩
      · intro S hS
        rcases List.mem_flatMap.mp hS with ⟨T, hT, hST⟩
        exact (hSubSpec T hT).1 S hST
      · rw [List.pairwise_flatMap]
        refine ⟨fun T hT => (hSubSpec T hT).2.1, ?_⟩
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij S₁ hS₁ S₂ hS₂
        have hDisjT : DisjIntRel K[i] K[j] :=
          (List.pairwise_iff_getElem.mp hPWK) i j hi hj hij
        have hTi : K[i] ∈ K := List.getElem_mem hi
        have hTj : K[j] ∈ K := List.getElem_mem hj
        exact hDisjT.mono
          (interior_mono (hSubHull K[i] hTi S₁ hS₁))
          (interior_mono (hSubHull K[j] hTj S₂ hS₂))
      · rw [hCovK]
        ext p
        simp only [K', Set.mem_setOf_eq, List.mem_flatMap]
        constructor
        · rintro ⟨T, hT, hpT⟩
          rw [(hSubSpec T hT).2.2.1] at hpT
          rcases hpT with ⟨S, hST, hpS⟩
          exact ⟨S, ⟨T, hT, hST⟩, hpS⟩
        · rintro ⟨S, ⟨T, hT, hST⟩, hpS⟩
          exact ⟨T, hT, hSubHull T hT S hST hpS⟩
      · intro S hS q hq
        rcases List.mem_flatMap.mp hS with ⟨T, hT, hST⟩
        rcases List.mem_cons.mp hq with rfl | hrest
        · exact (hSubSpec T hT).2.2.2 S hST
        · rcases hSignK T hT q hrest with hLe | hGe
          · exact Or.inl (fun p hp => hLe p (hSubHull T hT S hST hp))
          · exact Or.inr (fun p hp => hGe p (hSubHull T hT S hST hp))

  
  let lines : List ((ℝ × ℝ) × ℝ) := (cells.flatten).map (fun q => ((q.1 0, q.1 1), q.2))
  obtain ⟨tris, hDetTris, hPWTris, hCovTris, hSignTris⟩ := hIndLines lines
  have hSqTri : IsSquareTri2 tris := by
    refine ⟨hDetTris, ?_, hCovTris⟩
    intro i j hij
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact (List.pairwise_iff_getElem.mp hPWTris) i.val j.val i.isLt j.isLt hlt
    · exact ((List.pairwise_iff_getElem.mp hPWTris) j.val i.val j.isLt i.isLt hgt).symm

  have hTriAff : ∀ T ∈ tris,
      (∃ A : (ℝ × ℝ) →ᵃ[ℝ] (Fin V.n → ℝ), Set.EqOn g A (triHull2D T)) ∧
      (∃ t ∈ V.tets, g '' (triHull2D T) ⊆ simplexCarrier V.n (tetFinset t)) := by
    intro T hT
    have hv1 : T.1 ∈ triHull2D T := subset_convexHull ℝ _ (by simp)
    have hv2 : T.2.1 ∈ triHull2D T := subset_convexHull ℝ _ (by simp)
    have hv3 : T.2.2 ∈ triHull2D T := subset_convexHull ℝ _ (by simp)
    let c_T : ℝ × ℝ := (1 / 3 : ℝ) • T.1 + (1 / 3 : ℝ) • T.2.1 + (1 / 3 : ℝ) • T.2.2
    have hcT_hull : c_T ∈ triHull2D T :=
      (hTriBary T.1 T.2.1 T.2.2 c_T).mpr
        ⟨1 / 3, 1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩
    have hcT_sq : c_T ∈ closedSquare2 1 := by
      rw [hCovTris]
      exact ⟨T, hT, hcT_hull⟩
    have hcT_cube : mkCubePt c_T 0 ∈ closedCube3 1 := hMkInCube c_T hcT_sq
    rw [hPart.2.2] at hcT_cube
    rcases hcT_cube with ⟨H_star, hH_star, hcT_H⟩
    have hHullInCell : ∀ p ∈ triHull2D T, mkCubePt p 0 ∈ polyCellSet H_star := by
      intro p hp ac hac
      rw [hInnerSlice ac.1 p]
      have hac_flat : ac ∈ cells.flatten := List.mem_flatten.mpr ⟨H_star, hH_star, hac⟩
      have hq_mem : ((ac.1 0, ac.1 1), ac.2) ∈ lines := List.mem_map_of_mem hac_flat
      rcases hSignTris T hT ((ac.1 0, ac.1 1), ac.2) hq_mem with hLe | hGe
      · exact hLe p hp
      · have hg1 : ac.2 ≤ ac.1 0 * T.1.1 + ac.1 1 * T.1.2 := hGe T.1 hv1
        have hg2 : ac.2 ≤ ac.1 0 * T.2.1.1 + ac.1 1 * T.2.1.2 := hGe T.2.1 hv2
        have hg3 : ac.2 ≤ ac.1 0 * T.2.2.1 + ac.1 1 * T.2.2.2 := hGe T.2.2 hv3
        have hc_le : ac.1 0 * c_T.1 + ac.1 1 * c_T.2 ≤ ac.2 := by
          have h := hcT_H ac hac
          rwa [hInnerSlice ac.1 c_T] at h
        have hc_expand : ac.1 0 * c_T.1 + ac.1 1 * c_T.2 =
            ((ac.1 0 * T.1.1 + ac.1 1 * T.1.2) +
             (ac.1 0 * T.2.1.1 + ac.1 1 * T.2.1.2) +
             (ac.1 0 * T.2.2.1 + ac.1 1 * T.2.2.2)) / 3 := by
          dsimp [c_T]
          ring
        have hl1 : ac.1 0 * T.1.1 + ac.1 1 * T.1.2 ≤ ac.2 := by linarith
        have hl2 : ac.1 0 * T.2.1.1 + ac.1 1 * T.2.1.2 ≤ ac.2 := by linarith
        have hl3 : ac.1 0 * T.2.2.1 + ac.1 1 * T.2.2.2 ≤ ac.2 := by linarith
        have hSub : ({T.1, T.2.1, T.2.2} : Set (ℝ × ℝ)) ⊆
            {q : ℝ × ℝ | ac.1 0 * q.1 + ac.1 1 * q.2 ≤ ac.2} := by
          intro q hq
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
          rcases hq with rfl | rfl | rfl
          · exact hl1
          · exact hl2
          · exact hl3
        exact convexHull_min hSub (hHalfConvLe (ac.1 0) (ac.1 1) ac.2) hp
    obtain ⟨⟨A_H, hEq_H⟩, ⟨t_V, ht_V, hSub_t⟩⟩ := hAff_cells H_star hH_star
    refine ⟨⟨A_H.comp L_slice.toAffineMap, ?_⟩, ⟨t_V, ht_V, ?_⟩⟩
    · intro p hp
      change F (mkCubePt p 0) = A_H (mkCubePt p 0)
      exact hEq_H (hHullInCell p hp)
    · rintro y ⟨p, hp, rfl⟩
      exact hSub_t (Set.mem_image_of_mem F (hHullInCell p hp))

  exact ⟨tris, g, hSqTri, hCont_g, hInj_g, hMaps_g, hTriAff, hProp_g, hRim_g, hEss_F⟩


theorem double_cover_disk_surgery_descent : ProperDiskBicollarProp →
    ∀ (M O_B : Set R3) (V V_tilde : CombMan3)
      (p_cov : Fin V_tilde.n → Fin V.n) (τ_cov : Fin V_tilde.n → Fin V_tilde.n),
      IsOpen O_B →
      IsValidCombMan3 M V →
      IsValidCombMan3 M V_tilde →
      IsZMod2DoubleCover V V_tilde p_cov τ_cov →
      ProperEmbeddedDisk M O_B V_tilde →
      ProperEmbeddedDisk M O_B V :=
by
  intro hBic M O_B V V_tilde p_cov τ_cov hOpen hValid_V hValid_til hCov hEmb_til
  obtain ⟨F₀, cirPairs₀, arcPairs₀, hImm₀⟩ :=
    double_cover_general_position_bicollar hBic M O_B V V_tilde p_cov τ_cov
      hOpen hValid_V hValid_til hCov hEmb_til
  have hInd : ∀ k : ℕ,
      ∀ (F : R3 → (Fin V.n → ℝ))
        (cirPairs arcPairs : List (List (ℝ × ℝ) × List (ℝ × ℝ))),
        cirPairs.length + arcPairs.length = k →
        ImmersedDiskBicollar M O_B V F cirPairs arcPairs →
        ProperEmbeddedDisk M O_B V := by
    intro k
    refine Nat.strongRecOn k ?_
    intro k ih F cirPairs arcPairs hk hImm
    cases cirPairs with
    | nil =>
      cases arcPairs with
      | nil =>
        exact embedded_bicollar_slice_to_proper_disk M O_B V F hValid_V hImm
      | cons a restArc =>
        have hArcNe : a :: restArc ≠ [] := List.cons_ne_nil a restArc
        obtain ⟨F', arcPairs', hLt, hImm'⟩ :=
          outermost_double_arc_bicollar_surgery M O_B V F (a :: restArc)
            hOpen hValid_V hImm hArcNe
        have hLt_k : ([] : List (List (ℝ × ℝ) × List (ℝ × ℝ))).length + arcPairs'.length < k := by
          simp only [List.length_nil, Nat.zero_add] at hk ⊢
          omega
        exact ih _ hLt_k F' [] arcPairs' rfl hImm'
    | cons c restCir =>
      have hCirNe : c :: restCir ≠ [] := List.cons_ne_nil c restCir
      obtain ⟨F', cirPairs', arcPairs', hLt, hImm'⟩ :=
        innermost_double_circle_bicollar_surgery M O_B V F (c :: restCir) arcPairs
          hOpen hValid_V hImm hCirNe
      have hLt_k : cirPairs'.length + arcPairs'.length < k := hk ▸ hLt
      exact ih _ hLt_k F' cirPairs' arcPairs' rfl hImm'
  exact hInd (cirPairs₀.length + arcPairs₀.length) F₀ cirPairs₀ arcPairs₀ rfl hImm₀

